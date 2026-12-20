import itertools
import statistics
import tempfile
from pathlib import Path

from evaluate import ARMS, CASES, CHANGES, PROBES, ROOT, answers, build, compare, execute, policies


def expected(case):
    omitted = {"full": "", "pass": "R", "limit": "A"}[case["mode"]]
    return "".join("?" if label == omitted else label for label in case["labels"])


def distance(before, after):
    costs = list(range(len(after) + 1))
    for index, old in enumerate(before, 1):
        next_costs = [index]
        for position, new in enumerate(after, 1):
            next_costs.append(min(costs[position] + 1, next_costs[-1] + 1,
                                  costs[position - 1] + (old != new)))
        costs = next_costs
    return costs[-1]


def valid_pair(choice, letters, target):
    if choice is None:
        return False
    models = policies(letters)
    low, high = min(models), max(models)
    legal = policies(target)
    return low in legal and high in legal and bool((low ^ high) & (1 << choice))


def decisions(directory, arm, stage, submissions):
    if arm == "markdown":
        return {key: fields[2] for key, fields in submissions.items()}
    return execute(directory, arm, stage, submissions)


def count_matches(actual, gold):
    return sum(answer == gold[key] for key, answer in actual.items())


def score(directory, arm):
    original = answers(arm, "answers")
    revised = answers(arm, "changes")
    baseline = decisions(directory, arm, "answers", original)
    changes = decisions(directory, arm, "changes", revised)
    gold = {key: expected(case) for key, case in CASES.items()}
    new_gold = {key: entry["expected"] for key, entry in CHANGES.items()}
    probe_gold = {key: entry["expected"] for key, entry in PROBES.items()}
    reviews = (ROOT / "responses" / arm / "review.txt").read_text().splitlines()
    predictions = dict(line.split() for line in reviews)
    assert len(reviews) == len(PROBES) and predictions.keys() == PROBES.keys()
    exact = {key for key in CASES if baseline[key] == gold[key]}
    full = {key for key in CASES if CASES[key]["mode"] == "full"}
    partial = CASES.keys() - full
    nominated = {key: fields[0] for key, fields in original.items() if fields[0] is not None}
    pairs = [(wanted, actual) for key in CASES
             for wanted, actual in zip(gold[key], baseline[key], strict=True)]
    expanded = [(gold[key][index], baseline[key][index], key in full)
                for key, case in CASES.items() for index in case["indexes"]]
    stable = [changes[key][index] == before for key in CHANGES
              for index, before in enumerate(gold[key])
              if before == new_gold[key][index] == baseline[key][index]]
    lengths = {key: len(fields[1]) for key, fields in original.items()}
    edits = [distance(original[key][1], revised[key][1]) for key in CHANGES]
    probe_count = "-"
    if arm != "markdown":
        computed = execute(directory, arm, "probes", original)
        probe_count = count_matches(computed, probe_gold)
    metrics = {
        "Exact controls": len(exact & full),
        "Exact weakened": len(exact & partial),
        "Exact rules": len(exact),
        "Correct distinct rows": sum(wanted == actual for wanted, actual in pairs),
        "Correct control tests": sum(wanted == actual and control for wanted, actual, control in expanded),
        "Correct expanded tests": sum(wanted == actual for wanted, actual, _ in expanded),
        "Correct gap nominations": sum(gold[key][index] == "?" for key, index in nominated.items()),
        "False nominations on controls": len(nominated.keys() & full),
        "Unsupported decisions": sum(wanted == "?" and actual != "?" for wanted, actual in pairs),
        "Lost obligations": sum(actual == "?" and wanted != "?" for wanted, actual in pairs),
        "Valid opposing pairs": sum(valid_pair(original[key][0], baseline[key], gold[key]) for key in partial),
        "Correct revisions": count_matches(changes, new_gold),
        "Stable decisions kept": f"{sum(stable)}/{len(stable)}",
        "Reader correct": count_matches(predictions, probe_gold),
        "Executable probes correct": probe_count,
        "Rule characters": sum(lengths.values()),
        "Median characters": statistics.median(lengths.values()),
        "Characters on controls": sum(lengths[key] for key in full),
        "Characters on weakened rules": sum(lengths[key] for key in partial),
        "Total edit distance": sum(edits),
        "Median edit distance": statistics.median(edits),
    }
    for stage, observed, target in [("original", baseline, gold), ("changes", changes, new_gold),
                                    ("reader", predictions, probe_gold)]:
        for key, result in observed.items():
            if result != target[key]:
                print(arm, stage, key, "got", result, "expected", target[key])
    return metrics, exact


def main():
    assert len(CASES) == 100 and len(CHANGES) == len(PROBES) == 20
    with tempfile.TemporaryDirectory() as root:
        directory = Path(root)
        build(directory)
        results = {arm: score(directory, arm) for arm in ARMS}
        compare(directory, "answers")
        compare(directory, "changes")
    print("Measure".ljust(32), *(arm.rjust(10) for arm in ARMS))
    for name in results["markdown"][0]:
        print(name.ljust(32), *(str(metrics[name]).rjust(10) for metrics, _ in results.values()))
    for first, second in itertools.combinations(ARMS, 2):
        left, right = results[first][1], results[second][1]
        print(first, "vs", second, "exclusive wins", len(left - right), len(right - left))
    print("Open rows", sum(expected(case).count("?") for case in CASES.values()))
    print("Control tests", sum(len(case["indexes"]) for case in CASES.values() if case["mode"] == "full"))
    native = answers("native", "answers")
    english = answers("english", "answers")
    shorter = [key for key in CASES if len(english[key][1]) < len(native[key][1])]
    print("Shorter English on controls", sum(CASES[key]["mode"] == "full" for key in shorter))
    print("Shorter English on weakened rules", sum(CASES[key]["mode"] != "full" for key in shorter))


if __name__ == "__main__":
    main()
