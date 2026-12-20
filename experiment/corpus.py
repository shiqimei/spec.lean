import csv
import hashlib
import json
import sys
from pathlib import Path


ROOT = Path(__file__).resolve().parent
REVISION = "b529d5fbf5e200f4723c3a7f895ca1e8aeb07572"
ORDER = sorted(range(1, 101), key=lambda number: hashlib.sha256(f"policy-{number}".encode()).digest())
WORDING = {
    "full": [
        "An input passes exactly when {}.",
        "Acceptance is equivalent to the following condition — {}.",
        "Accept if and only if {}.",
        "Accept when the following condition holds and reject otherwise — {}.",
    ],
    "pass": [
        "An input must pass whenever {}.",
        "The following is sufficient for acceptance — {}.",
        "Accept if {}.",
        "Rejecting an input is forbidden when {}.",
    ],
    "limit": [
        "An input may pass only when {}.",
        "The following is necessary for acceptance — {}.",
        "Accept only if {}.",
        "Reject unless {}.",
    ],
}


def manifest():
    with (ROOT / "cases.tsv").open() as table:
        yield from csv.DictReader(table, delimiter="\t")


def extract(directory):
    for entry in manifest():
        keyword, group = entry["source"].split("/")
        groups = json.loads((directory / f"{keyword}.json").read_text())["tests"]
        tests = groups[int(group)]["tests"]
        pairs = [[test["data"], test["valid"]] for test in tests]
        print(json.dumps([entry["source"], pairs], ensure_ascii=False, separators=(",", ":")))


def cases():
    lines = (ROOT / "upstream.jsonl").read_text().splitlines()
    assert len(lines) == 100
    for number, (entry, line) in enumerate(zip(manifest(), lines, strict=True), 1):
        source, tests = json.loads(line)
        assert source == entry["source"]
        columns = dict(part.split("=") for part in entry["facts"].split())
        rows = list(zip(*columns.values(), strict=True))
        signatures = list(dict.fromkeys(rows))
        indexes = [signatures.index(row) for row in rows]
        valid = {}
        for index, (_, label) in zip(indexes, tests, strict=True):
            assert valid.setdefault(index, label) == label
        assert set(valid.values()) == {False, True}
        position = ORDER.index(number)
        mode = "full" if position < 50 else "pass" if position < 75 else "limit"
        yield {
            "id": f"{number:03}",
            "mode": mode,
            "text": WORDING[mode][number % 4].format(entry["condition"]),
            "names": list(columns),
            "rows": ["".join(row) for row in signatures],
            "inputs": [tests[indexes.index(index)][0] for index in valid],
            "indexes": indexes,
            "labels": "".join("A" if label else "R" for label in valid.values()),
        }


def brief():
    for case in cases():
        print(case["id"], case["text"])
        print(" ".join(case["names"]))
        for index, (bits, data) in enumerate(zip(case["rows"], case["inputs"]), 1):
            print(index, bits, json.dumps(data, ensure_ascii=False, separators=(",", ":")))
        print()


if __name__ == "__main__":
    if len(sys.argv) == 2:
        extract(Path(sys.argv[1]))
    else:
        brief()
