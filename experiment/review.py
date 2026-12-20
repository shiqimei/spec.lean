import argparse
import csv
import sys
import time

from evaluate import ARMS, CASES, PROBES, answers


INSTRUCTIONS = """Read each rule independently and predict its consequence on the new input.
Use only the rule and the facts below it. Each line lists the fact names,
then a string of bits in the same order and an example JSON value.
The bits are authoritative. The predicate input always holds. The decision
in question is whether this input is accepted. Use A when the rule requires
acceptance, R when it requires rejection, and ? when both are permitted.
Do not supply an unstated default. Work without executing the rules."""


def questions(arm):
    original = answers(arm, "answers")
    for key, probe in PROBES.items():
        names = CASES[key]["names"]
        bits = probe["bits"]
        assert len(names) == len(bits) and bits not in CASES[key]["rows"]
        yield key, f"{key} {original[key][1]}\n{' '.join(names)}\n{bits} {probe['data']}"


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("arm", choices=ARMS)
    parser.add_argument("--pack", action="store_true")
    args = parser.parse_args()
    if args.pack:
        print(INSTRUCTIONS)
        for _, question in questions(args.arm):
            print("\n" + question)
        return
    print(INSTRUCTIONS, file=sys.stderr)
    print("Press Enter to begin.", file=sys.stderr)
    input()
    writer = csv.writer(sys.stdout, delimiter="\t")
    writer.writerow(["arm", "id", "answer", "seconds", "correct"])
    for key, question in questions(args.arm):
        print("\n" + question, file=sys.stderr, flush=True)
        start = time.perf_counter()
        reply = input().strip().upper()
        while reply not in {"A", "R", "?"}:
            print("Use A, R or ?.", file=sys.stderr)
            reply = input().strip().upper()
        elapsed = time.perf_counter() - start
        writer.writerow([args.arm, key, reply, round(elapsed, 3), reply == PROBES[key]["expected"]])


if __name__ == "__main__":
    main()
