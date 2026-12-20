import ast
import csv
import os
import subprocess
from pathlib import Path

from corpus import ROOT, cases


ARMS = ("markdown", "native", "english")
CASES = {case["id"]: case for case in cases()}


def table(file):
    with (ROOT / file).open() as source:
        return {entry["id"]: entry for entry in csv.DictReader(source, delimiter="\t")}


CHANGES = table("changes.tsv")
PROBES = table("probes.tsv")


def answers(arm, stage):
    lines = (ROOT / "responses" / arm / f"{stage}.txt").read_text().splitlines()
    keys = CASES if stage == "answers" else CHANGES
    result = {}
    for key, line in zip(keys, lines, strict=True):
        number, choice, rule, *letters = line.split(" | ")
        count = len(CASES[key]["rows"])
        assert number == key and rule, line
        assert choice == "-" or 1 <= int(choice) <= count, line
        if arm == "markdown":
            assert len(letters) == 1 and len(letters[0]) == count, line
            assert set(letters[0]) <= set("AR?"), line
        else:
            assert not letters, line
        result[key] = (None if choice == "-" else int(choice) - 1, rule, *letters)
    return result


def masks(letters):
    known = sum(1 << index for index, char in enumerate(letters) if char != "?")
    yes = sum(1 << index for index, char in enumerate(letters) if char == "A")
    return known, yes


def policies(letters):
    known, yes = masks(letters)
    return [value for value in range(2 ** len(letters)) if value & known == yes]


def lean(directory, *arguments):
    command = ["lean", "-s", "65536", *arguments]
    env = dict(os.environ, LEAN_PATH=str(directory))
    run = subprocess.run(command, env=env, cwd=ROOT.parent, text=True, capture_output=True)
    if run.returncode:
        raise RuntimeError(run.stdout + run.stderr)
    return run.stdout


def build(directory):
    for module in ["Spec.lean", "English.lean", "experiment/Check.lean"]:
        lean(directory, "-o", directory / Path(module).with_suffix(".olean").name, module)


def section(key, statement, rows, certified):
    size = len(rows)
    code = [
        f"namespace Case{key}",
        f"abbrev Row := Fin {size}",
        "abbrev input (_ : Row) := True",
    ]
    for name, bits in zip(CASES[key]["names"], zip(*rows, strict=True), strict=True):
        mask = int("".join(bits[::-1]), 2)
        code.append(f"abbrev {name} (row : Row) : Prop := Nat.testBit {mask} row.val = true")
    code.extend([
        f"abbrev rule (accepted : Row → Prop) : Prop := {statement}",
        f"abbrev allowed : Spec (Policy {size}) := fun policy => rule (fun row => accepts row policy)",
    ])
    if certified is None:
        code.append(f'#eval IO.println ((repr ("{key}", evaluate {size} allowed)).pretty 10000)')
    else:
        known, yes = masks(certified)
        code.append(f"example : ∀ policy, allowed policy ↔ (policy.val &&& {known}) = {yes} := by decide")
    code.append(f"end Case{key}")
    return "\n".join(code)


def execute(directory, arm, stage, submissions, certify=None):
    code = ["import Check"]
    if arm == "english":
        code.extend(["import English", "open scoped English"])
    code.extend([
        "open Experiment",
        "set_option autoImplicit false",
        "set_option warningAsError true",
        "set_option maxRecDepth 8192",
        "set_option maxHeartbeats 2000000",
    ])
    keys = PROBES if stage == "probes" else submissions
    for key in keys:
        rows = [PROBES[key]["bits"]] if stage == "probes" else CASES[key]["rows"]
        proof = certify[key] if certify is not None else None
        code.append(section(key, submissions[key][1], rows, proof))
    path = directory / f"{arm}-{stage}.lean"
    path.write_text("\n".join(code) + "\n")
    output = lean(directory, path)
    if certify is not None:
        return
    result = {}
    for line in output.splitlines():
        key, letters, models = ast.literal_eval(line)
        assert set(letters) <= set("AR?") and models == policies(letters), (key, letters, models)
        result[key] = letters
    assert result.keys() == keys.keys()
    execute(directory, arm, stage, submissions, result)
    return result


def compare(directory, stage):
    native = answers("native", stage)
    english = answers("english", stage)
    implications = {"014": ("isZero", "isNumber"), "039": ("barIsBar", "hasBar")}
    code = ["import English", "open scoped English", "set_option warningAsError true",
            "set_option autoImplicit false"]
    for key in native:
        names = [*CASES[key]["names"], "accepted"]
        claim = f"({native[key][1]}) ↔ ({english[key][1]})"
        premise = ""
        if key in implications:
            fact, consequence = implications[key]
            premise = f"(link : ∀ row, {fact} row → {consequence} row)"
            code.append(f"namespace Disagree{key}")
            for name in [*names, "input"]:
                value = "False" if name == consequence else "True"
                code.append(f"abbrev {name} (_ : Fin 1) := {value}")
            code.extend([f"example : ¬ ({claim}) := by decide", f"end Disagree{key}"])
        code.extend([
            f"namespace Agree{key}",
            f"variable {{Row : Type}} ({' '.join(names)} : Row → Prop)",
            "abbrev input (_ : Row) := True",
            f"example {premise} : {claim} := by",
            "  apply forall_congr'",
            "  intro row",
            "  grind",
            f"end Agree{key}",
        ])
    path = directory / f"compare-{stage}.lean"
    path.write_text("\n".join(code) + "\n")
    lean(directory, path)
    print(stage, "unconditional equivalences", len(native.keys() - implications.keys()),
          "conditional with counterexample", sorted(native.keys() & implications.keys()))
