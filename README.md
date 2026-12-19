# Spec.lean

Write requirements in Lean 4 and prove where they leave room for disagreement.
[Spec.lean](Spec.lean) specifies its own review function and proves that the
contract determines its behavior on every input. [DESIGN.md](DESIGN.md)
explains the definitions and proof boundaries.

With Elan on your path, check the entire core from the repository root.
`lean-toolchain` selects Lean 4.37.0. No external packages are required.

```sh
lean Spec.lean
```

## Ask a question

`Spec Model` is a predicate on possible models. For example, let the model
be a Boolean decision. If both decisions are allowed, must it be `true`?
This expression runs after the definitions in `Spec.lean`.

```lean
#eval Spec.check (some (Spec.Evidence.ofDecidable
  (fun _ : Bool => True) (fun decision => decision = true)))
```

The result is `some (Spec.Verdict.undetermined)`. Both answers are possible.
If the rules contradict one another, the result is `some .inconsistent`.
If the reviewer has no evidence, the result is `none`.

`Spec.Self` states what a reviewer must do. `Spec.self_iff` proves that
`Spec.check` is the unique function satisfying it. `Spec.self_review` applies
the review semantics to that claim about the reviewer itself.

## Bootstrap AGENTS.md

[AGENTS.lean](AGENTS.lean) uses `Spec.check` to answer a question about this
repository. May the agent report completion? The same ordered steps generate
the delivery checklist in [AGENTS.md](AGENTS.md).

```sh
out=$(mktemp -d)
lean -o "$out/Spec.olean" Spec.lean
LEAN_PATH="$out" lean --run AGENTS.lean --write
LEAN_PATH="$out" lean --run AGENTS.lean --check
```

`--write` works even when `AGENTS.md` is absent. CI runs `--check` to compare
the committed file byte for byte with the generated Markdown.

For one task revision, record successful steps for the same commit and
upstream. A push without subsequent confirmation gives `forbidden`. Once
all steps occur in order, `undetermined` means the agent may report now or
wait. Retries are allowed.

`permitted_iff_checklist` proves this judgment agrees with the checklist
read back from the generated bullets for every such history. The proof
assumes accurate events and the reviewed English wording for each step.
CI checks the document. It does not observe the agent's Git operations.

## Should we refund a verified defect one second after day 30?

The [refund example](examples/Refund.lean) starts from three requirements.

| Source wording | Lean obligation |
| --- | --- |
| Never refund the same purchase twice. | `source .noRepeat` |
| For a first refund, approve unopened items outside final sale through day 14. | `source .ordinaryReturn` |
| For a first refund, approve verified defects through day 30, even on opened or final-sale items. | `source .defectReturn` |

Build the core in a temporary directory and run the example.

```sh
out=$(mktemp -d)
lean -o "$out/Spec.olean" Spec.lean
LEAN_PATH="$out" lean examples/Refund.lean
```

```text
some (Spec.Verdict.undetermined)
some (Spec.Verdict.forbidden)
```

The first result uses just the three clauses. At 2,592,001 seconds, `listed`
rejects the request and `anyFirst` approves it. Both policies satisfy all
three clauses. The second result adds a proposed premise, `OnlyListed`,
which requires every approval to have a listed reason.

## What Lean proves

| Theorem | Result |
| --- | --- |
| `faithful` | The allowed policies are exactly those bounded by `listed` and `anyFirst` on every request. |
| `listed_meets` and `anyFirst_meets` | Both policies satisfy all three rules for every request. |
| `undetermined_iff` and `late_under_source` | Disagreement is possible exactly on first requests meeting neither condition, including the late request. |
| `missing_defect` | Omitting the defect clause admits an implementation that denies a qualifying refund. |
| `restriction_adds_a_rule` and `restricted_faithful` | The restricted policy excludes a valid model of the original clauses and faithfully represents the explicitly extended clauses. |
| `with_only_listed` | Adding the premise that every approval needs a listed reason uniquely determines the decision for every request. |

**Open decision for the policy owner** — Are the listed reasons exhaustive?
`OnlyListed` is a proposed answer. You can check both the original rules and
the stronger policy without adopting that premise.

The model counts whole seconds from delivery to submission, uses 86,400 seconds
per day, and includes both deadlines. It takes the prior refund and inspection
flags as inputs. The proofs cover the decision given those facts. They leave
the ledger, inspection process, and concurrent payouts outside the model.

## Try breaking it

In `examples/Refund.lean`, change `≤ days 30` to `< days 30` in `def defect`
and rerun the example. The proof of `faithful` and the independent example
at exactly 2,592,000 seconds fail. The source clause still includes the deadline.
