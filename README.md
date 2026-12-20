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

## Which account does each user use?

```lean
Every user (owns Some account and uses Some account)
Every user (owns and uses) Some account
No user (uses and not owns) Some account
```

The first rule allows two users to swap accounts. The second requires each
user to use at least one account they own. They could still use someone
else's account too. The third rule forbids that, even if a user owns nothing.

[Run the counterexamples](examples/Relations.lean) with the optional
[English notation](English.lean). `Spec.check` returns `some .undetermined`
when asked whether the first rule forces the second.

```sh
out=$(mktemp -d)
lean -o "$out/Spec.olean" Spec.lean
lean -o "$out/English.olean" English.lean
LEAN_PATH="$out" lean examples/Relations.lean
```

The [controlled English experiment](ENGLISH.md) revisits 19 requirements
from five domains. Seventeen use the shared notation with domain predicates.
Two Git steps also need a definition of event order. Lean checks the
[delivery rule](examples/ControlledEnglish.lean) against `Agents.MayReport`
for every task and history.

In a [three-way comparison on 100 fresh validation rules](experiment/README.md),
Markdown, native Lean and controlled English tied on all sampled decisions.
Lean proved that 98 pairs of formal rules agree for arbitrary predicates.
The other two exposed assumptions about how the input facts relate.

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

## May the agent report completion?

[AGENTS.md](AGENTS.md) is the source. [AGENTS.lean](AGENTS.lean) states its
delivery rule as one predicate, `MayReport task history`. The history ends
immediately before the proposed report.

For an owner request, every completed revision needs a successful check
before the commit. The commit must include every task file, identified by
path and content version. The same commit ID must travel from the current
branch to its upstream and be reachable there when checked. A later remote
tip is fine. Other requests fall outside this rule.

`verification_required` proves that missing even one revision rules out
reporting, even if all four kinds of event occurred. Lean checks this
implication. Reviewers check the interpretation of the English and the
accuracy of the supplied events.

```sh
out=$(mktemp -d)
lean -o "$out/Spec.olean" Spec.lean
LEAN_PATH="$out" lean AGENTS.lean
```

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
