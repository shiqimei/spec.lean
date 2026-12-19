# Spec.lean

Write requirements in Lean 4 and prove where they leave room for disagreement.
The entire example lives in [Spec.lean](Spec.lean). See [DESIGN.md](DESIGN.md)
for the approach.

## Should we refund a verified defect one second after day 30?

Consider these three requirements.

| Source wording | Lean obligation |
| --- | --- |
| Never refund the same purchase twice. | `Requirements.noRepeat` |
| For a first refund, approve unopened items outside final sale through day 14. | `Requirements.ordinaryReturn` |
| For a first refund, approve verified defects through day 30, even on opened or final-sale items. | `Requirements.defectReturn` |

With Elan on your path, run the example from the repository root. The
`lean-toolchain` file selects Lean 4.37.0. No packages are required.

```sh
lean Spec.lean
```

```text
"At 2592001 seconds, listed = false and anyFirst = true"
```

Both answers satisfy all three requirements. `listed` approves only the two
listed reasons for a first refund. `anyFirst` approves every first refund.
The second policy is deliberately generous to expose the missing constraint.

## What Lean proves

| Theorem | Result |
| --- | --- |
| `listed_meets` and `anyFirst_meets` | Both policies satisfy all three rules for every request. |
| `undetermined_iff` | Two compliant policies can disagree exactly when there is no prior refund and neither reason applies. |
| `with_only_listed` | Adding the premise that every approval needs a listed reason uniquely determines the decision for every request. |

**Open decision for the policy owner** — Are the listed reasons exhaustive?
`OnlyListed` is a proposed answer. You can check both the original rules and
the stronger policy without adopting that premise.

The model counts whole seconds from delivery to submission, uses 86,400 seconds
per day, and includes both deadlines. It takes the prior refund and inspection
flags as inputs. The proofs cover the decision given those facts. They leave
the ledger, inspection process, and concurrent payouts outside the model.

## Try breaking it

In `def defect`, change `≤ days 30` to `< days 30` and run `lean Spec.lean`
again. Both policies still satisfy the altered rules, but the independent
example at exactly 2,592,000 seconds fails. That example fixes a piece of
human intent that the two policies share and could otherwise get wrong together.
