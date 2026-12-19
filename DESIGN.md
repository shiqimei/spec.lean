# Design

## Two goals

1. **Make implicit knowledge explicit.** Turn what people leave unsaid in natural
   language and what a model has learned in its parameters into knowledge we can
   compute with, compose, reason from, test, and prove claims about.
2. **Extend Lean 4 as little as possible.** Start with the question a person
   needs answered. Use the smallest Lean expression that answers it. Remove
   any machinery that contributes no new answer.

## What is a specification?

```lean
abbrev Spec (Model : Type) := Model → Prop
```

A model is one possible implementation, policy, or state of the world.
A specification selects the models that satisfy it. A claim is another
predicate on the same models. This lets us ask whether the rules force the
claim, exclude it, or leave it open.

For a source with clauses of type `Clause`, a reviewer supplies one meaning
per clause as a total function `Clause → Spec Model`. The model type and the
list of clauses are decisions about scope. The reviewer must compare those
decisions and each meaning with the original words.

`Faithful source written` requires the written specification to accept exactly
the models satisfying every source clause. The formalization in
[Spec.lean](Spec.lean) establishes three consequences.

- `unfaithful_iff` gives two ways to disprove fidelity. Exhibit an accepted
  model violating a particular clause, or a rejected model obeying them all.
- `Faithful.combine` lets us combine two faithful translations by conjunction.
  The combined rules may still conflict.
- `faithful_iff_same_answers` proves that fidelity is equivalent to preserving
  every verdict for every Lean proposition on the models. If a model is
  gained or lost, the question “is the model this particular one?” separates
  the specifications. Finding a useful business example can take more work.

## How Spec.lean specifies itself

Take review functions as the models. `Self rules claim` states their contract
without mentioning the implementation. A reviewer must withhold judgment
when no evidence is supplied. Given evidence, it must return an answer with
the following meaning.

| Answer | Obligation |
| --- | --- |
| `inconsistent` | No model satisfies the rules. |
| `required` | At least one model satisfies the rules and all such models satisfy the claim. |
| `forbidden` | At least one model satisfies the rules and all such models falsify the claim. |
| `undetermined` | Two satisfying models give opposite answers. |

`Evidence` certifies two facts. Can the claim hold in a satisfying model?
Can it fail in one? Each Boolean needs a proof in both directions. A negative
answer requires ruling out every witness. Stopping a search early gives no
such proof. Passing `none` to `check` records a pending review.

`complete` proves in classical logic that exactly one verdict applies to each
pair of rules and claim. Computation requires evidence. `Evidence.ofDecidable`
computes it when Lean has decision procedures for both existence questions.
A domain proof can supply it even when the models cannot be enumerated.

`check_iff` relates the executable result to its logical meaning.
`Faithful.check_iff` carries that result back to the supplied source clauses.
`self_iff` proves that the reviewers satisfying `Self` are exactly those equal
to `check` on every input. `self_review` then uses the same definition of
`required` to show that the contract admits a reviewer and forces this behavior.

These theorems concern the formal clauses and the reviewer. A missing source
clause, mistranslated premise, or inaccurate external input can change the
real decision while all proofs pass.

## What does the wording actually decide?

Suppose a model reads “refund verified defects through day 30” and rejects a
claim one second later. Ask it to state the missing premise. One candidate is
“the listed reasons are the only reasons to issue a refund.”

That sentence is now available for review. A model's answer can suggest a
premise. Only the policy owner can confirm it. We can do useful work before
that confirmation by proving exactly which decisions depend on it.

In [examples/Refund.lean](examples/Refund.lean), `source` states the three
rules separately. `Requirements` bounds the approvals between two executable
policies. `faithful` proves that these bounds capture exactly the source rules.
`OnlyListed` names the proposed restriction separately. The distinction lets
a reviewer ask two questions about the same request.

- Can two functions satisfy every rule and disagree here? `undetermined_iff`
  characterizes all such requests. `evidence` supplies the two witnesses.
- If we adopt the restriction, is there exactly one answer for every request?
  `with_only_listed` proves that the combined requirements hold precisely for
  functions equal to `listed`.

Both the ambiguity and its proposed resolution are checkable claims. The
proof of the second claim gives us no authority to adopt the restriction.

## Writing a specification

Use `Spec.lean` as the entry point. Keep the source wording close enough to
compare each clause with its formal statement. For a new requirement, a
person or an agent should be able to do the following.

1. **Name the inputs.** Give quantities units, define boundaries, and say who
   supplies each fact. Record choices that the source leaves open.
2. **State the obligations.** Write propositions about an arbitrary candidate.
   Keep inferred premises separate so they can be accepted or withdrawn.
3. **Compute and compare.** Supply an executable candidate. Try to construct a
   second one that still satisfies the obligations but changes a decision.
   Show the smallest concrete disagreement you can find.
4. **Derive and check.** Combine premises with ordinary Lean logic. Prove
   general claims and check specific boundary cases independently. A failed
   proof attempt leaves a question open until there is a proof or counterexample.
5. **Report the boundary.** Say which source clauses were formalized, which
   choices remain open, what the theorems establish, and what lies outside
   the model. A reviewer can then compare the result with the original request.

## When to add something

The core uses standard Lean. Structures describe inputs and bundles
of obligations. Functions compute. Propositions compose. Theorems carry the
evidence. The entire contract and its proofs run with `lean Spec.lean`.

Before adding syntax, an annotation, or a tool, show a real specification
where plain Lean obscures an important distinction or prevents a useful
check. Try a definition or theorem first. Keep the addition only if it makes
that distinction visible or that check possible.

The [controlled English experiment](ENGLISH.md) tests this criterion on
short policy statements. Its syntax is opt-in. The core, delivery rule and
refund policy remain independent references for comparison.
