# Design

## Two goals

1. **Make implicit knowledge explicit.** Turn what people leave unsaid in natural
   language and what a model has learned in its parameters into knowledge we can
   compute with, compose, reason from, test, and prove claims about.
2. **Extend Lean 4 as little as possible.** Start with the question a person
   needs answered. Use the smallest Lean expression that answers it. Remove
   any machinery that contributes no new answer.

## What does the wording actually decide?

Suppose a model reads “refund verified defects through day 30” and rejects a
claim one second later. Ask it to state the missing premise. One candidate is
“the listed reasons are the only reasons to issue a refund.”

That sentence is now available for review. A model's answer can suggest a
premise. Only the policy owner can confirm it. We can do useful work before
that confirmation by proving exactly which decisions depend on it.

In [Spec.lean](Spec.lean), `Requirements` describes every decision function
that satisfies the three stated rules. `OnlyListed` names the proposed
restriction separately. The distinction lets a reviewer ask two questions
about the same request.

- Can two functions satisfy every rule and disagree here? `undetermined_iff`
  characterizes all such requests and supplies two functions as witnesses.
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

The current extension to Lean is zero. Structures describe inputs and bundles
of obligations. Functions compute. Propositions compose. Theorems carry the
evidence. One file runs with `lean Spec.lean`.

Before adding syntax, an annotation, or a tool, show a real specification
where plain Lean obscures an important distinction or prevents a useful
check. Try a definition or theorem first. Keep the addition only if it makes
that distinction visible or that check possible.
