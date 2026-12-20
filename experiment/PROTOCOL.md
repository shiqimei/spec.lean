# Protocol fixed before participant runs

The comparison tests the marginal value of a notation once the domain
predicates are available. Freeze `Spec.lean` and `English.lean` at `8973ad6`.
Use three fresh sessions of the same agent, one per arm. Give each only
[the task](TASK.md) and the output of `python3 experiment/corpus.py`.
Keep separate answer files. No access to answers, the source schemas,
other submissions, changes or probes. This isolation is by instruction.
Allow one repair round for parser, type or formatting failures only.
Retain first attempts if repaired. Score unresolved errors as failures.

## Sample

Use 100 groups from `validation/tests` at the pinned JSON Schema Test Suite
revision in `corpus.py`. [The manifest](cases.tsv) identifies files and
zero-based group indices. Choose groups with at least three tests, positive
and negative examples, and modern semantics. Favor variety across validation
keywords. Omit formats, remote references, most repetitive equality variants
and annotation-tracking cases. This is a purposive sample. No example from
the previous 19-clause exercise is reused.

Write the condition and Boolean facts by hand. In upstream order, each bit
in a column describes one test. Group identical fact vectors within a rule
and show one representative per vector. Check that their labels agree.
Use the upstream labels directly as the exhaustive oracle. Sort the rule IDs
by SHA-256 of `policy-` followed by their unpadded number. Keep the first 50
exhaustive. For the next 25 state sufficiency only, making every negative
case open. For the last 25 state necessity only, making every positive case
open. Vary wording by ID. These gaps are experimental interventions.

## Outcomes

- Primary outcome is exact agreement on **all** distinct rows per rule.
  Report exhaustive and weakened groups separately, plus matched wins and
  losses. Expand representative answers to the 517 tests for a secondary
  count. Never score the omitted direction as binding.
- Record a missed gap when no genuinely open row is nominated in a weakened
  group. Count false nominations on exhaustive controls. Count each forced
  decision on an open row as an unsupported assumption. Count each open
  answer on a constrained row as a lost obligation.
- Treat Markdown decision letters as the author's interpretation. For Lean
  evaluate every policy over the distinct rows with the same model and
  `Spec.check`. For each nomination, construct two policies by taking
  opposite decisions on open rows. Require both to be permitted by the
  submission and the exposed oracle and to disagree at the nominated row.
  Record this separately from correct nominations.
- Give the same authors the [20 edits](changes.tsv) after their first
  submissions are locked. Withhold expected answers. Report changed rules
  correct, preservation of previously correct decisions on unchanged rows,
  and edit distance in rule characters. Count only field three, including
  spaces, for size and edit distance.
- Have three new agents read the original rules without the requirements,
  examples, nominations or answer letters. Each predicts one decision for
  each of [20 new inputs](probes.tsv) using only its arm. Compare with
  manually assigned labels. Report formal execution on these inputs
  separately. Human review time requires actual human readers and remains
  unmeasured until a timed session. Keep it separate from agent accuracy.

The sample tests pointwise Boolean composition on supplied facts. It cannot
establish the cost of inventing a vocabulary or translating arbitrary prose.
The examples and labels were withheld from the participants as specified
above, but the underlying public corpus may have appeared in training data.
One author per arm confounds author variation and notation effects.
