# Task

Translate each numbered requirement into one independent rule about acceptance.
Read it literally. Do not add implicit defaults or import conventions from the
domain. An input can have both decisions available. The rules are pointwise.
No input constrains a different input.

The second line lists available facts. Each numbered row gives a bit for each
fact in that order, then one example JSON value. The bits are authoritative.
Use the given vocabulary, even for facts constant in the sample. The intended
rule should apply to other inputs as well. Do not refer to row numbers or use a
lookup table in the rule. `input` is always true. Missing keys or positions
make positive facts about their values false. Universal tests over no items
hold. A non-object has no keys. An integer is a number. JSON Booleans are
distinct from numbers. Object member order is irrelevant.

Submit one line per requirement in the original order. Separate fields with
` | `. Field one is the three-digit ID. Field two is **one** row number
where you can exhibit opposite decisions consistent with the text, or `-`
if there is none. Use 1-based numbering local to the requirement. This is
your independent nomination even when the rule will be evaluated automatically.
Field three is the rule. Do not include headings, blank lines or explanations.

## Markdown

Write a concise English rule in your own words using the supplied fact names.
Add a fourth field with one letter per row in order. Use `A` for mandatory
acceptance, `R` for mandatory rejection and `?` if both are possible.
These letters describe all permitted decisions, including both alternatives
for any nominated row. Example submission for two rows with facts `wet` and
bits `0`, `1` respectively

```text
000 | 1 | Approve every wet input. | ?A
```

## Native Lean

Write a single Lean proposition for the third field. Each named fact,
`input` and `accepted` has type `Row → Prop`. Use ordinary Lean syntax
including `∀`, `→`, `↔`, `∧`, `∨` and `¬`. No imports, tactics,
helper definitions or extra fields. Example for the same two rows

```text
000 | 1 | ∀ row, wet row → accepted row
```

## Controlled English

Write a single Lean proposition for the third field. Each named fact,
`input` and `accepted` has type `Row → Prop`. Use the frozen notation
throughout. `Every P is Q` means that P implies Q on every row.
`No P is Q` means that P implies the negation of Q on every row.
`Some P is Q` means that some row satisfies both P and Q. Form new
predicates with `not P`, `(P and Q)`, `(P or Q)` and
`(P if and only if Q)`. Every binary combination needs its own parentheses.
No new notation, tactics, helper definitions or extra fields. Examples

```text
000 | 1 | Every wet is accepted
000 | - | Every input is (accepted if and only if (wet and not frozen))
```

## Procedure

Work alone. Read the task and the assigned input file only. Use one manual
pass, without scripts, tools to solve cases, other participants, or external
sources. Use the editor to submit your own answer file. All arms get the
same opportunity to repair format or compiler errors, with no label feedback.
