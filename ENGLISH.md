# How far do six English forms go?

Consider a checkout where US orders ship free at $50 or with Plus membership.
Does a Plus member outside the US qualify?

```lean
Every (domestic and (atLeast 5000 or plus)) is free
Every ((domestic and atLeast 5000) or plus) is free
```

`Checkout.eligible` proves the first statement for every order.
`Checkout.wrongGrouping` refutes the second with an international Plus order
worth 8,000 cents. Lean rejects `(domestic and atLeast 5000 or plus)`.
Each pair of predicates needs its own parentheses.

## The entire grammar

Import `English` and use `open scoped English` where the words are needed.
The vocabulary consists of ordinary Lean predicates on the same kind of item.
Boolean tests work too. `atLeast 5000` takes an order and checks its subtotal
in cents. No grammar rule mentions orders, money or any other domain.

| Form | Meaning |
| --- | --- |
| `Every A is B` | `∀ item, A item → B item` |
| `Some A is B` | `∃ item, A item ∧ B item` |
| `No A is B` | `Every A is not B` |
| `(A and B)` | `fun item => A item ∧ B item` |
| `(A or B)` | `fun item => A item ∨ B item` |
| `not A` | `fun item => ¬ A item` |

The last three forms produce another predicate. They can be nested on either
side of `is`. The first three produce propositions. [English.lean](English.lean)
defines `No` entirely in terms of `Every` and `not`. `emptySubject`
proves why an `Every` rule alone gives no evidence that an item exists.

## What we counted

We translated 19 existing clauses by hand. The sample includes the three
refund clauses and the four delivery bullets at `shiqimei/spec.lean` revision
`1e0898b`. The other rows cover every `rule` in `demos/release` and
`demos/cancellation` and every `theorem` in `demos/delivery` from
`shiqimei/formspec` revision `9e235fd`. We counted each source clause once.
Examples, suggested premises, surrounding prose and derived results are excluded.

| Source | Direct | Verbose | Mixed | Where to check |
| --- | ---: | ---: | ---: | --- |
| Refund | 3 | 0 | 0 | `Returns.rules`, `Returns.agrees` |
| Repository delivery | 2 | 0 | 2 | `Delivery.agrees` |
| Free shipping | 3 | 2 | 1 | `Checkout.localOnly` through `Checkout.memberAtAnySubtotal` |
| Release | 4 | 0 | 0 | Four premises of `releaseConflict` |
| Cancellation | 2 | 0 | 0 | First two premises of `disputedPickup` |
| Total | 14 | 2 | 3 | [Lean examples and proofs](examples/ControlledEnglish.lean) |

**Direct** counts a condition expressible with the six forms given its
domain predicates and inputs. For delivery, these are verification coverage
and file inclusion for a candidate commit. **Verbose** counts two conditions
also expressible this way. Expanding equivalence and exclusive choice into
`and`, `or` and `not` repeats both tests. We prefer Lean's `↔` and `≠` here.
**Mixed** counts the two Git steps that share an ordered history and commit
ID, plus the shipping rule that needs a witness for each possible subtotal.
These use explicit Lean bindings. This small sample measures expressibility.
It gives no estimate of automatic translation accuracy or reader preference.

## What the proofs cover

- `Returns.faithful` transfers the refund contract to these sentences for
  every policy. `Every approved is (ordinary or defect)` reverses the
  direction of eligibility. It adds the disputed `OnlyListed` premise.
- `Delivery.agrees` proves the mixed reading matches `Agents.MayReport`.
  `Delivery.splitCommits` puts file A in one commit and file B in another.
  Every file was committed somewhere, yet neither commit contains both.
- The shipping proofs check a Lean implementation. The release and
  cancellation proofs derive conflicts from the translated premises.
  A warehouse confirmation is a separate fact from a missing carrier report.
  These proofs do not establish equivalence with the FormSpec runtime.

Humans still supply the predicates, units, witnesses and source interpretation.
Use ordinary Lean when the identity of a witness, an event order or a time
boundary would disappear into a new vocabulary word.

## Reproduce

```sh
out=$(mktemp -d)
mkdir -p "$out/examples"
export LEAN_PATH="$out"
lean -o "$out/Spec.olean" Spec.lean
lean -o "$out/English.olean" English.lean
lean -o "$out/AGENTS.olean" AGENTS.lean
lean -o "$out/examples/Refund.olean" examples/Refund.lean
lean examples/ControlledEnglish.lean
```

## Research notes

Tobias Kuhn's *A Survey and Classification of Controlled Natural Languages*
(2014) distinguishes precision, expressiveness, naturalness and simplicity.
We tested grouping and expressiveness separately. The University of Zurich's
*ACE 6.7 in a Nutshell* separates vocabulary, construction rules and
interpretation. Here Lean supplies the vocabulary types and checks the
resulting propositions. NASA's FRETish gives scope and timing their own
semantics (NTRS 20260003596, section 6). This experiment leaves both
visible in Lean.
