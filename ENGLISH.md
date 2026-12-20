# How far can controlled English go?

## Which account?

Alice owns account A and Bob owns account B. Can either use the other's
account? Compare three requirements from the [relation examples](examples/Relations.lean).

```lean
Every user (owns Some account and uses Some account)
Every user (owns and uses) Some account
No user (uses and not owns) Some account
```

| What each user uses | Owns and uses, separately | Uses at least one of their own | Uses only their own |
| --- | --- | --- | --- |
| Their own account | Yes | Yes | Yes |
| Only the other account | Yes | No | No |
| Both accounts | Yes | Yes | No |
| Neither account | No | No | Yes |

In the first sentence each `Some` introduces a fresh choice. In the second,
one `Some` supplies the same account to both verbs. `sharedImpliesSeparate`
proves the implication for arbitrary users, accounts and relations.
`swappedAccess` disproves the converse. `Spec.check` evaluates both possible
assignments of the two accounts and returns `some .undetermined`.
`onlyOwned` proves the third sentence forbids every use of an unowned
account. `extraAccess` and `noAccess` show why each of the last two rules
can hold without the other.

Quantifier order matters too. `Every user owns Some account` allows the
account to depend on the user. `Some account serves Every user` fixes the
account first, with `serves` defined as the reverse of `owns`. `sharingOpen`
gives two ownership relations satisfying the first rule that disagree on
the second.

## The shared notation

Import `English` and use `open scoped English`. Supply nouns and properties
as Lean predicates, and verbs as binary relations. For example, `owns` can
have type `User → Account → Prop`. [English.lean](English.lean) contains
the entire extension. All sentences elaborate to ordinary Lean propositions.

| Form | Meaning |
| --- | --- |
| `Every A is B` | `∀ item, A item → B item` |
| `Some A is B` | `∃ item, A item ∧ B item` |
| `No A is B` | `Every A is not B` |
| `Q A B` | Short for `Q A is B` with `Q` drawn from `Every`, `Some`, `No` |
| `(A and B)`, `not A` | Conjunction and negation on the same item or the same pair of items |
| `(A or B)`, `(A if and only if B)` | Inclusive disjunction and equivalence on the same item |
| `verb Some B` | `fun item => ∃ obj, B obj ∧ verb item obj` |
| `verb Every B` | `fun item => ∀ obj, B obj → verb item obj` |
| `verb ExactlyOne B` | Exactly one object satisfies both `B` and `verb item` |

In the short form, put a multiword subject in parentheses. A quantified
verb produces a predicate, so it can appear inside another phrase.

```lean
Every order belongsTo ExactlyOne customer
No user owns Some (account and covers Every order)
Every subtotal appearsOn Some (plus and free)
```

`singleCustomer` proves that uniqueness includes existence and forbids
two distinct matching customers. `filteredCustomers` shows how adding
`active` to the filter can hide a second customer. `nested` checks the
scope of all three quantifiers against explicit Lean bindings. As with
any universal statement, `Every` allows an empty subject. See `emptySubject`.

## Can more nesting recover a shared object?

Consider two possible worlds. In both, each user owns the account with
their number. In one world they use that account. In the other they swap.
There are no names or properties distinguishing the two accounts.

`Separate.Built` in the [proofs](examples/Relations.lean) describes a
restricted family of predicates. Start with constant unary facts, combine
results with any propositional operation, and follow one verb at a time
using `Some`, `Every` or `ExactlyOne`. Each verb maps each subject to one
object in each world. The mapping can change between worlds.
`Separate.separateActions` checks that the two independent account
conditions belong to this family.

`Separate.uniform` proves by induction that every predicate built this way
has the same truth value on both items in both worlds. Consequently,
`Separate.needsSharedObject` rules out every sentence computed from two
such predicates as a definition of `sameAccount`. This explains the extra
line for `and` on two verbs. It compares the verbs **before** quantifying
their object. The proof concerns this restricted vocabulary and construction
order. A named account or another distinguishing fact changes the experiment.

For a longer path, suppose a user uses a token that unlocks an account.
How do we require that account to be theirs?

```lean
Every user (owns and via uses unlocks) Some account
```

`via` is a three-line Lean function in the example. It composes two
relations through an intermediate object. `throughToken` proves the exact
reading with distinct types for users, tokens and accounts. `swappedTokens`
shows how a nested sentence can lose the connection to the original owner.

## Grouping and scope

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

Negating a whole phrase also differs from negating just the verb.
`No user owns Some account` rules out ownership. `Every user (not owns) Some account`
requires each user to have at least one account they do not own.

## What does “before” require?

For a request from the repository owner, the delivery example asks for
one successful sequence.

```lean
Some commitId is (changesVerified before committed before pushed before confirmed) history
```

`before` is local to [the delivery example](examples/ControlledEnglish.lean).
It splits a history into consecutive segments and passes the same key to
both predicates. Verification covers every completed revision in the first
segment. The next segments must contain a commit covering all task files,
a push of that ID to the specified upstream and an observation containing
that ID. Other events may intervene. `reversed` and `wrongCommit` reject
two invalid histories. `retry` allows an earlier push followed by a valid
sequence.

`Delivery.agrees` proves equivalence in both directions with the independent
`Agents.MayReport` for every task and history. The owner condition, file
versions, branch, upstream and meaning of a remote observation remain
explicit in Lean. Requiring every commit in the history to follow the
checks would also constrain unrelated commits.

## What we counted

We translated 19 existing clauses by hand. The sample includes the three
refund clauses and the four delivery bullets at `shiqimei/spec.lean` revision
`1e0898b`. The other rows cover every `rule` in `demos/release` and
`demos/cancellation` and every `theorem` in `demos/delivery` from
`shiqimei/formspec` revision `9e235fd`. We counted each source clause once.
Examples, suggested premises, surrounding prose and derived results are excluded.

| Source | Shared notation | Also needs event order | Where to check |
| --- | ---: | ---: | --- |
| Refund | 3 | 0 | `Returns.rules`, `Returns.agrees` |
| Repository delivery | 2 | 2 | `Delivery.allowed`, `Delivery.agrees` |
| Free shipping | 6 | 0 | `Checkout.localOnly` through `Checkout.subtotalMeaning` |
| Release | 4 | 0 | Four premises of `releaseConflict` |
| Cancellation | 2 | 0 | First two premises of `disputedPickup` |
| Total | 17 | 2 | [Lean examples and proofs](examples/ControlledEnglish.lean) |

The first experiment at `ecb73e5` counted 14 direct clauses, two that
repeated tests and three that needed explicit bindings. All three gains
come from shipping. `if and only if` removes the repeated tests in
`nonmember` and `decisive`. `appearsOn Some` lets the qualifying order
vary with the subtotal. `decisiveMeaning` and `subtotalMeaning` check the
readings against Boolean inequality and explicit quantifiers respectively.

The count assumes the same domain vocabulary and inputs. Verification
coverage and file inclusion are direct given candidate checks and files.
Push and confirmation also depend on the ordered history. The new account
and token examples are outside the sample.

## What the proofs cover

- `Returns.faithful` transfers the refund contract to these sentences for
  every policy. `Every approved is (ordinary or defect)` reverses the
  direction of eligibility. It adds the disputed `OnlyListed` premise.
- `Delivery.splitCommits` puts file A in one commit and file B in another.
  Every file was committed somewhere, yet neither commit contains both.
- The shipping proofs check a Lean implementation. The release and
  cancellation proofs derive conflicts from the translated premises.
  A warehouse confirmation is a separate fact from a missing carrier report.
  These proofs do not establish equivalence with the FormSpec runtime.

Humans still supply the predicates, units and source interpretation.
The sample gives no estimate of automatic translation accuracy, reader
preference or coverage of unrestricted English. When a sentence needs a
new notion of time or identity, write the missing relation in Lean and
check its meaning against an independent statement.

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
lean examples/Relations.lean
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
