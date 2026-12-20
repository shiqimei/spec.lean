# Does controlled English help an agent write requirements?

**Keep native Lean as the default.** In this trial all three authors got
every sampled decision right. Controlled English shortened every one-way
rule, but only six of the 50 exhaustive rules. There was no measured gain
in detecting missing conditions, interpreting revisions or reading rules.
We found no reason here to extend the notation.

## What happens at 3.5?

Requirement 054 requires acceptance for nonnumbers and for numbers at
most 3. These are the three actual submissions, with the author's
nomination and answer letters removed.

```text
Accept whenever isNumber is false or aboveThree is false.
```

```lean
∀ row, (¬ isNumber row ∨ ¬ aboveThree row) → accepted row
Every (not isNumber or not aboveThree) is accepted
```

| Input | 2.6 | 3.0 | 3.5 | "x" |
| --- | --- | --- | --- | --- |
| Original rule | Accept | Accept | Open | Accept |
| Revised rule with a strict upper bound | Accept | Open | Open | Accept |

All three authors nominated 3.5. A validator accepting all four inputs and
one rejecting only 3.5 both meet the original requirement. Changing the bound
also leaves 3.0 open. Rejecting it would require a further decision from the
owner. The upstream schema does make a decision. We deliberately withheld
that direction in this requirement.

## Results

| Measure | Markdown | Native Lean | Controlled English |
| --- | ---: | ---: | ---: |
| Exhaustive rules correct | 50/50 | 50/50 | 50/50 |
| Weakened rules correct | 50/50 | 50/50 | 50/50 |
| Correct distinct decisions | 372/372 | 372/372 | 372/372 |
| Correct gap nominations | 50/50 | 50/50 | 50/50 |
| False alarms on controls | 0/50 | 0/50 | 0/50 |
| Unsupported decisions on open rows | 0/88 | 0/88 | 0/88 |
| Lost obligations on constrained rows | 0/284 | 0/284 | 0/284 |
| Valid pairs of opposing policies | 50/50 | 50/50 | 50/50 |
| Revisions correct | 20/20 | 20/20 | 20/20 |
| Unchanged decisions preserved | 61/61 | 61/61 | 61/61 |
| Fresh agent reading new inputs | 20/20 | 20/20 | 20/20 |
| Executed on the same new inputs | — | 20/20 | 20/20 |
| Human review time | Unmeasured | Unmeasured | Unmeasured |
| Median characters per rule | 58 | 57 | 63.5 |
| Characters in 50 one-way rules | 3,323 | 3,370 | 2,933 |
| Characters in 50 exhaustive rules | 3,303 | 3,258 | 3,804 |
| Total character edits over 20 revisions | 422 | 319 | 352 |

All 200 original and 40 revised formal submissions compiled on the first
attempt. No participant received a repair prompt. Every controlled English
rule used the frozen `Every` notation. Each pair of arms tied on every
original rule. This ceiling leaves the experiment unable to measure small
accuracy differences. It provides no evidence that the three methods have
equal error rates on harder tasks.

The one-way sentences omit repeated variable names. The exhaustive sentences
usually add `Every input is` and `if and only if`. This breakdown by
direction is exploratory. Character counts include spaces and count each
Lean symbol as one Unicode code point. Edit distance is Levenshtein distance
between rule texts. Both measures exclude answer letters, nominations,
vocabulary, shared infrastructure and proof code. Neither measures time.

## What the sample hid

After scoring, we checked whether the two formal submissions still agree
when all inputs and predicates vary. This additional analysis was outside
the [original protocol](PROTOCOL.md). Lean proved equivalence for 98 of
100 original pairs and 19 of 20 revised pairs with no domain assumptions.
The remaining proofs use one implication each.

| Rule | Sufficient fact relationship | What happens without it |
| --- | --- | --- |
| 014 | `isZero row → isNumber row` | A flagged zero classified as nonnumeric passes only the English version. |
| 039, original and revised | `barIsBar row → hasBar row` | A matching value on an absent key can pass only the English version. |

For each exception Lean also checks a one-row counterexample to unconditional
equivalence. These rows contain contradictory JSON facts. Both implications
are reasonable for the intended vocabulary. The proof makes the dependency
visible to someone replacing the fact extractor. Agreement between authors
does not establish that either captured the owner's intent.

## Experimental boundaries

- We used 100 previously unused groups across 29 files in the public
  [JSON Schema Test Suite](https://github.com/json-schema-org/JSON-Schema-Test-Suite/tree/b529d5fbf5e200f4723c3a7f895ca1e8aeb07572/validation/tests).
  The 517 labeled tests collapse to 372 distinct fact vectors within groups.
  Repeating decisions for equivalent inputs yields 517/517 for each arm
  against the **exposed** requirements. Only the 264 tests in the exhaustive
  controls use the original binary oracle unchanged. See [NOTICE](NOTICE).
- We supplied hand-written English conditions and Boolean observations.
  Some observations already encode substantial work, such as checking deep
  JSON equality. Each author saw a representative JSON value per vector.
  The authors did not see source schemas, labels, changes or the new inputs
  during the first pass. All 50 omissions were injected by removing one
  direction of an equivalence. No defect in the upstream suite is implied.
- Three fresh agent sessions used the same model setting and [task](TASK.md).
  Each submitted one arm, then revised its own rules. Three other sessions
  read the original rule texts on new inputs without seeing the requirements
  or author answers. Isolation was by instruction. One author and one reader
  per arm leave individual variation uncontrolled.
- Markdown decisions came from the author's answer letters. The scorer
  checks pairs against those letters and the exposed requirements. It cannot
  establish that the prose entails the letters. The reading task gives a
  separate check on 20 examples. The original responses are retained under
  [responses](responses).
- Both formal arms share [the evaluator](Check.lean). A policy assigns one
  Boolean to each distinct row. `Spec.check` classifies each decision.
  The runner enumerates policies and generates a Lean proof with `by decide`
  that the reported letters describe exactly the allowed policy set. A
  nomination succeeds when choosing opposite values on open rows yields
  two permitted policies that disagree there. These proofs cover the supplied
  model. They do not verify the fact table or the English source translation.

We would test the cost of extracting predicates from unedited product
requests before considering more syntax. Requests involving time, shared
objects or conflicting clauses would exercise capabilities this sample
leaves untouched.

## Replay

Run from the repository root with Python 3.12 and the pinned Lean toolchain.
The replay uses the recorded answers and needs no model calls or network
once the toolchain is installed.

```sh
export PATH="$HOME/.elan/bin:$PATH"
python3 -B experiment/run.py | diff -u experiment/results.txt -
python3 -B experiment/corpus.py
python3 -B experiment/review.py english --pack
```

The first command checks the [recorded results](results.txt), including
the additional equivalence proofs. The next two print the shared writer
input and one reader packet. A fresh agent run can produce different text.
For the revision round give each writer only columns one and three of
`changes.tsv` along with their own previous materials.

For a timed human session, use a fresh reader who has not seen the answers.
Assign one arm per reader to avoid practice on the same 20 questions.
Substitute `markdown` or `native` for `english` to select the other arms.
The timer records seconds from displaying each question to a valid reply.
Keep the resulting file private.

```sh
python3 -B experiment/review.py english > /tmp/reader-english.tsv
```

To compare the offline fixture with a fresh extraction from upstream, run

```sh
data=$(mktemp -d)
revision=b529d5fbf5e200f4723c3a7f895ca1e8aeb07572
curl -fsSL "https://codeload.github.com/json-schema-org/JSON-Schema-Test-Suite/tar.gz/$revision" |
  tar -xz --strip-components=1 -C "$data" --wildcards '*/validation/tests/*.json'
python3 -B experiment/corpus.py "$data/validation/tests" | cmp experiment/upstream.jsonl -
```
