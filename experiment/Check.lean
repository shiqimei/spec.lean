import Spec

set_option autoImplicit false
set_option warningAsError true

namespace Experiment

abbrev Policy (size : Nat) := Fin (2 ^ size)

variable {size : Nat}

abbrev accepts (row : Fin size) (policy : Policy size) : Prop :=
  policy.val.testBit row.val = true

abbrev review (rules : Spec (Policy size)) [DecidablePred rules] (row : Fin size) :=
  Spec.check (some (Spec.Evidence.ofDecidable rules (accepts row)))

theorem review_iff (rules : Spec (Policy size)) [DecidablePred rules] (row : Fin size)
    (answer : Spec.Verdict) :
    review rules row = some answer ↔ Spec.Meaning rules (accepts row) answer :=
  Spec.check_iff _ _

def evaluate (size : Nat) (rules : Spec (Policy size)) [DecidablePred rules] :
    String × List Nat :=
  let letters := (List.finRange size).map fun row =>
    match review rules row with
    | some .required => 'A'
    | some .forbidden => 'R'
    | some .undetermined => '?'
    | some .inconsistent => '!'
    | none => '-'
  let policies := (List.finRange (2 ^ size)).filter fun policy => decide (rules policy)
  (String.ofList letters, policies.map Fin.val)

end Experiment
