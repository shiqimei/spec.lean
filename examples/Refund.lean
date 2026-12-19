import Spec

set_option warningAsError true
set_option autoImplicit false

namespace Refund

structure Request where
  ageSeconds : Nat
  opened : Bool
  finalSale : Bool
  verifiedDefect : Bool
  alreadyRefunded : Bool

abbrev Policy := Request → Bool

inductive Clause where
  | noRepeat
  | ordinaryReturn
  | defectReturn

def source : Clause → Spec Policy
  | .noRepeat => fun approve => ∀ request,
      request.alreadyRefunded = true → approve request = false
  | .ordinaryReturn => fun approve => ∀ request,
      request.alreadyRefunded = false → request.opened = false → request.finalSale = false →
      request.ageSeconds ≤ 1209600 → approve request = true
  | .defectReturn => fun approve => ∀ request,
      request.alreadyRefunded = false → request.verifiedDefect = true →
      request.ageSeconds ≤ 2592000 → approve request = true

def days (count : Nat) : Nat := count * 86400

def ordinary (request : Request) : Bool :=
  !request.opened && !request.finalSale && decide (request.ageSeconds ≤ days 14)

def defect (request : Request) : Bool :=
  request.verifiedDefect && decide (request.ageSeconds ≤ days 30)

def listed (request : Request) : Bool :=
  !request.alreadyRefunded && (ordinary request || defect request)

def anyFirst (request : Request) : Bool :=
  !request.alreadyRefunded

def Requirements : Spec Policy := fun approve => ∀ request,
  (listed request = true → approve request = true) ∧
  (approve request = true → anyFirst request = true)

theorem faithful : Spec.Faithful source Requirements := by
  intro approve
  constructor
  · intro bounds clause
    cases clause with
    | noRepeat =>
      intro request paid
      have upper := (bounds request).2
      simpa [anyFirst, paid] using upper
    | ordinaryReturn =>
      intro request unpaid unopened regular timely
      apply (bounds request).1
      simp [listed, ordinary, days, unpaid, unopened, regular, timely]
    | defectReturn =>
      intro request unpaid verified timely
      apply (bounds request).1
      simp [listed, defect, days, unpaid, verified, timely]
  · intro obligations request
    have once := obligations .noRepeat request
    have regular := obligations .ordinaryReturn request
    have faulty := obligations .defectReturn request
    simp [listed, ordinary, defect, anyFirst, days]
    grind

theorem listed_first (request : Request) : listed request = true → anyFirst request = true := by
  simp [listed, anyFirst]
  exact fun unpaid _ => unpaid

theorem listed_meets : Requirements listed :=
  fun request => ⟨id, listed_first request⟩

theorem anyFirst_meets : Requirements anyFirst :=
  fun request => ⟨listed_first request, id⟩

def Approved (request : Request) : Spec Policy := fun approve => approve request = true

def evidence (request : Request) : Spec.Evidence Requirements (Approved request) where
  canHold := anyFirst request
  canFail := !listed request
  holds_iff := ⟨fun yes => ⟨anyFirst, anyFirst_meets, yes⟩,
    fun ⟨_, rules, yes⟩ => (rules request).2 yes⟩
  fails_iff := by
    rw [Bool.not_eq_true', Bool.eq_false_iff]
    exact ⟨fun no => ⟨listed, listed_meets, no⟩,
      fun ⟨_, rules, no⟩ eligible => no ((rules request).1 eligible)⟩

def Undetermined (request : Request) : Prop :=
  Spec.Meaning Requirements (Approved request) .undetermined

theorem undetermined_iff (request : Request) :
    Undetermined request ↔
      request.alreadyRefunded = false ∧ ordinary request = false ∧ defect request = false := by
  unfold Undetermined Spec.Meaning
  rw [← (evidence request).holds_iff, ← (evidence request).fails_iff]
  simp [evidence, anyFirst, listed]
  grind

def OnlyListed (approve : Policy) : Prop :=
  ∀ request, approve request = true → ordinary request = true ∨ defect request = true

theorem with_only_listed (approve : Policy) :
    Requirements approve ∧ OnlyListed approve ↔ approve = listed := by
  constructor
  · rintro ⟨rules, only⟩
    funext request
    apply Bool.eq_iff_iff.mpr
    refine ⟨fun yes => ?_, (rules request).1⟩
    simpa [listed, anyFirst] using And.intro ((rules request).2 yes) (only request yes)
  · rintro rfl
    refine ⟨listed_meets, ?_⟩
    intro request accepted
    simp [listed] at accepted
    exact accepted.2

def Restricted : Spec Policy := fun approve => Requirements approve ∧ OnlyListed approve

theorem restricted_faithful :
    Spec.Faithful (Sum.elim source (fun _ : Unit => OnlyListed)) Restricted := by
  have extra : Spec.Faithful (fun _ : Unit => OnlyListed) OnlyListed :=
    fun _ => ⟨fun premise _ => premise, fun all => all ()⟩
  exact faithful.combine extra

def restrictedEvidence (request : Request) : Spec.Evidence Restricted (Approved request) where
  canHold := listed request
  canFail := !listed request
  holds_iff := by simp [Spec.Possible, Restricted, with_only_listed, Approved]
  fails_iff := by simp [Spec.Possible, Restricted, with_only_listed, Approved]

def atOrdinaryDeadline : Request :=
  { ageSeconds := 1209600, opened := false, finalSale := false,
    verifiedDefect := false, alreadyRefunded := false }

example : listed atOrdinaryDeadline = true := by decide
example : listed { atOrdinaryDeadline with ageSeconds := 1209601 } = false := by decide
example : listed { atOrdinaryDeadline with opened := true } = false := by decide
example : listed { atOrdinaryDeadline with finalSale := true } = false := by decide

def atDefectDeadline : Request :=
  { ageSeconds := 2592000, opened := true, finalSale := true,
    verifiedDefect := true, alreadyRefunded := false }

def oneSecondLate : Request :=
  { atDefectDeadline with ageSeconds := atDefectDeadline.ageSeconds + 1 }

example : listed atDefectDeadline = true := by decide
example : listed { atDefectDeadline with verifiedDefect := false } = false := by decide
example : listed { atDefectDeadline with alreadyRefunded := true } = false := by decide
example : Undetermined oneSecondLate := (undetermined_iff oneSecondLate).mpr (by decide)

theorem missing_defect : ¬ Spec.Faithful source
    (fun approve => source .noRepeat approve ∧ source .ordinaryReturn approve) := by
  let ordinaryOnly : Policy := fun request => !request.alreadyRefunded && ordinary request
  apply (Spec.unfaithful_iff source _).mpr
  refine .inl ⟨ordinaryOnly, .defectReturn, ⟨?_, ?_⟩, ?_⟩
  · intro request paid
    simp [ordinaryOnly, paid]
  · intro request unpaid unopened regular timely
    simp [ordinaryOnly, ordinary, days, unpaid, unopened, regular, timely]
  · intro promised
    exact Bool.false_ne_true (promised atDefectDeadline rfl rfl (by decide))

theorem restriction_adds_a_rule : ¬ Spec.Faithful source Restricted := by
  apply (Spec.unfaithful_iff source Restricted).mpr
  refine .inr ⟨anyFirst, (faithful anyFirst).mp anyFirst_meets, fun restricted => ?_⟩
  have same := congrFun ((with_only_listed anyFirst).mp restricted) oneSecondLate
  exact absurd same (by decide)

example : Spec.check (some (evidence atDefectDeadline)) = some .required := by decide
example : Spec.check (some (evidence { atDefectDeadline with alreadyRefunded := true })) =
    some .forbidden := by decide
example : Spec.check (some (restrictedEvidence oneSecondLate)) = some .forbidden := by decide

theorem late_under_source :
    Spec.Meaning (fun approve => ∀ clause, source clause approve)
      (Approved oneSecondLate) .undetermined :=
  (faithful.check_iff (evidence oneSecondLate) .undetermined).mp (by decide)

#eval Spec.check (some (evidence oneSecondLate))
#eval Spec.check (some (restrictedEvidence oneSecondLate))

end Refund
