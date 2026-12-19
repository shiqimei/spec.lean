set_option warningAsError true

namespace Refund

structure Request where
  ageSeconds : Nat
  opened : Bool
  finalSale : Bool
  verifiedDefect : Bool
  alreadyRefunded : Bool

def days (count : Nat) : Nat := count * 86400

def ordinary (request : Request) : Bool :=
  !request.opened && !request.finalSale && decide (request.ageSeconds ≤ days 14)

def defect (request : Request) : Bool :=
  request.verifiedDefect && decide (request.ageSeconds ≤ days 30)

structure Requirements (approve : Request → Bool) : Prop where
  noRepeat : ∀ request, request.alreadyRefunded = true → approve request = false
  ordinaryReturn : ∀ request, request.alreadyRefunded = false →
    ordinary request = true → approve request = true
  defectReturn : ∀ request, request.alreadyRefunded = false →
    defect request = true → approve request = true

def listed (request : Request) : Bool :=
  !request.alreadyRefunded && (ordinary request || defect request)

def anyFirst (request : Request) : Bool :=
  !request.alreadyRefunded

theorem listed_meets : Requirements listed where
  noRepeat request paid := by simp [listed, paid]
  ordinaryReturn request unpaid eligible := by simp [listed, unpaid, eligible]
  defectReturn request unpaid eligible := by simp [listed, unpaid, eligible]

theorem anyFirst_meets : Requirements anyFirst where
  noRepeat request paid := by simp [anyFirst, paid]
  ordinaryReturn request unpaid _ := by simp [anyFirst, unpaid]
  defectReturn request unpaid _ := by simp [anyFirst, unpaid]

def Undetermined (request : Request) : Prop :=
  ∃ accept reject, Requirements accept ∧ Requirements reject ∧
    accept request = true ∧ reject request = false

theorem undetermined_iff (request : Request) :
    Undetermined request ↔
      request.alreadyRefunded = false ∧ ordinary request = false ∧ defect request = false := by
  constructor
  · rintro ⟨accept, reject, accepts, rejects, yes, no⟩
    have once := accepts.noRepeat request
    have regular := rejects.ordinaryReturn request
    have faulty := rejects.defectReturn request
    grind
  · rintro ⟨unpaid, outsideOrdinary, outsideDefect⟩
    exact ⟨anyFirst, listed, anyFirst_meets, listed_meets,
      by simp [anyFirst, unpaid], by simp [listed, unpaid, outsideOrdinary, outsideDefect]⟩

def OnlyListed (approve : Request → Bool) : Prop :=
  ∀ request, approve request = true → ordinary request = true ∨ defect request = true

theorem with_only_listed (approve : Request → Bool) :
    Requirements approve ∧ OnlyListed approve ↔ approve = listed := by
  constructor
  · rintro ⟨rules, only⟩
    funext request
    have once := rules.noRepeat request
    have regular := rules.ordinaryReturn request
    have faulty := rules.defectReturn request
    have necessary := only request
    apply Bool.eq_iff_iff.mpr
    simp [listed]
    grind
  · rintro rfl
    refine ⟨listed_meets, ?_⟩
    intro request accepted
    simp [listed] at accepted
    exact accepted.2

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

#eval s!"At {oneSecondLate.ageSeconds} seconds, listed = {listed oneSecondLate} and anyFirst = {anyFirst oneSecondLate}"

end Refund
