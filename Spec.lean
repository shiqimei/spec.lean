set_option warningAsError true
set_option autoImplicit false

abbrev Spec (Model : Type) := Model → Prop

namespace Spec

variable {Model Clause : Type}

def Faithful (source : Clause → Spec Model) (written : Spec Model) : Prop :=
  ∀ model, written model ↔ ∀ clause, source clause model

theorem unfaithful_iff (source : Clause → Spec Model) (written : Spec Model) :
    ¬ Faithful source written ↔
      (∃ model clause, written model ∧ ¬ source clause model) ∨
      (∃ model, (∀ clause, source clause model) ∧ ¬ written model) := by
  constructor
  · intro mismatch
    by_cases sound : ∀ model, written model → ∀ clause, source clause model
    · have incomplete : ¬ ∀ model, (∀ clause, source clause model) → written model :=
        fun complete => mismatch fun model => ⟨sound model, complete model⟩
      obtain ⟨model, failure⟩ := Classical.not_forall.mp incomplete
      exact .inr ⟨model, Classical.not_imp.mp failure⟩
    · obtain ⟨model, failure⟩ := Classical.not_forall.mp sound
      obtain ⟨accepted, missing⟩ := Classical.not_imp.mp failure
      obtain ⟨clause, violated⟩ := Classical.not_forall.mp missing
      exact .inl ⟨model, clause, accepted, violated⟩
  · rintro (⟨model, clause, accepted, violated⟩ | ⟨model, valid, rejected⟩) faithful
    · exact violated ((faithful model).mp accepted clause)
    · exact rejected ((faithful model).mpr valid)

theorem Faithful.combine {Extra : Type} {left : Clause → Spec Model} {right : Extra → Spec Model}
    {first second : Spec Model} (firstOk : Faithful left first) (secondOk : Faithful right second) :
    Faithful (Sum.elim left right) (fun model => first model ∧ second model) := by
  intro model
  simp only [firstOk model, secondOk model]
  constructor
  · rintro ⟨firstValid, secondValid⟩ (clause | extra)
    · exact firstValid clause
    · exact secondValid extra
  · exact fun valid => ⟨fun clause => valid (.inl clause), fun extra => valid (.inr extra)⟩

abbrev Possible (rules claim : Spec Model) : Prop :=
  ∃ model, rules model ∧ claim model

inductive Verdict where
  | inconsistent
  | required
  | forbidden
  | undetermined
  deriving Repr, DecidableEq

def Meaning (rules claim : Spec Model) : Spec Verdict
  | .inconsistent => ¬ ∃ model, rules model
  | .required => (∃ model, rules model) ∧ ∀ model, rules model → claim model
  | .forbidden => (∃ model, rules model) ∧ ∀ model, rules model → ¬ claim model
  | .undetermined => Possible rules claim ∧ Possible rules (fun model => ¬ claim model)

theorem possible_iff (rules claim : Spec Model) :
    Possible rules claim ↔ Meaning rules claim .required ∨ Meaning rules claim .undetermined := by
  constructor
  · intro witness
    by_cases counter : Possible rules (fun model => ¬ claim model)
    · exact .inr ⟨witness, counter⟩
    · obtain ⟨model, valid, _⟩ := witness
      exact .inl ⟨⟨model, valid⟩, by simpa [Possible] using counter⟩
  · rintro (⟨⟨model, valid⟩, all⟩ | ⟨witness, _⟩)
    · exact ⟨model, valid, all model valid⟩
    · exact witness

theorem faithful_iff_same_answers (source : Clause → Spec Model) (written : Spec Model) :
    Faithful source written ↔ ∀ (claim : Spec Model) (answer : Verdict),
      Meaning written claim answer ↔
        Meaning (fun model => ∀ clause, source clause model) claim answer := by
  constructor
  · intro faithful
    have same : written = fun model => ∀ clause, source clause model :=
      funext fun model => propext (faithful model)
    rw [same]
    exact fun _ _ => Iff.rfl
  · intro same model
    let identifies : Spec Model := fun other => other = model
    have matched : Possible written identifies ↔
        Possible (fun other => ∀ clause, source clause other) identifies := by
      rw [possible_iff, possible_iff, same, same]
    simpa [Possible, identifies] using matched

structure Evidence (rules claim : Spec Model) where
  canHold : Bool
  canFail : Bool
  holds_iff : canHold = true ↔ Possible rules claim
  fails_iff : canFail = true ↔ Possible rules (fun model => ¬ claim model)

def Evidence.ofDecidable (rules claim : Spec Model)
    [Decidable (Possible rules claim)] [Decidable (Possible rules (fun model => ¬ claim model))] :
    Evidence rules claim where
  canHold := decide (Possible rules claim)
  canFail := decide (Possible rules fun model => ¬ claim model)
  holds_iff := by simp
  fails_iff := by simp

abbrev Reviewer (rules claim : Spec Model) := Option (Evidence rules claim) → Option Verdict

def Self (rules claim : Spec Model) : Spec (Reviewer rules claim) := fun assess =>
  assess none = none ∧
  ∀ facts, ∃ answer, assess (some facts) = some answer ∧ Meaning rules claim answer

private def classify : Bool → Bool → Verdict
  | false, false => .inconsistent
  | true,  false => .required
  | false, true  => .forbidden
  | true,  true  => .undetermined

variable {rules claim : Spec Model}

def check : Reviewer rules claim :=
  fun evidence => evidence.map fun facts => classify facts.canHold facts.canFail

private theorem meaning_iff (facts : Evidence rules claim) (answer : Verdict) :
    Meaning rules claim answer ↔ answer = classify facts.canHold facts.canFail := by
  have exists_iff : (∃ model, rules model) ↔ facts.canHold = true ∨ facts.canFail = true := by
    rw [facts.holds_iff, facts.fails_iff]
    constructor
    · rintro ⟨model, valid⟩
      by_cases holds : claim model
      · exact .inl ⟨model, valid, holds⟩
      · exact .inr ⟨model, valid, holds⟩
    · rintro (⟨model, valid, _⟩ | ⟨model, valid, _⟩) <;> exact ⟨model, valid⟩
  have all_iff : (∀ model, rules model → claim model) ↔ ¬ facts.canFail = true := by
    rw [facts.fails_iff]
    simp [Possible]
  have none_iff : (∀ model, rules model → ¬ claim model) ↔ ¬ facts.canHold = true := by
    rw [facts.holds_iff]
    simp [Possible]
  cases answer <;> simp only [Meaning, exists_iff, all_iff, none_iff,
    ← facts.holds_iff, ← facts.fails_iff] <;>
    cases facts.canHold <;> cases facts.canFail <;> simp [classify]

theorem complete (spec proposition : Spec Model) :
    ∃ answer, ∀ other, Meaning spec proposition other ↔ other = answer := by
  classical
  exact ⟨_, meaning_iff (Evidence.ofDecidable spec proposition)⟩

theorem pending_iff (evidence : Option (Evidence rules claim)) :
    check evidence = none ↔ evidence = none := by
  simp [check]

theorem check_iff (facts : Evidence rules claim) (answer : Verdict) :
    check (some facts) = some answer ↔ Meaning rules claim answer := by
  simp only [check, Option.map_some, Option.some.injEq, meaning_iff facts, eq_comm]

theorem Faithful.check_iff {source : Clause → Spec Model} (faithful : Faithful source rules)
    (facts : Evidence rules claim) (answer : Verdict) :
    check (some facts) = some answer ↔
      Meaning (fun model => ∀ clause, source clause model) claim answer :=
  (Spec.check_iff facts answer).trans ((faithful_iff_same_answers source rules).mp faithful claim answer)

theorem self_iff (assess : Reviewer rules claim) :
    Self rules claim assess ↔ assess = check := by
  constructor
  · rintro ⟨pending, justified⟩
    funext evidence
    cases evidence with
    | none => exact pending
    | some facts =>
      obtain ⟨answer, result, valid⟩ := justified facts
      exact result.trans ((check_iff facts answer).mpr valid).symm
  · rintro rfl
    exact ⟨rfl, fun facts => ⟨_, rfl, (check_iff facts _).mp rfl⟩⟩

theorem self_review (spec proposition : Spec Model) :
    Meaning (Self spec proposition) (fun assess => assess = check) .required :=
  ⟨⟨check, (self_iff check).mpr rfl⟩, fun assess => (self_iff assess).mp⟩

example : check (some (Evidence.ofDecidable
    (fun value : Bool => value = true ∧ value = false)
    (fun value => value = true))) = some .inconsistent := by decide

example : check (none : Option (Evidence (fun _ : Bool => True) (fun value => value = true))) =
    none := rfl

end Spec
