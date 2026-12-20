import English
import Spec

set_option warningAsError true
set_option autoImplicit false

namespace ControlledEnglish.Relations
open scoped English

theorem singleCustomer {Order Customer : Type} (order : Spec Order) (customer : Spec Customer)
    (belongsTo : Order → Customer → Prop) :
    (Every order belongsTo ExactlyOne customer) ↔
      (Every order belongsTo Some customer) ∧
      ∀ sale, order sale → ∀ first second, customer first → customer second →
        belongsTo sale first → belongsTo sale second → first = second := by
  unfold English.exactlyOne
  grind

theorem filteredCustomers :
    let order := fun _ : Bool => True
    let customer := fun _ : Bool => True
    let active := fun key : Bool => key = true
    let belongsTo := fun _ _ : Bool => True
    (Every order belongsTo ExactlyOne (customer and active)) ∧
      ¬ (Every order belongsTo ExactlyOne customer) := by decide

theorem nested {User Account Order : Type} (user : Spec User) (account : Spec Account)
    (order : Spec Order) (owns : User → Account → Prop) (covers : Account → Order → Prop) :
    (No user owns Some (account and covers Every order)) ↔
      ∀ person, user person → ¬ ∃ item, (account item ∧ (∀ sale, order sale → covers item sale)) ∧
        owns person item := Iff.rfl

theorem sharedImpliesSeparate {User Account : Type} (user : Spec User) (account : Spec Account)
    (owns uses : User → Account → Prop) :
    (Every user (owns and uses) Some account) →
    (Every user (owns Some account and uses Some account)) := by
  intro combined person eligible
  obtain ⟨number, valid, owner, access⟩ := combined person eligible
  exact ⟨⟨number, valid, owner⟩, ⟨number, valid, access⟩⟩

theorem onlyOwned {User Account : Type} (user : Spec User) (account : Spec Account)
    (owns uses : User → Account → Prop) :
    (No user (uses and not owns) Some account) ↔
      ∀ person, user person → ∀ number, account number → uses person number → owns person number := by
  simp

abbrev user (_ : Bool) := True
abbrev account (_ : Bool) := True

abbrev assigned (owns : Bool → Bool → Prop) := Every user owns Some account
abbrev shared (owns : Bool → Bool → Prop) :=
  let serves := fun number person => owns person number
  Some account serves Every user

theorem sharingOpen : Spec.Meaning assigned shared .undetermined :=
  ⟨⟨fun _ number => number = true, by decide, by decide⟩, ⟨Eq, by decide, by decide⟩⟩

abbrev owns (person number : Bool) := person = number
abbrev access (swapped person number : Bool) := (person ^^ swapped) = number

abbrev independent (swapped : Bool) :=
  let uses := access swapped
  Every user (owns Some account and uses Some account)

abbrev sameAccount (swapped : Bool) :=
  let uses := access swapped
  Every user (owns and uses) Some account

theorem swappedAccess : (∀ swapped, independent swapped) ∧ sameAccount false ∧ ¬ sameAccount true :=
  by decide

theorem extraAccess :
    let uses := fun _ _ : Bool => True
    (Every user (owns and uses) Some account) ∧ ¬ (No user (uses and not owns) Some account) := by decide

theorem noAccess :
    let uses := fun _ _ : Bool => False
    (No user (uses and not owns) Some account) ∧ ¬ (Every user (owns and uses) Some account) := by decide

example : Spec.check (some (Spec.Evidence.ofDecidable independent sameAccount)) =
    some .undetermined := by decide

#eval Spec.check (some (Spec.Evidence.ofDecidable independent sameAccount))

abbrev via {Start Middle Finish : Type} (first : Start → Middle → Prop)
    (second : Middle → Finish → Prop) (source : Start) (target : Finish) : Prop :=
  ∃ step, first source step ∧ second step target

theorem throughToken {User Token Account : Type} (user : Spec User) (account : Spec Account)
    (owns : User → Account → Prop) (uses : User → Token → Prop) (unlocks : Token → Account → Prop) :
    (Every user (owns and via uses unlocks) Some account) ↔
      ∀ person, user person → ∃ number, account number ∧ owns person number ∧
        ∃ key, uses person key ∧ unlocks key number := Iff.rfl

theorem swappedTokens : ∀ swapped,
    let token := fun _ : Bool => True
    let uses := fun person key : Bool => person = key
    let unlocks := access swapped
    (Every user (owns Some account and uses Some (token and unlocks Some account))) ∧
      ((Every user (owns and via uses unlocks) Some account) ↔ sameAccount swapped) := by decide

namespace Separate

abbrev Test := Bool → Bool → Prop
abbrev Destination := Bool → Bool → Bool
def link (target : Destination) (world person number : Bool) := target world person = number

inductive Built : Test → Prop where
  | base (truth : Prop) : Built (fun _ _ => truth)
  | combine {left right : Test} (op : Prop → Prop → Prop) :
      Built left → Built right → Built (fun world item => op (left world item) (right world item))
  | some {test : Test} (target : Destination) :
      Built test → Built (fun world => link target world Some (test world))
  | every {test : Test} (target : Destination) :
      Built test → Built (fun world => link target world Every (test world))
  | one {test : Test} (target : Destination) :
      Built test → Built (fun world => link target world ExactlyOne (test world))

theorem separateActions : Built (fun world => (owns Some account and access world Some account)) :=
  .combine And (.some (fun _ person => person) (.base True))
    (.some (fun world person => person ^^ world) (.base True))

theorem uniform {test : Test} (built : Built test) :
    ∃ truth : Prop, ∀ world, test world = fun _ => truth := by
  induction built with
  | base truth => exact ⟨truth, fun _ => rfl⟩
  | combine op _ _ first second =>
    obtain ⟨left, leftEq⟩ := first
    obtain ⟨right, rightEq⟩ := second
    exact ⟨op left right, fun world => by simp only [leftEq, rightEq]⟩
  | some target _ result =>
    obtain ⟨truth, same⟩ := result
    exact ⟨truth, fun world => by funext item; simp [same, link]⟩
  | every target _ result =>
    obtain ⟨truth, same⟩ := result
    refine ⟨¬ truth, fun world => ?_⟩
    funext item
    cases value : target world item <;> simp [same, link, value]
  | one target _ result =>
    obtain ⟨truth, same⟩ := result
    refine ⟨truth, fun world => ?_⟩
    funext item
    cases value : target world item <;> simp [same, link, value, English.exactlyOne]

theorem needsSharedObject {subject property : Test} (noun : Built subject) (action : Built property)
    (read : (Bool → Prop) → (Bool → Prop) → Prop) :
    ¬ ∀ world, read (subject world) (property world) ↔ sameAccount world := by
  obtain ⟨_, subjectEq⟩ := uniform noun
  obtain ⟨_, propertyEq⟩ := uniform action
  intro agrees
  have first := (agrees false).mpr (by decide)
  have second : ¬ sameAccount true := by decide
  apply second
  apply (agrees true).mp
  simpa only [subjectEq, propertyEq] using first

end Separate
end ControlledEnglish.Relations
