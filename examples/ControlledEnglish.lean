import English
import AGENTS
import examples.Refund

set_option warningAsError true
set_option autoImplicit false

namespace ControlledEnglish
open scoped English

theorem emptySubject {Item : Type} (subject property : Spec Item)
    (empty : ∀ item, ¬ subject item) :
    (Every subject is property) ∧ ¬ (Some subject is property) :=
  ⟨fun item present => (empty item present).elim, fun ⟨item, present, _⟩ => empty item present⟩

namespace Returns
open Refund Refund.Request

def firstRequest : Spec Request := not alreadyRefunded
def withinDays (count : Nat) : Spec Request := fun request => request.ageSeconds ≤ days count

def rules : Clause → Spec Policy
  | .noRepeat => fun approved => No alreadyRefunded is approved
  | .ordinaryReturn => fun approved =>
      Every ((firstRequest and not opened) and (not finalSale and withinDays 14)) is approved
  | .defectReturn => fun approved =>
      Every (firstRequest and (verifiedDefect and withinDays 30)) is approved

theorem agrees (clause : Clause) (approved : Policy) :
    rules clause approved ↔ source clause approved := by
  cases clause <;> simp [rules, source, firstRequest, withinDays, days, and_imp]

theorem faithful : Spec.Faithful rules Requirements := by
  intro approved
  simp only [Refund.faithful approved, agrees]

theorem onlyListed (approved : Policy) :
    (Every approved is (ordinary or defect)) ↔ OnlyListed approved := Iff.rfl

example : Some anyFirst is not (ordinary or defect) :=
  ⟨oneSecondLate, by decide⟩

end Returns

namespace Delivery
open Agents

def itemIn {Item : Type} (items : List Item) : Spec Item := fun item => item ∈ items
def verifiedIn (checks : List Event) : Spec String := fun revision => .verified revision ∈ checks

theorem splitCommits :
    let required := itemIn ["A", "B"]
    let inFirst := itemIn ["A"]
    let inSecond := itemIn ["B"]
    (Every required is (inFirst or inSecond)) ∧
      ¬ ((Every required is inFirst) ∨ (Every required is inSecond)) := by
  simp [itemIn]

theorem agrees (task : Task) (history : List Event) :
    MayReport task history ↔
      (task.requester = task.owner →
       ∃ checks later id files reachable, history = checks ++ later ∧
         (Every itemIn task.completed is verifiedIn checks) ∧
         (Every itemIn task.files is itemIn files) ∧
         [Event.committed id files, .pushed task.branch task.upstream id,
           .observed task.upstream reachable].Sublist later ∧ id ∈ reachable) := Iff.rfl

end Delivery

namespace Checkout

structure Order where
  domestic : Bool
  plus : Bool
  subtotalCents : Nat

open Order

def purchase : Spec Order := fun _ => True
def atLeast (cents : Nat) : Spec Order := fun order => order.subtotalCents ≥ cents
def costing (cents : Nat) : Spec Order := fun order => order.subtotalCents = cents

def free (order : Order) : Bool :=
  order.domestic && (decide (5000 ≤ order.subtotalCents) || order.plus)

def charged (order : Order) : Bool :=
  !order.domestic || (decide (order.subtotalCents < 5000) && !order.plus)

theorem eligible : Every (domestic and (atLeast 5000 or plus)) is free := by
  simp [free, atLeast]

theorem wrongGrouping : ¬ (Every ((domestic and atLeast 5000) or plus) is free) :=
  fun rule => Bool.false_ne_true (rule ⟨false, true, 8000⟩ (.inr rfl))

theorem localOnly : No (not domestic) is free := by
  intro order abroad
  simp [free, abroad]

theorem threshold : Every (domestic and atLeast 5000) is free :=
  fun order ⟨localOrder, enough⟩ => eligible order ⟨localOrder, .inl enough⟩

theorem nonmember : Every (domestic and not plus) is
    ((free and atLeast 5000) or (not free and not atLeast 5000)) := by
  simp [free, atLeast]
  grind

theorem decisive : Every purchase is ((free and not charged) or (charged and not free)) := by
  simp [purchase, free, charged]
  grind

theorem waiver : Some (purchase and not atLeast 5000) is free :=
  ⟨⟨true, true, 1⟩, by simp [purchase, atLeast, free]⟩

theorem memberAtAnySubtotal (cents : Nat) : Some (plus and costing cents) is free :=
  ⟨⟨true, true, cents⟩, by simp [costing, free]⟩

end Checkout

theorem releaseConflict {Build : Type}
    {reviewedBuild waivedBuild authorized passed frozenBuild deployable : Spec Build}
    (review : Every reviewedBuild is authorized)
    (waiver : Every waivedBuild is authorized)
    (release : Every (authorized and passed) is deployable)
    (freeze : No frozenBuild is deployable) :
    No ((reviewedBuild or waivedBuild) and passed) is frozenBuild :=
  fun build ⟨approval, checks⟩ blocked => freeze build blocked
    (release build ⟨approval.elim (review build) (waiver build), checks⟩)

theorem disputedPickup {Order : Type}
    {paidOrder confirmedUnshipped collectedOrder cancellable : Spec Order}
    (allow : Every (paidOrder and confirmedUnshipped) is cancellable)
    (block : No collectedOrder is cancellable)
    (dispute : Some (paidOrder and confirmedUnshipped) is collectedOrder) : False := by
  obtain ⟨order, waiting, pickup⟩ := dispute
  exact block order pickup (allow order waiting)

end ControlledEnglish
