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

def inSequence {Action Key : Type} (first second : List Action → Key → Prop)
    (history : List Action) (key : Key) : Prop :=
  ∃ earlier later, history = earlier ++ later ∧ first earlier key ∧ second later key

local infixr:63 " before " => inSequence

def allowed (task : Task) (history : List Event) : Prop :=
  task.requester = task.owner →
    Some commitId is (changesVerified before committed before pushed before confirmed) history
where
  commitId (_ : String) := True
  changesVerified (events : List Event) (_ : String) :=
    Every itemIn task.completed is verifiedIn events
  committed (events : List Event) (id : String) :=
    ∃ files, (Every itemIn task.files is itemIn files) ∧ Event.committed id files ∈ events
  pushed (events : List Event) (id : String) :=
    Event.pushed task.branch task.upstream id ∈ events
  confirmed (events : List Event) (id : String) :=
    ∃ reachable, Event.observed task.upstream reachable ∈ events ∧ id ∈ reachable

theorem agrees (task : Task) (history : List Event) :
    MayReport task history ↔ allowed task history := by
  constructor
  · intro rule owner
    obtain ⟨checks, later, id, files, reachable, split, reviewed, included, chain, seen⟩ := rule owner
    obtain ⟨record, rest, next, commit, tail⟩ := List.cons_sublist_iff.mp chain
    obtain ⟨send, watch, last, push, observation⟩ := List.cons_sublist_iff.mp tail
    exact ⟨id, trivial, checks, later, split, reviewed, record, rest, next, ⟨files, @included, commit⟩,
      send, watch, last, push, reachable, List.singleton_sublist.mp observation, seen⟩
  · intro rule owner
    obtain ⟨id, _, checks, later, split, reviewed, record, rest, next, ⟨files, included, commit⟩,
      send, watch, last, push, reachable, observation, seen⟩ := rule owner
    exact ⟨checks, later, id, files, reachable, split, reviewed, fun {_} => included _,
      List.cons_sublist_iff.mpr ⟨record, rest, next, commit,
        List.cons_sublist_iff.mpr ⟨send, watch, last, push, List.singleton_sublist.mpr observation⟩⟩, seen⟩

theorem ordered {task : Task} {history : List Event}
    (owner : task.requester = task.owner) (rule : allowed task history) :
    ∃ id files reachable, [Event.committed id files, .pushed task.branch task.upstream id,
      .observed task.upstream reachable].Sublist history ∧ id ∈ reachable := by
  obtain ⟨checks, _, id, files, reachable, rfl, _, _, chain, seen⟩ := (agrees _ _).mpr rule owner
  exact ⟨id, files, reachable, chain.trans (List.sublist_append_right checks _), seen⟩

theorem reversed (task : Task) (owner : task.requester = task.owner) (id : String) :
    ¬ allowed task [.pushed task.branch task.upstream id, .committed id task.files,
      .observed task.upstream [id]] := by
  intro rule
  obtain ⟨_, _, _, chain, _⟩ := ordered owner rule
  cases chain.eq_of_length rfl

theorem wrongCommit (task : Task) (owner : task.requester = task.owner)
    (id other : String) (different : id ≠ other) :
    ¬ allowed task [.committed id task.files, .pushed task.branch task.upstream id,
      .observed task.upstream [other]] := by
  intro rule
  obtain ⟨_, _, _, chain, seen⟩ := ordered owner rule
  cases chain.eq_of_length rfl
  exact different (List.mem_singleton.mp seen)

theorem retry (task : Task) (id : String) (extra : Event) :
    allowed task (task.completed.map Event.verified ++ [.pushed task.branch task.upstream id,
      .committed id task.files, extra, .pushed task.branch task.upstream id,
      .observed task.upstream [id]]) := by
  apply (agrees _ _).mp
  intro _
  refine ⟨_, _, id, task.files, [id], rfl, ?_, fun {_} proof => proof, ?_, by simp⟩
  · exact fun _ done => List.mem_map_of_mem done
  · simp [List.sublist_cons_iff]

end Delivery

namespace Checkout

structure Order where
  domestic : Bool
  plus : Bool
  subtotalCents : Nat

open Order

def purchase : Spec Order := fun _ => True
def atLeast (cents : Nat) : Spec Order := fun order => order.subtotalCents ≥ cents
def subtotal : Spec Nat := fun _ => True
def appearsOn (cents : Nat) (order : Order) : Prop := order.subtotalCents = cents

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

theorem nonmember : Every (domestic and not plus) is (free if and only if atLeast 5000) := by
  intro order member
  simp [free, atLeast, member.1, member.2]

theorem decisive : Every purchase is (free if and only if not charged) := by
  simp [purchase, free, charged]
  grind

theorem decisiveMeaning : (Every purchase is (free if and only if not charged)) ↔
    ∀ order, free order ≠ charged order := by
  simp [purchase, Bool.not_eq_true]
  grind

theorem waiver : Some (purchase and not atLeast 5000) is free :=
  ⟨⟨true, true, 1⟩, by simp [purchase, atLeast, free]⟩

theorem memberAtAnySubtotal : Every subtotal appearsOn Some (plus and free) :=
  fun cents _ => ⟨⟨true, true, cents⟩, ⟨rfl, by simp [free]⟩, rfl⟩

theorem subtotalMeaning : (Every subtotal appearsOn Some (plus and free)) ↔
    ∀ cents, ∃ order, order.subtotalCents = cents ∧ order.plus ∧ free order := by
  simp [appearsOn, subtotal, and_left_comm, and_comm]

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
