import Spec

set_option warningAsError true
set_option autoImplicit false

namespace Agents

abbrev FileVersion := String × String

structure Task where
  owner : String
  requester : String
  completed : List String
  files : List FileVersion
  branch : String
  upstream : String

inductive Event where
  | verified (revision : String)
  | committed (id : String) (files : List FileVersion)
  | pushed (branch upstream id : String)
  | observed (upstream : String) (reachable : List String)

def MayReport (task : Task) : Spec (List Event) := fun history =>
  task.requester = task.owner →
  ∃ checks later id files reachable, history = checks ++ later ∧
    (∀ revision ∈ task.completed, .verified revision ∈ checks) ∧
    task.files ⊆ files ∧
    [Event.committed id files,
      .pushed task.branch task.upstream id,
      .observed task.upstream reachable].Sublist later ∧
    id ∈ reachable

theorem verification_required {task : Task} {history : List Event}
    (owner : task.requester = task.owner) (allowed : MayReport task history) :
    ∀ revision ∈ task.completed, Event.verified revision ∈ history := by
  obtain ⟨_, _, _, _, _, rfl, verified, _⟩ := allowed owner
  exact fun revision done => List.mem_append.mpr (.inl (verified revision done))

end Agents
