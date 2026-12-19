import Spec

set_option warningAsError true
set_option autoImplicit false

namespace Agents

inductive Step where
  | verify
  | commit
  | push
  | confirm
  deriving DecidableEq

def steps : List Step := [.verify, .commit, .push, .confirm]

def instruction : Step → String
  | .verify => "Verify each completed change."
  | .commit => "Commit the files for the task."
  | .push => "Push the current branch to its upstream."
  | .confirm => "Confirm that the remote branch contains that commit."

abbrev Reporting (history : List Step) : Spec Bool :=
  fun report => report = true → steps.Sublist history

def review (history : List Step) : Option Spec.Verdict :=
  Spec.check (some (Spec.Evidence.ofDecidable (Reporting history) (fun report => report = true)))

theorem review_result (history : List Step) :
    review history = some (if steps.isSublist history then .undetermined else .forbidden) := by
  unfold review
  rw [Spec.check_iff]
  by_cases ready : steps.Sublist history <;> simp [ready, Spec.Meaning, Spec.Possible, Reporting]

theorem all_steps (step : Step) : step ∈ steps := by
  cases step <;> decide

theorem cannot_skip (history : List Step) (step : Step) (missing : step ∉ history) :
    review history = some .forbidden := by
  have incomplete : ¬ steps.Sublist history := fun valid => missing (valid.subset (all_steps step))
  simp [review_result, incomplete]

example : review [.verify, .commit, .push] = some .forbidden := by decide
example : review [.verify, .commit, .confirm, .push] = some .forbidden := by decide
example : review [.verify, .commit, .push, .confirm] = some .undetermined := by decide
example : review [.verify, .commit, .push, .push, .confirm] = some .undetermined := by decide

def bullet (step : Step) : String := "- " ++ instruction step

def markdown : String :=
  "# Delivery\n\n" ++
  "For work requested by the repository owner, complete these steps in order\n" ++
  "before reporting completion.\n\n" ++
  String.intercalate "\n" (steps.map bullet) ++
  "\n\n## Updating this file\n\n" ++
  "Edit `AGENTS.lean` and regenerate `AGENTS.md` from the repository root.\n\n" ++
  "```sh\n" ++
  "out=$(mktemp -d)\n" ++
  "lean -o \"$out/Spec.olean\" Spec.lean\n" ++
  "LEAN_PATH=\"$out\" lean --run AGENTS.lean --write\n" ++
  "```\n"

def readChecklist (text : String) : List (Option Step) :=
  let lines := (text.toList.splitOn '\n').filter (['-', ' '].isPrefixOf ·)
  lines.map fun line => steps.find? (fun step => (bullet step).toList == line)

theorem checklist_roundtrip : readChecklist markdown = steps.map some := by decide

theorem steps_unique : steps.Nodup := by decide

theorem permitted_iff_checklist (history : List Step) :
    review history = some .undetermined ↔ (readChecklist markdown).Sublist (history.map some) := by
  rw [review_result, checklist_roundtrip]
  have same : (steps.map some).Sublist (history.map some) ↔ steps.Sublist history := by
    constructor
    · intro printed
      simpa [List.filterMap_map] using printed.filterMap id
    · exact fun complete => complete.map some
  rw [same]
  by_cases ready : steps.Sublist history <;> simp [ready]

end Agents

def main (args : List String) : IO Unit := do
  match args with
  | ["--write"] => IO.FS.writeFile "AGENTS.md" Agents.markdown
  | ["--check"] =>
    unless (← IO.FS.readBinFile "AGENTS.md") == Agents.markdown.toUTF8 do
      throw (IO.userError "AGENTS.md differs from AGENTS.lean. Regenerate it with --write.")
  | _ => throw (IO.userError "Use --check or --write.")
