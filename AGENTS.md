# Delivery

For work requested by the repository owner, complete these steps in order
before reporting completion.

- Verify each completed change.
- Commit the files for the task.
- Push the current branch to its upstream.
- Confirm that the remote branch contains that commit.

## Updating this file

Edit `AGENTS.lean` and regenerate `AGENTS.md` from the repository root.

```sh
out=$(mktemp -d)
lean -o "$out/Spec.olean" Spec.lean
LEAN_PATH="$out" lean --run AGENTS.lean --write
```
