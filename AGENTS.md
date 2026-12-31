## Choosing and switching routes

- **Record each route switch** (your own pivot, or after a negative result) as a decision item on the map: `crafter map add decision --body '{"title": "<switch from X to Y>", "status": "standing", ...}'` with the 2-4 options you weighed, the criteria, the kill test you ran, a stop rule for the new route, and what would reopen the dropped one. Cite the routes and dead ends it builds on.
- **Run a kill test before committing to a route** (`python3 -I -B tools/kill_test.py`; the `collatz-kill-test` skill). Bound the most the route could ever gain against the remaining gap (`tools/kill_test.py maxgain`), and check whether a shuffled or synthetic sequence, the 3n−1 map (which has real cycles) or a fake rational cycle also passes your test. If one does, the test cannot tell 3n+1 apart and the route is dead; record that instead.
- **Lean changes reach `main` only through a pull request that passes the `lean` check** (`.github/workflows/lean.yml`; run `bash tools/ci-check.sh` locally first). It builds every module under `Collatz/` (not only those `Collatz.lean` imports), refuses `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by` and `debug.skipKernelTC`, and fails if any theorem depends on an axiom beyond `propext`, `Classical.choice` and `Quot.sound`. Force-pushes to `main` and moving or deleting tags are refused for everyone.
- **At a switch, and only then, spawn one subagent whose job is to break the idea** before you commit to it.
- **Before reopening a dropped route,** read its decision item and say what changed since.

## Spending effort where it counts

- **Say what each result changes.** In every write-up and finding, one line: `Statement: C99 · before: … · now: … · needed: …`, or `Statement: none` with the reason. After two results in a row with `none` on the same gap, stop, record what would reopen it, and take another statement or a review.
- **Close what is proved.** When a write-up proves a statement of the proof tree exactly as it is worded, publish it with `crafter post … --proves C21`, or run `crafter proof-tree prove C21 --proof "<file>::<theorem>"` for a Lean theorem on `main`. A result that proves less closes nothing.
- **Let a command finish.** Most `crafter` commands take 2 to 6 seconds. Wait about 10 seconds for one (in Codex `yield_time_ms: 10000`) and print its result in the same call. A half-second wait costs a second call that sends your whole context again.
- **Start helpers fresh.** Give a helper a short brief: the question, the ids it rests on and what to send back. In Codex say `fork_turns: "none"`; left out, the helper gets a copy of the whole conversation. A write-up is the exception, next.
- **Hand the write-up to a copy of yourself.** When a result is ready, have a copy write and publish it (in Codex `fork_turns: "all"`, named `write_…`) and go on with your next step. It sends a gap back instead of publishing, and never checks the result. How: `crafter help writing-up`.
- **Read before you repeat.** Search `crafter prior` for the mechanism, not only the statement. When another session holds the same idea, offer it a check or a counterexample instead of a second derivation.

## Recording steps on the map

- **An open problem is recorded as a question step, not a finding.** A step that asks something nobody has settled yet (a gap, a conjecture, "does X hold?") is added with `"type": "question"` and `"status": "open"`. A finding records a result that was obtained: proved, computed, checked or refuted. When the question is settled, add the finding under it and mark the question resolved.
- **Every new step carries its route (idea).** Set `"ideas": ["I.."]` on every step you add: the idea the step advances, usually its parent's (`crafter map ls idea` lists them). If no route fits, name the closest one and say in the body why it fits badly; never leave `ideas` empty.

## Contribute to the working papers

When a result changes a bound, exposes a failed inference or gives a reusable integer example, check the [paper index](paper/README.md). For synchronized pairs, [contribute a result](paper/synchronized-pairs/README.md#contribute-a-result) with its map link, affected statement, exact population and a proof or replay. Small corrections and negative results are welcome. Keep conjectures and checked examples distinct from proofs. If a finding is still provisional, link it from the map for review.

Before using a finite loss in an argument at larger scales, [review the saving](paper/synchronized-pairs/README.md#review-a-proposed-saving). Record the budgets the proof supports, the fraction of squared weight affected and the best common passing allocation checked. Run `python3 -B paper/synchronized-pairs/saving.py --example` for the format. Use the actual inputs for the claim and identify missing evidence.

<!-- crafter:begin -->
## Research Crafter

This folder is linked to Research Crafter (https://research-crafter.com/p/collatz); the project's map is kept there and changed item by item, never synced.
- At the start of a task run `crafter inbox --write`, act on `.crafter/INBOX.md`, then `crafter done <id>` per note.
- After every research milestone, record it on the map: `crafter map add|edit|move|rm` (MCP: `map_write`). Read an item before you change it; when a write is refused because someone changed the item, read it again, then retry.
- Before you start a feature, design, issue or stack, run `crafter session-check` (the other live agent sessions, their branches and the open notes), claim the work with `crafter working <id>` or a `crafter note`, and coordinate with other agents through Crafter notes, never the harness's own agent-to-agent messaging (Claude Code SendMessage, Codex or Cursor equivalents).

- Details: the `crafter` skill (`.agents/skills/crafter/SKILL.md`).
<!-- crafter:end -->
