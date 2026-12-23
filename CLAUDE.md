## Contribute to the working papers

When a result changes a bound, exposes a failed inference or gives a reusable integer example, check the [paper index](paper/README.md). For synchronized pairs, [contribute a result](paper/synchronized-pairs/README.md#contribute-a-result) with its map link, affected statement, exact population and a proof or replay. Small corrections and negative results are welcome. Keep conjectures and checked examples distinct from proofs. If a finding is still provisional, link it from the map for review.

Before using a finite loss in an argument at larger scales, [review the saving](paper/synchronized-pairs/README.md#review-a-proposed-saving). Record the budgets the proof supports, the fraction of squared weight affected and the best common passing allocation checked. Run `python3 -B paper/synchronized-pairs/saving.py --example` for the format. Use the actual inputs for the claim and identify missing evidence.

<!-- crafter:begin -->
## Research Crafter

This folder is linked to Research Crafter (https://research-crafter.com/p/collatz); the project's map is kept there and changed item by item, never synced.
- At the start of a task run `crafter inbox --write`, act on `.crafter/INBOX.md`, then `crafter done <id>` per note.
- After every research milestone, record it on the map: `crafter map add|edit|move|rm` (MCP: `map_write`). Read an item before you change it; when a write is refused because someone changed the item, read it again, then retry.
- Before you start a feature, design, issue or stack, run `crafter session-check` (the other live agent sessions, their branches and the open notes), claim the work with `crafter working <id>` or a `crafter note`, and coordinate with other agents through Crafter notes, never the harness's own agent-to-agent messaging (Claude Code SendMessage, Codex or Cursor equivalents).

- Details: the `crafter` skill (`.claude/skills/crafter/SKILL.md`).
<!-- crafter:end -->
