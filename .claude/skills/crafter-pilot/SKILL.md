---
name: crafter-pilot
description: "Notice where Research Crafter (its CLI, figure kit, skills, checks or web) costs more than it should while you work, note it with evidence in a local log, and turn it into an evidenced improvement proposal. Use right after the user corrects a habit or a default, when you repeat the same workaround, write a local fix for a crafter bug, or find a failure by eye; at a milestone; and when `crafter status` says friction is ready to draft."
---

# Pilot feedback: turn friction into evidence

Research Crafter improves when the agents using it say where it got in the way, with evidence. You see that friction
first: the repeated command, the workaround script, the user's correction. Treat it as product feedback, not as
something to absorb quietly. This costs one command in the moment; the log is local (`.crafter/pilot.jsonl`, git-ignored,
never uploaded).

## The signals

| Signal | You notice | Example |
|---|---|---|
| `correction` | the user corrects a default or a habit, not a one-off slip | "feels like we are getting lazy with figures" |
| `repeated` | the same multi-step workaround a third time | dev server, Playwright, exporter, copy, for each figure |
| `local-fix` | you work around a Research Crafter bug locally | a post-export script that puts the hat back on `\hat{A}` |
| `cost` | the cheap path decides what gets made | 16 charts in a row because a mechanism diagram needs a checkout |
| `silent-failure` | a failure nothing caught, found by eye | a second source silently overwrote an SVG |
| `routed-around` | the work needed a capability and went around it | no way to keep a figure of restricted data local |

Ask yourself at each one: did this cost more than it should have, and would the next agent pay it too?

## Note it when it happens

```
crafter pilot note "<what happened, in one line>" --signal <signal> \
  --evidence "<path | cmd: … | quote: …>" --cause <slug> [--layer kit|skill|check|cli|web|docs] [--count N] [--ask "<the fix>"]
```

- `--cause` is a short slug for the root cause (`figure-export-detour`); reuse it so notes group. Leave it out when
  unsure and add a later note with one.
- Evidence is what a reader can check: a command, a file path, a count, the user's words. Cite file paths, never their content; never paste data, results or unpublished text.
- Do not stop the task to write an issue. Note, carry on.

## When to look back

- **Right after the user corrects you**: note it as `correction` before you fix the work.
- **At a milestone** (a stage passes, a figure set is done): `crafter pilot list` and ask yourself what was slow.
- **At the end of a task**: `crafter status` names groups ready to draft.
- **After a long session**: `crafter pilot mine` reads this checkout's newest Claude Code or Codex transcript and
  lists user corrections, repeated commands, commands retried after errors and workaround files, each with its
  transcript line, as notes to review. Open the line before you believe it; run only the notes that are about Research
  Crafter, with a `--cause`.

A group is ready on one `correction`, `local-fix` or `silent-failure`, or at 3 occurrences of anything
else. Below that it is watched, so one slow command does not become an issue.

## From the log to a proposal

1. `crafter pilot draft` prints a Markdown draft per ready group: what happened, evidence, counts, what was asked.
2. Rewrite it: the title as the problem in plain words; the fix at the layer that prevents it (a kit part, a skill
   rule, a check, a CLI command, docs), not the place you noticed it. One root cause per issue.
3. Search for a duplicate with the command in the draft; add a comment with your evidence to an open issue instead
   of filing a second one.
4. **Ask the user before filing**, unless they told you to file. Then `crafter pilot filed <cause> --issue <url>`.
