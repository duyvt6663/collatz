# Research record

This folder is the research record of this repository in the ARA format
(https://github.com/ARA-Labs/Agent-Native-Research-Artifact). Research Crafter parses it locally and shows it as a
map; `crafter sync` uploads only the parsed result, never code or data.

| Path | Holds | Ids |
|---|---|---|
| `PAPER.md` | title and abstract | |
| `trace/exploration_tree.yaml` | the steps: questions, experiments, decisions, dead ends, pivots | N01… |
| `trace/narratives.json` | one plain-language paragraph per step | |
| `logic/ideas.md` | lines of attack and their status | I01… |
| `logic/claims.md` | falsifiable claims with sources | C01… |
| `logic/experiments.md` | what was run, with result tables in `evidence/tables/` | E01…, T01… |
| `logic/concepts.md` | terms a newcomer needs | K01… |
| `logic/solution/*.md` | recipes the work settled on | S01… |
| `logic/problem.md` | observations, gaps, key insight | O01…, G01… |
| `logic/related_work.md` | works the repo builds on | RW01… |
| `evidence/docs.md`, `evidence/figures.md` | documents and SVG figures | D01…, F01… |
| `logic/milestones.md` (optional) | deadlines the work answers to, and what each gates | M01… |
| `logic/objective.md` (optional) | how the project scores a result: `sum`, `best-of` or `milestone` | |

Fields marked `pending` are open: the map lists them. Check the folder with `crafter adopt --check`.
