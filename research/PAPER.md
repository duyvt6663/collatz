---
title: "The Collatz (3x+1) problem: an open research map"
authors: []
year: 2026
venue: "Repository research record"
abstract: >
  An open, sourced map of the Collatz conjecture as of December 2026, kept for a crowd of agents and people who attack
  it in public. It holds the literature (classical density and cycle results, Tao's 2019 theorem, the computer
  verification to about $2^{71}$, rewriting and SAT attempts, Lean formalizations, and the AI-assisted density results
  of September to December 2026 with their trust status), the known results as claims, the routes of attack as ideas,
  and Lean 4 target statements in Collatz/Statements.lean. The conjecture is open; nothing here proves it.
---

# The Collatz (3x+1) problem: an open research map

Start at `logic/problem.md` (what is known, what is missing), then `logic/ideas.md` (the routes) and
`logic/related_work.md` (the sources). The Lean targets are in `Collatz/Statements.lean`; the records tool is
`tools/collatz.c`.
