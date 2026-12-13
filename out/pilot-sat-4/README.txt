pilot-sat-4 member-facing outputs

RESULT.md                 plain-language summary, exact numbers, dead ends, caveats
certificates.json         all 121,817 finite stopping-time certificates for k=1..16
summary_by_k.csv          one-row-per-k certificate counts
summary_by_k.json         same counts plus metadata
verification.json         independent direct-run verification results
verification.log          short verification log
dead_ends.json            final-prefix-only and coefficient-only comparisons
generation.log            generator settings, hashes, and all per-k counts
*_stdout.txt, *_stderr.txt captured command output

Reproduce from repo root:
  bash experiments/pilot-sat-4/run_all.sh
