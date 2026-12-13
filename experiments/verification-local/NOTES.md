# Running Angeltveit's verifier on a Mac (14 Dec 2026)

**What this is.** A free first rung before anyone spends money on extending the Collatz verification. We ran V. Angeltveit's open-source verifier ([github.com/vigleik0/collatz](https://github.com/vigleik0/collatz), commit 414cf39, GPL-3.0; paper [arXiv:2602.10466](https://arxiv.org/abs/2602.10466), unrefereed) on a MacBook's Apple M4 Pro GPU. The code is not copied here, because of its licence; the three changes we made locally are described below.

## Results (MAXBITS = N checks every n < 2^N; input case `3 2 2 9 0 0`)

- **2^36:** 18 kernel launches, hash 9052B9A8, about 4 s.
- **2^45:** 2,905 launches, 3 GPU-against-CPU spot checks passed, hash 305ADEA0, 45 s.
- **2^50:** 68,821 launches, 74 spot checks passed, hash B0113676, 708 s.

No starting value failed to converge (the program prints any case it cannot settle; it printed none). The hashes depend on the compile-time constants and are recorded so that another machine can compare.

## Scale

The author reports an RTX 3060 at 166 s (2^50), 3,636 s (2^55) and 24.4 h (2^60), roughly ×1.9 per extra bit. The M4 Pro is about 4.3 times slower. On this Mac:

- **2^60:** about 4–5 days of GPU time.
- **2^72:** about 4–35 years.

So the open range (2^71 to 2^72 and beyond) needs many GPUs: volunteers or donated time, not one laptop. See experiments/verification-cost/ESTIMATE.md.

## The three changes for macOS (OpenCL 1.2)

1. Include `<OpenCL/opencl.h>` instead of `<CL/cl.h>`, and link with `-framework OpenCL`.
2. Use `clCreateCommandQueue(ctx, device, 0, &err)` instead of `clCreateCommandQueueWithProperties`, which needs OpenCL 2.0.
3. In `compute_kernel2.cl`: declare the program-scope constants `__constant uint` instead of `const uint`, and define `ctz(x)` as `popcount(((x) & (~(x) + 1)) - 1)`, because OpenCL 1.2 has no `ctz`.

The program reads one case from standard input. For the whole range, use `echo "3 2 2 9 0 0" | ./collatz`.
