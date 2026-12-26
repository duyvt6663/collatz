# A packed residue sieve: every integer below $2^{36}$, and cycles through 68 local minima

[Cover.lean](../../Collatz/Floor36/Cover.lean) proves **`Collatz.Floor36.verifiedBelow_2pow36 : VerifiedBelow (2 ^ 36)`** by kernel computation alone, and [Through68.lean](../../Collatz/MCycles/Through68.lean) proves **`Collatz.MCycles.noMCyclesUpTo_68 : NoMCyclesUpTo 68`** from it with the grouped certificate and the eighteen two- and four-rise bounds already in the library. Neither has a hypothesis. Larger cycles and escaping trajectories remain open.

With those eighteen bounds the certificate gives 62 at a verified range of $2^{30}$, 68 at $2^{36}$ and 72 at $2^{40}$. The comparison used here passes at 68 and fails at 69 (`Floor36Bounds.check69_fails`).

## The check

The sieve of [ResidueSieve.lean](../../Collatz/ResidueSieve.lean) follows one integer at a time. In the kernel a loop iteration costs tens of microseconds whatever it does, while an operation on a number of 300,000 bits costs about five. So [PackedSieve.lean](../../Collatz/PackedSieve.lean) writes many members of a node side by side in one natural number, 72 bits each, and works on all of them at once.

- **One step with six operations.** With $o$ the parity of $y$, $T_1(y) = (y+o)/2 + o\,y$. On the packed number that is two additions, a shift, a subtraction and two bitwise ands (`step`, `step_pkf`).
- **Lanes that reload.** A lane follows a block of consecutive members. When the member it follows is below its start (`join_of_lt`), the lane takes the next one. A run then lasts about as long as the average block, not as long as its slowest member.
- **Groups.** Looking for the finished lanes costs fourteen operations, so it is done once every four steps (`loop`). How many members a lane has finished is not counted; it is read off the lane's current start when the run ends.
- **The kernel's own operations.** The loop is written with `Nat.add`, `Nat.land` and the like, which the kernel evaluates directly. Written with `+` and `&&&`, one round of an earlier version of the loop took 281 microseconds at 4,096 lanes; with the kernel's operations it took 168.

[PackedCover.lean](../../Collatz/PackedCover.lean) arranges the runs into a cover and removes members that need no run.

- **Joins for a whole class.** If the image of a node has a fixed residue modulo 3, 9, 27 or 81 and is not much larger than the member, every member joins a smaller start. These are the twelve tests of the library's sieve, stated for a class (`joinClosed`). They close about a quarter of the nodes the direct test leaves open.
- **A third of the members skipped.** A start that is $2 \bmod 3$ is the image of a smaller odd start, so the members of a node are split by $q \bmod 3$ and one of the three classes needs no run (`third`, `runOK`).

The cover is checked by Lean, not trusted. `openPaths` recomputes in the kernel which nodes a fixed number of levels below a node are still open, and compares them with the listed ones; a run with too few groups evaluates to `false`. `check_sound` and `covered_of_runs` turn the runs into `SubtreeCovered`.

## The generated files

`Collatz/Floor36/` holds `Defs.lean`, 52 files `Part*.lean` and `Cover.lean`. The root class $3 \bmod 4$ is split eight times, which leaves 52 open nodes; each is split seven more times in its own file, which leaves 3,111 open nodes with $2^{19}$ members below $2^{36}$ each. A run has 4,096 lanes of 43 members. There are 6,222 runs, of 310 groups on average and 750 at most, in 3,163 theorems; a theorem evaluates runs of at most 800 groups together.

To regenerate, from this folder:

```sh
cc -O2 -o cover cover.c
./cover 36 8 7 12 4 33000 > cover36.txt
python3 gen_cover.py 36 8 7 12 4 72 cover36.txt ../.. Floor36 800
```

The arguments of `cover` are the exponent of the bound, the two numbers of levels, the exponent of the number of lanes, the steps per group and the largest number of operations on packed numbers one run may take. It follows every member in plain C, records the number of groups each run needs, and reports the largest value a lane holds at the beginning of a group: 67 bits here, and a lane needs five bits more. `gen_cover.py` writes the Lean files; its sixth argument is the number of bits per lane, and its last is the largest number of groups one theorem may evaluate.

## Cost

With `lake build` and five threads on a laptop the 54 files and the certificate take four minutes: 11 minutes of processor time in user mode and 7 in system mode, at most 54 seconds for one file. A Lean process holds at most 1.7 GiB of its own memory.

The range below $2^{30}$ takes the same engine about a minute of processor time. The sieve of `ResidueSieve.lean` needed 93 minutes for that range when measured on the same machine.

The kernel keeps every intermediate value until a declaration ends, and the 800 groups a theorem may evaluate come to about a gibibyte of packed numbers. That is why `cover` limits a run and `gen_cover.py` limits a theorem. The generated files turn off asynchronous elaboration: with it the memory of a process grew with the number of theorems in its file, to 4.6 GiB for the largest file.

## Checks made outside Lean

A plain C loop with no cover finds every start below $2^{36}$ that is $3 \bmod 4$ falling below itself; the longest wait is 547 steps, at 12235060455, and the largest value has 67 bits. On a small floor Lean rejects a file with one group fewer on one run, with a class that needs a run marked as needing none, with one open node removed from a list, with lanes too narrow for the values, and with three steps per group where the cover was made for four.

## The range below $2^{40}$ and 78 local minima

[Floor40/Cover.lean](../../Collatz/Floor40/Cover.lean) proves **`Collatz.Floor40.verifiedBelow_2pow40 : VerifiedBelow (2 ^ 40)`** with the same engine, and [Through78.lean](../../Collatz/MCycles/Through78.lean) proves **`Collatz.MCycles.noMCyclesUpTo_78 : NoMCyclesUpTo 78`** from it with the twenty-four rise bounds and the rows of `noMCyclesUpTo_72`. Neither has a hypothesis. The comparison fails at 79 (`Floor40Bounds.check79_fails`). Larger cycles and escaping trajectories remain open.

`Collatz/Floor40/` holds `Defs.lean`, 530 files `Part*.lean` and `Cover.lean`. The root class is split twelve times, which leaves 530 open nodes; each is split seven more times in its own file, which leaves 35,527 open nodes with $2^{19}$ members each. They take 71,310 runs of 4,096 lanes in 39,741 kernel evaluations: 23,411,288 groups of four steps and $8.9 \cdot 10^8$ operations on packed numbers. The largest value at the beginning of a group has 78 bits, so a lane has 83.

```sh
./cover 40 12 7 12 4 33000 > cover40.txt
python3 gen_cover.py 40 12 7 12 4 83 cover40.txt ../.. Floor40 800
```

`cover` takes two optional arguments more, `first` and `last`. It then works out only the open nodes of the first level numbered `first` to `last - 1`, so that several processes can share the work; their outputs, concatenated in order, are the output of one process. Ten processes on 53 nodes each take six minutes on the laptop. The files of `Collatz/Floor40/` are what these commands write, byte for byte.

With `lake build` and eight threads the 532 files take 32 minutes: 154 minutes of processor time in user mode and 95 in system mode, at most 110 seconds for one file. A Lean process holds at most 1.6 GiB of its own memory. `leanchecker` accepts every module of the folder.

A plain C loop with no cover finds every start below $2^{40}$ that is $3 \bmod 4$ falling below itself; the longest wait is 550 steps, at 898696369947, and the largest value has 78 bits.
