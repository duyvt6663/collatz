#!/usr/bin/env python3
"""Finite-state experiments for the Collatz shortcut ("Terras") map.

    T1(n) = n/2          if n is even
            (3n+1)/2     if n is odd

Input/output digit strings are written least-significant digit first (LSD first),
which is the natural direction for finite-state arithmetic with carries.

The script builds:
  * a deterministic Mealy-style finite-state transducer for base 2;
  * a nondeterministic finite-state relation transducer for base 3, plus its
    determinized paired-digit checker.  In base 3, the first output digit is
    not determined by any bounded prefix of the LSD-first input (the parity of
    the whole number chooses the branch), so there is no sequential bounded-
    delay deterministic transducer.  A finite-state *relation* does exist.

No external dependencies.  Run:
    python3 transducers.py --max-n 1048576 --out-dir out
"""

from __future__ import annotations

import argparse
import json
from collections import deque
from dataclasses import dataclass
from pathlib import Path
from typing import Dict, FrozenSet, Iterable, List, Optional, Sequence, Tuple


# ---------------------------------------------------------------------------
# Common helpers
# ---------------------------------------------------------------------------

def digits_lsd(n: int, base: int) -> List[int]:
    """Canonical LSD-first digits.  zero is represented by the one digit [0]."""
    if n < 0:
        raise ValueError("only nonnegative integers are represented")
    if n == 0:
        return [0]
    out: List[int] = []
    while n:
        n, d = divmod(n, base)
        out.append(d)
    return out


def from_digits_lsd(ds: Sequence[int], base: int) -> int:
    n = 0
    for d in reversed(ds):
        n = n * base + d
    return n


def direct_shortcut(n: int) -> int:
    """Direct arithmetic reference, deliberately independent of the automata."""
    if n % 2 == 0:
        return n // 2
    return (3 * n + 1) // 2


# ---------------------------------------------------------------------------
# Base 2: deterministic one-pass transducer
# ---------------------------------------------------------------------------

class Base2ShortcutTransducer:
    """A deterministic finite-state transducer with no lookahead.

    State names:
      start       : before the first input bit
      even        : first bit was 0; emit later input bits shifted down one
      odd_c0/1/2  : first bit was 1; c is the carry in 3*n+1 while its bit 0
                    has already been discarded (because T1 divides by 2).

    On an input bit the transition emits a finite output string (possibly empty).
    At end-of-input, ``flush`` emits the remaining carry bits in the odd mode.
    """

    STATES: Tuple[str, ...] = ("start", "even", "odd_c0", "odd_c1", "odd_c2")

    def __init__(self) -> None:
        self.transitions: Dict[Tuple[str, int], Tuple[str, Tuple[int, ...]]] = {}
        for bit in (0, 1):
            if bit == 0:
                self.transitions[("start", bit)] = ("even", ())
            else:
                # 3*1+1 = 4 = binary 100: discard bit 0 (which is 0), carry=2.
                self.transitions[("start", bit)] = ("odd_c2", ())
        for bit in (0, 1):
            self.transitions[("even", bit)] = ("even", (bit,))
        for c in (0, 1, 2):
            for bit in (0, 1):
                s = 3 * bit + c
                self.transitions[(f"odd_c{c}", bit)] = (
                    f"odd_c{s // 2}",
                    (s & 1,),
                )

    def run(self, bits: Sequence[int]) -> Tuple[str, Tuple[int, ...]]:
        if not bits:
            raise ValueError("at least one input digit is required")
        state = "start"
        out: List[int] = []
        for bit in bits:
            if bit not in (0, 1):
                raise ValueError(f"not a binary digit: {bit}")
            state, emitted = self.transitions[(state, bit)]
            out.extend(emitted)
        if state.startswith("odd_c"):
            c = int(state[-1])
            while c:
                out.append(c & 1)
                c >>= 1
        return state, tuple(out)

    def reachable_states(self) -> set[str]:
        seen = {"start"}
        q = deque(["start"])
        while q:
            state = q.popleft()
            for bit in (0, 1):
                nxt, _ = self.transitions[(state, bit)]
                if nxt not in seen:
                    seen.add(nxt)
                    q.append(nxt)
        return seen


# ---------------------------------------------------------------------------
# Base 3: finite-state relation, and a deterministic paired-digit checker
# ---------------------------------------------------------------------------

Base3NFAState = Tuple[int, int, int]  # (branch b, carry c, parity p)


def base3_nfa_step(state: Base3NFAState, x: int, y: int) -> Optional[Base3NFAState]:
    """One transition of the base-3 relation NFA.

    A state is (b, c, p):
      b = guessed branch: 0 means n even, 1 means n odd;
      p = parity (sum of input digits so far) mod 2;
      c = carry in the digitwise identity

            2*Q = (1+2b)*N + b,

      with recurrence 2*y_i - (1+2b)*x_i + c_i = 3*c_{i+1},
      starting from c_0 = -b.

    At end of the padded input/output pair we require c=0 and p=b.
    """
    b, c, p = state
    rhs = 2 * y - (1 + 2 * b) * x + c
    if rhs % 3 != 0:
        return None
    return (b, rhs // 3, (p + x) % 2)


BASE3_NFA_STARTS: FrozenSet[Base3NFAState] = frozenset({(0, 0, 0), (1, -1, 0)})


def base3_nfa_accepting(state: Base3NFAState) -> bool:
    b, c, p = state
    return c == 0 and p == b


class Base3RelationTransducer:
    """Nondeterministic finite-state transducer/relation for base 3.

    It reads pairs (input digit, output digit).  The branch is guessed at the
    start and checked against the parity of the whole input.  This is a finite
    transducer in the relational sense, but not a deterministic sequential
    one-pass transducer.
    """

    def __init__(self) -> None:
        # Explore the reachable NFA states and record the transition relation.
        self.states: set[Base3NFAState] = set(BASE3_NFA_STARTS)
        q = deque(BASE3_NFA_STARTS)
        self.transitions: Dict[Tuple[Base3NFAState, int, int], Base3NFAState] = {}
        while q:
            state = q.popleft()
            for x in range(3):
                for y in range(3):
                    nxt = base3_nfa_step(state, x, y)
                    if nxt is not None:
                        self.transitions[(state, x, y)] = nxt
                        if nxt not in self.states:
                            self.states.add(nxt)
                            q.append(nxt)
        self.start_subset = BASE3_NFA_STARTS
        self.accepting_states = {s for s in self.states if base3_nfa_accepting(s)}

    def _next_subset(
        self, cur: FrozenSet[Base3NFAState], x: int, y: int
    ) -> FrozenSet[Base3NFAState]:
        return frozenset(
            t for s in cur for t in [base3_nfa_step(s, x, y)] if t is not None
        )

    def determinized_live_states(self) -> set[FrozenSet[Base3NFAState]]:
        """Reachable nonempty subsets of NFA states under paired digits."""
        start = self.start_subset
        seen = {start}
        q = deque([start])
        while q:
            cur = q.popleft()
            for x in range(3):
                for y in range(3):
                    nxt = self._next_subset(cur, x, y)
                    if nxt and nxt not in seen:
                        seen.add(nxt)
                        q.append(nxt)
        return seen

    def _build_total_pair_dfa(self) -> None:
        """Precompute the totalized determinized pair automaton for fast tests."""
        live = sorted(self.determinized_live_states(), key=repr)
        subset_id = {s: i for i, s in enumerate(live)}
        self._pair_dead = len(live)
        self._pair_start = subset_id[self.start_subset]
        self._pair_accept = [
            any(base3_nfa_accepting(s) for s in subset) for subset in live
        ]
        self._pair_trans: Dict[Tuple[int, int, int], int] = {}
        for sid, subset in enumerate(live):
            for x in range(3):
                for y in range(3):
                    nxt = self._next_subset(subset, x, y)
                    self._pair_trans[(sid, x, y)] = (
                        subset_id[nxt] if nxt else self._pair_dead
                    )

    def accepts_pair(self, n: int, q: int) -> bool:
        """Run the precomputed determinized checker on padded paired digits."""
        if not hasattr(self, "_pair_trans"):
            self._build_total_pair_dfa()
        xn = digits_lsd(n, 3)
        yq = digits_lsd(q, 3)
        length = max(len(xn), len(yq))
        xn.extend([0] * (length - len(xn)))
        yq.extend([0] * (length - len(yq)))
        cur = self._pair_start
        for x, y in zip(xn, yq):
            cur = self._pair_trans[(cur, x, y)]
            if cur == self._pair_dead:
                return False
        return self._pair_accept[cur]

    def live_state_count_including_dead(self) -> int:
        # The totalized pair automaton has one additional rejecting sink for
        # pairs with no surviving branch.
        return len(self.determinized_live_states()) + 1


# ---------------------------------------------------------------------------
# Verification
# ---------------------------------------------------------------------------

def verify_base2(max_n: int) -> dict:
    m = Base2ShortcutTransducer()
    mismatches: List[dict] = []
    parity_counts = {0: 0, 1: 0}
    max_input_bits = 0
    max_output_bits = 0
    total_input_bits = 0
    total_output_bits = 0
    for n in range(1, max_n):
        bits = digits_lsd(n, 2)
        _, out = m.run(bits)
        got = from_digits_lsd(out, 2)
        want = direct_shortcut(n)
        if got != want:
            mismatches.append(
                {"n": n, "binary_lsd": bits, "automaton": got, "direct": want}
            )
            if len(mismatches) >= 10:
                break
        parity_counts[n & 1] += 1
        max_input_bits = max(max_input_bits, len(bits))
        max_output_bits = max(max_output_bits, len(out))
        total_input_bits += len(bits)
        total_output_bits += len(out)
    return {
        "automaton": "base2_deterministic_mealy",
        "state_count": len(m.STATES),
        "states": list(m.STATES),
        "reachable_state_count": len(m.reachable_states()),
        "reachable_states": sorted(m.reachable_states()),
        "input_domain": f"1 <= n < {max_n}",
        "numbers_tested": max_n - 1,
        "mismatches": len(mismatches),
        "mismatch_examples": mismatches,
        "parity_counts": parity_counts,
        "max_input_bits": max_input_bits,
        "max_output_bits": max_output_bits,
        "mean_input_bits": total_input_bits / (max_n - 1),
        "mean_output_bits": total_output_bits / (max_n - 1),
    }


def verify_base3(max_n: int) -> dict:
    r = Base3RelationTransducer()
    accepts = 0
    wrong_q_rejected = 0
    wrong_q_checked = 0
    mutation_rejected = 0
    mutation_checked = 0
    exhaustion_checked = 0
    exhaustion_accepted = 0
    first_failure: Optional[dict] = None

    for n in range(1, max_n):
        want = direct_shortcut(n)
        if r.accepts_pair(n, want):
            accepts += 1
        elif first_failure is None:
            first_failure = {"kind": "correct_q_rejected", "n": n, "q": want}

        # Negative controls: q-1 and q+1 (when nonnegative) must be rejected.
        for q_bad in (want - 1, want + 1):
            if q_bad < 0:
                continue
            wrong_q_checked += 1
            if not r.accepts_pair(n, q_bad):
                wrong_q_rejected += 1
            elif first_failure is None:
                first_failure = {"kind": "wrong_q_accepted", "n": n, "q": q_bad}

        # Deterministic sample of one-output-digit mutations over the full
        # range.  The complete positive run above is still exhaustive.
        if n < 2000 or n % 997 == 0:
            yq = digits_lsd(want, 3)
            for i in range(len(yq)):
                bad = list(yq)
                bad[i] = (bad[i] + 1) % 3
                q_bad = from_digits_lsd(bad, 3)
                if q_bad == want:
                    continue
                mutation_checked += 1
                if not r.accepts_pair(n, q_bad):
                    mutation_rejected += 1
                elif first_failure is None:
                    first_failure = {
                        "kind": "mutated_q_accepted",
                        "n": n,
                        "q": q_bad,
                        "original_q": want,
                        "digit_index": i,
                    }
        if first_failure is not None:
            break

    # Exhaustively search a small q window to check that the relation has one
    # accepted output, not merely that it accepts the direct answer.
    uniqueness_failures: List[dict] = []
    for n in range(1, 201):
        want = direct_shortcut(n)
        accepted = [q for q in range(0, 2 * n + 8) if r.accepts_pair(n, q)]
        exhaustion_checked += 1
        exhaustion_accepted += len(accepted)
        if accepted != [want]:
            uniqueness_failures.append({"n": n, "direct": want, "accepted": accepted})

    live = r.determinized_live_states()
    return {
        "automaton": "base3_nondeterministic_relation_plus_subset_checker",
        "nfa_state_count": len(r.states),
        "nfa_states": sorted(r.states),
        "nfa_transition_count": len(r.transitions),
        "nfa_start_subset": sorted(r.start_subset),
        "nfa_accepting_state_count": len(r.accepting_states),
        "nfa_accepting_states": sorted(r.accepting_states),
        "determinized_live_state_count": len(live),
        "determinized_live_states": [sorted(s) for s in sorted(live, key=repr)],
        "determinized_total_state_count_including_dead": len(live) + 1,
        "input_domain": f"1 <= n < {max_n}",
        "numbers_tested": max_n - 1,
        "correct_outputs_accepted": accepts,
        "wrong_q_checked_neighbors": wrong_q_checked,
        "wrong_q_rejected_neighbors": wrong_q_rejected,
        "mutated_q_checked": mutation_checked,
        "mutated_q_rejected": mutation_rejected,
        "small_q_window_exhausted_for_n": 200,
        "small_q_window_exhaustion_checks": exhaustion_checked,
        "small_q_window_total_accepted_qs": exhaustion_accepted,
        "small_q_window_uniqueness_failures": uniqueness_failures,
        "first_failure": first_failure,
    }


def write_automaton_dump(path: Path, b2: Base2ShortcutTransducer, b3: Base3RelationTransducer) -> None:
    lines: List[str] = []
    lines.append("# Base-2 deterministic transducer")
    lines.append(f"state_count={len(b2.STATES)}")
    lines.append("states=" + ",".join(b2.STATES))
    lines.append("transitions (state,input)->(next,output_lsd):")
    for (state, bit), (nxt, out) in sorted(b2.transitions.items()):
        lines.append(f"  ({state},{bit}) -> ({nxt},{list(out)})")
    lines.append("final flushing:")
    lines.append("  even -> []")
    for c in (0, 1, 2):
        bits: List[int] = []
        cc = c
        while cc:
            bits.append(cc & 1)
            cc >>= 1
        lines.append(f"  odd_c{c} -> {bits}")
    lines.append("")
    lines.append("# Base-3 nondeterministic relation")
    lines.append(f"nfa_state_count={len(b3.states)}")
    lines.append("states_branch_carry_parity=" + repr(sorted(b3.states)))
    lines.append(f"nfa_transition_count={len(b3.transitions)}")
    lines.append("accepting_states=" + repr(sorted(b3.accepting_states)))
    lines.append("")
    lines.append("# Base-3 determinized paired-digit relation checker")
    live = b3.determinized_live_states()
    lines.append(f"live_subset_state_count={len(live)}")
    lines.append(f"total_state_count_including_dead={len(live)+1}")
    for s in sorted(live, key=repr):
        lines.append("subset=" + repr(sorted(s)))
    path.write_text("\n".join(lines) + "\n")


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--max-n", type=int, default=2**20,
                    help="test positive n with n < MAX_N (default: 2^20)")
    ap.add_argument("--out-dir", type=Path, default=Path("out"))
    args = ap.parse_args()
    if args.max_n < 2:
        raise SystemExit("--max-n must be at least 2")
    args.out_dir.mkdir(parents=True, exist_ok=True)

    b2_machine = Base2ShortcutTransducer()
    b3_machine = Base3RelationTransducer()
    write_automaton_dump(args.out_dir / "automata.txt", b2_machine, b3_machine)

    b2 = verify_base2(args.max_n)
    b3 = verify_base3(args.max_n)
    result = {
        "definition": "T1(n)=n/2 if even, (3n+1)/2 if odd; digits LSD first",
        "max_n_exclusive": args.max_n,
        "base2": b2,
        "base3": b3,
        "note": (
            "base3 has no deterministic one-pass bounded-delay sequential "
            "transducer for this parity-dependent map; the reported base3 "
            "object is a nondeterministic finite-state relation over paired "
            "input/output digits. The base-2 object is deterministic."
        ),
    }
    (args.out_dir / "verification.json").write_text(json.dumps(result, indent=2) + "\n")

    with (args.out_dir / "base2_verify.log").open("w") as f:
        f.write("base-2 deterministic transducer verification\n")
        f.write(f"states={b2['state_count']}, reachable={b2['reachable_state_count']}\n")
        f.write(f"tested={b2['numbers_tested']} positive n below {args.max_n}\n")
        f.write(f"mismatches={b2['mismatches']}\n")
        f.write(f"max_input_bits={b2['max_input_bits']}, max_output_bits={b2['max_output_bits']}\n")
        f.write("PASS\n" if b2["mismatches"] == 0 else "FAIL\n")
    with (args.out_dir / "base3_verify.log").open("w") as f:
        f.write("base-3 finite-state relation verification\n")
        f.write(f"nfa_states={b3['nfa_state_count']}, determinized_live={b3['determinized_live_state_count']}, total_with_dead={b3['determinized_total_state_count_including_dead']}\n")
        f.write(f"tested={b3['numbers_tested']} positive n below {args.max_n}\n")
        f.write(f"correct_outputs_accepted={b3['correct_outputs_accepted']}\n")
        f.write(f"wrong_neighbors_checked={b3['wrong_q_checked_neighbors']}, rejected={b3['wrong_q_rejected_neighbors']}\n")
        f.write(f"mutated_outputs_checked={b3['mutated_q_checked']}, rejected={b3['mutated_q_rejected']}\n")
        f.write(f"first_failure={b3['first_failure']}\n")
        ok = (
            b3["correct_outputs_accepted"] == b3["numbers_tested"]
            and b3["wrong_q_checked_neighbors"] == b3["wrong_q_rejected_neighbors"]
            and b3["mutated_q_checked"] == b3["mutated_q_rejected"]
            and not b3["small_q_window_uniqueness_failures"]
            and b3["first_failure"] is None
        )
        f.write("PASS\n" if ok else "FAIL\n")

    print(json.dumps({"base2": b2, "base3": b3}, indent=2))


if __name__ == "__main__":
    main()
