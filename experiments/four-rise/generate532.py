"""Generate the checked interval statements for the 532-bit calculation.

The table and every interval are checked in Lean. The work estimates
only control the subdivision of a complete rectangular grid.
"""
import argparse
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2] / "Collatz" / "FourRise" / "Size532"
MOD = "Collatz.FourRise.Size532"
NS = "Collatz.FourRise.Dyadic.Run532"
N, B, K, P, WIDTH = 532, 554, 556, 1088, 23
# Start of each window, maximum shift, bit growth
PLAN = [(2,1,1), (7,5,3), (23,15,9), (53,34,20), (107,68,40),
        (188,119,70), (320,202,119)]


def save(module, modules, ns, body):
    imports = "".join(f"import {MOD}.{name}\n" for name in modules)
    text = f"""{imports}
namespace {ns}

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 1200
set_option Elab.async false

{body.strip()}

end {ns}
"""
    path = ROOT / (module + ".lean")
    if not path.is_file() or path.read_text() != text:
        path.write_text(text)


def intervals(lo, hi, t, g):
    width = min(N,hi)-1
    rows = (N-2+t)//(t+1)
    cost = begin = 0
    for q in range(rows*N):
        i,s = divmod(q,N)
        for l in range(1,width+1):
            if s<=1+(t+1)*i or N<=s+l:
                cost += 2
            else:
                stop = N-s+min(g,(3*(N-s-l-1)+4)//5)
                cost += max(0,min(hi,stop)-max(lo,l+1)) + (18 if stop<hi else 6)
        at = (q+1)*width
        if cost>=1100000 or q+1==rows*N:
            yield begin,at
            begin,cost = at,0


def band(lo, hi, t, g):
    m = K-t
    r = m-WIDTH
    assert N+g <= r+lo and 3**t <= 2**(t+g) and g<=t
    name = f"Fall{lo}"
    ns = f"{NS}.{name}"
    save(name, ["Builder"], ns, f"""
noncomputable def table := {{ (codeData% {N+t} {m-2} {WIDTH} 6) with inv := top.inv }}
""")
    save(name+"Keys", [name], ns,
         f"sliceCheck (Windows.codes table {P} {m} {r}) count {m-2} batchSize 1 as directory")
    parts = []
    spans = list(intervals(lo,hi,t,g))
    args = f"{lo} {hi} {t} {g}"
    for i,(start,stop) in enumerate(spans):
        module = name+f"Part{i+1:02d}"
        parts.append(module)
        # Limit simultaneous reductions in the denser early rows of wide windows.
        budget = 3600
        if lo >= 53 and i == 0:
            budget = 1450
        elif lo >= 107:
            budget = 2600
        save(module,[name],ns,
             f"windowPart table {N} {B} {args} {r} from {start} to {stop} budget {budget} as part{i+1}")
    lines = ["  have h := part1"] + [f"  have h := h.append part{i+1}" for i in range(1,len(parts))]
    lines.append("  exact h")
    join = "\n".join(lines)
    save(name+"Proof",[name+"Keys",*parts],ns,f"""theorem coverage :
    Slice.Done (Windows.grid table {N} {B} {P} {K} {args} {r}) 0 (Windows.volume {N} {t} {hi}) := by
{join}

theorem limits : Windows.Limits {N} {K} {lo} {t} {g} :=
  ⟨by decide, by decide, by decide +kernel, by decide⟩

theorem checked : Windows.Band {N} {B} {P} {K} {args} (top.get {P}) :=
  Windows.finish (t := table) (r := {r}) (by decide) (by decide) (by decide) directory coverage""")
    print(name,len(spans),spans[-1][1])


def generate(through=None):
    branches = []
    for i,(lo,t,g) in enumerate(PLAN):
        last = i+1==len(PLAN)
        hi = 999 if last else PLAN[i+1][0]
        band(lo,hi,t,g)
        if lo == through and not last:
            return
        if not last:
            branches.append(f"  by_cases h{hi} : f < {hi}")
        bullet = "  " if last else "  · "
        cover = "Or.inr (by decide)" if last else f"Or.inl h{hi}"
        branches.append(f"{bullet}exact ⟨{lo}, {hi}, {t}, {g}, by omega, {cover}, Fall{lo}.limits, Fall{lo}.checked⟩")
    cases = "\n".join(branches)
    save("Complete",["Prefix532",*(f"Fall{l}Proof" for l,_,_ in PLAN)],NS,f"""
theorem complete : Cap 532 554 := by
  apply Windows.sound (P := 1088) (k := 556) (u := top.get 1088)
    (checkInv_sound inverse) (by decide) (by decide) (by decide) (cutoffs.mono (by decide))
  intro f hf
{cases}""")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--through", type=int, choices=[l for l,_,_ in PLAN],
                        help="stop after the window starting at this fall total")
    generate(parser.parse_args().through)
