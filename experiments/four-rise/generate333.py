"""Write the eight independent dyadic bands for the 333-bit computation.

Work counters choose file boundaries only. A complete cover is checked in
Lean at each join and again when the eight powers of two are assembled.
"""
from pathlib import Path
import sys

N, B = 333, 354
P, K, WIDTH = N+B+2, B+2, 21
ROOT = Path(__file__).resolve().parents[2] / "Collatz" / "FourRise" / "Size333"
MOD = "Collatz.FourRise.Size333"
NS = "Collatz.FourRise.Dyadic.Run333"
SCALES = [1,2,4,8,16,32,64,128]

def save(module, modules, ns, body):
    path = ROOT / (module + ".lean")
    imports = "".join(f"import {MOD}.{name}\n" for name in modules)
    text = f"""{imports}
namespace {ns}

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option Elab.async false

{body.strip()}

end {ns}
"""
    if not path.is_file() or path.read_text() != text:
        path.write_text(text)

def intervals(w):
    width = 4*w-1
    rows = (N-2*w-1+w-1)//w
    end = rows*N*width
    # Keep dense parts small enough to resume without replaying a whole band.
    cost = begin = 0
    for q in range(rows*N):
        i,s = divmod(q,N)
        u = N-s
        near = u < 5*w-1
        top = u+w-1 if near else 4*w
        for l in range(1,width+1):
            if s<=1+w*i or u<2*w or u<=l:
                cost += 3
            else:
                cost += max(0,top-max(2*w,l+1)) + (25 if near else 10)
        at = (q+1)*width
        if cost>=1100000 or at==end:
            yield begin,at
            begin,cost = at,0

def band(w):
    m = K-(w-1)
    r = m-WIDTH
    name = f"Scale{w}"
    ns = f"{NS}.{name}"
    tab = "top" if w==1 else f"{{ (alignedData% {N+w-1} {m-2} {WIDTH} 4) with inv := top.inv }}"
    save(name, ["Grid"], ns, f"""noncomputable def table := {tab}""")
    save(name+"Keys", [name], ns,
         f"sliceCheck (Pieces.keys table {P} {m} {r}) count {m-2} batchSize 1 as directory")
    parts = []
    spans = list(intervals(w))
    for i,(start,stop) in enumerate(spans):
        module = name+f"Part{i+1:02d}"
        parts.append(module)
        # The first rows of wide bands have more live candidates per query.
        # Split these reductions more finely to limit peak memory.
        budget = 5100
        if w>=16 and i==0:
            budget = 2400
        elif w>=32:
            budget = 3200
        save(module,[name],ns,
             f"gridPart table {N} {B} {r} {w} from {start} to {stop} budget {budget} as part{i+1}")
    lines = ["  have h := part1"] + [f"  have h := h.append part{i+1}" for i in range(1,len(parts))]
    lines.append("  exact h")
    join = "\n".join(lines)
    save(name+"Proof",[name+"Keys",*parts],ns,f"""theorem coverage :
    Slice.Done (Pieces.atCell table {N} {B} {P} {K} {r} {w}) 0 (Pieces.volume {N} {w}) := by
{join}

theorem checked : Band {N} {B} {P} {K} (top.get {P}) {w} :=
  Pieces.finish (t := table) (r := {r}) (by decide) (by decide) (by decide) (by decide)
    directory coverage""")
    print(name,len(spans),spans[-1][1])

def conclusion():
    claims = "\n".join(f"  · exact Scale{w}.checked" for w in SCALES)
    save("Complete",["Prefix333",*(f"Scale{w}Proof" for w in SCALES)],NS,f"""theorem complete : Cap 333 354 := by
  apply sound (P := 689) (k := 356) (u := top.get 689)
    (checkInv_sound inverse) (by decide) (by decide) (by decide) (cutoffs.mono (by decide))
  intro j hj
  have hj' : j < 8 := by
    by_contra! h
    have : (256 : ℕ) ≤ 2^j :=
      Nat.pow_le_pow_right (n := 2) (by decide) (show 8 ≤ j from h)
    omega
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega)
    with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
{claims}""")

if __name__ == "__main__":
    if sys.argv[1:] == ["--all"]:
        for w in SCALES:
            band(w)
        conclusion()
    elif len(sys.argv)>1:
        for number in sys.argv[1:]:
            w = int(number)
            if w not in SCALES:
                sys.exit("expected one of the eight powers of two")
            band(w)
    else:
        band(1)
