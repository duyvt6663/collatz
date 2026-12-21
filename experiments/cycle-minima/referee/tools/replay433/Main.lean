/-
Replay a lean4export NDJSON export in a fresh environment with this toolchain's kernel, then report which
axioms the named declarations depend on. The replay step is the same call the official comparator makes
(`Comparator.runKernel` at tag v4.33.0); the axiom walk is added here.
Usage: replay433 <export.ndjson> <declaration name>...
-/
import Export.Parse
import Lean.Replay
open Lean

partial def collectAxioms (env : Kernel.Environment) (roots : List Name) : NameSet × Nat := Id.run do
  let mut seen : NameSet := {}
  let mut axioms : NameSet := {}
  let mut todo := roots.toArray
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    match env.find? n with
    | none => continue
    | some info =>
      if let .axiomInfo _ := info then axioms := axioms.insert n
      todo := todo ++ info.getUsedConstantsAsSet.toArray
  return (axioms, seen.size)

def main (args : List String) : IO UInt32 := do
  match args with
  | [] => IO.eprintln "usage: replay433 <export.ndjson> <name>..."; return 2
  | path :: names =>
    IO.println s!"kernel: Lean {Lean.versionString}"
    let h ← IO.FS.Handle.mk path .read
    let exported ← Export.parseStream (IO.FS.Stream.ofHandle h)
    IO.println s!"parsed {exported.constOrder.size} constants from the export"
    let mut constMap := exported.constMap
    -- The kernel adds Quot.mk, Quot.lift and Quot.ind itself when Quot is added.
    constMap := constMap.erase `Quot.mk |>.erase `Quot.lift |>.erase `Quot.ind
    let env ← Lean.mkEmptyEnvironment
    let env' ← env.replay constMap
    IO.println s!"REPLAY_OK: every exported declaration was accepted by the kernel"
    -- Look names up in the kernel's own environment (the result of the replay).
    let kenv := env'.toKernelEnv
    let mut rc : UInt32 := 0
    for s in names do
      let n := s.toName
      match kenv.find? n with
      | none => IO.println s!"MISSING {n}"; rc := 1
      | some info =>
        let (ax, reach) := collectAxioms kenv [n]
        let kind := match info with | .thmInfo _ => "theorem" | .defnInfo _ => "definition" | .axiomInfo _ => "axiom" | _ => "other"
        IO.println s!"ROOT {n} kind={kind} reachable_constants={reach} axioms={ax.toList}"
    return rc
