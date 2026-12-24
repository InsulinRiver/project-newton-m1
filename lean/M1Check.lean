/-
  M1Check.lean — Project Newton M1, v6.1 route (iii) G4 BELT (trusted, ours). DRAFT 2026-11-12 (Newton).
  UNTESTED SYNTAX. NOT BUILT. NOT RUN.
  The PRIMARY G4 is m1check_export.py over the lean4export output (data only). This file is Jon's alternative
  (review l.76-77): it does NOT `import M1Solution`. It imports only `Lean`, and at run time loads the built
  .olean files as data with `importModules … (loadExts := false)`, so no Solution instance, attribute,
  elaborator or environment extension is live while this code is elaborated (B3, l.64-68).
  Run (plan): `LEAN_ABORT_ON_PANIC=1 lake env lean --run M1Check.lean`; PASS = exit 0 and the exact last line
  `M1CHECK PASS`. Any other outcome = REJECT (ERROR if it could not start).
  Equality is `Expr.equal` (strict; `==` on Expr is `Expr.eqv`, Expr.lean:808-812, Jon l.110). No whnf, no
  instantiateMVars, no unfolding. Axioms: its own walker over imported bodies, NOT `collectAxioms` (which
  reads a table stored in the Solution .olean, Jon l.69-71). It is a cross-check: nanoda hard-error (G7) is the
  primary axiom gate, and `collectAxioms`/`#print axioms` count as ONE source.
-/
import Lean
open Lean

def m1N : Name := `ArithS.M1Draft.m1
def propN : Name := `ArithS.M1Draft.M1Prop
def m1VN : Name := `ArithS.M1Draft.m1V
def propVN : Name := `ArithS.M1Draft.M1PropV
def allowedAx : List Name := [`propext, `Classical.choice, `Quot.sound]

/-- Axioms reachable from `root` through types and values (opaque values included), walking imported bodies. -/
def axiomsOf (env : Environment) (root : Name) : Except String (Array Name) := Id.run do
  let mut seen : NameSet := {}
  let mut work : Array Name := #[root]
  let mut axs : Array Name := #[]
  while h : work.size > 0 do
    let n := work.back
    work := work.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | return .error s!"constant not found: {n}"
    if let .axiomInfo _ := ci then axs := axs.push n
    let mut used := ci.type.getUsedConstants
    if let some v := ci.value? (allowOpaque := true) then used := used ++ v.getUsedConstants
    match ci with
    | .inductInfo v => used := used ++ v.ctors.toArray
    | .recInfo v => used := used ++ (v.rules.map (·.ctor)).toArray ++ (v.rules.foldl (fun a r => a ++ r.rhs.getUsedConstants) #[])
    | _ => pure ()
    for u in used do
      unless seen.contains u do work := work.push u
  return .ok axs

def fail (msg : String) : IO UInt32 := do
  IO.println s!"M1CHECK FAIL: {msg}"
  return 1

def main : IO UInt32 := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `M1Solution }] {} (loadExts := false)
  let some m1 := env.find? m1N | fail "m1 not found"
  unless m1 matches .thmInfo _ do return (← fail "m1 is not a theorem")
  unless m1.levelParams.isEmpty do return (← fail "m1 has universe parameters")
  unless m1.type.equal (.const propN []) do return (← fail "type of m1 is not Expr.equal to const M1Prop []")
  let some p := env.find? propN | fail "M1Prop not found"
  unless p matches .defnInfo _ do return (← fail "M1Prop is not a definition")
  unless p.levelParams.isEmpty && p.type.equal (.sort .zero) do return (← fail "M1Prop is not a level-free Prop")
  let some mv := env.find? m1VN | fail "m1V not found"
  unless mv matches .thmInfo _ do return (← fail "m1V is not a theorem")
  unless mv.levelParams == [`u] do return (← fail "m1V levelParams != [u]")
  unless mv.type.equal (.const propVN [.param `u]) do return (← fail "type of m1V is not Expr.equal to const M1PropV [u]")
  let some pv := env.find? propVN | fail "M1PropV not found"
  unless pv matches .defnInfo _ do return (← fail "M1PropV is not a definition")
  unless pv.levelParams == [`u] && pv.type.equal (.sort .zero) do return (← fail "M1PropV is not a Prop def.{u}")
  for root in [m1N, m1VN] do
    match axiomsOf env root with
    | .error e => return (← fail e)
    | .ok axs =>
      IO.println s!"M1CHECK axioms of {root}: {axs}"
      for a in axs do
        unless allowedAx.contains a do return (← fail s!"axiom not allowed: {a}")
  IO.println "M1CHECK PASS"
  return 0
