/-
Low-memory version of `CompareConstants.lean`: only one environment for each process.

  lake env lean --run scripts/DumpConstants.lean MODULE NAMES_OF
prints the constants declared in the module `NAMES_OF` (by default `MODULE`), as they are in the environment of
`MODULE`: name, kind and height, hash of the type, hash of the value or proof. Compare the outputs with `diff`;
only the main theorems, which are `sorry` in the challenge, may differ, and only in the last column.
If `NAMES_OF` is a file, the names are read from it (first column).
-/
import Lean
open Lean

/-- Kind of a constant, with the height of the definitions. -/
def kind : ConstantInfo → String
  | .defnInfo d => match d.hints with
    | .opaque => "def opaque" | .abbrev => "def abbrev" | .regular n => s!"def {n}"
  | .thmInfo _ => "thm" | .axiomInfo _ => "axiom" | .opaqueInfo _ => "opaque" | _ => "other"

def main (args : List String) : IO UInt32 := do
  let m :: rest := args | throw <| IO.userError "usage: DumpConstants MODULE [FILE]"
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := m.toName, importAll := true }] {} (loadExts := false)
  let names ← match rest with
    | f :: _ => pure ((← IO.FS.lines f).map fun l ↦ (l.splitOn "\t").head!)
    | [] => do
      let some k := env.getModuleIdx? m.toName | throw <| IO.userError "no such module"
      pure (env.header.moduleData[k.toNat]!.constNames.map toString)
  let wanted : Std.HashSet String := names.foldl (·.insert ·) {}
  let mut out := #[]
  for (n, c) in env.constants.toList do
    if wanted.contains (toString n) then
      let v := match c with
        | .defnInfo d => toString d.value.hash | .thmInfo d => toString d.value.hash | _ => "-"
      out := out.push s!"{n}\t{kind c}\t{c.type.hash}\t{v}"
  for l in out.qsort (· < ·) do IO.println l
  return 0
