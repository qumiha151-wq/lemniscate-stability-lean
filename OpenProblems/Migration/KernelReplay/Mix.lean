import Lean

/- A space-saving check for applications mixing two kinds of Lean source.
The analytic library uses pre-module imports. A numerical file uses the
module system. Only its public interface is needed to apply its theorem.

The public file is produced by Lean after checking the private witnesses.
No entry in the import state is constructed by hand. Both passes go
through Lean's import routine and the combined import has trust level 0. -/
open Lean Lean.Elab

structure Inputs where
  legacy : Array String
  modules : Array String
deriving FromJson

def joinImports (a : Inputs) (opts : Options) (arts : NameMap ImportArtifacts) :
    IO Environment := do
  let old := a.legacy.map fun s => ({ module := s.toName } : Import)
  let pub := a.modules.map fun s => ({ module := s.toName, isExported := true } : Import)
  withImporting do
    let (_, st) ← (importModulesCore old .private arts).run
    let (_, st) ← (importModulesCore pub .exported arts).run st
    finalizeImport st (old ++ pub) opts 0 (leakEnv := true) (loadExts := true) (level := .private)

def audit (base : Environment) (opts : Options) (file : String) : IO Environment := do
  let start ← IO.monoMsNow
  let contents ← IO.FS.readFile file
  let (env,msgs) ← Lean.Elab.process contents base opts (some file)
  let mut bad := false
  for msg in msgs.toList do
    IO.println (← msg.toString)
    unless msg.severity == .information do bad := true
  let dt := (← IO.monoMsNow) - start
  IO.println s!"{file} {dt}ms"
  (← IO.getStdout).flush
  if bad then throw (IO.userError ("Lean diagnostic in " ++ file))
  return env

unsafe def main (args : List String) : IO Unit := do
  let stem::files := args | throw (IO.userError "expected a setup name and Lean input files")
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let start ← IO.monoMsNow
  let setup ← ModuleSetup.load (stem ++ ".setup.json")
  let s ← IO.FS.readFile (stem ++ ".inputs.json")
  let .ok a := Json.parse s >>= fromJson? (α:=Inputs)
    | throw (IO.userError "invalid inputs")
  let opts := ({} : Options).setBool `Elab.async false
  let base ← joinImports a opts setup.importArts
  IO.println s!"Imported {a.modules.size} modules in {(← IO.monoMsNow)-start}ms"
  (← IO.getStdout).flush
  let mut env := base.setMainModule stem.toName
  for file in files do
    env ← audit env opts file
  IO.println "All inputs checked."
