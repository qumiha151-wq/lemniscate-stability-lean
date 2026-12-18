"""One-pass project replay with Lean.Environment.replay after a successful build.
No project declarations are imported. Mathlib and Lean dependencies stay shared.
Run inside lake env with the project as the current directory.
"""
from pathlib import Path
import sys, os, re, json, subprocess, tempfile

code = r"""
set_option maxHeartbeats 0
open Lean Elab Command in
run_cmd do
  let lines ← IO.FS.lines "files.txt"
  let mut base ← getEnv
  let mut modules : Nat := 0
  let mut total : Nat := 0
  let mut skip : Nat := 0
  let mut directAxioms : Nat := 0
  let mut duplicates : Nat := 0
  for line in lines do
    if line.isEmpty then continue
    let filenames := (line.splitOn "|").toArray.map System.FilePath.mk
    let parts ← readModuleDataParts filenames
    if h : parts.size = 0 then
      throwError "No module data at {line}"
    else
      let d := parts[parts.size - 1].1
      let mut newConstants : Std.HashMap Name ConstantInfo := {}
      for n in d.constNames, ci in d.constants do
        if n != ci.name then
          throwError "Unexpected name at {n}"
        if ci.isUnsafe || ci.isPartial then
          unless n.toString == "LengthGrowth.ActualFlow.largerBandAction._unsafe_rec" do
            throwError "Unrecognized auxiliary {n}"
          IO.println s!"Compiler-side entry {n} excluded before replay"
          skip := skip + 1
          continue
        else
          if let .axiomInfo _ := ci then
            directAxioms := directAxioms + 1
            throwError "Project axiom at {n}"
          if let some old := base.toKernelEnv.find? n then
            match old, ci with
            | .thmInfo first, .thmInfo next =>
              unless first.type == next.type && first.levelParams == next.levelParams &&
                  first.all == next.all do throwError "Conflicting theorem {n}"
              let fresh := Name.num (Name.mkSimple "RecheckedPrivateProof") duplicates
              if (base.toKernelEnv.find? fresh).isSome || newConstants.contains fresh then
                throwError "Recheck name {fresh} is already used"
              let copy := ConstantInfo.thmInfo {next with name := fresh, all := [fresh]}
              newConstants := newConstants.insert fresh copy
              IO.println s!"Rechecking {n} from {filenames[0]?.bind System.FilePath.fileName} as {fresh}"
              duplicates := duplicates + 1
            | _, _ => throwError "Unexpected duplicate at {n}"
          total := total + 1
        newConstants := newConstants.insert n ci
      base ← base.replay newConstants
      modules := modules + 1
      if modules % 25 == 0 then
        IO.println s!"Replayed {modules} modules, {total} safe entries"
  if modules == 0 || total == 0 then
    throwError "No entries to check"
  logInfo m!"Kernel replay passed for {modules} modules and {total} safe entries. {skip} unsafe or partial entries skipped, {directAxioms} project axioms, {duplicates} duplicate theorem proofs rechecked under fresh names."
"""


def replay(root, out, names, compiler, env=None, setup=None, temp=None):
    files = []
    imports = set()
    done = set()
    project = set(names)
    for mod in names:
        if not re.fullmatch(r"\w+(?:\.\w+)+", mod):
            raise ValueError(mod)
        rel = Path(*mod.split("."))
        src = (root/rel).with_suffix(".lean")
        for target in re.findall(r"^(?:public )?import (\S+)", src.read_text("utf-8-sig"), re.M):
            if target not in project:
                if target.split(".")[0] not in {"Init", "Std", "Mathlib", "Lean", "Batteries", "Aesop", "Qq"}:
                    raise ValueError("Unexpected import " + target)
                if not re.fullmatch(r"\w+(?:\.\w+)*", target):
                    raise ValueError("Unexpected import spelling " + target)
                imports.add(target)
            elif target not in done:
                raise ValueError("Input not in dependency order " + target)
        obj = (out/rel).with_suffix(".olean").resolve()
        if not obj.is_file():
            raise FileNotFoundError(obj)
        paths = [str(obj)]
        for suffix in (".server", ".private"):
            p = Path(str(obj)+suffix)
            if p.is_file():
                paths.append(str(p))
        files.append("|".join(paths))
        done.add(mod)
    with tempfile.TemporaryDirectory(dir=temp) as t:
        here = Path(t).resolve()
        (here/"files.txt").write_bytes(("\n".join(files)+"\n").encode())
        imports.add("Lean.Replay")
        header = "".join("import "+k+"\n" for k in sorted(imports))
        (here/"Review.lean").write_bytes((header+code).encode())
        cmd = [str(compiler), "-j1", "-s65536", "-M9300"]
        if setup is not None:
            cfg = dict(setup, name="Review", isModule=False)
            assert all(k.startswith("Mathlib.") for k in cfg["importArts"])
            (here/"Review.setup.json").write_bytes(json.dumps(cfg).encode())
            cmd += ["--setup", "Review.setup.json"]
        p = subprocess.run(cmd+["Review.lean"], cwd=here, env=env, capture_output=True)
        output = (p.stdout+p.stderr).decode("utf8", "replace")
        print(output, end="", flush=True)
        if p.returncode or f"Kernel replay passed for {len(names)} modules" not in output:
            raise RuntimeError(f"Replay failed (Lean exit code {p.returncode})")
        return output


if __name__ == "__main__":
    report = json.loads(Path(__file__).with_name("verification.json").read_bytes())
    names = [row["module"] for row in report["modules"]]
    root = Path.cwd()
    replay(root, root/".lake/build/lib/lean", names, "lean")
