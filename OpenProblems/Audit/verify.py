#!/usr/bin/env python3
"""Check the recorded library inputs and axiom reports using Python 3.10+.

No third-party Python packages are required. Default mode reads the source
tree and archived Lean output only. Pass --check-axioms for a fresh Lean run.
Use --build to run Lake first. See README.zh.md for dependencies and scope.
"""
import argparse
import csv
from collections import Counter
from graphlib import TopologicalSorter
import hashlib
import io
import json
from contextlib import nullcontext
from pathlib import Path, PurePosixPath
import re
import subprocess
import sys
import tempfile
import zipfile

AUDIT = Path(__file__).resolve().parent
TOOLCHAIN = "leanprover/lean4:v4.33.1"
ALLOWED = ["propext", "Classical.choice", "Quot.sound"]
COLUMNS = ["module", "source_sha256", "olean_sha256", "build_record",
           "declarations", "theorems", "axioms", "extra_uses", "unsafe"]
COLUMNS += [f"mask{i}" for i in range(8)]
IMPORT = re.compile(r"^(?:public |private |meta |public meta )*import\s+(\S+)", re.M)
NAME = re.compile(r"[A-Za-z_][A-Za-z_0-9]*(?:\.[A-Za-z_][A-Za-z_0-9]*)*")
EXTERNAL = {"Mathlib", "Lean", "Init", "Std", "Batteries"}


def require(condition, why):
    if not condition:
        raise ValueError(str(why))


def sha(b):
    return hashlib.sha256(b).hexdigest()


def git_blob(b):
    return hashlib.sha1(b"blob " + str(len(b)).encode() + b"\0" + b).hexdigest()


def canonical(o):
    return sha(json.dumps(o, sort_keys=True, separators=(",", ":")).encode())


def prefix(name):
    return name.split(".")[0]


def safe_relative(path):
    p = PurePosixPath(path)
    require(not p.is_absolute() and ".." not in p.parts and
            "\\" not in path and ":" not in path, path)
    return p


def read_checked(path, expected, digest=sha):
    raw = path.read_bytes()
    if digest(raw) == expected:
        return raw
    # Git on Windows may have checked out LF files with CRLF endings.
    clean = raw.replace(b"\r\n", b"\n")
    for candidate in (clean, clean.replace(b"\n", b"\r\n")):
        if digest(candidate) == expected:
            return candidate
    raise ValueError(f"hash mismatch: {path}")


def split_tsv(raw):
    return csv.reader(io.StringIO(raw.decode("utf-8")), delimiter="\t", strict=True)


def validate_counts(name, values):
    require(len(values) == 13 and all(type(x) is int and x >= 0 for x in values), name)
    total, theorems, own, extra, unsafe, *masks = values
    require(not own and not extra, f"axiom use outside policy: {name}")
    require(total == sum(masks) and total >= max(theorems, unsafe), name)


def counts(rows):
    return dict(modules=len(rows), declarations=sum(v[0] for v in rows.values()),
                theorems=sum(v[1] for v in rows.values()),
                axioms=sum(v[2] for v in rows.values()),
                extra_uses=sum(v[3] for v in rows.values()),
                unsafe=sum(v[4] for v in rows.values()),
                masks=[sum(v[i] for v in rows.values()) for i in range(5, 13)])


def load_modules(summary):
    sources, objects, expected, kinds = {}, {}, {}, Counter()
    for project, info in summary["projects"].items():
        require(NAME.fullmatch(project) and "." not in project, project)
        group = {}
        for file, digest in info["tables"].items():
            rows = split_tsv(read_checked(AUDIT / safe_relative(file), digest))
            require(next(rows) == COLUMNS, file)
            for row in rows:
                require(len(row) == len(COLUMNS), file)
                name, src, obj, how = row[:4]
                require(name not in sources and NAME.fullmatch(name) and
                        prefix(name) == project, name)
                require(all(re.fullmatch(r"[a-f0-9]{64}", x) for x in (src, obj)), name)
                group[name] = [int(v) for v in row[4:]]
                validate_counts(name, group[name])
                sources[name], objects[name] = src, obj
                kinds[how] += 1
        require(counts(group) == info["totals"], f"project totals: {project}")
        expected.update(group)
    require(counts(expected) == summary["totals"], "combined totals")
    require(kinds == summary["build_records"], "build record counts")
    require(canonical(objects) == summary["olean_index_sha256"], "object index")
    return sources, objects, expected


def repo_file(args, relative):
    path = safe_relative(relative)
    if path.parts and path.parts[0] == "OpenProblems":
        return args.open_problems.joinpath(*path.parts[1:])
    return args.root / path


def check_sources(args, summary, sources):
    index, dag = {}, {}
    size = edges = cross = 0
    for group, info in summary["projects"].items():
        project = repo_file(args, info["path"])
        read_checked(project / "lakefile.lean", info["lakefile_sha256"])
        if "toolchain_sha256" in info:
            tool = read_checked(project / "lean-toolchain", info["toolchain_sha256"])
            require(tool.decode().strip() == TOOLCHAIN, info["path"])
        names = {k for k in sources if prefix(k) == group}
        files = list((project / group).rglob("*.lean"))
        if (project / f"{group}.lean").is_file():
            files.append(project / f"{group}.lean")
        actual = {".".join(f.relative_to(project).with_suffix("").parts) for f in files}
        require(actual == names and len(files) == len(names),
                f"missing or new modules in {group}: {sorted(actual ^ names)[:12]}")
        for name in sorted(names):
            path = Path(*name.split(".")).with_suffix(".lean")
            data = read_checked(project / path, sources[name])
            index[(PurePosixPath(info["path"]) / path.as_posix()).as_posix()] = sources[name]
            size += len(data)
            refs = IMPORT.findall(data.decode("utf-8-sig"))
            unknown = [x for x in refs if x not in sources and prefix(x) not in EXTERNAL]
            require(not unknown, f"{name} unknown imports {unknown}")
            deps = list(dict.fromkeys(x for x in refs if x in sources))
            dag[name] = deps
            edges += len(deps)
            cross += sum(prefix(x) != group for x in deps)
    require(len(list(TopologicalSorter(dag).static_order())) == len(sources), "graph")
    require(canonical(index) == summary["source_index_sha256"], "source index")
    require(canonical(dag) == summary["import_graph_sha256"], "import graph")
    require((size, edges, cross) == (summary["source_bytes"], summary["edges"],
                                   summary["cross_project_edges"]), "source totals")
    print(f"Sources OK: {len(index)} modules, {edges} imports ({cross} cross-project).")
    return dag


def check_other(args, summary):
    other = summary["other_lean"]
    rows = split_tsv(read_checked(AUDIT / "other.tsv", other["table_sha256"]))
    require(next(rows) == ["path", "role", "git_blob"], "other.tsv")
    seen, kinds, skipped = set(), Counter(), 0
    for path, role, blob in rows:
        require(path.endswith(".lean") and path not in seen, path)
        seen.add(path)
        kinds[role] += 1
        f = repo_file(args, path)
        if args.skip_archives and role.startswith("archive "):
            skipped += 1
            continue
        read_checked(f, blob, git_blob)
    require(kinds == other["counts"], "non-library inventory")
    print(f"Other Lean files by Git blob: {len(seen)-skipped} checked, {skipped} skipped.")


def closure(roots, dag):
    stack, nodes = list(roots), set()
    while stack:
        name = stack.pop()
        if name in nodes:
            continue
        require(name in dag, f"missing input {name}")
        nodes.add(name)
        stack.extend(dag[name])
    return nodes


def make_code(template, batch, dag, objects):
    project = batch["project"]
    roots = batch["imports"]
    require(roots and all(prefix(k) == project for k in roots), project)
    nodes = closure(roots, dag)
    prelude = "".join(f"import {m}\n" for m in roots)
    code = prelude + template.replace('"Test"', json.dumps(project))
    digest = hashlib.sha256(code.encode())
    for name in sorted(nodes):
        digest.update(f"{name}:{objects[name]}\n".encode())
    require(digest.hexdigest() == batch["stamp"], f"input stamp: {project}")
    return code, {n for n in nodes if prefix(n) == project}


def read_log(b, expected, names, label):
    got = set()
    for line in b.decode("utf-8").splitlines():
        if not line.startswith("CHECKED "):
            require(not line.startswith(("EXTRA ", "AXIOM ")) and "error:" not in line,
                    f"{label} {line[:200]}")
            continue
        _, name, n, t, ax, extra, unsafe, dist = line.split(" ", 7)
        masks = json.loads(dist)
        values = [int(x) for x in (n, t, ax, extra, unsafe)] + masks
        validate_counts(name, values)
        require(name in names and name not in got, f"{label} unexpected module {name}")
        require(values == expected[name], f"{label} counts differ for {name}")
        got.add(name)
    require(got == names, f"{label} missing modules: {sorted(names-got)[:8]}")
    return got


def run_lean(project, label, code):
    # The file lives outside the library namespace, so it cannot enter the build.
    with tempfile.TemporaryDirectory(dir=project) as temp:
        path = Path(temp) / "Inspect.lean"
        path.write_bytes(code.encode())
        process = subprocess.run(
            ["lake", "+" + TOOLCHAIN, "env", "lean", "-j1", "-s65536", str(path)],
            cwd=project, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if process.returncode:
            sys.stderr.buffer.write(process.stdout[-8000:])
            raise ValueError(f"Lean failed: {label}, status {process.returncode}")
        return process.stdout


def check_reports(args, summary, dag, objects, expected):
    template = read_checked(AUDIT / "Inspect.lean.in", summary["checker_sha256"])
    template = template.decode("utf-8").replace("\r\n", "\n")
    require(template.count('"Test"') == 1, "checker template")
    packed = AUDIT / "logs.zip"
    if not args.logs:
        require(sha(packed.read_bytes()) == summary["logs_sha256"], "logs.zip")
    coverage, live, seen = set(), set(), set()
    with (nullcontext() if args.logs else zipfile.ZipFile(packed)) as logs:
        for label, batch in summary["batches"].items():
            require(re.fullmatch("[A-Za-z0-9_]+", label), label)
            project = batch["project"]
            code, names = make_code(template, batch, dag, objects)
            file = label + ".log"
            seen.add(file)
            b = (args.logs / file).read_bytes() if args.logs else logs.read(file)
            require(sha(b) == batch["log_sha256"], f"log hash: {label}")
            coverage.update(read_log(b, expected, names, label))
            if args.check_axioms and (not args.project or project in args.project):
                directory = repo_file(args, summary["projects"][project]["path"])
                print(f"Lean checking {label} ({len(names)} modules)", flush=True)
                fresh = run_lean(directory, label, code)
                live.update(read_log(fresh, expected, names, label))
        if not args.logs:
            require(sorted(logs.namelist()) == sorted(seen), "log file set")
    require(coverage == set(expected), "incomplete or excess log coverage")
    c = counts(expected)
    print(f"Recorded Lean output OK: {len(seen)} batches, {len(coverage)} distinct modules, "
          f"{c['declarations']} declarations, {c['theorems']} theorems.")
    print("Allowed axioms:", ", ".join(ALLOWED))
    if args.check_axioms:
        goal = {n for n in expected if not args.project or prefix(n) in args.project}
        require(live == goal, "incomplete fresh Lean coverage")
        print(f"Fresh Lean axiom check OK: {len(live)} modules.")
    else:
        print("No fresh Lean run. Use --check-axioms after building the projects.")


def printed_axioms(log):
    require(not re.search(r"error:|sorryAx|native_decide\.ax", log), "invalid proof log")
    found = {}
    for n, ax in re.findall(r"'([^'\n]+)' depends on axioms:\s*\[([^]]*)\]", log):
        values = sorted(v.strip() for v in ax.split(",") if v.strip())
        require(set(values) <= set(ALLOWED), f"extra axiom in {n}")
        found[n] = values
    return found


def check_evidence(args, summary, dag, sources, objects):
    # These checks read records. Actual certificate replay uses the separate
    # scripts and original inputs documented for each problem.
    raw = read_checked(AUDIT / "evidence.json", summary["evidence_sha256"])
    evidence = json.loads(raw)
    require(evidence["lean"] == TOOLCHAIN, "secondary Lean version")
    refs = {}
    for path, digest in evidence["reference_sha256"].items():
        refs[path] = json.loads(read_checked(repo_file(args, path), digest))
    for path, rec in evidence["configs"].items():
        read_checked(repo_file(args, path), rec["lean"])
    require(len(evidence["standalone"]) == 2, "standalone audit set")
    for path, rec in evidence["standalone"].items():
        read_checked(repo_file(args, path), rec["sha256"])
        require(rec["exit_code"] == 0 and "standard axioms only." in rec["log"], path)
        printed_axioms(rec["log"])
    replay = evidence["kernel_replay"]
    pins = refs["OpenProblems/Migration/KernelReplay/verification.json"]
    items = replay["inputs"]
    for key in ("core", "generated", "records"):
        require(len(pins[key]) == items[key], f"replay inputs: {key}")
    stage = items["checked"]
    require(items["certificates"] == 454 and len(stage) == 909, "certificate coverage")
    require("Verification.endpoints" in stage, "endpoints")
    require(all(set(ax) <= set(ALLOWED) for ax in stage.values()), "certificate axiom")
    for i in range(454):
        require(stage[f"Verification.C{i:03}.certified"] == ["propext"], i)
        require(set(stage[f"Verification.S{i:03}.edge"]) == set(ALLOWED), i)
    require(sha(replay["joint"].encode()) == replay["joint_sha256"], "joint log")
    require("All inputs checked." in replay["joint"], "joint result")
    require(len(replay["conclusions"]) == 7 and
            printed_axioms(replay["joint"]) == replay["conclusions"] ==
            printed_axioms(pins["joint"]), "joint axioms")
    deps = {k: objects[k] for k in closure(replay["roots"], dag)}
    require(len(deps) == replay["dependencies"] and
            canonical(deps) == replay["dependency_objects_sha256"], "joint dependencies")
    branch = evidence["pitch_recheck"]
    require(branch["verified_pool"] == 12390 and len(branch["modules"]) == 8, "pitch coverage")
    for item in branch["modules"]:
        path = repo_file(args, item["file"])
        b = read_checked(path, item["original_source_sha256"])
        if item["module"].startswith("SolitonClassification.Branch."):
            # Same module-mode prelude as PitchLinuxFollowup/Branch/verify.py.
            text = b.decode("utf-8")
            header = "".join("import " + k + "\n" for k in re.findall(r"^import (\S+)", text, re.M))
            require(header and text.startswith(header), path)
            b = ("module\n\n" + header.replace("import ", "public import ") +
                 "\n@[expose] public section\n" + text[len(header):]).encode()
        require(item["exit"] == 0 and sha(b) == item["source_sha256"], path)
        require(sha(item["log"].encode()) == item["log_sha256"], path)
        require(len(printed_axioms(item["log"])) == b.count(b"#print axioms"), path)
    hist = evidence["historical_records"]
    require(hist["unassigned"] == 0, "unassigned historical reports")
    require(sum(hist["summary"].values()) + hist["metrics"]["source_ok"] ==
            hist["metrics"]["records"], "historical record totals")
    jobs = evidence["additional_compiles"]
    group = set(hist["earlier"] + hist["different_objects"])
    require({j["module"] for j in jobs} == group and len(jobs) == len(group), "comparison set")
    for job in jobs:
        name = job["module"]
        require(job["exit"] == 0 and sources[name] == job["source_sha256"] and
                objects[name] == job["input_object_sha256"], name)
    print("Recorded evidence OK: 2 standalone audits, 454 trajectory segments, "
          f"8 pitch modules and {len(jobs)} comparison builds.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=AUDIT.parents[1])
    parser.add_argument("--open-problems", type=Path, help="override OpenProblems location")
    parser.add_argument("--skip-archives", action="store_true",
                        help="omit archived assembly inputs listed as archive in other.tsv")
    parser.add_argument("--logs", type=Path, help="read original logs from DIR instead of logs.zip")
    parser.add_argument("--check-objects", action="store_true",
                        help="also require original binary hashes under .lake/build/lib/lean")
    parser.add_argument("--check-axioms", action="store_true", help="run Lean on built projects")
    parser.add_argument("--build", action="store_true", help="run Lake before the fresh check")
    parser.add_argument("--project", action="append", help="limit fresh checks to a library name")
    args = parser.parse_args()
    args.root = args.root.resolve()
    args.open_problems = (args.open_problems or args.root / "OpenProblems").resolve()
    summary = json.loads((AUDIT / "summary.json").read_bytes())
    require(summary["schema"] == 1 and summary["toolchain"] == TOOLCHAIN, "unsupported report")
    require(summary["allowed_axioms"] == ALLOWED, "unexpected axiom policy")
    if args.build:
        args.check_axioms = True
    if args.project and not args.check_axioms:
        parser.error("--project requires --check-axioms or --build")
    projects = args.project or list(summary["projects"])
    require(set(projects) <= set(summary["projects"]), f"unknown project in {projects}")
    sources, objects, expected = load_modules(summary)
    dag = check_sources(args, summary, sources)
    check_other(args, summary)
    check_evidence(args, summary, dag, sources, objects)
    if args.build:
        for project in projects:
            directory = repo_file(args, summary["projects"][project]["path"])
            subprocess.run(["lake", "+" + TOOLCHAIN, "build"], cwd=directory, check=True)
    if args.check_objects:
        for name, digest in objects.items():
            info = summary["projects"][prefix(name)]
            project = repo_file(args, info["path"])
            path = Path(*name.split(".")).with_suffix(".olean")
            obj = project / ".lake/build/lib/lean" / path
            require(sha(obj.read_bytes()) == digest, f"object mismatch: {name}")
        print(f"Original object hashes OK: {len(objects)} modules.")
    check_reports(args, summary, dag, objects, expected)


if __name__ == "__main__":
    try:
        main()
    except (ValueError, KeyError, OSError, StopIteration, zipfile.BadZipFile,
            subprocess.CalledProcessError) as exc:
        sys.exit(f"Audit failed: {exc}")
