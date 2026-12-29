"""Check integrity, the verification receipt, the roots, and local imports.

This file does not execute Lean. Run verify.py for a fresh kernel check.
"""
from __future__ import annotations
import hashlib
import json
import re
import tomllib
from pathlib import Path, PurePosixPath

BASE = Path(__file__).resolve().parent
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def require(ok, why):
    if not ok:
        raise ValueError(why)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def check():
    listed = {}
    for line in (BASE / "SHA256SUMS.txt").read_text(encoding="utf8").splitlines():
        h, name = line.split("  ", 1)
        require(PurePosixPath(name).as_posix() == name and ".." not in PurePosixPath(name).parts
                and not name.startswith("/") and "\\" not in name, "manifest path")
        path = (BASE / name).resolve()
        require(path.is_relative_to(BASE) and path.is_file(), name)
        require(name not in listed and digest(path) == h, name)
        listed[name] = h
    r = json.loads((BASE / "verification" / "receipt.json").read_bytes())
    roots = (BASE / "roots.txt").read_text(encoding="utf8").splitlines()
    require(roots == r["roots"] and len(roots) == len(set(roots)), "root list")
    critical = {"Q21.theorem_one", "Q21.journal", "Q21.fixed_family", "Q21.circuit_family",
                "Q21.endpoint", "Q21.no_cutoffs", "Q21.motion_size", "QDemo.exact_example",
                "Q21.question21", "Hilbert10.REPred.dioph_nat"}
    require(critical.issubset(roots), "missing central statement")
    require(len(roots) == 121, "expected 121 targets")
    require(r["finished"] and r["external"], "incomplete checks")
    require(set(r["theorem_axioms"]) == set(roots), "axiom report")
    for name, axioms in r["theorem_axioms"].items():
        require(set(axioms) <= AXIOMS, name)
    sources = {k[5:]: v for k, v in listed.items() if k.startswith("lean/") and k.endswith(".lean")}
    require(sources == r["sources"], "source hashes")
    require(set(sources) == {p.relative_to(BASE / "lean").as_posix()
                             for p in (BASE / "lean").rglob("*.lean")}, "unlisted or missing source")
    spec = r["inputs"]
    for group, expected in [("driver", {"verify.py", "audit.py"}),
                            ("targets", {"lean-toolchain", "entry.txt", "roots.txt"})]:
        require(spec[group] == {k: listed[k] for k in expected}, "run inputs " + group)
    require(spec["lean"] == {k[:-5].replace("/", "."): v for k, v in sources.items()}, "run sources")
    require(r["toolchain"] == (BASE / "lean-toolchain").read_text().strip(), "toolchain")
    require(set(r["axioms"]) == AXIOMS, "unexpected axiom union")
    require(len(sources) == 148, "module count")
    entry = (BASE / "entry.txt").read_text(encoding="utf8").strip()
    require(entry == "QArticle", "entry module")
    missing = {entry}
    used = set()
    while missing:
        name = missing.pop()
        used.add(name)
        path = name.replace(".", "/") + ".lean"
        require(path in sources, name)
        text = (BASE / "lean" / path).read_text(encoding="utf8")
        for imp in re.findall(r"(?m)^import ([\w.]+)", text):
            if imp not in used and not imp.startswith(("Mathlib", "Lean.", "Init.")) and imp not in {"Std", "Lean", "Init"}:
                missing.add(imp)
    require(used == set(r["modules"]) == set(r["objects"]), "imports")
    require(set(sources) == {k.replace(".", "/") + ".lean" for k in used}, "source map")
    env = json.loads((BASE / "verification/environment.json").read_bytes())
    require(env["toolchain"] == r["toolchain"] and set(env["allowed_axioms"]) == AXIOMS, "environment")
    lake = tomllib.loads((BASE / "lakefile.toml").read_text(encoding="utf8"))
    lock = json.loads((BASE / "lake-manifest.json").read_bytes())
    lake_modules = [m for lib in lake["lean_lib"] for m in lib["roots"]]
    require(sorted(lake_modules) == sorted(used), "lake roots")
    require(lake["defaultTargets"] == [entry] and lake["name"] == lock["name"], "lake entry")
    pinned = {p["name"]: p["rev"] for p in lock["packages"]}
    require(pinned["mathlib"] == env["mathlib"] == lake["require"][0]["rev"], "mathlib revision")
    pins = json.loads((BASE / "verification/dependencies.json").read_bytes())
    require(len(lock["packages"]) == len(pins) == 9 and set(pinned) == set(pins), "package set")
    for p in lock["packages"]:
        actual = pins[p["name"]]
        require(p["type"] == "git" and p["url"] == actual["url"] and
                p["rev"] == actual["revision"], "dependency revision " + p["name"])
        require(all(re.fullmatch(r"[a-f0-9]{40}", actual[k]) for k in ("revision", "tree")),
                "Git identifier " + p["name"])
    require(lake["require"][0]["git"] == pins["mathlib"]["url"], "Mathlib source URL")
    require(listed["lake-manifest.json"] == env["manifest_sha256"] and
            listed["lakefile.toml"] == env["lakefile_sha256"] and
            listed["verification/dependencies.json"] == env["dependencies_sha256"], "pinned files")
    origins = json.loads((BASE / "third_party/Hilbert10/origin.json").read_bytes())
    require(origins["repository"] == "https://github.com/cameronfreer/hilbert10"
            and origins["revision"] == "53313aa90c6b75c43eb3b16b64ad32fce33042cf"
            and "tag" not in origins, "upstream revision")
    require(origins["preceding_tag"] == "v2.4.0"
            and origins["tag_commit"] == "25b42fcd6c6c5af710c514638a6fcb4e22d00a30"
            and origins["tag_object"] == "46432af33ff46d51a4367c43d612904881086b07"
            and origins["commits_after_tag"] == [
                "c979f0267fc892730f87814d87a8c851aadd72eb",
                "fddb9d6aa7621da39b60fa0fca52b3446c85bca8",
                origins["revision"]]
            and origins["distance_from_tag"] == 3, "upstream tag and ancestry")
    require(origins["citation_version"] == "2.4.0"
            and origins["tag_toolchain"] == "leanprover/lean4:v4.32.0"
            and origins["revision_toolchain"] == "leanprover/lean4:v4.35.0-rc4",
            "upstream citation and toolchains")
    credited = {f for f in listed if f.startswith("lean/Hilbert10/")}
    credited.update({"third_party/Hilbert10/CITATION.cff", "third_party/Hilbert10/LICENSE"})
    require(set(origins["files"]) == credited and len(credited) == 48, "upstream files")
    for name, rec in origins["files"].items():
        require(listed[name] == rec["sha256"], name + " source digest")
        data = (BASE / name).read_bytes()
        blob = b"blob " + str(len(data)).encode("ascii") + b"\0" + data
        require(hashlib.sha1(blob, usedforsecurity=False).hexdigest() == rec["git_blob"], name + " Git id")
    chk = r["checks"]
    require("version 4.35.0" in chk["version"]["summary"], "Lean version")
    require(chk["export"]["size"] > 10000, "export size")
    require(all(c["rc"] == 0 for c in chk.values()), "nonzero return code")
    for tag in ("version", "axioms-audit", "export", "nanoda", "con-leche", "con-ron"):
        require(chk[tag]["rc"] == 0, tag)
    for name in used:
        for what in ("compile-", "replay-"):
            require(chk[what + name]["rc"] == 0, what + name)
    counts = [int(re.search(r"accepted (\d+) declarations", chk[k]["summary"])[1])
              for k in ("con-ron", "con-leche")]
    require(counts[0] == counts[1] >= len(roots), "external counts")
    summary = json.loads((BASE / "verification/summary.json").read_bytes())
    require(summary["checker_count"] == counts[0], "summary declaration count")
    require(summary["targets"] == len(roots) and summary["modules"] == len(used), "summary counts")
    require(summary["pdf_sha256"] == (BASE / "verification/paper.sha256").read_text().split()[0],
            "paper checksum")
    require(summary["receipt_sha256"] == listed["verification/receipt.json"], "receipt hash")
    require(summary["tex_sha256"] == listed["Undecidability.tex"], "manuscript hash")
    require(summary["export_sha256"] == chk["export"]["sha256"], "export hash")
    inventory = json.loads((BASE / "verification/export-inventory.json").read_bytes())
    require(inventory["export_sha256"] == summary["export_sha256"], "inventory hash")
    require(inventory["non_constructor_non_recursor_count"] == counts[0], "count reconciliation")
    require(inventory["declared_names_including_generated"] == sum(inventory["by_kind"].values()),
            "inventory count")
    require(set(inventory["axiom_declarations"]) == AXIOMS, "exported axioms")
    require(set(inventory["targets"]) == set(roots), "exported targets")
    for file in ("inspect_export.py", "verify.py", "audit.py", "check_release.py", "typeset.py", "check_tables.py",
                 "examples.py", "spare_test.py", "README.md", "ProofMap.md", "verification/summary.json"):
        require(file in listed, file + " missing in manifest")
    print("Manifest entries", len(listed))
    print("Local Lean modules", len(used), "including", sum(k.startswith("Hilbert10.") for k in used), "upstream")
    print("Audited targets", len(roots), "exported declarations", counts[0])
    print("Receipt and sources agree.")


if __name__ == "__main__":
    check()
