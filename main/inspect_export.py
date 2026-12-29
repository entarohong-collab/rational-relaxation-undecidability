"""Inspect the names and declaration kinds in a lean4export NDJSON file.

This is an inventory, not a type checker. It can be run after verify.py
with --external. No Lean runtime or third-party Python library is used.
"""
from collections import Counter
from pathlib import Path
import argparse
import hashlib
import json


def require(ok, why):
    if not ok:
        raise ValueError(why)


def inspect(path, rootfile):
    roots = rootfile.read_text(encoding="utf8").splitlines()
    wanted = {tuple(k.split(".")): k for k in roots}
    require(roots and len(wanted) == len(roots), "duplicate or absent roots")
    names = {0: ()}
    counts = Counter()
    found = {}
    axioms = set()
    seen = set()
    metadata = None
    hasher = hashlib.sha256()

    def register(kind, obj):
        full = names[obj["name"]]
        require(full not in seen, ("duplicate declaration", full))
        require(not obj.get("isUnsafe", False), ("unsafe", full))
        require(obj.get("safety", "safe") == "safe", ("safety", full))
        seen.add(full)
        counts[kind] += 1
        if kind == "axiom":
            axioms.add(".".join(map(str, full)))
        if full in wanted:
            require(kind == "thm" and isinstance(obj.get("value"), int),
                    ("target without a theorem body", full))
            found[wanted[full]] = dict(type_expression=obj["type"], proof_expression=obj["value"])

    with path.open("rb") as f:
        for raw in f:
            hasher.update(raw)
            expr = json.loads(raw)
            if "ie" in expr or "il" in expr:
                continue
            if "in" in expr:
                key = expr["in"]
                require(key not in names, "repeated name index")
                if "str" in expr:
                    rest = expr["str"]
                    item = rest["str"]
                else:
                    rest = expr["num"]
                    item = rest["i"]
                names[key] = names[rest["pre"]] + (item,)
                continue
            require(len(expr) == 1, "unexpected top-level record")
            kind, obj = next(iter(expr.items()))
            if kind == "meta":
                require(metadata is None, "multiple headers")
                metadata = obj
            elif kind == "inductive":
                for part in ("types", "ctors", "recs"):
                    for record in obj[part]:
                        register(part, record)
            else:
                require(kind in {"def", "thm", "opaque", "axiom", "quot"}, kind)
                register(kind, obj)
    require(metadata is not None, "missing header")
    require(axioms <= {"propext", "Classical.choice", "Quot.sound"}, sorted(axioms))
    require(set(roots) == set(found), ("missing targets", sorted(set(roots) - set(found))))
    return dict(metadata=metadata, declared_names_including_generated=len(seen), by_kind=counts,
                non_constructor_non_recursor_count=len(seen) - counts["ctors"] - counts["recs"],
                export_sha256=hasher.hexdigest(), axiom_declarations=sorted(axioms),
                target_count=len(found), targets=found)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("export", type=Path)
    p.add_argument("--roots", type=Path, default=Path(__file__).resolve().with_name("roots.txt"))
    p.add_argument("--json", action="store_true", help="include expression identifiers")
    args = p.parse_args()
    report = inspect(args.export, args.roots)
    if not args.json:
        report.pop("targets")
    print(json.dumps(report, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
