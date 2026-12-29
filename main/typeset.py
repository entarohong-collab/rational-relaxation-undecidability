"""Build the single-file article outside the source tree with pdfLaTeX."""
from pathlib import Path
import argparse
import hashlib
import os
import re
import shutil
import subprocess


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("directory", type=Path, help="new output directory")
    args = p.parse_args()
    source = Path(__file__).resolve().with_name("Undecidability.tex")
    folder = args.directory.resolve()
    folder.mkdir(parents=True)
    shutil.copyfile(source, folder / source.name)
    env = dict(os.environ, SOURCE_DATE_EPOCH="1798502400", FORCE_SOURCE_DATE="1", TZ="UTC")
    hashes = []
    for i in (1, 2, 3):
        with (folder / f"pass-{i}.txt").open("wb") as out:
            subprocess.run(["pdflatex", "-no-shell-escape", "-halt-on-error", "-file-line-error",
                            "-interaction=nonstopmode", source.name],
                           env=env, cwd=folder, stdout=out, stderr=subprocess.STDOUT, check=True)
        hashes.append(hashlib.sha256((folder / "Undecidability.pdf").read_bytes()).hexdigest())
    log = (folder / "Undecidability.log").read_text(encoding="utf8", errors="replace")
    for line in log.splitlines():
        if re.search(r"Warning:|^!|Overfull|Underfull", line):
            print(line)
    if re.search(r"undefined (references|citations)|^!|Overfull", log, re.I | re.M):
        raise SystemExit("Review the TeX output before using this PDF.")
    print("Passes two and three byte-identical", hashes[1] == hashes[2])
    print("SHA-256", hashes[2], "Undecidability.pdf")
    print("Different TeX distributions can produce different PDF bytes.")


if __name__ == "__main__":
    main()
