# Undecidability of rational relaxation complexity in fixed dimension

**Jae-Hwa Hong** · Preprint · Version 1 · 29 December 2026

For every sufficiently large fixed dimension there is no algorithm that
returns the minimum number of rational affine inequalities defining a
given finite full-dimensional lattice-convex set on the entire integer
lattice. This answers the general computability question in the
[journal article of Averkov, Hojny and Schymura](https://doi.org/10.1007/s10107-021-01754-8)
(Question 21, p. 1189). The numbering of the first preprint differs.
The result leaves dimension five and the smallest failing dimension open.

## Read the statements first

- [Q21.journal](lean/QJournal.lean) uses the explicit matrix formulation.
  The program may depend on both dimension and input length in points.
  It may diverge on invalid inputs.
- [Q21.theorem_one](lean/QArticle.lean) gives the fixed background, the
  two moving points, the size formula and the two unrestricted minima.
  Both costs are either k or k + 1. A fixed, computably enumerable complete
  set determines which. A single coordinate has image exactly {0, 1}.
- [Q21.fixed_family](lean/QTwoPoints.lean) rules out procedures for each
  field separately, even on this family. It also excludes computable
  bounds on successful integral descriptions at budget k.
- [Q21.circuit_family](lean/QPublication.lean) and
  [Q21.sharp_of_scheme_log](lean/QThreshold.lean) give a sufficient
  dimension in terms of the size of a supplied arithmetic scheme.
- [QDemo.exact_example](lean/QDemoExact.lean) treats a distinct, decidable
  example. Dimension 78 here is not a bound on the onset of undecidability.

See the [proof guide](ProofMap.md), the [single-file manuscript](Undecidability.tex)
and the [list of verification targets](roots.txt). The main entry module is
`QArticle`.

## Quick checks

Use Python 3.11 or later with its standard library. Run these commands
from the extracted directory. Use a short path on Windows.

~~~sh
python -I -B check_release.py
python -I -B examples.py
~~~

The first command compares the manifest, inputs, dependencies, toolchain,
axioms, counts and original [verification record](verification/receipt.json).
It reads that record without executing a proof checker. The second command
checks small arithmetic cases and constructs concrete integer systems.

## Rebuild from source

Use [Lean 4.35.0](https://github.com/leanprover/lean4/releases/tag/v4.35.0)
and Mathlib [56a005855ea1](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679).
The [dependency record](verification/dependencies.json) lists the nine
repositories, checkout revisions and Git tree identifiers used to test
the Lake environment. The quick check compares the URLs and revisions
with the supplied Lake manifest. It does not contact the repositories
or inspect your own installation. With Git, elan and Python available,
obtain the libraries and run a clean build as follows.

~~~sh
lake exe cache get
lake env python -I -B verify.py ../lean-run --source . --jobs 2 --threads 2 --replayers 2
~~~

A local installation with the pinned Mathlib and dependencies already on
`LEAN_PATH` can instead run the Python command directly with the compatible
`lean` and `leanchecker` executables on `PATH`. Use a fresh output
directory. The driver builds a clean source tree and checks every local
module with warnings treated as errors. It then replays every module with
`leanchecker --tstack=400000`. Both operations use the Lean kernel.
Reduce `--jobs` and `--replayers` to 1 if memory is limited. The
`--resume` option is only for an interrupted local run with unchanged
inputs, toolchain and dependencies.

### External checkers

For the additional checks, put compatible builds of
[leanexport](https://github.com/leanprover/lean4export),
[nanoda_bin](https://github.com/ammkrn/nanoda_lib),
[con-ron](https://github.com/leanprover/con-ron) and
[con-leche](https://github.com/leanprover/con-leche) on `PATH`.
The exporter must match the Lean version. Use this command in place of
the previous verification command, with its own fresh output directory.

~~~sh
lake env python -I -B verify.py ../checked --source . --jobs 2 --threads 2 --replayers 2 --external
~~~

The [summary](verification/summary.json) covers 102 project modules and
46 upstream modules. The audit of 121 named declarations permits only
`propext`, `Classical.choice` and `Quot.sound`. The closure exported
for those targets passed all three external checkers. The verified modes
of con-ron and con-leche each counted 29,912 declarations, including
transitive dependencies. The independent [inventory](verification/export-inventory.json)
enumerates all target names and all axiom declarations in the export.
It also counts the generated constructors and recursors separately.
Its count excluding those two categories matches the two checker totals.
To inspect a newly created export, run the following command.

~~~sh
python -I -B inspect_export.py ../checked/joint.export
~~~

Inventory checks alone do not verify proof terms. The scope of the
mechanical checks is the formal statements and their dependencies.

[Environment details](verification/environment.json) include digests of the
executables used. Installed tools, Mathlib, exports, caches and build
products are external to this source archive. Build-product digests may
vary with platform and local tool builds. Inspect the new receipt and
the target list when comparing installations.

## Paper and tables

Run `python -I -B typeset.py ../paper-build` in an environment with
pdfLaTeX and the packages listed in the TeX preamble. A full TeX Live
installation includes the required fonts and TikZ. The script uses
three passes. The article contains the drawing and bibliography.
The digest of the separately deposited PDF is in
[paper.sha256](verification/paper.sha256).

~~~sh
python -I -B examples.py --emit 0 ../case0
python -I -B examples.py --emit 1 ../case1
python -I -B check_tables.py ../case0 ../case1
python -I -B spare_test.py ../case0 ../case1
~~~

Use fresh directories and keep Python assertions enabled. The separate
archive `Example78-v1.zip` supplies these tables and the same three scripts.
The checker reads the compressed CSV files without importing the generator.
The last test evaluates the six undisplaced first marks directly. At n = 1
each of them violates just row 3. The lower bound for *all* competing
descriptions is a theorem in the proof.

## Source attribution

The files under `lean/Hilbert10/` are unchanged upstream files from
Cameron Freer's [Hilbert's tenth problem in Lean](https://github.com/cameronfreer/hilbert10/tree/53313aa90c6b75c43eb3b16b64ad32fce33042cf).
The 46 files match revision 53313aa90c6b75c43eb3b16b64ad32fce33042cf,
[three commits after tag v2.4.0](https://github.com/cameronfreer/hilbert10/compare/v2.4.0...53313aa90c6b75c43eb3b16b64ad32fce33042cf).
The tag points to 25b42fcd6c6c5af710c514638a6fcb4e22d00a30.
The upstream citation still lists version 2.4.0. The selected revision
specifies Lean 4.35.0-rc4 upstream. This distribution builds and verifies
the same files with Lean 4.35.0 and the Mathlib revision listed above.
See the [upstream citation](third_party/Hilbert10/CITATION.cff),
[Apache 2.0 license](third_party/Hilbert10/LICENSE) and
[file origins](third_party/Hilbert10/origin.json). This selection contains
the imports needed for `Hilbert10.REPred.dioph_nat`. The dependency lock
is for this distribution. The upstream repository has its own lock.
The remaining Lean files form the present development.

OpenAI Codex was used in proof development and testing, writing, examples,
software and formalization. Anthropic Claude and Google Gemini assisted
in separate reviews of the manuscript and formal statements. The author
is responsible for the correspondence between the paper, the proofs and
the published question.
