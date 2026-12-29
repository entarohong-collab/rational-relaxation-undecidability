# From inequalities to facets

**Supplement to *Undecidability of rational relaxation complexity in fixed dimension***  
Jae-Hwa Hong · 29 December 2026

The [published question](https://pure.tue.nl/ws/portalfiles/portal/277790121/s10107_021_01754_8.pdf#page=18)
uses the number of facets of a rational polyhedron. The main archive
proves the obstruction using rational matrices. This supplement formalizes
the equivalence pointed out in Sections 1 and 10 of the paper. It is an
additional formal proof of that equivalence, using the main theorem of
the matrix development. It gives no new dimension bound.

[Q21.journal_facets](lean/FacetJournal.lean) states the result with an
explicit real set defined by rational closed halfspaces. It counts
geometric subsets of that set. Neither the length of its chosen
description nor a designated set of active rows enters the objective.
The algorithm may depend on both dimension and input cardinality.

## The argument

For a real convex set P we use the usual segment definition of a face.
A face is convex, is contained in P and contains the endpoints of each
chord of P whose open segment meets the face. The containment and chord
conditions are [Mathlib's IsExtreme](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/Convex/Extreme.html#IsExtreme).
A facet here is a maximal nonempty proper face. For the conventional
polyhedral statement see Volker Kaibel, [Basic Polyhedral Theory,
p. 6, Theorem 14](https://arxiv.org/pdf/1001.2161#page=6). The proof below
does not invoke that theorem as a hypothesis.

1. Pick a shortest rational description of the same real P. Deleting any
   one row enlarges P. Its slack cannot vanish throughout P, since the
   input affinely spans the ambient space. Average feasible points with
   positive slack in different rows to get one point strict in all rows.
2. A proper face lies in a row boundary. Otherwise it contains such a
   strict point by the same averaging argument. Every point of P then
   belongs to the face, by continuing the chord a little past that
   strict point. Finiteness gives a single positive continuation length.
3. For each row, take a point violating that row alone. On its segment
   to the strict point, the first boundary point lies on just this
   row. Its tight set is a proper face. By step 2 no larger proper face
   can contain that point without lying in the same tight set.
   Hence the tight sets are distinct and exhaust the facets.
4. This bijection holds for a shortest description of each fixed P.
   Its number of facets is finite. Every rational relaxation with f
   facets has an f-row rational description. Every k-row representation
   yields a relaxation with at most k facets. Taking the least numbers
   over all relaxations with the original integer solutions gives
   equality. A program computing the facet minimum would therefore
   compute the minimum in Q21.journal on precisely the same input.

## Proof map

| File | What to inspect |
| --- | --- |
| [FacetRegion](lean/FacetRegion.lean) | Intrinsic faces, affine slacks and simultaneous strict feasibility |
| [FacetChord](lean/FacetChord.lean) | Chord extension and containment of every proper face in a tight set |
| [FacetCount](lean/FacetCount.lean) | A point on just one boundary and the bijection with facets |
| [FacetMinimum](lean/FacetMinimum.lean) | Essential rows in a shortest description of the same real set |
| [FacetCost](lean/FacetCost.lean) | Finiteness before using set cardinality and both directions for minima |
| [FacetJournal](lean/FacetJournal.lean) | Original input, rational real polyhedra, intrinsic facet count and the computational obstruction |

The full affine span matters. The segment from (0,0) to (1,0) in the
plane has only two nonempty maximal proper faces. Its description by
the two horizontal coordinate bounds and the two opposing bounds
forcing the vertical coordinate to zero is irredundant and has four
rows. A separate exact check is in [control.py](control.py).

## Reproduce the checks

Use Python 3.11 or later, Lean 4.35.0, and the exact dependencies of
the main source archive. The SHA-256 of that archive is
`88ec45c59a9462d22d944cd9faa7f102561cd4b6875c0ad3f4cf77291cbe5f1c`.
Extract its contents into an empty directory named `main` and this ZIP
into a sibling named `facets`. The commands below start from the parent
of those directories. The two build directories must be new.

```sh
cd main
python -I -B check_release.py
lake exe cache get
lake env python -I -B verify.py ../main-build --source . --jobs 2 --threads 2 --replayers 1
lake env python -I -B ../facets/verify_facets.py . ../main-build ../facet-build
python -I -B ../facets/control.py
python -I -B ../facets/check_facets.py . --build ../facet-build
```

If a verified build of the same main sources is available, reuse that
directory as the second positional argument of verify_facets.py.
The driver checks the hashes of the source and object files against
the corresponding receipt before and after the additional build. It
imports the audit utility from the main source archive. A receipt
comparison alone cannot certify that a local compiler or build is
trustworthy. Use the clean build procedure for a fresh replay.

For the external checks use the tools and versions described in the
main README and add `--external` to each verification command. Give
each run a fresh directory. Only the supplementary targets and their
dependencies are included in this second export. Its count overlaps
the first export and must not be added to the earlier count.

## Provenance

The original 148 modules and the main manuscript are unchanged. The
second archive contains six additional modules. OpenAI Codex assisted
with the proof, implementation, tests and documentation for this
supplement. The separate reviews of earlier manuscript drafts did
not cover this new formal development. Responsibility for the
material and the interpretation of the checks rests with the author.
