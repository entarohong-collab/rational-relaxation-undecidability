# A guide to the proof

## What is ruled out

Start at [QJournal.lean](lean/QJournal.lean), theorem `Q21.journal`. The quantifier order is

    there is d0 >= 4 such that for every d >= d0 there is N
    such that no partial recursive function on integer N by d tables
    gives the least rational row count on every admissible table.

The program is free to depend on d and N. It may diverge on other inputs.
The point list is injective, its real affine span is the full space, and
the integer points of the real convex hull are exactly the listed points.
A candidate system is an unrestricted rational matrix and right hand side.
Equality of the two sets is required at every integer vector of the same
dimension. There is no given coefficient bound and no requirement that
the rows use particular labels. Homogenizing the selector coordinates
in intermediate steps adds no variable to this statement.

For a full-dimensional input a description can be made irredundant.
Its irredundant inequalities are facet inequalities. Conversely a rational
polyhedron has rational facet inequalities, so minimizing over rows agrees
with the facet formulation used in the published question.

## Theorem 1 in the original variables

[QArticle.lean](lean/QArticle.lean) contains `Q21.theorem_one`. Its
`MatrixMinima` predicate uses two independent minimum problems, each
quantifying over all matrices and all integer points of the same space.
`Q21.matrix_minima_iff` identifies this formulation with `Q21.Both`.
`Q21.motion_size` uses an index so large that the moving points lie on
opposite sides of the finite background. Injectivity at every index then
propagates the cardinality formula to every input.

[QTwoPoints.lean](lean/QTwoPoints.lean) contains `Q21.fixed_family`.
It chooses one complete set before the dimension. The quantifiers in the
matrix statement and the family theorem allow arbitrary partial recursive
programs that halt and give the right minimum at all required inputs.

## Stronger conclusion

[QResult.lean](lean/QResult.lean), theorem `Q21.endpoint`, fixes the dimension,
list length N and row threshold k before the index n is given. Only two
entries move, by adding and subtracting n along one coordinate. The entries
can have unbounded bit length. A fixed coordinate has image exactly {0,1}.
The minimum is the same over the reals and the rationals for these inputs.
It is either k or k+1, with k a power of two. Both cases occur since a
constant answer would give a decision procedure.

The predicate on n for the lower value is computably enumerable and complete
under primitive recursive many-one reductions. Its complement is not
computably enumerable. A procedure even just on this particular family
would decide this predicate by composition with a primitive recursive table
generator. No inversion of the table generator is needed. The statement
makes no general identification of the two coefficient fields.

## Reading order

| Paper | Lean files in `lean/` | What to check |
| --- | --- | --- |
| Sections 1 and 9 | QJournal, QAnswer, QCost, QResult, QComplete, QArticle, QTwoPoints | Definition of the minimum, admissible inputs, partial programs, completeness. |
| Section 2 | Represent, Scheme, Arithmetic, QArithGate, QArithWindows, QArithSlots, QArithMargin, QArith, QArithMove | Positive labels, addition and multiplication, two comparisons per ratio, strict signs, two varying displacements. |
| Section 3 | QCube, QCross, QMinimum | The even neighbors and midpoints force every row to have one odd label. The first accepted integer gives one interval shared by two rows. |
| Section 4 | QChart, QDecode, QSample, QGrid, QFull, QHull, QMap, QReduce, QFamily, QDomain | Distinct entries, full dimension, lattice convexity, and recovery of the same two rows in all comparisons. Deleting one selector is a lattice bijection on the sum-one hyperplane. |
| Real necessity | QRationalLinesBasis, QRationalLines, QReal, QRealWitness | Only the integer lines read by the decoder are preserved. One rational-linear functional per real row suffices for those lines. |
| Sections 5 and 6 | QWalls, QWallBound, QWallKeep, QWallOnly, QWallTight, QRequests, QBook, QAllocate, QSize | Distinct assignments, compatibility of shared bits, and a projection excluding other integer positions. |
| Sections 7 and 8 | QPrimary, QReserve, QOrdinary, QAssign, QSeen, QAmplify, QPhysical, QConstruct | The same rational rows accept every input. Only time-independent projection rows are amplified. After projection, the remaining times are forced. |
| Section 9 | QOrient, QRetype, QSpare, QPlusOne, QSharp | The original input stays fixed. Only the construction of the principal rows changes. One additional global inequality takes care of every first mark in the sign layers. |
| Section 9, dimension | QDuplicate, QSize, QRepresent, QPrimitive, QThreshold, QPublication | Repeating a fixed test increases dimension by two. Increasing the tail length adds an odd number. All large dimensions are reached before n is specified. |
| Section 9, height | QHeightBox, QHeight, QFiniteCost, QResult, QSlopes | Every finite lattice-convex input has a finite rational minimum. Even a computable bound on the integral coefficients for one k-row witness on each positive input would enumerate the negative instances. |
| Section 9.1 | QAllocateSharpCount, QAllocateSharp, QDemo, QEntryBits, QEntryCount, QDemoExact | Count the distinct chart entries, assign 422 tasks and compute both minima on the 78-dimensional family. |

The labels and modes in the Lean files are finite types. The files also
use the names gate, sync and cal for the comparison, identification and
sign layers. A Boolean in the chart distinguishes whether a displacement
has been applied. The chart time is the difference from its prescribed
time displacement. In particular, a zero chart time can have nonzero
physical time. The formal crossing argument uses the two opposite signs
supplied by the sign tests. The manuscript also explains how to derive
the two signs in the isolated cube argument.

## Scope of the checks

The exported declaration list is in [roots.txt](roots.txt). It includes
the direct theorem, the stronger endpoint and the imported Diophantine
representation theorem. All dependencies of the listed declarations
are checked in the export. Independent verification of that export and
Lean kernel replay have distinct roles. Neither checks how a reader
interprets the words of the original problem.

The coefficient-height theorem includes the intercept and uses integral
tables. The declarations `Q21.unbounded_slopes`, `Q21.unbounded_height_length`
and `Q21.unbounded_slopes_length` handle normal vectors and arbitrary total
computable length functions. They use `Q21.tighten_slopes` and composition.
`Q21.atMost_iff_integral` clears positive denominators. Rescaling
each rational inequality could make its absolute coefficients arbitrarily
small without controlling denominators.

The explicit 78-dimensional example in Section 9.1 illustrates a change
of one row. It has its own elementary decision rule. The general proof
does not give the smallest dimension of undecidability, or decide
the case d = 5.

## The separate numerical illustration

The data in [QDemo.lean](lean/QDemo.lean) use a movement on the time axis.
In the general Diophantine reduction the two displacements vary along an
auxiliary axis. The geometry works pointwise in both cases. The primitive
recursive table enumeration for the example has its own proof.

For 12 tail bits, one comparison and six sign layers there are 19 layers.
The point count is 19 × 8,192 + 4 × 8,190 + 2 × 12 + 6 = 188,438.
[QDemo.ordered](lean/QDemoExact.lean) allows any fixed ordering of the
formal coordinates and entries. The exact minima are proved for all
natural indices without invoking a data file. The separate CSV verification
uses explicit finite tables and the projection argument of Section 5.
The file bytes and the Python implementations are outside the Lean proof.
