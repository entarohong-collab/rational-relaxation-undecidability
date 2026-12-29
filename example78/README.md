# One extra inequality in dimension 78

The two input sets correspond to n = 0 and n = 1 in Section 9.1 of
*Undecidability of rational relaxation complexity in fixed dimension*.
Each set contains 188,438 distinct integer points. The minimum over
both real and rational rows changes from 8,192 to 8,193. This is an
illustration of the geometric construction. It does not provide a bound
on the dimension where undecidability starts.

## Reading the files

Each of case0 and case1 contains two compressed ASCII CSV files.

- points.csv.gz contains the 78 integer coordinates in the header order.
- rows.csv.gz contains an intercept followed by 78 integer coefficients
  in that same order. Every row means intercept + dot(coefficients, point) >= 0.

The header does not count as a point. All entries of the point table
are the same in the two examples except column t at one-based row
155666 (0 to -1) and row 163859 (1 to 2).

## Checks

Use Python 3.11 or later without -O. No dependencies are required.

~~~sh
python -I -B check_tables.py case0 case1
python -I -B spare_test.py case0 case1
python -I -B examples.py
python -I -B examples.py --emit 2 newdirectory
~~~

The first program reads the two tables without importing the generator.
It checks the entire input set, the two changed entries, the recovered
projection inequalities and their coefficient bounds. It computes
minima over each even cube by parity, tests the rejecting rows at odd
vertices and intersects time bounds at displaced positions. Thus it can
check acceptance on all input points without evaluating three billion
point and row pairs separately. The proof of why the projection
bounds exclude distant integer points is in Section 9.1. The second
program evaluates every inequality at the six undisplaced first marks of
the sign layers and checks both changing entries. At n = 1 each of these
six unlisted points violates only row 3, with slack -1. Replacing that
row by a tautology would admit all six. The third program constructs the
integer systems and checks the assignments.
The final command illustrates generation of another input. Use a new
directory for each export.

The lower bound against arbitrary systems uses the mathematical
argument in the paper. These numerical checks have a separate role
from the Lean proof. See QDemo.exact_example and QDemo.ordered in
the source archive for the mathematical family at every n. The scripts
do not certify the equivalence of arbitrary implementations.
