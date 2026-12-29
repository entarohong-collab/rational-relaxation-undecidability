"""Show why the extra row matters in the two numerical tables.

Only the standard library is needed. This reads the final CSV files directly.
It neither imports the constructor nor reuses the table checker's logic.
"""
from __future__ import annotations
import csv
import gzip
import json
import sys
from pathlib import Path


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def table(folder, stem):
    with gzip.open(folder / (stem + ".csv.gz"), "rt", encoding="ascii", newline="") as stream:
        rd = csv.reader(stream)
        names = tuple(next(rd))
        require(len(set(names)) == len(names), "duplicate column")
        yield names
        for line in rd:
            require(len(line) == len(names), "record width")
            yield tuple(map(int, line))


def inspect(folder, n):
    pts = table(folder, "points")
    rows = table(folder, "rows")
    cols = next(pts)
    require(len(cols) == 78 and next(rows) == ("intercept",) + cols, "coordinate order")
    marks = {
        tuple(int(col in ("zeta" + str(j), "EF" if j < 3 else "EG")) for col in cols): j
        for j in range(6)
    }
    require(len(marks) == 6 and all(sum(p) == 2 for p in marks), "sign-layer marks")
    tracked = {}
    count = 0
    for count, point in enumerate(pts, 1):
        require(point not in marks, "an undisplaced mark is listed")
        if count in (155666, 163859):
            tracked[count] = point[cols.index("t")]
    require(count == 188438 and tracked == {155666: -n, 163859: n + 1}, "moving entries")
    rejected = [[] for _ in range(6)]
    count = 0
    support = {j: [i + 1 for i, bit in enumerate(pt) if bit] for pt, j in marks.items()}
    for count, row in enumerate(rows, 1):
        if n == 1 and count == 3:
            expected = tuple(-1 if col in ("EF", "EG") else
                             int(col.startswith(("c", "D"))) for col in cols)
            require(row == (0,) + expected, "spare inequality")
        for j, (i, k) in support.items():
            slack = row[0] + row[i] + row[k]
            if slack < 0:
                rejected[j].append([count, slack])
    require(count == 8192 + n, "row count")
    require(all(rejected), "a mark is accepted")
    if n == 1:
        require(rejected == [[[3, -1]] for _ in range(6)], "unexpected sign-layer rejection")
    return dict(n=n, t_at_one_based_rows=tracked, rejecting_rows_and_slacks=rejected)


if __name__ == "__main__":
    if len(sys.argv) != 3:
        raise SystemExit("Usage: python spare_test.py case0 case1")
    results = [inspect(Path(folder), n) for n, folder in enumerate(sys.argv[1:])]
    print(json.dumps(dict(instances=results, points_admitted_upon_dropping_row_three_at_n_one=6,
                          scope="the six undisplaced first marks only"), sort_keys=True))
