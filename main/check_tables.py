"""Verify the two example CSV pairs without importing the constructor.
Run with two arguments, the directories for n=0 and n=1, in this order.
All operations are over integers. No optimization packages are used.
"""
from collections import Counter
import csv
import gzip
import json
from pathlib import Path
import sys

def indexed(p, m):
    return [p + str(i) for i in range(m)]

mu, zeta, e, d, x, c, fullD = [indexed(t, s) for t, s in
    [('mu', 12), ('zeta', 6), ('e', 12), ('d', 12), ('x', 12), ('c', 12), ('D', 6)]]
hsel = ['home'] + mu + zeta
blocks = [['a', 'b'] + x] + [[e[j], d[j]] + c for j in range(12)]
blocks += [[('EF' if i < 3 else 'EG'), u] + c for i, u in enumerate(fullD)]
cols = mu + zeta + blocks[0] + e + d + c + ['EF', 'EG'] + fullD + ['t', 'y']
names = ['home'] + cols
time = names.index('t')
odd = {b for b in range(16384) if b.bit_count() & 1}
even = set(range(16384)) - odd
displacements = [(0, -1), (-1, 1), (1, 1), (0, 1), (1, -1), (-1, -1)]


def records(folder, which):
    with gzip.open(Path(folder)/(which + '.csv.gz'), 'rt', encoding='ascii', newline='') as f:
        rd = csv.reader(f)
        header = next(rd)
        assert header == (cols if which == 'points' else ['intercept'] + cols)
        for row in rd:
            assert len(row) == len(header)
            yield tuple(map(int, row))


def check_points(folder, n):
    # Each projected bit string and each of its input times must appear once.
    groups = [set() for _ in hsel]
    flags = [set() for _ in hsel]
    for coords in records(folder, 'points'):
        s = coords[:18]
        assert min(s) >= 0 and sum(s) <= 1
        h = 0 if not any(s) else 1 + s.index(1)
        z = dict(zip(cols, coords))
        word = [z[b] for b in blocks[h]]
        assert min(word) >= 0 and max(word) <= 1
        b = sum(v << j for j, v in enumerate(word))
        ones = sum(map(abs, coords[18:])) - b.bit_count()
        if b in even:
            assert ones == abs(z['t'])
            key = (b, z['t'])
            assert key not in groups[h]
            groups[h].add(key)
        else:
            assert h and b in (1, 2) and b not in flags[h]
            flags[h].add(b)
            if h <= 12:
                assert ones == z[x[h-1]] == 1
            else:
                j = h - 13
                assert b == 2 and (z['a'], z['y']) == displacements[j]
                assert z['t'] == [0, -n, n+1, 0, 0, -1][j]
                assert ones == abs(z['t']) + abs(z['a']) + 1
    for h in range(19):
        assert groups[h] == {(b, q) for b in even for q in
            (range(-2, 3) if (not h and b >= 4) else (0,))}
        assert flags[h] == (set() if not h else {1, 2} if h <= 12 else {2})
    return sum(map(len, groups)) + sum(map(len, flags))


# Independent construction of the multiset of bounding inequalities.
class Vec(tuple):
    def __add__(self, a):
        return Vec(u+v for u, v in zip(self, a, strict=True))

    def __neg__(self):
        return Vec(-u for u in self)

    def __sub__(self, a):
        return self + (-a)

    def __rmul__(self, a):
        return Vec(a*u for u in self)


basis = {b: Vec(int(i == j) for i in range(79)) for j, b in enumerate(names)}
zero = Vec([0] * 79)


def total(seq):
    return sum((basis[u] for u in seq), zero)


def expected():
    g = []
    home, a, y = (basis[u] for u in ('home', 'a', 'y'))
    z = total(zeta)
    u = total(mu) + z
    small = total(fullD)
    for t, cap in [('b', home), ('EF', total(zeta[:3])), ('EG', total(zeta[3:]))]:
        g.extend([basis[t], cap-basis[t]])
    for j in range(12):
        for t in (e[j], d[j]):
            g.extend([basis[t], basis[mu[j]] - basis[t]])
        g.extend([basis[c[j]], u-basis[c[j]]])
        gap = home - basis[x[j]]
        front = basis[e[j]] + basis[d[j]]
        g.extend([basis[x[j]], gap+front, gap+2*basis[mu[j]]-front])
        g.extend(gap + u - basis[b] for b in c)
    for mult in [small, z-basis['EF']-basis['EG'], *(u-basis[b] for b in c)]:
        g.extend([5*mult+a, 5*mult+home-a, 5*mult+y, 5*mult-y])
    for j, (ra, ry) in enumerate(displacements):
        cur = basis[fullD[j]]
        g.extend([cur, basis[zeta[j]]-cur])
        money = 5*(small-cur)
        eta = ry*y
        dev = a-ra*eta
        # The other component y-ry*eta is identically zero in this example.
        g.extend([money+eta, money+dev, money+home-dev, money, money, money+cur-eta])
    assert len(g) == 362
    return Counter(g)


def restore(row):
    # Reinsert the deleted home selector.
    b = row[0]
    return Vec([b] + [u+b for u in row[1:19]] + list(row[19:]))


def projections(rows):
    big = 1907525
    raw = Counter()
    for f in rows:
        if f[time]:
            continue
        g = Vec((u + big//2)//big for u in f)
        if g == zero:
            continue
        b = f-big*g
        assert not g[time] and not b[time] and 1321*sum(map(abs, b)) < big
        raw[g] += 1
    assert raw == expected()
    return sum(raw.values())


def bitsum(coeff, b):
    return sum(u for j, u in enumerate(coeff) if b >> j & 1)


def integer_time_bounds(values):
    lo, hi = None, None
    for slope, at_zero in values:
        if slope < 0:
            u = at_zero // (-slope)
            hi = u if hi is None else min(hi, u)
        elif slope > 0:
            u = -(at_zero // slope)
            lo = u if lo is None else max(lo, u)
        elif at_zero < 0:
            return (1, 0)
    assert lo is not None and hi is not None
    return lo, hi


def check_layers(rows, n):
    for h, group in enumerate(blocks):
        indices = [names.index(name) for name in group]
        covered, time_signs = set(), set()
        ordinary = {-1: set(), 1: set()}
        for row in rows:
            v, slope = row[h], row[time]
            coeff = [row[i] for i in indices]
            best = sum(x for x in coeff if x < 0)
            last = best + v
            mask = sum(1 << i for i, u in enumerate(coeff) if u < 0)
            # The cheapest even word either minimizes the full cube or flips
            # one bit of least possible absolute cost.
            assert last + (min(map(abs, coeff)) if mask in odd else 0) >= 0
            if h:
                if last < 0:
                    covered.add(mask)
                if v + sum(x for x in coeff if x > 0) < abs(slope):
                    time_signs.add(slope > 0)
            else:
                # Exact minima among even words with a nonempty tail.
                # p is a lower bound for a given parity and occupancy.
                p = {(0, 0): v}
                for j, a in enumerate(coeff):
                    nxt = p.copy()
                    for (parity, flag), base in p.items():
                        key = (1-parity, flag or j >= 2)
                        nxt[key] = min(nxt.get(key, base+a), base+a)
                    p = nxt
                assert p[0, 1] >= 2*abs(slope)
                if last + 31*abs(slope) < 0:
                    covered.add(mask)
                if abs(slope) == 1 and last == -32 and all(abs(a) == 34 for a in coeff):
                    ordinary[slope].add(mask)
        if h:
            assert covered == odd and time_signs == {False, True}
            if h <= 12:
                for j in range(2):
                    result = integer_time_bounds((f[time], f[h]+f[indices[j]]+
                                                    f[names.index(x[h-1])]) for f in rows)
                    assert result == (0, 0)
            else:
                j = h - 13
                a, y = displacements[j]
                t = [0, -n, n+1, 0, 0, -1][j]
                result = integer_time_bounds((f[time], f[h]+f[indices[1]]+
                                                a*f[names.index('a')]+y*f[names.index('y')])
                                             for f in rows)
                assert result == (t, t)
        else:
            # The two principal slopes bound |time| by 31 everywhere.
            for sg in (8, -8):
                f, = (f for f in rows if f[time] == sg)
                assert f[h] + sum(max(0, f[i]) for i in indices) <= 31*8
            assert odd - {1, 2} <= covered
            for b in (0, 1, 2, 3):
                result = integer_time_bounds((f[time], f[h]+bitsum([f[i] for i in indices], b))
                                             for f in rows)
                if b in (1, 2):
                    assert result[0] > result[1]
                else:
                    assert result == (0, 0)
            # At every other even word both signs occur with neighbor
            # slack two, giving exactly the five allowed integers.
            for b in even - {0, 3}:
                for sg in (-1, 1):
                    assert any((b ^ (1 << j)) in ordinary[sg] for j in range(14))


def run(folder, n):
    num = check_points(folder, n)
    assert num == 188438
    rows = [restore(row) for row in records(folder, 'rows')]
    assert len(rows) == 8192+n
    bounded = projections(rows)
    check_layers(rows, n)
    return dict(n=n, dimension=len(cols), points=num, rows=len(rows),
                projection_rows=bounded, layers=len(blocks),
                input_inequalities=num*len(rows))


def main():
    if not __debug__ or len(sys.argv) != 3:
        raise SystemExit('Usage: python check_tables.py case0 case1 (no -O)')
    dirs = sys.argv[1:]
    trials = [run(folder, n) for n, folder in enumerate(dirs)]
    diff = []
    for j, (a, b) in enumerate(zip(*(records(d, 'points') for d in dirs), strict=True), 1):
        if a != b:
            diff.extend((j, u, y-x) for u, x, y in zip(cols, a, b, strict=True) if x != y)
    assert len(diff) == 2 and diff[0][0] != diff[1][0]
    assert [q[1:] for q in diff] == [('t', -1), ('t', 1)]
    print(json.dumps({'instances': trials, 'changes_one_based': diff, 'ok': True}, sort_keys=True))


if __name__ == '__main__':
    main()
