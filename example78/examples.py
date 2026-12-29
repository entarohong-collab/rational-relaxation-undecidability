"""Exact worked example from FixedDimension.tex. Python 3.10+, standard library.

python examples.py                         # check n=0,1,2 and small arithmetic tests
python examples.py --emit 1 path/to/newdir # also write a reproducible instance

The two gzip CSV files have headers. The first column of rows.csv.gz is
the intercept. All inequalities use >= 0. No row assignment is part of the
input. The tests verify the finite data and the conditions used for the
exhaustive argument in the paper. See the Lean sources for the general proof.
"""
import argparse
import csv
from fractions import Fraction
import gzip
from hashlib import sha256
import io
import json
from pathlib import Path


S, A, H, M = 14, 12, 6, 5
K, Q, L = 1 << (S - 1), 31, 150
js, vs = range(A), range(H)
X, C, E, D = [[p + str(i) for i in js] for p in ('x', 'c', 'e', 'd')]
MU = ['mu' + str(j) for j in js]
Z = ['zeta' + str(v) for v in vs]
P = ['D' + str(v) for v in vs]
SEL = ['lambda'] + MU + Z
I = ['a', 'b'] + X
Y = ['EF', 'EG']
B = [I] + [[E[j], D[j]] + C for j in js] + [[Y[v // 3], P[v]] + C for v in vs]
NAMES = SEL[1:] + I + E + D + C + Y + P + ['t', 'y']
assert len(NAMES) == len(set(NAMES)) == 78
ALL = range(1 << S)
ODD = tuple(x for x in ALL if x.bit_count() % 2)
EVEN = tuple(x for x in ALL if not x.bit_count() % 2)
assert len(ODD) == K == len(EVEN)


def lin(*terms):
    f = {}
    for a in terms:
        k, part = a if isinstance(a, tuple) else (1, a)
        for u, b in ({part: 1} if isinstance(part, str) else part).items():
            f[u] = f.get(u, 0) + k * b
    return {u: b for u, b in f.items() if b}


def dot(f, z):
    return sum(f.get(u, 0) * b for u, b in z.items())


def shift(n):
    triples = [(0, 0, -1), (-1, -n, 1), (1, n + 1, 1),
               (0, 0, 1), (1, 0, -1), (-1, -1, -1)]
    return [dict(zip(('a', 't', 'y'), t)) for t in triples]


def vertex(h, mask):
    z = {SEL[h]: 1}
    while mask:
        b = mask & -mask
        z[B[h][b.bit_length() - 1]] = 1
        mask ^= b
    return z


def displaced(h, r):
    if 1 <= h <= A:
        for b in (1, 2):
            yield lin(vertex(h, b), X[h - 1])
    elif h > A:
        yield lin(vertex(h, 2), r[h - 1 - A])


def points(r):
    for h in range(len(SEL)):
        for mask in EVEN:
            z = vertex(h, mask)
            yield z
            if h == 0 and mask >> 2:
                for t in (-2, -1, 1, 2):
                    yield dict(z, t=t)
        yield from displaced(h, r)


def eliminate(f):
    a = f.get(SEL[0], 0)
    return [a] + [f.get(u, 0) - (a if u in SEL else 0) for u in NAMES]


def walls(r):
    g = []
    z = lin(*Z)
    u = lin(z, *MU)
    for b, cap in [('b', 'lambda'), *zip(E, MU), *zip(D, MU),
                   *((c, u) for c in C), *zip(P, Z),
                   ('EF', lin(*Z[:3])), ('EG', lin(*Z[3:]))]:
        g += [lin(b), lin(cap, (-1, b))]
    for j, x in enumerate(X):
        v = lin('lambda', (-1, x))
        g.extend([lin(x), lin(v, E[j], D[j]), lin(v, (2, MU[j]), (-1, E[j]), (-1, D[j]))])
        g.extend(lin(v, u, (-1, c)) for c in C)
    for s in [lin(*P), *(lin(u, (-1, c)) for c in C), lin(z, (-1, 'EF'), (-1, 'EG'))]:
        g.extend([lin((M, s), 'a'), lin((M, s), 'lambda', (-1, 'a')),
                  lin((M, s), 'y'), lin((M, s), (-1, 'y'))])
    for v in vs:
        other = lin(*(p for p in P if p != P[v]))
        eta = lin((r[v]['y'], 'y'))
        assert dot(eta, r[v]) == 1
        hs = [eta]
        for b in ('a', 'y'):
            hs.extend(lin((sg, b), (-sg * r[v][b], eta)) for sg in (-1, 1))
        for f in hs:
            assert all(abs(dot(f, q)) < M for q in r)
            g.append(lin(f, (max(0, -f.get('a', 0)), 'lambda'), (M, other)))
        g.append(lin(P[v], (-1, eta), (M, other)))
    assert len(g) == 362
    for f in g:
        for h, bits in enumerate(B):
            # Minimum over the entire undisplaced cube.
            assert f.get(SEL[h], 0) + sum(min(0, f.get(b, 0)) for b in bits) >= 0
            assert all(dot(f, z) >= 0 for z in displaced(h, r))
        assert f.get('t', 0) == 0
    return g


def arithmetic():
    for x in range(1, 17):
        for y in range(1, 17):
            e = Fraction(1, 4 * (x + y + 1))
            for sign in (-1, 1):
                a, b = x + sign * e, y + sign * e
                for t, z in [(a + b, x + y), (a * b, x * y)]:
                    assert a > 0 and b > 0 and 0 < sign * (t - z) < 1
    # One comparison alone can give a false agreement.
    f, g = Fraction(3, 4), Fraction(5, 4)
    fp, gp = Fraction(3, 2), Fraction(9, 8)
    assert f < fp and gp < g and 1 < fp < 2 and 1 < gp < 2 and f < 1 < g
    return 256


def allocate(g):
    # A job is (projection index, identification pair, sign pair, time sign).
    jobs = [(i, None, None, 0) for i in range(len(g))]
    jobs += [(None, (j, eps), None, sg) for j in js for eps in (0, 1) for sg in (-1, 1)]
    jobs += [(None, None, v, sg) for v in vs for sg in (-1, 1)]
    assert len(jobs) == 422 and len(jobs) + 2 < 2**(S - 5)
    comp = {1, 2}
    tails = set()
    chosen = []
    restricted = [(b, vertex(0, b)) for b in ODD if (b >> 2) & 15 in (0, 15)]
    groups = [[1 + j] for j in js] + [[1 + A + v for v in group] for group in (vs[:3], vs[3:])]
    for job in jobs:
        i, pair, _, _ = job
        f = g[i] if i is not None else {}
        mask = next(b for b, z in restricted if b not in comp and
                    (not pair or b >> (pair[0] + 2) & 1 == pair[1]) and dot(f, z) == 0)
        comp.add(mask)
        for t in range(1, 1 << A):
            if t in tails or not t.bit_count() % 2:
                continue
            base = t << 2
            tail_slack = sum(f.get(c, 0) for j, c in enumerate(C) if t >> j & 1)
            aux = [0] * len(SEL)
            for group in groups:
                for front in (0, 3):
                    if all(tail_slack + f.get(SEL[h], 0) +
                           (f.get(B[h][0], 0) + f.get(B[h][1], 0) if front else 0) == 0
                           for h in group):
                        for h in group:
                            aux[h] = base + front
                        break
                else:
                    break
            else:
                tails.add(t)
                chosen.append(([mask] + aux[1:], job))
                break
        else:
            raise AssertionError('unavailable auxiliary label')
    left = [b for b in ODD if b not in comp]
    aux_free = (b for b in ODD if b >> 2 and b >> 2 not in tails)
    extras = [[b] * (A + H) for b in aux_free]
    extras.extend([b ^ 3 for b in labels[1:]] for labels, job in chosen)
    colors = {}
    for mask, other in zip(left, extras, strict=True):
        sg = 1 if ((mask >> 2) & 3).bit_count() % 2 else -1
        colors[mask] = sg
        chosen.append(([mask] + other, (None, None, None, sg)))
    for h in range(len(SEL)):
        assert sorted(labels[h] for labels, _ in chosen) == list(ODD[2:])
    for mask in EVEN:
        assert {1, -1} <= {colors.get(mask ^ (1 << j)) for j in range(2, 6)}
    return chosen


def main_rows(r, spare):
    for sg in (1, -1):
        f = {'a': -4 * sg, 'b': 4 * sg, 't': 8 * sg, 'y': -2 * sg}
        f.update(dict.fromkeys(X, 20))
        f.update(dict.fromkeys(E, -sg))
        f.update(dict.fromkeys(D, sg))
        f.update(dict.fromkeys(C, 1))
        f.update({'EF': 6 if spare else sg, 'EG': 6 if spare else -sg})
        for v in vs:
            delta = dot(f, r[v])
            assert abs(delta) >= 2
            if not spare:
                assert (delta > 0) == ((v < 3) == (sg > 0))
            f[P[v]] = -1 if delta > 0 else 2 + abs(delta)
        yield f
    if spare:
        yield lin(*C, *P, (-1, 'EF'), (-1, 'EG'))


def base_row(labels, job, r):
    i, pair, v, sg = job
    reserve = pair is not None or v is not None
    speed = sg * (L if reserve else 1)
    dep = (Q + 1) * abs(speed) if speed else 1
    wt = dep + 2 * abs(speed)
    f = {'t': speed, SEL[0]: labels[0].bit_count() * wt - dep}
    for j, u in enumerate(I):
        f[u] = -wt if labels[0] >> j & 1 else wt
    if v is not None:
        f['y'] = -dot(f, r[v]) * r[v]['y']
        assert dot(f, r[v]) == 0
    uniform = wt + 2 + sum(abs(dot(f, q)) for q in r)
    for h in range(1, len(SEL)):
        if reserve:
            assert labels[h] & 3 == 0
            if h <= A:
                w = [2 + max(0, -f[X[h - 1]])] * 2
            else:
                w = [2, 2 + max(0, -dot(f, r[h - 1 - A]))]
            w += [2] * A
        else:
            w = [uniform] * S
        f[SEL[h]] = -1
        for j, (b, a) in enumerate(zip(B[h], w, strict=True)):
            val = -a if labels[h] >> j & 1 else a
            # A shared bit must have precisely the same coefficient in each layer.
            assert f.setdefault(b, val) == val
            f[SEL[h]] += max(0, -val)
    assert wt - dep >= 2 * abs(speed) and dep > Q * abs(speed)
    return f


def check_base(f, marks, extra, job, guard):
    for h, bits in enumerate(B):
        minimum = f.get(SEL[h], 0) + sum(min(0, f[b]) for b in bits)
        mark = marks[h]
        assert minimum == dot(f, mark) < 0
        assert minimum + min(abs(f[b]) for b in bits) >= (2 * abs(f['t']) if not h else 0)
        assert dot(guard, mark) == 0
    assert all(dot(f, z) >= 0 for z in extra)
    i, pair, v, sg = job
    if pair:
        j, eps = pair
        if eps:
            assert all(dot(f, z) < L for z in extra[2*j:2*j+2])
        else:
            assert f[MU[j]] + sum(max(0, f[b]) for b in B[j + 1]) < L
    if v is not None:
        assert f[Z[v]] + sum(max(0, f[b]) for b in B[A + 1 + v]) < L
        assert dot(f, extra[2*A + v]) < L
    if pair or v is not None:
        assert f['t'] == sg * L
    if i is not None:
        assert f['t'] == 0


def check_main(principal, r, extra):
    f, g = principal[:2]
    assert 4 + 20 * A < 8 * Q and 2 * S + 2 < L
    for h in range(len(SEL)):
        # All undisplaced even inputs are accepted.
        for mask in EVEN:
            z = vertex(h, mask)
            loss = 2 if not h and mask >> 2 else 0
            assert all(dot(row, z) >= loss * abs(row.get('t', 0)) for row in principal)
        for b in (1, 2):
            z = vertex(h, b)
            if not h:
                assert dot(f, z) == -dot(g, z) and abs(dot(f, z)) == 4
            else:
                assert any(dot(row, z) < 0 for row in principal)
                if len(principal) == 3 and h > A and b == 1:
                    # Removing the last row would let this mark pass.
                    assert min(dot(f, z), dot(g, z)) >= 0
        if not h:
            for mask in (0, 3):
                assert dot(f, vertex(0, mask)) == dot(g, vertex(0, mask)) == 0
    for row in principal:
        assert all(dot(row, z) >= 0 for z in extra)


def construct(n):
    r = shift(n)
    g = walls(r)
    extra = [z for h in range(len(SEL)) for z in displaced(h, r)]
    principal = list(main_rows(r, n != 0))
    check_main(principal, r, extra)
    rows = list(principal)
    largest = 0
    assigned = {}
    colors = set()
    for labels, job in allocate(g):
        i, pair, v, sg = job
        f = base_row(labels, job, r)
        marks = [vertex(h, label) for h, label in enumerate(labels)]
        check_base(f, marks, extra, job, g[i] if i is not None else {})
        if i is not None:
            largest = max(largest, sum(abs(x) for x in f.values()))
            assigned[len(rows)] = i
        if pair or v is not None:
            colors.add((pair, v, sg))
        if n:
            for h in range(1 + A, len(SEL)):
                assert dot(f, vertex(h, 1)) >= 0
        rows.append(f)
    assert len(assigned) == len(g) and len(colors) == 4*A + 2*H
    # q >= 1 is the largest negative guard violation. Each selector
    # >= -2q. Any subset sum <= 1 + 2*len(SEL)*q. Box bits have
    # magnitude <= (2*len(SEL)+2)*q. The x bounds and the bounds
    # for S=sum(D) give the following common multiple for all entries
    # except time. A projection row has zero coefficient on time.
    bound = (3 + M * H) * (2 * len(SEL) + 2) + 1
    multiplier = bound * largest + 1
    for p, i in assigned.items():
        rows[p] = lin(rows[p], (multiplier, g[i]))
        assert rows[p].get('t', 0) == 0
    assert len(rows) == K + int(n != 0)
    for f in rows:
        assert set(f) <= set(NAMES + [SEL[0]])
        a, *coef = eliminate(f)
        assert a == f.get(SEL[0], 0)
        for u, b in zip(NAMES, coef, strict=True):
            assert b + (a if u in SEL else 0) == f.get(u, 0)
    delta = [lin(q, (-1, p)) for q, p in zip(r, shift(0), strict=True)]
    assert delta == [{}, lin((-n, 't')), lin((n, 't')), {}, {}, {}]
    assert sum(1 for _ in points(r)) == 188438
    info = {'n': n, 'dimension': len(NAMES), 'k': K, 'guards': len(g),
            'input_points': 188438, 'rows': len(rows), 'amplifier': multiplier,
            'largest_entry': max(abs(x) for f in rows for x in eliminate(f))}
    return r, rows, info


def export(path, r, rows):
    path.mkdir(exist_ok=False)
    for name, header, seq in [
        ('points', NAMES, ([p.get(u, 0) for u in NAMES] for p in points(r))),
        ('rows', ['intercept'] + NAMES, (eliminate(f) for f in rows))]:
        out = path / (name + '.csv.gz')
        with out.open('xb') as raw, gzip.GzipFile(filename='', fileobj=raw, mode='wb', mtime=0) as gz:
            with io.TextIOWrapper(gz, encoding='ascii', newline='') as fp:
                writer = csv.writer(fp, lineterminator='\n')
                writer.writerow(header)
                writer.writerows(seq)
        print(name, sha256(out.read_bytes()).hexdigest())


def main():
    if not __debug__:
        raise SystemExit('Run without -O so that all checks are enabled.')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--emit', nargs=2, metavar=('N', 'NEW_DIRECTORY'))
    opt = parser.parse_args()
    trials = [0, 1, 2] if not opt.emit else [int(opt.emit[0])]
    stats = []
    for n in trials:
        if n < 0:
            parser.error('N must be nonnegative')
        r, rows, info = construct(n)
        stats.append(info)
        if opt.emit:
            export(Path(opt.emit[1]), r, rows)
    print(json.dumps({'ok': True, 'arithmetic_pairs': arithmetic(), 'instances': stats}, sort_keys=True))


if __name__ == '__main__':
    main()
