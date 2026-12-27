"""Generate small trial columns, with exact action including leakage for diagnostics."""
from collections import defaultdict
from decimal import localcontext
from itertools import combinations
from math import sqrt
from pathlib import Path
import sys

from jacobi_bath import S, channels


def combine(*terms):
    out = defaultdict(int)
    for coeff, vector in terms:
        for key, value in vector.items():
            out[key] += coeff*value
    return {k: v for k, v in out.items() if v}


def dot(u, v):
    return sum(x*v.get(k, 0) for k, x in u.items())


def norm(u):
    return sqrt(dot(u, u))


class Chain:
    def __init__(self, m):
        self.step = m+1
        self.head, self.t, self.b = [], [], []
        with localcontext() as ctx:
            ctx.prec = 120
            for c, a, b, _ in channels(m):
                self.head.append(round(c*S))
                self.t.extend([round(x*S) for x in a] + [0])
                self.b.extend([round(x*S) for x in b] + [0])

    def hop(self, vector):
        ans = defaultdict(int)
        for mask, x in vector.items():
            bits = mask
            while bits:
                u = bits & -bits
                j = u.bit_length()-1
                ans[mask] += self.t[j]*x
                for w, b in ((u//2, self.b[j-1]), (u*2, self.b[j])):
                    if b and not mask & w:
                        ans[mask ^ u ^ w] += b*x
                bits -= u
        return ans

    def d(self, vector, dag):
        ans = defaultdict(int)
        for j, amp in enumerate(self.head):
            bit = 1 << (j*self.step)
            for mask, x in vector.items():
                if bool(mask & bit) == (dag ^ bool(j)):
                    continue
                sign = 1-2*((mask & (bit-1)).bit_count()%2)
                ans[mask ^ bit] += sign*amp*x
        return ans

    def a(self, v):
        return combine((1, self.d(v, True)), (1, self.d(v, False)))

    def price(self, v):
        return combine((S, self.hop(v)), (2*S*S, v), (-4, self.d(self.d(v, False), True)))

    def score(self, w, z, scale):
        vac = {0: 1}
        rw = combine((1, self.price(w)), (-scale*S, self.d(vac, True)))
        rz = combine((1, self.price(z)), (-scale*S*S, vac), (-4*S, self.a(w)))
        ew, ez = norm(rw)/(scale*S*S), norm(rz)/(scale*S*S)
        az = self.a(z)
        u, v = self.a(vac), self.hop(az)
        a = z.get(0, 0)/scale
        o = a + dot(u, v)/(2*scale*S**3)
        b = (dot(z, z) + dot(z, self.hop(z))/(2*S) + dot(az, v)/(2*S**3))/scale**2
        residual = ez+4*ew/.21904
        error = residual/.21904
        metric = sqrt(error*residual+2.75*error**2)
        low = 1.5*o*o/2.575 - b/2 - a - error - (2*sqrt(b)+metric)*metric
        return (ew, ez, a, o, b, low)


def support(m, cap, budget, charge):
    for j in range((cap-charge)//2+1):
        for p in combinations(range(m), j+charge):
            if sum(p) > budget:
                continue
            for q in combinations(range(m), j):
                if sum(p)+sum(q) <= budget:
                    yield sum(1 << i for i in p) + sum(1 << (m+1+i) for i in q)


def find(op, cap, budget, keep=None, weight=22, scale=10**10):
    import numpy as np
    import scipy.sparse as sp
    from scipy.sparse.linalg import spsolve

    m = op.step-1
    sequences = [list(support(m, cap-1, budget, 1)),
                 list(support(m, cap, budget, 0))+list(support(m, cap, budget, 2))]
    columns = [(i, k) for i, ks in enumerate(sequences) for k in ks]
    rows, ridx, cidx, data = {}, [], [], []
    for col, (i, k) in enumerate(columns):
        def emit(tag, v, divisor):
            for mask, val in v.items():
                key = (tag, mask)
                idx = rows.setdefault(key, len(rows))
                ridx.append(idx)
                cidx.append(col)
                data.append(val/divisor)

        emit(i, op.price({k: 1}), S*S/(weight if i == 0 else 1))
        if i == 0:
            emit(1, op.a({k: 1}), -S/4)
    A = sp.csc_matrix((data, (ridx, cidx)), shape=(len(rows), len(columns)))
    rhs = np.zeros(len(rows))
    rhs[rows[(0, 1)]] = op.head[0]*weight/S
    rhs[rows[(1, 0)]] = 1
    active = np.arange(len(columns))
    limits = [len(columns)] if not keep else [len(columns)]+list(keep)
    for limit in limits:
        if limit < len(active):
            ranking = abs(coef)*np.sqrt(np.asarray(B.power(2).sum(axis=0)).ravel())
            active = np.sort(active[np.argsort(-ranking)[:limit]])
        B = A[:, active]
        coef = spsolve((B.T@B).tocsc(), B.T@rhs)
        answer = [{}, {}]
        for col, x in zip(active, coef):
            i, k = columns[col]
            if round(float(x)*scale):
                answer[i][k] = round(float(x)*scale)
        yield answer[0], answer[1], scale


def sweep():
    for m in (5, 6, 7, 8, 9, 10, 11, 12):
        op = Chain(m)
        for cap in (4, 6):
            if m < 6 and cap == 6:
                continue
            for w, z, scale in find(op, cap, m-1, [900, 600, 400, 250, 175, 120, 85, 60]):
                if len(w)+len(z) < 60:
                    continue
                ew, ez, a, o, b, low = op.score(w, z, scale)
                print(f"m={m:2d} cap={cap} {len(w):4d}+{len(z):4d} ew={ew:.7f} ez={ez:.7f} z={a:.5f} O={o:.4f} B={b:.3f} lb={low:.4f}")


M, SCALE = 14, 10**10


def render(v, indent=0):
    if all(k == 0 for k in v):
        return "(v (%d))" % v.get(0, 0)
    bit = min(k & -k for k in v if k)
    left = render({k: x for k, x in v.items() if not k & bit}, indent+1)
    right = render({k ^ bit: x for k, x in v.items() if k & bit}, indent+1)
    space = "\n" + "  "*(indent+2) if len(left)+len(right) > 90 else " "
    return "(br %d%s%s%s%s)" % (bit.bit_length()-1, space, left, space, right)


def proposals():
    op = Chain(M)
    for w, z, _ in find(op, 6, 13, [1200, 900], scale=SCALE):
        pass
    print("def wTrial : Col :=\n  " + render(w) + "\n")
    print("def zTrial : Col :=\n  " + render(z))


def parse(src, name):
    import re
    part = src.split("def " + name + " : Col :=\n  ")[1].split("\n\n")[0]
    tokens = iter(re.findall(r"br|v|-?\d+", part))

    def read(low=0):
        kind, key = next(tokens), int(next(tokens))
        if kind == "v":
            return {0: key} if key else {}
        assert low <= key < 30 and key not in (14, 29)
        l, r = read(key+1), read(key+1)
        l.update({k+(1 << key): val for k, val in r.items()})
        return l

    out = read()
    if render(out) != part:
        raise SystemExit("Inconsistent sparse vector " + name)
    return out


def check():
    root = Path(__file__).resolve().parents[1] / "Chiral"
    src = (root / "ColumnsData.lean").read_text()
    op = Chain(M)
    w, z = parse(src, "wTrial"), parse(src, "zTrial")
    assert (len(w), len(z)) == (429, 471)
    vac = {0: SCALE}
    rw = combine((S, op.d(vac, True)), (-1, op.price(w)))
    rz = combine((S*S, vac), (4*S, op.a(w)), (-1, op.price(z)))
    u, az = op.a(vac), op.a(z)
    ta = op.hop(az)
    den = 2*S**3*SCALE**2
    raw_d = den + dot(u, op.hop(u))
    raw_o = 2*S**3*z[0]*SCALE + dot(u, ta)
    raw_b = 2*S**3*dot(z, z) + S**2*dot(z, op.hop(z)) + dot(az, ta)
    for name, col in (("W", w), ("Z", z), ("AZ", az), ("AΩ", u)):
        print("%s count=%d norm1=%d work=%d" % (name, len(col), sum(map(abs, col.values())),
              sum(k.bit_count()*abs(x) for k, x in col.items())))
    assert 10**10*dot(rw, rw) <= 325**2*SCALE**2*S**4
    assert 10**8*dot(rz, rz) <= 275**2*SCALE**2*S**4
    assert 100000*raw_d <= 257470*den
    assert 1000*raw_o >= 29565*den
    assert 10*raw_b <= 4460*den
    assert abs(z[0]) <= 12*SCALE
    print("W²=%d Z²=%d" % (dot(rw, rw), dot(rz, rz)))
    print("D,O,B=%d,%d,%d / %d" % (raw_d, raw_o, raw_b, den))
    print("Z0=%d / %d" % (z[0], SCALE))
    assert 1199*SCALE <= 100*z[0]


if __name__ == "__main__":
    if sys.argv[1:] == ["--sweep"]:
        sweep()
    elif sys.argv[1:] == ["--emit"]:
        proposals()
    elif sys.argv[1:] == ["--check"]:
        check()
    else:
        raise SystemExit("use --emit, --check or --sweep")
