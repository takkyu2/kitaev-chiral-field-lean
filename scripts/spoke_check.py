"""Deterministic integer audit of the aligned star, independent of Lean's sparse tries."""
from decimal import localcontext
from fractions import Fraction
from pathlib import Path
import sys

from jacobi_bath import M, S, rays
from trial_search import Chain, SCALE, combine, dot, parse


class Directions(Chain):
    def __init__(self, integer=True):
        self.step = M+1
        self.unit = S if integer else 1.0
        self.t, self.b = [], []
        with localcontext() as ctx:
            ctx.prec = 110

            def number(x):
                return round(x*S) if integer else float(x)

            horizontal, vertical = rays(M)
            for _, diagonal, hops, _ in (horizontal, vertical):
                self.t.extend(list(map(number, diagonal))+[0])
                self.b.extend(list(map(number, hops))+[0])
            assert number(horizontal[0]) == self.unit
            self.vertical = number(vertical[0])

    @staticmethod
    def a(x):
        return {k ^ 1: c for k, c in x.items()}

    @staticmethod
    def skew(x, i):
        bit = 1 << i
        # c†-c. Reverse sign for an occupied site and for odd parity below it.
        return {k ^ bit: c * (-1)**((k & (bit*2-1)).bit_count() % 2)
                for k, c in x.items()}

    def longitudinal(self, x):
        return combine((self.t[0], self.skew(x, 0)), (self.b[0], self.skew(x, 1)))

    def neighbor(self, x):
        return combine((1, self.longitudinal(x)), (6*self.vertical, self.skew(x, self.step)))

    def price(self, x):
        # The integer action has denominator 12 S, including the two boundary slots.
        return combine((12, self.hop(x)), (4, self.a(self.neighbor(x))))

    def metric(self, x):
        # Use (T + A T A)/2 and compare it with the commutator reduction.
        return combine((12*self.unit, x), (6, self.hop(x)), (6, self.a(self.hop(self.a(x)))))

    def rotated(self, x):
        result = {}
        for k, c in x.items():
            factor = (-2)**((k >> self.step).bit_count())
            if isinstance(c, int):
                q, r = divmod(c, factor)
                assert r == 0
                result[k] = q
            else:
                result[k] = c/factor
        return result


def reports(columns, op):
    w, z, j, k = columns
    e = {0: SCALE}
    d = 12*S
    y = op.rotated(z)
    f = op.metric(y)
    assert f == combine((d, y), (12, op.hop(y)), (6, op.a(op.longitudinal(y))))
    rw = combine((6*S, op.a(e)), (1, op.neighbor(e)), (-1, op.price(w)))
    rz = combine((d, e), (4*d, op.a(w)), (-1, op.price(z)))
    rj = combine((2, f), (-d, e), (-1, op.price(j)))
    rk = combine((4*d, op.a(j)), (-1, op.price(k)))

    for name, x, n, mass, work in (
        ("w", w, 2650, 5, 8), ("z", z, 1650, 30, 39), ("j", j, 1700, 430, 600),
        ("k", k, 1250, 2100, 3200), ("rotated", y, 1650, 24, 24),
    ):
        size = sum(map(abs, x.values()))
        cost = sum(m.bit_count()*abs(c) for m, c in x.items())
        assert len(x) == n and size <= SCALE*mass and cost <= SCALE*work
        print(f"aligned {name} count={n} norm1={size} work={cost}")

    den = (d*SCALE)**2
    for name, x, p, q in (
        ("w", rw, 1613, 10**6), ("z", rz, 102, 10**4),
        ("j", rj, 154, 1000), ("k", rk, 19, 10),
    ):
        value = dot(x, x)
        assert value*q*q <= den*p*p
        print(f"aligned r_{name}²={value} / {den}")
    den = d*SCALE**2
    total = 0
    for name, value, lo in (
        ("metric", 2*dot(z, f), 635924500), ("head", -2*z[0]*d*SCALE, -23987625),
        ("j", 2*dot(j, rz), 7329), ("k", 2*dot(k, rw), 25277),
    ):
        assert lo*den <= value*10**6 <= (lo+1)*den
        total += value
        print(f"aligned {name} contribution={value} / {den}")
    center = Fraction(total, den)
    assert 611969 <= center*1000 <= 611970
    print(f"aligned corrected value={center}")

    # Reproduce the outward rounding in SpokeClose and SpokeControl.
    rat = Fraction
    rounding = 2*(30*rat(2, 10**6) + 430*rat(1, 10**6) + 2100*rat(2, 10**7))
    assert rounding <= rat(3, 1000)
    inv = rat(100000, 21904)
    dw, dz, source = rat(742, 10**5), rat(183, 1000), rat(40, 1000)
    assert inv*rat(1625, 10**6) <= dw and rat(103, 10**4)+4*dw <= source
    assert inv*source <= dz and dz*source+rat(11, 4)*dz**2 <= rat(316, 1000)**2 <= rat(1, 10)
    linear = 2*(dz*rat(155, 1000) + dw*rat(192, 100))
    assert 61188 <= (rat(611966, 1000)-linear)*100
    assert (rat(611973, 1000)+linear)*100 <= 61206
    print("aligned residual budget: [611.78, 612.26]")


def check():
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    directory = Path(__file__).resolve().parents[1] / "Chiral"
    primal = (directory / "SpokePrimary.lean").read_text()
    dual = (directory / "SpokeAdjoint.lean").read_text()
    columns = (parse(primal, "primaryW"), parse(primal, "primaryZ"),
               parse(dual, "adjointZ"), parse(dual, "adjointW"))
    reports(columns, Directions())


if __name__ == "__main__":
    if sys.argv[1:] != ["--check"]:
        raise SystemExit("use --check")
    check()
