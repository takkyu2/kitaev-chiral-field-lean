"""Rational proposals for the cyclic spin channels from the verified radial data."""
import sys
from functools import cache
from decimal import Decimal as R, localcontext
from math import comb
from pathlib import Path

from odd_moments import D, balls

S = 10**32


@cache
def radial(size):
    tab = balls()
    moments = []
    for j in range(size+2):
        walks = sum(comb(j, r)**2 * comb(2*r, r) for r in range(j+1))
        moments.extend((R(walks)/R(9**j), R(tab[j][0])/R(D)))
    return moments


def orbit(mom, sign, size):
    """Gram recurrence on e=6t with interval verification done separately."""
    return recurrence([(u+sign*v)/2 for u, v in zip(mom, mom[1:])], size)


def recurrence(mu, size):
    def prod(f, g):
        return sum(x*y*mu[j+k] for j, x in enumerate(f) for k, y in enumerate(g))

    c = mu[0].sqrt()
    diag, hop = [], []
    polys = [[1/c]]
    for j in range(size):
        f = polys[-1]
        g = [R(0)]+[6*x for x in f]
        a = prod(g, f)
        for index, x in enumerate(f):
            g[index] -= a*x
        if j:
            for index, x in enumerate(polys[-2]):
                g[index] -= hop[-1]*x
        b = prod(g, g).sqrt()
        diag.append(a)
        hop.append(b)
        polys.append([x/b for x in g])
    return c, diag, hop, polys


@cache
def channels(size):
    with localcontext() as ctx:
        ctx.prec = 110
        mom = radial(size)
        return [orbit(mom, sign, size) for sign in (1, -1)]


@cache
def rays(size):
    with localcontext() as ctx:
        ctx.prec = 110
        mom = radial(size)
        return [recurrence(mom, size),
                recurrence([u-v for u, v in zip(mom, mom[2:])], size)]


M = 14


def render(transverse=False):
    with localcontext() as ctx:
        ctx.prec = 110

        def line(row):
            return "[" + ", ".join(str(round(x*S)) for x in row) + "]"

        out = []
        if transverse:
            names, chains = ("commonChain", "verticalChain"), rays(M)
        else:
            names, chains = ("plusChain", "minusChain"), channels(M)
        for name, (head, diag, hop, polys) in zip(names, chains):
            out.extend([f"def {name} : Chain where", f"  first := {round(head*S)}",
                        "  diag := " + line(diag), "  hop := " + line(hop),
                        "  polys :=\n    [" + ",\n     ".join(map(line, polys)) + "]", ""])
        return "\n".join(out)


if __name__ == "__main__":
    if sys.argv[1:] == ["--emit"]:
        print(render(), end="")
    elif sys.argv[1:] == ["--rays"]:
        print(render(transverse=True), end="")
    elif sys.argv[1:] == ["--check"]:
        source = (Path(__file__).resolve().parents[1] / "Chiral/BathData.lean").read_text()
        if source.count(render()) != 1:
            raise SystemExit("Channel data mismatch")
        print("2 cyclic chains, 14 rows + leakage, scale=10^32: matched")
    else:
        raise SystemExit("use --emit, --rays or --check")
