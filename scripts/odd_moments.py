"""Generate the high-order seed pair and the downward moment certificate.

Run on the verification host. The Lean kernel checks all divisions,
the endpoint remainder and the inequalities propagated in reverse.
"""
from functools import cache
from fractions import Fraction
from math import ceil
from pathlib import Path
import sys

K, N, D = 60, 1600, 10**120


def fractions(k=K, cutoff=N):
    a, b, c, u, v = 1, 1, 6, 1, 6
    for n in range(cutoff):
        a, r = divmod(a*(4*n-4*k-2), n+1)
        assert r == 0
        w, r = divmod((17*(n+1)*(n+2)+6)*c-72*(n+1)**2*b, (n+2)**2)
        assert r == 0
        b, c = c, w
        u, v = 36*u+a*b, 36*v+a*c
    x = Fraction(u, 36**cutoff)
    y = Fraction(9*u-v, 9*36**cutoff)
    remainder = Fraction(abs(a*(2*k+1-2*cutoff)), 4**cutoff)
    return x, y, remainder


@cache
def balls():
    x, y, rem = fractions()
    radius = ceil(D*rem)+1
    tab = [(round(x*D), radius), (round(y*D), radius)]
    for j in reversed(range(K)):
        a = (2*j+3)**2
        b = 10*(2*j+3)*(2*j+5)+12
        c = 9*(2*j+5)**2
        (u, r), (v, s) = tab[:2]
        z = round(Fraction(b*u-c*v, a))
        err = 1+abs(a*z-b*u+c*v)+b*r+c*s
        tab.insert(0, (z, (err+a-1)//a))
    return tab


def render():
    table = balls()
    first, second = table[-2:]
    output = [
        "def start0 : Box := ⟨%s, %s⟩" % first,
        "def start1 : Box := ⟨%s, %s⟩" % second,
        "",
        "def bounds : List Box :=",
    ]
    for i, row in enumerate(table[:-2]):
        output.append(("  [" if i == 0 else "   ") + "⟨%s, %s⟩," % row)
    output.append("   start0, start1]")
    return "\n".join(output) + "\n"


if __name__ == "__main__":
    if sys.argv[1:] == ["--emit"]:
        print(render(), end="")
    elif sys.argv[1:] == ["--check"]:
        source = (Path(__file__).resolve().parents[1] / "Chiral/WalkAnchors.lean").read_text()
        if source.count(render()) != 1:
            raise SystemExit("Odd moment data mismatch")
        print("62 odd moments, k=60, n=1600, scale=10^120: matched")
    else:
        raise SystemExit("use --emit or --check")
