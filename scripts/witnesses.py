"""Reconstruct the integer witnesses, once per family, using the standard library."""
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]


def source(name):
    return (ROOT / "Chiral" / (name + ".lean")).read_text(encoding="utf-8")


def quadrature():
    import find_quadrature as quad

    buf = StringIO()
    with redirect_stdout(buf):
        quad.main()
    # Compare all polynomial coefficients and both full lists of endpoints.
    stored = "".join(source("Nodes14").split())
    expected = "".join(buf.getvalue().split())
    if stored.count(expected) != 1:
        raise ValueError("Quadrature data mismatch")
    print("Quadrature polynomial degree 14, 14 lower and 29 upper endpoints matched.")
    print(buf.getvalue(), end="")


def columns():
    import odd_moments as moments
    import jacobi_bath as bath
    import trial_search as trial
    import spoke_check as spoke

    if source("WalkAnchors").count(moments.render()) != 1:
        raise ValueError("Odd moment data mismatch")
    print("62 odd moments, k=60, n=1600, denominator 10^120 matched.")
    if source("BathData").count(bath.render()) != 1:
        raise ValueError("Channel data mismatch")
    print("Two cyclic chains with 14 rows and leakage, denominator 10^32 matched.")
    # Use the same two generated chains. No search or floating-point fit is run.
    trial.check()
    if source("SpokeJacobi").count(bath.render(transverse=True)) != 1:
        raise ValueError("Common or transverse Jacobi data mismatch")
    print("Common and transverse chains with 14 rows and leakage, denominator 10^32 matched.")
    spoke.check()
    if any(f.cache_info().misses != 1 for f in
           (moments.balls, bath.radial, bath.channels, bath.rays)):
        raise ValueError("Unexpected witness recomputation")


if __name__ == "__main__":
    if sys.flags.optimize or not __debug__:
        raise SystemExit("Assertions must be enabled")
    if sys.argv[1:] == ["quadrature"]:
        quadrature()
    elif sys.argv[1:] == ["columns"]:
        columns()
    else:
        raise SystemExit("Expected quadrature or columns")
