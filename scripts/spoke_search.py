"""Optional search for four trial vectors. Verification uses only the stored integers."""
import sys

from jacobi_bath import M
from spoke_check import Directions
from trial_search import SCALE, combine, render


class Search(Directions):
    """Floating-point actions with the scale factors removed."""

    def __init__(self):
        super().__init__(integer=False)
        self.ports = ((0, self.t[0]/6), (1, self.b[0]/6), (M+1, self.vertical))

    def neighbor(self, x):
        def toggle(slot, up):
            bit = 1 << slot
            return {mask ^ bit: (1-2*((mask & (bit-1)).bit_count() % 2))*c
                    for mask, c in x.items() if bool(mask & bit) != up}

        return combine(*[(t*(2*up-1), toggle(slot, up))
                         for slot, t in self.ports for up in (0, 1)])

    def price(self, x):
        return combine((1, self.hop(x)), (2, self.a(self.neighbor(x))))

    def metric(self, x):
        return combine((1, x), (0.5, self.hop(x)), (0.5, self.a(self.hop(self.a(x)))))


def words(parity, cap, budget):
    """Interleave the two ladders in order of depth."""

    def visit(position, count, left, mask):
        if count % 2 == parity:
            yield mask
        if count == cap:
            return
        for i in range(position, 2*M):
            depth, side = divmod(i, 2)
            if depth > left:
                break
            slot = depth+(M+1)*side
            yield from visit(i+1, count+1, left-depth, mask | (1 << slot))

    return list(visit(0, 0, budget, 0))


def solve(op, support, source, keep):
    import numpy as np
    from scipy.sparse import coo_matrix
    from scipy.sparse.linalg import lsmr, spsolve

    rows = {k: n for n, k in enumerate(source)}
    values, ii, jj = [], [], []
    for j, mask in enumerate(support):
        for k, val in op.price({mask: 1}).items():
            i = rows.setdefault(k, len(rows))
            ii.append(i)
            jj.append(j)
            values.append(val)
    a = coo_matrix((values, (ii, jj)), shape=(len(rows), len(support))).tocsc()
    b = np.array([source.get(k, 0.) for k in rows])
    chosen = np.arange(len(support))
    sizes = [round(keep*1.26**i) for i in reversed(range(11))]
    for n in [len(support), *sizes]:
        if n < len(chosen):
            weight = abs(x)*np.sqrt(np.asarray(sub.power(2).sum(axis=0)).ravel())
            chosen = np.sort(chosen[np.argsort(-weight)[:n]])
        sub = a[:, chosen]
        if len(chosen) > 2400:
            x = lsmr(sub, b, atol=1e-11, btol=1e-11)[0]
        else:
            x = spsolve((sub.T @ sub).tocsc(), sub.T @ b)
    return {support[i]: val for i, val in zip(chosen, x) if abs(val) > 1e-10}


def propose():
    op = Search()
    e = {0: 1.0}
    odd, even = words(1, 5, 18), words(0, 6, 18)
    w = solve(op, odd, combine((0.5, op.a(e)), (0.5, op.neighbor(e))), 2650)
    z = solve(op, even, combine((1, e), (4, op.a(w))), 1650)
    j = solve(op, even, combine((2, op.metric(op.rotated(z))), (-1, e)), 1700)
    k = solve(op, odd, combine((4, op.a(j))), 1250)
    for name, vector in zip(("primaryW", "primaryZ", "adjointZ", "adjointW"), (w, z, j, k)):
        data = {}
        for mask, val in vector.items():
            factor = 2**((mask >> (M+1)).bit_count()) if name == "primaryZ" else 1
            number = factor*round(float(val)*SCALE/factor)
            if number:
                data[mask] = number
        print("def " + name + " : Col :=\n  " + render(data) + "\n")


if __name__ == "__main__":
    if sys.argv[1:] != ["--emit"]:
        raise SystemExit("use --emit")
    propose()
