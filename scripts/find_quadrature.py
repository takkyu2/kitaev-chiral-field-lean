"""Find a 14-node rational witness. Lean proves its validity from scratch.

All coefficients are stored in increasing degree.  There is no claim that
the search is optimal or that this program needs to be trusted.
"""
from fractions import Fraction
from math import comb, lcm

N = 14
D = 10**5


def moment(k):
    return sum(comb(k, j)**2 * comb(2*j, j) for j in range(k+1))


def orthogonal():
    # Q(-t) orthogonal to 1,...,t^(N-1) for t dnu(t).
    mat = [[Fraction((-1)**j*moment(i+j+1)) for j in range(N+1)]
           for i in range(N)]
    for i in range(N):
        mat[i] = [a/mat[i][i] for a in mat[i]]
        for j in range(N):
            if j != i:
                mat[j] = [a-mat[j][i]*b for a, b in zip(mat[j], mat[i])]
    lead = lcm(*(row[-1].denominator for row in mat))
    return [int(-row[-1]*lead) for row in mat]+[lead]


def series(p):
    return [sum((-1)**j*c*moment(j+1) for j, c in enumerate(p[k:]))
            for k in range(1, len(p))]


def square(p):
    out = [0]*(2*len(p)-1)
    for i, u in enumerate(p):
        for j, v in enumerate(p):
            out[i+j] += u*v
    return out


def nodes(p):
    # Independent bracketing proposals only. Coefficients checked by Lean.
    def pos(k):
        v = 0
        for x in p[::-1]:
            v = v*(-k*k)+x
        return v > 0
    p = [a*D**(2*(len(p)-1-i)) for i, a in enumerate(p)]
    a = 0
    roots = []
    for b in range(100, 4*D+100, 100):
        if pos(a) != pos(b):
            lo, hi = a, b
            while hi-lo > 1:
                mid = (lo+hi)//2
                if pos(lo) == pos(mid):
                    lo = mid
                else:
                    hi = mid
            roots.append(lo)
        a = b
    assert len(roots)+1 == len(p)
    return roots


def main():
    q = orthogonal()
    u = [a-b for a, b in zip(q, series(q)+[0])]
    num = [a+36*b for a, b in zip([0]+square([x+2*y for x, y in zip(q, u)]),
                                   square(u)+[0])]
    den_nodes = nodes(q)
    num_nodes = [k+1 for k in nodes(num)]
    for name, witness in [('Q', q), ('U', u), ('lower', den_nodes), ('upper', num_nodes)]:
        print(f'def {name} : Vector := {witness}')
    print('def lead : ℤ :=', q[-1])
    print('def scaleD : ℤ :=', D)
    print('-- certified target numerator', 2*sum(den_nodes)-sum(num_nodes))


if __name__ == "__main__":
    main()
