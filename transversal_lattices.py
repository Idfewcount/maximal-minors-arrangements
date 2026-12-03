"""Independent exact checks of transversal characteristic polynomials.

Uses only Python's standard library. The point configurations are newly chosen
reproducible integral examples, not the original configurations of the paper.
A sample check is not, on its own, a proof of a generic statement.
"""
from fractions import Fraction
from itertools import combinations
from random import Random
from math import comb


def det(rows):
    if not rows:
        return 1
    return sum((-1)**j * rows[0][j] * det([r[:j] + r[j+1:] for r in rows[1:]])
               for j in range(len(rows)))


def normal(points):
    d = len(points[0])
    return tuple((-1)**j * det([p[:j] + p[j+1:] for p in points]) for j in range(d))


def add_vector(basis, vec):
    v = list(map(Fraction, vec))
    pivots = [next(j for j, a in enumerate(row) if a) for row in basis]
    for p, row in zip(pivots, basis):
        if v[p]:
            c = v[p]
            v = [a-c*b for a,b in zip(v,row)]
    if not any(v):
        return basis
    p = next(j for j, a in enumerate(v) if a)
    v = tuple(a/v[p] for a in v)
    rows = [tuple(a-row[p]*b for a,b in zip(row,v)) if row[p] else row for row in basis]
    rows.append(v)
    return tuple(sorted(rows, key=lambda row: next(j for j,a in enumerate(row) if a)))


def characteristic(normals):
    d = len(normals[0])
    levels = [{()}]
    for r in range(d):
        levels.append({new for basis in levels[r] for v in normals
                       if len(new := add_vector(basis, v)) == r+1})
    # Identify flats by the subset of normals contained in their span.
    mobius = {0: 1}
    coeff = [1]
    for level in levels[1:]:
        total = 0
        for basis in level:
            mask = sum(1 << i for i,v in enumerate(normals) if add_vector(basis,v) == basis)
            mu = -sum(value for sub,value in mobius.items() if sub != mask and sub & mask == sub)
            mobius[mask] = mu
            total += mu
        coeff.append(total)
    return coeff


def configuration(n,d,seed):
    rng = Random(seed)
    while True:
        pts = [tuple(rng.randint(-1000,1000) for _ in range(d)) for _ in range(n)]
        if all(det(list(P)) != 0 for P in combinations(pts,d)):
            return pts


def main():
    for n in range(5,9):
        P = configuration(n,3,2026+n)
        N = comb(n,2)
        b = n*(n-2) + 3*comb(n,4) - N + 1
        expected = [1,-N,b+N-1,-b]
        got = characteristic([normal(list(S)) for S in combinations(P,2)])
        print(f"C^3, n={n}: points={P}; coefficients={got}")
        assert got == expected, (got,expected)
    P = configuration(6,4,2036)
    got = characteristic([normal(list(S)) for S in combinations(P,3)])
    print(f"C^4, n=6: points={P}; coefficients={got}")
    assert got == [1,-20,145,-426,300]
    print("All independent sample lattice checks passed.")


if __name__ == '__main__':
    main()
