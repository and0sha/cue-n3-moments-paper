"""Rebuild the optional integer witness for Cue.DescentData with SymPy.

The default action is read-only. Use --output FILE to create a new copy.
Lake and the proof do not call this program.
"""
import argparse
import json
import math
from pathlib import Path

from sympy.polys.domains import ZZ
from sympy.polys.matrices import DomainMatrix
from sympy.polys.rings import ring

HERE = Path(__file__).resolve().parent
DATA = HERE.parent.parent / "data"
R, k, u = ring("k,u", ZZ)
S = ZZ.poly_ring("k")


def matrix(f):
    return [[int(f.get((i, j), 0)) for i in range(f.degree(k) + 1)]
            for j in range(f.degree(u) + 1)]


def decode(rows):
    return R.from_dict({(i, j): ZZ(c)
                        for j, row in enumerate(rows)
                        for i, c in enumerate(row) if c})


def theta(f, n):
    return R.from_dict({(i, j): c * j**n for (i, j), c in f.items() if j or not n})


def coefficients(f):
    """Ascending u coefficients in S = ZZ[k]."""
    rows = [{} for _ in range(f.degree(u) + 1)]
    for (i, j), c in f.items():
        rows[j][i,] = c
    return [S.ring.from_dict(row) for row in rows]


def lift(p):
    return R.from_dict({(i, 0): c for (i,), c in p.items()})


def remainder(f, g):
    """Return a numerator vector and scalar denominator for f mod g."""
    v, w = coefficients(f), coefficients(g)
    den = S.one
    while len(v) >= len(w):
        lead = v[-1]
        offset = len(v) - len(w)
        v = [c * w[-1] for c in v]
        den *= w[-1]
        for j, c in enumerate(w):
            v[offset + j] -= lead * c
        assert v[-1] == 0
        v.pop()
    return v, den


def bezout(C, d, A):
    # C * Y = b mod d, with deg_u Y < 6. The columns represent
    # multiplication by C, scaled to have a common denominator.
    assert d.degree(u) == 6
    columns = [remainder(C * u**i, d) for i in range(6)]
    common = columns[-1][1]
    rows = [[t * (common // den) for t in col] for col, den in columns]
    M = DomainMatrix(rows, (6, 6), S).transpose()
    rhs = DomainMatrix([[S.one]] + [[S.zero]] * 5, (6, 1), S)
    # Cayley-Hamilton applied to the first coordinate vector.
    char = M.charpoly()
    v = rhs
    for c in char[1:-1]:
        v = M.matmul(v) + rhs.scalarmul(c)
    den = -char[-1]
    assert den
    num = [x[0] * common for x in v.to_list()]

    # Removing obvious common factors first makes the final gcd faster.
    for p in [lift(coefficients(d)[-1]), A.compose(u, R.one), A.compose(u, R.zero)]:
        if not p:
            continue
        for factor, _ in p.factor_list()[1]:
            f = coefficients(factor)[0]
            while den % f == 0 and all(t % f == 0 for t in num):
                den = den // f
                num = [t // f for t in num]
    gcd = den
    for t in num:
        gcd = gcd.gcd(t)
    b = lift(den // gcd)
    Y = sum(lift(t // gcd) * u**j for j, t in enumerate(num))
    Z = (b - C * Y).exquo(d)
    return b, Y, Z


def build():
    lines = (DATA / "operator_L_u.txt").read_text(encoding="utf-8").splitlines()
    P = [R.from_expr(x).compose(k, k - 1) for x in lines[1::2]]
    assert len(P) == 7
    D = decode(json.loads((DATA / "shift_down.json").read_bytes())[0])
    A = D.exquo(-4 * k**2 * (2*k + 7) * (u - 1) * u**2)
    d = (u - 1) * A
    r = (u - 1)**3 * A**6
    cols = [sum((-1)**i * math.comb(i, j) * theta(P[i] * r, i - j)
                for i in range(j, 7)) for j in range(7)]
    Q = [col.exquo(d) for col in cols[1:]]
    b, Y, Z = bezout(cols[0], d, A)
    assert b.compose(k, R(5))
    return [matrix(f) for f in [d, r, b, Y, Z, *Q]]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, help="write a new file instead of comparing")
    args = parser.parse_args()
    result = build()
    if args.output:
        with args.output.open("xb") as out:
            out.write((json.dumps(result, separators=(",", ":")) + "\n").encode("ascii"))
    elif result != json.loads((HERE / "certificate.json").read_bytes()):
        raise SystemExit("Generated witness differs from certificate.json")
    else:
        print("All 11 integer polynomial blocks match certificate.json.")
