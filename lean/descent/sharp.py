"""Reconstruct the order-seven lowering identity in Cue.SharpData.

The default action checks sharp.json and the scale in the Lean source
without changing either file. Use --output FILE to write a new copy of
the JSON witness. The Lean proof does not call this script.
"""
import argparse
import json
import math
import re
from pathlib import Path

from sympy.polys.domains import ZZ
from sympy.polys.rings import ring

HERE = Path(__file__).resolve().parent
DATA = HERE.parent.parent / "data"
R, k, u = ring("k,u", ZZ)


def decode(rows):
    """The coefficient of k^i u^j is stored in rows[j][i]."""
    return R.from_dict({(i, j): ZZ(c)
                        for j, row in enumerate(rows)
                        for i, c in enumerate(row) if c})


def encode(f):
    return [[int(f.get((i, j), 0)) for i in range(f.degree(k) + 1)]
            for j in range(f.degree(u) + 1)]


def theta(f):
    """Euler derivative u d/du of a coefficient."""
    return R.from_dict({(i, j): j * c for (i, j), c in f.items() if j})


def combine(left, right, a, b):
    """Compute a * left - b * right for sparse integer vectors."""
    result = {m: a * c for m, c in left.items()}
    for m, c in right.items():
        value = result.get(m, 0) - b * c
        if value:
            result[m] = value
        else:
            result.pop(m, None)
    return result


def eliminate(columns, target):
    """Return integers x_i and den with sum(x_i * column_i) = den * target.

    Each pivot stores a polynomial together with its expansion in the
    original columns. Clear the largest monomial in lexicographic (k,u)
    order and divide both vectors by their common content at each step.
    The choice of pivot and input order fixes the particular witness.
    """
    pivots = {}
    for index, f in enumerate([*columns, target]):
        poly = {m: int(c) for m, c in f.items()}
        coeff = {index: 1}
        while poly:
            m = max(poly)
            if m not in pivots:
                pivots[m] = poly, coeff
                break
            pivot, expansion = pivots[m]
            divisor = math.gcd(pivot[m], poly[m])
            a, b = pivot[m] // divisor, poly[m] // divisor
            poly = combine(poly, pivot, a, b)
            coeff = combine(coeff, expansion, a, b)
            content = math.gcd(*poly.values(), *coeff.values())
            poly = {m: c // content for m, c in poly.items()}
            coeff = {i: c // content for i, c in coeff.items()}
    if poly:
        raise ValueError("The target is outside the span of the search columns")
    den = -coeff.pop(len(columns))
    return coeff, den


def solve(A, P0, T0, target):
    """Express den * target as A * Z + P0 * X + T0 * Y."""
    n = 14
    columns = []
    labels = []
    for index, (f, bound) in enumerate(((A, n - 3), (P0, n - 9), (T0, n - 9))):
        for i in range(bound + 1):
            for j in range(bound + 1):
                monomial = k**i * u**j
                columns.append(f * monomial)
                labels.append((index, monomial))
    solution, den = eliminate(columns, target)
    parts = [R.zero, R.zero, R.zero]
    for col, value in solution.items():
        index, monomial = labels[col]
        parts[index] += value * monomial
    Z, X, Y = parts
    if den * target != A * Z + P0 * X + T0 * Y:
        raise ValueError("Incorrect elimination result")
    return den, X, Y


def build():
    lines = (DATA / "operator_L_u.txt").read_text(encoding="utf-8").splitlines()
    P = [R.from_expr(line) for line in lines[1::2]]
    D, *B = (decode(rows) for rows in json.loads((DATA / "shift_down.json").read_bytes()))
    if len(P) != 7 or len(B) != 6:
        raise ValueError("Expected an order-six operator and an order-five shift")
    d = D.exquo(-4 * k**2 * (2 * k + 7) * u**2)
    A = d.exquo(u - 1)

    # T is the coefficient list of theta composed with L. Pad both
    # operators on the right with zeros through order seven.
    P.append(R.zero)
    B.extend([R.zero, R.zero])
    T = [theta(p) + (P[i - 1] if i else 0) for i, p in enumerate(P)]

    # At u = 1, F = k + 1 and G = 0 work for the trial factor b.
    # Solve for corrections divisible by u - 1 using the zeroth column.
    factors = (k + 1) * (k + 2) * (2 * k + 3) * (4 * k + 13)
    b = 24 * factors
    target = (b * B[0] - (k + 1) * P[0]).exquo(u - 1)
    den, X, Y = solve(A, P[0], T[0], target)
    F = (u - 1) * X + den * (k + 1)
    G = (u - 1) * Y
    beta = den * b

    # The other seven columns must also be divisible by d. Exact
    # polynomial division checks this before removing common content.
    H = [(beta * B[i] - F * P[i] - G * T[i]).exquo(d) for i in range(8)]
    witness = [beta, F, G, *H]
    content = math.gcd(*(int(c) for f in witness for c in f.values()))
    beta, *blocks = [f.exquo(R(content)) for f in witness]

    # SharpData defines beta and the constant term in u of d directly.
    source = (HERE.parent / "Cue" / "SharpData.lean").read_text(encoding="utf-8")
    match = re.search(r"^def scale\s*:\s*ℕ\s*:=\s*(\d+)\s*$", source, re.MULTILINE)
    if not match or beta != -int(match[1]) * factors:
        raise ValueError("Computed factor differs from scale in Cue.SharpData")
    if d.compose(u, R.zero) != 144 * (k + 2) * (8 * k + 13):
        raise ValueError("Unexpected constant term of d")
    return [encode(f) for f in blocks] + [encode(d)[1:]]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, help="write a new file instead of comparing")
    args = parser.parse_args()
    result = build()
    if args.output:
        with args.output.open("xb") as out:
            out.write((json.dumps(result, separators=(",", ":")) + "\n").encode("ascii"))
    elif result != json.loads((HERE / "sharp.json").read_bytes()):
        raise SystemExit("Generated witness differs from sharp.json")
    else:
        print("All 11 blocks match sharp.json and the factor matches Cue.SharpData.")
