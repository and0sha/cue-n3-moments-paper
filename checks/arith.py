"""Finite checks of the arithmetic comparisons of Section 5 (NumPy only).

Run python checks/arith.py without -O.  Field tables and the Heilbronn--Merel
enumeration are adapted from verify_all_results.py (commit 7e6b5cf).
Work on the dual of the full plus space of Manin symbols of weight 4 mod ell.
This does not require a projection to the new part.  The candidate T_7
eigenvalues (and T_5 at level 72) are inputs.  Form labels and a characteristic-zero identification
of eigenlines are not certified by these finite tests.
"""
from functools import lru_cache
from math import gcd
import numpy as np

if not __debug__:
    raise RuntimeError("Run without -O or PYTHONOPTIMIZE")

ELL = 1_000_000_007
LEVELS = (15, 40, 72)
SPECIAL = (4, 9, 3)
A7 = (-24, 16, -12)


def rref_mod(A, mod=ELL):
    A = A.copy() % mod
    rk = 0
    pivs = []
    for col in range(A.shape[1]):
        nz = np.nonzero(A[rk:, col])[0]
        if len(nz) == 0:
            continue
        piv = rk + int(nz[0])
        if piv != rk:
            A[[rk, piv]] = A[[piv, rk]]
        iv = pow(int(A[rk, col]), mod - 2, mod)
        A[rk, col:] = (A[rk, col:] * iv) % mod
        re = np.nonzero(A[:, col])[0]
        re = re[re != rk]
        if len(re) > 0:
            A[re, col:] = (A[re, col:] - A[re, col][:, None] * A[rk, col:][None, :]) % mod
        pivs.append(col)
        rk += 1
    return A, rk, pivs

def _leg_sym(a, p):
    a %= p
    return 0 if a == 0 else (1 if pow(a, (p - 1) // 2, p) == 1 else -1)


@lru_cache(None)
def _build_fq_tables(p, r):
    """Polynomial-basis arithmetic using an irreducible quadratic or cubic."""
    if r == 2:
        d = next(a for a in range(2, p) if _leg_sym(a, p) == -1)
        coeffs_mod = [d % p, 0]
    elif r == 3:
        found = next(
            (c0, c1)
            for c0 in range(1, p)
            for c1 in range(p)
            if all((x**3 + c1 * x + c0) % p != 0 for x in range(p))
        )
        coeffs_mod = [-found[0] % p, -found[1] % p, 0]
    else:
        raise ValueError("Only r=2,3")
    q = p**r
    idx = np.arange(q, dtype=np.int32)
    digits = np.zeros((q, r), dtype=np.int32)
    tmp = idx.copy()
    for k_i in range(r):
        digits[:, k_i] = tmp % p
        tmp //= p
    pws = np.array([p**k_i for k_i in range(r)], dtype=np.int32)
    add = ((digits[:, None, :] + digits[None, :, :]) % p) @ pws
    sub = ((digits[:, None, :] - digits[None, :, :]) % p) @ pws
    pr = np.zeros((q, q, 2 * r - 1), dtype=np.int32)
    for a_i in range(r):
        for b_j in range(r):
            pr[:, :, a_i + b_j] = (pr[:, :, a_i + b_j] + digits[:, None, a_i] * digits[None, :, b_j]) % p
    for dg in range(2 * r - 2, r - 1, -1):
        c = pr[:, :, dg]
        if np.any(c):
            for k_i in range(r):
                if coeffs_mod[k_i]:
                    pr[:, :, dg - r + k_i] = (pr[:, :, dg - r + k_i] + c * coeffs_mod[k_i]) % p
    mul = (pr[:, :, :r] % p) @ pws
    leg = np.full(q, -1, dtype=np.int8); leg[0] = 0
    leg[np.unique(mul[np.arange(1, q), np.arange(1, q)])] = 1
    return q, add, sub, mul, leg

def _count_Yu_sum_fq_batch(p, r, u_list):
    """Compute S(u,p^r) on e0=1, e3 nonzero. Other summands vanish."""
    if r == 1:
        leg = np.array([0] + [1 if pow(x, (p - 1) // 2, p) == 1 else -1 for x in range(1, p)], dtype=np.int8)
        e2 = np.arange(p, dtype=np.int64)[:, None]
        e3 = np.arange(1, p, dtype=np.int64)[None, :]
        e2_3_4 = (4 * e2**3) % p; e3_2_27 = (27 * e3**2) % p
        tots = [0] * len(u_list)
        us = [(uv % p, (uv * uv) % p) for uv in u_list]
        for e1 in range(p):
            e1_2 = (e1 * e1) % p; e1_3_4 = (4 * e1_2 * e1) % p
            D = (e1_2 * e2 * e2 - e2_3_4 - e1_3_4 * e3 - e3_2_27 + 18 * e1 * e2 * e3) % p
            base_leg = leg[(D * e3 % p) * ((3 - 2 * e1 + e2) % p) % p]
            for idx_u, (u_p, u2_p) in enumerate(us):
                fB = (3 * e3 - 2 * u_p * e2 + u2_p * e1) % p
                tots[idx_u] += int(np.sum(base_leg * leg[fB]))
        return tots
    q, add, sub, mul, leg = _build_fq_tables(p, r)
    c2, c3, c4, c18, c27 = 2 % p, 3 % p, 4 % p, 18 % p, 27 % p
    e2 = np.arange(q, dtype=np.int32)[:, None]
    e3 = np.arange(1, q, dtype=np.int32)[None, :]
    e2_sq = mul[e2, e2]; e2_cb_4 = mul[c4, mul[e2_sq, e2]]; e3_sq_27 = mul[c27, mul[e3, e3]]
    three_e3 = mul[c3, e3]
    us = [(uv % p, int(mul[uv % p, uv % p]), int(mul[c2, uv % p])) for uv in u_list]
    two_u_e2s = [mul[two_u, e2] for _, _, two_u in us]
    tots = [0] * len(u_list)
    for e1 in range(q):
        e1_2 = int(mul[e1, e1]); e1_3_4 = int(mul[c4, int(mul[e1_2, e1])])
        t1 = mul[e1_2, e2_sq]; t3 = mul[e1_3_4, e3]; t5 = mul[int(mul[c18, e1]), mul[e2, e3]]
        D = sub[add[sub[sub[t1, e2_cb_4], t3], t5], e3_sq_27]
        fA = add[sub[c3, int(mul[c2, e1])], e2]
        base_leg = leg[mul[mul[D, e3], fA]]
        for idx_u, (_, u2_q, _) in enumerate(us):
            fB = add[sub[three_e3, two_u_e2s[idx_u]], int(mul[u2_q, e1])]
            tots[idx_u] += int(np.sum(base_leg * leg[fB]))
    return tots

def p1_list(N):
    pts = {}
    for c in range(N):
        for d in range(N):
            if gcd(gcd(c, d), N) != 1:
                continue
            pts[(c, d)] = min(((uv * c) % N, (uv * d) % N) for uv in range(1, max(2, N)) if gcd(uv, N) == 1)
    unique = sorted(set(pts.values()))
    return unique, pts, {pt: i for i, pt in enumerate(unique)}

def mat_poly(a, b, c, d):
    return np.array([[a * a, 2 * a * b, b * b], [a * c, a * d + b * c, b * d], [c * c, 2 * c * d, d * d]], dtype=np.int64)

@lru_cache(None)
def heilbronn_merel(p):
    mats = []
    for a in range(1, p + 1):
        if p % a == 0:
            for c in range(p // a):
                mats.append((a, 0, c, p // a))
        for b in range(1, a):
            if a == p:
                mats.append((p, b, 0, 1))
            for d in range((p + b + a - 1) // a, (p - 1) // (a - b) + 1):
                if (a * d - p) % b == 0:
                    c = (a * d - p) // b
                    if 0 <= c < d:
                        mats.append((a, b, c, d))
    return mats

def kernel(M):
    """Return a full column basis for ker M over F_ell."""
    R, rank, pivots = rref_mod(M)
    free = [i for i in range(M.shape[1]) if i not in pivots]
    K = np.zeros((M.shape[1], len(free)), dtype=np.int64)
    K[free, :] = np.eye(len(free), dtype=np.int64)
    K[pivots, :] = (-R[:rank, free]) % ELL
    return K


def indices(points, lookup, N, matrix):
    a, b, c, d = matrix
    x, y = points.T
    return lookup[(x*a + y*c) % N, (x*b + y*d) % N]


def symbols(N):
    """Dual Manin symbols in basis x^2, xy, y^2 with star eigenvalue +1."""
    pts, reps, idx = p1_list(N)
    points = np.array(pts, dtype=np.int64)
    # A nonprimitive pair is discarded (extra zero block for U_p).
    lookup = np.full((N, N), len(points), dtype=np.int64)
    for pair, rep in reps.items():
        lookup[pair] = idx[rep]

    def action(matrix):
        target = indices(points, lookup, N, matrix)
        assert np.max(target) < len(points)
        return np.kron(np.eye(len(points), dtype=np.int64)[target], mat_poly(*matrix))

    I = np.eye(3 * len(points), dtype=np.int64)
    S = action((0, -1, 1, 0))
    U = action((0, -1, 1, -1))
    U2 = action((-1, 1, -1, 0))
    star = action((1, 0, 0, -1))
    relations = np.vstack((I + S, I + U + U2, I - star))
    B = kernel(relations)
    assert not np.any((relations @ B) % ELL)
    return (points, lookup, N), B


def hecke(space, p, vectors):
    """Apply T_p (U_p if p | N) to one or more columns in ambient coordinates."""
    pts, lookup, N = space
    ncols = vectors.shape[1]
    assert 0 <= vectors.min() and vectors.max() < ELL
    V = np.vstack((vectors, np.zeros((3, ncols), dtype=np.int64)))
    V = V.reshape((-1, 3, ncols))
    total = np.zeros((len(pts), 3, ncols), dtype=np.int64)
    # Bound a full unreduced row sum to exclude signed-int64 overflow.
    matrices = heilbronn_merel(p)
    assert len(matrices) * 4 * p**2 * ELL < 2**63
    for h in matrices:
        a, b, c, d = h
        assert a*d-b*c == p and 0 <= b < a <= p and 0 <= c < d <= p
        j = indices(pts, lookup, N, h)
        total += mat_poly(*h) @ V[j]
    return total.reshape(vectors.shape) % ELL


def hecke_values(N, a7, primes):
    space, B = symbols(N)
    K = kernel(hecke(space, 7, B) - a7*B)
    print("  level", N, "plus dimension", B.shape[1], "T7 kernel", K.shape[1])
    assert (B.shape[1], K.shape[1]) == {15: (8, 1), 40: (22, 1), 72: (40, 2)}[N]
    if N == 72:
        K = kernel(np.vstack((hecke(space, 7, B) - a7*B,
                              hecke(space, 5, B) - 16*B)))
        print("  simultaneous T7=-12, T5=16 kernel", K.shape[1])
    assert K.shape[1] == 1
    # Object products keep arbitrary precision at this one dense multiplication.
    v = np.asarray((B.astype(object) @ K.astype(object)) % ELL, dtype=np.int64)
    i = int(np.flatnonzero(v)[0])
    inv = pow(int(v[i, 0]), -1, ELL)
    for p in primes:
        image = hecke(space, p, v)
        ap = int(image[i, 0]) * inv % ELL
        assert np.array_equal(image, ap*v % ELL), (N, p)
        yield ap if ap <= ELL//2 else ap - ELL


# p, eps, eta, S(4), a(15), S(9), a(40), S(3), a(72)
TABLE = [
    (5, -1, 1, 10, 5, 10, 5, -16, 16),
    (7, 1, -1, -11, -24, -37, 16, 26, -12),
    (11, -1, -1, -19, 52, 19, 36, -130, 64),
    (13, 1, 1, -87, 22, -23, -42, 46, 58),
    (17, -1, 1, 65, -14, 161, -110, -236, 32),
    (19, 1, -1, -75, -20, 59, -116, 402, -136),
    (23, -1, -1, 237, -168, 99, 16, -286, -128),
    (29, -1, 1, -143, 230, -111, 198, -552, -144),
    (31, 1, -1, 133, -288, -333, 240, 786, 20),
    (37, 1, 1, -151, -34, 73, -258, 1202, -18),
    (41, -1, 1, 1, 122, -319, 442, -1188, -288),
    (43, 1, -1, -27, -188, 163, -292, 1834, -200),
    (47, -1, -1, -115, 256, -157, 392, -2358, 384),
    (53, -1, 1, 497, -338, 17, 142, -3040, 496),
    (59, -1, -1, 77, 100, 643, -348, -3058, -128),
    (61, 1, 1, -1047, 742, 265, -570, 3874, -458),
    (67, 1, -1, -251, -84, -893, 692, 4650, -496),
    (71, -1, -1, 541, -328, 187, 168, -5198, 512),
    (73, 1, 1, -327, -38, -231, -134, 5566, -602),
    (79, 1, -1, -155, -240, -1021, 784, 4738, 1108),
]


def corrected(u, p, r, S):
    """Proposed power sum in the three special fibers."""
    q = p**r
    eps = _leg_sym(-3, p)**r
    eta = _leg_sym(-1, p)**r
    if u == 4:
        return -S - (4*eps + 1)*q
    if u == 9:
        return -S - (4*eps + eta)*q
    assert u == 3
    return -S - 5*eps*q + eps*q*q


def check_special():
    primes = [p for p in range(5, 80) if all(p % d for d in range(2, p))]
    assert primes == [row[0] for row in TABLE]
    eigenvalues = [list(hecke_values(N, a7, primes)) for N, a7 in zip(LEVELS, A7)]
    print("p eps eta S(4) a(15) S(9) a(40) S(3) a(72)")
    for i, p in enumerate(primes):
        row = [p, _leg_sym(-3, p), _leg_sym(-1, p)]
        sums = _count_Yu_sum_fq_batch(p, 1, SPECIAL)
        for j, (u, S) in enumerate(zip(SPECIAL, sums)):
            ap = eigenvalues[j][i]
            assert corrected(u, p, 1, S) == ap
            row.extend((S, ap))
        print(*row)
        assert tuple(row) == TABLE[i]
    print("p  S(4,p^2) tau(15)  S(9,p^2) tau(40)  S(3,p^2) tau(72)")
    for i, p in enumerate(primes[:5]):
        row = [p]
        sums = _count_Yu_sum_fq_batch(p, 2, SPECIAL)
        for j, (u, S) in enumerate(zip(SPECIAL, sums)):
            ap = eigenvalues[j][i]
            tau = ap**2 - (2*p**3 if LEVELS[j] % p else 0)
            assert corrected(u, p, 2, S) == tau
            row.extend((S, tau))
        print(*row)


def check_generic():
    """Check only r=1,2,3 and the displayed degree-four Newton identity."""
    expected = {(2, 5): (14, -144, 854, 34),
                (5, 7): (-2, -584, -302, 42),
                (6, 7): (-62, 568, 2542, 234)}
    print("u p T1 T2 T3 b")
    for p, fibers in [(5, [2]), (7, [5, 6])]:
        sums = [_count_Yu_sum_fq_batch(p, r, fibers) for r in (1, 2, 3)]
        eps = _leg_sym(-3, p)
        for u, values in zip(fibers, zip(*sums)):
            T1, T2, T3 = [-S - 4*(eps*p)**r for r, S in enumerate(values, 1)]
            b, rem = divmod(T1**2 - T2, 2*p)
            assert rem == 0
            assert T3 == T1*T2 - b*p*T1 + 3*p**3*T1
            print(u, p, T1, T2, T3, b)
            assert (T1, T2, T3, b) == expected[u, p]


if __name__ == "__main__":
    check_special()
    check_generic()
    print("All finite comparisons passed.")
