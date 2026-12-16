"""Exact products, algebraic solution and indicial roots at k=0."""
from pathlib import Path
from math import comb
import sympy as sp
from sympy.functions.combinatorial.numbers import stirling
k,s,th_s,rho_sym=sp.symbols('k s th_s rho')
raw=Path('data/operator_L_s.txt').read_text(encoding='utf8')
L_S_CANON=[sp.sympify(x.split(' = ')[1]) for x in raw.splitlines()]
def compose_theta(A, B, var):
    degA, degB = len(A) - 1, len(B) - 1
    res = [sp.Integer(0)] * (degA + degB + 1)
    for j, bj in enumerate(B):
        if bj == 0:
            continue
        cur = [bj]
        for i in range(degA + 1):
            if A[i] != 0:
                for m, cm in enumerate(cur):
                    res[m + j] += A[i] * cm
            if i < degA:
                nxt = [sp.Integer(0)] * (len(cur) + 1)
                for m, cm in enumerate(cur):
                    nxt[m + 1] += cm
                    nxt[m] += var * sp.diff(cm, var)
                cur = [sp.cancel(x) for x in nxt]
    return [sp.cancel(x) for x in res]
# 7.3 L^(s)(0) = Qtilde_1 o (s M_3 s^{-1}) o theta_s^2, M_3(y_alg)=0, and E6 R_2 exponents
L0_s = [sp.expand(L_S_CANON[i].subs(k, 0)) for i in range(7)]
assert L0_s[0] == 0 and L0_s[1] == 0
M4_s = L0_s[2:]
M3_ps = [
    -3 * s**2 * (6912 * s**7 + 24282 * s**6 + 18810 * s**5 + 759 * s**4 + 1085 * s**3 + 436 * s**2 + 151 * s - 19),
    (s - 1) * (12636 * s**9 + 43200 * s**8 + 116568 * s**7 + 59526 * s**6 + 16500 * s**5 - 1558 * s**4 + 388 * s**3 - 165 * s**2 + 10 * s - 1),
    -(s - 1) ** 2 * (25272 * s**8 + 35073 * s**7 + 69111 * s**6 - 6633 * s**5 - 13383 * s**4 + 3085 * s**3 - 192 * s**2 - 15 * s + 2),
    (s - 1) ** 3 * (3 * s - 1) * (4 * s - 1) * (9 * s - 1) * (117 * s**4 + 198 * s**3 + 3 * s**2 - 7 * s + 1),
]
M3_conj = [sp.Poly(sp.expand(sum(M3_ps[i] * (th_s - 1) ** i for i in range(4))), th_s).coeff_monomial((j,)) for j in range(4)]
Q1_tilde = [
    -(29952 * s**5 + 24381 * s**4 + 2538 * s**3 - 550 * s**2 - 212 * s + 3) / (117 * s**4 + 198 * s**3 + 3 * s**2 - 7 * s + 1),
    (3744 * s**5 + 3483 * s**4 + 423 * s**3 - 110 * s**2 - 53 * s + 1) / (117 * s**4 + 198 * s**3 + 3 * s**2 - 7 * s + 1),
]
prod_M4 = compose_theta(Q1_tilde, M3_conj, s)
assert all(sp.cancel(prod_M4[i] - M4_s[i]) == 0 for i in range(5))

P7_alg = 448 * s**7 + 320 * s**6 - 1428 * s**5 + 1324 * s**4 - 606 * s**3 + 153 * s**2 - 20 * s + 1
# Fast purely polynomial verification of M_3(y_alg) == 0 and R_2 exponents (cleared by D_b^2):
D_b = sp.expand(2 * (1 - s) * (1 - 3 * s) * (4 * s - 1) * P7_alg)
N_b = sp.expand(
    (1 - 3 * s) * (4 * s - 1) * P7_alg
    - 9 * (1 - s) * (4 * s - 1) * P7_alg
    + 40 * (1 - s) * (1 - 3 * s) * P7_alg
    - 2 * (1 - s) * (1 - 3 * s) * (4 * s - 1) * sp.diff(P7_alg, s)
)
D3 = [sp.expand(sum(M3_ps[i] * stirling(i, m, kind=2) * s**m for i in range(m, 4))) for m in range(4)]
b_p_num = sp.expand(sp.diff(N_b, s) * D_b - N_b * sp.diff(D_b, s))
r2p = sp.expand(D3[3] * D_b**2)
r1p = sp.expand(D3[2] * D_b**2 - D3[3] * N_b * D_b)
r0p = sp.expand(D3[1] * D_b**2 - 2 * D3[3] * b_p_num - (D3[2] * D_b - D3[3] * N_b) * N_b)
assert sp.expand(
    D3[0] * D_b**3
    - (
        D3[3] * (sp.diff(b_p_num, s) * D_b - 2 * b_p_num * sp.diff(D_b, s))
        + (D3[2] * D_b - D3[3] * N_b) * b_p_num
        + r0p * N_b
    )
) == 0
def check_ord2_D_ind(op_D, pts_exps):
    op_p = [sp.Poly(c_r, s) for c_r in op_D]
    op_d = [{d: co for (d,), co in p.terms()} for p in op_p]
    for s0, exp_expected in pts_exps:
        s0_r = sp.Rational(s0)
        ords, leads = [], []
        for i in range(3):
            dnz = list(op_d[i].items())
            if s0_r == 0:
                om, lm = min(dnz) if dnz else (999, sp.Integer(0))
            else:
                maxd = max(d for d, _ in dnz) if dnz else -1
                om, lm = 999, sp.Integer(0)
                for jt in range(maxd + 1):
                    val_jt = sum(co * comb(d, jt) * (s0_r ** (d - jt)) for d, co in dnz if d >= jt)
                    if val_jt != 0:
                        om, lm = jt, val_jt
                        break
            ords.append(om); leads.append(lm)
        m2 = ords[2]
        ind = sum(leads[i] * sp.prod(rho_sym - j for j in range(i)) for i in range(3) if ords[i] == m2 - (2 - i))
        assert sp.roots(ind, rho_sym) == exp_expected
R2 = [r0p, r1p, r2p]
check_ord2_D_ind(R2, [(0, {0: 2}), (sp.Rational(1, 9), {0: 2}), (sp.Rational(1, 4), {-1: 1, 0: 1}), (sp.Rational(1, 3), {-1: 1, 0: 1}), (1, {2: 1, 6: 1})])
# Hardening 6 (S7.2): check R_2 at s=oo {0,1} and R_2_tilde = R_2 o y_alg across all 6 points
R2_th_p = [sp.Poly(x, s) for x in (sp.expand(r0p * s**2), sp.expand(r1p * s - r2p), sp.expand(r2p))]
max_dr2 = max(p.degree() for p in R2_th_p)
ind_r2_inf = sum(R2_th_p[i].coeff_monomial((max_dr2,)) * (-rho_sym) ** i for i in range(3))
assert sp.roots(ind_r2_inf, rho_sym) == {0: 1, 1: 1}
R2t_D = [
    sp.expand(r2p * (-b_p_num + N_b**2) - r1p * N_b * D_b + r0p * D_b**2),
    sp.expand(-2 * r2p * N_b * D_b + r1p * D_b**2),
    sp.expand(r2p * D_b**2),
]
check_ord2_D_ind(R2t_D, [(0, {0: 2}), (sp.Rational(1, 9), {0: 2}), (sp.Rational(1, 4), {4: 1, 5: 1}), (sp.Rational(1, 3), {sp.Rational(1, 2): 1, sp.Rational(3, 2): 1}), (1, {sp.Rational(3, 2): 1, sp.Rational(11, 2): 1})])
R2t_th_p = [sp.Poly(x, s) for x in (sp.expand(R2t_D[0] * s**2), sp.expand(R2t_D[1] * s - R2t_D[2]), sp.expand(R2t_D[2]))]
max_dr2t = max(p.degree() for p in R2t_th_p)
ind_r2t_inf = sum(R2t_th_p[i].coeff_monomial((max_dr2t,)) * (-rho_sym) ** i for i in range(3))
assert sp.roots(ind_r2t_inf, rho_sym) == {1: 1, 2: 1}
print("L^(s)(0) = Qtilde_1 o (s M_3 s^-1) o theta_s^2, M_3(y_alg)=0, & R_2, R_2_tilde exponents exact")
