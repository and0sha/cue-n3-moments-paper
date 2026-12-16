"""Numerical matching at s=1 for Proposition 4.4.

Run from the folder containing data/ with Python, mpmath and SymPy:
    python checks/connections.py
    python checks/connections.py --degree 150 --precision 145 --quadrature 62
Neither the Mellin ratios nor any of the unit-circle amplitude formulas
are used in the continuation. The two physical germs are constructed
separately. This is a numerical test using (3.2) and the sign rule at
1/9. Reported differences are not rigorous error bounds.
"""
import argparse
from math import comb
from pathlib import Path
import sympy as sp
from sympy.functions.combinatorial.numbers import stirling
from mpmath import mp


def read_operator(name):
    v, k = sp.symbols(name + " k")
    lines = Path("data/operator_L_" + name + ".txt").read_text(encoding="utf8").splitlines()
    raw = lines[1::2] if name == "u" else [l.split(" = ")[1] for l in lines]
    return [[(a, b, int(c)) for (a, b), c in sp.Poly(l, v, k).terms()] for l in raw]


def ordinary_polys(op, k):
    # Euler jets -> ordinary derivatives in the global variable.
    P = [[0]*12 for _ in range(7)]
    kp = [k**i for i in range(11)]
    for j, row in enumerate(op):
        for a,b,c in row:
            P[j][a] += c*kp[b]
    return [[0]*i + [sum(int(stirling(j,i,kind=2))*P[j][a]
             for j in range(i,7)) for a in range(12)] for i in range(7)]


def series(D, center, m, alpha, starts, N):
    # L sum c_n (x-center)^(alpha+n): take coefficient alpha+n-m.
    # Ignore only the known structural zeros of order i-m in D_i.
    powers = [center**i for i in range(18)]
    rows = [[0]*7 for _ in range(m+12)]
    for i,poly in enumerate(D):
        for j in range(max(0,i-m),len(poly)):
            rows[m-i+j][i] = sum(poly[h]*comb(h,j)*powers[h-j]
                                 for h in range(j,len(poly)))
    # For fixed d evaluate sum_i rows[d][i] (alpha+n-d) falling i
    # by its forward differences. This also handles noninteger alpha.
    n0 = len(starts[0])
    diff = []
    for d, row in enumerate(rows):
        x = alpha+n0-d
        diff.append([sum(row[j]*comb(j,i)*mp.factorial(i)*mp.ff(x,j-i)
                         for j in range(i,7)) for i in range(7)])
    for n in range(n0,N+1):
        for f in starts:
            f.append(-sum(diff[d][0]*f[n-d] for d in range(1,min(n+1,len(rows))))/diff[0][0])
        for r in diff:
            for i in range(6):
                r[i] += r[i+1]
    return [(alpha,f) for f in starts]


def basis(D,center,m,exponents,N):
    unit = [[int(i==j) for i in range(m)] for j in range(m)]
    result = series(D,center,m,0,unit,N)
    for a in exponents:
        result += series(D,center,m,a,[[1]],N)
    return result


def jet(f,z):
    # For real z the nonintegral factor is |z|^alpha on either side.
    a,c = f
    q = abs(z)**a
    vals = []
    for p in c:
        vals.append(p*q)
        q *= z
    ans = []
    for i in range(6):
        ans.append(mp.fsum(vals)/z**i)
        vals = [value*(a+n-i) for n,value in enumerate(vals)]
    return mp.matrix(ans)


def fundamental(B,z):
    return mp.matrix([list(jet(f,z)) for f in B]).T


def transport(D,a,b,Y,N):
    init = [Y[i]/mp.factorial(i) for i in range(6)]
    return jet(series(D,a,6,0,[init],N)[0],b-a)


def trace_moment(k):
    # Law of |Tr(V)| in Section 2.3. Inner substitution R=t^5.
    def inner(t):
        R = t**5
        A = (1+R)*(3-R)**3
        m = 16*R**3/A
        if m>1:
            m = mp.one
        return 5*t**(10*k+9)*mp.sqrt(A)*mp.ellipe(m)
    def outer(R):
        m = (1+R)*(3-R)**3/(16*R**3)
        if m>=1:
            E = mp.one
        else:
            E = mp.ellipe(m)-(1-m)*mp.ellipk(m)
        return R**(2*k+1)*mp.sqrt(16*R**3)*E
    return 2*(mp.quad(inner,[0,mp.mpf(".75"),1])+mp.quad(outer,[1,2,3]))/mp.pi**2


def initial(k,qprec):
    with mp.workdps(qprec):
        a = trace_moment(k)
        c = trace_moment(k+1)
    # Shift (2.8) to avoid integrating potentially divergent a0(k-1).
    b = ((10*k*k+22*k+9)*a-(k+3)**2*c)/(9*k*k)
    return [a,4*k*k*a,
            2*k*k*(2*k*k-k+8)*a-9*k*k*(2*k-1)*b,
            8*k*k*(k-1)*(k-2)*(2*k*k+3*k+22)*a/9-12*k*k*(k-1)*(k-3)*(2*k-1)*b]


def interior(D,k,exponents,N,qprec):
    a = mp.one/9
    delta = a/2
    origin = series(D,mp.zero,0,0,[initial(k,qprec)],N)[0]
    wall = basis(D,a,5,[2*k+3],N)
    C = mp.lu_solve(fundamental(wall,-delta),jet(origin,a-delta))
    predicted_wall = 5832*144**k*mp.gamma(k+1)**2/(mp.pi**2*mp.gamma(2*k+4))
    print("  left coefficient at 1/9, relative difference",mp.nstr(abs(C[5]/(-predicted_wall)-1),5),flush=True)
    C[5] *= -1
    Y = fundamental(wall,delta)*C
    # Bypass 1/4 and 1/3 in the upper half-plane. The physical
    # solution extends analytically through both points.
    x = a+delta
    path = [(167,24),(170,51),(180,84),(204,124),(246,171),
            (319,206),(408,231),(510,238),(611,206),
            (700,132),(747,52),(750,0)]
    for re,im in path:
        z = mp.mpc(re,im)/1000
        Y = transport(D,x,z,Y,N)
        x = z
    one = basis(D,mp.one,3,exponents,N)
    return list(mp.lu_solve(fundamental(one,x-1),Y))


def exterior(D,k,exponents,N):
    # u=1/s. The change to |s-1| preserves the leading power, and
    # the factor 9^k u^(-2k) rescales F_k back to the physical moment.
    c = [1,4*k*k/9,k*k*(8*k*k-4*k+5)/81]
    origin = series(D,mp.zero,0,0,[c],N)[0]
    one = basis(D,mp.one,3,exponents,N)
    m = mp.one/2
    C = mp.lu_solve(fundamental(one,-m),jet(origin,m))
    a,b,c = C[0],C[1],C[2]
    # u-1 = -t + t^2 + O(t^3) with t=s-1. The first three
    # coefficients describe the analytic germ only, in powers of t.
    analytic = [a,2*k*a-b,k*(2*k-1)*a+(1-2*k)*b+c]
    return [9**k*v for v in analytic+list(C)[3:]]


def run():
    parser = argparse.ArgumentParser()
    parser.add_argument("--degree",type=int,default=186)
    parser.add_argument("--precision",type=int,default=190)
    parser.add_argument("--quadrature",type=int,default=78)
    args = parser.parse_args()
    mp.dps = args.precision
    print("degree",args.degree,"dps",mp.dps,"quadrature dps",args.quadrature,flush=True)
    ops = read_operator("s"),read_operator("u")
    for k in (mp.mpf(".3"),mp.mpf("-.4"),mp.mpc(".12",".23"),mp.mpf("-.9")):
        print("k =",mp.nstr(k,8),flush=True)
        exponents = [2*k+mp.mpf("2.5"),3*k+5,4*k+9]
        L = interior(ordinary_polys(ops[0],k),k,exponents,args.degree,args.quadrature)
        R = exterior(ordinary_polys(ops[1],k),k,exponents,args.degree)
        # All the data entering the tests are computed above.
        # Below are only predictions / diagnostics.
        analytic_error = max(abs(y-x)/(1+abs(x)) for x,y in zip(R[:3],L[:3]))
        print("  regular germ (scaled max error):",mp.nstr(analytic_error,8))
        L, R = L[3:], R[3:]
        m = mp.mpf
        G = mp.gamma
        p = mp.pi
        a2=(m(2)/3)**m("1.5")*2**(2*k+5)/(4*p**3)*mp.beta(k+m("2.5"),m(".5"))*mp.beta(m(".5"),-k-m(".5"))*mp.beta(m("1.5"),-2*k-m("2.5"))
        a3=-27*mp.sqrt(3)*18**k/(4*p**m("2.5"))*mp.sin(p*k)**3/(mp.cos(p*k)*mp.sin(3*p*k))*G(k+1)**2*G(k+2)*G(k+4)/(G(k+m("3.5"))*G(3*k+6))
        a4=81*mp.sqrt(3)*9**k/(128*p**2)*(2*k+5)*(2*k+7)/((k+1)**2*(k+2)**2*(k+3)*(k+4))*G(2*k+5)**2/G(4*k+10)*mp.tan(2*p*k)
        target = [-mp.cot(mp.pi*k),2*mp.cos(mp.pi*k),mp.one]
        pred=[a2,a3,a4]
        err_ext=max(abs(x/y-1) for x,y in zip(R,pred))
        err_int=max(abs(L[i]/(pred[i]*target[i])-1) for i in range(3))
        print("  right amplitudes, max relative difference:",mp.nstr(err_ext,8))
        print("  left amplitudes, max relative difference:",mp.nstr(err_int,8))
        worst=max(err_int,err_ext,analytic_error)
        for j,name in enumerate(("2k+5/2","3k+5","4k+9")):
            ratio = L[j]/R[j]
            err = abs(ratio/target[j]-1)
            worst=max(worst,err)
            print(" ",name,"L/R",mp.nstr(ratio,21),"expected",mp.nstr(target[j],21),
                  "relative difference",mp.nstr(err,6),flush=True)

        if not mp.isfinite(worst) or worst>mp.mpf("1e-22"):
            raise ArithmeticError("Agreement at the requested resolution was insufficient.")

if __name__=="__main__":
    run()
