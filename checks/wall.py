"""Compare the explicit Fourier coefficient at s=1/9 with connection
by power series from s=0. The trace moments come from quadrature.
Finite truncation and precision, no rigorous numerical error bound.
"""
from pathlib import Path
from math import comb
import sympy as sp
from sympy.functions.combinatorial.numbers import stirling
from mpmath import mp

if not __debug__:
    raise RuntimeError("Run without -O")
s,k,x=sp.symbols("s k x")
raw=(Path(__file__).resolve().parents[1]/"data/operator_L_s.txt").read_text(encoding='utf8')
Q=[sp.sympify(t.split(' = ')[1]) for t in raw.splitlines()]

def moment(K):
    # Integrate the density of |T|. R=t^5 removes the singular power
    # at R=0 for the two rational parameters in this test.
    def inner(t):
        R=t**5
        A=(1+R)*(3-R)**3
        return 5*t**(10*K+9)*mp.sqrt(A)*mp.ellipe(16*R**3/A)

    def outer(R):
        m=(1+R)*(3-R)**3/(16*R**3)
        return R**(2*K+1)*mp.sqrt(16*R**3)*(mp.ellipe(m)-
                ((1-m)*mp.ellipk(m) if m!=1 else 0))
    return 2*(mp.quad(inner,[0,mp.mpf('.75'),1])+mp.quad(outer,[1,2,3]))/mp.pi**2

def check(K,N=156):
    with mp.workdps(67):
        t=mp.mpf(K)/10
        a=mp.re(moment(t))
        b=mp.re(moment(t-1))
    mp.dps=245
    t=mp.mpf(K)/10
    c=[a,4*t**2*a/9,
       (2*t**2*(2*t**2-t+8)*a-9*t**2*(2*t-1)*b)/81,
       (8*t**2*(t-1)*(t-2)*(2*t**2+3*t+22)*a/9
       -12*t**2*(t-1)*(t-3)*(2*t-1)*b)/729]
    P=[sp.Poly(p.subs({s:x/9,k:sp.Rational(K,10)}),x) for p in Q]
    def real(p):
        return mp.mpf(int(p.p))/int(p.q)
    p=[[real(f.nth(d)) for f in P] for d in range(12)]
    # The second chart uses z=1-x. Terms indexed by d act on z^l
    # by a polynomial in l multiplying z^(l-5+d).
    T=[sp.Poly((-x)**i*sum(stirling(j,i,kind=2)*P[j].as_expr()
       for j in range(i,7)),x).shift(1) for i in range(7)]
    q=[[real((-1)**(i+d-5)*T[i].nth(i+d-5)) if i+d>=5 else 0
        for i in range(7)] for d in range(17)]
    def coeffs(rows,alpha,fall):
        out=[]
        for j in range(N+1):
            powers=[mp.mpf(1)]
            for h in range(6):
                powers.append(powers[-1]*(alpha+j-(h if fall else 0)))
            out.append([mp.fdot(row,powers) for row in rows])
        return out
    def jet(init,alpha,L):
        f=init.copy()
        for n in range(len(f),N+1):
            f.append(-mp.fsum(L[n-d][d]*f[n-d] for d in
                     range(1,min(n+1,len(L[0]))))/L[n][0])
        val=[y*mp.power(2,-j-alpha) for j,y in enumerate(f)]
        ans=[]
        for i in range(6):
            ans.append(mp.fsum(val))
            val=[y*2*(j+alpha-i) for j,y in enumerate(val)]
        return ans
    lhs=jet(c,0,coeffs(p,0,False))
    analytic=coeffs(q,0,True)
    alpha=2*t+3
    basis=[jet([int(i==j) for j in range(5)],0,analytic) for i in range(5)]
    basis.append(jet([1],alpha,coeffs(q,alpha,True)))
    v=mp.lu_solve(mp.matrix(basis).T,mp.matrix([(-1)**j*y for j,y in enumerate(lhs)]))
    predicted=5832*144**t*mp.gamma(t+1)**2/(mp.pi**2*mp.gamma(2*t+4))
    actual=-v[5]*9**alpha
    err=abs(actual/predicted-1)
    print("k =",K,"/ 10, observed A =",mp.nstr(actual,24),"predicted =",
          mp.nstr(predicted,24),"relative difference",mp.nstr(err,6))
    assert err<mp.mpf('1e-28')

for K in (3,7):
    check(K)
