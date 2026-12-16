"""Scaled SU(3) character coefficients and exterior connection checks.
cn uses the two Pieri rules, with scale (3B)^n n! for k=A/B.
local matches the exterior series at u=1/2 with Frobenius jets at u=1.
Agreement figures describe finite truncations, not rigorous remainder bounds.
"""
from mpmath import mp
from fractions import Fraction as F
from collections import defaultdict
from pathlib import Path
import hashlib
if not __debug__:
    raise RuntimeError("Run without -O.")
mp.dps=85
def cn(A,B,N):
    one={(0,0):1}
    two={}
    denom=1
    c=[F(1,1)]
    for n in range(1,N+1):
        new=defaultdict(int)
        r=-2*(A-B*n+B)
        t=3*B*(n-1)*(2*A-B*n+2*B)
        if r:
            for (a,b),h in one.items():
                v=r*h
                new[a,b+1]+=v
                if a: new[a-1,b]+=v
                if b: new[a+1,b-1]+=v
        if t:
            for (a,b),h in two.items():
                v=t*h
                new[a+1,b]+=v
                if a: new[a-1,b+1]+=v
                if b: new[a,b-1]+=v
        denom*=3*B*n
        two,one=one,new
        c.append(F(sum(h*h for h in one.values()),denom*denom))
    return c
def m(v):
    if isinstance(v,F): return mp.mpf(v.numerator)/v.denominator
    return mp.mpf(v)
def chk1():
    for j in range(1,5):
        print(j, [int(t*9**j) for t in cn(j,1,2*j)])
    print('k=-9/2',cn(-9,2,4))
    for j in [-3,-4,-5]:
        u=m(1)/4
        r=mp.sqrt(u)/3
        z=16*r**3/((1-r)**3*(1+3*r))
        phi=lambda u: 2/mp.pi*mp.ellipk(16*(mp.sqrt(u)/3)**3/((1-mp.sqrt(u)/3)**3*(1+mp.sqrt(u))))/((1-mp.sqrt(u)/3)**1.5*(1+mp.sqrt(u))**0.5)
        dp=u*mp.diff(phi,u)
        f=phi(u)
        ref=mp.fsum(m(co)*u**i for i,co in enumerate(cn(j,1,80)))
        if j==-3: y=2/mp.pi*mp.ellipe(z)/((1-r)**1.5*(1+r)**3*(1-3*r)**4*(1+3*r)**3.5)
        if j==-4: y=-3*(124*u**4-217*u**3+1017*u**2+729*u+2187)/((u-9)**4*(u-1)**7)*f-3*(157*u**3+63*u**2-189*u+6561)/((u-9)**4*(u-1)**6)*dp
        if j==-5: y=-9/(4*(u-9)**6*(u-1)**10)*((935*u**7+2920*u**6-39123*u**5+211308*u**4-419175*u**3+295488*u**2+2119203*u-236196)*f+(1151*u**7+6595*u**6-84303*u**5+506685*u**4-1560951*u**3+2677941*u**2+2308743*u-6436341)*dp)
        print(j,mp.nstr(ref,24),mp.nstr(y,24),mp.nstr(abs(y/ref-1),7))
        assert abs(y/ref-1) < mp.mpf("4e-37")
def local(A,B,N=140):
    import sympy as sp
    from sympy.functions.combinatorial.numbers import stirling
    u,k=sp.symbols('u k')
    raw=Path('data/operator_L_u.txt').read_text(encoding="utf-8")
    assert hashlib.sha256(raw.encode()).hexdigest()=="b7c814940f878a3dd3f8289eb221e88002670bb3ead397e5ffda184e0009220a"
    L=[sp.sympify(l).subs(k,sp.Rational(A,B)) for l in raw.splitlines() if l.strip() and not l.startswith('===')]
    z=sp.Symbol('z')
    D=[sp.Poly(sum(stirling(j,i,kind=2)*L[j] for j in range(i,7))*u**i*(-1)**i,u).shift(1) for i in range(7)]
    eigen=[]
    for d in range(15):
        # D_i(1-t)*(-1)^i, order t^(d-3+i)
        P=sp.Poly(sum(sp.ff(z,i)*D[i].nth(d+i-3)*(-1)**(d+i-3) for i in range(7) if d+i>=3),z)
        eigen.append([m(F(p)) for p in P.all_coeffs()])
    c=cn(A,B,N)
    print('k',A,B,'cn length',len(c))
    # Exact annihilation on finite prefix
    for n in range(N+1):
        if n==0: pols=[sp.Poly(op,u) for op in L]
        den=[sum(F(p.nth(d))*(n-d)**j for j,p in enumerate(pols)) for d in range(min(11,n)+1)]
        assert sum(c[n-d]*v for d,v in enumerate(den))==0,(n,'failed')
    k=m(A)/B
    u=m('.5');t=1-u
    def jet(v,x,alpha=0):
        return mp.matrix([mp.fsum(c*mp.ff(alpha+i,j)*x**(i+alpha-j) for i,c in enumerate(v)) for j in range(6)])
    jsx=jet(list(map(m,c)),u)
    Y=mp.matrix(6,6)
    for cnt,x in enumerate([m(0),m(1),m(2),2*k+m('2.5'),3*k+5,4*k+9]):
        T=[m(1)]
        for n in range(1,N+1):
            if n+x<=2 and cnt<3:
                T.append(0)
                continue
            num=mp.fsum(mp.polyval(eigen[d],x+n-d)*T[n-d] for d in range(1,min(n,len(eigen)-1)+1))
            T.append(-num/mp.polyval(eigen[0],x+n))
        yt=jet(T,t,x)
        for j in range(6):Y[j,cnt]=yt[j]*(-1)**j
    coeff=mp.lu_solve(Y,jsx)
    C_4=81*mp.sqrt(3)*9**k/(128*mp.pi**2)*(2*k+5)*(2*k+7)/((k+1)**2*(k+2)**2*(k+3)*(k+4))*mp.gamma(2*k+5)**2/mp.gamma(4*k+10)*mp.tan(2*mp.pi*k)
    C_3=-27*mp.sqrt(3)*18**k/(4*mp.pi**mp.mpf('2.5'))*mp.sin(mp.pi*k)**3/(mp.cos(mp.pi*k)*mp.sin(3*mp.pi*k))*mp.gamma(k+1)**2*mp.gamma(k+2)*mp.gamma(k+4)/(mp.gamma(k+mp.mpf('3.5'))*mp.gamma(3*k+6))
    C_2=(mp.mpf(2)/3)**mp.mpf('1.5')*2**(2*k+5)/(4*mp.pi**3)*mp.beta(k+mp.mpf('2.5'),mp.mpf('.5'))*mp.beta(mp.mpf('.5'),-k-mp.mpf('.5'))*mp.beta(mp.mpf('1.5'),-2*k-mp.mpf('2.5'))
    for j,C in [(3,C_2),(4,C_3),(5,C_4)]:
        print('amp',j,mp.nstr(coeff[j]*9**k,24),mp.nstr(C,24),mp.nstr(coeff[j]*9**k/C-1,6))
        assert abs(coeff[j]*9**k/C-1) < mp.mpf("6e-33")
if __name__=='__main__':
    chk1()
    local(3,10,150)
    local(-2,5,150)
