"""Exact gauge, local resonances and apparent singularities."""
from pathlib import Path
import sympy as S
from math import comb
from sympy.polys.matrices import DomainMatrix
from sympy.functions.combinatorial.numbers import stirling
import hashlib
if not __debug__: raise RuntimeError("Run without -O")
k,u,s,z=S.symbols('k u s z')
root=Path(__file__).resolve().parents[1]/'data'
def read(name,h):
    raw=(root/name).read_text(encoding='utf-8')
    assert hashlib.sha256(raw.encode()).hexdigest()==h
    return raw.splitlines()
p=[S.sympify(r) for r in read('operator_L_u.txt','b7c814940f878a3dd3f8289eb221e88002670bb3ead397e5ffda184e0009220a')[1::2]]
Q=[S.sympify(r.split(' = ')[1]) for r in read('operator_L_s.txt','eb060b0acc64fd271328a70e8791068c5366254511b084bded84a086f3d1f581')]
pS=[(f.subs(u,1/s)*s**11).expand() for f in p]
for j in range(7):
    assert (Q[j]-sum(pS[i]*(-1)**j*comb(i,j)*(2*k)**(i-j) for i in range(j,7))).expand()==0
print('Gauge Q_j = coefficients after +s^11 reversal and 2k-theta_s.')
A=S.cancel(-p[6]/((u-1)**3*(u-9)*(u-4)*(u-3)))
q5=(1152*k**2+4176*k+3744)*s**5+(768*k**4+5184*k**3+10860*k**2+9432*k+3483)*s**4+(-896*k**4-4784*k**3-5668*k**2+56*k+423)*s**3+(48*k**4+872*k**3+1244*k**2-446*k-110)*s**2+(96*k**4-160*k**3-364*k**2+316*k-53)*s-(2*k-1)**2*(4*k**2-6*k-1)
assert (q5+s**5*A.subs(u,1/s)).expand()==0
# Verify the degree in k and one square-free specialization of the
# apparent factor, ensuring that the excluded parameter set is finite.
for L,t in [(p,u),(Q,s)]:
    assert max(S.degree(f,t) for f in L)==11
    assert max(S.degree(f,k) for f in L)<=10
A0=S.Poly(A.subs(k,0),u)
assert A0.degree()==5 and A0.is_sqf and all(A0.eval(v)!=0 for v in (0,1,3,4,9))
def v(j):
    return u*p[j].diff(u)+(p[j-1] if j else 0)
for j in range(5):
    assert S.prem((v(j)*p[5]-v(5)*p[j]).expand(),A,u).expand()==0
print('No obstruction at the five simple apparent roots.')
# Truncate the logarithmic coefficient equation from the smallest
# to the largest integer exponent. The basis for logs is log^l/l!.
def jordan(op,t,start,stop,m):
    polys=[S.Poly(f,t) for f in op]
    n=(stop-start+1)*m
    rows=[[0]*n for _ in range(n)]
    for b in range(start,stop+1):
        for a in range(b,stop+1):
            for h in range(m):
                v=sum(polys[j].nth(a-b)*comb(j,h)*b**(j-h) for j in range(h,7)).expand()
                for l in range(h,m):
                    rows[(a-start)*m+l-h][(b-start)*m+l]=v
    return n-DomainMatrix.from_list_sympy(n,n,rows).to_field().rank()
for op,t,start,stop,expected in [(p,u,-2,2,[2,4,5,6]),(Q,s,0,3,[4,6])]:
    dims=[jordan(op,t,start,stop,m) for m in range(1,len(expected)+1)]
    print(t,'= 0, logarithmic filtration dimensions:',dims)
    assert dims==expected
# At u=4 use t^(n-3), leading coefficient one.
T=[S.Poly(sum(p[j]*stirling(j,i,kind=2) for j in range(i,7))*u**i,u).shift(4) for i in range(7)]
R=[S.Poly(sum(T[i].nth(h+i-5)*S.ff(z,i) for i in range(7) if h+i>=5),z) for h in range(4)]
C=[S.Integer(1)]
for n in (1,2,3):
    rhs=-sum(R[h].eval(-3+n-h)*C[n-h] for h in range(1,n+1))
    if n<3: C.append(S.cancel(rhs/R[0].eval(-3+n)))
assert S.cancel(rhs/R[0].diff().eval(0)-(k+1)*(k+2)*(4*k+15)/54)==0
print('Exact obstruction coefficient at u=4.')
