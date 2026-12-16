"""Generic irreducibility certificate for L^(u) from the CUE N=3 manuscript.

Usage: python gal_exterior.py [path/to/operator_L_u.txt]
Requires sympy, numpy.  Operates on exact integer polynomials, using one
finite-field specialization solely to give lower bounds on matrix ranks.
Does not identify L with the annihilator of any specific integral.
"""
from itertools import combinations, product
from pathlib import Path
import hashlib
import re
import sys
import numpy as np
import sympy as sp

if not __debug__:
    raise RuntimeError("Run without -O. The certificate requires all asserts.")
if len(sys.argv)>1:
    filename=Path(sys.argv[1])
else:
    parent=Path(__file__).resolve().parent
    choices=[Path("data/operator_L_u.txt"),parent/"operator_L_u.txt",
             parent.parent/"data/operator_L_u.txt"]
    filename=next((p for p in choices if p.is_file()),choices[0])
u, k, x = sp.symbols("u k x")
source=filename.read_text(encoding="utf-8")
assert hashlib.sha256(source.encode()).hexdigest()==(
    "b7c814940f878a3dd3f8289eb221e88002670bb3ead397e5ffda184e0009220a")
lines = source.splitlines()
assert len(lines) == 14
assert all(re.fullmatch(r"[ ()0-9uk*+-]+", l) for l in lines[1::2])
ps = [sp.sympify(l, locals={"u":u,"k":k}) for l in lines[1::2]]
p6 = ps[6]
linear = (u-9)*(u-4)*(u-3)*(u-1)**3
A5 = sp.cancel(p6/linear)
assert sp.degree(A5,u) == 5 and sp.degree(p6,u) == 11
assert sp.degree(sp.gcd(A5,sp.diff(A5,u)),u) == 0
assert all(A5.subs(u,j).expand() != 0 for j in [0,1,3,4,9])
assert all(sp.degree(p,u) <= 11 for p in ps)
assert sp.rem(ps[5]+u*sp.diff(p6,u),A5,u) == 0
for j,trace in [(3,k-sp.Rational(9,2)), (4,-8), (9,2*k-2)]:
    assert (ps[5]+trace*u*sp.diff(p6,u)).subs(u,j).expand() == 0
assert ps[4].subs(u,1) == ps[5].subs(u,1) == ps[5].diff(u).subs(u,1) == 0
ind0 = sum(p.subs(u,0)*x**j for j,p in enumerate(ps))
indinf = sum(sp.expand(p).coeff(u,11)*(-x)**j for j,p in enumerate(ps))
ind1 = sum(p.diff(u,j-3).subs(u,1)/sp.factorial(j-3)*sp.ff(x,j)
           for j,p in enumerate(ps) if j>=3)
for ind,roots in [(ind0,[-2,-2,-1,0,0,2]),
                  (ind1,[0,1,2,2*k+sp.Rational(5,2),3*k+5,4*k+9]),
                  (indinf,[j-2*k for j in [0,0,1,2,2,3]])]:
    assert sp.degree(ind,x)==6
    assert (ind-sp.expand(ind).coeff(x,6)*sp.prod(x-r for r in roots)).expand()==0
print("Verified all local exponent data needed for the pole bounds.")

P = 10007
K = 11
assert sp.isprime(P)
def coeff(poly):
    q=sp.Poly(sp.cancel(poly).subs(k,K),u)
    assert q.degree()<=11
    return np.array([int(q.nth(j))%P for j in range(12)],dtype=np.int64)
pp=np.array([coeff(p) for p in ps])

def modrank(M):
    row=0
    for col in range(M.shape[1]):
        nz=np.flatnonzero(M[row:,col])
        if not len(nz):
            continue
        i=row+nz[0]
        M[[row,i]]=M[[i,row]]
        v=M[row,col:]
        v[:]=v*pow(int(v[0]),-1,P)%P
        ids=row+1+np.flatnonzero(M[row+1:,col])
        M[ids,col:]=(M[ids,col:]-M[ids,col,None]*v)%P
        row+=1
    return row

# Write W=phi R/D, theta W=A^[r] W, deg R <=35.
# phi=(u-9)^(2ka) (u-3)^((k+1/2)b) (u-1)^((2k+1/2)c+3kd+4ke).
# D=u^5 (u-1)^15 (u-3)^5 (u-4)^8 (u-9)^2.
degree=35
for r in range(1,6):
    I=list(combinations(range(6),r))
    n=len(I)
    # B=p6*A^[r], where theta Y=A Y for Y=(f,theta f,...,theta^5 f).
    B=np.zeros((12,n,n),dtype=np.int64)
    for i,ind in enumerate(I):
        for j,w in enumerate(ind):
            for v in ([w+1] if w<5 else range(6)):
                J=list(ind)
                J[j]=v
                if len(set(J))!=r:
                    continue
                col=I.index(tuple(sorted(J)))
                sg=(-1)**abs(j-sorted(J).index(v))
                B[:,i,col]+=sg*(pp[6] if w<5 else -pp[v])
    for a,b,c,d,e in product(range(2),repeat=5):
        if ((b+c)%2 or 2*a+b+2*c+3*d+4*e!=2*r or not 0<=r-c-d-e<=3):
            continue
        # L = 2 p6 * theta(log(phi/D))
        L= -10*pp[6]
        for j,wt in [(9,4*k*a-4),(3,(2*k+1)*b-10),(4,-16),
                     (1,(4*k+1)*c+6*k*d+8*k*e-30)]:
            L=L+coeff(p6*u*wt/(u-j))
        M=np.zeros((degree+12,n,degree+1,n),dtype=np.int64)
        for j in range(degree+1):
            M[j:j+12,:,j,:]=-2*B+(2*j*pp[6]+L)[:,None,None]*np.eye(n,dtype=np.int64)
        M=M.reshape(((degree+12)*n,(degree+1)*n))%P
        rank=modrank(M)
        print(f"r={r}, abcde={a}{b}{c}{d}{e}: {rank}/{M.shape[1]}")
        assert rank==M.shape[1]
print("Full column ranks. No invariant proper subspace for generic irrational k.")
