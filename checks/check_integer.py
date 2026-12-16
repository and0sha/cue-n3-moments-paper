"""Independent Weyl check for the polynomial guess L. Run from a repository
checkout as: python check_integer.py [path/to/operator_L_u.txt]
Requires sympy. Uses no coefficient or recurrence from the author's program.
"""
from collections import defaultdict
from pathlib import Path
import re
import sys
import hashlib
import sympy as sp

if not __debug__:
    raise RuntimeError("Run without -O.")
source = Path(sys.argv[1]) if len(sys.argv)>1 else Path('data/operator_L_u.txt')
u,k=sp.symbols("u k")
raw=source.read_text(encoding='utf-8')
assert hashlib.sha256(raw.encode()).hexdigest()=="b7c814940f878a3dd3f8289eb221e88002670bb3ead397e5ffda184e0009220a"
lines=raw.splitlines()
assert len(lines)==14 and all(re.fullmatch(r"[ ()0-9uk*+-]+",l) for l in lines[1::2])
polys=[sp.Poly(l,u,k,domain=sp.ZZ) for l in lines[1::2]]
assert all(p.degree(k)<=10 and p.degree(u)<=11 for p in polys)
terms=[(j,d,a,int(v)) for j,p in enumerate(polys) for (d,a),v in p.terms()]

# D=Vandermonde, P=3-2*e1+e2. Store [x^a y^b z^c] D*P^K for a>b>c.
# Multiplication by P increases each exponent by 0 or 1. It can never
# reverse two exponents in one step. Ties in the final product vanish.
steps=[(0,0,0,3),(1,0,0,-2),(0,1,0,-2),(0,0,1,-2),
       (1,1,0,1),(1,0,1,1),(0,1,1,1)]
state={(2,1,0):1}
order=60
for K in range(2*order+11):
    full=K<=70
    limit=2*K if full else order
    if K:
        new=defaultdict(int)
        for (a,b,c),v in state.items():
            if not v or a+b+c>limit+3:
                continue
            for i,j,h,w in steps:
                if a+i>b+j>c+h and a+b+c+i+j+h<=limit+3:
                    new[a+i,b+j,c+h]+=w*v
        state=new
    # Parseval and 3! orbits leave exactly the sum of squares. This is
    # 9^K * F_K(u), which obeys the same differential equation as F_K.
    co=[0]*(limit+1)
    for (a,b,c),v in state.items():
        co[a+b+c-3]+=v*v
    assert co[0]==9**K
    if K<=4: print("k =", K, "M(s) descending:", co)
    L=[[0]*7 for _ in range(12)]
    for j,d,a,v in terms:
        L[d][j]+=v*K**a
    output=[0]*(limit+12)
    for n,v in enumerate(co):
        for d,row in enumerate(L):
            output[n+d]+=v*sum(t*n**j for j,t in enumerate(row))
    assert not any(output if full else output[:order+1]), K
print("Exact polynomial annihilation for every integer k=0,...,70.")
print("Coefficients 0,...,60 vanish for k=0,...,130. Since deg_k c_n <= 2n")
print("and deg_k p_j <= 10, L F = O(u^61) identically in k by interpolation.")
print("This check makes no assertion about the infinite tail.")
