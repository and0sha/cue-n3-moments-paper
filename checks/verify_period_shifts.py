"""Exact divergence checks for the physical (positive-real u) shifts.
Usage: python verify_period_shifts.py [directory containing the four JSON files]
"""
from pathlib import Path
import json
import sys
from sympy.polys.rings import ring
from sympy.polys.domains import ZZ

data=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).parents[1]/'data'
R,e0,e1,e2,e3,k,u=ring('e0,e1,e2,e3,k,u',ZZ)
es=(e0,e1,e2,e3)
A=3*e0-2*e1+e2
B=3*e3-2*u*e2+u**2*e1
E=(0,3*e0,2*e1,e2)
H=(0,e1,2*e2,3*e3)
F=(-e1,-2*e2,-3*e3,0)
def act(X,f):
    return sum(x*f.diff(z) for x,z in zip(X,es))

def exps(n,d=4):
    if d==1:
        yield (n,)
    else:
        for i in range(n+1):
            for tail in exps(n-i,d-1):
                yield (i,)+tail

def certificate(up):
    n=5 if up else 4
    cols=[(t,m) for t,j in enumerate((n,n,n-1,n-1)) for m in exps(j)]
    doc=json.loads((data/('certificate_up.json' if up else 'certificate_down.json')).read_text())
    coeff=[R.zero for _ in range(4)]
    if len(doc['cols'])!=len(doc['coefs']) or doc['scale']!=1:
        raise ValueError('unexpected certificate format')
    for index,block in zip(doc['cols'],doc['coefs']):
        i,m=cols[index]
        terms={m+(a,b):ZZ(x) for a,line in enumerate(block)
               for b,x in enumerate(line) if x}
        coeff[i]+=R.from_dict(terms)
    f,g,h,j=coeff
    a=e3*f
    b=-e3*f+A*g+e0*act(F,A)*j
    c=A*e0*h-e0*act(H,A)*j
    def X(t):
        return a*act(E,t)+b*act(H,t)+c*act(F,t)
    reg = act(E,a)+act(H,b)+act(F,c)+9*b
    reg -= (k+(4 if up else 3))*(3*b+e2*a.exquo(e3)-e1*c.exquo(e0))
    reg += (k if up else k-1)*X(A).exquo(A)
    return B*reg+(k-4)*X(B)

def target(up):
    dat=json.loads((data/('shift_up.json' if up else 'shift_down.json')).read_text())
    D,*ops=[R.from_dict({(0,0,0,0,j,i):ZZ(x) for i,line in enumerate(rows)
                         for j,x in enumerate(line) if x}) for rows in dat]
    q=R.one
    U=R.zero
    for i,p in enumerate(ops):
        U+=p*B**(5-i)*q
        if i<5:
            q=u*(B*q.diff(u)+(k-i)*q*B.diff(u))
    d=(k+2)*(2*k-1)*(k-1)*(k-2)*(k-3)
    if up:
        return (u-5)**3*(k+1)*d*(9*e0*e3*U-D*A*B**6)
    return d*(A*U-9*D*e0*e3*B**4)

for up in (False,True):
    lhs=certificate(up)
    if lhs!=target(up):
        raise ArithmeticError('nonzero polynomial residual')
    print('Physical shift',1 if up else -1,':',len(lhs),'terms, exact zero residual.')
