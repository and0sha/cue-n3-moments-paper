"""Polynomial divergence certificate for the order-4 flat period, (5.6).
Run: python verify_cy_period.py [path/to/certificate_cy.json]
Needs only SymPy. Computes in an integer polynomial ring without sampling.
"""
from pathlib import Path
import json
import sys
from sympy.polys.rings import ring
from sympy.polys.domains import ZZ

here = Path(__file__).resolve().parent
if len(sys.argv)>1:
    path = Path(sys.argv[1])
else:
    path = next(folder/'certificate_cy.json' for folder in
                (here,here/'data',here.parent/'data',Path('data'))
                if (folder/'certificate_cy.json').is_file())
data = json.loads(path.read_text(encoding='utf-8'))
R,e0,e1,e2,e3,u = ring('e0,e1,e2,e3,u',ZZ)
es = (e0,e1,e2,e3)
A = 3*e0-2*e1+e2
B = 3*e3-2*u*e2+u**2*e1
E = (0,3*e0,2*e1,e2)
H = (0,e1,2*e2,3*e3)
F = (-e1,-2*e2,-3*e3,0)
def act(X,f):
    return sum(x*f.diff(z) for x,z in zip(X,es))

def exps(n,d=4):
    if d==1:
        yield (n,)
    else:
        for i in range(n+1):
            for tail in exps(n-i,d-1):
                yield (i,)+tail

cols = [(i,m) for i,n in enumerate((3,3,2,2)) for m in exps(n)]
coeff = [R.zero for _ in range(4)]
if len(data['cols'])!=35 or len(data['coefs'])!=35 or data['d']!=5:
    raise ValueError('unexpected certificate format')
for index,block in zip(data['cols'],data['coefs']):
    i,m=cols[index]
    coeff[i]+=R.from_dict({m+(v,):ZZ(c) for v,c in enumerate(block) if c})
f,g,h,j = coeff
a=e3*f
b=-e3*f+A*g+e0*act(F,A)*j
c=A*e0*h-e0*act(H,A)*j
def X(t):
    return a*act(E,t)+b*act(H,t)+c*act(F,t)

ell = X(A).exquo(A)
zero_inf = a.exquo(e3)*e2 + 3*b - c.exquo(e0)*e1
reg = 2*(act(E,a)+act(H,b)+act(F,c)+3*b)-zero_inf-3*ell
lhs = B*reg - 7*X(B)

# Coefficients as printed in the flat period operator, in ascending order.
L = [
6*u*(6*u**6 - 69*u**5 + 293*u**4 - 605*u**3 + 639*u**2 - 324*u + 54),
4*u*(24*u**6 - 300*u**5 + 1381*u**4 - 3100*u**3 + 3609*u**2 - 2079*u + 432),
u*(88*u**6 - 1246*u**5 + 6461*u**4 - 16322*u**3 + 21648*u**2 - 14436*u + 3699),
2*u*(u-1)*(2*u-3)*(8*u**4 - 115*u**3 + 533*u**2 - 987*u + 657),
(u-9)*(u-4)*(u-3)*(u-1)**2*(2*u-3)**2]
Q=R.one
Y16=R.zero
for i,p in enumerate(L):
    Y16 += p*(2*B)**(4-i)*Q
    if i<4:
        Q = u*(2*B*Q.diff(u)-(1+2*i)*Q*B.diff(u))
if lhs != 5*A*Y16:
    raise ArithmeticError('nonzero polynomial remainder')
print('Flat period certificate:',len(lhs),'terms, zero residual in ZZ[e0,e1,e2,e3,u].')
