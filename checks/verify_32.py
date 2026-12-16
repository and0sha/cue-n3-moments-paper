"""Exact all-parameter certificate for (3.2) in the CUE N=3 manuscript.

Usage: python verify_32.py [path/to/operator_L_u.txt] [path/to/certificate.json]
Requires SymPy. This check does not sample, interpolate, use floating-point
arithmetic, import the original test suite or require a network connection.
"""
from pathlib import Path
import hashlib
import json
import sys
from sympy.polys.rings import ring
from sympy.polys.domains import ZZ

here = Path(__file__).resolve().parent
def locate(arg, name):
    if len(sys.argv)>arg:
        return Path(sys.argv[arg])
    for dirpath in (here,here/'data',here.parent/'data',Path('data')):
        if (dirpath/name).is_file():
            return dirpath/name
    raise FileNotFoundError(name)

operator = locate(1,'operator_L_u.txt').read_text(encoding='utf-8')
if hashlib.sha256(operator.encode()).hexdigest() != (
        'b7c814940f878a3dd3f8289eb221e88002670bb3ead397e5ffda184e0009220a'):
    raise ValueError('Wrong operator data. Use the u-operator of the reviewed version.')
data = json.loads(locate(2,'certificate.json').read_text(encoding='utf-8'))
R,e0,e1,e2,e3,k,u = ring('e0,e1,e2,e3,k,u', ZZ)
es = (e0,e1,e2,e3)
A = 3*e0-2*e1+e2
B = 3*e3-2*u*e2+u**2*e1
D = e1**2*e2**2-4*e0*e2**3-4*e1**3*e3-27*e0**2*e3**2+18*e0*e1*e2*e3
E = (0,3*e0,2*e1,e2)
H = (0,e1,2*e2,3*e3)
F = (-e1,-2*e2,-3*e3,0)
def act(X,f):
    return sum(x*f.diff(z) for x,z in zip(X,es))

def checktest(condition,label):
    if not condition:
        raise ArithmeticError(label)

for Z,t in [(E,0),(H,6),(F,0)]:
    checktest(act(Z,D)==t*D,'weight of D')
    checktest(sum(x.diff(z) for x,z in zip(Z,es) if x)==t,'divergence')

# Columns: all monomials e^m, in ascending lexicographic order of
# (m0,m1,m2,m3), of degrees 4,4,3,3 for the four successive generators.
def exps(n,d=4):
    if d==1:
        yield (n,)
    else:
        for i in range(n+1):
            for tail in exps(n-i,d-1):
                yield (i,)+tail

cols = [(i,m) for i,n in enumerate((4,4,3,3)) for m in exps(n)]
coeff = [R.zero for _ in range(4)]
checktest(len(data['cols'])==len(data['coefs'])==54,'number of coefficient blocks')
for index,block in zip(data['cols'],data['coefs']):
    i,m = cols[index]
    terms = {m+(a,b):ZZ(c) for a,line in enumerate(block)
             for b,c in enumerate(line) if c}
    coeff[i] += R.from_dict(terms)

# X=a E+b H+c F is tangent to A=0 and e0*e3=0.
f,g,h,j = coeff
a = e3*f
b = -e3*f+A*g+e0*act(F,A)*j
c = A*e0*h-e0*act(H,A)*j
def X(t):
    return a*act(E,t)+b*act(H,t)+c*act(F,t)

# The quotients here are exact polynomial divisions.
ell = X(A).exquo(A)
zero_inf = a.exquo(e3)*e2 + 3*b - c.exquo(e0)*e1
reg = act(E,a)+act(H,b)+act(F,c)+9*b-(k+3)*zero_inf+k*ell
lhs = B*reg+(k-5)*X(B)
print('Checked weights and tangency. Divergence polynomial has',len(lhs),'terms.')

# q_i = B^(i-k) theta_u^i B^k recursively, u differentiation at fixed e.
ops=[R.from_expr(line) for line in operator.splitlines()[1::2]]
checktest(len(ops)==7,'number of operator coefficients')
q=R.one
Y=R.zero
for i,p in enumerate(ops):
    Y += p*B**(6-i)*q
    if i < 6:
        q = u*(B*q.diff(u)+(k-i)*q*B.diff(u))
checktest(data['scale']==1,'scale')
d = (u-5)**2*(k+1)*(k+2)*(k-2)*(k-3)*(k-4)
difference = lhs - d*Y
checktest(not difference,'nonzero polynomial remainder')
print('Equation (3.2): polynomial residual is exactly zero in ZZ[e0,e1,e2,e3,k,u].')
