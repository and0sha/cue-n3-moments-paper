"""Exact generic shifts on the full solution spaces and the exterior germs.
All identities are coefficient comparisons in ZZ[k,u]. Requires SymPy.
"""
from pathlib import Path
import hashlib, json
from sympy.polys.rings import ring
from sympy.polys.domains import ZZ
base=Path(__file__).resolve().parents[1]/'data'
R,k,u=ring('k,u',ZZ)
raw=(base/'operator_L_u.txt').read_text(encoding='utf-8')
if hashlib.sha256(raw.encode()).hexdigest()!='b7c814940f878a3dd3f8289eb221e88002670bb3ead397e5ffda184e0009220a':
    raise ValueError('Unexpected input operator')
P=[R.from_expr(x) for x in raw.splitlines()[1::2]]
def read(name):
    dat=json.loads((base/('shift_'+name+'.json')).read_text())
    return [R.from_dict({(j,i):ZZ(c) for i,line in enumerate(M)
                         for j,c in enumerate(line) if c}) for M in dat]
def check(q,reason):
    if not q: raise ArithmeticError(reason)
def theta(f):
    return u*f.diff(u)
def jet(t):
    # 118098 * sum_{n=0}^4 c_n(t) u^n
    return (118098+52488*t**2*u+1458*t**2*(8*t**2-4*t+5)*u**2+
        432*t**2*(t-1)**2*(4*t**2+2*t+7)*u**3+
        t**2*(t-1)**2*(184*t**4-256*t**3+148*t**2-1032*t+1305)*u**4)
shifts={1:read('up'),-1:read('down')}
A5=(-P[6]).exquo((u-9)*(u-4)*(u-3)*(u-1)**3)
den={1:72*k*(k+1)*(k+2)*(k+3)**2*(2*k+1)*u**2*A5,
    -1:-4*k**2*(2*k+7)*(u-1)*u**2*A5}
for sign in [1,-1]:
    D,*b=shifts[sign]
    check(D==den[sign],'denominator')
    check(len(b)==6 and b[5] and (D.degree(u),max(q.degree(u) for q in b))==
          ((7,12) if sign==1 else (8,9)), 'degrees')
    check(min(i for j,i in D)==2,'order of shifted denominator')
    shifted=[q.compose(k,k+sign) for q in P]
    d,*inverse=[q.compose(k,k+sign) for q in shifts[-sign]]
    y=jet(k)
    diff=D*jet(k+sign)
    for q in b:
        diff-=q*y
        y=theta(y)
    check(all(i>=5 for j,i in diff),'normalization at u=0')
    # Row m is the evaluation of theta^m S on the companion jets of L,
    # with denominator D*p6^m. No numerical specialization is involved.
    p=P[6]
    h=(p*theta(D)).exquo(D)
    rows=[b]
    for m in range(6):
        a=rows[-1]
        v=h+m*theta(p)
        rows.append([p*(theta(f)+(a[j-1] if j else 0))-v*f-a[5]*P[j]
                     for j,f in enumerate(a)])
    for j in range(6):
        v=R.zero
        for m in range(7):
            v=p*v+shifted[m]*rows[m][j]
        check(not v,'shifted equation')
        v=R.zero
        for m in range(6):
            v=p*v+inverse[m]*rows[m][j]
        check(v==(d*D*p**5 if j==0 else 0),'inverse composition')
    print('Shift',sign,': exact intertwining, inverse composition and germ normalization.')
