"""Recompute Legendre sums of Table 4 and the p^2 trace comparisons.
e0=0 or e3=0 contributes zero, so summing on the chart e0=1 suffices.
Table columns: p, chi(-3), chi(-1), S4, a4, S9, a9, S3, a3.
"""
from pathlib import Path
import numpy as np
import re
if not __debug__:
    raise RuntimeError("Run without -O.")
rows=Path('data/table4.txt').read_text(encoding='utf-8').splitlines()
assert len(rows)==20
def sums(p,us):
    e1,e2,e3=np.ogrid[0:p,0:p,1:p]
    char=np.full(p,-1,dtype=np.int64); char[np.arange(p)**2%p]=1;char[0]=0
    D=(e1**2*e2**2-4*e2**3-4*e1**3*e3-27*e3**2+18*e1*e2*e3)%p
    K=D*e3*(3-2*e1+e2)%p
    return [int(char[(K*(3*e3-2*u*e2+u*u*e1))%p].sum()) for u in us]
def counts2(p):
    # F_{p^2} via regular polynomial basis <1,sqrt(d)>, first quadratic nonresidue d
    q=p*p
    d=next(a for a in range(2,p) if pow(a,(p-1)//2,p)==p-1)
    arr=np.arange(q)
    a,b=arr%p,arr//p
    add=(a[:,None]+a)%p+p*((b[:,None]+b)%p)
    mul=(a[:,None]*a+d*b[:,None]*b)%p+p*((a[:,None]*b+b[:,None]*a)%p)
    char=np.full(q,-1);char[mul[arr,arr]]=1;char[0]=0
    def M(x,*y):
        for z in y:x=mul[x,z]
        return x
    def A(x,*y):
        for z in y:x=add[x,z]
        return x
    z=np.zeros(3,dtype=np.int64)
    for i in range(0,q,21):
        a,b,c=np.ogrid[i:min(i+21,q),0:q,1:q]
        D=A(M(a,a,b,b),M(-4%p,b,b,b),M(-4%p,a,a,a,c),M(-27%p,c,c),M(18%p,a,b,c))
        J=M(D,c,A(3,M(-2%p,a),b))
        z += [int(char[M(J,A(M(3,c),M(-2*u%p,b),M(u*u%p,a)))].sum()) for u in (4,9,3)]
    return z.tolist()
for row in rows:
    p,l3,l1,s4,a4,s9,a9,s3,a3=[int(s) for s in re.findall('[+-]?[0-9]+',row)]
    assert pow(-3,(p-1)//2,p)==l3%p and pow(-1,(p-1)//2,p)==l1%p
    assert sums(p,(4,9,3))==[s4,s9,s3]
    assert a4==-s4-(4*l3+1)*p and a9==-s9-(4*l3+l1)*p and a3==-s3-5*l3*p+l3*p*p
    if p<=17:
        s4q,s9q,s3q=counts2(p)
        tr2=[-s4q-5*p*p,-s9q-5*p*p,-s3q-5*p*p+p**4]
        assert tr2==[a4*a4-(0 if p==5 else 2*p**3),a9*a9-(0 if p==5 else 2*p**3),a3*a3-2*p**3]
        print('p',p,'S(p^2)',s4q,s9q,s3q,'traces',tr2)
print('All 60 prime sums and the 15 prime-square sums agree.')
