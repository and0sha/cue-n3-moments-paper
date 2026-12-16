"""Exact elliptic reduction in Theorem 6.1. SymPy, no numerical evaluations.
All arrays in mul/product are in ascending powers of z=1-n*x except for
the Laurent polynomials in the main loop, which use explicit integer keys.
"""
from sympy import field, QQ
from functools import reduce

if not __debug__:
    raise RuntimeError("Run without -O.")
F,r = field("r",QQ)
s=r*r
def mul(a,b):
    h=[F.zero]*(len(a)+len(b)-1)
    for i,t in enumerate(a):
        for j,v in enumerate(b):
            h[i+j]+=t*v
    return h

def prod(*args):
    return reduce(mul,args)

def scale(v,a):
    return [v*t for t in a]

P=448*s**7+320*s**6-1428*s**5+1324*s**4-606*s**3+153*s**2-20*s+1
R=88*s**3-102*s**2+45*s-7
Q0=27*(1-s)*(-4*r**3-12*s**2+9*s-1)*(-4*r**3*(3*s-1)-4*s**3-9*s**2+6*s-1)
for case in (1,2):
    if case==1:
        ymax=F(2)
        m=16*r**3/((1-r)**3*(1+3*r))
        n=8*r**3*(1-3*s)/((1-r)**4*(1+2*r)**2)
        K=-(1-r)**2*(1+r)**4*(152*s**4-230*s**3+129*s**2-29*s+2)/((1-4*s)**4*(1-3*s)**2)
        E=-s*(1-r)**2*(1+r)*(1+3*r)*R/((1-4*s)**4*(1-3*s))
        Pi=2*(1+r)**4*P/((1-r)**2*(1+2*r)**2*(1-4*s)**4*(1-3*s)**2)
        pref2=27**2*3*(1-r)/(4*(1+3*r))
        lam=27*(1-r)**3*(1+r)*(1-4*s)**6/(8*s)
    else:
        ymax=(12*s**2-9*s+1)/(2*r**3)
        m=(1-r)**3*(1+3*r)/(16*r**3)
        n=(3*r+1)*(3*s-1)/(2*(r-1)*(2*r+1)**2)
        K=-(r-1)*(r+1)**5*(80*r**8+24*r**7-116*r**6-20*r**5+66*r**4+4*r**3-15*r**2+1)/((2*r-1)**2*(2*r+1)**4*(3*s-1)**2)
        E=8*r**5*(r-1)*(r+1)*R/((2*r-1)**4*(2*r+1)**4*(3*s-1))
        Pi=-(r+1)**4*P/((2*r-1)**4*(2*r+1)**6*(3*s-1)**2)
        pref2=27**2*3/(16*r**3)
        lam=-27*(1-s)*(1-4*s)**6/(4*s)
    B=(ymax+2)*(1-n)
    assert lam**2*324*s**2*B==pref2*(1-4*s)**10*Q0
    # x=(1-z)/n, y=-2+B*x/z. lin(a,b) gives z*(a*y+b).
    def lin(a,b):
        return [a*B/n,b-2*a-a*B/n]
    H=prod([1/n,-1/n],[1-1/n,1/n],[1-m/n,m/n])
    z2Q=scale(27*(1-s),prod(lin(2*r**3,-12*s**2+9*s-1),
                             lin(2*r**3*(3*s-1),-4*s**3-9*s**2+6*s-1)))
    assert prod(lin(-1,2),lin(1,2),z2Q)==scale(4*B*Q0,H)+[F.zero]
    z3T=prod(z2Q,lin(-r*(2*s-1),4*s**2-3*s+1))
    A={i-3:v for i,v in enumerate(z3T)}
    A[-1]-=lam*Pi
    A[0]-=lam*(K+E*(1-m/n))
    A[1]=-lam*E*m/n
    # Subtract H*f'(x) + H'(x)*f/2, where f=a2/z^2+a1/z.
    # Choose each a_j by cancelling the lowest outstanding power.
    for j in [2,1]:
        aj=A[-j-1]/(j*n*H[0])
        for i,v in enumerate(H):
            A[i-j-1]-=n*(2*j-i)*v*aj/2
    assert not any(A.values())
    print("Regime",case,": exact change of variable and differential identity OK.")
