"""Exact checks over Q(r) for sections 2 and 6. Requires Python and SymPy.
The derivative acts on coefficient rows times columns of elliptic integrals.
No input data, numerical quadrature or guessed series are used here.
"""
from sympy import field, QQ

if not __debug__:
    raise RuntimeError("Run without -O.")
F,r = field("r",QQ)
s=r*r
def delta(v):
    """t*d/dt for t=r^2."""
    return r*v.diff(r)/2

def test_eq(pref2,m,n,row,L):
    """Test L(s,theta_s)[sqrt(pref2) row . (K,E[,Pi])] identically."""
    d=delta(m)/(2*m)
    G=[[-d,d/(1-m)],[-d,d]]
    if n is not None:
        p=delta(n)/(2*(m-n)*(n-1)*n)
        q=delta(m)/(2*(n-m))
        G[0].append(F.zero)
        G[1].append(F.zero)
        G.append([p*(m-n),p*n-q/(1-m),p*(n*n-m)+q])
    dlog=delta(pref2)/(2*pref2)
    acc=[F.zero]*len(row)
    for j,coef in enumerate(L):
        acc=[z+coef*v for z,v in zip(acc,row)]
        if j<len(L)-1:
            row=[delta(v)+dlog*v+sum(t*g for t,g in zip(row,col))
                 for v,col in zip(row,zip(*G))]
    assert not any(acc)

# Section 2.3. The two pieces of h(t) = p_3(sqrt t)/(2 sqrt t)
# differ by the choice of parameter and linear combination.
A=(1+r)*(3-r)**3
B=16*r**3
L=[s*s+3*s,-2*s*s+2*s,s*s-10*s+9]
test_eq(A,B/A,None,[F.zero,F.one],L)
test_eq(B,A/B,None,[A/B-1,F.one],L)
print("Trace density equation OK on both intervals.")

# Section 6. Coefficients of M3 in ascending theta_s degree.
M=[-3*s**2*(6912*s**7+24282*s**6+18810*s**5+759*s**4+1085*s**3+436*s**2+151*s-19),
   (s-1)*(12636*s**9+43200*s**8+116568*s**7+59526*s**6+16500*s**5-1558*s**4+388*s**3-165*s**2+10*s-1),
   -(s-1)**2*(25272*s**8+35073*s**7+69111*s**6-6633*s**5-13383*s**4+3085*s**3-192*s**2-15*s+2),
   (s-1)**3*(3*s-1)*(4*s-1)*(9*s-1)*(117*s**4+198*s**3+3*s**2-7*s+1)]
P=448*s**7+320*s**6-1428*s**5+1324*s**4-606*s**3+153*s**2-20*s+1
R=88*s**3-102*s**2+45*s-7
Y2=(1-s)*P**2/((1-3*s)**3*(4*s-1)**10)
for case in (1,2):
    if case==1:
        m=16*r**3/((1-r)**3*(1+3*r))
        n=8*r**3*(1-3*s)/((1-r)**4*(1+2*r)**2)
        K=-(1-r)**2*(1+r)**4*(152*s**4-230*s**3+129*s**2-29*s+2)/((1-4*s)**4*(1-3*s)**2)
        E=-s*(1-r)**2*(1+r)*(1+3*r)*R/((1-4*s)**4*(1-3*s))
        Pi=2*(1+r)**4*P/((1-r)**2*(1+2*r)**2*(1-4*s)**4*(1-3*s)**2)
        pref2=27**2*3*(1-r)/(4*(1+3*r))
    else:
        m=(1-r)**3*(1+3*r)/(16*r**3)
        n=(3*r+1)*(3*s-1)/(2*(r-1)*(2*r+1)**2)
        K=-(r-1)*(r+1)**5*(80*r**8+24*r**7-116*r**6-20*r**5+66*r**4+4*r**3-15*r**2+1)/((2*r-1)**2*(2*r+1)**4*(3*s-1)**2)
        E=8*r**5*(r-1)*(r+1)*R/((2*r-1)**4*(2*r+1)**4*(3*s-1))
        Pi=-(r+1)**4*P/((2*r-1)**4*(2*r+1)**6*(3*s-1)**2)
        pref2=27**2*3/(16*r**3)
    test_eq(pref2,m,n,[K,E,Pi],M)
    assert pref2*Pi**2*n/((n-1)*(n-m))==2187*Y2
    print("M3 rho = 0, regime",case,"OK.")

# Algebraic solution, omitting the choice of local square root.
dlog=delta(Y2)/(2*Y2)
v=F.one
total=F.zero
for j in range(4):
    total+=v*M[j]
    v=delta(v)+dlog*v
assert not total
print("M3 y_alg = 0 OK.")
