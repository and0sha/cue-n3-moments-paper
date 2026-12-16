"""Exact checks for the half-integer operators and the matrices of Section 5.
Run python checks/geom_checks.py from the root directory. Requires SymPy and NumPy.
Coefficient data follow the original verification program, commit 7e6b5cf.
Finite series tests are explicitly separate from exact operator identities.
"""
from collections import deque
from fractions import Fraction
from hashlib import sha256
from itertools import combinations, product
from math import gcd, lcm, comb
from pathlib import Path
import numpy as np
import sympy as sp
from sympy.functions.combinatorial.numbers import stirling
from sympy.matrices.normalforms import hermite_normal_form, smith_normal_form

if not __debug__:
    raise RuntimeError("Run without -O or PYTHONOPTIMIZE")
u, k, x = sp.symbols("u k x")
here = Path(__file__).resolve().parent
src = next(root / "data" / "operator_L_u.txt"
           for root in (here, here.parent, Path.cwd())
           if (root / "data" / "operator_L_u.txt").is_file())
raw = src.read_text(encoding="utf8")
assert sha256(raw.encode()).hexdigest() == "b7c814940f878a3dd3f8289eb221e88002670bb3ead397e5ffda184e0009220a"
L_U = [sp.sympify(t) for t in raw.splitlines()[1::2]]

R4_HALF_STRS = [
    "2520*u**14 + 48240*u**13 - 1690560*u**12 + 15733152*u**11 - 68103828*u**10 + 172408248*u**9 - 323139888*u**8 + 577970568*u**7 - 958336164*u**6 + 1147594392*u**5 - 792914832*u**4 + 218542536*u**3 + 5983632*u**2 - 22674816*u",
    "256*u**15 + 512*u**14 - 175080*u**13 + 2296032*u**12 - 10971600*u**11 + 6452556*u**10 + 114212936*u**9 - 391730618*u**8 + 266015316*u**7 + 1140216102*u**6 - 2554000848*u**5 + 299882898*u**4 + 5089490172*u**3 - 6935934906*u**2 + 3610964448*u - 816293376",
    "-256*u**15 - 6094*u**14 + 148940*u**13 - 240270*u**12 - 8321736*u**11 + 60156315*u**10 - 162640010*u**9 + 108513370*u**8 + 677341342*u**7 - 3113210622*u**6 + 7602325470*u**5 - 11897945820*u**4 + 11768680026*u**3 - 6949614591*u**2 + 2372352624*u - 408146688",
    "-64*u**15 + 3328*u**14 - 10050*u**13 - 440028*u**12 + 2973894*u**11 + 7631556*u**10 - 131314244*u**9 + 498034340*u**8 - 791957904*u**7 + 188944020*u**6 + 1036716570*u**5 - 906481368*u**4 - 865181574*u**3 + 1700138808*u**2 - 943130628*u + 204073344",
    "64*u**15 - 266*u**14 - 11834*u**13 + 76986*u**12 + 548346*u**11 - 6426111*u**10 + 10563944*u**9 + 122148056*u**8 - 853924876*u**7 + 2725165956*u**6 - 5233188330*u**5 + 6406965702*u**4 - 4996039662*u**3 + 2415793005*u**2 - 693707652*u + 102036672",
]
R4_MHALF_STRS = [
    "216*u**11 - 3852*u**10 + 28188*u**9 - 113094*u**8 + 288000*u**7 - 497016*u**6 + 599796*u**5 - 513270*u**4 + 303264*u**3 - 110808*u**2 + 17496*u",
    "576*u**11 - 10842*u**10 + 83670*u**9 - 356241*u**8 + 961755*u**7 - 1753376*u**6 + 2229512*u**5 - 2006421*u**4 + 1246347*u**3 - 477900*u**2 + 77760*u",
    "528*u**11 - 10806*u**10 + 90492*u**9 - 420785*u**8 + 1241879*u**7 - 2516986*u**6 + 3697120*u**5 - 4031913*u**4 + 3183435*u**3 - 1680426*u**2 + 515646*u - 69984",
    "192*u**11 - 4446*u**10 + 42108*u**9 - 222937*u**8 + 755484*u**7 - 1766853*u**6 + 2961076*u**5 - 3571383*u**4 + 3009204*u**3 - 1655397*u**2 + 522936*u - 69984",
    "24*u**11 - 654*u**10 + 7386*u**9 - 46403*u**8 + 182328*u**7 - 475521*u**6 + 848960*u**5 - 1047129*u**4 + 877932*u**3 - 472797*u**2 + 143370*u - 17496",
]
R4_HALF_TH = [sp.sympify(x) for x in R4_HALF_STRS]
R4_MHALF_TH = [sp.sympify(x) for x in R4_MHALF_STRS]

L_CY_TH = [
    6 * u * (6 * u**6 - 69 * u**5 + 293 * u**4 - 605 * u**3 + 639 * u**2 - 324 * u + 54),
    4 * u * (24 * u**6 - 300 * u**5 + 1381 * u**4 - 3100 * u**3 + 3609 * u**2 - 2079 * u + 432),
    u * (88 * u**6 - 1246 * u**5 + 6461 * u**4 - 16322 * u**3 + 21648 * u**2 - 14436 * u + 3699),
    2 * u * (u - 1) * (2 * u - 3) * (8 * u**4 - 115 * u**3 + 533 * u**2 - 987 * u + 657),
    (u - 9) * (u - 4) * (u - 3) * (u - 1) ** 2 * (2 * u - 3) ** 2,
]
P7_u = 64 * u**7 - 842 * u**6 + 4384 * u**5 - 11948 * u**4 + 18232 * u**3 - 14933 * u**2 + 5751 * u - 1296
Q6_u = 24 * u**6 - 222 * u**5 + 798 * u**4 - 1487 * u**3 + 1566 * u**2 - 891 * u + 162
D_half = 75110668117 * (u - 1) ** 3 * (u + 9) ** 3 * P7_u
J_half_vec = [
    3981312 * u * (296 * u**14 - 10360 * u**13 + 154808 * u**12 - 1304834 * u**11 + 7248037 * u**10 - 27580697 * u**9 + 64913136 * u**8 - 49215909 * u**7 - 243442854 * u**6 + 1083213972 * u**5 - 2406241971 * u**4 + 3452648976 * u**3 - 3036500784 * u**2 + 1199245824 * u + 45349632) / D_half,
    -1990656 * u * (888 * u**14 - 30488 * u**13 + 465016 * u**12 - 4154360 * u**11 + 24138113 * u**10 - 91982641 * u**9 + 206039456 * u**8 - 125993340 * u**7 - 688256217 * u**6 + 2193993081 * u**5 - 2855767104 * u**4 + 1610216172 * u**3 - 133914384 * u**2 - 124711488 * u + 45349632) / D_half,
    1990656 * u * (u - 4) * (u - 3) * (296 * u**12 - 7696 * u**11 + 87320 * u**10 - 549950 * u**9 + 1790947 * u**8 - 1002170 * u**7 - 13188396 * u**6 + 43133166 * u**5 - 37862775 * u**4 - 52152498 * u**3 + 123839604 * u**2 - 63615456 * u - 3779136) / D_half,
    995328 * (2072 * u**15 - 71928 * u**14 + 1078176 * u**13 - 8942788 * u**12 + 42587415 * u**11 - 90854991 * u**10 - 185885749 * u**9 + 2038509261 * u**8 - 7152815595 * u**7 + 14360140287 * u**6 - 17645788683 * u**5 + 12501616383 * u**4 - 1951495092 * u**3 - 8080737552 * u**2 + 10985948352 * u - 4897760256) / D_half,
    -2985984 * (u - 4) * (u - 3) * (296 * u**13 - 7696 * u**12 + 78192 * u**11 - 325264 * u**10 - 452107 * u**9 + 11441790 * u**8 - 56431939 * u**7 + 142477328 * u**6 - 190912401 * u**5 + 101774394 * u**4 + 29619999 * u**3 - 15536448 * u**2 - 75897648 * u + 68024448) / D_half,
    995328 * (u - 4) ** 2 * (u - 3) ** 2 * (u + 9) * (296 * u**10 - 7696 * u**9 + 85688 * u**8 - 533243 * u**7 + 2062297 * u**6 - 5262074 * u**5 + 9157008 * u**4 - 10587051 * u**3 + 6604983 * u**2 - 384912 * u - 944784) / D_half,
]
D_mhalf = 418711 * Q6_u
J_mhalf_vec = [
    6 * u**3 * (5 * u**9 - 150 * u**8 + 920 * u**7 + 4966 * u**6 - 70797 * u**5 + 309784 * u**4 - 695376 * u**3 + 903330 * u**2 - 714960 * u + 287712) / D_mhalf,
    6 * u**2 * (u - 9) * (10 * u**9 - 225 * u**8 + 1517 * u**7 - 5866 * u**6 + 21558 * u**5 - 74396 * u**4 + 179064 * u**3 - 269352 * u**2 + 237600 * u - 93312) / D_mhalf,
    6 * u**2 * (u - 9) * (u - 4) * (u - 3) * (5 * u**7 - 95 * u**6 + 573 * u**5 - 1856 * u**4 + 4247 * u**3 - 7284 * u**2 + 7812 * u - 3888) / D_mhalf,
    3 * u**2 * (u - 9) * (30 * u**9 - 700 * u**8 + 7308 * u**7 - 51993 * u**6 + 268657 * u**5 - 953691 * u**4 + 2230365 * u**3 - 3320856 * u**2 + 2891376 * u - 1119744) / D_mhalf,
    3 * u**2 * (u - 9) * (u - 4) * (u - 3) * (20 * u**7 - 400 * u**6 + 3276 * u**5 - 15731 * u**4 + 48874 * u**3 - 95403 * u**2 + 105264 * u - 50544) / D_mhalf,
    3 * u**2 * (u - 9) * (u - 4) ** 2 * (u - 3) ** 2 * (10 * u**5 - 150 * u**4 + 834 * u**3 - 2365 * u**2 + 3507 * u - 2106) / D_mhalf,
]
D_mhalf_num = [
    2 * u * (8 * u**6 - 114 * u**5 + 628 * u**4 - 1755 * u**3 + 2661 * u**2 - 2115 * u + 675),
    4 * u * (10 * u**6 - 155 * u**5 + 943 * u**4 - 2941 * u**3 + 4933 * u**2 - 4236 * u + 1422),
    2 * (u - 1) * (16 * u**6 - 266 * u**5 + 1626 * u**4 - 4799 * u**3 + 6963 * u**2 - 4167 * u + 243),
    4 * (u - 9) * (u - 3) * (u - 1) ** 2 * (2 * u - 3) * (u**2 - 6 * u + 11),
]
W_mhalf = -9 * u**2 * (u - 4) * (2 * u - 3) ** 2
D_half_num = [
    -96 * u * (150*u**10 - 6920*u**9 + 103737*u**8 - 751071*u**7 + 2993843*u**6 - 6840435*u**5 + 8834025*u**4 - 5971527*u**3 + 1751679*u**2 - 359883*u + 205578),
    -48 * u * (700*u**10 - 33310*u**9 + 523150*u**8 - 3988323*u**7 + 16835944*u**6 - 41084617*u**5 + 57436694*u**4 - 43169673*u**3 + 15217668*u**2 - 3675213*u + 1729188),
    -48 * (u - 1) * (500*u**10 - 24600*u**9 + 400832*u**8 - 3129608*u**7 + 13230171*u**6 - 31030727*u**5 + 38371038*u**4 - 21160854*u**3 + 3718467*u**2 - 2195019*u + 157464),
    -48 * (u - 9) * (u - 3) * (u - 1) ** 2 * (2 * u - 3) * (50*u**6 - 1990*u**5 + 18693*u**4 - 65987*u**3 + 74785*u**2 + 13113*u + 13284),
]
W_half = 5 * 2025 * u**2 * (u - 4) ** 2 * (2 * u - 3) ** 2
M0_A = np.array([[1, 0, 0, 0], [3, 1, 0, 0], [12, 8, 1, 0], [-14, -12, -3, 1]], dtype=np.int64)
M1_A = np.array([[-1, 0, -1, -1], [0, 1, 0, 1], [0, 0, 1, 0], [0, 0, 0, -1]], dtype=np.int64)
M3_A = np.array([[1, 0, 2, 4], [0, 1, 1, 2], [0, 0, 1, 0], [0, 0, 0, 1]], dtype=np.int64)
M4_A = np.array([[9, -8, 8, 8], [8, -7, 8, 8], [8, -8, 9, 8], [-8, 8, -8, -7]], dtype=np.int64)
M9_A = np.array([[5, -4, 2, 1], [8, -7, 4, 2], [16, -16, 9, 4], [-16, 16, -8, -3]], dtype=np.int64)

Rplus, Rminus, CY = R4_HALF_TH, R4_MHALF_TH, L_CY_TH


def poly(v):
    return sp.Poly(v, u, domain=sp.QQ)


def theta(v):
    return v.diff() * poly(u)


def compose(a, b, w=1):
    """Polynomial coefficients of w^(ord a+1) times a o (b/w), Euler basis."""
    a, b, w = list(map(poly, a)), list(map(poly, b)), poly(w)
    out = [poly(0)] * (len(a)+len(b)-1)
    for i, ai in enumerate(a):
        for j, v in enumerate(b):
            out[j] += ai * v * w**(len(a)-1-i)
        nxt = [poly(0)] * (len(b)+1)
        for j, v in enumerate(b):
            nxt[j] += theta(v)*w - (i+1)*theta(w)*v
            nxt[j+1] += v*w
        b = nxt
    return out


def right_factor(a, b):
    """Exact pseudo-division in QQ[u]<theta>."""
    a, b = list(map(poly,a)), list(map(poly,b))
    while len(a) >= len(b):
        j = len(a)-len(b)
        sub = compose([0]*j+[a[-1]], b)
        a = [b[-1]*ai-bi for ai, bi in zip(a,sub)]
        assert a[-1].is_zero
        a.pop()
    assert all(v.is_zero for v in a)


def derivative_coeffs(R):
    return [sp.expand(u**i * sum(stirling(j,i,kind=2)*R[j]
                               for j in range(i,len(R)))) for i in range(len(R))]


def indicial(R,c):
    if c == sp.oo:
        d = max(poly(v).degree() for v in R)
        h = sum(poly(v).nth(d)*(-x)**j for j,v in enumerate(R))
    else:
        v = [poly(q).shift(c) for q in derivative_coeffs(R)]
        t = min(d[0]-i for i,p in enumerate(v) for d in p.as_dict())
        h = sum(p.nth(i+t)*sp.ff(x,i) for i,p in enumerate(v) if i+t>=0)
    return sp.Poly(h,x).monic().as_expr()


def check_half():
    assert sp.expand(Rplus[4]-(u-9)*(u-4)*(u-3)*(u-1)**2*(u+9)**3*P7_u)==0
    assert sp.expand(Rminus[4]-(u-9)*(u-4)*(u-3)*(u-1)**2*Q6_u)==0
    for val, R in [(sp.Rational(-1,2),Rminus),(sp.Rational(1,2),Rplus)]:
        L = [v.subs(k,val) for v in L_U]
        H = [poly(v) for v in R] if val<0 else compose(R,[-u,u+9])
        right_factor(L,H)
        h = [v.as_expr() for v in H]
        assert all(v.subs(u,0)!=0 for v in [L[-1],h[-1]])
        assert sp.cancel(indicial(L,0)/indicial(h,0))==(
            sp.expand((x+1)*(x-2)) if val<0 else x+1)
        c=[sp.Integer(1),4*val**2/9,val**2*(8*val**2-4*val+5)/81]
        for n in range(3):
            assert sum(c[n-d]*(n-d)**j*p.nth(d)
                       for j,p in enumerate(H) for d in range(n+1))==0
    for val, v in [(1,u+9), (3,19*u**3+243*u**2+459*u+459),
                   (5,171*u**5+4475*u**4+24600*u**3+45000*u**2+36675*u+13203)]:
        L=[poly(w.subs(k,sp.Rational(val,2))) for w in L_U]
        total,v=poly(0),poly(v)
        for p in L:
            total += p*v
            v = theta(v)
        assert total.is_zero
    print("Exact right factors and the first three coefficient conditions verified.")


def check_symplectic(R,J,d,target):
    # Work after clearing both denominators throughout, with no sampling of u.
    H=sp.zeros(4,4)
    for i in range(3):
        H[i,i+1]=R[4]
    for i in range(4):
        H[3,i]=-R[i]
    V=sp.zeros(4,4)
    for (i,j),v in zip(combinations(range(4),2),J):
        V[i,j]=sp.cancel(v*d)
        V[j,i]=-V[i,j]
    assert all(poly(q).is_zero for q in
               u*R[4]*(d*V.diff(u)-d.diff(u)*V)+d*(H.T*V+V*H))
    pf=V[0,1]*V[2,3]-V[0,2]*V[1,3]+V[0,3]*V[1,2]
    assert sp.cancel(pf/d**2-target)==0
    if R==Rminus:
        T=sp.Matrix(4,4,lambda i,m: stirling(i,m,kind=2)*u**m if m<=i else 0)
        cols=(T.T*V*T)[:,3]
        P0=5*u**7-95*u**6+573*u**5-1856*u**4+4247*u**3-7284*u**2+7812*u-3888
        P1=15*u**7-310*u**6+2640*u**5-12867*u**4+39472*u**3-75219*u**2+81045*u-37908
        P2=10*u**5-150*u**4+834*u**3-2365*u**2+3507*u-2106
        for val,exp in zip(cols,[-2*u*P0,-2*u**2*P1,-u**3*(u-4)*(u-3)*P2,0]):
            assert sp.cancel(-sp.Rational(418711,7776)*val/(u**4*R[4]*d)
                             -exp/(2592*(u-1)**2*Q6_u**2))==0


def check_cy():
    h=sp.Rational(1,2)
    for R,rows in [
        (CY,[(0,0,0,0),(0,h,h,1),(0,1,1,2),(0,1,1,2),(0,1,1,2),(1,1,3,3)]),
        (Rminus,[(-2,-2,0,0),(0,1,3*h,7*h),(0,0,1,2),(-3,0,1,2),(0,1,2,2),(1,1,3,3)]),
        (Rplus,[(-2,-2,0,2),(0,1,5*h,11*h),(0,0,1,2),(-4,0,1,2),(0,1,2,3),(-2,-1,0,2)])]:
        for c,roots in zip([0,1,3,4,9,sp.oo],rows):
            assert indicial(R,c)==sp.expand(sp.prod(x-t for t in roots))
    assert indicial(CY,3*h)==sp.expand(x*(x-1)*(x-3)*(x-4))
    D=derivative_coeffs(CY)
    assert all(D[3].subs(u,c)==0 for c in (1,3*h))
    f=1/(u*(2*u-3)**3)
    a=[sp.cancel(f*q) for q in D]
    for i in range(5):
        assert sp.cancel(a[i]-sum((-1)**j*comb(j,i)*sp.diff(a[j],u,j-i)
                                  for j in range(i,5)))==0
    Y=972*(2*u-3)/((u-1)**2*(u-3)*(u-4)*(u-9))
    assert sp.cancel(2*u*CY[4]*Y.diff(u)+CY[3]*Y)==0
    right_factor(compose(Rminus,D_mhalf_num,W_mhalf), CY)
    right_factor(compose(Rplus,D_half_num,W_half), CY)
    check_symplectic(Rplus,J_half_vec,D_half,
        sp.Rational(3509912102460456960,5641612464982120325689)*u**2*(u-4)**7*(u-3)**3/((u-1)**3*(u+9)**3*P7_u))
    check_symplectic(Rminus,J_mhalf_vec,D_mhalf,
        -sp.Rational(39366,175318901521)*u**4*(u-9)*(u-4)**6*(u-3)**3/Q6_u)
    print("Indicial data, both alternating forms, self-adjointness and both maps verified exactly.")

def check_irreducibility():
    """Rational solutions on the exterior powers of CY, by exact modular ranks."""
    p=10007
    assert sp.isprime(p)
    d=(u-1)**6*(2*u-3)**6*(u-3)**2*(u-4)**2*(u-9)**2
    degree=sp.degree(d,u)
    assert degree==18
    pole=sp.cancel(CY[-1]*u*d.diff(u)/d)
    def coeff(t):
        f=poly(t)
        assert f.degree()<=7
        return np.array([int(f.nth(i))%p for i in range(8)],dtype=np.int64)
    pc=list(map(coeff,CY))
    for r,expected in [(1,76),(2,113),(3,76)]:
        indices=list(combinations(range(4),r))
        n=len(indices)
        # Rows of a theta jet matrix for the r-th exterior power.
        B=np.zeros((8,n,n),dtype=np.int64)
        for row,idx in enumerate(indices):
            for pos,j in enumerate(idx):
                for q in ([j+1] if j<3 else range(4)):
                    new=list(idx)
                    new[pos]=q
                    if len(set(new))!=r:
                        continue
                    col=indices.index(tuple(sorted(new)))
                    sg=(-1)**abs(pos-sorted(new).index(q))
                    B[:,row,col]+=sg*(pc[4] if j<3 else -pc[q])
        T=np.zeros((degree+8,n,degree+1,n),dtype=np.int64)
        for j in range(degree+1):
            T[j:j+8,:,j,:]=-B+(j*pc[4]-coeff(pole))[:,None,None]*np.eye(n,dtype=np.int64)
        T=T.reshape((degree+8)*n,(degree+1)*n)%p
        rank=0
        for j in range(T.shape[1]):
            ids=np.flatnonzero(T[rank:,j])
            if not len(ids):
                continue
            i=rank+ids[0]
            T[[i,rank]]=T[[rank,i]]
            T[rank]=T[rank]*pow(int(T[rank,j]),-1,p)%p
            T[rank+1:]=(T[rank+1:]-T[rank+1:,j,None]*T[rank])%p
            rank+=1
        print("Exterior degree",r,"rank mod 10007",rank,"of",T.shape[1])
        assert rank==expected

def check_matrices():
    """Claims about the five displayed integer matrices considered as input."""
    gen=[sp.Matrix(t) for t in (M0_A,M1_A,M3_A,M4_A,M9_A)]
    pairing=sp.Matrix([[0,0,0,1],[0,0,1,0],[0,-1,0,0],[-1,0,0,0]])
    assert all(g.T*pairing*g==pairing for g in gen)
    tail=sp.prod(gen).inv()-sp.eye(4)
    assert tail**2==sp.zeros(4)
    assert [abs(d) for d in smith_normal_form(tail).diagonal()]==[1,3,0,0]
    assert all((t-sp.eye(4))**2==sp.zeros(4) and (t-sp.eye(4)).rank()==1 for t in gen[2:])
    assert gen[1]**2==sp.eye(4)+sp.Matrix(4,4,lambda i,j: 2*int(i==0 and j==3))
    # Exact stabilization of the lattice generated by all words.
    def flatten(t):
        return t.reshape(16,1)
    words=flatten(sp.eye(4))
    while True:
        extra=[flatten(w.reshape(4,4)*g) for w in words.columnspace() for g in gen]
        expanded=hermite_normal_form(sp.Matrix.hstack(words,*extra))
        if words==expanded:
            break
        words=expanded
    assert abs(words.det())==2**30
    for p,expected in [(2,16),(3,51840)]:
        ident=np.eye(4,dtype=np.uint8)
        steps=[np.array(g,dtype=np.int64)%p for g in gen]
        steps=[g.astype(np.uint8) for g in steps]
        seen={ident.tobytes()}
        todo=deque([ident])
        while todo:
            M=todo.popleft()
            for g in steps:
                N=(M@g)%p  # each intermediate <= 16
                key=N.tobytes()
                if key not in seen:
                    seen.add(key)
                    todo.append(N)
        assert len(seen)==expected
    # Exact descent through all invariant index-two sublattices.
    unit=sp.eye(4)
    queue=deque([unit])
    seen={tuple(unit)}
    principal=0
    while queue:
        B=queue.popleft()
        form=B.T*pairing*B
        norm=gcd(*map(int,form))
        principal+=int((form/norm).det()==1)
        actions=[B.inv()*g*B for g in gen]
        assert all(t.is_Integer for a in actions for t in a)
        for w in product([0,1],repeat=4):
            if not any(w):
                continue
            if not all(all(t%2==0 for t in sp.Matrix([w])*(g-unit)) for g in actions):
                continue
            j=w.index(1)
            H=sp.eye(4)
            for l in range(4):
                H[j,l]=w[l]+int(l==j)
            C=hermite_normal_form(B*H)
            C=C/gcd(*map(int,C))
            if tuple(C) not in seen:
                seen.add(tuple(C))
                queue.append(C)
    assert len(seen)==64 and principal==6
    print("Displayed matrices: ring index, Smith factors, finite images and 64 lattices (6 unimodular).")


def check_series():
    """Exact mirror coefficients via Lagrange inversion. No integer fitting."""
    N=30
    def co(v):
        p=poly(v)
        return [Fraction(p.nth(j)) for j in range(N+1)]
    def mul(a,b):
        return [sum(a[j]*b[i-j] for j in range(i+1)) for i in range(N+1)]
    def div(a,b):
        c=[]
        for i in range(N+1):
            c.append((a[i]-sum(c[j]*b[i-j] for j in range(i)))/b[0])
        return c
    ops=[co(t) for t in CY]
    def L(d,n):
        return sum(t[d]*n**j for j,t in enumerate(ops))
    def P(d,n):
        return sum(t[d]*j*n**(j-1) for j,t in enumerate(ops) if j)
    f=[Fraction(1)]
    g=[Fraction(0)]
    for i in range(1,N+1):
        f.append(-sum(L(i-j,j)*f[j] for j in range(i))/L(0,i))
        g.append(-(sum(L(i-j,j)*g[j] for j in range(i))+
                   sum(P(i-j,j)*f[j] for j in range(i+1)))/L(0,i))
    assert f[:4]==[1,Fraction(1,3),Fraction(1,6),Fraction(25,243)]
    R=div(g,f)
    assert R[1]==Fraction(4,9)
    h=[Fraction(1)]+[j*R[j] for j in range(1,N+1)]
    Y=div(co(972*(2*u-3)),co((u-1)**2*(u-3)*(u-4)*(u-9)))
    K=div(Y,mul(mul(f,f),mul(h,mul(h,h))))
    lambert=[Fraction(0)]
    for n in range(1,N+1):
        # c(t)=exp(-n R(t))
        c=[Fraction(1)]
        for i in range(1,n):
            c.append(-n*sum(c[i-j]*j*R[j] for j in range(1,i+1))/i)
        v=36**n*sum(i*K[i]*c[n-i] for i in range(1,n+1))/(n*K[0])
        lambert.append((v-sum(d**3*lambert[d] for d in range(1,n) if n%d==0))/n**3)
    assert lambert[1:13]==[1,-2,Fraction(260,9),18,150,Fraction(-3686,3),-5482,34892,
                            Fraction(1576681,9),3033990,-880355,Fraction(-8966830,9)]
    assert lcm(*(v.denominator for v in lambert))==9
    assert all(n%3==0 or v.denominator==1 for n,v in enumerate(lambert))
    print("Exact Lambert coefficients through degree 30:",*[str(c) for c in lambert[1:]])


def check_octic():
    e0,e1,e2,e3=sp.symbols("e0 e1 e2 e3")
    D=e1**2*e2**2-4*e0*e2**3-4*e1**3*e3-27*e0**2*e3**2+18*e0*e1*e2*e3
    A=3*e0-2*e1+e2
    B=3*e3-2*u*e2+u**2*e1
    Q=D*e0*e3*A*B
    old=(e0,e1,e2,e3)
    new=(e3,u*e2,u**2*e1,u**3*e0)
    assert sp.expand(Q.xreplace(dict(zip(old,new)))-u**12*Q)==0
    for uv,pt in [(4,(0,1,2,0)),(9,(1,-3,-9,27)),(3,(1,6,9,0)),(3,(0,1,2,1))]:
        vals=dict(zip(old,pt))
        vals[u]=uv
        assert sum(t.subs(vals)==0 for t in (D,e0,e3,A,B))>=3
        assert all(t.subs(vals)==0 for t in sp.hessian(Q,old))
    print("Octic identity and degenerate quadratic parts at the four indicated points.")


if __name__=="__main__":
    check_half()
    check_cy()
    check_irreducibility()
    check_matrices()
    check_series()
    check_octic()
