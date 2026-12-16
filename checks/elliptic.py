"""Exact exterior formulas for negative integer k. No series fitting."""
from pathlib import Path
import sympy as S
import hashlib
if not __debug__:raise RuntimeError('Run without -O')
u,k,x=S.symbols('u k x')
source=(Path(__file__).resolve().parents[1]/'data/operator_L_u.txt').read_text()
assert hashlib.sha256(source.encode()).hexdigest()=='b7c814940f878a3dd3f8289eb221e88002670bb3ead397e5ffda184e0009220a'
L=[S.sympify(t) for t in source.splitlines()[1::2]]
den=(u-1)*(u-9)
a=-u*(u-3)/den
b=-2*u*(u-5)/den
# theta Phi = -3/4 Phi + g Psi. Psi uses E instead of K.
m=16*x**3/((1-x)**3*(1+3*x))
h=3*x/(4*(1-x))-3*x/(4*(1+3*x))
t=x*m.diff(x)/(4*m)
g=S.factor(t/(1-m))
assert S.cancel(h-t+S.Rational(3,4))==0
assert S.cancel(S.Rational(9,16)-g*t-(a-S.Rational(3,4)*b).subs(u,9*x*x))==0
assert S.cancel(-3*g/4+x*g.diff(x)/2+g*(h+t)-g*b.subs(u,9*x*x))==0
assert S.cancel((1+3*x)/(1+x)**3/g-S.Rational(4,3)*(1-9*x*x)/(1-x*x)**2)==0
def differentiate(row):
    f,g=row
    return [S.cancel(u*f.diff(u)+g*a),S.cancel(f+u*g.diff(u)+b*g)]
F={}
F[-3]=[81/((u-9)**2*(1-u)**3),108/((u-9)**2*(1-u)**3)]
F[-4]=[-3*(124*u**4-217*u**3+1017*u**2+729*u+2187)/((u-9)**4*(u-1)**7),
       -3*(157*u**3+63*u**2-189*u+6561)/((u-9)**4*(u-1)**6)]
F[-5]=[-9*(935*u**7+2920*u**6-39123*u**5+211308*u**4-419175*u**3+295488*u**2+2119203*u-236196)/(4*(u-9)**6*(u-1)**10),
       -9*(1151*u**7+6595*u**6-84303*u**5+506685*u**4-1560951*u**3+2677941*u**2+2308743*u-6436341)/(4*(u-9)**6*(u-1)**10)]
# Check the specialized sixth-order equation and all initial constraints.
phi=1+u/3+S.Rational(5,27)*u**2
assert S.series(den*u*(u*phi.diff(u)).diff(u)+2*u*(u-5)*u*phi.diff(u)+u*(u-3)*phi,u,0,3).removeO()==0
for K,row in F.items():
    rows=[row]
    for _ in range(6): rows.append(differentiate(rows[-1]))
    for j in range(2):
        assert S.cancel(sum(p.subs(k,K)*r[j] for p,r in zip(L,rows)))==0
    assert L[-1].subs({k:K,u:0})!=0
    c=1+S.Rational(4*K*K,9)*u+S.Rational(K*K*(8*K*K-4*K+5),81)*u**2
    assert S.series(row[0]*phi+row[1]*u*phi.diff(u)-c,u,0,3).removeO().expand()==0
    print('Exterior formula k =',K,'verified over QQ(u).')
v=[S.cancel(f*(1-u)**4) for f in F[-3]]
w=differentiate(v)
for A,B,C in zip(v,w,differentiate(w)):
    assert S.cancel(den*(C-B)+(u-1)*(5*u-9)*B+4*u**2*A)==0
for K,f in [(S.Rational(-9,2),(1-u)**-9),(S.Rational(-11,2),(61*u**2-12*u-27)/(1-u)**13)]:
    z=0
    for p in L:
        z+=p.subs(k,K)*f
        f=S.cancel(u*f.diff(u))
    assert S.cancel(z)==0
print('Heun reduction and two rational solutions verified.')
