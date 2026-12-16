"""Integer powers through t^7 of rho(1-t), starting from (6.5).
K,E,Pi below are divided by pi/2. Expand in m=O(t^3). For Pi divide
sin^(2j) by (1-n sin^2) before integration. The residual Pi(n,0)
contributes only half-integer powers since 1/n=O(t).
"""
import sympy as S
r,x=S.symbols("r x")
m=(1-r)**3*(1+3*r)/(16*r**3)
n=(3*r+1)*(3*r**2-1)/(2*(r-1)*(2*r+1)**2)
K=1+m/4+9*m**2/64
E=1-m/4-3*m**2/64
Pi=-m/(2*n)-3*m**2/8*(1/n**2+1/(2*n))
ck=-(r-1)*(r+1)**5*(80*r**8 +24*r**7-116*r**6-20*r**5+66*r**4+4*r**3-15*r**2+1)/((2*r-1)**2*(2*r+1)**4*(3*r**2-1)**2)
ce=8*r**5*(r-1)*(r+1)*(88*r**6-102*r**4+45*r**2-7)/((2*r-1)**4*(2*r+1)**4*(3*r**2-1))
cp=-(r+1)**4*(448*r**14+320*r**12-1428*r**10+1324*r**8-606*r**6+153*r**4-20*r**2+1)/((2*r-1)**4*(2*r+1)**6*(3*r**2-1)**2)
num,den=S.fraction(S.cancel(ck*K+ce*E+cp*Pi))
j=S.Poly(num,r).shift(1).as_dict()
assert min(j)==(7,) and den.subs(r,1)!=0
value=-27*S.sqrt(3)/(8*S.pi)*j[(7,)]/den.subs(r,1)/(-2)**7
assert S.simplify(value+27*S.sqrt(3)/(256*S.pi))==0
print("Integer coefficients below order 7 vanish; [t^7]rho =",value)
