"""Finite Taylor continuation of the Frobenius basis (5.8).
Upper paths, counterclockwise loops. No interval error bounds.
"""
import numpy as np
import mpmath as mp
from math import comb
mp.mp.dps=64
ONE=mp.mpf(1)
def times(x,y):
 c=[mp.mpf(0)]*4
 for i in range(4):
    for j in range(4-i):
        c[i+j]+=x[i]*y[j]
 return c
def inverse(x):
 y=[ONE/x[0]]
 for i in range(1,4):y.append(-y[0]*sum(x[j]*y[i-j] for j in range(1,i+1)))
 return y
def power(x,n):
 v=[ONE,0,0,0]
 for _ in range(n):v=times(v,x)
 return v
def eval_L(n,d):
 return [sum(comb(i,k)*int(L[i,d])*mp.mpf(n)**(i-k) for i in range(k,5)) for k in range(4)]
def sumvec(x,y):return [a+b for a,b in zip(x,y)]
# L_i(u)*theta^i in increasing powers
L=np.zeros((5,8),dtype=np.int64)
L[0]=6*np.array([0,54,-324,639,-605,293,-69,6])
L[1]=4*np.array([0,432,-2079,3609,-3100,1381,-300,24])
L[2]=[0,3699,-14436,21648,-16322,6461,-1246,88]
L[3]=2*np.convolve(np.convolve([0,-1,1],[-3,2]),[657,-987,533,-115,8])
L[4]=np.convolve(np.convolve(np.convolve([-9,1],[-4,1]),[-3,1]),np.convolve([1,-2,1],[9,-12,4]))
def frob(x):
 base=mp.log(x/36)
 s=[ONE,base,base**2/2,base**3/6]
 c=[s]
 jets=[[mp.mpf(0)]*4 for _ in range(4)]
 for n in range(205):
    if n:
        rhs=[0]*4
        for d in range(1,min(7,n)+1):rhs=sumvec(rhs,times(eval_L(n-d,d),c[n-d]))
        c.append([-v for v in times(rhs,inverse(eval_L(n,0)))])
    v=[val*x**n for val in c[n]]
    for j in range(4):
        jets[j]=sumvec(jets[j],v);v=times(v,[(n-j)/x,ONE/x,0,0])
 t=2j*mp.pi
 G=mp.matrix([[1,0,0,0],[0,3/t,0,0],[-ONE/3,0,24/t**2,0],[-80*mp.zeta(3)/t**3,-1/t,0,-72/t**3]])
 return mp.matrix(jets)*G.T
D=np.zeros((5,12),dtype=np.int64)
S=[[1],[0,1],[0,1,1],[0,1,3,1],[0,1,7,6,1]]
for i in range(5):
    for j in range(i+1):D[j,j:8+j]+=S[i][j]*L[i]
def step(F,x,h):
 # y^(j)(x+t)*D_j(x+t)=0
 co=[]
 for m in range(12):
    row=[]
    for j in range(5):
        d=m+j-4
        if d<0: row.append(0);continue
        row.append(sum(int(D[j,k])*comb(k,d)*x**(k-d) for k in range(d,8+j) if D[j,k]))
    co.append(row)
 # [t^n-4] gives sum_{m=0}^11 a_{n-m} [n-m]_j D_{j,m+j-4}
 a=[[F[j,k]/mp.factorial(j) for k in range(4)] for j in range(4)]
 for n in range(4,72):
    A=[mp.mpc(0)]*4
    for m in range(1,min(11,n)+1):
       v=n-m
       p=co[m]
       f=((((p[4]*(v-3)+p[3])*(v-2)+p[2])*(v-1)+p[1])*v+p[0])
       for k in range(4): A[k]+=f*a[n-m][k]
    w=-ONE/(co[0][4]*n*(n-1)*(n-2)*(n-3))
    a.append([w*z for z in A])
 G=mp.matrix(4)
 for k in range(4):
    s=t=v=w=mp.mpc(0)
    for row in a[::-1]: s,t,v,w=s*h+row[k],t*h+s,v*h+2*t,w*h+3*v
    G[0,k]=s;G[1,k]=t;G[2,k]=v;G[3,k]=w
 return G
poles=[0,1,1.5,3,4,9]
def go(F,x,y):
 while abs(y-x)>mp.mpf('1e-40'):
    h=y-x
    r=min(abs(x-p) for p in poles)*mp.mpf('0.38')
    if abs(h)>r:h=h*r/abs(h)
    F=step(F,x,h);x+=h
 return F
def loop(F,x,p,r):
 x0=p-r
 F=go(F,x,x0)
 U=mp.matrix(F)
 x=x0
 for d in (-1j,1,1j,-1):
    y=p+r*d
    U=go(U,x,y);x=y
 M=(F**(-1)*U).T
 N=mp.matrix([[mp.nint(M[i,j].real) for j in range(4)] for i in range(4)])
 expected={
     1:[[-1,0,-1,-1],[0,1,0,1],[0,0,1,0],[0,0,0,-1]],
     3:[[1,0,2,4],[0,1,1,2],[0,0,1,0],[0,0,0,1]],
     4:[[9,-8,8,8],[8,-7,8,8],[8,-8,9,8],[-8,8,-8,-7]],
     9:[[5,-4,2,1],[8,-7,4,2],[16,-16,9,4],[-16,16,-8,-3]]}
 assert N==mp.matrix(expected[p]) and mp.norm(M-N)<mp.mpf('2e-23')
 print('p',p,'error',mp.nstr(mp.norm(M-N),5),mp.nstr(N,6),flush=True)
 return F,x
x=ONE/2
U=frob(x)
U,x=loop(U,x,1,ONE/3)
for sign in (1,):
 print('side',sign,flush=True)
 F=mp.matrix(U);y=x
 for q in [1+sign*0.7j,1.5+sign*0.7j,2]:
    F=go(F,y,mp.mpc(q));y=mp.mpc(q)
 F,y=loop(F,y,3,ONE/2)
 for q in [3+sign*0.5j,3.5]:
    F=go(F,y,mp.mpc(q));y=mp.mpc(q)
 F,y=loop(F,y,4,ONE/2)
 for q in [4+sign*0.5j,4.5]:
    F=go(F,y,mp.mpc(q));y=mp.mpc(q)
 F,y=loop(F,y,9,2*ONE)
