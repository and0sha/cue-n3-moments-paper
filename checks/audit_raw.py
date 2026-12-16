"""Cross-check (3.2) on the root space, with no use of E,H,F or the q recurrence.

Usage: python checks/audit_raw.py [path/to/data]. Requires python-flint >= 0.9.
"""
import ast
import json
import sys
from itertools import product
from math import prod, factorial
from pathlib import Path
from flint import fmpz_mpoly_ctx


def poly(expr, env):
    """Parse integer polynomials and SymPy's printed Add/Mul/Pow data."""
    def rec(node):
        if isinstance(node, ast.Name):
            return env[node.id]
        if isinstance(node, ast.Constant) and type(node.value) is int:
            return node.value
        if isinstance(node, ast.UnaryOp) and isinstance(node.op, ast.USub):
            return -rec(node.operand)
        if isinstance(node, ast.BinOp):
            p,q = rec(node.left),rec(node.right)
            if isinstance(node.op, ast.Add): return p+q
            if isinstance(node.op, ast.Sub): return p-q
            if isinstance(node.op, ast.Mult): return p*q
            if isinstance(node.op, ast.Pow): return p**q
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
            kind=node.func.id
            if kind=="Symbol":
                return env[node.args[0].value]
            args=[rec(x) for x in node.args]
            if kind=="Integer": return args[0]
            if kind=="Pow": return args[0]**args[1]
            if kind=="Add": return sum(args)
            if kind=="Mul": return prod(args)
        raise ValueError(str(node))
    return rec(ast.parse(expr.strip(), mode='eval').body)


def main(root):
    cx=fmpz_mpoly_ctx.get(('x','y','z','k','u'))
    x,y,z,k,u=cx.gens()
    roots=(x,y,z)
    one=cx.constant(1)
    e1=x+y+z
    e2=x*y+y*z+z*x
    e3=x*y*z
    D=((x-y)*(y-z)*(x-z))**2
    A=3-2*e1+e2
    B=3*e3-2*u*e2+u*u*e1
    cert=json.loads((root/'certificate.json').read_text(encoding='utf8'))
    monomials=[(i,e1**n1*e2**n2*e3**n3) for i,n in enumerate((4,4,3,3))
               for n0,n1,n2,n3 in product(range(n+1),repeat=4) if n0+n1+n2+n3==n]
    fields=[0]*4
    if cert["scale"]!=1 or len(cert['coefs'])!=len(cert['cols']):
        raise ValueError("invalid certificate")
    for col,table in zip(cert['cols'],cert['coefs']):
        i,M=monomials[col]
        fields[i]+=M*sum(c*k**v*u**w for v,row in enumerate(table)
                         for w,c in enumerate(row) if c)
    f,g,h,j=fields
    a=e3*f
    b=-e3*f+A*g+(-3*e1+4*e2-3*e3)*j
    c=A*h+(2*e1-2*e2)*j
    # With W = D A^k B^k e3^(-k-3) and V_i = H_i/B^5,
    # compute A e3 B^6 D times (div(V W)/W).
    lhs=0
    for i,r in enumerate(roots):
        H=a+b*r+c*r**2
        lhs+=A*B*e3*(H*D).derivative(i)
        lhs+=D*H*(k*e3*B*A.derivative(i)+(k-5)*e3*A*B.derivative(i)
                  -(k+3)*A*B*e3.derivative(i))
    print('Divergence monomials in x,y,z,k,u:',len(lhs),flush=True)
    # Obtain B^(6-k) u^m (d/du)^m B^k by formal Taylor expansion
    # of (B+(-2 e2+2u e1)t+e1 t^2)^k. No derivatives of p_j occur.
    P=[poly(line,{'k':k,'u':u}) for line in
         (root/'operator_L_u.txt').read_text(encoding='utf8').splitlines()[1::2]]
    if len(P)!=7: raise ValueError("operator order")
    S=[[0]*7 for _ in range(7)]
    S[0][0]=1
    for t in range(1,7):
        for m in range(1,t+1): S[t][m]=S[t-1][m-1]+m*S[t-1][m]
    Y=0
    for m in range(7):
        op=sum(S[t][m]*P[t] for t in range(m,7))
        for ell in range(m//2+1):
            coeff=factorial(m)//(factorial(ell)*factorial(m-2*ell))
            Y+=op*u**m*coeff*prod((k-i) for i in range(m-ell))*B**(6-m+ell)*(
                    2*u*e1-2*e2)**(m-2*ell)*e1**ell
    d=(u-5)**2*(k+1)*(k+2)*(k-2)*(k-3)*(k-4)
    rhs=d*A*e3*D*Y
    print('Operator monomials in x,y,z,k,u:',len(rhs))
    if lhs!=rhs: raise ArithmeticError('divergence residual')
    print('Direct divergence identity verified over ZZ[x,y,z,k,u].')
    # Check gauge by composing s->1/u and theta_s->2k-theta_u in Q.
    from math import comb
    Q=[poly(line.partition('=')[2],{'k':k,'s':u}) for line in
         (root/'operator_L_s.txt').read_text(encoding='utf8').splitlines()]
    if len(Q)!=7: raise ValueError('s order')
    for i,p in enumerate(P):
        g=sum(Q[t]*(-1)**i*comb(t,i)*(2*k)**(t-i) for t in range(i,7))
        if p!=cx.from_dict({(X,Y,Z,K,11-U):v for (X,Y,Z,K,U),v in g.terms()}):
            raise ArithmeticError('gauge residual')
    print('All seven gauge identities verified.')


if __name__=='__main__':
    main(Path(sys.argv[1]) if len(sys.argv)>1 else Path("data"))
