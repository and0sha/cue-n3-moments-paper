# A scalar Bernstein relation for the three-angle Weyl integral

[Lean proof](../Cue/ShiftIdentity.lean) · [Integer certificate](certificate.json) · [Statement of the continuation](../Cue/Bernstein.lean)

The recurrence below is specific to this integral. It gives the meromorphic continuation needed for the weak equation in Theorem 3.1. It does not require a resolution of singularities. It leaves open the sharp pole restrictions from the paper.

## Angular identity

Put $t=\log u=-\log s$ and $\theta=\partial_t$. Write $W_k(t)$ for `WeakShift.raw k t`, the unnormalized integral of `ZeroLocus.weight`. The entries of [shift_down.json](../../data/shift_down.json) are $D_-$ followed by $B_0,\ldots,B_5$. Let

$$
c(k)=-4k^2(2k+7),\quad
m(k)=(k+2)(2k-1)(k-1)(k-2)(k-3),\quad D_-=c(k)u^2d(k,u).
$$

For $\Re(k-1)>3$, [Lowering.shift](../Cue/Lowering.lean) gives

$$
9m(k)D_-W_{k-1}=m(k)\sum_{i=0}^{5} B_i(k,u)\theta^i W_k.
$$

[DownField](../Cue/DownField.lean) and [DownFlux](../Cue/DownFlux.lean) implement the angular divergence and integration on the torus. The proof treats the zeros of the integrand before integration. [WeakShift](../Cue/WeakShift.lean) transfers the derivatives to the test. The factor $d$ may vanish in the interval, so direct division by $D_-$ would leave a gap.

## Elimination on the test side

Let $L_{k-1}=\sum_{i=0}^6 P_i(k-1,u)\theta^i$ be the operator from [operator_L_u.txt](../../data/operator_L_u.txt). Write $d=(u-1)A_5$ and take $r=(u-1)^3 A_5^6$. The formal transpose here uses $dt$. By the product rule,

$$
L_{k-1}^{t}(rh)=\sum_{j=0}^{6} C_j\theta^j h,\qquad
C_j=\sum_{i=j}^{6}(-1)^i\binom{i}{j}\theta^{i-j}\big(P_i(k-1,u)r\big).
$$

The checked polynomial identities are

$$
C_j=d Q_j\quad(1\le j\le6),\qquad C_0 Y+d Z=b(k),\qquad b(5)\ne0.
$$

Set $Q_0=0$ and substitute $h=Y\psi$. This gives the pointwise identity used by `ShiftIdentity.eliminate`,

$$
b\psi=L_{k-1}^t(rY\psi)+d\,H_k\psi,\qquad
H_k\psi=Z\psi-\sum_{j=1}^6 Q_j\theta^j(Y\psi).
$$

In the pairing against $W_{k-1}$ the transpose term integrates to zero by the already proved ODE. Apply the angular identity to $u^{-2}H_k\psi$. Only $u^2>0$ has been divided out. In particular, no test has been required to vanish at $u=1$.

## Reconstructing the certificate

The JSON list is $[d,r,b,Y,Z,Q_1,\ldots,Q_6]$. Entry `[j][i]` of each matrix is the integer coefficient of $u^jk^i$. To find the certificate, compute the six columns $C_0u^j\bmod d$, $0\le j<6$, in the basis $1,u,\ldots,u^5$ over $\mathbb Q(k)$. Solve the resulting system with right hand side $(1,0,\ldots,0)^t$ and clear denominators. The primitive solution gives $Y/b$ up to common scaling. Compute $Z=(b-C_0Y)/d$ and $Q_j=C_j/d$ by exact polynomial division. The supplied $b$ has degree 150. No minimality is needed.

The optional [reconstruction script](generate.py) uses SymPy 1.12. Running `python lean/descent/generate.py` from the repository root rebuilds the witness and compares all 11 blocks without changing any files. Use `--output FILE` to write a new copy. The search algorithm is outside the trusted computation. [DualPoly](../Cue/DualPoly.lean) and [DescentData](../Cue/DescentData.lean) compute the columns from the operator, verify the factorization of $D_-$ and all seven identities, and check nonvanishing at 5. The proof constructs $b$ using only the $k$ powers in its block. A different polynomial witness would work if it satisfied the same checks.

## Continuing the physical pairing

For $0<l\le r_0$, use the interval $[-\log r_0,-\log l]$. Let $A_f(k)=\int W_k(t)f(k,t)\,dt$. [WeylSub.pairing](../Cue/WeylSub.lean) proves equality with the original $ds$ pairing for the input

$$
f(k,t)=-\frac{e^{-2kt-t}}{6(2\pi)^3}\,\phi(e^{-t}).
$$

The minus sign is part of the convention for $W_k$. For $f$ smooth in $t$, entire in the parameter with the regularity specified in [ShiftTests](../Cue/ShiftTests.lean), and vanishing near both endpoints, define

$$
(Sf)(k,t)=m(k)\sum_{i=0}^5(-1)^i\theta^i
\big[B_i(k,u)u^{-2}H_k(f(k-1,\cdot))\big]\!(t),
\qquad \beta(k)=9m(k)c(k)b(k).
$$

The class of tests is stable under $S$. The preceding identities give $\beta(k)A_f(k-1)=A_{Sf}(k)$. [Glue](../Cue/Glue.lean) first extends this equality by holomorphy to $\Re k>1$. For each $n\ge0$ on $\Re z+n>0$ the continuation satisfies the following identity of meromorphic germs

$$
\left(\prod_{i=1}^n\beta(z+i)\right)\langle M_z,\phi\rangle=A_{S^nf}(z+n).
$$

The right hand side is holomorphic. [Distribution](../Cue/Distribution.lean) proves linearity and a uniform bound by finitely many derivatives of $\phi$ on $[l,r_0]$ for $z$ in a compact subset of this half-plane. [HalfLine](../Cue/HalfLine.lean) checks that different enclosing intervals yield the same germ and the same holomorphic numerator. A zero of the displayed product is only a candidate singularity. The weak homogeneous equation holds on the leading coefficient after removing any excess clearing power. The finite part at a pole requires a separate argument.
