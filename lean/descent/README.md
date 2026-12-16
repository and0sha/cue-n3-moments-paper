# Two scalar Bernstein relations for the three-angle Weyl integral

[Order-seven lowering](../Cue/SharpShift.lean) · [Integer witness](sharp.json) · [Pole bound](../Cue/SharpPoles.lean) · [Physical family](../Cue/Bernstein.lean)

The continuation uses the order-seven lowering below. A second construction with the adjoint equation is independently checked by [ShiftIdentity](../Cue/ShiftIdentity.lean). Both start from the same angular identity.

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

## Eliminating the radius polynomial at the same parameter

Let $P_i$ denote the coefficients of $L_k$ in [operator_L_u.txt](../../data/operator_L_u.txt). Extend $P_i$ and $B_i$ by zero outside their index ranges. Put $T_i=\theta P_i+P_{i-1}$, so $\sum_i T_i\theta^i=\theta\circ L_k$. The check in [SharpData](../Cue/SharpData.lean) uses the positive integer $C$ defined by `SharpData.scale` and the following eight identities in $\mathbb Z[k,u]$.

$$
\begin{aligned}
 b_*(k)&=-C(k+1)(k+2)(2k+3)(4k+13),\\
 b_*B_i&=F P_i+G T_i +d H_i,\qquad 0\le i\le7.
\end{aligned}
$$

For $\Re k>4$, $m(k)$ is nonzero. Apply the identities to $W_k$ and use $L_k W_k=0$ and its derivative. [SharpShift.seven](../Cue/SharpShift.lean) supplies the seventh derivative. The two sides of

$$
\beta(k) u^2W_{k-1}=\sum_{i=0}^7 H_i\theta^i W_k,\qquad
\beta(k)=9c(k)b_*(k)
$$

agree after multiplication by $d$. The polynomial $d(k,u)$ has constant term $144(k+2)(8k+13)$, nonzero in the starting half-plane. The analytic function $t\mapsto d(k,e^t)$ has isolated zeros. Equality away from those zeros extends by continuity, including at $u=1$.

The 11 matrices in [sharp.json](sharp.json) encode $F,G,H_0,\ldots,H_7$ and $(d-d(k,0))/u$. The row index is the degree in $u$ and the column index is the degree in $k$, starting at zero. Run `python lean/descent/sharp.py` from the repository root to reconstruct all blocks with SymPy 1.12. The [script](sharp.py) solves a coefficient system for the first column, then uses exact polynomial division in all eight columns. Lean checks the identities independently of this search.

## Independent elimination on the test side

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

## Reconstructing the adjoint certificate

The [adjoint JSON list](certificate.json) is $[d,r,b,Y,Z,Q_1,\ldots,Q_6]$. Entry `[j][i]` of each matrix is the integer coefficient of $u^jk^i$. To find the certificate, compute the six columns $C_0u^j\bmod d$, $0\le j<6$, in the basis $1,u,\ldots,u^5$ over $\mathbb Q(k)$. Solve the resulting system with right hand side $(1,0,\ldots,0)^t$ and clear denominators. The primitive solution gives $Y/b$ up to common scaling. Compute $Z=(b-C_0Y)/d$ and $Q_j=C_j/d$ by exact polynomial division. The supplied $b$ has degree 150. No minimality is needed.

The optional [reconstruction script](generate.py) uses SymPy 1.12. Running `python lean/descent/generate.py` from the repository root rebuilds the witness and compares all 11 blocks without changing any files. Use `--output FILE` to write a new copy. The search algorithm is outside the trusted computation. [DualPoly](../Cue/DualPoly.lean) and [DescentData](../Cue/DescentData.lean) compute the columns from the operator, verify the factorization of $D_-$ and all seven identities, and check nonvanishing at 5. The proof constructs $b$ using only the $k$ powers in its block. A different polynomial witness would work if it satisfied the same checks.

## Continuing the physical pairing with the order-seven lowering

For $0<l\le r_0$, use the interval $[-\log r_0,-\log l]$. Let $A_f(k)=\int W_k(t)f(k,t)\,dt$. [WeylSub.pairing](../Cue/WeylSub.lean) proves equality with the original $ds$ pairing for the input

$$
f(k,t)=-\frac{e^{-2kt-t}}{6(2\pi)^3}\,\phi(e^{-t}).
$$

The minus sign is part of the convention for $W_k$. For $f$ smooth in $t$, entire in the parameter with the regularity specified in [ShiftTests](../Cue/ShiftTests.lean), and vanishing near both endpoints, define

$$
(Sf)(k,t)=\sum_{i=0}^7(-1)^i\theta^i
\big[H_i(k,u)u^{-2}f(k-1,t)\big],
\qquad \beta(k)=576Ck^2(k+1)(k+2)(k+3/2)(k+7/2)(k+13/4).
$$

[SharpRec](../Cue/SharpRec.lean) proves that $S$ preserves the test class. Integration by parts gives $\beta(k)A_f(k-1)=A_{Sf}(k)$. [Glue](../Cue/Glue.lean) first extends this equality by holomorphy to $\Re k>1$. For each $n\ge0$ on $\Re z+n>0$ the continuation satisfies the following identity of meromorphic germs

$$
\left(\prod_{i=1}^n\beta(z+i)\right)\langle M_z,\phi\rangle=A_{S^nf}(z+n).
$$

The right hand side is holomorphic. [Distribution](../Cue/Distribution.lean) proves linearity and a uniform bound by finitely many derivatives of $\phi$ on $[l,r_0]$ for $z$ in a compact subset of this half-plane. [HalfLine](../Cue/HalfLine.lean) checks that different enclosing intervals yield the same germ and the same holomorphic numerator. A zero of the displayed product is only a candidate singularity. The weak homogeneous equation holds on the leading coefficient after removing any excess clearing power. The finite part at a pole requires a separate argument.

## Pole location and order

In [SharpPoles](../Cue/SharpPoles.lean) write $D_j(z)=\prod_{i=1}^n(z+i+j/4)$. Up to the nonzero constant $(576C)^n$, the clearing factor is

$$
(D_0 D_{14} D_{13})(D_0 D_6)D_4 D_8.
$$

Each $D_j$ has only simple zeros. Different offsets in one group have distinct residues modulo four and therefore cannot vanish together. Each group contributes at most one to the order. The argument constructs an analytic multiplier near any $a$ which takes the full clearing factor to $(z-a)^4$. Comparison with the minimal regularization gives $m\le4$ for the common pole order, uniformly in the test. Any pole lies at $-1-j/4$ for a nonnegative integer $j$. Further cancellations are possible.
