# Lean 4 certificates for CUE, N = 3

[По-русски](README.ru.md) · [Paper](../paper/main.pdf) · [Theorem statements and verification log](verification.txt)

This is a **partial formalization** of Theorem 3.1 and the Mellin calculation of (4.5). The input to the moment analysis is the Weyl eigenangle integral. The formalization starts with the product defining $\Lambda_3$, differentiates it, and integrates its norm power with the Vandermonde density. Identifying this angular integral with a matrix Haar expectation requires the Weyl integration formula, which is outside this project.

## Results for (3.2)

| Region | Conclusion for the Weyl moment | Lean declaration |
| --- | --- | --- |
| $s>1$, every $k\in\mathbb C$ | Convergence and both classical ODEs | [`Cue.Results.eq32` and `exterior`](Cue/Results.lean) |
| $s>0$, $\Re k>3$ or $k\in\mathbb N_0$ | Same conclusions, including both critical radii | [`Cue.Results.converges` and `eq32`](Cue/Results.lean) |
| $s>0$, $\Re k>-1$ | Absolute convergence in radius and angles on compact radial intervals, holomorphic pairings and weak equation for $ds$ | [`Cue.WeylStrip.physical`, `analytic_ds` and `eq32`](Cue/WeylStrip.lean) |
| $s>0$, every $k\in\mathbb C$ | Weak meromorphic equation, poles confined to $-1-j/4$ for integers $j\ge0$, order at most four, homogeneous equation for the leading term | [`Cue.Bernstein.weyl`, `grid` and `order_le_four`](Cue/Bernstein.lean) |

All four rows derive the analytic properties needed for their stated conclusions. The [physical integral](Cue/Physical.lean) is defined with normalization $1/(6(2\pi)^3)$ and argument $\sqrt s$. Convergence is proved separately since Lean's Bochner integral is total. In the classical theorem $t=\log u=-\log s$. Differentiation with respect to the log coordinate realizes the Euler derivatives, and the theorem includes sixth-order smoothness in both coordinates.

* [ZeroLocus](Cue/ZeroLocus.lean), [Velocity](Cue/Velocity.lean) and [TorusIntegral](Cue/TorusIntegral.lean) handle zeros, the moving torus and differentiation under the integral.
* [FieldBridge](Cue/FieldBridge.lean) and [Stokes](Cue/Stokes.lean) convert the polynomial identity into an angular divergence with zero integral. [EulerJet](Cue/EulerJet.lean) identifies the integrated derivatives. [RemoveFactor](Cue/RemoveFactor.lean) treats $u=5$ and $k=4$ by continuity.
* [Equation](Cue/Equation.lean), [Exterior](Cue/Exterior.lean) and [Integer](Cue/Integer.lean) extend the identity in the regions above. [LogGauge](Cue/LogGauge.lean) and [WeakGauge](Cue/WeakGauge.lean) transport the two equations. For $ds$ the transpose of $s\,d/ds$ is $\phi\mapsto -(s\phi)'$. Tests on $[l,r]\subset(0,\infty)$ are smooth and vanish near both endpoints.

[LogPeriod](Cue/LogPeriod.lean) treats the second equation of (3.2) in $t=\log u$ with measure $dt=du/u$ and the $9^{-k}$ normalization. `LogPeriod.weak_half_plane` and [`WeylBox.agreement`](Cue/WeylBox.lean) apply to the original period for $\Re k>-1$. The two coordinate versions use the same shift, have the same pole bounds and each satisfies its own leading-coefficient equation.

### Continuation of the original integral

[Bernstein](Cue/Bernstein.lean) constructs a family of linear functionals. The conclusion `Continuation.Extends` gives equality with the normalized physical Weyl integral against every test with measure $ds$ for $\Re k>0$. No continuation is assumed in `Bernstein.weyl`. This is a proof specific to $N=3$ using a shift in the exponent. The general Bernstein–Gel'fand theorem on complex powers is outside the project.

1. [WeylSub](Cue/WeylSub.lean) changes the physical pairing to $A_f(k)$ in the log variable. The input test contains the Jacobian, normalization and parameter-dependent exponential.
2. [Lowering](Cue/Lowering.lean) proves the angular lowering identity for $\Re(k-1)>3$ by integrating the divergence. [WeakShift](Cue/WeakShift.lean) transfers derivatives to the test. The multiplier of the lower moment vanishes at $u=1$.
3. [SharpShift](Cue/SharpShift.lean) uses $L_k$ and $\theta L_k$ to eliminate the radius factor, with [eight checked polynomial identities](descent/README.md). Equality extends across the isolated zeros by continuity. [SharpRec](Cue/SharpRec.lean) transposes the resulting order-seven operator. This gives $\beta(k)A_f(k-1)=A_{Sf}(k)$, where $S$ preserves the test class. [Glue](Cue/Glue.lean) extends the identity to $\Re k>1$ and glues the continuations.
4. On $\Re z+n>0$ one has the following identity of meromorphic germs

$$
\left(\prod_{i=1}^n\beta(z+i)\right)\langle M_z,\phi\rangle=A_{S^nf}(z+n).
$$

The same denominator works for every test. [Distribution](Cue/Distribution.lean) proves that the numerator is holomorphic, linear in $\phi$, and bounded on each compact parameter set by $C\max_{j\le N}\sup_{s\in[l,r]}|\phi^{(j)}(s)|$. [HalfLine](Cue/HalfLine.lean) proves uniqueness of the germ and independence of the enclosing interval for compactly supported tests. The holomorphic numerators for the same $n$ agree even at denominator zeros.

[TestFamily](Cue/TestFamily.lean) and [Continuation](Cue/Continuation.lean) justify the parameter-dependent transpose. [ExactPole](Cue/ExactPole.lean) removes any excess clearing powers. For a pole of exact common order $m>0$, the leading coefficient is nonzero on some test and satisfies the homogeneous equation. [Laurent](Cue/Laurent.lean) describes the correction for the finite part.

### Poles and the full half-plane of convergence

Up to a nonzero constant the new shift polynomial is
$$
k^2(k+1)(k+2)(k+3/2)(k+7/2)(k+13/4).
$$
[SharpPoles](Cue/SharpPoles.lean) groups the translated linear factors into four products, each with only simple zeros. This bounds the common order by four independently of the test and proves holomorphy on $\Re k>-1$. A point of the indicated grid can be removable. The argument does not determine the exact pole set.

[Landau](Cue/Landau.lean) recovers convergence from positivity. Write $P=\|A\|^2$, $V$ for the nonnegative density times a smooth test and $X=D-\log P\ge0$ with $D$ an upper bound for $\log P$. Put $W=e^{-X}V$. The Taylor coefficients of $\int W e^{zX}$ are the nonnegative moments $\int WX^n/n!$ on the unit disk. The identity with the regularized period at $k=1-z$, up to an exponential factor, gives radius at least two. Summation at real $0\le z<2$ yields the missing lower moments. [PairNextAE](Cue/PairNextAE.lean) proves the zero set is null by fixing the three angles and counting the roots in the radius.

[WeylBox](Cue/WeylBox.lean) takes a test equal to one on the interval of interest. [WeylStrip](Cue/WeylStrip.lean) uses Fubini and the full change of variables $s=e^{-t}$ to obtain absolute convergence and equality to the original $ds$ pairing. [WeylAE.almost](Cue/WeylAE.lean) gives angular convergence and holomorphy for all $\Re k>-1$ outside **one null set of radii**, by using countably many lower moments. This leaves the individual exceptional radii, the full classical interior statement and the germ at zero open.

## Mellin derivation of (4.5)

### Local coordinates and uniform estimates

[Charts](Cue/Charts.lean) proves the angular substitution and $\tau=4h/(1-\sigma h)^2$ with leading factor $4^w$. For a pair collision, [PairChart](Cue/PairChart.lean) extracts $\sigma b+q+iz$ from the factored derivative with error at most $C(K)T^2$ when $K\ge1$, $K|1-e^{i\gamma}|\ge2$, $b+q+|z|\le T$ and $KT\le1$. [PairWeight](Cue/PairWeight.lean) and [PairScaled](Cue/PairScaled.lean) prove the two-branch density identity with its Jacobian, smooth extension for fixed separated third angle and the boundary value $d+\sigma y+iv$ of the scaled factor.

For the triple collision, [CayleyWeyl](Cue/CayleyWeyl.lean) and [TripleCone](Cue/TripleCone.lean) give the exact change of variables in the derivative. In the local box of [ConeBounds](Cue/ConeBounds.lean), the transformed factor has modulus at least $\rho/4$ for $\rho\ge4q$. On the minus side [ConeInner](Cue/ConeInner.lean) proves uniqueness of the simple zero in the inner half-disk and a derivative bound $>3$. [ConeMajorant](Cue/ConeMajorant.lean) recenters this zero to obtain an integrable majorant.

**Inner region.** The inner kernel has a moving zero on the minus side. [InnerCenter](Cue/InnerCenter.lean) uses the inverse function theorem to locate it. A dilation fixes it, and [InnerFactor](Cue/InnerFactor.lean) separates a fixed singular factor from a smooth function of radius and direction. [InnerUniform.absolute](Cue/InnerUniform.lean) treats both signs. For a smooth localized envelope, any $N\ge0$, small $q>0$, $|a|\le1/48$, $0\le v\le2$, and $(k,w)$ in a compact subset of $\Re k>-1,\ \Re w>0$, the estimate is

$$
\left\|K_q^{\rm moved}-\sum_{j<N}q^j K_j\right\|_{L^1}\le Cq^N,\qquad
\left|I(q)-\sum_{j<N}q^j c_j\right|\le Cq^N.
$$

Here $I$ is the integral before dilation and $c_j$ are independent of $q$. The $L^1$ estimate uses the coordinates after dilation. [InnerAnalytic](Cue/InnerAnalytic.lean) proves holomorphy of the coefficients along holomorphic parameter curves for holomorphic envelopes. [InnerCorner](Cue/InnerCorner.lean) proves integrability and holomorphy after integrating the weighted remainder with $q=av$, $N\ge1$. [InnerCutoff](Cue/InnerCutoff.lean) supplies a smooth cutoff equal to one up to radius 3 and zero from 4 onwards. On $a=0$ or $v=0$, [InnerPartition](Cue/InnerPartition.lean) recombines the leading term with the complementary model integral to give the full $c=6$ value. [InnerTail](Cue/InnerTail.lean) continues this sum along parameter lines and verifies the reciprocal polar density.

**Separated pair.** For the minus sign near $(y,v)=(1,0)$, [PairNextPhysical](Cue/PairNextPhysical.lean) includes the two branches, the Jacobian and the leading chord weight. [PairNextExpansion](Cue/PairNextExpansion.lean) gives an arbitrary-order integrated expansion with uniform error at fixed $\Re k>-1$ and a fixed separated angle, for $w$ in a compact set. [PairNextAnalytic](Cue/PairNextAnalytic.lean) and [PairNextK](Cue/PairNextK.lean) show that the coefficients are entire in $w$ and the localized integral is separately holomorphic in $k,w$.

**Outer region.** Assume a jointly real-smooth amplitude, holomorphic in $w$ on a disk. For $d=w+2k+1\notin\mathbb Z$, [MixedTaylor](Cue/MixedTaylor.lean), [OuterFaces](Cue/OuterFaces.lean) and [OuterAsymptotic](Cue/OuterAsymptotic.lean) give the expansion of the integral over $Cq\le\rho\le\delta$ with weight $\rho^{d-1}$ and arguments $\rho,q/\rho$. For each $N$ this takes the form

$$
\sum_{j<n}A_jq^j+\sum_{i<m}B_iq^{d+i}+E,\qquad
|E|\le Mq^{N+\min(0,\Re d)}(1+|\log q|),\qquad m,n\ge N.
$$

The coefficients are holomorphic in $w$ on a smaller disk. The bound holds uniformly there and over compact sets of auxiliary parameters. After setting $q=av$, [OuterRemainder.integrated](Cue/OuterRemainder.lean) proves integrability of the full error with weight $a^{4k+8+w}\sqrt{v(2-v)}$ and local holomorphy of its integral in $w$ under the indicated size conditions. The truncation can depend on the center of the disk.

[ConeOuter](Cue/ConeOuter.lean) applies these results to the actual cone factor for a fixed direction $(u,t)$ on the semicircle. In `raw` the weight is $\rho^w |G_\sigma(a,v,\rho u,\rho t,av)|^{2k}$, with $G_\sigma$ from `TripleCone`. The module proves the scaling identity, the uniform expansion on the open corner and analyticity of the integrated error. Only the remaining smooth envelope, including cutoffs, must meet the regularity and support conditions. `valid_box` checks the support domain contains the whole box $|a|\le1/48$, $0\le v\le2$, $0\le\rho,\xi\le1/4$ for a unit direction with $u\ge0$. The estimate here may depend on that direction.

### Residue comparison

1. [Transverse](Cue/Transverse.lean) and [MellinTransform](Cue/MellinTransform.lean) prove absolute convergence and beta evaluation of the two half-plane integrals with integrand $y^{w-1}(v^2+c^2(1\pm y)^2)^k$, $y>0$, $v\in\mathbb R$, $c>0$. The common strip is $-1<\Re k<-1/2$, $0<\Re w<-2\Re k-1$. [`Models.continuation`](Cue/Models.lean) proves uniqueness of the meromorphic germ along the affine line from $(-3/4,1/4)$ to any target $(k,w)$. This is a one-variable continuation along each line.
2. [Endpoint](Cue/Endpoint.lean) constructs the continuation of $\int_0^1 x^{z-1}f(x)\,dx$ for smooth $f$ and computes the residue $f^{(n)}(0)/n!$ at $z=-n$. [Frobenius](Cue/Frobenius.lean) extracts the three singular coefficients of a given four-term smooth expansion at $w_4=-4k-9$, $w_3=-3k-5$, $w_2=-2k-5/2$. [Connection](Cue/Connection.lean) proves the factor $1/2$ from $2(w-w_3)$ and compares the residues by uniqueness.
3. [Chord](Cue/Chord.lean) recombines the two cutoff integrals. [Models](Cue/Models.lean) checks the exterior pair normalization and the ratios for the scaled models with $c=6,1$. [MellinGamma](Cue/MellinGamma.lean) supplies reflection and nonvanishing. The unscaled ratio uses the same nonzero endpoint on both sides.

For $4k,3k\notin\mathbb Z$, the resulting interior/exterior ratios in this order are

$$
1,\qquad 2\cos(\pi k),\qquad -\cot(\pi k).
$$

### What is still conditional

[WeylCutoff](Cue/WeylCutoff.lean) fixes a smooth cutoff $\chi(t)=1$ for $t\le1/4$, zero for $t\ge1/2$, and starts from $\chi(t)M_k(1\pm t)$. It proves integrability and Mellin convergence for $\Re w\ge1$. This region is to the right of the common model strip.

* **Residues.** `WeylCutoff.residues` requires a [`Patch`](Cue/WeylCutoff.lean) on each side with shared first amplitude $A$ and continuous even angular cutoff $\psi$. This means an identity with the three unevaluated models along samples accumulating from the left in the common strip, and a local description of the remainder by [finite subtractions](Cue/ResidueOuter.lean). The connected window is $\Re w>b$ with $b<\Re w_4$, omitting $w\in\mathbb Z$ and $w+2k+1\in\mathbb Z$. [ResidueSampled](Cue/ResidueSampled.lean) uses the nonzero radial residue to rule out the zero germ, obtains ordinary convergence at a left sample, and interpolates with the right point. This proves the comparison of residues without a Frobenius expansion or a separate convergence assumption.
* **Coefficients.** `WeylCutoff.ratios` also needs a finite approximation with error $O(t^{-b})$ on each side. Order seven suffices throughout the initial strip. The first amplitudes are equal even if zero. The first quotient requires $A\ne0$. Both scaled exterior coefficients are proved nonzero. [ResidueDirect.global_ratios](Cue/ResidueDirect.lean) continues the scaled ratios uniquely from accumulating parameter values. For identification with independently given coefficient functions, [ResidueSequence](Cue/ResidueSequence.lean) uses holomorphy of the six leading coefficients on the nonresonant domain.

Constructing the two `Patch` inputs from the Weyl integral remains open. This includes the global partition with all Jacobians, angular integration of the outer terms, continuation of the individual inner terms through $\Re w=0$ and the common unscaled amplitude. The finite physical estimates and nonvanishing of the first amplitude are also missing. No unconditional proof of (4.5) or resonant limits is claimed.

## Algebraic certificates

[Sparse](Cue/Sparse.lean) proves the calculator sound in `MvPolynomial (Fin 6) ℤ`. [Input](Cue/Input.lean) reads the two operators and six JSON files in [data](../data). [Certificates](Cue/Certificates.lean) and [Identity](Cue/Identity.lean) verify the polynomial divergence certificate, the leading coefficient, both shifts and the flat-period identity. [Gauge](Cue/Gauge.lean) also proves equivalence on analytic germs. The manuscript and data are unchanged from [f8d225f](https://github.com/and0sha/cue-n3-moments-paper/tree/f8d225fc687d0efdc2ffc0dac3e23162b6276ad2).

## Reproduce the checks

Use Elan with Lean 4.28.0. The [manifest](lake-manifest.json) pins Mathlib at `8f9d9cff6bd728b17a24e163c9402775d9e6a365`. Start in the repository root, keeping `lean/` and `data/` side by side.

```sh
cd lean
lake exe cache get
lake build
lake env lean audit/Audit.lean
```

The first setup needs access to dependencies. No Python or external algebra system is needed. Check the exit status of both the build and the audit. Expected summary follows.

```text
PASS: 915 kernel checks, 134 checks allowing native evaluation.
```

The [audit](audit/Audit.lean) checks transitive axiom dependencies of 1049 named declarations, including supporting lemmas. It compares the ten embedded strings, including the [adjoint](descent/certificate.json) and [order-seven](descent/sharp.json) witnesses, with the files on disk and displays key statements and hypotheses. Rebuild from a fresh checkout after input changes.

The 915 declarations use at most `propext`, `Classical.choice` and `Quot.sound`. The other 134 allow `Lean.ofReduceBool` and `Lean.trustCompiler` for eight `native_decide` computations in [Certificates](Cue/Certificates.lean), one each in [FieldAlgebra](Cue/FieldAlgebra.lean), [DownField](Cue/DownField.lean) and [Lowering](Cue/Lowering.lean), four in [DescentData](Cue/DescentData.lean) and three in [SharpData](Cue/SharpData.lean). This second group includes the ODEs and the results that use them, including the cutoff argument from the Weyl integral. The local moving-kernel estimates and the abstract Mellin comparisons use only the first group. The audit rejects other axioms, including `sorryAx`. The counts include lemmas and conditional implications. See the [verification log](verification.txt) for the exact statements.
