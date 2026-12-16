# Lean 4 certificates for CUE, N = 3

[По-русски](README.ru.md) · [Paper](../paper/main.pdf) · [Theorem statements and verification log](verification.txt)

This is a **partial formalization** of Theorem 3.1 and the Mellin calculation of (4.5). The input to the moment analysis is the Weyl eigenangle integral. The formalization starts with the product defining $\Lambda_3$, differentiates it, and integrates its norm power with the Vandermonde density. Identifying this angular integral with a matrix Haar expectation requires the Weyl integration formula, which is outside this project.

## Results for (3.2)

| Region | Conclusion for the Weyl moment | Lean declaration |
| --- | --- | --- |
| $s>1$, every $k\in\mathbb C$ | Convergence and both classical ODEs | [`Cue.Results.eq32` and `exterior`](Cue/Results.lean) |
| $s>0$, $\Re k>3$ or $k\in\mathbb N_0$ | Same conclusions, including both critical radii | [`Cue.Results.converges` and `eq32`](Cue/Results.lean) |
| $s>0$, $\Re k>0$ | Weak equation across both critical radii with measure $ds$ | [`Cue.Lebesgue.weak_ds`](Cue/Lebesgue.lean) |
| $s>0$, every $k\in\mathbb C$ | Meromorphic continuation on tests, weak equation as a meromorphic germ, at regular parameters and on the leading polar coefficient | [`Cue.Bernstein.weyl` and `leading`](Cue/Bernstein.lean) |

All four rows derive the analytic properties needed for their stated conclusions. The [physical integral](Cue/Physical.lean) is defined with normalization $1/(6(2\pi)^3)$ and argument $\sqrt s$. Convergence is proved separately since Lean's Bochner integral is total. In the classical theorem $t=\log u=-\log s$. Differentiation with respect to the log coordinate realizes the Euler derivatives, and the theorem includes sixth-order smoothness in both coordinates.

* [ZeroLocus](Cue/ZeroLocus.lean), [Velocity](Cue/Velocity.lean) and [TorusIntegral](Cue/TorusIntegral.lean) handle zeros, the moving torus and differentiation under the integral.
* [FieldBridge](Cue/FieldBridge.lean) and [Stokes](Cue/Stokes.lean) convert the polynomial identity into an angular divergence with zero integral. [EulerJet](Cue/EulerJet.lean) identifies the integrated derivatives. [RemoveFactor](Cue/RemoveFactor.lean) treats $u=5$ and $k=4$ by continuity.
* [Equation](Cue/Equation.lean), [Exterior](Cue/Exterior.lean) and [Integer](Cue/Integer.lean) extend the identity in the regions above. [LogGauge](Cue/LogGauge.lean) and [WeakGauge](Cue/WeakGauge.lean) transport the two equations. For $ds$ the transpose of $s\,d/ds$ is $\phi\mapsto -(s\phi)'$. Tests on $[l,r]\subset(0,\infty)$ are smooth and vanish near both endpoints.

[LogPeriod](Cue/LogPeriod.lean) treats the second equation of (3.2) in $t=\log u$ with measure $dt=du/u$ and the $9^{-k}$ normalization. `LogPeriod.weyl` proves agreement with `Haar.moment` for $\Re k>0$ and the weak equation as a germ and at regular parameters. `LogPeriod.leading` proves the equation on the leading coefficient after minimal regularization. Both coordinate versions use the same shift and their respective integral normalizations.

### Continuation of the original integral

[Bernstein](Cue/Bernstein.lean) constructs a family of linear functionals. The conclusion `Continuation.Extends` gives equality with the normalized physical Weyl integral against every test with measure $ds$ for $\Re k>0$. No continuation is assumed in `Bernstein.weyl`. This is a proof specific to $N=3$ using a shift in the exponent. The general Bernstein–Gel'fand theorem on complex powers is outside the project.

1. [WeylSub](Cue/WeylSub.lean) changes the physical pairing to $A_f(k)$ in the log variable. The input test contains the Jacobian, normalization and parameter-dependent exponential.
2. [Lowering](Cue/Lowering.lean) proves the angular lowering identity for $\Re(k-1)>3$ by integrating the divergence. [WeakShift](Cue/WeakShift.lean) transfers derivatives to the test. The multiplier of the lower moment vanishes at $u=1$.
3. [ShiftIdentity](Cue/ShiftIdentity.lean) eliminates the radius factor with the adjoint ODE at $k-1$ and a [polynomial Bézout identity](descent/README.md). This yields $\beta(k)A_f(k-1)=A_{Sf}(k)$ with $\beta(5)\ne0$. The operator $S$ preserves the test class. [Glue](Cue/Glue.lean) extends the identity to $\Re k>1$ and glues the continuations.
4. On $\Re z+n>0$ one has the following identity of meromorphic germs

$$
\left(\prod_{i=1}^n\beta(z+i)\right)\langle M_z,\phi\rangle=A_{S^nf}(z+n).
$$

The same denominator works for every test. [Distribution](Cue/Distribution.lean) proves that the numerator is holomorphic, linear in $\phi$, and bounded on each compact parameter set by $C\max_{j\le N}\sup_{s\in[l,r]}|\phi^{(j)}(s)|$. [HalfLine](Cue/HalfLine.lean) proves uniqueness of the germ and independence of the enclosing interval for compactly supported tests. The holomorphic numerators for the same $n$ agree even at denominator zeros.

[TestFamily](Cue/TestFamily.lean) and [Continuation](Cue/Continuation.lean) justify the parameter-dependent transpose. [ExactPole](Cue/ExactPole.lean) removes any excess clearing powers. For a pole of exact common order $m>0$, the leading coefficient is nonzero on some test and satisfies the homogeneous equation. [Laurent](Cue/Laurent.lean) describes the correction for the finite part.

**Limits of the proof.** Product zeros give a candidate set only. Rationality, location in $(-\infty,-1]$ and order at most four for the physical poles remain open. [Resolved](Cue/Resolved.lean) proves these restrictions for a separate model with separated variables. Ordinary convergence and holomorphy on the full half-plane $\Re k>-1$, full classical interior regularity away from the critical point and the germ at zero also remain open.

## Mellin derivation of (4.5)

### Local coordinates and uniform estimates

[Charts](Cue/Charts.lean) proves the angular substitution and $\tau=4h/(1-\sigma h)^2$ with leading factor $4^w$. For a pair collision, [PairChart](Cue/PairChart.lean) extracts $\sigma b+q+iz$ from the factored derivative with error at most $C(K)T^2$ when $K\ge1$, $K|1-e^{i\gamma}|\ge2$, $b+q+|z|\le T$ and $KT\le1$. [PairWeight](Cue/PairWeight.lean) and [PairScaled](Cue/PairScaled.lean) prove the two-branch density identity with its Jacobian, smooth extension for fixed separated third angle and the boundary value $d+\sigma y+iv$ of the scaled factor.

For the triple collision, [CayleyWeyl](Cue/CayleyWeyl.lean) and [TripleCone](Cue/TripleCone.lean) give the exact change of variables in the derivative. In the local box of [ConeBounds](Cue/ConeBounds.lean), the transformed factor has modulus at least $\rho/4$ for $\rho\ge4q$. On the minus side [ConeInner](Cue/ConeInner.lean) proves uniqueness of the simple zero in the inner half-disk and a derivative bound $>3$. [ConeMajorant](Cue/ConeMajorant.lean) recenters this zero to obtain an integrable majorant.

**Inner region.** Fix $k,w$ in the common strip below and a continuous cutoff of modulus at most one supported on the half-disk of radius 4 in the integration domain. [ConeAmplitude](Cue/ConeAmplitude.lean) gives a uniform $L^1$ bound for the moving kernel $K_q$. For a smooth amplitude $G(q,a,v,z)$ and its Taylor polynomial in $q$ at zero the result for all sufficiently small $q>0$, $|a|\le1/48$ and $0\le v\le2$ is

$$
\int_{y>0,\ t\in\mathbb R}|K_q(z)(G-T_{N-1}G)(q,a,v,z)|\,dz\le Cq^N,\qquad z=(y,t).
$$

When $G(0,a,v,z)$ is independent of $z$, the integral tends to the frozen amplitude times the cut-off $c=6$ model along paths approaching either face $a=0$ or $v=0$, including the corner. The higher-order bound concerns Taylor subtraction of the amplitude. The kernel in the coefficient integrals still varies with $q$.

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

**Exact remaining hypotheses.** [`Connection.Profiles.ratios`](Cue/Connection.lean) applies for $\Re k>-1$ given two expansions with shared smooth profiles, nonzero endpoint data and a Mellin representation on an open patch with a meromorphic remainder regular at the three specified points. [`Strip.connection`](Cue/Strip.lean) starts with the cutoff of the physical Weyl integral and unevaluated half-plane integrals in the common strip. Its two `LocalFormula` inputs require the expansions and this chart decomposition. They do not specify any residues. In this negative strip the convergence of the interior angular integral is itself still open in Lean, so the equality to the totalized integral alone is insufficient. It remains to assemble the charts with cutoffs and the regular region, verify the amplitude conditions, control the higher inner terms including the moving kernel, identify the Frobenius series, prove the endpoint normalizations and extend the comparison beyond the strip. Resonant limits are outside these statements.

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
PASS: 664 kernel checks, 93 checks allowing native evaluation.
```

The [audit](audit/Audit.lean) checks transitive axiom dependencies of 757 named declarations, including supporting lemmas. It compares the nine embedded strings, including the [descent certificate](descent/certificate.json), with the files on disk and displays key statements and hypotheses. Rebuild from a fresh checkout after input changes.

The 664 declarations use at most `propext`, `Classical.choice` and `Quot.sound`. The other 93 allow `Lean.ofReduceBool` and `Lean.trustCompiler` for eight `native_decide` computations in [Certificates](Cue/Certificates.lean), one each in [FieldAlgebra](Cue/FieldAlgebra.lean), [DownField](Cue/DownField.lean) and [Lowering](Cue/Lowering.lean), and four in [DescentData](Cue/DescentData.lean). This second group includes the ODEs. The Mellin comparisons belong to the first group. The audit rejects other axioms, including `sorryAx`. The counts include lemmas and conditional implications. See the [verification log](verification.txt) for the exact statements.
