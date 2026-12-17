# Lean 4 certificates for CUE, N = 3

[Paper](../paper/main.pdf) · [Proof of Theorem 3.1](THEOREM31.md) · [Connection coefficients](ABSOLUTE.md) · [Verification log](verification.txt)

[Cue.Theorem31.complete](Cue/Theorem31.lean) proves all clauses of Theorem 3.1 for normalized Haar measure on $U(3)$. It takes no hypotheses. The project also proves the [absolute normalizations of the three exterior coefficients](ABSOLUTE.md) and the ratios in (4.5) throughout their nonresonant domains. The proofs use the existing native computations of polynomial identities as described [below](#reproduce-the-checks).

## Results for (3.2)

| Domain | Conclusion for the matrix Haar moment | Lean declaration |
| --- | --- | --- |
| $s>1$, every $k\in\mathbb C$ | Convergence and both classical equations | [HaarClassical.exterior](Cue/HaarClassical.lean) |
| $0<s<1$, $s\ne 1/9$, $\Re k>-1$ | Convergence, smoothness in $s$, analytic dependence of every radial derivative on $k$ and both classical equations | [HaarClassical.interior and smooth](Cue/HaarClassical.lean) |
| Same interior intervals, all complex parameters | Smooth meromorphic density, at most simple poles at negative integers, compatibility with the global distribution | [InteriorCertificate.expansion](Cue/InteriorCertificate.lean) |
| $s>0$, $\Re k>3$ or $k\in\mathbb N_0$ | Classical equations including $1/9$ and $1$ | [HaarClassical.walls](Cue/HaarClassical.lean) |
| Complex $s$ with $\lvert s\rvert<1/9$, $\Re k>-1$ | Joint holomorphy, equality with the moment for real $0\le s<1/9$, uniqueness and the complex Euler equation | [HaarClassical.germ](Cue/HaarClassical.lean) |
| $s>0$ and $u>0$, $\Re k>-1$ | Holomorphic distribution families represented by the physical integrals with measures $ds$ and $du$ | [Theorem31.physical](Cue/Theorem31.lean) |
| Both positive axes, every $k\in\mathbb C$ | Unique meromorphic continuation, the same pole order in both variables, at most four, possible poles on $-1-j/4$ for integers $j\ge 0$, both equations at regular parameters and for the nonzero leading distributions at poles | [DistributionBoth](Cue/DistributionBoth.lean) |

[MatrixWeyl.identity](Cue/MatrixWeyl.lean) identifies the matrix expectation with [Physical.original](Cue/Physical.lean), the angular integral with normalization $1/(6(2\pi)^3)$ and argument $\sqrt s$. Convergence is proved separately since Lean's Bochner integral is total. The final equations use iterates of $s\,d/ds$ and $u\,d/du$ directly. The [proof guide](THEOREM31.md) explains the argument in each region.

### The equation for large real part and the shift in the exponent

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

[WeylBox](Cue/WeylBox.lean) takes a test equal to one on the interval of interest. [WeylStrip](Cue/WeylStrip.lean) uses Fubini and the full change of variables $s=e^{-t}$ to obtain absolute convergence and equality to the original $ds$ pairing. [WeylAE.almost](Cue/WeylAE.lean) gives angular convergence and holomorphy for all $\Re k>-1$ outside **one null set of radii**, by using countably many lower moments. [HaarClassical.interior](Cue/HaarClassical.lean) removes the exceptional set on both interior intervals. [HaarClassical.germ](Cue/HaarClassical.lean) also covers the value at zero. The [distribution proof](THEOREM31.md#the-continued-distributions) turns the interval estimates into convergent Laurent series on the full positive axis.

## Absolute connection coefficients

For $3k,4k\notin\mathbb Z$, [AbsolutePhysical.characterize](Cue/AbsolutePhysical.lean) proves existence and uniqueness of the three exterior coefficients for the original Weyl integral. They equal (4.3), (4.4) and the beta product after (4.5). This conclusion and the [convergent exterior expansion](Cue/ExteriorFinal.lean) hold at every real part of $k$. For $\Re k>-1$ the [two-sided theorem](Cue/AbsoluteConnection.lean) substitutes all six constants.

The [proof guide](ABSOLUTE.md) gives the formulas and the derivation. [AbsoluteLeading](Cue/AbsoluteLeading.lean) proves locally uniform limits on the regions where each branch dominates, including resonances of other modes. [AbsolutePhysical.continuation](Cue/AbsolutePhysical.lean) gives the parameter orders and leading Laurent coefficients everywhere. At $k=-4,-5/2,-5/4$, [AbsoluteLog](Cue/AbsoluteLog.lean) and [AbsoluteDouble](Cue/AbsoluteDouble.lean) identify the leading logarithms of the moment and the corresponding double Mellin poles.

[ExteriorCertificate.unit_interval](Cue/ExteriorCertificate.lean) takes only a complex parameter $k$. Its conclusion includes the meromorphic continuation of the Mellin integral on $(0,1]$, [all principal parts](Cue/ExteriorPoles.lean), [bounds on the pole order](Cue/ExteriorMaximum.lean) and the parameter germs of the three coefficients. The theorem [ExteriorCertificate.formulas](Cue/ExteriorCertificate.lean) gives all three nonzero residues in the notation of the paper whenever $3k,4k\notin\mathbb Z$. Any upper limit $R>0$ works. At a collision one must distinguish the individual parameter germs from the merged pole of the transform. For example, [ExteriorMerged.residues](Cue/ExteriorMerged.lean) gives a simple pole at $w=4$ for $k=-13/4$. [AbsoluteFinite.all_three](Cue/AbsoluteFinite.lean) gives the finite terms of all three leading logarithmic transitions.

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

### The physical Mellin transform

Write $M_k(s)$ for `Physical.original k s` and $F_\pm(t)=\chi(t)M_k(1\pm t)$ for $t>0$. The [smooth cutoff](Cue/WeylCutoff.lean) is one up to $1/4$ and zero from $1/2$ onwards. In Lean `true` selects the interior and `false` the exterior.

* [MellinWall.full](Cue/MellinWall.lean) proves absolute convergence of $\int_0^\infty t^{w-1}F_\pm(t)\,dt$ for $\Re k>-1,\ \Re w>0$. The weak equation supplies a [recurrence](Cue/EdgeRec.lean) starting with integrals in $\Re w>1$. The [indicial polynomial](Cue/EdgeData.lean) yields meromorphic continuation in $w$ and excludes poles to the right of zero. [Positivity](Cue/MellinPositive.lean) recovers ordinary convergence for real parameters, then a comparison with the moment of order $\Re k$ handles complex $k$.
* [EdgeMellin.candidate](Cue/EdgeMellin.lean) restricts possible poles to $-n,w_4-n,w_3-n,w_2-n$ for integers $n\ge0$. The [general order bound](Cue/EdgeOrder.lean) is six. In the nonresonant [domain](Cue/ResidueParameter.lean) $\Re k>-1$, $4k,3k\notin\mathbb Z$, the bound is three on the first series and one on the [other three](Cue/EdgeSimple.lean). [EdgeSeries](Cue/EdgeSeries.lean) gives convergent integral formulas for all the shifted nonintegral residues and proves holomorphic dependence on $k$.
* [WallCut](Cue/WallCut.lean) partitions the angular cube. [WallMaps](Cue/WallMaps.lean) gives an almost everywhere identity with one Cayley triple chart, three equal pair charts including both branches of $Q=3t^2/2$, and a regular contribution. The Jacobians are included. [WallResidual.valid](Cue/WallResidual.lean) gives admissible cutoffs. In the common strip `WallMaps.agreement` identifies the discrepancy between the chart integrals and the models with the explicit meromorphic continuation `continued`.

### Continuation of the inner terms

For fixed $\Re k>-1$ and either sign, [IContGlobal.moving](Cue/IContGlobal.lean) continues the integral of the moving kernel with its radial cutoff and every expansion coefficient throughout the $w$ plane. Only simple poles at $0,-1,-2,\ldots$ are possible. For every $N$ the error is $O(q^N)$ uniformly in the chart parameters and on compact sets avoiding those points. The general version `global_expansion` uses a smooth supported envelope independent of $w$.

[IContClear](Cue/IContClear.lean) multiplies by $\prod_{j<m}(w+j)$ to obtain uniform estimates even on compact sets containing poles in $\Re w>-m$. For $q=av$ the weighted error is then integrated over $(a,v)\in(0,L)\times(0,2)$. Given any compact set, [IContResult.moving](Cue/IContResult.lean) permits an arbitrarily large sufficient subtraction order and all sufficiently small $L>0$. The integral converges absolutely and is holomorphic away from the possible poles. By `Result.zero` this integrated remainder contributes zero residue at the three nonresonant points $w_4,w_3,w_2$.

### Boundary asymptotics and the first coefficient

[WallBoundary](Cue/WallBoundary.lean) proves absolute convergence and holomorphy in $k$ at $s=1$ for $\Re k>-1$, the exterior limit and the equality of the two residues at $w=0$ with $M_k(1)$. The argument uses radial monotonicity of the squared modulus of the derivative, the simple pole bound at zero, Fatou's lemma and dominated convergence.

For $0<\alpha<\min(1,2(\Re k+1))$ the estimates are

$$
 M_k(1+t)-M_k(1)=O(t^\alpha),\qquad
 \int_0^h |M_k(1-t)-M_k(1)|\,dt=o(h^{1+\alpha}).
$$

[WallSharp](Cue/WallSharp.lean) also permits $\alpha=1$ for $\Re k>-1/2$. In that range [WallDerivative](Cue/WallDerivative.lean) proves $M_k(1+t)=M_k(1)+tC(k)+o(t)$ on the right and holomorphy of $C(k)$. For the [interior mean estimate](Cue/WallAverage.lean) compare $s=1-t$ with $s=1+4t$. The pole at zero cancels in the [difference of transforms](Cue/WallDifference.lean). For $-1<b<0$ the corresponding difference with cutoffs is nonnegative almost everywhere, so Landau's argument applies. [WallComplex](Cue/WallComplex.lean) transfers the estimate to complex parameters.

In a separate range $\Re k<-9/2$, [FirstAsymptotic.limit](Cue/FirstAsymptotic.lean) gives

$$
 \lim_{t\downarrow0} t^{-4k-9}M_k(1+t)=
 \frac{2^{-4k-9}}{6(2\pi)^3}\int_{\mathbb R^3}
 |e_2(1-iX)|^{2k}|\Delta(X)|^2\,dX.
$$

This first estimate is used at $k=-5$. [AbsoluteLeading.limit](Cue/AbsoluteLeading.lean) subsequently covers the full range $\Re k<-4$ for this branch. Dilating $\theta_j=(\sqrt{1+t}-1)X_j$ gives a [global majorant](Cue/FirstBound.lean) of order $(1+\|X\|)^{2\Re k+6}$. The limit is positive for real $k<-9/2$. At $k=-5$ an [Abelian limit](Cue/FirstAbel.lean) recovers it as $w\to11^+$. [FirstTransfer](Cue/FirstTransfer.lean) continues a finite recurrence first in $k$ for $\Re w>16$, then in $w$ for $k=-5$. [FirstNonzero](Cue/FirstNonzero.lean) uses 27 steps. At $w=w_4(k)$ the shifted integral has exponent $w_4(k)+26$ with real part greater than 15 throughout $-6<\Re k<0$. Its holomorphic numerator is nonzero at $k=-5$. Uniqueness of continuation now gives a nonzero meromorphic germ of the first exterior residue at every $\Re k>-1$ ([EdgeResonance.first_ne](Cue/EdgeResonance.lean)). This step alone permits isolated zeros.

### Pointwise Frobenius expansions on both sides

Take $\Re k>-1$ with $3k,4k\notin\mathbb Z$. Write $\sigma=-1$ for `true` and $\sigma=1$ for `false`. For the Weyl integral itself [OrdGlueFull.both](Cue/OrdGlueFull.lean) proves the following equality for $0<t\le 1/(2R)$.

$$
M_k(1+\sigma t)=f(\sigma t)+\sum_{j=2}^4 A_{\sigma,j}(k)\,t^{-w_j(k)}g_j(\sigma t),
\qquad g_j(0)=1.
$$

The $A_{\sigma,j}$ are the [residues of the cutoff moment](Cue/EdgeResidue.lean) at $w_j$. Both signs use the same four convergent series. Their coefficients have modulus at most $CR^n$ with $C\ge0$ and $R\ge1$ depending on $k$. Truncating each series to degrees below $N$ gives the following bound for every $N\ge0$ on both sides.

$$
|M_k(1+\sigma t)-M_{k,N}(1+\sigma t)|
\le 2C(Rt)^N\left(1+\sum_{j=2}^4 |A_{\sigma,j}(k)|\right).
$$

1. [OrdBoundary](Cue/OrdBoundary.lean) integrates by parts against $(u-l)^6(u-s)^5$. For $\Re k>3$ the result expresses $120(s-l)^6q_6(k,s)M_k(s)$ as an integral. [OrdIdentity](Cue/OrdIdentity.lean) continues the right hand side in $k$. [BasisLift](Cue/BasisLift.lean) uses positivity to recover the angular integral at each interior radius near one. [OrdGlueIntegrable.uniform](Cue/OrdGlueIntegrable.lean) gives a common neighborhood for each half-plane $\Re k\ge b>-1$. [OrdPoint.physical](Cue/OrdPoint.lean) gives the classical equation on both open intervals.
2. [JetFinal](Cue/JetFinal.lean) constructs the recurrence. [SeriesSolution](Cue/SeriesSolution.lean) proves convergence and normalized derivative limits. The [limiting Wronskian](Cue/BasisRoots.lean) reduces to a Vandermonde determinant for $0,1,2,-w_4,-w_3,-w_2$. Differentiating the Cramer identities and using the equation for the sixth derivative proves [constancy of the coordinates](Cue/BasisSpan.lean). [BasisMoment.expansion](Cue/BasisMoment.lean) discharges `EdgeProjection.Approx` at every order.
3. [SeriesMatch](Cue/SeriesMatch.lean) continues the first three ordinary residue identities in $k$. These suffice to [match the regular series](Cue/OrdGlue.lean). For every integer $n\ge0$ the difference $F_--(-1)^n F_+$ of cutoff transforms has a [removable singularity](Cue/OrdGlueFull.lean) at $-n$.

### Three nonintegral progressions

[PositiveGerm.germ](Cue/PositiveGerm.lean) proves nonvanishing of all three exterior amplitudes as analytic germs. At $k=-3/2$ a [pair of close angles](Cue/SeriesLower.lean) gives a lower bound $Ct^{-1/2}$. At $k=-3$ a [three-angle box](Cue/OrdGrowth.lean) gives $Ct^{-4}$ with another positive constant. A zero of the corresponding numerator after 27 shifts would imply integrability at the convergence threshold by [Landau positivity](Cue/PositivePole.lean), contradicting divergence of $\int_0^\epsilon dt/t$. This continuation step alone permits isolated zeros.

Write $N_{\sigma,j}$ for the [absolutely convergent integral](Cue/PrincipalFinal.lean) after $n+1$ shifts, with $n+\Re w_j>0$. Then $A_{-,j}/A_{+,j}=N_{-,j}/N_{+,j}$ as germs. The [common residue coefficients](Cue/SeriesLadder.lean) imply unconditional holomorphic extension across $w=w_j-m$ for every $m\ge0$ of the following combination.

$$
N_{+,j}F_- -(-1)^m N_{-,j}F_+ .
$$

For the physical transform minus the model and regular terms, [PrincipalCharts.regularized](Cue/PrincipalCharts.lean) isolates the only possible fraction $(A_{\sigma,j}-B_{\sigma,j})/(w-w_j)$ with prescribed model coefficient $B_{\sigma,j}$. Auxiliary cutoffs do not affect this principal part.

For $-1<\Re k<-1/2$, [PrincipalPair.cancelled](Cue/PrincipalPair.lean) proves cancellation at $w_2$ for the moving inner kernel with a complementary frozen tail and three pair models. [JetInnerSecond](Cue/JetInnerSecond.lean) bounds the cleared error by $Cav$ and $E(a,v)-2E(a,v/2)$ by $Cav^2$ on compact sets after sufficient subtraction. This yields [cancellation at $w_3$](Cue/PrincipalLocal.lean) for the moving inner kernel with the complementary frozen tail, using the actual angular cutoff. At $w_4$ the frozen scaled term is regular. [AbsoluteJoined.summed](Cue/AbsoluteJoined.lean) evaluates the residues of the sum of the actual charts. [AbsoluteLocal.all_windows](Cue/AbsoluteLocal.lean) proves the local comparison for all three windows. This argument does not evaluate every individual chart term separately.

### Three integral identities and equation (4.5)

[CompleteRatios.narrow](Cue/CompleteRatios.lean) proves absolute convergence of the [integrals](Cue/SeriesSamples.lean) for $n=6$ and the following equalities throughout $-1<\Re k<-3/4$ with $3k,4k\notin\mathbb Z$.

$$
N_{-,4}=N_{+,4},\qquad
N_{-,3}=2\cos(\pi k)N_{+,3},\qquad
N_{-,2}=-\cot(\pi k)N_{+,2}.
$$

`CompleteRatios.three` discharges `PrincipalRatios.Three`. The theorem `CompleteRatios.integrals` proves the identities at every common shift depth $n$ with $\Re w_f+n>0$ throughout the nonresonant domain $\Re k>-1$.

1. [StepFinal.recurrence](Cue/StepFinal.lean) derives the scalar recurrence in $k$ for the residues of both transforms. A [gamma factor](Cue/VerticalGamma.lean) makes the discrepancy $C_-^{(f)}-r_f C_+^{(f)}$ periodic with period one.
2. [CrossPair](Cue/CrossPair.lean), [CrossRadial](Cue/CrossRadial.lean) and [LastStrip](Cue/LastStrip.lean) handle pole collisions in $-1<\Re k\le0$. At $-1/4,-3/4$ the [interpolation](Cue/LastQuarter.lean) uses the pair identity. At $k=0$ [LastZero](Cue/LastZero.lean) subtracts the [fourth shifted radial term](Cue/StepFourth.lean) before applying the maximum principle on a fixed circle.
3. [Growth estimates](Cue/VerticalGrowth.lean) and [periodic uniqueness](Cue/VerticalExp.lean) make the normalized discrepancy constant. Its value at zero vanishes. For the exterior amplitudes [NoZeroFinal](Cue/NoZeroFinal.lean) applies the same argument with [trigonometric factors](Cue/NoZeroTrig.lean). A nonzero value at one point then forces a nonzero constant for each progression.

[UnitConnection.eq45](Cue/UnitConnection.lean) permits pointwise division at every nonresonant parameter. For $j\ge0$ the theorem `all_poles` proves regularity of $F_- - (-1)^j r_f F_+$ at $w_f-j$ and of $F_- - (-1)^j F_+$ at $-j$. The theorem `germs` gives the ratios on punctured neighborhoods throughout $\Re k>-1$, including at resonant centers. It makes no assertion of separate coefficient values at resonance.

[CompleteRatios.expansions](Cue/CompleteRatios.lean) gives [both pointwise formulas](Cue/StepExpansion.lean) with the same four series and error bounds at every order. [CompleteAbsolute.five](Cue/CompleteAbsolute.lean) proves `SeriesSamples.Five`, including the absolute normalizations. Its proof uses the integral and the shift identities above.

## Algebraic certificates

[Sparse](Cue/Sparse.lean) proves the calculator sound in `MvPolynomial (Fin 6) ℤ`. [Input](Cue/Input.lean) reads the two operators and six JSON files in [data](../data). [Certificates](Cue/Certificates.lean) and [Identity](Cue/Identity.lean) verify the polynomial divergence certificate, the leading coefficient, both shifts and the flat-period identity. [Gauge](Cue/Gauge.lean) also proves equivalence on analytic germs. The manuscript and data are unchanged from [f8d225f](https://github.com/and0sha/cue-n3-moments-paper/tree/f8d225fc687d0efdc2ffc0dac3e23162b6276ad2).

## Reproduce the checks

Use Elan with Lean 4.28.0. The [manifest](lake-manifest.json) pins Mathlib at `8f9d9cff6bd728b17a24e163c9402775d9e6a365`. Start in the repository root, keeping `lean/` and `data/` side by side. To build just the 175 modules needed by Theorem 3.1, use the [shorter procedure](THEOREM31.md#check-just-theorem-31). To check the entire project, run the following commands.

```sh
cd lean
lake exe cache get
lake build
lake env lean audit/Theorem31.lean
lake env lean audit/Audit.lean
lake env lean audit/Recheck.lean
```

The first setup needs access to dependencies. No Python or external algebra system is needed. Check that the build and both audits exit successfully. The [dedicated audit](audit/Theorem31.lean) checks the dependencies of `Cue.Theorem31.complete` in isolation. It verifies the embedded data, tests the two expanded statements for the interior and the origin and identifies the ten native checks reachable from this theorem. The full project audit ends its dependency check with the following summary.

```text
PASS: 2708 kernel checks, 764 checks allowing native evaluation.
```

The [audit](audit/Audit.lean) checks transitive axiom dependencies of 3472 named declarations, including supporting lemmas. It compares the ten embedded strings, including the [adjoint](descent/certificate.json) and [order-seven](descent/sharp.json) witnesses, with the files on disk and displays key statements and hypotheses. Rebuild from a fresh checkout after input changes.

A total of 2708 declarations use at most `propext`, `Classical.choice` and `Quot.sound`. The other 764 allow `Lean.ofReduceBool` and `Lean.trustCompiler` for eight `native_decide` computations in [Certificates](Cue/Certificates.lean), one each in [FieldAlgebra](Cue/FieldAlgebra.lean), [DownField](Cue/DownField.lean) and [Lowering](Cue/Lowering.lean), four in [DescentData](Cue/DescentData.lean), three in [SharpData](Cue/SharpData.lean) and one in [EdgeData](Cue/EdgeData.lean) for the indicial polynomial. [StepPoly](Cue/StepPoly.lean) uses two more and [StepSymbol](Cue/StepSymbol.lean) three. Theorem 3.1, the absolute normalizations and equation (4.5) depend on these computations. The matrix, interior, origin and distribution proofs introduce no further native computations. The local moving-kernel estimates and the abstract Mellin comparisons use only the first group. The audit rejects other axioms, including `sorryAx`. The counts include lemmas and conditional implications. See the [verification log](verification.txt) for the exact statements.

The optional [kernel recheck](audit/Recheck.lean) checks the stored body and declared type of every project theorem in the imported environment, including generated proofs. Its count differs from the named claims in the audit. Lean 4.28.0's `leanchecker --fresh` cannot resolve a compiled `native_decide` helper from `SharpData` in an empty environment here. The [targeted replay](THEOREM31.md#optional-replay-of-all-175-modules) checks the arithmetic modules and recompiles the native helpers before checking the rest of the theorem's import graph. It covers all 175 modules and retains the stated trust in native evaluation.

For a second optional check, run `lake env lean --run audit/Replay.lean`. [Replay](audit/Replay.lean) uses `LeanChecker.Replay` to replay the 547 modules without direct native checks in dependency order. The base environment of each group excludes all target modules. The nine modules with native checks are imported as needed. To reduce peak memory, launch a separate process per level by appending one integer from `0` to `8` to the command. Level `7` has no targets.
