# Absolute connection coefficients at $s=1$

[Paper](../paper/main.pdf) · [All Lean results](README.md) · [Verification log](verification.txt)

Let $M_k$ denote the normalized Weyl integral [Physical.original](Cue/Physical.lean) and set $t=s-1>0$. [MatrixWeyl.identity](Cue/MatrixWeyl.lean) identifies this integral with the matrix Haar expectation for the characteristic polynomial derivative. See the [proof of Theorem 3.1](THEOREM31.md) for the change of measure and the precise convergence results. For $3k,4k\notin\mathbb Z$ the exterior expansion is

$$
M_k(1+t)=f(t)+\sum_{j=2}^4 A_j(k)t^{-w_j(k)}y_j(t),
\qquad y_j(0)=1,
$$

where $w_4=-4k-9$, $w_3=-3k-5$, $w_2=-2k-5/2$. Powers of positive bases use the real logarithm. The exterior result has no lower bound on $\Re k$.

| Result | Lean declaration |
| --- | --- |
| Expressions in (4.3), (4.4) and the beta product after (4.5) | [Mellin.firstExterior](Cue/MellinFirst.lean), [AbsoluteSecond.secondExterior](Cue/AbsoluteSecond.lean), [CompleteAbsolute.thirdExterior](Cue/CompleteAbsolute.lean) |
| Existence and uniqueness of the three residues of the physical integral | [ExteriorFinal.mellin](Cue/ExteriorFinal.lean), [AbsolutePhysical.characterize](Cue/AbsolutePhysical.lean) |
| Convergent series, nonvanishing and all truncation orders | [ExteriorFinal.absolute](Cue/ExteriorFinal.lean) |
| Both sides for $\Re k>-1$, with all six constants | [AbsoluteConnection.both](Cue/AbsoluteConnection.lean) |
| Continuation in $k$ including resonant centers | [AbsolutePhysical.continuation](Cue/AbsolutePhysical.lean), [ExteriorLimits](Cue/ExteriorLimits.lean) |
| Leading limits in three open regions, including resonances | [AbsoluteLeading.limit and derivatives](Cue/AbsoluteLeading.lean) |
| Three logarithmic asymptotics and double poles | [AbsoluteLog.all_three](Cue/AbsoluteLog.lean), [AbsoluteDouble.all_three](Cue/AbsoluteDouble.lean) |
| Arbitrary $k\in\mathbb C$ and the original integral on $(0,R]$, $R>0$ | [ExteriorCertificate.all_three and unit_interval](Cue/ExteriorCertificate.lean) |
| Explicit nonzero residues when $3k,4k\notin\mathbb Z$ | [ExteriorCertificate.formulas](Cue/ExteriorCertificate.lean) |
| Full principal part at any point in $w$ and bounds on the pole order | [ExteriorPoles.principal](Cue/ExteriorPoles.lean), [ExteriorMaximum.order](Cue/ExteriorMaximum.lean) |
| Finite terms of the three logarithmic transitions and the meeting at $k=-13/4$ | [AbsoluteFinite.all_three](Cue/AbsoluteFinite.lean), [ExteriorMerged.residues](Cue/ExteriorMerged.lean) |

[ExteriorCertificate.unit_interval](Cue/ExteriorCertificate.lean) takes only $k\in\mathbb C$ as input. It distinguishes the principal part of the **whole** transform in $w$ from the behavior of each **individual** branch in the parameter $k$. When two exponents coincide, a single residue of the transform can contain both branches.

## Fixing the convention

The [definition of a coefficient](Cue/AbsolutePhysical.lean) asks for a meromorphic function $F$ and a real $b$ such that the integral

$$
F(w)=\int_0^\infty t^{w-1}\chi(t)M_k(1+t)\,dt
$$

converges and gives $F$ on $\Re w>b$, and $(w-w_j)F(w)$ extends holomorphically across $w_j$ with value $A_j$. The [cutoff χ](Cue/WeylCutoff.lean) is one near zero. The theorem `characterize` proves that this definition is equivalent to equality with the corresponding expression in the paper. Existence of the continuation is part of the conclusion.

We first work with the following equivalent expressions [AbsoluteForm.B](Cue/AbsoluteForm.lean).

$$
\begin{aligned}
B_4&=\frac{81\sqrt3}{512\pi}\left(\frac94\right)^k
\frac{\Gamma(-2k-9/2)\Gamma(-k-4)}
     {\Gamma(-k)^2\Gamma(-k-7/2)},\\
B_3&=\frac{27\sqrt3}{4\pi^{3/2}}18^k
\frac{\Gamma(-k-5/2)\Gamma(-3k-5)\Gamma(k+4)}
     {\Gamma(-k)^2\Gamma(-k-1)},\\
B_2&=\frac{32\sqrt6}{9\pi}16^k
\frac{\Gamma(k+5/2)\Gamma(-2k-5/2)}
     {\Gamma(-k)^2\Gamma(k+3)}.
\end{aligned}
$$

[AbsoluteFirst](Cue/AbsoluteFirst.lean) and [AbsoluteSecond](Cue/AbsoluteSecond.lean) recover the first two displayed formulas in the paper using gamma reflection, duplication and shifts. [AbsoluteModels](Cue/AbsoluteModels.lean) matches $B_3,B_2$ to the split Mellin models. In particular, [Mellin.pairExterior](Cue/MellinGamma.lean) gives

$$
B_2=\frac{(2/3)^{3/2}2^{2k+5}}{4\pi^3}
\mathrm B(k+5/2,1/2)\mathrm B(1/2,-k-1/2)\mathrm B(3/2,-2k-5/2).
$$

## Determining the constants

**1. Proportionality.** In the initial half-plane $\Re k>-1$ use [EdgeResidue.amplitude](Cue/EdgeResidue.lean) with sign `false` for the physical residues. The [shift equation](Cue/StepFinal.lean) becomes a periodicity relation with period one after multiplication by

$$
T_4=\frac{\cos(2\pi k)}{\sin(2\pi k)},\qquad
T_3=\frac{\cos(\pi k)\sin(3\pi k)}{\sin^3(\pi k)},\qquad
T_2=\frac{\cos(2\pi k)}{\sin^2(\pi k)}
$$

and the corresponding [gamma scale](Cue/VerticalGamma.lean). [NoZeroStrip.clears](Cue/NoZeroStrip.lean) removes the apparent singularities in the normalized functions. On $1\le\Re k\le 2$ with $|\Im k|\ge1$ they are bounded by $C(1+|\Im k|)^N e^{\pi|\Im k|}$. [Periodic uniqueness](Cue/VerticalExp.lean) and [NoZeroFinal.constant](Cue/NoZeroFinal.lean) imply constancy. The same multipliers applied to $B_j$ give explicit nonzero constants by [AbsoluteScale.normalized](Cue/AbsoluteScale.lean). For $j=3$ the proof uses [gamma triplication](Cue/AbsoluteThirds.lean) derived from the Bohr–Mollerup theorem. At this stage $A_j=d_jB_j$ for three unknown constants $d_j$.

**2. Clear the denominators.** Use $g=1/\Gamma$ to express $B_j=P_j/Q_j$ as a quotient of entire functions. The numerator $P_j$ includes the constant, the exponential and one factor of $g$ for each gamma factor in the denominator of $B_j$. The denominator $Q_j$ uses the gamma arguments from the numerator of $B_j$. Write $I_k$ for the [indicial polynomial](Cue/EdgeData.lean) and $N_n(k,w)$ for the [shifted integral](Cue/EdgeResidue.lean). The recurrence gives

$$
\left(\prod_{m=0}^n I_k(w+m)\right)F(w)=N_n(k,w).
$$

Remove the factor $w-w_j$ from the product before evaluating at $w_j$, and call the result $D_{j,n}$. [AbsoluteBridge.cleared](Cue/AbsoluteBridge.lean) continues
$N_{26}(k,w_j)Q_j(k)=D_{j,26}(k)d_jP_j(k)$ to $-6<\Re k<0$. The index $n=26$ means 27 shifts. Both products are holomorphic on that strip, including the collisions.

**3. Evaluate at $k=-5$.** [FirstAsymptotic.limit](Cue/FirstAsymptotic.lean) reduces this step to a limiting integral in three real variables. The [linear change of coordinates](Cue/AbsoluteLinear.lean) uses $(a+2u,a-u+\sqrt3v,a-u-\sqrt3v)$ and has Jacobian $6\sqrt3$. In polar coordinates $(u,v)=y(\cos\phi,\sin\phi)$ the squared Vandermonde is $108y^6\sin^2(3\phi)$. [Feynman parametrization](Cue/AbsoluteBlend.lean) and [integration](Cue/AbsoluteMix.lean) yield

$$
\int_{\mathbb R}\int_0^\infty
 \frac{y^7\,dy\,da}{[(1+(a+y)^2)(1+(a-y)^2)]^5}
 =\frac{315\pi}{524288}.
$$

Changing the scale from $\sqrt{s}-1$ to $s-1$ contributes $2^{11}$. Hence [AbsoluteAnchor.value](Cue/AbsoluteAnchor.lean) gives
$\lim_{t\downarrow0}t^{11}M_{-5}(1+t)=35\sqrt3/(124416\pi)$.
This equals $B_4(-5)$ and the cleared denominator is nonzero. Thus $d_4=1$.

**4. Use two collisions.** For each of the two colliding branches, $D_{j,26}$ and $Q_j$ contain the same factor $w_j-w_\ell$. The identity $g(x)=xg(x+1)$ exhibits this factor in $Q_j$. [AbsoluteMeet.remove](Cue/AbsoluteMeet.lean) cancels it before taking the limit. Both branches then give the same shifted integral and the same remaining indicial product, proved nonzero.

| $k$ | Meeting roots | Common limit of $(w_j-w_\ell)B_j$ |
| --- | --- | --- |
| $-4$ | $w_4=w_3=7$ | $5\sqrt3/(15552\pi)$ |
| $-5/2$ | $w_3=w_2=5/2$ | $\sqrt6/(216\pi^2)$ |

In each row $j$ denotes either branch and $\ell$ the other. [AbsoluteValues](Cue/AbsoluteValues.lean) checks these numbers. Their nonvanishing gives $d_4=d_3=d_2=1$ by [AbsoluteFix](Cue/AbsoluteFix.lean). The residues in $k$ have opposite signs because $w_j-w_\ell$ and $w_\ell-w_j$ have opposite slopes. [ExteriorCancellation](Cue/ExteriorCancellation.lean) proves regularity of the sum in each row.

## All complex parameters

On $b<\Re k<c$ with $b<-9/2$ and $c\ge0$, any $n>4(c-b)$ suffices. [FirstJoint.weighted](Cue/FirstJoint.lean) establishes absolute integrability and holomorphy along holomorphic parameter curves. [ExteriorTransfer](Cue/ExteriorTransfer.lean) continues two identities in $k$. The first holds far enough to the right in $w$, the second at each moving root after clearing denominators. [AbsolutePhysical.integral_formula](Cue/AbsolutePhysical.lean) works for every sufficiently large depth and proves that numerator and denominator are nonzero at nonresonant $k$.

For each such $k$, the [Frobenius basis](Cue/BasisModes.lean) applies to the exterior Weyl integral at any $\Re k$. After subtraction of the exact expansion, the cut-off difference vanishes near $t=0$, so its Mellin transform is entire. [ExteriorMellin](Cue/ExteriorMellin.lean) continues the physical integral from $\Re w>\max(0,\Re w_4,\Re w_3,\Re w_2)$. [ExteriorIdentification](Cue/ExteriorIdentification.lean) compares it with the cleared identity in $w$. Truncating each series to degrees below $N$ gives the [error bound](Cue/ExteriorSeries.lean) on $0<t\le1/(2R)$

$$
2C(Rt)^N\left(1+\sum_{j=2}^4 t^{-\Re w_j}|B_j(k)|\right).
$$

The constants $C,R$ may depend on $k$. For $\Re k>-1$, [AbsoluteConnection.both](Cue/AbsoluteConnection.lean) gives the same series on the two sides. Inside, the series argument is $-t$ with $t=1-s>0$ and the coefficients are $B_4,2\cos(\pi k)B_3,-\cot(\pi k)B_2$. [CompleteAbsolute.five](Cue/CompleteAbsolute.lean) proves `SeriesSamples.Five`. [AbsoluteLocal.all_windows](Cue/AbsoluteLocal.lean) establishes `WallMaps.Class` and [AbsoluteJoined.summed](Cue/AbsoluteJoined.lean) computes the residues of the triple chart plus three pair charts. This determines the full coefficients without evaluating each local contribution in the paper separately.

## Resonant centers

[ExteriorOrders.term](Cue/ExteriorOrders.lean) specifies the order $q$ and first nonzero coefficient $L$ in $k$ at every center $k_0$. For a factor $g(ak+b)$ with $ak_0+b=-m$, $m\in\mathbb N_0$, they are $1$ and $a(-1)^m m!$. Elsewhere the order is zero and $L=g(ak_0+b)$. [ExteriorLaurent](Cue/ExteriorLaurent.lean) adds orders and multiplies coefficients for a product, and subtracts orders and divides coefficients for a quotient. Lean proves

$$
q\ge-1,\qquad \lim_{k\to k_0}\frac{B_j(k)}{(k-k_0)^q}=L\ne0.
$$

[ExteriorSimple](Cue/ExteriorSimple.lean) shows that all parameter poles are simple. At $q>0$ the limit of $B_j$ is zero, and at $q=0$ it is $L$. For example, the [radial branch at $k=-1$](Cue/ExteriorRemovable.lean) gives $\sqrt3/(6\pi)$. These statements concern the meromorphic coefficients. Expanding the moment at a resonant center itself may require combining branches and logarithmic terms.

## Direct limits in the three regions of dominance

When a single exponent has strictly maximal real part, [AbsoluteLeading.limit](Cue/AbsoluteLeading.lean) proves for the exterior integral itself

$$
\lim_{t\downarrow0} t^{w_j(k)} M_k(1+t)
  = B_j(k) = \lim_{z\to k} C_R^{(-w_j(z))}(z)\ne0.
$$

The second limit uses the expression in the paper off the center. The quotient $B_j(k)$ gives the value at any removable singularity. No lattice condition on $3k$ or $4k$ is required in the table.

| Branch | Region |
| --- | --- |
| $j=4$ | $\Re k < -4$ |
| $j=3$ | $-4<\Re k<-5/2$ |
| $j=2$ | $-5/2<\Re k<-5/4$ |

At nonresonant parameters [AbsoluteDominant.generic](Cue/AbsoluteDominant.lean) takes the limit of the four series. For the other points choose nonresonant real numbers $a<\Re k<b$ in the same row. Denote the scaled moment on the left by $H_t(k)$. The log modulus of the scaled power in the integrand is affine in $\Re k$. Positivity of the Weyl density gives the [bound](Cue/AbsoluteBounds.lean)

$$
|H_t(k)|\le |H_t(a)|+|H_t(b)|.
$$

The endpoint values stay bounded as $t\downarrow0$. A [Cauchy estimate](Cue/AbsoluteNormal.lean) on the derivative gives equicontinuity on a smaller disk. The limit on a dense set and continuity of $B_j$ give [locally uniform convergence](Cue/AbsoluteLeading.lean) on the strip. The theorem `derivatives` allows any finite number of parameter derivatives.

## Logarithmic transitions

At the three real parameters in the following table, [AbsoluteLog.all_three](Cue/AbsoluteLog.lean) proves

$$
t^p M_k(1+t)=d\log(1/t)+L+O(t^{1/8})\qquad(t\downarrow0).
$$

| $k$ | $p$ | $d$ |
| --- | --- | --- |
| $-4$ | $7$ | $5\sqrt3/(15552\pi)$ |
| $-5/2$ | $5/2$ | $\sqrt6/(216\pi^2)$ |
| $-5/4$ | $0$ | $16\sqrt3/(27\pi^2)$ |

[AbsoluteFinite.all_three](Cue/AbsoluteFinite.lean) also determines $L$. It equals $d(\log 8-103/60)$ at $k=-4$ and $d(\log(128/9)-4/3)$ at $k=-5/2$. To calculate the finite term in each pair, [AbsoluteRates](Cue/AbsoluteRates.lean) derives shift and duplication identities for $g'/g$. [AbsoluteLaurent](Cue/AbsoluteLaurent.lean) evaluates the difference of the logarithmic derivatives after removal of the poles. At $k=-5/4$ put $u_n=M_{-5/4}(1+e^{-n})-dn$. Then

$$
L=u_0+\sum_{n=0}^\infty (u_{n+1}-u_n),\qquad
|L-u_N|\le \frac{e^{-N/8}}{1-e^{-1/8}}
$$

for all sufficiently large $N$. The proof gives [absolute convergence and a tail estimate](Cue/AbsoluteFinite.lean), with no explicit threshold for $N$.

Put $x=\log(1/t)$. In the first two rows subtract both terms $B_j(z)e^{(w_j(z)-p)x}$ from $e^{-px} M_z(1+e^{-x})$. Their sum has a removable singularity at $k$ because the two residues are opposite. [AbsoluteCoalesce.combined](Cue/AbsoluteCoalesce.lean) evaluates the sum at the center by multiplying by $z-k$ and differentiating. The residue and the difference of slopes give the coefficient of $x$.

At each $z$ on a sufficiently small circle around $k$, the [error](Cue/AbsoluteEdges.lean) is $o(e^{-x/4})$. The Frobenius estimates at this step may depend on $z$. [AbsoluteGrowth](Cue/AbsoluteGrowth.lean) supplies the coarser bound $e^{Ax}$ on the entire circle. For the holomorphic error $E_x$, apply [Jensen's formula](Cue/AbsoluteJensen.lean) to $e^{x/4}E_x$. The circle average of $x^{-1}\log^+|e^{x/4}E_x|$ tends to zero by dominated convergence. Consequently $|E_x(k)|\le e^{-x/8}$ for large $x$.

At $k=-5/4$ branch $j=2$ meets the constant mode. [AbsoluteQuarter.residue](Cue/AbsoluteQuarter.lean) gives the residue $-d/2$ in $k$. Taking differences at $x+u$ and $x$ for any fixed $u$ removes the constant mode. The same Jensen estimate gives $du+O(e^{-x/8})$. [AbsoluteTelescope](Cue/AbsoluteTelescope.lean) sums the unit increments, then uses arbitrary increments to identify the limits on different arithmetic progressions.

Finally [AbsoluteLogModel](Cue/AbsoluteLogModel.lean) differentiates the Mellin transform of the power restricted to $(0,1]$. In each row [AbsoluteDouble.all_three](Cue/AbsoluteDouble.lean) obtains

$$
F(w)=\frac{d}{(w-p)^2}+\frac{L}{w-p}+H(w).
$$

Here $L$ is the same constant as in the moment. The original integral with cutoff $\chi$ converges for $\Re w>p$. The integral for $H$ converges absolutely and defines a holomorphic function for $\Re w>p-1/8$. Since $d\ne0$, the pole has order exactly two. These three statements address the leading collisions. A complete logarithmic series at every resonance is outside their scope.

## Transform on a finite interval for all $k$

Take the integral without a smooth cutoff

$$
F_{R,k}(w)=\int_0^R t^{w-1}M_k(1+t)\,dt,\qquad R>0.
$$

[AbsoluteInterval](Cue/AbsoluteInterval.lean) allows any locally integrable function on $(0,\infty)$ equal to the moment near zero and vanishing for large $t$. The difference of any two such functions has an entire Mellin transform. Replacing the cutoff by the indicator of $(0,R]$ therefore preserves every principal part.

Set $b=\min(-5,\Re k-1)$, $c=\max(0,\Re k+1)$ and $h=-(4b+9)+1$. [ExteriorRaw.continuation](Cue/ExteriorRaw.lean) proves absolute convergence for $\Re w>h+1$ and meromorphic continuation to the whole plane. The stated right half-plane is sufficient. The continuation is unique as a germ on each punctured neighborhood. In the nonresonant case [AbsoluteInterval.all_three](Cue/AbsoluteInterval.lean) gives a larger initial half-plane and all three residues of the same integral.

**Degenerate parameters.** [ExteriorMonic](Cue/ExteriorMonic.lean) writes the indicial polynomial as $I_k(w)=a(k)d_k(w)$, where

$$
\begin{aligned}
a(k)&=13824(k+1)(k+2)(4k+13),\\
d_k(w)&=w(w+1)(w+2)\prod_{j=2}^4(w-w_j(k)),\\
D_{n+1}(k,w)&=\prod_{\ell=0}^n d_k(w+\ell).
\end{aligned}
$$

Division by $a(k)$ fails at $k=-1,-2,-13/4$. Choose a [small circle](Cue/ExteriorCircle.lean) around $k$ on which $a(z)\ne0$. For a fixed branch $f$ take the angular mean of

$$
\frac{N_n(z,w+w_f(z)-w_f(k))}{a(z)^{n+1}}.
$$

The [shifted test functions](Cue/ExteriorTests.lean) and an [integrable bound](Cue/ExteriorEstimate.lean) make [the mean](Cue/ExteriorAverage.lean) holomorphic for $\Re w>h-n$. Far to the right, the mean value property identifies it with $D_{n+1}(k,w)F(w)$ for the original smooth cutoff. [ExteriorAtlas](Cue/ExteriorAtlas.lean) compares the cross products for different depths and branches. The resulting continuation works also at the three zeros of $a(k)$.

**Reading a coefficient.** A root $w_f(k)$ is [isolated](Cue/ExteriorSeparate.lean) if no $w_f(k)+j$, $j\in\mathbb N_0$, equals zero or either of the other two exponents. Then the residue of $F_{R,k}$ is $B_f(k)$ and the singularity is removable exactly when $P_f(k)=0$. The other two progressions may intersect.

For $n>\max(4(c-b),h-\Re w_f(k))$ remove the factor $w-w_f(z)$ from the polynomial $D_{n+1}(z,w)$ before evaluating at $w=w_f(z)$. Write $T_f(z)$ for the result. [ExteriorClearing.cleared](Cue/ExteriorClearing.lean) computes the analytic value of $D_{n+1}(k,w)F_{R,k}(w)$ at $p=w_f(k)$ even at a collision. When $B_f$ is regular in the parameter this value is $T_f(k)\lim_{z\to k}B_f(z)$. At a simple pole of $B_f$ one has $T_f(k)=0$ and the answer is $T_f'(k)\operatorname{Res}_{z=k} B_f(z)$.

## Principal parts at every resonance

For any point $p$ take $n$ such that $\Re p>h-n$. [ExteriorSpectrum](Cue/ExteriorSpectrum.lean) factors $D_{n+1}(k,w)=(w-p)^m V(w)$ with $V(p)\ne0$. Let $U$ be the averaged numerator for branch $4$ divided by $V$. Let $u_j$ be the Taylor coefficients of $U$ at $p$, defined by [iterated divided differences](Cue/ExteriorPrincipal.lean). By [ExteriorPoles](Cue/ExteriorPoles.lean) the principal part of $F_{R,k}$ is

$$
\sum_{j=0}^{m-1}\frac{u_j}{(w-p)^{m-j}}.
$$

The singularity is removable exactly when all $u_j$ with $j<m$ vanish. At $p=w_f(k)$ and the sufficient depth specified above, $u_0$ is the value from [ExteriorClearing](Cue/ExteriorClearing.lean) divided by $V(p)$. If $u_0=0$ the actual pole order can be smaller than $m$.

The identity $w_4-2w_3+w_2=-3/2$ prevents a common point of all three moving progressions. This gives $m\le5$ and $m\le2$ for $\Re p>0$. For a sharper bound [ExteriorStatic](Cue/ExteriorStatic.lean) identifies the moving mean with a mean at fixed $w$. On a small surrounding circle the parameters are nonresonant. The Taylor terms can give only simple poles. Thus for $m\ge4$ the integrand of the fixed mean vanishes at $p$, and for $m=5$ its derivative vanishes there as well. A [Cauchy estimate and differentiation under the integral](Cue/ExteriorMeanZero.lean) carry the cancellations to the center. For every $k$ the pole order is therefore [at most three, and at most two for positive real part](Cue/ExteriorMaximum.lean).

## Meeting at $k=-13/4$

Here $w_4=w_2=4$ and $w_3=19/4$. Set $\kappa=-13/4$, $A=B_3(\kappa)$ and $S=B_4(\kappa)+B_2(\kappa)$. [ExteriorMeeting.actual](Cue/ExteriorMeeting.lean) applies the Jensen estimate with exponent $65/16$. The proof gives $A\ne0$, $S\ne0$ and, for all sufficiently small $t>0$,

$$
\left|t^4 M_\kappa(1+t)-t^{-3/4}A-S\right|\le t^{1/16}.
$$

By [ExteriorMerged.residues](Cue/ExteriorMerged.lean) for every $R>0$ the poles at $19/4$ and $4$ are simple, with residues $A$ and $S$. The two coefficients add without a logarithmic term at order $t^{-4}$.
