# The moment equation for Haar U(3)

[Paper, Theorem 3.1](../paper/main.pdf#page=9) · [Lean statement](Cue/Theorem31.lean) · [Reproduction](README.md#reproduce-the-checks) · [Verification log](verification.txt)

The entry point is `Cue.Theorem31.complete : Cue.Theorem31.Statement`. It has no parameters or hypotheses. Its fields refer to a matrix integral, two distributions on the positive axis and a joint holomorphic extension at zero.

## Check just Theorem 3.1

From the repository root, with Elan installed, run

```sh
cd lean
lake exe cache get
lake build Cue.Theorem31
lake env lean audit/Theorem31.lean
```

This target needs 175 project modules. The [dedicated audit](audit/Theorem31.lean) checks all ten input files against the embedded strings. It also restates the interior equations and the holomorphic germ using the matrix determinant and explicit Euler derivatives. Lean must derive both statements by projection from the final theorem.

### Optional replay of all 175 modules

The following commands use more time and memory. Run them from `lean/` after the targeted build.

```sh
lake env leanchecker --fresh -v Cue.Period
lake env lean audit/Replay31.lean
```

The first command replays the three modules for arithmetic, parsing and polynomial definitions together with their dependencies in an empty environment. The [second check](audit/Replay31.lean) replays these three modules against the external libraries and uses them as the only project imports in the next pass. It rebuilds the Boolean helpers from their definitions before replaying the remaining 172 modules. The checking environment starts without any project module containing a native computation.

The 175 modules contain 2911 theorem entries, including generated proofs. Five equation lemmas occur in two modules each. The replay compares their types and proof terms, leaving 2906 distinct theorem names. These modules contain 18 direct native checks. The proof and type of `Cue.Theorem31.complete` reach 1682 project theorems and ten of the native checks.

In Lean 4.28.0, running `leanchecker --fresh` directly on `Cue.Theorem31` fails at the native helper for `SharpData.denominator`. The empty environment lacks executable code for that helper. Recompiling the helpers addresses this problem while retaining the trust in Lean's compiler.

### Inspect the statement

To inspect the definitions, use the following commands in a Lean file.

```lean
import Cue.Theorem31

#check Cue.Theorem31.complete
#print Cue.Theorem31.Statement
#print Cue.HaarClassical.Equations
#print Cue.Theorem31.Interior
#print Cue.Theorem31.Origin
#print Cue.Theorem31.PhysicalAt
#print Cue.Theorem31.PrincipalAt
#print Cue.Theorem31.Unique
#print axioms Cue.Theorem31.complete
```

## Reading the statement

Let $\mu$ be normalized Haar measure on $U(3)$, $\Lambda_A(z)=\det(I-zA^*)$ and

$$
M_k(s)=\int_{U(3)} |\Lambda_A'(\sqrt{s})|^{2k}\,d\mu(A),
\qquad F_k(u)=9^{-k}u^{2k}M_k(1/u).
$$

On the positive real axis powers use the real logarithm. [MatrixWeyl.norm_power](Cue/MatrixWeyl.lean) proves $|w|^{2k}=(|w|^2)^k$ in Lean's convention, including $w=0$. [AngleZero](Cue/AngleZero.lean) fixes the first two roots and shows that at almost every pair there is at most one possible value of the third root for which the derivative can vanish. [HaarZeros](Cue/HaarZeros.lean) proves that the derivative is nonzero almost surely at each fixed evaluation point. Consequently the integral is independent of the value assigned at a zero. The propositions `Converges` and `IntegrableOn` explicitly assert integrability because Lean assigns a value even to a divergent integral.

| Fields of `Statement` | Content |
| --- | --- |
| `haar`, `normalized`, `null`, `weyl` | Probability Haar measure, the null set at each fixed point and equality with the Weyl integral |
| `almost`, `physical` | A common set of full measure in $s$ for all $\Re k>-1$, holomorphic distributions and identification with both physical pairings |
| `meromorphic`, `unique`, `around` | Continuation on the parameter plane, uniqueness of punctured germs and both equations near each center |
| `same`, `regular`, `principal` | Equivalence under inversion, common minimal pole order at most four, rational pole locations at or below $-1$, equations for regular values and nonzero leading coefficients |
| `exterior`, `outerDensity` | Classical equations on $s>1$ for every $k$ and identification of the restricted distribution at regular parameters |
| `interior`, `smooth`, `innerDensity` | Classical equations, smoothness and the continued density on $0<s<1$ away from $1/9$ |
| `walls` | Classical equations for every $s>0$ when $\Re k>3$ or $k$ is a nonnegative integer |
| `origin` | Joint extension on $\Re k>-1$, $\lvert s\rvert<1/9$, agreement including zero, uniqueness and the complex Euler equation |

The classical conclusion [Equations](Cue/HaarClassical.lean) includes six continuous derivatives of both functions and both sums in (3.2). [EulerReal](Cue/EulerReal.lean) uses actual iterates of $s\,d/ds$ and $u\,d/du$. The coefficients are the entries of the [two operator files](../data). The factor in the change of operator is $+s^{11}$.

## From matrices to angles

[UnitaryBase](Cue/UnitaryBase.lean) constructs $\mu$ on `Matrix.unitaryGroup (Fin 3) ℂ`. For $X=\operatorname{tr}A$ and $d=\det A$, [UnitaryPolynomial](Cue/UnitaryPolynomial.lean) computes

$$
\Lambda'_A(z)=-\overline X+2z\overline dX-3z^2\overline d.
$$

It therefore suffices to compare the joint polynomial moments $m(p,q,a,b)$ of $X^p\overline X^q d^a\overline d^b$. On the torus, $X$ is the sum and $d$ the product of the three unit complex coordinates. The two measures satisfy the same recursion

$$
(16+4p+2q)m(p+1,q,a,b)
=12p\,m(p-1,q+1,a+1,b)+18q\,m(p,q-1,a,b).
$$

Terms with zero multiplier are omitted. The right side lowers total trace degree. Conjugation covers the case with only conjugate trace powers. Scalar rotations give $m(0,0,a,b)=\mathbf 1_{a=b}$. [WeylWords.unique](Cue/WeylWords.lean) now determines the whole table by induction.

* On matrices, [UnitaryRotation](Cue/UnitaryRotation.lean) gives determinant-one rotations in each of the three coordinate planes. [UnitaryIBP](Cue/UnitaryIBP.lean) differentiates left invariance of the Haar integral. [UnitaryContractions](Cue/UnitaryContractions.lean) and [UnitaryLaw](Cue/UnitaryLaw.lean) sum the resulting identities.
* On angles, [WeylIBP](Cue/WeylIBP.lean) integrates periodic derivatives. Differentiating the squared Vandermonde contributes an extra $-12X$ to the drift $-4X$. With flat measure the same recursion has $4$ in place of $16$. [WeylNormalization](Cue/WeylNormalization.lean) uses it to compute the four averages $3,6,6,15$ in the discriminant, giving total mass $6(2\pi)^3$ before normalization.

The squared derivative is a polynomial in these variables and their conjugates. Compactness gives entire moment generating functions. [WeylLaws](Cue/WeylLaws.lean) compares their derivatives at zero and recovers equality of the probability laws. [MatrixWeyl.law](Cue/MatrixWeyl.lean) holds for every complex $z$. This gives both equality of the integrals and equivalence of absolute convergence for any measurable function of the squared derivative. No general Weyl integration theorem is assumed.

## The classical equation in the interior

Put $s=r^2$ and write $x,y,z$ for the unit complex coordinates. Up to a unit factor the derivative is

$$
P=3r^2-2r(x+y+z)+xy+xz+yz.
$$

At a zero of $P$, [AngleRank.rank](Cue/AngleRank.lean) rules out simultaneous vanishing of the real two-dimensional angular minors when $r^2\ne 1$ and $9r^2\ne 1$. The proof treats repeated and distinct roots separately. For $p_i=\partial_{\theta_i}P$, set

$$
m_{ij}=p_i\overline{p_j}-p_j\overline{p_i},\qquad
D=|P|^2+\sum_{i,j}|m_{ij}|^2,\qquad
V_i=\frac{2\sum_j\overline{m_{ij}}\,\overline{p_j}}{D}.
$$

The denominator is positive on every torus with $r^2\notin\{1/9,1\}$. With $g=\overline P/D$ and $U=\overline V$, [AngleField](Cue/AngleField.lean) proves $VP=1-gP$, $V\overline P=0$ and the conjugate identities. These fields are smooth and periodic along smooth paths of radii avoiding both critical values.

Write $I_k(W)$ for the integral of $(|P|^2)^k W$ over the angular cube. Put $aW=gW$, $bW=\operatorname{div}(VW)$, $cW=\overline gW$ and $dW=\operatorname{div}(UW)$. Two integrations by parts give [AngleShift.lower](Cue/AngleShift.lean), initially for $\Re k>1$,

$$
(k+1)^2 I_k(W)=I_{k+1}\bigl(((k+1)a-b)((k+1)c-d)W\bigr).
$$

[AnglePower](Cue/AnglePower.lean) justifies the differentiations at zeros. With $\sigma(k)=1/\Gamma(k+1)$, the identity $\sigma(k)=(k+1)\sigma(k+1)$ absorbs the denominator. [AngleEntire](Cue/AngleEntire.lean) iterates the shift far enough for any prescribed number of radial derivatives. The formulas agree on their overlaps. The resulting $E_k(W)$ is entire in $k$ and has all radial derivatives, jointly continuous and analytic in the parameter.

There are two further issues.

1. The continued value must equal the physical integral. [AngleRecover](Cue/AngleRecover.lean) applies the positivity argument of [Landau](Cue/Landau.lean) to the unit weight. It obtains absolute convergence for every $\Re k>-1$ and identifies $E_k(W)=\sigma(k)^2I_k(W)$ there. [AnglePhysical](Cue/AnglePhysical.lean) inserts the Weyl weight and the normalizing constant.
2. The factor $\sigma^2$ could allow double poles. [AnglePoles](Cue/AnglePoles.lean) evaluates the shift at $k=-1$. Only a total divergence remains, with integral zero. Induction gives $E_{-n-1}(W)=0$ for every $n\ge 0$. Hence only simple poles at negative integers are possible on these intervals.

[InteriorEquation.cleared](Cue/InteriorEquation.lean) continues the equation for the normalized moment from $\Re k>3$ by the identity theorem in $k$. No division by $Q_6$ occurs here. In particular the proof covers $s=1/4$ and $1/3$. Undoing the normalization yields [HaarClassical.interior](Cue/HaarClassical.lean) for every $\Re k>-1$.

### Compatibility with the global continuation

For each $a\in\mathbb C$, [InteriorCertificate.expansion](Cue/InteriorCertificate.lean) gives a single neighborhood of $a$ on which

$$
\partial_s^j M_k(s)=\frac{\partial_s^j A(s)}{k-a}+\partial_s^j H(k,s)
$$

holds for every $j\ge 0$, both interior intervals and every $k\ne a$ in the neighborhood. Here $M_k$ denotes the continued density. [JetSlope](Cue/JetSlope.lean) and [JetDivision](Cue/JetDivision.lean) prove that the parameter difference quotient extends continuously and commutes with every radial derivative. The residue $A$ is smooth and solves both equations after the corresponding change of variable. The regular term $H$ has jointly continuous radial derivatives analytic in $k$.

[InteriorRestriction](Cue/InteriorRestriction.lean) identifies the expansion after pairing with every test supported in the union of the two intervals. At a globally regular parameter every test annihilates the residue. [SmoothTesting](Cue/SmoothTesting.lean) uses a smooth cutoff times the conjugate density to show $A=0$ pointwise. [InteriorSpecialize](Cue/InteriorSpecialize.lean) then gives both homogeneous equations for $H(a,\cdot)$, including at removable points.

## The holomorphic germ at zero

The field `origin` also proves the joint holomorphic extension in Theorem 2.2. The formal proof uses the differential equation already proved on the punctured real interval. It does not require a complex change of variables in the angular integral.

1. **Real derivatives at zero.** Work with the signed radius $r$ and the normalized moment $f_k(r)$, including $\sigma(k)^2$. The angular construction applies at $r=0$. Rotation by $\pi$ gives evenness in [OriginEven](Cue/OriginEven.lean). Thus $A_n(k)=f_k^{(n)}(0)/n!$ is entire in $k$ and vanishes for odd $n$. At this stage we only know smoothness in $r$.
2. **Control of the leading coefficient.** Fix $0<q<R<1/3$. [OriginLead](Cue/OriginLead.lean) and [OriginNormal](Cue/OriginNormal.lean) prove that on a sufficiently large circle in the $k$-plane, $Q_6(r^2;k)$ has no zero for complex $|r|\le R$. The coefficient of $k^4$ in the [factorization](Cue/OriginData.lean) is nonzero on this compact disk. The six functions $B_j(r)=-Q_j(r^2;k)/Q_6(r^2;k)$ have a uniform bound $C\ge1$ there.
3. **Convergence of the Taylor series.** Put $D=(r/2)d/dr$. The equation $D^6 f_k=\sum_{j<6} B_j D^j f_k$ holds for positive real radii up to $R$ on this parameter circle. Equality of right derivatives at zero and the product rule give [OriginRecurrence.recurrence](Cue/OriginRecurrence.lean). With $b_{j,l}$ the coefficient of $r^l$ in $B_j$, this reads

$$
(n/2)^6 A_n
=\sum_{j=0}^5\sum_{l=0}^n b_{j,l}\bigl((n-l)/2\bigr)^j A_{n-l}.
$$

Cauchy's bound gives $|b_{j,l}|\le C R^{-l}$. If $|A_n|q^n$ is a positive maximum among indices up to $n$ and $n\ge2$, [OriginMajorant.record](Cue/OriginMajorant.lean) gives $n\le 12C/(1-q/R)$. A finite set of coefficients therefore bounds the whole sequence. This avoids solving the recurrence by division at resonant indices. [OriginDisk](Cue/OriginDisk.lean) applies the maximum principle in $k$ to transfer the bounds to any compact parameter disk.

4. **Joint holomorphy.** [OriginPair](Cue/OriginPair.lean) pairs the bounded sequence $(q^n A_n(k))_n$ with the sum of the coordinate functionals weighted by $(r/q)^n$. Both maps are analytic. [OriginSeries](Cue/OriginSeries.lean) gives a jointly holomorphic sum for $|r|<1/3$ and a series in $s=r^2$ on $|s|<1/9$.
5. **Equality with the smooth solution.** Matching all derivatives at a point alone would leave a possible flat remainder. [OriginResidual](Cue/OriginResidual.lean) proves the series solves the equation. For $0\le j<6$, let $u_j$ be $D^j$ applied to the difference between the integral and the sum. These functions are flat at zero. For any sufficiently large integer $N$ they satisfy $|u_j(r)|\le M r^N$ on $[0,R]$. [OriginFlat.improve](Cue/OriginFlat.lean) integrates the system from zero to replace $M$ by $(12C/N)M$. Choosing $N>12C$ forces the difference to vanish. [OriginIdentity](Cue/OriginIdentity.lean) again uses the maximum principle in $k$ and removes $\sigma(k)^2$ on $\Re k>-1$.
6. **The complex equation.** [OriginEuler](Cue/OriginEuler.lean) compares the real and complex Euler derivatives. [OriginGerm](Cue/OriginGerm.lean) applies the identity theorem on the whole disk, giving the equation at zero and uniqueness of the holomorphic extension that agrees with the physical moment.

## The continued distributions

The construction works on $\Omega=(0,\infty)$, with no points removed. [DistributionTests](Cue/DistributionTests.lean) uses Mathlib's compactly supported smooth tests. The calculations first use complex tests and complex-linear functionals. Restriction to real tests produces elements of `𝓓'(axis, ℂ)`. Vanishing on the real tests implies vanishing on the complex tests by decomposition into real and imaginary parts.

**One denominator for the whole axis.** The [order-seven lowering identity](descent/README.md) gives a holomorphic numerator on $\Re k+n>0$ with denominator $\prod_{i=1}^n \beta(k+i)$, independent of the test. [DistributionAxis](Cue/DistributionAxis.lean) encloses each support in a compact interval. The numerators agree for different intervals even at zeros of the denominator. The interval bounds by finitely many derivatives of the test give continuity on the full test space. This proves the required continuation for this integral directly, without assuming the general Bernstein–Gel'fand theorem.

**Convergent Laurent series.** [DistributionDisk](Cue/DistributionDisk.lean) packages the numerator on a closed parameter disk as a continuous linear map into continuous functions on the disk. [DistributionTaylor](Cue/DistributionTaylor.lean) bounds the coefficients by Cauchy's estimates. [DistributionStrong.strong](Cue/DistributionStrong.lean) proves convergence in Mathlib's compact-convergence topology, uniformly on compact sets of tests. [DistributionOrder](Cue/DistributionOrder.lean) removes excess powers by division at the center and chooses the minimal common order $m$. At each $a$, [DistributionGerm.Laurent](Cue/DistributionGerm.lean) supplies a convergent series

$$
(k-a)^m M_k=\sum_{n\ge 0}(k-a)^n A_n.
$$

For $m=0$ the constant term is the value, including at removable singularities. For $m>0$ it is a nonzero distribution. [DistributionPoles](Cue/DistributionPoles.lean) proves $m\le 4$ and shows that $m>0$ requires $a=-1-j/4$ with $j\ge 0$ integral. This is a set of candidates. The proof does not assert that every candidate is a pole.

**Physical pairings and uniqueness.** [WeylStrip](Cue/WeylStrip.lean) gives absolute convergence on compact radial intervals for $\Re k>-1$. [InversionMeasure](Cue/InversionMeasure.lean) proves both integral representations for matrix Haar measure. [DistributionUnique](Cue/DistributionUnique.lean) compares any competing family admitting a common local power that makes its pairings holomorphic. Agreement on $\Re k>3$ gives equality on a punctured neighborhood of each center, simultaneously for all tests.

**The two operators.** [DistributionEquation](Cue/DistributionEquation.lean) uses the $ds$ transpose of the Euler derivative, $\phi\mapsto -(s\phi)'$. Dependence of the transpose on $k$ is handled by [DistributionVarying](Cue/DistributionVarying.lean). For inversion use

$$
(T_{c,e,k}\psi)(s)=e^{k(c-2\log s)-e\log s}\,\psi(1/s).
$$

The $du$ pairing of $F_k$ with $\psi$ is the $ds$ pairing of $M_k$ with $T_{-\log 9,2,k}\psi$. The exponent $2$ accounts for the Jacobian. [InversionAnalytic](Cue/InversionAnalytic.lean) controls the moving test, including its derivatives, using an exact exponential remainder. The inverse changes $c$ to $-c$. Hence [InversionLaurent](Cue/InversionLaurent.lean) preserves the minimal order in both directions.

Write $S_k$ and $U_k$ for the transposes of the two operators. [InversionDual.conjugate](Cue/InversionDual.lean) proves

$$
U_k T_{\log 9,13,k}=T_{\log 9,2,k} S_k.
$$

The extra $11$ comes from the power $s^{11}$ in (3.2). Surjectivity of the test transformation gives equivalence of the equations. [DistributionBoth.global](Cue/DistributionBoth.lean) applies this to the regular values and the leading distributions at poles. At a genuine pole the homogeneous equation concerns the leading coefficient. The finite part can satisfy an inhomogeneous equation.

## Verification and scope

The [dedicated audit](audit/Theorem31.lean) follows only the dependencies of the final theorem. It checks the allowed axioms and the ten polynomial computations that use native Boolean reduction. The [project audit](audit/Audit.lean) prints the main definitions and checks dependencies across the entire project. The theorem uses `propext`, `Classical.choice`, `Quot.sound`, `Lean.ofReduceBool` and `Lean.trustCompiler`. The last two reflect compiled checks of polynomial certificates. The new analytic proofs add no native computations. See [reproduction instructions](README.md#reproduce-the-checks) and the [verification record](verification.txt) for the tests and their trust assumptions.

The conclusion at $s=1/9$ and $s=1$ throughout $\Re k>-1$ is distributional. The stated classical result at these two points requires $\Re k>3$ or a nonnegative integer $k$. The theorem does not classify all global poles or prove the separate conjectures in the paper.
