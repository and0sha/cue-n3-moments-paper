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
lake env leanchecker --fresh -v Cue.Theorem31
```

The [audit](audit/Theorem31.lean) checks that `Cue.Theorem31.complete`
uses exactly `propext`, `Classical.choice` and `Quot.sound`. It also
checks the axiom dependencies of all theorem entries in the 183 project
modules imported by the target. In the recorded build, the proof reaches
1778 distinct project theorems, including generated proofs. The audit
rejects project axioms and direct
uses of `Lean.ofReduceBool` or `Lean.trustCompiler`. It restates the
interior equations and the holomorphic germ using the matrix determinant
and explicit Euler derivatives. Lean derives both from the final theorem.

The last command replays the target and its dependencies in an empty
environment using the stock checker shipped with Lean 4.28.0. It can take
considerably longer than the audit. A successful run exits with status
zero. Include the module name. Omitting it selects the full library,
which contains separate certificates using native evaluation.
[Replay31.lean](audit/Replay31.lean) is now a compatibility entry point
for the same command via `lake env lean audit/Replay31.lean`.

### How the ten arithmetic steps are checked

The proof works over `MvPolynomial (Fin 6) ℤ` with variables
$e_0,e_1,e_2,e_3,k,u$. A [witness](Cue/PackedCheck.lean) contains the
original sparse polynomial, a compact expression and a proof that the
two denote the same polynomial. Definitional equality identifies the
projected expression with the original formula in [Period](Cue/Period.lean).
The kernel reduces the degree tests and integer comparisons with
`decide +kernel`.

| Step in the proof | What Lean verifies |
| --- | --- |
| [degreeBounds](Cue/CertSmall.lean) | Both operator rows have seven entries. The parameter and radial degrees are bounded by 10 and 11. |
| [gauge_all](Cue/CertSmall.lean) | All seven coefficients after inversion and conjugation |
| [leading_factor](Cue/CertSmall.lean) | The leading coefficient in (3.3)–(3.4) |
| [moment_check](Cue/Certificates.lean) | The polynomial identity for (3.2) with symbolic $k,u$ |
| [shift_check](Cue/Certificates.lean) | The descending identity for $k\mapsto k-1$ |
| [FieldAlgebra.degree_c](Cue/FieldAlgebra.lean) | The Euler degree of the moment field coefficient |
| [DownField.degree_c](Cue/DownField.lean) | The Euler degree of the descending field coefficient |
| [Lowering.univariate](Cue/Lowering.lean) | Every descending operator coefficient is independent of $e_0,e_1,e_2,e_3$ |
| [SharpData.denominator](Cue/SharpData.lean) | Factorization of the radius denominator |
| [SharpData.identities](Cue/SharpData.lean) | All eight identities in the order-seven elimination |

[PackedBounds](Cue/PackedBounds.lean) bounds the support in the first
four coordinates by total degree and in the last two by individual
degree. It bounds the sum of absolute coefficients using addition and
multiplication, even before collecting terms. [PackedForm](Cue/PackedForm.lean)
proves that evaluation and differentiation preserve the denotation.
[PackedEuler](Cue/PackedEuler.lean) checks six small intermediate
numerators against the Euler recurrence, one step at a time.

[PackedUnique](Cue/PackedUnique.lean) proves the exactness of Kronecker
substitution. For a difference of two polynomials of one homogeneous
degree $D<E$, write a monomial as $e_0^a e_1^b e_2^c e_3^d k^i u^j$.
With $i<K$ and $j<U$, assign it the index

$$
N=i+K\bigl(j+U(b+E(c+Ed))\bigr).
$$

Successive remainders determine $i,j,b,c,d$, and then $a=D-b-c-d$.
The checker maps each monomial to $B^N$ with $B=2^m$. It requires a
strict upper bound of $B$ on the total absolute coefficient mass of
the difference. If the integer evaluation vanishes, the coefficient
of the smallest occupied index is divisible by $B$ and has absolute
value below $B$, hence is zero. Induction removes all occupied indices.
For the moment identity the checker uses $(m,E,K,U)=(72,7,16,26)$.
For the descending shift it uses $(60,7,13,20)$. The proof verifies
that each choice satisfies all bounds.

### From data files to proof terms

[InputSource](Cue/InputSource.lean) reads the original text and JSON.
[PackedRead](Cue/PackedRead.lean) constructs transparent Lean terms
containing literal exponents and signed integer coefficients at
elaboration time. [Input](Cue/Input.lean) and [SharpData](Cue/SharpData.lean)
compare the reconstructed lists with the file readers term by term.

Those file comparisons are executable checks. The mathematical theorem
concerns the resulting explicit polynomials. It makes no assumption
about the correctness of a parser or an external solver. The audit also
compares embedded strings with the files on disk, recomputes the original
sparse identities with 5389 and 5372 terms on each side, and checks that
the integer comparison rejects incompatible degrees and insufficient
coefficient bounds even for equal integer evaluations.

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

The targeted [audit](audit/Theorem31.lean) requires that the proof still
uses all ten arithmetic steps above. The [library audit](audit/Audit.lean)
covers the remaining results as well. See the [verification record](verification.txt)
for the exact commands and results.

The conclusion at $s=1/9$ and $s=1$ throughout $\Re k>-1$ is distributional. The stated classical result at these two points requires $\Re k>3$ or a nonnegative integer $k$. The theorem does not classify all global poles or prove the separate conjectures in the paper.
