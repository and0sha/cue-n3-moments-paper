# Lean 4 certificates for CUE, N = 3

[По-русски](README.ru.md) · [Paper](../paper/main.pdf) · [Theorem statements and verification log](verification.txt)

This is a **partial formalization** of Theorem 3.1 and the Mellin calculation of (4.5). The input to the moment analysis is the Weyl eigenangle integral. The formalization starts with the product defining $\Lambda_3$, differentiates it, and integrates its norm power with the Vandermonde density. Identifying this angular integral with a matrix Haar expectation requires the Weyl integration formula, which is outside this project.

## Results for (3.2)

| Region | Conclusion for the Weyl moment | Lean declaration |
| --- | --- | --- |
| $s>1$, every $k\in\mathbb C$ | Convergence and both classical ODEs | [`Cue.Results.eq32` and `exterior`](Cue/Results.lean) |
| $s>0$, $\Re k>3$ or $k\in\mathbb N_0$ | Same conclusions, including both critical radii | [`Cue.Results.converges` and `eq32`](Cue/Results.lean) |
| $s>0$, $\Re k>0$ | Weak equation across both critical radii with measure $ds$ | [`Cue.Lebesgue.weak_ds`](Cue/Lebesgue.lean) |
| Any complex parameter, **given a weak meromorphic extension** | Weak equation as a punctured germ, at regular values, and on the leading coefficient after regularization | [`Cue.Continuation.eq32`, `regular` and `leading`](Cue/Continuation.lean) |

The first three rows require no analytic hypothesis on the moment. The [physical integral](Cue/Physical.lean) is defined with normalization $1/(6(2\pi)^3)$ and argument $\sqrt s$. Convergence is proved separately since Lean's Bochner integral is total. In the classical theorem $t=\log u=-\log s$. Differentiation with respect to the log coordinate realizes the Euler derivatives, and the theorem includes sixth-order smoothness in both coordinates.

* [ZeroLocus](Cue/ZeroLocus.lean), [Velocity](Cue/Velocity.lean) and [TorusIntegral](Cue/TorusIntegral.lean) handle zeros, the moving torus and differentiation under the integral.
* [FieldBridge](Cue/FieldBridge.lean) and [Stokes](Cue/Stokes.lean) convert the polynomial identity into an angular divergence with zero integral. [EulerJet](Cue/EulerJet.lean) identifies the integrated derivatives. [RemoveFactor](Cue/RemoveFactor.lean) treats $u=5$ and $k=4$ by continuity.
* [Equation](Cue/Equation.lean), [Exterior](Cue/Exterior.lean) and [Integer](Cue/Integer.lean) extend the identity in the regions above. [LogGauge](Cue/LogGauge.lean) and [WeakGauge](Cue/WeakGauge.lean) transport the two equations. For $ds$ the transpose of $s\,d/ds$ is $\phi\mapsto -(s\phi)'$. Tests on $[l,r]\subset(0,\infty)$ are smooth and vanish near both endpoints.

### What remains for arbitrary complex parameters

[TestFamily](Cue/TestFamily.lean) expresses the transpose applied to a fixed test as a finite sum of fixed tests with entire scalar coefficients. Thus `Continuation.eq32` needs meromorphy only on fixed tests and agreement with the original pairings for $\Re k>0$, together with linearity on tests. The equation itself is derived. No continuity of the functionals in the test-function topology is proved. The regularized coefficient can be zero if the clearing power exceeds the pole order. [Laurent](Cue/Laurent.lean) describes the correction to the finite part at a pole.

[Resolved](Cue/Resolved.lean) constructs continuation for finite sums of products of four one-dimensional integrals with weights $x^{ak+b}$, smooth amplitudes and entire scalar multipliers. For $a,b\in\mathbb N_0$ and $a\le b+1$ the possible poles are rational, at most $-1$, of order at most four. `Results.continue_pairing` requires a representation of the pairing by such terms. General smooth amplitudes in several variables need not separate.

**Open in Lean** are the Bernstein–Gel'fand continuation for the actual Weyl integrand, the integrability bounds needed down to $\Re k>-1$, and the full interior regularity argument and germ at zero. The separated model does not supply that continuation.

## Mellin derivation of (4.5)

1. [Charts](Cue/Charts.lean) proves the angular substitution and the substitution $\tau=4h/(1-\sigma h)^2$ with the leading factor $4^w$. [Outer](Cue/Outer.lean) proves estimates and holomorphy after integration of a double Taylor remainder under the stated regularity and bound $|G|\le M\rho^N\xi^N$.
2. [Transverse](Cue/Transverse.lean) and [MellinTransform](Cue/MellinTransform.lean) prove absolute convergence and beta evaluation of the two half-plane integrals with integrand $y^{w-1}(v^2+c^2(1\pm y)^2)^k$, $y>0$, $v\in\mathbb R$, $c>0$. The common strip is $-1<\Re k<-1/2$, $0<\Re w<-2\Re k-1$. [`Models.continuation`](Cue/Models.lean) proves uniqueness of the meromorphic germ along the affine line from $(-3/4,1/4)$ to any target $(k,w)$. This is a one-variable continuation along each line.
3. [Endpoint](Cue/Endpoint.lean) constructs the continuation of $\int_0^1 x^{z-1}f(x)\,dx$ for smooth $f$ and computes the residue $f^{(n)}(0)/n!$ at $z=-n$. [Frobenius](Cue/Frobenius.lean) extracts the three singular coefficients of a given four-term smooth expansion at $w_4=-4k-9$, $w_3=-3k-5$, $w_2=-2k-5/2$. [Connection](Cue/Connection.lean) proves the factor $1/2$ from $2(w-w_3)$ and compares the residues by uniqueness.
4. [Chord](Cue/Chord.lean) recombines the two cutoff integrals. [Models](Cue/Models.lean) checks the exterior pair normalization and the ratios for the scaled models with $c=6,1$. [MellinGamma](Cue/MellinGamma.lean) supplies reflection and nonvanishing. The unscaled ratio uses the same nonzero endpoint on both sides.

For $4k,3k\notin\mathbb Z$, the resulting interior/exterior ratios in this order are

$$
1,\qquad 2\cos(\pi k),\qquad -\cot(\pi k).
$$

**Exact remaining hypotheses.** [`Connection.Profiles.ratios`](Cue/Connection.lean) applies for $\Re k>-1$ given two expansions with shared smooth profiles, nonzero endpoint data and a Mellin representation on an open patch with a meromorphic remainder regular at the three specified points. [`Strip.connection`](Cue/Strip.lean) starts with the cutoff of the physical Weyl integral and unevaluated half-plane integrals in the common strip. Its two `LocalFormula` inputs require the expansions and this chart decomposition. They do not specify any residues. In this negative strip the convergence of the interior angular integral is itself still open in Lean, so the equality to the totalized integral alone is insufficient. Deriving those inputs, including uniform remainder bounds and the first normalization for the physical integral, and extending the physical comparison beyond the strip remain open. Resonant limits are outside these statements.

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
PASS: 395 kernel checks, 46 checks allowing native evaluation.
```

The [audit](audit/Audit.lean) checks transitive axiom dependencies of 441 named declarations, including supporting lemmas. It compares the eight embedded strings with the files on disk and displays key statements and hypotheses. Rebuild from a fresh checkout after input changes.

The 395 declarations use at most `propext`, `Classical.choice` and `Quot.sound`. The other 46 allow `Lean.ofReduceBool` and `Lean.trustCompiler` for eight `native_decide` computations in [Certificates](Cue/Certificates.lean) and one in [FieldAlgebra](Cue/FieldAlgebra.lean). This second group includes the ODEs. The Mellin comparisons belong to the first group. The audit rejects other axioms, including `sorryAx`. The counts include lemmas and conditional implications. See the [verification log](verification.txt) for the exact statements.
