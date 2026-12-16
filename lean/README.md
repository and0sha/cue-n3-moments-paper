# Lean 4 certificates for CUE, N = 3

The [manuscript](../paper/main.pdf) and [input files](../data) are those of [revision f8d225f](https://github.com/and0sha/cue-n3-moments-paper/tree/f8d225fc687d0efdc2ffc0dac3e23162b6276ad2). This directory contains a partial formalization. The main entry points are `Cue.Identity.divergence`, `Cue.Gauge.eq32_iff`, `Cue.Laurent.poleAndFinitePart` and `Cue.Mellin.connectionRatios`.

[Инструкция и границы формализации на русском языке](README.ru.md)

## Build and audit

Use Lean 4.28.0 via Elan. The [manifest](lake-manifest.json) pins Mathlib to `8f9d9cff6bd728b17a24e163c9402775d9e6a365` and locks its dependencies. Run from the repository root. Preserve the relative locations of `lean/` and `data/`.

```sh
cd lean
lake exe cache get
lake build
lake env lean audit/Audit.lean
```

The cache command obtains precompiled dependencies. The first setup needs network access unless the dependencies are already installed. There is no Python, numerical integration, or external algebra system in the proof pipeline. A successful audit exits with code zero and prints

```text
PASS: 68 kernel checks, 16 checks allowing native evaluation.
```

The [audit](audit/Audit.lean) checks two explicit lists of declarations, including supporting lemmas. The counts do not represent 84 independent results of the paper. It compares all eight embedded strings with the files on disk and prints the types of the four main results. After changing inputs, force recompilation of `Cue.Input` and its dependents, for instance by running the build in a fresh checkout of those inputs. A stale embedded string fails the audit even if a previous build product was reused. Always check the exit status.

## What the certificates prove

### Sections 3.1, 3.2, 4.4 and 5.3

| File | Main statements |
| --- | --- |
| [Sparse](Cue/Sparse.lean) | `Cue.Poly.sound` proves that successful comparison implies equality in `MvPolynomial (Fin 6) ℤ`. It proves the semantics of signed coefficient arithmetic, collection of like terms, multiplication, powers and partial differentiation. |
| [Input](Cue/Input.lean) | Reads the two original operator texts and six JSON files using `include_str`. It implements the operator grammars and the four homogeneous monomial blocks. Input syntax, indexing and correspondence with the printed formulas are available for inspection. |
| [Period](Cue/Period.lean) and [Tangency](Cue/Tangency.lean) | The derivations E, H and F, discriminant weights, exact divisions expressed without denominators, and the Euler recurrence for q. In particular, `tangent` proves X(A) = A W for any four input polynomials. |
| [Certificates](Cue/Certificates.lean) and [Identity](Cue/Identity.lean) | The complete polynomial certificate B R + (k−5) X(B) = d Y from the proof of (3.2), with all six indeterminates symbolic. `specialize` transports the equality along any commutative-ring homomorphism. The data checks also cover the leading coefficient (3.3)–(3.4), both physical shift identities and the polynomial identity for the flat period (5.6). |
| [Euler](Cue/Euler.lean), [Reversal](Cue/Reversal.lean) and [Gauge](Cue/Gauge.lean) | Formula (3.1), iteration of the Euler operator, binomial expansion, the degree-11 reversal, all seven coefficient identities, and the equivalence in (3.2) for the actual operators on analytic germs. The complex variable u belongs to the slit plane, which includes the positive axis. The multiplier is 9^(−k) u^(2k+11). |
| [Laurent](Cue/Laurent.lean) | The identity theorem applied to meromorphic pairings, the weak continuation of a polynomial operator equation, and comparison of Laurent coefficients. At a pole, the leading coefficient solves the homogeneous equation and the finite part has the correction from lower Laurent coefficients. The inputs include weak meromorphy, vanishing for Re k > 3 and, for the pole calculation, a common analytic regularization. |

The data calculation checks the residual and term counts on both sides. For the moment, downward shift, upward shift and scaled flat period the counts are 5,389, 5,372, 11,409 and 281. The flat-period computation uses the integer recurrence for 2^i qᵢ to remove denominators. No restrictions on k or u enter these polynomial comparisons.

**Remaining inputs for the Haar theorem.** No theorem here derives the original Haar integral from the Weyl formula, differentiates its moving integration cycle, or proves Stokes' theorem for that integrand. The distribution-valued Bernstein–Gel'fand continuation and its pole bounds are used in the paper and have not been formalized here. The analytic implications in `Laurent` specify their assumptions in the theorem types. Equivalence of the two operators on germs by itself does not establish that the Haar moment solves either equation.

### Section 4.3

* [Cone](Cue/Cone.lean) proves the three endpoint denominators, separation from competing poles, limits with factors 1, 1/2 and 1, local coordinate identities and the pointwise recombination of the two angular weights. The nonresonance hypothesis excludes exactly the parameters for which 4k or 3k is an integer.
* [Mellin](Cue/Mellin.lean) and [MellinGamma](Cue/MellinGamma.lean) reduce the split beta expressions by Euler reflection, establish nonzero denominators, and prove the gamma expressions give the two ratios 2 cos(πk) and −cot(πk). `angular_original` identifies the angular integral on Re k < −5/2. `angular_meromorphic` proves meromorphy of its continuation. `pairExterior` checks the exterior normalization of the pair contribution.
* [MellinFirst](Cue/MellinFirst.lean) proves sign invariance of the frozen weight and nonvanishing of the explicit exterior expression (4.3). `modelRatios` collects the three ratios for the local expressions. `connectionRatios` applies them to amplitudes satisfying the explicit `ResidueData` record.

**Remaining inputs for (4.5).** The link between the original Haar integral, the local Mellin models and the Frobenius amplitudes is a hypothesis. This includes the chart decomposition, the expansion with its uniform integrated remainder and identification of the residues. The first model uses a common operation on the sign-independent weight and its stated exterior normalization. Resonant limits are outside these theorems.

## Trust boundary

The sparse calculator's correctness, analytic arguments and general formulas are checked with only the usual Lean axioms `propext`, `Classical.choice` and `Quot.sound`. Eight calls to `native_decide` are isolated in [Certificates.lean](Cue/Certificates.lean). Results depending on those calculations additionally trust `Lean.ofReduceBool` and `Lean.trustCompiler`. The audit rejects other axioms for its listed theorems, including `sorryAx`. The source has no placeholder proofs or new axioms.

The [verification record](verification.txt) describes the tested environment and a negative control. The manuscript's other results, including generic minimality, the differential Galois group, the geometric statements and the zero-density formulas, are outside this certificate set.
