# Non-Integer Moments of the Derivative of U(3) Characteristic Polynomials

The repository contains the [paper](paper/main.pdf), [LaTeX source](paper/main.tex), exact operator data, Lean proofs, executable checks and a [sample run of the Python checks](verification.txt). The two operator files are unchanged from [7e6b5cf](https://github.com/and0sha/cue-n3-moments-paper/tree/7e6b5cfcf7a3b6937ac47154d35db9108f39a531).

## Lean 4 certificates

[Cue.Theorem31.complete](lean/Cue/Theorem31.lean) proves Theorem 3.1 for the derivative of the characteristic polynomial of a Haar-distributed matrix in $U(3)$. It has no hypotheses. Its only axioms are `propext`, `Classical.choice` and `Quot.sound`. The stock Lean checker can replay it from an empty environment with `lake env leanchecker --fresh -v Cue.Theorem31` in `lean/`. The [proof guide](lean/THEOREM31.md) gives a short build procedure, maps each clause to its Lean statement and explains how the matrix integral is identified with the Weyl moment.

Both equations in (3.2) hold classically on $0<s<1$, $s\ne 1/9$, for $\Re k>-1$, including $s=1/4,1/3$. The extension at the origin is jointly holomorphic for $\Re k>-1$ and $|s|<1/9$. The distributional theorem includes both critical radii, a unique meromorphic continuation to the full complex plane and the homogeneous equations for the leading distributions at poles. The [order-seven shift](lean/descent/README.md) confines possible poles to $-1-j/4$ for integers $j\ge 0$ and bounds their orders by four.

[ExteriorCertificate.unit_interval](lean/Cue/ExteriorCertificate.lean) takes an arbitrary complex $k$ and constructs the meromorphic Mellin transform of the exterior moment on $(0,1]$. It gives every principal part, including at resonances. The poles have order at most three, and at most two in $\Re w>0$. The same result holds on every $(0,R]$ for $R>0$.

For every complex $k$ with $3k,4k\notin\mathbb Z$, [AbsolutePhysical.characterize](lean/Cue/AbsolutePhysical.lean) identifies the three exterior Weyl coefficients with (4.3), (4.4) and the beta product after (4.5). [ExteriorFinal.absolute](lean/Cue/ExteriorFinal.lean) gives a convergent expansion at $s=1^+$ without a lower bound on $\Re k$. The [proof guide](lean/ABSOLUTE.md) also covers the leading logarithms and double Mellin poles at $k=-4,-5/2,-5/4$.

For $\Re k>-1$ with $3k,4k\notin\mathbb Z$, Lean proves [pointwise convergent expansions with all six coefficients](lean/Cue/AbsoluteConnection.lean) of the Weyl moment on both sides of $s=1$ with four common series and an error bound at every order. The three singular coefficients are Mellin residues. [UnitConnection.eq45](lean/Cue/UnitConnection.lean) proves all three trigonometric ratios pointwise, including nonvanishing of the exterior coefficients. [CompleteRatios](lean/Cue/CompleteRatios.lean) proves the three identities of absolutely convergent integrals. All principal parts cancel after the corresponding signed subtraction at each shifted Mellin point. See the [Lean guide](lean/README.md), [axiom audit](lean/audit/Audit.lean) and [verification record](lean/verification.txt).

## Equation (3.2)

Theorem 3.1 proves (3.2) as a meromorphic identity of distributions on the entire positive axis for every complex parameter. The algebraic part uses a six-variable polynomial identity. The proof handles the moving integration torus, the zeros of the integrand, Stokes' theorem and analytic continuation in the parameter.

* For `s > 1` the classical equation holds for every complex `k`.
* For `0 < s < 1` away from `1/9` the classical equation holds for `Re k > -1` and extends meromorphically in `k`. This includes `s = 1/4` and `1/3`. At zero use the holomorphic germ of Theorem 2.2.
* For `Re k > -1` the equation holds as an identity of distributions on the entire positive axis. Convergence of the value at `s = 1` for `Re k > -5/4` is a separate assertion.

The [Bernstein–Gel'fand theorem](https://doi.org/10.1007/BF01078276) applies on the product of the real line and the three circles of eigenangles. The distribution continues meromorphically through both critical radii. Its only possible poles are rational parameters at or below −1, of order at most four. At a pole of order m at k₀, the value of (k − k₀)ᵐ times the family solves the specialized homogeneous equation. The finite part can satisfy an inhomogeneous equation.

Run the polynomial certificate from the repository root with Python and SymPy.

```sh
python checks/verify_32.py
```

The expected output includes `5389 terms` and `polynomial residual is exactly zero`. The program uses exact integer arithmetic. It keeps both parameters symbolic. The formula defining the residual and the encoding of its inputs are given in the paper.

A second exact calculation differentiates in the original three root coordinates and uses Taylor coefficients to evaluate the operator. It checks 246,149 monomials per side and the seven gauge identities. This standalone check requires the optional python-flint package.

```sh
python -m pip install python-flint==0.9.0
python checks/audit_raw.py
```

## Connection at the unit circle

Proposition 4.4 derives the left-to-right amplitude ratios (4.5) by a Mellin transform in |s − 1|. For nonresonant k with Re k > −1 the three ratios are 1, 2 cos(πk) and −cot(πk) for exponents 4k + 9, 3k + 5 and 2k + 5/2, respectively. The proof separates the endpoint poles, continues the divergent angular integral by Taylor subtraction, and computes the absolute normalization by combining the double and triple coincidence charts. Resonant limits require combining the full expansions.

The numerical check uses the two separate Haar germs, equation (3.2) and the sign change at 1/9. It tests the amplitudes, their ratios and the analytic Taylor coefficients at s = 1. The first command below reproduces the run in the paper, and the second uses a lower truncation degree.

```sh
python checks/connections.py
python checks/connections.py --degree 150 --precision 145 --quadrature 62
```

## Reproduction

The 19 checks in the main driver were run with CPython 3.10.4, SymPy 1.12, NumPy 1.25.2 and mpmath 1.3.0. The version pins in [requirements.txt](requirements.txt) record that environment. Run with assertions enabled. The driver uses up to three concurrent subprocesses, reports output in a fixed order and exits with an error if any check fails.

```sh
python -m pip install -r requirements.txt
python verify_all_results.py
```

With pdfLaTeX and the Latin Modern fonts available, rebuild the paper from this directory. Repeat until cross-references stabilize.

```sh
pdflatex -no-shell-escape -halt-on-error -output-directory=paper paper/main.tex
pdflatex -no-shell-escape -halt-on-error -output-directory=paper paper/main.tex
pdflatex -no-shell-escape -halt-on-error -output-directory=paper paper/main.tex
```

## What the checks establish

The programs are in [checks](checks). See the [manuscript](paper/main.pdf) for the analytic arguments and the [Lean project](lean/README.md) for the scope and trust assumptions of the formal proofs.

| Program | Scope |
| --- | --- |
| `verify_32.py` | Full polynomial identity for (3.2) in the ring of integer polynomials in e0, e1, e2, e3, k and u |
| `local_data.py` | Operator normalization, apparent singularities, local logarithmic solution dimensions and the obstruction at u = 4 |
| `gal_exterior.py` | Indicial identities and nonzero polynomial minors for six exterior-power systems via reduction modulo 10007 |
| `verify_shifts.py` | Both symbolic companion-system maps, inverse compositions, denominators and normalization |
| `verify_period_shifts.py` | Both exact divergence identities acting directly on the physical moments |
| `elliptic.py` | Rational reductions at k = −3, −4, −5, the Heun equation and two rational solutions |
| `verify_cy_period.py` | Divergence identity for the flat period in Section 5 |
| `geom_checks.py` | Half-integer factorizations, forms, maps, ranks, matrix-group and lattice calculations, formal series and singular model |
| `analytic_checks.py`, `density.py`, `factor_zero.py`, `rad_edge.py` | Rational identities for the trace density, elliptic reductions, moment factorization at zero and edge coefficient |
| `check_integer.py` | Independent finite tests of the operator on integer moments and a polynomial-in-k series prefix |
| `rad.py`, `wall.py` | High-precision numerical connection checks from the exterior and from the origin |
| `connections.py` | Numerical checks of the two-sided formulas at s = 1 for three real parameters and one complex parameter |
| `audit_raw.py` | Optional independent polynomial calculation in root variables with python-flint |
| `geo_check.py`, `arith.py` | Character sums and finite comparisons to eigenvalues of Hecke operators on Manin symbols |
| `geo_monodromy.py` | Numerical continuation of a Frobenius basis with no certified error bound |

## Data conventions

* [operator_L_u.txt](data/operator_L_u.txt) gives p0 through p6 for the Euler derivative. [operator_L_s.txt](data/operator_L_s.txt) gives Q0 through Q6 after inversion, the substitution 2k − theta_s and multiplication by **+s^11**.
* [certificate.json](data/certificate.json), [certificate_up.json](data/certificate_up.json), [certificate_down.json](data/certificate_down.json) and [certificate_cy.json](data/certificate_cy.json) encode the four polynomial vector fields. Each `cols` value is a zero-based index in the concatenated homogeneous monomial lists of the prescribed degrees. Entries of a `coefs` block indexed by v,w multiply k^v u^w. The flat-period block indexed by v multiplies u^v.
* [shift_up.json](data/shift_up.json) and [shift_down.json](data/shift_down.json) contain the seven arrays D, B0, …, B5. Entry i,j multiplies u^i k^j. Both files take the unshifted k as input.
* [table4.txt](data/table4.txt) keeps the original table filename. Its 20 rows are Table 2 in this revision. Columns are the prime, two quadratic characters and three pairs of a character sum and a candidate eigenvalue.

## Limits of the conclusions

The equation and its generic minimality have different hypotheses. The generic differential Galois argument excludes the rationals and a finite exceptional set. Rank and local monodromy restrict possible changes of variable. A blanket exclusion of higher-rank Horn or Lauricella specializations remains open.

The four proposed monodromy matrices away from the origin are tested numerically. The finite group and lattice statements concern the displayed matrices as inputs. The proposed smooth crepant model, Hodge numbers, Brauer interpretation and modularity over all good primes require further proofs. Finite-field comparisons use Frobenius power sums at prime powers.
