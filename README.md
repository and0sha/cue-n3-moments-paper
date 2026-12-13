# Non-Integer Moments of the Derivative of $\mathrm{U}(3)$ Characteristic Polynomials

**Picard–Fuchs Equations, Differential Galois Group, Calabi–Yau Threefold Geometry, and Radial Zero Density**

This repository contains a complete academic research paper (LaTeX source + compiled PDF), exact symbolic operator data, and a standalone reproducible Python verification suite addressing the CUE $N = 3$ non-integer derivative moments problem:

$$M_{3,k}(r) = \mathcal{M}_3(k; s) := \mathbb{E}_{U \in \mathrm{U}(3)}\!\left[\left|\Lambda'_3(\sqrt{s})\right|^{2k}\right], \qquad \Lambda_3(z) = \prod_{j=1}^3 (1 - z e^{-i\theta_j}), \qquad s = r^2 \ge 0,$$

posed in the research exposition by [Easy Riders](https://www.youtube.com/watch?v=qv3XWt0PhH8).

---

## Main Results

1. **Exact Steiner Deltoid Integral, Convergence, and Holomorphicity at $s = 0$:**
   - Reduces $\mathcal{M}_3(k; s)$ to a $3$-dimensional integral over $\mathcal{D} \times S^1$ converging absolutely iff $\operatorname{Re}(k) > -1$ on $[0, 1)$, $\operatorname{Re}(k) > -\frac{5}{4}$ at $s = 1$, and for all $k \in \mathbb{C}$ on $s > 1$.
   - Proves holomorphicity on $\{|s| < \frac{1}{9}\}$ (unlike $N = 2$, the $s^{2k+2}$ branch term cancels identically via Gauss's ${}_2F_1(1)$ identity) and replaces the four-fold nested sum representation by an $O(n)$ recurrence.

2. **Minimal Order-6 Picard–Fuchs ODE $L(k)$, Maximal Galois Group, and Non-Reducibility:**
   - Reconstructs the unique minimal Fuchsian operator $L(k) \in \mathbb{Z}[k, s]\langle\theta_s\rangle$ of order $6$ and degree $11$ with six genuine regular singularities $\{0, \frac{1}{9}, \frac{1}{4}, \frac{1}{3}, 1, \infty\}$ and five apparent singularities.
   - Proves algebraically that $G_{\mathrm{diff}}(L(k)) = \mathrm{GL}_6(\mathbb{C})$ for generic irrational $k$, excludes all rational pullbacks of $\le 3$-singular-point Fuchsian ODEs (including all ${}_pF_q$ and Heun equations), and proves a calibrated exclusion theorem ruling out all bivariate Appell/Horn systems, all $F_D^{(n)}$, all parametrically reducible rank-$\le 6$ subfactors of $F_A^{(3)}, F_B^{(3)}, F_C^{(3)}$, and all $S_2$-symmetric slices thereof.
   - Establishes the $5$-interval connection structure, closed-form $s = 1$ $\Gamma$-amplitudes, deterministically certified order-$5$ contiguity operators $S_\pm(k)$ ($k \mapsto k \pm 1$), and exterior ($s > 1$) $\Gamma_0(6)$ elliptic closed forms for $k \in \{-3, -4, -5, -6, -7\}$ (a pure single-$E(m)$ formula at $k = -3$), while showing $F_{-9/2}(u) \neq (1-u)^{-9}$ (minimal ODE $(5, 16)$).

3. **Half-Integer $\mathrm{Sp}_4$ Duality, Calabi–Yau Double Octic $\widetilde{Y}_u$, and Conifold Modularity:**
   - Resolves the $\mathrm{Sp}_4$ structure at $k = \pm\frac{1}{2}$: $R_4(\pm\frac{1}{2})$ is not scalarly self-adjoint ($b_1 - b_2' \neq 0$), yet possesses unique rational symplectic forms $J_{\pm 1/2}(u)$ in $\bigwedge^2 R_4^*$ and explicit $\mathcal{D}$-module isomorphisms to a canonical formally self-adjoint Calabi–Yau operator $\mathcal{L}_4^{\mathrm{CY}}$.
   - Derives the exact principally polarized $\mathrm{Sp}_4(\mathbb{Z})$ monodromy group, classifies all $64$ invariant $\mathbb{Z}$-lattices, and explains $c_3 = +80$ via a $\mathbb{Z}/3\mathbb{Z}$-Brauer torsion shift ($n_{0,1} = 72$, certified by a type $\mathrm{II}_b$ $K$-point at $u = \infty$ with $\mathrm{SNF}(M_\infty - I) = [1, 3, 0, 0]$).
   - Constructs the explicit double octic $Y_u \subset \mathbb{P}(1,1,1,1,4)$ with crepant resolution $\widetilde{Y}_u$ having exact Hodge numbers $(h^{1,1}, h^{2,1}) = (25, 1)$ ($\chi = +48$), verifies smooth degree-$4$ Euler factors through $q = p^3$, and identifies all three conifold fibers across $5 \le p \le 79$ and $q = p^2$ with unique rigid weight-$4$ Hecke newforms:
     - $u = 4 \longleftrightarrow \texttt{15.4.a.a}$ ($N = 15$),
     - $u = 9 \longleftrightarrow \texttt{40.4.a.b}$ ($N = 40$),
     - $u = 3 \longleftrightarrow \texttt{72.4.a.d}$ ($N = 72$, two $\mathbb{Q}$-rational nodes with projective defect $\delta = 1$).

4. **Closed-Form Radial Zero Density $\rho_3(s)$ and Jensen Derivative $A_3(s)$:**
   - Derives Smyth's Mahler-measure closed form for $A_3(0)$, exact Legendre complete elliptic integral $(K, E, \Pi)$ formulas for $\rho_3(s)$ on $(0, \frac{1}{9})$ and $(\frac{1}{9}, 1)$, the symmetric $s = \frac{1}{9}$ logarithmic cusp $+\frac{1296}{\pi^2}(s - \frac{1}{9})\log|s - \frac{1}{9}|$, the $1/k$-resonance derivation of $[t^7]\rho_3(1 - t) = -\frac{27\sqrt{3}}{256\pi}$, and the full factorization of $L^{(s)}(0)$ down to an order-$2$ elliptic operator $R_2$.

---

## Repository Contents

```text
.
├── paper/
│   ├── main.tex               # Self-contained LaTeX source (core AMS packages only)
│   └── main.pdf               # Compiled 26-page academic preprint
├── data/
│   ├── operator_L_u.txt       # Exact integer polynomials p_0..p_6(u; k) of L^(u)(k)
│   └── operator_L_s.txt       # Exact integer polynomials Q_0..Q_6(s; k) of L^(s)(k)
├── verify_all_results.py      # Standalone 8-suite symbolic & numerical verification script
└── README.md
```

---

## Reproducing the Verification & Paper

### 1. Run the Verification Suite

Requires Python 3.9+ with `sympy`, `numpy`, `scipy`, and `mpmath`:

```bash
pip install sympy numpy scipy mpmath
python verify_all_results.py
```

All 8 verification suites run in ~70 seconds and exit with code `0` (`ALL 8 VERIFICATION SUITES PASSED`).

### 2. Compile the LaTeX Paper

`paper/main.tex` uses only standard core LaTeX/AMS packages (`amsmath`, `amssymb`, `amsthm`, `lmodern`, `array`, `tabularx`, `graphicx`, `xcolor`, `url`, `hyperref`) so it compiles cleanly on any minimal TeX installation or Overleaf:

```bash
cd paper
pdflatex main.tex
pdflatex main.tex
```
