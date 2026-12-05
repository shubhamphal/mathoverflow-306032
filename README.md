# Determinant as a Hamiltonian (MathOverflow 306032)

Complete, self-contained Lean 4 affirmative resolution of MathOverflow question 306032, *Determinant as a Hamiltonian* ([mathoverflow.net/questions/306032](https://mathoverflow.net/questions/306032)), posed by Ali Taghavi on July 14, 2018 (edited January 5, 2023), paired with a self-contained AMS article in [`paper/mathoverflow_306032.pdf`](paper/mathoverflow_306032.pdf) ([`paper/mathoverflow_306032.tex`](paper/mathoverflow_306032.tex)).

- **Authors:** Shubham Milind Phal and Gemini (Google DeepMind)
- **Toolchain:** `leanprover/lean4:v4.35.0-rc2` with Mathlib `v4.35.0-rc2`
- **Classification:** arXiv `math.SG`, `math.DS`, `math.DG`; MSC 2020 `37J35`, `37J30` (Primary), `15A15`, `53D05`, `70H06` (Secondary)
- **License:** Apache-2.0 (`sorry_count: 0`, `axiom_count: 0`, kernel axioms `propext`, `Classical.choice`, `Quot.sound` only, `comparator` verified with `enable_nanoda: true`)

## Main Results

For every integer $n \ge 1$, the real matrix space $M_{2n}(\mathbb{R})$ has dimension $4n^2$ and half-dimension $2n^2$. We prove that $M_{2n}(\mathbb{R})$ admits both a smooth symplectic structure $\omega_1$ under which $H = \det$ is Liouville completely integrable and a smooth symplectic structure $\omega_2$ under which $H = \det$ is not Liouville completely integrable:

1. **Dual-pair polynomial integrability in every signature (Theorems 1.1--1.2):** For every $n \ge 1$, every invertible symmetric $B \in M_{2n}(\mathbb{R})$, and every invertible skew-symmetric $\Omega \in M_{2n}(\mathbb{R})$, the exact constant symplectic form $\omega_{B, \Omega}(U, V) = \mathrm{tr}(B U \Omega V^{\mathsf{T}})$ (in particular $\omega_1 = \omega_{I_{2n}, J_{2n}}$) makes $\det$ both polynomially and smoothly completely integrable via $2n^2$ explicit commuting polynomial integrals built from nested $\mathfrak{so}(\varepsilon)$ Gelfand-Cetlin and $\mathfrak{sp}(2n, \mathbb{R})$ Mishchenko-Fomenko moment maps, transported via Sylvester and Darboux congruence.
2. **Closed-form flows and indefinite contrast (Theorem 1.3):** On $\mathrm{GL}_{2n}(\mathbb{R})$, $\gamma(t) = X_0 \exp(-t (\det X_0)(X_0^{\mathsf{T}} X_0)^{-1} J_{2n})$ integrates the $\omega_1$-flow of $\det$ globally while conserving $\det$, $X^{\mathsf{T}} X$, and $X J_{2n} X^{\mathsf{T}}$; on $M_2(\mathbb{R})$, nonzero $\omega_1$-orbits are periodic of minimal period $2\pi$, whereas nonzero $\omega_{\mathrm{diag}(1, -1), J_2}$-orbits are globally unbounded.
3. **Constant-symplectic rigidity and Williamson trichotomy on `M_2(R)` (Theorem 1.4):** Every constant symplectic form $\omega$ on $M_2(\mathbb{R})$ has $\mathrm{Pf}(\omega) \ne 0$, renders $\det$ polynomially completely integrable via a homogeneous quadratic integral, and has linear generator $L$ satisfying $\chi_L(T) = T^4 - \frac{1}{2}\mathrm{tr}(L^2) T^2 + \mathrm{Pf}(\omega)^{-2}$, falling strictly into elliptic-elliptic, hyperbolic-hyperbolic, or focus-focus (all three realized; elliptic-hyperbolic impossible).
4. **Global exact non-integrability and open `C^1` rank collapse (Theorems 1.5--1.6):** For every $n \ge 1$, a generating-function Anosov-Katok planar Hamiltonian with topologically transitive annular return map, a global branch-free Darboux chart on $\mathrm{GL}_2^+(\mathbb{R})$, and a global rescaled Schur-complement diffeomorphism yield a global smooth exact symplectic structure $\omega_2$ on $M_{2n}(\mathbb{R})$ (equal to $\omega_1$ outside a compact subset of $\mathrm{GL}_2^+(\mathbb{R})$ for $n = 1$) whose commuting $C^1$ integrals have differential rank at most $2n^2 - 1$ throughout a nonempty open set $\mathcal{V} \subseteq \mathrm{GL}_{2n}^+(\mathbb{R})$.

## Exported Theorems in `Mathoverflow306032.lean`

| Paper ref | Lean theorem | Line |
| :--- | :--- | :--- |
| Theorem 1.1 | `Mathoverflow306032.howe_dualPair_polynomial_integrability` | `L3674` |
| Theorem 1.2 | `Mathoverflow306032.factorized_constant_integrability` | `L3695` |
| Theorem 1.3 | `Mathoverflow306032.howe_dualPair_exact_flow` | `L3720` |
| Theorem 1.4 | `Mathoverflow306032.twoByTwo_constant_rigidity_and_trichotomy` | `L4635` |
| Theorem 1.5 | `Mathoverflow306032.exists_smooth_nonintegrable_symplectic` | `L7327` |
| Theorem 1.6 | `Mathoverflow306032.mathoverflow_306032` | `L7368` |

## Building and Verification

```bash
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb
lake exe cache get
lake build
bash scripts/verify-comparator.sh
```

Metadata adheres to `formalization.yaml` schema `v0.4`; all code and paper files are released under the Apache License 2.0 (see [`LICENSE`](LICENSE)).

## Registry

Prepared for submission via https://submit.palomar-registry.org/.
