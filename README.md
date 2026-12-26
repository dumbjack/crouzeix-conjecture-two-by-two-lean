# Crouzeix's Conjecture for 2×2 Matrices (Lean 4)

A complete, sorry-free Lean 4 formalization of **Crouzeix's 2004 theorem** proving Crouzeix's conjecture for all $2 \times 2$ complex matrices, targeting `CrouzeixConjecture.crouzeix_conjecture.variants.two_by_two` from [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures).

**Formalized by Gemini Neon**, maintained by **洪浩淼 (Hong Haomiao)** (`@dumbjack`).

## Statement

For every continuous linear operator $T : \mathbb{C}^2 \to \mathbb{C}^2$ (on `EuclideanSpace ℂ (Fin 2)`) and every complex polynomial $p \in \mathbb{C}[X]$,

$$\|p(T)\| \le 2 \sup_{z \in W(T)} |p(z)|,$$

where $W(T) = \{ \langle x, T x \rangle \mid \|x\| = 1 \}$ is the numerical range of $T$.

```lean
def numericalRange {n : ℕ}
    (T : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) : Set ℂ :=
  {z | ∃ x : EuclideanSpace ℂ (Fin n), ‖x‖ = 1 ∧ ⟪x, T x⟫ = z}

theorem crouzeix_conjecture.variants.two_by_two
    (T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) (p : ℂ[X]) :
    ‖aeval T p‖ ≤ 2 * sSup ((fun z => ‖p.eval z‖) '' numericalRange T)
```

## Proof Architecture

The proof follows Crouzeix (2004) and Szegő's (1950) explicit conformal map of an ellipse onto the unit disk (via the Joukowsky–annulus lift), organized into five modules (3,096 lines of Lean 4):

- **`Solution/Basic.lean`** (545 lines): `numericalRange`, unitary invariance of $W(T)$ and $\|p(T)\|$, $2 \times 2$ Schur upper-triangularization (`exists_schur_upperTri`), explicit polynomial evaluation formulas for diagonal, repeated-eigenvalue, and involution-normalized upper-triangular operators, operator norm characterization (`norm_upperTri_le_two`), and the algebraic reduction (`two_point_algebraic_bound`).
- **`Solution/RepeatedCase.lean`** (227 lines): Repeated-eigenvalue case ($\lambda_1 = \lambda_2$), proving that $W(\mathrm{upperTri}(\lambda, \lambda, c))$ contains the closed disk $\overline{D}(\lambda, c/2)$ and applying Cauchy's derivative estimate via the Schwarz–Pick inequality.
- **`Solution/SzegoMap.lean`** (773 lines): Distinct-eigenvalue normalization $A_0 = \mathrm{upperTri}(1, -1, 2b)$ ($b > 0$), Joukowsky map $\tau(w) = \frac{1}{2}(w + w^{-1})$ mapping the annulus $A_\rho = \{\rho^{-1} < |w| < \rho\}$ ($\rho = b + \sqrt{b^2+1}$) onto the interior of the elliptical numerical range $W(A_0)$, and Szegő's explicit alternating power series $\phi(w) = \sum_{n=0}^{\infty} \frac{(-1)^n (w^{2n+1} + w^{-(2n+1)})}{\rho^{2n+1} + \rho^{-(2n+1)}}$ with $|\phi(w)| = 1$ on $|w| = \rho^{\pm 1}$, focal value $\alpha = \phi(1) \in (0, 1)$, and the key sharp inequality $4 b \alpha < 1 + \alpha^2$.
- **`Solution/AnnulusArgument.lean`** (1,331 lines): Contour-integral argument principle on the annulus $A_\rho$ proving that $\phi(w) + \alpha$ has a unique double zero at $w = -1$ (and no other zeros in $A_\rho$), yielding the Blaschke-quotient Schwarz–Pick bound $|q(1) - q(-1)| / |1 - \overline{q(-1)} q(1)| \le \frac{2\alpha}{1+\alpha^2}$ (`crouzeix_two_point_schwarz_pick`).
- **`Solution.lean`** (220 lines): Affine and unitary reduction from general $2 \times 2$ operators to the diagonal, repeated-eigenvalue, and normalized distinct-eigenvalue cases, completing `CrouzeixConjecture.crouzeix_conjecture.variants.two_by_two`.

## Verification

- **Toolchain**: `leanprover/lean4:v4.36.0`
- **Mathlib**: `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- **Build**: `lake build Challenge Solution` — 0 errors, 0 warnings in `Solution`, 0 `sorry`
- **Axioms**: `#print axioms CrouzeixConjecture.crouzeix_conjecture.variants.two_by_two` depends strictly on `[propext, Classical.choice, Quot.sound]`
- **Statement parity**: `set_option pp.all true` diff between `Challenge` and `Solution` on `numericalRange` and `crouzeix_conjecture.variants.two_by_two` is **0 lines** (100% identical).

## References

- M. Crouzeix, *Bounds for analytical functions of matrices*, Integral Equations and Operator Theory **48** (2004), 461–477.
- G. Szegő, *Conformal mapping of the interior of an ellipse onto a circle*, American Mathematical Monthly **57** (1950), 474–478.
- Problem statement sourced from [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Wikipedia/CrouzeixConjecture.lean).

## Attribution & License

- **AI Formalization**: Gemini Neon
- **Author / Maintainer**: 洪浩淼 (Hong Haomiao) (`@dumbjack`, `281856524+dumbjack@users.noreply.github.com`)
- **License**: Apache-2.0
