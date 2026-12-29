module

public import Mathlib

@[expose] public section

/-!
# Nonuniqueness for the even `L_p` Christoffel problem, `0 ≤ p < 1`

Let `n ≥ 3` and `0 ≤ p < 1`. An origin-symmetric convex body in `ℝⁿ` with smooth boundary and positive curvature is
described by its support function `H`, an even, positively homogeneous function of degree one. On the unit sphere the sum
of the principal radii of curvature is the Laplacian `Δ H`, and the `L_p` Christoffel problem asks for `H` with
`H ^ (1 - p) * Δ H` prescribed on the sphere. The theorem says that there are two such bodies, not dilates of each other,
with the same data.
-/

open scoped ContDiff Laplacian InnerProductSpace

namespace LpChristoffel

variable {n : ℕ}

/-- `H` is the support function of an origin-symmetric convex body with smooth boundary and positive curvature: it is
even and positively homogeneous of degree one, positive and `C^∞` away from the origin, and its second derivative at a
unit vector `u` is positive definite on the hyperplane orthogonal to `u`. -/
structure IsSmoothSupport (H : EuclideanSpace ℝ (Fin n) → ℝ) : Prop where
  homogeneous : ∀ (r : ℝ) (x : EuclideanSpace ℝ (Fin n)), H (r • x) = |r| * H x
  pos : ∀ x, x ≠ 0 → 0 < H x
  smooth : ContDiffOn ℝ ∞ H {0}ᶜ
  convex : ∀ u v : EuclideanSpace ℝ (Fin n), ‖u‖ = 1 → ⟪u, v⟫_ℝ = 0 → v ≠ 0 →
    0 < iteratedFDeriv ℝ 2 H u ![v, v]

/-- **Nonuniqueness for the even `L_p` Christoffel problem.** For every `n ≥ 3` and `0 ≤ p < 1` there are two
support functions `H₁`, `H₂` of origin-symmetric smooth convex bodies with positive curvature in `ℝⁿ` such that
`H₁ ^ (1 - p) * Δ H₁ = H₂ ^ (1 - p) * Δ H₂` on the unit sphere, while `H₂` is not a multiple of `H₁`. -/
theorem exists_not_dilates (hn : 3 ≤ n) {p : ℝ} (hp : 0 ≤ p) (hp1 : p < 1) :
    ∃ H₁ H₂ : EuclideanSpace ℝ (Fin n) → ℝ, IsSmoothSupport H₁ ∧ IsSmoothSupport H₂ ∧
      (∀ u, ‖u‖ = 1 → H₁ u ^ (1 - p) * Δ H₁ u = H₂ u ^ (1 - p) * Δ H₂ u) ∧
      ∀ c : ℝ, H₂ ≠ c • H₁ := by
  sorry

end LpChristoffel
