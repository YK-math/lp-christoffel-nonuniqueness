module

public import Mathlib

@[expose] public section

/-!
# Homogeneous functions with symmetry in two coordinates

For distinct indices `i j` and a function `f` on `[0,1]` we put `H(x) = |x| f((x_i² + x_j²)/|x|²)` and compute the
second derivative and the Laplacian of `H` at unit vectors.
-/

open Filter Topology Set
open scoped ContDiff Laplacian InnerProductSpace

namespace LpChristoffel

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- `x_i² + x_j²`. -/
def qf (i j : Fin n) (x : E) : ℝ := x i ^ 2 + x j ^ 2

/-- `x_i y_i + x_j y_j`. -/
def bf (i j : Fin n) (x y : E) : ℝ := x i * y i + x j * y j

/-- The homogeneous function `|x| f((x_i² + x_j²)/|x|²)`. -/
noncomputable def hom (i j : Fin n) (f : ℝ → ℝ) (x : E) : ℝ := ‖x‖ * f (qf i j x / ‖x‖ ^ 2)

/-- The second derivative along lines determines the second Fréchet derivative on the diagonal. -/
lemma iteratedFDeriv_two_of_line {F : E → ℝ} {u v : E} (hF : ContDiffAt ℝ 2 F u) {φ : ℝ → ℝ} {d : ℝ}
    (h1 : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt (fun t : ℝ => F (u + t • v)) (φ t) t) (h2 : HasDerivAt φ d 0) :
    iteratedFDeriv ℝ 2 F u ![v, v] = d := by
  rw [iteratedFDeriv_two_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have line : ∀ t : ℝ, HasDerivAt (fun t : ℝ => u + t • v) v t := fun t => by
    simpa using ((hasDerivAt_id t).smul_const v).const_add u
  have c0 : Tendsto (fun t : ℝ => u + t • v) (𝓝 0) (𝓝 u) := by
    simpa using (line 0).continuousAt.tendsto
  have e1 : ∀ᶠ y in 𝓝 u, DifferentiableAt ℝ F y := by
    filter_upwards [hF.eventually (by simp)] with y hy using hy.differentiableAt (by simp)
  have e2 : φ =ᶠ[𝓝 0] fun t => fderiv ℝ F (u + t • v) v := by
    filter_upwards [h1, c0.eventually e1] with t ht hd
    exact ht.unique (hd.hasFDerivAt.comp_hasDerivAt t (line t))
  have d1 : DifferentiableAt ℝ (fderiv ℝ F) u :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have d2 : HasDerivAt (fun t : ℝ => fderiv ℝ F (u + t • v)) (fderiv ℝ (fderiv ℝ F) u v) 0 := by
    have h : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) u) (u + (0:ℝ) • v) := by
      rw [zero_smul, add_zero]; exact d1.hasFDerivAt
    exact h.comp_hasDerivAt (0:ℝ) (line 0)
  have d3 := d2.clm_apply (hasDerivAt_const (0:ℝ) v)
  simp only [map_zero, add_zero] at d3
  exact ((h2.congr_of_eventuallyEq e2.symm).unique d3).symm

lemma qf_nonneg (i j : Fin n) (x : E) : 0 ≤ qf i j x := by unfold qf; positivity

lemma sum_pair {i j : Fin n} (hij : i ≠ j) (g : Fin n → ℝ) (hg : ∀ k, 0 ≤ g k) : g i + g j ≤ ∑ k, g k := by
  rw [← Finset.sum_pair hij]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ => hg k

lemma qf_le {i j : Fin n} (hij : i ≠ j) (x : E) : qf i j x ≤ ‖x‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  exact sum_pair hij (fun k => x k ^ 2) fun k => sq_nonneg _

lemma quot_mem {i j : Fin n} (hij : i ≠ j) {x : E} (hx : x ≠ 0) : qf i j x / ‖x‖ ^ 2 ∈ Icc (0:ℝ) 1 := by
  have : 0 < ‖x‖ ^ 2 := by positivity
  exact ⟨div_nonneg (qf_nonneg i j x) this.le, (div_le_one this).2 (qf_le hij x)⟩

lemma hom_smul (i j : Fin n) (f : ℝ → ℝ) (r : ℝ) (x : E) : hom i j f (r • x) = |r| * hom i j f x := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp [hom]
  · have h1 : qf i j (r • x) = r ^ 2 * qf i j x := by simp [qf]; ring
    have h2 : ‖r • x‖ ^ 2 = r ^ 2 * ‖x‖ ^ 2 := by rw [norm_smul, mul_pow]; simp
    unfold hom
    rw [h1, h2, mul_div_mul_left _ _ (pow_ne_zero 2 hr), norm_smul, Real.norm_eq_abs, mul_assoc]

lemma hom_pos {i j : Fin n} (hij : i ≠ j) {f : ℝ → ℝ} (hf : ∀ s ∈ Icc (0:ℝ) 1, 0 < f s) {x : E} (hx : x ≠ 0) :
    0 < hom i j f x := mul_pos (norm_pos_iff.2 hx) (hf _ (quot_mem hij hx))

lemma contDiffAt_hom {i j : Fin n} (hij : i ≠ j) {f : ℝ → ℝ} (hf : ∀ s ∈ Icc (0:ℝ) 1, ContDiffAt ℝ ∞ f s) {x : E}
    (hx : x ≠ 0) : ContDiffAt ℝ ∞ (hom i j f) x := by
  have h1 : ContDiffAt ℝ ∞ (fun x : E => ‖x‖) x := contDiffAt_norm ℝ hx
  have h2 : ContDiff ℝ ∞ (qf i j : E → ℝ) := by unfold qf; fun_prop
  have h3 : ContDiffAt ℝ ∞ (fun x : E => qf i j x / ‖x‖ ^ 2) x :=
    h2.contDiffAt.div (h1.pow 2) (by positivity)
  exact h1.mul (ContDiffAt.comp x (hf _ (quot_mem hij hx)) h3)

lemma hasDerivAt_quad (x y z t : ℝ) :
    HasDerivAt (fun t : ℝ => x + 2 * y * t + z * t ^ 2) (2 * y + 2 * z * t) t :=
  ((((hasDerivAt_id' t).const_mul (2 * y)).const_add x).add (((hasDerivAt_id' t).pow 2).const_mul z)).congr_deriv
    (by simp; ring)

lemma two_le_infty : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.2 le_top

lemma hasDerivAt_deriv {f : ℝ → ℝ} {s : ℝ} (hf : ContDiffAt ℝ ∞ f s) :
    HasDerivAt (deriv f) (deriv (deriv f) s) s := by
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ f) s := (hf.of_le two_le_infty).fderiv_right (by norm_num)
  have h2 : ContDiffAt ℝ 1 (deriv f) s := by
    have := h1.clm_apply (contDiffAt_const (c := (1:ℝ)))
    simpa using this
  exact (h2.differentiableAt (by simp)).hasDerivAt

/-- The second derivative of `hom i j f` at a unit vector. -/
lemma hom_second {i j : Fin n} (hij : i ≠ j) {f : ℝ → ℝ} (hf : ∀ s ∈ Icc (0:ℝ) 1, ContDiffAt ℝ ∞ f s) {u : E}
    (hu : ‖u‖ = 1) (v : E) :
    iteratedFDeriv ℝ 2 (hom i j f) u ![v, v] =
      (‖v‖ ^ 2 - ⟪u, v⟫_ℝ ^ 2) * f (qf i j u)
        + 4 * (bf i j u v - qf i j u * ⟪u, v⟫_ℝ) ^ 2 * deriv (deriv f) (qf i j u)
        + (2 * qf i j v - 2 * qf i j u * ‖v‖ ^ 2 - 4 * ⟪u, v⟫_ℝ * (bf i j u v - qf i j u * ⟪u, v⟫_ℝ)) *
          deriv f (qf i j u) := by
  have u0 : u ≠ 0 := by rintro rfl; simp at hu
  have hs : qf i j u ∈ Icc (0:ℝ) 1 := by simpa [hu] using quot_mem hij u0
  set s := qf i j u with hsdef
  set c := ⟪u, v⟫_ℝ with hc
  set P := bf i j u v with hP
  set V := ‖v‖ ^ 2 with hV
  set W := qf i j v with hW
  set α : ℝ → ℝ := fun t => 1 + 2 * c * t + V * t ^ 2 with hα
  set κ : ℝ → ℝ := fun t => s + 2 * P * t + W * t ^ 2 with hκ
  have eα : ∀ t : ℝ, ‖u + t • v‖ ^ 2 = α t := fun t => by
    rw [norm_add_sq_real, hu, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]; simp only [hα]; ring
  have eκ : ∀ t : ℝ, qf i j (u + t • v) = κ t := fun t => by
    simp only [hκ, hsdef, hP, hW, qf, bf, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have dα : ∀ t, HasDerivAt α (2 * c + 2 * V * t) t := hasDerivAt_quad 1 c V
  have dκ : ∀ t, HasDerivAt κ (2 * P + 2 * W * t) t := hasDerivAt_quad s P W
  have α0 : α 0 = 1 := by simp [hα]
  have κ0 : κ 0 = s := by simp [hκ]
  have αpos : ∀ᶠ t in 𝓝 (0:ℝ), 0 < α t := (dα 0).continuousAt.eventually (lt_mem_nhds (by rw [α0]; norm_num))
  have fs := hf s hs
  have dσ : ∀ t, 0 < α t → HasDerivAt (fun t => κ t / α t)
      (((2 * P + 2 * W * t) * α t - κ t * (2 * c + 2 * V * t)) / α t ^ 2) t := fun t ht =>
    (dκ t).div (dα t) ht.ne'
  have σ0 : Tendsto (fun t => κ t / α t) (𝓝 0) (𝓝 s) := by
    have := (dσ 0 (by rw [α0]; norm_num)).continuousAt.tendsto
    simpa [α0, κ0] using this
  have fd : ∀ᶠ y in 𝓝 s, HasDerivAt f (deriv f y) y := by
    filter_upwards [(fs.of_le (m := 1) (by simp)).eventually (by simp)] with y hy
    exact (hy.differentiableAt (by simp)).hasDerivAt
  have fdd : HasDerivAt (deriv f) (deriv (deriv f) s) s := hasDerivAt_deriv fs
  refine iteratedFDeriv_two_of_line ((contDiffAt_hom hij hf u0).of_le two_le_infty)
    (φ := fun t => (2 * c + 2 * V * t) / (2 * √(α t)) * f (κ t / α t) +
      √(α t) * (deriv f (κ t / α t) * (((2 * P + 2 * W * t) * α t - κ t * (2 * c + 2 * V * t)) / α t ^ 2))) ?_ ?_
  · filter_upwards [αpos, σ0.eventually fd] with t ht hd
    have e : (fun t : ℝ => hom i j f (u + t • v)) = fun t => √(α t) * f (κ t / α t) := by
      funext t
      unfold hom
      rw [← eα, ← eκ, Real.sqrt_sq (norm_nonneg _)]
    rw [e]
    exact ((dα t).sqrt ht.ne').mul (hd.comp t (dσ t ht))
  · have a0 : (α 0) ≠ 0 := by rw [α0]; norm_num
    have r0 : √(α 0) = 1 := by rw [α0, Real.sqrt_one]
    have dr := (dα 0).sqrt a0
    have dl : ∀ x y : ℝ, HasDerivAt (fun t : ℝ => x + 2 * y * t) (2 * y) 0 := fun x y => by
      simpa using ((hasDerivAt_id (0:ℝ)).const_mul (2 * y)).const_add x
    have dσ0 := dσ 0 (by rw [α0]; norm_num)
    have q0 : κ 0 / α 0 = s := by rw [α0, κ0, div_one]
    have f1 : HasDerivAt f (deriv f s) (κ 0 / α 0) := by rw [q0]; exact fd.self_of_nhds
    have f2 : HasDerivAt (deriv f) (deriv (deriv f) s) (κ 0 / α 0) := by rw [q0]; exact fdd
    have g1 := f1.comp (0:ℝ) dσ0
    have g2 := f2.comp (0:ℝ) dσ0
    have t1 := ((dl (2 * c) V).div (dr.const_mul 2) (by rw [r0]; norm_num)).mul g1
    have t2 := dr.mul (g2.mul ((((dl (2 * P) W).mul (dα 0)).sub ((dκ 0).mul (dl (2 * c) V))).div ((dα 0).pow 2)
      (pow_ne_zero 2 a0)))
    refine (t1.add t2).congr_deriv ?_
    simp only [Pi.div_apply, Pi.mul_apply, Pi.sub_apply, Pi.pow_apply, Function.comp_apply, α0, κ0]
    norm_num
    ring

/-- The Laplacian of `hom i j f` at a unit vector. -/
lemma hom_laplacian {i j : Fin n} (hij : i ≠ j) {f : ℝ → ℝ} (hf : ∀ s ∈ Icc (0:ℝ) 1, ContDiffAt ℝ ∞ f s) {u : E}
    (hu : ‖u‖ = 1) :
    Δ (hom i j f) u = 4 * qf i j u * (1 - qf i j u) * deriv (deriv f) (qf i j u)
      + (4 - 2 * n * qf i j u) * deriv f (qf i j u) + (n - 1) * f (qf i j u) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin n) ℝ)]
  simp only [hom_second hij hf hu]
  have hs2 : ∑ k, u k ^ 2 = 1 := by rw [← EuclideanSpace.real_norm_sq_eq, hu, one_pow]
  set s := qf i j u with hs
  set d1 := deriv f s
  set d2 := deriv (deriv f) s
  let δ : Fin n → Fin n → ℝ := fun a k => if k = a then 1 else 0
  have sδ : ∀ a, ∑ k, δ a k = 1 := fun a => by simp [δ]
  have key : ∀ k, (‖EuclideanSpace.basisFun (Fin n) ℝ k‖ ^ 2 - ⟪u, EuclideanSpace.basisFun (Fin n) ℝ k⟫_ℝ ^ 2) * f s
        + 4 * (bf i j u (EuclideanSpace.basisFun (Fin n) ℝ k) -
          s * ⟪u, EuclideanSpace.basisFun (Fin n) ℝ k⟫_ℝ) ^ 2 * d2
        + (2 * qf i j (EuclideanSpace.basisFun (Fin n) ℝ k) - 2 * s * ‖EuclideanSpace.basisFun (Fin n) ℝ k‖ ^ 2 -
          4 * ⟪u, EuclideanSpace.basisFun (Fin n) ℝ k⟫_ℝ * (bf i j u (EuclideanSpace.basisFun (Fin n) ℝ k) -
          s * ⟪u, EuclideanSpace.basisFun (Fin n) ℝ k⟫_ℝ)) * d1 =
      (f s - 2 * s * d1) + (-f s + 4 * s ^ 2 * d2 + 4 * s * d1) * u k ^ 2
        + (u i ^ 2 * (4 * d2 * (1 - 2 * s) - 4 * d1) + 2 * d1) * δ i k
        + (u j ^ 2 * (4 * d2 * (1 - 2 * s) - 4 * d1) + 2 * d1) * δ j k := fun k => by
    have e1 : ‖EuclideanSpace.basisFun (Fin n) ℝ k‖ = 1 := (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.1 k
    have e2 : ⟪u, EuclideanSpace.basisFun (Fin n) ℝ k⟫_ℝ = u k := by simp [EuclideanSpace.inner_single_right]
    have e3 : bf i j u (EuclideanSpace.basisFun (Fin n) ℝ k) = u i * δ i k + u j * δ j k := by
      simp [bf, δ, eq_comm]
    have e4 : qf i j (EuclideanSpace.basisFun (Fin n) ℝ k) = δ i k + δ j k := by
      simp [qf, δ, eq_comm]
    rw [e1, e2, e3, e4]
    by_cases h1 : k = i
    · subst h1
      simp only [δ, ite_true, ite_eq_right hij]; ring
    · by_cases h2 : k = j
      · subst h2
        simp only [δ, ite_true, ite_eq_right h1]; ring
      · simp only [δ, ite_eq_right h1, ite_eq_right h2]; ring
  rw [Finset.sum_congr rfl fun k _ => key k]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, sδ, hs2, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  have : s = u i ^ 2 + u j ^ 2 := hs
  linear_combination (4 * d2 * (1 - 2 * s) - 4 * d1) * this.symm

/-- Positivity of the second derivative on the hyperplane orthogonal to `u`. -/
lemma hom_convex {i j : Fin n} (hij : i ≠ j) {f : ℝ → ℝ} (hf : ∀ s ∈ Icc (0:ℝ) 1, ContDiffAt ℝ ∞ f s)
    (hA : ∀ s ∈ Icc (0:ℝ) 1, 0 < f s + 2 * (1 - s) * deriv f s)
    (hB : ∀ s ∈ Icc (0:ℝ) 1, 0 < f s - 2 * s * deriv f s)
    (hC : ∀ s ∈ Icc (0:ℝ) 1, 0 < f s + 2 * (1 - 2 * s) * deriv f s + 4 * s * (1 - s) * deriv (deriv f) s)
    {u v : E} (hu : ‖u‖ = 1) (huv : ⟪u, v⟫_ℝ = 0) (hv : v ≠ 0) :
    0 < iteratedFDeriv ℝ 2 (hom i j f) u ![v, v] := by
  rw [hom_second hij hf hu, huv]
  have u0 : u ≠ 0 := by rintro rfl; simp at hu
  have hs : qf i j u ∈ Icc (0:ℝ) 1 := by simpa [hu] using quot_mem hij u0
  have vq := qf_le hij v
  have vpos : 0 < ‖v‖ ^ 2 := by positivity
  have p1 : bf i j u v ^ 2 ≤ qf i j u * qf i j v := by
    unfold bf qf; nlinarith [sq_nonneg (u i * v j - u j * v i)]
  have p2 : bf i j u v ^ 2 ≤ (1 - qf i j u) * (‖v‖ ^ 2 - qf i j v) := by
    set R := ({i, j} : Finset (Fin n))ᶜ
    have sp : ∀ g : Fin n → ℝ, ∑ k, g k = (g i + g j) + ∑ k ∈ R, g k := fun g => by
      rw [← Finset.sum_pair hij, Finset.sum_add_sum_compl]
    have a1 : 1 - qf i j u = ∑ k ∈ R, u k ^ 2 := by
      have := sp fun k => u k ^ 2
      rw [← EuclideanSpace.real_norm_sq_eq, hu] at this
      unfold qf; linarith
    have a2 : ‖v‖ ^ 2 - qf i j v = ∑ k ∈ R, v k ^ 2 := by
      have := sp fun k => v k ^ 2
      rw [← EuclideanSpace.real_norm_sq_eq] at this
      unfold qf; linarith
    have a3 : bf i j u v = -∑ k ∈ R, u k * v k := by
      have := sp fun k => u k * v k
      have h : ⟪u, v⟫_ℝ = ∑ k, u k * v k := by simp [PiLp.inner_apply, mul_comm]
      rw [← h, huv] at this
      unfold bf; linarith
    rw [a1, a2, a3, neg_sq]
    exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have A := hA _ hs
  have B := hB _ hs
  have C := hC _ hs
  have q0 := qf_nonneg i j v
  set s := qf i j u
  set P := bf i j u v
  set W := qf i j v
  set V := ‖v‖ ^ 2
  set d1 := deriv f s
  set d2 := deriv (deriv f) s
  have goal : (V - 0 ^ 2) * f s + 4 * (P - s * 0) ^ 2 * d2 + (2 * W - 2 * s * V - 4 * 0 * (P - s * 0)) * d1 =
      W * (f s + 2 * (1 - s) * d1) + (V - W) * (f s - 2 * s * d1) + 4 * P ^ 2 * d2 := by ring
  rw [goal]
  have base : 0 < W * (f s + 2 * (1 - s) * d1) + (V - W) * (f s - 2 * s * d1) := by
    rcases q0.eq_or_lt with h | h
    · rw [← h]; have := mul_pos vpos B; linarith
    · have := mul_pos h A
      have := mul_nonneg (sub_nonneg.2 vq) B.le
      linarith
  rcases le_or_gt 0 d2 with h | h
  · have := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (sq_nonneg P)) h
    linarith
  · rcases eq_or_ne P 0 with hP | hP
    · rw [hP]; linarith
    · have P2 : 0 < P ^ 2 := by positivity
      have s0 : 0 < s := by
        rcases hs.1.eq_or_lt with h0 | h0
        · rw [← h0] at p1; linarith
        · exact h0
      have s1 : 0 < 1 - s := by
        rcases (sub_nonneg.2 hs.2).eq_or_lt with h0 | h0
        · rw [← h0] at p2; linarith
        · exact h0
      have k1 := mul_le_mul_of_nonneg_left p1 (mul_pos s1 A).le
      have k2 := mul_le_mul_of_nonneg_left p2 (mul_pos s0 B).le
      have k3 := mul_pos P2 C
      have k4 : 0 < s * (1 - s) * (W * (f s + 2 * (1 - s) * d1) + (V - W) * (f s - 2 * s * d1) + 4 * P ^ 2 * d2) := by
        nlinarith
      exact pos_of_mul_pos_right k4 (mul_pos s0 s1).le

end LpChristoffel
