module

public import LpChristoffel.Series

@[expose] public section

/-!
# The solutions that are regular at `s = 1`

We write `x = 1 - s`. For `τ ∈ [0,1]` the function `W τ` solves the linearized equation on `[0,1)` with `W τ 0 = 1`, and
`Mf τ = -(1 - x)(1 - τ x) (W τ)'`. Both are power series in `x`, jointly continuous in `(τ, x)`.
-/

open Filter Topology Set Finset

namespace LpChristoffel

/-- The coefficients of `1/((1-x)(1-τx))`. -/
def pcoef (τ : ℝ) (j : ℕ) : ℝ := ∑ i ∈ Finset.range (j + 1), τ ^ i

/-- The coefficients of `Λ r`. -/
def qcoef (n : ℕ) (Λ τ : ℝ) (j : ℕ) : ℝ := Λ * ((if j = 0 then 1 + (n - 3) * (1 - τ) else 0) + (1 - τ) * τ ^ j)

/-- `h L h` in the variable `x`. -/
noncomputable def rx (n : ℕ) (τ x : ℝ) : ℝ := 1 + (n - 3) * (1 - τ) + (1 - τ) / (1 - τ * x)

/-- The solution. -/
noncomputable def W (n : ℕ) (Λ τ x : ℝ) : ℝ := ps (cw (pcoef τ) (qcoef n Λ τ) ((n - 2) / 2)) x

/-- The flux, divided by `x^ν`. -/
noncomputable def Mf (n : ℕ) (Λ τ x : ℝ) : ℝ := ps (cm (pcoef τ) (qcoef n Λ τ) ((n - 2) / 2)) x

lemma one_sub_pos {τ x : ℝ} (hτ : τ ∈ Icc (0:ℝ) 1) (hx : |x| < 1) : 0 < 1 - τ * x := by
  have h1 : τ * x ≤ |τ * x| := le_abs_self _
  rw [abs_mul, abs_of_nonneg hτ.1] at h1
  have : τ * |x| ≤ 1 * |x| := mul_le_mul_of_nonneg_right hτ.2 (abs_nonneg x)
  linarith

lemma pcoef_nonneg {τ : ℝ} (hτ : τ ∈ Icc (0:ℝ) 1) (j : ℕ) : 0 ≤ pcoef τ j := sum_nonneg fun i _ => pow_nonneg hτ.1 i

lemma pcoef_le {τ : ℝ} (hτ : τ ∈ Icc (0:ℝ) 1) (j : ℕ) : pcoef τ j ≤ j + 1 := by
  unfold pcoef
  calc ∑ i ∈ Finset.range (j + 1), τ ^ i ≤ ∑ i ∈ Finset.range (j + 1), (1:ℝ) := sum_le_sum fun i _ => pow_le_one₀ hτ.1 hτ.2
    _ = j + 1 := by simp

/-- Bounds for the coefficients, uniform in `τ`. -/
lemma coef_bounds {n : ℕ} (hn : 3 ≤ n) {Λ : ℝ} (hΛ : 0 ≤ Λ) {R : ℝ} (hR : 1 < R) :
    ∃ C : ℝ, ∀ τ ∈ Icc (0:ℝ) 1, (∀ j, |pcoef τ j| ≤ C * R ^ j) ∧ (∀ j, |qcoef n Λ τ j| ≤ C * R ^ j) := by
  have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
  have R1 : 0 < R - 1 := by linarith
  refine ⟨max 1 (Λ * (n - 1)) + (R - 1)⁻¹, fun τ hτ => ⟨fun j => ?_, fun j => ?_⟩⟩
  · rw [abs_of_nonneg (pcoef_nonneg hτ j)]
    refine (pcoef_le hτ j).trans ?_
    have hb : 1 + (j:ℝ) * (R - 1) ≤ R ^ j := by
      simpa using one_add_mul_le_pow (a := R - 1) (by linarith) j
    have i0 := inv_pos.2 R1
    have h : ((j:ℝ) + 1) ≤ (1 + (R - 1)⁻¹) * R ^ j := by
      have h1 : (j:ℝ) ≤ (R - 1)⁻¹ * R ^ j := by
        rw [inv_mul_eq_div, le_div_iff₀ R1]; linarith
      have h2 : (1:ℝ) ≤ R ^ j := one_le_pow₀ hR.le
      linarith
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    linarith [le_max_left (1:ℝ) (Λ * (n - 1))]
  · have p0 : 0 ≤ τ ^ j := pow_nonneg hτ.1 j
    have p1 : τ ^ j ≤ 1 := pow_le_one₀ hτ.1 hτ.2
    have t0 : 0 ≤ 1 - τ := by linarith [hτ.2]
    have a1 : 0 ≤ (n - 3 : ℝ) * (1 - τ) := mul_nonneg (by linarith) t0
    have a2 : (n - 3 : ℝ) * (1 - τ) ≤ n - 3 := by nlinarith [hτ.1]
    have a3 : 0 ≤ (1 - τ) * τ ^ j := by positivity
    have a4 : (1 - τ) * τ ^ j ≤ 1 := by nlinarith [hτ.1]
    have b1 : 0 ≤ (if j = 0 then 1 + (n - 3 : ℝ) * (1 - τ) else 0) + (1 - τ) * τ ^ j := by
      split_ifs <;> linarith
    have b2 : (if j = 0 then 1 + (n - 3 : ℝ) * (1 - τ) else 0) + (1 - τ) * τ ^ j ≤ n - 1 := by
      split_ifs <;> linarith
    unfold qcoef
    rw [abs_of_nonneg (mul_nonneg hΛ b1)]
    have R2 : 1 ≤ R ^ j := one_le_pow₀ hR.le
    have c0 : 0 ≤ Λ * (n - 1 : ℝ) := mul_nonneg hΛ (by linarith)
    calc _ ≤ Λ * (n - 1 : ℝ) := mul_le_mul_of_nonneg_left b2 hΛ
      _ ≤ (max 1 (Λ * (n - 1)) + (R - 1)⁻¹) * 1 := by
          linarith [le_max_right (1:ℝ) (Λ * (n - 1)), inv_pos.2 R1]
      _ ≤ _ := mul_le_mul_of_nonneg_left R2 (by have := inv_pos.2 R1; positivity)

lemma ps_pcoef {τ x : ℝ} (hτ : τ ∈ Icc (0:ℝ) 1) (hx : |x| < 1) : ps (pcoef τ) x = ((1 - x) * (1 - τ * x))⁻¹ := by
  have h1 : |τ * x| < 1 := by
    rw [abs_mul, abs_of_nonneg hτ.1]
    exact (mul_le_mul_of_nonneg_right hτ.2 (abs_nonneg x)).trans_lt (by linarith)
  have s1 : Summable fun k : ℕ => ‖(τ * x) ^ k‖ := by
    simpa [norm_pow] using summable_geometric_of_lt_one (abs_nonneg (τ * x)) h1
  have s2 : Summable fun k : ℕ => ‖x ^ k‖ := by
    simpa [norm_pow] using summable_geometric_of_lt_one (abs_nonneg x) hx
  have := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm s1 s2
  rw [tsum_geometric_of_norm_lt_one (by simpa using h1), tsum_geometric_of_norm_lt_one (by simpa using hx)] at this
  rw [mul_inv, mul_comm, this]
  unfold ps pcoef
  refine tsum_congr fun k => ?_
  rw [sum_mul]
  refine sum_congr rfl fun j hj => ?_
  have hj : j ≤ k := Nat.lt_succ_iff.1 (mem_range.1 hj)
  have : x ^ k = x ^ j * x ^ (k - j) := by rw [← pow_add, Nat.add_sub_cancel' hj]
  rw [this, mul_pow]; ring

lemma ps_qcoef {n : ℕ} {Λ τ x : ℝ} (hτ : τ ∈ Icc (0:ℝ) 1) (hx : |x| < 1) : ps (qcoef n Λ τ) x = Λ * rx n τ x := by
  have h1 : |τ * x| < 1 := by
    rw [abs_mul, abs_of_nonneg hτ.1]
    exact (mul_le_mul_of_nonneg_right hτ.2 (abs_nonneg x)).trans_lt (by linarith)
  have g := (hasSum_geometric_of_norm_lt_one (ξ := τ * x) (by simpa using h1)).mul_left (1 - τ)
  have e := (hasSum_ite_eq (0:ℕ) (1 + (n - 3 : ℝ) * (1 - τ))).add g
  have := (e.mul_left Λ).tsum_eq
  unfold ps rx
  rw [← div_eq_mul_inv] at this
  rw [← this]
  refine tsum_congr fun k => ?_
  unfold qcoef
  by_cases hk : k = 0
  · subst hk; simp
  · simp only [hk, ite_false, mul_pow]; ring

section
variable {n : ℕ} {Λ τ x : ℝ}

lemma exists_bounds (hn : 3 ≤ n) (hΛ : 0 ≤ Λ) (hx : |x| < 1) :
    ∃ R C : ℝ, 0 < R ∧ R * |x| < 1 ∧
      ∀ τ ∈ Icc (0:ℝ) 1, (∀ j, |pcoef τ j| ≤ C * R ^ j) ∧ (∀ j, |qcoef n Λ τ j| ≤ C * R ^ j) := by
  obtain ⟨R, h1, h2⟩ := exists_radius one_pos (by rwa [one_mul])
  obtain ⟨C, hC⟩ := coef_bounds hn hΛ h1
  exact ⟨R, C, by linarith, h2, hC⟩

lemma nu_pos (hn : 3 ≤ n) : (0:ℝ) < (n - 2) / 2 := by
  have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
  linarith

lemma hasDerivAt_W (hn : 3 ≤ n) (hΛ : 0 ≤ Λ) (hτ : τ ∈ Icc (0:ℝ) 1) (hx : |x| < 1) :
    HasDerivAt (W n Λ τ) (-(Mf n Λ τ x / ((1 - x) * (1 - τ * x)))) x := by
  obtain ⟨R, C, R0, hR, hC⟩ := exists_bounds hn hΛ hx
  have := ode_w R0 (nu_pos hn) (hC τ hτ).1 (hC τ hτ).2 hR
  rwa [ps_pcoef hτ hx, inv_mul_eq_div] at this

lemma ode_Mf (hn : 3 ≤ n) (hΛ : 0 ≤ Λ) (hτ : τ ∈ Icc (0:ℝ) 1) (hx : |x| < 1) :
    ∃ d, HasDerivAt (Mf n Λ τ) d x ∧ x * d + (n - 2) / 2 * Mf n Λ τ x = Λ * rx n τ x * W n Λ τ x := by
  obtain ⟨R, C, R0, hR, hC⟩ := exists_bounds hn hΛ hx
  have := ode_m R0 (nu_pos hn) (hC τ hτ).1 (hC τ hτ).2 hR
  rwa [ps_qcoef hτ hx] at this

lemma analyticAt_W (hn : 3 ≤ n) (hΛ : 0 ≤ Λ) (hτ : τ ∈ Icc (0:ℝ) 1) (hx : |x| < 1) : AnalyticAt ℝ (W n Λ τ) x := by
  obtain ⟨R, C, R0, hR, hC⟩ := exists_bounds hn hΛ hx
  exact analyticAt_w R0 (nu_pos hn) (hC τ hτ).1 (hC τ hτ).2 hR

lemma W_zero : W n Λ τ 0 = 1 := by unfold W; rw [ps_zero, cw_zero]

end

/-- The projection of the line onto `[0,1]`. -/
noncomputable def cl (τ : ℝ) : ℝ := max 0 (min 1 τ)

lemma cl_mem (τ : ℝ) : cl τ ∈ Icc (0:ℝ) 1 := ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

lemma cl_eq {τ : ℝ} (hτ : τ ∈ Icc (0:ℝ) 1) : cl τ = τ := by unfold cl; rw [min_eq_right hτ.2, max_eq_right hτ.1]

lemma continuous_cl : Continuous cl := by unfold cl; fun_prop

lemma continuous_cw {P Q : ℝ → ℕ → ℝ} (hP : ∀ j, Continuous fun τ => P τ j) (hQ : ∀ j, Continuous fun τ => Q τ j)
    (ν : ℝ) : ∀ k, Continuous fun τ => cw (P τ) (Q τ) ν k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    cases k with
    | zero => simp only [cw_zero]; exact continuous_const
    | succ k =>
      have e : (fun τ => cw (P τ) (Q τ) ν (k + 1)) =
          fun τ => (k + 1 : ℝ)⁻¹ * -∑ j ∈ Finset.range (k + 1), P τ (k - j) * cm (P τ) (Q τ) ν j := by
        funext τ
        rw [← cw_succ, inv_mul_cancel_left₀ (by positivity)]
      rw [e]
      refine continuous_const.mul (continuous_finsetSum _ fun j hj => (hP _).mul ?_).neg
      unfold cm
      refine continuous_const.mul (continuous_finsetSum _ fun i hi => (hQ _).mul (ih i ?_))
      have := mem_range.1 hi; have := mem_range.1 hj; omega

lemma continuous_cm {P Q : ℝ → ℕ → ℝ} (hP : ∀ j, Continuous fun τ => P τ j) (hQ : ∀ j, Continuous fun τ => Q τ j)
    (ν : ℝ) (k : ℕ) : Continuous fun τ => cm (P τ) (Q τ) ν k := by
  unfold cm
  exact continuous_const.mul (continuous_finsetSum _ fun i _ => (hQ _).mul (continuous_cw hP hQ ν i))

lemma continuousAt_ps {c : ℝ → ℕ → ℝ} {M S : ℝ} (hc : ∀ k, Continuous fun τ => c τ k)
    (hb : ∀ τ k, |c τ k| ≤ M * S ^ k) (hS : 0 < S) (τ : ℝ) {x : ℝ} (hx : S * |x| < 1) :
    ContinuousAt (fun z : ℝ × ℝ => ps (c z.1) z.2) (τ, x) := by
  obtain ⟨r, hr1, hr2⟩ : ∃ r, |x| < r ∧ r < S⁻¹ := exists_between (by rw [← one_div, lt_div_iff₀ hS]; linarith)
  have r0 : 0 < r := (abs_nonneg x).trans_lt hr1
  have hSr : S * r < 1 := by
    have := mul_lt_mul_of_pos_left hr2 hS
    rwa [mul_inv_cancel₀ hS.ne'] at this
  have M0 : 0 ≤ M := by simpa using (abs_nonneg _).trans (hb 0 0)
  have h : ContinuousOn (fun z : ℝ × ℝ => ∑' k : ℕ, c z.1 k * z.2 ^ k) {z | |z.2| < r} := by
    refine continuousOn_tsum (u := fun k => M * (S * r) ^ k)
      (fun k => (((hc k).comp continuous_fst).mul (continuous_snd.pow k)).continuousOn)
      ((summable_geometric_of_lt_one (by positivity) hSr).mul_left M) fun k z hz => ?_
    rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, ← mul_assoc]
    have h1 := hb z.1 k
    have h2 : |z.2| ^ k ≤ r ^ k := pow_le_pow_left₀ (abs_nonneg _) (le_of_lt hz) k
    exact mul_le_mul h1 h2 (by positivity) ((abs_nonneg _).trans h1)
  exact h.continuousAt ((isOpen_lt (continuous_abs.comp continuous_snd) continuous_const).mem_nhds hr1)

lemma continuousAt_W_Mf {n : ℕ} (hn : 3 ≤ n) {Λ : ℝ} (hΛ : 0 ≤ Λ) (τ : ℝ) {x : ℝ} (hx : |x| < 1) :
    ContinuousAt (fun z : ℝ × ℝ => W n Λ (cl z.1) z.2) (τ, x) ∧
      ContinuousAt (fun z : ℝ × ℝ => Mf n Λ (cl z.1) z.2) (τ, x) := by
  obtain ⟨R, C, R0, hR, hC⟩ := exists_bounds hn hΛ hx
  obtain ⟨S, hS, hSx⟩ := exists_radius R0 hR
  obtain ⟨M, M0, hM⟩ := exists_coeff_bound (C := C) R0 hS (nu_pos hn)
  have b := fun σ => hM _ _ (hC (cl σ) (cl_mem σ)).1 (hC (cl σ) (cl_mem σ)).2
  have cP : ∀ j, Continuous fun σ => pcoef (cl σ) j := fun j => by
    unfold pcoef; exact continuous_finsetSum _ fun i _ => continuous_cl.pow i
  have cQ : ∀ j, Continuous fun σ => qcoef n Λ (cl σ) j := fun j => by
    unfold qcoef
    have := continuous_cl
    refine continuous_const.mul (Continuous.add ?_ (by fun_prop))
    split_ifs
    · fun_prop
    · exact continuous_const
  exact ⟨continuousAt_ps (continuous_cw cP cQ _) (fun σ k => (b σ k).1) (R0.trans hS) τ hSx,
    continuousAt_ps (continuous_cm cP cQ _) (fun σ k => (b σ k).2) (R0.trans hS) τ hSx⟩

/-- At `τ = 0` the flux is nonnegative. -/
lemma Mf_zero_nonneg {n : ℕ} (hn : 3 ≤ n) {Λ : ℝ} (hΛ : 0 ≤ Λ) (hΛ2 : Λ ≤ 1 / 2) {x : ℝ} (hx : x ∈ Ico (0:ℝ) 1) :
    0 ≤ Mf n Λ 0 x := by
  have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hν := nu_pos hn
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := by simp
  have hx' : |x| < 1 := by rw [abs_of_nonneg hx.1]; exact hx.2
  set ν : ℝ := (n - 2) / 2 with hνd
  set c := cw (pcoef 0) (qcoef n Λ 0) ν with hc
  set m := cm (pcoef 0) (qcoef n Λ 0) ν with hm
  have p1 : ∀ j, pcoef 0 j = 1 := fun j => by
    unfold pcoef; rw [sum_range_succ']; simp
  have m1 : ∀ j, (j + ν) * m j = Λ * (n - 1) * c j := fun j => by
    rw [hm, cm_eq _ _ hν, sum_range_succ, sum_eq_zero]
    · simp [qcoef]; ring
    · intro i hi
      have : j - i ≠ 0 := by have := mem_range.1 hi; omega
      simp [qcoef, this]
  have c1 : ∀ k : ℕ, ((k:ℝ) + 1) * c (k + 1) = -∑ j ∈ Finset.range (k + 1), m j := fun k => by
    rw [hc, cw_succ]; simp [p1, hm]
  have S : ∀ k, 0 ≤ ∑ j ∈ Finset.range (k + 1), m j := by
    intro k
    induction k with
    | zero =>
      have := m1 0
      simp only [CharP.cast_eq_zero, zero_add, hc, cw_zero, mul_one] at this
      simp only [zero_add, sum_range_one]
      have h3 : 0 ≤ ν * m 0 := by rw [this]; exact mul_nonneg hΛ (by linarith)
      exact nonneg_of_mul_nonneg_right h3 hν
    | succ k ih =>
      have k1 : (0:ℝ) < (k:ℝ) + 1 := by positivity
      have k2 : (0:ℝ) ≤ k := Nat.cast_nonneg k
      have e1 := c1 k
      have e2 := m1 (k + 1)
      push_cast at e2
      have cn : c (k + 1) ≤ 0 := by
        by_contra h
        have := mul_pos k1 (not_le.1 h)
        linarith
      rw [sum_range_succ]
      have e3 : ((k:ℝ) + 1 + ν) * (∑ j ∈ Finset.range (k + 1), m j + m (k + 1)) =
          (Λ * (n - 1) - (k + 1) * (k + 1 + ν)) * c (k + 1) := by
        have : ∑ j ∈ Finset.range (k + 1), m j = -((k + 1) * c (k + 1)) := by linarith
        rw [mul_add, e2, this]; ring
      have e4 : Λ * (n - 1) - (k + 1) * (k + 1 + ν) ≤ 0 := by
        have : Λ * (n - 1) ≤ 1 / 2 * (n - 1) := mul_le_mul_of_nonneg_right hΛ2 (by linarith)
        have : (1:ℝ) + ν ≤ (k + 1) * (k + 1 + ν) := by nlinarith
        rw [hνd] at this ⊢
        linarith
      have e5 := mul_nonneg_of_nonpos_of_nonpos e4 cn
      rw [← e3] at e5
      exact nonneg_of_mul_nonneg_right e5 (by positivity)
  obtain ⟨R, C, R0, hR, hC⟩ := exists_bounds hn hΛ hx'
  obtain ⟨T, hT, hTx⟩ := exists_radius R0 hR
  obtain ⟨M, M0, hM⟩ := exists_coeff_bound (C := C) R0 hT hν
  have b := hM _ _ (hC 0 h0).1 (hC 0 h0).2
  have d1 : HasDerivAt (W n Λ 0) _ x := ps_hasDerivAt (fun k => (b k).1) hTx (R0.trans hT)
  have d2 := d1.unique (hasDerivAt_W hn hΛ h0 hx')
  have d3 : ps (fun k => ((k:ℝ) + 1) * c (k + 1)) x ≤ 0 := by
    unfold ps
    refine tsum_nonpos fun k => ?_
    have : ((k:ℝ) + 1) * c (k + 1) ≤ 0 := by rw [c1]; linarith [S k]
    exact mul_nonpos_of_nonpos_of_nonneg this (pow_nonneg hx.1 k)
  have d4 : 0 ≤ Mf n Λ 0 x / ((1 - x) * (1 - 0 * x)) := by
    have : ps (fun k => ((k:ℝ) + 1) * c (k + 1)) x = _ := d2
    linarith
  have x1 : 0 < 1 - x := by linarith [hx.2]
  have := mul_nonneg d4 (by simpa using x1.le : 0 ≤ (1 - x) * (1 - 0 * x))
  rwa [div_mul_cancel₀ _ (by simpa using x1.ne')] at this

end LpChristoffel
