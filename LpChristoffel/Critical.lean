module

public import LpChristoffel.Family

@[expose] public section

/-!
# The critical parameter

Let `Λ = a / 4` with `1 < a ≤ 2`. At `τ = 0` the flux `Mf τ` is nonnegative on `[0,1)`, at `τ = 1` it is not, because
the equation then oscillates at `s = 0`. For the largest `τ` with nonnegative flux, the flux tends to `0` at `x = 1`.
-/

open Filter Topology Set

namespace LpChristoffel

/-! ### Monotonicity from derivatives -/

lemma anti_of_deriv {f f' : ℝ → ℝ} {a b : ℝ} (h : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x)
    (h' : ∀ x ∈ Icc a b, f' x ≤ 0) (hab : a ≤ b) : f b ≤ f a := by
  refine antitoneOn_of_deriv_nonpos (convex_Icc a b) (fun x hx => (h x hx).continuousAt.continuousWithinAt)
    (fun x hx => (h x (interior_subset hx)).differentiableAt.differentiableWithinAt) (fun x hx => ?_)
    (left_mem_Icc.2 hab) (right_mem_Icc.2 hab) hab
  rw [(h x (interior_subset hx)).deriv]; exact h' x (interior_subset hx)

lemma mono_of_deriv {f f' : ℝ → ℝ} {a b : ℝ} (h : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x)
    (h' : ∀ x ∈ Icc a b, 0 ≤ f' x) (hab : a ≤ b) : f a ≤ f b := by
  have := anti_of_deriv (f := fun x => -f x) (f' := fun x => -f' x) (fun x hx => (h x hx).neg)
    (fun x hx => neg_nonpos.2 (h' x hx)) hab
  linarith

lemma hasDerivAt_log_one_sub {x : ℝ} (hx : x < 1) : HasDerivAt (fun x : ℝ => Real.log (1 - x)) (-(1 - x)⁻¹) x := by
  have h := ((hasDerivAt_id' x).const_sub 1).log (by linarith : (1 - x) ≠ 0)
  exact h.congr_deriv (by rw [neg_div, one_div])

/-- `-δ log (1 - x)` is unbounded at `x = 1`. -/
lemma exists_log_large {x₁ δ : ℝ} (hx : x₁ < 1) (hδ : 0 < δ) (K : ℝ) :
    ∃ x, x₁ ≤ x ∧ x < 1 ∧ K < -(δ * Real.log (1 - x)) := by
  have h2 := Real.exp_pos (-(|K| + 1) / δ)
  refine ⟨max x₁ (1 - Real.exp (-(|K| + 1) / δ)), le_max_left _ _, max_lt hx (by linarith), ?_⟩
  set x := max x₁ (1 - Real.exp (-(|K| + 1) / δ))
  have h3 : 0 < 1 - x := by have : x < 1 := max_lt hx (by linarith); linarith
  have h4 : 1 - x ≤ Real.exp (-(|K| + 1) / δ) := by have := le_max_right x₁ (1 - Real.exp (-(|K| + 1) / δ)); linarith
  have h5 := (Real.log_le_log h3 h4)
  rw [Real.log_exp, le_div_iff₀ hδ] at h5
  linarith [le_abs_self K]

section
variable {n : ℕ} {Λ τ : ℝ}

lemma abs_lt_one {x : ℝ} (hx : x ∈ Ico (0:ℝ) 1) : |x| < 1 := by rw [abs_of_nonneg hx.1]; exact hx.2

lemma rx_bounds (hn : 3 ≤ n) (hτ : τ ∈ Icc (0:ℝ) 1) {x : ℝ} (hx : x ∈ Ico (0:ℝ) 1) :
    1 ≤ rx n τ x ∧ rx n τ x ≤ n - 1 := by
  have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
  have h1 := one_sub_pos hτ (abs_lt_one hx)
  have t0 : 0 ≤ 1 - τ := by linarith [hτ.2]
  have h2 : 0 ≤ (1 - τ) / (1 - τ * x) := by positivity
  have h3 : (1 - τ) / (1 - τ * x) ≤ 1 := by
    rw [div_le_one h1]; nlinarith [hτ.1, hx.2]
  have a1 : 0 ≤ (n - 3 : ℝ) * (1 - τ) := mul_nonneg (by linarith) t0
  have a2 : (n - 3 : ℝ) * (1 - τ) ≤ n - 3 := by nlinarith [hτ.1]
  unfold rx
  constructor <;> linarith

/-- `W` is decreasing as long as the flux is nonnegative. -/
lemma W_anti (hn : 3 ≤ n) (hΛ : 0 ≤ Λ) (hτ : τ ∈ Icc (0:ℝ) 1) {a b : ℝ} (ha : 0 ≤ a) (hb : b < 1) (hab : a ≤ b)
    (hM : ∀ x ∈ Icc a b, 0 ≤ Mf n Λ τ x) : W n Λ τ b ≤ W n Λ τ a := by
  have mem : ∀ x ∈ Icc a b, x ∈ Ico (0:ℝ) 1 := fun x hx => ⟨ha.trans hx.1, hx.2.trans_lt hb⟩
  refine anti_of_deriv (fun x hx => hasDerivAt_W hn hΛ hτ (abs_lt_one (mem x hx))) (fun x hx => ?_) hab
  have h1 := one_sub_pos hτ (abs_lt_one (mem x hx))
  have h2 : 0 < 1 - x := by linarith [(mem x hx).2]
  have := hM x hx
  rw [neg_nonpos]; positivity

/-- The flux is decreasing where `W ≤ 0` and the flux is nonnegative. -/
lemma Mf_anti (hn : 3 ≤ n) (hΛ : 0 ≤ Λ) (hτ : τ ∈ Icc (0:ℝ) 1) {a b : ℝ} (ha : 0 < a) (hb : b < 1) (hab : a ≤ b)
    (hM : ∀ x ∈ Icc a b, 0 ≤ Mf n Λ τ x) (hW : ∀ x ∈ Icc a b, W n Λ τ x ≤ 0) : Mf n Λ τ b ≤ Mf n Λ τ a := by
  have mem : ∀ x ∈ Icc a b, x ∈ Ico (0:ℝ) 1 := fun x hx => ⟨ha.le.trans hx.1, hx.2.trans_lt hb⟩
  choose! d hd hd2 using fun x (hx : x ∈ Icc a b) => ode_Mf hn hΛ hτ (abs_lt_one (mem x hx))
  refine anti_of_deriv hd (fun x hx => ?_) hab
  have x0 : 0 < x := ha.trans_le hx.1
  have r1 := (rx_bounds hn hτ (mem x hx)).1
  have h1 : Λ * rx n τ x * W n Λ τ x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (hW x hx)
  have h2 : 0 ≤ (n - 2 : ℝ) / 2 * Mf n Λ τ x := mul_nonneg (nu_pos hn).le (hM x hx)
  have h3 := hd2 x hx
  by_contra h
  have := mul_pos x0 (not_le.1 h)
  linarith

lemma Mf_zero_pos (hn : 3 ≤ n) (hΛ : 0 < Λ) (hτ : τ ∈ Icc (0:ℝ) 1) : 0 < Mf n Λ τ 0 := by
  obtain ⟨d, -, h⟩ := ode_Mf hn hΛ.le hτ (x := 0) (by simp)
  have r1 := (rx_bounds hn hτ (x := 0) (by simp)).1
  rw [W_zero, zero_mul, zero_add, mul_one] at h
  have : 0 < (n - 2 : ℝ) / 2 * Mf n Λ τ 0 := by rw [h]; positivity
  exact pos_of_mul_pos_right this (nu_pos hn).le

lemma continuousAt_Mf (hn : 3 ≤ n) (hΛ : 0 ≤ Λ) (hτ : τ ∈ Icc (0:ℝ) 1) {x : ℝ} (hx : |x| < 1) :
    ContinuousAt (Mf n Λ τ) x := by
  obtain ⟨d, h, -⟩ := ode_Mf hn hΛ hτ hx
  exact h.continuousAt

/-- `x^n Mf` is increasing where `W` and the flux are nonnegative. -/
lemma pow_Mf_mono (hn : 3 ≤ n) (hΛ : 0 ≤ Λ) (hτ : τ ∈ Icc (0:ℝ) 1) {a b : ℝ} (ha : 0 < a) (hb : b < 1) (hab : a ≤ b)
    (hM : ∀ x ∈ Icc a b, 0 ≤ Mf n Λ τ x) (hW : ∀ x ∈ Icc a b, 0 ≤ W n Λ τ x) :
    a ^ n * Mf n Λ τ a ≤ b ^ n * Mf n Λ τ b := by
  have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
  have mem : ∀ y ∈ Icc a b, y ∈ Ioo (0:ℝ) 1 := fun y hy => ⟨ha.trans_le hy.1, hy.2.trans_lt hb⟩
  choose! d hd hd2 using fun y (hy : y ∈ Icc a b) =>
    ode_Mf hn hΛ hτ (abs_lt_one (Ioo_subset_Ico_self (mem y hy)))
  refine mono_of_deriv (f := fun y => y ^ n * Mf n Λ τ y)
    (f' := fun y => (n * y ^ (n - 1)) * Mf n Λ τ y + y ^ n * d y)
    (fun y hy => (hasDerivAt_pow n y).mul (hd y hy)) (fun y hy => ?_) hab
  have hy2 := mem y hy
  have m0 := hM y hy
  have r1 := (rx_bounds hn hτ (Ioo_subset_Ico_self hy2)).1
  have w0 := hW y hy
  have e : y ^ n = y ^ (n - 1) * y := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  have e2 : (n * y ^ (n - 1)) * Mf n Λ τ y + y ^ n * d y =
      y ^ (n - 1) * (Λ * rx n τ y * W n Λ τ y + (n + 2) / 2 * Mf n Λ τ y) := by
    rw [e, ← hd2 y hy]; ring
  rw [e2]
  have := hy2.1
  positivity

/-- If the flux is nonnegative, then `W` becomes negative. -/
lemma exists_W_neg (hn : 3 ≤ n) (hΛ : 0 < Λ) (hτ : τ ∈ Icc (0:ℝ) 1) (hM : ∀ x ∈ Ico (0:ℝ) 1, 0 ≤ Mf n Λ τ x) :
    ∃ x ∈ Ioo (0:ℝ) 1, W n Λ τ x < 0 := by
  by_contra! hW
  have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨x₁, ⟨h1, hx0⟩, hx1⟩ : ∃ x, (0 < Mf n Λ τ x ∧ x ∈ Ioi (0:ℝ)) ∧ x < 1 := by
    have e1 := (continuousAt_Mf hn hΛ.le hτ (x := 0) (by simp)).eventually (lt_mem_nhds (Mf_zero_pos hn hΛ hτ))
    have e2 : ∀ᶠ x in 𝓝 (0:ℝ), x < 1 := gt_mem_nhds one_pos
    exact (((e1.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : Ioi (0:ℝ) ∈ 𝓝[>] 0)).and
      (e2.filter_mono (nhdsWithin_le_nhds (s := Ioi 0)))).exists
  have hx0 : 0 < x₁ := hx0
  set c := x₁ ^ n * Mf n Λ τ x₁ with hc
  have c0 : 0 < c := by positivity
  have low : ∀ x, x₁ ≤ x → x < 1 → c ≤ Mf n Λ τ x := by
    intro x hx hx2
    have k := pow_Mf_mono hn hΛ.le hτ hx0 hx2 hx (fun y hy => hM y ⟨hx0.le.trans hy.1, hy.2.trans_lt hx2⟩)
      (fun y hy => hW y ⟨hx0.trans_le hy.1, hy.2.trans_lt hx2⟩)
    have m0 := hM x ⟨hx0.le.trans hx, hx2⟩
    have : x ^ n ≤ 1 := pow_le_one₀ (hx0.le.trans hx) hx2.le
    calc c ≤ x ^ n * Mf n Λ τ x := k
      _ ≤ 1 * Mf n Λ τ x := mul_le_mul_of_nonneg_right this m0
      _ = _ := one_mul _
  obtain ⟨x, h1x, hx2, hK⟩ := exists_log_large hx1 c0 (W n Λ τ x₁ - c * Real.log (1 - x₁))
  have mem : ∀ y ∈ Icc x₁ x, y ∈ Ico (0:ℝ) 1 := fun y hy => ⟨hx0.le.trans hy.1, hy.2.trans_lt hx2⟩
  have k := anti_of_deriv (f := fun y => W n Λ τ y - c * Real.log (1 - y))
    (fun y hy => (hasDerivAt_W hn hΛ.le hτ (abs_lt_one (mem y hy))).sub
      ((hasDerivAt_log_one_sub (mem y hy).2).const_mul c)) (fun y hy => ?_) h1x
  · have := hW x ⟨hx0.trans_le h1x, hx2⟩
    linarith
  · have p1 := one_sub_pos hτ (abs_lt_one (mem y hy))
    have p2 : 0 < 1 - y := by linarith [(mem y hy).2]
    have p3 : 1 - τ * y ≤ 1 := by have := mul_nonneg hτ.1 (mem y hy).1; linarith
    have l := low y hy.1 (mem y hy).2
    have : c * (1 - y)⁻¹ ≤ Mf n Λ τ y / ((1 - y) * (1 - τ * y)) := by
      rw [← div_eq_mul_inv]
      refine div_le_div₀ (c0.le.trans l) l (by positivity) ?_
      nlinarith
    linarith

/-- At `τ = 1` the flux takes a negative value. -/
lemma exists_Mf_one_neg (hn : 3 ≤ n) (hΛ : 1 / 4 < Λ) : ∃ x ∈ Ico (0:ℝ) 1, Mf n Λ 1 x < 0 := by
  by_contra! hM
  have h1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := by simp
  have Λ0 : 0 < Λ := by linarith
  obtain ⟨x₁, hx, hW⟩ := exists_W_neg hn Λ0 h1 hM
  have neg : ∀ y, x₁ ≤ y → y < 1 → W n Λ 1 y < 0 := fun y hy hy1 =>
    (W_anti hn Λ0.le h1 hx.1.le hy1 hy fun z hz => hM z ⟨hx.1.le.trans hz.1, hz.2.trans_lt hy1⟩).trans_lt hW
  set y : ℝ → ℝ := fun x => -(Mf n Λ 1 x / ((1 - x) * W n Λ 1 x)) with hy
  have δ0 : 0 < Λ - 1 / 4 := by linarith
  obtain ⟨x, h1x, hx2, hK⟩ := exists_log_large hx.2 δ0 (y x₁ - (Λ - 1 / 4) * Real.log (1 - x₁))
  have mem : ∀ z ∈ Icc x₁ x, z ∈ Ico (0:ℝ) 1 := fun z hz => ⟨hx.1.le.trans hz.1, hz.2.trans_lt hx2⟩
  have ynn : ∀ z ∈ Icc x₁ x, 0 ≤ y z := fun z hz => by
    have p := neg z hz.1 (mem z hz).2
    have q : 0 < 1 - z := by linarith [(mem z hz).2]
    rw [hy]; simp only
    rw [neg_nonneg]
    exact div_nonpos_of_nonneg_of_nonpos (hM z (mem z hz)) (mul_nonpos_of_nonneg_of_nonpos q.le p.le)
  choose! d hd hd2 using fun z (hz : z ∈ Icc x₁ x) => ode_Mf hn Λ0.le h1 (abs_lt_one (mem z hz))
  have k := anti_of_deriv (f := fun z => y z - (Λ - 1 / 4) * Real.log (1 - z))
    (fun z hz => ((((hd z hz).div (((hasDerivAt_id' z).const_sub 1).mul
      (hasDerivAt_W hn Λ0.le h1 (abs_lt_one (mem z hz))))
      (mul_ne_zero (by linarith [(mem z hz).2] : (1 - z) ≠ 0) (neg z hz.1 (mem z hz).2).ne)).neg).sub
      ((hasDerivAt_log_one_sub (mem z hz).2).const_mul _))) (fun z hz => ?_) h1x
  · have := ynn x ⟨h1x, le_rfl⟩
    linarith
  · have p := neg z hz.1 (mem z hz).2
    have q : 0 < 1 - z := by linarith [(mem z hz).2]
    have z0 : 0 < z := hx.1.trans_le hz.1
    have hr : rx n 1 z = 1 := by simp [rx]
    have e1 := hd2 z hz
    rw [hr, mul_one] at e1
    have y0 := ynn z hz
    have hMy : Mf n Λ 1 z = -(y z * (1 - z) * W n Λ 1 z) := by
      rw [hy]; simp only; field_simp [p.ne]
    simp only [Pi.mul_apply]
    generalize y z = Y at *
    generalize W n Λ 1 z = w at *
    generalize Mf n Λ 1 z = m at *
    subst hMy
    have hdz : d z = w * (Λ + (n - 2) / 2 * Y * (1 - z)) / z := by
      rw [eq_div_iff z0.ne']; linear_combination e1
    rw [hdz]
    have w0 : w ≠ 0 := p.ne
    have key : -((w * (Λ + (n - 2) / 2 * Y * (1 - z)) / z * ((1 - z) * w) -
        -(Y * (1 - z) * w) * (-1 * w + (1 - z) * -(-(Y * (1 - z) * w) / ((1 - z) * (1 - 1 * z))))) / ((1 - z) * w) ^ 2)
        - (Λ - 1 / 4) * -(1 - z)⁻¹ = -(((Λ + (n - 2) / 2 * Y * (1 - z)) / z - (Λ - 1 / 4) + Y * (Y - 1)) / (1 - z)) := by
      rw [one_mul]
      field_simp
      ring
    refine le_of_eq_of_le key ?_
    rw [neg_nonpos]
    refine div_nonneg ?_ q.le
    have g : Λ ≤ (Λ + (n - 2) / 2 * Y * (1 - z)) / z := by
      rw [le_div_iff₀ z0]
      have : 0 ≤ (n - 2 : ℝ) / 2 * Y * (1 - z) := mul_nonneg (mul_nonneg (nu_pos hn).le y0) q.le
      nlinarith [(mem z hz).2]
    nlinarith [sq_nonneg (Y - 1 / 2)]

/-- Lower bound for `W` near `x = 1`. -/
lemma W_lower (hn : 3 ≤ n) (hΛ : 0 ≤ Λ) (hτ : τ ∈ Icc (0:ℝ) 1) (hτ1 : τ < 1) {x₁ x K : ℝ} (h0 : 0 ≤ x₁) (h1 : x₁ ≤ x)
    (h2 : x < 1) (hK : ∀ y ∈ Icc x₁ x, 0 ≤ Mf n Λ τ y ∧ Mf n Λ τ y ≤ K) :
    W n Λ τ x₁ - K / (1 - τ) * Real.log (1 - x₁) + K / (1 - τ) * Real.log (1 - x) ≤ W n Λ τ x := by
  have mem : ∀ y ∈ Icc x₁ x, y ∈ Ico (0:ℝ) 1 := fun y hy => ⟨h0.trans hy.1, hy.2.trans_lt h2⟩
  have k := mono_of_deriv (f := fun y => W n Λ τ y - K / (1 - τ) * Real.log (1 - y))
    (fun y hy => (hasDerivAt_W hn hΛ hτ (abs_lt_one (mem y hy))).sub
      ((hasDerivAt_log_one_sub (mem y hy).2).const_mul _)) (fun y hy => ?_) h1
  · linarith
  · have p1 : 0 < 1 - τ := by linarith
    have p2 : 0 < 1 - y := by linarith [(mem y hy).2]
    have p3 : 1 - τ ≤ 1 - τ * y := by nlinarith [hτ.1, (mem y hy).2]
    obtain ⟨m0, m1⟩ := hK y hy
    have : Mf n Λ τ y / ((1 - y) * (1 - τ * y)) ≤ K / (1 - τ) * (1 - y)⁻¹ := by
      rw [← div_eq_mul_inv, div_div, mul_comm (1 - τ)]
      exact div_le_div₀ (m0.trans m1) m1 (by positivity) (mul_le_mul_of_nonneg_left p3 p2.le)
    linarith

/-- `(1 - x)(A + B log(1 - x)) → 0` at `x = 1`. -/
lemma tendsto_log_small (A B : ℝ) : Tendsto (fun x : ℝ => (1 - x) * (A + B * Real.log (1 - x))) (𝓝 1) (𝓝 0) := by
  have h : Continuous fun x : ℝ => A * (1 - x) + B * ((1 - x) * Real.log (1 - x)) :=
    ((continuous_const.mul (continuous_const.sub continuous_id)).add
      (continuous_const.mul (Real.continuous_mul_log.comp (continuous_const.sub continuous_id))))
  have := h.tendsto 1
  simp only [sub_self, mul_zero, zero_mul, add_zero] at this
  exact this.congr fun x => by ring

end

end LpChristoffel
