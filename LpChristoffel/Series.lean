module

public import Mathlib

@[expose] public section

/-!
# Power series solutions at a regular singular point

For analytic `P`, `Q` and `ν > 0` the system `w' = -P m`, `x m' + ν m = Q w`, `w(0) = 1` has a solution given by power
series. We define the coefficients by recursion and bound them with constants that depend only on bounds for the
coefficients of `P` and `Q`.
-/

open Filter Topology Set Finset

namespace LpChristoffel

/-- The coefficients of `w`. -/
noncomputable def cw (P Q : ℕ → ℝ) (ν : ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => -((k + 1 : ℝ)⁻¹ * ∑ j : Fin (k + 1), P (k - j) * ((j + ν)⁻¹ * ∑ i : Fin (j.1 + 1), Q (j - i) * cw P Q ν i))
decreasing_by omega

/-- The coefficients of `m`. -/
noncomputable def cm (P Q : ℕ → ℝ) (ν : ℝ) (j : ℕ) : ℝ := (j + ν)⁻¹ * ∑ i ∈ range (j + 1), Q (j - i) * cw P Q ν i

lemma cw_zero (P Q : ℕ → ℝ) (ν : ℝ) : cw P Q ν 0 = 1 := by rw [cw]

lemma cw_succ (P Q : ℕ → ℝ) (ν : ℝ) (k : ℕ) :
    (k + 1) * cw P Q ν (k + 1) = -∑ j ∈ range (k + 1), P (k - j) * cm P Q ν j := by
  have h : (k + 1 : ℝ) ≠ 0 := by positivity
  rw [cw, mul_neg, mul_inv_cancel_left₀ h, ← Fin.sum_univ_eq_sum_range (fun j => P (k - j) * cm P Q ν j)]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold cm
  rw [← Fin.sum_univ_eq_sum_range (fun i => Q (j - i) * cw P Q ν i)]

lemma cm_eq (P Q : ℕ → ℝ) {ν : ℝ} (hν : 0 < ν) (j : ℕ) :
    (j + ν) * cm P Q ν j = ∑ i ∈ range (j + 1), Q (j - i) * cw P Q ν i := by
  have h : (j + ν : ℝ) ≠ 0 := by positivity
  unfold cm; rw [mul_inv_cancel_left₀ h]

/-- A convolution estimate. -/
lemma conv_bound {A B : ℕ → ℝ} {C M R S : ℝ} (hR : 0 < R) (hS : R < S) (k : ℕ)
    (hA : ∀ j, |A j| ≤ C * R ^ j) (hB : ∀ j ≤ k, |B j| ≤ M * S ^ j) :
    |∑ j ∈ range (k + 1), A (k - j) * B j| ≤ C * M * (S / (S - R)) * S ^ k := by
  have S0 : 0 < S := hR.trans hS
  have C0 : 0 ≤ C := by simpa using (abs_nonneg _).trans (hA 0)
  have M0 : 0 ≤ M := by simpa using (abs_nonneg _).trans (hB 0 (Nat.zero_le _))
  have r1 : R / S < 1 := (div_lt_one S0).2 hS
  have r0 : 0 ≤ R / S := by positivity
  calc |∑ j ∈ range (k + 1), A (k - j) * B j| ≤ ∑ j ∈ range (k + 1), |A (k - j) * B j| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ range (k + 1), C * M * S ^ k * (R / S) ^ (k - j) := by
        refine sum_le_sum fun j hj => ?_
        have hj : j ≤ k := Nat.lt_succ_iff.1 (mem_range.1 hj)
        rw [abs_mul]
        refine (mul_le_mul (hA _) (hB j hj) (abs_nonneg _) (by positivity)).trans (le_of_eq ?_)
        rw [div_pow]
        have : S ^ k = S ^ (k - j) * S ^ j := by rw [← pow_add, Nat.sub_add_cancel hj]
        rw [this]; field_simp
    _ = C * M * S ^ k * ∑ j ∈ range (k + 1), (R / S) ^ j := by
        rw [← mul_sum, ← sum_range_reflect (fun j => (R / S) ^ j)]
        simp
    _ ≤ C * M * S ^ k * (1 - R / S)⁻¹ := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [← tsum_geometric_of_lt_one r0 r1]
        exact (summable_geometric_of_lt_one r0 r1).sum_le_tsum _ fun i _ => pow_nonneg r0 i
    _ = C * M * (S / (S - R)) * S ^ k := by
        have : S - R ≠ 0 := by linarith
        have h2 : 1 - R / S = (S - R) / S := by field_simp
        rw [h2, inv_div]; ring

/-- The coefficients grow at most geometrically; the constant depends only on the given data. -/
lemma exists_coeff_bound {C R S ν : ℝ} (hR : 0 < R) (hS : R < S) (hν : 0 < ν) :
    ∃ M : ℝ, 0 < M ∧ ∀ P Q : ℕ → ℝ, (∀ j, |P j| ≤ C * R ^ j) → (∀ j, |Q j| ≤ C * R ^ j) →
      ∀ k, |cw P Q ν k| ≤ M * S ^ k ∧ |cm P Q ν k| ≤ M * S ^ k := by
  have S0 : 0 < S := hR.trans hS
  set T := S / (S - R) with hT
  have T0 : 0 < T := div_pos S0 (by linarith)
  set K := |C| * T * (|C| * T / ν) / S with hK
  have K0 : 0 ≤ K := by positivity
  obtain ⟨N, hN⟩ := exists_nat_ge K
  set G := max 1 K with hG
  have G1 : 1 ≤ G := le_max_left _ _
  have G0 : 0 < G := by positivity
  refine ⟨G ^ N * max 1 (|C| * T / ν), by positivity, fun P Q hP hQ => ?_⟩
  have hP' : ∀ j, |P j| ≤ |C| * R ^ j := fun j =>
    (hP j).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
  have hQ' : ∀ j, |Q j| ≤ |C| * R ^ j := fun j =>
    (hQ j).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
  have step : ∀ (M : ℝ) (k : ℕ), (∀ i ≤ k, |cw P Q ν i| ≤ M * S ^ i) → |cm P Q ν k| ≤ |C| * T / ν * M * S ^ k := by
    intro M k h
    have h1 := conv_bound hR hS k hQ' h
    have M0 : 0 ≤ M := by simpa using (abs_nonneg _).trans (h 0 (Nat.zero_le _))
    unfold cm
    rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < (k + ν)⁻¹)]
    have h2 : ((k:ℝ) + ν)⁻¹ ≤ ν⁻¹ := inv_anti₀ hν (by have := (Nat.cast_nonneg k : (0:ℝ) ≤ k); linarith)
    refine (mul_le_mul h2 h1 (abs_nonneg _) (by positivity)).trans (le_of_eq ?_)
    rw [← hT]; field_simp
  have main : ∀ k, |cw P Q ν k| ≤ G ^ (min k N) * S ^ k := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      cases k with
      | zero => simp [cw_zero]
      | succ k =>
        have h1 : ∀ i ≤ k, |cw P Q ν i| ≤ G ^ (min k N) * S ^ i := fun i hi =>
          (ih i (by omega)).trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ G1 (by omega)) (by positivity))
        have h2 : ∀ j ≤ k, |cm P Q ν j| ≤ |C| * T / ν * G ^ (min k N) * S ^ j := fun j hj =>
          step _ j fun i hi => h1 i (hi.trans hj)
        have h3 := conv_bound hR hS k hP' h2
        rw [← hT] at h3
        have k1 : (0:ℝ) < k + 1 := by positivity
        have h4 : ((k:ℝ) + 1) * |cw P Q ν (k + 1)| ≤ K * G ^ (min k N) * S ^ (k + 1) := by
          have e : ((k:ℝ) + 1) * |cw P Q ν (k + 1)| = |(k + 1) * cw P Q ν (k + 1)| := by
            rw [abs_mul, abs_of_pos k1]
          rw [e, cw_succ, abs_neg]
          refine h3.trans (le_of_eq ?_)
          rw [hK, pow_succ]; field_simp
        have h5 : K * G ^ (min k N) ≤ (k + 1) * G ^ (min (k + 1) N) := by
          rcases lt_or_ge k N with h | h
          · rw [min_eq_left h.le, min_eq_left (by omega), pow_succ]
            have : K ≤ G := le_max_right _ _
            have k2 : (1:ℝ) ≤ k + 1 := by have := (Nat.cast_nonneg k : (0:ℝ) ≤ k); linarith
            have p := pow_pos G0 k
            nlinarith [mul_le_mul_of_nonneg_left this p.le, mul_pos p G0]
          · rw [min_eq_right h, min_eq_right (by omega)]
            refine mul_le_mul_of_nonneg_right (hN.trans ?_) (by positivity)
            have : (N:ℝ) ≤ k := by exact_mod_cast h
            linarith
        have h6 := h4.trans (mul_le_mul_of_nonneg_right h5 (by positivity))
        rw [mul_assoc] at h6
        exact le_of_mul_le_mul_left h6 k1
  have main' : ∀ k, |cw P Q ν k| ≤ G ^ N * S ^ k := fun k =>
    (main k).trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ G1 (by omega)) (by positivity))
  intro k
  constructor
  · refine (main' k).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    exact le_mul_of_one_le_right (by positivity) (le_max_left _ _)
  · refine (step _ k fun i _ => main' i).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)

/-- The sum of a power series. -/
noncomputable def ps (c : ℕ → ℝ) (x : ℝ) : ℝ := ∑' k, c k * x ^ k

lemma ps_summable {c : ℕ → ℝ} {M S x : ℝ} (hc : ∀ k, |c k| ≤ M * S ^ k) (hx : S * |x| < 1) (hS : 0 < S) :
    Summable fun k => ‖c k * x ^ k‖ := by
  refine Summable.of_nonneg_of_le (fun k => norm_nonneg _) (fun k => ?_)
    ((summable_geometric_of_lt_one (by positivity) hx).mul_left M)
  rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hc k) (by positivity)

lemma ps_zero (c : ℕ → ℝ) : ps c 0 = c 0 := by
  unfold ps
  rw [tsum_eq_single 0 fun k hk => by simp [hk]]; simp

/-- A power series with geometric bounds is analytic. -/
lemma ps_analyticAt {c : ℕ → ℝ} {M S x : ℝ} (hc : ∀ k, |c k| ≤ M * S ^ k) (hx : S * |x| < 1) (hS : 0 < S) :
    AnalyticAt ℝ (ps c) x := by
  have hr : HasFPowerSeriesOnBall (ps c) (FormalMultilinearSeries.ofScalars ℝ c) 0 (ENNReal.ofReal S⁻¹) := by
    refine ⟨?_, by simpa using hS, fun {y} hy => ?_⟩
    · refine ENNReal.le_of_forall_pos_nnreal_lt fun r _ hr => ?_
      refine FormalMultilinearSeries.le_radius_of_bound _ M fun k => ?_
      have h1 : (r:ℝ) < S⁻¹ := by
        have := (ENNReal.lt_ofReal_iff_toReal_lt ENNReal.coe_ne_top).1 hr
        simpa using this
      have h2 : S * r ≤ 1 := by
        have := mul_le_mul_of_nonneg_left h1.le hS.le
        rwa [mul_inv_cancel₀ hS.ne'] at this
      have M0 : 0 ≤ M := by simpa using (abs_nonneg _).trans (hc 0)
      calc ‖FormalMultilinearSeries.ofScalars ℝ c k‖ * (r:ℝ) ^ k ≤ M * S ^ k * r ^ k := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs]
            exact hc k
        _ = M * (S * r) ^ k := by rw [mul_pow, mul_assoc]
        _ ≤ M * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ (by positivity) h2) M0
        _ = M := mul_one M
    · have hy : |y| < S⁻¹ := by
        simpa [Metric.mem_eball, edist_dist, ENNReal.ofReal_lt_ofReal_iff (inv_pos.2 hS)] using hy
      have h1 : S * |y| < 1 := by
        have := mul_lt_mul_of_pos_left hy hS
        rwa [mul_inv_cancel₀ hS.ne'] at this
      have := (ps_summable hc h1 hS).of_norm.hasSum
      simpa [ps, FormalMultilinearSeries.ofScalars_apply_eq, mul_comm] using this
  refine hr.analyticAt_of_mem ?_
  have : |x| < S⁻¹ := by rw [← one_div, lt_div_iff₀ hS]; linarith
  simpa [Metric.mem_eball, edist_dist, ENNReal.ofReal_lt_ofReal_iff (inv_pos.2 hS)] using this

lemma exists_radius {R x : ℝ} (_ : 0 < R) (hx : R * |x| < 1) : ∃ S, R < S ∧ S * |x| < 1 := by
  rcases (abs_nonneg x).eq_or_lt with h | h
  · exact ⟨R + 1, by linarith, by rw [← h]; simp⟩
  · obtain ⟨S, h1, h2⟩ := exists_between ((lt_div_iff₀ h).2 hx)
    exact ⟨S, h1, (lt_div_iff₀ h).1 h2⟩

lemma ps_term_bound {c : ℕ → ℝ} {M S r : ℝ} (hc : ∀ k, |c k| ≤ M * S ^ k) (hS : 0 < S) (hr : 0 < r) (k : ℕ) {y : ℝ}
    (hy : |y| ≤ r) : ‖c k * (k * y ^ (k - 1))‖ ≤ M / r * ((k:ℝ) ^ 1 * (S * r) ^ k) := by
  cases k with
  | zero => simp
  | succ k =>
    rw [norm_mul, norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, Nat.abs_cast]
    simp only [Nat.add_sub_cancel]
    have h1 := hc (k + 1)
    have h2 : |y| ^ k ≤ r ^ k := pow_le_pow_left₀ (abs_nonneg y) hy k
    have h3 : ((k + 1 : ℕ):ℝ) * |y| ^ k ≤ ((k + 1 : ℕ):ℝ) * r ^ k := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
    refine (mul_le_mul h1 h3 (by positivity) ((abs_nonneg _).trans h1)).trans (le_of_eq ?_)
    rw [mul_pow, pow_succ r]; field_simp

lemma ps_hasDerivAt {c : ℕ → ℝ} {M S x : ℝ} (hc : ∀ k, |c k| ≤ M * S ^ k) (hx : S * |x| < 1) (hS : 0 < S) :
    HasDerivAt (ps c) (ps (fun k => (k + 1) * c (k + 1)) x) x := by
  obtain ⟨r, hr1, hr2⟩ : ∃ r, |x| < r ∧ r < S⁻¹ := exists_between (by rw [← one_div, lt_div_iff₀ hS]; linarith)
  have r0 : 0 < r := (abs_nonneg x).trans_lt hr1
  have hSr : S * r < 1 := by
    have := mul_lt_mul_of_pos_left hr2 hS
    rwa [mul_inv_cancel₀ hS.ne'] at this
  have sm : Summable fun k : ℕ => M / r * ((k:ℝ) ^ 1 * (S * r) ^ k) := by
    have q : ‖S * r‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact (summable_pow_mul_geometric_of_norm_lt_one 1 q).mul_left _
  have t0 : (0:ℝ) ∈ Ioo (-r) r := by simp [r0]
  have sz : Summable fun k : ℕ => c k * (0:ℝ) ^ k := (ps_summable hc (by simp) hS).of_norm
  have bd : ∀ (k : ℕ) (y : ℝ), y ∈ Ioo (-r) r → ‖c k * (k * y ^ (k - 1))‖ ≤ M / r * ((k:ℝ) ^ 1 * (S * r) ^ k) :=
    fun k y hy => ps_term_bound hc hS r0 k (abs_lt.2 hy).le
  have h : HasDerivAt (fun z : ℝ => ∑' k : ℕ, c k * z ^ k) (∑' k : ℕ, c k * (k * x ^ (k - 1))) x :=
    hasDerivAt_tsum_of_isPreconnected (g := fun (k:ℕ) (y:ℝ) => c k * y ^ k)
      (g' := fun (k:ℕ) (y:ℝ) => c k * (k * y ^ (k - 1))) sm isOpen_Ioo
      isPreconnected_Ioo (fun k y _ => (hasDerivAt_pow k y).const_mul (c k)) bd t0 sz (abs_lt.1 hr1)
  have s2 : Summable fun k : ℕ => c k * (k * x ^ (k - 1)) :=
    Summable.of_norm_bounded sm fun k => bd k x (abs_lt.1 hr1)
  have e : ∑' k : ℕ, c k * (k * x ^ (k - 1)) = ps (fun k => (k + 1) * c (k + 1)) x := by
    rw [s2.tsum_eq_zero_add]
    simp only [CharP.cast_eq_zero, zero_mul, mul_zero, zero_add]
    refine tsum_congr fun k => ?_
    simp only [Nat.add_sub_cancel]; push_cast; ring
  rw [← e]
  exact h

/-- The differential equation for `w`. -/
lemma ode_w {P Q : ℕ → ℝ} {C R ν x : ℝ} (hR : 0 < R) (hν : 0 < ν) (hP : ∀ j, |P j| ≤ C * R ^ j)
    (hQ : ∀ j, |Q j| ≤ C * R ^ j) (hx : R * |x| < 1) :
    HasDerivAt (ps (cw P Q ν)) (-(ps P x * ps (cm P Q ν) x)) x := by
  obtain ⟨S, hS, hSx⟩ := exists_radius hR hx
  have S0 := hR.trans hS
  obtain ⟨M, M0, hM⟩ := exists_coeff_bound (C := C) hR hS hν
  have hb := hM P Q hP hQ
  refine (ps_hasDerivAt (fun k => (hb k).1) hSx S0).congr_deriv ?_
  rw [mul_comm]
  unfold ps
  rw [tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm (ps_summable (fun k => (hb k).2) hSx S0)
    (ps_summable hP hx hR), ← tsum_neg]
  refine tsum_congr fun k => ?_
  change (k + 1) * cw P Q ν (k + 1) * x ^ k = _
  rw [cw_succ, neg_mul, sum_mul]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  have hj : j ≤ k := Nat.lt_succ_iff.1 (mem_range.1 hj)
  have : x ^ k = x ^ j * x ^ (k - j) := by rw [← pow_add, Nat.add_sub_cancel' hj]
  rw [this]; ring

/-- The differential equation for `m`. -/
lemma ode_m {P Q : ℕ → ℝ} {C R ν x : ℝ} (hR : 0 < R) (hν : 0 < ν) (hP : ∀ j, |P j| ≤ C * R ^ j)
    (hQ : ∀ j, |Q j| ≤ C * R ^ j) (hx : R * |x| < 1) :
    ∃ d, HasDerivAt (ps (cm P Q ν)) d x ∧ x * d + ν * ps (cm P Q ν) x = ps Q x * ps (cw P Q ν) x := by
  obtain ⟨S, hS, hSx⟩ := exists_radius hR hx
  have S0 := hR.trans hS
  obtain ⟨M, M0, hM⟩ := exists_coeff_bound (C := C) hR hS hν
  have hb := hM P Q hP hQ
  refine ⟨_, ps_hasDerivAt (fun k => (hb k).2) hSx S0, ?_⟩
  have s1 := (ps_summable (fun k => (hb k).2) hSx S0).of_norm
  have s3 : Summable fun k : ℕ => (k:ℝ) * cm P Q ν k * x ^ k := by
    obtain ⟨T, hT, hTx⟩ := exists_radius S0 hSx
    refine Summable.of_norm_bounded
      ((summable_pow_mul_geometric_of_norm_lt_one 1 (r := S * |x|) (by
        rwa [Real.norm_eq_abs, abs_of_nonneg (by positivity)])).mul_left M) fun k => ?_
    rw [norm_mul, norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, Nat.abs_cast, mul_pow]
    calc (k:ℝ) * |cm P Q ν k| * |x| ^ k ≤ k * (M * S ^ k) * |x| ^ k := by
          have := (hb k).2
          gcongr
      _ = _ := by ring
  have s4 : x * ps (fun k => (k + 1) * cm P Q ν (k + 1)) x = ∑' k : ℕ, (k:ℝ) * cm P Q ν k * x ^ k := by
    rw [s3.tsum_eq_zero_add]
    unfold ps
    rw [← tsum_mul_left]
    simp only [CharP.cast_eq_zero, zero_mul, zero_add]
    refine tsum_congr fun k => ?_
    push_cast; ring
  rw [s4, mul_comm (ps Q x)]
  unfold ps
  rw [tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm (ps_summable (fun k => (hb k).1) hSx S0)
    (ps_summable hQ hx hR), ← tsum_mul_left, ← s3.tsum_add (s1.mul_left ν)]
  refine tsum_congr fun k => ?_
  have e : (k:ℝ) * cm P Q ν k * x ^ k + ν * (cm P Q ν k * x ^ k) = (k + ν) * cm P Q ν k * x ^ k := by ring
  rw [e, cm_eq P Q hν, sum_mul]
  refine sum_congr rfl fun j hj => ?_
  have hj : j ≤ k := Nat.lt_succ_iff.1 (mem_range.1 hj)
  have : x ^ k = x ^ j * x ^ (k - j) := by rw [← pow_add, Nat.add_sub_cancel' hj]
  rw [this]; ring

lemma analyticAt_w {P Q : ℕ → ℝ} {C R ν x : ℝ} (hR : 0 < R) (hν : 0 < ν) (hP : ∀ j, |P j| ≤ C * R ^ j)
    (hQ : ∀ j, |Q j| ≤ C * R ^ j) (hx : R * |x| < 1) : AnalyticAt ℝ (ps (cw P Q ν)) x := by
  obtain ⟨S, hS, hSx⟩ := exists_radius hR hx
  obtain ⟨M, M0, hM⟩ := exists_coeff_bound (C := C) hR hS hν
  exact ps_analyticAt (fun k => (hM P Q hP hQ k).1) hSx (hR.trans hS)

end LpChristoffel
