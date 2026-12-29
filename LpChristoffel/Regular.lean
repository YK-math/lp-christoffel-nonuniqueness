module

public import LpChristoffel.Threshold
public import LpChristoffel.Pair

@[expose] public section

/-!
# Regularity at `s = 0`

At the critical parameter the solution `W τ (1 - s)` is a multiple of the solution that is analytic at `s = 0`, because
their Wronskian vanishes. This gives a smooth solution of the linearized equation on a neighbourhood of `[0,1]`.
-/

open Filter Topology Set
open scoped ContDiff

namespace LpChristoffel

lemma analytic_coeffs {F : ℝ → ℝ} (hF : AnalyticAt ℝ F 0) :
    ∃ (c : ℕ → ℝ) (C R : ℝ), 0 < R ∧ (∀ j, |c j| ≤ C * R ^ j) ∧ ∀ᶠ s in 𝓝 0, ps c s = F s := by
  obtain ⟨p, r, hp⟩ := hF
  obtain ⟨ρ, h0, hρ⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 (hp.r_pos.trans_le hp.r_le)
  obtain ⟨C, -, hC⟩ := p.norm_mul_pow_le_of_lt_radius hρ
  have ρ0 : (0:ℝ) < ρ := by exact_mod_cast h0
  refine ⟨p.coeff, C, (ρ:ℝ)⁻¹, inv_pos.2 ρ0, fun j => ?_, ?_⟩
  · have := hC j
    rw [p.norm_apply_eq_norm_coef, Real.norm_eq_abs] at this
    rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    exact this
  · filter_upwards [hasFPowerSeriesAt_iff.1 hp.hasFPowerSeriesAt] with s hs
    rw [zero_add] at hs
    rw [← hs.tsum_eq]
    simp [ps, mul_comm]

lemma analyticAt_one_sub_rpow (q : ℝ) : AnalyticAt ℝ (fun s : ℝ => (1 - s) ^ q) 0 := by
  have a : AnalyticAt ℝ (fun s : ℝ => 1 - s) 0 := analyticAt_const.sub analyticAt_id
  have b : AnalyticAt ℝ (fun s : ℝ => Real.exp (Real.log (1 - s) * q)) 0 :=
    ((a.log (by norm_num)).mul analyticAt_const).rexp
  refine b.congr ?_
  filter_upwards [gt_mem_nhds (one_pos (α := ℝ))] with s hs
  exact (Real.rpow_def_of_pos (sub_pos.2 hs) q).symm

/-- The regular solution at a singular point with exponent `ν = 1`. -/
lemma exists_regular {P Q : ℝ → ℝ} (hP : AnalyticAt ℝ P 0) (hQ : AnalyticAt ℝ Q 0) :
    ∃ y m : ℝ → ℝ, AnalyticAt ℝ y 0 ∧ y 0 = 1 ∧ ContinuousAt m 0 ∧
      ∀ᶠ s in 𝓝 0, HasDerivAt y (-(P s * m s)) s ∧ ∃ d, HasDerivAt m d s ∧ s * d + m s = Q s * y s := by
  obtain ⟨c, C, R, R0, hc, ec⟩ := analytic_coeffs hP
  obtain ⟨c', C', R', R0', hc', ec'⟩ := analytic_coeffs hQ
  have C0 : 0 ≤ C := by simpa using (abs_nonneg _).trans (hc 0)
  have C0' : 0 ≤ C' := by simpa using (abs_nonneg _).trans (hc' 0)
  have b1 : ∀ j, |c j| ≤ max C C' * max R R' ^ j := fun j => (hc j).trans
    (mul_le_mul (le_max_left _ _) (pow_le_pow_left₀ R0.le (le_max_left _ _) j) (by positivity) (by positivity))
  have b2 : ∀ j, |c' j| ≤ max C C' * max R R' ^ j := fun j => (hc' j).trans
    (mul_le_mul (le_max_right _ _) (pow_le_pow_left₀ R0'.le (le_max_right _ _) j) (by positivity) (by positivity))
  have S0 : 0 < max R R' := lt_max_of_lt_left R0
  have z : max R R' * |(0:ℝ)| < 1 := by simp
  refine ⟨ps (cw c c' 1), ps (cm c c' 1), analyticAt_w S0 one_pos b1 b2 z, by rw [ps_zero, cw_zero], ?_, ?_⟩
  · obtain ⟨d, h, -⟩ := ode_m S0 one_pos b1 b2 z
    exact h.continuousAt
  · have e : ∀ᶠ s in 𝓝 (0:ℝ), max R R' * |s| < 1 :=
      (by fun_prop : Continuous fun s : ℝ => max R R' * |s|).continuousAt.eventually (gt_mem_nhds z)
    filter_upwards [e, ec, ec'] with s hs h1 h2
    have := ode_w S0 one_pos b1 b2 hs
    obtain ⟨d, h3, h4⟩ := ode_m S0 one_pos b1 b2 hs
    exact ⟨by rwa [← h1], d, h3, by rw [← h2]; linarith⟩

/-- A function with vanishing derivative on `(0,δ)` is constant there. -/
lemma const_of_deriv {f : ℝ → ℝ} {δ : ℝ} (h : ∀ s ∈ Ioo 0 δ, HasDerivAt f 0 s) {s t : ℝ} (hs : s ∈ Ioo 0 δ)
    (ht : t ∈ Ioo 0 δ) : f s = f t := by
  wlog hst : s ≤ t generalizing s t
  · exact (this ht hs (le_of_not_ge hst)).symm
  have mem : ∀ x ∈ Icc s t, x ∈ Ioo 0 δ := fun x hx => ⟨hs.1.trans_le hx.1, hx.2.trans_lt ht.2⟩
  exact le_antisymm (mono_of_deriv (f' := fun _ => 0) (fun x hx => h x (mem x hx)) (fun _ _ => le_rfl) hst)
    (anti_of_deriv (f' := fun _ => 0) (fun x hx => h x (mem x hx)) (fun _ _ => le_rfl) hst)

section
variable {n : ℕ} {Λ τ : ℝ}

lemma gg_eq (τ s : ℝ) : 1 - τ * (1 - s) = gg τ s := by unfold gg; ring

lemma rx_eq (n : ℕ) (τ s : ℝ) : rx n τ (1 - s) = rr n τ s := by unfold rx rr; rw [gg_eq]

lemma abs_sub_lt {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 2) : |1 - s| < 1 := by
  rw [abs_lt]; constructor <;> linarith [hs.1, hs.2]

lemma hasDerivAt_W_comp (hn : 3 ≤ n) (hΛ : 0 ≤ Λ) (hτ : τ ∈ Icc (0:ℝ) 1) {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 2) :
    HasDerivAt (fun s => W n Λ τ (1 - s)) (Mf n Λ τ (1 - s) / (s * gg τ s)) s := by
  have h := HasDerivAt.comp s (hasDerivAt_W hn hΛ hτ (abs_sub_lt hs)) ((hasDerivAt_id' s).const_sub 1)
  refine h.congr_deriv ?_
  rw [gg_eq]; ring_nf

lemma hasDerivAt_Mf_comp (hn : 3 ≤ n) (hΛ : 0 ≤ Λ) (hτ : τ ∈ Icc (0:ℝ) 1) {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 2) :
    ∃ d, HasDerivAt (fun s => Mf n Λ τ (1 - s)) d s ∧
      (1 - s) * d = (n - 2) / 2 * Mf n Λ τ (1 - s) - Λ * rr n τ s * W n Λ τ (1 - s) := by
  obtain ⟨d, h1, h2⟩ := ode_Mf hn hΛ hτ (abs_sub_lt hs)
  refine ⟨_, HasDerivAt.comp s h1 ((hasDerivAt_id' s).const_sub 1), ?_⟩
  rw [rx_eq] at h2; linarith

/-- The linearized equation on `(0,1)`. -/
lemma linEq_interior (hn : 3 ≤ n) (hΛ : 0 ≤ Λ) (hτ : τ ∈ Icc (0:ℝ) 1) (hτ1 : τ < 1) {w : ℝ → ℝ} {s : ℝ}
    (hs : s ∈ Ioo (0:ℝ) 1) (hw : w =ᶠ[𝓝 s] fun s => W n Λ τ (1 - s)) : LinEq n (4 * Λ) τ w s := by
  have s2 : s ∈ Ioo (0:ℝ) 2 := ⟨hs.1, by linarith [hs.2]⟩
  have d1 : deriv w =ᶠ[𝓝 s] fun s => Mf n Λ τ (1 - s) / (s * gg τ s) := by
    filter_upwards [hw.eventuallyEq_nhds, isOpen_Ioo.mem_nhds s2] with t h1 h2
    rw [h1.deriv_eq, (hasDerivAt_W_comp hn hΛ hτ h2).deriv]
  have g0 := gg_pos hτ.1 hτ1 hs.1.le
  obtain ⟨d, h1, h2⟩ := hasDerivAt_Mf_comp hn hΛ hτ s2
  have d2 := h1.div ((hasDerivAt_id' s).mul (hasDerivAt_gg τ s)) (mul_pos hs.1 g0).ne'
  have x1 : 0 < 1 - s := by linarith [hs.2]
  unfold LinEq
  rw [d1.deriv_eq, d1.self_of_nhds, hw.self_of_nhds]
  have : deriv (fun s => Mf n Λ τ (1 - s) / (s * gg τ s)) s = _ := d2.deriv
  rw [this]
  simp only [Pi.mul_apply]
  have hd : d = ((n - 2) / 2 * Mf n Λ τ (1 - s) - Λ * rr n τ s * W n Λ τ (1 - s)) / (1 - s) := by
    rw [eq_div_iff x1.ne']; linarith
  rw [hd]
  have s0 := hs.1
  generalize gg τ s = g at *
  field_simp
  ring

/-- **A smooth solution of the linearized equation** for some background ellipsoid. -/
theorem exists_kernel (hn : 3 ≤ n) (hΛ : 1 / 4 < Λ) (hΛ2 : Λ ≤ 1 / 2) :
    ∃ (τ : ℝ) (w : ℝ → ℝ), 0 ≤ τ ∧ τ < 1 ∧ (∀ s ∈ Icc (0:ℝ) 1, ContDiffAt ℝ ∞ w s) ∧
      (∀ s ∈ Icc (0:ℝ) 1, LinEq n (4 * Λ) τ w s) ∧ ∃ s ∈ Icc (0:ℝ) 1, ∃ t ∈ Icc (0:ℝ) 1, w s ≠ w t := by
  obtain ⟨τ, h0, h1, ⟨x₁, hx, hW⟩, tM, tW⟩ := exists_critical hn hΛ hΛ2
  have Λ0 : 0 < Λ := by linarith
  have hτ : τ ∈ Icc (0:ℝ) 1 := ⟨h0, h1.le⟩
  have g0 : gg τ 0 ≠ 0 := (gg_pos h0 h1 le_rfl).ne'
  have ag : AnalyticAt ℝ (gg τ) 0 := by unfold gg; fun_prop
  have ap : ∀ q : ℝ, AnalyticAt ℝ (fun s : ℝ => (1 - s) ^ q) 0 := analyticAt_one_sub_rpow
  set ν : ℝ := (n - 2) / 2 with hν
  have aP : AnalyticAt ℝ (fun s : ℝ => ((1 - s) ^ ν * gg τ s)⁻¹) 0 := ((ap ν).mul ag).inv (by simpa using g0)
  have ar : AnalyticAt ℝ (rr n τ) 0 := by
    unfold rr; exact analyticAt_const.add (analyticAt_const.div ag g0)
  have aQ : AnalyticAt ℝ (fun s : ℝ => Λ * (1 - s) ^ (ν - 1) * rr n τ s) 0 := (analyticAt_const.mul (ap _)).mul ar
  obtain ⟨y, m, ay, y0, cm, ode⟩ := exists_regular aP aQ
  have yp : ∀ᶠ s in 𝓝 (0:ℝ), 0 < y s := ay.continuousAt.eventually (lt_mem_nhds (by rw [y0]; exact one_pos))
  obtain ⟨δ', δ0', hδ'⟩ := Metric.eventually_nhds_iff.1 (ode.and yp)
  set δ := min δ' 1 with hδ
  have δ0 : 0 < δ := lt_min δ0' one_pos
  have ne : ∀ s ∈ Ioo 0 δ, s ∈ Ioo (0:ℝ) 1 ∧ dist s 0 < δ' := fun s hs =>
    ⟨⟨hs.1, hs.2.trans_le (min_le_right _ _)⟩, by
      rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]; exact hs.2.trans_le (min_le_left _ _)⟩
  set J : ℝ → ℝ := fun s => (1 - s) ^ ν * Mf n Λ τ (1 - s) * y s + s * m s * W n Λ τ (1 - s) with hJ
  have dJ : ∀ s ∈ Ioo 0 δ, HasDerivAt J 0 s := fun s hs => by
    obtain ⟨s1, s2⟩ := ne s hs
    obtain ⟨⟨oy, d, om, e1⟩, yp⟩ := hδ' s2
    have s3 : s ∈ Ioo (0:ℝ) 2 := ⟨s1.1, by linarith [s1.2]⟩
    obtain ⟨D, oM, e2⟩ := hasDerivAt_Mf_comp hn Λ0.le hτ s3
    have oW := hasDerivAt_W_comp hn Λ0.le hτ s3
    have x1 : 0 < 1 - s := by linarith [s1.2]
    have op := ((hasDerivAt_id' s).const_sub 1).rpow_const (p := ν) (Or.inl x1.ne')
    refine (((op.mul oM).mul oy).add (((hasDerivAt_id' s).mul om).mul oW)).congr_deriv ?_
    simp only [Pi.mul_apply]
    have p1 : (1 - s) ^ ν = (1 - s) ^ (ν - 1) * (1 - s) := by
      rw [Real.rpow_sub x1, Real.rpow_one]; field_simp
    have p2 : 0 < (1 - s) ^ (ν - 1) := Real.rpow_pos_of_pos x1 _
    have g1 := gg_pos h0 h1 s1.1.le
    have s0 := s1.1
    rw [p1] at oy ⊢
    generalize (1 - s) ^ (ν - 1) = q at *
    generalize gg τ s = g at *
    have c1 : (-1 * ν * q * Mf n Λ τ (1 - s) + q * (1 - s) * D) * y s = -(q * Λ * rr n τ s * W n Λ τ (1 - s)) * y s := by
      have : q * (1 - s) * D = q * (ν * Mf n Λ τ (1 - s) - Λ * rr n τ s * W n Λ τ (1 - s)) := by rw [← e2]; ring
      rw [this]; ring
    rw [c1]
    have c2 : (1 * m s + s * d) * W n Λ τ (1 - s) = Λ * q * rr n τ s * y s * W n Λ τ (1 - s) := by rw [← e1]; ring
    rw [c2]
    field_simp
    ring
  have t0 : Tendsto (fun s : ℝ => 1 - s) (𝓝[>] 0) (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := ((by fun_prop : Continuous fun s : ℝ => 1 - s).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa using this
    · filter_upwards [self_mem_nhdsWithin] with s hs
      have : 0 < s := hs
      show 1 - s < 1
      linarith
  have tJ : Tendsto J (𝓝[>] 0) (𝓝 0) := by
    have u1 : Tendsto (fun s : ℝ => (1 - s) ^ ν * y s) (𝓝[>] 0) (𝓝 1) := by
      have := ((ap ν).continuousAt.mul ay.continuousAt).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      have e : (1 - (0:ℝ)) ^ ν * y 0 = 1 := by rw [sub_zero, Real.one_rpow, y0, mul_one]
      exact this.trans_eq (congrArg 𝓝 e)
    have u2 := cm.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    have u3 := (u1.mul (tM.comp t0)).add (u2.mul (tW.comp t0))
    simp only [mul_zero, add_zero] at u3
    refine u3.congr fun s => ?_
    simp only [hJ, Function.comp_apply]; ring
  have J0 : ∀ s ∈ Ioo 0 δ, J s = 0 := fun s hs => by
    have : Tendsto J (𝓝[>] 0) (𝓝 (J s)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT δ0] with t ht using const_of_deriv dJ hs ht
    exact tendsto_nhds_unique this tJ
  have dq : ∀ s ∈ Ioo 0 δ, HasDerivAt (fun s => W n Λ τ (1 - s) / y s) 0 s := fun s hs => by
    obtain ⟨s1, s2⟩ := ne s hs
    obtain ⟨⟨oy, -⟩, yp⟩ := hδ' s2
    have s3 : s ∈ Ioo (0:ℝ) 2 := ⟨s1.1, by linarith [s1.2]⟩
    refine ((hasDerivAt_W_comp hn Λ0.le hτ s3).div oy yp.ne').congr_deriv ?_
    have x1 : 0 < 1 - s := by linarith [s1.2]
    have p2 : 0 < (1 - s) ^ ν := Real.rpow_pos_of_pos x1 _
    have g1 := gg_pos h0 h1 s1.1.le
    have s0 := s1.1
    have j := J0 s hs
    simp only [hJ] at j
    rw [div_eq_zero_iff]; left
    have : Mf n Λ τ (1 - s) / (s * gg τ s) * y s - W n Λ τ (1 - s) * -(((1 - s) ^ ν * gg τ s)⁻¹ * m s) =
        ((1 - s) ^ ν * Mf n Λ τ (1 - s) * y s + s * m s * W n Λ τ (1 - s)) / (s * gg τ s * (1 - s) ^ ν) := by
      field_simp
      ring
    rw [this, j, zero_div]
  have hδ2 : δ / 2 ∈ Ioo 0 δ := ⟨by linarith, by linarith⟩
  set c := W n Λ τ (1 - δ / 2) / y (δ / 2) with hc
  have Wy : ∀ s ∈ Ioo 0 δ, W n Λ τ (1 - s) = c * y s := fun s hs => by
    have := const_of_deriv dq hs hδ2
    have yp := (hδ' (ne s hs).2).2
    rw [← hc] at this
    rw [← this, div_mul_cancel₀ _ yp.ne']
  set w : ℝ → ℝ := fun s => if 0 < s then W n Λ τ (1 - s) else c * y s with hw
  have w1 : ∀ s, 0 < s → w =ᶠ[𝓝 s] fun s => W n Λ τ (1 - s) := fun s hs => by
    filter_upwards [lt_mem_nhds hs] with t ht
    simp only [hw, ite_eq_left ht]
  have w0 : w =ᶠ[𝓝 0] fun s => c * y s := by
    filter_upwards [gt_mem_nhds δ0] with t ht
    by_cases h : 0 < t
    · simp only [hw, ite_eq_left h]; exact Wy t ⟨h, ht⟩
    · simp only [hw, ite_eq_right h]
  have smooth : ∀ s ∈ Icc (0:ℝ) 1, ContDiffAt ℝ ∞ w s := fun s hs => by
    rcases hs.1.eq_or_lt with h | h
    · rw [← h]
      exact (analyticAt_const.mul ay).contDiffAt.congr_of_eventuallyEq w0
    · refine ContDiffAt.congr_of_eventuallyEq ?_ (w1 s h)
      have a := analyticAt_W hn Λ0.le hτ (abs_sub_lt (s := s) ⟨h, by linarith [hs.2]⟩)
      exact (a.contDiffAt (n := ∞)).comp s (by fun_prop : ContDiffAt ℝ ∞ (fun s : ℝ => 1 - s) s)
  refine ⟨τ, w, h0, h1, smooth, fun s hs => ?_, 1, by simp, 1 - x₁, ⟨by linarith [hx.2], by linarith [hx.1]⟩, ?_⟩
  · have co : ContinuousAt (fun s => 4 * s * (1 - s) * deriv (deriv w) s + (4 - 2 * n * s) * deriv w s
        + 4 * s * (1 - s) * (τ / gg τ s) * deriv w s + 4 * Λ * (rr n τ s / gg τ s) * w s) s := by
      have c0 := (smooth s hs).continuousAt
      have c1 := continuousAt_deriv (smooth s hs)
      have c2 := continuousAt_deriv (contDiffAt_deriv (smooth s hs))
      have gs := (gg_pos h0 h1 hs.1).ne'
      have cg : ContinuousAt (gg τ) s := by unfold gg; fun_prop
      have cr : ContinuousAt (rr n τ) s := by
        unfold rr; exact continuousAt_const.add (continuousAt_const.div cg gs)
      have c3 : ContinuousAt (fun s => τ / gg τ s) s := continuousAt_const.div cg gs
      have c4 : ContinuousAt (fun s => rr n τ s / gg τ s) s := cr.div cg gs
      fun_prop
    have : (𝓝[Ioo 0 1] s).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo zero_ne_one]; exact hs
    refine tendsto_nhds_unique (co.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioo 0 1))) ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (linEq_interior hn Λ0.le hτ h1 ht (w1 t ht.1)).symm
  · have a1 : w 1 = 1 := by simp [hw, W_zero]
    have a2 : w (1 - x₁) = W n Λ τ x₁ := by simp [hw, hx.2]
    rw [a1, a2]; linarith

end

end LpChristoffel
