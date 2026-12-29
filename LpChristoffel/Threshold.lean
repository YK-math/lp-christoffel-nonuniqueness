module

public import LpChristoffel.Critical

@[expose] public section

/-!
# The largest parameter with nonnegative flux
-/

open Filter Topology Set

namespace LpChristoffel

variable {n : ℕ} {Λ : ℝ}

section
variable {τ : ℝ}

/-- `(1 - x) W → 0` at `x = 1`. -/
lemma tendsto_mul_W (hn : 3 ≤ n) (hΛ : 0 ≤ Λ) (hτ : τ ∈ Icc (0:ℝ) 1) (hτ1 : τ < 1)
    (hM : ∀ x ∈ Ico (0:ℝ) 1, 0 ≤ Mf n Λ τ x) {x₁ : ℝ} (hx : x₁ ∈ Ioo (0:ℝ) 1)
    (hW : ∀ x, x₁ ≤ x → x < 1 → W n Λ τ x < 0) : Tendsto (fun x => (1 - x) * W n Λ τ x) (𝓝[<] 1) (𝓝 0) := by
  have ev : ∀ᶠ x in 𝓝[<] (1:ℝ), x ∈ Ico x₁ 1 := Ico_mem_nhdsLT hx.2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ((tendsto_log_small
    (W n Λ τ x₁ - Mf n Λ τ x₁ / (1 - τ) * Real.log (1 - x₁)) (Mf n Λ τ x₁ / (1 - τ))).mono_left nhdsWithin_le_nhds)
    tendsto_const_nhds ?_ ?_
  · filter_upwards [ev] with x h
    refine mul_le_mul_of_nonneg_left ?_ (by linarith [h.2])
    refine W_lower hn hΛ hτ hτ1 hx.1.le h.1 h.2 fun y hy => ?_
    have mem : ∀ z ∈ Icc x₁ y, z ∈ Ico (0:ℝ) 1 := fun z hz => ⟨hx.1.le.trans hz.1, (hz.2.trans hy.2).trans_lt h.2⟩
    exact ⟨hM y (mem y ⟨hy.1, le_rfl⟩), Mf_anti hn hΛ hτ hx.1 (hy.2.trans_lt h.2) hy.1 (fun z hz => hM z (mem z hz))
      fun z hz => (hW z hz.1 (mem z hz).2).le⟩
  · filter_upwards [ev] with x h
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith [h.2]) (hW x h.1 h.2).le

/-- Strict positivity of the flux, if it stays away from zero near `x = 1`. -/
lemma Mf_pos_of_lower (hn : 3 ≤ n) (hΛ : 0 < Λ) (hτ : τ ∈ Icc (0:ℝ) 1) (hM : ∀ x ∈ Ico (0:ℝ) 1, 0 ≤ Mf n Λ τ x)
    {x₁ ε : ℝ} (hx : x₁ ∈ Ioo (0:ℝ) 1) (hε : 0 < ε)
    (low : ∀ x, x₁ ≤ x → x < 1 → ε ≤ Mf n Λ τ x) {x : ℝ} (h : x ∈ Ico (0:ℝ) 1) : 0 < Mf n Λ τ x := by
  rcases le_or_gt x₁ x with h1 | h1
  · exact hε.trans_le (low x h1 h.2)
  rcases h.1.eq_or_lt with h0 | h0
  · rw [← h0]; exact Mf_zero_pos hn hΛ hτ
  rcases lt_or_ge (W n Λ τ x) 0 with hw | hw
  · have mem : ∀ z ∈ Icc x x₁, z ∈ Ico (0:ℝ) 1 := fun z hz => ⟨h.1.trans hz.1, hz.2.trans_lt hx.2⟩
    have := Mf_anti hn hΛ.le hτ h0 hx.2 h1.le (fun z hz => hM z (mem z hz)) fun z hz =>
      (W_anti hn hΛ.le hτ h.1 (mem z hz).2 hz.1 fun y hy => hM y (mem y ⟨hy.1, hy.2.trans hz.2⟩)).trans hw.le
    exact (hε.trans_le (low x₁ le_rfl hx.2)).trans_le this
  · by_contra hc
    have hc : Mf n Λ τ x = 0 := le_antisymm (not_lt.1 hc) (hM x h)
    have e1 := (continuousAt_Mf hn hΛ.le hτ (x := 0) (by simp)).eventually (lt_mem_nhds (Mf_zero_pos hn hΛ hτ))
    obtain ⟨y, ⟨hy1, hy2⟩, hy3⟩ := (((e1.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : Ioi (0:ℝ) ∈ 𝓝[>] 0)).and
      ((gt_mem_nhds h0).filter_mono (nhdsWithin_le_nhds (s := Ioi 0)))).exists
    have hy2 : 0 < y := hy2
    have mem : ∀ z ∈ Icc y x, z ∈ Ico (0:ℝ) 1 := fun z hz => ⟨hy2.le.trans hz.1, hz.2.trans_lt h.2⟩
    have := pow_Mf_mono hn hΛ.le hτ hy2 h.2 hy3.le (fun z hz => hM z (mem z hz)) fun z hz =>
      hw.trans (W_anti hn hΛ.le hτ (mem z hz).1 h.2 hz.2 fun w hw => hM w (mem w ⟨hz.1.trans hw.1, hw.2⟩))
    rw [hc, mul_zero] at this
    have : 0 < y ^ n * Mf n Λ τ y := by positivity
    linarith

/-- The trapping argument: if the flux is large compared with `(1 - x) |W|` at a point close to `x = 1`, it stays
nonnegative. -/
lemma trap (hn : 3 ≤ n) (hΛ : 0 < Λ) (hτ : τ ∈ Icc (0:ℝ) 1) {d K x₂ : ℝ} (hd : 0 < d) (hτd : d ≤ 1 - τ)
    (hx : 1 / 2 ≤ x₂) (hx1 : x₂ < 1) (hK : Mf n Λ τ x₂ ≤ K) (hW : W n Λ τ x₂ < 0) (hpos : 0 < Mf n Λ τ x₂)
    (h : 0 < Mf n Λ τ x₂ + 2 * Λ * (n - 1) * ((1 - x₂) * W n Λ τ x₂)
      - ((n - 2) + 2 * Λ * (n - 1) / d) * K * (1 - x₂)) {x : ℝ} (hx2 : x₂ ≤ x) (hx3 : x < 1) : 0 ≤ Mf n Λ τ x := by
  by_contra! hneg
  have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
  set Q := 2 * Λ * (n - 1) with hQ
  have Q0 : 0 ≤ Q := mul_nonneg (by positivity) (by linarith)
  set L := ((n - 2) + Q / d) * K with hL
  have K0 : 0 < K := hpos.trans_le hK
  have L0 : 0 ≤ L := mul_nonneg (add_nonneg (by linarith) (by positivity)) K0.le
  have mem : ∀ y ∈ Icc x₂ x, y ∈ Ico (0:ℝ) 1 := fun y hy => ⟨by linarith [hy.1], hy.2.trans_lt hx3⟩
  have co : ∀ y ∈ Icc x₂ x, ContinuousAt (Mf n Λ τ) y := fun y hy =>
    continuousAt_Mf hn hΛ.le hτ (abs_lt_one (mem y hy))
  have cp : IsCompact (Icc x₂ x ∩ Mf n Λ τ ⁻¹' Iic 0) :=
    isCompact_Icc.of_isClosed_subset (ContinuousOn.preimage_isClosed_of_isClosed
      (fun y hy => (co y hy).continuousWithinAt) isClosed_Icc isClosed_Iic) inter_subset_left
  obtain ⟨x₃, ⟨h3, h3'⟩, least⟩ := cp.exists_isLeast ⟨x, ⟨hx2, le_rfl⟩, hneg.le⟩
  have h3' : Mf n Λ τ x₃ ≤ 0 := h3'
  have h23 : x₂ < x₃ := lt_of_le_of_ne h3.1 fun e => by rw [← e] at h3'; linarith
  have posb : ∀ y, x₂ ≤ y → y < x₃ → 0 < Mf n Λ τ y := fun y h1 h2 => by
    by_contra hc
    exact absurd (least ⟨⟨h1, h2.le.trans h3.2⟩, not_lt.1 hc⟩) (not_le.2 h2)
  have z3 : Mf n Λ τ x₃ = 0 := by
    refine le_antisymm h3' ?_
    have t := (co x₃ h3).tendsto.mono_left (nhdsWithin_le_nhds (s := Iio x₃))
    refine ge_of_tendsto t ?_
    filter_upwards [Ico_mem_nhdsLT h23] with y hy using (posb y hy.1 hy.2).le
  have mem3 : ∀ y ∈ Icc x₂ x₃, y ∈ Icc x₂ x := fun y hy => ⟨hy.1, hy.2.trans h3.2⟩
  have nn : ∀ y ∈ Icc x₂ x₃, 0 ≤ Mf n Λ τ y := fun y hy => by
    rcases hy.2.eq_or_lt with e | e
    · rw [e, z3]
    · exact (posb y hy.1 e).le
  have Wn : ∀ y ∈ Icc x₂ x₃, W n Λ τ y < 0 := fun y hy =>
    (W_anti hn hΛ.le hτ (by linarith) (mem y (mem3 y hy)).2 hy.1 fun z hz => nn z ⟨hz.1, hz.2.trans hy.2⟩).trans_lt hW
  have Mu : ∀ y ∈ Icc x₂ x₃, Mf n Λ τ y ≤ K := fun y hy =>
    (Mf_anti hn hΛ.le hτ (by linarith) (mem y (mem3 y hy)).2 hy.1 (fun z hz => nn z ⟨hz.1, hz.2.trans hy.2⟩)
      fun z hz => (Wn z ⟨hz.1, hz.2.trans hy.2⟩).le).trans hK
  choose! D hD hD2 using fun y (hy : y ∈ Icc x₂ x₃) => ode_Mf hn hΛ.le hτ (abs_lt_one (mem y (mem3 y hy)))
  have k := mono_of_deriv (f := fun y => Mf n Λ τ y + Q * ((1 - y) * W n Λ τ y) + L * y)
    (fun y hy => ((hD y hy).add ((((hasDerivAt_id' y).const_sub 1).mul
      (hasDerivAt_W hn hΛ.le hτ (abs_lt_one (mem y (mem3 y hy))))).const_mul Q)).add
      ((hasDerivAt_id' y).const_mul L)) (fun y hy => ?_) h23.le
  · rw [z3] at k
    have q1 : Q * ((1 - x₃) * W n Λ τ x₃) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos Q0
      (mul_nonpos_of_nonneg_of_nonpos (by linarith [h3.2]) (Wn x₃ ⟨h3.1, le_rfl⟩).le)
    have q2 : L * x₃ ≤ L * 1 := mul_le_mul_of_nonneg_left (by linarith [h3.2]) L0
    linarith
  · have my := mem y (mem3 y hy)
    have y0 : 0 < y := by linarith [hy.1]
    have y1 : 0 < 1 - y := by linarith [my.2]
    have m0 := nn y hy
    have m1 := Mu y hy
    have w0 := Wn y hy
    have r := rx_bounds hn hτ my
    have e := hD2 y hy
    have p1 := one_sub_pos hτ (abs_lt_one my)
    have p2 : d ≤ 1 - τ * y := by nlinarith [hτ.1, my.2]
    have t1 : Mf n Λ τ y / (1 - τ * y) ≤ K / d := div_le_div₀ K0.le m1 hd p2
    have t2 : (1 - y) * -(Mf n Λ τ y / ((1 - y) * (1 - τ * y))) = -(Mf n Λ τ y / (1 - τ * y)) := by
      field_simp
    have t3 : Q * W n Λ τ y - (n - 2) * K ≤ D y := by
      have e' : D y = (Λ * rx n τ y * W n Λ τ y - (n - 2) / 2 * Mf n Λ τ y) / y := by
        rw [eq_div_iff y0.ne']; linarith
      rw [e', le_div_iff₀ y0]
      have s1 : Λ * (n - 1) * W n Λ τ y ≤ Λ * rx n τ y * W n Λ τ y :=
        mul_le_mul_of_nonpos_right (mul_le_mul_of_nonneg_left r.2 hΛ.le) w0.le
      have s2 : (n - 2 : ℝ) / 2 * Mf n Λ τ y ≤ (n - 2) / 2 * K := mul_le_mul_of_nonneg_left m1 (by linarith)
      have s3 : Q * W n Λ τ y - (n - 2) * K ≤ 0 := by
        have := mul_nonpos_of_nonneg_of_nonpos Q0 w0.le
        have := mul_nonneg (by linarith : (0:ℝ) ≤ n - 2) K0.le
        linarith
      have s4 : (Q * W n Λ τ y - (n - 2) * K) * y ≤ (Q * W n Λ τ y - (n - 2) * K) * (1 / 2) :=
        mul_le_mul_of_nonpos_left (by linarith [hy.1]) s3
      rw [hQ] at s4 ⊢
      linarith
    have t4 : Q * (Mf n Λ τ y / (1 - τ * y)) ≤ Q * (K / d) := mul_le_mul_of_nonneg_left t1 Q0
    have t5 : L = (n - 2) * K + Q * (K / d) := by rw [hL]; ring
    rw [t2, t5]
    linarith

end

/-- **The critical parameter.** -/
theorem exists_critical (hn : 3 ≤ n) (hΛ : 1 / 4 < Λ) (hΛ2 : Λ ≤ 1 / 2) :
    ∃ τ, 0 ≤ τ ∧ τ < 1 ∧ (∃ x ∈ Ioo (0:ℝ) 1, W n Λ τ x < 0) ∧ Tendsto (Mf n Λ τ) (𝓝[<] 1) (𝓝 0) ∧
      Tendsto (fun x => (1 - x) * W n Λ τ x) (𝓝[<] 1) (𝓝 0) := by
  have Λ0 : 0 < Λ := by linarith
  have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
  let A : Set ℝ := Icc 0 1 ∩ ⋂ x ∈ Ico (0:ℝ) 1, {τ | 0 ≤ Mf n Λ (cl τ) x}
  have cM : ∀ x ∈ Ico (0:ℝ) 1, Continuous fun τ => Mf n Λ (cl τ) x := fun x hx => continuous_iff_continuousAt.2 fun τ =>
    ContinuousAt.comp (f := fun τ : ℝ => (τ, x)) (continuousAt_W_Mf hn Λ0.le τ (abs_lt_one hx)).2 (by fun_prop)
  have cA : IsCompact A := isCompact_Icc.inter_right
    (isClosed_biInter fun x hx => isClosed_le continuous_const (cM x hx))
  have mA : ∀ τ, τ ∈ A ↔ τ ∈ Icc (0:ℝ) 1 ∧ ∀ x ∈ Ico (0:ℝ) 1, 0 ≤ Mf n Λ (cl τ) x := fun τ => by simp [A]
  have h0 : (0:ℝ) ∈ A := (mA 0).2 ⟨by simp, fun x hx => by
    rw [cl_eq (by simp)]; exact Mf_zero_nonneg hn Λ0.le hΛ2 hx⟩
  obtain ⟨τ, hτA, gr⟩ := cA.exists_isGreatest ⟨0, h0⟩
  obtain ⟨hτ, hM⟩ := (mA τ).1 hτA
  rw [cl_eq hτ] at hM
  have hτ1 : τ < 1 := lt_of_le_of_ne hτ.2 fun e => by
    obtain ⟨x, hx, h⟩ := exists_Mf_one_neg hn hΛ
    rw [e] at hM; exact absurd (hM x hx) (not_le.2 h)
  obtain ⟨x₁, hx, hW1⟩ := exists_W_neg hn Λ0 hτ hM
  have hW : ∀ x, x₁ ≤ x → x < 1 → W n Λ τ x < 0 := fun x h1 h2 =>
    (W_anti hn Λ0.le hτ hx.1.le h2 h1 fun z hz => hM z ⟨hx.1.le.trans hz.1, hz.2.trans_lt h2⟩).trans_lt hW1
  have tW := tendsto_mul_W hn Λ0.le hτ hτ1 hM hx hW
  have anti : ∀ x y, x₁ ≤ x → x ≤ y → y < 1 → Mf n Λ τ y ≤ Mf n Λ τ x := fun x y h1 h2 h3 =>
    Mf_anti hn Λ0.le hτ (hx.1.trans_le h1) h3 h2 (fun z hz => hM z ⟨hx.1.le.trans (h1.trans hz.1), hz.2.trans_lt h3⟩)
      fun z hz => (hW z (h1.trans hz.1) (hz.2.trans_lt h3)).le
  refine ⟨τ, hτ.1, hτ1, ⟨x₁, hx, hW1⟩, ?_, tW⟩
  have small : ∀ ε > 0, ∃ x, x₁ ≤ x ∧ x < 1 ∧ Mf n Λ τ x < ε := by
    by_contra! hc
    obtain ⟨ε, hε, low⟩ := hc
    set d := (1 - τ) / 2 with hd
    have d0 : 0 < d := by rw [hd]; linarith
    set K := Mf n Λ τ x₁ + 1 with hK
    have t1 : Tendsto (fun x => 2 * Λ * (n - 1) * ((1 - x) * W n Λ τ x)
        - ((n - 2) + 2 * Λ * (n - 1) / d) * K * (1 - x)) (𝓝[<] 1) (𝓝 0) := by
      have t2 : Tendsto (fun x : ℝ => ((n - 2) + 2 * Λ * (n - 1) / d) * K * (1 - x)) (𝓝[<] 1) (𝓝 0) := by
        have : Continuous fun x : ℝ => ((n - 2 : ℝ) + 2 * Λ * (n - 1) / d) * K * (1 - x) := by fun_prop
        have := (this.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio 1))
        simpa using this
      simpa using (tW.const_mul (2 * Λ * (n - 1))).sub t2
    obtain ⟨x₂, hx2, hx3⟩ := ((t1.eventually (lt_mem_nhds (neg_lt_zero.2 hε))).and
      (Ico_mem_nhdsLT (max_lt hx.2 (by norm_num : (1 / 2 : ℝ) < 1)))).exists
    have h12 : x₁ ≤ x₂ := (le_max_left _ _).trans hx3.1
    have hh2 : 1 / 2 ≤ x₂ := (le_max_right _ _).trans hx3.1
    have h2I : x₂ ∈ Ico (0:ℝ) 1 := ⟨by linarith, hx3.2⟩
    obtain ⟨cW, cMf⟩ := continuousAt_W_Mf hn Λ0.le τ (abs_lt_one h2I)
    have sl : Tendsto (fun σ : ℝ => (σ, x₂)) (𝓝 τ) (𝓝 (τ, x₂)) :=
      (by fun_prop : Continuous fun σ : ℝ => (σ, x₂)).tendsto τ
    have cW' := cW.tendsto.comp sl
    have cM' := cMf.tendsto.comp sl
    simp only [cl_eq hτ, Function.comp_def] at cW' cM'
    have ea : ∀ᶠ σ in 𝓝 τ, 0 < Mf n Λ (cl σ) x₂ + 2 * Λ * (n - 1) * ((1 - x₂) * W n Λ (cl σ) x₂)
        - ((n - 2) + 2 * Λ * (n - 1) / d) * K * (1 - x₂) := by
      have t := (cM'.add ((cW'.const_mul (1 - x₂)).const_mul (2 * Λ * (n - 1)))).sub
        (tendsto_const_nhds (x := ((n - 2) + 2 * Λ * (n - 1) / d) * K * (1 - x₂)))
      refine t.eventually (lt_mem_nhds ?_)
      have := low x₂ h12 hx3.2
      linarith
    have eb : ∀ᶠ σ in 𝓝 τ, Mf n Λ (cl σ) x₂ < K :=
      cM'.eventually (gt_mem_nhds (by have := anti x₁ x₂ le_rfl h12 hx3.2; linarith))
    have ec : ∀ᶠ σ in 𝓝 τ, W n Λ (cl σ) x₂ < 0 := cW'.eventually (gt_mem_nhds (hW x₂ h12 hx3.2))
    have ed : ∀ᶠ σ in 𝓝 τ, ∀ x ∈ Icc 0 x₂, 0 < Mf n Λ (cl σ) x := by
      refine isCompact_Icc.eventually_forall_of_forall_eventually fun x hx' => ?_
      have hx' : x ∈ Ico (0:ℝ) 1 := ⟨hx'.1, hx'.2.trans_lt hx3.2⟩
      refine (continuousAt_W_Mf hn Λ0.le τ (abs_lt_one hx')).2.eventually (lt_mem_nhds ?_)
      simp only [cl_eq hτ]
      exact Mf_pos_of_lower hn Λ0 hτ hM hx hε low hx'
    have ee : ∀ᶠ σ in 𝓝 τ, σ < 1 - d := gt_mem_nhds (by linarith)
    obtain ⟨σ, ⟨⟨⟨⟨ha, hb⟩, hc⟩, hd'⟩, he⟩, hσ⟩ := (((((ea.and eb).and ec).and ed).and ee).filter_mono
      nhdsWithin_le_nhds |>.and (self_mem_nhdsWithin : Ioi τ ∈ 𝓝[>] τ)).exists
    have hσ : τ < σ := hσ
    have σI : σ ∈ Icc (0:ℝ) 1 := ⟨hτ.1.trans hσ.le, by linarith⟩
    refine absurd (gr ((mA σ).2 ⟨σI, fun x hx' => ?_⟩)) (not_le.2 hσ)
    rcases le_or_gt x x₂ with h | h
    · exact (hd' x ⟨hx'.1, h⟩).le
    · refine trap hn Λ0 (cl_mem σ) d0 ?_ hh2 hx3.2 hb.le hc (hd' x₂ ⟨h2I.1, le_rfl⟩) ha h.le hx'.2
      rw [cl_eq σI]; linarith
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨x₀, h1, h2, h3⟩ := small ε hε
  filter_upwards [Ico_mem_nhdsLT h2] with x h
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hM x ⟨hx.1.le.trans (h1.trans h.1), h.2⟩)]
  exact (anti x₀ x h1 h.1 h.2).trans_lt h3

end LpChristoffel
