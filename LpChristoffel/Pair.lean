module

public import LpChristoffel.Geometry

@[expose] public section

/-!
# From a solution of the linearized equation to two solutions with the same data

Let `h = √(1 - τ + τ s)` be the profile of an ellipsoid and let `w` solve the linearized equation at `h`. Then the
profiles `h (1 + ε w)^(2/a)` and `h (1 - ε w)^(2/a)`, `a = 2 - p`, have the same data `f^(a-1) L f`, exactly and for
every small `ε`: the data is `h^(a-1)` times a polynomial in `ε` whose odd part vanishes.
-/

open Filter Topology Set
open scoped ContDiff Laplacian InnerProductSpace

namespace LpChristoffel

/-- The square of the background profile. -/
def gg (τ s : ℝ) : ℝ := 1 - τ + τ * s

/-- `h L h` for the background profile `h`. -/
noncomputable def rr (n : ℕ) (τ s : ℝ) : ℝ := 1 + (n - 3) * (1 - τ) + (1 - τ) / gg τ s

lemma gg_pos {τ s : ℝ} (h0 : 0 ≤ τ) (h1 : τ < 1) (hs : 0 ≤ s) : 0 < gg τ s := by
  unfold gg; nlinarith [mul_nonneg h0 hs]

/-- The perturbed profile. -/
noncomputable def prof (τ b : ℝ) (w : ℝ → ℝ) (ε s : ℝ) : ℝ := √(gg τ s) * (1 + ε * w s) ^ b

/-- The first derivative of the perturbed profile. -/
noncomputable def prof1 (τ b : ℝ) (w : ℝ → ℝ) (ε s : ℝ) : ℝ :=
  τ / (2 * √(gg τ s)) * (1 + ε * w s) ^ b + √(gg τ s) * (ε * deriv w s * b * (1 + ε * w s) ^ (b - 1))

/-- The second derivative of the perturbed profile. -/
noncomputable def prof2 (τ b : ℝ) (w : ℝ → ℝ) (ε s : ℝ) : ℝ :=
  -τ ^ 2 / (4 * √(gg τ s) ^ 3) * (1 + ε * w s) ^ b
    + 2 * (τ / (2 * √(gg τ s)) * (ε * deriv w s * b * (1 + ε * w s) ^ (b - 1)))
    + √(gg τ s) * (ε * deriv (deriv w) s * b * (1 + ε * w s) ^ (b - 1)
      + ε * deriv w s * b * (ε * deriv w s * (b - 1) * (1 + ε * w s) ^ (b - 1 - 1)))

lemma hasDerivAt_gg (τ s : ℝ) : HasDerivAt (gg τ) τ s := by
  exact (((hasDerivAt_id' s).const_mul τ).const_add (1 - τ)).congr_deriv (mul_one τ)

lemma hasDerivAt_prof {τ b ε s : ℝ} {w : ℝ → ℝ} (hg : 0 < gg τ s) (hw : DifferentiableAt ℝ w s)
    (hE : 0 < 1 + ε * w s) : HasDerivAt (prof τ b w ε) (prof1 τ b w ε s) s := by
  have h1 := (hasDerivAt_gg τ s).sqrt hg.ne'
  have h2 := ((hw.hasDerivAt.const_mul ε).const_add 1).rpow_const (p := b) (Or.inl hE.ne')
  exact h1.mul h2

lemma hasDerivAt_prof1 {τ b ε s : ℝ} {w : ℝ → ℝ} (hg : 0 < gg τ s) (hw : ContDiffAt ℝ ∞ w s)
    (hE : 0 < 1 + ε * w s) : HasDerivAt (prof1 τ b w ε) (prof2 τ b w ε s) s := by
  have hw1 : HasDerivAt w (deriv w s) s := (hw.differentiableAt (by simp)).hasDerivAt
  have hw2 := hasDerivAt_deriv hw
  have r0 : √(gg τ s) ≠ 0 := (Real.sqrt_pos.2 hg).ne'
  have h1 := (hasDerivAt_gg τ s).sqrt hg.ne'
  have h2 := ((hw1.const_mul ε).const_add 1).rpow_const (p := b) (Or.inl hE.ne')
  have h3 := ((hw1.const_mul ε).const_add 1).rpow_const (p := b - 1) (Or.inl hE.ne')
  have h4 := (((hasDerivAt_const s τ).div (h1.const_mul 2) (mul_ne_zero two_ne_zero r0)).mul h2).add
    (h1.mul (((hw2.const_mul ε).mul_const b).mul h3))
  refine h4.congr_deriv ?_
  have e : ((0 * (2 * √(gg τ s)) - τ * (2 * (τ / (2 * √(gg τ s))))) / (2 * √(gg τ s)) ^ 2) =
      -τ ^ 2 / (4 * √(gg τ s) ^ 3) := by
    field_simp; ring
  simp only [Pi.div_apply, Pi.mul_apply]
  rw [e]
  unfold prof2
  ring

lemma contDiffAt_prof {τ b ε s : ℝ} {w : ℝ → ℝ} (hg : 0 < gg τ s) (hw : ContDiffAt ℝ ∞ w s)
    (hE : 0 < 1 + ε * w s) : ContDiffAt ℝ ∞ (prof τ b w ε) s := by
  have h1 : ContDiffAt ℝ ∞ (gg τ) s := by unfold gg; fun_prop
  exact (h1.sqrt hg.ne').mul ((contDiffAt_const.add (contDiffAt_const.mul hw)).rpow_const_of_ne hE.ne')

lemma deriv_prof {τ b ε s : ℝ} {w : ℝ → ℝ} (hg : 0 < gg τ s) (hw : ContDiffAt ℝ ∞ w s)
    (hE : 0 < 1 + ε * w s) : deriv (prof τ b w ε) s = prof1 τ b w ε s ∧
      deriv (deriv (prof τ b w ε)) s = prof2 τ b w ε s := by
  refine ⟨(hasDerivAt_prof hg (hw.differentiableAt (by simp)) hE).deriv, ?_⟩
  have e : deriv (prof τ b w ε) =ᶠ[𝓝 s] prof1 τ b w ε := by
    have c1 : ∀ᶠ y in 𝓝 s, 0 < gg τ y := (hasDerivAt_gg τ s).continuousAt.eventually (lt_mem_nhds hg)
    have c2 : ∀ᶠ y in 𝓝 s, 0 < 1 + ε * w y :=
      (continuousAt_const.add (continuousAt_const.mul hw.continuousAt)).eventually (lt_mem_nhds hE)
    filter_upwards [c1, c2, (hw.of_le (m := 1) (by simp)).eventually (by simp)] with y h1 h2 h3
    exact (hasDerivAt_prof h1 (h3.differentiableAt (by simp)) h2).deriv
  rw [e.deriv_eq]
  exact (hasDerivAt_prof1 hg hw hE).deriv

/-- The linearized equation at the background profile. -/
def LinEq (n : ℕ) (a τ : ℝ) (w : ℝ → ℝ) (s : ℝ) : Prop :=
  4 * s * (1 - s) * deriv (deriv w) s + (4 - 2 * n * s) * deriv w s
    + 4 * s * (1 - s) * (τ / gg τ s) * deriv w s + a * (rr n τ s / gg τ s) * w s = 0

/-- The polynomial in `ε` that gives the data of the perturbed profile. -/
lemma data_formula {n : ℕ} {a τ s ε : ℝ} (ha : 0 < a) {w : ℝ → ℝ} (hg : 0 < gg τ s) (hE : 0 < 1 + ε * w s)
    (hL : LinEq n a τ w s) :
    prof τ (2 / a) w ε s ^ (a - 1) * (4 * s * (1 - s) * prof2 τ (2 / a) w ε s
      + (4 - 2 * n * s) * prof1 τ (2 / a) w ε s + (n - 1) * prof τ (2 / a) w ε s) =
    √(gg τ s) ^ (a - 1) * (rr n τ s / √(gg τ s) * (1 - (ε * w s) ^ 2)
      + 4 * s * (1 - s) * √(gg τ s) * (2 / a * (2 / a - 1)) * (ε * deriv w s) ^ 2) := by
  set h := √(gg τ s) with hh
  have h0 : 0 < h := Real.sqrt_pos.2 hg
  have hsq : h ^ 2 = gg τ s := Real.sq_sqrt hg.le
  set e := 1 + ε * w s with he
  set b := 2 / a with hb
  have hba : a * b = 2 := by rw [hb]; field_simp
  have p1 : e ^ (b - 1) = e ^ b / e := by rw [Real.rpow_sub hE, Real.rpow_one]
  have p2 : e ^ (b - 1 - 1) = e ^ b / e ^ 2 := by
    rw [Real.rpow_sub hE, Real.rpow_one, p1]; field_simp
  have p3 : prof τ b w ε s ^ (a - 1) * e ^ b = h ^ (a - 1) * e ^ 2 := by
    unfold prof
    rw [Real.mul_rpow h0.le (Real.rpow_nonneg hE.le _), ← Real.rpow_mul hE.le, mul_assoc, ← Real.rpow_add hE,
      show b * (a - 1) + b = ((2:ℕ):ℝ) by push_cast; linarith, Real.rpow_natCast]
  have hbr : 4 * s * (1 - s) * prof2 τ b w ε s + (4 - 2 * n * s) * prof1 τ b w ε s + (n - 1) * prof τ b w ε s =
      e ^ b * (4 * s * (1 - s) * (-τ ^ 2 / (4 * h ^ 3) + 2 * (τ / (2 * h) * (ε * deriv w s * b / e))
        + h * (ε * deriv (deriv w) s * b / e + ε * deriv w s * b * (ε * deriv w s * (b - 1) / e ^ 2)))
        + (4 - 2 * n * s) * (τ / (2 * h) + h * (ε * deriv w s * b / e)) + (n - 1) * h) := by
    unfold prof prof1 prof2
    rw [p1, p2]
    ring
  rw [hbr, ← mul_assoc, p3, mul_assoc]
  congr 1
  unfold LinEq at hL
  rw [← hsq] at hL
  have hr : rr n τ s = 1 + (n - 3) * (1 - τ) + (1 - τ) / h ^ 2 := by rw [hsq]; rfl
  have hτ : 1 - τ + τ * s = h ^ 2 := hsq.symm
  have hLh : 4 * s * (1 - s) * (-τ ^ 2 / (4 * h ^ 3)) + (4 - 2 * n * s) * (τ / (2 * h)) + (n - 1) * h =
      rr n τ s / h := by
    rw [hr]
    field_simp
    have h4 : h ^ 4 = (1 - τ + τ * s) ^ 2 := by rw [hτ]; ring
    simp only [h4, ← hτ]
    ring
  generalize rr n τ s = R at *
  have e0 : e ≠ 0 := hE.ne'
  have key : e ^ 2 * (4 * s * (1 - s) * (-τ ^ 2 / (4 * h ^ 3) + 2 * (τ / (2 * h) * (ε * deriv w s * b / e))
        + h * (ε * deriv (deriv w) s * b / e + ε * deriv w s * b * (ε * deriv w s * (b - 1) / e ^ 2)))
        + (4 - 2 * n * s) * (τ / (2 * h) + h * (ε * deriv w s * b / e)) + (n - 1) * h) =
      e ^ 2 * (4 * s * (1 - s) * (-τ ^ 2 / (4 * h ^ 3)) + (4 - 2 * n * s) * (τ / (2 * h)) + (n - 1) * h)
      + e * ε * b * h * (4 * s * (1 - s) * deriv (deriv w) s + (4 - 2 * n * s) * deriv w s
        + 4 * s * (1 - s) * (τ / h ^ 2) * deriv w s)
      + 4 * s * (1 - s) * h * (b * (b - 1)) * (ε * deriv w s) ^ 2 := by
    field_simp
    ring
  rw [key, hLh]
  have hL' : 4 * s * (1 - s) * deriv (deriv w) s + (4 - 2 * n * s) * deriv w s
        + 4 * s * (1 - s) * (τ / h ^ 2) * deriv w s = -(a * (R / h ^ 2) * w s) := by linarith
  rw [hL']
  have : e * ε * b * h * -(a * (R / h ^ 2) * w s) = -(2 * e * ε * w s * (R / h)) := by
    rw [← hba]; field_simp
  rw [this, he]
  ring

lemma continuousAt_deriv {f : ℝ → ℝ} {s : ℝ} (hf : ContDiffAt ℝ ∞ f s) : ContinuousAt (deriv f) s :=
  (hasDerivAt_deriv hf).continuousAt

lemma contDiffAt_deriv {f : ℝ → ℝ} {s : ℝ} (hf : ContDiffAt ℝ ∞ f s) : ContDiffAt ℝ ∞ (deriv f) s := by
  have h1 : ContDiffAt ℝ ∞ (fderiv ℝ f) s := hf.fderiv_right (by simp)
  have := h1.clm_apply (contDiffAt_const (c := (1:ℝ)))
  simpa using this

/-- For small `ε` the perturbed profile satisfies the inequalities that express convexity. -/
lemma eventually_convex {τ b : ℝ} (h0 : 0 ≤ τ) (h1 : τ < 1) {w : ℝ → ℝ}
    (hw : ∀ s ∈ Icc (0:ℝ) 1, ContDiffAt ℝ ∞ w s) :
    ∀ᶠ ε in 𝓝 (0:ℝ), ∀ s ∈ Icc (0:ℝ) 1, 0 < 1 + ε * w s ∧
      0 < prof τ b w ε s + 2 * (1 - s) * prof1 τ b w ε s ∧
      0 < prof τ b w ε s - 2 * s * prof1 τ b w ε s ∧
      0 < prof τ b w ε s + 2 * (1 - 2 * s) * prof1 τ b w ε s + 4 * s * (1 - s) * prof2 τ b w ε s := by
  refine isCompact_Icc.eventually_forall_of_forall_eventually fun s hs => ?_
  have hg := gg_pos h0 h1 hs.1
  have h := Real.sqrt_pos.2 hg
  have hsq : √(gg τ s) ^ 2 = 1 - τ + τ * s := Real.sq_sqrt hg.le
  have c1 : ContinuousAt (fun z : ℝ × ℝ => w z.2) (0, s) :=
    ContinuousAt.comp (f := Prod.snd) (x := ((0:ℝ), s)) (hw s hs).continuousAt continuousAt_snd
  have c2 : ContinuousAt (fun z : ℝ × ℝ => deriv w z.2) (0, s) :=
    ContinuousAt.comp (f := Prod.snd) (x := ((0:ℝ), s)) (continuousAt_deriv (hw s hs)) continuousAt_snd
  have c3 : ContinuousAt (fun z : ℝ × ℝ => deriv (deriv w) z.2) (0, s) :=
    ContinuousAt.comp (f := Prod.snd) (x := ((0:ℝ), s)) (continuousAt_deriv (contDiffAt_deriv (hw s hs)))
      continuousAt_snd
  have cε : ContinuousAt (fun z : ℝ × ℝ => z.1) (0, s) := continuousAt_fst
  have cs : ContinuousAt (fun z : ℝ × ℝ => z.2) (0, s) := continuousAt_snd
  have cg : ContinuousAt (fun z : ℝ × ℝ => √(gg τ z.2)) (0, s) := by
    unfold gg; fun_prop
  have cE : ContinuousAt (fun z : ℝ × ℝ => 1 + z.1 * w z.2) (0, s) := continuousAt_const.add (cε.mul c1)
  have cp : ∀ q : ℝ, ContinuousAt (fun z : ℝ × ℝ => (1 + z.1 * w z.2) ^ q) (0, s) := fun q =>
    cE.rpow_const (Or.inl (by simp))
  have c4 : ContinuousAt (fun z : ℝ × ℝ => τ / (2 * √(gg τ z.2))) (0, s) :=
    continuousAt_const.div (continuousAt_const.mul cg) (by positivity)
  have c5 : ContinuousAt (fun z : ℝ × ℝ => -τ ^ 2 / (4 * √(gg τ z.2) ^ 3)) (0, s) :=
    continuousAt_const.div (continuousAt_const.mul (cg.pow 3)) (by positivity)
  have P0 : ContinuousAt (fun z : ℝ × ℝ => prof τ b w z.1 z.2) (0, s) := cg.mul (cp b)
  have P1 : ContinuousAt (fun z : ℝ × ℝ => prof1 τ b w z.1 z.2) (0, s) :=
    (c4.mul (cp b)).add (cg.mul (((cε.mul c2).mul continuousAt_const).mul (cp (b - 1))))
  have P2 : ContinuousAt (fun z : ℝ × ℝ => prof2 τ b w z.1 z.2) (0, s) :=
    ((c5.mul (cp b)).add (continuousAt_const.mul (c4.mul (((cε.mul c2).mul continuousAt_const).mul (cp (b - 1)))))).add
      (cg.mul ((((cε.mul c3).mul continuousAt_const).mul (cp (b - 1))).add
        (((cε.mul c2).mul continuousAt_const).mul (((cε.mul c2).mul continuousAt_const).mul (cp (b - 1 - 1))))))
  have v0 : prof τ b w 0 s = √(gg τ s) := by simp [prof]
  have v1 : prof1 τ b w 0 s = τ / (2 * √(gg τ s)) := by simp [prof1]
  have v2 : prof2 τ b w 0 s = -τ ^ 2 / (4 * √(gg τ s) ^ 3) := by simp [prof2]
  have k1 : ContinuousAt (fun z : ℝ × ℝ => prof τ b w z.1 z.2 + 2 * (1 - z.2) * prof1 τ b w z.1 z.2) (0, s) := by
    fun_prop
  have k2 : ContinuousAt (fun z : ℝ × ℝ => prof τ b w z.1 z.2 - 2 * z.2 * prof1 τ b w z.1 z.2) (0, s) := by
    fun_prop
  have k3 : ContinuousAt (fun z : ℝ × ℝ => prof τ b w z.1 z.2 + 2 * (1 - 2 * z.2) * prof1 τ b w z.1 z.2
      + 4 * z.2 * (1 - z.2) * prof2 τ b w z.1 z.2) (0, s) := by
    fun_prop
  refine (cE.eventually (lt_mem_nhds (a := 0) (by simp))).and ((k1.eventually (lt_mem_nhds (a := 0) ?_)).and
    ((k2.eventually (lt_mem_nhds (a := 0) ?_)).and (k3.eventually (lt_mem_nhds (a := 0) ?_))))
  · simp only [v0, v1]
    have : 0 ≤ 2 * (1 - s) * (τ / (2 * √(gg τ s))) :=
      mul_nonneg (by linarith [hs.2]) (by positivity)
    linarith
  · simp only [v0, v1]
    have : √(gg τ s) - 2 * s * (τ / (2 * √(gg τ s))) = (1 - τ) / √(gg τ s) := by
      field_simp; linarith
    rw [this]; exact div_pos (by linarith) h
  · simp only [v0, v1, v2]
    have : √(gg τ s) + 2 * (1 - 2 * s) * (τ / (2 * √(gg τ s))) + 4 * s * (1 - s) * (-τ ^ 2 / (4 * √(gg τ s) ^ 3)) =
        (1 - τ) / √(gg τ s) ^ 3 := by
      field_simp
      simp only [hsq]
      ring
    rw [this]; exact div_pos (by linarith) (by positivity)

/-- Unit vectors realize every value of `qf`. -/
lemma exists_unit {n : ℕ} {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    ∃ u : EuclideanSpace ℝ (Fin n), ‖u‖ = 1 ∧ qf i j u = s := by
  let u : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i (√s) + EuclideanSpace.single k (√(1 - s))
  have a1 : √s ^ 2 = s := Real.sq_sqrt hs.1
  have a2 : √(1 - s) ^ 2 = 1 - s := Real.sq_sqrt (by linarith [hs.2])
  refine ⟨u, ?_, ?_⟩
  · have : ‖u‖ ^ 2 = 1 := by
      rw [norm_add_sq_real]
      simp [EuclideanSpace.inner_single_left, hik, a1, a2]
    nlinarith [norm_nonneg u]
  · simp [u, qf, hik, hjk, hij.symm, a1]

/-- **The construction.** A nonconstant smooth solution of the linearized equation gives two solutions that are not
multiples of each other. -/
theorem exists_pair_of_kernel {n : ℕ} (hn : 3 ≤ n) {a τ : ℝ} (ha : 0 < a) (h0 : 0 ≤ τ) (h1 : τ < 1) {w : ℝ → ℝ}
    (hw : ∀ s ∈ Icc (0:ℝ) 1, ContDiffAt ℝ ∞ w s) (hL : ∀ s ∈ Icc (0:ℝ) 1, LinEq n a τ w s)
    (hne : ∃ s ∈ Icc (0:ℝ) 1, ∃ t ∈ Icc (0:ℝ) 1, w s ≠ w t) :
    ∃ H₁ H₂ : EuclideanSpace ℝ (Fin n) → ℝ,
      (∀ H ∈ ({H₁, H₂} : Set (EuclideanSpace ℝ (Fin n) → ℝ)),
        (∀ (r : ℝ) (x : EuclideanSpace ℝ (Fin n)), H (r • x) = |r| * H x) ∧ (∀ x, x ≠ 0 → 0 < H x) ∧
        ContDiffOn ℝ ∞ H {0}ᶜ ∧
        ∀ u v : EuclideanSpace ℝ (Fin n), ‖u‖ = 1 → ⟪u, v⟫_ℝ = 0 → v ≠ 0 → 0 < iteratedFDeriv ℝ 2 H u ![v, v]) ∧
      (∀ u, ‖u‖ = 1 → H₁ u ^ (a - 1) * Δ H₁ u = H₂ u ^ (a - 1) * Δ H₂ u) ∧
      ∀ c : ℝ, H₂ ≠ c • H₁ := by
  have ev := eventually_convex (b := 2 / a) h0 h1 hw
  have ev' : ∀ᶠ ε in 𝓝 (0:ℝ), _ := (continuous_neg.tendsto' (0:ℝ) 0 neg_zero).eventually ev
  obtain ⟨ε, ⟨hp, hm⟩, hε⟩ := ((ev.and ev').filter_mono nhdsWithin_le_nhds |>.and
    (self_mem_nhdsWithin : Ioi (0:ℝ) ∈ 𝓝[>] 0)).exists
  have hε : 0 < ε := hε
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  let k : Fin n := ⟨2, by omega⟩
  have hij : i ≠ j := by simp [i, j]
  have hik : i ≠ k := by simp [i, k]
  have hjk : j ≠ k := by simp [j, k]
  have hb : 0 < 2 / a := by positivity
  have good : ∀ δ : ℝ, (∀ s ∈ Icc (0:ℝ) 1, 0 < 1 + δ * w s ∧
      0 < prof τ (2 / a) w δ s + 2 * (1 - s) * prof1 τ (2 / a) w δ s ∧
      0 < prof τ (2 / a) w δ s - 2 * s * prof1 τ (2 / a) w δ s ∧
      0 < prof τ (2 / a) w δ s + 2 * (1 - 2 * s) * prof1 τ (2 / a) w δ s + 4 * s * (1 - s) * prof2 τ (2 / a) w δ s) →
      (∀ s ∈ Icc (0:ℝ) 1, ContDiffAt ℝ ∞ (prof τ (2 / a) w δ) s) ∧
      ((∀ (r : ℝ) (x : EuclideanSpace ℝ (Fin n)), hom i j (prof τ (2 / a) w δ) (r • x) =
        |r| * hom i j (prof τ (2 / a) w δ) x) ∧ (∀ x, x ≠ 0 → 0 < hom i j (prof τ (2 / a) w δ) x) ∧
        ContDiffOn ℝ ∞ (hom i j (prof τ (2 / a) w δ)) {0}ᶜ ∧
        ∀ u v : EuclideanSpace ℝ (Fin n), ‖u‖ = 1 → ⟪u, v⟫_ℝ = 0 → v ≠ 0 →
          0 < iteratedFDeriv ℝ 2 (hom i j (prof τ (2 / a) w δ)) u ![v, v]) ∧
      ∀ u : EuclideanSpace ℝ (Fin n), ‖u‖ = 1 →
        hom i j (prof τ (2 / a) w δ) u ^ (a - 1) * Δ (hom i j (prof τ (2 / a) w δ)) u =
        √(gg τ (qf i j u)) ^ (a - 1) * (rr n τ (qf i j u) / √(gg τ (qf i j u)) * (1 - (δ * w (qf i j u)) ^ 2)
          + 4 * qf i j u * (1 - qf i j u) * √(gg τ (qf i j u)) * (2 / a * (2 / a - 1))
            * (δ * deriv w (qf i j u)) ^ 2) := by
    intro δ hδ
    have cd : ∀ s ∈ Icc (0:ℝ) 1, ContDiffAt ℝ ∞ (prof τ (2 / a) w δ) s := fun s hs =>
      contDiffAt_prof (gg_pos h0 h1 hs.1) (hw s hs) (hδ s hs).1
    have dd := fun s (hs : s ∈ Icc (0:ℝ) 1) =>
      deriv_prof (b := 2 / a) (gg_pos h0 h1 hs.1) (hw s hs) (hδ s hs).1
    refine ⟨cd, ⟨hom_smul i j _, fun x hx => hom_pos hij (fun s hs => ?_) hx, fun x hx =>
      (contDiffAt_hom hij cd hx).contDiffWithinAt, fun u v hu huv hv => ?_⟩, fun u hu => ?_⟩
    · exact mul_pos (Real.sqrt_pos.2 (gg_pos h0 h1 hs.1)) (Real.rpow_pos_of_pos (hδ s hs).1 _)
    · refine hom_convex hij cd (fun s hs => ?_) (fun s hs => ?_) (fun s hs => ?_) hu huv hv
      · rw [(dd s hs).1]; exact (hδ s hs).2.1
      · rw [(dd s hs).1]; exact (hδ s hs).2.2.1
      · rw [(dd s hs).1, (dd s hs).2]; exact (hδ s hs).2.2.2
    · have u0 : u ≠ 0 := by rintro rfl; simp at hu
      have hs : qf i j u ∈ Icc (0:ℝ) 1 := by simpa [hu] using quot_mem hij u0
      rw [hom_laplacian hij cd hu, (dd _ hs).1, (dd _ hs).2,
        ← data_formula ha (gg_pos h0 h1 hs.1) (hδ _ hs).1 (hL _ hs)]
      simp [hom, hu]
  obtain ⟨-, gp, dp⟩ := good ε hp
  obtain ⟨-, gm, dm⟩ := good (-ε) hm
  refine ⟨hom i j (prof τ (2 / a) w ε), hom i j (prof τ (2 / a) w (-ε)), ?_, fun u hu => ?_, fun c hc => ?_⟩
  · rintro H (rfl | rfl)
    exacts [gp, gm]
  · rw [dp u hu, dm u hu]
    simp only [neg_mul, neg_sq]
  · have h2 : ∀ s ∈ Icc (0:ℝ) 1, (1 - ε * w s) ^ (2 / a) = c * (1 + ε * w s) ^ (2 / a) := fun s hs => by
      obtain ⟨u, hu, hq⟩ := exists_unit hij hik hjk hs
      have := congrFun hc u
      simp only [Pi.smul_apply, smul_eq_mul, hom, hu, hq, one_mul, one_pow, div_one, prof] at this
      have r0 := (Real.sqrt_pos.2 (gg_pos h0 h1 hs.1)).ne'
      rw [sub_eq_add_neg, ← neg_mul]
      exact mul_left_cancel₀ r0 (by rw [this]; ring)
    have c0 : 0 ≤ c := by
      have hs : (0:ℝ) ∈ Icc (0:ℝ) 1 := by simp
      have := h2 0 hs
      have m1 := (hm 0 hs).1
      rw [neg_mul, ← sub_eq_add_neg] at m1
      by_contra hc
      have x1 := Real.rpow_pos_of_pos m1 (2 / a)
      have x2 := Real.rpow_pos_of_pos (hp 0 hs).1 (2 / a)
      nlinarith
    set d := c ^ (a / 2) with hd
    have d0 : 0 ≤ d := Real.rpow_nonneg c0 _
    have hab : 2 / a * (a / 2) = 1 := by field_simp
    have h3 : ∀ s ∈ Icc (0:ℝ) 1, 1 - ε * w s = d * (1 + ε * w s) := fun s hs => by
      have m1 := (hm s hs).1
      rw [neg_mul, ← sub_eq_add_neg] at m1
      have p1 := (hp s hs).1
      have := congrArg (fun x : ℝ => x ^ (a / 2)) (h2 s hs)
      rwa [Real.mul_rpow c0 (Real.rpow_nonneg p1.le _), ← Real.rpow_mul m1.le, ← Real.rpow_mul p1.le, hab,
        Real.rpow_one, Real.rpow_one] at this
    obtain ⟨s, hs, t, ht, hst⟩ := hne
    have e1 := h3 s hs
    have e2 := h3 t ht
    have : ε * (1 + d) * (w s - w t) = 0 := by linear_combination e2 - e1
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h (by positivity)
    · exact hst (sub_eq_zero.1 h)

end LpChristoffel
