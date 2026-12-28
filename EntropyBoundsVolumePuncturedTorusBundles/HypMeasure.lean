/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EntropyBoundsVolumePuncturedTorusBundles.Defs
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Isometries of hyperbolic 3-space preserve the volume

The similarities `(w, s) ↦ (t w + z, t s)` act transitively on the upper half-space and preserve
the measure `hypVol`, so the volume of a hyperbolic ball depends only on its radius. Two locally
finite measures that give every ball of radius `r` the same positive finite volume `h r` are equal.
Applied to `hypVol` and its image under an isometry, this shows that every isometry preserves
`hypVol`.
-/

@[expose] public section

noncomputable section

namespace StableKnotVolume

open MeasureTheory Filter Topology Set
open scoped ENNReal

/-! ## The hyperbolic distance and the topology -/

/-- The number `cosh d(p, q) - 1`, where `d` is the hyperbolic distance. -/
def hypKernel (p q : H3) : ℝ :=
  (‖p.1.1 - q.1.1‖ ^ 2 + (p.1.2 - q.1.2) ^ 2) / (2 * p.1.2 * q.1.2)

private lemma hypKernel_nonneg (p q : H3) : 0 ≤ hypKernel p q := by
  have := p.2
  have := q.2
  unfold hypKernel
  positivity

private lemma hypKernel_symm (p q : H3) : hypKernel p q = hypKernel q p := by
  unfold hypKernel
  rw [norm_sub_rev, ← neg_sub q.1.2 p.1.2, neg_sq]
  congr 1
  ring

private lemma hypKernel_self (p : H3) : hypKernel p p = 0 := by simp [hypKernel]

private lemma continuous_hypKernel : Continuous fun x : H3 × H3 => hypKernel x.1 x.2 := by
  unfold hypKernel
  refine Continuous.div (by fun_prop) (by fun_prop) fun x => ?_
  have := x.1.2
  have := x.2.2
  positivity

private lemma hypKernel_eq {g : Equiv.Perm H3} (hg : IsHypIsometry g) (p q : H3) :
    hypKernel (g p) (g q) = hypKernel p q := by
  have h1 : (1 : ℝ) ≤ 1 + hypKernel (g p) (g q) := le_add_of_nonneg_right (hypKernel_nonneg _ _)
  have h2 : (1 : ℝ) ≤ 1 + hypKernel p q := le_add_of_nonneg_right (hypKernel_nonneg _ _)
  exact add_left_cancel (Real.arcosh_injOn h1 h2 (hg p q))

/-- The hyperbolic balls around a point form a basis of neighbourhoods of it. -/
private lemma exists_ball_subset (x : H3) {U : Set H3} (hU : U ∈ 𝓝 x) :
    ∃ r : ℝ, 0 < r ∧ ∀ y, hypKernel x y < r → y ∈ U := by
  obtain ⟨ε, hε, h⟩ := Metric.mem_nhds_iff.mp hU
  have ht := x.2
  refine ⟨ε ^ 2 / (2 * x.1.2 * (x.1.2 + ε)), by positivity, fun y hy => h ?_⟩
  rw [Metric.mem_ball, Subtype.dist_eq, Prod.dist_eq, max_lt_iff, dist_comm, dist_eq_norm,
    dist_comm, Real.dist_eq]
  have hs := y.2
  rw [hypKernel, div_lt_div_iff₀ (by positivity) (by positivity)] at hy
  set a := ‖x.1.1 - y.1.1‖
  set b := |x.1.2 - y.1.2| with hb
  have ha0 : 0 ≤ a := norm_nonneg _
  have hb0 : 0 ≤ b := abs_nonneg _
  have hsq : (x.1.2 - y.1.2) ^ 2 = b ^ 2 := (sq_abs _).symm
  have hyb : y.1.2 ≤ x.1.2 + b := by have := neg_abs_le (x.1.2 - y.1.2); linarith
  rw [hsq] at hy
  have h1 : (a ^ 2 + b ^ 2) * (x.1.2 + ε) < ε ^ 2 * y.1.2 := by
    have : (2 * x.1.2) * ((a ^ 2 + b ^ 2) * (x.1.2 + ε)) < (2 * x.1.2) * (ε ^ 2 * y.1.2) := by
      linarith
    exact lt_of_mul_lt_mul_left this (by positivity)
  have hbε : b < ε := by
    by_contra! hc
    have h2 : ε ^ 2 * y.1.2 ≤ ε ^ 2 * (x.1.2 + b) := by gcongr
    have h3 : ε ^ 2 * x.1.2 ≤ b ^ 2 * x.1.2 := by gcongr
    have h4 : ε * b * ε ≤ ε * b * b := by gcongr
    have h5 : 0 ≤ a ^ 2 * (x.1.2 + ε) := by positivity
    linarith
  have h2 : (a ^ 2 + b ^ 2) * (x.1.2 + ε) < ε ^ 2 * (x.1.2 + ε) :=
    h1.trans_le (by gcongr; linarith)
  have h3 : a ^ 2 + b ^ 2 < ε ^ 2 := lt_of_mul_lt_mul_right h2 (by positivity)
  exact ⟨lt_of_pow_lt_pow_left₀ 2 hε.le (by linarith [sq_nonneg b]), hbε⟩

private lemma isOpen_ball (x : H3) (r : ℝ) : IsOpen {y | hypKernel x y < r} :=
  isOpen_lt (continuous_hypKernel.comp (Continuous.prodMk_right x)) continuous_const

/-- An isometry of hyperbolic 3-space is continuous. -/
theorem IsHypIsometry.continuous {g : Equiv.Perm H3} (hg : IsHypIsometry g) : Continuous g := by
  rw [continuous_iff_continuousAt]
  intro x V hV
  obtain ⟨r, hr, h⟩ := exists_ball_subset (g x) hV
  have hx : x ∈ {y | hypKernel x y < r} := by
    show hypKernel x x < r
    rwa [hypKernel_self]
  refine Filter.mem_map.mpr (mem_of_superset ((isOpen_ball x r).mem_nhds hx) fun y hy =>
    h _ (by rw [hypKernel_eq hg]; exact hy))

private lemma perm_apply_inv (g : Equiv.Perm H3) (p : H3) : g (g⁻¹ p) = p := g.apply_symm_apply p

/-- The inverse of an isometry of hyperbolic 3-space is an isometry. -/
theorem IsHypIsometry.inv {g : Equiv.Perm H3} (hg : IsHypIsometry g) : IsHypIsometry g⁻¹ :=
  fun p q => by
    have := hg (g⁻¹ p) (g⁻¹ q)
    rwa [perm_apply_inv, perm_apply_inv, eq_comm] at this

/-- An isometry of hyperbolic 3-space is a homeomorphism. -/
def IsHypIsometry.toHomeomorph {g : Equiv.Perm H3} (hg : IsHypIsometry g) : H3 ≃ₜ H3 where
  toEquiv := g
  continuous_toFun := hg.continuous
  continuous_invFun := hg.inv.continuous

/-! ## The volume of hyperbolic balls -/

private lemma isOpen_upper : IsOpen {p : ℂ × ℝ | 0 < p.2} :=
  isOpen_lt continuous_const continuous_snd

private lemma measurableEmbedding_val : MeasurableEmbedding (Subtype.val : H3 → ℂ × ℝ) :=
  MeasurableEmbedding.subtype_coe isOpen_upper.measurableSet

instance instLocallyCompactSpaceH3 : LocallyCompactSpace H3 := isOpen_upper.locallyCompactSpace

private lemma isFiniteMeasureOnCompacts_comap :
    IsFiniteMeasureOnCompacts ((volume : Measure (ℂ × ℝ)).comap (Subtype.val : H3 → _)) :=
  .comap' _ continuous_subtype_val measurableEmbedding_val

instance instIsLocallyFiniteMeasureHypVol : IsLocallyFiniteMeasure hypVol := by
  have := isFiniteMeasureOnCompacts_comap
  exact .withDensity_ofReal (Continuous.div (by fun_prop) (by fun_prop)
    fun p => (pow_pos p.2 3).ne')

/-- The volume of a set as an integral with respect to Lebesgue measure. -/
theorem hypVol_eq_lintegral (S : Set H3) :
    hypVol S = ∫⁻ p in Subtype.val '' S, ENNReal.ofReal (1 / p.2 ^ 3) := by
  have := isFiniteMeasureOnCompacts_comap
  have h : MeasurePreserving (Subtype.val : H3 → ℂ × ℝ)
      ((volume : Measure (ℂ × ℝ)).comap Subtype.val) (volume.restrict (range Subtype.val)) :=
    ⟨measurable_subtype_coe, by rw [measurableEmbedding_val.map_comap]⟩
  rw [hypVol, withDensity_apply', ← inter_eq_self_of_subset_left (image_subset_range _ S),
    ← Measure.restrict_restrict', ← h.setLIntegral_comp_emb measurableEmbedding_val]
  exact measurableEmbedding_val.measurableSet_range

/-- A nonempty open set of hyperbolic 3-space has positive volume. -/
theorem hypVol_ne_zero_of_isOpen {U : Set H3} (hU : IsOpen U) (hne : U.Nonempty) :
    hypVol U ≠ 0 := by
  intro h
  have ho : IsOpen (Subtype.val '' U : Set (ℂ × ℝ)) := isOpen_upper.isOpenMap_subtype_val U hU
  rw [hypVol_eq_lintegral, lintegral_eq_zero_iff (by fun_prop),
    Filter.EventuallyEq, ae_restrict_iff' ho.measurableSet] at h
  refine (ho.measure_pos volume (hne.image _)).ne' (measure_mono_null ?_ (ae_iff.mp h))
  rintro _ ⟨p, hp, rfl⟩
  have := p.2
  simp only [mem_ofPred_eq, not_forall]
  refine ⟨⟨p, hp, rfl⟩, ?_⟩
  rw [Pi.zero_apply, ENNReal.ofReal_eq_zero, not_le]
  positivity

/-- The similarity `(w, s) ↦ (t w + z, t s)`, which maps `(0, 1)` to `x = (z, t)`. -/
private def sim (x p : H3) : H3 := ⟨(x.1.2 * p.1.1 + x.1.1, x.1.2 * p.1.2), mul_pos x.2 p.2⟩

/-- The point `(0, 1)`. -/
private def base : H3 := ⟨(0, 1), one_pos⟩

private lemma sim_injective (x : H3) : Function.Injective (sim x) := by
  intro p q h
  have hx : x.1.2 ≠ 0 := x.2.ne'
  have h1 := congrArg (fun a : H3 => a.1.1) h
  have h2 := congrArg (fun a : H3 => a.1.2) h
  simp only [sim, add_left_inj, mul_eq_mul_left_iff, hx, or_false, Complex.ofReal_eq_zero] at h1 h2
  exact Subtype.ext (Prod.ext h1 h2)

private lemma sim_surjective (x : H3) : Function.Surjective (sim x) := by
  intro q
  have hx := x.2
  have hx' : (x.1.2 : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  refine ⟨⟨((q.1.1 - x.1.1) / x.1.2, q.1.2 / x.1.2), div_pos q.2 hx⟩, Subtype.ext (Prod.ext ?_ ?_)⟩
  · simp only [sim]; field_simp; ring
  · simp only [sim]; field_simp

private lemma hypKernel_sim (x p q : H3) : hypKernel (sim x p) (sim x q) = hypKernel p q := by
  have hx := x.2
  have hp := p.2
  have hq := q.2
  have h1 : (x.1.2 : ℂ) * p.1.1 + x.1.1 - (x.1.2 * q.1.1 + x.1.1) = x.1.2 * (p.1.1 - q.1.1) := by
    ring
  simp only [hypKernel, sim, h1, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx]
  field_simp

private lemma sim_base (x : H3) : sim x base = x :=
  Subtype.ext (Prod.ext (by simp [sim, base]) (by simp [sim, base]))

private lemma image_ball (x : H3) (r : ℝ) :
    sim x '' {y | hypKernel base y < r} = {y | hypKernel x y < r} := by
  ext y
  constructor
  · rintro ⟨p, hp, rfl⟩
    show hypKernel x _ < r
    rw [← sim_base x, sim_base x]
    have := hypKernel_sim x base p
    rw [sim_base] at this
    rw [this]; exact hp
  · intro hy
    obtain ⟨p, rfl⟩ := sim_surjective x y
    refine ⟨p, ?_, rfl⟩
    have := hypKernel_sim x base p
    rw [sim_base] at this
    show hypKernel base p < r
    rw [← this]; exact hy

private lemma hypVol_image_sim (x : H3) {S : Set H3} (hS : MeasurableSet S) :
    hypVol (sim x '' S) = hypVol S := by
  have hx := x.2
  let A : ℂ × ℝ → ℂ × ℝ := fun p => x.1.2 • p + (x.1.1, 0)
  have himg : (Subtype.val '' (sim x '' S) : Set (ℂ × ℝ)) = A '' (Subtype.val '' S) := by
    rw [image_image, image_image]
    refine image_congr fun p _ => ?_
    simp [sim, A, Prod.ext_iff]
  have hinj : InjOn A (Subtype.val '' S) := by
    intro p _ q _ h
    simpa [A, hx.ne'] using h
  have hderiv : ∀ p ∈ (Subtype.val '' S : Set (ℂ × ℝ)), HasFDerivWithinAt A
      (x.1.2 • ContinuousLinearMap.id ℝ (ℂ × ℝ)) (Subtype.val '' S) p := fun p _ =>
    (((hasFDerivAt_id p).const_smul x.1.2).add_const _).hasFDerivWithinAt
  have hm := measurableEmbedding_val.measurableSet_image.mpr hS
  have hH : (volume : Measure (ℂ × ℝ)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure ℂ) (volume : Measure ℝ)
  rw [hypVol_eq_lintegral, hypVol_eq_lintegral, himg,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hm hderiv hinj]
  refine setLIntegral_congr_fun hm ?_
  rintro _ ⟨p, -, rfl⟩
  have hp := p.2
  have hdet : (x.1.2 • ContinuousLinearMap.id ℝ (ℂ × ℝ)).det = x.1.2 ^ 3 := by
    rw [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul]
    simp [Complex.finrank_real_complex]
  simp only [hdet, A]
  rw [← ENNReal.ofReal_mul (abs_nonneg _), abs_of_pos (pow_pos hx 3)]
  congr 1
  simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, add_zero]
  field_simp

private lemma measurableSet_ball (x : H3) (r : ℝ) : MeasurableSet {y | hypKernel x y < r} :=
  (isOpen_ball x r).measurableSet

private lemma hypVol_ball (x : H3) (r : ℝ) :
    hypVol {y | hypKernel x y < r} = hypVol {y | hypKernel base y < r} := by
  rw [← image_ball, hypVol_image_sim x (measurableSet_ball _ _)]

private lemma hypVol_ball_ne_zero {r : ℝ} (hr : 0 < r) :
    hypVol {y | hypKernel base y < r} ≠ 0 := by
  have h : base ∈ {y | hypKernel base y < r} := by
    show hypKernel base base < r
    rwa [hypKernel_self]
  exact hypVol_ne_zero_of_isOpen (isOpen_ball base r) ⟨_, h⟩

private lemma hypVol_ball_ne_top {r : ℝ} (hr : 0 < r) :
    hypVol {y | hypKernel base y < r} ≠ ∞ := by
  have hK : IsCompact {p : H3 | p.1 ∈ Metric.closedBall (0 : ℂ) (2 * (1 + r)) ×ˢ
      Icc (1 / (2 * (1 + r))) (2 * (1 + r))} := by
    rw [Subtype.isCompact_iff]
    convert (isCompact_closedBall (0 : ℂ) (2 * (1 + r))).prod
      (isCompact_Icc (a := 1 / (2 * (1 + r))) (b := 2 * (1 + r))) using 1
    ext p
    constructor
    · rintro ⟨p, hp, rfl⟩; exact hp
    · intro hp
      exact ⟨⟨p, lt_of_lt_of_le (by positivity) hp.2.1⟩, hp, rfl⟩
  refine ((measure_mono fun y hy => ?_).trans_lt hK.measure_lt_top).ne
  have hs := y.2
  have hy' : hypKernel base y < r := hy
  rw [hypKernel, div_lt_iff₀ (by simp [base, hs])] at hy'
  simp only [base, zero_sub, norm_neg, mul_one] at hy'
  have h1 : y.1.2 < 2 * (1 + r) := by
    have : y.1.2 * y.1.2 < 2 * (1 + r) * y.1.2 := by nlinarith [sq_nonneg ‖y.1.1‖]
    exact lt_of_mul_lt_mul_right this hs.le
  refine ⟨?_, ?_, h1.le⟩
  · rw [mem_closedBall_zero_iff]
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    nlinarith [sq_nonneg (1 - y.1.2)]
  · rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg ‖y.1.1‖, sq_nonneg y.1.2]

/-! ## Measures that agree on balls -/

/-- Let `k` be a continuous symmetric function on a second countable space for which the balls
`{y | k x y < r}` with `r > 0` form a basis of neighbourhoods of every point `x`. If two s-finite
measures `μ` and `ν` give every such ball the same value `h r`, with `0 < h r < ∞`, then
`μ U ≤ ν U` for every open set `U`. -/
private lemma measure_le_of_ball_eq {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] {μ ν : Measure X} [SFinite μ] [SFinite ν] {k : X → X → ℝ}
    (hk : Continuous fun x : X × X => k x.1 x.2) (hsymm : ∀ x y, k x y = k y x)
    (hbasis : ∀ x, ∀ U ∈ 𝓝 x, ∃ r : ℝ, 0 < r ∧ ∀ y, k x y < r → y ∈ U) {h : ℝ → ℝ≥0∞}
    (h0 : ∀ r, 0 < r → h r ≠ 0) (htop : ∀ r, 0 < r → h r ≠ ∞)
    (hμ : ∀ x r, 0 < r → μ {y | k x y < r} = h r) (hν : ∀ x r, 0 < r → ν {y | k x y < r} = h r)
    {U : Set X} (hU : IsOpen U) : μ U ≤ ν U := by
  let r : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hr : ∀ n, 0 < r n := fun n => Nat.one_div_pos_of_nat
  have hE : ∀ n, MeasurableSet {x : X × X | k x.1 x.2 < r n} := fun n =>
    (isOpen_lt hk continuous_const).measurableSet
  let φ : ℕ → X → ℝ≥0∞ := fun n x => (h (r n))⁻¹ * ν.restrict U {y | k x y < r n}
  have hφ : ∀ n, Measurable (φ n) := fun n =>
    (measurable_measure_prodMk_left (ν := ν.restrict U) (hE n)).const_mul _
  have hone : ∀ x ∈ U, 1 ≤ liminf (fun n => φ n x) atTop := by
    intro x hx
    obtain ⟨ε, hε, hb⟩ := hbasis x U (hU.mem_nhds hx)
    refine le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds hε)]
      with n hn
    have : ν.restrict U {y | k x y < r n} = h (r n) := by
      rw [Measure.restrict_apply' hU.measurableSet, inter_eq_self_of_subset_left, hν x _ (hr n)]
      exact fun y hy => hb y (lt_trans hy hn)
    simp only [φ, this]
    rw [ENNReal.inv_mul_cancel (h0 _ (hr n)) (htop _ (hr n))]
  have hint : ∀ n, ∫⁻ x in U, φ n x ∂μ ≤ ν U := by
    intro n
    have h1 : ∫⁻ x in U, ν.restrict U {y | k x y < r n} ∂μ ≤ h (r n) * ν U := by
      calc ∫⁻ x in U, ν.restrict U {y | k x y < r n} ∂μ
          = ((μ.restrict U).prod (ν.restrict U)) {x : X × X | k x.1 x.2 < r n} :=
            (Measure.prod_apply (hE n)).symm
        _ = ∫⁻ y in U, μ.restrict U {x | k x y < r n} ∂ν := Measure.prod_apply_symm (hE n)
        _ ≤ ∫⁻ _ in U, h (r n) ∂ν := by
            refine lintegral_mono fun y => (Measure.restrict_apply_le _ _).trans ?_
            simp only [hsymm _ y]
            exact (hμ y _ (hr n)).le
        _ = h (r n) * ν U := setLIntegral_const _ _
    calc ∫⁻ x in U, φ n x ∂μ = (h (r n))⁻¹ * ∫⁻ x in U, ν.restrict U {y | k x y < r n} ∂μ :=
          lintegral_const_mul _ (measurable_measure_prodMk_left (hE n))
      _ ≤ (h (r n))⁻¹ * (h (r n) * ν U) := by gcongr
      _ = ν U := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel (h0 _ (hr n)) (htop _ (hr n)), one_mul]
  calc μ U = ∫⁻ _ in U, 1 ∂μ := by rw [setLIntegral_one]
    _ ≤ ∫⁻ x in U, liminf (fun n => φ n x) atTop ∂μ :=
        setLIntegral_mono' hU.measurableSet hone
    _ ≤ liminf (fun n => ∫⁻ x in U, φ n x ∂μ) atTop := lintegral_liminf_le hφ
    _ ≤ ν U := liminf_le_of_frequently_le' (Eventually.of_forall hint).frequently

/-- Every isometry of hyperbolic 3-space preserves the hyperbolic volume. -/
theorem IsHypIsometry.measurePreserving {g : Equiv.Perm H3} (hg : IsHypIsometry g) :
    MeasurePreserving g hypVol hypVol := by
  refine ⟨hg.continuous.measurable, ?_⟩
  have hreg : (Measure.map g hypVol).OuterRegular :=
    Measure.OuterRegular.map hg.toHomeomorph hypVol
  have hν : ∀ x r, 0 < r →
      Measure.map g hypVol {y | hypKernel x y < r} = hypVol {y | hypKernel base y < r} := by
    intro x r _
    rw [Measure.map_apply hg.continuous.measurable (measurableSet_ball x r), ← hypVol_ball (g⁻¹ x)]
    congr 1
    ext y
    show hypKernel x (g y) < r ↔ hypKernel (g⁻¹ x) y < r
    rw [← hypKernel_eq hg (g⁻¹ x) y, perm_apply_inv]
  have hμ : ∀ x r, 0 < r → hypVol {y | hypKernel x y < r} = hypVol {y | hypKernel base y < r} :=
    fun x r _ => hypVol_ball x r
  refine Measure.OuterRegular.ext_isOpen fun U hU => le_antisymm ?_ ?_
  · exact measure_le_of_ball_eq continuous_hypKernel hypKernel_symm
      (fun x U hU => exists_ball_subset x hU) (fun r hr => hypVol_ball_ne_zero hr)
      (fun r hr => hypVol_ball_ne_top hr) hν hμ hU
  · exact measure_le_of_ball_eq continuous_hypKernel hypKernel_symm
      (fun x U hU => exists_ball_subset x hU) (fun r hr => hypVol_ball_ne_zero hr)
      (fun r hr => hypVol_ball_ne_top hr) hμ hν hU

end StableKnotVolume
