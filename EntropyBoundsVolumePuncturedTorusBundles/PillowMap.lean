/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EntropyBoundsVolumePuncturedTorusBundles.Common
public import EntropyBoundsVolumePuncturedTorusBundles.SlitMap
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# The pillow map

An explicit continuous map `pillowMap` of the plane onto the sphere `ℂ ∪ {∞}` that identifies two
points `p` and `p'` if and only if `p' = ± p + 2 n` for some `n ∈ ℤ²`. It sends the points
`(0, 1)`, `(1, 1)`, `(1, 0)` and `(0, 0)` to `-1`, `1`, `3` and `∞`. So the plane without the
integer points is mapped onto `ℂ` without `-1`, `1`, `3`, by an open map.
-/

@[expose] public section

noncomputable section

namespace StableKnotVolume

open Real Topology
open scoped OnePoint

/-! ## The equivalence relation -/

/-- The points `p` and `p'` of the plane satisfy `p' = ± p + 2 n` for some `n ∈ ℤ²`. -/
def PillowEq (p p' : Fin 2 → ℝ) : Prop :=
  ∃ (n : Fin 2 → ℤ) (ε : ℤ), (ε = 1 ∨ ε = -1) ∧ ∀ i, p' i = ε * p i + 2 * n i

/-- `cos (π (x + 2 n)) = cos (π x)` for every integer `n`. -/
theorem cos_pi_shift (x : ℝ) (n : ℤ) : cos (π * (x + 2 * n)) = cos (π * x) := by
  rw [show π * (x + 2 * n) = π * x + n * (2 * π) by ring, cos_add_int_mul_two_pi]

/-- `sin (π (x + 2 n)) = sin (π x)` for every integer `n`. -/
theorem sin_pi_shift (x : ℝ) (n : ℤ) : sin (π * (x + 2 * n)) = sin (π * x) := by
  rw [show π * (x + 2 * n) = π * x + n * (2 * π) by ring, sin_add_int_mul_two_pi]

/-- If `cos (π x) = cos (π y)`, then `y = ± x + 2 n` for some integer `n`. -/
theorem exists_int_of_cos_pi_eq {x y : ℝ} (h : cos (π * x) = cos (π * y)) :
    ∃ n : ℤ, y = x + 2 * n ∨ y = -x + 2 * n := by
  obtain ⟨k, hk | hk⟩ := Real.cos_eq_cos_iff.1 h
  · exact ⟨k, Or.inl (mul_left_cancel₀ pi_ne_zero (by rw [hk]; ring))⟩
  · exact ⟨k, Or.inr (mul_left_cancel₀ pi_ne_zero (by rw [hk]; ring))⟩

/-- If `sin (π x) = 0`, then `x` is an integer. -/
theorem exists_int_of_sin_pi_eq_zero {x : ℝ} (h : sin (π * x) = 0) : ∃ n : ℤ, x = n := by
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 h
  exact ⟨n, mul_left_cancel₀ pi_ne_zero (by rw [← hn]; ring)⟩

/-- `p' = ± p + 2 n` for some `n ∈ ℤ²` if and only if the numbers `cos (π p₀)`, `cos (π p₁)` and
`sin (π p₀) sin (π p₁)` are the same for `p` and `p'`. -/
theorem pillowEq_iff (p p' : Fin 2 → ℝ) : PillowEq p p' ↔
    cos (π * p 0) = cos (π * p' 0) ∧ cos (π * p 1) = cos (π * p' 1) ∧
      sin (π * p 0) * sin (π * p 1) = sin (π * p' 0) * sin (π * p' 1) := by
  constructor
  · rintro ⟨n, ε, rfl | rfl, h⟩
    · simp only [Int.cast_one, one_mul] at h
      rw [h, h, cos_pi_shift, cos_pi_shift, sin_pi_shift, sin_pi_shift]
      exact ⟨rfl, rfl, rfl⟩
    · simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul] at h
      rw [h, h, cos_pi_shift, cos_pi_shift, sin_pi_shift, sin_pi_shift]
      simp
  · rintro ⟨h0, h1, h2⟩
    obtain ⟨m, hm⟩ := exists_int_of_cos_pi_eq h0
    obtain ⟨n, hn⟩ := exists_int_of_cos_pi_eq h1
    have key : ∀ {x y : ℝ}, sin (π * x) * sin (π * y) = -(sin (π * x) * sin (π * y)) →
        (∃ k : ℤ, x = k) ∨ ∃ k : ℤ, y = k := fun {x y} h => by
      have : sin (π * x) * sin (π * y) = 0 := by linarith
      exact (mul_eq_zero.1 this).imp exists_int_of_sin_pi_eq_zero exists_int_of_sin_pi_eq_zero
    rcases hm with hm | hm <;> rcases hn with hn | hn
    · exact ⟨![m, n], 1, Or.inl rfl, fun i => by fin_cases i <;> simp [hm, hn]⟩
    · rw [hm, hn, sin_pi_shift, sin_pi_shift, mul_neg, sin_neg, mul_neg] at h2
      rcases key h2 with ⟨k, hk⟩ | ⟨k, hk⟩
      · refine ⟨![m + k, n], -1, Or.inr rfl, fun i => ?_⟩
        fin_cases i <;> simp [hm, hn, hk]
        ring
      · refine ⟨![m, n - k], 1, Or.inl rfl, fun i => ?_⟩
        fin_cases i <;> simp [hm, hn, hk]
        ring
    · rw [hm, hn, sin_pi_shift, sin_pi_shift, mul_neg, sin_neg, neg_mul] at h2
      rcases key h2 with ⟨k, hk⟩ | ⟨k, hk⟩
      · refine ⟨![m - k, n], 1, Or.inl rfl, fun i => ?_⟩
        fin_cases i <;> simp [hm, hn, hk]
        ring
      · refine ⟨![m, n + k], -1, Or.inr rfl, fun i => ?_⟩
        fin_cases i <;> simp [hm, hn, hk]
        ring
    · exact ⟨![m, n], -1, Or.inr rfl, fun i => by fin_cases i <;> simp [hm, hn]⟩

/-! ## The map -/

/-- The map `u ↦ 2 / conj u` from `ℂ` to `ℂ ∪ {∞}`, with `0 ↦ ∞`. -/
def reflectInfty (u : ℂ) : OnePoint ℂ :=
  if u = 0 then ∞ else ((2 / (starRingEnd ℂ) u : ℂ) : OnePoint ℂ)

private lemma reflectInfty_of_ne {u : ℂ} (h : u ≠ 0) :
    reflectInfty u = ((2 / (starRingEnd ℂ) u : ℂ) : OnePoint ℂ) := ite_eq_right h

private lemma continuous_reflectInfty : Continuous reflectInfty := by
  rw [continuous_iff_continuousAt]
  intro u
  by_cases h : u = 0
  · subst h
    rw [continuousAt_iff_punctured_nhds]
    have h1 : reflectInfty 0 = ∞ := ite_eq_left rfl
    rw [h1]
    have h2 : Filter.Tendsto (fun u : ℂ => 2 / (starRingEnd ℂ) u) (𝓝[≠] 0)
        (Filter.coclosedCompact ℂ) := by
      rw [Filter.coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact,
        ← tendsto_norm_atTop_iff_cobounded]
      have h3 : Filter.Tendsto (fun u : ℂ => 2 * ‖u‖⁻¹) (𝓝[≠] 0) Filter.atTop :=
        (tendsto_inv_nhdsGT_zero.comp tendsto_norm_nhdsNE_zero).const_mul_atTop two_pos
      refine h3.congr fun u => ?_
      rw [norm_div, RCLike.norm_conj, div_eq_mul_inv]
      norm_num
    refine (OnePoint.tendsto_coe_infty.comp h2).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with v hv
    exact (reflectInfty_of_ne hv).symm
  · have h1 : ContinuousAt (fun u : ℂ => ((2 / (starRingEnd ℂ) u : ℂ) : OnePoint ℂ)) u := by
      refine OnePoint.continuous_coe.continuousAt.comp ?_
      refine continuousAt_const.div Complex.continuous_conj.continuousAt ?_
      simpa using h
    refine h1.congr ?_
    filter_upwards [isOpen_ne.mem_nhds h] with v hv
    exact (reflectInfty_of_ne hv).symm

private lemma reflectInfty_injective : Function.Injective reflectInfty := by
  intro u v h
  unfold reflectInfty at h
  split_ifs at h with h1 h2 h2
  · rw [h1, h2]
  · exact (OnePoint.infty_ne_coe _ h).elim
  · exact (OnePoint.coe_ne_infty _ h).elim
  · have h3 := OnePoint.coe_injective h
    have h4 : (starRingEnd ℂ) u ≠ 0 := by simpa using h1
    have h5 : (starRingEnd ℂ) v ≠ 0 := by simpa using h2
    rw [div_eq_div_iff h4 h5] at h3
    exact (starRingEnd ℂ).injective (mul_left_cancel₀ two_ne_zero h3).symm

/-- The part of the pillow map near the points `(x, 0)`, before the inversion. -/
def outerMap (p : Fin 2 → ℝ) : ℂ := slitMap (1 / 3) (1 / 3) (p 0) (sin (π * p 1))

/-- The part of the pillow map near the points `(x, 1)`, before the dilation. -/
def innerMap (p : Fin 2 → ℝ) : ℂ := slitMap 0 (3 / 4) (p 0) (3 / 2 * sin (π * p 1))

/-- The pillow map from the plane onto the sphere `ℂ ∪ {∞}`. -/
def pillowMap (p : Fin 2 → ℝ) : OnePoint ℂ :=
  if 0 ≤ cos (π * p 1) then reflectInfty (outerMap p) else ((4 / 3 * innerMap p : ℂ) : OnePoint ℂ)

private lemma continuous_outerMap : Continuous outerMap := by
  have : Continuous fun p : Fin 2 → ℝ => (p 0, sin (π * p 1)) := by fun_prop
  exact (continuous_slitMap _ _).comp this

private lemma continuous_innerMap : Continuous innerMap := by
  have : Continuous fun p : Fin 2 → ℝ => (p 0, 3 / 2 * sin (π * p 1)) := by fun_prop
  exact (continuous_slitMap _ _).comp this

private lemma hca1 : |(1 / 3 : ℝ)| + 1 / 3 < 1 := by rw [abs_of_pos] <;> norm_num
private lemma hca2 : |(0 : ℝ)| + 3 / 4 < 1 := by rw [abs_zero]; norm_num

private lemma norm_outerMap_le (p : Fin 2 → ℝ) : ‖outerMap p‖ ≤ 1 :=
  norm_slitMap_le (by norm_num) hca1 _ le_rfl (abs_sin_le_one _)

private lemma norm_innerMap_lt {p : Fin 2 → ℝ} (h : cos (π * p 1) ≠ 0) :
    ‖innerMap p‖ < 3 / 2 := by
  have h1 : |sin (π * p 1)| < 1 := by
    rw [← sq_lt_one_iff_abs_lt_one]
    have := sin_sq_add_cos_sq (π * p 1)
    have : 0 < cos (π * p 1) ^ 2 := by positivity
    linarith
  have h2 : |3 / 2 * sin (π * p 1)| < 3 / 2 := by
    rw [abs_mul, abs_of_pos (by norm_num)]; linarith
  rcases lt_or_ge |3 / 2 * sin (π * p 1)| 1 with h3 | h3
  · exact (norm_slitMap_lt_one (by norm_num) hca2 _ h3).trans (by norm_num)
  · rw [innerMap, norm_slitMap_of_one_le _ _ _ h3]; exact h2

private lemma abs_sin_of_cos {a : ℝ} (h : cos a = 0) : |sin a| = 1 := by
  have := sin_sq_add_cos_sq a
  rw [h] at this
  rw [← abs_one, ← sq_eq_sq_iff_abs_eq_abs]
  linarith

private lemma outer_ne_zero_of_cos {p : Fin 2 → ℝ} (h : cos (π * p 1) = 0) : outerMap p ≠ 0 := by
  have h1 := abs_sin_of_cos h
  rw [← norm_pos_iff, outerMap, norm_slitMap_of_one_le _ _ _ h1.ge, h1]
  exact one_pos

private lemma glue {p : Fin 2 → ℝ} (h : 0 = cos (π * p 1)) :
    reflectInfty (outerMap p) = ((4 / 3 * innerMap p : ℂ) : OnePoint ℂ) := by
  have h0 := outer_ne_zero_of_cos h.symm
  rw [reflectInfty_of_ne h0]
  congr 1
  have h1 : (sin (π * p 1)) ^ 2 = 1 := by
    have := sin_sq_add_cos_sq (π * p 1)
    rw [← h] at this
    linarith
  have h2 := abs_sin_of_cos h.symm
  have h3 : |3 / 2 * sin (π * p 1)| = 3 / 2 := by
    rw [abs_mul, h2, abs_of_pos (by norm_num), mul_one]
  have h4 : (starRingEnd ℂ) (outerMap p) ≠ 0 := by simpa using h0
  rw [div_eq_iff h4]
  have h5 := sin_sq_add_cos_sq (π * p 0)
  simp only [outerMap, innerMap, slitMap, h2, h3, sub_self, max_self]
  rw [max_eq_right (by norm_num)]
  apply Complex.ext
  · simp
    linear_combination -2 * h5 - 2 * sin (π * p 0) ^ 2 * h1
  · simp
    ring

/-- The pillow map is continuous. -/
theorem continuous_pillowMap : Continuous pillowMap := by
  refine Continuous.if_le ?_ ?_ continuous_const ?_ fun p h => glue h
  · exact continuous_reflectInfty.comp continuous_outerMap
  · exact OnePoint.continuous_coe.comp (continuous_const.mul continuous_innerMap)
  · fun_prop

private lemma outerMap_eq_iff (p p' : Fin 2 → ℝ) : outerMap p = outerMap p' ↔
    |sin (π * p 1)| = |sin (π * p' 1)| ∧ cos (π * p 0) = cos (π * p' 0) ∧
      sin (π * p 1) * sin (π * p 0) = sin (π * p' 1) * sin (π * p' 0) :=
  slitMap_eq_iff (by norm_num) hca1

private lemma innerMap_eq_iff (p p' : Fin 2 → ℝ) : innerMap p = innerMap p' ↔
    |sin (π * p 1)| = |sin (π * p' 1)| ∧ cos (π * p 0) = cos (π * p' 0) ∧
      sin (π * p 1) * sin (π * p 0) = sin (π * p' 1) * sin (π * p' 0) := by
  rw [innerMap, innerMap, slitMap_eq_iff (by norm_num) hca2, abs_mul, abs_mul, mul_assoc, mul_assoc]
  simp

private lemma outer_ne_inner {p p' : Fin 2 → ℝ} (h' : cos (π * p' 1) ≠ 0) :
    reflectInfty (outerMap p) ≠ ((4 / 3 * innerMap p' : ℂ) : OnePoint ℂ) := by
  intro h
  unfold reflectInfty at h
  split_ifs at h with h1
  · exact OnePoint.infty_ne_coe _ h
  · have h2 := congrArg norm (OnePoint.coe_injective h)
    rw [norm_div, RCLike.norm_conj, norm_mul] at h2
    have h3 := norm_innerMap_lt h'
    have h4 := norm_outerMap_le p
    have h5 : 0 < ‖outerMap p‖ := norm_pos_iff.2 h1
    have h6 : 2 ≤ ‖(2 : ℂ)‖ / ‖outerMap p‖ := by
      rw [le_div_iff₀ h5]
      norm_num
      linarith
    norm_num at h2 h6
    linarith

/-- The pillow map identifies `p` and `p'` if and only if `p' = ± p + 2 n` for some `n ∈ ℤ²`. -/
theorem pillowMap_eq_iff (p p' : Fin 2 → ℝ) : pillowMap p = pillowMap p' ↔ PillowEq p p' := by
  rw [pillowEq_iff]
  have hs : ∀ {a b : ℝ}, |sin a| = |sin b| ↔ cos a ^ 2 = cos b ^ 2 := fun {a b} => by
    rw [← sq_eq_sq_iff_abs_eq_abs, sin_sq, sin_sq]
    constructor <;> intro h <;> linarith
  have hm : ∀ {a b : ℝ}, a = b ↔ b = a := eq_comm
  constructor
  · intro h
    unfold pillowMap at h
    split_ifs at h with h1 h2 h2
    · obtain ⟨h3, h4, h5⟩ := (outerMap_eq_iff _ _).1 (reflectInfty_injective h)
      exact ⟨h4, (sq_eq_sq₀ h1 h2).1 (hs.1 h3), by linarith⟩
    · exact (outer_ne_inner (by linarith : cos (π * p' 1) < 0).ne h).elim
    · exact (outer_ne_inner (by linarith : cos (π * p 1) < 0).ne h.symm).elim
    · have h3 := mul_left_cancel₀ (by norm_num) (OnePoint.coe_injective h)
      obtain ⟨h3, h4, h5⟩ := (innerMap_eq_iff _ _).1 h3
      refine ⟨h4, ?_, by linarith⟩
      have := (sq_eq_sq₀ (by linarith : 0 ≤ -cos (π * p 1)) (by linarith : 0 ≤ -cos (π * p' 1))).1
        (by rw [neg_sq, neg_sq]; exact hs.1 h3)
      linarith
  · rintro ⟨h0, h1, h2⟩
    have h3 : |sin (π * p 1)| = |sin (π * p' 1)| := hs.2 (by rw [h1])
    have h4 : outerMap p = outerMap p' := (outerMap_eq_iff _ _).2 ⟨h3, h0, by linarith⟩
    have h5 : innerMap p = innerMap p' := (innerMap_eq_iff _ _).2 ⟨h3, h0, by linarith⟩
    unfold pillowMap
    rw [h1, h4, h5]

/-- The pillow map is onto. -/
theorem pillowMap_surjective : Function.Surjective pillowMap := by
  have h1 : ∀ u : ℂ, ‖u‖ ≤ 1 → ∃ p, pillowMap p = reflectInfty u := by
    intro u hu
    obtain ⟨x, q, hq⟩ := exists_slitMap_eq (c := 1 / 3) (a := 1 / 3) (by norm_num) u
    have h2 : |q| ≤ 1 := by
      by_contra hc
      push Not at hc
      have := norm_slitMap_of_one_le (1 / 3) (1 / 3) x hc.le
      rw [hq] at this
      linarith
    obtain ⟨h3, h4⟩ := abs_le.1 h2
    refine ⟨![x, arcsin q / π], ?_⟩
    have h5 : π * (arcsin q / π) = arcsin q := mul_div_cancel₀ _ pi_ne_zero
    have h6 : outerMap ![x, arcsin q / π] = u := by
      simp only [outerMap, Matrix.cons_val_zero, Matrix.cons_val_one, h5, sin_arcsin h3 h4, hq]
    rw [pillowMap, ite_eq_left, h6]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, h5]
    exact cos_arcsin_nonneg q
  intro z
  induction z using OnePoint.rec with
  | infty =>
    obtain ⟨p, hp⟩ := h1 0 (by simp)
    exact ⟨p, hp.trans (ite_eq_left rfl)⟩
  | coe w =>
    rcases le_or_gt 2 ‖w‖ with hw | hw
    · have hw0 : w ≠ 0 := by rw [← norm_pos_iff]; linarith
      have h2 : (2 / (starRingEnd ℂ) w : ℂ) ≠ 0 := div_ne_zero two_ne_zero (by simpa using hw0)
      obtain ⟨p, hp⟩ := h1 (2 / (starRingEnd ℂ) w) (by
        rw [norm_div, RCLike.norm_conj, div_le_one (by linarith)]
        simpa using hw)
      refine ⟨p, hp.trans ?_⟩
      rw [reflectInfty_of_ne h2, map_div₀, Complex.conj_conj]
      congr 1
      have : (starRingEnd ℂ) (2 : ℂ) = 2 := Complex.conj_ofNat 2
      rw [this]
      field_simp
    · obtain ⟨x, q, hq⟩ := exists_slitMap_eq (c := 0) (a := 3 / 4) (by norm_num) (3 / 4 * w)
      have h2 : |2 / 3 * q| < 1 := by
        by_contra hc
        push Not at hc
        rw [abs_mul, abs_of_pos (by norm_num)] at hc
        have := norm_slitMap_of_one_le 0 (3 / 4) x (q := q) (by linarith)
        rw [hq, norm_mul] at this
        norm_num at this
        linarith
      obtain ⟨h3, h4⟩ := abs_lt.1 h2
      have h5 : π * (1 - arcsin (2 / 3 * q) / π) = π - arcsin (2 / 3 * q) := by
        field_simp
      have h7 : 0 < cos (arcsin (2 / 3 * q)) := by
        rw [cos_arcsin]
        exact sqrt_pos.2 (by nlinarith)
      refine ⟨![x, 1 - arcsin (2 / 3 * q) / π], ?_⟩
      have h6 : innerMap ![x, 1 - arcsin (2 / 3 * q) / π] = 3 / 4 * w := by
        simp only [innerMap, Matrix.cons_val_zero, Matrix.cons_val_one, h5, sin_pi_sub,
          sin_arcsin h3.le h4.le]
        rw [← hq]
        congr 1
        ring
      rw [pillowMap, ite_eq_right, h6]
      · congr 1
        ring
      · simp only [Matrix.cons_val_one, Matrix.cons_val_zero, h5, cos_pi_sub]
        linarith

end StableKnotVolume
