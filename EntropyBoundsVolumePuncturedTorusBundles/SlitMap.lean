/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Folding a cylinder onto the plane

The map `slitMap c a` sends the point `(x, q)` with `|q| ≥ 1` to `- |q| cos (π x) - i q sin (π x)`,
on the circle of radius `|q|`, and interpolates linearly for `|q| ≤ 1` between the unit circle and
the segment `[c - a, c + a]`, onto which the circle `q = 0` is folded. If `a > 0` and
`|c| + a < 1`, then it maps the plane onto `ℂ`, and two points have the same image if and only if
they agree in `|q|`, `cos (π x)` and `q sin (π x)`.
-/

@[expose] public section

noncomputable section

namespace StableKnotVolume

open Real

/-- The map that folds the circle `q = 0` onto the segment `[c - a, c + a]` and sends the circle
`|q| = r` to the circle of radius `r` for `r ≥ 1`. -/
def slitMap (c a x q : ℝ) : ℂ :=
  ⟨max (1 - |q|) 0 * (c - a * cos (π * x)) - |q| * cos (π * x), -(q * sin (π * x))⟩

/-- The map `slitMap c a` is continuous. -/
theorem continuous_slitMap (c a : ℝ) : Continuous fun p : ℝ × ℝ => slitMap c a p.1 p.2 := by
  simp only [slitMap, Complex.mk_eq_add_mul_I]
  fun_prop

private lemma norm_circle (x q : ℝ) :
    ‖(⟨-(|q| * cos (π * x)), -(q * sin (π * x))⟩ : ℂ)‖ = |q| := by
  rw [Complex.norm_eq_sqrt_sq_add_sq]
  have : (-(|q| * cos (π * x))) ^ 2 + (-(q * sin (π * x))) ^ 2 = |q| ^ 2 := by
    rw [neg_sq, neg_sq, mul_pow, mul_pow, sq_abs]
    linear_combination q ^ 2 * sin_sq_add_cos_sq (π * x)
  rw [this, Real.sqrt_sq (abs_nonneg q)]

/-- For `|q| ≥ 1` the point `slitMap c a x q` has the absolute value `|q|`. -/
theorem norm_slitMap_of_one_le (c a x : ℝ) {q : ℝ} (h : 1 ≤ |q|) : ‖slitMap c a x q‖ = |q| := by
  rw [slitMap, max_eq_right (by linarith), zero_mul, zero_sub]
  exact norm_circle x q

private lemma abs_seg {c a : ℝ} (ha : 0 ≤ a) (h : |c| + a < 1) (x : ℝ) :
    |c - a * cos (π * x)| < 1 := by
  have h1 := abs_cos_le_one (π * x)
  calc |c - a * cos (π * x)| ≤ |c| + |a * cos (π * x)| := abs_sub _ _
    _ = |c| + a * |cos (π * x)| := by rw [abs_mul, abs_of_nonneg ha]
    _ ≤ |c| + a := by nlinarith
    _ < 1 := h

/-- For `0 ≤ a`, `|c| + a < 1` and `|q| < 1` the point `slitMap c a x q` lies in the open unit
disc. -/
theorem norm_slitMap_lt_one {c a : ℝ} (ha : 0 ≤ a) (h : |c| + a < 1) (x : ℝ) {q : ℝ}
    (hq : |q| < 1) : ‖slitMap c a x q‖ < 1 := by
  have h1 : slitMap c a x q = (((1 - |q|) * (c - a * cos (π * x)) : ℝ) : ℂ) +
      (⟨-(|q| * cos (π * x)), -(q * sin (π * x))⟩ : ℂ) := by
    rw [slitMap, max_eq_left (by linarith)]
    apply Complex.ext
    · rw [Complex.add_re, Complex.ofReal_re]; ring
    · rw [Complex.add_im, Complex.ofReal_im, zero_add]
  rw [h1]
  refine (norm_add_le _ _).trans_lt ?_
  rw [norm_circle, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (by linarith)]
  nlinarith [abs_seg ha h x]

/-- For `0 ≤ a`, `|c| + a < 1` and `|q| ≤ r` with `r ≥ 1` the point `slitMap c a x q` has absolute
value at most `r`. -/
theorem norm_slitMap_le {c a : ℝ} (ha : 0 ≤ a) (h : |c| + a < 1) (x : ℝ) {q r : ℝ}
    (hr : 1 ≤ r) (hq : |q| ≤ r) : ‖slitMap c a x q‖ ≤ r := by
  rcases lt_or_ge |q| 1 with h1 | h1
  · exact (norm_slitMap_lt_one ha h x h1).le.trans hr
  · rw [norm_slitMap_of_one_le c a x h1]; exact hq

private lemma no_crossing_aux {c a q r C D : ℝ} (ha : 0 ≤ a) (hca : |c| + a < 1) (hq : 0 ≤ q)
    (hqr : q < r) (hr : r ≤ 1) (hC : C ^ 2 ≤ 1) (hD : 0 ≤ D)
    (h1 : q ^ 2 * (1 - C ^ 2) = r ^ 2 * (1 - D ^ 2))
    (h2 : (1 - q) * (c - a * C) - q * C = (1 - r) * (c - a * D) - r * D) : False := by
  have hCD : C ^ 2 ≤ D ^ 2 := by
    by_contra hc
    push Not at hc
    nlinarith [mul_pos (sub_pos.2 hqr) (by linarith : 0 < r + q)]
  have hCD' : C ≤ D := (le_abs_self C).trans (abs_le_of_sq_le_sq hCD hD)
  have hC1 : |C| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith)
  have hD1 : D ≤ 1 := by
    by_contra hc
    push Not at hc
    have h3 : 0 ≤ r ^ 2 * (1 - D ^ 2) := h1 ▸ mul_nonneg (sq_nonneg q) (sub_nonneg.2 hC)
    have h4 : 0 < r ^ 2 := pow_pos (hq.trans_lt hqr) 2
    have h5 : 1 - D ^ 2 < 0 := by nlinarith
    exact (mul_neg_of_pos_of_neg h4 h5).not_ge h3
  have h3 : (r * D - q * |C|) * (r * D + q * |C|) = (r - q) * (r + q) := by
    have := sq_abs C
    linear_combination h1 - q ^ 2 * this
  have h4 : r * D + q * |C| ≤ r + q := by nlinarith [abs_nonneg C]
  have h5 : 0 ≤ r * D + q * |C| := by have := abs_nonneg C; nlinarith
  have h6 : r - q ≤ r * D - q * |C| := by
    by_contra hc
    push Not at hc
    have h7 : 0 ≤ r * D - q * |C| := by
      by_contra hc'
      push Not at hc'
      nlinarith
    nlinarith
  have h7 : q * C ≤ q * |C| := mul_le_mul_of_nonneg_left (le_abs_self C) hq
  have h8 : (1 - q) * C - (1 - r) * D ≤ r - q := by
    have : (1 - r) * C ≤ (1 - r) * D := mul_le_mul_of_nonneg_left hCD' (by linarith)
    nlinarith [le_abs_self C]
  have h9 := neg_abs_le c
  nlinarith [mul_le_mul_of_nonneg_left h8 ha, mul_le_mul_of_nonneg_left h9 (sub_pos.2 hqr).le]

private lemma no_crossing {c a q r C D : ℝ} (ha : 0 ≤ a) (hca : |c| + a < 1) (hq : 0 ≤ q)
    (hqr : q < r) (hr : r ≤ 1) (hC : C ^ 2 ≤ 1)
    (h1 : q ^ 2 * (1 - C ^ 2) = r ^ 2 * (1 - D ^ 2))
    (h2 : (1 - q) * (c - a * C) - q * C = (1 - r) * (c - a * D) - r * D) : False := by
  rcases le_total 0 D with hD | hD
  · exact no_crossing_aux ha hca hq hqr hr hC hD h1 h2
  · exact no_crossing_aux (c := -c) (C := -C) (D := -D) ha (by rwa [abs_neg]) hq hqr hr
      (by rwa [neg_sq]) (by linarith) (by rw [neg_sq, neg_sq]; exact h1) (by linear_combination -h2)

private lemma slitMap_abs_le {c a : ℝ} (ha : 0 ≤ a) (hca : |c| + a < 1) {x q y r : ℝ}
    (h : slitMap c a x q = slitMap c a y r) : |r| ≤ |q| := by
  by_contra hc
  push Not at hc
  rcases lt_or_ge 1 |r| with hr | hr
  · have h1 := norm_slitMap_of_one_le c a y hr.le
    rw [← h] at h1
    rcases lt_or_ge |q| 1 with hq | hq
    · linarith [norm_slitMap_lt_one ha hca x hq]
    · linarith [norm_slitMap_of_one_le c a x hq]
  · have h1 := congrArg Complex.re h
    have h2 := congrArg Complex.im h
    simp only [slitMap] at h1 h2
    rw [max_eq_left (by linarith), max_eq_left (by linarith)] at h1
    refine no_crossing ha hca (abs_nonneg q) hc hr (cos_sq_le_one (π * x)) ?_ h1
    rw [sq_abs, sq_abs, ← sin_sq, ← sin_sq]
    linear_combination (-(q * sin (π * x)) - r * sin (π * y)) * h2

/-- If `|c| + a < 1` and `a > 0`, then `slitMap c a` takes the same value at `(x, q)` and `(y, r)`
if and only if `|q| = |r|`, `cos (π x) = cos (π y)` and `q sin (π x) = r sin (π y)`. -/
theorem slitMap_eq_iff {c a : ℝ} (ha : 0 < a) (hca : |c| + a < 1) {x q y r : ℝ} :
    slitMap c a x q = slitMap c a y r ↔
      |q| = |r| ∧ cos (π * x) = cos (π * y) ∧ q * sin (π * x) = r * sin (π * y) := by
  constructor
  · intro h
    have h1 : |q| = |r| :=
      le_antisymm (slitMap_abs_le ha.le hca h.symm) (slitMap_abs_le ha.le hca h)
    refine ⟨h1, ?_, by simpa [slitMap] using congrArg Complex.im h⟩
    have h2 := congrArg Complex.re h
    simp only [slitMap] at h2
    rw [← h1] at h2
    have h3 : 0 < max (1 - |q|) 0 * a + |q| := by
      rcases lt_or_ge |q| 1 with hq | hq
      · rw [max_eq_left (by linarith)]
        nlinarith [abs_nonneg q, mul_pos (sub_pos.2 hq) ha]
      · have := le_max_right (1 - |q|) 0
        nlinarith
    have h4 : (max (1 - |q|) 0 * a + |q|) * (cos (π * x) - cos (π * y)) = 0 := by
      linear_combination -h2
    linarith [(mul_eq_zero.1 h4).resolve_left h3.ne']
  · rintro ⟨h1, h2, h3⟩
    simp only [slitMap, h1, h2, h3]

private lemma exists_slitMap_of_im_ne {c a : ℝ} {u : ℂ} (hu : ‖u‖ < 1) (hi : u.im ≠ 0) :
    ∃ x q, slitMap c a x q = u := by
  have hY : 0 < |u.im| := abs_pos.2 hi
  have hY1 : |u.im| < 1 := (Complex.abs_im_le_norm u).trans_lt hu
  have hn : u.re ^ 2 + u.im ^ 2 < 1 := by
    have := Complex.sq_norm u
    rw [Complex.normSq_apply] at this
    nlinarith [norm_nonneg u]
  set θ := arcsin |u.im| with hθ
  have hs : sin θ = |u.im| := sin_arcsin (by linarith) hY1.le
  have h0 : 0 < θ := arcsin_pos.2 hY
  have h1 : θ ≤ π / 2 := arcsin_le_pi_div_two _
  have hc0 : 0 ≤ cos θ := cos_arcsin_nonneg _
  have hc : |u.re| ≤ cos θ := by
    refine abs_le_of_sq_le_sq ?_ hc0
    have := sin_sq_add_cos_sq θ
    rw [hs, sq_abs] at this
    linarith
  have hpos : ∀ φ ∈ Set.Icc θ (π - θ), |u.im| ≤ sin φ := by
    rintro φ ⟨h2, h3⟩
    rw [← hs]
    rcases le_total φ (π / 2) with h4 | h4
    · exact sin_le_sin_of_le_of_le_pi_div_two (by linarith) h4 h2
    · rw [← sin_pi_sub φ]
      exact sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  have hcont : ContinuousOn (fun φ => (1 - |u.im| / sin φ) * (c - a * cos φ) -
      |u.im| / sin φ * cos φ) (Set.Icc θ (π - θ)) := by
    have h2 : ContinuousOn (fun φ => |u.im| / sin φ) (Set.Icc θ (π - θ)) :=
      continuousOn_const.div continuous_sin.continuousOn fun φ h => (hY.trans_le (hpos φ h)).ne'
    have h3 := continuous_cos.continuousOn (s := Set.Icc θ (π - θ))
    fun_prop
  obtain ⟨φ, hφ, h2⟩ := intermediate_value_Icc (by linarith) hcont (show u.re ∈ _ by
    simp only [sin_pi_sub, cos_pi_sub, hs, div_self hY.ne']
    constructor <;> linarith [abs_le.1 hc])
  have hsφ := hY.trans_le (hpos φ hφ)
  have hπφ : π * (φ / π) = φ := mul_div_cancel₀ _ pi_ne_zero
  refine ⟨φ / π, -u.im / sin φ, ?_⟩
  have h3 : |-u.im / sin φ| = |u.im| / sin φ := by rw [abs_div, abs_neg, abs_of_pos hsφ]
  have h4 : |u.im| / sin φ ≤ 1 := (div_le_one hsφ).2 (hpos φ hφ)
  apply Complex.ext
  · simp only [slitMap, hπφ, h3]
    rw [max_eq_left (by linarith)]
    exact h2
  · simp only [slitMap, hπφ]
    field_simp

private lemma exists_slitMap_of_im_eq {c a : ℝ} (ha : 0 < a) {u : ℂ}
    (hu : ‖u‖ < 1) (hi : u.im = 0) : ∃ x q, slitMap c a x q = u := by
  have hr := abs_lt.1 ((Complex.abs_re_le_norm u).trans_lt hu)
  rcases lt_or_ge u.re (c - a) with h1 | h1
  · have hd : 0 < 1 + c - a := by linarith
    have h2 : 0 ≤ (c - a - u.re) / (1 + c - a) := div_nonneg (by linarith) hd.le
    have h3 : (c - a - u.re) / (1 + c - a) ≤ 1 := (div_le_one hd).2 (by linarith)
    refine ⟨0, (c - a - u.re) / (1 + c - a), Complex.ext ?_ ?_⟩
    · simp only [slitMap, mul_zero, cos_zero, abs_of_nonneg h2]
      rw [max_eq_left (by linarith)]
      field_simp
      ring
    · simp [slitMap, hi]
  rcases lt_or_ge (c + a) u.re with h2 | h2
  · have hd : 0 < 1 - c - a := by linarith
    have h3 : 0 ≤ (u.re - c - a) / (1 - c - a) := div_nonneg (by linarith) hd.le
    have h4 : (u.re - c - a) / (1 - c - a) ≤ 1 := (div_le_one hd).2 (by linarith)
    refine ⟨1, (u.re - c - a) / (1 - c - a), Complex.ext ?_ ?_⟩
    · simp only [slitMap, mul_one, cos_pi, abs_of_nonneg h3]
      rw [max_eq_left (by linarith)]
      field_simp
      ring
    · simp [slitMap, hi]
  · refine ⟨arccos ((c - u.re) / a) / π, 0, Complex.ext ?_ ?_⟩
    · simp only [slitMap, mul_div_cancel₀ _ pi_ne_zero, abs_zero, sub_zero]
      rw [cos_arccos ((le_div_iff₀ ha).2 (by linarith)) ((div_le_one ha).2 (by linarith)),
        max_eq_left (by norm_num)]
      field_simp
      ring
    · simp [slitMap, hi]

/-- If `a > 0`, then `slitMap c a` maps onto `ℂ`. -/
theorem exists_slitMap_eq {c a : ℝ} (ha : 0 < a) (u : ℂ) :
    ∃ x q, slitMap c a x q = u := by
  rcases lt_or_ge ‖u‖ 1 with h | h
  · by_cases hi : u.im = 0
    · exact exists_slitMap_of_im_eq ha h hi
    · exact exists_slitMap_of_im_ne h hi
  · refine ⟨Complex.arg (-u) / π, ‖u‖, ?_⟩
    have h1 : -u ≠ 0 := by
      rw [neg_ne_zero, ← norm_pos_iff]
      linarith
    have h2 := Complex.norm_mul_cos_arg (-u)
    have h3 := Complex.norm_mul_sin_arg (-u)
    rw [norm_neg] at h2 h3
    apply Complex.ext
    · simp only [slitMap, mul_div_cancel₀ _ pi_ne_zero, abs_norm]
      rw [max_eq_right (by linarith), h2]
      simp
    · simp only [slitMap, mul_div_cancel₀ _ pi_ne_zero]
      rw [h3]
      simp

/-- `slitMap c a (-x) q` is the complex conjugate of `slitMap c a x q`. -/
theorem slitMap_neg (c a x q : ℝ) :
    slitMap c a (-x) q = (starRingEnd ℂ) (slitMap c a x q) := by
  apply Complex.ext <;> simp [slitMap]

end StableKnotVolume
