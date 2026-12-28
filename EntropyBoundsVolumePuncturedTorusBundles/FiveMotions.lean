/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EntropyBoundsVolumePuncturedTorusBundles.FiveWords
public import EntropyBoundsVolumePuncturedTorusBundles.MotionInvariance
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.FinCases

/-!
# The two closed braids as links of a motion and of its square roots

Let `N ≥ 1`. Up to homeomorphisms of the 3-sphere, the closure of `(s₁⁸ s₂⁻¹)ᴺ` is the link of a
motion `0, a², b²`, and the closure of `((s₂ s₃ s₂)⁴ s₁⁻¹ s₄⁻¹)ᴺ` is the link of the motion
`0, ± a, ± b`.
-/

@[expose] public section

noncomputable section

namespace StableKnotVolume.Motion

/-! ## The motions -/

/-- The path `a` of the first pair of points: a half turn about `0` in the first four pieces of a
block, a half turn about `3 / 2` in the fifth one. -/
def rootA (k : ℕ) (τ : ℝ) : ℂ := if k % 5 = 4 then 3 / 2 - half (-τ) / 2 else half τ

/-- The path `b` of the second pair of points: it rests at `2` in the first four pieces of a block
and makes a half turn about `3 / 2` in the fifth one. -/
def rootB (k : ℕ) (τ : ℝ) : ℂ := if k % 5 = 4 then 3 / 2 + half (-τ) / 2 else 2

/-- The motion of the three points `0, a², b²`. -/
def squareMotion (k : ℕ) (τ : ℝ) : Fin 3 → ℂ := ![0, rootA k τ ^ 2, rootB k τ ^ 2]

/-- The motion of the five points `0, ± a, ± b`. -/
def rootMotion (k : ℕ) (τ : ℝ) : Fin 5 → ℂ :=
  ![0, rootA k τ, -rootA k τ, rootB k τ, -rootB k τ]

private theorem rootA_four {k : ℕ} (h : k % 5 = 4) (τ : ℝ) :
    rootA k τ = 3 / 2 - half (-τ) / 2 := by rw [rootA, ite_eq_left h]

private theorem rootB_four {k : ℕ} (h : k % 5 = 4) (τ : ℝ) :
    rootB k τ = 3 / 2 + half (-τ) / 2 := by rw [rootB, ite_eq_left h]

private theorem rootA_ne {k : ℕ} (h : ¬k % 5 = 4) (τ : ℝ) : rootA k τ = half τ := by
  rw [rootA, ite_eq_right h]

private theorem rootB_ne {k : ℕ} (h : ¬k % 5 = 4) (τ : ℝ) : rootB k τ = 2 := by
  rw [rootB, ite_eq_right h]

/-- The path `a` is continuous on each piece. -/
theorem continuous_rootA (k : ℕ) : Continuous (rootA k) := by
  by_cases h : k % 5 = 4
  · rw [show rootA k = _ from funext (rootA_four h)]; fun_prop
  · rw [show rootA k = _ from funext (rootA_ne h)]; fun_prop

/-- The path `b` is continuous on each piece. -/
theorem continuous_rootB (k : ℕ) : Continuous (rootB k) := by
  by_cases h : k % 5 = 4
  · rw [show rootB k = _ from funext (rootB_four h)]; fun_prop
  · rw [show rootB k = _ from funext (rootB_ne h)]; fun_prop

private theorem rootA_zero (k : ℕ) : rootA k 0 = 1 := by
  by_cases h : k % 5 = 4
  · rw [rootA_four h, neg_zero, half_zero]; norm_num
  · rw [rootA_ne h, half_zero]

private theorem rootB_zero (k : ℕ) : rootB k 0 = 2 := by
  by_cases h : k % 5 = 4
  · rw [rootB_four h, neg_zero, half_zero]; norm_num
  · rw [rootB_ne h]

/-! ## The points at the ends of the pieces -/

private theorem word3_zero (k : ℕ) : word3 k 0 = ![0, 1, 2] := by
  by_cases h : k % 5 = 4
  · rw [word3, ite_eq_left h, neg_zero, half_zero]; norm_num
  · rw [word3, ite_eq_right h, mul_zero, half_zero]; norm_num

private theorem word3_one (k : ℕ) :
    word3 k 1 = if k % 5 = 4 then ![0, 2, 1] else ![0, 1, 2] := by
  by_cases h : k % 5 = 4
  · rw [word3, ite_eq_left h, ite_eq_left h, half_neg_one]; norm_num
  · rw [word3, ite_eq_right h, ite_eq_right h, mul_one, half_two]; norm_num

private theorem word5_zero (k : ℕ) : word5 k 0 = ![2, 3, 1, 4, 0] := by
  have h1 : ramp (-1) = 0 := ramp_of_nonpos (by norm_num)
  have h2 : ramp (-2) = 0 := ramp_of_nonpos (by norm_num)
  have h3 : ramp 0 = 0 := ramp_of_nonpos le_rfl
  by_cases h : k % 5 = 4
  · rw [word5, ite_eq_left h, mul_zero, zero_sub, h1, h3, neg_zero, half_zero]; norm_num
  · rw [word5, ite_eq_right h, mul_zero, zero_sub, zero_sub, h1, h2, h3, half_zero]; norm_num

private theorem word5_one (k : ℕ) :
    word5 k 1 = if k % 5 = 4 then ![2, 4, 0, 3, 1] else ![2, 1, 3, 4, 0] := by
  have h1 : ramp (2 * 1) = 1 := ramp_of_one_le (by norm_num)
  have h2 : ramp (2 * 1 - 1) = 1 := ramp_of_one_le (by norm_num)
  have h3 : ramp (3 * 1) = 1 := ramp_of_one_le (by norm_num)
  have h4 : ramp (3 * 1 - 1) = 1 := ramp_of_one_le (by norm_num)
  have h5 : ramp (3 * 1 - 2) = 1 := ramp_of_one_le (by norm_num)
  by_cases h : k % 5 = 4
  · rw [word5, ite_eq_left h, ite_eq_left h, h1, h2, half_neg_one]; norm_num
  · rw [word5, ite_eq_right h, ite_eq_right h, h3, h4, h5, half_one]; norm_num

private theorem squareMotion_zero (k : ℕ) : squareMotion k 0 = ![0, 1, 4] := by
  rw [squareMotion, rootA_zero, rootB_zero]; norm_num

private theorem squareMotion_one (k : ℕ) :
    squareMotion k 1 = if k % 5 = 4 then ![0, 4, 1] else ![0, 1, 4] := by
  by_cases h : k % 5 = 4
  · rw [squareMotion, rootA_four h, rootB_four h, ite_eq_left h, half_neg_one]; norm_num
  · rw [squareMotion, rootA_ne h, rootB_ne h, ite_eq_right h, half_one]; norm_num

private theorem rootMotion_zero (k : ℕ) : rootMotion k 0 = ![0, 1, -1, 2, -2] := by
  rw [rootMotion, rootA_zero, rootB_zero]

private theorem rootMotion_one (k : ℕ) :
    rootMotion k 1 = if k % 5 = 4 then ![0, 2, -2, 1, -1] else ![0, -1, 1, 2, -2] := by
  by_cases h : k % 5 = 4
  · rw [rootMotion, rootA_four h, rootB_four h, ite_eq_left h, half_neg_one]; norm_num
  · rw [rootMotion, rootA_ne h, rootB_ne h, ite_eq_right h, half_one]; norm_num

private def permA : Equiv.Perm (Fin 5) := ⟨![0, 2, 1, 3, 4], ![0, 2, 1, 3, 4], by decide, by decide⟩

private def permB : Equiv.Perm (Fin 5) := ⟨![0, 3, 4, 1, 2], ![0, 3, 4, 1, 2], by decide, by decide⟩

private def permC : Equiv.Perm (Fin 3) := ⟨![0, 2, 1], ![0, 2, 1], by decide, by decide⟩

/-- The motions `word3` and `0, a², b²` match at the ends of the pieces by the same permutations. -/
theorem isMotionPair_three (m : ℕ) : IsMotionPair m word3 squareMotion where
  cont k i := by
    by_cases h : k % 5 = 4
    · simp only [word3, ite_eq_left h]
      fin_cases i <;> simp <;> fun_prop
    · simp only [word3, ite_eq_right h]
      fin_cases i <;> simp <;> fun_prop
  cont' k i := by
    have h1 := continuous_rootA k
    have h2 := continuous_rootB k
    unfold squareMotion
    fin_cases i <;> simp <;> fun_prop
  glue k _ := by
    rw [word3_zero, word3_one, squareMotion_zero, squareMotion_one]
    by_cases h : k % 5 = 4
    · refine ⟨permC, fun i => ?_⟩
      rw [ite_eq_left h, ite_eq_left h]
      fin_cases i <;> exact ⟨rfl, rfl⟩
    · refine ⟨1, fun i => ?_⟩
      rw [ite_eq_right h, ite_eq_right h]
      exact ⟨rfl, rfl⟩
  per := by rw [word3_zero, word3_zero, squareMotion_zero, squareMotion_zero]; exact ⟨rfl, rfl⟩

/-- The motions `0, ± a, ± b` and `word5` match at the ends of the pieces by the same permutations.
-/
theorem isMotionPair_five (m : ℕ) : IsMotionPair m rootMotion word5 where
  cont k i := by
    have h1 := continuous_rootA k
    have h2 := continuous_rootB k
    unfold rootMotion
    fin_cases i <;> simp <;> fun_prop
  cont' k i := by
    by_cases h : k % 5 = 4
    · simp only [word5, ite_eq_left h]
      fin_cases i <;> simp <;> fun_prop
    · simp only [word5, ite_eq_right h]
      fin_cases i <;> simp <;> fun_prop
  glue k _ := by
    rw [word5_zero, word5_one, rootMotion_zero, rootMotion_one]
    by_cases h : k % 5 = 4
    · refine ⟨permB, fun i => ?_⟩
      rw [ite_eq_left h, ite_eq_left h]
      fin_cases i <;> exact ⟨rfl, rfl⟩
    · refine ⟨permA, fun i => ?_⟩
      rw [ite_eq_right h, ite_eq_right h]
      fin_cases i <;> exact ⟨rfl, rfl⟩
  per := by rw [word5_zero, word5_zero, rootMotion_zero, rootMotion_zero]; exact ⟨rfl, rfl⟩

/-! ## A criterion for the absence of collisions -/

/-- The two points `z, w` do not collide while they move along straight lines to `z', w'`. -/
private def Apart (z w z' w' : ℂ) : Prop :=
  ∀ s ∈ Set.Icc (0 : ℝ) 1, z + s * (z' - z) ≠ w + s * (w' - w)

private theorem Apart.symm {z w z' w' : ℂ} (h : Apart z w z' w') : Apart w z w' z' :=
  fun s hs => (h s hs).symm

/-- The points do not collide if both differences are nonzero and lie in a closed half plane, one of
them in the open one. -/
private theorem apart_of {z w z' w' : ℂ} (p q : ℝ)
    (h1 : 0 ≤ p * (z - w).re + q * (z - w).im) (h2 : 0 ≤ p * (z' - w').re + q * (z' - w').im)
    (h3 : 0 < p * (z - w).re + q * (z - w).im + (p * (z' - w').re + q * (z' - w').im))
    (h4 : z ≠ w) (h5 : z' ≠ w') : Apart z w z' w' := by
  intro s hs h
  have h6 : (z - w) + s * ((z' - w') - (z - w)) = 0 := by linear_combination h
  have h7 := congrArg Complex.re h6
  have h8 := congrArg Complex.im h6
  rw [Complex.add_re, Complex.re_ofReal_mul, Complex.sub_re (z' - w'), Complex.zero_re] at h7
  rw [Complex.add_im, Complex.im_ofReal_mul, Complex.sub_im (z' - w'), Complex.zero_im] at h8
  set A := p * (z - w).re + q * (z - w).im
  set B := p * (z' - w').re + q * (z' - w').im
  have h9 : (1 - s) * A + s * B = 0 := by linear_combination p * h7 + q * h8
  have h10 : 0 ≤ (1 - s) * A := mul_nonneg (by linarith [hs.2]) h1
  have h11 : 0 ≤ s * B := mul_nonneg hs.1 h2
  have h12 : (1 - s) * A = 0 := by linarith
  have h13 : s * B = 0 := by linarith
  rcases mul_eq_zero.1 h13 with h14 | h14
  · rw [h14] at h6
    exact h4 (sub_eq_zero.1 (by simpa using h6))
  · rcases mul_eq_zero.1 h12 with h15 | h15
    · have h16 : s = 1 := by linarith
      rw [h16] at h6
      exact h5 (sub_eq_zero.1 (by simpa using h6))
    · rw [h14, h15] at h3
      norm_num at h3

private theorem apart_of_pos {z w z' w' : ℂ} (p q : ℝ)
    (h1 : 0 < p * (z - w).re + q * (z - w).im) (h2 : 0 < p * (z' - w').re + q * (z' - w').im) :
    Apart z w z' w' := by
  refine apart_of p q h1.le h2.le (by linarith) ?_ ?_
  · rintro rfl; simp at h1
  · rintro rfl; simp at h2

/-- The case of two differences with positive real part. -/
private theorem apart_of_re {z w z' w' : ℂ} (h1 : w.re < z.re) (h2 : w'.re < z'.re) :
    Apart z w z' w' :=
  apart_of_pos 1 0 (by rw [Complex.sub_re]; linarith) (by rw [Complex.sub_re]; linarith)

private theorem pairs_three {P : Fin 3 → Fin 3 → Prop} (hs : ∀ i j, P i j → P j i) (h0 : P 1 0)
    (h1 : P 2 0) (h2 : P 2 1) : ∀ i j, i ≠ j → P i j := by
  intro i j h
  fin_cases i <;> fin_cases j <;>
    first | exact absurd rfl h | assumption | exact hs _ _ (by assumption)

private theorem pairs_five {P : Fin 5 → Fin 5 → Prop} (hs : ∀ i j, P i j → P j i) (h0 : P 1 0)
    (h1 : P 0 2) (h2 : P 1 2) (h3 : P 3 0) (h4 : P 3 1) (h5 : P 3 2) (h6 : P 0 4) (h7 : P 1 4)
    (h8 : P 2 4) (h9 : P 3 4) : ∀ i j, i ≠ j → P i j := by
  intro i j h
  fin_cases i <;> fin_cases j <;>
    first | exact absurd rfl h | assumption | exact hs _ _ (by assumption)

/-! ## Signs -/

private theorem half_re (x : ℝ) : (half x).re = Real.cos (Real.pi * x) :=
  Complex.exp_ofReal_mul_I_re _

private theorem half_im (x : ℝ) : (half x).im = Real.sin (Real.pi * x) :=
  Complex.exp_ofReal_mul_I_im _

private theorem half_sq (x : ℝ) : (half x).re ^ 2 + (half x).im ^ 2 = 1 := by
  rw [half_re, half_im]; exact Real.cos_sq_add_sin_sq _

private theorem half_re_mem (x : ℝ) : -1 ≤ (half x).re ∧ (half x).re ≤ 1 := by
  rw [half_re]; exact ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩

private theorem half_re_pos {x : ℝ} (h1 : -(1 / 2) < x) (h2 : x < 1 / 2) : 0 < (half x).re := by
  rw [half_re]
  have := Real.pi_pos
  exact Real.cos_pos_of_mem_Ioo ⟨by nlinarith, by nlinarith⟩

private theorem half_re_nonneg {x : ℝ} (h1 : -(1 / 2) ≤ x) (h2 : x ≤ 1 / 2) :
    0 ≤ (half x).re := by
  rw [half_re]
  have := Real.pi_pos
  exact Real.cos_nonneg_of_mem_Icc ⟨by nlinarith, by nlinarith⟩

private theorem half_im_nonneg {x : ℝ} (h1 : 0 ≤ x) (h2 : x ≤ 1) : 0 ≤ (half x).im := by
  rw [half_im]
  have := Real.pi_pos
  exact Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith)

private theorem half_im_pos {x : ℝ} (h1 : 0 < x) (h2 : x < 1) : 0 < (half x).im := by
  rw [half_im]
  have := Real.pi_pos
  exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith)

private theorem half_sub_one (x : ℝ) : half (x - 1) = -half x := by
  rw [sub_eq_add_neg, half_add, half_neg_one]; ring

private theorem half_ne_zero (x : ℝ) : half x ≠ 0 := Complex.exp_ne_zero _

private theorem half_double_re (x : ℝ) : (half (2 * x)).re = (half x).re ^ 2 - (half x).im ^ 2 := by
  rw [two_mul, half_add, Complex.mul_re]; ring

private theorem half_double_im (x : ℝ) : (half (2 * x)).im = 2 * (half x).re * (half x).im := by
  rw [two_mul, half_add, Complex.mul_im]; ring

/-- The scalar product of `z ^ 3` and `z ^ 2`, for a point of the unit circle, is the real part of
`z`. -/
private theorem half_triple (x : ℝ) : (half (2 * x)).re * (half (3 * x)).re +
    (half (2 * x)).im * (half (3 * x)).im = (half x).re := by
  have h := half_sq (2 * x)
  rw [show 3 * x = 2 * x + x by ring, half_add, Complex.mul_re, Complex.mul_im]
  linear_combination (half x).re * h

private theorem half_double (x : ℝ) : (half (2 * x)).re * (half x).re +
    (half (2 * x)).im * (half x).im = (half x).re := by
  have h := half_sq x
  rw [half_double_re, half_double_im]
  linear_combination (half x).re * h

private theorem half_re_neg {x : ℝ} (h1 : 1 / 2 < x) (h2 : x < 3 / 2) : (half x).re < 0 := by
  have h := half_re_pos (x := x - 1) (by linarith) (by linarith)
  rw [half_sub_one, Complex.neg_re] at h
  linarith

private theorem half_neg_re_nonpos {x : ℝ} (h1 : 1 / 2 ≤ x) (h2 : x ≤ 1) :
    (half (-x)).re ≤ 0 := by
  have h := half_re_nonneg (x := 1 - x) (by linarith) (by linarith)
  have h3 := half_sub_one (1 - x)
  rw [show 1 - x - 1 = -x by ring] at h3
  rw [h3, Complex.neg_re]
  linarith

/-! ## The homotopy on three strands -/

private theorem apart_of_diff {z w z' w' d d' : ℂ} (p q : ℝ) (hd : z - w = d) (hd' : z' - w' = d')
    (h1 : 0 < p * d.re + q * d.im) (h2 : 0 < p * d'.re + q * d'.im) : Apart z w z' w' :=
  apart_of_pos p q (hd ▸ h1) (hd' ▸ h2)

private theorem apart_of_diff' {z w z' w' d d' : ℂ} (p q : ℝ) (hd : z - w = d) (hd' : z' - w' = d')
    (h1 : 0 ≤ p * d.re + q * d.im) (h2 : 0 ≤ p * d'.re + q * d'.im)
    (h3 : 0 < p * d.re + q * d.im + (p * d'.re + q * d'.im)) (h4 : d ≠ 0) (h5 : d' ≠ 0) :
    Apart z w z' w' :=
  apart_of p q (hd ▸ h1) (hd' ▸ h2) (hd ▸ hd' ▸ h3) (sub_ne_zero.1 (hd ▸ h4))
    (sub_ne_zero.1 (hd' ▸ h5))

private theorem apart_three (k : ℕ) (τ : ℝ) : ∀ i j, i ≠ j →
    Apart (word3 k τ i) (word3 k τ j) (squareMotion k τ i) (squareMotion k τ j) := by
  by_cases h : k % 5 = 4
  · have h1 := half_sq (-τ)
    have h2 := half_re_mem (-τ)
    rw [word3, ite_eq_left h, squareMotion, rootA_four h, rootB_four h]
    refine pairs_three (fun i j h => h.symm) ?_ ?_ ?_
    · show Apart (3 / 2 - half (-τ) / 2) 0 ((3 / 2 - half (-τ) / 2) ^ 2) 0
      refine apart_of_re ?_ ?_
      · simp; linarith
      · simp [pow_two, Complex.mul_re]; nlinarith
    · show Apart (3 / 2 + half (-τ) / 2) 0 ((3 / 2 + half (-τ) / 2) ^ 2) 0
      refine apart_of_re ?_ ?_
      · simp; linarith
      · simp [pow_two, Complex.mul_re]; nlinarith
    · show Apart (3 / 2 + half (-τ) / 2) (3 / 2 - half (-τ) / 2) ((3 / 2 + half (-τ) / 2) ^ 2)
        ((3 / 2 - half (-τ) / 2) ^ 2)
      refine apart_of_diff (half (-τ)).re (half (-τ)).im (d := half (-τ))
        (d' := ((3 : ℝ) : ℂ) * half (-τ)) (by ring) (by push_cast; ring) (by nlinarith) ?_
      rw [Complex.re_ofReal_mul, Complex.im_ofReal_mul]
      nlinarith
  · have h1 := half_sq (2 * τ)
    have h2 := half_re_mem (2 * τ)
    have h3 : half τ ^ 2 = half (2 * τ) := by rw [two_mul, half_add, pow_two]
    rw [word3, ite_eq_right h, squareMotion, rootA_ne h, rootB_ne h, h3]
    refine pairs_three (fun i j h => h.symm) ?_ ?_ ?_
    · show Apart (1 / 2 + half (2 * τ) / 2) (1 / 2 - half (2 * τ) / 2) (half (2 * τ)) 0
      exact apart_of_diff (half (2 * τ)).re (half (2 * τ)).im (d := half (2 * τ))
        (d' := half (2 * τ)) (by ring) (by ring) (by nlinarith) (by nlinarith)
    · show Apart 2 (1 / 2 - half (2 * τ) / 2) (2 ^ 2) 0
      refine apart_of_re ?_ ?_
      · simp; linarith
      · norm_num
    · show Apart 2 (1 / 2 + half (2 * τ) / 2) (2 ^ 2) (half (2 * τ))
      refine apart_of_re ?_ ?_
      · simp; linarith
      · norm_num; linarith

/-- For `N ≥ 1` a homeomorphism of the 3-sphere takes the closure of `(s₁⁸ s₂⁻¹)ᴺ` to the link of
the motion `0, a², b²`. -/
theorem exists_homeomorph_threeWord {N : ℕ} (hN : 1 ≤ N) : ∃ Φ : S3 ≃ₜ S3,
    Φ '' closedBraid (threeWord N) = pieceLink (5 * N) (clock3 N) squareMotion := by
  rw [closedBraid_threeWord hN]
  exact exists_homeomorph_pieceLink (isClock_clock3 hN) (isClock_clock3 hN)
    (isMotionPair_three _) fun k _ τ _ s hs i j hij => apart_three k τ i j hij s hs

/-! ## The homotopy on five strands -/

private theorem pairs_outer {x y : Fin 5 → ℂ} (h0 : Apart (x 1) (x 0) (y 1) (y 0))
    (h1 : Apart (x 0) (x 2) (y 0) (y 2)) (h2 : Apart (x 1) (x 2) (y 1) (y 2))
    (hx : ∀ i : Fin 5, i.val < 3 → (x 4).re < (x i).re ∧ (x i).re < (x 3).re)
    (hy : ∀ i : Fin 5, i.val < 3 → (y 4).re < (y i).re ∧ (y i).re < (y 3).re) :
    ∀ i j, i ≠ j → Apart (x i) (x j) (y i) (y j) := by
  have h3 : ∀ i : Fin 5, i.val < 3 → Apart (x 3) (x i) (y 3) (y i) := fun i hi =>
    apart_of_re (hx i hi).2 (hy i hi).2
  have h4 : ∀ i : Fin 5, i.val < 3 → Apart (x i) (x 4) (y i) (y 4) := fun i hi =>
    apart_of_re (hx i hi).1 (hy i hi).1
  exact pairs_five (P := fun i j => Apart (x i) (x j) (y i) (y j)) (fun i j h => h.symm) h0 h1 h2
    (h3 0 (by decide)) (h3 1 (by decide)) (h3 2 (by decide)) (h4 0 (by decide)) (h4 1 (by decide))
    (h4 2 (by decide)) (apart_of_re ((hx 0 (by decide)).1.trans (hx 0 (by decide)).2)
      ((hy 0 (by decide)).1.trans (hy 0 (by decide)).2))

private theorem re_bounds {a b c : ℂ} {l u : ℝ} {d e : ℂ} (hd : d.re = u) (he : e.re = l)
    (ha : l < a.re ∧ a.re < u) (hb : l < b.re ∧ b.re < u) (hc : l < c.re ∧ c.re < u) :
    ∀ i : Fin 5, i.val < 3 → ((![a, b, c, d, e] : Fin 5 → ℂ) 4).re < (![a, b, c, d, e] i).re ∧
      (![a, b, c, d, e] i).re < ((![a, b, c, d, e] : Fin 5 → ℂ) 3).re := by
  intro i hi
  subst hd he
  fin_cases i
  · exact ha
  · exact hb
  · exact hc
  · exact absurd hi (by decide)
  · exact absurd hi (by decide)

private theorem apart_five_ne {k : ℕ} (h : ¬k % 5 = 4) {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    ∀ i j, i ≠ j →
      Apart (rootMotion k τ i) (rootMotion k τ j) (word5 k τ i) (word5 k τ j) := by
  have b := half_re_mem τ
  have hr := re_bounds (a := 0) (b := half τ) (c := -half τ) (d := 2) (e := -2) (u := 2) (l := -2)
    (by simp) (by simp) (by norm_num) ⟨by linarith, by linarith⟩
    ⟨by rw [Complex.neg_re]; linarith, by rw [Complex.neg_re]; linarith⟩
  have e0 : half τ - 0 = half τ := sub_zero _
  have e1 : 0 - -half τ = half τ := by ring
  have e2 : half τ - -half τ = ((2 : ℝ) : ℂ) * half τ := by push_cast; ring
  have n0 := half_ne_zero τ
  have n2 : ((2 : ℝ) : ℂ) * half τ ≠ 0 := mul_ne_zero (by norm_num) n0
  rw [word5, ite_eq_right h, rootMotion, rootA_ne h, rootB_ne h]
  rcases le_total (3 * τ) 1 with h3 | h3
  · have c1 := half_re_mem (3 * τ)
    have c2 := half_re_pos (x := τ) (by linarith [hτ.1]) (by linarith)
    rw [ramp_of_nonpos (by linarith : 3 * τ - 1 ≤ 0), ramp_of_nonpos (by linarith : 3 * τ - 2 ≤ 0),
      ramp_of_mem (by linarith [hτ.1] : 0 ≤ 3 * τ) h3, half_zero]
    refine pairs_outer ?_ ?_ ?_ hr (re_bounds (u := 4) (l := 0) (by simp) (by simp)
      ⟨by simp; linarith, by simp; linarith⟩ ⟨by simp; norm_num, by simp; norm_num⟩
      ⟨by simp; linarith, by simp; linarith⟩)
    · show Apart (half τ) 0 (2 + (1 + 1) / 2) (2 + (half (3 * τ) - 1) / 2)
      refine apart_of_diff 1 0 e0 rfl (by linarith) ?_
      simp; linarith
    · show Apart 0 (-half τ) (2 + (half (3 * τ) - 1) / 2) (2 - (half (3 * τ) + 1) / 2)
      refine apart_of_diff (half (2 * τ)).re (half (2 * τ)).im (d' := half (3 * τ)) e1 (by ring)
        ?_ ?_
      · rw [half_double]; exact c2
      · rw [half_triple]; exact c2
    · show Apart (half τ) (-half τ) (2 + (1 + 1) / 2) (2 - (half (3 * τ) + 1) / 2)
      refine apart_of_diff 1 0 e2 rfl ?_ ?_
      · rw [Complex.re_ofReal_mul, Complex.im_ofReal_mul]; linarith
      · simp; linarith
  · rcases le_total (3 * τ) 2 with h4 | h4
    · have c1 := half_re_mem (3 * τ - 1)
      have c2 := half_im_pos (x := τ) (by linarith) (by linarith)
      have c3 := half_im_nonneg (x := 3 * τ - 1) (by linarith) (by linarith)
      rw [ramp_of_one_le h3, ramp_of_nonpos (by linarith : 3 * τ - 2 ≤ 0),
        ramp_of_mem (by linarith : 0 ≤ 3 * τ - 1) (by linarith), half_zero, half_one]
      refine pairs_outer ?_ ?_ ?_ hr (re_bounds (u := 4) (l := 0) (by simp) (by simp)
        ⟨by simp; norm_num, by simp; norm_num⟩ ⟨by simp; linarith, by simp; linarith⟩
        ⟨by simp; linarith, by simp; linarith⟩)
      · show Apart (half τ) 0 (2 + (half (3 * τ - 1) + 1) / 2) (2 + (-1 - 1) / 2)
        refine apart_of_diff' 0 1 (d' := 3 / 2 + half (3 * τ - 1) / 2) e0 (by ring) (by linarith)
          (by simp; linarith) (by simp; linarith) n0 fun h0 => ?_
        have := congrArg Complex.re h0
        simp at this; linarith
      · show Apart 0 (-half τ) (2 + (-1 - 1) / 2) (2 - (-1 + half (3 * τ - 1)) / 2)
        refine apart_of_diff' 0 1 (d' := -(3 / 2) + half (3 * τ - 1) / 2) e1 (by ring)
          (by linarith) (by simp; linarith) (by simp; linarith) n0 fun h0 => ?_
        have := congrArg Complex.re h0
        simp at this; linarith
      · show Apart (half τ) (-half τ) (2 + (half (3 * τ - 1) + 1) / 2)
          (2 - (-1 + half (3 * τ - 1)) / 2)
        refine apart_of_diff' 0 1 (d' := half (3 * τ - 1)) e2 (by ring) ?_ (by linarith) ?_ n2
          (half_ne_zero _)
        · rw [Complex.re_ofReal_mul, Complex.im_ofReal_mul]; linarith
        · rw [Complex.re_ofReal_mul, Complex.im_ofReal_mul]; linarith
    · have c0 : half (3 * τ - 2) = half (3 * τ) := by
        rw [show 3 * τ - 2 = 3 * τ - 1 - 1 by ring, half_sub_one, half_sub_one, neg_neg]
      have c1 := half_re_mem (3 * τ)
      have c2 := half_re_neg (x := τ) (by linarith) (by linarith [hτ.2])
      rw [ramp_of_one_le h3, ramp_of_one_le (by linarith : 1 ≤ 3 * τ - 1),
        ramp_of_mem (by linarith : 0 ≤ 3 * τ - 2) (by linarith [hτ.2]), half_one, c0]
      refine pairs_outer ?_ ?_ ?_ hr (re_bounds (u := 4) (l := 0) (by simp) (by simp)
        ⟨by simp; linarith, by simp; linarith⟩ ⟨by simp; linarith, by simp; linarith⟩
        ⟨by simp; norm_num, by simp; norm_num⟩)
      · show Apart (half τ) 0 (2 + (-1 + half (3 * τ)) / 2) (2 + (-1 - half (3 * τ)) / 2)
        refine apart_of_diff (-(half (2 * τ)).re) (-(half (2 * τ)).im) (d' := half (3 * τ)) e0
          (by ring) ?_ ?_
        · linarith [half_double τ]
        · linarith [half_triple τ]
      · show Apart 0 (-half τ) (2 + (-1 - half (3 * τ)) / 2) (2 - (-1 + -1) / 2)
        refine apart_of_diff (-1) 0 e1 rfl (by linarith) ?_
        simp; linarith
      · show Apart (half τ) (-half τ) (2 + (-1 + half (3 * τ)) / 2) (2 - (-1 + -1) / 2)
        refine apart_of_diff (-1) 0 e2 rfl ?_ ?_
        · rw [Complex.re_ofReal_mul, Complex.im_ofReal_mul]; linarith
        · simp; linarith

private theorem apart_five_four {k : ℕ} (h : k % 5 = 4) {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    ∀ i j, i ≠ j →
      Apart (rootMotion k τ i) (rootMotion k τ j) (word5 k τ i) (word5 k τ j) := by
  have b := half_re_mem (-τ)
  have b1 := half_re_mem (-ramp (2 * τ))
  have b2 := half_re_mem (-ramp (2 * τ - 1))
  have n0 := half_ne_zero (-τ)
  have q0 := half_sq (-τ)
  have q1 := half_double (-τ)
  have key : ∀ {z w z' w' : ℂ} (x : ℝ), (x = ramp (2 * τ) ∨ x = ramp (2 * τ - 1)) →
      z - w = half (-τ) → z' - w' = half (-x) → Apart z w z' w' := by
    intro z w z' w' x hx hd hd'
    rcases le_total τ (1 / 2) with h3 | h3
    · have c1 := half_re_nonneg (x := -τ) (by linarith) (by linarith [hτ.1])
      rcases hx with rfl | rfl
      · rw [ramp_of_mem (by linarith [hτ.1] : 0 ≤ 2 * τ) (by linarith),
          show -(2 * τ) = 2 * -τ by ring] at hd'
        exact apart_of_diff' (half (-τ)).re (half (-τ)).im hd hd' (by nlinarith) (by nlinarith)
          (by nlinarith) n0 (half_ne_zero _)
      · rw [ramp_of_nonpos (by linarith : 2 * τ - 1 ≤ 0), neg_zero, half_zero] at hd'
        exact apart_of_diff' 1 0 hd hd' (by linarith) (by simp) (by simp; linarith) n0 one_ne_zero
    · have c1 := half_neg_re_nonpos h3 hτ.2
      rcases hx with rfl | rfl
      · rw [ramp_of_one_le (by linarith : 1 ≤ 2 * τ), half_neg_one] at hd'
        exact apart_of_diff' (-1) 0 hd hd' (by linarith) (by simp) (by simp; linarith) n0
          (by norm_num)
      · have c2 := half_sub_one (-(2 * τ - 1))
        rw [show -(2 * τ - 1) - 1 = 2 * -τ by ring] at c2
        rw [ramp_of_mem (by linarith : 0 ≤ 2 * τ - 1) (by linarith [hτ.2])] at hd'
        have c3 : half (-(2 * τ - 1)) = -half (2 * -τ) := by rw [c2, neg_neg]
        refine apart_of_diff' (half (-τ)).re (half (-τ)).im hd hd' (by nlinarith) ?_ ?_ n0
          (half_ne_zero _) <;> rw [c3, Complex.neg_re, Complex.neg_im] <;> nlinarith
  rw [word5, ite_eq_left h, rootMotion, rootA_four h, rootB_four h]
  refine pairs_five (P := fun i j => Apart (_ : ℂ) _ _ _) (fun i j h => h.symm) ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_
  · exact apart_of_re (by simp; linarith) (by simp; linarith)
  · exact apart_of_re (by simp; linarith) (by simp; linarith)
  · exact apart_of_re (by simp; linarith) (by simp; linarith)
  · exact apart_of_re (by simp; linarith) (by simp; linarith)
  · exact key _ (Or.inr rfl) (by simp) (by simp)
  · exact apart_of_re (by simp; linarith) (by simp; linarith)
  · exact apart_of_re (by simp; linarith) (by simp; linarith)
  · exact apart_of_re (by simp; linarith) (by simp; linarith)
  · exact key _ (Or.inl rfl) (by simp; ring) (by simp)
  · exact apart_of_re (by simp; linarith) (by simp; linarith)

/-- For `N ≥ 1` a homeomorphism of the 3-sphere takes the link of the motion `0, ± a, ± b` to the
closure of `((s₂ s₃ s₂)⁴ s₁⁻¹ s₄⁻¹)ᴺ`. -/
theorem exists_homeomorph_fiveWord {N : ℕ} (hN : 1 ≤ N) : ∃ Φ : S3 ≃ₜ S3,
    Φ '' pieceLink (5 * N) (clock3 N) rootMotion = closedBraid (fiveWord N) := by
  rw [closedBraid_fiveWord hN]
  refine exists_homeomorph_pieceLink (isClock_clock3 hN) (isClock_clock5 hN)
    (isMotionPair_five _) fun k _ τ hτ s hs i j hij => ?_
  by_cases h : k % 5 = 4
  · exact apart_five_four h hτ i j hij s hs
  · exact apart_five_ne h hτ i j hij s hs

end StableKnotVolume.Motion
