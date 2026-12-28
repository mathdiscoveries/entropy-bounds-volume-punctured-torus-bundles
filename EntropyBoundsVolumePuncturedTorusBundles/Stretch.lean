/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EntropyBoundsVolumePuncturedTorusBundles.Common
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# The stretch factor of a matrix

For `A ∈ SL(2, ℤ)` with `|trace A| ≥ 3` the stretch factor `λ` is the root `λ > 1` of
`λ + λ⁻¹ = |trace A|`.
-/

@[expose] public section

noncomputable section

namespace StableKnotVolume

private lemma det_real (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    (A.1 0 0 : ℝ) * A.1 1 1 - A.1 0 1 * A.1 1 0 = 1 := by
  have h := A.2
  rw [Matrix.det_fin_two] at h
  exact_mod_cast h

private lemma trace_real (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    (A.1.trace : ℝ) = A.1 0 0 + A.1 1 1 := by
  rw [Matrix.trace_fin_two]; push_cast; ring

/-- A real number `μ` is an eigenvalue of `A ∈ SL(2, ℤ)` if and only if
`μ ^ 2 - trace A * μ + 1 = 0`. -/
theorem eigenvalue_iff_quadratic (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) (μ : ℝ) :
    (∃ x : Fin 2 → ℝ, x ≠ 0 ∧ (A.1.map (Int.cast : ℤ → ℝ)).mulVec x = μ • x) ↔
      μ ^ 2 - A.1.trace * μ + 1 = 0 := by
  have h : (∃ x : Fin 2 → ℝ, x ≠ 0 ∧ (A.1.map (Int.cast : ℤ → ℝ)).mulVec x = μ • x) ↔
      ∃ x : Fin 2 → ℝ, x ≠ 0 ∧
        (A.1.map (Int.cast : ℤ → ℝ) - μ • (1 : Matrix (Fin 2) (Fin 2) ℝ)).mulVec x = 0 := by
    refine exists_congr fun x => and_congr_right fun _ => ?_
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero]
  rw [h, Matrix.exists_mulVec_eq_zero_iff, Matrix.det_fin_two, trace_real]
  simp only [Matrix.sub_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  simp only [Fin.isValue, ite_true, zero_ne_one, one_ne_zero, ite_false]
  have := det_real A
  constructor <;> intro h1 <;> linarith

/-- If `|trace A| ≥ 3`, then `1 < λ(A)` and `λ(A) + λ(A)⁻¹ = |trace A|`. -/
theorem stretch_spec (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) (h : 3 ≤ |A.1.trace|) :
    1 < stretch A ∧ stretch A + (stretch A)⁻¹ = |(A.1.trace : ℝ)| := by
  have h3 : (3 : ℝ) ≤ |(A.1.trace : ℝ)| := by exact_mod_cast h
  have hq := eigenvalue_iff_quadratic A
  revert h3 hq
  generalize (A.1.trace : ℝ) = t
  intro h3 hq
  have hs0 : 0 ≤ |t| ^ 2 - 4 := by nlinarith
  have hs := Real.sq_sqrt hs0
  have hsp := Real.sqrt_nonneg (|t| ^ 2 - 4)
  set r := √(|t| ^ 2 - 4)
  have hl1 : 1 < (|t| + r) / 2 := by linarith
  have hl2 : ((|t| + r) / 2) ^ 2 - |t| * ((|t| + r) / 2) + 1 = 0 := by nlinarith
  have key : stretch A = (|t| + r) / 2 := by
    refine IsGreatest.csSup_eq ⟨?_, ?_⟩
    · rcases le_total 0 t with ht | ht
      · rw [abs_of_nonneg ht] at hl1 hl2 ⊢
        obtain ⟨x, hx, hx2⟩ := (hq ((t + r) / 2)).2 hl2
        exact ⟨_, x, hx, hx2, (abs_of_pos (by linarith)).symm⟩
      · rw [abs_of_nonpos ht] at hl1 hl2 ⊢
        obtain ⟨x, hx, hx2⟩ := (hq (-((-t + r) / 2))).2 (by linarith)
        exact ⟨_, x, hx, hx2, by rw [abs_neg, abs_of_pos (by linarith)]⟩
    · rintro _ ⟨μ, x, hx, hx2, rfl⟩
      have h1 := (hq μ).1 ⟨x, hx, hx2⟩
      by_contra hlt
      push Not at hlt
      have h2 : |μ| ^ 2 + 1 = |t| * |μ| := by
        rw [sq_abs, ← abs_mul, show t * μ = μ ^ 2 + 1 by linarith, abs_of_pos (by positivity)]
      nlinarith [mul_pos (sub_pos.2 hlt) (sub_pos.2 (hl1.trans hlt)),
        mul_pos (sub_pos.2 hl1) (sub_pos.2 hlt)]
  rw [key]
  refine ⟨hl1, ?_⟩
  have : (|t| + r) / 2 ≠ 0 := by linarith
  field_simp
  nlinarith

end StableKnotVolume
