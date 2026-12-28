/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EntropyBoundsVolumePuncturedTorusBundles.Stretch
public import Mathlib.Algebra.Group.Conj

/-!
# Positive words in `L` and `R`

Every matrix of `SL(2, ℤ)` with trace at least `3` is conjugate to a product of a word in `R` and
`L` that contains both letters, and every such product has trace at least `3` and an eigenvector
with positive coordinates for its stretch factor.
-/

@[expose] public section

noncomputable section

namespace StableKnotVolume

/-- The matrix of a letter: `R` for `true` and `L` for `false`. -/
def letterMat (b : Bool) : Matrix.SpecialLinearGroup (Fin 2) ℤ := if b then matR else matL

theorem wordMat_nil : wordMat [] = 1 := rfl

theorem wordMat_cons (b : Bool) (W : List Bool) : wordMat (b :: W) = letterMat b * wordMat W := by
  simp [wordMat, letterMat]

theorem wordMat_append (V W : List Bool) : wordMat (V ++ W) = wordMat V * wordMat W := by
  simp [wordMat]

theorem wordMat_singleton (b : Bool) : wordMat [b] = letterMat b := by
  simp [wordMat, letterMat]

theorem coe_letterMat_true : (letterMat true).1 = !![1, 1; 0, 1] := rfl

theorem coe_letterMat_false : (letterMat false).1 = !![1, 0; 1, 1] := rfl

private lemma sl_mul (A B : Matrix.SpecialLinearGroup (Fin 2) ℤ) (i j : Fin 2) :
    (A * B).1 i j = A.1 i 0 * B.1 0 j + A.1 i 1 * B.1 1 j := by
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]

private lemma sl_det (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    A.1 0 0 * A.1 1 1 - A.1 0 1 * A.1 1 0 = 1 := by
  rw [← Matrix.det_fin_two]; exact A.2

/-- In the product of a word in `R` and `L` the diagonal entries are at least `1` and the others at
least `0`. The upper right one is positive if `R` occurs, and the lower left one if `L` occurs. -/
theorem wordMat_entries (W : List Bool) :
    1 ≤ (wordMat W).1 0 0 ∧ 1 ≤ (wordMat W).1 1 1 ∧ 0 ≤ (wordMat W).1 0 1 ∧
      0 ≤ (wordMat W).1 1 0 ∧ (true ∈ W → 1 ≤ (wordMat W).1 0 1) ∧
      (false ∈ W → 1 ≤ (wordMat W).1 1 0) := by
  induction W with
  | nil => simp [wordMat_nil]
  | cons b W ih =>
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih
    rw [wordMat_cons]
    simp only [sl_mul]
    cases b
    · simp only [coe_letterMat_false]
      simp
      refine ⟨h1, by omega, h3, by omega, h5, by omega⟩
    · simp only [coe_letterMat_true]
      simp
      refine ⟨by omega, h2, by omega, h4, by omega, h6⟩

/-- The product of a word in `R` and `L` that contains both letters has trace at least `3`. -/
theorem three_le_trace_wordMat {W : List Bool} (h1 : true ∈ W) (h2 : false ∈ W) :
    3 ≤ (wordMat W).1.trace := by
  obtain ⟨ha, hd, -, -, hb, hc⟩ := wordMat_entries W
  have := sl_det (wordMat W)
  rw [Matrix.trace_fin_two]
  nlinarith [mul_le_mul (hb h1) (hc h2) zero_le_one (zero_le_one.trans (hb h1))]

/-- A matrix of determinant `1` with nonnegative integer entries is the product of a word in `R`
and `L`. -/
theorem exists_wordMat_eq (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) (h : ∀ i j, 0 ≤ A.1 i j) :
    ∃ W : List Bool, A = wordMat W := by
  induction hn : (A.1 0 0 + A.1 0 1 + A.1 1 0 + A.1 1 1).toNat using Nat.strong_induction_on
    generalizing A with
  | _ n ih =>
  have hdet := sl_det A
  have ha := h 0 0
  have hb := h 0 1
  have hc := h 1 0
  have hd := h 1 1
  have e1 : ∀ i j, (letterMat true)⁻¹.1 i j = (!![1, -1; 0, 1] : Matrix _ _ ℤ) i j := fun i j => by
    fin_cases i <;> fin_cases j <;> decide
  have e2 : ∀ i j, (letterMat false)⁻¹.1 i j = (!![1, 0; -1, 1] : Matrix _ _ ℤ) i j := fun i j => by
    fin_cases i <;> fin_cases j <;> decide
  have step : ∀ b : Bool, (∀ i j, 0 ≤ ((letterMat b)⁻¹ * A).1 i j) →
      ((letterMat b)⁻¹ * A).1 0 0 + ((letterMat b)⁻¹ * A).1 0 1 + ((letterMat b)⁻¹ * A).1 1 0 +
        ((letterMat b)⁻¹ * A).1 1 1 < A.1 0 0 + A.1 0 1 + A.1 1 0 + A.1 1 1 →
      ∃ W : List Bool, A = wordMat W := by
    intro b h1 h2
    have h3 := h1 0 0
    have h4 := h1 0 1
    have h5 := h1 1 0
    have h6 := h1 1 1
    obtain ⟨W, hW⟩ := ih _ (by omega) _ h1 rfl
    exact ⟨b :: W, by rw [wordMat_cons, ← hW, mul_inv_cancel_left]⟩
  by_cases h1 : A.1 1 0 ≤ A.1 0 0 ∧ A.1 1 1 ≤ A.1 0 1
  · apply step true
    · intro i j
      rw [sl_mul, e1, e1]
      fin_cases i <;> fin_cases j <;> simp <;> omega
    · simp only [sl_mul, e1]
      simp
      by_contra h2
      have h3 : A.1 1 0 = 0 := by omega
      have h4 : A.1 1 1 = 0 := by omega
      simp [h3, h4] at hdet
  by_cases h2 : A.1 0 0 ≤ A.1 1 0 ∧ A.1 0 1 ≤ A.1 1 1
  · apply step false
    · intro i j
      rw [sl_mul, e2, e2]
      fin_cases i <;> fin_cases j <;> simp <;> omega
    · simp only [sl_mul, e2]
      simp
      by_contra h2
      have h3 : A.1 0 0 = 0 := by omega
      have h4 : A.1 0 1 = 0 := by omega
      simp [h3, h4] at hdet
  have h3 : A.1 1 0 < A.1 0 0 ∧ A.1 0 1 < A.1 1 1 := by
    by_contra h3
    have h4 : A.1 0 0 ≤ A.1 1 0 ∧ A.1 1 1 ≤ A.1 0 1 := by omega
    nlinarith [mul_le_mul h4.1 h4.2 hd hc]
  have h5 : A.1 1 0 = 0 ∧ A.1 0 1 = 0 := by constructor <;> nlinarith
  have h6 : A.1 0 0 = 1 ∧ A.1 1 1 = 1 := by
    rw [h5.1, h5.2] at hdet
    constructor <;> nlinarith
  refine ⟨[], Matrix.SpecialLinearGroup.ext _ _ fun i j => ?_⟩
  rw [wordMat_nil]
  fin_cases i <;> fin_cases j <;> simp [h5, h6]

private lemma exists_smaller {x c : ℤ} (hc : c ≠ 0) (h : |c| < |x|) :
    |x + 2 * c| < |x| ∨ |x - 2 * c| < |x| := by
  rcases abs_cases x with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rcases abs_cases c with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
    rw [h1, h2] at h <;> rw [h1] <;> simp only [abs_lt] <;> omega

/-- A matrix of `SL(2, ℤ)` with trace at least `3` is conjugate to one with positive entries. -/
theorem exists_isConj_pos (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) (h : 3 ≤ A.1.trace) :
    ∃ B : Matrix.SpecialLinearGroup (Fin 2) ℤ, IsConj A B ∧ ∀ i j, 0 < B.1 i j := by
  induction hn : (|A.1 0 0 - A.1 1 1|).toNat using Nat.strong_induction_on generalizing A with
  | _ n ih =>
  have hdet := sl_det A
  rw [Matrix.trace_fin_two] at h
  have hb : A.1 0 1 ≠ 0 := by
    intro h0
    simp only [h0, zero_mul, sub_zero] at hdet
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.1 hdet with h1 | h1 <;> omega
  have hc : A.1 1 0 ≠ 0 := by
    intro h0
    simp only [h0, mul_zero, sub_zero] at hdet
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.1 hdet with h1 | h1 <;> omega
  have e1 : ∀ i j, (matR)⁻¹.1 i j = (!![1, -1; 0, 1] : Matrix _ _ ℤ) i j := fun i j => by
    fin_cases i <;> fin_cases j <;> decide
  have e2 : ∀ i j, (matL)⁻¹.1 i j = (!![1, 0; -1, 1] : Matrix _ _ ℤ) i j := fun i j => by
    fin_cases i <;> fin_cases j <;> decide
  have e3 : ∀ i j, (matR).1 i j = (!![1, 1; 0, 1] : Matrix _ _ ℤ) i j := fun i j => by
    fin_cases i <;> fin_cases j <;> decide
  have e4 : ∀ i j, (matL).1 i j = (!![1, 0; 1, 1] : Matrix _ _ ℤ) i j := fun i j => by
    fin_cases i <;> fin_cases j <;> decide
  have step : ∀ g : Matrix.SpecialLinearGroup (Fin 2) ℤ,
      (g * A * g⁻¹).1 0 0 + (g * A * g⁻¹).1 1 1 = A.1 0 0 + A.1 1 1 →
      |(g * A * g⁻¹).1 0 0 - (g * A * g⁻¹).1 1 1| < |A.1 0 0 - A.1 1 1| →
      ∃ B : Matrix.SpecialLinearGroup (Fin 2) ℤ, IsConj A B ∧ ∀ i j, 0 < B.1 i j := by
    intro g h1 h2
    have h3 := abs_nonneg ((g * A * g⁻¹).1 0 0 - (g * A * g⁻¹).1 1 1)
    obtain ⟨B, hB, hB2⟩ := ih _ (by omega) (g * A * g⁻¹) (by rw [Matrix.trace_fin_two]; omega) rfl
    exact ⟨B, (isConj_iff.2 ⟨g, rfl⟩).trans hB, hB2⟩
  by_cases h1 : |A.1 1 0| < |A.1 0 0 - A.1 1 1|
  · rcases exists_smaller hc h1 with h2 | h2
    · refine step matR ?_ (lt_of_eq_of_lt (congrArg _ ?_) h2) <;> simp only [sl_mul, e1, e3] <;>
        (simp; try ring)
    · refine step matR⁻¹ ?_ (lt_of_eq_of_lt (congrArg _ ?_) h2) <;>
        simp only [sl_mul, e1, e3, inv_inv] <;> (simp; try ring)
  by_cases h2 : |A.1 0 1| < |A.1 0 0 - A.1 1 1|
  · rcases exists_smaller hb h2 with h2 | h2
    · refine step matL⁻¹ ?_ (lt_of_eq_of_lt (congrArg _ ?_) h2) <;>
        simp only [sl_mul, e2, e4, inv_inv] <;> (simp; try ring)
    · refine step matL ?_ (lt_of_eq_of_lt (congrArg _ ?_) h2) <;> simp only [sl_mul, e2, e4] <;>
        (simp; try ring)
  push Not at h1 h2
  have hbc : 0 < A.1 0 1 * A.1 1 0 := by
    by_contra h3
    have h4 : |A.1 0 1| * |A.1 1 0| = -(A.1 0 1 * A.1 1 0) := by
      rw [← abs_mul, abs_of_nonpos (by omega)]
    have h5 := mul_le_mul h2 h1 (abs_nonneg _) (abs_nonneg _)
    rw [abs_mul_abs_self, h4] at h5
    nlinarith
  have had : 0 < A.1 0 0 * A.1 1 1 := by omega
  have ha : 0 < A.1 0 0 ∧ 0 < A.1 1 1 := by
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos had with h3 | h3
    · exact h3
    · omega
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos hbc with h3 | h3
  · exact ⟨A, IsConj.refl A, fun i j => by fin_cases i <;> fin_cases j <;> simp [ha, h3]⟩
  · let g : Matrix.SpecialLinearGroup (Fin 2) ℤ := ⟨!![0, -1; 1, 0], by simp⟩
    have e5 : ∀ i j, g.1 i j = (!![0, -1; 1, 0] : Matrix _ _ ℤ) i j := fun _ _ => rfl
    have e6 : ∀ i j, g⁻¹.1 i j = (!![0, 1; -1, 0] : Matrix _ _ ℤ) i j := fun i j => by
      fin_cases i <;> fin_cases j <;> decide
    refine ⟨g * A * g⁻¹, isConj_iff.2 ⟨g, rfl⟩, fun i j => ?_⟩
    simp only [sl_mul, e5, e6]
    fin_cases i <;> fin_cases j <;> simp [ha, h3]

/-- A matrix of `SL(2, ℤ)` with trace at least `3` is conjugate in `SL(2, ℤ)` to the product of a
word in `R` and `L` that contains both letters. -/
theorem exists_isConj_wordMat (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) (h : 3 ≤ A.1.trace) :
    ∃ W : List Bool, true ∈ W ∧ false ∈ W ∧ IsConj A (wordMat W) := by
  obtain ⟨B, hB, hpos⟩ := exists_isConj_pos A h
  obtain ⟨W, rfl⟩ := exists_wordMat_eq B fun i j => (hpos i j).le
  have key : ∀ (c : Bool) (V : List Bool), c ∉ V →
      (if c then (wordMat V).1 0 1 else (wordMat V).1 1 0) = 0 := by
    intro c V
    induction V with
    | nil => cases c <;> simp [wordMat_nil]
    | cons b V ih =>
      intro hc
      rw [List.mem_cons, not_or] at hc
      have := ih hc.2
      rw [wordMat_cons]
      simp only [sl_mul]
      cases c <;> cases b <;> simp only [coe_letterMat_true, coe_letterMat_false] <;>
        simp at hc this ⊢ <;> exact this
  refine ⟨W, ?_, ?_, hB⟩
  · by_contra h1
    exact absurd (key true W h1) (hpos 0 1).ne'
  · by_contra h1
    exact absurd (key false W h1) (hpos 1 0).ne'

/-- The product `φ` of a word that contains both letters has an eigenvector `(x, y)` with positive
coordinates for the eigenvalue `λ(φ)`. -/
theorem exists_pos_eigenvector {W : List Bool} (h1 : true ∈ W) (h2 : false ∈ W) :
    ∃ x y : ℝ, 0 < x ∧ 0 < y ∧
      (wordMat W).1 0 0 * x + (wordMat W).1 0 1 * y = stretch (wordMat W) * x ∧
      (wordMat W).1 1 0 * x + (wordMat W).1 1 1 * y = stretch (wordMat W) * y := by
  have ht := three_le_trace_wordMat h1 h2
  obtain ⟨hl, hs⟩ := stretch_spec (wordMat W) (ht.trans (le_abs_self _))
  obtain ⟨ha, hd, -, -, hb, hc⟩ := wordMat_entries W
  have hb := hb h1
  have hc := hc h2
  have hdet := sl_det (wordMat W)
  rw [abs_of_nonneg (by exact_mod_cast (by omega : 0 ≤ (wordMat W).1.trace)),
    Matrix.trace_fin_two] at hs
  revert hl hs
  generalize stretch (wordMat W) = l
  intro hl hs
  have ha' : (1 : ℝ) ≤ (wordMat W).1 0 0 := by exact_mod_cast ha
  have hb' : (1 : ℝ) ≤ (wordMat W).1 0 1 := by exact_mod_cast hb
  have hc' : (1 : ℝ) ≤ (wordMat W).1 1 0 := by exact_mod_cast hc
  have hdet' : ((wordMat W).1 0 0 : ℝ) * (wordMat W).1 1 1 -
    (wordMat W).1 0 1 * (wordMat W).1 1 0 = 1 := by exact_mod_cast hdet
  push_cast at hs
  revert hs ha' hb' hc' hdet'
  generalize ((wordMat W).1 0 0 : ℝ) = a
  generalize ((wordMat W).1 0 1 : ℝ) = b
  generalize ((wordMat W).1 1 0 : ℝ) = c
  generalize ((wordMat W).1 1 1 : ℝ) = d
  intro ha hb hc hdet hs
  have hq : l * l + 1 = (a + d) * l := by
    rw [← hs]; field_simp
  have h5 : (l - a) * (l - d) = b * c := by linarith
  have h6 : l⁻¹ < l := (inv_lt_one_of_one_lt₀ hl).trans hl
  have h7 : a < l := by
    by_contra h8
    nlinarith [mul_pos (lt_of_lt_of_le one_pos hb) (lt_of_lt_of_le one_pos hc)]
  exact ⟨b, l - a, by linarith, by linarith, by ring, by linarith⟩

end StableKnotVolume
