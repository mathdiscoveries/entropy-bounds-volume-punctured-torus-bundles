/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EntropyBoundsVolumePuncturedTorusBundles.Constants
public import EntropyBoundsVolumePuncturedTorusBundles.TorusCovers
public import EntropyBoundsVolumePuncturedTorusBundles.TraceInvariant
public import EntropyBoundsVolumePuncturedTorusBundles.WordVolume

/-!
# Part (A): volume and entropy of once-punctured torus bundles

The sharp bound `vol M_A ≤ c₀ log λ(A)` for `|trace A| ≥ 3`, and its equality cases, from the five
published theorems that the compared theorems assume for part (A).
-/

@[expose] public section

noncomputable section

namespace StableKnotVolume

local notation "SL2Z" => Matrix.SpecialLinearGroup (Fin 2) ℤ

/-! ## The stretch factor and the trace -/

/-- A number `x > 1` is determined by `x + x⁻¹`. -/
theorem eq_of_add_inv_eq {x y : ℝ} (hx : 1 < x) (hy : 1 < y) (h : x + x⁻¹ = y + y⁻¹) : x = y := by
  have hx0 : x ≠ 0 := by positivity
  have hy0 : y ≠ 0 := by positivity
  have h1 : (x - y) * (x * y - 1) = 0 := by
    field_simp at h
    linear_combination h
  rcases mul_eq_zero.mp h1 with h2 | h2
  · linarith
  · nlinarith

/-- Two matrices in `SL(2, ℤ)` with the same `|trace| ≥ 3` have the same stretch factor. -/
theorem stretch_congr {A B : SL2Z} (hA : 3 ≤ |A.1.trace|) (h : |A.1.trace| = |B.1.trace|) :
    stretch A = stretch B := by
  obtain ⟨h1, h2⟩ := stretch_spec A hA
  obtain ⟨h3, h4⟩ := stretch_spec B (h ▸ hA)
  refine eq_of_add_inv_eq h1 h3 ?_
  rw [h2, h4]
  exact_mod_cast h

theorem trace_neg_SL (A : SL2Z) : (-A).1.trace = -A.1.trace := by
  rw [Matrix.SpecialLinearGroup.coe_neg, Matrix.trace_neg]

theorem abs_trace_neg_SL (A : SL2Z) : |(-A).1.trace| = |A.1.trace| := by
  rw [trace_neg_SL, abs_neg]

theorem stretch_neg {A : SL2Z} (hA : 3 ≤ |A.1.trace|) : stretch (-A) = stretch A :=
  (stretch_congr hA (abs_trace_neg_SL A).symm).symm

theorem trace_eq_of_isConj {A B : SL2Z} (h : IsConj A B) : A.1.trace = B.1.trace := by
  obtain ⟨c, rfl⟩ := isConj_iff.mp h
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.trace_mul_comm,
    ← Matrix.SpecialLinearGroup.coe_mul, ← mul_assoc, inv_mul_cancel, one_mul]

theorem trace_eq_of_gl {A B : Matrix (Fin 2) (Fin 2) ℤ} (P : GL (Fin 2) ℤ)
    (h : P.1 * A * (P⁻¹).1 = B) : A.trace = B.trace := by
  rw [← h, Matrix.trace_mul_comm, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one,
    one_mul]

/-- Conjugate matrices in `SL(2, ℤ)` are conjugate by an element of `GL(2, ℤ)`. -/
theorem exists_gl_of_isConj {A B : SL2Z} (h : IsConj A B) :
    ∃ P : GL (Fin 2) ℤ, P.1 * A.1 * (P⁻¹).1 = B.1 := by
  obtain ⟨c, rfl⟩ := isConj_iff.mp h
  have h1 : c.1 * c⁻¹.1 = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
  have h2 : c⁻¹.1 * c.1 = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
  exact ⟨⟨c.1, c⁻¹.1, h1, h2⟩, by
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]; rfl⟩

/-! ## Powers of `L R` -/

theorem coe_LR : (matL * matR).1 = !![1, 1; 1, 2] := by decide

/-- The traces of three consecutive powers of `L R` satisfy a linear recursion. -/
theorem trace_LR_pow_add_two (k : ℕ) : ((matL * matR) ^ (k + 2)).1.trace =
    3 * ((matL * matR) ^ (k + 1)).1.trace - ((matL * matR) ^ k).1.trace := by
  rw [pow_succ, pow_succ]
  generalize (matL * matR) ^ k = M
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, coe_LR]
  simp [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  ring

theorem trace_LR_pow (k : ℕ) :
    ((((matL * matR) ^ k).1.trace : ℤ) : ℝ) =
      (Real.goldenRatio ^ 2) ^ k + ((Real.goldenRatio ^ 2) ^ k)⁻¹ := by
  have h0 : Real.goldenRatio ≠ 0 := Real.goldenRatio_ne_zero
  have hg : (Real.goldenRatio ^ 2) + (Real.goldenRatio ^ 2)⁻¹ = 3 := by
    have h := Real.goldenRatio_sq
    have h1 : (Real.goldenRatio ^ 2)⁻¹ = 3 - Real.goldenRatio ^ 2 :=
      inv_eq_of_mul_eq_one_right (by rw [h]; linear_combination -h)
    rw [h1]; ring
  set x := Real.goldenRatio ^ 2 with hx
  have hx0 : x ≠ 0 := by positivity
  induction k using Nat.twoStepInduction with
  | zero => simp; norm_num
  | one =>
    rw [pow_one, pow_one, hg]
    have : (matL * matR).1.trace = 3 := by decide
    rw [this]; norm_num
  | more k h1 h2 =>
    rw [trace_LR_pow_add_two k]
    push_cast
    rw [h1, h2, ← hg]
    field_simp
    ring

theorem three_le_trace_LR_pow {k : ℕ} (hk : 1 ≤ k) : 3 ≤ ((matL * matR) ^ k).1.trace := by
  have h : ∀ k : ℕ, 3 ≤ ((matL * matR) ^ (k + 1)).1.trace ∧
      ((matL * matR) ^ (k + 1)).1 0 0 ≥ 1 ∧ ((matL * matR) ^ (k + 1)).1 0 1 ≥ 1 ∧
      ((matL * matR) ^ (k + 1)).1 1 0 ≥ 1 ∧ ((matL * matR) ^ (k + 1)).1 1 1 ≥ 2 := by
    intro k
    induction k with
    | zero => decide
    | succ k ih =>
      rw [pow_succ]
      generalize (matL * matR) ^ (k + 1) = M at ih
      rw [Matrix.SpecialLinearGroup.coe_mul, coe_LR]
      simp [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two] at ih ⊢
      omega
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  exact (h j).1

/-- `λ ((L R)^k) = g^{2 k}` for `k ≥ 1`, where `g` is the golden ratio. -/
theorem stretch_LR_pow {k : ℕ} (hk : 1 ≤ k) :
    stretch ((matL * matR) ^ k) = (Real.goldenRatio ^ 2) ^ k := by
  have h3 := three_le_trace_LR_pow hk
  have h4 : 3 ≤ |((matL * matR) ^ k).1.trace| := h3.trans (le_abs_self _)
  obtain ⟨h1, h2⟩ := stretch_spec _ h4
  refine eq_of_add_inv_eq h1 ?_ ?_
  · exact one_lt_pow₀ (one_lt_pow₀ Real.one_lt_goldenRatio two_ne_zero) (by omega)
  · rw [h2, ← trace_LR_pow, abs_of_nonneg]
    exact_mod_cast (by omega : (0 : ℤ) ≤ _)

theorem log_goldenRatio_pos : 0 < Real.log Real.goldenRatio :=
  Real.log_pos Real.one_lt_goldenRatio

theorem c0_mul_log_goldenRatio : c0 * Real.log Real.goldenRatio = vTet :=
  div_mul_cancel₀ _ log_goldenRatio_pos.ne'

theorem c0_mul_log_stretch_LR_pow {k : ℕ} (hk : 1 ≤ k) :
    c0 * Real.log (stretch ((matL * matR) ^ k)) = 2 * k * vTet := by
  rw [stretch_LR_pow hk, Real.log_pow, Real.log_pow, ← c0_mul_log_goldenRatio]
  push_cast; ring

/-! ## The bound for one bundle -/

/-- Given Milnor's formula and Guéritaud's theorem on the layered triangulation, the bundle of a
matrix `A` of trace at least `3` has a volume `v` with `v ≤ c₀ log λ(A) - 1 / 100`, or
`v ≤ c₀ log λ(A)` and `A` is conjugate to `(L R)^k` for some `k ≥ 1`. -/
theorem exists_volume_of_three_le_trace (milnor : MilnorIdealVolume)
    (tri : GueritaudTriangulation) {A : SL2Z} (hA : 3 ≤ A.1.trace) :
    ∃ v, HasHypVolume (MappingTorus A) v ∧
      (v ≤ c0 * Real.log (stretch A) - 1 / 100 ∨
      v ≤ c0 * Real.log (stretch A) ∧ ∃ k : ℕ, 1 ≤ k ∧ IsConj A ((matL * matR) ^ k)) := by
  obtain ⟨W, h1, h2, h3⟩ := exists_isConj_wordMat A hA
  obtain ⟨v, hv, h⟩ := wordMat_volume milnor tri W h1 h2
  obtain ⟨P, hP⟩ := exists_gl_of_isConj h3.symm
  obtain ⟨e, -⟩ := mappingTorus_homeomorph_of_conj P hP
  have hs : stretch (wordMat W) = stretch A :=
    (stretch_congr (hA.trans (le_abs_self _)) (by rw [trace_eq_of_isConj h3])).symm
  rw [hs] at h
  refine ⟨v, hasHypVolume_of_homeomorph e hv, ?_⟩
  rcases h with h | ⟨h, k, hk, hc⟩
  · exact Or.inl h
  · exact Or.inr ⟨h, k, hk, h3.trans hc⟩

/-- Given Milnor's formula and the theorems of Guéritaud and Futer, the bundle of `(L R)^k` has the
volume `2 k v_tet` for `k ≥ 1`. -/
theorem volume_LR_pow (milnor : MilnorIdealVolume) (tri : GueritaudTriangulation)
    (futer : FuterVolumeBounds) {k : ℕ} (hk : 1 ≤ k) :
    HasHypVolume (MappingTorus ((matL * matR) ^ k)) (2 * k * vTet) := by
  obtain ⟨v, hv, h⟩ := exists_volume_of_three_le_trace milnor tri (three_le_trace_LR_pow hk)
  rw [c0_mul_log_stretch_LR_pow hk] at h
  have hc : IsConj ((matL * matR) ^ k) ((matR * matL) ^ k) := by
    refine isConj_iff.mpr ⟨matR, ?_⟩
    rw [← conj_pow]
    congr 1
    group
  obtain ⟨P, hP⟩ := exists_gl_of_isConj hc
  obtain ⟨e, -⟩ := mappingTorus_homeomorph_of_conj P hP
  have h2 : (List.ofFn fun _ : Fin k => matR ^ 1 * matL ^ 1).prod = (matR * matL) ^ k := by
    rw [List.ofFn_const, List.prod_replicate, pow_one, pow_one]
  have h3 := futer k (fun _ => 1) (fun _ => 1) hk (fun _ => ⟨le_rfl, le_rfl⟩) v
    (by rw [h2]; exact hasHypVolume_of_homeomorph e hv)
  have : v = 2 * k * vTet := by
    rcases h with h | ⟨h, -⟩ <;> linarith [h3.1]
  exact this ▸ hv

/-- Given the five cited theorems of part (A), for `|trace A| ≥ 3` the bundles `M_A` and `M_{-A}`
have the same volume `v`, and either `v ≤ c₀ log λ(A) - 1 / 100`, or `v = c₀ log λ(A)` and `A`
or `-A` is conjugate to `(L R)^k` with `k ≥ 1`. -/
theorem exists_volume (mp : MostowPrasadRigidity) (milnor : MilnorIdealVolume)
    (tri : GueritaudTriangulation) (hyp : GueritaudHyperbolicity) (futer : FuterVolumeBounds)
    {A : SL2Z} (hA : 3 ≤ |A.1.trace|) :
    ∃ v, HasHypVolume (MappingTorus A) v ∧ HasHypVolume (MappingTorus (-A)) v ∧
      (v ≤ c0 * Real.log (stretch A) - 1 / 100 ∨ v = c0 * Real.log (stretch A) ∧
        ∃ (B : SL2Z) (k : ℕ), (B = A ∨ B = -A) ∧ 1 ≤ k ∧ IsConj B ((matL * matR) ^ k)) := by
  have main : ∀ {A : SL2Z}, 3 ≤ A.1.trace →
      ∃ v, HasHypVolume (MappingTorus A) v ∧ HasHypVolume (MappingTorus (-A)) v ∧
      (v ≤ c0 * Real.log (stretch A) - 1 / 100 ∨ v = c0 * Real.log (stretch A) ∧
        ∃ (B : SL2Z) (k : ℕ), (B = A ∨ B = -A) ∧ 1 ≤ k ∧ IsConj B ((matL * matR) ^ k)) := by
    intro A hA
    have hA' : 3 ≤ |A.1.trace| := hA.trans (le_abs_self _)
    obtain ⟨v, hv, h⟩ := exists_volume_of_three_le_trace milnor tri hA
    obtain ⟨w, hw⟩ := hyp (-A) (by rw [abs_trace_neg_SL]; omega)
    have hvw := volume_neg mp hv hw
    refine ⟨v, hv, hvw ▸ hw, ?_⟩
    rcases h with h | ⟨-, k, hk, hc⟩
    · exact Or.inl h
    · refine Or.inr ⟨?_, A, k, Or.inl rfl, hk, hc⟩
      obtain ⟨P, hP⟩ := exists_gl_of_isConj hc
      obtain ⟨e, -⟩ := mappingTorus_homeomorph_of_conj P hP
      have h1 := HasHypVolume.unique mp (hasHypVolume_of_homeomorph e hv)
        (volume_LR_pow milnor tri futer hk)
      have h2 : stretch A = stretch ((matL * matR) ^ k) :=
        stretch_congr hA' (by rw [trace_eq_of_isConj hc])
      rw [h1, ← c0_mul_log_stretch_LR_pow hk, h2]
  rcases le_abs.mp hA with h | h
  · exact main h
  · obtain ⟨v, h1, h2, h3⟩ := main (A := -A) (by rw [trace_neg_SL]; exact h)
    rw [neg_neg] at h2
    rw [stretch_neg hA] at h3
    refine ⟨v, h2, h1, h3.imp id fun ⟨h4, B, k, h5, h6⟩ => ⟨h4, B, k, ?_, h6⟩⟩
    rw [neg_neg] at h5
    exact h5.symm

/-- Let `|trace A| ≥ 3`, and let `M_A` and `M_{-A}` have the volume `v`. If one of them is
homeomorphic to the bundle of `(L R)^k` with `k ≥ 1`, then `v = c₀ log λ(A)`, given the four cited
theorems among the hypotheses. -/
theorem volume_eq_of_homeomorph (mp : MostowPrasadRigidity) (milnor : MilnorIdealVolume)
    (tri : GueritaudTriangulation) (futer : FuterVolumeBounds) {A B : SL2Z}
    (hA : 3 ≤ |A.1.trace|) {v : ℝ} (h1 : HasHypVolume (MappingTorus A) v)
    (h2 : HasHypVolume (MappingTorus (-A)) v) {k : ℕ} (hB : B = A ∨ B = -A) (hk : 1 ≤ k)
    (e : MappingTorus B ≃ₜ MappingTorus ((matL * matR) ^ k)) :
    v = c0 * Real.log (stretch A) := by
  have h3 : HasHypVolume (MappingTorus B) v := by rcases hB with rfl | rfl <;> assumption
  have h4 : |B.1.trace| = |A.1.trace| := by
    rcases hB with rfl | rfl
    · rfl
    · exact abs_trace_neg_SL A
  have h5 : stretch B = stretch A := stretch_congr (h4 ▸ hA) h4
  rw [← h5, stretch_eq_of_homeomorph (h4 ▸ hA)
    ((three_le_trace_LR_pow hk).trans (le_abs_self _)) e, c0_mul_log_stretch_LR_pow hk]
  exact HasHypVolume.unique mp (hasHypVolume_of_homeomorph e h3) (volume_LR_pow milnor tri futer hk)

end StableKnotVolume
