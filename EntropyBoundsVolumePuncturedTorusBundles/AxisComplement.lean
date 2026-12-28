/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EntropyBoundsVolumePuncturedTorusBundles.BraidCover
public import EntropyBoundsVolumePuncturedTorusBundles.PillowIsotopy

/-!
# The complement of a closed 3-braid and its axis

Assume the theorem of Farb and Margalit, `FarbMargalitFourPunctures`. For a nonempty word `w` on
three strands, the complement of the closed braid together with its axis is then homeomorphic to the
bundle of four-punctured spheres of a matrix that is conjugate in `GL(2, ℤ)` to the image of the
braid under `monodromy`.
-/

@[expose] public section

noncomputable section

namespace StableKnotVolume

open Topology

/-! ## The matrix -/

/-- The matrix `diag(1, -1)`. -/
private def signMat : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; 0, -1]

private lemma signMat_mul_self : signMat * signMat = 1 := by decide

private lemma signMat_letter (a : Fin (3 - 1) × Bool) :
    signMat * (braidLetterMat a)⁻¹.1 * signMat =
      (monodromy (if a.2 then PresentedGroup.of a.1 else (PresentedGroup.of a.1)⁻¹)).1 := by
  obtain ⟨i, ε⟩ := a
  have h1 : monodromy (PresentedGroup.of ⟨0, Nat.zero_lt_two⟩) = matR := monodromy_s1
  have h2 : monodromy (PresentedGroup.of ⟨1, Nat.one_lt_two⟩) = matL⁻¹ := monodromy_s2
  have h01 : i = ⟨0, Nat.zero_lt_two⟩ ∨ i = ⟨1, Nat.one_lt_two⟩ := by
    rcases i with ⟨i, hi⟩
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases h01 with rfl | rfl <;> cases ε
  · rw [ite_eq_right Bool.false_ne_true, map_inv, h1]; decide
  · rw [ite_eq_left rfl, h1]; decide
  · rw [ite_eq_right Bool.false_ne_true, map_inv, h2]; decide
  · rw [ite_eq_left rfl, h2]; decide

/-- The inverse of the matrix `wordHomeoMat w` is conjugate by `diag(1, -1)` to the image of the
braid of `w` under `monodromy`. -/
private lemma signMat_word (w : BraidWord 3) :
    signMat * (wordHomeoMat w)⁻¹.1 * signMat = (monodromy (braidOf w)).1 := by
  induction w with
  | nil =>
    rw [wordHomeoMat, inv_one, Matrix.SpecialLinearGroup.coe_one, mul_one, signMat_mul_self,
      braidOf, List.map_nil, List.prod_nil, map_one, Matrix.SpecialLinearGroup.coe_one]
  | cons a l ih =>
    have h : braidOf (a :: l) =
        (if a.2 then PresentedGroup.of a.1 else (PresentedGroup.of a.1)⁻¹) * braidOf l := by
      rw [braidOf, List.map_cons, List.prod_cons, braidOf]
    rw [h, map_mul, Matrix.SpecialLinearGroup.coe_mul, ← signMat_letter, ← ih, wordHomeoMat,
      mul_inv_rev, Matrix.SpecialLinearGroup.coe_mul]
    calc signMat * ((braidLetterMat a)⁻¹.1 * (wordHomeoMat l)⁻¹.1) * signMat
        = signMat * (braidLetterMat a)⁻¹.1 * 1 * ((wordHomeoMat l)⁻¹.1 * signMat) := by
          simp only [mul_one, mul_assoc]
      _ = _ := by rw [← signMat_mul_self]; simp only [mul_assoc]

/-! ## The homeomorphism -/

/-- Two quotient maps with the same fibres have homeomorphic images. -/
private lemma nonempty_homeomorph_of_isQuotientMap {X Y Z : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z] {f : X → Y} {g : X → Z} (hf : IsQuotientMap f)
    (hg : IsQuotientMap g) (h : ∀ a b, f a = f b ↔ g a = g b) : Nonempty (Y ≃ₜ Z) := by
  let s := Function.surjInv hf.surjective
  let r := Function.surjInv hg.surjective
  have hs : ∀ y, f (s y) = y := Function.surjInv_eq hf.surjective
  have hr : ∀ z, g (r z) = z := Function.surjInv_eq hg.surjective
  refine ⟨{ toFun := g ∘ s, invFun := f ∘ r, left_inv := fun y => ?_, right_inv := fun z => ?_,
            continuous_toFun := ?_, continuous_invFun := ?_ }⟩
  · exact ((h _ _).2 (hr _)).trans (hs y)
  · exact ((h _ _).1 (hs _)).trans (hr z)
  · rw [hf.continuous_iff]
    exact hg.continuous.congr fun x => ((h _ _).1 (hs (f x))).symm
  · rw [hg.continuous_iff]
    exact hf.continuous.congr fun x => ((h _ _).2 (hr (g x))).symm

private lemma puncMap_zpow {F : PuncturedPlane ≃ₜ PuncturedPlane} {h : ℂ ≃ₜ ℂ}
    (hF : ∀ x, puncMap (F x) = h (puncMap x)) (k : ℤ) (x : PuncturedPlane) :
    puncMap ((F ^ k) x) = (h ^ k) (puncMap x) := by
  have h1 : ∀ x, puncMap (F⁻¹ x) = h⁻¹ (puncMap x) := fun x => by
    rw [Homeomorph.inv_apply, Homeomorph.inv_apply, h.eq_symm_apply, ← hF, F.apply_symm_apply]
  induction k generalizing x with
  | zero => rfl
  | succ n ih => rw [zpow_add_one, zpow_add_one, Homeomorph.mul_apply, Homeomorph.mul_apply, ih, hF]
  | pred n ih => rw [zpow_sub_one, zpow_sub_one, Homeomorph.mul_apply, Homeomorph.mul_apply, ih, h1]

/-- By the theorem of Farb and Margalit: for a nonempty word `w` on three strands, the complement of
the closed braid together with its axis is homeomorphic to the bundle of four-punctured spheres of a
matrix `B ∈ SL(2, ℤ)` that is conjugate in `GL(2, ℤ)` to the image of the braid under
`monodromy`. -/
theorem axisComplement_homeomorph (fm : FarbMargalitFourPunctures) (w : BraidWord 3) (hw : w ≠ []) :
    ∃ B : Matrix.SpecialLinearGroup (Fin 2) ℤ,
      Nonempty (Compl (closedBraid w ∪ braidAxis) ≃ₜ PillowBundle B) ∧
      ∃ P : GL (Fin 2) ℤ, P.1 * B.1 * (P⁻¹).1 = (monodromy (braidOf w)).1 := by
  refine ⟨(wordHomeoMat w)⁻¹, ?_, ⟨signMat, signMat, signMat_mul_self, signMat_mul_self⟩,
    signMat_word w⟩
  obtain ⟨F, hF, hF'⟩ := hasLift_wordHomeo w
  obtain ⟨g, hg, hg'⟩ := exists_quotientMap_pillowBundle fm hF
  have hmem : ∀ p, braidCover w hw p ∉ closedBraid w ∪ braidAxis := fun p => by
    have h : braidCover w hw p ∈ (closedBraid w ∪ braidAxis)ᶜ := range_braidCover w hw ▸ ⟨p, rfl⟩
    exact h
  let f : PuncturedPlane × ℝ → Compl (closedBraid w ∪ braidAxis) :=
    fun p => ⟨braidCover w hw p, hmem p⟩
  have hf : IsQuotientMap f := by
    refine ((isOpenMap_braidCover w hw).subtype_mk hmem).isQuotientMap
      ((continuous_braidCover w hw).subtype_mk hmem) fun y => ?_
    have h : y.1 ∈ Set.range (braidCover w hw) := by rw [range_braidCover]; exact y.2
    obtain ⟨p, hp⟩ := h
    exact ⟨p, Subtype.ext hp⟩
  refine nonempty_homeomorph_of_isQuotientMap hf hg fun p q => ?_
  rw [hg', Subtype.mk_eq_mk, braidCover_eq_iff]
  refine exists_congr fun k => and_congr_right fun _ => ?_
  rw [← puncMap_eq_iff, puncMap_zpow hF', eq_comm]

end StableKnotVolume
