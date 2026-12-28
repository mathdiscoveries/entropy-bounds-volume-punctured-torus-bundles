/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EntropyBoundsVolumePuncturedTorusBundles.PillowMap
public import Mathlib.Algebra.Order.Round
public import Mathlib.Topology.Order.Compact

/-!
# The punctured plane over the plane without three points

The pillow map is open. Its restriction `puncMap` to the plane without the integer points is an
open continuous map onto `ℂ` without `-1`, `1` and `3`. A homeomorphism of `ℂ` that preserves these
three points has a lift with the matrix `B` if some homeomorphism of the punctured plane covers it
and acts on the translations by `B`. Lifts can be composed and inverted.
-/

@[expose] public section

noncomputable section

namespace StableKnotVolume

open Real Topology
open scoped OnePoint

/-! ## The pillow map is open -/

private lemma isOpen_saturation {U : Set (Fin 2 → ℝ)} (hU : IsOpen U) :
    IsOpen {p' | ∃ p ∈ U, PillowEq p p'} := by
  have h : {p' | ∃ p ∈ U, PillowEq p p'} = ⋃ (x : (Fin 2 → ℤ) × ℤ) (_ : x.2 = 1 ∨ x.2 = -1),
      (fun (p' : Fin 2 → ℝ) i => (x.2 : ℝ) * (p' i - 2 * x.1 i)) ⁻¹' U := by
    ext p'
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_preimage]
    constructor
    · rintro ⟨p, hp, n, ε, hε, h⟩
      refine ⟨(n, ε), hε, ?_⟩
      convert hp using 1
      funext i
      rw [h i]
      rcases hε with rfl | rfl <;> simp
    · rintro ⟨⟨n, ε⟩, hε, h⟩
      refine ⟨_, h, n, ε, hε, fun i => ?_⟩
      rcases hε with rfl | rfl <;> simp
  rw [h]
  refine isOpen_iUnion fun x => isOpen_iUnion fun _ => hU.preimage ?_
  fun_prop

private lemma exists_pillowEq_mem_Icc (p : Fin 2 → ℝ) :
    ∃ k ∈ Set.Icc (fun _ => -1 : Fin 2 → ℝ) (fun _ => 1), PillowEq p k := by
  refine ⟨fun i => p i + 2 * (-round (p i / 2) : ℤ), ⟨fun i => ?_, fun i => ?_⟩,
    fun i => -round (p i / 2), 1, Or.inl rfl, fun i => by simp⟩
  all_goals
    have h := abs_le.1 (abs_sub_round (p i / 2))
    push_cast
    linarith [h.1, h.2]

/-- The pillow map is open. -/
theorem isOpenMap_pillowMap : IsOpenMap pillowMap := by
  intro U hU
  set V := {p' | ∃ p ∈ U, PillowEq p p'} with hV
  set K := Set.Icc (fun _ => -1 : Fin 2 → ℝ) (fun _ => 1) with hK
  have h1 : pillowMap '' U = (pillowMap '' (Vᶜ ∩ K))ᶜ := by
    ext z
    obtain ⟨p, rfl⟩ := pillowMap_surjective z
    constructor
    · rintro ⟨q, hq, h⟩ ⟨k, ⟨hk, -⟩, h'⟩
      exact hk ⟨q, hq, (pillowMap_eq_iff _ _).1 (h.trans h'.symm)⟩
    · intro h
      obtain ⟨k, hk, h2⟩ := exists_pillowEq_mem_Icc p
      by_contra hc
      refine h ⟨k, ⟨?_, hk⟩, ((pillowMap_eq_iff _ _).2 h2).symm⟩
      rintro ⟨q, hq, h3⟩
      exact hc ⟨q, hq, ((pillowMap_eq_iff _ _).2 h3).trans ((pillowMap_eq_iff _ _).2 h2).symm⟩
  rw [h1, isOpen_compl_iff]
  exact ((isCompact_Icc.inter_left (isOpen_saturation hU).isClosed_compl).image
    continuous_pillowMap).isClosed

/-! ## The integer points -/

/-- The three marked points `-1`, `1` and `3` of the plane `ℂ`. -/
def markedPoints : Set ℂ := {-1, 1, 3}

/-- The pillow map sends `(0, 0)` to `∞`. -/
theorem pillowMap_zero_zero : pillowMap ![0, 0] = ∞ := by
  simp [pillowMap, outerMap, slitMap, reflectInfty, Complex.ext_iff]

/-- The pillow map sends `(0, 1)` to `-1`. -/
theorem pillowMap_zero_one : pillowMap ![0, 1] = ((-1 : ℂ) : OnePoint ℂ) := by
  have h : ¬(0 : ℝ) ≤ cos (π * 1) := by simp
  simp only [pillowMap, innerMap, slitMap, Matrix.cons_val_zero, Matrix.cons_val_one, h, ite_false]
  congr 1
  apply Complex.ext <;> simp

/-- The pillow map sends `(1, 1)` to `1`. -/
theorem pillowMap_one_one : pillowMap ![1, 1] = ((1 : ℂ) : OnePoint ℂ) := by
  have h : ¬(0 : ℝ) ≤ cos (π * 1) := by simp
  simp only [pillowMap, innerMap, slitMap, Matrix.cons_val_zero, Matrix.cons_val_one, h, ite_false]
  congr 1
  apply Complex.ext <;> simp

/-- The pillow map sends `(1, 0)` to `3`. -/
theorem pillowMap_one_zero : pillowMap ![1, 0] = ((3 : ℂ) : OnePoint ℂ) := by
  have h : outerMap ![1, 0] = ((2 / 3 : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [outerMap, slitMap]
    norm_num
  have h1 : (0 : ℝ) ≤ cos (π * 0) := by simp
  have h2 : ((2 / 3 : ℝ) : ℂ) ≠ 0 := by norm_num
  simp only [pillowMap, h, Matrix.cons_val_zero, Matrix.cons_val_one, h1, ite_true, reflectInfty,
    h2, ite_false, Complex.conj_ofReal]
  congr 1
  push_cast
  norm_num

/-- The point `p` has integer coordinates. -/
def IsLattice (p : Fin 2 → ℝ) : Prop := ∃ n : Fin 2 → ℤ, ∀ i, p i = n i

private lemma isLattice_of_pillowEq {p p' : Fin 2 → ℝ} (h : PillowEq p p') (hp : IsLattice p) :
    IsLattice p' := by
  obtain ⟨n, ε, -, h⟩ := h
  obtain ⟨m, hm⟩ := hp
  exact ⟨fun i => ε * m i + 2 * n i, fun i => by rw [h, hm]; push_cast; ring⟩

private lemma isLattice_pair (m n : ℤ) : IsLattice ![(m : ℝ), n] :=
  ⟨![m, n], fun i => by fin_cases i <;> rfl⟩

/-- The pillow map sends exactly the integer points to `∞` and the three marked points. -/
theorem isLattice_iff (p : Fin 2 → ℝ) :
    IsLattice p ↔ pillowMap p = ∞ ∨ ∃ w ∈ markedPoints, pillowMap p = (w : OnePoint ℂ) := by
  constructor
  · rintro ⟨n, hn⟩
    have key : ∀ a b : ℤ, (∃ k, n 0 = a + 2 * k) → (∃ k, n 1 = b + 2 * k) →
        pillowMap p = pillowMap ![(a : ℝ), b] := by
      rintro a b ⟨k, hk⟩ ⟨l, hl⟩
      refine ((pillowMap_eq_iff _ _).2 ⟨![k, l], 1, Or.inl rfl, fun i => ?_⟩).symm
      fin_cases i <;> simp [hn, hk, hl]
    have hd : ∀ m : ℤ, (∃ k, m = 0 + 2 * k) ∨ ∃ k, m = 1 + 2 * k := fun m => by
      rcases Int.even_or_odd' m with ⟨k, hk | hk⟩
      · exact Or.inl ⟨k, by omega⟩
      · exact Or.inr ⟨k, by omega⟩
    rcases hd (n 0) with h0 | h0 <;> rcases hd (n 1) with h1 | h1 <;>
      have h := key _ _ h0 h1 <;> push_cast at h
    · exact Or.inl (h.trans pillowMap_zero_zero)
    · exact Or.inr ⟨-1, by simp [markedPoints], h.trans pillowMap_zero_one⟩
    · exact Or.inr ⟨3, by simp [markedPoints], h.trans pillowMap_one_zero⟩
    · exact Or.inr ⟨1, by simp [markedPoints], h.trans pillowMap_one_one⟩
  · have key : ∀ a b : ℤ, pillowMap p = pillowMap ![(a : ℝ), b] → IsLattice p := fun a b h =>
      isLattice_of_pillowEq ((pillowMap_eq_iff _ _).1 h.symm) (isLattice_pair a b)
    rintro (h | ⟨w, hw, h⟩)
    · exact key 0 0 (by push_cast; exact h.trans pillowMap_zero_zero.symm)
    · rcases hw with rfl | rfl | rfl
      · exact key 0 1 (by push_cast; exact h.trans pillowMap_zero_one.symm)
      · exact key 1 1 (by push_cast; exact h.trans pillowMap_one_one.symm)
      · exact key 1 0 (by push_cast; exact h.trans pillowMap_one_zero.symm)

/-! ## The restriction to the punctured plane -/

/-- The restriction of the pillow map to the plane without the integer points. -/
def puncMap (x : PuncturedPlane) : ℂ := (pillowMap x.1).elim 0 id

/-- The map `puncMap` is the restriction of the pillow map. -/
theorem coe_puncMap (x : PuncturedPlane) : (puncMap x : OnePoint ℂ) = pillowMap x.1 := by
  have h : pillowMap x.1 ≠ ∞ := fun h => x.2 ((isLattice_iff x.1).2 (Or.inl h))
  obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 h
  rw [puncMap, ← hw]
  rfl

/-- The map `puncMap` is continuous. -/
theorem continuous_puncMap : Continuous puncMap := by
  rw [OnePoint.isOpenEmbedding_coe.isInducing.continuous_iff]
  exact (continuous_pillowMap.comp continuous_subtype_val).congr fun x => (coe_puncMap x).symm

private lemma isOpen_not_isLattice : IsOpen {p : Fin 2 → ℝ | ¬IsLattice p} := by
  have h : {p : Fin 2 → ℝ | ¬IsLattice p} =
      pillowMap ⁻¹' (((↑) '' (markedPoints : Set ℂ) : Set (OnePoint ℂ)) ∪ {∞})ᶜ := by
    ext p
    simp only [Set.mem_ofPred_eq, isLattice_iff, Set.mem_preimage, Set.mem_compl_iff, Set.mem_union,
      Set.mem_image, Set.mem_singleton_iff, not_iff_not]
    constructor
    · rintro (h | ⟨w, hw, h⟩)
      · exact Or.inr h
      · exact Or.inl ⟨w, hw, h.symm⟩
    · rintro (⟨w, hw, h⟩ | h)
      · exact Or.inr ⟨w, hw, h.symm⟩
      · exact Or.inl h
  rw [h]
  refine IsOpen.preimage continuous_pillowMap (isOpen_compl_iff.2 ?_)
  have hf : (markedPoints : Set ℂ).Finite := by simp [markedPoints]
  exact ((hf.image _).union (Set.finite_singleton _)).isClosed

/-- The map `puncMap` is open. -/
theorem isOpenMap_puncMap : IsOpenMap puncMap := by
  intro U hU
  rw [← OnePoint.isOpen_image_coe, ← Set.image_comp]
  have h : (OnePoint.some ∘ puncMap) '' U = pillowMap '' (Subtype.val '' U) := by
    rw [← Set.image_comp]
    exact Set.image_congr fun x _ => coe_puncMap x
  rw [h]
  exact isOpenMap_pillowMap _ (isOpen_not_isLattice.isOpenMap_subtype_val _ hU)

/-- Two points of the punctured plane have the same image under `puncMap` if and only if they differ
by a sign and a translation by `2 n` with `n ∈ ℤ²`. -/
theorem puncMap_eq_iff (x y : PuncturedPlane) : puncMap x = puncMap y ↔ PillowEq x.1 y.1 := by
  rw [← pillowMap_eq_iff, ← coe_puncMap, ← coe_puncMap, OnePoint.coe_eq_coe]

/-- The image of `puncMap` is `ℂ` without the three marked points. -/
theorem range_puncMap : Set.range puncMap = markedPointsᶜ := by
  ext w
  constructor
  · rintro ⟨x, rfl⟩ h
    exact x.2 ((isLattice_iff x.1).2 (Or.inr ⟨_, h, (coe_puncMap x).symm⟩))
  · intro hw
    obtain ⟨p, hp⟩ := pillowMap_surjective (w : OnePoint ℂ)
    have h : ¬IsLattice p := by
      rw [isLattice_iff, hp]
      rintro (h | ⟨v, hv, h⟩)
      · exact OnePoint.coe_ne_infty _ h
      · exact hw (OnePoint.coe_injective h ▸ hv)
    exact ⟨⟨p, h⟩, OnePoint.coe_injective ((coe_puncMap _).trans hp)⟩

end StableKnotVolume
