/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EntropyBoundsVolumePuncturedTorusBundles.Covers
public import EntropyBoundsVolumePuncturedTorusBundles.TorusBundle

/-!
# Volumes of finite covers of torus bundles

If they are hyperbolic, the bundle `PillowBundle B` of four-punctured spheres has twice the volume of
`M_B`, and `M_A` and `M_{-A}` have the same volume. Both facts follow from finite covers and the
Mostow-Prasad rigidity theorem, which is a hypothesis.
-/

@[expose] public section

noncomputable section

open Topology Set

namespace StableKnotVolume

instance (H : Subgroup Aff) : ContinuousConstSMul H (PuncturedPlane × ℝ) :=
  ⟨fun g => continuous_const_smul g.1⟩

/-- The projection to the quotient by a group of affine motions. -/
def groupProj (H : Subgroup Aff) (z : PuncturedPlane × ℝ) :
    Quotient (MulAction.orbitRel H (PuncturedPlane × ℝ)) := Quotient.mk _ z

theorem isOpenQuotientMap_groupProj (H : Subgroup Aff) : IsOpenQuotientMap (groupProj H) :=
  MulAction.isOpenQuotientMap_quotientMk

theorem groupProj_eq_iff (H : Subgroup Aff) (z z' : PuncturedPlane × ℝ) :
    groupProj H z = groupProj H z' ↔ ∃ h ∈ H, z = h • z' := by
  refine (Quotient.eq (r := MulAction.orbitRel H (PuncturedPlane × ℝ))).trans ?_
  exact ⟨fun ⟨⟨g, hg⟩, h⟩ => ⟨g, hg, h.symm⟩, fun ⟨g, hg, h⟩ => ⟨⟨g, hg⟩, h.symm⟩⟩

/-- Suppose that the projection `p` of `(ℝ² - ℤ²) × ℝ` to `X` is the quotient covering by a group
`G` of affine motions, and that `X` has hyperbolic volume `v`. If `H` is a subgroup of `G` and `r`
lists one representative of each of the finitely many cosets in `H \ G`, then the quotient by `H` has
hyperbolic volume `d v`, where `d` is the number of representatives. -/
theorem HasHypVolume.of_subgroup {G H : Subgroup Aff} {X : Type} [TopologicalSpace X]
    {p : PuncturedPlane × ℝ → X} (hp : IsQuotientCoveringMap p G)
    (hpG : ∀ z z', p z = p z' ↔ ∃ g ∈ G, z = g • z') (hHG : H ≤ G) {ι : Type} [Finite ι]
    [Nonempty ι] (r : ι → Aff) (hr : ∀ i, r i ∈ G) (hinj : ∀ i j, r i * (r j)⁻¹ ∈ H → i = j)
    (hsurj : ∀ g ∈ G, ∃ i, g * (r i)⁻¹ ∈ H) {v : ℝ} (h : HasHypVolume X v) :
    HasHypVolume (Quotient (MulAction.orbitRel H (PuncturedPlane × ℝ))) (Nat.card ι * v) := by
  let f : Quotient (MulAction.orbitRel H (PuncturedPlane × ℝ)) → X :=
    Quotient.lift p fun z z' hz => by
      obtain ⟨⟨g, hg⟩, h1⟩ := hz
      exact (hpG z z').mpr ⟨g, hHG hg, h1.symm⟩
  have hf : ∀ z, f (groupProj H z) = p z := fun z => rfl
  have hq := isOpenQuotientMap_groupProj H
  have : PathConnectedSpace (Quotient (MulAction.orbitRel H (PuncturedPlane × ℝ))) :=
    hq.surjective.pathConnectedSpace hq.continuous
  exact HasHypVolume.of_covering (isCoveringMap_of_subgroup hp hq hHG (groupProj_eq_iff H) hf)
    Nat.card_pos (card_fibre_of_subgroup hp hq.surjective hHG (groupProj_eq_iff H) hf r hr hinj
      hsurj) h

/-! ## The bundle of four-punctured spheres -/

theorem pillow_eq_iff (B : Matrix.SpecialLinearGroup (Fin 2) ℤ) (z z' : PuncturedPlane × ℝ) :
    Quotient.mk (pillowSetoid B) z = Quotient.mk (pillowSetoid B) z' ↔
      ∃ g ∈ pillowGroup B, z = g • z' := by
  rw [eq_comm, Quotient.eq (r := pillowSetoid B)]
  constructor
  · rintro ⟨k, n, ε, hε, ht, hx⟩
    refine ⟨⟨if ε = 1 then B ^ k else -B ^ k, fun i => 2 * n i, k⟩, ⟨?_, fun i => ⟨n i, by ring⟩⟩,
      Prod.ext (Subtype.ext (funext fun i => ?_)) ht⟩
    · change (if ε = 1 then B ^ k else -B ^ k) = B ^ k ∨ _
      split_ifs
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rw [hx i, Aff.smul_fst]
      rcases hε with rfl | rfl <;> simp [Fin.sum_univ_two]
  · rintro ⟨g, ⟨hC, hn⟩, rfl⟩
    choose n hn using hn
    rcases hC with hC | hC
    · refine ⟨g.k, n, 1, Or.inl rfl, rfl, fun i => ?_⟩
      rw [Aff.smul_fst, hC, hn i]; push_cast; ring
    · refine ⟨g.k, n, -1, Or.inr rfl, rfl, fun i => ?_⟩
      rw [Aff.smul_fst, hC, hn i]
      simp [Fin.sum_univ_two]; ring

theorem isQuotientCoveringMap_pillow (B : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    IsQuotientCoveringMap (Quotient.mk (pillowSetoid B)) (pillowGroup B) :=
  isQuotientCoveringMap_of_group (fun _ => pillowGroup_free) isQuotientMap_quot_mk (pillow_eq_iff B)

/-- Given Mostow-Prasad rigidity: if `M_B` has the volume `v` and `PillowBundle B` the volume `w`,
then `w = 2 v`. Some cover of `M_B` with four sheets is a cover of `PillowBundle B` with two
sheets. -/
theorem volume_pillowBundle (mp : MostowPrasadRigidity) {B : Matrix.SpecialLinearGroup (Fin 2) ℤ}
    {v w : ℝ} (hv : HasHypVolume (MappingTorus B) v) (hw : HasHypVolume (PillowBundle B) w) :
    w = 2 * v := by
  have h1 := hv.of_subgroup (H := evenGroup B) (isQuotientCoveringMap_bundleProj B)
    (bundleProj_eq_iff B) inf_le_left (ι := Fin 2 → Bool)
    (fun e => ⟨1, fun i => if e i then 1 else 0, 0⟩)
    (fun e => by change (1 : Matrix.SpecialLinearGroup (Fin 2) ℤ) = B ^ (0 : ℤ); simp)
    (fun e e' h => by
      funext i
      have h2 : Even (∑ j, (1 : Matrix.SpecialLinearGroup (Fin 2) ℤ).1 i j *
        (-∑ l, (1 : Matrix.SpecialLinearGroup (Fin 2) ℤ)⁻¹.1 j l * (if e' l then 1 else 0)) +
        (if e i then 1 else 0)) := h.2.2 i
      rw [inv_one, Matrix.SpecialLinearGroup.coe_one] at h2
      simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true] at h2
      cases h3 : e i <;> cases h4 : e' i <;> simp [h3, h4] at h2 ⊢)
    (fun g hg => by
      refine ⟨fun i => decide (Odd (g⁻¹.n i)), ?_⟩
      rw [← inv_mem_iff, mul_inv_rev, inv_inv]
      have hg' : g⁻¹.C = B ^ g⁻¹.k := (torusGroup B).inv_mem hg
      have h2 : (⟨1, fun i => if decide (Odd (g⁻¹.n i)) then 1 else 0, 0⟩ * g⁻¹ : Aff).C =
          B ^ (⟨1, fun i => if decide (Odd (g⁻¹.n i)) then 1 else 0, 0⟩ * g⁻¹ : Aff).k := by
        rw [Aff.mul_C, Aff.mul_k, one_mul, zero_add, hg']
      refine ⟨h2, Or.inl h2, fun i => ?_⟩
      rw [Aff.mul_n, Matrix.SpecialLinearGroup.coe_one]
      simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true, decide_eq_true_eq]
      split_ifs with h3
      · exact h3.add_one
      · rw [add_zero]; exact Int.not_odd_iff_even.mp h3)
  have h2 := hw.of_subgroup (H := evenGroup B) (isQuotientCoveringMap_pillow B)
    (pillow_eq_iff B) inf_le_right (ι := Bool)
    (fun e => ⟨if e then 1 else -1, 0, 0⟩)
    (fun e => ⟨by cases e <;> simp, fun i => by simp⟩)
    (fun e e' h => by
      have h3 : (if e then 1 else -1 : Matrix.SpecialLinearGroup (Fin 2) ℤ) *
        (if e' then 1 else -1)⁻¹ = B ^ ((0 : ℤ) + -0) := h.1
      rw [neg_zero, add_zero, zpow_zero, mul_inv_eq_one] at h3
      have h4 : (1 : Matrix.SpecialLinearGroup (Fin 2) ℤ) ≠ -1 := by decide
      cases e <;> cases e' <;> simp_all [eq_comm])
    (fun g hg => by
      have key : ∀ C : Matrix.SpecialLinearGroup (Fin 2) ℤ, (g.C * C⁻¹ = B ^ g.k) →
          g * (⟨C, 0, 0⟩ : Aff)⁻¹ ∈ evenGroup B := by
        intro C hC
        have h3 : (g * (⟨C, 0, 0⟩ : Aff)⁻¹).C = B ^ (g * (⟨C, 0, 0⟩ : Aff)⁻¹).k := by
          rw [Aff.mul_C, Aff.mul_k, Aff.inv_C, Aff.inv_k, neg_zero, add_zero]; exact hC
        refine ⟨h3, Or.inl h3, fun i => ?_⟩
        have h4 : (g * (⟨C, 0, 0⟩ : Aff)⁻¹).n i = g.n i := by simp
        rw [h4]; exact hg.2 i
      rcases hg.1 with h3 | h3
      · exact ⟨true, key _ (by simp [h3])⟩
      · refine ⟨false, key _ ?_⟩
        have : (-1 : Matrix.SpecialLinearGroup (Fin 2) ℤ)⁻¹ = -1 := by decide
        simp [h3, this])
  have h3 := h1.unique mp h2
  have h4 : Nat.card (Fin 2 → Bool) = 4 := by simp
  have h5 : Nat.card Bool = 2 := by simp
  rw [h4, h5] at h3
  push_cast at h3
  linarith

/-- Given Mostow-Prasad rigidity: if `M_A` has the volume `v` and `M_{-A}` the volume `w`, then
`v = w`. The two bundles have a common cover with two sheets. -/
theorem volume_neg (mp : MostowPrasadRigidity) {A : Matrix.SpecialLinearGroup (Fin 2) ℤ} {v w : ℝ}
    (hv : HasHypVolume (MappingTorus A) v) (hw : HasHypVolume (MappingTorus (-A)) w) : v = w := by
  have key : ∀ {B : Matrix.SpecialLinearGroup (Fin 2) ℤ} {u : ℝ},
      HasHypVolume (MappingTorus B) u →
      HasHypVolume (Quotient (MulAction.orbitRel (squareGroup B) (PuncturedPlane × ℝ)))
        (2 * u) := by
    intro B u hu
    have h1 := hu.of_subgroup (H := squareGroup B) (isQuotientCoveringMap_bundleProj B)
      (bundleProj_eq_iff B) (fun g hg => hg.1) (ι := Bool)
      (fun e => if e then ⟨B, 0, 1⟩ else 1)
      (fun e => by
        cases e
        · exact (torusGroup B).one_mem
        · change B = B ^ (1 : ℤ); simp)
      (fun e e' h => by
        have h2 := h.2
        cases e <;> cases e' <;> simp at h2 ⊢)
      (fun g hg => by
        have hg' : g.C = B ^ g.k := hg
        rcases Int.even_or_odd g.k with h2 | h2
        · refine ⟨false, ?_⟩
          have h3 : g ∈ squareGroup B := ⟨hg', h2⟩
          simpa only [Bool.false_eq_true, ite_false, inv_one, mul_one] using h3
        · refine ⟨true, ?_, ?_⟩
          · refine (torusGroup B).mul_mem hg ((torusGroup B).inv_mem ?_)
            change B = B ^ (1 : ℤ); simp
          · simp only [ite_true, Aff.mul_k, Aff.inv_k]
            exact h2.add_odd (by decide))
    have h2 : Nat.card Bool = 2 := by simp
    rw [h2] at h1
    exact_mod_cast h1
  have h1 := key hv
  have h2 := key hw
  rw [squareGroup_neg] at h2
  have := h1.unique mp h2
  linarith

end StableKnotVolume
