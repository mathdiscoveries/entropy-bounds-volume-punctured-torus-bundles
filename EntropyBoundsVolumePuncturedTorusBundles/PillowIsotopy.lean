/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EntropyBoundsVolumePuncturedTorusBundles.GluedPath
public import EntropyBoundsVolumePuncturedTorusBundles.PunctureLift

/-!
# From a lift to its matrix

Let `F` be a homeomorphism of the punctured plane that is a lift with the matrix `B`. By the theorem
of Farb and Margalit there is an isotopy through such lifts from `F` to the linear map `B`. It gives
a quotient map from the product of the punctured plane and the line onto `PillowBundle B⁻¹` that
identifies `(x, t)` with `(y, t - k)` if and only if `y = ± F ^ k x + 2 n` for some `n ∈ ℤ²`.
-/

@[expose] public section

noncomputable section

namespace StableKnotVolume

open Topology

/-! ## Powers -/

private lemma zpow_closed {G G' : Type*} [Group G] [Group G'] {Q : G → G' → Prop} (h1 : Q 1 1)
    (hm : ∀ a b c d, Q a b → Q c d → Q (a * c) (b * d)) (hi : ∀ a b, Q a b → Q a⁻¹ b⁻¹)
    {a : G} {b : G'} (h : Q a b) (k : ℤ) : Q (a ^ k) (b ^ k) := by
  induction k with
  | zero => rwa [zpow_zero, zpow_zero]
  | succ n ih => rw [zpow_add_one, zpow_add_one]; exact hm _ _ _ _ ih h
  | pred n ih => rw [zpow_sub_one, zpow_sub_one]; exact hm _ _ _ _ ih (hi _ _ h)

/-- The identity is a lift with the identity matrix. -/
theorem isPillowLift_one : IsPillowLift (1 : PuncturedPlane ≃ₜ PuncturedPlane) 1 :=
  ⟨fun x y n h i => by simp [h i, Matrix.one_apply], fun x y h i => h i⟩

/-- The integer powers of a lift with the matrix `B` are lifts with the powers of `B`. -/
theorem isPillowLift_zpow {F : PuncturedPlane ≃ₜ PuncturedPlane}
    {B : Matrix.SpecialLinearGroup (Fin 2) ℤ} (h : IsPillowLift F B) (k : ℤ) :
    IsPillowLift (F ^ k : PuncturedPlane ≃ₜ PuncturedPlane) (B ^ k) :=
  zpow_closed (Q := fun (F : PuncturedPlane ≃ₜ PuncturedPlane)
      (B : Matrix.SpecialLinearGroup (Fin 2) ℤ) => IsPillowLift F B)
    isPillowLift_one (fun _ _ _ _ h h' => h.comp h') (fun _ _ h => h.symm) h k

private def IsLinearMap (F : PuncturedPlane ≃ₜ PuncturedPlane)
    (B : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Prop :=
  ∀ x, (F x).1 = (B.1.map (Int.cast : ℤ → ℝ)).mulVec x.1

private lemma map_mul_real (A B : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    (A * B).1.map (Int.cast : ℤ → ℝ) = A.1.map (Int.cast : ℤ → ℝ) * B.1.map (Int.cast : ℤ → ℝ) := by
  rw [Matrix.SpecialLinearGroup.coe_mul]
  exact Matrix.map_mul (f := Int.castRingHom ℝ)

private lemma map_one_real :
    (1 : Matrix.SpecialLinearGroup (Fin 2) ℤ).1.map (Int.cast : ℤ → ℝ) = 1 := by
  rw [Matrix.SpecialLinearGroup.coe_one]
  exact Matrix.map_one _ Int.cast_zero Int.cast_one

private lemma isLinearMap_zpow {F : PuncturedPlane ≃ₜ PuncturedPlane}
    {B : Matrix.SpecialLinearGroup (Fin 2) ℤ} (h : IsLinearMap F B) (k : ℤ) :
    IsLinearMap (F ^ k) (B ^ k) := by
  refine zpow_closed (Q := IsLinearMap) (fun x => ?_) (fun a b c d h h' x => ?_)
    (fun a b h x => ?_) h k
  · rw [map_one_real, Matrix.one_mulVec]; rfl
  · rw [map_mul_real, ← Matrix.mulVec_mulVec, ← h' x, ← h (c x)]; rfl
  · have h1 := h (a.symm x)
    rw [a.apply_symm_apply] at h1
    rw [h1, Matrix.mulVec_mulVec, ← map_mul_real, inv_mul_cancel, map_one_real, Matrix.one_mulVec]
    rfl

/-! ## The relation of a lift -/

/-- Every point `p` satisfies `p = ± p + 2 n` for some sign and some `n ∈ ℤ²`. -/
theorem pillowEq_refl (p : Fin 2 → ℝ) : PillowEq p p :=
  ⟨0, 1, Or.inl rfl, fun i => by simp⟩

/-- A lift with some matrix preserves and reflects the relation `y = ± x + 2 n`, `n ∈ ℤ²`. -/
theorem IsPillowLift.pillowEq_iff {F : PuncturedPlane ≃ₜ PuncturedPlane}
    {B : Matrix.SpecialLinearGroup (Fin 2) ℤ} (hF : IsPillowLift F B) (x y : PuncturedPlane) :
    PillowEq (F x).1 (F y).1 ↔ PillowEq x.1 y.1 := by
  refine ⟨fun h => ?_, hF.pillowEq⟩
  have h1 := hF.symm.pillowEq h
  rwa [F.symm_apply_apply, F.symm_apply_apply] at h1

/-- The relation of `PillowBundle B⁻¹` between `(a, -t)` and `(b, -s)`, in terms of a linear map
with the matrix `B`. -/
private lemma pillowRel_inv_iff {G : PuncturedPlane ≃ₜ PuncturedPlane}
    {B : Matrix.SpecialLinearGroup (Fin 2) ℤ} (hG : IsLinearMap G B) (a b : PuncturedPlane)
    (t s : ℝ) : pillowRel B⁻¹ (a, -t) (b, -s) ↔
      ∃ k : ℤ, s = t - k ∧ PillowEq ((G ^ k) a).1 b.1 := by
  have h1 : ∀ (k : ℤ) (n : Fin 2 → ℤ) (ε : ℤ),
      (∀ i, b.1 i = ε * ∑ j, (((B⁻¹) ^ (-k)).1 i j : ℝ) * a.1 j + 2 * n i) ↔
        ∀ i, b.1 i = ε * ((G ^ k) a).1 i + 2 * n i := by
    intro k n ε
    refine forall_congr' fun i => ?_
    rw [isLinearMap_zpow hG k a, inv_zpow', neg_neg]
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
  constructor
  · rintro ⟨k, n, ε, hε, h, h'⟩
    dsimp only at h h'
    refine ⟨-k, by push_cast; linarith, n, ε, hε, (h1 (-k) n ε).1 ?_⟩
    rw [neg_neg]
    exact h'
  · rintro ⟨k, h, n, ε, hε, h'⟩
    exact ⟨-k, n, ε, hε, by push_cast; linarith, (h1 k n ε).2 h'⟩

/-! ## The quotient map -/

/-- Let `F` be a lift with the matrix `B`. By the theorem of Farb and Margalit there is a quotient
map from the product of the punctured plane and the line onto `PillowBundle B⁻¹` that takes the same
value at `(x, t)` and `(y, s)` if and only if `s = t - k` and `y = ± F ^ k x + 2 n` for some integer
`k` and some `n ∈ ℤ²`. -/
theorem exists_quotientMap_pillowBundle (fm : FarbMargalitFourPunctures)
    {F : PuncturedPlane ≃ₜ PuncturedPlane} {B : Matrix.SpecialLinearGroup (Fin 2) ℤ}
    (hF : IsPillowLift F B) : ∃ f : PuncturedPlane × ℝ → PillowBundle B⁻¹, IsQuotientMap f ∧
      ∀ p q, f p = f q ↔ ∃ k : ℤ, q.2 = p.2 - k ∧ PillowEq ((F ^ k) p.1).1 q.1.1 := by
  obtain ⟨H, hc, hc', hl, h0, h1⟩ := fm F B hF
  set G := H 1 with hG
  have hGl : IsPillowLift G B := hl 1
  have hGm : IsLinearMap G B := fun x => funext fun i => by
    rw [h1 x i]; simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
  let σ : ℝ → unitInterval := fun s => Set.projIcc 0 1 zero_le_one (1 - s)
  have hσ : Continuous σ := continuous_projIcc.comp (by fun_prop)
  have hσ0 : σ 0 = 1 := by simp only [σ, sub_zero]; exact Set.projIcc_right _
  have hσ1 : σ 1 = 0 := by simp only [σ, sub_self]; exact Set.projIcc_left _
  let E : ℤ → ℝ → PuncturedPlane ≃ₜ PuncturedPlane := fun k s => G ^ (-(k + 1)) * (H (σ s) * F ^ k)
  have hE : ∀ k, E k 1 = E (k + 1) 0 := fun k => by
    simp only [E, hσ0, hσ1, h0, ← hG]
    have e1 : -(k + 1 + 1) + 1 = -(k + 1) := by ring
    rw [← mul_assoc _ G, ← zpow_add_one, ← zpow_one_add, e1, add_comm 1 k]
  have hEc : ∀ k, Continuous fun p : ℝ × PuncturedPlane => E k p.1 p.2 := fun k => by
    simp only [E, Homeomorph.mul_apply]
    generalize G ^ (-(k + 1)) = a
    generalize F ^ k = b
    exact a.continuous.comp (hc.comp
      ((hσ.comp continuous_fst).prodMk (b.continuous.comp continuous_snd)))
  have hEc' : ∀ k, Continuous fun p : ℝ × PuncturedPlane => (E k p.1).symm p.2 := fun k => by
    have h2 : ∀ p : ℝ × PuncturedPlane, (E k p.1).symm p.2 =
        (F ^ k).symm ((H (σ p.1)).symm ((G ^ (-(k + 1))).symm p.2)) := fun p => rfl
    simp only [h2]
    generalize G ^ (-(k + 1)) = a
    generalize F ^ k = b
    exact b.symm.continuous.comp (hc'.comp
      ((hσ.comp continuous_fst).prodMk (a.symm.continuous.comp continuous_snd)))
  have hEl : ∀ k s, IsPillowLift (E k s) 1 := fun k s => by
    have h2 := (isPillowLift_zpow hGl (-(k + 1))).comp ((hl (σ s)).comp (isPillowLift_zpow hF k))
    have h3 : B ^ (-(k + 1)) * (B * B ^ k) = 1 := by
      rw [← zpow_one_add, add_comm 1 k, zpow_neg, inv_mul_cancel]
    rw [h3] at h2
    exact h2
  have hshift : ∀ (t : ℝ) (k : ℤ), gluePath E t = G ^ (-k) * (gluePath E (t - k) * F ^ k) := by
    intro t k
    simp only [gluePath, Int.floor_sub_intCast, Int.fract_sub_intCast, E]
    have e1 : -k + -(⌊t⌋ - k + 1) = -(⌊t⌋ + 1) := by ring
    rw [mul_assoc, ← mul_assoc (G ^ (-k)), ← zpow_add, mul_assoc, ← zpow_add, e1,
      sub_add_cancel]
  let Φ := pathHomeo (gluePath E) (continuous_gluePath hE hEc) (continuous_gluePath_symm hE hEc')
  let Ψ : PuncturedPlane × ℝ ≃ₜ PuncturedPlane × ℝ :=
    ((Homeomorph.prodComm _ _).trans Φ).trans
      ((Homeomorph.prodComm _ _).trans ((Homeomorph.refl _).prodCongr (Homeomorph.neg ℝ)))
  have hΨ : ∀ p, Ψ p = (gluePath E p.2 p.1, -p.2) := fun p => rfl
  refine ⟨fun p => Quotient.mk (pillowSetoid B⁻¹) (Ψ p),
    isQuotientMap_quotient_mk'.comp Ψ.isQuotientMap, fun p q => ?_⟩
  rw [Quotient.eq (r := pillowSetoid B⁻¹)]
  change pillowRel B⁻¹ (Ψ p) (Ψ q) ↔ _
  rw [hΨ, hΨ, pillowRel_inv_iff hGm]
  refine exists_congr fun k => and_congr_right fun hk => ?_
  have h2 : (G ^ k) (gluePath E p.2 p.1) = gluePath E q.2 ((F ^ k) p.1) := by
    rw [hshift p.2 k, ← hk, ← Homeomorph.mul_apply, ← mul_assoc, ← zpow_add, add_neg_cancel,
      zpow_zero, one_mul]
    rfl
  rw [h2]
  exact (hEl _ _).pillowEq_iff _ _

end StableKnotVolume
