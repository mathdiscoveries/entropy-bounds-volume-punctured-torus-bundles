/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EntropyBoundsVolumePuncturedTorusBundles.BundleClasses
public import EntropyBoundsVolumePuncturedTorusBundles.Stretch

/-!
# The homeomorphism type of a once-punctured torus bundle determines the trace

If the traces of `A` and `B` are not `2` and the mapping tori `M_A` and `M_B` are homeomorphic, then
`A` and `B` have the same trace. For `|trace A| ≥ 3` and `|trace B| ≥ 3` it follows that
`λ(A) = λ(B)`.
-/

@[expose] public section

noncomputable section

namespace StableKnotVolume

private theorem trace_eq_of_mul_eq {P A B : Matrix (Fin 2) (Fin 2) ℤ} (hP : P.det ≠ 0)
    (h : P * A = B * P) : A.trace = B.trace := by
  have h1 : (P * A * P.adjugate).trace = P.det * A.trace := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul,
      Matrix.one_mul, Matrix.trace_smul, smul_eq_mul]
  have h2 : (B * P * P.adjugate).trace = P.det * B.trace := by
    rw [Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one,
      Matrix.trace_smul, smul_eq_mul]
  rw [h, h2] at h1
  exact (mul_left_cancel₀ hP h1).symm

/-- If the traces of `A` and `B` are not `2` and the mapping tori of `A` and `B` are homeomorphic,
then `A` and `B` have the same trace. -/
theorem trace_eq_of_homeomorph {A B : Matrix.SpecialLinearGroup (Fin 2) ℤ}
    (hA : A.1.trace ≠ 2) (hB : B.1.trace ≠ 2) (e : MappingTorus A ≃ₜ MappingTorus B) :
    A.1.trace = B.1.trace := by
  let f : DeckQuotient A ≃ₜ DeckQuotient B :=
    ((mappingTorusHomeomorph A).symm.trans e).trans (mappingTorusHomeomorph B)
  obtain ⟨E, hE⟩ := exists_deck_lift hA (f : C(DeckQuotient A, DeckQuotient B))
  obtain ⟨E', hE'⟩ := exists_deck_lift hB (f.symm : C(DeckQuotient B, DeckQuotient A))
  replace hE : ∀ z, deckProj B (E z) = f (deckProj A z) := hE
  replace hE' : ∀ z, deckProj A (E' z) = f.symm (deckProj B z) := hE'
  obtain ⟨m, hm⟩ : ∃ m : ℤ, ∀ z, E (deck A z) = (deck B ^ m) (E z) :=
    exists_deck_zpow (φ := E) (ψ := E.comp (deck A : C(TorusLine, TorusLine))) fun z => by
      change _ = deckProj B (E (deck A z))
      rw [hE, hE, deckProj_deck]
  obtain ⟨m', hm'⟩ : ∃ m : ℤ, ∀ z, E' (deck B z) = (deck A ^ m) (E' z) :=
    exists_deck_zpow (φ := E') (ψ := E'.comp (deck B : C(TorusLine, TorusLine))) fun z => by
      change _ = deckProj A (E' (deck B z))
      rw [hE', hE', deckProj_deck]
  obtain ⟨j, hj⟩ : ∃ j : ℤ, ∀ z, z = (deck A ^ j) (E' (E z)) :=
    exists_deck_zpow (φ := E'.comp E) (ψ := ContinuousMap.id _) fun z => by
      change deckProj A (E' (E z)) = deckProj A z
      rw [hE', hE, f.symm_apply_apply]
  have hdet : (classMatrix E).det ≠ 0 := by
    have h1 : ContinuousMap.id TorusLine =
        ((deck A ^ j : TorusLine ≃ₜ TorusLine) : C(TorusLine, TorusLine)).comp (E'.comp E) :=
      ContinuousMap.ext hj
    have h2 := congrArg classMatrix h1
    rw [classMatrix_id, classMatrix_comp, classMatrix_comp] at h2
    have h3 := congrArg Matrix.det h2
    rw [Matrix.det_one, Matrix.det_mul, Matrix.det_mul] at h3
    intro h0
    rw [h0, mul_zero, mul_zero] at h3
    exact one_ne_zero h3
  have hmm : m * m' = 1 := by
    obtain ⟨z⟩ : Nonempty TorusLine := inferInstance
    have a1 : (E' (E (deck A z))).2 = (E' (E z)).2 - m * m' := by
      rw [hm]
      exact deck_zpow_apply_of_sub (F := fun w => (E' w).2) (c := m')
        (fun w => by simp only [hm', deck_zpow_snd]) m (E z)
    have a2 := congrArg Prod.snd (hj z)
    have a3 := congrArg Prod.snd (hj (deck A z))
    rw [deck_zpow_snd] at a2 a3
    have a4 : (deck A z).2 = z.2 - 1 := rfl
    have : (m : ℝ) * m' = 1 := by linarith
    exact_mod_cast this
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hmm with rfl | rfl
  · have h1 : E.comp (deck A : C(TorusLine, TorusLine)) =
        (deck B : C(TorusLine, TorusLine)).comp E :=
      ContinuousMap.ext fun z => by
        have := hm z
        rwa [zpow_one] at this
    have h2 := congrArg classMatrix h1
    rw [classMatrix_comp, classMatrix_comp, classMatrix_deck, classMatrix_deck] at h2
    exact trace_eq_of_mul_eq hdet h2
  · have h1 : (deck B : C(TorusLine, TorusLine)).comp (E.comp (deck A : C(TorusLine, TorusLine))) =
        E :=
      ContinuousMap.ext fun z => by
        change deck B (E (deck A z)) = E z
        have := deck_zpow_neg B (-1) (E z)
        rwa [← hm z, neg_neg, zpow_one] at this
    have h2 := congrArg classMatrix h1
    rw [classMatrix_comp, classMatrix_comp, classMatrix_deck, classMatrix_deck] at h2
    have h3 : classMatrix E * A.1 = B.1.adjugate * classMatrix E := by
      conv_rhs => rw [← h2]
      rw [← Matrix.mul_assoc, Matrix.adjugate_mul, B.2, one_smul, Matrix.one_mul]
    rw [trace_eq_of_mul_eq hdet h3, Matrix.adjugate_fin_two, Matrix.trace_fin_two,
      Matrix.trace_fin_two]
    simp [add_comm]

private theorem eq_of_add_inv_eq {x y : ℝ} (hx : 1 < x) (hy : 1 < y) (h : x + x⁻¹ = y + y⁻¹) :
    x = y := by
  have hx0 : x ≠ 0 := by positivity
  have hy0 : y ≠ 0 := by positivity
  field_simp at h
  have h1 : (x - y) * (x * y - 1) = 0 := by linear_combination h
  rcases mul_eq_zero.1 h1 with h2 | h2
  · linarith
  · nlinarith

/-- If `|trace A| ≥ 3` and `|trace B| ≥ 3` and the mapping tori of `A` and `B` are homeomorphic,
then `λ(A) = λ(B)`. -/
theorem stretch_eq_of_homeomorph {A B : Matrix.SpecialLinearGroup (Fin 2) ℤ}
    (hA : 3 ≤ |A.1.trace|) (hB : 3 ≤ |B.1.trace|) (e : MappingTorus A ≃ₜ MappingTorus B) :
    stretch A = stretch B := by
  have h : A.1.trace = B.1.trace := trace_eq_of_homeomorph
    (fun h => by rw [h] at hA; norm_num at hA) (fun h => by rw [h] at hB; norm_num at hB) e
  obtain ⟨a1, a2⟩ := stretch_spec A hA
  obtain ⟨b1, b2⟩ := stretch_spec B hB
  exact eq_of_add_inv_eq a1 b1 (by rw [a2, b2, h])

end StableKnotVolume
