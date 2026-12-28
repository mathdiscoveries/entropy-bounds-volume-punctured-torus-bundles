/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EntropyBoundsVolumePuncturedTorusBundles.MirrorLift

/-!
# Lifts of homeomorphisms to the punctured plane

A homeomorphism `h` of the plane `ℂ` has a lift with the matrix `B` if a homeomorphism of the
punctured plane, which is a lift with the matrix `B` in the sense of `IsPillowLift`, covers `h`
under the map `puncMap`. Lifts can be composed, inverted and reflected.
-/

@[expose] public section

noncomputable section

namespace StableKnotVolume

open Topology
open scoped OnePoint

/-- The map `F` of the punctured plane satisfies `F (x + 2 n) = F x + 2 M n` for all `n ∈ ℤ²`, and
`F (-x) = - F x`. -/
def PunctureCovers (F : PuncturedPlane → PuncturedPlane) (M : (Fin 2 → ℤ) → Fin 2 → ℤ) : Prop :=
  (∀ (x y : PuncturedPlane) (n : Fin 2 → ℤ), (∀ i, y.1 i = x.1 i + 2 * n i) →
    ∀ i, (F y).1 i = (F x).1 i + 2 * M n i) ∧
  ∀ x y : PuncturedPlane, (∀ i, y.1 i = -x.1 i) → ∀ i, (F y).1 i = -(F x).1 i

/-- A map is a lift with the matrix `B` if and only if it acts on the translations by `n ↦ B n` and
commutes with `x ↦ -x`. -/
theorem isPillowLift_iff (F : PuncturedPlane → PuncturedPlane)
    (B : Matrix.SpecialLinearGroup (Fin 2) ℤ) : IsPillowLift F B ↔ PunctureCovers F B.1.mulVec := by
  have h : ∀ (n : Fin 2 → ℤ) (i : Fin 2),
      ((B.1.mulVec n i : ℤ) : ℝ) = ∑ j, (B.1 i j : ℝ) * n j := fun n i => by
    simp [Matrix.mulVec, dotProduct]
  simp only [IsPillowLift, PunctureCovers, h]

/-- If `F` and `G` act on the translations by `M` and `N`, then `F ∘ G` acts on them by `M ∘ N`. -/
theorem PunctureCovers.comp {F G : PuncturedPlane → PuncturedPlane} {M N : (Fin 2 → ℤ) → Fin 2 → ℤ}
    (hF : PunctureCovers F M) (hG : PunctureCovers G N) : PunctureCovers (F ∘ G) (M ∘ N) :=
  ⟨fun x y n h => hF.1 _ _ _ (hG.1 x y n h), fun x y h => hF.2 _ _ (hG.2 x y h)⟩

private lemma not_lattice_add (x : PuncturedPlane) (n : Fin 2 → ℤ) :
    ¬∃ m : Fin 2 → ℤ, ∀ i, x.1 i + 2 * n i = m i := by
  rintro ⟨m, hm⟩
  exact x.2 ⟨fun i => m i - 2 * n i, fun i => by push_cast; linarith [hm i]⟩

private lemma not_lattice_neg (x : PuncturedPlane) : ¬∃ m : Fin 2 → ℤ, ∀ i, -x.1 i = m i := by
  rintro ⟨m, hm⟩
  exact x.2 ⟨fun i => -m i, fun i => by push_cast; linarith [hm i]⟩

/-- If a homeomorphism `F` acts on the translations by `M` and `M (N n) = n` for all `n`, then its
inverse acts on them by `N`. -/
theorem PunctureCovers.symm {F : PuncturedPlane ≃ₜ PuncturedPlane} {M N : (Fin 2 → ℤ) → Fin 2 → ℤ}
    (hF : PunctureCovers F M) (h : ∀ n, M (N n) = n) : PunctureCovers F.symm N := by
  constructor
  · intro x y n hy
    have h1 := hF.1 (F.symm x) ⟨_, not_lattice_add (F.symm x) (N n)⟩ (N n) fun i => rfl
    have h2 : F ⟨_, not_lattice_add (F.symm x) (N n)⟩ = y := by
      refine Subtype.ext (funext fun i => ?_)
      rw [h1 i, F.apply_symm_apply, h, hy i]
    rw [← h2, F.symm_apply_apply]
    exact fun i => rfl
  · intro x y hy
    have h1 := hF.2 (F.symm x) ⟨_, not_lattice_neg (F.symm x)⟩ fun i => rfl
    have h2 : F ⟨_, not_lattice_neg (F.symm x)⟩ = y := by
      refine Subtype.ext (funext fun i => ?_)
      rw [h1 i, F.apply_symm_apply, hy i]
    rw [← h2, F.symm_apply_apply]
    exact fun i => rfl

/-- The composition of lifts with the matrices `B` and `C` is a lift with the matrix `B C`. -/
theorem IsPillowLift.comp {F G : PuncturedPlane → PuncturedPlane}
    {B C : Matrix.SpecialLinearGroup (Fin 2) ℤ} (hF : IsPillowLift F B) (hG : IsPillowLift G C) :
    IsPillowLift (F ∘ G) (B * C) := by
  rw [isPillowLift_iff] at *
  have h : (B * C).1.mulVec = B.1.mulVec ∘ C.1.mulVec := funext fun n => by
    rw [Matrix.SpecialLinearGroup.coe_mul, Function.comp_apply, Matrix.mulVec_mulVec]
  rw [h]
  exact hF.comp hG

private lemma mulVec_inv (B : Matrix.SpecialLinearGroup (Fin 2) ℤ) (n : Fin 2 → ℤ) :
    B.1.mulVec (B⁻¹.1.mulVec n) = n := by
  rw [Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
    Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec]

/-- The inverse of a homeomorphism that is a lift with the matrix `B` is a lift with the matrix
`B⁻¹`. -/
theorem IsPillowLift.symm {F : PuncturedPlane ≃ₜ PuncturedPlane}
    {B : Matrix.SpecialLinearGroup (Fin 2) ℤ} (hF : IsPillowLift F B) :
    IsPillowLift F.symm B⁻¹ := by
  rw [isPillowLift_iff] at *
  exact hF.symm (mulVec_inv B)

/-- A lift preserves the relation `y = ± x + 2 n`, `n ∈ ℤ²`. -/
theorem IsPillowLift.pillowEq {F : PuncturedPlane → PuncturedPlane}
    {B : Matrix.SpecialLinearGroup (Fin 2) ℤ} (hF : IsPillowLift F B) {x y : PuncturedPlane}
    (h : PillowEq x.1 y.1) : PillowEq (F x).1 (F y).1 := by
  rw [isPillowLift_iff] at hF
  obtain ⟨n, ε, rfl | rfl, h⟩ := h
  · exact ⟨B.1.mulVec n, 1, Or.inl rfl, fun i => by
      rw [hF.1 x y n (fun i => by rw [h i]; simp) i]; simp⟩
  · have h1 := hF.1 ⟨_, not_lattice_neg x⟩ y n fun i => by rw [h i]; simp
    have h2 := hF.2 x ⟨_, not_lattice_neg x⟩ fun i => rfl
    exact ⟨B.1.mulVec n, -1, Or.inr rfl, fun i => by rw [h1 i, h2 i]; simp⟩

/-! ## Homeomorphisms of the plane with a lift -/

/-- The homeomorphism `h` of `ℂ` is covered, under the map `puncMap`, by a homeomorphism of the
punctured plane that is a lift with the matrix `B`. -/
def HasLift (h : ℂ ≃ₜ ℂ) (B : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Prop :=
  ∃ F : PuncturedPlane ≃ₜ PuncturedPlane, IsPillowLift F B ∧ ∀ x, puncMap (F x) = h (puncMap x)

/-- The identity of `ℂ` has a lift with the identity matrix. -/
theorem hasLift_one : HasLift 1 1 :=
  ⟨1, ⟨fun x y n h i => by simp [h i, Matrix.one_apply], fun x y h i => h i⟩, fun _ => rfl⟩

/-- If `h` and `h'` have lifts with the matrices `B` and `B'`, then `h ∘ h'` has a lift with the
matrix `B B'`. -/
theorem HasLift.mul {h h' : ℂ ≃ₜ ℂ} {B B' : Matrix.SpecialLinearGroup (Fin 2) ℤ}
    (hh : HasLift h B) (hh' : HasLift h' B') : HasLift (h * h') (B * B') := by
  obtain ⟨F, hF, h1⟩ := hh
  obtain ⟨G, hG, h2⟩ := hh'
  exact ⟨F * G, hF.comp hG, fun x => by
    rw [Homeomorph.mul_apply, Homeomorph.mul_apply, h1, h2]⟩

/-- If `h` has a lift with the matrix `B`, then its inverse has a lift with the matrix `B⁻¹`. -/
theorem HasLift.inv {h : ℂ ≃ₜ ℂ} {B : Matrix.SpecialLinearGroup (Fin 2) ℤ} (hh : HasLift h B) :
    HasLift h⁻¹ B⁻¹ := by
  obtain ⟨F, hF, h1⟩ := hh
  exact ⟨F⁻¹, hF.symm, fun x => by
    rw [Homeomorph.inv_apply, Homeomorph.inv_apply, h.eq_symm_apply, ← h1, F.apply_symm_apply]⟩

private def Special (z : OnePoint ℂ) : Prop := z = ∞ ∨ ∃ w ∈ markedPoints, z = (w : OnePoint ℂ)

private lemma special_congr {h : ℂ ≃ₜ ℂ} (hm : h '' markedPoints = markedPoints) (z : OnePoint ℂ) :
    Special (h.onePointCongr z) ↔ Special z := by
  induction z using OnePoint.rec with
  | infty => exact ⟨fun _ => Or.inl rfl, fun _ => Or.inl rfl⟩
  | coe w =>
    have h1 : ∀ v : ℂ, Special (v : OnePoint ℂ) ↔ v ∈ markedPoints := fun v => by
      constructor
      · rintro (h | ⟨u, hu, h⟩)
        · exact (OnePoint.coe_ne_infty _ h).elim
        · rwa [OnePoint.coe_injective h]
      · exact fun h => Or.inr ⟨v, h, rfl⟩
    change Special ((h w : ℂ) : OnePoint ℂ) ↔ _
    rw [h1, h1]
    conv_lhs => rw [← hm]
    exact h.injective.mem_set_image

/-- A homeomorphism `h` of `ℂ` that preserves the marked points has a lift with the matrix `B` if it
is covered under the pillow map by a homeomorphism `G` of the plane with `G (p + 2 n) = G p + 2 B n`
for all `n ∈ ℤ²` and `G (-p) = - G p`. -/
theorem hasLift_of_plane {h : ℂ ≃ₜ ℂ} (hm : h '' markedPoints = markedPoints)
    {B : Matrix.SpecialLinearGroup (Fin 2) ℤ} (G : (Fin 2 → ℝ) ≃ₜ (Fin 2 → ℝ))
    (hG : ∀ p, pillowMap (G p) = h.onePointCongr (pillowMap p))
    (h1 : ∀ (p q : Fin 2 → ℝ) (n : Fin 2 → ℤ), (∀ i, q i = p i + 2 * n i) →
      ∀ i, G q i = G p i + 2 * ∑ j, (B.1 i j : ℝ) * n j)
    (h2 : ∀ p q : Fin 2 → ℝ, (∀ i, q i = -p i) → ∀ i, G q i = -G p i) : HasLift h B := by
  have h3 : ∀ p, ¬IsLattice p ↔ ¬IsLattice (G p) := fun p => by
    rw [not_iff_not, isLattice_iff, isLattice_iff, hG]
    exact (special_congr hm _).symm
  refine ⟨G.subtype h3, ⟨fun x y n h => h1 _ _ n h, fun x y h => h2 _ _ h⟩, fun x => ?_⟩
  refine OnePoint.coe_injective ((coe_puncMap _).trans ((hG x.1).trans ?_))
  rw [← coe_puncMap]
  rfl

/-! ## Reflected lifts -/

private lemma isLattice_swap {p : Fin 2 → ℝ} (h : IsLattice p) : IsLattice (swapCoord p) := by
  obtain ⟨n, hn⟩ := h
  exact ⟨![n 1, n 0], fun i => by fin_cases i; exacts [hn 1, hn 0]⟩

private lemma swapCoord_swapCoord (p : Fin 2 → ℝ) : swapCoord (swapCoord p) = p :=
  funext fun i => by fin_cases i <;> rfl

private lemma isLattice_swap_iff (p : Fin 2 → ℝ) : IsLattice (swapCoord p) ↔ IsLattice p :=
  ⟨fun h => swapCoord_swapCoord p ▸ isLattice_swap h, isLattice_swap⟩

private def swapPunc : PuncturedPlane ≃ₜ PuncturedPlane where
  toFun x := ⟨swapCoord x.1, fun h => x.2 ((isLattice_swap_iff x.1).1 h)⟩
  invFun x := ⟨swapCoord x.1, fun h => x.2 ((isLattice_swap_iff x.1).1 h)⟩
  left_inv x := Subtype.ext (swapCoord_swapCoord x.1)
  right_inv x := Subtype.ext (swapCoord_swapCoord x.1)
  continuous_toFun := (continuous_swapCoord.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_swapCoord.comp continuous_subtype_val).subtype_mk _

private lemma covers_swapPunc : PunctureCovers swapPunc fun n => ![n 1, n 0] :=
  ⟨fun x y n h i => by fin_cases i; exacts [h 1, h 0],
    fun x y h i => by fin_cases i; exacts [h 1, h 0]⟩

private lemma exists_mirrorPunc (hm : mirrorPlane '' markedPoints = markedPoints) :
    ∃ G : PuncturedPlane ≃ₜ PuncturedPlane, PunctureCovers G id ∧
      ∀ x, puncMap (G x) = mirrorPlane (puncMap (swapPunc x)) := by
  obtain ⟨G, hG, h1, h2⟩ := exists_mirrorLift
  have h3 : ∀ p, ¬IsLattice p ↔ ¬IsLattice (G p) := fun p => by
    rw [not_iff_not, isLattice_iff (G p), hG, ← isLattice_swap_iff, isLattice_iff]
    exact (special_congr hm _).symm
  refine ⟨G.subtype h3, ⟨fun x y n h => h1 _ _ n h, fun x y h => h2 _ _ h⟩, fun x => ?_⟩
  refine OnePoint.coe_injective ((coe_puncMap _).trans ((hG x.1).trans ?_))
  have h4 : pillowMap (swapCoord x.1) = (puncMap (swapPunc x) : OnePoint ℂ) :=
    (coe_puncMap (swapPunc x)).symm
  rw [h4]
  rfl

/-- The reflection preserves the set of marked points. -/
theorem image_mirror : mirrorPlane '' markedPoints = markedPoints := by
  have h1 : mirrorPlane (-1) = 3 := by rw [mirrorPlane_apply, map_neg, map_one]; norm_num
  have h2 : mirrorPlane 1 = 1 := by rw [mirrorPlane_apply, map_one]; norm_num
  have h3 : mirrorPlane 3 = -1 := by rw [mirrorPlane_apply, Complex.conj_ofNat]; norm_num
  rw [markedPoints, Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton, h1, h2, h3]
  ext w
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

/-- If `h` has a lift with the matrix `B`, then its conjugate by the reflection `w ↦ 2 - conj w` has
a lift with the matrix `C` that is obtained from `B` by the exchange of the two coordinates. -/
theorem HasLift.mirrorPlane {h : ℂ ≃ₜ ℂ} {B C : Matrix.SpecialLinearGroup (Fin 2) ℤ}
    (hh : HasLift h B) (hC : C.1 = !![B.1 1 1, B.1 1 0; B.1 0 1, B.1 0 0]) :
    HasLift (StableKnotVolume.mirrorPlane * h * StableKnotVolume.mirrorPlane) C := by
  obtain ⟨F, hF, h1⟩ := hh
  obtain ⟨G, hG, h2⟩ := exists_mirrorPunc image_mirror
  rw [isPillowLift_iff] at hF
  refine ⟨G * swapPunc * F * swapPunc * G⁻¹, ?_, fun x => ?_⟩
  · rw [isPillowLift_iff]
    have h3 := (((hG.comp covers_swapPunc).comp hF).comp covers_swapPunc).comp
      (hG.symm (N := id) fun _ => rfl)
    have h6 : C.1.mulVec = (((id ∘ fun n : Fin 2 → ℤ => ![n 1, n 0]) ∘ B.1.mulVec) ∘
        fun n => ![n 1, n 0]) ∘ id := by
      funext n i
      fin_cases i <;> simp [hC, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
    rw [h6]
    exact h3
  · simp only [Homeomorph.mul_apply, Homeomorph.inv_apply]
    have h4 : ∀ y, swapPunc (swapPunc y) = y := fun y => swapPunc.left_inv y
    have h5 : puncMap (swapPunc (G.symm x)) = StableKnotVolume.mirrorPlane (puncMap x) := by
      rw [← mirrorPlane_mirrorPlane (puncMap (swapPunc (G.symm x))), ← h2, G.apply_symm_apply]
    rw [h2, h4, h1, h5]

end StableKnotVolume
