/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EntropyBoundsVolumePuncturedTorusBundles.AffineGroup
public import Mathlib.Topology.Instances.AddCircle.Real
public import Mathlib.Topology.Order.ProjIcc

/-!
# The once-punctured torus bundle as a quotient of `(ℝ² - ℤ²) × ℝ`

`M_B` is the quotient of `(ℝ² - ℤ²) × ℝ` by the group of the maps `(x, t) ↦ (B ^ k x + n, t - k)`.
Conjugate matrices, also by a matrix of determinant `-1`, have homeomorphic mapping tori.
-/

@[expose] public section

noncomputable section

open Topology Set

namespace StableKnotVolume

/-! ## The punctured torus as a quotient of the punctured plane -/

theorem coe_circle_eq_iff (a b : ℝ) : (a : UnitAddCircle) = b ↔ ∃ n : ℤ, a = b + n := by
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  exact exists_congr fun n => by rw [zsmul_eq_mul, mul_one]; constructor <;> intro h <;> linarith

/-- The projection `ℝ² - ℤ² → T` to the once-punctured torus. -/
def toTorus (x : PuncturedPlane) : PuncturedTorus :=
  ⟨fun i => (x.1 i : UnitAddCircle), fun h => x.2 (by
    have : ∀ i, ∃ n : ℤ, x.1 i = n := fun i => by
      have h1 : (x.1 i : UnitAddCircle) = ((0 : ℝ) : UnitAddCircle) := congrFun h i
      simpa using (coe_circle_eq_iff _ _).mp h1
    choose n hn using this
    exact ⟨n, hn⟩)⟩

theorem toTorus_eq_iff (x y : PuncturedPlane) :
    toTorus x = toTorus y ↔ ∃ n : Fin 2 → ℤ, ∀ i, x.1 i = y.1 i + n i := by
  constructor
  · intro h
    have : ∀ i, ∃ n : ℤ, x.1 i = y.1 i + n := fun i =>
      (coe_circle_eq_iff _ _).mp (congrFun (congrArg Subtype.val h) i)
    choose n hn using this
    exact ⟨n, hn⟩
  · rintro ⟨n, hn⟩
    exact Subtype.ext (funext fun i => (coe_circle_eq_iff _ _).mpr ⟨n i, hn i⟩)

theorem isOpenQuotientMap_toTorus : IsOpenQuotientMap toTorus := by
  have h0 : IsOpenQuotientMap fun (x : Fin 2 → ℝ) (i : Fin 2) => (x i : UnitAddCircle) :=
    IsOpenQuotientMap.piMap fun _ => QuotientAddGroup.isOpenQuotientMap_mk
  have hp : ∀ x : Fin 2 → ℝ, (fun i => (x i : UnitAddCircle)) ≠ 0 →
      ¬∃ n : Fin 2 → ℤ, ∀ i, x i = n i := by
    rintro x hx ⟨n, hn⟩
    refine hx (funext fun i => ?_)
    have := (coe_circle_eq_iff (x i) 0).mpr ⟨n i, by rw [hn i, zero_add]⟩
    simpa using this
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨y, hy⟩
    obtain ⟨x, rfl⟩ := h0.surjective y
    exact ⟨⟨x, hp x hy⟩, rfl⟩
  · exact (h0.continuous.comp continuous_subtype_val).subtype_mk _
  · intro W hW
    obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.mp hW
    refine isOpen_induced_iff.mpr ⟨_, h0.isOpenMap V hV, ?_⟩
    ext ⟨y, hy⟩; constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hp x hy⟩, hx, rfl⟩
    · rintro ⟨x, hx, h⟩
      exact ⟨x.1, hx, congrArg Subtype.val h⟩

theorem coe_sum (M : Matrix (Fin 2) (Fin 2) ℤ) (x : Fin 2 → ℝ) (i : Fin 2) :
    ((∑ j, (M i j : ℝ) * x j : ℝ) : UnitAddCircle) = ∑ j, M i j • (x j : UnitAddCircle) := by
  rw [Fin.sum_univ_two, Fin.sum_univ_two, AddCircle.coe_add, ← AddCircle.coe_zsmul,
    ← AddCircle.coe_zsmul, zsmul_eq_mul, zsmul_eq_mul]

/-! ## The projection to the mapping torus -/

section Projection

variable (B : Matrix.SpecialLinearGroup (Fin 2) ℤ)

/-- The linear map `(x, t) ↦ (B ^ m x, t)`. -/
def power (m : ℤ) : Aff := ⟨B ^ m, 0, 0⟩

/-- `(x, t) ↦ [B ^ m x, t - m]`, for `t` in `[m, m + 1]`. -/
def bundleStrip (m : ℤ) (z : PuncturedPlane × ℝ) : MappingTorus B :=
  Quot.mk _ (toTorus (power B m • z).1, projIcc 0 1 zero_le_one (z.2 - m))

theorem continuous_bundleStrip (m : ℤ) : Continuous (bundleStrip B m) := by
  refine continuous_quot_mk.comp (Continuous.prodMk ?_ ?_)
  · exact isOpenQuotientMap_toTorus.continuous.comp
      (continuous_fst.comp (continuous_const_smul (power B m)))
  · exact continuous_projIcc.comp (continuous_snd.sub continuous_const)

theorem bundleStrip_eq (m : ℤ) (z : PuncturedPlane × ℝ) (hz : z.2 = m) :
    bundleStrip B (m - 1) z = bundleStrip B m z := by
  refine Quot.sound ⟨?_, ?_, fun i => ?_⟩
  · change projIcc 0 1 zero_le_one (z.2 - ((m - 1 : ℤ) : ℝ)) = 1
    rw [hz]
    exact projIcc_of_right_le _ (by push_cast; linarith)
  · change projIcc 0 1 zero_le_one (z.2 - (m : ℝ)) = 0
    rw [hz]
    exact projIcc_of_le_left _ (by linarith)
  · change (((power B m • z).1.1 i : ℝ) : UnitAddCircle) =
      ∑ j, B.1 i j • (((power B (m - 1) • z).1.1 j : ℝ) : UnitAddCircle)
    rw [← coe_sum]
    have h : power B m • z = (⟨B, 0, 0⟩ : Aff) • (power B (m - 1) • z) := by
      rw [← mul_smul]
      congr 1
      refine Aff.ext ?_ (funext fun i => ?_) ?_
      · change B ^ m = B * B ^ (m - 1)
        rw [← zpow_one_add]; congr 1; ring
      · simp [power]
      · simp [power]
    rw [h, Aff.smul_fst]
    simp

/-- The projection `(ℝ² - ℤ²) × ℝ → M_B`. -/
def bundleProj (z : PuncturedPlane × ℝ) : MappingTorus B := bundleStrip B ⌊z.2⌋ z

theorem continuous_bundleProj : Continuous (bundleProj B) := by
  rw [continuous_iff_continuousAt]
  intro z
  set m := ⌊z.2⌋ with hm
  have h1 : Continuous fun w : PuncturedPlane × ℝ =>
      if w.2 ≤ m then bundleStrip B (m - 1) w else bundleStrip B m w :=
    Continuous.if_le (continuous_bundleStrip B _) (continuous_bundleStrip B _) continuous_snd
      continuous_const
      fun w hw => bundleStrip_eq B m w hw
  refine h1.continuousAt.congr ?_
  have h2 : {w : PuncturedPlane × ℝ | (m - 1 : ℝ) < w.2 ∧ w.2 < m + 1} ∈ 𝓝 z := by
    refine IsOpen.mem_nhds ?_ ⟨?_, ?_⟩
    · exact (isOpen_lt continuous_const continuous_snd).inter
        (isOpen_lt continuous_snd continuous_const)
    · have := Int.floor_le z.2; rw [← hm] at this; linarith
    · have := Int.lt_floor_add_one z.2; rwa [← hm] at this
  filter_upwards [h2] with w hw
  unfold bundleProj
  split_ifs with h
  · rcases h.lt_or_eq with h | h
    · have : ⌊w.2⌋ = m - 1 := by
        rw [Int.floor_eq_iff]; push_cast; exact ⟨hw.1.le, by linarith⟩
      rw [this]
    · have : ⌊w.2⌋ = m := by rw [h, Int.floor_intCast]
      rw [this]; exact bundleStrip_eq B m w h
  · have : ⌊w.2⌋ = m := by
      rw [Int.floor_eq_iff]; exact ⟨(not_le.mp h).le, hw.2⟩
    rw [this]

theorem bundleProj_smul {g : Aff} (hg : g ∈ torusGroup B) (z : PuncturedPlane × ℝ) :
    bundleProj B (g • z) = bundleProj B z := by
  have hg' : g.C = B ^ g.k := hg
  have h1 : ⌊(g • z).2⌋ = ⌊z.2⌋ - g.k := by rw [Aff.smul_snd, Int.floor_sub_intCast]
  unfold bundleProj bundleStrip
  rw [h1]
  refine congrArg (Quot.mk _) (Prod.ext ?_ ?_)
  · rw [toTorus_eq_iff]
    refine ⟨fun i => ∑ j, (B ^ (⌊z.2⌋ - g.k)).1 i j * g.n j, fun i => ?_⟩
    have h : power B (⌊z.2⌋ - g.k) * g =
        ⟨B ^ ⌊z.2⌋, fun i => ∑ j, (B ^ (⌊z.2⌋ - g.k)).1 i j * g.n j, g.k⟩ := by
      refine Aff.ext ?_ (funext fun i => ?_) ?_
      · change B ^ (⌊z.2⌋ - g.k) * g.C = B ^ ⌊z.2⌋
        rw [hg', ← zpow_add]; congr 1; ring
      · simp [power]
      · simp [power]
    rw [← mul_smul, h, Aff.smul_fst, Aff.smul_fst]
    simp [power]
  · change projIcc 0 1 zero_le_one ((g • z).2 - _) = projIcc 0 1 zero_le_one (z.2 - _)
    rw [Aff.smul_snd]; congr 1; push_cast; ring

/-- The orbit relation of `torusGroup B`. -/
abbrev bundleSetoid : Setoid (PuncturedPlane × ℝ) :=
  MulAction.orbitRel (torusGroup B) (PuncturedPlane × ℝ)

/-- The class of `(x, s)` in the quotient by `torusGroup B`, for a point `[x, s]` of `M_B`. -/
def bundleInv : MappingTorus B →
    Quotient (bundleSetoid B) :=
  Quot.lift (fun p => Quotient.mk (bundleSetoid B)
    (Function.surjInv isOpenQuotientMap_toTorus.surjective p.1, (p.2 : ℝ))) (by
    rintro ⟨x, s⟩ ⟨y, t⟩ ⟨h1, h2, h3⟩
    simp only at h1 h2 h3
    subst h1 h2
    refine Quotient.sound (s := bundleSetoid B) ?_
    set x' := Function.surjInv isOpenQuotientMap_toTorus.surjective x with hx'
    set y' := Function.surjInv isOpenQuotientMap_toTorus.surjective y with hy'
    have hx : toTorus x' = x := Function.surjInv_eq _ x
    have hy : toTorus y' = y := Function.surjInv_eq _ y
    have h4 : ∀ i, ∃ n : ℤ, y'.1 i = ∑ j, (B.1 i j : ℝ) * x'.1 j + n := by
      intro i
      refine (coe_circle_eq_iff _ _).mp ?_
      rw [coe_sum]
      have h5 := h3 i
      rw [← hx, ← hy] at h5
      exact h5
    choose n hn using h4
    refine (bundleSetoid B).symm' ?_
    refine ⟨⟨⟨B, n, 1⟩, ?_⟩, ?_⟩
    · change B = B ^ (1 : ℤ); rw [zpow_one]
    · refine Prod.ext (Subtype.ext (funext fun i => (hn i).symm)) ?_
      change ((1 : unitInterval) : ℝ) - ((1 : ℤ) : ℝ) = ((0 : unitInterval) : ℝ)
      simp)

theorem bundleInv_mk (x : PuncturedPlane) (s : unitInterval) :
    bundleInv B (Quot.mk _ (toTorus x, s)) = Quotient.mk (bundleSetoid B) (x, (s : ℝ)) := by
  refine Quotient.sound (s := bundleSetoid B) ?_
  have h : toTorus (Function.surjInv isOpenQuotientMap_toTorus.surjective (toTorus x)) =
    toTorus x := Function.surjInv_eq _ _
  obtain ⟨n, hn⟩ := (toTorus_eq_iff _ _).mp h
  refine ⟨⟨⟨1, n, 0⟩, by change (1 : Matrix.SpecialLinearGroup (Fin 2) ℤ) = B ^ (0 : ℤ); simp⟩, ?_⟩
  refine Prod.ext (Subtype.ext (funext fun i => ?_)) ?_
  · rw [hn i]
    change (⟨1, n, 0⟩ : Aff).plane x.1 i = _
    unfold Aff.plane
    rw [Matrix.SpecialLinearGroup.coe_one]
    simp [Matrix.one_apply]
  · change (s : ℝ) - ((0 : ℤ) : ℝ) = s
    simp

theorem bundleInv_bundleProj (z : PuncturedPlane × ℝ) :
    bundleInv B (bundleProj B z) = Quotient.mk (bundleSetoid B) z := by
  unfold bundleProj bundleStrip
  rw [bundleInv_mk]
  refine Quotient.sound (s := bundleSetoid B) ⟨⟨⟨B ^ ⌊z.2⌋, 0, ⌊z.2⌋⟩, rfl⟩, Prod.ext rfl ?_⟩
  change z.2 - (⌊z.2⌋ : ℝ) = (projIcc 0 1 zero_le_one (z.2 - ⌊z.2⌋) : unitInterval)
  have h1 := Int.floor_le z.2
  have h2 := Int.lt_floor_add_one z.2
  rw [projIcc_of_mem zero_le_one ⟨by linarith, by linarith⟩]

theorem bundleProj_eq_iff (z z' : PuncturedPlane × ℝ) :
    bundleProj B z = bundleProj B z' ↔ ∃ g ∈ torusGroup B, z = g • z' := by
  constructor
  · intro h
    have h1 := congrArg (bundleInv B) h
    rw [bundleInv_bundleProj, bundleInv_bundleProj] at h1
    obtain ⟨⟨g, hg⟩, h2⟩ := Quotient.exact (s := bundleSetoid B) h1
    exact ⟨g, hg, h2.symm⟩
  · rintro ⟨g, hg, rfl⟩
    exact bundleProj_smul B hg z'

theorem bundleProj_of_mem (x : PuncturedPlane) (s : unitInterval) :
    bundleProj B (x, s) = Quot.mk _ (toTorus x, s) := by
  have h : ∀ y, toTorus ((power B 0 • (x, y) : PuncturedPlane × ℝ).1) = toTorus x := by
    intro y
    rw [toTorus_eq_iff]
    refine ⟨0, fun i => ?_⟩
    rw [Aff.smul_fst]
    simp [power, Matrix.one_apply]
  rcases s.2.2.lt_or_eq with h1 | h1
  · have h2 : ⌊(s : ℝ)⌋ = 0 := by rw [Int.floor_eq_iff]; simpa using ⟨s.2.1, h1⟩
    unfold bundleProj bundleStrip
    simp only [h2, h]
    simp
  · have h2 : ⌊(s : ℝ)⌋ = 1 := by rw [h1]; simp
    have h3 := bundleStrip_eq B 1 (x, s) (by simpa using h1)
    unfold bundleProj
    simp only [h2]
    rw [← h3]
    unfold bundleStrip
    simp only [sub_self, h]
    simp

theorem isQuotientMap_bundleProj : IsQuotientMap (bundleProj B) := by
  have h1 : IsQuotientMap ((bundleProj B) ∘
      fun p : PuncturedPlane × unitInterval => (p.1, (p.2 : ℝ))) := by
    have h2 : (bundleProj B) ∘ (fun p : PuncturedPlane × unitInterval => (p.1, (p.2 : ℝ))) =
        Quot.mk (torusGlue B) ∘ Prod.map toTorus id := funext fun p => bundleProj_of_mem B p.1 p.2
    rw [h2]
    exact isQuotientMap_quot_mk.comp
      (isOpenQuotientMap_toTorus.prodMap IsOpenQuotientMap.id).isQuotientMap
  exact IsQuotientMap.of_comp (by fun_prop) (continuous_bundleProj B) h1

/-- `M_B` is the quotient of `(ℝ² - ℤ²) × ℝ` by the free and properly discontinuous action of
`torusGroup B`. -/
theorem isQuotientCoveringMap_bundleProj : IsQuotientCoveringMap (bundleProj B) (torusGroup B) :=
  isQuotientCoveringMap_of_group (fun _ => torusGroup_free) (isQuotientMap_bundleProj B)
    (bundleProj_eq_iff B)

end Projection

/-! ## Conjugate monodromies -/

/-- The endomorphism of the torus given by an integral matrix. -/
def torusLin (M : Matrix (Fin 2) (Fin 2) ℤ) (x : Fin 2 → UnitAddCircle) : Fin 2 → UnitAddCircle :=
  fun i => ∑ j, M i j • x j

theorem torusLin_mul (M N : Matrix (Fin 2) (Fin 2) ℤ) (x : Fin 2 → UnitAddCircle) :
    torusLin (M * N) x = torusLin M (torusLin N x) := by
  funext i
  simp only [torusLin, Matrix.mul_apply, Fin.sum_univ_two, smul_add, add_smul, mul_smul]
  abel

theorem torusLin_one (x : Fin 2 → UnitAddCircle) : torusLin 1 x = x := by
  funext i
  fin_cases i <;> simp [torusLin, Matrix.one_apply]

theorem continuous_torusLin (M : Matrix (Fin 2) (Fin 2) ℤ) : Continuous (torusLin M) := by
  unfold torusLin
  exact continuous_pi fun i => continuous_finsetSum _ fun j _ => (continuous_apply j).zsmul _

theorem torusLin_ne_zero {M N : Matrix (Fin 2) (Fin 2) ℤ} (h : N * M = 1) (x : PuncturedTorus) :
    torusLin M x.1 ≠ 0 := by
  intro h1
  apply x.2
  rw [← torusLin_one x.1, ← h, torusLin_mul, h1]
  funext i; simp [torusLin]

/-- The map of mapping tori induced by an integer matrix `M` with `M A = B M` that has an integer
matrix `N` as a left inverse. -/
def bundleMap {A B : Matrix.SpecialLinearGroup (Fin 2) ℤ} (M N : Matrix (Fin 2) (Fin 2) ℤ)
    (h : N * M = 1) (hM : M * A.1 = B.1 * M) : MappingTorus A → MappingTorus B :=
  Quot.map (fun p => (⟨torusLin M p.1.1, torusLin_ne_zero h p.1⟩, p.2)) (by
    rintro p q ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun i => ?_⟩
    have h4 : q.1.1 = torusLin A.1 p.1.1 := funext h3
    change torusLin M q.1.1 i = torusLin B.1 (torusLin M p.1.1) i
    rw [h4, ← torusLin_mul, ← torusLin_mul, hM])

theorem continuous_bundleMap {A B : Matrix.SpecialLinearGroup (Fin 2) ℤ}
    (M N : Matrix (Fin 2) (Fin 2) ℤ) (h : N * M = 1) (hM : M * A.1 = B.1 * M) :
    Continuous (bundleMap (A := A) (B := B) M N h hM) := by
  refine continuous_quot_lift _ (continuous_quot_mk.comp (Continuous.prodMk ?_ continuous_snd))
  exact ((continuous_torusLin M).comp (continuous_subtype_val.comp continuous_fst)).subtype_mk _

/-- Conjugate matrices have homeomorphic mapping tori, by a homeomorphism that maps each fibre to
the fibre over the same point of the circle. The conjugating matrix may have determinant `-1`. -/
theorem mappingTorus_homeomorph_of_conj {A B : Matrix.SpecialLinearGroup (Fin 2) ℤ}
    (P : GL (Fin 2) ℤ) (h : P.1 * A.1 * (P⁻¹).1 = B.1) :
    ∃ e : MappingTorus A ≃ₜ MappingTorus B, ∀ t, e '' fibre A t = fibre B t := by
  have h1 : (P⁻¹).1 * P.1 = 1 := P.inv_mul
  have h2 : P.1 * (P⁻¹).1 = 1 := P.mul_inv
  have h3 : P.1 * A.1 = B.1 * P.1 := by rw [← h, Matrix.mul_assoc, h1, Matrix.mul_one]
  have h4 : (P⁻¹).1 * B.1 = A.1 * (P⁻¹).1 := by
    rw [← h, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h1, Matrix.one_mul]
  refine ⟨{ toFun := bundleMap P.1 (P⁻¹).1 h1 h3
            invFun := bundleMap (P⁻¹).1 P.1 h2 h4
            left_inv := ?_
            right_inv := ?_
            continuous_toFun := continuous_bundleMap _ _ _ _
            continuous_invFun := continuous_bundleMap _ _ _ _ }, fun t => ?_⟩
  · rintro ⟨p⟩
    refine congrArg (Quot.mk _) (Prod.ext (Subtype.ext ?_) rfl)
    change torusLin (P⁻¹).1 (torusLin P.1 p.1.1) = p.1.1
    rw [← torusLin_mul, h1, torusLin_one]
  · rintro ⟨p⟩
    refine congrArg (Quot.mk _) (Prod.ext (Subtype.ext ?_) rfl)
    change torusLin P.1 (torusLin (P⁻¹).1 p.1.1) = p.1.1
    rw [← torusLin_mul, h2, torusLin_one]
  · ext m; constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨_, rfl⟩
    · rintro ⟨x, rfl⟩
      refine ⟨_, ⟨⟨torusLin (P⁻¹).1 x.1, torusLin_ne_zero h2 x⟩, rfl⟩, ?_⟩
      refine congrArg (Quot.mk _) (Prod.ext (Subtype.ext ?_) rfl)
      change torusLin P.1 (torusLin (P⁻¹).1 x.1) = x.1
      rw [← torusLin_mul, h2, torusLin_one]

end StableKnotVolume
