/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EntropyBoundsVolumePuncturedTorusBundles.HypMeasure
public import Mathlib.Topology.Algebra.ConstMulAction

/-!
# The volume of a hyperbolic 3-manifold

A group of isometries that acts freely and properly discontinuously on hyperbolic 3-space is
countable and preserves the volume. So the volume of a hyperbolic 3-manifold is positive, and by
the Mostow-Prasad rigidity theorem it depends only on the homeomorphism type.
-/

@[expose] public section

noncomputable section

namespace StableKnotVolume

open MeasureTheory Set

/-! ## The action of a hyperbolic group -/

namespace IsHyperbolicGroup

variable {Γ : Subgroup (Equiv.Perm H3)}

/-- A hyperbolic group acts by continuous maps. -/
theorem continuousConstSMul (h : IsHyperbolicGroup Γ) : ContinuousConstSMul Γ H3 :=
  ⟨fun γ => (h.1 γ.1 γ.2).continuous⟩

/-- A hyperbolic group acts properly discontinuously. -/
theorem properlyDiscontinuousSMul (h : IsHyperbolicGroup Γ) : ProperlyDiscontinuousSMul Γ H3 := by
  refine ⟨fun {K L} hK hL => ?_⟩
  refine Set.Finite.of_finite_image ((h.2.2 _ (hK.union hL)).subset ?_)
    Subtype.val_injective.injOn
  rintro _ ⟨γ, ⟨x, ⟨y, hy, hyx⟩, hx⟩, rfl⟩
  exact ⟨γ.2, x, ⟨y, Or.inl hy, hyx⟩, Or.inr hx⟩

/-- A hyperbolic group acts freely. -/
theorem isCancelSMul (h : IsHyperbolicGroup Γ) : IsCancelSMul Γ H3 :=
  isCancelSMul_iff_eq_one_of_smul_eq.mpr fun γ p hp => Subtype.ext (h.2.1 γ.1 γ.2 p hp)

/-- A hyperbolic group preserves the hyperbolic volume. -/
theorem smulInvariantMeasure (h : IsHyperbolicGroup Γ) : SMulInvariantMeasure Γ H3 hypVol :=
  ⟨fun γ _ hs => (h.1 γ.1 γ.2).measurePreserving.measure_preimage hs.nullMeasurableSet⟩

/-- A hyperbolic group is countable. -/
theorem countable (h : IsHyperbolicGroup Γ) : Countable Γ := by
  have hc : (⋃ n, {g : Equiv.Perm H3 | g ∈ Γ ∧
      (g '' compactCovering H3 n ∩ compactCovering H3 n).Nonempty}).Countable :=
    countable_iUnion fun n => (h.2.2 _ (isCompact_compactCovering H3 n)).countable
  refine (hc.mono fun g hg => ?_).to_subtype
  let p : H3 := ⟨(0, 1), one_pos⟩
  obtain ⟨m, hm⟩ := exists_mem_compactCovering p
  obtain ⟨n, hn⟩ := exists_mem_compactCovering (g p)
  exact mem_iUnion.mpr ⟨max m n, hg, g p,
    ⟨p, compactCovering_subset H3 (le_max_left m n) hm, rfl⟩,
    compactCovering_subset H3 (le_max_right m n) hn⟩

end IsHyperbolicGroup

/-! ## The volume -/

/-- The volume of a complete hyperbolic 3-manifold of finite volume is positive. -/
theorem HasHypVolume.pos {X : Type} [TopologicalSpace X] {v : ℝ} (h : HasHypVolume X v) :
    0 < v := by
  obtain ⟨Γ, hΓ, ⟨F, hF, hv⟩, -⟩ := h
  have := hΓ.countable
  have := hΓ.smulInvariantMeasure
  have hne : hypVol ≠ 0 := fun h0 =>
    hypVol_ne_zero_of_isOpen isOpen_univ ⟨⟨(0, 1), one_pos⟩, trivial⟩ (by rw [h0]; rfl)
  have h1 := hF.measure_ne_zero hne
  rwa [hv, Ne, ENNReal.ofReal_eq_zero, not_le] at h1

/-- Given Mostow-Prasad rigidity, all complete hyperbolic metrics of finite volume on a space have
the same volume. -/
theorem HasHypVolume.unique (mp : MostowPrasadRigidity) {X : Type} [TopologicalSpace X] {v w : ℝ}
    (hv : HasHypVolume X v) (hw : HasHypVolume X w) : v = w := by
  have hv0 := hv.pos
  have hw0 := hw.pos
  obtain ⟨Γ₁, h₁, ⟨F₁, hF₁, hv⟩, ⟨e₁⟩⟩ := hv
  obtain ⟨Γ₂, h₂, ⟨F₂, hF₂, hw⟩, ⟨e₂⟩⟩ := hw
  obtain ⟨g, hg, hconj⟩ := mp Γ₁ Γ₂ h₁ h₂ ⟨v, F₁, hF₁, hv⟩ ⟨w, F₂, hF₂, hw⟩ ⟨e₁.symm.trans e₂⟩
  have := h₂.countable
  have := h₂.smulInvariantMeasure
  have := h₂.continuousConstSMul
  let e : Γ₂ ≃ Γ₁ :=
    { toFun := fun γ => ⟨g⁻¹ * γ.1 * g, (hconj _).mpr (by
        rw [show g * (g⁻¹ * γ.1 * g) * g⁻¹ = γ.1 by group]; exact γ.2)⟩
      invFun := fun γ => ⟨g * γ.1 * g⁻¹, (hconj _).mp γ.2⟩
      left_inv := fun γ => Subtype.ext (by group)
      right_inv := fun γ => Subtype.ext (by group) }
  have hF : IsFundamentalDomain Γ₂ (g '' F₁) hypVol := by
    refine hF₁.image_of_equiv g hg.inv.measurePreserving.quasiMeasurePreserving e fun γ x => ?_
    show (g * (g⁻¹ * γ.1 * g)) x = (γ.1 * g) x
    congr 1
    group
  have h3 : hypVol (g '' F₁) = hypVol F₁ := by
    rw [g.image_eq_preimage_symm]
    exact hg.inv.measurePreserving.measure_preimage hF₁.nullMeasurableSet
  have h4 := hF.measure_eq hF₂
  rwa [h3, hv, hw, ENNReal.ofReal_eq_ofReal_iff hv0.le hw0.le] at h4

/-- A space homeomorphic to one that carries a complete hyperbolic metric of finite volume `v`
carries such a metric. -/
theorem hasHypVolume_of_homeomorph {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) {v : ℝ} (h : HasHypVolume X v) : HasHypVolume Y v := by
  obtain ⟨Γ, h1, h2, ⟨f⟩⟩ := h
  exact ⟨Γ, h1, h2, ⟨e.symm.trans f⟩⟩

/-- Given Mostow-Prasad rigidity, `vol X` is the volume of every complete hyperbolic metric of
finite volume on `X`. -/
theorem vol_eq (mp : MostowPrasadRigidity) {X : Type} [TopologicalSpace X] {v : ℝ}
    (h : HasHypVolume X v) : vol X = v := by
  have : {w : ℝ | HasHypVolume X w} = {v} :=
    Set.eq_singleton_iff_unique_mem.mpr ⟨h, fun w hw => HasHypVolume.unique mp hw h⟩
  rw [vol, this, csInf_singleton]

/-- Homeomorphic spaces have the same volume. -/
theorem vol_congr {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) :
    vol X = vol Y := by
  unfold vol
  congr 1
  ext v
  exact ⟨hasHypVolume_of_homeomorph e, hasHypVolume_of_homeomorph e.symm⟩

end StableKnotVolume
