/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EntropyBoundsVolumePuncturedTorusBundles.HypVolume
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Topology.Algebra.Module.LocallyConvex
public import Mathlib.Topology.Covering.Quotient
public import Mathlib.Topology.Homotopy.Lifting

/-!
# The volume is multiplicative in finite covers

Let `f : Y → X` be a covering with `d ≥ 1` sheets and path connected `Y`. Let `X` be homeomorphic to
`H³ / Γ`, where `Γ` is a group of isometries that acts freely and properly discontinuously and has
covolume `v`. The projection `H³ → X` lifts to a map `F : H³ → Y`,
which is the quotient by the subgroup `Γ'` of all `γ ∈ Γ` with `F ∘ γ = F`. This subgroup has the
index `d` in `Γ`, and `d` translates of a fundamental domain of `Γ` form a fundamental domain of
`Γ'`. So `Y` carries a complete hyperbolic metric of volume `d v`.
-/

@[expose] public section

noncomputable section

namespace StableKnotVolume

open MeasureTheory Set Topology
open scoped Pointwise

/-! ## The topology of hyperbolic 3-space -/

/-- Hyperbolic 3-space is contractible. -/
instance instContractibleSpaceH3 : ContractibleSpace H3 :=
  (convex_halfSpace_gt (𝕜 := ℝ) (f := fun p : ℂ × ℝ => p.2) ⟨fun _ _ => rfl, fun _ _ => rfl⟩
    0).contractibleSpace ⟨(0, 1), one_pos⟩

/-- Hyperbolic 3-space is locally path connected. -/
instance instLocallyPathConnectedSpaceH3 : LocallyPathConnectedSpace H3 :=
  IsOpen.locallyPathConnectedSpace (U := {p : ℂ × ℝ | 0 < p.2})
    (isOpen_lt continuous_const continuous_snd)

/-! ## Lifts of a covering through another covering -/

/-- If a continuous map `F : E → Y` lifts a covering `E → X` through a covering `f : Y → X`, where
`E` is nonempty and `Y` is path connected, then `F` is surjective. -/
private lemma lift_surjective {E X Y : Type*} [TopologicalSpace E] [TopologicalSpace X]
    [TopologicalSpace Y] [PathConnectedSpace Y] {f : Y → X} (hf : IsCoveringMap f) {q : E → X}
    (hq : IsCoveringMap q) {F : E → Y} (hF : Continuous F) (hfF : ∀ p, f (F p) = q p) (p₀ : E) :
    Function.Surjective F := by
  intro y
  let γ := PathConnectedSpace.somePath (F p₀) y
  let γ' : C(unitInterval, X) := (⟨f, hf.continuous⟩ : C(Y, X)).comp γ.toContinuousMap
  have h0 : γ' 0 = q p₀ := by
    show f (γ 0) = q p₀
    rw [γ.source, hfF]
  let δ := hq.liftPath γ' p₀ h0
  have hδ0 : δ 0 = p₀ := hq.liftPath_zero γ' p₀ h0
  have hδ : q ∘ δ = γ' := hq.liftPath_lifts γ' p₀ h0
  have h : F ∘ δ = γ := by
    refine hf.eq_of_comp_eq (hF.comp δ.continuous) γ.continuous ?_ 0 ?_
    · funext t
      show f (F (δ t)) = f (γ t)
      rw [hfF]
      exact congrFun hδ t
    · show F (δ 0) = γ 0
      rw [hδ0, γ.source]
  exact ⟨δ 1, (congrFun h 1).trans γ.target⟩

/-- The elements of `Γ` that do not change the map `F`. -/
private def deckGroup {Y : Type} (Γ : Subgroup (Equiv.Perm H3)) (F : H3 → Y) :
    Subgroup (Equiv.Perm H3) where
  carrier := {γ | γ ∈ Γ ∧ ∀ p, F (γ p) = F p}
  mul_mem' := fun {a b} ha hb =>
    ⟨Γ.mul_mem ha.1 hb.1, fun p => (ha.2 (b p)).trans (hb.2 p)⟩
  one_mem' := ⟨Γ.one_mem, fun _ => rfl⟩
  inv_mem' := fun {a} ha => ⟨Γ.inv_mem ha.1, fun p => by
    rw [← ha.2 (a⁻¹ p)]
    exact congrArg F (a.apply_symm_apply p)⟩

/-- A subgroup of a hyperbolic group is hyperbolic. -/
theorem IsHyperbolicGroup.mono {Γ Γ' : Subgroup (Equiv.Perm H3)} (h : IsHyperbolicGroup Γ)
    (hle : Γ' ≤ Γ) : IsHyperbolicGroup Γ' :=
  ⟨fun g hg => h.1 g (hle hg), fun g hg => h.2.1 g (hle hg), fun K hK =>
    (h.2.2 K hK).subset fun _ hg => ⟨hle hg.1, hg.2⟩⟩

/-! ## Fundamental domains of subgroups -/

/-- Let `Γ' ≤ Γ`, and let `s i`, for `i` in a finite set, be elements of `Γ` such that every element
of `Γ` is `η * s i` for exactly one pair `η ∈ Γ'` and `i`. If `Γ` is hyperbolic and has covolume
`v`, then `Γ'` has covolume `n v`, where `n` is the number of the `s i`. -/
private lemma hasCovolume_of_transversal {Γ Γ' : Subgroup (Equiv.Perm H3)}
    (hΓ : IsHyperbolicGroup Γ) (hle : Γ' ≤ Γ) {ι : Type*} [Finite ι] {s : ι → Equiv.Perm H3}
    (hs : ∀ i, s i ∈ Γ) (hcov : ∀ γ ∈ Γ, ∃ η ∈ Γ', ∃ i, γ = η * s i)
    (hinj : ∀ η ∈ Γ', ∀ η' ∈ Γ', ∀ i j, η * s i = η' * s j → η = η' ∧ i = j) {v : ℝ}
    (h : HasCovolume Γ v) : HasCovolume Γ' (Nat.card ι * v) := by
  obtain ⟨D, hD, hv⟩ := h
  have := hΓ.countable
  have := hΓ.smulInvariantMeasure
  have := hΓ.continuousConstSMul
  let σ : ι → Γ := fun i => ⟨s i, hs i⟩
  have hdis : ∀ η : Γ', ∀ η' : Γ', ∀ i j, (η ≠ η' ∨ i ≠ j) →
      AEDisjoint hypVol (((⟨η.1, hle η.2⟩ : Γ) * σ i) • D)
        (((⟨η'.1, hle η'.2⟩ : Γ) * σ j) • D) := by
    intro η η' i j hne
    refine hD.aedisjoint fun he => ?_
    obtain ⟨h1, h2⟩ := hinj η.1 η.2 η'.1 η'.2 i j (congrArg Subtype.val he)
    exact hne.elim (fun h => h (Subtype.ext h1)) fun h => h h2
  refine ⟨⋃ i, σ i • D, ⟨?_, ?_, ?_⟩, ?_⟩
  · exact NullMeasurableSet.iUnion fun i => hD.nullMeasurableSet_smul (σ i)
  · filter_upwards [hD.ae_covers] with x hx
    obtain ⟨γ, hγ⟩ := hx
    obtain ⟨η, hη, i, he⟩ := hcov γ⁻¹.1 γ⁻¹.2
    refine ⟨⟨η⁻¹, Γ'.inv_mem hη⟩, mem_iUnion.mpr ⟨i, γ • x, hγ, ?_⟩⟩
    show (s i * γ.1) x = η⁻¹ x
    congr 1
    have he' : γ.1⁻¹ = η * s i := he
    rw [show s i = η⁻¹ * γ.1⁻¹ by rw [he', inv_mul_cancel_left], inv_mul_cancel_right]
  · intro η η' hne
    show AEDisjoint hypVol (η • ⋃ i, σ i • D) (η' • ⋃ i, σ i • D)
    rw [smul_set_iUnion, smul_set_iUnion, AEDisjoint.iUnion_left_iff]
    intro i
    rw [AEDisjoint.iUnion_right_iff]
    intro j
    have := hdis η η' i j (Or.inl hne)
    rwa [mul_smul, mul_smul] at this
  · rw [measure_iUnion₀ (fun i j hij => ?_) fun i => hD.nullMeasurableSet_smul (σ i)]
    · have := Fintype.ofFinite ι
      simp only [measure_smul, hv, tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        Nat.card_eq_fintype_card]
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    · have := hdis 1 1 i j (Or.inr hij)
      have h1 : ∀ i, (⟨(1 : Γ').1, hle (1 : Γ').2⟩ : Γ) * σ i = σ i := fun i =>
        Subtype.ext (one_mul _)
      rwa [h1, h1] at this

/-! ## Finite covers -/

/-- If `X` carries a complete hyperbolic metric of finite volume `v` and `f : Y → X` is a covering
with path connected `Y` and `d ≥ 1` points in every fibre, then `Y` carries a complete hyperbolic
metric of volume `d v`. -/
theorem HasHypVolume.of_covering {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [PathConnectedSpace Y] {f : Y → X} (hf : IsCoveringMap f) {d : ℕ} (hd : 0 < d)
    (hcard : ∀ x, Nat.card (f ⁻¹' {x}) = d) {v : ℝ} (h : HasHypVolume X v) :
    HasHypVolume Y (d * v) := by
  obtain ⟨Γ, hΓ, hcovol, ⟨e⟩⟩ := h
  have := hΓ.continuousConstSMul
  have := hΓ.properlyDiscontinuousSMul
  have := hΓ.isCancelSMul
  let q : H3 → X := e.symm ∘ Quotient.mk (MulAction.orbitRel Γ H3)
  have hq : IsQuotientCoveringMap q Γ :=
    isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul.homeomorph_comp e.symm
  let p₀ : H3 := ⟨(0, 1), one_pos⟩
  have hfin : Finite (f ⁻¹' {q p₀}) := Nat.finite_of_card_ne_zero (by rw [hcard]; exact hd.ne')
  have hne : Nonempty (f ⁻¹' {q p₀}) :=
    (Nat.card_pos_iff.mp (by rw [hcard]; exact hd)).1
  obtain ⟨y₀, hy₀⟩ := hne
  obtain ⟨F, ⟨-, hfF'⟩, -⟩ := hf.existsUnique_continuousMap_lifts
    (⟨q, hq.isCoveringMap.continuous⟩ : C(H3, X)) p₀ y₀ hy₀
  have hfF : ∀ p, f (F p) = q p := fun p => congrFun hfF' p
  have hsurj : Function.Surjective F :=
    lift_surjective hf hq.isCoveringMap F.continuous hfF p₀
  let Γ' := deckGroup Γ F
  have hle : Γ' ≤ Γ := fun _ hγ => hγ.1
  -- the points with the same image are the points of an orbit of `Γ'`
  have horb : ∀ p p' : H3, F p = F p' → ∃ γ ∈ Γ', γ p' = p := by
    intro p p' hpp
    have h1 : q p = q p' := by rw [← hfF, ← hfF, hpp]
    obtain ⟨γ, hγ⟩ := hq.apply_eq_iff_mem_orbit.mp h1
    have hγ' : γ.1 p' = p := hγ
    refine ⟨γ.1, ⟨γ.2, fun x => ?_⟩, hγ'⟩
    have hc : Continuous (F ∘ γ.1) := F.continuous.comp (hΓ.1 γ.1 γ.2).continuous
    refine congrFun (hf.eq_of_comp_eq hc F.continuous ?_ p' ?_) x
    · funext x
      show f (F (γ.1 x)) = f (F x)
      rw [hfF, hfF]
      exact hq.map_smul γ
    · show F (γ.1 p') = F p'
      rw [hγ', hpp]
  -- representatives of the cosets
  have hrep : ∀ y : f ⁻¹' {q p₀}, ∃ γ ∈ Γ, F (γ p₀) = y.1 := by
    rintro ⟨y, hy⟩
    obtain ⟨p, rfl⟩ := hsurj y
    have h1 : q p = q p₀ := by rw [← hfF]; exact hy
    obtain ⟨γ, hγ⟩ := hq.apply_eq_iff_mem_orbit.mp h1
    exact ⟨γ.1, γ.2, congrArg F hγ⟩
  choose s hsΓ hs using hrep
  have hfree : ∀ γ ∈ Γ, ∀ γ' ∈ Γ, γ p₀ = γ' p₀ → γ = γ' := by
    intro γ hγ γ' hγ' h
    refine (inv_mul_eq_one.mp (hΓ.2.1 (γ'⁻¹ * γ) (Γ.mul_mem (Γ.inv_mem hγ') hγ) p₀ ?_)).symm
    show γ'⁻¹ (γ p₀) = p₀
    rw [h]
    exact γ'.symm_apply_apply p₀
  have hcovol' : HasCovolume Γ' (d * v) := by
    rw [← hcard (q p₀)]
    refine hasCovolume_of_transversal hΓ hle hsΓ (fun γ hγ => ?_) (fun η hη η' hη' i j he => ?_)
      hcovol
    · have hy : F (γ p₀) ∈ f ⁻¹' {q p₀} := by
        show f (F (γ p₀)) = q p₀
        rw [hfF]
        exact hq.map_smul (⟨γ, hγ⟩ : Γ)
      obtain ⟨η, hη, h1⟩ := horb (γ p₀) (s ⟨_, hy⟩ p₀) (hs ⟨_, hy⟩).symm
      exact ⟨η, hη, ⟨_, hy⟩, hfree γ hγ _ (Γ.mul_mem (hle hη) (hsΓ _)) h1.symm⟩
    · have hij : i = j := by
        refine Subtype.ext ?_
        rw [← hs i, ← hs j, ← hη.2 (s i p₀), ← hη'.2 (s j p₀)]
        exact congrArg (fun g : Equiv.Perm H3 => F (g p₀)) he
      subst hij
      exact ⟨mul_right_cancel he, rfl⟩
  -- the quotient by `Γ'`
  have hloc : IsLocalHomeomorph F := by
    refine IsLocalHomeomorph.of_comp (g := f) ?_ hf.isLocalHomeomorph F.continuous
    rw [hfF']
    exact hq.isLocalHomeomorph
  have hquot : IsQuotientMap F := hloc.isOpenMap.isQuotientMap F.continuous hsurj
  have hrel : ∀ p p' : H3, (MulAction.orbitRel Γ' H3) p p' → F p = F p' := by
    rintro p p' ⟨γ, rfl⟩
    exact γ.2.2 p'
  have hinv : ∀ p, Quotient.mk (MulAction.orbitRel Γ' H3) (Function.surjInv hsurj (F p)) =
      Quotient.mk _ p := by
    intro p
    obtain ⟨γ, hγ, h1⟩ := horb _ p (Function.surjInv_eq hsurj (F p))
    exact Quotient.sound ⟨⟨γ, hγ⟩, h1⟩
  let E : Y ≃ₜ MulAction.orbitRel.Quotient Γ' H3 :=
    { toFun := fun y => Quotient.mk _ (Function.surjInv hsurj y)
      invFun := Quotient.lift F hrel
      left_inv := fun y => Function.surjInv_eq hsurj y
      right_inv := by rintro ⟨p⟩; exact hinv p
      continuous_toFun := hquot.continuous_iff.mpr <|
        (continuous_quotient_mk' (s := MulAction.orbitRel Γ' H3)).congr fun p => (hinv p).symm
      continuous_invFun := F.continuous.quotient_lift hrel }
  exact ⟨Γ', hΓ.mono hle, hcovol', ⟨E⟩⟩

/-- If a finite group `G` acts on a path connected space `Y` and `f : Y → X` is a covering that is
the quotient by this action, then `Y` carries a complete hyperbolic metric of volume `|G| v` for
every volume `v` of a complete hyperbolic metric of finite volume on `X`. -/
theorem HasHypVolume.of_quotientCovering {X Y G : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [PathConnectedSpace Y] [Group G] [Finite G] [MulAction G Y] {f : Y → X}
    (hf : IsQuotientCoveringMap f G) {v : ℝ} (h : HasHypVolume X v) :
    HasHypVolume Y (Nat.card G * v) := by
  refine h.of_covering hf.isCoveringMap Nat.card_pos fun x => ?_
  obtain ⟨y, hy⟩ := hf.surjective x
  exact Nat.card_congr (hf.fiberEquivGroup ⟨y, hy⟩)

end StableKnotVolume
