/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Topology.Covering.Quotient
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Tactic.Group
public import Mathlib.Topology.Homotopy.Lifting

/-!
# A quotient by a subgroup covers the quotient by the group

Let `G` act on a space `Z` such that `p : Z → X` is a quotient covering map, and let `H` be a
subgroup of `G`. Then `Z / H → X` is a covering map. The subgroup need not be normal, so this map
is in general not the quotient by a group action.
-/

@[expose] public section

open Topology Set

namespace StableKnotVolume

variable {Z X Y Γ : Type*} [TopologicalSpace Z] [TopologicalSpace X] [TopologicalSpace Y]
  [Group Γ] [MulAction Γ Z] {G H : Subgroup Γ} {p : Z → X} {q : Z → Y} {f : Y → X}

/-- Let `H ≤ G` be groups acting on `Z`, where the action of `G` is free and properly discontinuous.
If `p` and `q` are the quotient maps by `G` and by `H`, then the induced map `f` is a covering
map. -/
theorem isCoveringMap_of_subgroup (hp : IsQuotientCoveringMap p G) (hq : IsOpenQuotientMap q)
    (hHG : H ≤ G) (hqH : ∀ z z', q z = q z' ↔ ∃ h ∈ H, z = h • z') (hf : ∀ z, f (q z) = p z) :
    IsCoveringMap f := by
  have hpo := hp.isOpenQuotientMap
  have hcsmul := hp.toContinuousConstSMul
  have hfc : Continuous f := by
    rw [hq.isQuotientMap.continuous_iff]
    exact hpo.continuous.congr fun z => (hf z).symm
  have hfo : IsOpenMap f := by
    intro W hW
    have : f '' W = p '' (q ⁻¹' W) := by
      ext x; constructor
      · rintro ⟨y, hy, rfl⟩
        obtain ⟨z, rfl⟩ := hq.surjective y
        exact ⟨z, hy, (hf z).symm⟩
      · rintro ⟨z, hz, rfl⟩; exact ⟨q z, hz, hf z⟩
    rw [this]
    exact hpo.isOpenMap _ (hW.preimage hq.continuous)
  have hpG : ∀ (g : Γ) (_ : g ∈ G) z, p (g • z) = p z := fun g hg z =>
    hp.apply_eq_iff_mem_orbit.mpr ⟨⟨g, hg⟩, rfl⟩
  have hpG' : ∀ z z', p z = p z' → ∃ g ∈ G, z = g • z' := fun z z' h => by
    obtain ⟨⟨g, hg⟩, h1⟩ := hp.apply_eq_iff_mem_orbit.mp h
    exact ⟨g, hg, h1.symm⟩
  intro x
  obtain ⟨z, rfl⟩ := hpo.surjective x
  obtain ⟨U₀, hU₀, hdisj₀⟩ := hp.disjoint z
  obtain ⟨U, hUU, hU, hzU⟩ := mem_nhds_iff.mp hU₀
  have hdisj : ∀ (g : Γ) (_ : g ∈ G) u u', u ∈ U → u' ∈ U → u = g • u' → g = 1 := by
    intro g hg u u' hu hu' h
    have := hdisj₀ ⟨g, hg⟩ ⟨u, ⟨u', hUU hu', h.symm⟩, hUU hu⟩
    exact congrArg Subtype.val this
  let ι := f ⁻¹' {p z}
  let : TopologicalSpace ι := ⊥
  have : DiscreteTopology ι := ⟨rfl⟩
  have : Nonempty ι := ⟨⟨q z, hf z⟩⟩
  have : Nonempty (X → Y) := ⟨fun _ => q z⟩
  let S : ι → Set Y := fun y => q '' {w | ∃ g ∈ G, q (g • z) = y.1 ∧ g⁻¹ • w ∈ U}
  have hcs : ∀ g ∈ G, Continuous fun w : Z => g • w := fun g hg =>
    hcsmul.continuous_const_smul (⟨g, hg⟩ : G)
  have hS : ∀ y, IsOpen (S y) := by
    intro y
    refine hq.isOpenMap _ ?_
    have : {w | ∃ g ∈ G, q (g • z) = y.1 ∧ g⁻¹ • w ∈ U} =
        ⋃ g : {g : Γ // g ∈ G ∧ q (g • z) = y.1}, (fun w => g.1⁻¹ • w) ⁻¹' U := by
      ext w; simp [and_assoc]
    rw [this]
    exact isOpen_iUnion fun g => hU.preimage (hcs _ (G.inv_mem g.2.1))
  have key : ∀ g₁ ∈ G, ∀ g₂ ∈ G, ∀ u₁ ∈ U, ∀ u₂ ∈ U, ∀ h ∈ G, g₁ • u₁ = h • g₂ • u₂ →
      g₁ = h * g₂ := by
    intro g₁ h₁ g₂ h₂ u₁ hu₁ u₂ hu₂ h hh he
    have : g₁⁻¹ * (h * g₂) = 1 := by
      refine hdisj _ (G.mul_mem (G.inv_mem h₁) (G.mul_mem hh h₂)) u₁ u₂ hu₁ hu₂ ?_
      rw [mul_smul, mul_smul, ← he, inv_smul_smul]
    exact (inv_mul_eq_one.mp this)
  have hsurj : ∀ y, (S y).SurjOn f (p '' U) := by
    rintro ⟨y, hy⟩ _ ⟨u, hu, rfl⟩
    obtain ⟨w, rfl⟩ := hq.surjective y
    have hy' : p w = p z := by rw [← hf]; exact hy
    obtain ⟨g, hg, rfl⟩ := hpG' _ _ hy'
    exact ⟨q (g • u), ⟨g • u, ⟨g, hg, rfl, by rwa [inv_smul_smul]⟩, rfl⟩, by rw [hf, hpG g hg]⟩
  have hinj : ∀ y, (S y).InjOn f := by
    rintro ⟨y, hy⟩ _ ⟨w₁, ⟨g₁, h₁, e₁, hu₁⟩, rfl⟩ _ ⟨w₂, ⟨g₂, h₂, e₂, hu₂⟩, rfl⟩ he
    obtain ⟨h, hh, h3⟩ := (hqH _ _).mp (e₁.trans e₂.symm)
    have h4 := key g₁ h₁ g₂ h₂ z hzU z hzU h (hHG hh) h3
    rw [hf, hf] at he
    obtain ⟨g, hg, h5⟩ := hpG' _ _ he
    have h6 := key g₁ h₁ g₂ h₂ _ hu₁ _ hu₂ g hg (by rw [smul_inv_smul, smul_inv_smul, h5])
    have h7 : g = h := mul_right_cancel (h6.symm.trans h4)
    exact (hqH _ _).mpr ⟨h, hh, by rw [h5, h7]⟩
  have hdis : Pairwise (Function.onFun Disjoint S) := by
    rintro ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩ hne
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨w₁, ⟨g₁, h₁, e₁, hu₁⟩, rfl⟩ ⟨w₂, ⟨g₂, h₂, e₂, hu₂⟩, he⟩
    obtain ⟨h, hh, h3⟩ := (hqH _ _).mp he
    refine hne (Subtype.ext ?_)
    have h4 := key g₂ h₂ g₁ h₁ _ hu₂ _ hu₁ h (hHG hh) (by rw [smul_inv_smul, smul_inv_smul, h3])
    refine e₁.symm.trans (Eq.trans ?_ e₂)
    rw [h4, mul_smul]
    exact ((hqH _ _).mpr ⟨h, hh, rfl⟩).symm
  have hex : f ⁻¹' (p '' U) ⊆ ⋃ y, S y := by
    rintro y ⟨u, hu, he⟩
    obtain ⟨w, rfl⟩ := hq.surjective y
    rw [hf] at he
    obtain ⟨g, hg, rfl⟩ := hpG' _ _ he.symm
    exact mem_iUnion.mpr ⟨⟨q (g • z), by rw [mem_preimage, hf, hpG g hg]; rfl⟩,
      ⟨g • u, ⟨g, hg, rfl, by rwa [inv_smul_smul]⟩, rfl⟩⟩
  have hopen : ∀ y {W : Set X}, W ⊆ p '' U → (IsOpen W ↔ IsOpen (f ⁻¹' W ∩ S y)) := by
    intro y W hW
    refine ⟨fun h => (h.preimage hfc).inter (hS y), fun h => ?_⟩
    have : W = f '' (f ⁻¹' W ∩ S y) := by
      ext x; constructor
      · intro hx
        obtain ⟨y', hy', rfl⟩ := hsurj y (hW hx)
        exact ⟨y', ⟨hx, hy'⟩, rfl⟩
      · rintro ⟨y', ⟨hx, -⟩, rfl⟩; exact hx
    rw [this]; exact hfo _ h
  exact (IsEvenlyCovered.of_trivialization (t := IsOpen.trivializationDiscrete S (p '' U)
    (hpo.isOpenMap _ hU) hopen hinj hsurj hdis hex) ⟨z, hzU, rfl⟩).to_isEvenlyCovered_preimage

omit [TopologicalSpace Y] in
/-- The number of sheets of the covering map of `isCoveringMap_of_subgroup`: it is the number of
elements of a set `r i` of representatives of `H \ G`. -/
theorem card_fibre_of_subgroup (hp : IsQuotientCoveringMap p G) (hq : Function.Surjective q)
    (hHG : H ≤ G) (hqH : ∀ z z', q z = q z' ↔ ∃ h ∈ H, z = h • z') (hf : ∀ z, f (q z) = p z)
    {ι : Type*} (r : ι → Γ) (hr : ∀ i, r i ∈ G) (hinj : ∀ i j, r i * (r j)⁻¹ ∈ H → i = j)
    (hsurj : ∀ g ∈ G, ∃ i, g * (r i)⁻¹ ∈ H) (x : X) : Nat.card (f ⁻¹' {x}) = Nat.card ι := by
  obtain ⟨z, rfl⟩ := hp.surjective x
  have hfree : ∀ g ∈ G, ∀ z' : Z, z' = g • z' → g = 1 := by
    intro g hg z' h
    obtain ⟨U, hU, h1⟩ := hp.disjoint z'
    exact congrArg Subtype.val
      (h1 ⟨g, hg⟩ ⟨z', ⟨z', mem_of_mem_nhds hU, h.symm⟩, mem_of_mem_nhds hU⟩)
  refine (Nat.card_eq_of_bijective (fun i : ι => (⟨q (r i • z), ?_⟩ : f ⁻¹' {p z})) ⟨?_, ?_⟩).symm
  · rw [mem_preimage, hf]
    exact hp.apply_eq_iff_mem_orbit.mpr ⟨⟨r i, hr i⟩, rfl⟩
  · intro i j hij
    obtain ⟨h, hh, h1⟩ := (hqH _ _).mp (congrArg Subtype.val hij)
    refine hinj i j ?_
    have h2 : h⁻¹ * (r i * (r j)⁻¹) = 1 := by
      refine hfree _ (G.mul_mem (G.inv_mem (hHG hh)) (G.mul_mem (hr i) (G.inv_mem (hr j))))
        (r j • z) ?_
      rw [mul_smul, mul_smul, inv_smul_smul, h1, inv_smul_smul]
    rw [← inv_mul_eq_one.mp h2]; exact hh
  · rintro ⟨y, hy⟩
    obtain ⟨w, rfl⟩ := hq y
    rw [mem_preimage, hf] at hy
    obtain ⟨⟨g, hg⟩, h1⟩ := hp.apply_eq_iff_mem_orbit.mp hy
    obtain ⟨i, hi⟩ := hsurj g hg
    refine ⟨i, Subtype.ext ((hqH _ _).mpr ⟨_, H.inv_mem hi, ?_⟩)⟩
    have h2 : w = g • z := h1.symm
    rw [h2, ← mul_smul]; congr 1; group

end StableKnotVolume
