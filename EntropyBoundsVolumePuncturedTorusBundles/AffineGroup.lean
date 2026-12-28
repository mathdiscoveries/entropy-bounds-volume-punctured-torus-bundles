/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EntropyBoundsVolumePuncturedTorusBundles.Common
public import EntropyBoundsVolumePuncturedTorusBundles.TowerCovering
public import Mathlib.Algebra.Group.MinimalAxioms
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# The group of affine motions of `(ℝ² - ℤ²) × ℝ`

The maps `(x, t) ↦ (C x + n, t - k)` with `C ∈ SL₂(ℤ)`, `n ∈ ℤ²` and `k ∈ ℤ` form a group. The once
punctured torus bundle `M_B` and the bundle of four-punctured spheres `PillowBundle B` are quotients
of `(ℝ² - ℤ²) × ℝ` by two of its subgroups, `torusGroup B` and `pillowGroup B`.
-/

@[expose] public section

noncomputable section

open Topology Set

namespace StableKnotVolume

/-- The motion `(x, t) ↦ (C x + n, t - k)` of `(ℝ² - ℤ²) × ℝ`. -/
@[ext] structure Aff where
  /-- the linear part -/
  C : Matrix.SpecialLinearGroup (Fin 2) ℤ
  /-- the translation of the plane -/
  n : Fin 2 → ℤ
  /-- the translation of the line -/
  k : ℤ

namespace Aff

private lemma coe_mul_apply (A B : Matrix.SpecialLinearGroup (Fin 2) ℤ) (i j : Fin 2) :
    (A * B).1 i j = A.1 i 0 * B.1 0 j + A.1 i 1 * B.1 1 j := by
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]

private lemma one_apply (i j : Fin 2) :
    (1 : Matrix.SpecialLinearGroup (Fin 2) ℤ).1 i j = if i = j then 1 else 0 := by
  rw [Matrix.SpecialLinearGroup.coe_one, Matrix.one_apply]

instance : Mul Aff := ⟨fun g h => ⟨g.C * h.C, fun i => ∑ j, g.C.1 i j * h.n j + g.n i, g.k + h.k⟩⟩
instance : One Aff := ⟨⟨1, 0, 0⟩⟩
instance : Inv Aff := ⟨fun g => ⟨g.C⁻¹, fun i => -∑ j, g.C⁻¹.1 i j * g.n j, -g.k⟩⟩

@[simp] lemma mul_C (g h : Aff) : (g * h).C = g.C * h.C := rfl
@[simp] lemma mul_n (g h : Aff) (i : Fin 2) :
    (g * h).n i = ∑ j, g.C.1 i j * h.n j + g.n i := rfl
@[simp] lemma mul_k (g h : Aff) : (g * h).k = g.k + h.k := rfl
@[simp] lemma one_C : (1 : Aff).C = 1 := rfl
@[simp] lemma one_n (i : Fin 2) : (1 : Aff).n i = 0 := rfl
@[simp] lemma one_k : (1 : Aff).k = 0 := rfl
@[simp] lemma inv_C (g : Aff) : g⁻¹.C = g.C⁻¹ := rfl
@[simp] lemma inv_n (g : Aff) (i : Fin 2) : g⁻¹.n i = -∑ j, g.C⁻¹.1 i j * g.n j := rfl
@[simp] lemma inv_k (g : Aff) : g⁻¹.k = -g.k := rfl

instance : Group Aff := Group.ofLeftAxioms
  (fun a b c => by
    refine Aff.ext (mul_assoc _ _ _) (funext fun i => ?_) (add_assoc _ _ _)
    simp only [mul_n, mul_C, Fin.sum_univ_two, coe_mul_apply]; ring)
  (fun a => by
    refine Aff.ext (one_mul _) (funext fun i => ?_) (zero_add _)
    fin_cases i <;> simp [one_apply])
  (fun a => by
    refine Aff.ext (inv_mul_cancel _) (funext fun i => ?_) (neg_add_cancel _)
    simp)

/-- The affine map `x ↦ C x + n` of the plane. -/
def plane (g : Aff) (x : Fin 2 → ℝ) : Fin 2 → ℝ := fun i => ∑ j, (g.C.1 i j : ℝ) * x j + g.n i

lemma plane_mul (g h : Aff) (x : Fin 2 → ℝ) : (g * h).plane x = g.plane (h.plane x) := by
  funext i
  simp only [plane, mul_n, mul_C, Fin.sum_univ_two, coe_mul_apply]; push_cast; ring

lemma plane_one (x : Fin 2 → ℝ) : (1 : Aff).plane x = x := by
  funext i
  fin_cases i <;> simp [plane, one_apply]

lemma plane_int (g : Aff) (m : Fin 2 → ℤ) :
    g.plane (fun i => (m i : ℝ)) = fun i => ((∑ j, g.C.1 i j * m j + g.n i : ℤ) : ℝ) := by
  funext i; simp [plane]

lemma continuous_plane (g : Aff) : Continuous g.plane := by unfold plane; fun_prop

lemma plane_punctured (g : Aff) (x : PuncturedPlane) :
    ¬∃ n : Fin 2 → ℤ, ∀ i, g.plane x.1 i = n i := by
  rintro ⟨n, hn⟩
  refine x.2 ⟨fun i => ∑ j, g⁻¹.C.1 i j * n j + g⁻¹.n i, fun i => ?_⟩
  have h : g.plane x.1 = fun i => (n i : ℝ) := funext hn
  have h1 := plane_int g⁻¹ n
  rw [← h, ← plane_mul, inv_mul_cancel, plane_one] at h1
  exact congrFun h1 i

instance : MulAction Aff (PuncturedPlane × ℝ) where
  smul g p := (⟨g.plane p.1.1, g.plane_punctured p.1⟩, p.2 - g.k)
  one_smul p := Prod.ext (Subtype.ext (plane_one _)) (by
    change p.2 - ((0 : ℤ) : ℝ) = p.2; simp)
  mul_smul g h p := Prod.ext (Subtype.ext (plane_mul _ _ _)) (by
    change p.2 - ((g.k + h.k : ℤ) : ℝ) = p.2 - h.k - g.k; push_cast; ring)

lemma smul_fst (g : Aff) (p : PuncturedPlane × ℝ) (i : Fin 2) :
    (g • p).1.1 i = ∑ j, (g.C.1 i j : ℝ) * p.1.1 j + g.n i := rfl
lemma smul_snd (g : Aff) (p : PuncturedPlane × ℝ) : (g • p).2 = p.2 - g.k := rfl

instance : ContinuousConstSMul Aff (PuncturedPlane × ℝ) := ⟨fun g =>
  (Continuous.subtype_mk (g.continuous_plane.comp (continuous_subtype_val.comp continuous_fst))
    _).prodMk (continuous_snd.sub continuous_const)⟩

end Aff

/-! ## The subgroups -/

/-- The group of the maps `(x, t) ↦ (B ^ k x + n, t - k)`. -/
def torusGroup (B : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Subgroup Aff where
  carrier := {g | g.C = B ^ g.k}
  one_mem' := by simp
  mul_mem' {g h} hg hh := by
    simp only [mem_ofPred_eq] at *; rw [Aff.mul_C, Aff.mul_k, hg, hh, zpow_add]
  inv_mem' {g} hg := by simp only [mem_ofPred_eq] at *; rw [Aff.inv_C, Aff.inv_k, hg, zpow_neg]

/-- The group of the maps `(x, t) ↦ (± B ^ k x + 2 n, t - k)`. -/
def pillowGroup (B : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Subgroup Aff where
  carrier := {g | (g.C = B ^ g.k ∨ g.C = -B ^ g.k) ∧ ∀ i, Even (g.n i)}
  one_mem' := by simp
  mul_mem' {g h} hg hh := by
    refine ⟨?_, fun i => ?_⟩
    · rw [Aff.mul_C, Aff.mul_k, zpow_add]
      rcases hg.1 with h1 | h1 <;> rcases hh.1 with h2 | h2 <;> rw [h1, h2] <;> simp
    · rw [Aff.mul_n, Fin.sum_univ_two]
      exact (((hh.2 0).mul_left _).add ((hh.2 1).mul_left _)).add (hg.2 i)
  inv_mem' {g} hg := by
    refine ⟨?_, fun i => ?_⟩
    · rw [Aff.inv_C, Aff.inv_k, zpow_neg]
      rcases hg.1 with h1 | h1 <;> rw [h1]
      · exact Or.inl rfl
      · refine Or.inr (inv_eq_of_mul_eq_one_right ?_)
        simp
    · rw [Aff.inv_n, Fin.sum_univ_two]
      exact (((hg.2 0).mul_left _).add ((hg.2 1).mul_left _)).neg

/-- The group of the maps `(x, t) ↦ (B ^ k x + 2 n, t - k)`. -/
def evenGroup (B : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Subgroup Aff :=
  torusGroup B ⊓ pillowGroup B

/-- The group of the maps `(x, t) ↦ (B ^ k x + n, t - k)` with `k` even. -/
def squareGroup (B : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Subgroup Aff where
  carrier := {g | g.C = B ^ g.k ∧ Even g.k}
  one_mem' := by simp
  mul_mem' {g h} hg hh := by
    refine ⟨(torusGroup B).mul_mem hg.1 hh.1, ?_⟩
    rw [Aff.mul_k]; exact hg.2.add hh.2
  inv_mem' {g} hg := by
    refine ⟨(torusGroup B).inv_mem hg.1, ?_⟩
    rw [Aff.inv_k]; exact hg.2.neg

theorem squareGroup_neg (B : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    squareGroup (-B) = squareGroup B := by
  ext g
  change (g.C = (-B) ^ g.k ∧ Even g.k) ↔ (g.C = B ^ g.k ∧ Even g.k)
  refine and_congr_left fun h => ?_
  rw [h.neg_zpow]

/-! ## The action is free and properly discontinuous -/

/-- A point of `(ℝ² - ℤ²) × ℝ` has a neighbourhood that is disjoint from all its images under
nontrivial maps `(x, t) ↦ (± x + n, t - k)`, where `n` is even if the sign is `-`. -/
theorem exists_disjoint_nhds {G : Subgroup Aff}
    (hG : ∀ g ∈ G, g.k = 0 → g.C = 1 ∨ g.C = -1 ∧ ∀ i, Even (g.n i)) (z : PuncturedPlane × ℝ) :
    ∃ U ∈ 𝓝 z, ∀ g : G, ((fun p => g • p) '' U ∩ U).Nonempty → g = 1 := by
  obtain ⟨⟨x, hx⟩, t⟩ := z
  have h1 : ∃ i, ∀ m : ℤ, x i ≠ m := by
    by_contra h
    push Not at h
    choose n hn using h
    exact hx ⟨n, hn⟩
  obtain ⟨i, hi⟩ := h1
  set δ : ℝ := min (1 / 2) |x i - round (x i)| with hδ
  have hδ0 : 0 < δ := lt_min (by norm_num) (abs_pos.mpr (sub_ne_zero.mpr (hi _)))
  have hδ1 : ∀ m : ℤ, δ ≤ |x i - m| := fun m => (min_le_right _ _).trans (round_le _ _)
  have hδ2 : δ ≤ 1 / 2 := min_le_left _ _
  refine ⟨{p | (∀ j, |p.1.1 j - x j| < δ) ∧ |p.2 - t| < 1 / 2}, ?_, ?_⟩
  · refine IsOpen.mem_nhds ?_ ⟨fun j => by simpa using hδ0, by simp⟩
    refine IsOpen.inter (s := {p : PuncturedPlane × ℝ | ∀ j, |p.1.1 j - x j| < δ})
      (t := {p : PuncturedPlane × ℝ | |p.2 - t| < 1 / 2}) ?_ ?_
    · have : {p : PuncturedPlane × ℝ | ∀ j, |p.1.1 j - x j| < δ} =
        ⋂ j, {p : PuncturedPlane × ℝ | |p.1.1 j - x j| < δ} := by ext; simp
      rw [this]
      exact isOpen_iInter_of_finite fun j => isOpen_lt
        ((((continuous_apply j).comp (continuous_subtype_val.comp continuous_fst))).sub
          continuous_const).abs continuous_const
    · exact isOpen_lt (continuous_snd.sub continuous_const).abs continuous_const
  · rintro ⟨g, hg⟩ ⟨_, ⟨p, ⟨hp1, hp2⟩, rfl⟩, hq1, hq2⟩
    have hq1' : ∀ j, |(g • p).1.1 j - x j| < δ := hq1
    have hq2' : |(g • p).2 - t| < 1 / 2 := hq2
    rw [Aff.smul_snd] at hq2'
    have hk : g.k = 0 := by
      have : |(g.k : ℝ)| < 1 := by
        rw [abs_lt] at *; constructor <;> linarith
      exact Int.abs_lt_one_iff.mp (by exact_mod_cast this)
    simp only [Aff.smul_fst] at hq1'
    rcases hG g hg hk with h | ⟨h, he⟩
    · refine Subtype.ext (Aff.ext h (funext fun j => ?_) hk)
      have h2 : |(g.n j : ℝ)| < 1 := by
        have h3 := hq1' j
        have h4 := hp1 j
        rw [h] at h3
        have h5 : ∑ l, (((1 : Matrix.SpecialLinearGroup (Fin 2) ℤ).1 j l : ℤ) : ℝ) * p.1.1 l =
            p.1.1 j := by
          rw [Matrix.SpecialLinearGroup.coe_one]
          simp [Matrix.one_apply]
        rw [h5] at h3
        rw [abs_lt] at *; constructor <;> linarith
      exact Int.abs_lt_one_iff.mp (by exact_mod_cast h2)
    · exfalso
      obtain ⟨m, hm⟩ := he i
      have h3 := hq1' i
      have h4 := hp1 i
      have h6 := hδ1 m
      rw [h] at h3
      have h5 : ∑ l, (((-1 : Matrix.SpecialLinearGroup (Fin 2) ℤ).1 i l : ℤ) : ℝ) * p.1.1 l =
          -p.1.1 i := by
        rw [Matrix.SpecialLinearGroup.coe_neg, Matrix.SpecialLinearGroup.coe_one]
        simp [Matrix.one_apply]
      rw [h5, hm] at h3
      push_cast at h3
      rw [abs_lt] at h3 h4
      rcases le_abs.mp h6 with h7 | h7 <;> linarith [h3.1, h3.2, h4.1, h4.2]

theorem isQuotientCoveringMap_of_group {G : Subgroup Aff}
    (hG : ∀ g ∈ G, g.k = 0 → g.C = 1 ∨ g.C = -1 ∧ ∀ i, Even (g.n i)) {X : Type}
    [TopologicalSpace X] {p : PuncturedPlane × ℝ → X} (hp : IsQuotientMap p)
    (h : ∀ z z', p z = p z' ↔ ∃ g ∈ G, z = g • z') : IsQuotientCoveringMap p G where
  toIsQuotientMap := hp
  continuous_const_smul g := continuous_const_smul g.1
  apply_eq_iff_mem_orbit {z z'} := by
    rw [h]
    exact ⟨fun ⟨g, hg, h⟩ => ⟨⟨g, hg⟩, h.symm⟩, fun ⟨⟨g, hg⟩, h⟩ => ⟨g, hg, h.symm⟩⟩
  disjoint := exists_disjoint_nhds hG

theorem torusGroup_free {B : Matrix.SpecialLinearGroup (Fin 2) ℤ} {g : Aff}
    (hg : g ∈ torusGroup B) (hk : g.k = 0) : g.C = 1 ∨ g.C = -1 ∧ ∀ i, Even (g.n i) := by
  have h : g.C = B ^ g.k := hg
  rw [hk, zpow_zero] at h; exact Or.inl h

theorem pillowGroup_free {B : Matrix.SpecialLinearGroup (Fin 2) ℤ} {g : Aff}
    (hg : g ∈ pillowGroup B) (hk : g.k = 0) : g.C = 1 ∨ g.C = -1 ∧ ∀ i, Even (g.n i) := by
  obtain ⟨h, he⟩ := hg
  rw [hk, zpow_zero] at h
  exact h.imp id fun h => ⟨h, he⟩

/-! ## Connectedness -/

instance : PathConnectedSpace PuncturedPlane := by
  have h1 : (range fun (n : Fin 2 → ℤ) (i : Fin 2) => (n i : ℝ)).Countable := countable_range _
  have h2 := h1.isPathConnected_compl_of_one_lt_rank (E := Fin 2 → ℝ) (by
    rw [rank_fin_fun]; exact_mod_cast one_lt_two)
  have h3 : (range fun (n : Fin 2 → ℤ) (i : Fin 2) => (n i : ℝ))ᶜ =
      {x : Fin 2 → ℝ | ¬∃ n : Fin 2 → ℤ, ∀ i, x i = n i} := by
    ext x
    simp only [mem_compl_iff, mem_range, mem_ofPred_eq]
    exact not_congr (exists_congr fun n => ⟨fun h i => (congrFun h i).symm,
      fun h => funext fun i => (h i).symm⟩)
  rw [h3] at h2
  exact isPathConnected_iff_pathConnectedSpace.mp h2

end StableKnotVolume
