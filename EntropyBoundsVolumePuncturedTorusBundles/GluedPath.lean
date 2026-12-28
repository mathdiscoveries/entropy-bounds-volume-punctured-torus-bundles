/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Order.Filter.AtTopBot.Archimedean
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.AtTopBotIxx

/-!
# Gluing paths of homeomorphisms

Paths of homeomorphisms of a space `X`, one for each integer `k`, such that the `k`-th path ends
where the next one starts, are glued to one path that is parametrised by `ℝ`. If the paths and their
inverses are continuous in both variables, then so is the glued path, and it gives a homeomorphism
of `ℝ × X` that preserves the projection to `ℝ`.
-/

@[expose] public section

noncomputable section

namespace StableKnotVolume

open Topology

variable {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]

private lemma locallyFinite_intervals : LocallyFinite fun k : ℤ => Set.Icc (k : ℝ) (k + 1) :=
  locallyFinite_Icc_of_tendsto tendsto_intCast_atTop_atTop
    (Filter.tendsto_atBot_add_const_right _ _ (tendsto_intCast_atBot_iff.2 Filter.tendsto_id))

private lemma continuous_of_strips {u : ℝ × X → Z}
    (h : ∀ k : ℤ, ContinuousOn u (Set.Icc (k : ℝ) (k + 1) ×ˢ Set.univ)) : Continuous u := by
  refine (locallyFinite_intervals.prod_right fun _ => Set.univ).continuous ?_
    (fun k => isClosed_Icc.prod isClosed_univ) h
  ext p
  simp only [Set.mem_iUnion, Set.mem_prod, Set.mem_univ, and_true, iff_true]
  exact ⟨⌊p.1⌋, Int.floor_le _, (Int.lt_floor_add_one _).le⟩

/-- The path of homeomorphisms that runs through the path `E k` while the parameter runs from `k` to
`k + 1`. -/
def gluePath (E : ℤ → ℝ → X ≃ₜ X) (t : ℝ) : X ≃ₜ X := E ⌊t⌋ (Int.fract t)

/-- If each path `E k` ends where `E (k + 1)` starts, then the glued path at `t ∈ [k, k + 1]` is
`E k (t - k)`. -/
theorem gluePath_eq {E : ℤ → ℝ → X ≃ₜ X} (h : ∀ k, E k 1 = E (k + 1) 0) {k : ℤ} {t : ℝ}
    (ht : t ∈ Set.Icc (k : ℝ) (k + 1)) : gluePath E t = E k (t - k) := by
  rcases ht.2.eq_or_lt with h1 | h1
  · have h2 : ⌊t⌋ = k + 1 := by rw [h1]; exact_mod_cast Int.floor_intCast (k + 1)
    have h3 : Int.fract t = 0 := by rw [Int.fract, h2, h1]; push_cast; ring
    rw [gluePath, h2, h3, ← h, h1]
    congr 1; ring
  · have h2 : ⌊t⌋ = k := Int.floor_eq_iff.2 ⟨ht.1, h1⟩
    rw [gluePath, Int.fract, h2]

/-- If each path `E k` ends where `E (k + 1)` starts and is continuous in both variables, then the
glued path is continuous in both variables. -/
theorem continuous_gluePath {E : ℤ → ℝ → X ≃ₜ X} (h : ∀ k, E k 1 = E (k + 1) 0)
    (hc : ∀ k, Continuous fun p : ℝ × X => E k p.1 p.2) :
    Continuous fun p : ℝ × X => gluePath E p.1 p.2 := by
  refine continuous_of_strips fun k => ?_
  have h1 : Continuous fun p : ℝ × X => E k (p.1 - k) p.2 :=
    (hc k).comp (by fun_prop : Continuous fun p : ℝ × X => (p.1 - k, p.2))
  exact h1.continuousOn.congr fun p hp => by rw [gluePath_eq h hp.1]

/-- If each path `E k` ends where `E (k + 1)` starts and the inverses are continuous in both
variables, then the inverses of the glued path are continuous in both variables. -/
theorem continuous_gluePath_symm {E : ℤ → ℝ → X ≃ₜ X} (h : ∀ k, E k 1 = E (k + 1) 0)
    (hc : ∀ k, Continuous fun p : ℝ × X => (E k p.1).symm p.2) :
    Continuous fun p : ℝ × X => (gluePath E p.1).symm p.2 :=
  continuous_gluePath (E := fun k s => (E k s).symm) (fun k => congrArg Homeomorph.symm (h k)) hc

/-- A path of homeomorphisms that is continuous in both variables can be evaluated along continuous
functions. -/
theorem continuous_path_comp (T : ℝ → X ≃ₜ X) (h : Continuous fun p : ℝ × X => T p.1 p.2)
    {f : Z → ℝ} {g : Z → X} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun z => T (f z) (g z) := h.comp (hf.prodMk hg)

/-- The homeomorphism of `ℝ × X` over `ℝ` that is given by a path of homeomorphisms of `X`. -/
def pathHomeo (T : ℝ → X ≃ₜ X) (h : Continuous fun p : ℝ × X => T p.1 p.2)
    (h' : Continuous fun p : ℝ × X => (T p.1).symm p.2) : ℝ × X ≃ₜ ℝ × X where
  toFun p := (p.1, T p.1 p.2)
  invFun p := (p.1, (T p.1).symm p.2)
  left_inv p := by simp
  right_inv p := by simp
  continuous_toFun := continuous_fst.prodMk h
  continuous_invFun := continuous_fst.prodMk h'

end StableKnotVolume
