/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EntropyBoundsVolumePuncturedTorusBundles.PillowCover
public import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Extending homeomorphisms of the unit square by reflections

A homeomorphism of the unit square that preserves each of the four closed edges extends by
reflections to a homeomorphism of the plane that commutes with the maps `p ↦ ± p + 2 n`, `n ∈ ℤ²`.
-/

@[expose] public section

noncomputable section

namespace StableKnotVolume

open Real Topology

/-- The unit square `[0, 1]²`. -/
abbrev UnitSquare : Type := Set.Icc (0 : Fin 2 → ℝ) 1

/-- The distance from `x` to the nearest even integer, a number in `[0, 1]`. -/
def foldReal (x : ℝ) : ℝ := arccos (cos (π * x)) / π

/-- The number `foldReal x` is nonnegative. -/
theorem foldReal_nonneg (x : ℝ) : 0 ≤ foldReal x := div_nonneg (arccos_nonneg _) pi_pos.le

/-- The number `foldReal x` is at most `1`. -/
theorem foldReal_le_one (x : ℝ) : foldReal x ≤ 1 := (div_le_one pi_pos).2 (arccos_le_pi _)

private lemma cos_foldReal (x : ℝ) : cos (π * foldReal x) = cos (π * x) := by
  rw [foldReal, mul_div_cancel₀ _ pi_ne_zero, cos_arccos (neg_one_le_cos _) (cos_le_one _)]

private lemma sin_pi_nonneg {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) : 0 ≤ sin (π * a) :=
  sin_nonneg_of_nonneg_of_le_pi (mul_nonneg pi_pos.le h0) (by nlinarith [pi_pos])

private lemma eq_zero_or_one {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) (h : sin (π * a) = 0) :
    a = 0 ∨ a = 1 := by
  obtain ⟨k, hk⟩ := exists_int_of_sin_pi_eq_zero h
  rw [hk] at h0 h1
  have h2 : 0 ≤ k := by exact_mod_cast h0
  have h3 : k ≤ 1 := by exact_mod_cast h1
  rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
  · left; simpa using hk
  · right; simpa using hk

/-- The fold of the plane onto the unit square. -/
def foldSquare (p : Fin 2 → ℝ) : UnitSquare :=
  ⟨fun i => foldReal (p i), fun _ => foldReal_nonneg _, fun _ => foldReal_le_one _⟩

/-- The point `p` is obtained from the point `a` of the unit square by the signs `s` and the
translation by `2 n`. -/
def SquareUnfolds (p : Fin 2 → ℝ) (a : UnitSquare) (s n : Fin 2 → ℤ) : Prop :=
  ∀ i, (s i = 1 ∨ s i = -1) ∧ p i = s i * a.1 i + 2 * n i

/-- Every point of the plane is obtained from a point of the unit square by signs and a translation
by an even vector. -/
theorem exists_unfolds (p : Fin 2 → ℝ) : ∃ a s n, SquareUnfolds p a s n := by
  have h : ∀ i, ∃ s n : ℤ, (s = 1 ∨ s = -1) ∧ p i = s * foldReal (p i) + 2 * n := by
    intro i
    obtain ⟨n, hn | hn⟩ := exists_int_of_cos_pi_eq (cos_foldReal (p i))
    · exact ⟨1, n, Or.inl rfl, by simpa using hn⟩
    · exact ⟨-1, n, Or.inr rfl, by simpa using hn⟩
  choose s n hs hn using h
  exact ⟨foldSquare p, s, n, fun i => ⟨hs i, hn i⟩⟩

private lemma SquareUnfolds.fold {p : Fin 2 → ℝ} {a : UnitSquare} {s n : Fin 2 → ℤ}
    (h : SquareUnfolds p a s n) : foldSquare p = a := by
  refine Subtype.ext (funext fun i => ?_)
  obtain ⟨hs, hp⟩ := h i
  have h1 : cos (π * p i) = cos (π * a.1 i) := by
    rw [hp, cos_pi_shift]
    rcases hs with hs | hs <;> simp [hs]
  have h2 : π * a.1 i ≤ π := by have := a.2.2 i; simp at this; nlinarith [pi_pos]
  change foldReal (p i) = a.1 i
  rw [foldReal, h1, arccos_cos (mul_nonneg pi_pos.le (a.2.1 i)) h2,
    mul_div_cancel_left₀ _ pi_ne_zero]

/-- A map of the unit square preserves each of the four closed edges, and no other point is sent to
an edge. -/
def PreservesEdges (g : UnitSquare → UnitSquare) : Prop :=
  ∀ a i, ((g a).1 i = 0 ↔ a.1 i = 0) ∧ ((g a).1 i = 1 ↔ a.1 i = 1)

/-- The extension by reflections of a map of the unit square. -/
def extendSquare (g : UnitSquare → UnitSquare) (p : Fin 2 → ℝ) (i : Fin 2) : ℝ :=
  p i + if 0 ≤ sin (π * p i) then (g (foldSquare p)).1 i - foldReal (p i)
    else -((g (foldSquare p)).1 i - foldReal (p i))

private lemma PreservesEdges.eq {g : UnitSquare → UnitSquare} (hg : PreservesEdges g)
    {a : UnitSquare} {i : Fin 2} (h : sin (π * a.1 i) = 0) : (g a).1 i = a.1 i := by
  rcases eq_zero_or_one (a.2.1 i) (a.2.2 i) h with h1 | h1
  · rw [h1]; exact (hg a i).1.2 h1
  · rw [h1]; exact (hg a i).2.2 h1

private lemma continuous_foldReal : Continuous foldReal := by
  unfold foldReal
  exact (continuous_arccos.comp (by fun_prop)).div_const _

private lemma continuous_foldSquare : Continuous foldSquare :=
  Continuous.subtype_mk (continuous_pi fun i => continuous_foldReal.comp (continuous_apply i)) _

/-- The extension by reflections of a continuous map of the unit square that preserves the edges is
continuous. -/
theorem continuous_extendSquare {g : UnitSquare → UnitSquare} (hc : Continuous g)
    (hg : PreservesEdges g) : Continuous (extendSquare g) := by
  refine continuous_pi fun i => (continuous_apply i).add ?_
  have h1 : Continuous fun p : Fin 2 → ℝ => (g (foldSquare p)).1 i - foldReal (p i) :=
    ((continuous_apply i).comp (continuous_subtype_val.comp (hc.comp continuous_foldSquare))).sub
      (continuous_foldReal.comp (continuous_apply i))
  refine Continuous.if_le h1 h1.neg continuous_const (by fun_prop) fun p hp => ?_
  have h2 : sin (π * (foldSquare p).1 i) = 0 := by
    have h3 := sin_sq_add_cos_sq (π * (foldSquare p).1 i)
    have h4 := sin_sq_add_cos_sq (π * p i)
    have h5 : cos (π * (foldSquare p).1 i) = cos (π * p i) := cos_foldReal _
    rw [h5] at h3
    rw [← hp] at h4
    exact pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
  have h6 : (g (foldSquare p)).1 i = foldReal (p i) := hg.eq h2
  rw [h6]
  simp

/-- The extension of `g` sends the point with the coordinates `± aᵢ + 2 nᵢ` to the point with the
coordinates `± g(a)ᵢ + 2 nᵢ`, with the same signs. -/
theorem SquareUnfolds.extendSquare {g : UnitSquare → UnitSquare} (hg : PreservesEdges g)
    {p : Fin 2 → ℝ} {a : UnitSquare} {s n : Fin 2 → ℤ} (h : SquareUnfolds p a s n) :
    SquareUnfolds (extendSquare g p) (g a) s n := by
  intro i
  have hf := h.fold
  have hf' : foldReal (p i) = a.1 i := congrFun (congrArg Subtype.val hf) i
  obtain ⟨hs, hp⟩ := h i
  refine ⟨hs, ?_⟩
  have h0 := sin_pi_nonneg (a.2.1 i) (a.2.2 i)
  unfold StableKnotVolume.extendSquare
  rw [hf, hf']
  rcases hs with hs | hs
  · have h1 : sin (π * p i) = sin (π * a.1 i) := by rw [hp, sin_pi_shift, hs]; simp
    rw [h1, ite_eq_left h0, hp, hs]
    push_cast; ring
  · have h1 : sin (π * p i) = -sin (π * a.1 i) := by rw [hp, sin_pi_shift, hs]; simp
    rw [h1]
    split_ifs with h2
    · rw [hg.eq (le_antisymm (by linarith) h0), hp, hs]
      push_cast; ring
    · rw [hp, hs]
      push_cast; ring

private lemma SquareUnfolds.unique {p p' : Fin 2 → ℝ} {a : UnitSquare} {s n : Fin 2 → ℤ}
    (h : SquareUnfolds p a s n) (h' : SquareUnfolds p' a s n) : p = p' :=
  funext fun i => (h i).2.trans (h' i).2.symm

/-- The extension by reflections of a homeomorphism of the unit square that preserves the edges. -/
def extendSquareHomeo (g : UnitSquare ≃ₜ UnitSquare) (hg : PreservesEdges g) :
    (Fin 2 → ℝ) ≃ₜ (Fin 2 → ℝ) :=
  have hg' : PreservesEdges g.symm := fun a i => by
    have h := hg (g.symm a) i
    rw [g.apply_symm_apply] at h
    exact ⟨h.1.symm, h.2.symm⟩
  { toFun := extendSquare g
    invFun := extendSquare g.symm
    left_inv := fun p => by
      obtain ⟨a, s, n, h⟩ := exists_unfolds p
      have h1 := (h.extendSquare hg).extendSquare hg'
      rw [g.symm_apply_apply] at h1
      exact h1.unique h
    right_inv := fun p => by
      obtain ⟨a, s, n, h⟩ := exists_unfolds p
      have h1 := (h.extendSquare hg').extendSquare hg
      rw [g.apply_symm_apply] at h1
      exact h1.unique h
    continuous_toFun := continuous_extendSquare g.continuous hg
    continuous_invFun := continuous_extendSquare g.symm.continuous hg' }

/-- The homeomorphism `extendSquareHomeo g` is given by the map `extendSquare g`. -/
theorem extendSquareHomeo_apply (g : UnitSquare ≃ₜ UnitSquare) (hg : PreservesEdges g)
    (p : Fin 2 → ℝ) : extendSquareHomeo g hg p = extendSquare g p := rfl

/-- The extension by reflections commutes with the translations by `2 n`, `n ∈ ℤ²`. -/
theorem extendSquare_add {g : UnitSquare → UnitSquare} (hg : PreservesEdges g) {p q : Fin 2 → ℝ}
    {m : Fin 2 → ℤ} (h : ∀ i, q i = p i + 2 * m i) (i : Fin 2) :
    extendSquare g q i = extendSquare g p i + 2 * m i := by
  obtain ⟨a, s, n, hp⟩ := exists_unfolds p
  have hq : SquareUnfolds q a s (n + m) := fun j => ⟨(hp j).1, by
    rw [h j, (hp j).2, Pi.add_apply]; push_cast; ring⟩
  rw [((hq.extendSquare hg) i).2, ((hp.extendSquare hg) i).2, Pi.add_apply]
  push_cast; ring

/-- The extension by reflections commutes with `p ↦ -p`. -/
theorem extendSquare_neg {g : UnitSquare → UnitSquare} (hg : PreservesEdges g) {p q : Fin 2 → ℝ}
    (h : ∀ i, q i = -p i) (i : Fin 2) : extendSquare g q i = -extendSquare g p i := by
  obtain ⟨a, s, n, hp⟩ := exists_unfolds p
  have hq : SquareUnfolds q a (-s) (-n) := fun j => ⟨by
    rcases (hp j).1 with h1 | h1 <;> simp [h1], by
    rw [h j, (hp j).2, Pi.neg_apply, Pi.neg_apply]; push_cast; ring⟩
  rw [((hq.extendSquare hg) i).2, ((hp.extendSquare hg) i).2, Pi.neg_apply, Pi.neg_apply]
  push_cast; ring

end StableKnotVolume
