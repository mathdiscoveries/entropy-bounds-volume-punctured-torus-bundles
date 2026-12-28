/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EntropyBoundsVolumePuncturedTorusBundles.Defs
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Auxiliary definitions shared by the proofs

The action of 3-braids on slopes, the bundle of four-punctured spheres of a matrix, the function `F`
of the written proof, defined as a supremum over angles, and the terms of a window of syllables.
-/

@[expose] public section

noncomputable section

namespace StableKnotVolume

/-! ## The action of 3-braids on slopes -/

/-- The homomorphism `B₃ → SL(2, ℤ)` with `s₁ ↦ R` and `s₂ ↦ L⁻¹`. It is the reduced Burau
representation at `t = -1`. -/
def monodromy : BraidGroup 3 →* Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  PresentedGroup.toGroup (f := fun i => if i.val = 0 then matR else matL⁻¹) (by
    rintro r (⟨i, j, h, rfl⟩ | ⟨i, j, h, rfl⟩)
    · have hi : i.val = 0 := by have := j.2; omega
      have hj : j.val = 1 := by omega
      simp only [map_mul, map_inv, FreeGroup.lift_apply_of, hi, hj]
      decide
    · have := j.2; omega)

theorem monodromy_s1 : monodromy s1 = matR := by
  simp only [monodromy, s1, PresentedGroup.toGroup.of]; rfl

theorem monodromy_s2 : monodromy s2 = matL⁻¹ := by
  simp only [monodromy, s2, PresentedGroup.toGroup.of]; rfl

theorem monodromy_fullTwist : monodromy fullTwist = -1 := by
  rw [fullTwist, map_pow, map_mul, monodromy_s1, monodromy_s2]; decide

/-! ## Bundles of four-punctured spheres -/

/-- The points `(x, t)` and `(± B ^ k x + 2 n, t - k)` of `(ℝ² - ℤ²) × ℝ` are identified. -/
def pillowRel (B : Matrix.SpecialLinearGroup (Fin 2) ℤ) (p q : PuncturedPlane × ℝ) : Prop :=
  ∃ (k : ℤ) (n : Fin 2 → ℤ) (ε : ℤ), (ε = 1 ∨ ε = -1) ∧ q.2 = p.2 - k ∧
    ∀ i, q.1.1 i = ε * ∑ j, ((B ^ k).1 i j : ℝ) * p.1.1 j + 2 * n i

private lemma coe_mul_apply (A B : Matrix.SpecialLinearGroup (Fin 2) ℤ) (i j : Fin 2) :
    ((A * B).1 i j : ℝ) = A.1 i 0 * B.1 0 j + A.1 i 1 * B.1 1 j := by
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]; push_cast; ring

theorem pillowRel_refl (B : Matrix.SpecialLinearGroup (Fin 2) ℤ) (p : PuncturedPlane × ℝ) :
    pillowRel B p p :=
  ⟨0, 0, 1, Or.inl rfl, by simp, fun i => by
    fin_cases i <;> simp [Matrix.one_apply]⟩

theorem pillowRel_trans {B : Matrix.SpecialLinearGroup (Fin 2) ℤ} {p q r : PuncturedPlane × ℝ}
    (h1 : pillowRel B p q) (h2 : pillowRel B q r) : pillowRel B p r := by
  obtain ⟨k, n, ε, hε, ht, hx⟩ := h1
  obtain ⟨l, m, δ, hδ, hs, hy⟩ := h2
  refine ⟨l + k, fun i => δ * ∑ j, (B ^ l).1 i j * n j + m i, δ * ε, ?_, ?_, fun i => ?_⟩
  · rcases hε with rfl | rfl <;> rcases hδ with rfl | rfl <;> simp
  · rw [hs, ht]; push_cast; ring
  · rw [hy i, zpow_add]
    simp only [Fin.sum_univ_two, coe_mul_apply, hx]
    push_cast; ring

theorem pillowRel_symm {B : Matrix.SpecialLinearGroup (Fin 2) ℤ} {p q : PuncturedPlane × ℝ}
    (h : pillowRel B p q) : pillowRel B q p := by
  obtain ⟨k, n, ε, hε, ht, hx⟩ := h
  refine ⟨-k, fun i => -ε * ∑ j, (B ^ (-k)).1 i j * n j, ε, hε, by rw [ht]; push_cast; ring,
    fun i => ?_⟩
  have h1 : B ^ (-k) * B ^ k = 1 := by rw [← zpow_add]; simp
  have h2 : ∀ i j, ((B ^ (-k)).1 i 0 : ℝ) * (B ^ k).1 0 j + (B ^ (-k)).1 i 1 * (B ^ k).1 1 j =
      if i = j then 1 else 0 := by
    intro i j
    rw [← coe_mul_apply, h1, Matrix.SpecialLinearGroup.coe_one, Matrix.one_apply]
    split <;> simp
  have hε2 : (ε : ℝ) * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  simp only [Fin.sum_univ_two, hx]
  have h3 := h2 i 0
  have h4 := h2 i 1
  push_cast
  fin_cases i <;> simp at h3 h4 ⊢ <;>
    linear_combination (-(p.1.1 0) * ε * ε) * h3 + (-(p.1.1 1) * ε * ε) * h4 +
      (-(p.1.1 _)) * hε2

/-- The equivalence relation of `pillowRel`. -/
def pillowSetoid (B : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Setoid (PuncturedPlane × ℝ) :=
  ⟨pillowRel B, pillowRel_refl B, pillowRel_symm, pillowRel_trans⟩

/-- The mapping torus of the map of the four-punctured sphere `(ℝ² - ℤ²) / (x ~ ± x + 2 n)` that is
induced by `B`: the quotient of `(ℝ² - ℤ²) × ℝ` by `(x, t) ~ (± B ^ k x + 2 n, t - k)`. -/
abbrev PillowBundle (B : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Type := Quotient (pillowSetoid B)

/-! ## The function `F` -/

/-- `Lob a + Lob b + Lob c + a log A + b log B + c log C`. -/
def energy (a b c A B C : ℝ) : ℝ :=
  lob a + lob b + lob c + a * Real.log A + b * Real.log B + c * Real.log C

/-- The function `F (A, B, C)` of the written proof: the least upper bound of
`Lob a + Lob b + Lob c + a log A + b log B + c log C` over all `a, b, c > 0` with sum `π`. -/
def tetBound (A B C : ℝ) : ℝ :=
  sSup {x | ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a + b + c = Real.pi ∧ x = energy a b c A B C}

/-! ## Windows of syllables -/

/-- Edge weights that depend on the classes `min a 6` of three consecutive syllable lengths. For the
classes `x, y, z` the pivot of the middle syllable has the weight `P x y z`. If `y ≤ 5`, the other
edges of the middle syllable have the weights `L x y z j` with `1 ≤ j < y`. If `y = 6`, the first of
them has the weight `L x 6 z 1` and the last one `R x 6 z`. -/
structure WeightTable where
  /-- The weight of the pivot. -/
  P : ℕ → ℕ → ℕ → ℝ
  /-- The weights of the other edges, counted from the start of the syllable. -/
  L : ℕ → ℕ → ℕ → ℕ → ℝ
  /-- The weight of the last edge of a long syllable. -/
  R : ℕ → ℕ → ℕ → ℝ

/-- The conditions on a weight table: the weights are positive, the pivot weight is `1` in the
context `(1, 1, 1)`, and the two weights of a long syllable differ by at most `2 P`. -/
def WeightTable.Valid (T : WeightTable) : Prop :=
  (∀ x y z, 0 < T.P x y z) ∧ (∀ x y z j, 0 < T.L x y z j) ∧ (∀ x y z, 0 < T.R x y z) ∧
  T.P 1 1 1 = 1 ∧
  ∀ x z, 1 ≤ x → x ≤ 6 → 1 ≤ z → z ≤ 6 → |T.L x 6 z 1 - T.R x 6 z| ≤ 2 * T.P x 6 z

/-- The weights `Q₀, …, Q_y` along a syllable of class `y ≤ 5` in the window `(w, x, y, z, v)`. -/
def WeightTable.fan (T : WeightTable) (w x y z v j : ℕ) : ℝ :=
  if j = 0 then T.P w x y else if j = y then T.P y z v else T.L x y z j

/-- The terms of the volume bound (4.1) that belong to the middle syllable of a window
`(w, x, y, z, v, u)`, with the terms of a long syllable replaced as in Lemma 8. -/
def WeightTable.volume (T : WeightTable) (w x y z v u : ℕ) : ℝ :=
  let P0 := T.P x y z
  let P1 := T.P y z v
  let first := if z = 1 then T.P z v u else T.L y z v 1
  if y ≤ 5 then
    (∑ j ∈ Finset.Ico 1 y, tetBound (P0 ^ 2) (T.fan w x y z v j ^ 2)
      (T.fan w x y z v (j - 1) * T.fan w x y z v (j + 1))) +
    tetBound (P0 ^ 2) (P1 ^ 2) (T.fan w x y z v (y - 1) * first) -
    2 * Real.pi * (Real.log P0 + ∑ j ∈ Finset.Ico 1 y, Real.log (T.L x y z j))
  else
    tetBound (P0 ^ 2) (T.L x y z 1 ^ 2) (T.P w x y * (T.L x y z 1 + P0)) +
    tetBound (P0 ^ 2) (T.R x y z ^ 2) (P1 * (T.R x y z + P0)) +
    tetBound (P0 ^ 2) (P1 ^ 2) (T.R x y z * first) -
    2 * Real.pi * (Real.log P0 + Real.log (T.L x y z 1) + Real.log (T.R x y z))

/-- The number `u (x, y) = y + 1 / (x + 1 / g)`, where `g` is the golden ratio. -/
def slopeWeight (x y : ℕ) : ℝ := y + 1 / (x + 1 / Real.goldenRatio)

/-- `t = [a₃; a₄, a₅, y]` for syllable lengths of the classes `z, v, u` and a real `y ≥ 1`. -/
def TailRange (z v u : ℕ) (t : ℝ) : Prop :=
  ∃ (a₃ a₄ a₅ : ℕ) (y : ℝ), min a₃ 6 = z ∧ min a₄ 6 = v ∧ min a₅ 6 = u ∧ 1 ≤ y ∧
    t = a₃ + 1 / (a₄ + 1 / (a₅ + 1 / y))

end StableKnotVolume
