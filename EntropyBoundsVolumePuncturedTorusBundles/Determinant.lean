/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EntropyBoundsVolumePuncturedTorusBundles.Common
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# The determinant of a closed 3-braid

At `X = -1` Alexander's matrix of a closed braid says that a colouring of the segments by integers
is carried along by the letters of the word. For three strands the minor that defines the
determinant is reduced to a 3 by 3 determinant, which is `2 - trace` of the monodromy.
-/

@[expose] public section

namespace StableKnotVolume

/-! ## Colourings -/

/-- The coefficient of the segment `c` in a relation that names the segment `(k, j)`. -/
def colorSeg {n : ℕ} (w : BraidWord n) (c : Fin (w.length + 1) × Fin n) (k j : ℕ) : ℤ :=
  if c.1.val = k ∧ c.2.val = j then 1 else 0

/-- The colours of the positions after a letter, in terms of the colours `f` before it. -/
def colorStep {n : ℕ} (x : Fin (n - 1) × Bool) (f : ℕ → ℤ) (j : ℕ) : ℤ :=
  if x.2 then
    if j = x.1.val then 2 * f x.1.val - f (x.1.val + 1)
    else if j = x.1.val + 1 then f x.1.val else f j
  else
    if j = x.1.val then f (x.1.val + 1)
    else if j = x.1.val + 1 then 2 * f (x.1.val + 1) - f x.1.val else f j

/-- The sign with which Alexander's matrix contains the relation of a letter in the position `j`. -/
def colorSign {n : ℕ} (x : Fin (n - 1) × Bool) (j : ℕ) : ℤ :=
  if x.2 then if j = x.1.val then -1 else 1 else if j = x.1.val + 1 then -1 else 1

/-- The colours `f` of the first level, carried along by the first `k` letters of the word `w`. -/
def colorAt {n : ℕ} (w : BraidWord n) (f : ℕ → ℤ) (k : ℕ) : ℕ → ℤ :=
  (w.take k).foldl (fun g x => colorStep x g) f

/-- Alexander's matrix of a closed braid at `X = -1`. -/
def colorMatrix {n : ℕ} (w : BraidWord n) :
    Matrix (Fin (w.length + 1) × Fin n) (Fin (w.length + 1) × Fin n) ℤ := fun r c =>
  match w[r.1.val]? with
  | none => colorSeg w c r.1.val r.2.val - colorSeg w c 0 r.2.val
  | some x => colorSign x r.2.val *
      (colorSeg w c (r.1.val + 1) r.2.val - colorStep x (colorSeg w c r.1.val) r.2.val)

private lemma eval_segment {n : ℕ} (w : BraidWord n) (c : Fin (w.length + 1) × Fin n) (k j : ℕ) :
    (segment w c k j).eval (-1) = colorSeg w c k j := by
  unfold segment colorSeg; split <;> simp

private lemma eval_matrix {n : ℕ} (w : BraidWord n) (r c : Fin (w.length + 1) × Fin n) :
    (alexanderMatrix w r c).eval (-1) = colorMatrix w r c := by
  rcases h : w[r.1.val]? with _ | ⟨i, _ | _⟩ <;>
    simp only [alexanderMatrix, colorMatrix, h, colorSign, colorStep]
  · simp [eval_segment]
  · split_ifs <;> simp_all [eval_segment]
    all_goals ring
  · split_ifs <;> simp_all [eval_segment]
    all_goals ring

/-- The determinant of a closed braid is the absolute value of the minor of `colorMatrix` without
the row and the column of the segment `(0, 0)`. -/
theorem linkDet_eq_colorMatrix {n : ℕ} (w : BraidWord n) :
    linkDet w = ((colorMatrix w).submatrix
      (fun x : {x : Fin (w.length + 1) × Fin n // ¬(x.1.val = 0 ∧ x.2.val = 0)} => x.1)
      (fun x => x.1)).det.natAbs := by
  unfold linkDet alexanderPoly
  congr 1
  rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
  congr 1
  ext r c
  exact eval_matrix w r.1 c.1

private lemma sum_seg {n : ℕ} (w : BraidWord n) (f : ℕ → ℕ → ℤ) {k j : ℕ} (hk : k ≤ w.length)
    (hj : j < n) : ∑ c, colorSeg w c k j * f c.1.val c.2.val = f k j := by
  rw [Finset.sum_eq_single (⟨k, by omega⟩, ⟨j, hj⟩)]
  · simp [colorSeg]
  · rintro ⟨a, b⟩ - h
    have : ¬(a.val = k ∧ b.val = j) := fun h' => h (by ext <;> simp [h'.1, h'.2])
    simp [colorSeg, this]
  · simp

/-- In a row of `colorMatrix` whose level has the letter `x`, the product with a colouring `f` is,
up to the sign `colorSign`, the colour after the letter minus the colour that `colorStep` gives. -/
theorem colorMatrix_mulVec_some {n : ℕ} (w : BraidWord n) (f : ℕ → ℕ → ℤ)
    (r : Fin (w.length + 1) × Fin n) {x : Fin (n - 1) × Bool} (h : w[r.1.val]? = some x) :
    ∑ c, colorMatrix w r c * f c.1.val c.2.val =
      colorSign x r.2.val * (f (r.1.val + 1) r.2.val - colorStep x (f r.1.val) r.2.val) := by
  have hk : r.1.val < w.length := (List.getElem?_eq_some_iff.mp h).1
  have h1 := x.1.2
  have hi : x.1.val < n := by omega
  have hi' : x.1.val + 1 < n := by omega
  have e0 := sum_seg w f (Nat.succ_le_of_lt hk) r.2.2
  have e1 := sum_seg w f hk.le r.2.2
  have e2 := sum_seg w f hk.le hi
  have e3 := sum_seg w f hk.le hi'
  simp only [colorMatrix, h, mul_assoc, ← Finset.mul_sum]
  congr 1
  simp only [sub_mul, Finset.sum_sub_distrib, e0, colorStep]
  congr 1
  split_ifs <;> simp only [sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum, e1, e2, e3]

/-- In a row of `colorMatrix` whose level has no letter, the product with a colouring `f` is the
colour on that level minus the colour on the first level in the same position. -/
theorem colorMatrix_mulVec_none {n : ℕ} (w : BraidWord n) (f : ℕ → ℕ → ℤ)
    (r : Fin (w.length + 1) × Fin n) (h : w[r.1.val]? = none) :
    ∑ c, colorMatrix w r c * f c.1.val c.2.val = f r.1.val r.2.val - f 0 r.2.val := by
  simp only [colorMatrix, h, sub_mul, Finset.sum_sub_distrib]
  rw [sum_seg w f (Nat.le_of_lt_succ r.1.2) r.2.2, sum_seg w f (Nat.zero_le _) r.2.2]

/-- Before the first letter the colours are those of the first level. -/
theorem colorAt_zero {n : ℕ} (w : BraidWord n) (f : ℕ → ℤ) : colorAt w f 0 = f := rfl

/-- If `x` is the letter `k` of the word, then the colours after it are `colorStep x` of those
before it. -/
theorem colorAt_succ {n : ℕ} (w : BraidWord n) (f : ℕ → ℤ) {k : ℕ} {x : Fin (n - 1) × Bool}
    (h : w[k]? = some x) : colorAt w f (k + 1) = colorStep x (colorAt w f k) := by
  simp [colorAt, List.take_add_one, h, List.foldl_append]

/-- The colours after the last letter are obtained by folding `colorStep` over the word. -/
theorem colorAt_length {n : ℕ} (w : BraidWord n) (f : ℕ → ℤ) :
    colorAt w f w.length = w.foldl (fun g x => colorStep x g) f := by
  simp [colorAt]

/-! ## Exchanging the deleted row -/

/-- If the linear combination of the rows of a square matrix with the coefficients `u` vanishes, and
`Dᵢ` is the determinant after the row `i` is replaced by a fixed vector, then `u s * Dᵣ = u r * Dₛ`
for all rows `r` and `s`. -/
private lemma mul_det_updateRow {ι : Type*} [Fintype ι] [DecidableEq ι] (F : Matrix ι ι ℤ)
    (u v : ι → ℤ) (hu : ∑ i, u i • F i = 0) (r s : ι) :
    u s * (F.updateRow r v).det = u r * (F.updateRow s v).det := by
  rcases eq_or_ne r s with rfl | hrs
  · rfl
  have h1 : ∑ i, u i • (F.updateRow r v) i = u r • (v + (-1 : ℤ) • F r) := by
    have h2 : ∀ i, u i • (F.updateRow r v) i =
        u i • F i + if i = r then u r • (v + (-1 : ℤ) • F r) else 0 := by
      intro i
      split_ifs with h
      · subst h
        rw [Matrix.updateRow_self]
        ext j
        simp
      · rw [Matrix.updateRow_ne h, add_zero]
    simp only [h2, Finset.sum_add_distrib, hu, zero_add, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]
  have h3 := Matrix.det_updateRow_sum (F.updateRow r v) s u
  rw [h1, Matrix.det_updateRow_smul, Matrix.det_updateRow_add, Matrix.det_updateRow_smul,
    smul_eq_mul] at h3
  have h4 : ((F.updateRow r v).updateRow s v).det = 0 := by
    apply Matrix.det_zero_of_row_eq hrs
    rw [Matrix.updateRow_ne hrs, Matrix.updateRow_self, Matrix.updateRow_self]
  have h5 : ((F.updateRow r v).updateRow s (F r)).det = -(F.updateRow s v).det := by
    have h6 : (F.updateRow r v).updateRow s (F r) =
        (F.updateRow s v).submatrix (Equiv.swap r s) id := by
      ext i j
      rw [Matrix.submatrix_apply, id]
      rcases eq_or_ne i s with rfl | his
      · rw [Matrix.updateRow_self, Equiv.swap_apply_right, Matrix.updateRow_ne hrs]
      · rw [Matrix.updateRow_ne his]
        rcases eq_or_ne i r with rfl | hir
        · rw [Matrix.updateRow_self, Equiv.swap_apply_left, Matrix.updateRow_self]
        · rw [Matrix.updateRow_ne hir, Equiv.swap_apply_of_ne_of_ne hir his,
            Matrix.updateRow_ne his]
    rw [h6, Matrix.det_permute, Equiv.Perm.sign_swap hrs]
    simp
  rw [h4, h5] at h3
  linarith

/-! ## Three strands -/

/-- The alternating sum of the colours of three strands. -/
private def altSum (f : ℕ → ℤ) : ℤ := f 0 - f 1 + f 2

private lemma altSum_step (x : Fin (3 - 1) × Bool) (f : ℕ → ℤ) :
    altSum (colorStep x f) = altSum f := by
  obtain ⟨i, b⟩ := x
  fin_cases i <;> cases b <;> simp [altSum, colorStep] <;> ring

private def altCoeff (j : ℕ) : ℤ := if j = 1 then -1 else 1

/-- The coefficients of the linear relation between the rows of `colorMatrix`. -/
private def rowCoeff (w : BraidWord 3) (r : Fin (w.length + 1) × Fin 3) : ℤ :=
  match w[r.1.val]? with
  | none => -altCoeff r.2.val
  | some x => colorSign x r.2.val * altCoeff r.2.val

private lemma colorSign_mul_self {n : ℕ} (x : Fin (n - 1) × Bool) (j : ℕ) :
    colorSign x j * colorSign x j = 1 := by
  unfold colorSign; split_ifs <;> rfl

private lemma abs_colorSign {n : ℕ} (x : Fin (n - 1) × Bool) (j : ℕ) : |colorSign x j| = 1 := by
  unfold colorSign; split_ifs <;> rfl

private lemma abs_rowCoeff (w : BraidWord 3) (r : Fin (w.length + 1) × Fin 3) :
    |rowCoeff w r| = 1 := by
  have h : |altCoeff r.2.val| = 1 := by unfold altCoeff; split_ifs <;> rfl
  unfold rowCoeff
  split
  · rw [abs_neg, h]
  · rw [abs_mul, abs_colorSign, h, one_mul]

private lemma rows_relation (w : BraidWord 3) : ∑ r, rowCoeff w r • colorMatrix w r = 0 := by
  ext c
  rw [Finset.sum_apply, Fintype.sum_prod_type, Fin.sum_univ_castSucc]
  have h1 : ∀ k : Fin w.length, ∑ j : Fin 3,
      (rowCoeff w (k.castSucc, j) • colorMatrix w (k.castSucc, j)) c =
        altSum (colorSeg w c (k.val + 1)) - altSum (colorSeg w c k.val) := by
    intro k
    have hk : w[k.val]? = some w[k.val] := List.getElem?_eq_getElem k.2
    have h2 : ∀ j : Fin 3, (rowCoeff w (k.castSucc, j) • colorMatrix w (k.castSucc, j)) c =
        altCoeff j.val * (colorSeg w c (k.val + 1) j.val -
          colorStep w[k.val] (colorSeg w c k.val) j.val) := by
      intro j
      simp only [Pi.smul_apply, smul_eq_mul, rowCoeff, colorMatrix, Fin.val_castSucc, hk]
      linear_combination (altCoeff j.val * (colorSeg w c (k.val + 1) j.val -
          colorStep w[k.val] (colorSeg w c k.val) j.val)) * colorSign_mul_self w[k.val] j.val
    rw [← altSum_step w[k.val] (colorSeg w c k.val)]
    simp only [h2, Fin.sum_univ_three]
    simp [altCoeff, altSum]
    ring
  have h3 : ∑ j : Fin 3, (rowCoeff w (Fin.last _, j) • colorMatrix w (Fin.last _, j)) c =
      altSum (colorSeg w c 0) - altSum (colorSeg w c w.length) := by
    have hk : w[w.length]? = none := List.getElem?_eq_none le_rfl
    simp only [Pi.smul_apply, smul_eq_mul, rowCoeff, colorMatrix, Fin.val_last, hk,
      Fin.sum_univ_three]
    simp [altCoeff, altSum]
    ring
  simp only [h1, h3]
  rw [Fin.sum_univ_eq_sum_range
    (fun k => altSum (colorSeg w c (k + 1)) - altSum (colorSeg w c k)),
    Finset.sum_range_sub (fun k => altSum (colorSeg w c k))]
  simp

/-- The colours of three strands after a word, in the basis `c₀ - c₁`, `c₁ - c₂`, `c₀ - c₁ + c₂` of
the linear functions, are given by the transposed monodromy. -/
private lemma foldl_colorStep (w : BraidWord 3) (f : ℕ → ℤ) :
    let g := w.foldl (fun g x => colorStep x g) f
    let M := (monodromy (braidOf w)).1
    g 0 - g 1 = M 0 0 * (f 0 - f 1) + M 1 0 * (f 1 - f 2) ∧
      g 1 - g 2 = M 0 1 * (f 0 - f 1) + M 1 1 * (f 1 - f 2) ∧
      g 0 - g 1 + g 2 = f 0 - f 1 + f 2 := by
  induction w generalizing f with
  | nil => simp [braidOf]
  | cons x w ih =>
    have h1 : braidOf (x :: w) = braidOf (n := 3) [x] * braidOf w := by simp [braidOf]
    obtain ⟨e1, e2, e3⟩ := ih (colorStep x f)
    rw [h1, map_mul, Matrix.SpecialLinearGroup.coe_mul, List.foldl_cons]
    set M := (monodromy (braidOf w)).1
    have h2 : (monodromy (braidOf (n := 3) [x])).1 =
        if x.1.val = 0 then (if x.2 then !![1, 1; 0, 1] else !![1, -1; 0, 1])
        else (if x.2 then !![1, 0; -1, 1] else !![1, 0; 1, 1]) := by
      have h3 : monodromy (PresentedGroup.of (0 : Fin (3 - 1))) = matR := monodromy_s1
      have h4 : monodromy (PresentedGroup.of (1 : Fin (3 - 1))) = matL⁻¹ := monodromy_s2
      obtain ⟨i, b⟩ := x
      fin_cases i <;> cases b <;> simp [braidOf, h3, h4] <;> decide
    intro g N
    simp only [N, h2, Matrix.mul_apply, Fin.sum_univ_two]
    refine ⟨e1.trans ?_, e2.trans ?_, e3.trans ?_⟩ <;>
    · obtain ⟨i, b⟩ := x
      fin_cases i <;> cases b <;> simp [colorStep] <;> ring

/-- The colouring with the colour `1` in the position `i` and `0` in the others. -/
private def unit (i j : ℕ) : ℤ := if j = i then 1 else 0

/-- The columns of the matrix that clears the first block column of `colorMatrix`. -/
private def clearing (w : BraidWord 3) (c : Fin (w.length + 1) × Fin 3) (k j : ℕ) : ℤ :=
  if c.1.val = 0 then colorAt w (unit c.2.val) k j else if k = c.1.val then unit c.2.val j else 0

private lemma det_clearing (w : BraidWord 3) :
    (Matrix.of fun r c : Fin (w.length + 1) × Fin 3 => clearing w c r.1.val r.2.val).det = 1 := by
  rw [Matrix.twoBlockTriangular_det' _ (fun x => x.1.val = 0)]
  · have h1 : ∀ p : Fin (w.length + 1) × Fin 3 → Prop, ∀ _ : DecidablePred p,
        (∀ r c, p r → p c → clearing w c r.1.val r.2.val = if r = c then 1 else 0) →
        (Matrix.toSquareBlockProp (Matrix.of fun r c : Fin (w.length + 1) × Fin 3 =>
          clearing w c r.1.val r.2.val) p).det = 1 := by
      intro p _ hp
      rw [← Matrix.det_one (n := {a // p a})]
      congr 1
      ext ⟨r, hr⟩ ⟨c, hc⟩
      simp only [Matrix.toSquareBlockProp_def, Matrix.of_apply, Matrix.one_apply, Subtype.mk.injEq]
      exact hp r c hr hc
    rw [h1, h1, one_mul]
    · rintro ⟨r, j⟩ ⟨c, i⟩ hr hc
      simp only at hr hc
      simp only [clearing, hc, ite_false, unit, Prod.mk.injEq, Fin.ext_iff]
      split_ifs <;> simp_all
    · rintro ⟨r, j⟩ ⟨c, i⟩ hr hc
      simp only at hr hc
      simp only [clearing, hr, hc, ite_true, colorAt_zero, unit, Prod.mk.injEq, Fin.ext_iff,
        true_and]
  · rintro ⟨r, j⟩ hr ⟨c, i⟩ hc
    simp only at hr hc
    simp only [Matrix.of_apply, clearing, hr, hc, ite_false, Ne.symm hc]

/-- `colorMatrix` with the row of the segment `(m, 0)` replaced by a unit vector, where `m` is the
length of the word. -/
private def bordered (w : BraidWord 3) :
    Matrix (Fin (w.length + 1) × Fin 3) (Fin (w.length + 1) × Fin 3) ℤ :=
  (colorMatrix w).updateRow (Fin.last _, 0) (Pi.single (0, 0) 1)

private lemma natAbs_minor (w : BraidWord 3) : (linkDet w : ℤ) = |(bordered w).det| := by
  have h1 := mul_det_updateRow (colorMatrix w) (rowCoeff w) (Pi.single (0, 0) 1)
    (rows_relation w) (0, 0) (Fin.last _, 0)
  have h2 := congrArg abs h1
  rw [abs_mul, abs_mul, abs_rowCoeff, abs_rowCoeff, one_mul, one_mul] at h2
  rw [bordered, ← h2, linkDet_eq_colorMatrix, Int.natCast_natAbs]
  congr 1
  symm
  rw [Matrix.twoBlockTriangular_det' _ (fun x => x.1.val = 0 ∧ x.2.val = 0)]
  · have h3 : (Matrix.toSquareBlockProp ((colorMatrix w).updateRow (0, 0) (Pi.single (0, 0) 1))
        (fun x => x.1.val = 0 ∧ x.2.val = 0)).det = 1 := by
      rw [← Matrix.det_one (n := {x : Fin (w.length + 1) × Fin 3 // x.1.val = 0 ∧ x.2.val = 0})]
      congr 1
      ext ⟨⟨r, j⟩, hr⟩ ⟨⟨c, i⟩, hc⟩
      obtain ⟨rfl, rfl⟩ : r = 0 ∧ j = 0 := ⟨Fin.ext hr.1, Fin.ext hr.2⟩
      obtain ⟨rfl, rfl⟩ : c = 0 ∧ i = 0 := ⟨Fin.ext hc.1, Fin.ext hc.2⟩
      simp [Matrix.toSquareBlockProp_def]
    rw [h3, one_mul]
    congr 1
    ext ⟨r, hr⟩ ⟨c, hc⟩
    have : r ≠ (0, 0) := by rintro rfl; exact hr ⟨rfl, rfl⟩
    simp only [Matrix.toSquareBlockProp_def, Matrix.of_apply, Matrix.submatrix_apply]
    rw [Matrix.updateRow_ne this]
  · rintro ⟨r, j⟩ hr ⟨c, i⟩ hc
    obtain ⟨rfl, rfl⟩ : r = 0 ∧ j = 0 := ⟨Fin.ext hr.1, Fin.ext hr.2⟩
    rw [Matrix.updateRow_self, Pi.single_eq_of_ne]
    rintro h
    simp only [Prod.mk.injEq] at h
    exact hc ⟨by rw [h.1]; rfl, by rw [h.2]; rfl⟩

/-- The product of `bordered w` with the clearing matrix. -/
private def cleared (w : BraidWord 3) :
    Matrix (Fin (w.length + 1) × Fin 3) (Fin (w.length + 1) × Fin 3) ℤ :=
  bordered w * Matrix.of fun r c => clearing w c r.1.val r.2.val

private lemma cleared_lt (w : BraidWord 3) (k : Fin (w.length + 1)) (hk : k.val < w.length)
    (j : Fin 3) (c : Fin (w.length + 1) × Fin 3) :
    cleared w (k, j) c = colorSign w[k.val] j.val *
      (clearing w c (k.val + 1) j.val - colorStep w[k.val] (clearing w c k.val) j.val) := by
  have h : ((k, j) : Fin (w.length + 1) × Fin 3) ≠ (Fin.last _, 0) := by
    rintro h
    have := congrArg (fun x => x.1.val) h
    simp at this
    omega
  rw [← colorMatrix_mulVec_some w (clearing w c) (k, j) (List.getElem?_eq_getElem hk)]
  simp only [cleared, bordered, Matrix.mul_apply, Matrix.updateRow_ne h, Matrix.of_apply]

private lemma cleared_last (w : BraidWord 3) (j : Fin 3) (hj : j ≠ 0)
    (c : Fin (w.length + 1) × Fin 3) :
    cleared w (Fin.last _, j) c = clearing w c w.length j.val - clearing w c 0 j.val := by
  have h : ((Fin.last w.length, j) : Fin (w.length + 1) × Fin 3) ≠ (Fin.last _, 0) := by
    rintro h
    exact hj (congrArg Prod.snd h)
  have h1 := colorMatrix_mulVec_none w (clearing w c) (Fin.last _, j)
    (List.getElem?_eq_none le_rfl)
  rw [Fin.val_last] at h1
  rw [← h1]
  simp only [cleared, bordered, Matrix.mul_apply, Matrix.updateRow_ne h, Matrix.of_apply]

private lemma cleared_last_zero (w : BraidWord 3) (c : Fin (w.length + 1) × Fin 3) :
    cleared w (Fin.last _, 0) c = clearing w c 0 0 := by
  simp [cleared, bordered, Matrix.mul_apply, Pi.single_apply]

private lemma clearing_step (w : BraidWord 3) (i : Fin 3) (k : ℕ) (hk : k < w.length) :
    clearing w (0, i) (k + 1) = colorStep w[k] (clearing w (0, i) k) := by
  have h : ∀ k, clearing w (0, i) k = colorAt w (unit i.val) k := by
    intro k; ext j; simp [clearing]
  rw [h, h, colorAt_succ w _ (List.getElem?_eq_getElem hk)]

private lemma colorStep_zero {n : ℕ} (x : Fin (n - 1) × Bool) (j : ℕ) :
    colorStep x (fun _ => 0) j = 0 := by
  unfold colorStep; split_ifs <;> simp

private lemma det_corner (w : BraidWord 3) :
    (Matrix.of fun j i : Fin 3 => cleared w (Fin.last _, j) (0, i)).det =
      2 - (monodromy (braidOf w)).1.trace := by
  have h0 : ∀ i j, clearing w (0, i) 0 j = unit i.val j := fun i j => by
    simp [clearing, colorAt_zero]
  have h1 : ∀ i j, clearing w (0, i) w.length j =
      w.foldl (fun g x => colorStep x g) (unit i.val) j := fun i j => by
    simp only [clearing, Fin.val_zero, ite_true, colorAt_length]
  have hdet : (monodromy (braidOf w)).1.det = 1 := (monodromy (braidOf w)).2
  rw [Matrix.det_fin_two] at hdet
  obtain ⟨a1, a2, a3⟩ := foldl_colorStep w (unit 1)
  obtain ⟨b1, b2, b3⟩ := foldl_colorStep w (unit 2)
  rw [Matrix.det_fin_three, Matrix.trace_fin_two]
  simp only [Matrix.of_apply, cleared_last_zero, cleared_last w 1 (by decide),
    cleared_last w 2 (by decide), h0, h1]
  simp only [unit] at a1 a2 a3 b1 b2 b3
  norm_num at a1 a2 a3 b1 b2 b3
  simp [unit]
  set M := (monodromy (braidOf w)).1
  set g := w.foldl (fun g x => colorStep x g) (unit 1)
  set h := w.foldl (fun g x => colorStep x g) (unit 2)
  have e1 : g 2 = -1 - (-M 0 0 + M 1 0) := by linarith
  have e2 : g 1 = -1 - (-M 0 0 + M 1 0) + (-M 0 1 + M 1 1) := by linarith
  have e3 : h 2 = 1 + M 1 0 := by linarith
  have e4 : h 1 = 1 + M 1 0 - M 1 1 := by linarith
  rw [e1, e2, e3, e4]
  linear_combination hdet

private lemma abs_det_cleared (w : BraidWord 3) :
    |(cleared w).det| = |2 - (monodromy (braidOf w)).1.trace| := by
  let e : Fin (w.length + 1) × Fin 3 ≃ Fin (w.length + 1) × Fin 3 :=
    (finRotate (w.length + 1)).prodCongr (Equiv.refl _)
  have he : ∀ (l : Fin (w.length + 1)) (hl : l.val < w.length) (i : Fin 3),
      e (l, i) = (⟨l.val + 1, by omega⟩, i) := by
    intro l hl i
    simp only [e, Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply, Prod.mk.injEq, and_true]
    exact finRotate_of_lt hl
  have he' : ∀ i : Fin 3, e (Fin.last _, i) = (0, i) := by
    intro i
    simp only [e, Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply, Prod.mk.injEq, and_true]
    exact finRotate_last
  set H := (cleared w).submatrix (Equiv.refl _) e with hH
  have h1 : ∀ (k l : Fin (w.length + 1)) (j i : Fin 3), k < l → H (k, j) (l, i) = 0 := by
    intro k l j i hkl
    have hk : k.val < w.length := by have := l.2; have : k.val < l.val := hkl; omega
    simp only [hH, Matrix.submatrix_apply, Equiv.refl_apply]
    rcases Fin.eq_castSucc_or_eq_last l with ⟨l', rfl⟩ | rfl
    · have hl : k.val < l'.val := hkl
      rw [he _ (by simp) i, cleared_lt w k hk]
      have h2 : clearing w (⟨l'.castSucc.val + 1, by simp⟩, i) k.val = fun _ => 0 := by
        ext j
        simp [clearing]
        omega
      rw [h2, colorStep_zero]
      simp [clearing]
      omega
    · rw [he', cleared_lt w k hk, clearing_step w i _ hk, sub_self, mul_zero]
  have h2 : H.transpose.BlockTriangular Prod.fst := by
    rintro ⟨k, j⟩ ⟨l, i⟩ h
    exact h1 _ _ _ _ h
  rw [← Matrix.abs_det_submatrix_equiv_equiv (Equiv.refl _) e (cleared w), ← hH,
    ← Matrix.det_transpose, h2.det_fintype, Fin.prod_univ_castSucc, abs_mul, Finset.abs_prod]
  let ψ : ∀ k : Fin (w.length + 1), Fin 3 ≃ {x : Fin (w.length + 1) × Fin 3 // x.1 = k} := fun k =>
    { toFun := fun j => ⟨(k, j), rfl⟩
      invFun := fun x => x.1.2
      left_inv := fun _ => rfl
      right_inv := by rintro ⟨⟨a, b⟩, h⟩; simp only at h; subst h; rfl }
  have h3 : ∀ k : Fin w.length, |(H.transpose.toSquareBlock Prod.fst k.castSucc).det| = 1 := by
    intro k
    rw [← Matrix.det_submatrix_equiv_self (ψ k.castSucc)]
    have h4 : (H.transpose.toSquareBlock Prod.fst k.castSucc).submatrix (ψ k.castSucc)
        (ψ k.castSucc) = Matrix.diagonal fun j : Fin 3 => colorSign w[k.val] j.val := by
      ext i j
      simp only [Matrix.submatrix_apply, Matrix.toSquareBlock_def, Matrix.of_apply, ψ,
        Equiv.coe_fn_mk, Matrix.transpose_apply, hH, Equiv.refl_apply]
      rw [he _ (by simp) i, cleared_lt w _ (by simp)]
      have h2 : clearing w (⟨k.castSucc.val + 1, by simp⟩, i) k.castSucc.val = fun _ => 0 := by
        ext j
        simp [clearing]
      rw [h2, colorStep_zero]
      simp [clearing, unit, Matrix.diagonal_apply, Fin.ext_iff, eq_comm]
      split_ifs with h
      · rw [h]
      · rfl
    rw [h4, Matrix.det_diagonal, Finset.abs_prod]
    simp [abs_colorSign]
  rw [Finset.prod_congr rfl fun k _ => h3 k, Finset.prod_const_one, one_mul,
    ← Matrix.det_submatrix_equiv_self (ψ (Fin.last _)), ← det_corner, ← Matrix.det_transpose]
  congr 2
  ext j i
  simp only [Matrix.submatrix_apply, Matrix.toSquareBlock_def, Matrix.of_apply, ψ,
    Equiv.coe_fn_mk, Matrix.transpose_apply, hH, Equiv.refl_apply, he']

/-- The determinant of a closed 3-braid is `|2 - trace M|`, where `M` is the monodromy matrix of the
braid. -/
theorem linkDet_three (w : BraidWord 3) :
    (linkDet w : ℤ) = |2 - (monodromy (braidOf w)).1.trace| := by
  rw [natAbs_minor, ← abs_det_cleared, cleared, Matrix.det_mul, det_clearing, mul_one]

end StableKnotVolume
