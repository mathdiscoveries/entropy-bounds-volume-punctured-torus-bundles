/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EntropyBoundsVolumePuncturedTorusBundles.Determinant
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# The determinant of a family of closed 5-braids

The closures of the words `((s₂ s₃ s₂)⁴ s₁⁻¹ s₄⁻¹)ᴺ` have a colouring by integers that is not
constant and vanishes on the segment `(0, 0)`. So their determinant is `0`.
-/

@[expose] public section

namespace StableKnotVolume

/-- The colouring of five strands in which only the middle strand has the colour `1`. -/
private def middle (j : ℕ) : ℤ := if j = 2 then 1 else 0

private lemma foldl_replicate {n : ℕ} (f : ℕ → ℤ) (v : BraidWord n)
    (h : v.foldl (fun g x => colorStep x g) f = f) (N : ℕ) :
    (List.replicate N v).flatten.foldl (fun g x => colorStep x g) f = f := by
  induction N with
  | zero => rfl
  | succ N ih => rw [List.replicate_succ, List.flatten_cons, List.foldl_append, h, ih]

private lemma foldl_fiveWord (N : ℕ) :
    (fiveWord N).foldl (fun g x => colorStep x g) middle = middle := by
  apply foldl_replicate
  ext j
  rcases j with _ | _ | _ | _ | _ | j
  · decide
  · decide
  · decide
  · decide
  · decide
  · simp [colorStep, List.replicate]

/-- The closure of the word `((s₂ s₃ s₂)⁴ s₁⁻¹ s₄⁻¹)ᴺ` on five strands has the
determinant `0`. -/
theorem linkDet_five (N : ℕ) : linkDet (fiveWord N) = 0 := by
  set w := fiveWord N
  have h0 : w.foldl (fun g x => colorStep x g) middle = middle := foldl_fiveWord N
  rw [linkDet_eq_colorMatrix, Int.natAbs_eq_zero, ← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨fun x => colorAt w middle x.1.1.val x.1.2.val, fun h => ?_, ?_⟩
  · have := congrFun h ⟨(0, 2), by simp⟩
    simp [colorAt_zero, middle] at this
  · ext ⟨r, hr⟩
    have h1 : ∑ c, colorMatrix w r c * colorAt w middle c.1.val c.2.val = 0 := by
      rcases h : w[r.1.val]? with _ | x
      · rw [colorMatrix_mulVec_none w _ r h]
        have h2 : r.1.val = w.length := by
          have := List.getElem?_eq_none_iff.mp h
          have := r.1.2
          omega
        rw [h2, colorAt_length, colorAt_zero, h0, sub_self]
      · rw [colorMatrix_mulVec_some w _ r h, colorAt_succ w _ h, sub_self, mul_zero]
    rw [← Fintype.sum_subtype_add_sum_subtype (fun c : Fin (w.length + 1) × Fin 5 =>
      ¬(c.1.val = 0 ∧ c.2.val = 0))] at h1
    rw [Finset.sum_eq_zero (s := (Finset.univ : Finset {c : Fin (w.length + 1) × Fin 5 //
      ¬¬(c.1.val = 0 ∧ c.2.val = 0)})), add_zero] at h1
    · exact h1
    · rintro ⟨c, hc⟩ -
      obtain ⟨h2, h3⟩ := not_not.mp hc
      simp only [h2, h3, colorAt_zero]
      simp [middle]

end StableKnotVolume
