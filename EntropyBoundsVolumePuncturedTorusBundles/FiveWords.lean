/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EntropyBoundsVolumePuncturedTorusBundles.Common
public import EntropyBoundsVolumePuncturedTorusBundles.Motions
public import Mathlib.Tactic.IntervalCases

/-!
# The motions of the words `(s₁⁸ s₂⁻¹)ᴺ` and `((s₂ s₃ s₂)⁴ s₁⁻¹ s₄⁻¹)ᴺ`

For `N ≥ 1` both closed braids are links of motions with `5 N` pieces. In each block the first four
pieces are the four words `s₁²` or `s₂ s₃ s₂`, and the fifth piece is `s₂⁻¹` or `s₁⁻¹ s₄⁻¹`.
-/

@[expose] public section

noncomputable section

namespace StableKnotVolume.Motion

/-! ## Half turns -/

/-- The complex number of modulus `1` and argument `π x`. -/
def half (x : ℝ) : ℂ := Complex.exp ((Real.pi * x : ℝ) * Complex.I)

/-- The function `half` is continuous. -/
@[fun_prop]
theorem continuous_half : Continuous half := by unfold half; fun_prop

/-- The function `half` turns sums into products. -/
theorem half_add (x y : ℝ) : half (x + y) = half x * half y := by
  rw [half, half, half, ← Complex.exp_add]; congr 1; push_cast; ring

/-- The value of `half` at `0` is `1`. -/
theorem half_zero : half 0 = 1 := by simp [half]

/-- The value of `half` at `1` is `-1`. -/
theorem half_one : half 1 = -1 := by
  rw [half, mul_one]; exact Complex.exp_pi_mul_I

/-- The value of `half` at `-1` is `-1`. -/
theorem half_neg_one : half (-1) = -1 := by
  have h := half_add 1 (-1)
  rw [add_neg_cancel, half_zero, half_one] at h
  linear_combination h

/-- The value of `half` at `2` is `1`. -/
theorem half_two : half 2 = 1 := by
  rw [show (2 : ℝ) = 1 + 1 by norm_num, half_add, half_one]; norm_num

/-- The number `x`, cut off at `0` and at `1`. -/
def ramp (x : ℝ) : ℝ := max 0 (min x 1)

/-- The function `ramp` is continuous. -/
@[fun_prop]
theorem continuous_ramp : Continuous ramp := by unfold ramp; fun_prop

/-- For `x ≤ 0` the value of `ramp` is `0`. -/
theorem ramp_of_nonpos {x : ℝ} (h : x ≤ 0) : ramp x = 0 :=
  max_eq_left ((min_le_left _ _).trans h)

/-- For `x ≥ 1` the value of `ramp` is `1`. -/
theorem ramp_of_one_le {x : ℝ} (h : 1 ≤ x) : ramp x = 1 := by
  rw [ramp, min_eq_right h, max_eq_right zero_le_one]

/-- For `0 ≤ x ≤ 1` the value of `ramp` is `x`. -/
theorem ramp_of_mem {x : ℝ} (h : 0 ≤ x) (h' : x ≤ 1) : ramp x = x := by
  rw [ramp, min_eq_left h', max_eq_right h]

/-! ## The points of a braid during one letter -/

/-- The positions of the `n` points when the part `x` of the letter `(i, ε)` has been performed. -/
def letterPoints (n : ℕ) (i : Fin (n - 1)) (ε : Bool) (x : ℝ) : Set ℂ :=
  {ζ | (∃ j : Fin n, j.val ≠ i.val ∧ j.val ≠ i.val + 1 ∧ ζ = (j.val : ℂ)) ∨
    ζ = (i.val : ℂ) + 1 / 2 + half ((if ε then 1 else -1) * x) / 2 ∨
    ζ = (i.val : ℂ) + 1 / 2 - half ((if ε then 1 else -1) * x) / 2}

/-- At the start and at the end of a letter the points are at the integers `0, …, n - 1`. -/
theorem letterPoints_end (n : ℕ) (i : Fin (n - 1)) (ε : Bool) {x : ℝ} (hx : x = 0 ∨ x = 1) :
    letterPoints n i ε x = {ζ | ∃ j : Fin n, ζ = (j.val : ℂ)} := by
  have hi := i.2
  have h1 : half ((if ε then 1 else -1) * x) = 1 ∨ half ((if ε then 1 else -1) * x) = -1 := by
    rcases hx with rfl | rfl
    · left; rw [mul_zero, half_zero]
    · right; cases ε <;> simp [half_one, half_neg_one]
  have h2 : ∀ ζ : ℂ, (ζ = (i.val : ℂ) + 1 / 2 + half ((if ε then 1 else -1) * x) / 2 ∨
      ζ = (i.val : ℂ) + 1 / 2 - half ((if ε then 1 else -1) * x) / 2) ↔
      ζ = (i.val : ℂ) ∨ ζ = ((i.val + 1 : ℕ) : ℂ) := by
    intro ζ
    have h3 : (i.val : ℂ) + 1 / 2 + 1 / 2 = ((i.val + 1 : ℕ) : ℂ) := by push_cast; ring
    have h4 : (i.val : ℂ) + 1 / 2 - 1 / 2 = i.val := by ring
    have h5 : (i.val : ℂ) + 1 / 2 + -1 / 2 = i.val := by ring
    have h6 : (i.val : ℂ) + 1 / 2 - -1 / 2 = ((i.val + 1 : ℕ) : ℂ) := by push_cast; ring
    rcases h1 with h1 | h1 <;> rw [h1]
    · rw [h3, h4, or_comm]
    · rw [h5, h6]
  ext ζ
  simp only [letterPoints, Set.mem_ofPred_eq, h2]
  constructor
  · rintro (⟨j, -, -, h⟩ | h | h)
    · exact ⟨j, h⟩
    · exact ⟨⟨i.val, by omega⟩, h⟩
    · exact ⟨⟨i.val + 1, by omega⟩, h⟩
  · rintro ⟨j, h⟩
    by_cases h3 : j.val = i.val
    · right; left; rw [h, h3]
    · by_cases h4 : j.val = i.val + 1
      · right; right; rw [h, h4]
      · exact Or.inl ⟨j, h3, h4, h⟩

private theorem strandPoints_of_floor {n : ℕ} {w : BraidWord n} {k : ℕ} {i : Fin (n - 1)} {ε : Bool}
    (h : w[k]? = some (i, ε)) {t : ℝ} (ht : ⌊t * w.length⌋₊ = k) :
    strandPoints w t = letterPoints n i ε (t * w.length - k) := by
  ext ζ
  have h1 : Complex.exp (((if ε then 1 else -1) * Real.pi * (t * w.length - k) : ℝ) * Complex.I) =
      half ((if ε then 1 else -1) * (t * w.length - k)) := by
    rw [half]; congr 3; ring
  simp only [strandPoints, letterPoints, Set.mem_ofPred_eq, ht, h, h1]
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨δ, rfl | rfl, h2⟩
    · left; rw [h2]; ring
    · right; rw [h2]; ring
  · rintro (h2 | h2)
    · exact ⟨1 / 2, Or.inl rfl, by rw [h2]; ring⟩
    · exact ⟨-1 / 2, Or.inr rfl, by rw [h2]; ring⟩

/-- The points of the braid of `w` during the letter number `k`, both ends included. -/
theorem strandPoints_eq {n : ℕ} {w : BraidWord n} {k : ℕ} {i : Fin (n - 1)} {ε : Bool}
    (h : w[k]? = some (i, ε)) {t x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (ht : t * w.length = k + x) :
    strandPoints w t = letterPoints n i ε x := by
  rcases lt_or_eq_of_le hx.2 with h1 | rfl
  · have h2 : ⌊t * w.length⌋₊ = k := by
      rw [Nat.floor_eq_iff (by rw [ht]; have := hx.1; positivity), ht]
      constructor <;> linarith [hx.1]
    rw [strandPoints_of_floor h h2, ht, add_sub_cancel_left]
  · have h2 : ⌊t * w.length⌋₊ = k + 1 := by
      rw [ht]; exact_mod_cast Nat.floor_natCast (R := ℝ) (k + 1)
    rw [letterPoints_end n i ε (Or.inr rfl)]
    cases h3 : w[k + 1]? with
    | none => simp only [strandPoints, h2, h3]
    | some y =>
      obtain ⟨i', ε'⟩ := y
      rw [strandPoints_of_floor h3 h2, letterPoints_end n i' ε' (Or.inl ?_)]
      rw [ht]; push_cast; ring

/-! ## The letters of a power -/

private theorem getElem?_flatten_replicate {α : Type*} (l : List α) {N j r : ℕ} (hj : j < N)
    (hr : r < l.length) : (List.replicate N l).flatten[l.length * j + r]? = l[r]? := by
  induction N generalizing j with
  | zero => exact absurd hj (Nat.not_lt_zero j)
  | succ N ih =>
    rw [List.replicate_succ, List.flatten_cons]
    cases j with
    | zero => rw [Nat.mul_zero, Nat.zero_add, List.getElem?_append_left hr]
    | succ j =>
      rw [List.getElem?_append_right (by rw [Nat.mul_succ]; omega),
        show l.length * (j + 1) + r - l.length = l.length * j + r by rw [Nat.mul_succ]; omega]
      exact ih (Nat.lt_of_succ_lt_succ hj)

private theorem length_flatten_replicate {α : Type*} (l : List α) (N : ℕ) :
    (List.replicate N l).flatten.length = l.length * N := by
  simp [Nat.mul_comm]

/-- The word `s₁⁸ s₂⁻¹`. -/
private abbrev block3 : BraidWord 3 :=
  List.replicate 8 ((⟨0, Nat.zero_lt_two⟩ : Fin (3 - 1)), true) ++ [(⟨1, Nat.one_lt_two⟩, false)]

/-- The word `(s₂ s₃ s₂)⁴ s₁⁻¹ s₄⁻¹`. -/
private abbrev block5 : BraidWord 5 :=
  (List.replicate 4
    [((1 : Fin (5 - 1)), true), ((2 : Fin (5 - 1)), true), ((1 : Fin (5 - 1)), true)]).flatten ++
    [((0 : Fin (5 - 1)), false), ((3 : Fin (5 - 1)), false)]

private theorem threeWord_letter {N j r : ℕ} (hj : j < N) (hr : r < 9) :
    (threeWord N)[9 * j + r]? = block3[r]? :=
  getElem?_flatten_replicate block3 hj hr

private theorem fiveWord_letter {N j r : ℕ} (hj : j < N) (hr : r < 14) :
    (fiveWord N)[14 * j + r]? = block5[r]? :=
  getElem?_flatten_replicate block5 hj hr

private theorem threeWord_length (N : ℕ) : ((threeWord N).length : ℝ) = 9 * N := by
  rw [threeWord, length_flatten_replicate block3 N]; push_cast; norm_num

private theorem fiveWord_length (N : ℕ) : ((fiveWord N).length : ℝ) = 14 * N := by
  rw [fiveWord, length_flatten_replicate block5 N]; push_cast; norm_num

/-! ## The clocks -/

/-- The clock of the word `(s₁⁸ s₂⁻¹)ᴺ`: the first four pieces of a block have two letters each, the
fifth has one. -/
def clock3 (N k : ℕ) : ℝ := ((9 * (k / 5) + 2 * (k % 5) : ℕ) : ℝ) / (9 * N)

/-- The clock of the word `((s₂ s₃ s₂)⁴ s₁⁻¹ s₄⁻¹)ᴺ`: the first four pieces of a block have three
letters each, the fifth has two. -/
def clock5 (N k : ℕ) : ℝ := ((14 * (k / 5) + 3 * (k % 5) : ℕ) : ℝ) / (14 * N)

private theorem isClock_of {N : ℕ} (hN : 1 ≤ N) (L : ℝ) (hL : 0 < L) (a : ℕ → ℕ)
    (h1 : ∀ k, a k < a (k + 1)) (h0 : a 0 = 0) (h2 : (a (5 * N) : ℝ) = L * N) :
    IsClock (5 * N) fun k => (a k : ℝ) / (L * N) where
  strictMono := by
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    refine strictMono_nat_of_lt_succ fun k => ?_
    exact div_lt_div_of_pos_right (by exact_mod_cast h1 k) (by positivity)
  zero := by simp [h0]
  one := by
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    simp only [h2]
    exact div_self (by positivity)

/-- For `N ≥ 1` the function `clock3 N` is a clock with `5 N` pieces. -/
theorem isClock_clock3 {N : ℕ} (hN : 1 ≤ N) : IsClock (5 * N) (clock3 N) :=
  isClock_of hN 9 (by norm_num) (fun k => 9 * (k / 5) + 2 * (k % 5)) (fun k => by omega) rfl (by
    rw [Nat.mul_div_cancel_left _ (by norm_num), Nat.mul_mod_right]; push_cast; ring)

/-- For `N ≥ 1` the function `clock5 N` is a clock with `5 N` pieces. -/
theorem isClock_clock5 {N : ℕ} (hN : 1 ≤ N) : IsClock (5 * N) (clock5 N) :=
  isClock_of hN 14 (by norm_num) (fun k => 14 * (k / 5) + 3 * (k % 5)) (fun k => by omega) rfl (by
    rw [Nat.mul_div_cancel_left _ (by norm_num), Nat.mul_mod_right]; push_cast; ring)

private theorem clockTime_mul {N : ℕ} (hN : 1 ≤ N) (L : ℝ) (hL : 0 < L) (a : ℕ → ℕ) (k : ℕ)
    {d : ℕ} (hd : a (k + 1) = a k + d) (τ : ℝ) :
    clockTime (fun k => (a k : ℝ) / (L * N)) k τ * (L * N) = a k + d * τ := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  unfold clockTime
  simp only [hd]
  push_cast
  field_simp
  ring

/-! ## The word on three strands -/

/-- The motion of the word `(s₁⁸ s₂⁻¹)ᴺ`. -/
def word3 (k : ℕ) (τ : ℝ) : Fin 3 → ℂ :=
  if k % 5 = 4 then ![0, 3 / 2 - half (-τ) / 2, 3 / 2 + half (-τ) / 2]
  else ![1 / 2 - half (2 * τ) / 2, 1 / 2 + half (2 * τ) / 2, 2]

private theorem range_vec3 (a b c : ℂ) : Set.range ![a, b, c] = {ζ | ζ = a ∨ ζ = b ∨ ζ = c} := by
  ext ζ
  simp [eq_comm]
  tauto

private theorem letter3_zero (x : ℝ) : letterPoints 3 ⟨0, Nat.zero_lt_two⟩ true x =
    {ζ | ζ = 2 ∨ ζ = 1 / 2 + half x / 2 ∨ ζ = 1 / 2 - half x / 2} := by
  ext ζ
  norm_num [letterPoints, Fin.exists_fin_succ]

private theorem letter3_one (x : ℝ) : letterPoints 3 ⟨1, Nat.one_lt_two⟩ false x =
    {ζ | ζ = 0 ∨ ζ = 3 / 2 + half (-x) / 2 ∨ ζ = 3 / 2 - half (-x) / 2} := by
  ext ζ
  have h : (1 + 1 / 2 : ℂ) = 3 / 2 := by norm_num
  simp only [letterPoints, Set.mem_ofPred_eq, Nat.cast_one, h]
  norm_num [Fin.exists_fin_succ]

/-- For `N ≥ 1` the closure of `(s₁⁸ s₂⁻¹)ᴺ` is the link of the motion `word3`. -/
theorem closedBraid_threeWord {N : ℕ} (hN : 1 ≤ N) :
    closedBraid (threeWord N) = pieceLink (5 * N) (clock3 N) word3 := by
  refine closedBraid_eq_pieceLink _ (isClock_clock3 hN) _ fun k hk τ hτ => ?_
  have hj : k / 5 < N := by omega
  have key : ∀ d : ℕ, 9 * ((k + 1) / 5) + 2 * ((k + 1) % 5) = 9 * (k / 5) + 2 * (k % 5) + d →
      clockTime (clock3 N) k τ * (threeWord N).length = 9 * (k / 5 : ℕ) + 2 * (k % 5 : ℕ) + d * τ :=
    fun d hd => by
      rw [threeWord_length]
      refine (clockTime_mul hN 9 (by norm_num) (fun k => 9 * (k / 5) + 2 * (k % 5)) k hd τ).trans ?_
      push_cast; ring
  by_cases h4 : k % 5 = 4
  · have h1 := key 1 (by omega)
    rw [h4] at h1
    rw [strandPoints_eq (threeWord_letter hj (r := 8) (by norm_num)) hτ
      (by rw [h1]; push_cast; ring)]
    show letterPoints 3 ⟨1, Nat.one_lt_two⟩ false τ = _
    rw [letter3_one, word3, ite_eq_left h4, range_vec3]
    ext ζ
    simp only [Set.mem_ofPred_eq]
    tauto
  · have h1 := key 2 (by omega)
    have h2 : ∀ r < 8, block3[r]? = some (⟨0, Nat.zero_lt_two⟩, true) := by decide
    rw [word3, ite_eq_right h4, range_vec3]
    rcases le_total τ (1 / 2) with h3 | h3
    · rw [strandPoints_eq (x := 2 * τ) ((threeWord_letter hj (r := 2 * (k % 5)) (by omega)).trans
        (h2 _ (by omega))) ⟨by linarith [hτ.1], by linarith⟩ (by rw [h1]; push_cast; ring),
        letter3_zero]
      ext ζ
      simp only [Set.mem_ofPred_eq]
      tauto
    · rw [strandPoints_eq (x := 2 * τ - 1) ((threeWord_letter hj (r := 2 * (k % 5) + 1)
        (by omega)).trans (h2 _ (by omega))) ⟨by linarith, by linarith [hτ.2]⟩
        (by rw [h1]; push_cast; ring), letter3_zero]
      have h5 : half (2 * τ) = -half (2 * τ - 1) := by
        rw [show 2 * τ = 2 * τ - 1 + 1 by ring, half_add, half_one,
          show 2 * τ - 1 + 1 - 1 = 2 * τ - 1 by ring]; ring
      rw [h5]
      ext ζ
      simp only [Set.mem_ofPred_eq, neg_div, sub_neg_eq_add, ← sub_eq_add_neg]
      tauto

/-! ## The word on five strands -/

/-- The motion of the word `((s₂ s₃ s₂)⁴ s₁⁻¹ s₄⁻¹)ᴺ`. -/
def word5 (k : ℕ) (τ : ℝ) : Fin 5 → ℂ :=
  if k % 5 = 4 then
    ![2, 7 / 2 - half (-ramp (2 * τ - 1)) / 2, 1 / 2 + half (-ramp (2 * τ)) / 2,
      7 / 2 + half (-ramp (2 * τ - 1)) / 2, 1 / 2 - half (-ramp (2 * τ)) / 2]
  else
    ![2 + (half (ramp (3 * τ)) - half (ramp (3 * τ - 2))) / 2,
      2 + (half (ramp (3 * τ - 1)) + half (ramp (3 * τ - 2))) / 2,
      2 - (half (ramp (3 * τ)) + half (ramp (3 * τ - 1))) / 2, 4, 0]

private theorem range_vec5 (a b c d e : ℂ) :
    Set.range ![a, b, c, d, e] = {ζ | ζ = a ∨ ζ = b ∨ ζ = c ∨ ζ = d ∨ ζ = e} := by
  ext ζ
  simp [eq_comm]
  tauto

private theorem letter5_zero (x : ℝ) : letterPoints 5 (0 : Fin (5 - 1)) false x =
    {ζ | (ζ = 2 ∨ ζ = 3 ∨ ζ = 4) ∨ ζ = 1 / 2 + half (-x) / 2 ∨ ζ = 1 / 2 - half (-x) / 2} := by
  ext ζ
  norm_num [letterPoints, Fin.exists_fin_succ]

private theorem letter5_one (x : ℝ) : letterPoints 5 (1 : Fin (5 - 1)) true x =
    {ζ | (ζ = 0 ∨ ζ = 3 ∨ ζ = 4) ∨ ζ = 3 / 2 + half x / 2 ∨ ζ = 3 / 2 - half x / 2} := by
  ext ζ
  have h : (((1 : Fin (5 - 1)).val : ℂ) + 1 / 2) = 3 / 2 := by norm_num
  simp only [letterPoints, Set.mem_ofPred_eq, h]
  norm_num [Fin.exists_fin_succ]

private theorem letter5_two (x : ℝ) : letterPoints 5 (2 : Fin (5 - 1)) true x =
    {ζ | (ζ = 0 ∨ ζ = 1 ∨ ζ = 4) ∨ ζ = 5 / 2 + half x / 2 ∨ ζ = 5 / 2 - half x / 2} := by
  ext ζ
  have h : (((2 : Fin (5 - 1)).val : ℂ) + 1 / 2) = 5 / 2 := by norm_num
  simp only [letterPoints, Set.mem_ofPred_eq, h]
  norm_num [Fin.exists_fin_succ]

private theorem letter5_three (x : ℝ) : letterPoints 5 (3 : Fin (5 - 1)) false x =
    {ζ | (ζ = 0 ∨ ζ = 1 ∨ ζ = 2) ∨ ζ = 7 / 2 + half (-x) / 2 ∨ ζ = 7 / 2 - half (-x) / 2} := by
  ext ζ
  have h : (((3 : Fin (5 - 1)).val : ℂ) + 1 / 2) = 7 / 2 := by norm_num
  simp only [letterPoints, Set.mem_ofPred_eq, h]
  norm_num [Fin.exists_fin_succ]

/-- For `N ≥ 1` the closure of `((s₂ s₃ s₂)⁴ s₁⁻¹ s₄⁻¹)ᴺ` is the link of the motion `word5`. -/
theorem closedBraid_fiveWord {N : ℕ} (hN : 1 ≤ N) :
    closedBraid (fiveWord N) = pieceLink (5 * N) (clock5 N) word5 := by
  refine closedBraid_eq_pieceLink _ (isClock_clock5 hN) _ fun k hk τ hτ => ?_
  have hj : k / 5 < N := by omega
  have key : ∀ d : ℕ, 14 * ((k + 1) / 5) + 3 * ((k + 1) % 5) = 14 * (k / 5) + 3 * (k % 5) + d →
      clockTime (clock5 N) k τ * (fiveWord N).length = 14 * (k / 5 : ℕ) + 3 * (k % 5 : ℕ) + d * τ :=
    fun d hd => by
      rw [fiveWord_length]
      refine (clockTime_mul hN 14 (by norm_num) (fun k => 14 * (k / 5) + 3 * (k % 5)) k hd
        τ).trans ?_
      push_cast; ring
  by_cases h4 : k % 5 = 4
  · have h1 := key 2 (by omega)
    rw [h4] at h1
    rw [word5, ite_eq_left h4, range_vec5]
    rcases le_total τ (1 / 2) with h3 | h3
    · rw [strandPoints_eq (x := 2 * τ) (i := 0) (ε := false)
        ((fiveWord_letter hj (r := 12) (by norm_num)).trans (by decide))
        ⟨by linarith [hτ.1], by linarith⟩ (by rw [h1]; push_cast; ring), letter5_zero,
        ramp_of_nonpos (by linarith : 2 * τ - 1 ≤ 0),
        ramp_of_mem (by linarith [hτ.1] : 0 ≤ 2 * τ) (by linarith), neg_zero, half_zero,
        show (7 / 2 - 1 / 2 : ℂ) = 3 by norm_num, show (7 / 2 + 1 / 2 : ℂ) = 4 by norm_num]
      ext ζ
      simp only [Set.mem_ofPred_eq]
      tauto
    · rw [strandPoints_eq (x := 2 * τ - 1) (i := 3) (ε := false)
        ((fiveWord_letter hj (r := 13) (by norm_num)).trans (by decide))
        ⟨by linarith, by linarith [hτ.2]⟩ (by rw [h1]; push_cast; ring), letter5_three,
        ramp_of_one_le (by linarith : 1 ≤ 2 * τ),
        ramp_of_mem (by linarith : 0 ≤ 2 * τ - 1) (by linarith [hτ.2]), half_neg_one,
        show (1 / 2 + -1 / 2 : ℂ) = 0 by norm_num, show (1 / 2 - -1 / 2 : ℂ) = 1 by norm_num]
      ext ζ
      simp only [Set.mem_ofPred_eq]
      tauto
  · have h1 := key 3 (by omega)
    have h2 : ∀ i < 4, block5[3 * i]? = some (1, true) ∧ block5[3 * i + 1]? = some (2, true) ∧
        block5[3 * i + 2]? = some (1, true) := by decide
    have h5 := h2 (k % 5) (by omega)
    rw [word5, ite_eq_right h4, range_vec5]
    rcases le_total (3 * τ) 1 with h3 | h3
    · rw [strandPoints_eq (x := 3 * τ) ((fiveWord_letter hj (r := 3 * (k % 5)) (by omega)).trans
        h5.1) ⟨by linarith [hτ.1], by linarith⟩ (by rw [h1]; push_cast; ring),
        letter5_one, ramp_of_nonpos (by linarith : 3 * τ - 1 ≤ 0),
        ramp_of_nonpos (by linarith : 3 * τ - 2 ≤ 0),
        ramp_of_mem (by linarith [hτ.1] : 0 ≤ 3 * τ) h3, half_zero]
      ext ζ
      simp only [Set.mem_ofPred_eq]
      rw [show 2 + (half (3 * τ) - 1) / 2 = 3 / 2 + half (3 * τ) / 2 by ring,
        show 2 - (half (3 * τ) + 1) / 2 = 3 / 2 - half (3 * τ) / 2 by ring,
        show (2 + (1 + 1) / 2 : ℂ) = 3 by norm_num]
      tauto
    · rcases le_total (3 * τ) 2 with h6 | h6
      · rw [strandPoints_eq (x := 3 * τ - 1) ((fiveWord_letter hj (r := 3 * (k % 5) + 1)
          (by omega)).trans h5.2.1) ⟨by linarith, by linarith⟩ (by rw [h1]; push_cast; ring),
          letter5_two, ramp_of_one_le h3, ramp_of_nonpos (by linarith : 3 * τ - 2 ≤ 0),
          ramp_of_mem (by linarith : 0 ≤ 3 * τ - 1) (by linarith), half_zero, half_one]
        ext ζ
        simp only [Set.mem_ofPred_eq]
        rw [show 2 + (half (3 * τ - 1) + 1) / 2 = 5 / 2 + half (3 * τ - 1) / 2 by ring,
          show 2 - (-1 + half (3 * τ - 1)) / 2 = 5 / 2 - half (3 * τ - 1) / 2 by ring,
          show (2 + (-1 - 1) / 2 : ℂ) = 1 by norm_num]
        tauto
      · rw [strandPoints_eq (x := 3 * τ - 2) ((fiveWord_letter hj (r := 3 * (k % 5) + 2)
          (by omega)).trans h5.2.2) ⟨by linarith, by linarith [hτ.2]⟩
          (by rw [h1]; push_cast; ring), letter5_one, ramp_of_one_le h3,
          ramp_of_one_le (by linarith : 1 ≤ 3 * τ - 1),
          ramp_of_mem (by linarith : 0 ≤ 3 * τ - 2) (by linarith [hτ.2]), half_one]
        ext ζ
        simp only [Set.mem_ofPred_eq]
        rw [show 2 + (-1 - half (3 * τ - 2)) / 2 = 3 / 2 - half (3 * τ - 2) / 2 by ring,
          show 2 + (-1 + half (3 * τ - 2)) / 2 = 3 / 2 + half (3 * τ - 2) / 2 by ring,
          show (2 - (-1 + -1) / 2 : ℂ) = 3 by norm_num]
        tauto

end StableKnotVolume.Motion
