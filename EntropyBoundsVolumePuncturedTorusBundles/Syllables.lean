/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EntropyBoundsVolumePuncturedTorusBundles.Layers
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The syllables of a periodic word

The periodic extension of a word with both letters is cut into syllables, the maximal runs of equal
letters. The file describes the edges of the layered triangulation in terms of the syllables, splits
sums over the layers into sums over the syllables, and writes the logarithm of the stretch factor as
a sum over the syllables.
-/

@[expose] public section

noncomputable section

namespace StableKnotVolume

/-- The syllables of the periodic extension of the word `W`, from some starting point on: the
syllable number `i` has the length `a i` and starts at the position `s i`, neighbouring syllables
have different letters, and there are `n` syllables in one period. -/
structure IsSyllables (W : List Bool) (s : ℕ → ℤ) (a : ℕ → ℕ) (n : ℕ) : Prop where
  pos : 0 < n
  one_le : ∀ i, 1 ≤ a i
  start_succ : ∀ i, s (i + 1) = s i + a i
  letter : ∀ i j : ℕ, j < a i → letterAt W (s i + j) = letterAt W (s i)
  letter_succ : ∀ i, letterAt W (s (i + 1)) = !letterAt W (s i)
  length_add : ∀ i, a (i + n) = a i
  start_add : ∀ i, s (i + n) = s i + W.length

/-- The syllables from number `1` on are again the syllables of the word. -/
theorem IsSyllables.shift {W : List Bool} {s : ℕ → ℤ} {a : ℕ → ℕ} {n : ℕ}
    (h : IsSyllables W s a n) : IsSyllables W (fun i => s (i + 1)) (fun i => a (i + 1)) n where
  pos := h.pos
  one_le i := h.one_le _
  start_succ i := h.start_succ _
  letter i := h.letter _
  letter_succ i := h.letter_succ _
  length_add i := by rw [add_right_comm, h.length_add]
  start_add i := by rw [add_right_comm, h.start_add]

private lemma exists_index {s : ℕ → ℤ} {a : ℕ → ℕ} (h1 : ∀ i, 1 ≤ a i)
    (h2 : ∀ i, s (i + 1) = s i + a i) {k : ℤ} (hk : s 0 ≤ k) :
    ∃ i j : ℕ, j < a i ∧ k = s i + j := by
  have h3 : ∀ i : ℕ, s 0 + i ≤ s i := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      have := h1 i
      rw [h2]; push_cast; omega
  have hex : ∃ i, k < s i := ⟨(k - s 0).toNat + 1, by
    have := h3 ((k - s 0).toNat + 1)
    push_cast at this
    omega⟩
  classical
  obtain ⟨i, hi⟩ : ∃ i, Nat.find hex = i + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun h0 => ?_
    have := Nat.find_spec hex
    rw [h0] at this
    omega
  have h4 := Nat.find_spec hex
  have h5 := Nat.find_min hex (m := i) (by omega)
  rw [hi, h2] at h4
  exact ⟨i, (k - s i).toNat, by omega, by omega⟩

private lemma index_unique {s : ℕ → ℤ} {a : ℕ → ℕ} (h2 : ∀ i, s (i + 1) = s i + a i)
    {i j i' j' : ℕ} (hj : j < a i) (hj' : j' < a i') (h : s i + j = s i' + j') :
    i = i' ∧ j = j' := by
  have hmono : Monotone s := monotone_nat_of_le_succ fun i => by rw [h2]; omega
  have h3 := h2 i
  have h4 := h2 i'
  have h5 : i = i' := by
    rcases lt_trichotomy i i' with h5 | h5 | h5
    · have := hmono (show i + 1 ≤ i' from h5)
      omega
    · exact h5
    · have := hmono (show i' + 1 ≤ i from h5)
      omega
  subst h5
  exact ⟨rfl, by omega⟩

/-- The periodic extension of a word with both letters is a sequence of syllables. -/
theorem exists_isSyllables {W : List Bool} (h1 : true ∈ W) (h2 : false ∈ W) :
    ∃ s a n, IsSyllables W s a n := by
  have hm : 0 < W.length := List.length_pos_of_mem h1
  have hex : ∀ k : ℤ, ∃ d : ℕ, letterAt W (k + d) ≠ letterAt W k := by
    intro k
    have h3 : (!letterAt W k) ∈ W := by cases letterAt W k <;> simpa
    obtain ⟨j, hj, hj2⟩ := List.mem_iff_getElem.1 h3
    have h4 := Int.lt_ediv_add_one_mul_self k (by omega : (0 : ℤ) < W.length)
    refine ⟨((k / W.length + 1) * W.length + j - k).toNat, ?_⟩
    rw [Int.toNat_of_nonneg (by omega), add_sub_cancel, letterAt_mul_add _ hj, hj2]
    simp
  classical
  let len : ℤ → ℕ := fun k => Nat.find (hex k)
  have hl1 : ∀ k, letterAt W (k + len k) ≠ letterAt W k := fun k => Nat.find_spec (hex k)
  have hl2 : ∀ k, ∀ d : ℕ, d < len k → letterAt W (k + d) = letterAt W k := fun k d hd =>
    not_not.1 (Nat.find_min (hex k) hd)
  have hl3 : ∀ k, 1 ≤ len k := by
    intro k
    by_contra h
    have := hl1 k
    rw [show len k = 0 by omega] at this
    simp at this
  have hl4 : ∀ k, len (k + W.length) = len k := by
    intro k
    have e : ∀ d : ℕ, letterAt W (k + W.length + d) = letterAt W (k + d) := fun d => by
      rw [add_right_comm, letterAt_add hm]
    rcases lt_trichotomy (len (k + W.length)) (len k) with h | h | h
    · have := hl1 (k + W.length)
      rw [e, letterAt_add hm, hl2 k _ h] at this
      exact absurd rfl this
    · exact h
    · have := hl2 (k + W.length) _ h
      rw [e, letterAt_add hm] at this
      exact absurd this (hl1 k)
  let s : ℕ → ℤ := fun i => Nat.rec (len 0 : ℤ) (fun _ k => k + len k) i
  have hs0 : s 0 = len 0 := rfl
  have hs1 : ∀ i, s (i + 1) = s i + len (s i) := fun _ => rfl
  have hstart : letterAt W (s 0 - 1) ≠ letterAt W (s 0) := by
    have h3 := hl1 0
    have h4 := hl2 0 (len 0 - 1) (by have := hl3 0; omega)
    have h5 := hl3 0
    rw [zero_add] at h3 h4
    rw [hs0, show (len 0 : ℤ) - 1 = (len 0 - 1 : ℕ) by omega, h4]
    exact h3.symm
  obtain ⟨n, j, hj, hn⟩ := exists_index (s := s) (a := fun i => len (s i)) (fun i => hl3 _) hs1
    (k := s 0 + W.length) (by omega)
  have hj0 : j = 0 := by
    by_contra h0
    have h3 := hl2 (s n) j hj
    have h4 := hl2 (s n) (j - 1) (by omega)
    rw [← hn, letterAt_add hm] at h3
    rw [show s n + ((j - 1 : ℕ) : ℤ) = s 0 - 1 + W.length by omega, letterAt_add hm] at h4
    exact hstart (h4.trans h3.symm)
  subst hj0
  rw [Nat.cast_zero, add_zero] at hn
  have hper : ∀ i, s (i + n) = s i + W.length := by
    intro i
    induction i with
    | zero => rw [zero_add, hn]
    | succ i ih => rw [add_right_comm, hs1, ih, hl4, hs1]; ring
  refine ⟨s, fun i => len (s i), n, ?_, fun i => hl3 _, hs1, fun i j => hl2 _ _, fun i => ?_,
    fun i => ?_, hper⟩
  · rcases Nat.eq_zero_or_pos n with h | h
    · rw [h] at hn; omega
    · exact h
  · have := hl1 (s i)
    rw [hs1]
    revert this
    cases letterAt W (s i + len (s i)) <;> cases letterAt W (s i) <;> simp
  · simp only [hper, hl4]

section

variable {W : List Bool} {s : ℕ → ℤ} {a : ℕ → ℕ} {n : ℕ} (h : IsSyllables W s a n)

include h

/-- Values `f i j` that depend `n`-periodically on the number `i` of a syllable, and on a position
`j` in it, are the values of an `m`-periodic function on `ℤ` that takes no other values. -/
theorem IsSyllables.exists_periodic {f : ℕ → ℕ → ℝ} (hf : ∀ i j, f (i + n) j = f i j) :
    ∃ F : ℤ → ℝ, Function.Periodic F W.length ∧ (∀ i j : ℕ, j < a i → F (s i + j) = f i j) ∧
      ∀ k, ∃ i j : ℕ, j < a i ∧ F k = f i j := by
  have hsN : ∀ N i : ℕ, s (i + N * n) = s i + N * W.length := by
    intro N i
    induction N with
    | zero => simp
    | succ N ih =>
      rw [show i + (N + 1) * n = i + N * n + n by ring, h.start_add, ih]; push_cast; ring
  have haN : ∀ N i : ℕ, a (i + N * n) = a i := by
    intro N i
    induction N with
    | zero => simp
    | succ N ih => rw [show i + (N + 1) * n = i + N * n + n by ring, h.length_add, ih]
  have hfN : ∀ N i j : ℕ, f (i + N * n) j = f i j := by
    intro N i j
    induction N with
    | zero => simp
    | succ N ih => rw [show i + (N + 1) * n = i + N * n + n by ring, hf, ih]
  have hm : 0 < W.length := by
    have h1 := h.start_add 0
    have hmono : StrictMono s := strictMono_nat_of_lt_succ fun i => by
      have := h.one_le i
      rw [h.start_succ]; omega
    have := hmono (show 0 < 0 + n by have := h.pos; omega)
    omega
  have wd1 : ∀ (i j i' j' N N' : ℕ), j < a i → j' < a i' → N ≤ N' →
      s i + j - N * W.length = s i' + j' - N' * W.length → f i j = f i' j' := by
    intro i j i' j' N N' hj hj' hN heq
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hN
    have h1 : s (i + d * n) + j = s i' + j' := by
      rw [hsN]; push_cast at heq; linarith
    obtain ⟨rfl, rfl⟩ := index_unique h.start_succ (by rwa [haN]) hj' h1
    rw [hfN]
  have wd : ∀ (i j i' j' N N' : ℕ), j < a i → j' < a i' →
      s i + j - N * W.length = s i' + j' - N' * W.length → f i j = f i' j' := by
    intro i j i' j' N N' hj hj' heq
    rcases le_total N N' with hN | hN
    · exact wd1 i j i' j' N N' hj hj' hN heq
    · exact (wd1 i' j' i j N' N hj' hj hN heq.symm).symm
  have hex : ∀ k : ℤ, ∃ i j N : ℕ, j < a i ∧ k = s i + j - N * W.length := by
    intro k
    have h1 : s 0 ≤ k + (s 0 - k).toNat * W.length := by
      have h2 : ((s 0 - k).toNat : ℤ) ≤ (s 0 - k).toNat * W.length :=
        le_mul_of_one_le_right (by omega) (by omega)
      omega
    obtain ⟨i, j, hj, hk⟩ := exists_index h.one_le h.start_succ h1
    exact ⟨i, j, (s 0 - k).toNat, hj, by rw [← hk]; ring⟩
  choose I J N hJ hk using hex
  refine ⟨fun k => f (I k) (J k), fun k => ?_, fun i j hj => ?_, fun k => ⟨_, _, hJ k, rfl⟩⟩
  · refine wd _ _ _ _ (N (k + W.length) + 1) (N k) (hJ _) (hJ _) ?_
    have e1 := hk k
    have e2 := hk (k + W.length)
    push_cast
    linarith
  · exact wd _ _ _ _ (N (s i + j)) 0 (hJ _) hj (by rw [← hk]; simp)

/-- The sum of an `m`-periodic function over one period is the sum over the `n` syllables and the
positions in them. -/
theorem IsSyllables.sum_eq {G : ℤ → ℝ} (hG : Function.Periodic G W.length) :
    ∑ j : Fin W.length, G j = ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range (a i), G (s i + j) := by
  have h1 : ∀ c : ℤ, ∑ j ∈ Finset.range W.length, G (c + 1 + j) =
      ∑ j ∈ Finset.range W.length, G (c + j) := by
    intro c
    have h2 := Finset.sum_range_succ (fun j : ℕ => G (c + j)) W.length
    have h3 := Finset.sum_range_succ' (fun j : ℕ => G (c + j)) W.length
    rw [hG c] at h2
    have h4 : ∀ j : ℕ, G (c + (j + 1 : ℕ)) = G (c + 1 + j) := fun j => by
      congr 1; push_cast; ring
    simp only [h4, Nat.cast_zero, add_zero] at h3
    linarith
  have h2 : ∀ c : ℤ, ∑ j ∈ Finset.range W.length, G (c + j) =
      ∑ j ∈ Finset.range W.length, G j := by
    intro c
    induction c using Int.induction_on with
    | zero => simp
    | succ i ih => rw [h1, ih]
    | pred i ih => rw [← ih, ← h1, sub_add_cancel]
  have h3 : ∀ N : ℕ, ∃ M : ℕ, s N = s 0 + M ∧ ∑ j ∈ Finset.range M, G (s 0 + j) =
      ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range (a i), G (s i + j) := by
    intro N
    induction N with
    | zero => exact ⟨0, by simp, by simp⟩
    | succ N ih =>
      obtain ⟨M, hM, hM2⟩ := ih
      refine ⟨M + a N, by rw [h.start_succ, hM]; push_cast; ring, ?_⟩
      rw [Finset.sum_range_add, hM2, Finset.sum_range_succ, hM]
      simp only [Nat.cast_add, add_assoc]
  obtain ⟨M, hM, hM2⟩ := h3 n
  have h4 := h.start_add 0
  rw [zero_add] at h4
  obtain rfl : M = W.length := by omega
  rw [← hM2, h2, Finset.sum_range]

private lemma letter_pred (i : ℕ) : letterAt W (s (i + 1) - 1) = !letterAt W (s (i + 1)) := by
  have h1 := h.letter i (a i - 1) (by have := h.one_le i; omega)
  have h2 := h.one_le i
  rw [h.letter_succ, Bool.not_not, ← h1, h.start_succ]
  congr 1
  omega

variable (hm : 0 < W.length)

include hm

/-- The edge that the exchange in a layer keeps, beside the edge that the layer before has added, is
for all layers of a syllable the edge with the number of the first layer of the syllable. -/
theorem IsSyllables.kept_eq {x : ℤ → ℤ}
    (hx : ∀ k, (layerMat W k).1.mulVec (unitVec (!letterAt W k)) = edgeVec W (x k))
    (i : ℕ) {j : ℕ} (hj : j < a (i + 1)) : x (s (i + 1) + j) = s (i + 1) := by
  apply edgeVec_inj hm
  left
  rw [← hx, h.letter _ _ hj, layerMat_unitVec_run hm, layerMat_unitVec hm (letter_pred h i)]
  intro d hd
  rw [Bool.not_not, h.letter _ _ (hd.trans hj)]

/-- In a layer that is not the first one of its syllable, the exchange removes the edge with the
number of the layer. -/
theorem IsSyllables.removed_eq {y : ℤ → ℤ}
    (hy : ∀ k, (layerMat W k).1.mulVec (unitVec (letterAt W k)) = edgeVec W (y k))
    (i : ℕ) {j : ℕ} (hj : j + 1 < a i) : y (s i + (j + 1 : ℕ)) = s i + (j + 1 : ℕ) := by
  apply edgeVec_inj hm
  left
  rw [← hy, layerMat_unitVec hm]
  rw [h.letter _ _ hj, show s i + ((j + 1 : ℕ) : ℤ) - 1 = s i + j by push_cast; ring,
    h.letter _ _ (by omega)]

/-- In the first layer of a syllable, the exchange removes the edge with the number of the first
layer of the syllable before. -/
theorem IsSyllables.removed_start {y : ℤ → ℤ}
    (hy : ∀ k, (layerMat W k).1.mulVec (unitVec (letterAt W k)) = edgeVec W (y k))
    (i : ℕ) : y (s (i + 2)) = s (i + 1) := by
  apply edgeVec_inj hm
  left
  have h1 := h.letter_succ (i + 1)
  rw [← hy, h.start_succ (i + 1), layerMat_unitVec_run hm, ← h.start_succ (i + 1),
    layerMat_unitVec hm]
  · rw [letter_pred h, h1]
  · intro d hd
    rw [← h.start_succ (i + 1), h.letter _ _ hd, h1, Bool.not_not]

/-- If all syllables have length `1`, then the product of the word is conjugate to a positive power
of `L R`. -/
theorem IsSyllables.isConj_pow (h1 : ∀ i, a i = 1) :
    ∃ k : ℕ, 1 ≤ k ∧ IsConj (wordMat W) ((matL * matR) ^ k) := by
  have hs : ∀ i : ℕ, s i = s 0 + i := by
    intro i
    induction i with
    | zero => simp
    | succ i ih => rw [h.start_succ, h1, ih]; push_cast; ring
  have hper : Function.Periodic (letterAt W) W.length := letterAt_add hm
  have halt0 : ∀ p : ℤ, s 0 ≤ p → letterAt W (p + 1) = !letterAt W p := by
    intro p hp
    obtain ⟨d, rfl⟩ : ∃ d : ℕ, p = s 0 + d := ⟨(p - s 0).toNat, by omega⟩
    have h4 := h.letter_succ d
    rwa [hs (d + 1), hs d, Nat.cast_succ, ← add_assoc] at h4
  have halt : ∀ i : ℕ, letterAt W (i + 1) = !letterAt W i := by
    intro i
    have h3 : s 0 ≤ i + (s 0).toNat * W.length := by
      have h2 : ((s 0).toNat : ℤ) ≤ (s 0).toNat * W.length :=
        le_mul_of_one_le_right (by omega) (by omega)
      omega
    have h4 := halt0 _ h3
    have h5 := hper.int_mul (s 0).toNat i
    have h6 := hper.int_mul (s 0).toNat (i + 1)
    rw [Int.cast_id] at h5 h6
    rw [← h5, ← h6, ← h4]
    congr 1
    ring
  have hpow : ∀ j : ℕ, layerMat W ((2 * j : ℕ) : ℤ) =
      (letterMat (letterAt W 0) * letterMat (!letterAt W 0)) ^ j ∧
      letterAt W ((2 * j : ℕ) : ℤ) = letterAt W 0 := by
    intro j
    induction j with
    | zero =>
      have := layerMat_mul_add hm 0 hm
      rw [zero_mul, zero_add, zpow_zero, one_mul, List.take_zero, wordMat_nil] at this
      simpa using this
    | succ j ih =>
      have e1 := halt (2 * j)
      have e2 := halt (2 * j + 1)
      rw [ih.2] at e1
      rw [Nat.cast_succ, e1, Bool.not_not] at e2
      constructor
      · rw [show ((2 * (j + 1) : ℕ) : ℤ) = ((2 * j : ℕ) : ℤ) + 1 + 1 by push_cast; ring,
          layerMat_succ hm, layerMat_succ hm, ih.1, ih.2, e1, pow_succ, mul_assoc]
      · rw [← e2]; congr 1
  have hφ : layerMat W (W.length : ℤ) = wordMat W := by
    have := layerMat_mul_add hm 1 hm
    rwa [one_mul, Nat.cast_zero, add_zero, zpow_one, List.take_zero, wordMat_nil, mul_one] at this
  have hl : letterAt W (W.length : ℤ) = letterAt W 0 := by
    have := letterAt_add hm 0
    rwa [zero_add] at this
  rcases Nat.even_or_odd' W.length with ⟨k, hk | hk⟩
  · refine ⟨k, by omega, ?_⟩
    rw [← hφ, hk, (hpow k).1]
    cases letterAt W 0
    · exact IsConj.refl _
    · rw [isConj_iff]
      refine ⟨matL, ?_⟩
      rw [← conj_pow]
      congr 1
      change matL * (matR * matL) * matL⁻¹ = _
      rw [← mul_assoc, mul_inv_cancel_right]
  · have h3 := halt (2 * k)
    rw [(hpow k).2, ← Nat.cast_succ, ← Nat.add_one, ← hk, hl] at h3
    simp at h3

end

/-! ## The stretch factor -/

private lemma sl_det' (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    (A.1 0 0 : ℝ) * A.1 1 1 - A.1 0 1 * A.1 1 0 = 1 := by
  have h : A.1 0 0 * A.1 1 1 - A.1 0 1 * A.1 1 0 = 1 := by
    rw [← Matrix.det_fin_two]; exact A.2
  exact_mod_cast h

private lemma sl_mul' (A B : Matrix.SpecialLinearGroup (Fin 2) ℤ) (i j : Fin 2) :
    ((A * B).1 i j : ℝ) = A.1 i 0 * B.1 0 j + A.1 i 1 * B.1 1 j := by
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]; push_cast; ring

/-- There are positive numbers `X k`, `Y k` with `(X k, Y k) = W k (X (k + 1), Y (k + 1))` that are
divided by `λ(φ)` when `k` increases by the length of the word. -/
private lemma exists_coords {W : List Bool} (h1 : true ∈ W) (h2 : false ∈ W) :
    ∃ X Y : ℤ → ℝ, (∀ k, 0 < X k ∧ 0 < Y k) ∧
      (∀ k, letterAt W k = true → X k = X (k + 1) + Y (k + 1) ∧ Y k = Y (k + 1)) ∧
      (∀ k, letterAt W k = false → X k = X (k + 1) ∧ Y k = X (k + 1) + Y (k + 1)) ∧
      ∀ k, X k = stretch (wordMat W) * X (k + W.length) ∧
        Y k = stretch (wordMat W) * Y (k + W.length) := by
  have hm : 0 < W.length := List.length_pos_of_mem h1
  have hl : 1 < stretch (wordMat W) :=
    (stretch_spec _ ((three_le_trace_wordMat h1 h2).trans (le_abs_self _))).1
  obtain ⟨x, y, hx, hy, e1, e2⟩ := exists_pos_eigenvector h1 h2
  have hdet := sl_det' (wordMat W)
  let X : ℤ → ℝ := fun k => (layerMat W k).1 1 1 * x - (layerMat W k).1 0 1 * y
  let Y : ℤ → ℝ := fun k => -(layerMat W k).1 1 0 * x + (layerMat W k).1 0 0 * y
  have hR : ∀ k, letterAt W k = true → X k = X (k + 1) + Y (k + 1) ∧ Y k = Y (k + 1) := by
    intro k hk
    simp only [X, Y, layerMat_succ hm, hk, sl_mul', coe_letterMat_true]
    simp
    ring
  have hL : ∀ k, letterAt W k = false → X k = X (k + 1) ∧ Y k = X (k + 1) + Y (k + 1) := by
    intro k hk
    simp only [X, Y, layerMat_succ hm, hk, sl_mul', coe_letterMat_false]
    simp
    ring
  have hP : ∀ k, X k = stretch (wordMat W) * X (k + W.length) ∧
      Y k = stretch (wordMat W) * Y (k + W.length) := by
    intro k
    have h3 := layerMat_add_mul hm k 1
    rw [one_mul, zpow_one] at h3
    simp only [X, Y, h3, sl_mul']
    revert e1 e2 hdet
    generalize stretch (wordMat W) = l
    generalize ((wordMat W).1 0 0 : ℝ) = A
    generalize ((wordMat W).1 0 1 : ℝ) = B
    generalize ((wordMat W).1 1 0 : ℝ) = C
    generalize ((wordMat W).1 1 1 : ℝ) = D
    generalize ((layerMat W k).1 0 0 : ℝ) = p
    generalize ((layerMat W k).1 0 1 : ℝ) = q
    generalize ((layerMat W k).1 1 0 : ℝ) = r
    generalize ((layerMat W k).1 1 1 : ℝ) = t
    intro e1 e2 hdet
    have f1 : l * (D * x - B * y) = x := by
      linear_combination -D * e1 + B * e2 + x * hdet
    have f2 : l * (C * x - A * y) = -y := by
      linear_combination -C * e1 + A * e2 - y * hdet
    constructor
    · linear_combination -t * f1 - q * f2
    · linear_combination r * f1 + p * f2
  have hdown : ∀ k, 0 < X (k + 1) ∧ 0 < Y (k + 1) → 0 < X k ∧ 0 < Y k := by
    intro k hk
    cases hb : letterAt W k
    · rw [(hL k hb).1, (hL k hb).2]; exact ⟨hk.1, add_pos hk.1 hk.2⟩
    · rw [(hR k hb).1, (hR k hb).2]; exact ⟨add_pos hk.1 hk.2, hk.2⟩
  have h0 : 0 < X 0 ∧ 0 < Y 0 := by
    have := layerMat_mul_add hm 0 hm
    rw [zero_mul, zero_add, zpow_zero, one_mul, List.take_zero, wordMat_nil, Nat.cast_zero] at this
    simp only [X, Y, this]
    simp [hx, hy]
  have hneg : ∀ d : ℕ, 0 < X (-d) ∧ 0 < Y (-d) := by
    intro d
    induction d with
    | zero => simpa using h0
    | succ d ih =>
      apply hdown
      rwa [show -((d + 1 : ℕ) : ℤ) + 1 = -d by push_cast; ring]
  have hup : ∀ (N : ℕ) (k : ℤ), 0 < X k ∧ 0 < Y k →
      0 < X (k + N * W.length) ∧ 0 < Y (k + N * W.length) := by
    intro N k hk
    induction N with
    | zero => simpa using hk
    | succ N ih =>
      rw [(hP _).1, (hP _).2] at ih
      rw [show k + ((N + 1 : ℕ) : ℤ) * W.length = k + N * W.length + W.length by push_cast; ring]
      exact ⟨pos_of_mul_pos_right ih.1 (by linarith), pos_of_mul_pos_right ih.2 (by linarith)⟩
  refine ⟨X, Y, fun k => ?_, hR, hL, hP⟩
  have h3 : k ≤ k.toNat * W.length := by
    have h2 : (k.toNat : ℤ) ≤ k.toNat * W.length := le_mul_of_one_le_right (by omega) (by omega)
    omega
  have h4 := hup k.toNat _ (hneg (k.toNat * W.length - k).toNat)
  rwa [Int.toNat_of_nonneg (by omega), neg_sub, sub_add_cancel] at h4

/-- For a word with both letters there are positive numbers `b i` with
`b i = a i * b (i + 1) + b (i + 2)` that are divided by the stretch factor of the product of the
word when `i` increases by the number `n` of syllables. The quotients `b i / b (i + 1)` are the
periodic continued fractions of the syllable lengths. -/
theorem IsSyllables.exists_tails {W : List Bool} {s : ℕ → ℤ} {a : ℕ → ℕ} {n : ℕ}
    (h : IsSyllables W s a n) (h1 : true ∈ W) (h2 : false ∈ W) :
    ∃ b : ℕ → ℝ, (∀ i, 0 < b i) ∧ (∀ i, b i = a i * b (i + 1) + b (i + 2)) ∧
      ∀ i, b i = stretch (wordMat W) * b (i + n) := by
  have hm : 0 < W.length := List.length_pos_of_mem h1
  obtain ⟨X, Y, hpos, hR, hL, hP⟩ := exists_coords h1 h2
  have runR : ∀ i, letterAt W (s i) = true →
      X (s i) = X (s (i + 1)) + a i * Y (s i) ∧ Y (s (i + 1)) = Y (s i) := by
    intro i hi
    have key : ∀ j : ℕ, j ≤ a i → X (s i) = X (s i + j) + j * Y (s i) ∧
        Y (s i + j) = Y (s i) := by
      intro j hj
      induction j with
      | zero => simp
      | succ j ih =>
        have h3 := hR (s i + j) (by rw [h.letter i j (by omega), hi])
        have h4 := ih (by omega)
        rw [h3.1, h3.2] at h4
        rw [Nat.cast_succ, ← add_assoc]
        refine ⟨?_, h4.2⟩
        rw [h4.1, h4.2]; push_cast; ring
    rw [h.start_succ]
    exact key _ le_rfl
  have runL : ∀ i, letterAt W (s i) = false →
      Y (s i) = Y (s (i + 1)) + a i * X (s i) ∧ X (s (i + 1)) = X (s i) := by
    intro i hi
    have key : ∀ j : ℕ, j ≤ a i → Y (s i) = Y (s i + j) + j * X (s i) ∧
        X (s i + j) = X (s i) := by
      intro j hj
      induction j with
      | zero => simp
      | succ j ih =>
        have h3 := hL (s i + j) (by rw [h.letter i j (by omega), hi])
        have h4 := ih (by omega)
        rw [h3.1, h3.2] at h4
        rw [Nat.cast_succ, ← add_assoc]
        refine ⟨?_, h4.2⟩
        rw [h4.1, h4.2]; push_cast; ring
    rw [h.start_succ]
    exact key _ le_rfl
  refine ⟨fun i => if letterAt W (s i) then X (s i) else Y (s i), fun i => ?_, fun i => ?_,
    fun i => ?_⟩
  · dsimp only
    split
    · exact (hpos _).1
    · exact (hpos _).2
  · have h3 := h.letter_succ i
    have h4 := h.letter_succ (i + 1)
    dsimp only
    rw [h4, h3]
    cases hi : letterAt W (s i)
    · rw [hi] at h3
      have e1 := runL i hi
      have e2 := runR (i + 1) (by rw [h3]; rfl)
      simp only [Bool.not_false, Bool.not_true, ite_true, Bool.false_eq_true, ite_false]
      rw [e2.2, e1.2]
      linarith [e1.1]
    · rw [hi] at h3
      have e1 := runR i hi
      have e2 := runL (i + 1) (by rw [h3]; rfl)
      simp only [Bool.not_false, Bool.not_true, ite_true, Bool.false_eq_true, ite_false]
      rw [e2.2, e1.2]
      linarith [e1.1]
  · dsimp only
    rw [h.start_add, letterAt_add hm]
    split
    · exact (hP _).1
    · exact (hP _).2

/-- Lemma 6: the numbers `r i = ((u i a i + 1) t (i + 1) + u i) / (u (i + 1) t (i + 1) + 1)`, where
`t i = b i / b (i + 1)`, have the product `λ` over one period. -/
theorem sum_log_ratio {a : ℕ → ℕ} {b u : ℕ → ℝ} {n : ℕ} {l : ℝ} (hl : 0 < l) (hb : ∀ i, 0 < b i)
    (h1 : ∀ i, b i = a i * b (i + 1) + b (i + 2)) (h2 : ∀ i, b i = l * b (i + n))
    (hu : ∀ i, 0 < u i) (hu2 : ∀ i, u (i + n) = u i) :
    ∑ i ∈ Finset.range n, Real.log (((u i * a i + 1) * (b (i + 1) / b (i + 2)) + u i) /
      (u (i + 1) * (b (i + 1) / b (i + 2)) + 1)) = Real.log l := by
  let G : ℕ → ℝ := fun i => u i * b i + b (i + 1)
  have hG : ∀ i, 0 < G i := fun i => add_pos (mul_pos (hu i) (hb i)) (hb _)
  have h3 : ∀ i, Real.log (((u i * a i + 1) * (b (i + 1) / b (i + 2)) + u i) /
      (u (i + 1) * (b (i + 1) / b (i + 2)) + 1)) = Real.log (G i) - Real.log (G (i + 1)) := by
    intro i
    rw [← Real.log_div (hG i).ne' (hG _).ne']
    congr 1
    have h4 := hb (i + 1)
    have h5 := hb (i + 2)
    have h6 := hu (i + 1)
    have h7 := hG (i + 1)
    simp only [G] at h7 ⊢
    rw [h1 i, show i + 1 + 1 = i + 2 from rfl] at *
    rw [div_eq_div_iff (by positivity) h7.ne']
    field_simp
    ring
  simp_rw [h3]
  rw [Finset.sum_range_sub']
  have h4 : G 0 = l * G n := by
    have e1 := h2 0
    have e2 := h2 1
    have e3 := hu2 0
    rw [zero_add] at e1 e3
    simp only [G, zero_add]
    rw [e1, e2, e3, add_comm 1 n]
    ring
  rw [h4, Real.log_mul hl.ne' (hG n).ne']
  ring

end StableKnotVolume
