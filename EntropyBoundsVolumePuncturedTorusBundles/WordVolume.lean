/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EntropyBoundsVolumePuncturedTorusBundles.CertWindow
public import EntropyBoundsVolumePuncturedTorusBundles.Syllables

/-!
# The volume of the bundle of a positive word

The edges of the layered triangulation get the weights of a weight table, extended to long syllables
as in Lemma 8. The terms of one syllable in the resulting volume bound are at most the volume term
of its window. Assume Milnor's formula and Guéritaud's theorem on the layered
triangulation, and let the word contain both letters. Summing the window inequality over all
syllables then bounds the volume by `c₀ log λ`. If some syllable is longer than `1`, at least two
windows of a period each save `1 / 200`, and the bound is `c₀ log λ - 1 / 100`.
-/

@[expose] public section

noncomputable section

namespace StableKnotVolume

open Real

/-! ## Long syllables -/

/-- The weight `min (Q + (j - 1) P, R + (a - 1 - j) P)` of Lemma 8. -/
def longWeight (P Q R : ℝ) (a j : ℕ) : ℝ := min (Q + ((j : ℝ) - 1) * P) (R + ((a : ℝ) - 1 - j) * P)

private lemma longWeight_pos {P Q R : ℝ} (hP : 0 < P) (hQ : 0 < Q) (hR : 0 < R) {a j : ℕ}
    (h1 : 1 ≤ j) (h2 : j + 1 ≤ a) : 0 < longWeight P Q R a j := by
  have h1' : (1 : ℝ) ≤ j := by exact_mod_cast h1
  have h2' : (j : ℝ) + 1 ≤ a := by exact_mod_cast h2
  exact lt_min (add_pos_of_pos_of_nonneg hQ (mul_nonneg (by linarith) hP.le))
    (add_pos_of_pos_of_nonneg hR (mul_nonneg (by linarith) hP.le))

private lemma longWeight_first {P Q R : ℝ} (hP : 0 < P) (h : |Q - R| ≤ 2 * P) {a : ℕ}
    (ha : 4 ≤ a) : longWeight P Q R a 1 = Q := by
  have ha' : (4 : ℝ) ≤ a := by exact_mod_cast ha
  have h1 := (abs_le.1 h).2
  rw [longWeight, Nat.cast_one, sub_self, zero_mul, add_zero, min_eq_left]
  nlinarith

private lemma longWeight_last {P Q R : ℝ} (hP : 0 < P) (h : |Q - R| ≤ 2 * P) {k : ℕ}
    (hk : 1 ≤ k) : longWeight P Q R (k + 3) (k + 2) = R := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 := (abs_le.1 h).1
  rw [longWeight, min_eq_right] <;> push_cast
  · ring
  · nlinarith

private lemma longWeight_flat {P Q R : ℝ} (hP : 0 < P) (hQ : 0 < Q) (hR : 0 < R) {a j : ℕ}
    (h1 : 1 ≤ j) (h2 : j + 3 ≤ a) :
    tetBound (P ^ 2) (longWeight P Q R a (j + 1) ^ 2)
      (longWeight P Q R a j * longWeight P Q R a (j + 2)) =
        2 * π * log (longWeight P Q R a (j + 1)) := by
  have p0 := longWeight_pos hP hQ hR h1 (by omega : j + 1 ≤ a)
  have p1 := longWeight_pos hP hQ hR (by omega : 1 ≤ j + 1) (by omega : j + 1 + 1 ≤ a)
  have p2 := longWeight_pos hP hQ hR (by omega : 1 ≤ j + 2) (by omega : j + 2 + 1 ≤ a)
  rw [tetBound_swap, tetBound_flat (pow_pos hP 2) (mul_pos p0 p2), log_pow]
  · push_cast; ring
  · have l0 := min_le_left (Q + ((j : ℝ) - 1) * P) (R + ((a : ℝ) - 1 - j) * P)
    have r0 := min_le_right (Q + ((j : ℝ) - 1) * P) (R + ((a : ℝ) - 1 - j) * P)
    have l2 := min_le_left (Q + (((j + 2 : ℕ) : ℝ) - 1) * P)
      (R + ((a : ℝ) - 1 - ((j + 2 : ℕ) : ℝ)) * P)
    have r2 := min_le_right (Q + (((j + 2 : ℕ) : ℝ) - 1) * P)
      (R + ((a : ℝ) - 1 - ((j + 2 : ℕ) : ℝ)) * P)
    change longWeight P Q R a j ≤ _ at l0 r0
    change longWeight P Q R a (j + 2) ≤ _ at l2 r2
    push_cast at l2 r2
    rcases min_choice (Q + (((j + 1 : ℕ) : ℝ) - 1) * P)
      (R + ((a : ℝ) - 1 - ((j + 1 : ℕ) : ℝ)) * P) with h | h <;>
    · change longWeight P Q R a (j + 1) = _ at h
      push_cast at h
      nlinarith [mul_le_mul (show longWeight P Q R a j ≤ longWeight P Q R a j from le_rfl)
        l2 p2.le p0.le, mul_le_mul_of_nonneg_left l2 p0.le, mul_le_mul_of_nonneg_left r2 p0.le,
        mul_le_mul_of_nonneg_right l0 p2.le, mul_le_mul_of_nonneg_right r0 p2.le,
        mul_pos hP p1, mul_pos hP p0, mul_pos hP p2]

/-- Lemma 8 (d): with the weights `longWeight P Q R a j` for `1 ≤ j < a`, where `a ≥ 4` and
`|Q - R| ≤ 2 P`, the terms of a long syllable without its last layer are bounded by the terms of its
first and of its last inner edge. Here `Pm` and `Pp` are the weights of the pivots before and
after. -/
private lemma long_syllable {P Q R Pm Pp : ℝ} (hP : 0 < P) (hQ : 0 < Q) (hR : 0 < R) (hm : 0 < Pm)
    (hp : 0 < Pp) (h : |Q - R| ≤ 2 * P) {k : ℕ} (hk : 1 ≤ k) {q : ℕ → ℝ} (q0 : q 0 = Pm)
    (q1 : ∀ j, 1 ≤ j → j < k + 3 → q j = longWeight P Q R (k + 3) j) (q2 : q (k + 3) = Pp) :
    ∑ j ∈ Finset.range (k + 2), (tetBound (P ^ 2) (q (j + 1) ^ 2) (q j * q (j + 2)) -
        2 * π * log (q (j + 1))) ≤
      tetBound (P ^ 2) (Q ^ 2) (Pm * (Q + P)) + tetBound (P ^ 2) (R ^ 2) (Pp * (R + P)) -
        2 * π * (log Q + log R) := by
  have pos : ∀ j, 1 ≤ j → j < k + 3 → 0 < q j := fun j h1 h2 => by
    rw [q1 j h1 h2]; exact longWeight_pos hP hQ hR h1 (by omega)
  have e1 : q 1 = Q := by rw [q1 1 le_rfl (by omega), longWeight_first hP h (by omega)]
  have e2 : q (k + 2) = R := by rw [q1 _ (by omega) (by omega), longWeight_last hP h hk]
  have e3 : q 2 ≤ Q + P := by
    rw [q1 2 (by omega) (by omega)]
    refine (min_le_left _ _).trans (le_of_eq ?_)
    push_cast; ring
  have e4 : q (k + 1) ≤ R + P := by
    rw [q1 _ (by omega) (by omega)]
    refine (min_le_right _ _).trans (le_of_eq ?_)
    push_cast; ring
  have mid : ∀ j ∈ Finset.range k, (tetBound (P ^ 2) (q (j + 1 + 1) ^ 2)
      (q (j + 1) * q (j + 1 + 2)) - 2 * π * log (q (j + 1 + 1))) = 0 := by
    intro j hj
    rw [Finset.mem_range] at hj
    rw [q1 (j + 1 + 1) (by omega) (by omega), q1 (j + 1) (by omega) (by omega),
      q1 (j + 1 + 2) (by omega) (by omega),
      longWeight_flat hP hQ hR (by omega) (by omega), sub_self]
  rw [Finset.sum_range_succ, Finset.sum_range_succ', Finset.sum_eq_zero mid, zero_add]
  rw [show k + 1 + 1 = k + 2 from rfl, show k + 1 + 2 = k + 3 from rfl, e2, q2]
  rw [zero_add, zero_add, q0, e1]
  have f1 := tetBound_mono (pow_pos hP 2) (pow_pos hQ 2) (mul_pos hm (pos 2 (by omega) (by omega)))
    le_rfl le_rfl (mul_le_mul_of_nonneg_left e3 hm.le)
  have f2 := tetBound_mono (pow_pos hP 2) (pow_pos hR 2)
    (mul_pos (pos (k + 1) (by omega) (by omega)) hp)
    le_rfl le_rfl ((mul_le_mul_of_nonneg_right e4 hp.le).trans_eq (mul_comm _ _))
  linarith

/-! ## The terms of one syllable -/

/-- The weight of the edge number `j` of a syllable of length `a` whose class has the neighbours `x`
and `z`: the pivot weight for `j = 0`, the weight of the table for `a ≤ 5`, and the weight of
Lemma 8 for `a ≥ 6`. -/
def WeightTable.edge (T : WeightTable) (x z a j : ℕ) : ℝ :=
  if j = 0 then T.P x (min a 6) z else if a ≤ 5 then T.L x (min a 6) z j
    else longWeight (T.P x 6 z) (T.L x 6 z 1) (T.R x 6 z) a j

private lemma edge_pos {T : WeightTable} (hT : T.Valid) (x z : ℕ) {a j : ℕ} (hj : j < a) :
    0 < T.edge x z a j := by
  unfold WeightTable.edge
  split
  · exact hT.1 _ _ _
  split
  · exact hT.2.1 _ _ _ _
  · exact longWeight_pos (hT.1 _ _ _) (hT.2.1 _ _ _ _) (hT.2.2.1 _ _ _) (by omega) (by omega)

private lemma edge_one {T : WeightTable} (hT : T.Valid) {x z a : ℕ} (hx : 1 ≤ x ∧ x ≤ 6)
    (hz : 1 ≤ z ∧ z ≤ 6) : T.edge x z a 1 = T.L x (min a 6) z 1 := by
  unfold WeightTable.edge
  rw [ite_eq_right one_ne_zero]
  split
  · rfl
  · rw [longWeight_first (hT.1 _ _ _) (hT.2.2.2.2 x z hx.1 hx.2 hz.1 hz.2) (by omega),
      min_eq_right (by omega)]

/-- The terms of the volume bound (4.1) for the `a` layers of a syllable, in terms of the weights
`F` of the edges, are at most the volume term of the window of the syllable. -/
private lemma syllable_volume {T : WeightTable} (hT : T.Valid) {F : ℤ → ℝ} {s : ℤ} {a : ℕ}
    (ha : 1 ≤ a) {w x z v u : ℕ} (hx : 1 ≤ x ∧ x ≤ 6) (hz : 1 ≤ z ∧ z ≤ 6)
    (hF : ∀ j : ℕ, j < a → F (s + j) = T.edge x z a j) (hF1 : F (s + a) = T.P (min a 6) z v)
    (hF2 : F (s + a + 1) = if z = 1 then T.P z v u else T.L (min a 6) z v 1)
    {k r : ℤ → ℤ} (hk : ∀ j : ℕ, j < a → k (s + j) = s) (hr0 : F (r s) = T.P w x (min a 6))
    (hr : ∀ j : ℕ, j + 1 < a → r (s + (j + 1 : ℕ)) = s + (j + 1 : ℕ)) :
    ∑ j ∈ Finset.range a, (tetBound (F (k (s + j)) ^ 2) (F (s + j + 1) ^ 2)
      (F (r (s + j)) * F (s + j + 2)) - 2 * π * log (F (s + j))) ≤
      T.volume w x (min a 6) z v u := by
  let q : ℕ → ℝ := fun j => if j = 0 then T.P w x (min a 6) else if j = a then T.P (min a 6) z v
    else T.edge x z a j
  obtain ⟨d, rfl⟩ : ∃ d, a = d + 1 := ⟨a - 1, by omega⟩
  have hF0 : F s = T.P x (min (d + 1) 6) z := by
    have := hF 0 (by omega)
    rwa [Nat.cast_zero, add_zero, WeightTable.edge, ite_eq_left rfl] at this
  have hFq : ∀ j, j ≤ d → F (s + j + 1) = q (j + 1) := by
    intro j hj
    rcases Nat.lt_or_ge j d with h | h
    · have := hF (j + 1) (by omega)
      rw [Nat.cast_succ, ← add_assoc] at this
      rw [this]
      simp only [q]
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    · obtain rfl : j = d := by omega
      rw [Nat.cast_succ, ← add_assoc] at hF1
      rw [hF1]
      simp only [q]
      rw [ite_eq_right (by omega), ite_true]
  have hFr : ∀ j, j ≤ d → F (r (s + j)) = q j := by
    intro j hj
    cases j with
    | zero => rw [Nat.cast_zero, add_zero, hr0]; rfl
    | succ j => rw [hr j (by omega), Nat.cast_succ, ← add_assoc, hFq j (by omega)]
  have hsum : ∑ j ∈ Finset.range (d + 1), (tetBound (F (k (s + j)) ^ 2) (F (s + j + 1) ^ 2)
      (F (r (s + j)) * F (s + j + 2)) - 2 * π * log (F (s + j))) =
      ∑ j ∈ Finset.range d, (tetBound (T.P x (min (d + 1) 6) z ^ 2) (q (j + 1) ^ 2)
        (q j * q (j + 2)) - 2 * π * log (q (j + 1))) +
      tetBound (T.P x (min (d + 1) 6) z ^ 2) (T.P (min (d + 1) 6) z v ^ 2)
        (q d * if z = 1 then T.P z v u else T.L (min (d + 1) 6) z v 1) -
      2 * π * log (T.P x (min (d + 1) 6) z) := by
    rw [Finset.sum_sub_distrib, Finset.sum_range_succ, Finset.sum_range_succ',
      Finset.sum_sub_distrib]
    have t1 : ∀ j ∈ Finset.range d, tetBound (F (k (s + j)) ^ 2) (F (s + j + 1) ^ 2)
        (F (r (s + j)) * F (s + j + 2)) =
        tetBound (T.P x (min (d + 1) 6) z ^ 2) (q (j + 1) ^ 2) (q j * q (j + 2)) := by
      intro j hj
      rw [Finset.mem_range] at hj
      have h2 := hFq (j + 1) (by omega)
      rw [show s + ((j + 1 : ℕ) : ℤ) + 1 = s + j + 2 by push_cast; ring] at h2
      rw [hk j (by omega), hF0, hFq j (by omega), hFr j (by omega), h2]
    have t2 : ∀ j ∈ Finset.range d, 2 * π * log (F (s + (j + 1 : ℕ))) =
        2 * π * log (q (j + 1)) := by
      intro j hj
      rw [Finset.mem_range] at hj
      rw [Nat.cast_succ, ← add_assoc, hFq j (by omega)]
    rw [Finset.sum_congr rfl t1, Finset.sum_congr rfl t2, hk d (by omega), hFr d le_rfl]
    rw [Nat.cast_succ, ← add_assoc] at hF1 hF2
    rw [hF1, show s + (d : ℤ) + 2 = s + d + 1 + 1 by ring, hF2, Nat.cast_zero, add_zero, hF0]
    ring
  rw [hsum]
  rcases Nat.lt_or_ge d 5 with h5 | h5
  · have h6 : min (d + 1) 6 = d + 1 := by omega
    have hq : ∀ j, q j = T.fan w x (d + 1) z v j := by
      intro j
      simp only [q, WeightTable.fan, WeightTable.edge, h6]
      rw [ite_eq_left (show d + 1 ≤ 5 by omega)]
      by_cases h0 : j = 0
      · rw [ite_eq_left h0, ite_eq_left h0]
      · rw [ite_eq_right h0, ite_eq_right h0, ite_eq_right h0]
    have hL : ∀ j ∈ Finset.range d, q (j + 1) = T.L x (d + 1) z (1 + j) := by
      intro j hj
      rw [Finset.mem_range] at hj
      rw [hq, WeightTable.fan, ite_eq_right (by omega), ite_eq_right (by omega), add_comm j 1]
    rw [h6]
    simp only [WeightTable.volume]
    rw [ite_eq_left (show d + 1 ≤ 5 by omega), Finset.sum_Ico_eq_sum_range,
      Finset.sum_Ico_eq_sum_range,
      Nat.add_sub_cancel, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_congr rfl fun j hj => congrArg log (hL j hj)]
    have t1 : ∀ j ∈ Finset.range d, tetBound (T.P x (d + 1) z ^ 2) (q (j + 1) ^ 2)
        (q j * q (j + 2)) = tetBound (T.P x (d + 1) z ^ 2) (T.fan w x (d + 1) z v (1 + j) ^ 2)
        (T.fan w x (d + 1) z v (1 + j - 1) * T.fan w x (d + 1) z v (1 + j + 1)) := by
      intro j _
      rw [hq, hq, hq, Nat.add_sub_cancel_left, show 1 + j + 1 = j + 2 by omega, add_comm 1 j]
    rw [Finset.sum_congr rfl t1, hq d]
    apply le_of_eq
    ring
  · obtain ⟨e, rfl⟩ : ∃ e, d = e + 2 := ⟨d - 2, by omega⟩
    have h6 : min (e + 2 + 1) 6 = 6 := by omega
    have hb := hT.2.2.2.2 x z hx.1 hx.2 hz.1 hz.2
    have q1 : ∀ j, 1 ≤ j → j < e + 3 →
        q j = longWeight (T.P x 6 z) (T.L x 6 z 1) (T.R x 6 z) (e + 3) j := by
      intro j h1 h2
      simp only [q, WeightTable.edge]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega)]
    have q0 : q 0 = T.P w x 6 := by simp only [q, h6, ite_true]
    have q2 : q (e + 3) = T.P 6 z v := by
      simp only [q, h6]
      rw [ite_eq_right (by omega), ite_true]
    have hl := long_syllable (hT.1 x 6 z) (hT.2.1 x 6 z 1) (hT.2.2.1 x 6 z) (hT.1 w x 6)
      (hT.1 6 z v) hb (by omega : 1 ≤ e) q0 q1 q2
    rw [h6, q1 (e + 2) (by omega) (by omega),
      longWeight_last (hT.1 _ _ _) hb (by omega : 1 ≤ e)]
    simp only [WeightTable.volume]
    rw [ite_eq_right (show ¬6 ≤ 5 by norm_num)]
    linarith

/-! ## Constant windows -/

private lemma slopeWeight_pos (x y : ℕ) (hy : 1 ≤ y) : 0 < slopeWeight x y := by
  have h1 : (1 : ℝ) ≤ y := by exact_mod_cast hy
  have h2 := goldenRatio_pos
  unfold slopeWeight
  positivity

private lemma slopeWeight_one : slopeWeight 1 1 = goldenRatio := by
  have h3 : ∀ g : ℝ, 0 < g → g ^ 2 = g + 1 → 1 + 1 / g = g := by
    intro g h1 h2
    field_simp
    linarith
  have h3 := h3 _ goldenRatio_pos goldenRatio_sq
  rw [slopeWeight, Nat.cast_one, h3, h3]

private lemma c0_mul_log : c0 * log goldenRatio = vTet :=
  div_mul_cancel₀ _ (log_pos one_lt_goldenRatio).ne'

private lemma volume_one {T : WeightTable} (hT : T.Valid) : T.volume 1 1 1 1 1 1 = vTet := by
  have h1 := hT.2.2.2.1
  simp [WeightTable.volume, WeightTable.fan, h1, tetBound_one]

/-! ## The bound for all words -/

/-- Theorem 10. Given Milnor's formula and Guéritaud's
theorem on the layered triangulation, the bundle of a word `W` with both letters has a volume `v`
with `v ≤ c₀ log λ - 1 / 100`, or `v ≤ c₀ log λ` and the product of `W` is conjugate
to `(L R) ^ k` for some `k ≥ 1`. -/
theorem wordMat_volume (milnor : MilnorIdealVolume) (tri : GueritaudTriangulation) (W : List Bool)
    (h1 : true ∈ W) (h2 : false ∈ W) :
    ∃ v, HasHypVolume (MappingTorus (wordMat W)) v ∧
      (v ≤ c0 * Real.log (stretch (wordMat W)) - 1 / 100 ∨
        v ≤ c0 * Real.log (stretch (wordMat W)) ∧
          ∃ k : ℕ, 1 ≤ k ∧ IsConj (wordMat W) ((matL * matR) ^ k)) := by
  have hm : 0 < W.length := List.length_pos_of_mem h1
  obtain ⟨T, φ, hT, hwin⟩ := window_bound
  obtain ⟨s, a, n, h⟩ := exists_isSyllables h1 h2
  obtain ⟨v, θ, hv, hθ, hsum, hen⟩ := exists_volume_eq_energy milnor tri h1 h2
  refine ⟨v, hv, ?_⟩
  -- the weights
  let c : ℕ → ℕ := fun i => min (a i) 6
  have hc : ∀ i, 1 ≤ c i ∧ c i ≤ 6 := fun i => by
    have := h.one_le i
    simp only [c]; omega
  have hcn : ∀ i, c (i + n) = c i := fun i => by simp only [c, h.length_add]
  let f : ℕ → ℕ → ℝ := fun i j => T.edge (c i) (c (i + 2)) (a (i + 1)) j
  obtain ⟨F, hF, hF1, hF2⟩ := h.shift.exists_periodic (f := f) fun i j => by
    simp only [f]
    rw [add_right_comm i n 2, add_right_comm i n 1, hcn, hcn, h.length_add]
  have hFpos : ∀ k, 0 < F k := by
    intro k
    obtain ⟨i, j, hj, hk⟩ := hF2 k
    rw [hk]
    exact edge_pos hT _ _ hj
  have hx0 : ∀ k, ∃ p, (layerMat W k).1.mulVec (unitVec (!letterAt W k)) = edgeVec W p :=
    fun k => exists_edgeVec hm (by cases letterAt W k <;> simpa) k
  have hy0 : ∀ k, ∃ p, (layerMat W k).1.mulVec (unitVec (letterAt W k)) = edgeVec W p :=
    fun k => exists_edgeVec hm (by cases letterAt W k <;> simpa) k
  choose x hx using hx0
  choose y hy using hy0
  have hxm := edgeIndex_add hm (fun k => by rw [letterAt_add hm]) hx
  have hym := edgeIndex_add hm (letterAt_add hm) hy
  let G : ℤ → ℝ := fun k => tetBound (F (x k) ^ 2) (F (k + 1) ^ 2) (F (y k) * F (k + 2)) -
    2 * π * log (F k)
  have hG : Function.Periodic G W.length := by
    intro k
    simp only [G]
    rw [hxm, hym, add_right_comm k _ 1, add_right_comm k _ 2, hF, hF, hF, hF, hF]
  -- the volume is at most the sum over the syllables
  have hvol : v ≤ ∑ i ∈ Finset.range n,
      T.volume (c i) (c (i + 1)) (c (i + 2)) (c (i + 3)) (c (i + 4)) (c (i + 5)) := by
    calc v ≤ ∑ j : Fin W.length, G j := by
          rw [hen F x y hFpos hF hx hy, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_le_sum fun j _ => sub_le_sub_right ?_ _
          exact energy_le_tetBound (hθ j 0) (hθ j 1) (hθ j 2) (hsum j) (pow_pos (hFpos _) 2)
            (pow_pos (hFpos _) 2) (mul_pos (hFpos _) (hFpos _))
      _ = ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range (a (i + 2)), G (s (i + 2) + j) :=
          h.shift.shift.sum_eq hG
      _ ≤ _ := by
          refine Finset.sum_le_sum fun i _ => ?_
          have v0 : ∀ i, F (s (i + 1)) = T.P (c i) (c (i + 1)) (c (i + 2)) := by
            intro i
            have := hF1 i 0 (h.one_le _)
            rwa [Nat.cast_zero, add_zero] at this
          have v1 : F (s (i + 3) + 1) =
              if c (i + 3) = 1 then T.P (c (i + 3)) (c (i + 4)) (c (i + 5))
              else T.L (c (i + 2)) (c (i + 3)) (c (i + 4)) 1 := by
            have ha := h.one_le (i + 3)
            split
            · next h3 =>
              have h4 : a (i + 3) = 1 := by simp only [c] at h3; omega
              have h5 := h.start_succ (i + 3)
              rw [h4, Nat.cast_one] at h5
              rw [← h5]
              exact v0 (i + 3)
            · next h3 =>
              have h4 : 1 < a (i + 3) := by simp only [c] at h3; omega
              have h5 := hF1 (i + 2) 1 h4
              rw [Nat.cast_one] at h5
              rw [h5]
              exact edge_one hT (hc _) (hc _)
          refine syllable_volume hT (h.one_le _) (hc (i + 1)) (hc (i + 3)) (hF1 (i + 1)) ?_ ?_
            (fun j => h.kept_eq hm hx (i + 1)) ?_ (fun j => h.removed_eq hm hy (i + 2))
          · rw [← h.start_succ]
            exact v0 (i + 2)
          · rw [← h.start_succ]
            exact v1
          · rw [h.removed_start hm hy i]
            exact v0 i
  -- the stretch factor
  obtain ⟨b, hb, hb1, hb2⟩ := h.exists_tails h1 h2
  have hl : 1 < stretch (wordMat W) :=
    (stretch_spec _ ((three_le_trace_wordMat h1 h2).trans (le_abs_self _))).1
  let u : ℕ → ℝ := fun i => slopeWeight (c i) (c (i + 1))
  let r : ℕ → ℝ := fun i => ((u i * a (i + 2) + 1) * (b (i + 3) / b (i + 4)) + u i) /
    (u (i + 1) * (b (i + 3) / b (i + 4)) + 1)
  have hent : ∑ i ∈ Finset.range n, log (r i) = log (stretch (wordMat W)) :=
    sum_log_ratio (a := fun i => a (i + 2)) (b := fun i => b (i + 2)) (u := u) (by linarith)
      (fun i => hb _) (fun i => hb1 _) (fun i => by rw [add_right_comm]; exact hb2 _)
      (fun i => slopeWeight_pos _ _ (hc _).1)
      (fun i => by simp only [u]; rw [add_right_comm i n 1, hcn, hcn])
  have htail : ∀ i, b i / b (i + 1) = a i + 1 / (b (i + 1) / b (i + 2)) := by
    intro i
    have e1 := hb (i + 1)
    have e2 := hb (i + 2)
    rw [hb1 i]
    field_simp
  have hge : ∀ i, 1 ≤ b i / b (i + 1) := by
    intro i
    have e1 : (1 : ℝ) ≤ a i := by exact_mod_cast h.one_le i
    have e2 := div_pos (hb (i + 1)) (hb (i + 2))
    rw [htail]
    have : 0 < 1 / (b (i + 1) / b (i + 2)) := by positivity
    linarith
  -- the window inequality
  let ε : ℕ → ℝ := fun i => if c i = 1 ∧ c (i + 1) = 1 ∧ c (i + 2) = 1 ∧ c (i + 3) = 1 ∧
    c (i + 4) = 1 ∧ c (i + 5) = 1 then 0 else 1 / 200
  let Φ : ℕ → ℝ := fun i => φ (c i) (c (i + 1)) (c (i + 2)) (c (i + 3)) (c (i + 4))
  have hstep : ∀ i ∈ Finset.range n,
      T.volume (c i) (c (i + 1)) (c (i + 2)) (c (i + 3)) (c (i + 4)) (c (i + 5)) ≤
        c0 * log (r i) - ε i - (Φ i - Φ (i + 1)) := by
    intro i _
    by_cases h3 : c i = 1 ∧ c (i + 1) = 1 ∧ c (i + 2) = 1 ∧ c (i + 3) = 1 ∧
      c (i + 4) = 1 ∧ c (i + 5) = 1
    · have e0 : ε i = 0 := ite_eq_left h3
      obtain ⟨g0, g1, g2, g3, g4, g5⟩ := h3
      have e1 : Φ i = Φ (i + 1) := by
        change φ (c i) (c (i + 1)) (c (i + 2)) (c (i + 3)) (c (i + 4)) =
          φ (c (i + 1)) (c (i + 2)) (c (i + 3)) (c (i + 4)) (c (i + 5))
        rw [g0, g1, g2, g3, g4, g5]
      have e2 : r i = goldenRatio := by
        have g6 : a (i + 2) = 1 := by simp only [c] at g2; omega
        have g7 : u i = goldenRatio := by simp only [u]; rw [g0, g1, slopeWeight_one]
        have g8 : u (i + 1) = goldenRatio := by
          change slopeWeight (c (i + 1)) (c (i + 2)) = _
          rw [g1, g2, slopeWeight_one]
        have g9 := div_pos (hb (i + 3)) (hb (i + 4))
        have g10 := goldenRatio_pos
        simp only [r]
        rw [g6, g7, g8, div_eq_iff (by positivity)]
        push_cast
        linear_combination -(b (i + 3) / b (i + 4)) * goldenRatio_sq
      rw [e0, e1, e2, g0, g1, g2, g3, g4, g5, volume_one hT, c0_mul_log]
      linarith
    · have e0 : ε i = 1 / 200 := ite_eq_right h3
      have e1 := hwin _ _ _ _ _ _ (hc i) (hc (i + 1)) (hc (i + 2)) (hc (i + 3)) (hc (i + 4))
        (hc (i + 5)) h3 (a (i + 2)) (b (i + 3) / b (i + 4)) rfl
        ⟨a (i + 3), a (i + 4), a (i + 5), b (i + 6) / b (i + 7), rfl, rfl, rfl, hge _, by
          rw [htail (i + 3), htail (i + 4), htail (i + 5)]⟩
      rw [e0]
      change T.volume _ _ _ _ _ _ + Φ i - Φ (i + 1) ≤ c0 * log (r i) - 1 / 200 at e1
      linarith
  have hΦ : ∑ i ∈ Finset.range n, (Φ i - Φ (i + 1)) = 0 := by
    rw [Finset.sum_range_sub', sub_eq_zero]
    simp only [Φ]
    rw [add_comm n 1, add_comm n 2, add_comm n 3, add_comm n 4, hcn, hcn, hcn, hcn,
      ← hcn 0, zero_add]
  have hmain : v ≤ c0 * log (stretch (wordMat W)) - ∑ i ∈ Finset.range n, ε i := by
    refine hvol.trans ((Finset.sum_le_sum hstep).trans (le_of_eq ?_))
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hΦ, ← Finset.mul_sum, hent, sub_zero]
  have hε : ∀ i, 0 ≤ ε i := by
    intro i
    simp only [ε]
    split <;> norm_num
  by_cases hone : ∀ i, a i = 1
  · right
    refine ⟨hmain.trans (sub_le_self _ (Finset.sum_nonneg fun i _ => hε i)), h.isConj_pow hm hone⟩
  · left
    push Not at hone
    -- there are at least two syllables in a period
    have hn : 2 ≤ n := by
      by_contra hlt
      have hn1 : n = 1 := by have := h.pos; omega
      have e1 := h.letter_succ 0
      have e2 := h.start_add 0
      rw [hn1] at e2
      rw [e2, letterAt_add hm] at e1
      exact absurd e1 (by simp)
    obtain ⟨j, hj, hcj⟩ : ∃ j < n, c j ≠ 1 := by
      obtain ⟨i, hi⟩ := hone
      have hper : Function.Periodic a n := h.length_add
      rw [← hper.map_mod_nat i] at hi
      refine ⟨i % n, Nat.mod_lt i h.pos, ?_⟩
      have := h.one_le (i % n)
      simp only [c]
      omega
    -- the syllable `j` lies in the window from `j` on and in the one before it
    obtain ⟨j', hj', hne, hcj'⟩ : ∃ j' < n, j' ≠ j ∧ c (j' + 1) ≠ 1 := by
      rcases Nat.eq_zero_or_pos j with h0 | h0
      · refine ⟨n - 1, by omega, by omega, ?_⟩
        have e := hcn 0
        rw [zero_add] at e
        rw [Nat.sub_add_cancel h.pos, e]
        rwa [h0] at hcj
      · exact ⟨j - 1, by omega, by omega, by rwa [Nat.sub_add_cancel h0]⟩
    have e1 : ε j = 1 / 200 := ite_eq_right fun h3 => hcj h3.1
    have e2 : ε j' = 1 / 200 := ite_eq_right fun h3 => hcj' h3.2.1
    have e3 : ∑ i ∈ {j', j}, ε i ≤ ∑ i ∈ Finset.range n, ε i := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun i _ _ => hε i
      intro i hi
      rw [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl <;> exact Finset.mem_range.2 (by assumption)
    rw [Finset.sum_pair hne, e1, e2] at e3
    linarith

end StableKnotVolume
