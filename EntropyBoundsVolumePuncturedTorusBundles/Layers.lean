/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EntropyBoundsVolumePuncturedTorusBundles.Words
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.SpecialFunctions.Integrability.Log
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The layers of the triangulation of a word

The letters of a word `W` of length `m` are extended to a periodic sequence indexed by `ℤ`. The
`k`-th layer has a matrix `P k` with `P (k + m) = φ P k` and `P (k + 1) = P k * W k`, and the slope
`P (k - 1) (1, 1)` is the edge number `k` of the layered triangulation. Assume that `W` contains
both letters, and assume Milnor's formula and Guéritaud's theorem on the layered triangulation. Then
the volume is expressed by the energies of the layers and the logarithms of the edge weights, for
arbitrary positive edge weights of period `m`.
-/

@[expose] public section

noncomputable section

namespace StableKnotVolume

open Real

/-! ## The volume of an ideal tetrahedron -/

private lemma lob_integrable (a b : ℝ) :
    IntervalIntegrable (fun t => log |2 * sin t|) MeasureTheory.volume a b := by
  simp only [log_abs]
  refine MeromorphicOn.intervalIntegrable_log (f := fun t => 2 * sin t) fun x _ => ?_
  exact (analyticAt_const.mul analyticAt_sin).meromorphicAt

private lemma lob_pi : lob π = 0 := by
  have h : ∫ t in (0 : ℝ)..π, log |2 * sin t| = ∫ t in (0 : ℝ)..π, (log 2 + log (sin t)) := by
    refine intervalIntegral.integral_congr_ae ?_
    rw [Set.uIoc_of_le pi_pos.le]
    have : ∀ᵐ t : ℝ, t ≠ π := by simp [MeasureTheory.ae_iff]
    filter_upwards [this] with t ht ht2
    rw [log_abs, log_mul two_ne_zero (sin_pos_of_pos_of_lt_pi ht2.1 (lt_of_le_of_ne ht2.2 ht)).ne']
  have h2 : IntervalIntegrable (fun t => log (sin t)) MeasureTheory.volume 0 π :=
    intervalIntegrable_log_sin
  rw [lob, h, intervalIntegral.integral_add intervalIntegrable_const h2, integral_log_sin_zero_pi,
    intervalIntegral.integral_const, smul_eq_mul]
  ring

private lemma lob_pi_sub (x : ℝ) : lob (π - x) = -lob x := by
  have h1 : ∫ t in (0 : ℝ)..x, log |2 * sin t| = ∫ t in (π - x)..π, log |2 * sin t| := by
    have := intervalIntegral.integral_comp_sub_left (fun t => log |2 * sin t|) (a := 0) (b := x) π
    simpa only [sin_pi_sub, sub_zero] using this
  have h2 := intervalIntegral.integral_add_adjacent_intervals (lob_integrable 0 (π - x))
    (lob_integrable (π - x) π)
  have h3 := lob_pi
  simp only [lob] at h3 ⊢
  linarith

private lemma lob_add_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : a + 2 * b ≤ π) :
    lob (a + b) ≤ lob a + lob b := by
  have h1 := intervalIntegral.integral_add_adjacent_intervals (lob_integrable 0 a)
    (lob_integrable a (a + b))
  have h2 := intervalIntegral.integral_comp_add_left (fun t => log |2 * sin t|) (a := 0) (b := b) a
  rw [add_zero] at h2
  have h3 : ∫ t in (0 : ℝ)..b, log |2 * sin t| ≤ ∫ t in (0 : ℝ)..b, log |2 * sin (a + t)| := by
    refine intervalIntegral.integral_mono_on_of_le_Ioo hb.le (lob_integrable 0 b) ?_ ?_
    · have := (lob_integrable a (a + b)).comp_add_left a
      simpa using this
    · intro t ht
      have h4 : 0 < sin t := sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2])
      have h5 : sin t ≤ sin (a + t) := by
        have h6 := sin_sub_sin (a + t) t
        have h7 : 0 ≤ sin ((a + t - t) / 2) :=
          sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [ht.2])
        have h8 : 0 ≤ cos ((a + t + t) / 2) :=
          cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [ht.1, pi_pos]) (by linarith [ht.2])
        have := mul_nonneg h7 h8
        linarith
      rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]
      exact log_le_log (by linarith) (by linarith)
  simp only [lob]
  linarith

private lemma lob_sum_nonneg_of_le {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (h : a + b + c = π)
    (hbc : b ≤ c) : 0 ≤ lob a + lob b + lob c := by
  have h1 := lob_add_le ha hb (by linarith)
  have h2 := lob_pi_sub (a + b)
  rw [show π - (a + b) = c by linarith] at h2
  linarith

/-- If `a, b, c > 0` have the sum `π`, then `Lob a + Lob b + Lob c ≥ 0`. -/
theorem lob_sum_nonneg {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h : a + b + c = π) :
    0 ≤ lob a + lob b + lob c := by
  rcases le_total b c with h1 | h1
  · exact lob_sum_nonneg_of_le ha hb h h1
  · have := lob_sum_nonneg_of_le ha hc (by linarith : a + c + b = π) h1
    linarith

/-! ## Letters, layers and edges -/

/-- The periodic extension to `ℤ` of the letters of a word. -/
def letterAt (W : List Bool) (k : ℤ) : Bool := W.getD (k % W.length).toNat false

/-- The matrix `φ ^ q * W₁ ⋯ W_j` of the layer number `k = q m + j`, where `0 ≤ j < m`, `m` is the
length of `W` and `φ` is the product of `W`. -/
def layerMat (W : List Bool) (k : ℤ) : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  wordMat W ^ (k / W.length) * wordMat (W.take (k % W.length).toNat)

/-- The edge number `k` of the layered triangulation, given by its slope `P (k - 1) (1, 1)` as a
vector of `ℤ²`, where `P j` is the matrix `layerMat W j`. The layer number `k - 2` adds this
edge. -/
def edgeVec (W : List Bool) (k : ℤ) : Fin 2 → ℤ := (layerMat W (k - 1)).1.mulVec ![1, 1]

/-- The vector `(0, 1)` for the letter `R` and `(1, 0)` for the letter `L`. -/
def unitVec (b : Bool) : Fin 2 → ℤ := if b then ![0, 1] else ![1, 0]

private lemma mulVec_mul (A B : Matrix.SpecialLinearGroup (Fin 2) ℤ) (x : Fin 2 → ℤ) :
    (A * B).1.mulVec x = A.1.mulVec (B.1.mulVec x) := by
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mulVec_mulVec]

private lemma mulVec_inj (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) {x y : Fin 2 → ℤ}
    (h : A.1.mulVec x = A.1.mulVec y) : x = y := by
  have h1 := congrArg (A⁻¹).1.mulVec h
  rwa [← mulVec_mul, ← mulVec_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one,
    Matrix.one_mulVec, Matrix.one_mulVec] at h1

section

variable {W : List Bool} (hm : 0 < W.length)

include hm

omit hm in
theorem letterAt_mul_add (q : ℤ) {j : ℕ} (hj : j < W.length) :
    letterAt W (q * W.length + j) = W[j] := by
  have h1 : (q * W.length + j) % (W.length : ℤ) = j := by
    rw [Int.add_comm, Int.add_mul_emod_self_right]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  rw [letterAt, h1, Int.toNat_natCast]
  simp [hj]

theorem layerMat_mul_add (q : ℤ) {j : ℕ} (hj : j < W.length) :
    layerMat W (q * W.length + j) = wordMat W ^ q * wordMat (W.take j) := by
  have h1 : (q * W.length + j) % (W.length : ℤ) = j := by
    rw [Int.add_comm, Int.add_mul_emod_self_right]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  have h2 : (q * W.length + j) / (W.length : ℤ) = q := by
    rw [Int.add_comm, Int.add_mul_ediv_right _ _ (by omega),
      Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add]
  rw [layerMat, h1, h2, Int.toNat_natCast]

private lemma exists_mul_add (k : ℤ) : ∃ (q : ℤ) (j : ℕ), j < W.length ∧ k = q * W.length + j := by
  refine ⟨k / W.length, (k % W.length).toNat, ?_, ?_⟩
  · have := Int.emod_lt_of_pos k (by omega : (0 : ℤ) < W.length)
    have := Int.emod_nonneg k (by omega : (W.length : ℤ) ≠ 0)
    omega
  · have := Int.emod_nonneg k (by omega : (W.length : ℤ) ≠ 0)
    rw [Int.toNat_of_nonneg this, Int.ediv_mul_add_emod]

/-- The letters are periodic: `W (k + m) = W k`. -/
theorem letterAt_add (k : ℤ) : letterAt W (k + W.length) = letterAt W k := by
  obtain ⟨q, j, hj, rfl⟩ := exists_mul_add hm k
  rw [show q * (W.length : ℤ) + j + W.length = (q + 1) * W.length + j by ring,
    letterAt_mul_add _ hj, letterAt_mul_add _ hj]

/-- The product `φ` of the word shifts the layers: `P (k + q m) = φ ^ q P k`. -/
theorem layerMat_add_mul (k q : ℤ) :
    layerMat W (k + q * W.length) = wordMat W ^ q * layerMat W k := by
  obtain ⟨p, j, hj, rfl⟩ := exists_mul_add hm k
  rw [show p * (W.length : ℤ) + j + q * W.length = (q + p) * W.length + j by ring,
    layerMat_mul_add hm _ hj, layerMat_mul_add hm _ hj, zpow_add, mul_assoc]

/-- The matrices of consecutive layers: `P (k + 1) = P k * W k`. -/
theorem layerMat_succ (k : ℤ) :
    layerMat W (k + 1) = layerMat W k * letterMat (letterAt W k) := by
  obtain ⟨q, j, hj, rfl⟩ := exists_mul_add hm k
  rw [layerMat_mul_add hm _ hj, letterAt_mul_add _ hj, mul_assoc, ← wordMat_singleton,
    ← wordMat_append, List.take_concat_get' _ _ hj]
  rcases Nat.lt_or_ge (j + 1) W.length with h | h
  · rw [show q * (W.length : ℤ) + j + 1 = q * W.length + (j + 1 : ℕ) by push_cast; ring,
      layerMat_mul_add hm _ h]
  · have h2 : j + 1 = W.length := by omega
    rw [show q * (W.length : ℤ) + j + 1 = (q + 1) * W.length + (0 : ℕ) by
        rw [← h2]; push_cast; ring,
      layerMat_mul_add hm _ hm, List.take_zero, wordMat_nil, mul_one, h2, List.take_length,
      zpow_add_one]

private lemma layerMat_add_nat (k : ℤ) (d : ℕ) :
    ∃ V : List Bool, V.length = d ∧ layerMat W (k + d) = layerMat W k * wordMat V := by
  induction d with
  | zero => exact ⟨[], rfl, by simp [wordMat_nil]⟩
  | succ d ih =>
    obtain ⟨V, hV, h⟩ := ih
    refine ⟨V ++ [letterAt W (k + d)], by simp [hV], ?_⟩
    rw [Nat.cast_succ, ← add_assoc, layerMat_succ hm, h, wordMat_append, wordMat_singleton,
      mul_assoc]

private lemma edgeVec_ne {k l : ℤ} (h : k < l) :
    edgeVec W l ≠ edgeVec W k ∧ edgeVec W l ≠ -edgeVec W k := by
  obtain ⟨V, hV, h1⟩ := layerMat_add_nat hm (k - 1) (l - k).toNat
  rw [show k - 1 + ((l - k).toNat : ℤ) = l - 1 by omega] at h1
  have h2 : 3 ≤ (wordMat V).1.mulVec ![1, 1] 0 + (wordMat V).1.mulVec ![1, 1] 1 := by
    obtain ⟨ha, hd, hb0, hc0, hb, hc⟩ := wordMat_entries V
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    simp
    cases V with
    | nil => simp at hV; omega
    | cons b V =>
      cases b
      · have := hc (by simp)
        omega
      · have := hb (by simp)
        omega
  constructor
  · intro h3
    rw [edgeVec, h1, mulVec_mul] at h3
    rw [mulVec_inj _ h3] at h2
    simp at h2
  · intro h3
    rw [edgeVec, h1, mulVec_mul, edgeVec, ← Matrix.mulVec_neg] at h3
    rw [mulVec_inj _ h3] at h2
    simp at h2

/-- Different edge numbers belong to different slopes: `e k = ± e l` only for `k = l`. -/
theorem edgeVec_inj {k l : ℤ} (h : edgeVec W k = edgeVec W l ∨ edgeVec W k = -edgeVec W l) :
    k = l := by
  rcases lt_trichotomy k l with h1 | h1 | h1
  · obtain ⟨h2, h3⟩ := edgeVec_ne hm h1
    rcases h with h | h
    · exact absurd h.symm h2
    · exact absurd (by rw [h, neg_neg]) h3
  · exact h1
  · obtain ⟨h2, h3⟩ := edgeVec_ne hm h1
    rcases h with h | h
    · exact absurd h h2
    · exact absurd h h3

/-- The product `φ` of the word shifts the edges: `e (k + q m) = φ ^ q e k`. -/
theorem edgeVec_add_mul (k q : ℤ) :
    edgeVec W (k + q * W.length) = (wordMat W ^ q).1.mulVec (edgeVec W k) := by
  rw [edgeVec, add_sub_right_comm, layerMat_add_mul hm, mulVec_mul, edgeVec]

/-- If `P k` maps the unit vectors `b k`, where `b` is `m`-periodic, to the edges with the numbers
`z k`, then `z (k + m) = z k + m`. -/
theorem edgeIndex_add {z : ℤ → ℤ} {b : ℤ → Bool} (hb : ∀ k, b (k + W.length) = b k)
    (hz : ∀ k, (layerMat W k).1.mulVec (unitVec (b k)) = edgeVec W (z k)) (k : ℤ) :
    z (k + W.length) = z k + W.length := by
  apply edgeVec_inj hm
  left
  have h1 := edgeVec_add_mul hm (z k) 1
  have h2 := layerMat_add_mul hm k 1
  rw [one_mul] at h1 h2
  rw [← hz, hb, h1, h2, mulVec_mul, hz]

omit hm in
private lemma letterMat_unitVec (b : Bool) :
    (letterMat b).1.mulVec (unitVec b) = ![1, 1] ∧
      (letterMat b).1.mulVec (unitVec (!b)) = unitVec (!b) := by
  cases b <;> decide

/-- If the layer number `k - 1` has the letter `b`, then `e k` is `P k (0, 1)` for `b = R` and
`P k (1, 0)` for `b = L`. -/
theorem layerMat_unitVec {k : ℤ} {b : Bool} (h : letterAt W (k - 1) = b) :
    (layerMat W k).1.mulVec (unitVec b) = edgeVec W k := by
  have h1 := layerMat_succ hm (k - 1)
  rw [sub_add_cancel, h] at h1
  rw [h1, mulVec_mul, (letterMat_unitVec b).1, edgeVec]

/-- If the layers from number `p` to `p + d - 1` have the letter different from `b`, then `P k` at
the unit vector of `b` is the same for `k = p` and `k = p + d`. -/
theorem layerMat_unitVec_run {p : ℤ} {b : Bool} (d : ℕ)
    (h : ∀ i : ℕ, i < d → letterAt W (p + i) = !b) :
    (layerMat W (p + d)).1.mulVec (unitVec b) = (layerMat W p).1.mulVec (unitVec b) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h1 := (letterMat_unitVec (!b)).2
    rw [Bool.not_not] at h1
    rw [Nat.cast_succ, ← add_assoc, layerMat_succ hm, h d (by omega), mulVec_mul, h1,
      ih fun i hi => h i (by omega)]

/-- Every letter that occurs in the word occurs at some layer before a given one. -/
theorem exists_letterAt_lt {b : Bool} (hb : b ∈ W) (k : ℤ) :
    ∃ d : ℕ, letterAt W (k - 1 - d) = b := by
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hb
  obtain ⟨q, i, hi, hk⟩ := exists_mul_add hm (k - 1)
  refine ⟨(k - 1 - ((q - 1) * W.length + j)).toNat, ?_⟩
  rw [← letterAt_mul_add (q - 1) hj]
  congr 1
  have : (q - 1) * (W.length : ℤ) = q * W.length - W.length := by ring
  omega

/-- If the letter `b` occurs in the word, then `P k` maps the unit vector of `b` to an edge. -/
theorem exists_edgeVec {b : Bool} (hb : b ∈ W) (k : ℤ) :
    ∃ p, (layerMat W k).1.mulVec (unitVec b) = edgeVec W p := by
  obtain ⟨d, hd⟩ := exists_letterAt_lt hm hb k
  induction d generalizing k with
  | zero => exact ⟨k, layerMat_unitVec hm (by simpa using hd)⟩
  | succ d ih =>
    by_cases h : letterAt W (k - 1) = b
    · exact ⟨k, layerMat_unitVec hm h⟩
    · obtain ⟨p, hp⟩ := ih (k - 1) (by rw [← hd]; congr 1; push_cast; ring)
      refine ⟨p, ?_⟩
      rw [← hp]
      have h1 := layerMat_unitVec_run hm (p := k - 1) (b := b) 1 (by
        intro i hi
        obtain rfl : i = 0 := by omega
        rw [Nat.cast_zero, add_zero]
        revert h
        generalize letterAt W (k - 1) = c
        cases b <;> cases c <;> simp)
      rwa [Nat.cast_one, sub_add_cancel] at h1

end

/-! ## Exchange of the sums over layers and edges -/

private def intDelta (a b : ℤ) : ℝ := if a = b then 1 else 0

private lemma finsum_shift {m : ℕ} (hm : 0 < m) (i : Fin m) (x : ℤ) :
    (Function.HasFiniteSupport fun q : ℤ => intDelta i (x + q * m)) ∧
      ∑ᶠ q : ℤ, intDelta i (x + q * m) = intDelta i (x % m) := by
  unfold intDelta
  have hx := Int.emod_add_ediv_mul x m
  have key : ∀ q : ℤ, (i : ℤ) = x + q * m → q = -(x / m) := by
    intro q hq
    have h1 : (i : ℤ) / m = x / m + q := by
      rw [hq, Int.add_mul_ediv_right _ _ (by omega)]
    rw [Int.ediv_eq_zero_of_lt (by omega) (by omega)] at h1
    omega
  constructor
  · refine Set.Finite.subset (Set.finite_singleton (-(x / m))) fun q hq => ?_
    rw [Function.mem_support, ne_eq, ite_eq_right_iff, not_forall] at hq
    exact key q hq.1
  · rw [finsum_eq_single _ (-(x / m)) fun q hq => ite_eq_right fun h => hq (key q h)]
    congr 1
    rw [neg_mul]
    exact propext ⟨fun h => by omega, fun h => by omega⟩

private lemma periodic_exchange {ι : Type} [Fintype ι] {m : ℕ} (hm : 0 < m) (c : ι → ℝ) (x : ι → ℤ)
    (K : ℝ) (h : ∀ i : Fin m, ∑ᶠ q : ℤ, ∑ τ, c τ * intDelta i (x τ + q * m) = K)
    {f : ℤ → ℝ} (hf : Function.Periodic f m) :
    ∑ τ, c τ * f (x τ) = K * ∑ i : Fin m, f i := by
  have h1 : ∀ i : Fin m, ∑ τ, c τ * intDelta i (x τ % m) = K := by
    intro i
    rw [← h i, finsum_sum_comm]
    · refine Finset.sum_congr rfl fun τ _ => ?_
      rw [← mul_finsum, (finsum_shift hm i (x τ)).2]
    · intro τ _
      refine (finsum_shift hm i (x τ)).1.subset fun q hq => ?_
      rw [Function.mem_support] at hq ⊢
      exact right_ne_zero_of_mul hq
  have h2 : ∀ τ, f (x τ) = ∑ i : Fin m, f i * intDelta i (x τ % m) := by
    intro τ
    have h3 := Int.emod_nonneg (x τ) (by omega : (m : ℤ) ≠ 0)
    have h4 := Int.emod_lt_of_pos (x τ) (by omega : (0 : ℤ) < m)
    unfold intDelta
    rw [Finset.sum_eq_single (⟨(x τ % m).toNat, by omega⟩ : Fin m)]
    · rw [ite_eq_left (by simp [h3]), mul_one]
      have h5 := hf.int_mul (x τ / m) (x τ % m)
      rw [Int.cast_id, mul_comm, Int.emod_add_mul_ediv] at h5
      rw [h5]
      congr 1
      simp [h3]
    · intro i _ hi
      rw [ite_eq_right, mul_zero]
      intro h5
      exact hi (Fin.ext (by simp only; omega))
    · simp
  calc ∑ τ, c τ * f (x τ)
      = ∑ i : Fin m, f i * ∑ τ, c τ * intDelta i (x τ % m) := by
        simp_rw [h2, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun τ _ => by ring
    _ = K * ∑ i : Fin m, f i := by
        simp_rw [h1, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- Let the dihedral angles `θ` have the sum `2 π` around every edge. Let `x k` and `y k` be the
numbers of the edges of layer `k` that the exchange keeps and removes, beside the edge `k + 1`. Then
for every `m`-periodic function `f` on the edges, the sum over the `6 m` pairs of a tetrahedron and
one of its edges of the angle times `f` is `2 π` times the sum of `f` over the `m` edges. -/
theorem weighted_angle_sum {W : List Bool} (hm : 0 < W.length) (θ : Fin W.length → Fin 3 → ℝ)
    (h : ∀ (i : Fin W.length) (a : Fin 2), ∑ᶠ q : ℤ, ∑ j : Fin W.length,
      layerAngle (wordMat W ^ q * wordMat (W.take j.val)) (W.get j) (θ j)
        ((wordMat (W.take i.val)).1.mulVec (Pi.single a 1)) = 2 * Real.pi)
    {x y : ℤ → ℤ}
    (hx : ∀ k, (layerMat W k).1.mulVec (unitVec (!letterAt W k)) = edgeVec W (x k))
    (hy : ∀ k, (layerMat W k).1.mulVec (unitVec (letterAt W k)) = edgeVec W (y k))
    {f : ℤ → ℝ} (hf : Function.Periodic f W.length) :
    ∑ j : Fin W.length, (2 * θ j 0 * f (x j) + 2 * θ j 1 * f (j + 1) +
      θ j 2 * (f (y j) + f (j + 2))) = 2 * Real.pi * ∑ i : Fin W.length, f i := by
  have shift : ∀ (z : ℤ → ℤ) (b : ℤ → Bool), (∀ k, b (k + W.length) = b k) →
      (∀ k, (layerMat W k).1.mulVec (unitVec (b k)) = edgeVec W (z k)) →
      ∀ q (j : Fin W.length), z (q * W.length + j) = z j + q * W.length := by
    intro z b hb hz q j
    apply edgeVec_inj hm
    left
    have hb' : Function.Periodic b W.length := hb
    have h1 := hb'.int_mul q j
    rw [Int.cast_id, add_comm] at h1
    rw [← hz, h1, edgeVec_add_mul hm, ← hz, add_comm, layerMat_add_mul hm, mulVec_mul]
  have hx' := shift x _ (fun k => by rw [letterAt_add hm]) hx
  have hy' := shift y _ (letterAt_add hm) hy
  let c : Fin W.length × Fin 4 → ℝ :=
    fun τ => ![2 * θ τ.1 0, 2 * θ τ.1 1, θ τ.1 2, θ τ.1 2] τ.2
  let z : Fin W.length × Fin 4 → ℤ :=
    fun τ => ![x τ.1, (τ.1 : ℤ) + 1, y τ.1, (τ.1 : ℤ) + 2] τ.2
  have key := periodic_exchange hm c z (2 * π) (fun i => ?_) hf
  · rw [Fintype.sum_prod_type] at key
    rw [← key]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [c, z, Fin.sum_univ_four]
    ring
  · have h0 : ∃ a : Fin 2, (Pi.single a 1 : Fin 2 → ℤ) = unitVec (letterAt W ((i : ℤ) - 1)) := by
      cases letterAt W ((i : ℤ) - 1)
      · exact ⟨0, by decide⟩
      · exact ⟨1, by decide⟩
    obtain ⟨a, ha⟩ := h0
    have h2 := layerMat_mul_add hm 0 i.2
    rw [zero_mul, zero_add, zpow_zero, one_mul] at h2
    rw [← h i a, ha, ← h2, layerMat_unitVec hm rfl]
    refine finsum_congr fun q => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [List.get_eq_getElem, ← letterAt_mul_add q j.2, ← layerMat_mul_add hm q j.2]
    have hit : ∀ (v : Fin 2 → ℤ) (p : ℤ),
        (layerMat W (q * W.length + j)).1.mulVec v = edgeVec W p →
        (if edgeVec W i = (layerMat W (q * W.length + j)).1.mulVec v ∨
          edgeVec W i = -(layerMat W (q * W.length + j)).1.mulVec v then (1 : ℝ) else 0) =
        intDelta i p := by
      intro v p hp
      rw [hp, intDelta]
      congr 1
      exact propext ⟨edgeVec_inj hm, fun h => Or.inl (by rw [h])⟩
    have e1 := hit _ _ (hx (q * W.length + j))
    have e2 := hit _ _ (hy (q * W.length + j))
    have e3 := hit ![1, 1] (q * W.length + j + 1) (by rw [edgeVec, add_sub_cancel_right])
    have e4 := hit ((letterMat (letterAt W (q * W.length + j))).1.mulVec ![1, 1])
      (q * W.length + j + 2) (by
        rw [edgeVec, show q * (W.length : ℤ) + j + 2 - 1 = q * W.length + j + 1 by ring,
          layerMat_succ hm, mulVec_mul])
    rw [hx' q j] at e1
    rw [hy' q j] at e2
    rw [show q * (W.length : ℤ) + j + 1 = j + 1 + q * W.length by ring] at e3
    rw [show q * (W.length : ℤ) + j + 2 = j + 2 + q * W.length by ring] at e4
    simp only [Fin.sum_univ_four, c, z, Matrix.cons_val]
    have r1 : (letterMat true).1.mulVec ![1, 1] = ![2, 1] := by decide
    have r2 : (letterMat false).1.mulVec ![1, 1] = ![1, 2] := by decide
    unfold layerAngle
    revert e1 e2 e4
    cases letterAt W (q * W.length + j)
    · simp only [unitVec, r2, Bool.not_false, ite_true, ite_false, Bool.false_eq_true]
      intro e1 e2 e4
      linear_combination -(2 * θ j 0) * e1 - 2 * θ j 1 * e3 - θ j 2 * e2 - θ j 2 * e4
    · simp only [unitVec, r1, Bool.not_true, ite_true, ite_false, Bool.false_eq_true]
      intro e1 e2 e4
      linear_combination -(2 * θ j 0) * e1 - 2 * θ j 1 * e3 - θ j 2 * e2 - θ j 2 * e4

/-- Given Milnor's formula and Guéritaud's theorem on the layered triangulation, the bundle of a
word `W` with both letters has a volume `v` and angles `θ j > 0` with sum `π` in each layer such
that for all positive `m`-periodic edge weights `w` the number `v` is the sum over the `m`
layers of the energy for the products of the weights of opposite edges, minus `2 π` times the sum of
`log w` over the `m` edges. Here `x k` and `y k` are the numbers of the edges of layer `k` that the
exchange keeps and removes, beside the edge `k + 1`. -/
theorem exists_volume_eq_energy (milnor : MilnorIdealVolume) (tri : GueritaudTriangulation)
    {W : List Bool} (h1 : true ∈ W) (h2 : false ∈ W) :
    ∃ (v : ℝ) (θ : Fin W.length → Fin 3 → ℝ), HasHypVolume (MappingTorus (wordMat W)) v ∧
      (∀ j a, 0 < θ j a) ∧ (∀ j, θ j 0 + θ j 1 + θ j 2 = Real.pi) ∧
      ∀ (w : ℤ → ℝ) (x y : ℤ → ℤ), (∀ k, 0 < w k) → Function.Periodic w W.length →
        (∀ k, (layerMat W k).1.mulVec (unitVec (!letterAt W k)) = edgeVec W (x k)) →
        (∀ k, (layerMat W k).1.mulVec (unitVec (letterAt W k)) = edgeVec W (y k)) →
        v = ∑ j : Fin W.length, energy (θ j 0) (θ j 1) (θ j 2) (w (x j) ^ 2) (w (j + 1) ^ 2)
          (w (y j) * w (j + 2)) - 2 * Real.pi * ∑ j : Fin W.length, Real.log (w j) := by
  obtain ⟨θ, hpos, hsum, hangle, hvol⟩ := tri W h1 h2
  refine ⟨_, θ, hvol, hpos, hsum, fun w x y hw hper hx hy => ?_⟩
  have hm : 0 < W.length := List.length_pos_of_mem h1
  have h3 := weighted_angle_sum hm θ hangle hx hy (f := fun k => log (w k))
    fun k => by simp only [hper k]
  rw [← h3, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [milnor _ _ _ (hpos j 0) (hpos j 1) (hpos j 2) (hsum j),
    ENNReal.toReal_ofReal (lob_sum_nonneg (hpos j 0) (hpos j 1) (hpos j 2) (hsum j)), energy,
    log_pow, log_pow, log_mul (hw _).ne' (hw _).ne']
  push_cast
  ring

end StableKnotVolume
