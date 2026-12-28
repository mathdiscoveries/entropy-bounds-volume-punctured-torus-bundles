/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EntropyBoundsVolumePuncturedTorusBundles.CertLogData
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic.FieldSimp

/-!
# Logarithms of the positive integers below 900

The entries of `tabLog` enclose `10 ^ 7 * log n` for `1 ≤ n < 900` up to an error of 2.
-/

@[expose] public section

namespace StableKnotVolume

/-- The entry `n` of the table of logarithms. -/
def lg (n : ℕ) : ℕ := get28 tabLog n

/-- `765765 b ^ 17` times twice the first nine terms of the series of `artanh (a / b)`. -/
def logSum (a b : ℕ) : ℕ :=
  2 * (765765 * a * b ^ 16 + 255255 * a ^ 3 * b ^ 14 + 153153 * a ^ 5 * b ^ 12 +
    109395 * a ^ 7 * b ^ 10 + 85085 * a ^ 9 * b ^ 8 + 69615 * a ^ 11 * b ^ 6 +
    58905 * a ^ 13 * b ^ 4 + 51051 * a ^ 15 * b ^ 2 + 45045 * a ^ 17)

/-- The test of the table of logarithms at `2 ^ k + r`. -/
def okLog (k r : ℕ) : Bool :=
  Nat.ble (lg (2 ^ k + r) * 1000 * (765765 * (2 ^ (k + 1) + r) ^ 17))
      (k * 6931471803 * (765765 * (2 ^ (k + 1) + r) ^ 17) +
        10 ^ 10 * logSum r (2 ^ (k + 1) + r)) &&
    Nat.ble (k * 6931471808 * (765765 * (2 ^ (k + 1) + r) ^ 17) +
        10 ^ 10 * logSum r (2 ^ (k + 1) + r) + 20 * (765765 * (2 ^ (k + 1) + r) ^ 17))
      ((lg (2 ^ k + r) + 2) * 1000 * (765765 * (2 ^ (k + 1) + r) ^ 17))

/-- The test `okLog k r` succeeds for `k < 9` and `r < 2 ^ k`. -/
theorem okLog_low : allTo 9 (fun k => allTo (2 ^ k) (okLog k)) = true := by decide +kernel

/-- The test `okLog 9 r` succeeds for `r < 388`. -/
theorem okLog_high : allTo 388 (okLog 9) = true := by decide +kernel

/-- If `okLog k r` succeeds and `r < 2 ^ k`, then `lg` encloses `10 ^ 7 * log (2 ^ k + r)` up to
an error of `2`. -/
theorem okLog_sound {k r : ℕ} (hr : r < 2 ^ k) (h : okLog k r = true) :
    (lg (2 ^ k + r) : ℝ) / 10 ^ 7 ≤ Real.log ((2 ^ k + r : ℕ) : ℝ) ∧
      Real.log ((2 ^ k + r : ℕ) : ℝ) ≤ ((lg (2 ^ k + r) : ℝ) + 2) / 10 ^ 7 := by
  rw [okLog, Bool.and_eq_true] at h
  have h1 := Nat.le_of_ble_eq_true h.1
  have h2 := Nat.le_of_ble_eq_true h.2
  clear h
  generalize lg (2 ^ k + r) = L at h1 h2 ⊢
  have e2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
  rw [e2] at h1 h2
  have hP : 0 < 2 ^ k := by positivity
  have hlog : Real.log ((2 ^ k : ℕ) : ℝ) = k * Real.log 2 := by push_cast; rw [Real.log_pow]
  generalize 2 ^ k = P at h1 h2 hr hP hlog ⊢
  have hb : (0 : ℝ) < 2 * P + r := by positivity
  have hP' : (0 : ℝ) < P := by exact_mod_cast hP
  have hr' : (r : ℝ) ≤ P := by exact_mod_cast hr.le
  set y : ℝ := r / (2 * P + r) with hy
  have y0 : 0 ≤ y := by positivity
  have y1 : y ≤ 1 / 3 := by rw [hy, div_le_div_iff₀ hb (by norm_num)]; linarith
  have hq : (1 + y) / (1 - y) = ((P + r : ℕ) : ℝ) / P := by
    have : (2 * P + r - r : ℝ) ≠ 0 := by simp; positivity
    rw [hy]; push_cast; field_simp; ring
  have l1 := Real.sum_range_le_log_div y0 (by linarith) 9
  have l2 := Real.log_div_le_sum_range_add y0 (by linarith) 9
  rw [hq, Real.log_div (by positivity) hP'.ne', hlog] at l1 l2
  have tail : y ^ (2 * 9 + 1) / (1 - y ^ 2) ≤ 1 / 10 ^ 9 := by
    have : y ^ 2 ≤ 1 / 9 := by nlinarith
    have t : y ^ 19 ≤ (1 / 3) ^ 19 := pow_le_pow_left₀ y0 y1 19
    rw [div_le_iff₀ (by linarith)]
    norm_num at t ⊢; linarith
  have hS : ∑ i ∈ Finset.range 9, y ^ (2 * i + 1) / (2 * i + 1) =
      (logSum r (2 * P + r) : ℝ) / 2 / (765765 * (2 * P + r) ^ 17) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, logSum, hy]
    push_cast; field_simp; ring
  rw [hS] at l1 l2
  have hd : (0 : ℝ) < 765765 * (2 * P + r) ^ 17 := by positivity
  have h1' : (L : ℝ) * 1000 * (765765 * (2 * P + r) ^ 17) ≤
      k * 6931471803 * (765765 * (2 * P + r) ^ 17) + 10 ^ 10 * logSum r (2 * P + r) := by
    exact_mod_cast h1
  have h2' : (k : ℝ) * 6931471808 * (765765 * (2 * P + r) ^ 17) +
      10 ^ 10 * logSum r (2 * P + r) + 20 * (765765 * (2 * P + r) ^ 17) ≤
      (L + 2) * 1000 * (765765 * (2 * P + r) ^ 17) := by
    exact_mod_cast h2
  generalize (765765 * (2 * P + r) ^ 17 : ℝ) = d at h1' h2' hd l1 l2
  generalize (logSum r (2 * P + r) : ℝ) = S at h1' h2' l1 l2
  have hSd : S = S / d * d := by field_simp
  rw [div_right_comm] at l1 l2
  generalize S / d = s at hSd l1 l2
  subst hSd
  have h1'' : (L : ℝ) * 1000 ≤ k * 6931471803 + 10 ^ 10 * s :=
    le_of_mul_le_mul_right (by linarith) hd
  have h2'' : (k : ℝ) * 6931471808 + 10 ^ 10 * s + 20 ≤ (L + 2) * 1000 :=
    le_of_mul_le_mul_right (by linarith) hd
  have k0 : (0 : ℝ) ≤ k := by positivity
  have g1 := mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le k0
  have g2 := mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le k0
  norm_num at g1 g2 l1 l2 h1'' h2'' tail ⊢
  constructor <;> linarith

/-- `lg n ≤ 10 ^ 7 * log n ≤ lg n + 2` for `1 ≤ n < 900`. -/
theorem lg_spec {n : ℕ} (h1 : 1 ≤ n) (h2 : n < 900) :
    (lg n : ℝ) / 10 ^ 7 ≤ Real.log n ∧ Real.log n ≤ ((lg n : ℝ) + 2) / 10 ^ 7 := by
  have a := Nat.pow_log_le_self 2 (Nat.one_le_iff_ne_zero.1 h1)
  have b := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) n
  have hk : Nat.log 2 n < 10 := Nat.log_lt_of_lt_pow (by omega) (by omega)
  generalize Nat.log 2 n = k at a b hk
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le a
  have hr : r < 2 ^ k := by rw [Nat.succ_eq_add_one, pow_succ] at b; omega
  apply okLog_sound hr
  rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
  · exact allTo_spec (allTo_spec okLog_low k hk) r hr
  · exact allTo_spec okLog_high r (by norm_num at h2; omega)

end StableKnotVolume
