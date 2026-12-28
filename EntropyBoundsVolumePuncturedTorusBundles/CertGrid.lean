/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EntropyBoundsVolumePuncturedTorusBundles.LobachevskySeries
public import EntropyBoundsVolumePuncturedTorusBundles.CertLog

/-!
# The Lobachevsky function on a grid

Numerical bounds for `log (2 sin x)` and `Lob x + x log (2 sin x)` at `x = π z`, `0 < z ≤ 1 / 2`,
and at the points `x = π n / 256` with the values of the tables `tabSig` and `tabGam`.
-/

@[expose] public section

namespace StableKnotVolume

open Real

/-! ## Rational coefficients -/

/-- `10 ^ (-12) (c₁ z ^ 2 + c₂ z ^ 4 + ⋯)` for the list `c`. -/
noncomputable def polyR (c : List ℕ) (z : ℝ) : ℝ :=
  c.foldr (fun (a : ℕ) (r : ℝ) => z ^ 2 * (a / 10 ^ 12 + r)) 0

/-- Lower coefficients for the series of `log (x / sin x)` at `x = π z`. -/
def coefQL : List ℕ :=
  [1644934066848, 541161616855, 339114353994, 251019339049, 200198915025,
    166707681092, 142865892590, 125001910282, 0]

/-- Upper coefficients for the series of `log (x / sin x)` at `x = π z`. -/
def coefQU : List ℕ :=
  [1644934066849, 541161616856, 339114353995, 251019339050, 200198915026,
    166707681093, 142865892591, 125001910283, 197462756239]

/-- Lower coefficients for the series of `1 - lobTan x / x` at `x = π z`. -/
def coefGL : List ℕ :=
  [1096622711232, 432929293484, 290669446281, 223128301377, 181999013659,
    153884013315, 133341499751, 117648856736, 0]

/-- Upper coefficients for the series of `1 - lobTan x / x` at `x = π z`. -/
def coefGU : List ℕ :=
  [1096622711233, 432929293485, 290669446282, 223128301378, 181999013660,
    153884013316, 133341499752, 117648856737, 187069979594]

/-- `coefQU` bounds the polynomial `logPoly (1 / 250000000)` at `π z` from above. -/
theorem logPoly_le (z : ℝ) : logPoly (1 / 250000000) (π * z) ≤ polyR coefQU z := by
  have up : ∀ n : ℕ, π ^ n ≤ 3.14159265358979323847 ^ n := fun n =>
    pow_le_pow_left₀ pi_pos.le pi_lt_d20.le n
  have h1 : 1 / 6 * π ^ 2 * z ^ 2 ≤ 1644934066849 / 10 ^ 12 * z ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith [up 2]) (by positivity)
  have h2 : 1 / 180 * π ^ 4 * z ^ 4 ≤ 541161616856 / 10 ^ 12 * z ^ 4 :=
    mul_le_mul_of_nonneg_right (by linarith [up 4]) (by positivity)
  have h3 : 1 / 2835 * π ^ 6 * z ^ 6 ≤ 339114353995 / 10 ^ 12 * z ^ 6 :=
    mul_le_mul_of_nonneg_right (by linarith [up 6]) (by positivity)
  have h4 : 1 / 37800 * π ^ 8 * z ^ 8 ≤ 251019339050 / 10 ^ 12 * z ^ 8 :=
    mul_le_mul_of_nonneg_right (by linarith [up 8]) (by positivity)
  have h5 : 1 / 467775 * π ^ 10 * z ^ 10 ≤ 200198915026 / 10 ^ 12 * z ^ 10 :=
    mul_le_mul_of_nonneg_right (by linarith [up 10]) (by positivity)
  have h6 : 691 / 3831077250 * π ^ 12 * z ^ 12 ≤ 166707681093 / 10 ^ 12 * z ^ 12 :=
    mul_le_mul_of_nonneg_right (by linarith [up 12]) (by positivity)
  have h7 : 2 / 127702575 * π ^ 14 * z ^ 14 ≤ 142865892591 / 10 ^ 12 * z ^ 14 :=
    mul_le_mul_of_nonneg_right (by linarith [up 14]) (by positivity)
  have h8 : 3617 / 2605132530000 * π ^ 16 * z ^ 16 ≤ 125001910283 / 10 ^ 12 * z ^ 16 :=
    mul_le_mul_of_nonneg_right (by linarith [up 16]) (by positivity)
  have h9 : 1 / 4500000000 * π ^ 18 * z ^ 18 ≤ 197462756239 / 10 ^ 12 * z ^ 18 :=
    mul_le_mul_of_nonneg_right (by linarith [up 18]) (by positivity)
  simp only [polyR, List.foldr_cons, List.foldr_nil, coefQU, logPoly, mul_pow]
  push_cast
  linarith

/-- `coefQL` bounds the polynomial `logPoly 0` at `π z` from below. -/
theorem le_logPoly (z : ℝ) : polyR coefQL z ≤ logPoly 0 (π * z) := by
  have lo : ∀ n : ℕ, 3.14159265358979323846 ^ n ≤ π ^ n := fun n =>
    pow_le_pow_left₀ (by norm_num) pi_gt_d20.le n
  have h1 : 1644934066848 / 10 ^ 12 * z ^ 2 ≤ 1 / 6 * π ^ 2 * z ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith [lo 2]) (by positivity)
  have h2 : 541161616855 / 10 ^ 12 * z ^ 4 ≤ 1 / 180 * π ^ 4 * z ^ 4 :=
    mul_le_mul_of_nonneg_right (by linarith [lo 4]) (by positivity)
  have h3 : 339114353994 / 10 ^ 12 * z ^ 6 ≤ 1 / 2835 * π ^ 6 * z ^ 6 :=
    mul_le_mul_of_nonneg_right (by linarith [lo 6]) (by positivity)
  have h4 : 251019339049 / 10 ^ 12 * z ^ 8 ≤ 1 / 37800 * π ^ 8 * z ^ 8 :=
    mul_le_mul_of_nonneg_right (by linarith [lo 8]) (by positivity)
  have h5 : 200198915025 / 10 ^ 12 * z ^ 10 ≤ 1 / 467775 * π ^ 10 * z ^ 10 :=
    mul_le_mul_of_nonneg_right (by linarith [lo 10]) (by positivity)
  have h6 : 166707681092 / 10 ^ 12 * z ^ 12 ≤ 691 / 3831077250 * π ^ 12 * z ^ 12 :=
    mul_le_mul_of_nonneg_right (by linarith [lo 12]) (by positivity)
  have h7 : 142865892590 / 10 ^ 12 * z ^ 14 ≤ 2 / 127702575 * π ^ 14 * z ^ 14 :=
    mul_le_mul_of_nonneg_right (by linarith [lo 14]) (by positivity)
  have h8 : 125001910282 / 10 ^ 12 * z ^ 16 ≤ 3617 / 2605132530000 * π ^ 16 * z ^ 16 :=
    mul_le_mul_of_nonneg_right (by linarith [lo 16]) (by positivity)
  simp only [polyR, List.foldr_cons, List.foldr_nil, coefQL, logPoly, mul_pow]
  push_cast
  linarith

/-- `coefGL` gives an upper bound of the polynomial `lobPoly 0` at `π z` for `z ≥ 0`. -/
theorem lobPoly_le {z : ℝ} (hz : 0 ≤ z) : lobPoly 0 (π * z) ≤ π * (z - z * polyR coefGL z) := by
  have lo : ∀ n : ℕ, 3.14159265358979323846 ^ n ≤ π ^ n := fun n =>
    pow_le_pow_left₀ (by norm_num) pi_gt_d20.le n
  have h1 : 1096622711232 / 10 ^ 12 * z ^ 2 ≤ 1 / 9 * π ^ 2 * z ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith [lo 2]) (by positivity)
  have h2 : 432929293484 / 10 ^ 12 * z ^ 4 ≤ 1 / 225 * π ^ 4 * z ^ 4 :=
    mul_le_mul_of_nonneg_right (by linarith [lo 4]) (by positivity)
  have h3 : 290669446281 / 10 ^ 12 * z ^ 6 ≤ 2 / 6615 * π ^ 6 * z ^ 6 :=
    mul_le_mul_of_nonneg_right (by linarith [lo 6]) (by positivity)
  have h4 : 223128301377 / 10 ^ 12 * z ^ 8 ≤ 1 / 42525 * π ^ 8 * z ^ 8 :=
    mul_le_mul_of_nonneg_right (by linarith [lo 8]) (by positivity)
  have h5 : 181999013659 / 10 ^ 12 * z ^ 10 ≤ 2 / 1029105 * π ^ 10 * z ^ 10 :=
    mul_le_mul_of_nonneg_right (by linarith [lo 10]) (by positivity)
  have h6 : 153884013315 / 10 ^ 12 * z ^ 12 ≤ 1382 / 8300667375 * π ^ 12 * z ^ 12 :=
    mul_le_mul_of_nonneg_right (by linarith [lo 12]) (by positivity)
  have h7 : 133341499751 / 10 ^ 12 * z ^ 14 ≤ 4 / 273648375 * π ^ 14 * z ^ 14 :=
    mul_le_mul_of_nonneg_right (by linarith [lo 14]) (by positivity)
  have h8 : 117648856736 / 10 ^ 12 * z ^ 16 ≤ 3617 / 2767953313125 * π ^ 16 * z ^ 16 :=
    mul_le_mul_of_nonneg_right (by linarith [lo 16]) (by positivity)
  have e : lobPoly 0 (π * z) = π * (z - z * (1 / 9 * π ^ 2 * z ^ 2 +
      1 / 225 * π ^ 4 * z ^ 4 +
      2 / 6615 * π ^ 6 * z ^ 6 +
      1 / 42525 * π ^ 8 * z ^ 8 +
      2 / 1029105 * π ^ 10 * z ^ 10 +
      1382 / 8300667375 * π ^ 12 * z ^ 12 +
      4 / 273648375 * π ^ 14 * z ^ 14 +
      3617 / 2767953313125 * π ^ 16 * z ^ 16)) := by
    unfold lobPoly; ring
  rw [e]
  have := pi_pos
  gcongr
  simp only [polyR, List.foldr_cons, List.foldr_nil, coefGL]
  push_cast
  linarith

/-- `coefGU` gives a lower bound of the polynomial `lobPoly (1 / 250000000)` at `π z` for `z ≥ 0`.
-/
theorem le_lobPoly {z : ℝ} (hz : 0 ≤ z) :
    π * (z - z * polyR coefGU z) ≤ lobPoly (1 / 250000000) (π * z) := by
  have up : ∀ n : ℕ, π ^ n ≤ 3.14159265358979323847 ^ n := fun n =>
    pow_le_pow_left₀ pi_pos.le pi_lt_d20.le n
  have h1 : 1 / 9 * π ^ 2 * z ^ 2 ≤ 1096622711233 / 10 ^ 12 * z ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith [up 2]) (by positivity)
  have h2 : 1 / 225 * π ^ 4 * z ^ 4 ≤ 432929293485 / 10 ^ 12 * z ^ 4 :=
    mul_le_mul_of_nonneg_right (by linarith [up 4]) (by positivity)
  have h3 : 2 / 6615 * π ^ 6 * z ^ 6 ≤ 290669446282 / 10 ^ 12 * z ^ 6 :=
    mul_le_mul_of_nonneg_right (by linarith [up 6]) (by positivity)
  have h4 : 1 / 42525 * π ^ 8 * z ^ 8 ≤ 223128301378 / 10 ^ 12 * z ^ 8 :=
    mul_le_mul_of_nonneg_right (by linarith [up 8]) (by positivity)
  have h5 : 2 / 1029105 * π ^ 10 * z ^ 10 ≤ 181999013660 / 10 ^ 12 * z ^ 10 :=
    mul_le_mul_of_nonneg_right (by linarith [up 10]) (by positivity)
  have h6 : 1382 / 8300667375 * π ^ 12 * z ^ 12 ≤ 153884013316 / 10 ^ 12 * z ^ 12 :=
    mul_le_mul_of_nonneg_right (by linarith [up 12]) (by positivity)
  have h7 : 4 / 273648375 * π ^ 14 * z ^ 14 ≤ 133341499752 / 10 ^ 12 * z ^ 14 :=
    mul_le_mul_of_nonneg_right (by linarith [up 14]) (by positivity)
  have h8 : 3617 / 2767953313125 * π ^ 16 * z ^ 16 ≤ 117648856737 / 10 ^ 12 * z ^ 16 :=
    mul_le_mul_of_nonneg_right (by linarith [up 16]) (by positivity)
  have h9 : 1 / 4750000000 * π ^ 18 * z ^ 18 ≤ 187069979594 / 10 ^ 12 * z ^ 18 :=
    mul_le_mul_of_nonneg_right (by linarith [up 18]) (by positivity)
  have e : lobPoly (1 / 250000000) (π * z) = π * (z - z * (1 / 9 * π ^ 2 * z ^ 2 +
      1 / 225 * π ^ 4 * z ^ 4 +
      2 / 6615 * π ^ 6 * z ^ 6 +
      1 / 42525 * π ^ 8 * z ^ 8 +
      2 / 1029105 * π ^ 10 * z ^ 10 +
      1382 / 8300667375 * π ^ 12 * z ^ 12 +
      4 / 273648375 * π ^ 14 * z ^ 14 +
      3617 / 2767953313125 * π ^ 16 * z ^ 16 +
      1 / 4750000000 * π ^ 18 * z ^ 18)) := by
    unfold lobPoly; ring
  rw [e]
  have := pi_pos
  gcongr
  simp only [polyR, List.foldr_cons, List.foldr_nil, coefGU]
  push_cast
  linarith

/-- Bounds for `log (2 sin (π z))` and `lobTan (π z)` with `0 < z ≤ 1 / 2`. -/
theorem lob_bounds {z : ℝ} (h0 : 0 < z) (h1 : z ≤ 1 / 2) :
    log (2 * (π * z)) - polyR coefQU z ≤ logSin (π * z) ∧
    logSin (π * z) ≤ log (2 * (π * z)) - polyR coefQL z ∧
    π * (z - z * polyR coefGU z) ≤ lobTan (π * z) ∧
    lobTan (π * z) ≤ π * (z - z * polyR coefGL z) := by
  have hpi := pi_pos
  have x0 : 0 < π * z := by positivity
  have x1 : π * z ≤ π / 2 := by nlinarith
  obtain ⟨a, b⟩ := series_upper x0 x1
  obtain ⟨d, e⟩ := series_lower x0 x1
  have := logPoly_le z
  have := le_logPoly z
  have := lobPoly_le h0.le
  have := le_lobPoly h0.le
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- `log π` against `log (355 / 113)`. -/
theorem log_pi_bounds : log 355 - log 113 - 1 / 10 ^ 7 ≤ log π ∧ log π ≤ log 355 - log 113 := by
  have hpi := pi_pos
  have h1 := pi_gt_d20
  have h2 := pi_lt_d20
  rw [← log_div (by norm_num) (by norm_num)]
  constructor
  · have a : log (355 / 113) ≤ log (π * (1 + 1 / 10 ^ 7)) :=
      log_le_log (by norm_num) (by linarith)
    rw [log_mul hpi.ne' (by norm_num)] at a
    have := log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 1 / 10 ^ 7 by norm_num)
    linarith
  · exact log_le_log hpi (by linarith)

/-! ## The grid -/

/-- The entry `n` of the table `tabSig`. -/
def sg (n : ℕ) : ℕ := get28 tabSig n

/-- The entry `n` of the table `tabGam`. -/
def gm (n : ℕ) : ℕ := get28 tabGam n

/-- `10 ^ 12 * 65536 ^ c.length * polyR c (n / 256)`. -/
def polyN (n : ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: l => n * n * (a * 65536 ^ l.length + polyN n l)

/-- The integer `polyN n c` is `10 ^ 12 * 65536 ^ c.length * polyR c (n / 256)`. -/
theorem polyN_cast (n : ℕ) (c : List ℕ) :
    (polyN n c : ℝ) = 10 ^ 12 * 65536 ^ c.length * polyR c (n / 256) := by
  induction c with
  | nil => simp [polyN, polyR]
  | cons a l ih =>
    have e : polyR (a :: l) (n / 256) =
        ((n : ℝ) / 256) ^ 2 * (a / 10 ^ 12 + polyR l (n / 256)) := rfl
    rw [polyN, e]
    push_cast
    rw [ih, List.length_cons, pow_succ]
    ring

/-- The test of the tables `tabSig` at `n` and `256 - n` and `tabGam` at `n`. -/
def okGridLow (n : ℕ) : Bool :=
  Nat.ble ((sg n + lg 113 + lg 128 + 6) * (10 ^ 12 * 65536 ^ 9) + 10 ^ 7 * polyN n coefQU)
      ((3 * 2 ^ 26 + lg n + lg 355) * (10 ^ 12 * 65536 ^ 9)) &&
    (Nat.ble (sg (256 - n)) (sg n) &&
      Nat.ble (2 ^ 26 * 256 * (10 ^ 12 * 65536 ^ 9) + 10 ^ 7 * n * (10 ^ 12 * 65536 ^ 9))
        (gm n * 256 * (10 ^ 12 * 65536 ^ 9) + 10 ^ 7 * n * polyN n coefGL))

/-- The test of the table `tabGam` at `256 - n`. -/
def okGridHigh (n : ℕ) : Bool :=
  Nat.ble ((2 ^ 26 + lg n + lg 355 + 6) * 256 * (10 ^ 12 * 65536 ^ 9) + 10 ^ 7 * n * polyN n coefGU)
    ((gm (256 - n) + lg 113 + lg 128) * 256 * (10 ^ 12 * 65536 ^ 9) +
      10 ^ 7 * 256 * polyN n coefQL + 10 ^ 7 * n * (10 ^ 12 * 65536 ^ 9))

/-- The test `okGridLow` succeeds for `1 ≤ n ≤ 128`. -/
theorem okGridLow_all : allTo 128 (fun n => okGridLow (n + 1)) = true := by decide +kernel

/-- The test `okGridHigh` succeeds for `1 ≤ n ≤ 127`. -/
theorem okGridHigh_all : allTo 127 (fun n => okGridHigh (n + 1)) = true := by decide +kernel

private theorem log_grid {n : ℕ} (h0 : 1 ≤ n) :
    log (2 * (π * (n / 256))) = log n + log π - log 128 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast h0
  have hpi := pi_pos
  rw [← log_mul hn.ne' hpi.ne', ← log_div (by positivity) (by norm_num)]
  congr 1; ring

private theorem grid_low {n : ℕ} (h0 : 1 ≤ n) (h1 : n ≤ 128) :
    ((sg n : ℝ) - 3 * 2 ^ 26) / 10 ^ 7 ≤ logSin (π * (n / 256)) ∧
    ((sg (256 - n) : ℝ) - 3 * 2 ^ 26) / 10 ^ 7 ≤ logSin (π * (n / 256)) ∧
    lobTan (π * (n / 256)) ≤ π * (((gm n : ℝ) - 2 ^ 26) / 10 ^ 7) := by
  have h := allTo_spec okGridLow_all (n - 1) (by omega)
  rw [show n - 1 + 1 = n by omega, okGridLow, Bool.and_eq_true, Bool.and_eq_true] at h
  have a := Nat.le_of_ble_eq_true h.1
  have b := Nat.le_of_ble_eq_true h.2.1
  have c := Nat.le_of_ble_eq_true h.2.2
  clear h
  have hn : (0 : ℝ) < n := by exact_mod_cast h0
  have hn1 : (n : ℝ) ≤ 128 := by exact_mod_cast h1
  obtain ⟨s1, -, -, s4⟩ := lob_bounds (z := (n : ℝ) / 256) (by positivity) (by linarith)
  have l1 := (lg_spec h0 (by omega)).1
  have l2 := (lg_spec (n := 355) (by norm_num) (by norm_num)).1
  have l3 := (lg_spec (n := 113) (by norm_num) (by norm_num)).2
  have l4 := (lg_spec (n := 128) (by norm_num) (by norm_num)).2
  have p1 := log_pi_bounds.1
  rw [log_grid h0] at s1
  have a' : ((sg n : ℝ) + lg 113 + lg 128 + 6) * (10 ^ 12 * 65536 ^ 9) +
      10 ^ 7 * polyN n coefQU ≤ (3 * 2 ^ 26 + lg n + lg 355) * (10 ^ 12 * 65536 ^ 9) := by
    exact_mod_cast a
  have b' : (sg (256 - n) : ℝ) ≤ sg n := by exact_mod_cast b
  have c' : (2 : ℝ) ^ 26 * 256 * (10 ^ 12 * 65536 ^ 9) + 10 ^ 7 * n * (10 ^ 12 * 65536 ^ 9) ≤
      gm n * 256 * (10 ^ 12 * 65536 ^ 9) + 10 ^ 7 * n * polyN n coefGL := by exact_mod_cast c
  rw [polyN_cast] at a' c'
  have e1 : coefQU.length = 9 := rfl
  have e2 : coefGL.length = 9 := rfl
  rw [e1] at a'
  rw [e2] at c'
  push_cast at l2 l3 l4
  have a2 : ((sg n : ℝ) + lg 113 + lg 128 + 6) + 10 ^ 7 * polyR coefQU (n / 256) ≤
      3 * 2 ^ 26 + lg n + lg 355 :=
    le_of_mul_le_mul_right (by linarith) (show (0 : ℝ) < 10 ^ 12 * 65536 ^ 9 by positivity)
  have c2 : (2 : ℝ) ^ 26 * 256 + 10 ^ 7 * n ≤
      gm n * 256 + 10 ^ 7 * n * polyR coefGL (n / 256) :=
    le_of_mul_le_mul_right (by linarith) (show (0 : ℝ) < 10 ^ 12 * 65536 ^ 9 by positivity)
  have s : ((sg n : ℝ) - 3 * 2 ^ 26) / 10 ^ 7 ≤ logSin (π * (n / 256)) := by
    refine le_trans ?_ s1
    norm_num at l1 l2 l3 l4 p1 a2 ⊢
    linarith
  refine ⟨s, le_trans ?_ s, s4.trans ?_⟩
  · gcongr
  · have := pi_pos
    gcongr
    rw [le_div_iff₀ (by positivity)]
    linarith

private theorem grid_high {n : ℕ} (h0 : 1 ≤ n) (h1 : n ≤ 127) :
    lobTan (π - π * (n / 256)) ≤ π * (((gm (256 - n) : ℝ) - 2 ^ 26) / 10 ^ 7) := by
  have h := allTo_spec okGridHigh_all (n - 1) (by omega)
  rw [show n - 1 + 1 = n by omega, okGridHigh] at h
  have a := Nat.le_of_ble_eq_true h
  clear h
  have hn : (0 : ℝ) < n := by exact_mod_cast h0
  have hn1 : (n : ℝ) ≤ 127 := by exact_mod_cast h1
  obtain ⟨-, s2, s3, -⟩ := lob_bounds (z := (n : ℝ) / 256) (by positivity) (by linarith)
  have l1 := (lg_spec h0 (by omega)).2
  have l2 := (lg_spec (n := 355) (by norm_num) (by norm_num)).2
  have l3 := (lg_spec (n := 113) (by norm_num) (by norm_num)).1
  have l4 := (lg_spec (n := 128) (by norm_num) (by norm_num)).1
  have p1 := log_pi_bounds.2
  rw [log_grid h0] at s2
  have a' : ((2 : ℝ) ^ 26 + lg n + lg 355 + 6) * 256 * (10 ^ 12 * 65536 ^ 9) +
      10 ^ 7 * n * polyN n coefGU ≤
      (gm (256 - n) + lg 113 + lg 128) * 256 * (10 ^ 12 * 65536 ^ 9) +
      10 ^ 7 * 256 * polyN n coefQL + 10 ^ 7 * n * (10 ^ 12 * 65536 ^ 9) := by exact_mod_cast a
  rw [polyN_cast, polyN_cast] at a'
  have e1 : coefGU.length = 9 := rfl
  have e2 : coefQL.length = 9 := rfl
  rw [e1, e2] at a'
  push_cast at l2 l3 l4
  have a2 : ((2 : ℝ) ^ 26 + lg n + lg 355 + 6) * 256 + 10 ^ 7 * n * polyR coefGU (n / 256) ≤
      (gm (256 - n) + lg 113 + lg 128) * 256 + 10 ^ 7 * 256 * polyR coefQL (n / 256) +
      10 ^ 7 * n :=
    le_of_mul_le_mul_right (by linarith) (show (0 : ℝ) < 10 ^ 12 * 65536 ^ 9 by positivity)
  have hpi := pi_pos
  have e : lobTan (π - π * (n / 256)) =
      π * logSin (π * (n / 256)) - lobTan (π * (n / 256)) := by
    have : logSin (π - π * (n / 256)) = logSin (π * (n / 256)) := by simp [logSin, sin_pi_sub]
    rw [lobTan, lobTan, this, lobachevsky_pi_sub]; ring
  rw [e]
  have t : logSin (π * (n / 256)) - (n / 256 - n / 256 * polyR coefGU (n / 256)) ≤
      ((gm (256 - n) : ℝ) - 2 ^ 26) / 10 ^ 7 := by
    norm_num at l1 l2 l3 l4 p1 a2 ⊢
    linarith
  have := mul_le_mul_of_nonneg_left t hpi.le
  linarith

/-- The tables `tabSig` and `tabGam` bound `log (2 sin x)` from below and `lobTan x` from above at
`x = π n / 256` for `1 ≤ n ≤ 255`. -/
theorem grid_spec {n : ℕ} (h0 : 1 ≤ n) (h1 : n ≤ 255) :
    ((sg n : ℝ) - 3 * 2 ^ 26) / 10 ^ 7 ≤ logSin (π * (n / 256)) ∧
    lobTan (π * (n / 256)) ≤ π * (((gm n : ℝ) - 2 ^ 26) / 10 ^ 7) := by
  rcases le_or_gt n 128 with h | h
  · exact ⟨(grid_low h0 h).1, (grid_low h0 h).2.2⟩
  · have a := (grid_low (n := 256 - n) (by omega) (by omega)).2.1
    have b := grid_high (n := 256 - n) (by omega) (by omega)
    rw [show 256 - (256 - n) = n by omega] at a b
    have e : π * (((256 - n : ℕ) : ℝ) / 256) = π - π * (n / 256) := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [e] at a b
    rw [sub_sub_cancel] at b
    have : logSin (π - π * (n / 256)) = logSin (π * (n / 256)) := by simp [logSin, sin_pi_sub]
    rw [this] at a
    exact ⟨a, b⟩

end StableKnotVolume
