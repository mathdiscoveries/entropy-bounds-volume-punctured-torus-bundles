/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EntropyBoundsVolumePuncturedTorusBundles.CertGrid

/-!
# Numerical values of the constants

Bounds for the volume `v_tet` of the regular ideal tetrahedron and for `c₀ = v_tet / log g`.
-/

@[expose] public section

noncomputable section

namespace StableKnotVolume

open Real

/-- `v_tet / π = 0.32306595…` with an error below `4 * 10 ^ (-7)`. -/
theorem vTet_div_pi : ∃ s : ℝ, vTet = π * s ∧ 0.3230658 < s ∧ s < 0.3230662 := by
  have hpi := pi_pos
  obtain ⟨-, -, s3, s4⟩ := lob_bounds (z := 1 / 3) (by norm_num) (by norm_num)
  have e : logSin (π * (1 / 3)) = log 3 / 2 := by
    rw [logSin, show π * (1 / 3) = π / 3 by ring, sin_pi_div_three,
      show (2 : ℝ) * (√3 / 2) = √3 by ring, log_sqrt (by norm_num)]
  have h3 := lg_spec (n := 3) (by norm_num) (by norm_num)
  rw [show lg 3 = 10986122 by decide +kernel] at h3
  have hv : vTet = 3 * lobTan (π * (1 / 3)) - π * (log 3 / 2) := by
    rw [vTet_eq_three_lob, lobTan, e, show π * (1 / 3) = π / 3 by ring]; ring
  refine ⟨vTet / π, by field_simp, ?_, ?_⟩
  · rw [lt_div_iff₀ hpi, hv]
    have b : 0.3230658 + log 3 / 2 < 3 * ((1 : ℝ) / 3 - 1 / 3 * polyR coefGU (1 / 3)) := by
      have : 0.3230658 + 0.54930620 < 3 * ((1 : ℝ) / 3 - 1 / 3 * polyR coefGU (1 / 3)) := by
        norm_num [polyR, coefGU]
      norm_num at h3 this ⊢
      linarith
    have := mul_lt_mul_of_pos_left b hpi
    linarith
  · rw [div_lt_iff₀ hpi, hv]
    have b : 3 * ((1 : ℝ) / 3 - 1 / 3 * polyR coefGL (1 / 3)) < 0.3230662 + log 3 / 2 := by
      have : 3 * ((1 : ℝ) / 3 - 1 / 3 * polyR coefGL (1 / 3)) < 0.3230662 + 0.54930610 := by
        norm_num [polyR, coefGL]
      norm_num at h3 this ⊢
      linarith
    have := mul_lt_mul_of_pos_left b hpi
    linarith

/-- The logarithm of the golden ratio is `0.4812118…`. -/
theorem log_goldenRatio_bounds :
    0.48121177 < log goldenRatio ∧ log goldenRatio < 0.48121189 := by
  have h5 : (2.2360679 : ℝ) < √5 := lt_sqrt_of_sq_lt (by norm_num)
  have h5' : √5 < (2.236068 : ℝ) := (sqrt_lt' (by norm_num)).2 (by norm_num)
  have g1 : (1.61803395 : ℝ) < goldenRatio := by unfold goldenRatio; linarith
  have g2 : goldenRatio < (1.618034 : ℝ) := by unfold goldenRatio; linarith
  have g15 : goldenRatio ^ 15 = 610 * goldenRatio + 377 := by
    have := goldenRatio_mul_fib_succ_add_fib 14
    norm_num [Nat.fib_add_two] at this
    linarith
  have l : 15 * log goldenRatio = log (610 * goldenRatio + 377) := by
    rw [← g15, log_pow]; norm_num
  have a : log 1364 ≤ 15 * log goldenRatio := by
    rw [l]; exact log_le_log (by norm_num) (by linarith)
  have b : 15 * log goldenRatio ≤ log 1364 + 1 / 10 ^ 6 := by
    have : log (610 * goldenRatio + 377) ≤ log (1364 * (1 + 1 / 10 ^ 6)) :=
      log_le_log (by linarith) (by linarith)
    rw [log_mul (by norm_num) (by norm_num)] at this
    have := log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 1 / 10 ^ 6 by norm_num)
    linarith
  have c : log 1364 = log 4 + log 11 + log 31 := by
    rw [← log_mul (by norm_num) (by norm_num), ← log_mul (by norm_num) (by norm_num)]
    norm_num
  have l4 := lg_spec (n := 4) (by norm_num) (by norm_num)
  have l11 := lg_spec (n := 11) (by norm_num) (by norm_num)
  have l31 := lg_spec (n := 31) (by norm_num) (by norm_num)
  rw [show lg 4 = 13862943 by decide +kernel] at l4
  rw [show lg 11 = 23978952 by decide +kernel] at l11
  rw [show lg 31 = 34339871 by decide +kernel] at l31
  norm_num at l4 l11 l31 a b ⊢
  constructor <;> linarith

/-- `c₀ ≥ 0.671358 π`. -/
theorem c0_ge : π * 0.671358 ≤ c0 := by
  obtain ⟨s, hs, h1, -⟩ := vTet_div_pi
  obtain ⟨g1, g2⟩ := log_goldenRatio_bounds
  have hpi := pi_pos
  rw [c0, hs, le_div_iff₀ (by linarith), mul_assoc]
  gcongr
  linarith

/-- Bounds for `v_tet`, for `c₀` and for `2 c₀`, and `2 c₀ < 2 π`. -/
theorem constants : 1.01494 < vTet ∧ vTet < 1.01495 ∧ 2.109135 < c0 ∧ c0 < 2.10914 ∧
    4.2182 < 2 * c0 ∧ 2 * c0 < 4.2183 ∧ 2 * c0 < 2 * Real.pi := by
  obtain ⟨s, hs, h1, h2⟩ := vTet_div_pi
  obtain ⟨g1, g2⟩ := log_goldenRatio_bounds
  have p1 := pi_gt_d20
  have p2 := pi_lt_d20
  have v1 : 1.0149411 < vTet := by rw [hs]; nlinarith
  have v2 : vTet < 1.0149428 := by rw [hs]; nlinarith
  have c1 : 2.109135 < c0 := by rw [c0, lt_div_iff₀ (by linarith)]; linarith
  have c2 : c0 < 2.10914 := by rw [c0, div_lt_iff₀ (by linarith)]; linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

end StableKnotVolume
