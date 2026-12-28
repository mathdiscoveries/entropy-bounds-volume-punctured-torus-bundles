/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module


public import EntropyBoundsVolumePuncturedTorusBundles.CertVolume
public import EntropyBoundsVolumePuncturedTorusBundles.Constants

/-!
# The window certificate

A version of Proposition 9 of the written proof, for a weight table and a potential constructed in
Lean. The inequality holds for every length of the middle syllable in its class and for every tail
in the range of the last three classes. For each window one lower bound of the entropy term serves
all these lengths and tails, in place of the monotonicity in Lemma 7.
-/

@[expose] public section

namespace StableKnotVolume

open Real

/-- The potential of the certificate. -/
noncomputable def certPotential (w x y z v : ℕ) : ℝ :=
  π * (((pot w x y z v : ℝ) - 2 ^ 24) / 10 ^ 7)

private theorem cost_cast {a b c d e l n : ℕ}
    (h : (a + b + c + 15916) * 1024000000 + 671358 * (1024 * (l + 2)) ≤
      (2 * d + e) * 1024000000 + 671358 * n) :
    ((a : ℝ) + b + c + 15916) * 1024000000 + 671358 * (1024 * (l + 2)) ≤
      (2 * d + e) * 1024000000 + 671358 * n := by
  exact_mod_cast h

/-- There are a valid weight table and a potential such that, for every window of classes from `1`
to `6` other than `(1, 1, 1, 1, 1, 1)`, every length `a` of the middle syllable in its class and
every tail `t` in the range of the last three classes, the volume terms plus the difference of the
potential are at most `c₀` times the entropy term minus `1 / 200`. -/
theorem window_bound : ∃ (T : WeightTable) (φ : ℕ → ℕ → ℕ → ℕ → ℕ → ℝ), T.Valid ∧
    ∀ w x y z v u : ℕ, 1 ≤ w ∧ w ≤ 6 → 1 ≤ x ∧ x ≤ 6 → 1 ≤ y ∧ y ≤ 6 → 1 ≤ z ∧ z ≤ 6 →
      1 ≤ v ∧ v ≤ 6 → 1 ≤ u ∧ u ≤ 6 →
      ¬(w = 1 ∧ x = 1 ∧ y = 1 ∧ z = 1 ∧ v = 1 ∧ u = 1) →
      ∀ (a : ℕ) (t : ℝ), min a 6 = y → TailRange z v u t →
        T.volume w x y z v u + φ w x y z v - φ x y z v u ≤
          c0 * Real.log (((slopeWeight w x * a + 1) * t + slopeWeight w x) /
            (slopeWeight x y * t + 1)) - 1 / 200 := by
  refine ⟨certTable, certPotential, certTable_valid, ?_⟩
  intro w x y z v u hw hx hy hz hv hu hne a t ha ht
  have V := volume_le hw hx hy hz hv hu
  have E := entropyArg_le (y := y) (a := a) hw hx hz.1 hv.1 hu.1 (by omega) ht
  have K := okWindow_all hw hx hy hz hv hu
  have b : Nat.beq (w * (x * (y * (z * (v * u))))) 1 = false := by
    rw [← Bool.not_eq_true, Nat.beq_eq]
    intro h
    simp only [mul_eq_one] at h
    exact hne h
  change (Nat.beq (w * (x * (y * (z * (v * u))))) 1 ||
    okCost w x y z v u (entropyArg w x y z v u)) = true at K
  rw [b, Bool.false_or] at K
  generalize entropyArg w x y z v u = q at *
  generalize ((slopeWeight w x * a + 1) * t + slopeWeight w x) / (slopeWeight x y * t + 1) = m at *
  simp only [okCost, Bool.and_eq_true, Nat.ble_eq, Nat.add_eq, Nat.mul_eq] at K
  obtain ⟨k1, k2, k3⟩ := K
  have q1 : (131072 : ℝ) ≤ q := by exact_mod_cast k1
  have L := itpLog_sub_le (q := q) (by
    rw [okLogArg, Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq]; exact ⟨le_trans (by norm_num) k1, k2⟩)
  generalize lg 128 = l at L k3
  have one : 1 ≤ (q : ℝ) / 131072 := by rw [le_div_iff₀ (by norm_num)]; linarith
  have L0 := log_nonneg one
  have L1 : log ((q : ℝ) / 131072) ≤ log m := log_le_log (by linarith) E
  have hpi := pi_pos
  have c1 : π * 0.671358 * log ((q : ℝ) / 131072) ≤ c0 * log m :=
    mul_le_mul c0_ge L1 L0 ((by positivity : (0 : ℝ) ≤ π * 0.671358).trans c0_ge)
  have k3' : ((vFan w x y z v : ℝ) + vHinge w x y z v u + pot w x y z v + 15916) * 1024000000 +
      671358 * (1024 * (l + 2)) ≤
      (2 * lEdges x y z + pot x y z v u) * 1024000000 + 671358 * itpLog q :=
    cost_cast k3
  have d : (1 : ℝ) / 200 ≤ π * (15916 / 10 ^ 7) := by nlinarith [pi_gt_d6]
  have f : ((vFan w x y z v : ℝ) + vHinge w x y z v u - 2 * lEdges x y z) / 10 ^ 7 +
      ((pot w x y z v : ℝ) - 2 ^ 24) / 10 ^ 7 - ((pot x y z v u : ℝ) - 2 ^ 24) / 10 ^ 7 +
      15916 / 10 ^ 7 ≤ 0.671358 * log ((q : ℝ) / 131072) := by
    norm_num at L k3' ⊢
    linarith
  have := mul_le_mul_of_nonneg_left f hpi.le
  unfold certPotential
  linarith

end StableKnotVolume
