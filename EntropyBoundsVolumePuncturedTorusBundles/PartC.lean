/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EntropyBoundsVolumePuncturedTorusBundles.PartB
public import EntropyBoundsVolumePuncturedTorusBundles.FiveBraidDeterminant
public import EntropyBoundsVolumePuncturedTorusBundles.FiveVolume
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Parts (C) and (D): the constant is best possible, and closed 5-braids

By Theorem 5.6 of Futer, Kalfagianni and Purcell, for `a, b ≥ 1` and `n ≥ 2` the closure of
`(s₁^a s₂^{-b})ⁿ` is hyperbolic with volume greater than `4 n v_tet - 276.6`. For `a = b = 1` this
lower bound, Mostow-Prasad rigidity, the upper bound of part (B) and the determinant formula for
`Wₙ` together give the limit in part (C). For `a = 8` and `b = 1` a double cover gives the closed
5-braids of part (D).
-/

@[expose] public section

noncomputable section

namespace StableKnotVolume

open Filter Topology

/-- Given Theorem 5.6 of Futer, Kalfagianni and Purcell: for `a, b ≥ 1` and `n ≥ 2` the closure of a
word that spells a conjugate of `(s₁^a s₂^{-b})ⁿ` is hyperbolic with a volume greater than
`4 n v_tet - 276.6`. -/
theorem volume_gt_of_isConj (fkp : FKPThreeBraidVolume) {a b n : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hn : 2 ≤ n) {w : BraidWord 3} (hw : IsConj (braidOf w) ((s1 ^ a * (s2 ^ b)⁻¹) ^ n)) :
    ∃ v : ℝ, HasHypVolume (Compl (closedBraid w)) v ∧ 4 * n * vTet - 276.6 < v := by
  obtain ⟨v, h2, h3, -⟩ := fkp w 0 n (fun _ => a) (fun _ => b) (by omega) (fun _ => ⟨ha, hb⟩)
    (by rwa [zpow_zero, one_mul, altBraid_const])
    (fun ⟨p, q, h⟩ => not_isConj_pow ha hb hn ⟨p, q, hw.symm.trans h⟩)
  exact ⟨v, h2, h3⟩

/-- The same for words `w n` that spell the braids `(s₁^a s₂⁻¹)ⁿ`, for all large `n`. -/
theorem eventually_volume_gt (fkp : FKPThreeBraidVolume) {a : ℕ} (ha : 1 ≤ a) (w : ℕ → BraidWord 3)
    (hw : ∀ n, braidOf (w n) = (s1 ^ a * s2⁻¹) ^ n) :
    ∀ᶠ n : ℕ in atTop, ∃ v : ℝ, HasHypVolume (Compl (closedBraid (w n))) v ∧
      4 * n * vTet - 276.6 < v := by
  filter_upwards [eventually_ge_atTop 2] with n hn
  refine volume_gt_of_isConj fkp ha le_rfl hn ?_
  rw [hw, pow_one s2]

theorem weave_eq (n : ℕ) : braidOf (weave n) = (s1 ^ 1 * s2⁻¹) ^ n := by
  rw [braidOf_weave, pow_one]

/-! ## The determinant of `Wₙ` -/

/-- `det Wₙ = g^{2n} + g^{-2n} - 2` for `n ≥ 1`, where `g` is the golden ratio. -/
theorem linkDet_weave {n : ℕ} (hn : 1 ≤ n) :
    (linkDet (weave n) : ℝ) = (Real.goldenRatio ^ 2) ^ n + ((Real.goldenRatio ^ 2) ^ n)⁻¹ - 2 := by
  have h1 : ((matR * matL) ^ n).1.trace = ((matL * matR) ^ n).1.trace := by
    refine trace_eq_of_isConj (isConj_iff.mpr ⟨matL, ?_⟩)
    rw [← conj_pow]; congr 1; group
  have h2 : (linkDet (weave n) : ℤ) = |2 - ((matL * matR) ^ n).1.trace| := by
    rw [linkDet_three, braidOf_weave, map_pow, map_mul, map_inv, monodromy_s1, monodromy_s2,
      inv_inv, h1]
  have h3 := three_le_trace_LR_pow hn
  rw [abs_of_nonpos (by omega)] at h2
  have h4 : ((linkDet (weave n) : ℤ) : ℝ) = -(2 - (((matL * matR) ^ n).1.trace : ℝ)) := by
    exact_mod_cast h2
  rw [Int.cast_natCast] at h4
  rw [h4, trace_LR_pow]; ring

theorem one_lt_goldenRatio_pow {n : ℕ} (hn : 1 ≤ n) : 1 < (Real.goldenRatio ^ 2) ^ n :=
  one_lt_pow₀ (one_lt_pow₀ Real.one_lt_goldenRatio two_ne_zero) (by omega)

theorem log_goldenRatio_pow (n : ℕ) :
    Real.log ((Real.goldenRatio ^ 2) ^ n) = 2 * n * Real.log Real.goldenRatio := by
  rw [Real.log_pow, Real.log_pow]; push_cast; ring

/-- `arsinh (√(det Wₙ) / 2) = n log g` for `n ≥ 1`. -/
theorem arsinh_weave {n : ℕ} (hn : 1 ≤ n) :
    Real.arsinh (√(linkDet (weave n)) / 2) = n * Real.log Real.goldenRatio := by
  rw [arsinh_sqrt_half (one_lt_goldenRatio_pow hn) (linkDet_weave hn), log_goldenRatio_pow]; ring

/-- `log (det Wₙ) / n → 2 log g`. -/
theorem tendsto_log_linkDet_weave :
    Tendsto (fun n : ℕ => Real.log (linkDet (weave n)) / n) atTop
      (𝓝 (2 * Real.log Real.goldenRatio)) := by
  set x := Real.goldenRatio ^ 2 with hx
  have hx1 : 1 < x := one_lt_pow₀ Real.one_lt_goldenRatio two_ne_zero
  have h1 : Tendsto (fun n : ℕ => (x ^ n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt hx1)
  have h2 : Tendsto (fun n : ℕ => Real.log ((1 - (x ^ n)⁻¹) ^ 2)) atTop (𝓝 0) := by
    have : Tendsto (fun n : ℕ => (1 - (x ^ n)⁻¹) ^ 2) atTop (𝓝 1) := by
      have := (tendsto_const_nhds (x := (1 : ℝ))).sub h1
      simpa using this.pow 2
    have h := (Real.continuousAt_log one_ne_zero).tendsto.comp this
    rwa [Real.log_one] at h
  have h3 : Tendsto (fun n : ℕ => 2 * Real.log Real.goldenRatio +
      Real.log ((1 - (x ^ n)⁻¹) ^ 2) / n) atTop (𝓝 (2 * Real.log Real.goldenRatio)) := by
    simpa using tendsto_const_nhds.add (h2.div_atTop tendsto_natCast_atTop_atTop)
  refine h3.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have h4 := one_lt_goldenRatio_pow hn
  rw [← hx] at h4
  have h5 : (linkDet (weave n) : ℝ) = x ^ n * (1 - (x ^ n)⁻¹) ^ 2 := by
    rw [linkDet_weave hn, ← hx]
    have : x ^ n ≠ 0 := by positivity
    field_simp
    ring
  have h6 : (1 - (x ^ n)⁻¹) ^ 2 ≠ 0 := by
    have : (x ^ n)⁻¹ < 1 := inv_lt_one_of_one_lt₀ h4
    exact pow_ne_zero _ (by linarith)
  have h7 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  rw [h5, Real.log_mul (by positivity) h6, hx, log_goldenRatio_pow]
  field_simp

/-! ## Part (C) -/

/-- Given Mostow-Prasad rigidity and Theorem 5.6 of Futer, Kalfagianni and Purcell: if
`vol K < 4 c arsinh (√(det K) / 2)` for every hyperbolic closed 3-braid `K`, then
`c₀ ≤ c`. -/
theorem c0_le_of_bound (mp : MostowPrasadRigidity) (fkp : FKPThreeBraidVolume) {c : ℝ}
    (h : ∀ w : BraidWord 3, IsHyperbolic (Compl (closedBraid w)) →
      vol (Compl (closedBraid w)) < 4 * c * Real.arsinh (√(linkDet w) / 2)) : c0 ≤ c := by
  by_contra hc
  rw [not_le] at hc
  have hg := log_goldenRatio_pos
  have h1 : 0 < 4 * (c0 - c) * Real.log Real.goldenRatio := by
    have : 0 < c0 - c := by linarith
    positivity
  obtain ⟨n, ⟨v, hv, h2⟩, hn, h3⟩ := ((eventually_volume_gt fkp le_rfl weave weave_eq).and
    ((eventually_ge_atTop 1).and
      ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop
        (276.6 / (4 * (c0 - c) * Real.log Real.goldenRatio))))).exists
  have h4 := h (weave n) ⟨v, hv⟩
  rw [vol_eq mp hv, arsinh_weave hn] at h4
  rw [div_lt_iff₀ h1] at h3
  have h5 := c0_mul_log_goldenRatio
  rw [← h5] at h2
  nlinarith

/-- Given Theorem 5.6 of Futer, Kalfagianni and Purcell, `Wₙ` is hyperbolic for all large `n`. -/
theorem eventually_isHyperbolic_weave (fkp : FKPThreeBraidVolume) :
    ∀ᶠ n in atTop, IsHyperbolic (Compl (closedBraid (weave n))) :=
  (eventually_volume_gt fkp le_rfl weave weave_eq).mono fun _ ⟨v, hv, _⟩ => ⟨v, hv⟩

/-- Given Mostow-Prasad rigidity and Theorem 5.6 of Futer, Kalfagianni and Purcell: if
`vol K < 4 c₀ arsinh (√(det K) / 2)` for every hyperbolic closed 3-braid `K`, then
`vol Wₙ / log (det Wₙ)` tends to `2 c₀`. -/
theorem tendsto_volume_weave (mp : MostowPrasadRigidity) (fkp : FKPThreeBraidVolume)
    (h : ∀ w : BraidWord 3, IsHyperbolic (Compl (closedBraid w)) →
      vol (Compl (closedBraid w)) < 4 * c0 * Real.arsinh (√(linkDet w) / 2)) :
    Tendsto (fun n => vol (Compl (closedBraid (weave n))) / Real.log (linkDet (weave n)))
      atTop (𝓝 (2 * c0)) := by
  have hg := log_goldenRatio_pos
  have hc := c0_mul_log_goldenRatio
  have h1 : Tendsto (fun n : ℕ => vol (Compl (closedBraid (weave n))) / n) atTop
      (𝓝 (4 * vTet)) := by
    have h2 : Tendsto (fun n : ℕ => 4 * vTet - 276.6 / (n : ℝ)) atTop (𝓝 (4 * vTet)) := by
      simpa using tendsto_const_nhds.sub
        (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)) (a := 276.6))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h2 tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_volume_gt fkp le_rfl weave weave_eq, eventually_ge_atTop 1]
        with n ⟨v, hv, h3⟩ hn
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      rw [vol_eq mp hv, le_div_iff₀ hn', sub_mul, div_mul_cancel₀ _ hn'.ne']
      linarith
    · filter_upwards [eventually_isHyperbolic_weave fkp, eventually_ge_atTop 1] with n h3 hn
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      have h4 := h (weave n) h3
      rw [arsinh_weave hn] at h4
      rw [div_le_iff₀ hn', ← hc]
      linarith
  have h2 := h1.div tendsto_log_linkDet_weave (by positivity)
  have h3 : 4 * vTet / (2 * Real.log Real.goldenRatio) = 2 * c0 := by
    rw [← hc]; field_simp; ring
  rw [h3] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  exact div_div_div_cancel_right₀ hn' _ _

/-! ## Part (D) -/

/-- Given Mostow-Prasad rigidity and Theorem 5.6 of Futer, Kalfagianni and Purcell, there are
hyperbolic closed 5-braids of determinant `0` whose volumes tend to infinity. -/
theorem exists_five_braids (mp : MostowPrasadRigidity) (fkp : FKPThreeBraidVolume) :
    ∃ w : ℕ → BraidWord 5,
      (∀ N, IsHyperbolic (Compl (closedBraid (w N))) ∧ linkDet (w N) = 0) ∧
      Tendsto (fun N => vol (Compl (closedBraid (w N)))) atTop atTop := by
  obtain ⟨n₀, h⟩ := eventually_atTop.mp
    ((eventually_volume_gt fkp (by norm_num) threeWord braidOf_threeWord).and
      (eventually_ge_atTop 1))
  have key : ∀ N, ∃ v, HasHypVolume (Compl (closedBraid (fiveWord (N + n₀)))) v ∧
      8 * vTet * N - 553.2 ≤ v := by
    intro N
    obtain ⟨⟨v, hv, h1⟩, h2⟩ := h (N + n₀) (by omega)
    refine ⟨2 * v, fiveWord_volume _ h2 hv, ?_⟩
    have : 0 ≤ vTet * n₀ := mul_nonneg vTet_pos'.le (Nat.cast_nonneg _)
    push_cast at h1
    nlinarith
  refine ⟨fun N => fiveWord (N + n₀), fun N => ⟨?_, linkDet_five _⟩, ?_⟩
  · obtain ⟨v, hv, -⟩ := key N
    exact ⟨v, hv⟩
  · refine tendsto_atTop_mono (f := fun N : ℕ => 8 * vTet * N - 553.2) (fun N => ?_) ?_
    · obtain ⟨v, hv, h1⟩ := key N
      rw [vol_eq mp hv]; exact h1
    · have h8 : 0 < 8 * vTet := by have := vTet_pos'; positivity
      exact tendsto_atTop_add_const_right _ _
        ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop h8)

end StableKnotVolume
