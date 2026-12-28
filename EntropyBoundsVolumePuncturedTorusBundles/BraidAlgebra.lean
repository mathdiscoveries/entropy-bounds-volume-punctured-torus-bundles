/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EntropyBoundsVolumePuncturedTorusBundles.Common
public import Mathlib.Algebra.Group.Conj
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# The 3-strand braid group and its monodromy

The monodromy matrices of generic braids, the braids that the words of the main theorems spell, and
the powers of `s₁^a s₂^{-b}`: for `a, b ≥ 1` no power with an exponent `n ≥ 2` is conjugate to a
braid `s₁^p s₂^q`.
-/

@[expose] public section

namespace StableKnotVolume

/-! ## Words and their braids -/

/-- The braid of a concatenation of two words is the product of their braids. -/
theorem braidOf_append {n : ℕ} (v w : BraidWord n) : braidOf (v ++ w) = braidOf v * braidOf w := by
  simp [braidOf]

/-- The braid of the `N`-fold repetition of a word is the `N`-th power of its braid. -/
theorem braidOf_replicate {n : ℕ} (w : BraidWord n) (N : ℕ) :
    braidOf (List.replicate N w).flatten = braidOf w ^ N := by
  induction N with
  | zero => simp [braidOf]
  | succ N ih => rw [List.replicate_succ, List.flatten_cons, braidOf_append, ih, pow_succ']

/-- The word `weave n` spells the braid `(s₁ s₂⁻¹)ⁿ`. -/
theorem braidOf_weave (n : ℕ) : braidOf (weave n) = (s1 * s2⁻¹) ^ n := by
  rw [weave, braidOf_replicate]
  simp [braidOf, s1, s2]

/-- The word `threeWord n` spells the braid `(s₁⁸ s₂⁻¹)ⁿ`. -/
theorem braidOf_threeWord (n : ℕ) : braidOf (threeWord n) = (s1 ^ 8 * s2⁻¹) ^ n := by
  rw [threeWord, braidOf_replicate, braidOf_append]
  simp [braidOf, s1, s2, pow_succ, mul_assoc]

/-- The alternating braid with all `pᵢ = a` and all `qᵢ = b` is `(s₁^a s₂^{-b})ⁿ`. -/
theorem altBraid_const (a b n : ℕ) :
    altBraid (k := n) (fun _ => a) (fun _ => b) = (s1 ^ a * (s2 ^ b)⁻¹) ^ n := by
  simp [altBraid, List.ofFn_const, List.prod_replicate]

/-- The monodromy of `D^m s₁^{p₁} s₂^{-q₁} ⋯ s₁^{p_k} s₂^{-q_k}` is
`(-1)^m R^{p₁} L^{q₁} ⋯ R^{p_k} L^{q_k}`. -/
theorem monodromy_generic (m : ℤ) {k : ℕ} (p q : Fin k → ℕ) :
    monodromy (fullTwist ^ m * altBraid p q) =
      (-1) ^ m * (List.ofFn fun i => matR ^ p i * matL ^ q i).prod := by
  rw [map_mul, map_zpow, monodromy_fullTwist, altBraid, map_list_prod, List.map_ofFn]
  congr 3
  ext1 i
  simp only [Function.comp, map_mul, map_inv, map_pow, monodromy_s1, monodromy_s2, inv_pow, inv_inv]

/-! ## Powers of `s₁^a s₂^{-b}` -/

private lemma matR_pow (n : ℕ) : (matR ^ n).1 = !![1, (n : ℤ); 0, 1] := by
  induction n with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
  | succ n ih =>
    rw [pow_succ, Matrix.SpecialLinearGroup.coe_mul, ih]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [matR, Matrix.mul_apply, Fin.sum_univ_two, add_comm]

private lemma matL_pow (n : ℕ) : (matL ^ n).1 = !![1, 0; (n : ℤ), 1] := by
  induction n with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
  | succ n ih =>
    rw [pow_succ, Matrix.SpecialLinearGroup.coe_mul, ih]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [matL, Matrix.mul_apply, Fin.sum_univ_two]

private lemma matR_zpow (n : ℤ) : (matR ^ n).1 = !![1, n; 0, 1] := by
  obtain ⟨k, rfl | rfl⟩ := n.eq_nat_or_neg
  · rw [zpow_natCast, matR_pow]
  · rw [zpow_neg, zpow_natCast, Matrix.SpecialLinearGroup.coe_inv, matR_pow,
      Matrix.adjugate_fin_two_of, neg_zero]

private lemma matL_zpow (n : ℤ) : (matL ^ n).1 = !![1, 0; n, 1] := by
  obtain ⟨k, rfl | rfl⟩ := n.eq_nat_or_neg
  · rw [zpow_natCast, matL_pow]
  · rw [zpow_neg, zpow_natCast, Matrix.SpecialLinearGroup.coe_inv, matL_pow,
      Matrix.adjugate_fin_two_of, neg_zero]

/-- The powers `Aⁿ` with `n ≥ 2` of the matrix `A = [[1 + a b, a], [b, 1]]` are integer combinations
`u A - v` with `u² - (a b + 2) u v + v² = 1` and `1 ≤ u`, and their trace `(a b + 2) u - 2 v` is at
least `(a b + 2)² - 2`, the trace of `A²`. -/
private lemma pow_eq_comb (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (n : ℕ) :
    ∃ u v : ℤ, ((matR ^ a * matL ^ b) ^ (n + 2)).1 =
        u • (matR ^ a * matL ^ b).1 - v • (1 : Matrix (Fin 2) (Fin 2) ℤ) ∧
      u ^ 2 - (a * b + 2) * u * v + v ^ 2 = 1 ∧ v + 1 ≤ u ∧ 1 ≤ u ∧
      ((a : ℤ) * b + 2) ^ 2 - 2 ≤ (a * b + 2) * u - 2 * v := by
  have ht : (1 : ℤ) ≤ a * b := by exact_mod_cast Nat.mul_pos ha hb
  have hA : (matR ^ a * matL ^ b).1 = !![1 + (a : ℤ) * b, (a : ℤ); (b : ℤ), 1] := by
    rw [Matrix.SpecialLinearGroup.coe_mul, matR_pow, matL_pow]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  induction n with
  | zero =>
    refine ⟨a * b + 2, 1, ?_, by ring, by linarith, by linarith, by linarith⟩
    rw [zero_add, pow_two, Matrix.SpecialLinearGroup.coe_mul, hA]
    ext i j
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul]
    fin_cases i <;> fin_cases j <;> simp <;> ring
  | succ n ih =>
    obtain ⟨u, v, h1, h2, h3, h4, h5⟩ := ih
    have h6 : 0 ≤ (a : ℤ) * b * u := by positivity
    have h7 : 0 ≤ (a : ℤ) * b * (u * (a * b + 3) - v) :=
      mul_nonneg (by linarith) (by nlinarith)
    refine ⟨(a * b + 2) * u - v, u, ?_, by linear_combination h2, by nlinarith, by nlinarith, ?_⟩
    · rw [show n + 1 + 2 = n + 2 + 1 by ring, pow_succ, Matrix.SpecialLinearGroup.coe_mul, h1, hA]
      ext i j
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul]
      fin_cases i <;> fin_cases j <;> simp <;> ring
    · linarith [show (a * b + 2) * ((a * b + 2) * u - v) - 2 * u - ((a * b + 2) * u - 2 * v) =
        (a : ℤ) * b * (u * (a * b + 3) - v) by ring]

/-- For `a, b ≥ 1` and `n ≥ 2` the braid `(s₁^a s₂^{-b})ⁿ` is not conjugate to a braid `s₁^p s₂^q`
with integers `p, q`. -/
theorem not_isConj_pow {a b n : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hn : 2 ≤ n) :
    ¬∃ p q : ℤ, IsConj ((s1 ^ a * (s2 ^ b)⁻¹) ^ n) (s1 ^ p * s2 ^ q) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rintro ⟨p, q, h⟩
  have h1 := monodromy.map_isConj h
  simp only [map_mul, map_pow, map_inv, map_zpow, monodromy_s1, monodromy_s2, inv_pow, inv_inv,
    inv_zpow'] at h1
  obtain ⟨c, hc⟩ := isConj_iff.mp h1
  obtain ⟨u, v, e, h2, h3, hu, h4⟩ := pow_eq_comb a b ha hb n
  have ht' : (1 : ℤ) ≤ a * b := by exact_mod_cast Nat.mul_pos ha hb
  set C := c * (matR ^ a * matL ^ b) * c⁻¹ with hC
  have hcc : c.1 * c⁻¹.1 = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
  have h5 : (matR ^ p * matL ^ (-q)).1 = u • C.1 - v • (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
    have hC' : C.1 = c.1 * (matR ^ a * matL ^ b).1 * c⁻¹.1 := by
      rw [hC, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
    rw [← hc, hC', Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, e]
    simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, hcc]
  have ht : C.1 0 0 + C.1 1 1 = a * b + 2 := by
    rw [← Matrix.trace_fin_two, hC, Matrix.SpecialLinearGroup.coe_mul, Matrix.trace_mul_comm,
      ← Matrix.SpecialLinearGroup.coe_mul, ← mul_assoc, inv_mul_cancel, one_mul,
      Matrix.SpecialLinearGroup.coe_mul, matR_pow, matL_pow, Matrix.trace_fin_two]
    simp [Matrix.mul_apply, Fin.sum_univ_two]
    ring
  rw [Matrix.SpecialLinearGroup.coe_mul, matR_zpow, matL_zpow] at h5
  have e00 := congrFun (congrFun h5 0) 0
  have e01 := congrFun (congrFun h5 0) 1
  have e10 := congrFun (congrFun h5 1) 0
  have e11 := congrFun (congrFun h5 1) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul] at e00 e01 e10 e11
  simp at e00 e01 e10 e11
  set z := C.1 0 1 * C.1 1 0
  set τ := ((a : ℤ) * b + 2) * u - 2 * v with hτ
  have h6 : u ^ 2 * z = τ - 2 := by
    have : p * q = -(u ^ 2 * z) := by linear_combination (-p) * e10 - u * C.1 1 0 * e01
    linear_combination u * ht + e00 + e11 + this
  have h7 : u ^ 2 * (z * (τ + 2)) = u ^ 2 * (((a : ℤ) * b + 2) ^ 2 - 4) := by
    linear_combination (τ + 2) * h6 + 4 * h2
  have h8 := mul_left_cancel₀ (by positivity) h7
  have hτ2 : 0 < τ + 2 := by nlinarith
  have hz : 1 ≤ z := by
    by_contra hz
    nlinarith
  nlinarith

end StableKnotVolume
