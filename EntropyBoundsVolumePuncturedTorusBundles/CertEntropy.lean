/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module


public import EntropyBoundsVolumePuncturedTorusBundles.CertCheck
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Soundness of the entropy term

The interval of `1 / t` for `t` in `TailRange`, and a lower bound of the argument of the logarithm.
-/

@[expose] public section

namespace StableKnotVolume

open Real

/-! ## Interpolation of the logarithm -/

/-- The interpolated table bounds `log (q / 1024)` from below. -/
theorem itpLog_le {q : ℕ} (h : okLogArg q = true) :
    (itpLog q : ℝ) / 1024 / 10 ^ 7 ≤ log ((q : ℝ) / 1024) := by
  simp only [okLogArg, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨h1, h2⟩ := h
  change q / 1024 ≤ 898 at h2
  have hf : q % 1024 < 1024 := Nat.mod_lt _ (by norm_num)
  have hq : (q : ℝ) = 1024 * (q / 1024 : ℕ) + (q % 1024 : ℕ) := by
    exact_mod_cast (Nat.div_add_mod q 1024).symm
  have e : (itpLog q : ℝ) = (1024 - (q % 1024 : ℕ)) * lg (q / 1024) +
      (q % 1024 : ℕ) * lg (q / 1024 + 1) := by
    have : itpLog q = (1024 - q % 1024) * lg (q / 1024) + q % 1024 * lg (q / 1024 + 1) := rfl
    rw [this, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hf.le]; norm_num
  have h3 : 1 ≤ q / 1024 := by omega
  have l1 := (lg_spec h3 (by omega)).1
  have l2 := (lg_spec (n := q / 1024 + 1) (by omega) (by omega)).1
  rw [e, hq]
  generalize q / 1024 = i at *
  have hf' : ((q % 1024 : ℕ) : ℝ) ≤ 1024 := by exact_mod_cast hf.le
  have f0 : (0 : ℝ) ≤ (q % 1024 : ℕ) := Nat.cast_nonneg _
  generalize ((q % 1024 : ℕ) : ℝ) = f at *
  have hi : (0 : ℝ) < i := by exact_mod_cast h3
  have hi' : (0 : ℝ) < ((i + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos i
  have w1 : 0 ≤ 1 - f / 1024 := by linarith
  have w2 : 0 ≤ f / 1024 := by positivity
  have c := (strictConcaveOn_log_Ioi.concaveOn).2 hi hi' w1 w2 (by ring)
  simp only [smul_eq_mul] at c
  have e2 : (1 - f / 1024) * (i : ℝ) + f / 1024 * ((i + 1 : ℕ) : ℝ) = (1024 * i + f) / 1024 := by
    push_cast; ring
  rw [e2] at c
  refine le_trans ?_ c
  have m1 := mul_le_mul_of_nonneg_left l1 w1
  have m2 := mul_le_mul_of_nonneg_left l2 w2
  linarith

/-- The interpolated table bounds `log (q / 2 ^ 17)` from below. -/
theorem itpLog_sub_le {q : ℕ} (h : okLogArg q = true) :
    ((itpLog q : ℝ) / 1024 - (lg 128 + 2)) / 10 ^ 7 ≤ log ((q : ℝ) / 131072) := by
  have a := itpLog_le h
  have b := (lg_spec (n := 128) (by norm_num) (by norm_num)).2
  have hq : (0 : ℝ) < q := by
    simp only [okLogArg, Bool.and_eq_true, Nat.ble_eq] at h
    have : 0 < q := by omega
    exact_mod_cast this
  have e : log ((q : ℝ) / 131072) = log (q / 1024) - log (128 : ℕ) := by
    rw [← log_div (by positivity) (by norm_num)]; congr 1; push_cast; ring
  rw [e, sub_div]
  linarith

/-! ## The interval of `1 / t` -/

/-- `T` lies in the interval `s`, and the denominators are positive. -/
def Ends.In (s : Ends) (T : ℝ) : Prop :=
  0 < s.b ∧ 0 < s.d ∧ (s.a : ℝ) ≤ T * s.b ∧ T * s.d ≤ s.c

/-- If `T ≥ 0` lies in the interval `s` and `n` has the class `k ≥ 1`, then `1 / (n + T)` lies in
the interval `s.step k`. -/
theorem Ends.In.step {s : Ends} {T : ℝ} (h : s.In T) (hT : 0 ≤ T) {n k : ℕ} (hn : min n 6 = k)
    (hk : 1 ≤ k) : (s.step k).In (1 / (n + T)) := by
  obtain ⟨hb, hd, h1, h2⟩ := h
  have hn1 : 1 ≤ n := by omega
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hp : (0 : ℝ) < n + T := by linarith
  have hkn : (k : ℝ) ≤ n := by exact_mod_cast (show k ≤ n by omega)
  have up : 1 / (n + T) * ((k * s.b + s.a : ℕ) : ℝ) ≤ s.b := by
    rw [one_div_mul_eq_div, div_le_iff₀ hp]
    push_cast
    have := mul_le_mul_of_nonneg_right hkn (Nat.cast_nonneg (α := ℝ) s.b)
    linarith
  have dpos : 0 < k * s.b + s.a := Nat.add_pos_left (Nat.mul_pos hk hb) _
  by_cases h6 : k = 6
  · subst h6
    refine ⟨Nat.one_pos, dpos, ?_, up⟩
    change ((0 : ℕ) : ℝ) ≤ 1 / (n + T) * ((1 : ℕ) : ℝ)
    simp; positivity
  · have b : Nat.beq k 6 = false := by rw [← Bool.not_eq_true, Nat.beq_eq]; exact h6
    have e1 : (s.step k).a = s.d := by simp [Ends.step, b]
    have e2 : (s.step k).b = k * s.d + s.c := by simp [Ends.step, b]
    refine ⟨by rw [e2]; exact Nat.add_pos_left (Nat.mul_pos hk hd) _, dpos, ?_, up⟩
    have hkn : k = n := by omega
    rw [e1, e2, one_div_mul_eq_div, le_div_iff₀ hp, hkn]
    push_cast
    linarith

/-- `1 / t` lies in the interval `tailEnds z v u` if `t` satisfies `TailRange z v u`. -/
theorem tailEnds_spec {z v u : ℕ} {t : ℝ} (hz : 1 ≤ z) (hv : 1 ≤ v) (hu : 1 ≤ u)
    (h : TailRange z v u t) : 0 < t ∧ (tailEnds z v u).In (1 / t) := by
  obtain ⟨a, b, c, y, ha, hb, hc, hy, rfl⟩ := h
  have hy0 : 0 < y := by linarith
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a by omega)
  have h0 : (⟨0, 1, 1, 1⟩ : Ends).In (1 / y) := by
    refine ⟨Nat.one_pos, Nat.one_pos, ?_, ?_⟩
    · simp; positivity
    · simp only [Nat.cast_one, mul_one]; rw [div_le_one hy0]; exact hy
  have h1 := h0.step (by positivity) hc hu
  have h2 := h1.step (by positivity) hb hv
  exact ⟨by positivity, h2.step (by positivity) ha hz⟩

/-! ## The slopes -/

/-- `invSlope x / 10 ^ 9 ≤ 1 / (x + 1 / g) ≤ (invSlope x + 1) / 10 ^ 9` for `1 ≤ x ≤ 6`. -/
theorem invSlope_spec {x : ℕ} (h1 : 1 ≤ x) (h2 : x ≤ 6) :
    (invSlope x : ℝ) / 10 ^ 9 ≤ 1 / (x + 1 / goldenRatio) ∧
      1 / (x + 1 / goldenRatio) ≤ ((invSlope x : ℝ) + 1) / 10 ^ 9 := by
  have h5 : (2.23606797749 : ℝ) < √5 := lt_sqrt_of_sq_lt (by norm_num)
  have h5' : √5 < (2.2360679775 : ℝ) := (sqrt_lt' (by norm_num)).2 (by norm_num)
  have e : 1 / goldenRatio = (√5 - 1) / 2 := by
    rw [one_div, inv_goldenRatio, goldenConj]; ring
  rw [e]
  have p : (0 : ℝ) < x + (√5 - 1) / 2 := by
    have : (0 : ℝ) ≤ x := Nat.cast_nonneg x
    linarith
  rw [div_le_div_iff₀ (by norm_num) p, div_le_div_iff₀ p (by norm_num)]
  interval_cases x <;> simp only [invSlope] <;> norm_num at h5 h5' ⊢ <;> constructor <;> linarith

/-! ## The argument of the logarithm -/

private theorem ratio_mul_le (A B C a b : ℕ) :
    ratio A B C a b * (C * b + 1000000000 * a) ≤ (A * b + B * a) * 131072 :=
  Nat.div_mul_le_self _ _

private theorem least_le (a b : ℕ) : least a b ≤ a ∧ least a b ≤ b := by
  unfold least
  cases h : Nat.ble a b with
  | true => exact ⟨le_rfl, Nat.le_of_ble_eq_true h⟩
  | false =>
    rw [← Bool.not_eq_true, Nat.ble_eq] at h
    exact ⟨(not_le.1 h).le, le_rfl⟩

private theorem linear_between {α β T a b c d : ℝ} (hb : 0 < b) (hd : 0 < d) (h1 : a ≤ T * b)
    (h2 : T * d ≤ c) (e1 : 0 ≤ α * b + β * a) (e2 : 0 ≤ α * d + β * c) : 0 ≤ α + β * T := by
  rcases le_total 0 β with hβ | hβ
  · have := mul_le_mul_of_nonneg_left h1 hβ
    exact nonneg_of_mul_nonneg_left (a := α + β * T) (b := b) (by linarith) hb
  · have := mul_le_mul_of_nonpos_left h2 hβ
    exact nonneg_of_mul_nonneg_left (a := α + β * T) (b := d) (by linarith) hd

/-- `entropyArg w x y z v u / 2 ^ 17` is a lower bound of the argument of the logarithm in the
entropy term, for a syllable of length `a ≥ y`. -/
theorem entropyArg_le {w x y z v u a : ℕ} {t : ℝ} (hw : 1 ≤ w ∧ w ≤ 6) (hx : 1 ≤ x ∧ x ≤ 6)
    (hz : 1 ≤ z) (hv : 1 ≤ v) (hu : 1 ≤ u) (hy : y ≤ a) (h : TailRange z v u t) :
    (entropyArg w x y z v u : ℝ) / 131072 ≤
      ((slopeWeight w x * a + 1) * t + slopeWeight w x) / (slopeWeight x y * t + 1) := by
  obtain ⟨t0, hb, hd, h1, h2⟩ := tailEnds_spec hz hv hu h
  set q := entropyArg w x y z v u with hq
  obtain ⟨q1, q2⟩ := least_le (ratioAt w x y (tailEnds z v u).a (tailEnds z v u).b)
    (ratioAt w x y (tailEnds z v u).c (tailEnds z v u).d)
  change q ≤ _ at q1
  change q ≤ _ at q2
  generalize tailEnds z v u = s at *
  have r : ∀ m n : ℕ, q ≤ ratioAt w x y m n →
      (0 : ℝ) ≤ (((x * 1000000000 + invSlope w) * y + 1000000000) * 131072 -
        q * (y * 1000000000 + (invSlope x + 1))) * n +
      ((x * 1000000000 + invSlope w) * 131072 - q * 1000000000) * m := by
    intro m n hm
    have := (Nat.mul_le_mul_right _ hm).trans (ratio_mul_le _ _ _ m n)
    change q * ((y * 1000000000 + (invSlope x + 1)) * n + 1000000000 * m) ≤
      (((x * 1000000000 + invSlope w) * y + 1000000000) * n +
        (x * 1000000000 + invSlope w) * m) * 131072 at this
    have : (q : ℝ) * ((y * 1000000000 + (invSlope x + 1)) * n + 1000000000 * m) ≤
      (((x * 1000000000 + invSlope w) * y + 1000000000) * n +
        (x * 1000000000 + invSlope w) * m) * 131072 := by exact_mod_cast this
    linarith
  have key := linear_between (Nat.cast_pos.2 hb) (Nat.cast_pos.2 hd) h1 h2 (r _ _ q1) (r _ _ q2)
  have s1 := (invSlope_spec hw.1 hw.2).1
  have s2 := (invSlope_spec hx.1 hx.2).2
  have g0 : 0 < 1 / goldenRatio := by have := goldenRatio_pos; positivity
  have p1 : (0 : ℝ) < 1 / (w + 1 / goldenRatio) := by positivity
  have p2 : (0 : ℝ) < 1 / (x + 1 / goldenRatio) := by positivity
  unfold slopeWeight
  generalize 1 / ((w : ℝ) + 1 / goldenRatio) = ρ at *
  generalize 1 / ((x : ℝ) + 1 / goldenRatio) = σ at *
  rw [div_le_div_iff₀ (by norm_num) (by positivity)]
  obtain ⟨T, rfl⟩ : ∃ T : ℝ, t = 1 / T := ⟨1 / t, by field_simp⟩
  have hT : 0 < T := by simpa using t0
  rw [one_div_one_div] at key
  have hy' : (y : ℝ) ≤ a := by exact_mod_cast hy
  have k1 : (q : ℝ) * (y + σ + T) ≤ ((x + ρ) * a + 1 + (x + ρ) * T) * 131072 := by
    have n1 : (q : ℝ) * σ ≤ q * ((invSlope x + 1) / 10 ^ 9) := by gcongr
    have n2 : ((x : ℝ) + invSlope w / 10 ^ 9) * y ≤ (x + ρ) * a := by gcongr
    have n3 : ((x : ℝ) + invSlope w / 10 ^ 9) * T ≤ (x + ρ) * T := by gcongr
    linarith
  have e1 : (q : ℝ) * ((y + σ) * (1 / T) + 1) = q * (y + σ + T) / T := by field_simp
  have e2 : (((x : ℝ) + ρ) * a + 1) * (1 / T) * 131072 + (x + ρ) * 131072 =
      ((x + ρ) * a + 1 + (x + ρ) * T) * 131072 / T := by field_simp
  rw [e1, add_mul, e2]
  gcongr

end StableKnotVolume
