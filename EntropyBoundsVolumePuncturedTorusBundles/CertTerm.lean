/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EntropyBoundsVolumePuncturedTorusBundles.CertCheck

/-!
# Soundness of the test of one term

If `okTerm a b c v p` succeeds, then `π * v` bounds the function `F` of the written proof at the
arguments with the logarithms `a, b, c`, in the units and with the offsets of the checker.
-/

@[expose] public section

namespace StableKnotVolume

open Real

/-- The logarithm `n / 10 ^ 7` with the offset `2 ^ 25`. -/
noncomputable def lw (n : ℕ) : ℝ := ((n : ℝ) - 2 ^ 25) / 10 ^ 7

/-- The number with the logarithm `n / 10 ^ 7` with the offset `2 ^ 24`. -/
noncomputable def wt (n : ℕ) : ℝ := exp (((n : ℝ) - 2 ^ 24) / 10 ^ 7)

/-- The weight `wt n` is positive. -/
theorem wt_pos (n : ℕ) : 0 < wt n := exp_pos _

/-- The square of a weight, with its logarithm in the offset `2 ^ 25`. -/
theorem wt_sq (n : ℕ) : wt n ^ 2 = exp (lw (2 * n)) := by
  rw [wt, ← exp_nat_mul, lw]; congr 1; push_cast; ring

/-- The product of two weights, with its logarithm in the offset `2 ^ 25`. -/
theorem wt_mul (m n : ℕ) : wt m * wt n = exp (lw (m + n)) := by
  rw [wt, wt, ← exp_add, lw]; congr 1; push_cast; ring

/-! ## Interpolation of the tangent inequality -/

private noncomputable def S (n : ℕ) : ℝ := ((sg n : ℝ) - 3 * 2 ^ 26) / 10 ^ 7

private noncomputable def Γ (n : ℕ) : ℝ := ((gm n : ℝ) - 2 ^ 26) / 10 ^ 7

private theorem grid_tangent {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (h : x + y + z = π)
    {k l m : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) (hm : 1 ≤ m) (hs : k + l + m = 256) :
    lob x + lob y + lob z + (x * S k + y * S l + z * S m) ≤ π * (Γ k + Γ l + Γ m) := by
  have hpi := pi_pos
  have p : ∀ n : ℕ, 1 ≤ n → 0 < π * ((n : ℝ) / 256) := fun n hn => by
    have : (0 : ℝ) < n := Nat.cast_pos.2 hn
    positivity
  have e : π * ((k : ℝ) / 256) + π * ((l : ℝ) / 256) + π * ((m : ℝ) / 256) = π := by
    have : (k : ℝ) + l + m = 256 := by exact_mod_cast hs
    linear_combination π / 256 * this
  have t := lob_tangent hx hy hz h (p k hk) (p l hl) (p m hm) e
  obtain ⟨a1, b1⟩ := grid_spec hk (by omega)
  obtain ⟨a2, b2⟩ := grid_spec hl (by omega)
  obtain ⟨a3, b3⟩ := grid_spec hm (by omega)
  have c1 := mul_le_mul_of_nonneg_left a1 hx.le
  have c2 := mul_le_mul_of_nonneg_left a2 hy.le
  have c3 := mul_le_mul_of_nonneg_left a3 hz.le
  unfold S Γ
  linarith

private theorem interpolated_tangent {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (h : x + y + z = π) {k l m f g e : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) (hm : 1 ≤ m)
    (hf : f < 4096) (hg : g < 4096) (he : e < 4096) (h0 : 1 ≤ f + g + e)
    (hs : 4096 * (k + l + m) + (f + g + e) = 1048576) :
    4096 * (lob x + lob y + lob z) +
      (x * ((4096 - f) * S k + f * S (k + 1)) + y * ((4096 - g) * S l + g * S (l + 1)) +
        z * ((4096 - e) * S m + e * S (m + 1))) ≤
      π * (((4096 - f) * Γ k + f * Γ (k + 1)) + ((4096 - g) * Γ l + g * Γ (l + 1)) +
        ((4096 - e) * Γ m + e * Γ (m + 1))) := by
  have hc : f + g + e = 4096 ∨ f + g + e = 8192 := by omega
  rcases hc with hc | hc
  · have t1 := grid_tangent hx hy hz h (k := k + 1) (l := l) (m := m) (by omega) hl hm (by omega)
    have t2 := grid_tangent hx hy hz h (k := k) (l := l + 1) (m := m) hk (by omega) hm (by omega)
    have t3 := grid_tangent hx hy hz h (k := k) (l := l) (m := m + 1) hk hl (by omega) (by omega)
    have r1 := mul_le_mul_of_nonneg_left t1 (Nat.cast_nonneg (α := ℝ) f)
    have r2 := mul_le_mul_of_nonneg_left t2 (Nat.cast_nonneg (α := ℝ) g)
    have r3 := mul_le_mul_of_nonneg_left t3 (Nat.cast_nonneg (α := ℝ) e)
    have he : (e : ℝ) = 4096 - f - g := by
      have : (f : ℝ) + g + e = 4096 := by exact_mod_cast hc
      linarith
    rw [he] at r3 ⊢
    linarith
  · have t1 := grid_tangent hx hy hz h (k := k) (l := l + 1) (m := m + 1) hk (by omega) (by omega)
      (by omega)
    have t2 := grid_tangent hx hy hz h (k := k + 1) (l := l) (m := m + 1) (by omega) hl (by omega)
      (by omega)
    have t3 := grid_tangent hx hy hz h (k := k + 1) (l := l + 1) (m := m) (by omega) (by omega) hm
      (by omega)
    have c : ∀ n : ℕ, n < 4096 → (0 : ℝ) ≤ 4096 - n := fun n hn => by
      have : (n : ℝ) < 4096 := by exact_mod_cast hn
      linarith
    have r1 := mul_le_mul_of_nonneg_left t1 (c f hf)
    have r2 := mul_le_mul_of_nonneg_left t2 (c g hg)
    have r3 := mul_le_mul_of_nonneg_left t3 (c e he)
    have he : (e : ℝ) = 8192 - f - g := by
      have : (f : ℝ) + g + e = 8192 := by exact_mod_cast hc
      linarith
    rw [he] at r3 ⊢
    linarith

private theorem itp_cast (N t : ℕ) : (itp N t : ℝ) =
    (4096 - (t % 4096 : ℕ)) * get28 N (t / 4096) + (t % 4096 : ℕ) * get28 N (t / 4096 + 1) := by
  have h : t % 4096 ≤ 4096 := (Nat.mod_lt _ (by norm_num)).le
  have : itp N t = (4096 - t % 4096) * get28 N (t / 4096) +
    t % 4096 * get28 N (t / 4096 + 1) := rfl
  rw [this, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h]; norm_num

/-! ## The two cases of the test -/

private theorem tetBound_rotate {A B C : ℝ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) :
    tetBound A B C ≤ tetBound C A B := by
  refine tetBound_le fun a b c ha hb hc h => ?_
  have := energy_le_tetBound (A := C) (B := A) (C := B) hc ha hb (by linarith) hC hA hB
  unfold energy at this ⊢
  linarith

private theorem okTriangle_sound {a b c v t₁ t₂ : ℕ} (h : okTriangle a b c v t₁ t₂ = true) :
    tetBound (exp (lw a)) (exp (lw b)) (exp (lw c)) ≤ π * lw v := by
  simp only [okTriangle, okPoint, Bool.and_eq_true, Nat.ble_eq, Nat.add_eq, Nat.sub_eq,
    Nat.mul_eq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  have hs : t₁ + t₂ + (1048576 - (t₁ + t₂)) = 1048576 := by omega
  have h3' : 4096 ≤ 1048576 - (t₁ + t₂) := by omega
  generalize 1048576 - (t₁ + t₂) = t₃ at *
  change 1 ≤ t₁ % 4096 + t₂ % 4096 + t₃ % 4096 at h4
  refine tetBound_le fun x y z hx hy hz hxyz => ?_
  have key := interpolated_tangent hx hy hz hxyz (k := t₁ / 4096) (l := t₂ / 4096) (m := t₃ / 4096)
    (f := t₁ % 4096) (g := t₂ % 4096) (e := t₃ % 4096) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) h4 (by omega)
  have h5' : (a : ℝ) * 4096 + (itp tabGam t₁ + itp tabGam t₂ + itp tabGam t₃) ≤
    v * 4096 + itp tabSig t₁ := by exact_mod_cast h5
  have h6' : (b : ℝ) * 4096 + (itp tabGam t₁ + itp tabGam t₂ + itp tabGam t₃) ≤
    v * 4096 + itp tabSig t₂ := by exact_mod_cast h6
  have h7' : (c : ℝ) * 4096 + (itp tabGam t₁ + itp tabGam t₂ + itp tabGam t₃) ≤
    v * 4096 + itp tabSig t₃ := by exact_mod_cast h7
  have eΓ : ∀ t : ℕ, (4096 - ((t % 4096 : ℕ) : ℝ)) * Γ (t / 4096) +
      ((t % 4096 : ℕ) : ℝ) * Γ (t / 4096 + 1) = ((itp tabGam t : ℝ) - 4096 * 2 ^ 26) / 10 ^ 7 := by
    intro t; rw [itp_cast, Γ, Γ, gm, gm]; ring
  have eS : ∀ t : ℕ, (4096 - ((t % 4096 : ℕ) : ℝ)) * S (t / 4096) +
      ((t % 4096 : ℕ) : ℝ) * S (t / 4096 + 1) =
        ((itp tabSig t : ℝ) - 4096 * (3 * 2 ^ 26)) / 10 ^ 7 := by
    intro t; rw [itp_cast, S, S, sg, sg]; ring
  rw [eΓ, eΓ, eΓ, eS, eS, eS] at key
  simp only [energy, log_exp]
  generalize (itp tabGam t₁ : ℝ) = g₁ at *
  generalize (itp tabGam t₂ : ℝ) = g₂ at *
  generalize (itp tabGam t₃ : ℝ) = g₃ at *
  generalize (itp tabSig t₁ : ℝ) = s₁ at *
  generalize (itp tabSig t₂ : ℝ) = s₂ at *
  generalize (itp tabSig t₃ : ℝ) = s₃ at *
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = 4096 * lw v - ((g₁ - 4096 * 2 ^ 26) / 10 ^ 7 +
    (g₂ - 4096 * 2 ^ 26) / 10 ^ 7 + (g₃ - 4096 * 2 ^ 26) / 10 ^ 7) := ⟨_, rfl⟩
  have a1 : 4096 * lw a ≤ G + (s₁ - 4096 * (3 * 2 ^ 26)) / 10 ^ 7 := by
    rw [hG, lw, lw]; linarith
  have a2 : 4096 * lw b ≤ G + (s₂ - 4096 * (3 * 2 ^ 26)) / 10 ^ 7 := by
    rw [hG, lw, lw]; linarith
  have a3 : 4096 * lw c ≤ G + (s₃ - 4096 * (3 * 2 ^ 26)) / 10 ^ 7 := by
    rw [hG, lw, lw]; linarith
  have b1 := mul_le_mul_of_nonneg_left a1 hx.le
  have b2 := mul_le_mul_of_nonneg_left a2 hy.le
  have b3 := mul_le_mul_of_nonneg_left a3 hz.le
  have e : π * G = x * G + y * G + z * G := by rw [← hxyz]; ring
  have e' : π * G = π * (4096 * lw v) - π * ((g₁ - 4096 * 2 ^ 26) / 10 ^ 7 +
    (g₂ - 4096 * 2 ^ 26) / 10 ^ 7 + (g₃ - 4096 * 2 ^ 26) / 10 ^ 7) := by rw [hG]; ring
  linarith

/-- If `okTerm` succeeds, then `π * lw v` is at least `tetBound` at the arguments with the
logarithms `lw a`, `lw b` and `lw c`. -/
theorem okTerm_sound {a b c v p : ℕ} (h : okTerm a b c v p = true) :
    tetBound (exp (lw a)) (exp (lw b)) (exp (lw c)) ≤ π * lw v := by
  rw [okTerm] at h
  cases hp : Nat.beq p 0 with
  | false => rw [hp, Bool.cond_false] at h; exact okTriangle_sound h
  | true =>
    rw [hp, Bool.cond_true] at h
    simp only [Bool.and_eq_true, Nat.ble_eq, Nat.add_eq] at h
    obtain ⟨h1, h2, h3⟩ := h
    have half : ∀ n : ℕ, n + 6931473 ≤ c → exp (lw n) ≤ exp (lw c) / 2 := by
      intro n hn
      rw [le_div_iff₀ (by norm_num)]
      calc exp (lw n) * 2 = exp (lw n + log 2) := by rw [exp_add, exp_log (by norm_num)]
        _ ≤ exp (lw c) := by
          apply exp_le_exp.2
          have : (n : ℝ) + 6931473 ≤ c := by exact_mod_cast hn
          have := log_two_lt_d9
          unfold lw; norm_num at this ⊢; linarith
    refine (tetBound_rotate (exp_pos _) (exp_pos _) (exp_pos _)).trans ?_
    rw [tetBound_flat (exp_pos _) (exp_pos _) (by linarith [half a h1, half b h2]), log_exp]
    have : (c : ℝ) ≤ v := by exact_mod_cast h3
    have := pi_pos
    unfold lw; gcongr

/-- `okTerm_sound` for the products of weights that occur in the volume bound. -/
theorem okTerm_wt {a b c d v p : ℕ} (h : okTerm (2 * a) (2 * b) (c + d) v p = true) :
    tetBound (wt a ^ 2) (wt b ^ 2) (wt c * wt d) ≤ π * lw v := by
  rw [wt_sq, wt_sq, wt_mul]; exact okTerm_sound h

end StableKnotVolume
