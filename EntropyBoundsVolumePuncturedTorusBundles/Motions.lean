/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EntropyBoundsVolumePuncturedTorusBundles.Defs
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Links that are given by the motion of finitely many points

A motion of `n` points of the plane is cut into `m` pieces. The piece `k` takes the time from `c k`
to `c (k + 1)` and has its own parameter in `[0, 1]`. The file defines the link in the 3-sphere that
such a motion sweeps out. A closed braid is this link if at each time the points of the motion are
the points of the braid.
-/

@[expose] public section

noncomputable section

namespace StableKnotVolume.Motion

/-! ## Radial projection to the 3-sphere -/

/-- The Euclidean length of a point of `ℂ²`. -/
def size (p : ℂ × ℂ) : ℝ := √(‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)

/-- The length of a nonzero point of `ℂ²` is positive. -/
theorem size_pos {p : ℂ × ℂ} (h : p ≠ 0) : 0 < size p := by
  refine Real.sqrt_pos.2 ?_
  by_contra h0
  have h1 := sq_nonneg ‖p.1‖
  have h2 := sq_nonneg ‖p.2‖
  refine h (Prod.ext ?_ ?_)
  · exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linarith))
  · exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linarith))

/-- For `r > 0` the length of `r p` is `r` times the length of `p`. -/
theorem size_smul {r : ℝ} (hr : 0 < r) (p : ℂ × ℂ) : size (r • p) = r * size p := by
  have h : ‖(r • p).1‖ ^ 2 + ‖(r • p).2‖ ^ 2 = r ^ 2 * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) := by
    rw [Prod.smul_fst, Prod.smul_snd, norm_smul, norm_smul, Real.norm_of_nonneg hr.le]; ring
  rw [size, h, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le, size]

/-- A point of the 3-sphere has the length `1`. -/
theorem size_coe (p : S3) : size p.1 = 1 := by rw [size, p.2, Real.sqrt_one]

/-- A point of the 3-sphere is not `0`. -/
theorem coe_ne_zero (p : S3) : p.1 ≠ 0 := by
  intro h
  have := p.2
  rw [h] at this
  simp at this

/-- The radial projection of `ℂ² - 0` to the 3-sphere. Its value at `0` carries no meaning. -/
def toS3 (p : ℂ × ℂ) : S3 :=
  if h : p = 0 then ⟨(1, 0), by simp⟩ else ⟨(size p)⁻¹ • p, by
    have h1 := size_pos h
    have h2 : size p ^ 2 = ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 := Real.sq_sqrt (by positivity)
    rw [Prod.smul_fst, Prod.smul_snd, norm_smul, norm_smul, norm_inv, Real.norm_of_nonneg h1.le]
    field_simp
    exact h2.symm⟩

/-- For `p ≠ 0` the radial projection of `p` is `p` divided by its length. -/
theorem toS3_coe_eq {p : ℂ × ℂ} (h : p ≠ 0) : (toS3 p).1 = (size p)⁻¹ • p := by
  simp only [toS3, h, dite_false]

/-- The radial projection fixes the points of the 3-sphere. -/
theorem toS3_coe (p : S3) : toS3 p.1 = p :=
  Subtype.ext (by rw [toS3_coe_eq (coe_ne_zero p), size_coe, inv_one, one_smul])

/-- For `r > 0` and `p ≠ 0` the points `r p` and `p` have the same radial projection. -/
theorem toS3_smul {r : ℝ} (hr : 0 < r) {p : ℂ × ℂ} (h : p ≠ 0) : toS3 (r • p) = toS3 p :=
  Subtype.ext (by
    rw [toS3_coe_eq h, toS3_coe_eq (smul_ne_zero hr.ne' h), size_smul hr, smul_smul]
    congr 1
    have := size_pos h
    field_simp)

/-- Two nonzero points with the same radial projection differ by a positive real factor. -/
theorem exists_smul_of_toS3_eq {p q : ℂ × ℂ} (hp : p ≠ 0) (hq : q ≠ 0) (h : toS3 p = toS3 q) :
    ∃ r : ℝ, 0 < r ∧ q = r • p := by
  have h1 := congrArg Subtype.val h
  rw [toS3_coe_eq hp, toS3_coe_eq hq] at h1
  have h2 := size_pos hp
  have h3 := size_pos hq
  refine ⟨size q * (size p)⁻¹, by positivity, ?_⟩
  rw [mul_smul, h1, smul_smul, mul_inv_cancel₀ h3.ne', one_smul]

/-- The length is a continuous function. -/
theorem continuous_size : Continuous size := by unfold size; fun_prop

/-- The radial projection of a continuous function without zeros is continuous. -/
theorem continuous_toS3_comp {X : Type*} [TopologicalSpace X] {f : X → ℂ × ℂ} (hf : Continuous f)
    (h : ∀ x, f x ≠ 0) : Continuous fun x => toS3 (f x) := by
  refine Continuous.subtype_mk (f := fun x => (size (f x))⁻¹ • f x)
    (((continuous_size.comp hf).inv₀ fun x => (size_pos (h x)).ne').smul hf)
    (fun x => by rw [← toS3_coe_eq (h x)]; exact (toS3 (f x)).2) |>.congr fun x => ?_
  exact Subtype.ext (toS3_coe_eq (h x)).symm

/-! ## Points of the unit circle -/

/-- The complex number of modulus `1` and argument `2 π t`. -/
def turn (t : ℝ) : ℂ := Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I)

/-- The function `turn` is continuous. -/
theorem continuous_turn : Continuous turn := by unfold turn; fun_prop

/-- The number `turn t` has the modulus `1`. -/
theorem norm_turn (t : ℝ) : ‖turn t‖ = 1 := Complex.norm_exp_ofReal_mul_I _

/-- The number `turn t` is not `0`. -/
theorem turn_ne_zero (t : ℝ) : turn t ≠ 0 := Complex.exp_ne_zero _

/-- The value of `turn` at `0` is `1`. -/
theorem turn_zero : turn 0 = 1 := by simp [turn]

/-- The value of `turn` at `1` is `1`. -/
theorem turn_one : turn 1 = 1 := by
  rw [turn, mul_one]; push_cast; exact Complex.exp_two_pi_mul_I

/-- Two different times in `[0, 1]` with the same value of `turn` are `0` and `1`. -/
theorem turn_eq {t u : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (h : turn t = turn u) : t = u ∨ (t = 0 ∧ u = 1) ∨ (t = 1 ∧ u = 0) := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  have h1 : t = u + n := by
    have h2 : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero]
    have h3 : (t : ℂ) = u + n := by
      refine mul_left_cancel₀ h2 ?_
      push_cast at hn
      linear_combination hn
    exact_mod_cast h3
  have h4 : -1 ≤ n := by
    have : (-1 : ℝ) ≤ n := by linarith [ht.1, hu.2]
    exact_mod_cast this
  have h5 : n ≤ 1 := by
    have : (n : ℝ) ≤ 1 := by linarith [ht.2, hu.1]
    exact_mod_cast this
  obtain rfl | rfl | rfl : n = -1 ∨ n = 0 ∨ n = 1 := by omega
  · refine Or.inr (Or.inl ⟨?_, ?_⟩) <;> push_cast at h1 <;> linarith [ht.1, hu.2]
  · left; simpa using h1
  · refine Or.inr (Or.inr ⟨?_, ?_⟩) <;> push_cast at h1 <;> linarith [ht.2, hu.1]

/-- Every complex number `u` is `|u| turn t` for some `t` in `[0, 1]`. -/
theorem exists_turn (u : ℂ) : ∃ t ∈ Set.Icc (0 : ℝ) 1, u = ‖u‖ * turn t := by
  have hpi := Real.pi_pos
  have h0 := Complex.norm_mul_exp_arg_mul_I u
  have h1 := Complex.neg_pi_lt_arg u
  have h2 := Complex.arg_le_pi u
  rcases le_or_gt 0 u.arg with h | h
  · refine ⟨u.arg / (2 * Real.pi), ⟨by positivity, ?_⟩, ?_⟩
    · rw [div_le_one (by positivity)]; linarith
    · rw [turn, show 2 * Real.pi * (u.arg / (2 * Real.pi)) = u.arg by field_simp]
      exact h0.symm
  · refine ⟨u.arg / (2 * Real.pi) + 1, ⟨?_, ?_⟩, ?_⟩
    · have : -1 ≤ u.arg / (2 * Real.pi) := by rw [le_div_iff₀ (by positivity)]; linarith
      linarith
    · have : u.arg / (2 * Real.pi) ≤ 0 := div_nonpos_of_nonpos_of_nonneg h.le (by positivity)
      linarith
    · rw [turn, show 2 * Real.pi * (u.arg / (2 * Real.pi) + 1) = u.arg + 2 * Real.pi by
        field_simp]
      push_cast
      rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
      exact h0.symm

/-! ## Clocks -/

/-- The time at which the piece `k` has the parameter `τ`. -/
def clockTime (c : ℕ → ℝ) (k : ℕ) (τ : ℝ) : ℝ := c k + τ * (c (k + 1) - c k)

/-- The sequence `c 0 < c 1 < c 2 < ⋯` is strictly increasing on all of `ℕ`, with `c 0 = 0` and
`c m = 1`. The numbers `c 0, …, c m` cut the time `[0, 1]` into `m` pieces. -/
structure IsClock (m : ℕ) (c : ℕ → ℝ) : Prop where
  strictMono : StrictMono c
  zero : c 0 = 0
  one : c m = 1

/-- The piece `k` starts at the time `c k`. -/
theorem clockTime_zero (c : ℕ → ℝ) (k : ℕ) : clockTime c k 0 = c k := by simp [clockTime]

/-- The piece `k` ends at the time `c (k + 1)`. -/
theorem clockTime_one (c : ℕ → ℝ) (k : ℕ) : clockTime c k 1 = c (k + 1) := by simp [clockTime]

/-- The time is a continuous function of the parameter of a piece. -/
theorem continuous_clockTime (c : ℕ → ℝ) (k : ℕ) : Continuous (clockTime c k) := by
  unfold clockTime; fun_prop

namespace IsClock

variable {m : ℕ} {c : ℕ → ℝ} (hc : IsClock m c)
include hc

/-- For a parameter in `[0, 1]` the time lies between the two ends of the piece. -/
theorem mem_piece (k : ℕ) {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    c k ≤ clockTime c k τ ∧ clockTime c k τ ≤ c (k + 1) := by
  have h := hc.strictMono (Nat.lt_succ_self k)
  unfold clockTime
  constructor <;> nlinarith [hτ.1, hτ.2]

/-- For `k < m` and a parameter in `[0, 1]` the time lies in `[0, 1]`. -/
theorem mem_Icc {k : ℕ} (hk : k < m) {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    clockTime c k τ ∈ Set.Icc (0 : ℝ) 1 := by
  have h := hc.mem_piece k hτ
  have h1 := hc.strictMono.monotone (Nat.zero_le k)
  have h2 := hc.strictMono.monotone (Nat.succ_le_of_lt hk)
  rw [hc.zero] at h1
  rw [hc.one] at h2
  exact ⟨h1.trans h.1, h.2.trans h2⟩

/-- The parameter at the end of a piece is `1`. -/
theorem param_eq_one {k : ℕ} {τ : ℝ} (h : clockTime c k τ = c (k + 1)) : τ = 1 := by
  have h1 := sub_pos.2 (hc.strictMono (Nat.lt_succ_self k))
  unfold clockTime at h
  have h2 : (τ - 1) * (c (k + 1) - c k) = 0 := by linear_combination h
  rcases mul_eq_zero.1 h2 with h3 | h3
  · linarith
  · exact absurd h3 h1.ne'

/-- The parameter at the start of a piece is `0`. -/
theorem param_eq_zero {k : ℕ} {τ : ℝ} (h : clockTime c k τ = c k) : τ = 0 := by
  have h1 := sub_pos.2 (hc.strictMono (Nat.lt_succ_self k))
  unfold clockTime at h
  have h2 : τ * (c (k + 1) - c k) = 0 := by linear_combination h
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact h3
  · exact absurd h3 h1.ne'

private theorem glue_of_lt {k l : ℕ} (hk : k < m) {τ ρ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1)
    (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (hkl : k < l) (h : clockTime c k τ = clockTime c l ρ)
    {α : Type*} (F : ℕ → ℝ → α) (h1 : ∀ k < m, F k 1 = F (k + 1) 0) : F k τ = F l ρ := by
  have h2 := hc.mem_piece k hτ
  have h3 := hc.mem_piece l hρ
  have h4 := hc.strictMono.monotone (Nat.succ_le_of_lt hkl)
  have h5 : c (k + 1) = c l := by linarith [h2.2, h3.1]
  obtain rfl := hc.strictMono.injective h5
  rw [hc.param_eq_one (h.trans (le_antisymm (h ▸ h2.2) h3.1)),
    hc.param_eq_zero (le_antisymm (h ▸ h2.2) h3.1), h1 k hk]

private theorem glue_ends {k l : ℕ} (hk : k < m) {τ ρ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1)
    (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (h : clockTime c k τ = 1) (h' : clockTime c l ρ = 0)
    {α : Type*} (F : ℕ → ℝ → α) (h1 : ∀ k < m, F k 1 = F (k + 1) 0) (h2 : F m 0 = F 0 0) :
    F k τ = F l ρ := by
  have h3 := hc.mem_piece k hτ
  have h4 := hc.mem_piece l hρ
  have h5 : c (k + 1) = c m := by
    refine le_antisymm (hc.strictMono.monotone (Nat.succ_le_of_lt hk)) ?_
    rw [hc.one, ← h]; exact h3.2
  have h6 : c l = c 0 := by
    refine le_antisymm ?_ (hc.strictMono.monotone (Nat.zero_le l))
    rw [hc.zero, ← h']; exact h4.1
  obtain rfl := hc.strictMono.injective h5
  obtain rfl := hc.strictMono.injective h6
  rw [hc.param_eq_one (h.trans (hc.one.symm)), hc.param_eq_zero (h'.trans hc.zero.symm), h1 k hk,
    h2]

/-- Two parameters that belong to the same point of the time circle give the same value of every
function that matches at the ends of the pieces. -/
theorem glue {k l : ℕ} (hk : k < m) (hl : l < m) {τ ρ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1)
    (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (h : turn (clockTime c k τ) = turn (clockTime c l ρ))
    {α : Type*} (F : ℕ → ℝ → α) (h1 : ∀ k < m, F k 1 = F (k + 1) 0) (h2 : F m 0 = F 0 0) :
    F k τ = F l ρ := by
  rcases turn_eq (hc.mem_Icc hk hτ) (hc.mem_Icc hl hρ) h with h | h | h
  · rcases lt_trichotomy k l with hkl | rfl | hkl
    · exact hc.glue_of_lt hk hτ hρ hkl h F h1
    · have h3 := sub_pos.2 (hc.strictMono (Nat.lt_succ_self k))
      unfold clockTime at h
      have h4 : (τ - ρ) * (c (k + 1) - c k) = 0 := by linear_combination h
      rcases mul_eq_zero.1 h4 with h5 | h5
      · rw [sub_eq_zero.1 h5]
      · exact absurd h5 h3.ne'
    · exact (hc.glue_of_lt hl hρ hτ hkl h.symm F h1).symm
  · exact (hc.glue_ends hl hρ hτ h.2 h.1 F h1 h2).symm
  · exact hc.glue_ends hk hτ hρ h.1 h.2 F h1 h2

/-- Every time in `[0, 1]` belongs to one of the `m` pieces. -/
theorem exists_piece {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∃ k < m, ∃ τ ∈ Set.Icc (0 : ℝ) 1, clockTime c k τ = t := by
  have key : ∀ l, t ≤ c l → l ≠ 0 → ∃ k < l, c k ≤ t ∧ t ≤ c (k + 1) := by
    intro l
    induction l with
    | zero => intro _ h; exact absurd rfl h
    | succ l ih =>
      intro h _
      rcases le_or_gt (c l) t with h1 | h1
      · exact ⟨l, Nat.lt_succ_self l, h1, h⟩
      · have h2 : l ≠ 0 := by
          rintro rfl
          rw [hc.zero] at h1
          exact absurd ht.1 (not_le.2 h1)
        obtain ⟨k, hk, h3⟩ := ih h1.le h2
        exact ⟨k, hk.trans (Nat.lt_succ_self l), h3⟩
  have hm : m ≠ 0 := by
    rintro rfl
    exact zero_ne_one (hc.zero.symm.trans hc.one)
  obtain ⟨k, hk, h1, h2⟩ := key m (hc.one ▸ ht.2) hm
  have h3 := sub_pos.2 (hc.strictMono (Nat.lt_succ_self k))
  refine ⟨k, hk, (t - c k) / (c (k + 1) - c k), ⟨div_nonneg (by linarith) h3.le, ?_⟩, ?_⟩
  · rw [div_le_one h3]; linarith
  · unfold clockTime; field_simp; ring

end IsClock

/-! ## Links of motions -/

/-- The link that `n` moving points sweep out. In the piece `k < m` the points are `β k τ i`, where
`τ` runs through `[0, 1]`, and the time runs from `c k` to `c (k + 1)`. The link meets the plane of
argument `2 π t` in the points of the motion at the time `t`. -/
def pieceLink {n : ℕ} (m : ℕ) (c : ℕ → ℝ) (β : ℕ → ℝ → Fin n → ℂ) : Set S3 :=
  {p | ∃ k < m, ∃ τ ∈ Set.Icc (0 : ℝ) 1, ∃ i, p = toS3 (β k τ i, turn (clockTime c k τ))}

/-- The pair `(ζ, turn t)` is not `0`. -/
theorem pair_ne_zero (ζ : ℂ) (t : ℝ) : ((ζ, turn t) : ℂ × ℂ) ≠ 0 := fun h =>
  turn_ne_zero t (congrArg Prod.snd h)

/-- A closed braid is the link of a motion whose points at each time are those of the braid. -/
theorem closedBraid_eq_pieceLink {n : ℕ} (w : BraidWord n) {m : ℕ} {c : ℕ → ℝ} (hc : IsClock m c)
    (β : ℕ → ℝ → Fin n → ℂ) (h : ∀ k < m, ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      strandPoints w (clockTime c k τ) = Set.range (β k τ)) :
    closedBraid w = pieceLink m c β := by
  ext p
  constructor
  · rintro ⟨t, ht, ζ, hζ, r, hr, h1, h2⟩
    obtain ⟨k, hk, τ, hτ, rfl⟩ := hc.exists_piece ht
    rw [h k hk τ hτ] at hζ
    obtain ⟨i, rfl⟩ := hζ
    refine ⟨k, hk, τ, hτ, i, ?_⟩
    rw [← toS3_smul hr (pair_ne_zero _ _), ← toS3_coe p]
    congr 1
    refine Prod.ext ?_ ?_
    · rw [h1, Prod.smul_fst, Complex.real_smul]
    · rw [h2, Prod.smul_snd, Complex.real_smul]; rfl
  · rintro ⟨k, hk, τ, hτ, i, rfl⟩
    refine ⟨_, hc.mem_Icc hk hτ, β k τ i, h k hk τ hτ ▸ Set.mem_range_self i,
      (size (β k τ i, turn (clockTime c k τ)))⁻¹, inv_pos.2 (size_pos (pair_ne_zero _ _)), ?_, ?_⟩
    · rw [toS3_coe_eq (pair_ne_zero _ _), Prod.smul_fst, Complex.real_smul]
    · rw [toS3_coe_eq (pair_ne_zero _ _), Prod.smul_snd, Complex.real_smul]; rfl

end StableKnotVolume.Motion
