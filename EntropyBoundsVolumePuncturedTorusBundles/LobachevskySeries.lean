/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EntropyBoundsVolumePuncturedTorusBundles.Lobachevsky
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-!
# Series bounds for the Lobachevsky function

Bounds for `log (2 sin x)` and `Lob x + x log (2 sin x)` on `(0, π / 2]`. They use the first eight
terms of the power series of `1 - x cot x`, `log (x / sin x)` and `x - Lob x - x log (2 sin x)` at
`0`, and one more term for the error in the lower bounds.
-/

@[expose] public section

noncomputable section

namespace StableKnotVolume

open Real Set

/-! ## Comparison of `x cot x` with a function `f` -/

/-- `log (2 sin x) = log (2 x) + log (sin x / x)` for `0 < x < π`. -/
theorem logSin_eq_sinc {x : ℝ} (h0 : 0 < x) (h1 : x < π) :
    logSin x = log (2 * x) + log (sinc x) := by
  have hs := sin_pos_of_pos_of_lt_pi h0 h1
  rw [sinc_of_ne_zero h0.ne', logSin, ← log_mul (by positivity) (by positivity)]
  congr 1; field_simp

private theorem sinc_pos_of_lt_pi {x : ℝ} (h0 : 0 ≤ x) (h1 : x < π) : 0 < sinc x := by
  rcases h0.eq_or_lt with rfl | h0
  · simp
  · rw [sinc_of_ne_zero h0.ne']; exact div_pos (sin_pos_of_pos_of_lt_pi h0 h1) h0

private theorem deriv_cot_cmp {f f' Q q : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (hQ : ∀ x, HasDerivAt Q (q x) x) (hq : ∀ x, x * q x = 1 - f x) {x : ℝ} (h0 : 0 < x) :
    HasDerivAt (fun x => (x * cos x - f x * sin x) * exp (-Q x))
      (-(sin x / x * exp (-Q x) * (x ^ 2 + x * f' x + f x ^ 2 - f x))) x := by
  have h1 : HasDerivAt (fun x => x * cos x - f x * sin x)
      (1 * cos x + x * -sin x - (f' x * sin x + f x * cos x)) x :=
    ((hasDerivAt_id x).mul (hasDerivAt_cos x)).sub ((hf x).mul (hasDerivAt_sin x))
  have h2 : HasDerivAt (fun x => exp (-Q x)) (exp (-Q x) * -q x) x := (hQ x).fun_neg.exp
  refine (h1.mul h2).congr_deriv ?_
  have := hq x
  field_simp
  linear_combination (-(x * cos x - f x * sin x)) * this

private theorem cot_le {f f' Q q : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (hQ : ∀ x, HasDerivAt Q (q x) x) (hq : ∀ x, x * q x = 1 - f x)
    (h : ∀ x, 0 < x → x < π / 2 → 0 ≤ x ^ 2 + x * f' x + f x ^ 2 - f x) {x : ℝ} (h0 : 0 < x)
    (h1 : x ≤ π / 2) : x * cos x ≤ f x * sin x := by
  have hc : Continuous f := continuous_iff_continuousAt.2 fun x => (hf x).continuousAt
  have hd : Continuous Q := continuous_iff_continuousAt.2 fun x => (hQ x).continuousAt
  have hpi := pi_pos
  have anti : AntitoneOn (fun x => (x * cos x - f x * sin x) * exp (-Q x)) (Icc 0 (π / 2)) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) (by fun_prop)
      (fun y hy => (deriv_cot_cmp hf hQ hq (interior_Icc.subset hy).1).hasDerivWithinAt) ?_
    intro y hy
    rw [interior_Icc] at hy
    have := h y hy.1 hy.2
    have := sin_pos_of_pos_of_lt_pi hy.1 (by linarith [hy.2])
    have := hy.1
    rw [neg_nonpos]; positivity
  have := anti ⟨le_rfl, by positivity⟩ ⟨h0.le, h1⟩ h0.le
  simp only [zero_mul, sin_zero, mul_zero, sub_zero] at this
  have := nonpos_of_mul_nonpos_left this (exp_pos _)
  linarith

private theorem le_cot {f f' Q q : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (hQ : ∀ x, HasDerivAt Q (q x) x) (hq : ∀ x, x * q x = 1 - f x)
    (h : ∀ x, 0 < x → x < π / 2 → x ^ 2 + x * f' x + f x ^ 2 - f x ≤ 0) {x : ℝ} (h0 : 0 < x)
    (h1 : x ≤ π / 2) : f x * sin x ≤ x * cos x := by
  have hc : Continuous f := continuous_iff_continuousAt.2 fun x => (hf x).continuousAt
  have hd : Continuous Q := continuous_iff_continuousAt.2 fun x => (hQ x).continuousAt
  have hpi := pi_pos
  have mono : MonotoneOn (fun x => (x * cos x - f x * sin x) * exp (-Q x)) (Icc 0 (π / 2)) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) (by fun_prop)
      (fun y hy => (deriv_cot_cmp hf hQ hq (interior_Icc.subset hy).1).hasDerivWithinAt) ?_
    intro y hy
    rw [interior_Icc] at hy
    have h2 := h y hy.1 hy.2
    have := sin_pos_of_pos_of_lt_pi hy.1 (by linarith [hy.2])
    have := hy.1
    rw [neg_nonneg]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) h2
  have := mono ⟨le_rfl, by positivity⟩ ⟨h0.le, h1⟩ h0.le
  simp only [zero_mul, sin_zero, mul_zero, sub_zero] at this
  have := nonneg_of_mul_nonneg_left this (exp_pos _)
  linarith

/-! ## Integration -/

private theorem deriv_logSinc {f Q q : ℝ → ℝ} (hQ : ∀ x, HasDerivAt Q (q x) x)
    (hq : ∀ x, x * q x = 1 - f x) {x : ℝ} (h0 : 0 < x) (h1 : x < π) :
    HasDerivAt (fun x => log (sinc x) + Q x) ((x * cos x - f x * sin x) / (x * sin x)) x := by
  have hs := sin_pos_of_pos_of_lt_pi h0 h1
  have e : HasDerivAt (fun x => log (sin x) - log x + Q x)
      ((x * cos x - f x * sin x) / (x * sin x)) x := by
    refine ((((hasDerivAt_sin x).log hs.ne').sub (hasDerivAt_log h0.ne')).add
      (hQ x)).congr_deriv ?_
    have := hq x
    field_simp
    linear_combination sin x * this
  refine e.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds h0 h1] with y hy
  rw [sinc_of_ne_zero hy.1.ne', log_div (sin_pos_of_pos_of_lt_pi hy.1 hy.2).ne' hy.1.ne']

private theorem continuousOn_logSinc {Q q : ℝ → ℝ} (hQ : ∀ x, HasDerivAt Q (q x) x) :
    ContinuousOn (fun x => log (sinc x) + Q x) (Icc 0 (π / 2)) := by
  have hd : ∀ x, ContinuousAt Q x := fun x => (hQ x).continuousAt
  refine ContinuousOn.add (ContinuousOn.log continuous_sinc.continuousOn fun x hx => ?_)
    (continuous_iff_continuousAt.2 hd).continuousOn
  exact (sinc_pos_of_lt_pi hx.1 (by linarith [hx.2, pi_pos])).ne'

/-- `Lob x + x log (2 sin x)` has the derivative `x cot x` on `(0, π)`. -/
theorem hasDerivAt_lobTan {x : ℝ} (h0 : 0 < x) (h1 : x < π) :
    HasDerivAt lobTan (x * cos x / sin x) x := by
  have hs := sin_pos_of_pos_of_lt_pi h0 h1
  have h2 : HasDerivAt logSin (cos x / sin x) x := by
    refine (((hasDerivAt_sin x).const_mul 2).log (by positivity)).congr_deriv ?_
    field_simp
  refine ((hasDerivAt_lob h0 h1).add ((hasDerivAt_id x).mul h2)).congr_deriv ?_
  simp only [id]; ring

private theorem continuousOn_lobTan : ContinuousOn lobTan (Icc 0 (π / 2)) := by
  have h : ContinuousOn (fun x => lob x + (2 * x * log (2 * x) / 2 + x * log (sinc x)))
      (Icc 0 (π / 2)) := by
    refine continuous_lob.continuousOn.add (ContinuousOn.add ?_ ?_)
    · exact ((continuous_mul_log.comp (continuous_const.mul continuous_id)).div_const
        2).continuousOn
    · refine continuousOn_id.mul (ContinuousOn.log continuous_sinc.continuousOn fun x hx => ?_)
      exact (sinc_pos_of_lt_pi hx.1 (by linarith [hx.2, pi_pos])).ne'
  refine h.congr fun x hx => ?_
  rcases hx.1.eq_or_lt with rfl | h0
  · simp [lobTan]
  · rw [lobTan, logSin_eq_sinc h0 (by linarith [hx.2, pi_pos])]; ring

private theorem lobTan_zero : lobTan 0 = 0 := by simp [lobTan, lobachevsky_zero]

private theorem upper {f f' Q q G : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (hQ : ∀ x, HasDerivAt Q (q x) x) (hG : ∀ x, HasDerivAt G (f x) x) (hq : ∀ x, x * q x = 1 - f x)
    (Q0 : Q 0 = 0) (G0 : G 0 = 0)
    (h : ∀ x, 0 < x → x < π / 2 → 0 ≤ x ^ 2 + x * f' x + f x ^ 2 - f x) {x : ℝ} (h0 : 0 < x)
    (h1 : x ≤ π / 2) : logSin x ≤ log (2 * x) - Q x ∧ lobTan x ≤ G x := by
  have hpi := pi_pos
  constructor
  · have anti : AntitoneOn (fun x => log (sinc x) + Q x) (Icc 0 (π / 2)) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) (continuousOn_logSinc hQ)
        (fun y hy => (deriv_logSinc hQ hq (interior_Icc.subset hy).1
          (by linarith [(interior_Icc.subset hy).2])).hasDerivWithinAt) ?_
      intro y hy
      rw [interior_Icc] at hy
      have := sin_pos_of_pos_of_lt_pi hy.1 (by linarith [hy.2])
      have := cot_le hf hQ hq h hy.1 hy.2.le
      have := hy.1
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    have := anti ⟨le_rfl, by positivity⟩ ⟨h0.le, h1⟩ h0.le
    simp only [sinc_zero, log_one, Q0] at this
    rw [logSin_eq_sinc h0 (by linarith)]
    linarith
  · have hc : ContinuousOn G (Icc 0 (π / 2)) := fun x _ => (hG x).continuousAt.continuousWithinAt
    have anti : AntitoneOn (fun x => lobTan x - G x) (Icc 0 (π / 2)) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) (continuousOn_lobTan.sub hc)
        (fun y hy => ((hasDerivAt_lobTan (interior_Icc.subset hy).1
          (by linarith [(interior_Icc.subset hy).2])).sub (hG y)).hasDerivWithinAt) ?_
      intro y hy
      rw [interior_Icc] at hy
      have hs := sin_pos_of_pos_of_lt_pi hy.1 (by linarith [hy.2])
      have := cot_le hf hQ hq h hy.1 hy.2.le
      rw [sub_nonpos, div_le_iff₀ hs]; exact this
    have := anti ⟨le_rfl, by positivity⟩ ⟨h0.le, h1⟩ h0.le
    simp only [lobTan_zero, G0] at this
    linarith

private theorem lower {f f' Q q G : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (hQ : ∀ x, HasDerivAt Q (q x) x) (hG : ∀ x, HasDerivAt G (f x) x) (hq : ∀ x, x * q x = 1 - f x)
    (Q0 : Q 0 = 0) (G0 : G 0 = 0)
    (h : ∀ x, 0 < x → x < π / 2 → x ^ 2 + x * f' x + f x ^ 2 - f x ≤ 0) {x : ℝ} (h0 : 0 < x)
    (h1 : x ≤ π / 2) : log (2 * x) - Q x ≤ logSin x ∧ G x ≤ lobTan x := by
  have hpi := pi_pos
  constructor
  · have mono : MonotoneOn (fun x => log (sinc x) + Q x) (Icc 0 (π / 2)) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) (continuousOn_logSinc hQ)
        (fun y hy => (deriv_logSinc hQ hq (interior_Icc.subset hy).1
          (by linarith [(interior_Icc.subset hy).2])).hasDerivWithinAt) ?_
      intro y hy
      rw [interior_Icc] at hy
      have := sin_pos_of_pos_of_lt_pi hy.1 (by linarith [hy.2])
      have := le_cot hf hQ hq h hy.1 hy.2.le
      have := hy.1
      exact div_nonneg (by linarith) (by positivity)
    have := mono ⟨le_rfl, by positivity⟩ ⟨h0.le, h1⟩ h0.le
    simp only [sinc_zero, log_one, Q0] at this
    rw [logSin_eq_sinc h0 (by linarith)]
    linarith
  · have hc : ContinuousOn G (Icc 0 (π / 2)) := fun x _ => (hG x).continuousAt.continuousWithinAt
    have mono : MonotoneOn (fun x => lobTan x - G x) (Icc 0 (π / 2)) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) (continuousOn_lobTan.sub hc)
        (fun y hy => ((hasDerivAt_lobTan (interior_Icc.subset hy).1
          (by linarith [(interior_Icc.subset hy).2])).sub (hG y)).hasDerivWithinAt) ?_
      intro y hy
      rw [interior_Icc] at hy
      have hs := sin_pos_of_pos_of_lt_pi hy.1 (by linarith [hy.2])
      have := le_cot hf hQ hq h hy.1 hy.2.le
      rw [sub_nonneg, le_div_iff₀ hs]; exact this
    have := mono ⟨le_rfl, by positivity⟩ ⟨h0.le, h1⟩ h0.le
    simp only [lobTan_zero, G0] at this
    linarith

/-! ## The polynomials -/

/-- The first eight terms of the series of `log (x / sin x)`, and a ninth term with the
coefficient `t / 18`. -/
def logPoly (t x : ℝ) : ℝ :=
  1 / 6 * x ^ 2 + 1 / 180 * x ^ 4 + 1 / 2835 * x ^ 6 + 1 / 37800 * x ^ 8 + 1 / 467775 * x ^ 10 +
  691 / 3831077250 * x ^ 12 + 2 / 127702575 * x ^ 14 + 3617 / 2605132530000 * x ^ 16 +
  t * 1 / 18 * x ^ 18

/-- `x` minus the first eight terms of the series of `x - Lob x - x log (2 sin x)`, minus a ninth
term with the coefficient `t / 19`. -/
def lobPoly (t x : ℝ) : ℝ :=
  x - (
    1 / 9 * x ^ 3 + 1 / 225 * x ^ 5 + 2 / 6615 * x ^ 7 + 1 / 42525 * x ^ 9 +
    2 / 1029105 * x ^ 11 + 1382 / 8300667375 * x ^ 13 + 4 / 273648375 * x ^ 15 +
    3617 / 2767953313125 * x ^ 17 + t * 1 / 19 * x ^ 19)

private def cotPoly (t x : ℝ) : ℝ :=
  1 - (
    1 / 3 * x ^ 2 + 1 / 45 * x ^ 4 + 2 / 945 * x ^ 6 + 1 / 4725 * x ^ 8 + 2 / 93555 * x ^ 10 +
    1382 / 638512875 * x ^ 12 + 4 / 18243225 * x ^ 14 + 3617 / 162820783125 * x ^ 16 +
    t * 1 * x ^ 18)

private def cotPoly' (t x : ℝ) : ℝ :=
  -(
    2 / 3 * x ^ 1 + 4 / 45 * x ^ 3 + 4 / 315 * x ^ 5 + 8 / 4725 * x ^ 7 + 4 / 18711 * x ^ 9 +
    5528 / 212837625 * x ^ 11 + 8 / 2606175 * x ^ 13 + 57872 / 162820783125 * x ^ 15 +
    t * 18 * x ^ 17)

private def logPoly' (t x : ℝ) : ℝ :=
  1 / 3 * x ^ 1 + 1 / 45 * x ^ 3 + 2 / 945 * x ^ 5 + 1 / 4725 * x ^ 7 + 2 / 93555 * x ^ 9 +
  1382 / 638512875 * x ^ 11 + 4 / 18243225 * x ^ 13 + 3617 / 162820783125 * x ^ 15 +
  t * 1 * x ^ 17

private theorem deriv_cotPoly (t x : ℝ) : HasDerivAt (cotPoly t) (cotPoly' t x) x := by
  have h : Differentiable ℝ (cotPoly t) := by unfold cotPoly; fun_prop
  refine (h x).hasDerivAt.congr_deriv ?_
  unfold cotPoly cotPoly'
  simp (disch := fun_prop) only [deriv_const_sub, deriv_fun_add, deriv_const_mul_field,
    deriv_fun_pow, deriv_id'']
  push_cast; ring

private theorem deriv_logPoly (t x : ℝ) : HasDerivAt (logPoly t) (logPoly' t x) x := by
  have h : Differentiable ℝ (logPoly t) := by unfold logPoly; fun_prop
  refine (h x).hasDerivAt.congr_deriv ?_
  unfold logPoly logPoly'
  simp (disch := fun_prop) only [deriv_fun_add, deriv_const_mul_field, deriv_fun_pow,
    deriv_id'']
  push_cast; ring

private theorem deriv_lobPoly (t x : ℝ) : HasDerivAt (lobPoly t) (cotPoly t x) x := by
  have h : Differentiable ℝ (lobPoly t) := by unfold lobPoly; fun_prop
  refine (h x).hasDerivAt.congr_deriv ?_
  unfold lobPoly cotPoly
  simp (disch := fun_prop) only [deriv_fun_sub, deriv_fun_add, deriv_const_mul_field,
    deriv_fun_pow, deriv_id'']
  push_cast; ring

private theorem mul_logPoly' (t x : ℝ) : x * logPoly' t x = 1 - cotPoly t x := by
  unfold logPoly' cotPoly; ring

/-- Upper bounds for `log (2 sin x)` and `Lob x + x log (2 sin x)` on `(0, π / 2]`. -/
theorem series_upper {x : ℝ} (h0 : 0 < x) (h1 : x ≤ π / 2) :
    logSin x ≤ log (2 * x) - logPoly 0 x ∧ lobTan x ≤ lobPoly 0 x := by
  refine upper (deriv_cotPoly 0) (deriv_logPoly 0) (deriv_lobPoly 0) (mul_logPoly' 0)
    (by simp [logPoly]) (by simp [lobPoly]) (fun x h0 _ => ?_) h0 h1
  have : x ^ 2 + x * cotPoly' 0 x + cotPoly 0 x ^ 2 - cotPoly 0 x =
      87734 / 2051541867375 * x ^ 18 + 5565958 / 1692522040584375 * x ^ 20 +
      202652 / 725366588821875 * x ^ 22 + 14783074 / 630079796017546875 * x ^ 24 +
      376036 / 198025078748371875 * x ^ 26 + 14995388 / 103963166342895234375 * x ^ 28 +
      28936 / 2970376181225578125 * x ^ 30 + 13082689 / 26510607417438284765625 * x ^ 32 := by
    unfold cotPoly' cotPoly; ring
  rw [this]; positivity

/-- Lower bounds for `log (2 sin x)` and `Lob x + x log (2 sin x)` on `(0, π / 2]`. -/
theorem series_lower {x : ℝ} (h0 : 0 < x) (h1 : x ≤ π / 2) :
    log (2 * x) - logPoly (1 / 250000000) x ≤ logSin x ∧
      lobPoly (1 / 250000000) x ≤ lobTan x := by
  refine lower (deriv_cotPoly _) (deriv_logPoly _) (deriv_lobPoly _) (mul_logPoly' _)
    (by simp [logPoly]) (by simp [lobPoly]) (fun x h0 h1 => ?_) h0 h1
  have : x ^ 2 + x * cotPoly' (1 / 250000000) x + cotPoly (1 / 250000000) x ^ 2 -
      cotPoly (1 / 250000000) x = x ^ 18 * (
      -(136366363841 / 4103083734750000000) + 403174004329 / 67700881623375000000 * (x ^ 2) ^ 1 +
      66321212047 / 145073317764375000000 * (x ^ 2) ^ 2 +
      509021834207 / 12601595920350937500000 * (x ^ 2) ^ 3 +
      711316556611 / 198025078748371875000000 * (x ^ 2) ^ 4 +
      131101670069 / 415852665371580937500000 * (x ^ 2) ^ 5 +
      40184379689 / 1485188090612789062500000 * (x ^ 2) ^ 6 +
      119168609321 / 53021214834876569531250000 * (x ^ 2) ^ 7 +
      3617 / 20352597890625000000 * (x ^ 2) ^ 8 + 1 / 62500000000000000 * (x ^ 2) ^ 9) := by
    unfold cotPoly' cotPoly; ring
  rw [this]
  refine mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_
  have hw : x ^ 2 ≤ 24675 / 10000 := by nlinarith [pi_lt_d4]
  have pw : ∀ n : ℕ, (x ^ 2) ^ n ≤ (24675 / 10000) ^ n := fun n =>
    pow_le_pow_left₀ (by positivity) hw n
  generalize x ^ 2 = w at pw
  linarith [pw 1, pw 2, pw 3, pw 4, pw 5, pw 6, pw 7, pw 8, pw 9]

end StableKnotVolume
