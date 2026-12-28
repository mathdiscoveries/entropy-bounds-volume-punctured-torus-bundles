/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EntropyBoundsVolumePuncturedTorusBundles.Common
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
public import Mathlib.Analysis.SpecialFunctions.Integrability.Log
public import Mathlib.Analysis.SpecialFunctions.Integrals.Log
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The Lobachevsky function and the function `F`

The derivative of the Lobachevsky function, the tangent inequality for the volume of an ideal
tetrahedron, and the basic properties of `tetBound`.
-/

@[expose] public section

noncomputable section

namespace StableKnotVolume

open Real Filter Topology MeasureTheory

/-- `log (2 sin x)`, for `0 < x < π` minus the derivative of the Lobachevsky function. -/
def logSin (x : ℝ) : ℝ := log (2 * sin x)

/-- `Lob x + x log (2 sin x)`. -/
def lobTan (x : ℝ) : ℝ := lob x + x * logSin x

/-! ## Derivative, continuity, reflection -/

/-- `log |2 sin t|` is integrable on every interval. -/
theorem intervalIntegrable_logSin (a b : ℝ) :
    IntervalIntegrable (fun t => log |2 * sin t|) volume a b := by
  have h : MeromorphicOn (fun t : ℝ => 2 * sin t) (Set.uIcc a b) := fun x _ =>
    (analyticAt_const.mul analyticAt_sin).meromorphicAt
  exact h.intervalIntegrable_log_norm

/-- The Lobachevsky function is continuous. -/
theorem continuous_lob : Continuous lob :=
  (intervalIntegral.continuous_primitive intervalIntegrable_logSin 0).neg

/-- `Lob 0 = 0`. -/
theorem lobachevsky_zero : lob 0 = 0 := by simp [lob]

/-- `Lob' x = -log (2 sin x)` for `0 < x < π`. -/
theorem hasDerivAt_lob {x : ℝ} (h0 : 0 < x) (h1 : x < π) : HasDerivAt lob (-logSin x) x := by
  have hs : 0 < 2 * sin x := by have := sin_pos_of_pos_of_lt_pi h0 h1; positivity
  have hc : ContinuousAt (fun t => log |2 * sin t|) x := by
    apply ContinuousAt.log
    · fun_prop
    · exact abs_ne_zero.2 hs.ne'
  have h := intervalIntegral.integral_hasDerivAt_right (intervalIntegrable_logSin 0 x)
    ((Measurable.stronglyMeasurable (by fun_prop)).stronglyMeasurableAtFilter) hc
  rw [abs_of_pos hs] at h
  exact h.neg

/-- `Lob π = 0`. -/
theorem lobachevsky_pi : lob π = 0 := by
  have h : ∫ t in (0 : ℝ)..π, log |2 * sin t| = ∫ t in (0 : ℝ)..π, (log 2 + log (sin t)) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton π)] with t ht hm
    rw [Set.uIoc_of_le pi_pos.le] at hm
    have : 0 < sin t := sin_pos_of_pos_of_lt_pi hm.1 (lt_of_le_of_ne hm.2 ht)
    rw [abs_of_pos (by positivity), log_mul (by norm_num) this.ne']
  rw [lob, h, intervalIntegral.integral_add intervalIntegrable_const (by exact
    intervalIntegrable_log_sin), integral_log_sin_zero_pi]
  simp; ring

/-- `Lob (π - x) = -Lob x`. -/
theorem lobachevsky_pi_sub (x : ℝ) : lob (π - x) = -lob x := by
  have h1 : ∫ t in (0 : ℝ)..(π - x), log |2 * sin t| = ∫ t in x..π, log |2 * sin t| := by
    have := intervalIntegral.integral_comp_sub_left (fun t => log |2 * sin t|) π (a := 0)
      (b := π - x)
    simpa only [sin_pi_sub, sub_sub_cancel, sub_zero] using this
  have h2 := intervalIntegral.integral_add_adjacent_intervals (intervalIntegrable_logSin 0 x)
    (intervalIntegrable_logSin x π)
  have h3 := lobachevsky_pi
  unfold lob at h3 ⊢
  linarith

/-! ## The tangent inequality -/

/-- `Σ d_k² cot x_k ≥ 0` if `Σ d_k = 0` and the `x_k > 0` have the sum `π`. -/
theorem sum_sq_mul_cot_nonneg {x y z a b c : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (h : x + y + z = π) (hd : a + b + c = 0) :
    0 ≤ a * (a * cos x / sin x) + b * (b * cos y / sin y) + c * (c * cos z / sin z) := by
  have s1 := sin_pos_of_pos_of_lt_pi hx (by linarith)
  have s2 := sin_pos_of_pos_of_lt_pi hy (by linarith)
  have s3 := sin_pos_of_pos_of_lt_pi hz (by linarith)
  have hz' : z = π - (x + y) := by linarith
  have hc' : c = -(a + b) := by linarith
  have e1 : sin z = sin x * cos y + cos x * sin y := by rw [hz', sin_pi_sub, sin_add]
  have e2 : cos z = sin x * sin y - cos x * cos y := by rw [hz', cos_pi_sub, cos_add]; ring
  have key : a * (a * cos x / sin x) + b * (b * cos y / sin y) + c * (c * cos z / sin z) =
      ((a * sin y + cos z * (b * sin x)) ^ 2 + (1 - cos z ^ 2) * (b * sin x) ^ 2) /
        (sin x * sin y * sin z) := by
    have h1 := sin_sq_add_cos_sq x
    have h2 := sin_sq_add_cos_sq y
    field_simp
    rw [hc', e2, e1]
    linear_combination (a ^ 2 * sin y ^ 2) * h1 + (b ^ 2 * sin x ^ 2) * h2
  rw [key]
  have : 0 ≤ 1 - cos z ^ 2 := by nlinarith [sin_sq_add_cos_sq z, sq_nonneg (sin z)]
  positivity

/-- The tangent inequality: `V` lies below its tangent planes, where `V (a, b, c)` is
`Lob a + Lob b + Lob c` for `a, b, c > 0` with sum `π`. -/
theorem lob_tangent {a b c p q r : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : a + b + c = π) (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (h' : p + q + r = π) :
    lob a + lob b + lob c + (a * logSin p + b * logSin q + c * logSin r) ≤
      lobTan p + lobTan q + lobTan r := by
  have pos : ∀ {u v s : ℝ}, 0 < u → 0 < v → 0 ≤ s → s ≤ 1 → 0 < v + s * (u - v) := by
    intro u v s hu hv h0 h1
    rcases h0.eq_or_lt with rfl | h0
    · simpa using hv
    · nlinarith [mul_pos h0 hu, mul_nonneg (sub_nonneg.2 h1) hv.le]
  have hsum : ∀ s : ℝ, (p + s * (a - p)) + (q + s * (b - q)) + (r + s * (c - r)) = π := by
    intro s; linear_combination (1 - s) * h' + s * h
  have line : ∀ u v s : ℝ, HasDerivAt (fun s : ℝ => v + s * (u - v)) (u - v) s := fun u v s => by
    simpa using ((hasDerivAt_id s).mul_const (u - v)).const_add v
  -- the derivative of `s ↦ V (θ + s (x - θ))`
  have d1 : ∀ {u v s : ℝ}, 0 < v + s * (u - v) → v + s * (u - v) < π →
      HasDerivAt (fun s => lob (v + s * (u - v))) (-logSin (v + s * (u - v)) * (u - v)) s := by
    intro u v s h0 h1
    exact HasDerivAt.comp (h₂ := lob) s (hasDerivAt_lob h0 h1) (line u v s)
  have d2 : ∀ {u v s : ℝ}, 0 < v + s * (u - v) → v + s * (u - v) < π →
      HasDerivAt (fun s => (u - v) * logSin (v + s * (u - v)))
        ((u - v) * ((u - v) * cos (v + s * (u - v)) / sin (v + s * (u - v)))) s := by
    intro u v s h0 h1
    have hs := sin_pos_of_pos_of_lt_pi h0 h1
    refine ((((line u v s).sin.const_mul 2).log (by positivity)).const_mul (u - v)).congr_deriv ?_
    field_simp
  have lt : ∀ s, 0 ≤ s → s ≤ 1 → (0 < p + s * (a - p) ∧ p + s * (a - p) < π) ∧
      (0 < q + s * (b - q) ∧ q + s * (b - q) < π) ∧ (0 < r + s * (c - r) ∧
      r + s * (c - r) < π) := by
    intro s h0 h1
    have := pos ha hp h0 h1
    have := pos hb hq h0 h1
    have := pos hc hr h0 h1
    have := hsum s
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  let m : ℝ → ℝ := fun s => (a - p) * logSin (p + s * (a - p)) +
    (b - q) * logSin (q + s * (b - q)) + (c - r) * logSin (r + s * (c - r))
  have hm : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt m _ s := fun s hs =>
    ((d2 (lt s hs.1 hs.2).1.1 (lt s hs.1 hs.2).1.2).add
      (d2 (lt s hs.1 hs.2).2.1.1 (lt s hs.1 hs.2).2.1.2)).add
      (d2 (lt s hs.1 hs.2).2.2.1 (lt s hs.1 hs.2).2.2.2)
  have mono : MonotoneOn m (Set.Icc 0 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
      (fun s hs => (hm s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hm s (interior_subset hs)).hasDerivWithinAt) fun s hs => ?_
    have hs := interior_subset hs
    exact sum_sq_mul_cot_nonneg (lt s hs.1 hs.2).1.1 (lt s hs.1 hs.2).2.1.1
      (lt s hs.1 hs.2).2.2.1 (hsum s) (by linarith)
  let f : ℝ → ℝ := fun s => lob (p + s * (a - p)) + lob (q + s * (b - q)) +
    lob (r + s * (c - r)) + s * m 0
  have hf : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f _ s := fun s hs =>
    (((d1 (lt s hs.1 hs.2).1.1 (lt s hs.1 hs.2).1.2).add
      (d1 (lt s hs.1 hs.2).2.1.1 (lt s hs.1 hs.2).2.1.2)).add
      (d1 (lt s hs.1 hs.2).2.2.1 (lt s hs.1 hs.2).2.2.2)).add
      ((hasDerivAt_id s).mul_const (m 0))
  have anti : AntitoneOn f (Set.Icc 0 1) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1)
      (fun s hs => (hf s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hf s (interior_subset hs)).hasDerivWithinAt) fun s hs => ?_
    have hs := interior_subset hs
    have := mono ⟨le_rfl, zero_le_one⟩ hs hs.1
    simp only [m] at this ⊢
    linarith
  have := anti ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  simp only [f, m, zero_mul, add_zero, one_mul, add_sub_cancel] at this
  simp only [lobTan]
  linarith

/-! ## The function `F` -/

/-- An upper bound of `F` from one point `(p, q, r)` of the angle simplex. -/
theorem energy_le {a b c A B C p q r k : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : a + b + c = π) (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (h' : p + q + r = π)
    (h1 : log A ≤ logSin p + k) (h2 : log B ≤ logSin q + k) (h3 : log C ≤ logSin r + k) :
    energy a b c A B C ≤ lobTan p + lobTan q + lobTan r + π * k := by
  have := lob_tangent ha hb hc h hp hq hr h'
  have e1 := mul_le_mul_of_nonneg_left h1 ha.le
  have e2 := mul_le_mul_of_nonneg_left h2 hb.le
  have e3 := mul_le_mul_of_nonneg_left h3 hc.le
  have e4 : π * k = a * k + b * k + c * k := by rw [← h]; ring
  unfold energy
  linarith

/-- The set of values in the definition of `tetBound` is not empty. -/
theorem tetBound_nonempty (A B C : ℝ) :
    {x | ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a + b + c = π ∧ x = energy a b c A B C}.Nonempty :=
  have := pi_pos
  ⟨_, π / 3, π / 3, π / 3, by positivity, by positivity, by positivity, by ring, rfl⟩

/-- The set of values in the definition of `tetBound` is bounded above. -/
theorem tetBound_bddAbove (A B C : ℝ) :
    BddAbove {x | ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a + b + c = π ∧
      x = energy a b c A B C} := by
  refine ⟨lobTan (π / 3) + lobTan (π / 3) + lobTan (π / 3) +
    π * (max (log A) (max (log B) (log C)) - logSin (π / 3)), ?_⟩
  rintro x ⟨a, b, c, ha, hb, hc, h, rfl⟩
  have := pi_pos
  exact energy_le ha hb hc h (by positivity) (by positivity) (by positivity) (by ring)
    (by linarith [le_max_left (log A) (max (log B) (log C))])
    (by linarith [le_max_right (log A) (max (log B) (log C)), le_max_left (log B) (log C)])
    (by linarith [le_max_right (log A) (max (log B) (log C)), le_max_right (log B) (log C)])

/-- Every value of `energy` at a point `a, b, c > 0` with sum `π` is at most `tetBound`. -/
theorem energy_le_tetBound {a b c A B C : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : a + b + c = Real.pi) (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) :
    energy a b c A B C ≤ tetBound A B C :=
  (fun _ _ _ => le_csSup (tetBound_bddAbove A B C) ⟨a, b, c, ha, hb, hc, h, rfl⟩) hA hB hC

/-- A bound that holds for `energy` at all points `a, b, c > 0` with sum `π` holds for
`tetBound`. -/
theorem tetBound_le {A B C k : ℝ} (h : ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → a + b + c = π →
    energy a b c A B C ≤ k) : tetBound A B C ≤ k := by
  apply csSup_le (tetBound_nonempty A B C)
  rintro x ⟨a, b, c, ha, hb, hc, hs, rfl⟩
  exact h a b c ha hb hc hs

/-- `tetBound` is nondecreasing in each of its positive arguments. -/
theorem tetBound_mono {A B C A' B' C' : ℝ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (hA' : A ≤ A') (hB' : B ≤ B') (hC' : C ≤ C') : tetBound A B C ≤ tetBound A' B' C' := by
  refine tetBound_le fun a b c ha hb hc h => le_trans ?_ (energy_le_tetBound ha hb hc h
    (hA.trans_le hA') (hB.trans_le hB') (hC.trans_le hC'))
  unfold energy
  gcongr

/-- `tetBound` is symmetric in its first two arguments. -/
theorem tetBound_swap (A B C : ℝ) : tetBound A B C = tetBound B A C := by
  unfold tetBound
  congr 1
  ext x
  constructor <;> rintro ⟨a, b, c, ha, hb, hc, h, rfl⟩ <;>
    exact ⟨b, a, c, hb, ha, hc, by linarith, by unfold energy; ring⟩

/-- `tetBound A B C = π log A` for `B, C > 0` with `B + C ≤ A`. -/
theorem tetBound_flat {A B C : ℝ} (hB : 0 < B) (hC : 0 < C) (h : B + C ≤ A) :
    tetBound A B C = Real.pi * Real.log A := by
  have hpi := pi_pos
  have hBC : 0 < B + C := by positivity
  have hA : 0 < A := by linarith
  have ev : ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e ∧ e < π / 2 :=
    Ioo_mem_nhdsGT (by positivity)
  apply le_antisymm
  · set u := B / (B + C) with hu
    set v := C / (B + C) with hv
    have huv : u + v = 1 := by rw [hu, hv]; field_simp
    have u0 : 0 < u := by positivity
    have v0 : 0 < v := by positivity
    have lim : Tendsto (fun e : ℝ => lob (π - e) + lob (u * e) + lob (v * e) + π * log A) (𝓝[>] 0)
        (𝓝 (π * log A)) := by
      have : Continuous fun e : ℝ => lob (π - e) + lob (u * e) + lob (v * e) + π * log A := by
        have := continuous_lob
        fun_prop
      have := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      simpa [lobachevsky_pi, lobachevsky_zero] using this
    refine ge_of_tendsto lim ?_
    filter_upwards [ev] with e he
    have hse : 0 < sin e := sin_pos_of_pos_of_lt_pi he.1 (by linarith [he.2])
    have part : ∀ {t X : ℝ}, 0 < t → t < 1 → X = t * (B + C) →
        0 < sin (t * e) ∧ sin (t * e) ≤ sin e ∧ log X ≤ logSin (t * e) + (log A - logSin e) := by
      intro t X t0 t1 hX
      have h1 : 0 < t * e := mul_pos t0 he.1
      have h2 : t * e ≤ e := by nlinarith [he.1]
      have h3 : 0 < sin (t * e) := sin_pos_of_pos_of_lt_pi h1 (by linarith [he.2])
      refine ⟨h3, sin_le_sin_of_le_of_le_pi_div_two (by linarith) he.2.le h2, ?_⟩
      have h4 : t * sin e ≤ sin (t * e) := by
        have := (strictConcaveOn_sin_Icc.concaveOn).2 (x := e) (y := 0)
          ⟨he.1.le, by linarith [he.2]⟩
          ⟨le_rfl, hpi.le⟩ t0.le (sub_nonneg.2 t1.le) (by ring)
        simpa using this
      have h5 : log X ≤ log t + log A := by
        rw [← log_mul t0.ne' hA.ne']
        apply log_le_log (by rw [hX]; positivity)
        rw [hX]; gcongr
      have h6 : log t + logSin e ≤ logSin (t * e) := by
        rw [logSin, logSin, ← log_mul t0.ne' (by positivity)]
        apply log_le_log (by positivity)
        linarith
      linarith
    obtain ⟨p1, p2, p3⟩ := part (t := u) (X := B) u0 (by linarith) (by rw [hu]; field_simp)
    obtain ⟨q1, q2, q3⟩ := part (t := v) (X := C) v0 (by linarith) (by rw [hv]; field_simp)
    refine tetBound_le fun a b c ha hb hc hs => ?_
    have key := energy_le (A := A) (B := B) (C := C) (p := π - e) (q := u * e) (r := v * e)
      (k := log A - logSin e) ha hb hc hs (by linarith [he.2]) (mul_pos u0 he.1)
      (mul_pos v0 he.1) (by linear_combination e * huv) (by simp [logSin, sin_pi_sub]) p3 q3
    have l1 : logSin (u * e) ≤ logSin e := log_le_log (by positivity) (by linarith)
    have l2 : logSin (v * e) ≤ logSin e := log_le_log (by positivity) (by linarith)
    have l3 : logSin (π - e) = logSin e := by simp [logSin, sin_pi_sub]
    simp only [lobTan, l3] at key
    have m1 := mul_le_mul_of_nonneg_left l1 (mul_pos u0 he.1).le
    have m2 := mul_le_mul_of_nonneg_left l2 (mul_pos v0 he.1).le
    have m3 : e * logSin e = u * e * logSin e + v * e * logSin e := by
      linear_combination (-e * logSin e) * huv
    linarith
  · have lim : Tendsto (fun e : ℝ => energy (π - e) (e / 2) (e / 2) A B C) (𝓝[>] 0)
        (𝓝 (π * log A)) := by
      have : Continuous fun e : ℝ => energy (π - e) (e / 2) (e / 2) A B C := by
        have := continuous_lob
        unfold energy
        fun_prop
      have := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      simpa [lobachevsky_pi, lobachevsky_zero, energy] using this
    refine le_of_tendsto lim ?_
    filter_upwards [ev] with e he
    exact energy_le_tetBound (by linarith [he.2]) (by linarith [he.1]) (by linarith [he.1])
      (by ring) hA hB hC

/-- `v_tet = 3 Lob (π / 3)`. -/
theorem vTet_eq_three_lob : vTet = 3 * lob (π / 3) := by
  have hpi := pi_pos
  have : ∫ t in (0 : ℝ)..(π / 3), log |2 * sin t| = ∫ t in (0 : ℝ)..(π / 3), log (2 * sin t) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le (by positivity)] at ht
    have : 0 ≤ sin t := sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [ht.2])
    simp only
    rw [abs_of_nonneg (by positivity)]
  rw [vTet, lob, this]; ring

/-- `tetBound 1 1 1` is the volume of the regular ideal tetrahedron. -/
theorem tetBound_one : tetBound 1 1 1 = vTet := by
  have hpi := pi_pos
  rw [vTet_eq_three_lob]
  apply le_antisymm
  · refine tetBound_le fun a b c ha hb hc hs => ?_
    have := energy_le (A := 1) (B := 1) (C := 1) (k := -logSin (π / 3)) ha hb hc hs
      (p := π / 3) (q := π / 3) (r := π / 3)
      (by positivity) (by positivity) (by positivity) (by ring) (by simp) (by simp) (by simp)
    unfold lobTan at this
    linarith
  · have := energy_le_tetBound (a := π / 3) (b := π / 3) (c := π / 3) (A := 1) (B := 1) (C := 1)
      (by positivity) (by positivity) (by positivity) (by ring) one_pos one_pos one_pos
    unfold energy at this
    simp only [log_one] at this
    linarith

end StableKnotVolume
