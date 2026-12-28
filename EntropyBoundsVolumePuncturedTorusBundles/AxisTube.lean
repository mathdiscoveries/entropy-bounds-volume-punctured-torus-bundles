/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EntropyBoundsVolumePuncturedTorusBundles.Common
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Topology.Homeomorph.Lemmas

/-!
# The axis of a closed braid as the core of a filling

A closed braid stays away from its axis. So the axis has a round open tube in the complement of the
closed braid, and the complement of the closed braid is a Dehn filling of the complement of the
closed braid together with its axis. By Thurston's theorem the volume decreases
if both complements are hyperbolic.
-/

@[expose] public section

noncomputable section

namespace StableKnotVolume

/-- The points of a braid on `n` strands have absolute value at most `n + 1`. -/
theorem norm_le_of_mem_strandPoints {n : ℕ} (w : BraidWord n) (t : ℝ) {ζ : ℂ}
    (h : ζ ∈ strandPoints w t) : ‖ζ‖ ≤ n + 1 := by
  have hj : ∀ j : Fin n, ‖(j.val : ℂ)‖ ≤ n + 1 := fun j => by
    rw [Complex.norm_natCast]
    have : (j.val : ℝ) ≤ n := by exact_mod_cast j.2.le
    linarith
  simp only [strandPoints, Set.mem_ofPred_eq] at h
  split at h
  · obtain ⟨j, rfl⟩ := h
    exact hj j
  · rename_i i ε _
    rcases h with ⟨j, -, -, rfl⟩ | ⟨δ, hδ, rfl⟩
    · exact hj j
    · have h1 : ‖δ‖ = 1 / 2 := by rcases hδ with rfl | rfl <;> norm_num
      have h2 : (i.val : ℝ) + 1 ≤ n := by exact_mod_cast (by have := i.2; omega : i.val + 1 ≤ n)
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, h1]
      have h3 : ‖(i.val : ℂ) + 1 / 2‖ ≤ i.val + 1 / 2 := by
        refine (norm_add_le _ _).trans ?_
        rw [Complex.norm_natCast]
        norm_num
      linarith

/-- On a closed braid with `n` strands, `|p.1| ≤ (n + 1) |p.2|`. -/
theorem norm_fst_le_of_mem_closedBraid {n : ℕ} (w : BraidWord n) {p : S3}
    (h : p ∈ closedBraid w) : ‖p.1.1‖ ≤ (n + 1) * ‖p.1.2‖ := by
  obtain ⟨t, -, ζ, hζ, r, hr, h1, h2⟩ := h
  rw [h1, h2, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real,
    Real.norm_of_nonneg hr.le, mul_one, mul_comm]
  exact mul_le_mul_of_nonneg_right (norm_le_of_mem_strandPoints w t hζ) hr.le

private def rad (n : ℕ) : ℝ := ((n : ℝ) + 2)⁻¹

private lemma rad_pos (n : ℕ) : 0 < rad n := by unfold rad; positivity

private lemma rad_lt_one (n : ℕ) : rad n < 1 := by
  unfold rad
  exact inv_lt_one_of_one_lt₀ (by have : (0 : ℝ) ≤ n := n.cast_nonneg; linarith)

private lemma rad_le_norm_snd {n : ℕ} (w : BraidWord n) {p : S3} (h : p ∈ closedBraid w) :
    rad n ≤ ‖p.1.2‖ := by
  have h1 := norm_fst_le_of_mem_closedBraid w h
  have h2 := p.2
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have h3 : 0 ≤ ‖p.1.2‖ := norm_nonneg _
  have h4 : ‖p.1.1‖ ^ 2 ≤ ((n + 1) * ‖p.1.2‖) ^ 2 := by gcongr
  unfold rad
  rw [inv_le_iff_one_le_mul₀ (by positivity)]
  by_contra hc
  push Not at hc
  have h5 : (‖p.1.2‖ * (n + 2)) ^ 2 < 1 := by
    have : 0 ≤ ‖p.1.2‖ * (n + 2) := by positivity
    nlinarith
  nlinarith [mul_nonneg (sq_nonneg ‖p.1.2‖) hn]

private def tubePoint (n : ℕ) (p : Metric.ball (0 : ℂ) 1 × Circle) : S3 :=
  ⟨((√(1 - (rad n * ‖(p.1 : ℂ)‖) ^ 2) : ℝ) * (p.2 : ℂ), (rad n : ℂ) * p.1), by
    have h1 : ‖(p.1 : ℂ)‖ < 1 := mem_ball_zero_iff.1 p.1.2
    have h2 := rad_pos n
    have h3 := rad_lt_one n
    have h4 : rad n * ‖(p.1 : ℂ)‖ ≤ 1 := by nlinarith [norm_nonneg (p.1 : ℂ)]
    have h5 : 0 ≤ rad n * ‖(p.1 : ℂ)‖ := by positivity
    simp only [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one, Real.norm_eq_abs, sq_abs,
      abs_of_pos h2]
    rw [Real.sq_sqrt (by nlinarith)]
    ring⟩

private lemma norm_tubePoint_snd (n : ℕ) (p : Metric.ball (0 : ℂ) 1 × Circle) :
    ‖(tubePoint n p).1.2‖ < rad n := by
  have h1 : ‖(p.1 : ℂ)‖ < 1 := mem_ball_zero_iff.1 p.1.2
  have h2 := rad_pos n
  simp only [tubePoint, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h2]
  nlinarith

private lemma norm_fst_pos {n : ℕ} {p : S3} (h : ‖p.1.2‖ < rad n) : 0 < ‖p.1.1‖ := by
  have h1 := p.2
  have h2 := rad_lt_one n
  have h3 := norm_nonneg p.1.2
  by_contra hc
  have h4 : ‖p.1.1‖ = 0 := le_antisymm (not_lt.1 hc) (norm_nonneg _)
  rw [h4] at h1
  nlinarith

private def tubeHomeo {n : ℕ} (w : BraidWord n) : Metric.ball (0 : ℂ) 1 × Circle ≃ₜ
    {x : Compl (closedBraid w) // ‖x.1.1.2‖ < rad n} where
  toFun p := ⟨⟨tubePoint n p, fun h =>
    (norm_tubePoint_snd n p).not_ge (rad_le_norm_snd w h)⟩, norm_tubePoint_snd n p⟩
  invFun x := (⟨x.1.1.1.2 / rad n, by
      have h2 := rad_pos n
      rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h2,
        div_lt_one h2]
      exact x.2⟩, ⟨x.1.1.1.1 / ‖x.1.1.1.1‖, by
      have := norm_fst_pos x.2
      rw [Submonoid.unitSphere, Submonoid.mem_mk, Subsemigroup.mem_mk, mem_sphere_zero_iff_norm,
        norm_div, Complex.norm_real, norm_norm, div_self this.ne']⟩)
  left_inv p := by
    have h2 := rad_pos n
    have h3 := norm_fst_pos (norm_tubePoint_snd n p)
    have hr : (rad n : ℂ) ≠ 0 := by exact_mod_cast h2.ne'
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · simp only [tubePoint]
      field_simp
    · simp only [tubePoint, norm_mul, Complex.norm_real, Circle.norm_coe, mul_one,
        Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)] at h3 ⊢
      have : ((√(1 - (rad n * ‖(p.1 : ℂ)‖) ^ 2) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h3.ne'
      exact mul_div_cancel_left₀ _ this
  right_inv x := by
    have h2 := rad_pos n
    have h3 := norm_fst_pos x.2
    have h4 := x.1.1.2
    have hr : (rad n : ℂ) ≠ 0 := by exact_mod_cast h2.ne'
    refine Subtype.ext (Subtype.ext (Subtype.ext (Prod.ext ?_ ?_)))
    · simp only [tubePoint, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h2]
      rw [mul_div_cancel₀ _ h2.ne']
      have h5 : 1 - ‖x.1.1.1.2‖ ^ 2 = ‖x.1.1.1.1‖ ^ 2 := by linarith
      rw [h5, Real.sqrt_sq h3.le, mul_div_cancel₀]
      exact_mod_cast h3.ne'
    · simp only [tubePoint]
      field_simp
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _) _
    fun_prop
  continuous_invFun := by
    refine Continuous.prodMk (Continuous.subtype_mk ?_ _) (Continuous.subtype_mk ?_ _)
    · fun_prop
    · refine Continuous.div (by fun_prop) (by fun_prop) fun x => ?_
      exact_mod_cast (norm_fst_pos x.2).ne'

private def tube {n : ℕ} (w : BraidWord n) (p : Metric.ball (0 : ℂ) 1 × Circle) :
    Compl (closedBraid w) := (tubeHomeo w p).1

private lemma isTubular_axis {n : ℕ} (w : BraidWord n) :
    IsTubular {x : Compl (closedBraid w) | x.1 ∈ braidAxis} 1 fun _ => tube w := by
  refine ⟨le_rfl, fun _ => ?_, fun i j h => (h (Subsingleton.elim i j)).elim, ?_⟩
  · have ho : IsOpen {x : Compl (closedBraid w) | ‖x.1.1.2‖ < rad n} :=
      isOpen_lt (by fun_prop) continuous_const
    exact ho.isOpenEmbedding_subtypeVal.comp (tubeHomeo w).isOpenEmbedding
  · ext x
    constructor
    · intro hx
      have hx' : x.1.1.2 = 0 := hx
      have h1 : ‖x.1.1.2‖ < rad n := by rw [hx', norm_zero]; exact rad_pos n
      refine ⟨0, (tubeHomeo w).symm ⟨x, h1⟩, ?_, ?_⟩
      · change x.1.1.2 / (rad n : ℂ) = 0
        rw [hx', zero_div]
      · exact congrArg Subtype.val ((tubeHomeo w).apply_symm_apply ⟨x, h1⟩)
    · rintro ⟨-, p, hp, rfl⟩
      change (rad n : ℂ) * p.1 = 0
      rw [hp, mul_zero]

private def complAxisHomeo {n : ℕ} (w : BraidWord n) :
    {x : Compl (closedBraid w) // x ∉ {x : Compl (closedBraid w) | x.1 ∈ braidAxis}} ≃ₜ
      Compl (closedBraid w ∪ braidAxis) where
  toFun x := ⟨x.1.1, fun h => h.elim x.1.2 x.2⟩
  invFun x := ⟨⟨x.1, fun h => x.2 (Or.inl h)⟩, fun h => x.2 (Or.inr h)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- By Thurston's theorem on Dehn filling: if the complement of a closed braid and the complement of
the closed braid together with its axis are hyperbolic, then the first has the smaller volume. -/
theorem volume_lt_axisComplement (thurston : ThurstonVolumeDecrease) {n : ℕ} (w : BraidWord n)
    {v v' : ℝ} (h : HasHypVolume (Compl (closedBraid w)) v)
    (h' : HasHypVolume (Compl (closedBraid w ∪ braidAxis)) v') : v < v' := by
  refine thurston _ _ 1 _ (isTubular_axis w) v v' h ?_
  obtain ⟨Γ, h1, h2, ⟨e⟩⟩ := h'
  exact ⟨Γ, h1, h2, ⟨(complAxisHomeo w).trans e⟩⟩

end StableKnotVolume
