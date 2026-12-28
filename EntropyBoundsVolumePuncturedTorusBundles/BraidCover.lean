/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EntropyBoundsVolumePuncturedTorusBundles.BraidTrivialization
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# The complement of a closed 3-braid and its axis as a quotient

The complement of the axis in the 3-sphere is the product of the plane and a circle, with the
coordinates `p.1 / |p.2|` and `p.2 / |p.2|`. For a nonempty word `w` on three strands this gives an
open continuous map `braidCover w` from the product of the punctured plane and the line into the
3-sphere, whose image is the complement of the closed braid together with its axis.
-/

@[expose] public section

noncomputable section

namespace StableKnotVolume

open Real Topology

/-! ## The open book -/

private lemma radius_pos (z : ℂ) : 0 < √(1 + ‖z‖ ^ 2) := Real.sqrt_pos.2 (by positivity)

/-- The point of the 3-sphere outside the axis with the coordinates `p.1 / |p.2| = z` and
`p.2 / |p.2| = c`. -/
def bookPoint (z : ℂ) (c : Circle) : S3 :=
  ⟨(z / (√(1 + ‖z‖ ^ 2) : ℝ), c / (√(1 + ‖z‖ ^ 2) : ℝ)), by
    have h := radius_pos z
    simp only [norm_div, Complex.norm_real, Circle.norm_coe, Real.norm_eq_abs, abs_of_pos h,
      div_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + ‖z‖ ^ 2)]
    field_simp
    ring⟩

private lemma norm_bookPoint_snd (z : ℂ) (c : Circle) :
    ‖(bookPoint z c).1.2‖ = (√(1 + ‖z‖ ^ 2))⁻¹ := by
  simp only [bookPoint, norm_div, Complex.norm_real, Circle.norm_coe, Real.norm_eq_abs,
    abs_of_pos (radius_pos z), one_div]

/-- The point `bookPoint z c` does not lie on the axis. -/
theorem bookPoint_snd_ne (z : ℂ) (c : Circle) : (bookPoint z c).1.2 ≠ 0 := by
  rw [← norm_pos_iff, norm_bookPoint_snd]
  exact inv_pos.2 (radius_pos z)

private lemma radius_eq {p : S3} (h : p.1.2 ≠ 0) :
    √(1 + ‖p.1.1 / (‖p.1.2‖ : ℂ)‖ ^ 2) = ‖p.1.2‖⁻¹ := by
  have h1 : 0 < ‖p.1.2‖ := norm_pos_iff.2 h
  have h2 : 1 + ‖p.1.1 / (‖p.1.2‖ : ℂ)‖ ^ 2 = (‖p.1.2‖⁻¹) ^ 2 := by
    rw [norm_div, Complex.norm_real, norm_norm, div_pow, inv_pow]
    have h3 := p.2
    field_simp
    linarith
  rw [h2, Real.sqrt_sq (inv_pos.2 h1).le]

/-- The complement of the axis in the 3-sphere is the product of the plane and a circle. -/
def openBook : ℂ × Circle ≃ₜ {p : S3 // p.1.2 ≠ 0} where
  toFun x := ⟨bookPoint x.1 x.2, bookPoint_snd_ne _ _⟩
  invFun p := (p.1.1.1 / (‖p.1.1.2‖ : ℂ), ⟨p.1.1.2 / (‖p.1.1.2‖ : ℂ), by
    have h1 : ‖p.1.1.2‖ ≠ 0 := norm_ne_zero_iff.2 p.2
    rw [Submonoid.unitSphere, Submonoid.mem_mk, Subsemigroup.mem_mk, mem_sphere_zero_iff_norm,
      norm_div, Complex.norm_real, norm_norm, div_self h1]⟩)
  left_inv x := by
    have h1 : ((√(1 + ‖x.1‖ ^ 2) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (radius_pos x.1).ne'
    refine Prod.ext ?_ (Subtype.ext ?_)
    · dsimp only
      rw [norm_bookPoint_snd]
      simp only [bookPoint]
      push_cast
      field_simp
    · dsimp only
      rw [norm_bookPoint_snd]
      simp only [bookPoint]
      push_cast
      field_simp
  right_inv p := by
    have h1 : (‖p.1.1.2‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 p.2
    refine Subtype.ext (Subtype.ext (Prod.ext ?_ ?_))
    · simp only [bookPoint]
      rw [radius_eq p.2]
      push_cast
      field_simp
    · simp only [bookPoint]
      rw [radius_eq p.2]
      push_cast
      field_simp
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    refine Continuous.prodMk (Continuous.div (by fun_prop) (by fun_prop) fun x => ?_)
      (Continuous.div (by fun_prop) (by fun_prop) fun x => ?_)
    all_goals exact_mod_cast (radius_pos x.1).ne'
  continuous_invFun := by
    refine Continuous.prodMk (Continuous.div (by fun_prop) (by fun_prop) fun p => ?_)
      (Continuous.subtype_mk (Continuous.div (by fun_prop) (by fun_prop) fun p => ?_) _)
    all_goals exact_mod_cast norm_ne_zero_iff.2 p.2

/-- The homeomorphism `openBook` is given by the map `bookPoint`. -/
theorem coe_openBook (x : ℂ × Circle) : (openBook x).1 = bookPoint x.1 x.2 := rfl

private lemma isOpenMap_openBook : IsOpenMap fun x : ℂ × Circle => bookPoint x.1 x.2 := by
  have h : IsOpen {p : S3 | p.1.2 ≠ 0} := isOpen_ne_fun (by fun_prop) continuous_const
  exact h.isOpenMap_subtype_val.comp openBook.isOpenMap

private lemma continuous_bookPoint : Continuous fun x : ℂ × Circle => bookPoint x.1 x.2 :=
  continuous_subtype_val.comp openBook.continuous

private lemma bookPoint_inj {z z' : ℂ} {c c' : Circle} (h : bookPoint z c = bookPoint z' c') :
    z = z' ∧ c = c' :=
  Prod.ext_iff.1 (openBook.injective (a₁ := (z, c)) (a₂ := (z', c')) (Subtype.ext h))

private lemma exists_bookPoint {p : S3} (h : p.1.2 ≠ 0) : ∃ z c, bookPoint z c = p :=
  ⟨_, _, congrArg Subtype.val (openBook.apply_symm_apply ⟨p, h⟩)⟩

private lemma exp_eq_iff (t s : ℝ) :
    Circle.exp (2 * π * t) = Circle.exp (2 * π * s) ↔ ∃ k : ℤ, s = t - k := by
  rw [← Circle.coe_inj, Circle.coe_exp, Circle.coe_exp, Complex.exp_eq_exp_iff_exists_int]
  refine exists_congr fun k => ?_
  have h1 : (2 * (π : ℂ) * Complex.I) ≠ 0 := Complex.two_pi_I_ne_zero
  constructor
  · intro h
    have h2 : (2 * (π : ℂ) * Complex.I) * (t : ℂ) = (2 * (π : ℂ) * Complex.I) * (s + k) := by
      push_cast at h
      linear_combination h
    have h3 : (t : ℂ) = s + k := mul_left_cancel₀ h1 h2
    have h4 : t = s + k := by exact_mod_cast h3
    linarith
  · rintro rfl
    push_cast
    ring

/-! ## The closed braid in the open book -/

/-- The point with the coordinate `z` in the page of argument
`2 π t` lies on the closed braid if and only if `2 z - 1` is one of the places of the marked points
at the time `t`. -/
theorem bookPoint_mem_closedBraid (w : BraidWord 3) (hw : w ≠ []) (z : ℂ) (t : ℝ) :
    bookPoint z (Circle.exp (2 * π * t)) ∈ closedBraid w ↔
      2 * z - 1 ∈ braidPath w hw t '' markedPoints := by
  have hz : (2 * z - 1 + 1) / 2 = z := by ring
  constructor
  · rintro ⟨t', ht', ζ, hζ, r, hr, h1, h2⟩
    have h3 : bookPoint ζ (Circle.exp (2 * π * t')) = bookPoint z (Circle.exp (2 * π * t)) := by
      have h0 : (bookPoint z (Circle.exp (2 * π * t))).1.2 ≠ 0 := bookPoint_snd_ne _ _
      have h4 : ‖(bookPoint z (Circle.exp (2 * π * t))).1.2‖ = r := by
        rw [h2, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real,
          Real.norm_of_nonneg hr.le, mul_one]
      have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
      have h5 := openBook.apply_symm_apply ⟨_, h0⟩
      refine (congrArg (fun x => (openBook x).1) (a₁ := (ζ, Circle.exp (2 * π * t')))
        (Prod.ext ?_ (Subtype.ext ?_))).trans (congrArg Subtype.val h5)
      · change ζ = (bookPoint z (Circle.exp (2 * π * t))).1.1 / _
        rw [h4, h1]; field_simp
      · change (Circle.exp (2 * π * t') : ℂ) = (bookPoint z (Circle.exp (2 * π * t))).1.2 / _
        rw [h4, h2, Circle.coe_exp]; field_simp
    obtain ⟨h4, h5⟩ := bookPoint_inj h3
    obtain ⟨k, hk⟩ := (exp_eq_iff _ _).1 h5
    have h6 : t = t' + (-k : ℤ) := by rw [hk]; push_cast; ring
    rw [h6, image_braidPath_add, image_braidPath w hw ht', Set.mem_ofPred_eq, hz, ← h4]
    exact hζ
  · intro h
    have h1 : t = Int.fract t + (⌊t⌋ : ℤ) := (Int.fract_add_floor t).symm
    have ht : Int.fract t ∈ Set.Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
    rw [h1, image_braidPath_add, image_braidPath w hw ht, Set.mem_ofPred_eq, hz] at h
    have h2 : Circle.exp (2 * π * t) = Circle.exp (2 * π * Int.fract t) :=
      (exp_eq_iff _ _).2 ⟨⌊t⌋, rfl⟩
    refine ⟨Int.fract t, ht, z, h, (√(1 + ‖z‖ ^ 2))⁻¹, inv_pos.2 (radius_pos z), ?_, ?_⟩
    · simp only [bookPoint]
      push_cast
      rw [div_eq_inv_mul]
    · simp only [bookPoint]
      rw [h2, Circle.coe_exp]
      push_cast
      rw [div_eq_inv_mul]

/-! ## The map from the punctured plane -/

/-- The map from the product of the punctured plane and the line into the 3-sphere that is given by
the pillow map and the path of the word. -/
def braidCover (w : BraidWord 3) (hw : w ≠ []) (p : PuncturedPlane × ℝ) : S3 :=
  bookPoint ((braidPath w hw p.2 (puncMap p.1) + 1) / 2) (Circle.exp (2 * π * p.2))

private def affineHomeo : ℂ ≃ₜ ℂ where
  toFun v := (v + 1) / 2
  invFun z := 2 * z - 1
  left_inv v := by dsimp only; ring
  right_inv z := by dsimp only; ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private lemma isOpenMap_expLine : IsOpenMap fun t : ℝ => Circle.exp (2 * π * t) :=
  isLocalHomeomorph_circleExp.isOpenMap.comp
    (Homeomorph.mulLeft₀ (2 * π) (by positivity)).isOpenMap

private lemma continuous_expLine : Continuous fun t : ℝ => Circle.exp (2 * π * t) :=
  Circle.exp.continuous.comp (by fun_prop)

private lemma braidCover_eq (w : BraidWord 3) (hw : w ≠ []) : braidCover w hw =
    (fun x : ℂ × Circle => bookPoint x.1 x.2) ∘
      Prod.map affineHomeo (fun t : ℝ => Circle.exp (2 * π * t)) ∘ Prod.swap ∘
        pathHomeo (braidPath w hw) (continuous_braidPath w hw) (continuous_braidPath_symm w hw) ∘
          Prod.swap ∘ Prod.map puncMap id := rfl

/-- The map `braidCover w` is open. -/
theorem isOpenMap_braidCover (w : BraidWord 3) (hw : w ≠ []) : IsOpenMap (braidCover w hw) := by
  rw [braidCover_eq]
  exact isOpenMap_openBook.comp ((affineHomeo.isOpenMap.prodMap isOpenMap_expLine).comp
    ((Homeomorph.prodComm ℝ ℂ).isOpenMap.comp ((Homeomorph.isOpenMap _).comp
      ((Homeomorph.prodComm ℂ ℝ).isOpenMap.comp (isOpenMap_puncMap.prodMap IsOpenMap.id)))))

/-- The map `braidCover w` is continuous. -/
theorem continuous_braidCover (w : BraidWord 3) (hw : w ≠ []) :
    Continuous (braidCover w hw) := by
  rw [braidCover_eq]
  exact continuous_bookPoint.comp ((affineHomeo.continuous.prodMap continuous_expLine).comp
    (continuous_swap.comp ((Homeomorph.continuous _).comp
      (continuous_swap.comp (continuous_puncMap.prodMap continuous_id)))))

/-- The image of `braidCover w` is the complement of the closed braid together with its axis. -/
theorem range_braidCover (w : BraidWord 3) (hw : w ≠ []) :
    Set.range (braidCover w hw) = (closedBraid w ∪ braidAxis)ᶜ := by
  have ha : ∀ v : ℂ, 2 * ((v + 1) / 2) - 1 = v := fun v => by ring
  ext p
  constructor
  · rintro ⟨⟨x, t⟩, rfl⟩ (h | h)
    · rw [braidCover, bookPoint_mem_closedBraid w hw, ha] at h
      have h1 := (braidPath w hw t).injective.mem_set_image.1 h
      have h2 : puncMap x ∈ markedPointsᶜ := range_puncMap ▸ ⟨x, rfl⟩
      exact h2 h1
    · exact bookPoint_snd_ne _ _ h
  · intro h
    obtain ⟨z, c, rfl⟩ := exists_bookPoint (p := p) fun h1 => h (Or.inr h1)
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective c
    have hθ : θ = 2 * π * (θ / (2 * π)) := by field_simp
    rw [hθ] at h ⊢
    set t := θ / (2 * π)
    have h1 : (braidPath w hw t).symm (2 * z - 1) ∈ markedPointsᶜ := fun h1 =>
      h (Or.inl ((bookPoint_mem_closedBraid w hw z t).2
        ⟨_, h1, (braidPath w hw t).apply_symm_apply _⟩))
    rw [← range_puncMap] at h1
    obtain ⟨x, hx⟩ := h1
    refine ⟨(x, t), ?_⟩
    rw [braidCover, hx, Homeomorph.apply_symm_apply]
    congr 1
    ring

/-- Two points `(x, t)` and `(y, s)` have the same image under `braidCover w` if and only if
`s = t - k` for an integer `k` and `puncMap y` is the image of `puncMap x` under the `k`-th power of
the homeomorphism at the end of the word. -/
theorem braidCover_eq_iff (w : BraidWord 3) (hw : w ≠ []) (p q : PuncturedPlane × ℝ) :
    braidCover w hw p = braidCover w hw q ↔
      ∃ k : ℤ, q.2 = p.2 - k ∧ puncMap q.1 = (wordHomeo w ^ k) (puncMap p.1) := by
  have key : ∀ k : ℤ, q.2 = p.2 - k → (braidPath w hw p.2 (puncMap p.1) =
      braidPath w hw q.2 (puncMap q.1) ↔ puncMap q.1 = (wordHomeo w ^ k) (puncMap p.1)) := by
    intro k hk
    have h1 : p.2 = q.2 + k := by linarith
    rw [h1, braidPath_add, Homeomorph.mul_apply, (braidPath w hw q.2).injective.eq_iff, eq_comm]
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := bookPoint_inj h
    obtain ⟨k, hk⟩ := (exp_eq_iff _ _).1 h2
    exact ⟨k, hk, (key k hk).1 (affineHomeo.injective h1)⟩
  · rintro ⟨k, hk, h⟩
    rw [braidCover, braidCover, (key k hk).2 h, (exp_eq_iff _ _).2 ⟨k, hk⟩]

end StableKnotVolume
