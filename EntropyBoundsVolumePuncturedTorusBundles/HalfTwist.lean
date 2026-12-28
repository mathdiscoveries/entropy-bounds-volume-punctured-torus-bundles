/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EntropyBoundsVolumePuncturedTorusBundles.PunctureLift
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Half twists and their lifts

The half twist `halfTwist s` turns the disc `|w| ≤ 4 / 3` by the angle `π s` and fixes all points
with `|w| ≥ 2`. For `s = 1` it exchanges the marked points `-1` and `1` and fixes `3`. It is covered
by a homeomorphism of the punctured plane that acts on the translations by `R`. The positive
half twist about the other pair of marked points, `1` and `3`, is the mirror image of the inverse of
`halfTwist 1`. It is covered by a homeomorphism that acts on the translations by `L⁻¹`.
-/

@[expose] public section

noncomputable section

namespace StableKnotVolume

open Real Topology
open scoped OnePoint

/-! ## The half twist -/

/-- The function that is `1` on `[0, 4 / 3]`, `0` on `[2, ∞)` and linear between. -/
def twistProfile (r : ℝ) : ℝ := min 1 (max 0 (3 / 2 * (2 - r)))

/-- The rotation of the point `w` by the angle `π s ρ`, where `ρ` is the profile at `|w|`. -/
def twistMap (s : ℝ) (w : ℂ) : ℂ :=
  Complex.exp ((π * s * twistProfile ‖w‖ : ℝ) * Complex.I) * w

private lemma continuous_twistProfile : Continuous twistProfile := by
  unfold twistProfile; fun_prop

/-- The map `(s, w) ↦ twistMap s w` is continuous. -/
theorem continuous_twistMap : Continuous fun p : ℝ × ℂ => twistMap p.1 p.2 := by
  unfold twistMap
  have h : Continuous fun p : ℝ × ℂ => twistProfile ‖p.2‖ :=
    continuous_twistProfile.comp (by fun_prop)
  fun_prop

private lemma norm_twistMap (s : ℝ) (w : ℂ) : ‖twistMap s w‖ = ‖w‖ := by
  rw [twistMap, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

private lemma twistMap_twistMap (s t : ℝ) (w : ℂ) :
    twistMap s (twistMap t w) = twistMap (s + t) w := by
  rw [twistMap, norm_twistMap, twistMap, twistMap, ← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast; ring

private lemma twistMap_zero (w : ℂ) : twistMap 0 w = w := by simp [twistMap]

/-- The half twist, as a path of homeomorphisms of the plane. -/
def halfTwist (s : ℝ) : ℂ ≃ₜ ℂ where
  toFun := twistMap s
  invFun := twistMap (-s)
  left_inv w := by rw [twistMap_twistMap, neg_add_cancel, twistMap_zero]
  right_inv w := by rw [twistMap_twistMap, add_neg_cancel, twistMap_zero]
  continuous_toFun := continuous_twistMap.comp (by fun_prop : Continuous fun w : ℂ => (s, w))
  continuous_invFun := continuous_twistMap.comp (by fun_prop : Continuous fun w : ℂ => (-s, w))

/-- The homeomorphism `halfTwist s` is given by the map `twistMap s`. -/
theorem halfTwist_apply (s : ℝ) (w : ℂ) : halfTwist s w = twistMap s w := rfl

/-- The inverse of `halfTwist s` is `halfTwist (-s)`. -/
theorem halfTwist_symm (s : ℝ) : (halfTwist s).symm = halfTwist (-s) :=
  Homeomorph.ext fun _ => rfl

/-- The homeomorphism `halfTwist 0` is the identity. -/
theorem halfTwist_zero : halfTwist 0 = 1 := Homeomorph.ext twistMap_zero

private lemma twistProfile_of_le {r : ℝ} (h : r ≤ 4 / 3) : twistProfile r = 1 :=
  min_eq_left (le_max_of_le_right (by linarith))

private lemma twistProfile_of_ge {r : ℝ} (h : 2 ≤ r) : twistProfile r = 0 := by
  rw [twistProfile, max_eq_left (by linarith), min_eq_right zero_le_one]

/-- The images of the marked points under the half twist. -/
theorem image_twist (s : ℝ) : halfTwist s '' markedPoints =
    {-Complex.exp ((π * s : ℝ) * Complex.I), Complex.exp ((π * s : ℝ) * Complex.I), 3} := by
  have h1 : halfTwist s (-1) = -Complex.exp ((π * s : ℝ) * Complex.I) := by
    rw [halfTwist_apply, twistMap, norm_neg, norm_one, twistProfile_of_le (by norm_num), mul_one]
    ring
  have h2 : halfTwist s 1 = Complex.exp ((π * s : ℝ) * Complex.I) := by
    rw [halfTwist_apply, twistMap, norm_one, twistProfile_of_le (by norm_num), mul_one, mul_one]
  have h3 : halfTwist s 3 = 3 := by
    rw [halfTwist_apply, twistMap, twistProfile_of_ge (by norm_num)]
    simp
  rw [markedPoints, Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton, h1, h2, h3]

/-- The half twist by the angle `π` preserves the set of marked points. -/
theorem image_twist_one : halfTwist 1 '' markedPoints = markedPoints := by
  rw [image_twist, mul_one, Complex.exp_pi_mul_I, neg_neg, Set.insert_comm]
  rfl

/-! ## The shear -/

private def bend (s : ℝ) : ℝ := max 0 (3 * s - 2) - max 0 (-3 * s - 2)

private def shiftFun (y : ℝ) : ℝ :=
  if 0 ≤ cos (π * y) then y - arcsin (sin (π * y)) / π
  else y + arcsin (sin (π * y)) / π - bend (sin (π * y))

private lemma continuous_shiftFun : Continuous shiftFun := by
  have h1 : Continuous fun y : ℝ => arcsin (sin (π * y)) / π :=
    (continuous_arcsin.comp (by fun_prop)).div_const _
  have h2 : Continuous fun y : ℝ => bend (sin (π * y)) := by unfold bend; fun_prop
  refine Continuous.if_le (continuous_id.sub h1) ((continuous_id.add h1).sub h2) continuous_const
    (by fun_prop) fun y hy => ?_
  have h3 : sin (π * y) = 1 ∨ sin (π * y) = -1 := by
    have h := sin_sq_add_cos_sq (π * y)
    rw [← hy] at h
    have h' : (sin (π * y) - 1) * (sin (π * y) + 1) = 0 := by linarith
    exact (mul_eq_zero.1 h').imp (fun h => by linarith) fun h => by linarith
  have h4 : π / 2 / π = 1 / 2 := by field_simp
  rcases h3 with h3 | h3 <;> rw [h3]
  · rw [arcsin_one, h4, bend, max_eq_right (by norm_num), max_eq_left (by norm_num)]
    ring
  · rw [arcsin_neg_one, neg_div, h4, bend, max_eq_left (by norm_num), max_eq_right (by norm_num)]
    ring

private lemma shiftFun_add (y : ℝ) (n : ℤ) : shiftFun (y + 2 * n) = shiftFun y + 2 * n := by
  unfold shiftFun
  rw [cos_pi_shift, sin_pi_shift]
  split_ifs <;> ring

private lemma shiftFun_neg (y : ℝ) : shiftFun (-y) = -shiftFun y := by
  unfold shiftFun
  rw [mul_neg, cos_neg, sin_neg, arcsin_neg]
  have : bend (-sin (π * y)) = -bend (sin (π * y)) := by
    unfold bend
    rw [neg_sub, show 3 * -sin (π * y) - 2 = -3 * sin (π * y) - 2 by ring,
      show -3 * -sin (π * y) - 2 = 3 * sin (π * y) - 2 by ring]
  rw [this]
  split_ifs <;> ring

private lemma exists_int_shift {y : ℝ} (h : 0 ≤ cos (π * y)) :
    ∃ n : ℤ, y - arcsin (sin (π * y)) / π = 2 * n := by
  set b := arcsin (sin (π * y)) / π with hb
  have h1 : π * b = arcsin (sin (π * y)) := mul_div_cancel₀ _ pi_ne_zero
  have h2 : sin (π * b) = sin (π * y) := by
    rw [h1, sin_arcsin (neg_one_le_sin _) (sin_le_one _)]
  have h3 : cos (π * b) = cos (π * y) := by
    refine (sq_eq_sq₀ (by rw [h1]; exact cos_arcsin_nonneg _) h).1 ?_
    rw [cos_sq', cos_sq', h2]
  obtain ⟨n, hn | hn⟩ := exists_int_of_cos_pi_eq h3
  · exact ⟨n, by linarith⟩
  · have h4 : sin (π * y) = 0 := by
      have : sin (π * y) = -sin (π * b) := by
        conv_lhs => rw [hn]
        rw [sin_pi_shift, mul_neg, sin_neg]
      linarith
    have h5 : b = 0 := by rw [hb, h4, arcsin_zero, zero_div]
    exact ⟨n, by linarith⟩

private lemma exists_int_shift' {y : ℝ} (h : cos (π * y) < 0) :
    ∃ n : ℤ, y + arcsin (sin (π * y)) / π = 2 * n + 1 := by
  have h1 : π * (1 - y) = π - π * y := by ring
  obtain ⟨n, hn⟩ := exists_int_shift (y := 1 - y) (by rw [h1, cos_pi_sub]; linarith)
  rw [h1, sin_pi_sub] at hn
  exact ⟨-n, by push_cast; linarith⟩

private def shear : (Fin 2 → ℝ) ≃ₜ (Fin 2 → ℝ) where
  toFun p := ![p 0 + shiftFun (p 1), p 1]
  invFun p := ![p 0 - shiftFun (p 1), p 1]
  left_inv p := by funext i; fin_cases i <;> simp
  right_inv p := by funext i; fin_cases i <;> simp
  continuous_toFun := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact (continuous_apply 0).add (continuous_shiftFun.comp (continuous_apply 1))
    · exact continuous_apply 1
  continuous_invFun := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact (continuous_apply 0).sub (continuous_shiftFun.comp (continuous_apply 1))
    · exact continuous_apply 1

private lemma twistInfty_reflect {u : ℂ} (h : ‖u‖ ≤ 1) :
    (halfTwist 1).onePointCongr (reflectInfty u) = reflectInfty u := by
  unfold reflectInfty
  split_ifs with h0
  · rfl
  · change ((twistMap 1 _ : ℂ) : OnePoint ℂ) = _
    have h1 : 0 < ‖u‖ := norm_pos_iff.2 h0
    rw [twistMap, twistProfile_of_ge, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
      one_mul]
    rw [norm_div, RCLike.norm_conj, le_div_iff₀ h1]
    norm_num
    linarith

private lemma twist_inner {x y : ℝ} (hc : cos (π * y) < 0) :
    4 / 3 * slitMap 0 (3 / 4) (x + shiftFun y) (3 / 2 * sin (π * y)) =
      twistMap 1 (4 / 3 * slitMap 0 (3 / 4) x (3 / 2 * sin (π * y))) := by
  obtain ⟨n, hn⟩ := exists_int_shift' hc
  have hs : shiftFun y = 2 * n + 1 - bend (sin (π * y)) := by
    rw [shiftFun, ite_eq_right (by linarith), hn]
  have h1 := abs_le.1 (abs_sin_le_one (π * y))
  rw [hs]
  set s := sin (π * y)
  set u := slitMap 0 (3 / 4) x (3 / 2 * s) with hu
  have hnorm : ‖(4 / 3 * u : ℂ)‖ = 4 / 3 * ‖u‖ := by rw [norm_mul]; norm_num
  rcases le_or_gt |3 / 2 * s| 1 with h2 | h2
  · have h3 := abs_le.1 h2
    have h4 : bend s = 0 := by
      rw [bend, max_eq_left (by linarith), max_eq_left (by linarith), sub_zero]
    have h5 : ‖u‖ ≤ 1 := norm_slitMap_le (by norm_num) (by rw [abs_zero]; norm_num) x le_rfl h2
    rw [twistMap, hnorm, twistProfile_of_le (by linarith), mul_one, mul_one, Complex.exp_pi_mul_I,
      h4, sub_zero]
    have h6 : π * (x + (2 * n + 1)) = π * (x + 2 * n) + π := by ring
    have h7 : slitMap 0 (3 / 4) (x + (2 * n + 1)) (3 / 2 * s) = -u := by
      rw [hu, slitMap, slitMap, h6, cos_add_pi, sin_add_pi, cos_pi_shift, sin_pi_shift]
      apply Complex.ext
      · rw [Complex.neg_re]; ring
      · rw [Complex.neg_im]; ring
    rw [h7]; ring
  · have h3 : ‖u‖ = |3 / 2 * s| := norm_slitMap_of_one_le _ _ _ h2.le
    have h5 : (4 / 3 : ℂ) = ((4 / 3 : ℝ) : ℂ) := by push_cast; rfl
    rw [twistMap, hnorm, h3]
    rcases lt_or_ge s 0 with h4 | h4
    · have h6 : |3 / 2 * s| = -(3 / 2 * s) := abs_of_neg (by linarith)
      rw [h6] at h2
      have h7 : bend s = 3 * s + 2 := by
        rw [bend, max_eq_left (by linarith), max_eq_right (by linarith)]; ring
      have h8 : twistProfile (4 / 3 * |3 / 2 * s|) = 3 + 3 * s := by
        rw [h6, twistProfile, max_eq_right (by linarith), min_eq_right (by linarith)]; ring
      have h9 : π * (x + (2 * n + 1 - (3 * s + 2))) =
          π * (x + 2 * (n + 1 : ℤ)) - π * (3 + 3 * s) := by push_cast; ring
      rw [h7, h8, mul_one, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hu,
        slitMap, slitMap, h9, cos_sub, sin_sub, cos_pi_shift, sin_pi_shift, h6,
        max_eq_right (by linarith), h5]
      apply Complex.ext <;>
        simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] <;> ring
    · have h6 : |3 / 2 * s| = 3 / 2 * s := abs_of_nonneg (by linarith)
      rw [h6] at h2
      have h7 : bend s = 3 * s - 2 := by
        rw [bend, max_eq_right (by linarith), max_eq_left (by linarith)]; ring
      have h8 : twistProfile (4 / 3 * |3 / 2 * s|) = 3 - 3 * s := by
        rw [h6, twistProfile, max_eq_right (by linarith), min_eq_right (by linarith)]; ring
      have h9 : π * (x + (2 * n + 1 - (3 * s - 2))) =
          π * (x + 2 * n) + π * (3 - 3 * s) := by ring
      rw [h7, h8, mul_one, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hu,
        slitMap, slitMap, h9, cos_add, sin_add, cos_pi_shift, sin_pi_shift, h6,
        max_eq_right (by linarith), h5]
      apply Complex.ext <;>
        simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] <;> ring

private lemma pillowMap_shear (p : Fin 2 → ℝ) :
    pillowMap (shear p) = (halfTwist 1).onePointCongr (pillowMap p) := by
  have h1 : shear p 1 = p 1 := rfl
  have h0 : shear p 0 = p 0 + shiftFun (p 1) := rfl
  by_cases hc : 0 ≤ cos (π * p 1)
  · obtain ⟨n, hn⟩ := exists_int_shift hc
    have h2 : shiftFun (p 1) = 2 * n := by rw [shiftFun, ite_eq_left hc, hn]
    have h3 : pillowMap p = pillowMap (shear p) := by
      refine (pillowMap_eq_iff _ _).2 ⟨![n, 0], 1, Or.inl rfl, fun i => ?_⟩
      fin_cases i
      · change shear p 0 = _
        rw [h0, h2]; simp
      · change shear p 1 = _
        rw [h1]; simp
    rw [← h3, pillowMap, ite_eq_left hc, twistInfty_reflect]
    exact norm_slitMap_le (by norm_num) (by rw [abs_of_pos] <;> norm_num) _ le_rfl
      (abs_sin_le_one _)
  · rw [pillowMap, pillowMap, h1, ite_eq_right hc, ite_eq_right hc, innerMap, innerMap, h0, h1,
      twist_inner (not_le.1 hc)]
    rfl

/-- The half twist by the angle `π` has a lift with the matrix `R`. -/
theorem hasLift_twist : HasLift (halfTwist 1) matR := by
  refine hasLift_of_plane image_twist_one shear pillowMap_shear (fun p q n h i => ?_)
    fun p q h i => ?_
  · have h1 : shiftFun (q 1) = shiftFun (p 1) + 2 * n 1 := by rw [h 1, shiftFun_add]
    fin_cases i
    · change q 0 + shiftFun (q 1) = p 0 + shiftFun (p 1) + _
      rw [h1, h 0, Fin.sum_univ_two]
      simp [matR]
      ring
    · change q 1 = p 1 + _
      rw [h 1, Fin.sum_univ_two]
      simp [matR]
  · have h1 : shiftFun (q 1) = -shiftFun (p 1) := by rw [h 1, shiftFun_neg]
    fin_cases i
    · change q 0 + shiftFun (q 1) = -(p 0 + shiftFun (p 1))
      rw [h1, h 0]; ring
    · exact h 1

/-! ## The letters -/

/-- The path of homeomorphisms of the plane that performs a letter of a braid word on three strands.
In the coordinate `w = 2 ζ - 1` the positions `0`, `1`, `2` are the points `-1`, `1`, `3`. -/
def letterHomeo (a : Fin (3 - 1) × Bool) (s : ℝ) : ℂ ≃ₜ ℂ :=
  if a.1.val = 0 then halfTwist (if a.2 then s else -s)
  else mirrorPlane * halfTwist (if a.2 then -s else s) * mirrorPlane

/-- The matrix of a letter: `R` for the letter `s₁`, `L⁻¹` for `s₂`, and the inverses. -/
def braidLetterMat (a : Fin (3 - 1) × Bool) : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  if a.1.val = 0 then (if a.2 then matR else matR⁻¹) else (if a.2 then matL⁻¹ else matL)

/-- The path of a letter starts at the identity. -/
theorem letterHomeo_zero (a : Fin (3 - 1) × Bool) : letterHomeo a 0 = 1 := by
  have h : mirrorPlane * mirrorPlane = 1 := Homeomorph.ext mirrorPlane_mirrorPlane
  unfold letterHomeo
  simp only [neg_zero, ite_self, halfTwist_zero, mul_one, h]

private lemma twist_neg (s : ℝ) : halfTwist (-s) = (halfTwist s)⁻¹ := (halfTwist_symm s).symm

/-- After a complete letter the homeomorphism has a lift with the matrix of the letter. -/
theorem hasLift_letterHomeo (a : Fin (3 - 1) × Bool) :
    HasLift (letterHomeo a 1) (braidLetterMat a) := by
  have h1 := hasLift_twist
  have h2 : HasLift (halfTwist (-1)) matR⁻¹ := by rw [twist_neg]; exact h1.inv
  unfold letterHomeo braidLetterMat
  split_ifs
  · exact h1
  · exact h2
  · exact h2.mirrorPlane (by decide)
  · exact h1.mirrorPlane (by decide)

/-- The path of a letter is continuous in both variables. -/
theorem continuous_letterHomeo (a : Fin (3 - 1) × Bool) :
    Continuous fun p : ℝ × ℂ => letterHomeo a p.1 p.2 := by
  have h1 : Continuous fun p : ℝ × ℂ => halfTwist p.1 p.2 := continuous_twistMap
  have h2 : Continuous fun p : ℝ × ℂ => halfTwist (-p.1) p.2 :=
    h1.comp (by fun_prop : Continuous fun p : ℝ × ℂ => (-p.1, p.2))
  have h3 : ∀ {f : ℝ × ℂ → ℂ}, Continuous f →
      Continuous fun p : ℝ × ℂ => mirrorPlane (f (p.1, mirrorPlane p.2)) := fun {f} hf =>
    mirrorPlane.continuous.comp (hf.comp (continuous_fst.prodMk
      (mirrorPlane.continuous.comp continuous_snd)))
  unfold letterHomeo
  split_ifs
  · exact h1
  · exact h2
  · exact h3 h2
  · exact h3 h1

/-- The inverse of `letterHomeo a s` is `letterHomeo a (-s)`. -/
theorem letterHomeo_symm (a : Fin (3 - 1) × Bool) (s : ℝ) :
    (letterHomeo a s).symm = letterHomeo a (-s) := by
  have h : mirrorPlane⁻¹ = mirrorPlane := Homeomorph.ext fun _ => rfl
  change (letterHomeo a s)⁻¹ = _
  unfold letterHomeo
  split_ifs
  all_goals simp only [mul_inv_rev, h, twist_neg, inv_inv, mul_assoc]

/-- During a letter `(i, ε)` the marked points are at `2 ζ - 1` for the points `ζ` of the braid: the
two points at the distance `1 / 2` from `i + 1 / 2` in the directions `± exp (± i π s)`, and the
position `j ≠ i, i + 1`. -/
theorem image_letterHomeo (a : Fin (3 - 1) × Bool) (s : ℝ) : letterHomeo a s '' markedPoints =
    {w | (∃ j : Fin 3, j.val ≠ a.1.val ∧ j.val ≠ a.1.val + 1 ∧ (w + 1) / 2 = (j.val : ℂ)) ∨
      ∃ δ : ℂ, (δ = 1 / 2 ∨ δ = -1 / 2) ∧ (w + 1) / 2 = (a.1.val : ℂ) + 1 / 2 +
        δ * Complex.exp (((if a.2 then 1 else -1) * π * s : ℝ) * Complex.I)} := by
  obtain ⟨i, ε⟩ := a
  have key : ∀ e : ℂ, {w : ℂ | ∃ δ : ℂ, (δ = 1 / 2 ∨ δ = -1 / 2) ∧
      (w + 1) / 2 = (i.val : ℂ) + 1 / 2 + δ * e} = {2 * i.val - e, 2 * i.val + e} := by
    intro e
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨δ, rfl | rfl, h⟩
      · right; linear_combination 2 * h
      · left; linear_combination 2 * h
    · rintro (h | h)
      · exact ⟨-1 / 2, Or.inr rfl, by rw [h]; ring⟩
      · exact ⟨1 / 2, Or.inl rfl, by rw [h]; ring⟩
  have h01 : i.val = 0 ∨ i.val = 1 := by have := i.2; omega
  have hsign : ∀ t : ℝ, (if ε then (1 : ℝ) else -1) * π * t =
      π * (if ε then t else -t) := fun t => by
    split_ifs <;> ring
  rw [Set.ofPred_or, key, hsign]
  rcases h01 with h | h
  · have h3 : {w : ℂ | ∃ j : Fin 3, j.val ≠ i.val ∧ j.val ≠ i.val + 1 ∧
        (w + 1) / 2 = (j.val : ℂ)} = {3} := by
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, h]
      constructor
      · rintro ⟨j, h1, h2, h3⟩
        have : j.val = 2 := by have := j.2; omega
        rw [this] at h3
        push_cast at h3
        linear_combination 2 * h3
      · rintro rfl
        exact ⟨2, by norm_num, by norm_num, by norm_num⟩
    rw [h3, h, letterHomeo, ite_eq_left h, image_twist]
    ext w
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_union, Nat.cast_zero, mul_zero,
      zero_sub, zero_add]
    tauto
  · have h3 : {w : ℂ | ∃ j : Fin 3, j.val ≠ i.val ∧ j.val ≠ i.val + 1 ∧
        (w + 1) / 2 = (j.val : ℂ)} = {-1} := by
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, h]
      constructor
      · rintro ⟨j, h1, h2, h3⟩
        have : j.val = 0 := by have := j.2; omega
        rw [this] at h3
        push_cast at h3
        linear_combination 2 * h3
      · rintro rfl
        exact ⟨0, by norm_num, by norm_num, by norm_num⟩
    have h4 : ∀ t : ℝ, mirrorPlane (Complex.exp ((π * t : ℝ) * Complex.I)) =
        2 - Complex.exp ((π * -t : ℝ) * Complex.I) := fun t => by
      rw [mirrorPlane_apply, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
      congr 2
      push_cast; ring
    have h5 : ∀ t : ℝ, mirrorPlane (-Complex.exp ((π * t : ℝ) * Complex.I)) =
        2 + Complex.exp ((π * -t : ℝ) * Complex.I) := fun t => by
      have := h4 t
      rw [mirrorPlane_apply] at this ⊢
      rw [map_neg]
      linear_combination -this
    have h6 : mirrorPlane 3 = -1 := by rw [mirrorPlane_apply, Complex.conj_ofNat]; norm_num
    have h7 : -(if ε then -s else s) = if ε then s else -s := by split_ifs <;> simp
    have h8 : (letterHomeo (i, ε) s : ℂ → ℂ) '' markedPoints =
        mirrorPlane '' (halfTwist (if ε then -s else s) '' (mirrorPlane '' markedPoints)) := by
      rw [letterHomeo, ite_eq_right (by rw [h]; exact one_ne_zero), ← Set.image_comp,
        ← Set.image_comp]
      rfl
    rw [h8, image_mirror, image_twist, Set.image_insert_eq, Set.image_insert_eq,
      Set.image_singleton, h4, h5, h6, h7, h3, h]
    ext w
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_union, Nat.cast_one, mul_one]
    tauto

end StableKnotVolume
