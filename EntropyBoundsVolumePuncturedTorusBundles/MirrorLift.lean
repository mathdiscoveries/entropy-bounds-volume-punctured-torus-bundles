/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EntropyBoundsVolumePuncturedTorusBundles.SquareFold
public import Mathlib.Topology.Homeomorph.Lemmas

/-!
# The mirror image of the pillow map

The pillow map sends the unit square homeomorphically onto the closed lower half plane together with
`∞`. The reflection `w ↦ 2 - conj w` of `ℂ` exchanges `-1` and `3` and fixes `1`. After the
exchange of the two coordinates of the plane it is covered by a homeomorphism of the plane that
commutes with the maps `p ↦ ± p + 2 n`, `n ∈ ℤ²`. The theorem `exists_mirrorLift` gives it.
-/

@[expose] public section

noncomputable section

namespace StableKnotVolume

open Real Topology
open scoped OnePoint

/-! ## Values on the edges of the unit square -/

private def onNeg (z : OnePoint ℂ) : Prop := ∀ w : ℂ, z = w → w.im = 0 ∧ w.re ≤ -1
private def onMid (z : OnePoint ℂ) : Prop := ∃ r : ℝ, z = ((r : ℂ) : OnePoint ℂ) ∧ -1 ≤ r ∧ r ≤ 1
private def onOne (z : OnePoint ℂ) : Prop := ∃ r : ℝ, z = ((r : ℂ) : OnePoint ℂ) ∧ 1 ≤ r ∧ r ≤ 3
private def onPos (z : OnePoint ℂ) : Prop := ∀ w : ℂ, z = w → w.im = 0 ∧ 3 ≤ w.re

private lemma reflectInfty_ofReal {r : ℝ} (h : r ≠ 0) :
    reflectInfty (r : ℂ) = (((2 / r : ℝ) : ℂ) : OnePoint ℂ) := by
  rw [reflectInfty, ite_eq_right (by exact_mod_cast h), Complex.conj_ofReal]
  push_cast; rfl

private lemma reflectInfty_zero : reflectInfty 0 = ∞ := ite_eq_left rfl

private lemma pillow_left {p : Fin 2 → ℝ} (h : p 0 = 0) : onNeg (pillowMap p) := by
  intro w hw
  have hs := abs_sin_le_one (π * p 1)
  have hs0 := abs_nonneg (sin (π * p 1))
  unfold pillowMap at hw
  split_ifs at hw with hc
  · have h1 : outerMap p = ((-|sin (π * p 1)| : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [outerMap, slitMap, h]
    rw [h1] at hw
    rcases hs0.eq_or_lt with h2 | h2
    · rw [← h2, neg_zero, Complex.ofReal_zero, reflectInfty_zero] at hw
      exact (OnePoint.infty_ne_coe _ hw).elim
    · rw [reflectInfty_ofReal (by linarith)] at hw
      rw [← OnePoint.coe_injective hw, Complex.ofReal_im, Complex.ofReal_re]
      refine ⟨rfl, ?_⟩
      rw [div_le_iff_of_neg (by linarith)]
      linarith
  · rw [← OnePoint.coe_injective hw]
    set q := |3 / 2 * sin (π * p 1)|
    have h2 : (4 / 3 * innerMap p : ℂ) = ((4 / 3 * (max (1 - q) 0 * (-(3 / 4)) - q) : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [innerMap, slitMap, h, q]
    rw [h2, Complex.ofReal_im, Complex.ofReal_re]
    refine ⟨rfl, ?_⟩
    have := abs_nonneg (3 / 2 * sin (π * p 1))
    rcases le_total (1 - q) 0 with h3 | h3
    · rw [max_eq_right h3]; linarith
    · rw [max_eq_left h3]; linarith

private lemma pillow_right {p : Fin 2 → ℝ} (h : p 0 = 1) : onOne (pillowMap p) := by
  have hs := abs_sin_le_one (π * p 1)
  have hs0 := abs_nonneg (sin (π * p 1))
  unfold pillowMap
  split_ifs with hc
  · set q := |sin (π * p 1)|
    have h1 : outerMap p = ((max (1 - q) 0 * (1 / 3 + 1 / 3) + q : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [outerMap, slitMap, h, q]
    rw [max_eq_left (by linarith)] at h1
    have h2 : 0 < (1 - q) * (1 / 3 + 1 / 3) + q := by linarith
    rw [h1, reflectInfty_ofReal h2.ne']
    refine ⟨_, rfl, ?_, ?_⟩
    · rw [le_div_iff₀ h2]; linarith
    · rw [div_le_iff₀ h2]; linarith
  · set q := |3 / 2 * sin (π * p 1)| with hq
    have h2 : (4 / 3 * innerMap p : ℂ) = ((4 / 3 * (max (1 - q) 0 * (3 / 4) + q) : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [innerMap, slitMap, h, q]
    refine ⟨_, congrArg _ h2, ?_, ?_⟩
    all_goals
      have h3 : q ≤ 3 / 2 := by rw [hq, abs_mul, abs_of_pos (by norm_num)]; linarith
      have h4 : 0 ≤ q := abs_nonneg _
      rcases le_total (1 - q) 0 with h3 | h3
      · rw [max_eq_right h3]; linarith
      · rw [max_eq_left h3]; linarith

private lemma pillow_top {p : Fin 2 → ℝ} (h : p 1 = 1) : onMid (pillowMap p) := by
  have hc : ¬0 ≤ cos (π * p 1) := by rw [h]; simp
  rw [pillowMap, ite_eq_right hc]
  have h2 : (4 / 3 * innerMap p : ℂ) = ((-cos (π * p 0) : ℝ) : ℂ) := by
    simp only [innerMap, slitMap, h]
    generalize cos (π * p 0) = c
    apply Complex.ext <;> simp
    ring
  refine ⟨_, congrArg _ h2, ?_, ?_⟩
  · linarith [cos_le_one (π * p 0)]
  · linarith [neg_one_le_cos (π * p 0)]

private lemma pillow_bottom {p : Fin 2 → ℝ} (h : p 1 = 0) : onPos (pillowMap p) := by
  intro w hw
  have hc : 0 ≤ cos (π * p 1) := by rw [h]; simp
  rw [pillowMap, ite_eq_left hc] at hw
  have h1 : outerMap p = (((1 - cos (π * p 0)) / 3 : ℝ) : ℂ) := by
    simp only [outerMap, slitMap, h]
    generalize cos (π * p 0) = c
    apply Complex.ext <;> simp
    ring
  rw [h1] at hw
  have h2 := cos_le_one (π * p 0)
  have h3 := neg_one_le_cos (π * p 0)
  rcases h2.eq_or_lt with h4 | h4
  · rw [h4, sub_self, zero_div, Complex.ofReal_zero, reflectInfty_zero] at hw
    exact (OnePoint.infty_ne_coe _ hw).elim
  · have h5 : 0 < (1 - cos (π * p 0)) / 3 := by linarith
    rw [reflectInfty_ofReal h5.ne'] at hw
    rw [← OnePoint.coe_injective hw, Complex.ofReal_im, Complex.ofReal_re]
    refine ⟨rfl, ?_⟩
    rw [le_div_iff₀ h5]
    linarith

/-- The imaginary part of the pillow map is a negative multiple of `sin (π p₀) sin (π p₁)`. -/
private lemma pillow_im {p : Fin 2 → ℝ} {w : ℂ} (h : pillowMap p = w) :
    ∃ k > 0, w.im = -(k * (sin (π * p 0) * sin (π * p 1))) := by
  unfold pillowMap at h
  split_ifs at h
  · unfold reflectInfty at h
    split_ifs at h with h1
    · exact (OnePoint.infty_ne_coe _ h).elim
    · rw [← OnePoint.coe_injective h]
      refine ⟨2 / Complex.normSq (outerMap p), div_pos two_pos (Complex.normSq_pos.2 h1), ?_⟩
      have h2 : (outerMap p).im = -(sin (π * p 1) * sin (π * p 0)) := rfl
      rw [Complex.div_im, Complex.conj_im, Complex.conj_re, Complex.normSq_conj, h2]
      simp
      ring
  · rw [← OnePoint.coe_injective h]
    refine ⟨2, two_pos, ?_⟩
    simp [innerMap, slitMap]
    ring

/-! ## The unit square and the lower half plane -/

private lemma square_injective {a b : UnitSquare} (h : pillowMap a.1 = pillowMap b.1) : a = b := by
  obtain ⟨h0, h1, -⟩ := (pillowEq_iff _ _).1 ((pillowMap_eq_iff _ _).1 h)
  have key : ∀ i, cos (π * a.1 i) = cos (π * b.1 i) → a.1 i = b.1 i := by
    intro i hi
    have ha : a.1 i ≤ 1 := a.2.2 i
    have hb : b.1 i ≤ 1 := b.2.2 i
    refine mul_left_cancel₀ pi_ne_zero (injOn_cos ⟨?_, ?_⟩ ⟨?_, ?_⟩ hi)
    · exact mul_nonneg pi_pos.le (a.2.1 i)
    · nlinarith [pi_pos]
    · exact mul_nonneg pi_pos.le (b.2.1 i)
    · nlinarith [pi_pos]
  refine Subtype.ext (funext fun i => ?_)
  fin_cases i
  · exact key 0 h0
  · exact key 1 h1

private lemma sin_nonneg_square (a : UnitSquare) (i : Fin 2) : 0 ≤ sin (π * a.1 i) := by
  have ha : a.1 i ≤ 1 := a.2.2 i
  exact sin_nonneg_of_nonneg_of_le_pi (mul_nonneg pi_pos.le (a.2.1 i)) (by nlinarith [pi_pos])

private def corner (x y : ℝ) (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1) : UnitSquare :=
  ⟨![x, y], fun i => by fin_cases i <;> simp [hx, hy], fun i => by fin_cases i <;> simp [hx, hy]⟩

private lemma edge_cases (a : UnitSquare) (h : ∀ w : ℂ, pillowMap a.1 = w → w.im = 0) :
    a.1 0 = 0 ∨ a.1 0 = 1 ∨ a.1 1 = 0 ∨ a.1 1 = 1 := by
  have h01 : ∀ i, sin (π * a.1 i) = 0 → a.1 i = 0 ∨ a.1 i = 1 := by
    intro i hi
    obtain ⟨k, hk⟩ := exists_int_of_sin_pi_eq_zero hi
    have h0 : 0 ≤ a.1 i := a.2.1 i
    have h1 : a.1 i ≤ 1 := a.2.2 i
    rw [hk] at h0 h1
    have h2 : 0 ≤ k := by exact_mod_cast h0
    have h3 : k ≤ 1 := by exact_mod_cast h1
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · left; simpa using hk
    · right; simpa using hk
  by_cases hi : pillowMap a.1 = ∞
  · have : a = corner 0 0 (by norm_num) (by norm_num) :=
      square_injective (hi.trans pillowMap_zero_zero.symm)
    left; rw [this]; rfl
  · obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 hi
    obtain ⟨k, hk, h2⟩ := pillow_im hw.symm
    rw [h w hw.symm] at h2
    have h2' : k * (sin (π * a.1 0) * sin (π * a.1 1)) = 0 := by linarith
    have h3 : sin (π * a.1 0) * sin (π * a.1 1) = 0 := (mul_eq_zero.1 h2').resolve_left hk.ne'
    rcases mul_eq_zero.1 h3 with h4 | h4
    · rcases h01 0 h4 with h5 | h5 <;> simp [h5]
    · rcases h01 1 h4 with h5 | h5 <;> simp [h5]

private lemma onNeg_iff (a : UnitSquare) : onNeg (pillowMap a.1) ↔ a.1 0 = 0 := by
  refine ⟨fun h => ?_, pillow_left⟩
  rcases edge_cases a fun w hw => (h w hw).1 with h1 | h1 | h1 | h1
  · exact h1
  · obtain ⟨r, hr, h2, -⟩ := pillow_right h1
    have := (h _ hr).2
    rw [Complex.ofReal_re] at this
    linarith
  · by_cases hi : pillowMap a.1 = ∞
    · rw [square_injective (b := corner 0 0 (by norm_num) (by norm_num))
        (hi.trans pillowMap_zero_zero.symm)]; rfl
    · obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 hi
      linarith [(h w hw.symm).2, (pillow_bottom h1 w hw.symm).2]
  · obtain ⟨r, hr, h2, -⟩ := pillow_top h1
    have h3 := (h _ hr).2
    rw [Complex.ofReal_re] at h3
    have h4 : r = -1 := le_antisymm h3 h2
    rw [square_injective (b := corner 0 1 (by norm_num) (by norm_num))
      (hr.trans (by rw [h4]; exact (pillowMap_zero_one.trans (by norm_num)).symm))]; rfl

private lemma onPos_iff (a : UnitSquare) : onPos (pillowMap a.1) ↔ a.1 1 = 0 := by
  refine ⟨fun h => ?_, pillow_bottom⟩
  rcases edge_cases a fun w hw => (h w hw).1 with h1 | h1 | h1 | h1
  · by_cases hi : pillowMap a.1 = ∞
    · rw [square_injective (b := corner 0 0 (by norm_num) (by norm_num))
        (hi.trans pillowMap_zero_zero.symm)]; rfl
    · obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 hi
      linarith [(h w hw.symm).2, (pillow_left h1 w hw.symm).2]
  · obtain ⟨r, hr, -, h2⟩ := pillow_right h1
    have h3 := (h _ hr).2
    rw [Complex.ofReal_re] at h3
    have h4 : r = 3 := le_antisymm h2 h3
    rw [square_injective (b := corner 1 0 (by norm_num) (by norm_num))
      (hr.trans (by rw [h4]; exact (pillowMap_one_zero.trans (by norm_num)).symm))]; rfl
  · exact h1
  · obtain ⟨r, hr, -, h2⟩ := pillow_top h1
    have := (h _ hr).2
    rw [Complex.ofReal_re] at this
    linarith

private lemma real_im {z : OnePoint ℂ} {r : ℝ} (h : z = ((r : ℂ) : OnePoint ℂ)) (w : ℂ)
    (hw : z = w) : w = r := OnePoint.coe_injective (hw.symm.trans h)

private lemma onOne_iff (a : UnitSquare) : onOne (pillowMap a.1) ↔ a.1 0 = 1 := by
  refine ⟨fun h => ?_, pillow_right⟩
  obtain ⟨r, hr, h2, h3⟩ := h
  rcases edge_cases a fun w hw => by rw [real_im hr w hw, Complex.ofReal_im] with
    h1 | h1 | h1 | h1
  · have := (pillow_left h1 _ hr).2
    rw [Complex.ofReal_re] at this
    linarith
  · exact h1
  · have h4 := (pillow_bottom h1 _ hr).2
    rw [Complex.ofReal_re] at h4
    have h5 : r = 3 := le_antisymm h3 h4
    rw [square_injective (b := corner 1 0 (by norm_num) (by norm_num))
      (hr.trans (by rw [h5]; exact (pillowMap_one_zero.trans (by norm_num)).symm))]; rfl
  · obtain ⟨r', hr', -, h4⟩ := pillow_top h1
    have h5 : r = r' := by exact_mod_cast real_im hr' _ hr
    have h6 : r = 1 := le_antisymm (h5 ▸ h4) h2
    rw [square_injective (b := corner 1 1 (by norm_num) (by norm_num))
      (hr.trans (by rw [h6]; exact (pillowMap_one_one.trans (by norm_num)).symm))]; rfl

private lemma onMid_iff (a : UnitSquare) : onMid (pillowMap a.1) ↔ a.1 1 = 1 := by
  refine ⟨fun h => ?_, pillow_top⟩
  obtain ⟨r, hr, h2, h3⟩ := h
  rcases edge_cases a fun w hw => by rw [real_im hr w hw, Complex.ofReal_im] with
    h1 | h1 | h1 | h1
  · have h4 := (pillow_left h1 _ hr).2
    rw [Complex.ofReal_re] at h4
    have h5 : r = -1 := le_antisymm h4 h2
    rw [square_injective (b := corner 0 1 (by norm_num) (by norm_num))
      (hr.trans (by rw [h5]; exact (pillowMap_zero_one.trans (by norm_num)).symm))]; rfl
  · obtain ⟨r', hr', h4, -⟩ := pillow_right h1
    have h5 : r = r' := by exact_mod_cast real_im hr' _ hr
    have h6 : r = 1 := le_antisymm h3 (h5 ▸ h4)
    rw [square_injective (b := corner 1 1 (by norm_num) (by norm_num))
      (hr.trans (by rw [h6]; exact (pillowMap_one_one.trans (by norm_num)).symm))]; rfl
  · have := (pillow_bottom h1 _ hr).2
    rw [Complex.ofReal_re] at this
    linarith
  · exact h1

/-! ## Changing signs -/

/-- The extension of the complex conjugation to `ℂ ∪ {∞}`. -/
def conjInfty (z : OnePoint ℂ) : OnePoint ℂ := OnePoint.map (starRingEnd ℂ) z

private lemma pillowMap_flip {p q : Fin 2 → ℝ} (h0 : q 0 = -p 0) (h1 : q 1 = p 1) :
    pillowMap q = conjInfty (pillowMap p) := by
  have h2 : outerMap q = (starRingEnd ℂ) (outerMap p) := by
    rw [outerMap, h0, h1]; exact slitMap_neg _ _ _ _
  have h3 : innerMap q = (starRingEnd ℂ) (innerMap p) := by
    rw [innerMap, h0, h1]; exact slitMap_neg _ _ _ _
  unfold pillowMap
  rw [h1, h2, h3]
  split_ifs
  · unfold reflectInfty
    by_cases h : outerMap p = 0
    · rw [ite_eq_left h, ite_eq_left (by simpa using h)]; rfl
    · rw [ite_eq_right h, ite_eq_right (by simpa using h), conjInfty, OnePoint.map_some, map_div₀,
        Complex.conj_ofNat]
  · rw [conjInfty, OnePoint.map_some, map_mul, map_div₀, Complex.conj_ofNat, Complex.conj_ofNat]

/-- The value of the pillow map at a point obtained from a point `a` of the unit square by signs and
a translation by an even vector: the value at `a` if the signs agree, else its conjugate. -/
private lemma pillowMap_unfold {p a : Fin 2 → ℝ} {s n : Fin 2 → ℤ}
    (h : ∀ i, (s i = 1 ∨ s i = -1) ∧ p i = s i * a i + 2 * n i) :
    pillowMap p = if s 0 = s 1 then pillowMap a else conjInfty (pillowMap a) := by
  split_ifs with hs
  · refine ((pillowMap_eq_iff _ _).2 ⟨n, s 0, (h 0).1, fun i => ?_⟩).symm
    fin_cases i
    · exact (h 0).2
    · change p 1 = s 0 * a 1 + 2 * n 1
      rw [hs]; exact (h 1).2
  · rw [← pillowMap_flip (p := a) (q := ![-a 0, a 1]) rfl rfl]
    refine ((pillowMap_eq_iff _ _).2 ⟨n, s 1, (h 1).1, fun i => ?_⟩).symm
    fin_cases i
    · change p 0 = s 1 * (-a 0) + 2 * n 0
      rw [(h 0).2]
      rcases (h 0).1 with h0 | h0 <;> rcases (h 1).1 with h1 | h1
      · exact (hs (h0.trans h1.symm)).elim
      · rw [h0, h1]; push_cast; ring
      · rw [h0, h1]; push_cast; ring
      · exact (hs (h0.trans h1.symm)).elim
    · exact (h 1).2

private lemma im_nonpos_square (a : UnitSquare) {w : ℂ} (h : pillowMap a.1 = w) : w.im ≤ 0 := by
  obtain ⟨k, hk, h1⟩ := pillow_im h
  have := mul_nonneg hk.le (mul_nonneg (sin_nonneg_square a 0) (sin_nonneg_square a 1))
  linarith

/-- The image of the unit square contains each point of the closed lower half plane and `∞`. -/
private lemma exists_square {z : OnePoint ℂ} (h : ∀ w : ℂ, z = w → w.im ≤ 0) :
    ∃ a : UnitSquare, pillowMap a.1 = z := by
  obtain ⟨p, hp⟩ := pillowMap_surjective z
  obtain ⟨a, s, n, ha⟩ := exists_unfolds p
  have h1 := pillowMap_unfold ha
  rw [hp] at h1
  split_ifs at h1 with hs
  · exact ⟨a, h1.symm⟩
  · refine ⟨a, ?_⟩
    rw [h1]
    by_cases hi : pillowMap a.1 = ∞
    · rw [hi]; rfl
    · obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 hi
      have h2 := im_nonpos_square a hw.symm
      rw [← hw, conjInfty, OnePoint.map_some] at h1 ⊢
      have h3 := h _ h1
      rw [Complex.conj_im] at h3
      rw [Complex.conj_eq_iff_im.2 (by linarith)]

/-! ## The mirror image -/

/-- The reflection `w ↦ 2 - conj w` of the plane. -/
def mirrorPlane : ℂ ≃ₜ ℂ where
  toFun w := 2 - (starRingEnd ℂ) w
  invFun w := 2 - (starRingEnd ℂ) w
  left_inv w := by dsimp only; rw [map_sub, Complex.conj_ofNat, Complex.conj_conj, sub_sub_cancel]
  right_inv w := by dsimp only; rw [map_sub, Complex.conj_ofNat, Complex.conj_conj, sub_sub_cancel]
  continuous_toFun := continuous_const.sub Complex.continuous_conj
  continuous_invFun := continuous_const.sub Complex.continuous_conj

/-- The value of the reflection `mirrorPlane` at `w` is `2 - conj w`. -/
theorem mirrorPlane_apply (w : ℂ) : mirrorPlane w = 2 - (starRingEnd ℂ) w := rfl

/-- The reflection `mirrorPlane` is an involution. -/
theorem mirrorPlane_mirrorPlane (w : ℂ) : mirrorPlane (mirrorPlane w) = w := mirrorPlane.left_inv w

private def mirrorInfty : OnePoint ℂ ≃ₜ OnePoint ℂ := mirrorPlane.onePointCongr

private lemma mirrorInfty_coe (w : ℂ) :
    mirrorInfty (w : OnePoint ℂ) = (mirrorPlane w : OnePoint ℂ) :=
  rfl

private lemma mirrorInfty_mirrorInfty (z : OnePoint ℂ) : mirrorInfty (mirrorInfty z) = z := by
  induction z using OnePoint.rec with
  | infty => rfl
  | coe w => rw [mirrorInfty_coe, mirrorInfty_coe, mirrorPlane_mirrorPlane]

private lemma mirrorInfty_conjInfty (z : OnePoint ℂ) :
    mirrorInfty (conjInfty z) = conjInfty (mirrorInfty z) := by
  induction z using OnePoint.rec with
  | infty => rfl
  | coe w =>
    rw [conjInfty, OnePoint.map_some, mirrorInfty_coe, mirrorInfty_coe, conjInfty,
      OnePoint.map_some, mirrorPlane_apply, mirrorPlane_apply, map_sub, Complex.conj_ofNat]

private lemma onPos_mirror {z : OnePoint ℂ} (h : onNeg z) : onPos (mirrorInfty z) := by
  intro w hw
  have h1 := h (mirrorPlane w) (by rw [← mirrorInfty_coe, ← hw, mirrorInfty_mirrorInfty])
  simp only [mirrorPlane_apply, Complex.sub_im, Complex.sub_re, Complex.conj_im, Complex.conj_re,
    Complex.im_ofNat, Complex.re_ofNat] at h1
  exact ⟨by linarith [h1.1], by linarith [h1.2]⟩

private lemma onNeg_mirror {z : OnePoint ℂ} (h : onPos z) : onNeg (mirrorInfty z) := by
  intro w hw
  have h1 := h (mirrorPlane w) (by rw [← mirrorInfty_coe, ← hw, mirrorInfty_mirrorInfty])
  simp only [mirrorPlane_apply, Complex.sub_im, Complex.sub_re, Complex.conj_im, Complex.conj_re,
    Complex.im_ofNat, Complex.re_ofNat] at h1
  exact ⟨by linarith [h1.1], by linarith [h1.2]⟩

private lemma mirror_ofReal (r : ℝ) : mirrorPlane (r : ℂ) = ((2 - r : ℝ) : ℂ) := by
  rw [mirrorPlane_apply, Complex.conj_ofReal]; push_cast; rfl

private lemma onOne_mirror {z : OnePoint ℂ} (h : onMid z) : onOne (mirrorInfty z) := by
  obtain ⟨r, rfl, h1, h2⟩ := h
  exact ⟨2 - r, by rw [mirrorInfty_coe, mirror_ofReal], by linarith, by linarith⟩

private lemma onMid_mirror {z : OnePoint ℂ} (h : onOne z) : onMid (mirrorInfty z) := by
  obtain ⟨r, rfl, h1, h2⟩ := h
  exact ⟨2 - r, by rw [mirrorInfty_coe, mirror_ofReal], by linarith, by linarith⟩

private lemma iff_of_involution {P Q : OnePoint ℂ → Prop} (h : ∀ z, P z → Q (mirrorInfty z))
    (h' : ∀ z, Q z → P (mirrorInfty z)) (z : OnePoint ℂ) : P (mirrorInfty z) ↔ Q z :=
  ⟨fun hz => mirrorInfty_mirrorInfty z ▸ h _ hz, h' z⟩

/-- The exchange of the two coordinates. -/
def swapCoord (p : Fin 2 → ℝ) : Fin 2 → ℝ := ![p 1, p 0]

/-- The exchange of the two coordinates is continuous. -/
theorem continuous_swapCoord : Continuous swapCoord := by
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact continuous_apply 1
  · exact continuous_apply 0

private def swapSquare (a : UnitSquare) : UnitSquare :=
  ⟨swapCoord a.1, fun i => by fin_cases i; exacts [a.2.1 1, a.2.1 0],
    fun i => by fin_cases i; exacts [a.2.2 1, a.2.2 0]⟩

private lemma swapSquare_swapSquare (a : UnitSquare) : swapSquare (swapSquare a) = a :=
  Subtype.ext (funext fun i => by fin_cases i <;> rfl)

private def squareMap (a : UnitSquare) : OnePoint ℂ := pillowMap a.1

private def squareMap' (a : UnitSquare) : OnePoint ℂ := mirrorInfty (pillowMap (swapSquare a).1)

private lemma isEmbedding_squareMap : IsEmbedding squareMap :=
  (Continuous.isClosedEmbedding (continuous_pillowMap.comp continuous_subtype_val)
    fun _ _ h => square_injective h).isEmbedding

private lemma isEmbedding_squareMap' : IsEmbedding squareMap' := by
  refine (Continuous.isClosedEmbedding ?_ ?_).isEmbedding
  · exact mirrorInfty.continuous.comp
      (continuous_pillowMap.comp (continuous_swapCoord.comp continuous_subtype_val))
  · intro a b h
    have := square_injective (mirrorInfty.injective h)
    rw [← swapSquare_swapSquare a, this, swapSquare_swapSquare]

private lemma range_eq : Set.range squareMap' = Set.range squareMap := by
  ext z
  have key : ∀ z : OnePoint ℂ, (∀ w : ℂ, z = w → w.im ≤ 0) →
      ∀ w : ℂ, mirrorInfty z = w → w.im ≤ 0 := by
    intro z hz w hw
    have h1 := hz (mirrorPlane w) (by rw [← mirrorInfty_coe, ← hw, mirrorInfty_mirrorInfty])
    simpa [mirrorPlane_apply] using h1
  constructor
  · rintro ⟨a, rfl⟩
    exact exists_square (key _ fun w hw => im_nonpos_square _ hw)
  · rintro ⟨a, rfl⟩
    obtain ⟨b, hb⟩ := exists_square (key _ fun w hw => im_nonpos_square a hw)
    exact ⟨swapSquare b, by
      rw [squareMap', swapSquare_swapSquare, hb, mirrorInfty_mirrorInfty]; rfl⟩

private def squareHomeo : UnitSquare ≃ₜ UnitSquare :=
  (isEmbedding_squareMap'.toHomeomorph.trans (Homeomorph.setCongr range_eq)).trans
    isEmbedding_squareMap.toHomeomorph.symm

private lemma squareMap_squareHomeo (a : UnitSquare) :
    pillowMap (squareHomeo a).1 = mirrorInfty (pillowMap (swapSquare a).1) :=
  congrArg Subtype.val (isEmbedding_squareMap.toHomeomorph.apply_symm_apply
    ((Homeomorph.setCongr range_eq) (isEmbedding_squareMap'.toHomeomorph a)))

private lemma preservesEdges_squareHomeo : PreservesEdges squareHomeo := by
  have h1 : ∀ a, (squareHomeo a).1 0 = 0 ↔ a.1 0 = 0 := fun a => by
    rw [← onNeg_iff, squareMap_squareHomeo,
      iff_of_involution (fun _ => onPos_mirror) (fun _ => onNeg_mirror), onPos_iff]
    rfl
  have h2 : ∀ a, (squareHomeo a).1 0 = 1 ↔ a.1 0 = 1 := fun a => by
    rw [← onOne_iff, squareMap_squareHomeo,
      iff_of_involution (fun _ => onMid_mirror) (fun _ => onOne_mirror), onMid_iff]
    rfl
  have h3 : ∀ a, (squareHomeo a).1 1 = 0 ↔ a.1 1 = 0 := fun a => by
    rw [← onPos_iff, squareMap_squareHomeo,
      iff_of_involution (fun _ => onNeg_mirror) (fun _ => onPos_mirror), onNeg_iff]
    rfl
  have h4 : ∀ a, (squareHomeo a).1 1 = 1 ↔ a.1 1 = 1 := fun a => by
    rw [← onMid_iff, squareMap_squareHomeo,
      iff_of_involution (fun _ => onOne_mirror) (fun _ => onMid_mirror), onOne_iff]
    rfl
  intro a i
  fin_cases i
  · exact ⟨h1 a, h2 a⟩
  · exact ⟨h3 a, h4 a⟩

/-- There is a homeomorphism `G` of the plane that commutes with the maps `p ↦ ± p + 2 n`, `n ∈ ℤ²`,
such that the pillow map sends `G p` to the mirror image of the value at the point `p` with its
coordinates exchanged. -/
theorem exists_mirrorLift : ∃ G : (Fin 2 → ℝ) ≃ₜ (Fin 2 → ℝ),
    (∀ p, pillowMap (G p) = mirrorPlane.onePointCongr (pillowMap (swapCoord p))) ∧
    (∀ (p q : Fin 2 → ℝ) (m : Fin 2 → ℤ), (∀ i, q i = p i + 2 * m i) →
      ∀ i, G q i = G p i + 2 * m i) ∧
    ∀ p q : Fin 2 → ℝ, (∀ i, q i = -p i) → ∀ i, G q i = -G p i := by
  have hg := preservesEdges_squareHomeo
  refine ⟨extendSquareHomeo squareHomeo hg, fun p => ?_, fun p q m h => extendSquare_add hg h,
    fun p q h => extendSquare_neg hg h⟩
  obtain ⟨a, s, n, hp⟩ := exists_unfolds p
  have h1 : ∀ i, (![s 1, s 0] i = 1 ∨ ![s 1, s 0] i = -1) ∧
      swapCoord p i = ![s 1, s 0] i * (swapSquare a).1 i + 2 * ![n 1, n 0] i := by
    intro i
    fin_cases i
    · exact hp 1
    · exact hp 0
  rw [pillowMap_unfold h1, extendSquareHomeo_apply, pillowMap_unfold (hp.extendSquare hg),
    squareMap_squareHomeo]
  change _ = mirrorInfty (if s 1 = s 0 then _ else _)
  by_cases hs : s 0 = s 1
  · rw [ite_eq_left hs, ite_eq_left hs.symm]
  · rw [ite_eq_right hs, ite_eq_right (Ne.symm hs), mirrorInfty_conjInfty]

end StableKnotVolume
