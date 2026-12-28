/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EntropyBoundsVolumePuncturedTorusBundles.GluedPath
public import EntropyBoundsVolumePuncturedTorusBundles.HalfTwist

/-!
# Trivialisation of the braid

For a nonempty word `w` on three strands the paths of homeomorphisms of its letters are glued to a
path `braidPath w` of homeomorphisms of the plane, parametrised by `ℝ`. It moves the three marked
points along the closed braid, and `braidPath w (t + 1) = braidPath w t * wordHomeo w`. The
homeomorphism `wordHomeo w` has a lift to the punctured plane with the matrix `wordHomeoMat w`.
-/

@[expose] public section

noncomputable section

namespace StableKnotVolume

open Real Topology

/-- The homeomorphism of the plane at the end of a word. The first letter acts first. -/
def wordHomeo : BraidWord 3 → (ℂ ≃ₜ ℂ)
  | [] => 1
  | a :: l => wordHomeo l * letterHomeo a 1

/-- The product of the matrices of the letters of a word, the last letter first. -/
def wordHomeoMat : BraidWord 3 → Matrix.SpecialLinearGroup (Fin 2) ℤ
  | [] => 1
  | a :: l => wordHomeoMat l * braidLetterMat a

/-- The homeomorphism at the end of the word `w` has a lift with the matrix `wordHomeoMat w`. -/
theorem hasLift_wordHomeo : ∀ w : BraidWord 3, HasLift (wordHomeo w) (wordHomeoMat w)
  | [] => hasLift_one
  | a :: l => (hasLift_wordHomeo l).mul (hasLift_letterHomeo a)

private lemma wordHomeo_concat (l : BraidWord 3) (a : Fin (3 - 1) × Bool) :
    wordHomeo (l ++ [a]) = letterHomeo a 1 * wordHomeo l := by
  induction l with
  | nil => simp [wordHomeo]
  | cons b l ih => rw [List.cons_append, wordHomeo, ih, wordHomeo, mul_assoc]

private lemma marks_eq : markedPoints = {w | ∃ j : Fin 3, (w + 1) / 2 = (j.val : ℂ)} := by
  ext w
  constructor
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, by norm_num⟩
    · exact ⟨1, by norm_num⟩
    · exact ⟨2, by norm_num⟩
  · rintro ⟨j, hj⟩
    have h : w = 2 * (j.val : ℂ) - 1 := by linear_combination 2 * hj
    fin_cases j
    · left; rw [h]; norm_num
    · right; left; rw [h]; norm_num
    · right; right; rw [h]; norm_num

private lemma image_letterHomeo_one (a : Fin (3 - 1) × Bool) :
    letterHomeo a 1 '' markedPoints = markedPoints := by
  have h2 : halfTwist (-1) '' markedPoints = markedPoints := by
    conv_lhs => rw [← image_twist_one, ← halfTwist_symm]
    rw [← Set.image_comp]
    convert Set.image_id _
    exact funext fun w => (halfTwist 1).symm_apply_apply w
  have h3 : ∀ h : ℂ ≃ₜ ℂ, h '' markedPoints = markedPoints →
      (mirrorPlane * h * mirrorPlane) '' markedPoints = markedPoints := by
    intro h hh
    have : (mirrorPlane * h * mirrorPlane : ℂ ≃ₜ ℂ) '' markedPoints =
        mirrorPlane '' (h '' (mirrorPlane '' markedPoints)) := by
      rw [← Set.image_comp, ← Set.image_comp]; rfl
    rw [this, image_mirror, hh, image_mirror]
  unfold letterHomeo
  split_ifs
  · exact image_twist_one
  · exact h2
  · exact h3 _ h2
  · exact h3 _ image_twist_one

private lemma image_mul (h h' : ℂ ≃ₜ ℂ) (S : Set ℂ) : (h * h') '' S = h '' (h' '' S) := by
  rw [← Set.image_comp]; rfl

/-- The homeomorphism at the end of a word preserves the set of marked points. -/
theorem image_wordHomeo : ∀ w : BraidWord 3, wordHomeo w '' markedPoints = markedPoints
  | [] => Set.image_id _
  | a :: l => by rw [wordHomeo, image_mul, image_letterHomeo_one, image_wordHomeo l]

private lemma image_wordHomeo_zpow (w : BraidWord 3) (n : ℤ) :
    (wordHomeo w ^ n) '' markedPoints = markedPoints := by
  have h1 : ((wordHomeo w)⁻¹ : ℂ ≃ₜ ℂ) '' markedPoints = markedPoints := by
    conv_lhs => rw [← image_wordHomeo w, ← image_mul, inv_mul_cancel]
    exact Set.image_id _
  induction n with
  | zero => rw [zpow_zero]; exact Set.image_id _
  | succ n ih => rw [zpow_add_one, image_mul, image_wordHomeo, ih]
  | pred n ih => rw [zpow_sub_one, image_mul, h1, ih]

/-! ## The path -/

/-- The remainder of an integer modulo the length of a nonempty word is a position in the word. -/
theorem toNat_emod_length_lt {w : BraidWord 3} (hw : w ≠ []) (k : ℤ) :
    (k % w.length).toNat < w.length := by
  have h : 0 < w.length := List.length_pos_iff.2 hw
  have h1 := Int.emod_lt_of_pos k (by exact_mod_cast h : (0 : ℤ) < w.length)
  have h2 := Int.emod_nonneg k (by omega : (w.length : ℤ) ≠ 0)
  omega

/-- The `k`-th piece of the path of a word, for the letter in the position `k` modulo the length. -/
def pathPiece (w : BraidWord 3) (hw : w ≠ []) (k : ℤ) (s : ℝ) : ℂ ≃ₜ ℂ :=
  letterHomeo (w[(k % w.length).toNat]'(toNat_emod_length_lt hw k)) s *
    (wordHomeo (w.take (k % w.length).toNat) * wordHomeo w ^ (k / w.length))

private lemma pathPiece_match (w : BraidWord 3) (hw : w ≠ []) (k : ℤ) :
    pathPiece w hw k 1 = pathPiece w hw (k + 1) 0 := by
  have h : 0 < w.length := List.length_pos_iff.2 hw
  have hlt := toNat_emod_length_lt hw k
  have h0 := Int.emod_nonneg k (by omega : (w.length : ℤ) ≠ 0)
  have hk := Int.mul_ediv_add_emod k w.length
  set r := (k % w.length).toNat with hr
  have hr' : k % w.length = r := by omega
  have h1 : letterHomeo (w[r]'hlt) 1 * wordHomeo (w.take r) = wordHomeo (w.take (r + 1)) := by
    rw [← wordHomeo_concat, List.take_concat_get']
  unfold pathPiece
  rw [letterHomeo_zero, one_mul, ← mul_assoc]
  refine (congrArg (· * _) h1).trans ?_
  rcases Nat.lt_or_ge (r + 1) w.length with h2 | h2
  · have h3 : (k + 1) / w.length = k / w.length ∧ (k + 1) % w.length = r + 1 := by
      rw [Int.ediv_emod_unique (by exact_mod_cast h)]
      refine ⟨by rw [← hr']; linarith, by omega, by exact_mod_cast h2⟩
    rw [h3.1, h3.2]
    rfl
  · have h4 : r + 1 = w.length := by omega
    have h3 : (k + 1) / w.length = k / w.length + 1 ∧ (k + 1) % w.length = 0 := by
      rw [Int.ediv_emod_unique (by exact_mod_cast h)]
      refine ⟨?_, le_rfl, by exact_mod_cast h⟩
      have : (w.length : ℤ) = k % w.length + 1 := by omega
      linarith
    rw [h3.1, h3.2, h4, List.take_length, Int.toNat_zero, List.take_zero, wordHomeo, one_mul,
      zpow_add_one]
    exact (Commute.self_zpow (wordHomeo w) _).eq

private lemma pathPiece_add (w : BraidWord 3) (hw : w ≠ []) (k n : ℤ) (s : ℝ) :
    pathPiece w hw (k + n * w.length) s = pathPiece w hw k s * wordHomeo w ^ n := by
  have h : (w.length : ℤ) ≠ 0 := by
    have : 0 < w.length := List.length_pos_iff.2 hw
    omega
  unfold pathPiece
  simp only [Int.add_mul_emod_self_right, Int.add_mul_ediv_right _ _ h, zpow_add, mul_assoc]

private lemma continuous_pathPiece (w : BraidWord 3) (hw : w ≠ []) (k : ℤ) :
    Continuous fun p : ℝ × ℂ => pathPiece w hw k p.1 p.2 := by
  unfold pathPiece
  generalize wordHomeo (w.take (k % w.length).toNat) * wordHomeo w ^ (k / w.length) = g
  generalize w[(k % w.length).toNat]'(toNat_emod_length_lt hw k) = a
  simp only [Homeomorph.mul_apply]
  exact continuous_path_comp (letterHomeo a) (continuous_letterHomeo a) continuous_fst
    (g.continuous.comp continuous_snd)

private lemma continuous_pathPiece_symm (w : BraidWord 3) (hw : w ≠ []) (k : ℤ) :
    Continuous fun p : ℝ × ℂ => (pathPiece w hw k p.1).symm p.2 := by
  unfold pathPiece
  generalize wordHomeo (w.take (k % w.length).toNat) * wordHomeo w ^ (k / w.length) = g
  generalize w[(k % w.length).toNat]'(toNat_emod_length_lt hw k) = a
  have h1 : ∀ p : ℝ × ℂ, (letterHomeo a p.1 * g).symm p.2 = g.symm (letterHomeo a (-p.1) p.2) :=
    fun p => by rw [← letterHomeo_symm]; rfl
  simp only [h1]
  exact g.symm.continuous.comp (continuous_path_comp (letterHomeo a) (continuous_letterHomeo a)
    continuous_fst.neg continuous_snd)

/-- The path of homeomorphisms of the plane that performs the letters of the word one after the
other while the parameter runs from `0` to `1`, and repeats the word for ever. -/
def braidPath (w : BraidWord 3) (hw : w ≠ []) (t : ℝ) : ℂ ≃ₜ ℂ :=
  gluePath (pathPiece w hw) (t * w.length)

/-- The path of a nonempty word is continuous in both variables. -/
theorem continuous_braidPath (w : BraidWord 3) (hw : w ≠ []) :
    Continuous fun p : ℝ × ℂ => braidPath w hw p.1 p.2 := by
  have h := continuous_gluePath (pathPiece_match w hw) (continuous_pathPiece w hw)
  unfold braidPath
  exact continuous_path_comp (gluePath (pathPiece w hw)) h (continuous_fst.mul_const _)
    continuous_snd

/-- The inverses of the path of a nonempty word are continuous in both variables. -/
theorem continuous_braidPath_symm (w : BraidWord 3) (hw : w ≠ []) :
    Continuous fun p : ℝ × ℂ => (braidPath w hw p.1).symm p.2 := by
  have h := continuous_gluePath_symm (pathPiece_match w hw) (continuous_pathPiece_symm w hw)
  unfold braidPath
  exact continuous_path_comp (fun t => (gluePath (pathPiece w hw) t).symm) h
    (continuous_fst.mul_const _) continuous_snd

/-- The path of the word repeats after the time `1`, up to the homeomorphism at its end. -/
theorem braidPath_add (w : BraidWord 3) (hw : w ≠ []) (t : ℝ) (n : ℤ) :
    braidPath w hw (t + n) = braidPath w hw t * wordHomeo w ^ n := by
  have h : (t + n) * w.length = t * w.length + ((n * w.length : ℤ) : ℝ) := by push_cast; ring
  rw [braidPath, braidPath, gluePath, gluePath, h, Int.floor_add_intCast, Int.fract_add_intCast,
    pathPiece_add]

/-- At the time `t ∈ [0, 1]` the marked points are at `2 ζ - 1` for the points `ζ` of the braid. -/
theorem image_braidPath (w : BraidWord 3) (hw : w ≠ []) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    braidPath w hw t '' markedPoints = {v | (v + 1) / 2 ∈ strandPoints w t} := by
  have h : 0 < w.length := List.length_pos_iff.2 hw
  have h' : (0 : ℝ) < w.length := by exact_mod_cast h
  rcases ht.2.eq_or_lt with h1 | h1
  · have h2 : braidPath w hw t = braidPath w hw 0 * wordHomeo w ^ (1 : ℤ) := by
      rw [← braidPath_add, h1]; norm_num
    have h3 : braidPath w hw 0 = 1 := by
      have h4 : ((0 : ℤ) % w.length).toNat = 0 := by simp
      rw [braidPath, zero_mul, gluePath, Int.floor_zero, Int.fract_zero, pathPiece,
        letterHomeo_zero, h4, List.take_zero, wordHomeo, Int.zero_ediv, zpow_zero, one_mul, one_mul]
    rw [h2, h3, one_mul, image_wordHomeo_zpow, marks_eq]
    have h5 : ⌊t * w.length⌋₊ = w.length := by rw [h1, one_mul, Nat.floor_natCast]
    simp only [strandPoints, h5, List.getElem?_eq_none le_rfl]
    rfl
  · have h0 : 0 ≤ t * w.length := mul_nonneg ht.1 h'.le
    have h2 : ⌊t * w.length⌋₊ < w.length := by
      rw [Nat.floor_lt h0]
      nlinarith
    set r := ⌊t * w.length⌋₊ with hr
    have h3 : ⌊t * w.length⌋ = (r : ℤ) := by rw [hr, Int.natCast_floor_eq_floor h0]
    have h4 : ((r : ℤ) % w.length).toNat = r := by
      rw [Int.emod_eq_of_lt (by omega) (by exact_mod_cast h2)]; simp
    have h5 : Int.fract (t * w.length) = t * w.length - r := by rw [Int.fract, h3]; simp
    rw [braidPath, gluePath, h3, h5, pathPiece, image_mul, image_mul, image_wordHomeo_zpow,
      image_wordHomeo, image_letterHomeo]
    simp only [h4, strandPoints, ← hr, List.getElem?_eq_getElem h2]
    rfl

/-- The marked points are at the same places at the times `t` and `t + n`. -/
theorem image_braidPath_add (w : BraidWord 3) (hw : w ≠ []) (t : ℝ) (n : ℤ) :
    braidPath w hw (t + n) '' markedPoints = braidPath w hw t '' markedPoints := by
  rw [braidPath_add, image_mul, image_wordHomeo_zpow]

end StableKnotVolume
