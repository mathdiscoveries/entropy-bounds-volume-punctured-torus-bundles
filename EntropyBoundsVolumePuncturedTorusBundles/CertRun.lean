/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EntropyBoundsVolumePuncturedTorusBundles.CertCheck

/-!
# The runs of the certificate checker

All tests of `CertCheck.lean`, evaluated by the kernel.
-/

@[expose] public section

namespace StableKnotVolume

/-- The table `tabU` passes its test. -/
theorem run_U : (all6 fun x => all6 fun z => okU x z 1 && okU x z 2) = true := by decide +kernel

/-- The terms of the syllables of class 2 pass their test. -/
theorem run_T2 : (all6 fun w => all6 fun x => all6 fun z => all6 fun v => okT2 w x z v) = true := by
  decide +kernel

/-- The first terms of the syllables of the classes 3 to 6 pass their test. -/
theorem run_TL : (all5 fun y => Nat.beq y 2 ||
    all6 fun w => all6 fun x => all6 fun z => okTL y w x z) = true := by
  decide +kernel

/-- The last terms of the syllables of the classes 3 to 6 pass their test. -/
theorem run_TR : (all5 fun y => Nat.beq y 2 ||
    all6 fun x => all6 fun z => all6 fun v => okTR y x z v) = true := by
  decide +kernel

/-- The inner terms of the syllables of the classes 4 and 5 pass their test. -/
theorem run_TM : (all6 fun x => all6 fun z =>
    okTM 4 2 x z && (okTM 5 2 x z && okTM 5 3 x z)) = true := by
  decide +kernel

/-- The hinge terms with `y = z = 1` pass their test. -/
theorem run_H1 : (all6 fun x => all6 fun v => all6 fun w => all6 fun u =>
    okHinge w x 1 1 v u) = true := by
  decide +kernel

/-- The hinge terms with `y = 1`, `z ≥ 2` and `u = 1` pass their test. -/
theorem run_H2 : (all6 fun x => all5 fun z => all6 fun v => all6 fun w =>
    okHinge w x 1 z v 1) = true := by
  decide +kernel

/-- The hinge terms with `y ≥ 2`, `z = 1` and `w = 1` pass their test. -/
theorem run_H3 : (all6 fun x => all5 fun y => all6 fun v => all6 fun u =>
    okHinge 1 x y 1 v u) = true := by
  decide +kernel

/-- The hinge terms with `y, z ≥ 2` and `w = u = 1` pass their test. -/
theorem run_H4 : (all6 fun x => all5 fun y => all5 fun z => all6 fun v =>
    okHinge 1 x y z v 1) = true := by
  decide +kernel

/-- The windows that start with `1` pass their test. -/
theorem run_W1 : (all6 fun x => okWindows 1 x) = true := by decide +kernel

/-- The windows that start with `2` pass their test. -/
theorem run_W2 : (all6 fun x => okWindows 2 x) = true := by decide +kernel

/-- The windows that start with `3` pass their test. -/
theorem run_W3 : (all6 fun x => okWindows 3 x) = true := by decide +kernel

/-- The windows that start with `4` pass their test. -/
theorem run_W4 : (all6 fun x => okWindows 4 x) = true := by decide +kernel

/-- The windows that start with `5` pass their test. -/
theorem run_W5 : (all6 fun x => okWindows 5 x) = true := by decide +kernel

/-- The windows that start with `6` pass their test. -/
theorem run_W6 : (all6 fun x => okWindows 6 x) = true := by decide +kernel

/-- The test of all windows with entries from `1` to `6` succeeds. -/
theorem okWindow_all {w x y z v u : ℕ} (hw : 1 ≤ w ∧ w ≤ 6) (hx : 1 ≤ x ∧ x ≤ 6)
    (hy : 1 ≤ y ∧ y ≤ 6) (hz : 1 ≤ z ∧ z ≤ 6) (hv : 1 ≤ v ∧ v ≤ 6) (hu : 1 ≤ u ∧ u ≤ 6) :
    okWindow w x y z v u = true := by
  have h : okWindows w x = true := by
    obtain ⟨h1, h2⟩ := hw
    interval_cases w
    · exact all6_spec run_W1 hx.1 hx.2
    · exact all6_spec run_W2 hx.1 hx.2
    · exact all6_spec run_W3 hx.1 hx.2
    · exact all6_spec run_W4 hx.1 hx.2
    · exact all6_spec run_W5 hx.1 hx.2
    · exact all6_spec run_W6 hx.1 hx.2
  exact all6_spec (all6_spec (all6_spec (all6_spec h hy.1 hy.2) hz.1 hz.2) hv.1 hv.2) hu.1 hu.2

private theorem beq_one {n : ℕ} (h : 1 < n) : Nat.beq n 1 = false := by
  rw [← Bool.not_eq_true, Nat.beq_eq]; omega

/-- The test of all hinge terms with entries from `1` to `6` succeeds. -/
theorem okHinge_all {w x y z v u : ℕ} (hw : 1 ≤ w ∧ w ≤ 6) (hx : 1 ≤ x ∧ x ≤ 6)
    (hy : 1 ≤ y ∧ y ≤ 6) (hz : 1 ≤ z ∧ z ≤ 6) (hv : 1 ≤ v ∧ v ≤ 6) (hu : 1 ≤ u ∧ u ≤ 6) :
    okHinge w x y z v u = true := by
  rcases Nat.eq_or_lt_of_le hy.1 with rfl | hy1 <;> rcases Nat.eq_or_lt_of_le hz.1 with rfl | hz1
  · exact all6_spec (all6_spec (all6_spec (all6_spec run_H1 hx.1 hx.2) hv.1 hv.2) hw.1 hw.2)
      hu.1 hu.2
  · have h := all6_spec (all6_spec (all5_spec (all6_spec run_H2 hx.1 hx.2) hz1 hz.2) hv.1 hv.2)
      hw.1 hw.2
    simp only [okHinge, lLast, lFirst, vHinge, aHinge, beq_one hz1, Bool.cond_false] at h ⊢
    exact h
  · have h := all6_spec (all6_spec (all5_spec (all6_spec run_H3 hx.1 hx.2) hy1 hy.2) hv.1 hv.2)
      hu.1 hu.2
    simp only [okHinge, lLast, lFirst, vHinge, aHinge, beq_one hy1, Bool.cond_false] at h ⊢
    exact h
  · have h := all6_spec (all5_spec (all5_spec (all6_spec run_H4 hx.1 hx.2) hy1 hy.2) hz1 hz.2)
      hv.1 hv.2
    simp only [okHinge, lLast, lFirst, vHinge, aHinge, beq_one hy1, beq_one hz1,
      Bool.cond_false] at h ⊢
    exact h

end StableKnotVolume
