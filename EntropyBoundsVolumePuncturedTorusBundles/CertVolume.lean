/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module


public import EntropyBoundsVolumePuncturedTorusBundles.CertEntropy
public import EntropyBoundsVolumePuncturedTorusBundles.CertRun
public import EntropyBoundsVolumePuncturedTorusBundles.CertTerm

/-!
# The volume term of a window

The weight table of the certificate, and the bound of its volume terms by the tables.
-/

@[expose] public section

namespace StableKnotVolume

open Real

/-- The weight table of the certificate. -/
noncomputable def certTable : WeightTable where
  P x y z := wt (lP x y z)
  L x y z j := wt (lL x y z j)
  R x y z := wt (lL x y z 2)

/-! ## Long syllables -/

private theorem okU_sound {x z j : ℕ} (h : okU x z j = true) :
    wt (lL x 6 z j) ≤ 2 * wt (lP x 6 z) ∧
      wt (lL x 6 z j) + wt (lP x 6 z) ≤ wt (lU x z j) := by
  simp only [okU, Bool.and_eq_true, Nat.ble_eq, Nat.add_eq, Nat.mul_eq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  generalize lU x z j = U at *
  generalize lL x 6 z j = L at *
  generalize lP x 6 z = P at *
  generalize get28 tabUq (ix3 x z j) = q at *
  generalize get28 tabUj (ix3 x z j) = i at *
  have q0 : (0 : ℝ) < q := by
    simp only [okLogArg, Bool.and_eq_true, Nat.ble_eq] at h1
    exact_mod_cast (show 0 < q by omega)
  have i0 : (0 : ℝ) < i := by exact_mod_cast h4
  have a := itpLog_sub_le h1
  have h2' : (q : ℝ) ≤ 262144 := by exact_mod_cast h2
  have h3' : ((L : ℝ) + lg 128 + 2) * 1024 ≤ P * 1024 + itpLog q := by exact_mod_cast h3
  have h6' : ((P : ℝ) + lg i + 2) * (1024 * i) + 10000000 * (q + 131072) ≤
    (U + lg 128) * (1024 * i) + 10000000 * (1024 * i) := by exact_mod_cast h6
  -- the quotient of the weights
  have e1 : wt L ≤ wt P * (q / 131072) := by
    have : wt P * ((q : ℝ) / 131072) = exp (((P : ℝ) - 2 ^ 24) / 10 ^ 7 + log (q / 131072)) := by
      rw [exp_add, exp_log (by positivity), wt]
    rw [this, wt, exp_le_exp]
    refine le_trans ?_ (add_le_add_right a _)
    rw [← add_div]
    gcongr
    linarith
  have hP := wt_pos P
  constructor
  · nlinarith
  have e2 : wt L + wt P ≤ wt P * ((q + 131072) / 131072) := by
    have : wt P * (((q : ℝ) + 131072) / 131072) = wt P * (q / 131072) + wt P := by ring
    linarith
  refine e2.trans ?_
  have : wt P * (((q : ℝ) + 131072) / 131072) =
      exp (((P : ℝ) - 2 ^ 24) / 10 ^ 7 + log ((q + 131072) / 131072)) := by
    rw [exp_add, exp_log (by positivity), wt]
  rw [this, wt, exp_le_exp]
  have l1 := (lg_spec h4 (by omega)).2
  have l2 := (lg_spec (n := 128) (by norm_num) (by norm_num)).1
  have l3 : log (((q : ℝ) + 131072) / 131072) ≤
      log i - log (128 : ℕ) + ((q + 131072) / (1024 * i) - 1) := by
    have : ((q : ℝ) + 131072) / 131072 = i / (128 : ℕ) * ((q + 131072) / (1024 * i)) := by
      push_cast; field_simp; ring
    rw [this, log_mul (by positivity) (by positivity), log_div (by positivity) (by norm_num)]
    gcongr
    exact log_le_sub_one_of_pos (by positivity)
  have l4 : ((P : ℝ) + lg i + 2 - lg 128) / 10 ^ 7 + ((q + 131072) / (1024 * i) - 1) ≤
      U / 10 ^ 7 := by
    have hi : (0 : ℝ) < 1024 * i := by positivity
    have : ((q : ℝ) + 131072) / (1024 * i) ≤ (U + lg 128 + 10000000 - (P + lg i + 2)) / 10 ^ 7 := by
      rw [div_le_div_iff₀ hi (by norm_num)]
      linarith
    linarith
  linarith

private theorem U_all {x z : ℕ} (hx : 1 ≤ x ∧ x ≤ 6) (hz : 1 ≤ z ∧ z ≤ 6) :
    okU x z 1 = true ∧ okU x z 2 = true := by
  have := all6_spec (all6_spec run_U hx.1 hx.2) hz.1 hz.2
  rwa [Bool.and_eq_true] at this

/-- The weight table of the certificate satisfies `WeightTable.Valid`. -/
theorem certTable_valid : certTable.Valid := by
  refine ⟨fun _ _ _ => wt_pos _, fun _ _ _ _ => wt_pos _, fun _ _ _ => wt_pos _, ?_, ?_⟩
  · have : lP 1 1 1 = 2 ^ 24 := by decide +kernel
    change wt (lP 1 1 1) = 1
    rw [this, wt]; norm_num
  · intro x z h1 h2 h3 h4
    obtain ⟨a, b⟩ := U_all ⟨h1, h2⟩ ⟨h3, h4⟩
    have a := (okU_sound a).1
    have b := (okU_sound b).1
    have := wt_pos (lL x 6 z 1)
    have := wt_pos (lL x 6 z 2)
    change |wt (lL x 6 z 1) - wt (lL x 6 z 2)| ≤ 2 * wt (lP x 6 z)
    rw [abs_le]; constructor <;> linarith

/-! ## The terms -/

private theorem T2_le {w x z v : ℕ} (hw : 1 ≤ w ∧ w ≤ 6) (hx : 1 ≤ x ∧ x ≤ 6)
    (hz : 1 ≤ z ∧ z ≤ 6) (hv : 1 ≤ v ∧ v ≤ 6) :
    tetBound (wt (lP x 2 z) ^ 2) (wt (lL x 2 z 1) ^ 2) (wt (lP w x 2) * wt (lP 2 z v)) ≤
      π * lw (get28 tabT2 (ix4 w x z v)) :=
  okTerm_wt (all6_spec (all6_spec (all6_spec (all6_spec run_T2 hw.1 hw.2) hx.1 hx.2) hz.1 hz.2)
    hv.1 hv.2)

private theorem okTL_all {y w x z : ℕ} (hy : 3 ≤ y ∧ y ≤ 6) (hw : 1 ≤ w ∧ w ≤ 6)
    (hx : 1 ≤ x ∧ x ≤ 6) (hz : 1 ≤ z ∧ z ≤ 6) : okTL y w x z = true := by
  have h := all5_spec run_TL (k := y) (by omega) hy.2
  have b : Nat.beq y 2 = false := by rw [← Bool.not_eq_true, Nat.beq_eq]; omega
  rw [b, Bool.false_or] at h
  exact all6_spec (all6_spec (all6_spec h hw.1 hw.2) hx.1 hx.2) hz.1 hz.2

private theorem okTR_all {y x z v : ℕ} (hy : 3 ≤ y ∧ y ≤ 6) (hx : 1 ≤ x ∧ x ≤ 6)
    (hz : 1 ≤ z ∧ z ≤ 6) (hv : 1 ≤ v ∧ v ≤ 6) : okTR y x z v = true := by
  have h := all5_spec run_TR (k := y) (by omega) hy.2
  have b : Nat.beq y 2 = false := by rw [← Bool.not_eq_true, Nat.beq_eq]; omega
  rw [b, Bool.false_or] at h
  exact all6_spec (all6_spec (all6_spec h hx.1 hx.2) hz.1 hz.2) hv.1 hv.2

private theorem TL_le {y w x z : ℕ} (hy : 3 ≤ y ∧ y ≤ 5) (hw : 1 ≤ w ∧ w ≤ 6)
    (hx : 1 ≤ x ∧ x ≤ 6) (hz : 1 ≤ z ∧ z ≤ 6) :
    tetBound (wt (lP x y z) ^ 2) (wt (lL x y z 1) ^ 2) (wt (lP w x y) * wt (lL x y z 2)) ≤
      π * lw (get28 tabTL (ix4 y w x z)) := by
  have h := okTL_all (y := y) ⟨hy.1, by omega⟩ hw hx hz
  have b : Nat.beq y 6 = false := by rw [← Bool.not_eq_true, Nat.beq_eq]; omega
  rw [okTL, b, Bool.cond_false] at h
  exact okTerm_wt h

private theorem TR_le {y x z v : ℕ} (hy : 3 ≤ y ∧ y ≤ 5) (hx : 1 ≤ x ∧ x ≤ 6)
    (hz : 1 ≤ z ∧ z ≤ 6) (hv : 1 ≤ v ∧ v ≤ 6) :
    tetBound (wt (lP x y z) ^ 2) (wt (lL x y z (y - 1)) ^ 2)
      (wt (lL x y z (y - 2)) * wt (lP y z v)) ≤ π * lw (get28 tabTR (ix4 y x z v)) := by
  have h := okTR_all (y := y) ⟨hy.1, by omega⟩ hx hz hv
  have b : Nat.beq y 6 = false := by rw [← Bool.not_eq_true, Nat.beq_eq]; omega
  rw [okTR, b, Bool.cond_false, Bool.cond_false] at h
  exact okTerm_wt h

private theorem TM_le {x z : ℕ} (hx : 1 ≤ x ∧ x ≤ 6) (hz : 1 ≤ z ∧ z ≤ 6) :
    tetBound (wt (lP x 4 z) ^ 2) (wt (lL x 4 z 2) ^ 2) (wt (lL x 4 z 1) * wt (lL x 4 z 3)) ≤
      π * lw (get28 tabTM (ix3 1 x z)) ∧
    tetBound (wt (lP x 5 z) ^ 2) (wt (lL x 5 z 2) ^ 2) (wt (lL x 5 z 1) * wt (lL x 5 z 3)) ≤
      π * lw (get28 tabTM (ix3 2 x z)) ∧
    tetBound (wt (lP x 5 z) ^ 2) (wt (lL x 5 z 3) ^ 2) (wt (lL x 5 z 2) * wt (lL x 5 z 4)) ≤
      π * lw (get28 tabTM (ix3 3 x z)) := by
  have h := all6_spec (all6_spec run_TM hx.1 hx.2) hz.1 hz.2
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  exact ⟨okTerm_wt h.1, okTerm_wt h.2.1, okTerm_wt h.2.2⟩

private theorem T6_le {w x z v : ℕ} (hw : 1 ≤ w ∧ w ≤ 6) (hx : 1 ≤ x ∧ x ≤ 6)
    (hz : 1 ≤ z ∧ z ≤ 6) (hv : 1 ≤ v ∧ v ≤ 6) :
    tetBound (wt (lP x 6 z) ^ 2) (wt (lL x 6 z 1) ^ 2)
        (wt (lP w x 6) * (wt (lL x 6 z 1) + wt (lP x 6 z))) ≤
      π * lw (get28 tabTL (ix4 6 w x z)) ∧
    tetBound (wt (lP x 6 z) ^ 2) (wt (lL x 6 z 2) ^ 2)
        (wt (lP 6 z v) * (wt (lL x 6 z 2) + wt (lP x 6 z))) ≤
      π * lw (get28 tabTR (ix4 6 x z v)) := by
  obtain ⟨a, b⟩ := U_all hx hz
  have a := (okU_sound a).2
  have b := (okU_sound b).2
  have p := wt_pos
  have c := okTerm_wt (okTL_all (y := 6) ⟨by norm_num, le_rfl⟩ hw hx hz)
  have d := okTerm_wt (okTR_all (y := 6) ⟨by norm_num, le_rfl⟩ hx hz hv)
  constructor
  · refine (tetBound_mono (pow_pos (p _) 2) (pow_pos (p _) 2)
      (mul_pos (p _) (add_pos (p _) (p _))) le_rfl le_rfl ?_).trans c
    exact mul_le_mul_of_nonneg_left a (p _).le
  · refine (tetBound_mono (pow_pos (p _) 2) (pow_pos (p _) 2)
      (mul_pos (p _) (add_pos (p _) (p _))) le_rfl le_rfl ?_).trans d
    exact (mul_le_mul_of_nonneg_left b (p _).le).trans_eq (mul_comm _ _)

private theorem wt_lFirst (y z v u : ℕ) :
    wt (lFirst y z v u) = if z = 1 then certTable.P z v u else certTable.L y z v 1 := by
  by_cases h : z = 1
  · subst h; rfl
  · have b : Nat.beq z 1 = false := by rw [← Bool.not_eq_true, Nat.beq_eq]; exact h
    rw [lFirst, b, Bool.cond_false, ite_eq_right h]; rfl

private theorem log_wt (n : ℕ) : log (wt n) = ((n : ℝ) - 2 ^ 24) / 10 ^ 7 := log_exp _

/-- The tables bound the volume terms of a window. -/
theorem volume_le {w x y z v u : ℕ} (hw : 1 ≤ w ∧ w ≤ 6) (hx : 1 ≤ x ∧ x ≤ 6)
    (hy : 1 ≤ y ∧ y ≤ 6) (hz : 1 ≤ z ∧ z ≤ 6) (hv : 1 ≤ v ∧ v ≤ 6) (hu : 1 ≤ u ∧ u ≤ 6) :
    certTable.volume w x y z v u ≤
      π * (((vFan w x y z v : ℝ) + vHinge w x y z v u - 2 * lEdges x y z) / 10 ^ 7) := by
  have H := okTerm_wt (okHinge_all hw hx hy hz hv hu)
  rw [wt_lFirst] at H
  unfold WeightTable.volume
  simp only
  generalize (if z = 1 then certTable.P z v u else certTable.L y z v 1) = first at H ⊢
  generalize vHinge w x y z v u = h at H ⊢
  obtain ⟨hy1, hy2⟩ := hy
  interval_cases y
  · change tetBound _ _ (wt (lP w x 1) * first) ≤ _ at H
    simp only [WeightTable.fan, certTable, vFan, lEdges, log_wt, lw] at H ⊢
    norm_num at H ⊢
    linarith
  · have a := T2_le hw hx hz hv
    change tetBound _ _ (wt (lL x 2 z 1) * first) ≤ _ at H
    simp only [WeightTable.fan, certTable, vFan, lEdges, log_wt, lw, Nat.add_eq] at H a ⊢
    norm_num [Finset.sum_Ico_succ_top] at H a ⊢
    linarith
  · have a := TL_le (y := 3) (by norm_num) hw hx hz
    have b := TR_le (y := 3) (by norm_num) hx hz hv
    change tetBound _ _ (wt (lL x 3 z 2) * first) ≤ _ at H
    simp only [WeightTable.fan, certTable, vFan, lEdges, log_wt, lw, Nat.add_eq] at H a b ⊢
    norm_num [Finset.sum_Ico_succ_top] at H a b ⊢
    linarith
  · have a := TL_le (y := 4) (by norm_num) hw hx hz
    have b := TR_le (y := 4) (by norm_num) hx hz hv
    have c := (TM_le hx hz).1
    change tetBound _ _ (wt (lL x 4 z 3) * first) ≤ _ at H
    simp only [WeightTable.fan, certTable, vFan, lEdges, log_wt, lw, Nat.add_eq] at H a b c ⊢
    norm_num [Finset.sum_Ico_succ_top] at H a b c ⊢
    linarith
  · have a := TL_le (y := 5) (by norm_num) hw hx hz
    have b := TR_le (y := 5) (by norm_num) hx hz hv
    obtain ⟨-, c, d⟩ := TM_le hx hz
    change tetBound _ _ (wt (lL x 5 z 4) * first) ≤ _ at H
    simp only [WeightTable.fan, certTable, vFan, lEdges, log_wt, lw, Nat.add_eq] at H a b c d ⊢
    norm_num [Finset.sum_Ico_succ_top] at H a b c d ⊢
    linarith
  · obtain ⟨a, b⟩ := T6_le hw hx hz hv
    change tetBound _ _ (wt (lL x 6 z 2) * first) ≤ _ at H
    simp only [certTable, vFan, lEdges, log_wt, lw, Nat.add_eq] at H a b ⊢
    norm_num at H a b ⊢
    linarith

end StableKnotVolume
