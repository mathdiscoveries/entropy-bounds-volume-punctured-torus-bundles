/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EntropyBoundsVolumePuncturedTorusBundles.Main

/-!
# Five further theorems

The gap below the bound of part (A), the conjecture of Kin, Kojima and Takasawa for the disc with
three punctures, the bound `vol K < 2 π log (det K)` for hyperbolic closed 3-braids with
`det K ≥ 3`, and the explicit closed 3-braids and 5-braids behind parts (C) and (D). The statements
are those of `Challenge.lean`, word for word.
-/

@[expose] public section

noncomputable section

namespace StableKnotVolume

/-- The matrix of a word is the image of its braid under `monodromy`. -/
theorem monodromy_braidOf (w : BraidWord 3) : monodromy (braidOf w) = braidMatrix w := by
  rw [braidOf, map_list_prod, List.map_map, braidMatrix]
  congr 1
  refine List.map_congr_left fun x _ => ?_
  have h : monodromy (PresentedGroup.of x.1) = if x.1.val = 0 then matR else matL⁻¹ := by
    simp only [monodromy, PresentedGroup.toGroup.of]
  simp only [Function.comp]
  split
  · exact h
  · rw [map_inv, h]

/-- `log (8/5) ≤ (4/9) log 3`, since `(8/5)⁹ ≤ 3⁴`. -/
theorem log_eight_fifths_le : Real.log (8 / 5) ≤ 4 / 9 * Real.log 3 := by
  have h := Real.log_le_log (by norm_num) (by norm_num : ((8 : ℝ) / 5) ^ 9 ≤ 3 ^ 4)
  rw [Real.log_pow, Real.log_pow] at h
  push_cast at h
  linarith

/-- `2 arsinh (√d / 2) ≤ log d + log (8/5)` for `d ≥ 3`. -/
theorem arsinh_sqrt_half_le {d : ℝ} (hd : 3 ≤ d) :
    2 * Real.arsinh (√d / 2) ≤ Real.log d + Real.log (8 / 5) := by
  have hx : (√d / 2) ^ 2 = d / 4 := by rw [div_pow, Real.sq_sqrt (by linarith)]; norm_num
  have hx0 : 0 ≤ √d / 2 := by positivity
  rw [Real.arsinh]
  have hr : √(1 + (√d / 2) ^ 2) ^ 2 = 1 + d / 4 := by rw [Real.sq_sqrt (by positivity), hx]
  have hr0 : 0 < √(1 + (√d / 2) ^ 2) := by positivity
  generalize √(1 + (√d / 2) ^ 2) = r at hr hr0
  generalize √d / 2 = x at hx hx0
  have h1 : x * r ≤ 23 / 60 * d := by
    refine le_of_sq_le_sq ?_ (by linarith)
    rw [mul_pow, hx, hr]
    nlinarith
  have h2 : (x + r) ^ 2 ≤ d * (8 / 5) := by nlinarith
  have h3 := Real.log_le_log (by positivity) h2
  rw [Real.log_pow, Real.log_mul (by linarith) (by norm_num)] at h3
  exact_mod_cast h3

/-- For `N ≥ 1` the complement of the closure of `fiveWord N` is a double cover of the complement of
the closure of `threeWord N`. -/
theorem exists_doubleCover {N : ℕ} (hN : 1 ≤ N) :
    ∃ f : Compl (closedBraid (fiveWord N)) → Compl (closedBraid (threeWord N)),
      IsCoveringMap f ∧ ∀ x, Nat.card (f ⁻¹' {x}) = 2 := by
  obtain ⟨Φ, hΦ⟩ := Motion.exists_homeomorph_threeWord hN
  obtain ⟨Ψ, hΨ⟩ := Motion.exists_homeomorph_fiveWord hN
  have hc := Motion.isClock_clock3 hN
  let := Motion.signAction (5 * N) (Motion.clock3 N)
  have hq := Motion.isQuotientCoveringMap_cover hc
  let φ := Motion.complHomeomorph Φ hΦ
  let ψ := Motion.complHomeomorph Ψ hΨ
  refine ⟨φ.symm ∘ Motion.cover (5 * N) (Motion.clock3 N) ∘ ψ.symm,
    (hq.isCoveringMap.comp_homeomorph ψ.symm).homeomorph_comp φ.symm, fun x => ?_⟩
  have h1 : Nat.card (Motion.cover (5 * N) (Motion.clock3 N) ⁻¹' {φ x}) = 2 := by
    obtain ⟨y, hy⟩ := hq.surjective (φ x)
    rw [Nat.card_congr (hq.fiberEquivGroup ⟨y, hy⟩), Nat.card_eq_fintype_card,
      Fintype.card_units_int]
  refine Eq.trans (Nat.card_congr (ψ.symm.toEquiv.subtypeEquiv fun y => ?_)) h1
  change φ.symm (Motion.cover _ _ (ψ.symm y)) = x ↔ Motion.cover _ _ (ψ.symm y) = φ x
  exact φ.symm_apply_eq

/-- **The gap.** Let `A ∈ SL(2, ℤ)` with `|trace A| ≥ 3` be conjugate in `GL(2, ℤ)` to neither
`(L R)^k` nor `-(L R)^k` for any `k ≥ 1`. Then the bound of part (A) holds with room to spare:
`vol M_A ≤ c₀ log λ(A) - 1/100`. The five hypotheses are published theorems. -/
theorem punctured_torus_bundle_volume_gap (mostowPrasad : MostowPrasadRigidity)
    (milnor : MilnorIdealVolume) (gueritaudTriangulation : GueritaudTriangulation)
    (gueritaudHyperbolicity : GueritaudHyperbolicity) (futer : FuterVolumeBounds) :
    ∀ A : Matrix.SpecialLinearGroup (Fin 2) ℤ, 3 ≤ |A.1.trace| →
      (¬∃ (P : GL (Fin 2) ℤ) (k : ℕ), 1 ≤ k ∧
        (P.1 * A.1 * (P⁻¹).1 = ((matL * matR) ^ k).1 ∨
          P.1 * A.1 * (P⁻¹).1 = -((matL * matR) ^ k).1)) →
      vol (MappingTorus A) ≤ c0 * Real.log (stretch A) - 1 / 100 := by
  intro A hA hne
  obtain ⟨v, h1, -, h3⟩ := exists_volume mostowPrasad milnor gueritaudTriangulation
    gueritaudHyperbolicity futer hA
  have hv := vol_eq mostowPrasad h1
  rcases h3 with h | ⟨h, -⟩
  · rw [hv]; exact h
  · have hA' := punctured_torus_bundle_volume_le mostowPrasad milnor gueritaudTriangulation
      gueritaudHyperbolicity futer A hA
    exact absurd (hA'.2.2.2.2.1.mp (by rw [hv]; exact h)) hne

/-- **The Kin-Kojima-Takasawa conjecture for the disc with three punctures** (the second equality of
their Conjecture 5.4). The mapping torus of the 3-braid `w`, a mapping class of the disc `D₃` with
three punctures, is the complement of the closed braid together with its axis. The mapping class is
pseudo-Anosov if and only if the mapping torus is hyperbolic, by Thurston's theorem, and then its
entropy is `log λ`, where `λ` is the stretch factor of the matrix `braidMatrix w`. These two facts
explain the statement and are not used in it. Among the 3-braids with a hyperbolic mapping torus,
the quotient of `log λ` by the volume of the mapping torus has a least value. It is attained at
`s₁ s₂⁻¹`, the braid of the word `weave 1`, and equals `1 / (2 c₀) = 0.2370…`. The seven hypotheses
are published theorems. -/
theorem kin_kojima_takasawa_punctured_disc (mostowPrasad : MostowPrasadRigidity)
    (milnor : MilnorIdealVolume) (gueritaudTriangulation : GueritaudTriangulation)
    (gueritaudHyperbolicity : GueritaudHyperbolicity) (futer : FuterVolumeBounds)
    (fkpBraidAndAxis : FKPBraidAndAxis) (farbMargalit : FarbMargalitFourPunctures) :
    IsLeast {r : ℝ | ∃ w : BraidWord 3, IsHyperbolic (Compl (closedBraid w ∪ braidAxis)) ∧
        r = Real.log (stretch (braidMatrix w)) / vol (Compl (closedBraid w ∪ braidAxis))}
      (Real.log (stretch (braidMatrix (weave 1))) /
        vol (Compl (closedBraid (weave 1) ∪ braidAxis))) ∧
    Real.log (stretch (braidMatrix (weave 1))) / vol (Compl (closedBraid (weave 1) ∪ braidAxis)) =
      1 / (2 * c0) := by
  have hc := c0_pos
  -- the quotient for a braid in terms of a once-punctured torus bundle
  have key : ∀ w : BraidWord 3, IsHyperbolic (Compl (closedBraid w ∪ braidAxis)) →
      ∃ B : Matrix.SpecialLinearGroup (Fin 2) ℤ, 3 ≤ |B.1.trace| ∧
        (∃ P : GL (Fin 2) ℤ, P.1 * B.1 * (P⁻¹).1 = (braidMatrix w).1) ∧
        stretch B = stretch (braidMatrix w) ∧ ∃ u, HasHypVolume (MappingTorus B) u ∧
          vol (Compl (closedBraid w ∪ braidAxis)) = 2 * u := by
    rintro w ⟨v, hv⟩
    have hg : IsGeneric (braidOf w) := (fkpBraidAndAxis w).mp ⟨v, hv⟩
    obtain ⟨B, ⟨P, hP⟩, u, hu, h⟩ :=
      volume_axisComplement mostowPrasad gueritaudHyperbolicity farbMargalit w hg hv
    rw [monodromy_braidOf] at hP
    have ht : B.1.trace = (braidMatrix w).1.trace := trace_eq_of_gl P hP
    have h3 := three_le_abs_trace_of_isGeneric hg
    rw [monodromy_braidOf, ← ht] at h3
    exact ⟨B, h3, ⟨P, hP⟩, stretch_congr h3 (by rw [ht]), u, hu, by rw [vol_eq mostowPrasad hv, h]⟩
  -- the braid `s₁ s₂⁻¹`
  have hyp1 : IsHyperbolic (Compl (closedBraid (weave 1) ∪ braidAxis)) := by
    refine (fkpBraidAndAxis _).mpr
      ⟨0, 1, fun _ => 1, fun _ => 1, le_rfl, fun _ => ⟨le_rfl, le_rfl⟩, ?_⟩
    rw [zpow_zero, one_mul, altBraid_const, braidOf_weave, pow_one s1, pow_one s2]
  have h1 : Real.log (stretch (braidMatrix (weave 1))) /
      vol (Compl (closedBraid (weave 1) ∪ braidAxis)) = 1 / (2 * c0) := by
    obtain ⟨B, h3, ⟨P, hP⟩, hs, u, hu, hv⟩ := key _ hyp1
    have hm : braidMatrix (weave 1) = matR * matL := by
      rw [← monodromy_braidOf, braidOf_weave, pow_one, map_mul, map_inv, monodromy_s1, monodromy_s2,
        inv_inv]
    have hc' : IsConj (matR * matL) (matL * matR) :=
      isConj_iff.mpr ⟨matL, by group⟩
    obtain ⟨Q, hQ⟩ := exists_gl_of_isConj hc'
    rw [hm] at hP
    obtain ⟨e, -⟩ := mappingTorus_homeomorph_of_conj P hP
    obtain ⟨f, -⟩ := mappingTorus_homeomorph_of_conj Q hQ
    have h4 := volume_LR_pow milnor gueritaudTriangulation futer (k := 1) le_rfl
    have h5 := c0_mul_log_stretch_LR_pow (k := 1) le_rfl
    rw [pow_one] at h4 h5
    have h6 : u = 2 * (1 : ℕ) * vTet := HasHypVolume.unique mostowPrasad
      (hasHypVolume_of_homeomorph (e.trans f) hu) h4
    have h7 : stretch (braidMatrix (weave 1)) = stretch (matL * matR) := by
      rw [hm]
      exact stretch_congr (by decide) (by rw [trace_eq_of_isConj hc'])
    have hu0 := hu.pos
    rw [hv, h7, h6, ← h5]
    have h8 : 0 < Real.log (stretch (matL * matR)) := by
      rw [h6, ← h5] at hu0
      exact pos_of_mul_pos_right hu0 hc.le
    field_simp
  refine ⟨⟨⟨weave 1, hyp1, rfl⟩, ?_⟩, h1⟩
  rintro r ⟨w, hw, rfl⟩
  obtain ⟨B, h3, -, hs, u, hu, hv⟩ := key w hw
  obtain ⟨v, h4, -, h5⟩ := exists_volume mostowPrasad milnor gueritaudTriangulation
    gueritaudHyperbolicity futer h3
  have h6 := HasHypVolume.unique mostowPrasad hu h4
  have hu0 := hu.pos
  rw [h1, hv, ← hs, div_le_div_iff₀ (by positivity) (by positivity)]
  rcases h5 with h | ⟨h, -⟩ <;> linarith

/-- **Volume and determinant of closed 3-braids.** Let the closure `K` of the 3-braid `w` be
hyperbolic with `det K ≥ 3`. Then `vol K < 2 π log (det K)`. The braid need not be alternating. The
first part of the statement gives a link that satisfies both conditions, the closure of
`(s₁ s₂⁻¹)²`, which is hyperbolic with determinant `5`. The nine hypotheses are published
theorems. -/
theorem three_braid_volume_lt_two_pi_log_det (mostowPrasad : MostowPrasadRigidity)
    (milnor : MilnorIdealVolume) (gueritaudTriangulation : GueritaudTriangulation)
    (gueritaudHyperbolicity : GueritaudHyperbolicity) (futer : FuterVolumeBounds)
    (fkpBraidAndAxis : FKPBraidAndAxis) (fkpClosedThreeBraid : FKPClosedThreeBraid)
    (thurston : ThurstonVolumeDecrease) (farbMargalit : FarbMargalitFourPunctures) :
    (IsHyperbolic (Compl (closedBraid (weave 2))) ∧ linkDet (weave 2) = 5) ∧
    ∀ w : BraidWord 3, IsHyperbolic (Compl (closedBraid w)) → 3 ≤ linkDet w →
      vol (Compl (closedBraid w)) < 2 * Real.pi * Real.log (linkDet w) := by
  have hw : braidOf (weave 2) = (s1 ^ 1 * (s2 ^ 1)⁻¹) ^ 2 := by
    rw [braidOf_weave, pow_one s1, pow_one s2]
  refine ⟨⟨(fkpClosedThreeBraid _).mpr ⟨⟨0, 2, fun _ => 1, fun _ => 1, one_le_two,
    fun _ => ⟨le_rfl, le_rfl⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · rw [zpow_zero, one_mul, altBraid_const, hw]
  · rw [hw]; exact not_isConj_pow le_rfl le_rfl le_rfl
  · have h1 := linkDet_three (weave 2)
    rw [monodromy_braidOf, show |2 - (braidMatrix (weave 2)).1.trace| = 5 by decide] at h1
    exact_mod_cast h1
  rintro w ⟨v, hv⟩ hd
  rw [vol_eq mostowPrasad hv]
  have h1 := (closedBraid_bounds mostowPrasad milnor gueritaudTriangulation gueritaudHyperbolicity
    futer fkpBraidAndAxis fkpClosedThreeBraid thurston farbMargalit w hv).1
  have hd' : (3 : ℝ) ≤ linkDet w := by exact_mod_cast hd
  generalize (linkDet w : ℝ) = d at h1 hd'
  have h2 := arsinh_sqrt_half_le hd'
  have h3 := log_eight_fifths_le
  have h4 : Real.log 3 ≤ Real.log d := Real.log_le_log (by norm_num) hd'
  have h5 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have h6 := c0_pos
  have h7 := constants.2.2.2.1
  have h8 := Real.pi_gt_d2
  -- `2 c₀ (log d + (4/9) log 3) ≤ 2 π log d`
  have h9 : 4 * c0 * Real.arsinh (√d / 2) ≤ 2 * c0 * (Real.log d + 4 / 9 * Real.log 3) := by
    nlinarith
  have h10 : 2 * c0 * (4 / 9 * Real.log 3) ≤ (2 * Real.pi - 2 * c0) * Real.log 3 := by
    nlinarith
  have h11 : (2 * Real.pi - 2 * c0) * Real.log 3 ≤ (2 * Real.pi - 2 * c0) * Real.log d :=
    mul_le_mul_of_nonneg_left h4 (by linarith)
  linarith

/-- **Powers of `s₁^a s₂^{-b}`.** Let `a, b ≥ 1` and `n ≥ 2`, and let the word `w` spell a conjugate
of the braid `(s₁^a s₂^{-b})ⁿ`. Then the closure of `w` is hyperbolic, and its volume is greater
than `4 n v_tet - 276.6`. For `a = b = 1` these are the links `Wₙ`. The two hypotheses are published
theorems. -/
theorem power_braid_volume_gt (mostowPrasad : MostowPrasadRigidity)
    (fkpThreeBraidVolume : FKPThreeBraidVolume) :
    ∀ (a b n : ℕ) (w : BraidWord 3), 1 ≤ a → 1 ≤ b → 2 ≤ n →
      IsConj (braidOf w) ((s1 ^ a * (s2 ^ b)⁻¹) ^ n) →
      IsHyperbolic (Compl (closedBraid w)) ∧
      4 * n * vTet - 276.6 < vol (Compl (closedBraid w)) := by
  intro a b n w ha hb hn hw
  obtain ⟨v, hv, h⟩ := volume_gt_of_isConj fkpThreeBraidVolume ha hb hn hw
  exact ⟨⟨v, hv⟩, by rw [vol_eq mostowPrasad hv]; exact h⟩

/-- **Explicit closed 5-braids.** For `N ≥ 2` let `K_N` be the closure of
`((s₂ s₃ s₂)⁴ s₁⁻¹ s₄⁻¹)ᴺ` and `J_N` the closure of the 3-braid `(s₁⁸ s₂⁻¹)ᴺ`. Both links are
hyperbolic, the complement of `K_N` is a double cover of the complement of `J_N`, `det K_N = 0`,
and `vol K_N = 2 vol J_N > 8 N v_tet - 553.2`. The two hypotheses are published theorems. -/
theorem five_braid_volume_gt (mostowPrasad : MostowPrasadRigidity)
    (fkpThreeBraidVolume : FKPThreeBraidVolume) :
    ∀ N : ℕ, 2 ≤ N →
      IsHyperbolic (Compl (closedBraid (threeWord N))) ∧
      IsHyperbolic (Compl (closedBraid (fiveWord N))) ∧
      (∃ f : Compl (closedBraid (fiveWord N)) → Compl (closedBraid (threeWord N)),
        IsCoveringMap f ∧ ∀ x, Nat.card (f ⁻¹' {x}) = 2) ∧
      linkDet (fiveWord N) = 0 ∧
      vol (Compl (closedBraid (fiveWord N))) = 2 * vol (Compl (closedBraid (threeWord N))) ∧
      8 * N * vTet - 553.2 < vol (Compl (closedBraid (fiveWord N))) := by
  intro N hN
  obtain ⟨v, hv, h⟩ := volume_gt_of_isConj fkpThreeBraidVolume (a := 8) (b := 1) (by norm_num)
    le_rfl hN (w := threeWord N) (by rw [braidOf_threeWord, pow_one s2])
  have h5 := fiveWord_volume N (by omega) hv
  refine ⟨⟨v, hv⟩, ⟨_, h5⟩, exists_doubleCover (by omega), linkDet_five N, ?_, ?_⟩
  · rw [vol_eq mostowPrasad h5, vol_eq mostowPrasad hv]
  · rw [vol_eq mostowPrasad h5]; linarith

end StableKnotVolume
