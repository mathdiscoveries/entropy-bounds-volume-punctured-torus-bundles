/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EntropyBoundsVolumePuncturedTorusBundles.PartA
public import EntropyBoundsVolumePuncturedTorusBundles.AxisComplement
public import EntropyBoundsVolumePuncturedTorusBundles.AxisTube
public import EntropyBoundsVolumePuncturedTorusBundles.BraidAlgebra
public import EntropyBoundsVolumePuncturedTorusBundles.Determinant

/-!
# Part (B): volume and determinant of closed 3-braids

The bounds for hyperbolic closed 3-braids, from nine of the published theorems of Section 5 of
`Defs.lean`. The determinant is `λ + 1/λ ∓ 2`, where `λ` is the
stretch factor of a once-punctured torus bundle whose volume is half of the volume of the complement
of the closed braid and its axis.
-/

@[expose] public section

noncomputable section

namespace StableKnotVolume

local notation "SL2Z" => Matrix.SpecialLinearGroup (Fin 2) ℤ

/-! ## The matrix of a generic 3-braid -/

theorem wordMat_replicate (n : ℕ) (b : Bool) :
    wordMat (List.replicate n b) = (if b then matR else matL) ^ n := by
  simp [wordMat, List.map_replicate, List.prod_replicate]

/-- A product `R^{p₁} L^{q₁} ⋯ R^{p_k} L^{q_k}` with `k ≥ 1` and all `pᵢ, qᵢ ≥ 1` is a positive
word that contains both letters. -/
theorem exists_word_of_blocks {k : ℕ} (p q : Fin k → ℕ) (hk : 1 ≤ k)
    (h : ∀ i, 1 ≤ p i ∧ 1 ≤ q i) :
    ∃ W : List Bool, true ∈ W ∧ false ∈ W ∧
      wordMat W = (List.ofFn fun i => matR ^ p i * matL ^ q i).prod := by
  refine ⟨(List.ofFn fun i => List.replicate (p i) true ++ List.replicate (q i) false).flatten,
    ?_, ?_, ?_⟩
  · rw [List.mem_flatten]
    refine ⟨_, List.mem_ofFn.mpr ⟨⟨0, hk⟩, rfl⟩, List.mem_append_left _ ?_⟩
    exact List.mem_replicate.mpr ⟨by have := (h ⟨0, hk⟩).1; omega, rfl⟩
  · rw [List.mem_flatten]
    refine ⟨_, List.mem_ofFn.mpr ⟨⟨0, hk⟩, rfl⟩, List.mem_append_right _ ?_⟩
    exact List.mem_replicate.mpr ⟨by have := (h ⟨0, hk⟩).2; omega, rfl⟩
  · have key : ∀ l : List (List Bool), wordMat l.flatten = (l.map wordMat).prod := by
      intro l
      induction l with
      | nil => simp [wordMat]
      | cons a l ih => rw [List.flatten_cons, wordMat_append, ih, List.map_cons, List.prod_cons]
    rw [key, List.map_ofFn]
    congr 2
    ext1 i
    simp only [Function.comp, wordMat_append, wordMat_replicate, ite_true, Bool.false_eq_true,
      ite_false]

/-- The trace of the matrix of a braid conjugate to `D^m s₁^{p₁} s₂^{-q₁} ⋯ s₁^{p_k} s₂^{-q_k}`
with `k ≥ 1` and all `pᵢ, qᵢ ≥ 1` is `(-1)^m T` with an integer `T ≥ 3`. -/
theorem exists_trace_of_isConj {b : BraidGroup 3} {m : ℤ} {k : ℕ} {p q : Fin k → ℕ} (hk : 1 ≤ k)
    (h : ∀ i, 1 ≤ p i ∧ 1 ≤ q i) (hb : IsConj b (fullTwist ^ m * altBraid p q)) :
    ∃ T : ℤ, 3 ≤ T ∧ (Even m → (monodromy b).1.trace = T) ∧
      (Odd m → (monodromy b).1.trace = -T) := by
  obtain ⟨W, h1, h2, h3⟩ := exists_word_of_blocks p q hk h
  have h4 := trace_eq_of_isConj (monodromy.map_isConj hb)
  rw [monodromy_generic, ← h3] at h4
  refine ⟨_, three_le_trace_wordMat h1 h2, fun hm => ?_, fun hm => ?_⟩
  · rw [h4, hm.neg_one_zpow, one_mul]
  · rw [h4, hm.neg_one_zpow, neg_one_mul, trace_neg_SL]

/-! ## The volume of the complement of a closed braid -/

/-- The matrix of a generic 3-braid has a trace of absolute value at least `3`. -/
theorem three_le_abs_trace_of_isGeneric {b : BraidGroup 3} (h : IsGeneric b) :
    3 ≤ |(monodromy b).1.trace| := by
  obtain ⟨m, k, p, q, hk, hpq, hc⟩ := h
  obtain ⟨T, hT, he, ho⟩ := exists_trace_of_isConj hk hpq hc
  rcases Int.even_or_odd m with hm | hm
  · rw [he hm]; exact hT.trans (le_abs_self _)
  · rw [ho hm, abs_neg]; exact hT.trans (le_abs_self _)

/-- Let the 3-braid `w` be generic, and let the complement of its closure and the axis have the
volume `v`. Then `v` is twice the volume of the once-punctured torus bundle of a matrix that is
conjugate in `GL(2, ℤ)` to the matrix of `w`, given the three cited theorems among the
hypotheses. -/
theorem volume_axisComplement (mp : MostowPrasadRigidity) (hyp : GueritaudHyperbolicity)
    (fm : FarbMargalitFourPunctures) (w : BraidWord 3) (hg : IsGeneric (braidOf w)) {v : ℝ}
    (hv : HasHypVolume (Compl (closedBraid w ∪ braidAxis)) v) :
    ∃ B : SL2Z, (∃ P : GL (Fin 2) ℤ, P.1 * B.1 * (P⁻¹).1 = (monodromy (braidOf w)).1) ∧
      ∃ u, HasHypVolume (MappingTorus B) u ∧ v = 2 * u := by
  have h3 := three_le_abs_trace_of_isGeneric hg
  have hw : w ≠ [] := by
    rintro rfl
    have : (monodromy (braidOf ([] : BraidWord 3))).1.trace = 2 := by
      simp [braidOf]
    rw [this] at h3
    norm_num at h3
  obtain ⟨B, ⟨e⟩, P, hP⟩ := axisComplement_homeomorph fm w hw
  obtain ⟨u, hu⟩ := hyp B (by rw [trace_eq_of_gl P hP]; omega)
  exact ⟨B, ⟨P, hP⟩, u, hu, volume_pillowBundle mp hu (hasHypVolume_of_homeomorph e hv)⟩

/-- Given the nine cited theorems among the hypotheses, if the closure of the 3-braid `w` is
hyperbolic of volume `v`, then `v < 2 c₀ log λ` for a number `λ > 1` with
`λ + 1/λ = |trace|` of the matrix of `w`. -/
theorem closedBraid_volume_lt (mp : MostowPrasadRigidity) (milnor : MilnorIdealVolume)
    (tri : GueritaudTriangulation) (hyp : GueritaudHyperbolicity) (futer : FuterVolumeBounds)
    (axis : FKPBraidAndAxis) (closed : FKPClosedThreeBraid) (thurston : ThurstonVolumeDecrease)
    (fm : FarbMargalitFourPunctures) (w : BraidWord 3) {v : ℝ}
    (hv : HasHypVolume (Compl (closedBraid w)) v) :
    ∃ l : ℝ, 1 < l ∧ l + l⁻¹ = |((monodromy (braidOf w)).1.trace : ℝ)| ∧
      v < 2 * c0 * Real.log l := by
  have hg : IsGeneric (braidOf w) := ((closed w).mp ⟨v, hv⟩).1
  obtain ⟨v', hv'⟩ := (axis w).mpr hg
  have h3 := three_le_abs_trace_of_isGeneric hg
  obtain ⟨B, ⟨P, hP⟩, u, hu, h1⟩ := volume_axisComplement mp hyp fm w hg hv'
  have hB : B.1.trace = (monodromy (braidOf w)).1.trace := trace_eq_of_gl P hP
  obtain ⟨u', hu', -, h⟩ := exists_volume mp milnor tri hyp futer (A := B) (by rw [hB]; exact h3)
  have h0 := HasHypVolume.unique mp hu hu'
  have h2 := volume_lt_axisComplement thurston w hv hv'
  obtain ⟨h4, h5⟩ := stretch_spec B (by rw [hB]; exact h3)
  refine ⟨stretch B, h4, by rw [h5, hB], ?_⟩
  rcases h with h | ⟨h, -⟩ <;> linarith

/-! ## The determinant -/

/-- `arsinh (√(l + 1/l - 2) / 2) = (log l) / 2` for `l > 1`. -/
theorem arsinh_sqrt_half {l d : ℝ} (hl : 1 < l) (hd : d = l + l⁻¹ - 2) :
    Real.arsinh (√d / 2) = Real.log l / 2 := by
  have h0 : 0 < l := by linarith
  set x := Real.log l / 2 with hx
  have hx0 : 0 < x := by have := Real.log_pos hl; positivity
  have h1 : Real.exp x ^ 2 = l := by
    rw [← Real.exp_nat_mul, hx]; push_cast; rw [mul_div_cancel₀ _ two_ne_zero, Real.exp_log h0]
  have h2 : d = (2 * Real.sinh x) ^ 2 := by
    rw [hd, Real.sinh_eq, ← h1, Real.exp_neg]
    have := (Real.exp_pos x).ne'
    field_simp
    ring
  rw [h2, Real.sqrt_sq (by have := Real.sinh_pos_iff.mpr hx0; positivity),
    mul_div_cancel_left₀ _ two_ne_zero, Real.arsinh_sinh]

/-- `arcosh (√(l + 1/l + 2) / 2) = (log l) / 2` for `l > 1`. -/
theorem arcosh_sqrt_half {l d : ℝ} (hl : 1 < l) (hd : d = l + l⁻¹ + 2) :
    Real.arcosh (√d / 2) = Real.log l / 2 := by
  have h0 : 0 < l := by linarith
  set x := Real.log l / 2 with hx
  have hx0 : 0 < x := by have := Real.log_pos hl; positivity
  have h1 : Real.exp x ^ 2 = l := by
    rw [← Real.exp_nat_mul, hx]; push_cast; rw [mul_div_cancel₀ _ two_ne_zero, Real.exp_log h0]
  have h2 : d = (2 * Real.cosh x) ^ 2 := by
    rw [hd, Real.cosh_eq, ← h1, Real.exp_neg]
    have := (Real.exp_pos x).ne'
    field_simp
    ring
  rw [h2, Real.sqrt_sq (by have := Real.cosh_pos x; positivity),
    mul_div_cancel_left₀ _ two_ne_zero, Real.arcosh_cosh hx0.le]

theorem vTet_pos' : 0 < vTet := by have := constants.1; linarith

theorem c0_pos : 0 < c0 := by have := constants.2.2.1; linarith

/-- Part (B) for a closed 3-braid whose complement has the volume `v`, given the nine cited theorems
among the hypotheses. -/
theorem closedBraid_bounds (mp : MostowPrasadRigidity) (milnor : MilnorIdealVolume)
    (tri : GueritaudTriangulation) (hyp : GueritaudHyperbolicity) (futer : FuterVolumeBounds)
    (axis : FKPBraidAndAxis) (closed : FKPClosedThreeBraid) (thurston : ThurstonVolumeDecrease)
    (fm : FarbMargalitFourPunctures) (w : BraidWord 3) {v : ℝ}
    (hv : HasHypVolume (Compl (closedBraid w)) v) :
    v < 4 * c0 * Real.arsinh (√(linkDet w) / 2) ∧
      ∀ (m : ℤ) (k : ℕ) (p q : Fin k → ℕ), Odd m → 1 ≤ k → (∀ i, 1 ≤ p i ∧ 1 ≤ q i) →
        IsConj (braidOf w) (fullTwist ^ m * altBraid p q) →
        v < 4 * c0 * Real.arcosh (√(linkDet w) / 2) ∧
        4 * c0 * Real.arcosh (√(linkDet w) / 2) < 2 * c0 * Real.log (linkDet w) := by
  obtain ⟨l, hl, hs, hlt⟩ :=
    closedBraid_volume_lt mp milnor tri hyp futer axis closed thurston fm w hv
  have hc := c0_pos
  have hl0 : 0 < l := by linarith
  have hli : 0 < l⁻¹ := by positivity
  have hdet : ((linkDet w : ℤ) : ℝ) = |2 - ((monodromy (braidOf w)).1.trace : ℝ)| := by
    rw [linkDet_three]; push_cast; rfl
  rw [Int.cast_natCast] at hdet
  -- the determinant for odd `m`
  have odd : ∀ (m : ℤ) (k : ℕ) (p q : Fin k → ℕ), Odd m → 1 ≤ k → (∀ i, 1 ≤ p i ∧ 1 ≤ q i) →
      IsConj (braidOf w) (fullTwist ^ m * altBraid p q) → (linkDet w : ℝ) = l + l⁻¹ + 2 := by
    intro m k p q hm hk hpq hcj
    obtain ⟨T, hT, -, ho⟩ := exists_trace_of_isConj hk hpq hcj
    have hT' : (3 : ℝ) ≤ T := by exact_mod_cast hT
    rw [ho hm] at hs hdet
    push_cast at hs hdet
    rw [abs_neg, abs_of_nonneg (by linarith)] at hs
    rw [hdet, hs, abs_of_nonneg (by linarith)]
    ring
  have hlog : 0 < Real.log l := Real.log_pos hl
  refine ⟨?_, fun m k p q hm hk hpq hcj => ?_⟩
  · obtain ⟨m, k, p, q, hk, hpq, hcj⟩ := ((closed w).mp ⟨v, hv⟩).1
    rcases Int.even_or_odd m with hm | hm
    · obtain ⟨T, hT, he, -⟩ := exists_trace_of_isConj hk hpq hcj
      have hT' : (3 : ℝ) ≤ T := by exact_mod_cast hT
      rw [he hm] at hs hdet
      rw [abs_of_nonneg (by linarith)] at hs
      rw [abs_of_nonpos (by linarith)] at hdet
      rw [arsinh_sqrt_half hl (by rw [hdet, hs]; ring)]
      linarith
    · have hd := odd m k p q hm hk hpq hcj
      have h1 := arcosh_sqrt_half hl hd
      have h2 : Real.log l / 2 < Real.arsinh (√(linkDet w) / 2) := by
        have h3 := arsinh_sqrt_half hl rfl
        rw [← h3]
        apply Real.arsinh_lt_arsinh.mpr
        have : √(l + l⁻¹ - 2) < √(linkDet w) := by
          apply Real.sqrt_lt_sqrt
          · have : l + l⁻¹ - 2 = (l - 1) ^ 2 / l := by field_simp; ring
            rw [this]; positivity
          · rw [hd]; linarith
        linarith
      nlinarith
  · have hd := odd m k p q hm hk hpq hcj
    rw [arcosh_sqrt_half hl hd]
    refine ⟨by linarith, ?_⟩
    have : Real.log l < Real.log (linkDet w) := Real.log_lt_log hl0 (by rw [hd]; linarith)
    nlinarith

end StableKnotVolume
