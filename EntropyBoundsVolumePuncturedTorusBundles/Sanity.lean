/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EntropyBoundsVolumePuncturedTorusBundles.Corollaries
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.RingTheory.MatrixPolynomialAlgebra
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

/-!
# Tests of the definitions

For each definition of `Challenge.lean` that carries data or a condition, one statement that holds
and one that fails, a matrix that satisfies the hypothesis of part (A), a matrix that satisfies the
hypotheses of the gap, and braids that satisfy the conditions of part (B) and of the theorems on the
powers of `s₁^a s₂^{-b}` and on 5-braids. The propositions of Section 5 are published theorems that
Mathlib lacks. They are not proved here. Only three tests assume some of them:
`isHyperbolic_figureEight` assumes `GueritaudHyperbolicity`, `odd_twist_witness` assumes
`FKPClosedThreeBraid`, and `hasHypVolume_figureEight` assumes `MilnorIdealVolume`,
`GueritaudTriangulation` and `FuterVolumeBounds`.
-/

@[expose] public section

namespace StableKnotVolume.Sanity

open MeasureTheory
open scoped Pointwise Polynomial

/-! ## Hypothesis of part (A) -/

/-- The matrix `L R` has trace `3`, so it satisfies the hypothesis of part (A). -/
theorem punctured_torus_bundle_volume_le_witness :
    ∃ (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) (_ : 3 ≤ |A.1.trace|), True :=
  ⟨matL * matR, by decide, trivial⟩

/-- The trace of a power of `L R` leaves the remainder `2` or `3` on division by `5`. -/
theorem trace_LR_pow_emod (k : ℕ) : ((matL * matR) ^ k).1.trace % 5 = 2 ∨
    ((matL * matR) ^ k).1.trace % 5 = 3 := by
  have h : ∀ k : ℕ, (((matL * matR) ^ k).1.trace % 5 = 2 ∧
      ((matL * matR) ^ (k + 1)).1.trace % 5 = 3) ∨ (((matL * matR) ^ k).1.trace % 5 = 3 ∧
      ((matL * matR) ^ (k + 1)).1.trace % 5 = 2) := by
    intro k
    induction k with
    | zero => exact Or.inl (by decide)
    | succ k ih =>
      have := trace_LR_pow_add_two k
      rw [show k + 1 + 1 = k + 2 from rfl]
      omega
  rcases h k with h | h
  · exact Or.inl h.1
  · exact Or.inr h.1

/-- The matrix `L³ R` has trace `5`. So it satisfies the hypotheses of the gap: it is conjugate in
`GL(2, ℤ)` to no `(L R)^k` and to no `-(L R)^k`. -/
theorem punctured_torus_bundle_volume_gap_witness :
    ∃ (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) (_ : 3 ≤ |A.1.trace|)
      (_ : ¬∃ (P : GL (Fin 2) ℤ) (k : ℕ), 1 ≤ k ∧
        (P.1 * A.1 * (P⁻¹).1 = ((matL * matR) ^ k).1 ∨
          P.1 * A.1 * (P⁻¹).1 = -((matL * matR) ^ k).1)), True := by
  have h5 : (matL ^ 3 * matR).1.trace = 5 := by decide
  refine ⟨matL ^ 3 * matR, by rw [h5]; norm_num, ?_, trivial⟩
  rintro ⟨P, k, -, h⟩
  have h2 := trace_LR_pow_emod k
  rcases h with h | h
  · have h1 := trace_eq_of_gl P h
    omega
  · have h1 := trace_eq_of_gl P h
    rw [Matrix.trace_neg] at h1
    omega

/-! ## Constants -/

private lemma integral_eq {a : ℝ} (h0 : 0 ≤ a) (ha : a < Real.pi) :
    ∫ t in (0 : ℝ)..a, Real.log (2 * Real.sin t) =
      ∫ t in (0 : ℝ)..a, (Real.log 2 + Real.log (Real.sin t)) := by
  apply intervalIntegral.integral_congr_ae
  refine Filter.Eventually.of_forall fun t ht => ?_
  rw [Set.uIoc_of_le h0] at ht
  have : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht.1 (ht.2.trans_lt ha)
  exact Real.log_mul two_ne_zero this.ne'

private lemma integrable (a b : ℝ) :
    IntervalIntegrable (fun t => Real.log 2 + Real.log (Real.sin t)) volume a b :=
  intervalIntegrable_const.add intervalIntegrable_log_sin

private lemma integral_neg {a : ℝ} (h1 : Real.pi / 6 ≤ a) (h2 : a < Real.pi / 2) :
    ∫ t in (0 : ℝ)..a, Real.log (2 * Real.sin t) < 0 := by
  have hpi := Real.pi_pos
  rw [integral_eq (by linarith) (by linarith)]
  have h := intervalIntegral.integral_add_adjacent_intervals (integrable 0 a)
    (integrable a (Real.pi / 2))
  have hz : ∫ t in (0 : ℝ)..(Real.pi / 2), (Real.log 2 + Real.log (Real.sin t)) = 0 := by
    have ha := intervalIntegral.integral_add (μ := volume) (a := 0) (b := Real.pi / 2)
      (f := fun _ => Real.log 2) (g := fun t => Real.log (Real.sin t))
      intervalIntegrable_const intervalIntegrable_log_sin
    rw [ha, integral_log_sin_zero_pi_div_two, intervalIntegral.integral_const]
    simp only [smul_eq_mul]; ring
  have hp : 0 < ∫ t in a..(Real.pi / 2), (Real.log 2 + Real.log (Real.sin t)) := by
    apply intervalIntegral.intervalIntegral_pos_of_pos_on (integrable _ _) _ h2
    intro t ht
    have hs : 1 / 2 < Real.sin t := by
      rw [← Real.sin_pi_div_six]
      exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) ht.2.le (h1.trans_lt ht.1)
    rw [← Real.log_mul two_ne_zero (by linarith)]
    exact Real.log_pos (by linarith)
  linarith

/-- `Lob 0 = 0`. -/
theorem lob_zero : lob 0 = 0 := by simp [lob]

/-- `v_tet = 3 Lob (π / 3)`. -/
theorem vTet_eq : vTet = 3 * lob (Real.pi / 3) := by
  simp only [vTet, lob, Real.log_abs]; ring

/-- `v_oct = 8 Lob (π / 4)`. -/
theorem vOct_eq : vOct = 8 * lob (Real.pi / 4) := by
  simp only [vOct, lob, Real.log_abs]; ring

private lemma vTet_pos : 0 < vTet := by
  have := integral_neg (a := Real.pi / 3) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  unfold vTet; linarith

private lemma vOct_pos : 0 < vOct := by
  have := integral_neg (a := Real.pi / 4) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  unfold vOct; linarith

/-- `Lob (π / 3)` is not `0`. -/
theorem lob_pi_div_three_ne_zero : lob (Real.pi / 3) ≠ 0 := by
  intro h
  have := vTet_pos
  rw [vTet_eq, h] at this
  linarith

/-- `v_tet` is not `0`. -/
theorem vTet_ne_zero : vTet ≠ 0 := vTet_pos.ne'

/-- `v_oct` is not `0`. -/
theorem vOct_ne_zero : vOct ≠ 0 := vOct_pos.ne'

/-- `c₀ log g = v_tet`. -/
theorem c0_mul_log : c0 * Real.log Real.goldenRatio = vTet :=
  div_mul_cancel₀ _ (Real.log_pos Real.one_lt_goldenRatio).ne'

/-- `c₀` is not `0`. -/
theorem c0_ne_zero : c0 ≠ 0 := by
  intro h
  have := c0_mul_log
  rw [h, zero_mul] at this
  exact vTet_ne_zero this.symm

/-! ## Hyperbolic space and hyperbolic 3-manifolds -/

private abbrev pt (t : ℝ) (h : 0 < t) : H3 := ⟨(0, t), h⟩

private lemma dist_pt (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    hypDist (pt a ha) (pt b hb) = Real.arcosh (1 + (a - b) ^ 2 / (2 * a * b)) := by
  simp [hypDist]

/-- The distance of `(0, 1)` and `(0, 2)` is `log 2`. -/
theorem hypDist_log_two :
    hypDist ⟨(0, 1), one_pos⟩ ⟨(0, 2), two_pos⟩ = Real.log 2 := by
  rw [dist_pt 1 2 one_pos two_pos, Real.arcosh]
  have : √((1 + ((1 : ℝ) - 2) ^ 2 / (2 * 1 * 2)) ^ 2 - 1) = 3 / 4 := by
    rw [show (1 + ((1 : ℝ) - 2) ^ 2 / (2 * 1 * 2)) ^ 2 - 1 = (3 / 4) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  rw [this]; norm_num

/-- The distance of `(0, 1)` and `(0, 2)` is not `0`. -/
theorem hypDist_ne_zero : hypDist ⟨(0, 1), one_pos⟩ ⟨(0, 2), two_pos⟩ ≠ 0 := by
  rw [hypDist_log_two]; exact (Real.log_pos one_lt_two).ne'

/-- The dilation `(z, t) ↦ (2 z, 2 t)` is an isometry. -/
theorem isHypIsometry_dilation (g : Equiv.Perm H3)
    (hg : ∀ p : H3, (g p).1 = (2 * p.1.1, 2 * p.1.2)) : IsHypIsometry g := by
  intro p q
  have hp := p.2
  have hq := q.2
  simp only [hypDist, hg]
  congr 2
  rw [← mul_sub, norm_mul, ← mul_sub]
  have : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [this]
  field_simp

private lemma swap_not_isometry :
    ¬IsHypIsometry (Equiv.swap (pt 1 one_pos) (pt 2 two_pos)) := by
  intro h
  have h4 : (0 : ℝ) < 4 := by norm_num
  have h1 : pt 4 h4 ≠ pt 1 one_pos := fun e => by
    have := congrArg (fun p : H3 => p.1.2) e; norm_num at this
  have h2 : pt 4 h4 ≠ pt 2 two_pos := fun e => by
    have := congrArg (fun p : H3 => p.1.2) e; norm_num at this
  have := h (pt 1 one_pos) (pt 4 h4)
  rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h1 h2, dist_pt, dist_pt] at this
  have := Real.arcosh_injOn (by norm_num [Set.mem_Ici]) (by norm_num [Set.mem_Ici]) this
  norm_num at this

/-- The bijection that exchanges the points `(0, 1)` and `(0, 2)` and fixes all others is not an
isometry. -/
theorem not_isHypIsometry_swap :
    ¬IsHypIsometry (Equiv.swap ⟨(0, 1), one_pos⟩ ⟨(0, 2), two_pos⟩) := swap_not_isometry

/-- The trivial group acts freely and properly discontinuously by isometries. -/
theorem isHyperbolicGroup_bot : IsHyperbolicGroup ⊥ := by
  refine ⟨fun g hg => ?_, fun g hg _ _ => Subgroup.mem_bot.mp hg, fun K _ => ?_⟩
  · rw [Subgroup.mem_bot.mp hg]; intro p q; rfl
  · exact (Set.finite_singleton (1 : Equiv.Perm H3)).subset
      fun g hg => Subgroup.mem_bot.mp hg.1

/-- The group of all bijections of `H³` is not a group of isometries. -/
theorem not_isHyperbolicGroup_top : ¬IsHyperbolicGroup ⊤ := fun h =>
  swap_not_isometry (h.1 _ (Subgroup.mem_top _))

private lemma comap_singleton (p : H3) :
    ((volume : Measure (ℂ × ℝ)).comap Subtype.val) {p} = 0 := by
  rw [comap_subtype_coe_apply (measurableSet_lt measurable_const measurable_snd),
    Set.image_singleton, ← Prod.mk.eta (p := p.1), ← Set.singleton_prod_singleton,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]

/-- A point has volume `0`. -/
theorem hypVol_singleton (p : H3) : hypVol {p} = 0 :=
  withDensity_absolutelyContinuous _ _ (comap_singleton p)

/-- Hyperbolic space does not have volume `0`. -/
theorem hypVol_univ_ne_zero : hypVol Set.univ ≠ 0 := by
  intro h
  have hm : Measurable fun p : H3 => ENNReal.ofReal (1 / p.1.2 ^ 3) := by fun_prop
  rw [hypVol, withDensity_apply_eq_zero hm] at h
  have hs : {p : H3 | ENNReal.ofReal (1 / p.1.2 ^ 3) ≠ 0} ∩ Set.univ = Set.univ := by
    ext p
    have hp := p.2
    simp only [Set.inter_univ, Set.mem_univ, iff_true]
    show ENNReal.ofReal (1 / p.1.2 ^ 3) ≠ 0
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]
    positivity
  rw [hs, comap_subtype_coe_apply (measurableSet_lt measurable_const measurable_snd)] at h
  rw [Set.image_univ, Subtype.range_coe] at h
  have ho : IsOpen {p : ℂ × ℝ | 0 < p.2} := isOpen_lt continuous_const continuous_snd
  exact (ho.measure_pos volume ⟨(0, 1), by simp⟩).ne' h

/-- The prism over the unit square above the height `1` has the volume `∫₁^∞ t⁻³ dt = 1 / 2`. -/
theorem hypVol_prism :
    hypVol {p : H3 | p.1.1 ∈ Set.Icc (0 : ℝ) 1 ×ℂ Set.Icc (0 : ℝ) 1 ∧ 1 < p.1.2} =
      ENNReal.ofReal (1 / 2) := by
  have hpos : MeasurableSet {p : ℂ × ℝ | 0 < p.2} :=
    measurableSet_lt measurable_const measurable_snd
  have hsq : MeasurableSet (Set.Icc (0 : ℝ) 1 ×ℂ Set.Icc (0 : ℝ) 1) :=
    (measurableSet_Icc.preimage Complex.measurable_re).inter
      (measurableSet_Icc.preimage Complex.measurable_im)
  have hA : MeasurableSet ((Set.Icc (0 : ℝ) 1 ×ℂ Set.Icc (0 : ℝ) 1) ×ˢ Set.Ioi (1 : ℝ)) :=
    hsq.prod measurableSet_Ioi
  have hF : Measurable fun p : ℂ × ℝ => ENNReal.ofReal (1 / p.2 ^ 3) := by fun_prop
  have hvol : volume (Set.Icc (0 : ℝ) 1 ×ℂ Set.Icc (0 : ℝ) 1) = 1 := by
    have := Complex.volume_preserving_equiv_real_prod.measure_preimage
      (s := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)
      (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, sub_zero,
      ENNReal.ofReal_one, one_mul] at this
    exact this
  have hint : ∫⁻ t in Set.Ioi (1 : ℝ), ENNReal.ofReal (1 / t ^ 3) = ENNReal.ofReal (1 / 2) := by
    have h3 : (-3 : ℝ) < -1 := by norm_num
    have he : ∀ t ∈ Set.Ioi (1 : ℝ),
        ENNReal.ofReal (1 / t ^ 3) = ENNReal.ofReal (t ^ (-3 : ℝ)) := by
      intro t ht
      have h0 : (0 : ℝ) < t := one_pos.trans ht
      rw [Real.rpow_neg h0.le, one_div]
      norm_num
    rw [setLIntegral_congr_fun measurableSet_Ioi he,
      ← ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_rpow_of_lt h3 one_pos)
        ((ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun t ht =>
          Real.rpow_nonneg (one_pos.trans ht).le _)),
      integral_Ioi_rpow_of_lt h3 one_pos]
    norm_num
  have hs : {p : H3 | p.1.1 ∈ Set.Icc (0 : ℝ) 1 ×ℂ Set.Icc (0 : ℝ) 1 ∧ 1 < p.1.2} =
      Subtype.val ⁻¹' ((Set.Icc (0 : ℝ) 1 ×ℂ Set.Icc (0 : ℝ) 1) ×ˢ Set.Ioi (1 : ℝ)) := rfl
  have hm : ((volume : Measure (ℂ × ℝ)).comap (Subtype.val : H3 → ℂ × ℝ)).map Subtype.val =
      volume.restrict {p : ℂ × ℝ | 0 < p.2} := by
    have := (MeasurableEmbedding.subtype_coe hpos).map_comap (volume : Measure (ℂ × ℝ))
    rw [Subtype.range_coe] at this
    exact this
  have hi : (Set.Icc (0 : ℝ) 1 ×ℂ Set.Icc (0 : ℝ) 1) ×ˢ Set.Ioi (1 : ℝ) ∩
      {p : ℂ × ℝ | 0 < p.2} = (Set.Icc (0 : ℝ) 1 ×ℂ Set.Icc (0 : ℝ) 1) ×ˢ Set.Ioi (1 : ℝ) :=
    Set.inter_eq_left.mpr fun p hp => (one_pos (α := ℝ)).trans hp.2
  rw [hs, hypVol, withDensity_apply _ (measurable_subtype_coe hA),
    ← setLIntegral_map hA hF measurable_subtype_coe, hm, Measure.restrict_restrict hA, hi,
    Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _ hF.aemeasurable]
  simp only [hint, lintegral_const, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
    hvol, mul_one]

/-- For the group of all bijections, which is transitive, one point is a fundamental domain. -/
theorem hasCovolume_top : HasCovolume ⊤ 0 := by
  refine ⟨{pt 1 one_pos}, ⟨(measurableSet_singleton _).nullMeasurableSet, ?_, ?_⟩, ?_⟩
  · refine Filter.Eventually.of_forall fun x => ⟨⟨Equiv.swap x (pt 1 one_pos), trivial⟩, ?_⟩
    show Equiv.swap x (pt 1 one_pos) x ∈ _
    rw [Equiv.swap_apply_left]; rfl
  · intro g g' _
    refine measure_mono_null (Set.inter_subset_left) ?_
    show hypVol (g • {pt 1 one_pos}) = 0
    rw [Set.smul_set_singleton]
    exact hypVol_singleton _
  · rw [hypVol_singleton, ENNReal.ofReal_zero]

/-- The trivial group does not have covolume `0`. -/
theorem not_hasCovolume_bot : ¬HasCovolume ⊥ 0 := by
  rintro ⟨F, hF, h0⟩
  rw [ENNReal.ofReal_zero] at h0
  apply hypVol_univ_ne_zero
  have hc : hypVol Fᶜ = 0 := by
    have := hF.ae_covers
    rw [ae_iff] at this
    refine measure_mono_null (fun x hx => ?_) this
    rintro ⟨g, hg⟩
    have : g = 1 := Subsingleton.elim _ _
    rw [this, one_smul] at hg
    exact hx hg
  rw [← Set.union_compl_self F]
  exact measure_union_null h0 hc

private lemma segment_compact :
    IsCompact {p : H3 | p.1.1 = 0 ∧ p.1.2 ∈ Set.Icc (1 : ℝ) 2} := by
  rw [Subtype.isCompact_iff]
  convert (isCompact_singleton (x := (0 : ℂ))).prod (isCompact_Icc (a := (1 : ℝ)) (b := 2)) using 1
  ext ⟨z, t⟩
  constructor
  · rintro ⟨p, hp, he⟩; rw [← he]; exact hp
  · rintro ⟨h1, h2⟩
    exact ⟨⟨(z, t), one_pos.trans_le h2.1⟩, ⟨h1, h2⟩, rfl⟩

private lemma not_hasHypVolume_subsingleton (X : Type) [TopologicalSpace X] [Subsingleton X]
    (v : ℝ) : ¬HasHypVolume X v := by
  rintro ⟨Γ, hΓ, -, ⟨e⟩⟩
  have hfin := hΓ.2.2 _ segment_compact
  have hex : ∀ t ∈ Set.Icc (1 : ℝ) 2, ∃ g ∈ Γ, ∀ ht : 0 < t, g (pt 1 one_pos) = pt t ht := by
    intro t ht
    have h0 : 0 < t := one_pos.trans_le ht.1
    have hq : (Quotient.mk (MulAction.orbitRel Γ H3) (pt t h0)) = Quotient.mk _ (pt 1 one_pos) :=
      e.symm.injective (Subsingleton.elim _ _)
    obtain ⟨g, hg⟩ := Quotient.exact hq
    exact ⟨g.1, g.2, fun _ => hg⟩
  choose! g hgΓ hg using hex
  have hinj : Set.InjOn g (Set.Icc (1 : ℝ) 2) := by
    intro a ha b hb hab
    have h1 := hg a ha (one_pos.trans_le ha.1)
    rw [hab, hg b hb (one_pos.trans_le hb.1)] at h1
    exact (congrArg (fun p : H3 => p.1.2) h1).symm
  refine Set.Icc_infinite (one_lt_two (α := ℝ)) (Set.Finite.of_finite_image (hfin.subset ?_) hinj)
  rintro _ ⟨t, ht, rfl⟩
  exact ⟨hgΓ t ht, pt t (one_pos.trans_le ht.1),
    ⟨pt 1 one_pos, ⟨rfl, by norm_num⟩, hg t ht _⟩, ⟨rfl, ht⟩⟩

/-- Given Milnor's formula and the theorems of Guéritaud and Futer, the bundle of `L R`, which is
the figure-eight knot complement, has the volume `2 v_tet`. -/
theorem hasHypVolume_figureEight (milnor : MilnorIdealVolume) (tri : GueritaudTriangulation)
    (futer : FuterVolumeBounds) : HasHypVolume (MappingTorus (matL * matR)) (2 * vTet) := by
  have h := volume_LR_pow milnor tri futer le_rfl
  rw [pow_one, Nat.cast_one, mul_one] at h
  exact h

/-- A point carries no hyperbolic metric of dimension 3. -/
theorem not_hasHypVolume_point (v : ℝ) : ¬HasHypVolume PUnit v :=
  not_hasHypVolume_subsingleton _ v

/-- Given Guéritaud's Theorem 1.1, the bundle `M_{L R}`, which is the figure-eight knot complement,
is hyperbolic. -/
theorem isHyperbolic_figureEight (h : GueritaudHyperbolicity) :
    IsHyperbolic (MappingTorus (matL * matR)) := h _ (by decide)

/-- A point is not a hyperbolic 3-manifold. -/
theorem not_isHyperbolic_point : ¬IsHyperbolic PUnit := fun ⟨v, hv⟩ =>
  not_hasHypVolume_point v hv

/-- Homeomorphic spaces have the same volume. -/
theorem vol_eq_of_homeomorph {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) : vol X = vol Y := by
  unfold vol
  congr 1
  ext v
  exact ⟨hasHypVolume_of_homeomorph e, hasHypVolume_of_homeomorph e.symm⟩

/-- The value of `vol` at a point is the conventional value `0`, not `1`. -/
theorem vol_point_ne_one : vol PUnit ≠ 1 := by
  have : {v : ℝ | HasHypVolume PUnit v} = ∅ :=
    Set.eq_empty_of_forall_notMem not_hasHypVolume_point
  rw [vol, this, Real.sInf_empty]
  exact zero_ne_one

/-! ## Punctured torus bundles -/

/-- `L R = [[1, 1], [1, 2]]`. -/
theorem matL_mul_matR : (matL * matR).1 = !![1, 1; 1, 2] := by decide

/-- `L ≠ R`. -/
theorem matL_ne_matR : matL ≠ matR := by decide

/-- For the identity, `(x, 1)` is glued to `(x, 0)`. -/
theorem torusGlue_one (x : PuncturedTorus) : torusGlue 1 (x, 1) (x, 0) := by
  refine ⟨rfl, rfl, fun i => ?_⟩
  fin_cases i <;> simp [Fin.sum_univ_two]

/-- Points of the layer `0` are not glued to each other. -/
theorem not_torusGlue_zero (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) (x y : PuncturedTorus) :
    ¬torusGlue A (x, 0) (y, 0) := fun h => zero_ne_one h.1

/-- The point of `M_A` given by `(x, t)` lies in the fibre over `t`. -/
theorem mem_fibre (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) (x : PuncturedTorus)
    (t : unitInterval) : Quot.mk (torusGlue A) (x, t) ∈ fibre A t := ⟨x, rfl⟩

/-- A point over `t` with `0 < t < 1` does not lie in the fibre over `0`. -/
theorem not_mem_fibre (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) (x : PuncturedTorus)
    (t : unitInterval) (h0 : t ≠ 0) (h1 : t ≠ 1) :
    ¬Quot.mk (torusGlue A) (x, t) ∈ fibre A 0 := by
  rintro ⟨y, hy⟩
  let f : MappingTorus A → Prop := Quot.lift (fun p => p.2 = 0 ∨ p.2 = 1)
    (fun p q h => propext ⟨fun _ => Or.inl h.2.1, fun _ => Or.inr h.1⟩)
  have : f (Quot.mk _ (x, t)) = f (Quot.mk _ (y, 0)) := congrArg f hy
  have h2 : t = 0 ∨ t = 1 := by
    change (t = 0 ∨ t = 1) = ((0 : unitInterval) = 0 ∨ (0 : unitInterval) = 1) at this
    rw [this]; exact Or.inl rfl
  exact h2.elim h0 h1

/-- `λ(L R) = g² = g + 1`. -/
theorem stretch_figureEight : stretch (matL * matR) = Real.goldenRatio + 1 := by
  have hg := Real.goldenRatio_sq
  have hg1 := Real.one_lt_goldenRatio
  have hg2 := Real.goldenRatio_lt_two
  have hm : ((matL * matR).1.map (Int.cast : ℤ → ℝ)) = !![1, 1; 1, 2] := by
    rw [matL_mul_matR]; ext i j; fin_cases i <;> fin_cases j <;> simp
  apply IsGreatest.csSup_eq
  constructor
  · refine ⟨Real.goldenRatio + 1, ![1, Real.goldenRatio], ?_, ?_, ?_⟩
    · intro h; simpa using congrFun h 0
    · rw [hm]; ext i
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> nlinarith
    · rw [abs_of_pos (by linarith)]
  · rintro r ⟨μ, x, hx, he, rfl⟩
    rw [hm] at he
    have e0 := congrFun he 0
    have e1 := congrFun he 1
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at e0 e1
    have hq : μ ^ 2 - 3 * μ + 1 = 0 := by
      by_contra hne
      apply hx
      have h0 : (μ ^ 2 - 3 * μ + 1) * x 0 = 0 := by linear_combination (2 - μ) * e0 - e1
      have h1 : (μ ^ 2 - 3 * μ + 1) * x 1 = 0 := by linear_combination (1 - μ) * e1 - e0
      ext i; fin_cases i
      · exact (mul_eq_zero.mp h0).resolve_left hne
      · exact (mul_eq_zero.mp h1).resolve_left hne
    have hf : (μ - (Real.goldenRatio + 1)) * (μ - (2 - Real.goldenRatio)) = 0 := by
      linear_combination hq - hg
    rcases mul_eq_zero.mp hf with h | h
    · rw [sub_eq_zero.mp h, abs_of_pos (by linarith)]
    · rw [sub_eq_zero.mp h, abs_of_pos (by linarith)]; linarith

/-- `λ(L R)` is not `1`. -/
theorem stretch_figureEight_ne_one : stretch (matL * matR) ≠ 1 := by
  rw [stretch_figureEight]
  have := Real.one_lt_goldenRatio
  intro h; linarith

/-! ## Braids -/

private def rep : BraidGroup 3 →* Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  PresentedGroup.toGroup (f := fun i => if i.val = 0 then matR else matL⁻¹) (by
    rintro r (⟨i, j, h, rfl⟩ | ⟨i, j, h, rfl⟩)
    · have hi : i.val = 0 := by have := j.2; omega
      have hj : j.val = 1 := by omega
      simp only [map_mul, map_inv, FreeGroup.lift_apply_of, hi, hj]
      decide
    · have := j.2; omega)

private lemma rep_s1 : rep s1 = matR := by
  simp only [rep, s1, PresentedGroup.toGroup.of]; rfl

private lemma rep_s2 : rep s2 = matL⁻¹ := by
  simp only [rep, s2, PresentedGroup.toGroup.of]; rfl

private lemma rep_fullTwist : rep fullTwist = -1 := by
  rw [fullTwist, map_pow, map_mul, rep_s1, rep_s2]; decide

/-- The relation `σ₀ σ₁ σ₀ = σ₁ σ₀ σ₁` is one of the braid relations on three strands. -/
theorem mem_braidRels (i j : Fin (3 - 1)) (h : i.val + 1 = j.val) :
    FreeGroup.of i * FreeGroup.of j * FreeGroup.of i *
      (FreeGroup.of j * FreeGroup.of i * FreeGroup.of j)⁻¹ ∈ braidRels 3 :=
  Or.inl ⟨i, j, h, rfl⟩

/-- No generator is a braid relation. -/
theorem not_mem_braidRels {n : ℕ} (i : Fin (n - 1)) : ¬FreeGroup.of i ∈ braidRels n := by
  let f : FreeGroup (Fin (n - 1)) →* Multiplicative ℤ :=
    FreeGroup.lift fun _ => Multiplicative.ofAdd 1
  have hf : ∀ i, f (FreeGroup.of i) = Multiplicative.ofAdd 1 := fun i => FreeGroup.lift_apply_of
  have h1 : (Multiplicative.ofAdd (1 : ℤ)) ≠ 1 := by decide
  rintro (⟨a, b, -, h⟩ | ⟨a, b, -, h⟩) <;>
  · have := congrArg f h
    simp only [map_mul, map_inv, hf] at this
    exact h1 (by rw [this]; decide)

/-- The braid relation `s₁ s₂ s₁ = s₂ s₁ s₂`. -/
theorem s1_s2_s1 : s1 * s2 * s1 = s2 * s1 * s2 := by
  have : PresentedGroup.mk (braidRels 3) _ = 1 :=
    PresentedGroup.one_of_mem (mem_braidRels ⟨0, Nat.zero_lt_two⟩ ⟨1, Nat.one_lt_two⟩ rfl)
  rw [map_mul, map_inv] at this
  exact mul_inv_eq_one.mp this

/-- `s₁ ≠ s₂`. -/
theorem s1_ne_s2 : s1 ≠ s2 := by
  intro h
  have := congrArg rep h
  rw [rep_s1, rep_s2] at this
  exact absurd this (by decide)

/-- The word `(0, true), (1, false)` spells the braid `s₁ s₂⁻¹`. -/
theorem braidOf_weave_one : braidOf (weave 1) = s1 * s2⁻¹ := by
  simp [braidOf, weave, s1, s2]

/-- The word of one letter `s₁` does not spell the trivial braid. -/
theorem braidOf_letter_ne_one :
    braidOf (n := 3) [(⟨0, Nat.zero_lt_two⟩, true)] ≠ 1 := by
  intro h
  have h1 : braidOf (n := 3) [(⟨0, Nat.zero_lt_two⟩, true)] = s1 := by simp [braidOf, s1]
  have := congrArg rep h
  rw [h1, rep_s1, map_one] at this
  exact absurd this (by decide)

/-- The full twist commutes with `s₁`. -/
theorem fullTwist_comm : fullTwist * s1 = s1 * fullTwist := by
  have h := s1_s2_s1
  have h1 : fullTwist = (s1 * s2 * s1) * (s2 * s1 * s2) := by
    simp only [fullTwist, pow_succ, pow_zero, one_mul, mul_assoc]
  have h2 : (s2 * s1) ^ 3 = (s2 * s1 * s2) * (s1 * s2 * s1) := by
    simp only [pow_succ, pow_zero, one_mul, mul_assoc]
  have h3 : fullTwist = (s2 * s1) ^ 3 := by rw [h1, h2, h]
  calc fullTwist * s1 = s1 * (s2 * s1) ^ 3 := by
        simp only [fullTwist, pow_succ, pow_zero, one_mul, mul_assoc]
    _ = s1 * fullTwist := by rw [← h3]

/-- The full twist is not trivial. -/
theorem fullTwist_ne_one : fullTwist ≠ 1 := by
  intro h
  have := congrArg rep h
  rw [rep_fullTwist, map_one] at this
  exact absurd this (by decide)

/-- For `k = 1` and `p₁ = q₁ = 1`, the alternating braid is `s₁ s₂⁻¹`. -/
theorem altBraid_one : altBraid (k := 1) (fun _ => 1) (fun _ => 1) = s1 * s2⁻¹ := by
  simp [altBraid]

/-- The braid `s₁ s₂⁻¹` is not trivial. -/
theorem altBraid_ne_one : altBraid (k := 1) (fun _ => 1) (fun _ => 1) ≠ 1 := by
  rw [altBraid_one]
  exact fun h => s1_ne_s2 (mul_inv_eq_one.mp h)

/-- The braid `s₁ s₂⁻¹` is generic. -/
theorem isGeneric_weave : IsGeneric (s1 * s2⁻¹) := by
  refine ⟨0, 1, fun _ => 1, fun _ => 1, le_rfl, fun _ => ⟨le_rfl, le_rfl⟩, ?_⟩
  rw [altBraid_one, zpow_zero, one_mul]

private lemma matR_pow (n : ℕ) : (matR ^ n).1 = !![1, (n : ℤ); 0, 1] := by
  induction n with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
  | succ n ih =>
    rw [pow_succ, Matrix.SpecialLinearGroup.coe_mul, ih]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [matR, Matrix.mul_apply, Fin.sum_univ_two, add_comm]

private lemma matL_pow (n : ℕ) : (matL ^ n).1 = !![1, 0; (n : ℤ), 1] := by
  induction n with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
  | succ n ih =>
    rw [pow_succ, Matrix.SpecialLinearGroup.coe_mul, ih]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [matL, Matrix.mul_apply, Fin.sum_univ_two]

private lemma prod_entries (l : List (ℕ × ℕ)) (hl : ∀ x ∈ l, 1 ≤ x.1 ∧ 1 ≤ x.2) :
    let M := (l.map fun x => matR ^ x.1 * matL ^ x.2).prod.1
    1 ≤ M 0 0 ∧ 0 ≤ M 0 1 ∧ 0 ≤ M 1 0 ∧ (l ≠ [] → 2 ≤ M 0 0) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    obtain ⟨h1, h2, h3, -⟩ := ih fun y hy => hl y (List.mem_cons_of_mem _ hy)
    obtain ⟨hp, hq⟩ := hl x List.mem_cons_self
    have hp' : (1 : ℤ) ≤ x.1 := by exact_mod_cast hp
    have hq' : (1 : ℤ) ≤ x.2 := by exact_mod_cast hq
    set M := (l.map fun x => matR ^ x.1 * matL ^ x.2).prod with hM
    have hdet : M.1 0 0 * M.1 1 1 - M.1 0 1 * M.1 1 0 = 1 := by
      rw [← Matrix.det_fin_two]; exact M.2
    have h4 : 0 ≤ M.1 1 1 := by nlinarith [mul_nonneg h2 h3]
    have e : ((x :: l).map fun x => matR ^ x.1 * matL ^ x.2).prod.1 =
        (!![1 + (x.1 : ℤ) * x.2, (x.1 : ℤ); (x.2 : ℤ), 1] : Matrix (Fin 2) (Fin 2) ℤ) * M.1 := by
      rw [List.map_cons, List.prod_cons, Matrix.SpecialLinearGroup.coe_mul,
        Matrix.SpecialLinearGroup.coe_mul, matR_pow, matL_pow]
      congr 1
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    have hpq : (1 : ℤ) ≤ x.1 * x.2 := by nlinarith
    intro N
    have e00 : N 0 0 = (1 + x.1 * x.2) * M.1 0 0 + x.1 * M.1 1 0 := by
      simp only [N, e]; simp [Matrix.mul_apply, Fin.sum_univ_two]
    have e01 : N 0 1 = (1 + x.1 * x.2) * M.1 0 1 + x.1 * M.1 1 1 := by
      simp only [N, e]; simp [Matrix.mul_apply, Fin.sum_univ_two]
    have e10 : N 1 0 = x.2 * M.1 0 0 + M.1 1 0 := by
      simp only [N, e]; simp [Matrix.mul_apply, Fin.sum_univ_two]
    have h2' : 2 ≤ N 0 0 := by rw [e00]; nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ x.1) h3]
    refine ⟨by linarith, ?_, ?_, fun _ => h2'⟩
    · rw [e01]; positivity
    · rw [e10]; positivity

/-- The trivial braid is not generic. -/
theorem not_isGeneric_one : ¬IsGeneric 1 := by
  rintro ⟨m, k, p, q, hk, hpq, hc⟩
  have h1 : fullTwist ^ m * altBraid p q = 1 := isConj_one_right.mp hc
  have h2 := congrArg rep h1
  have h3 : rep (altBraid p q) =
      ((List.ofFn fun i => (p i, q i)).map fun x => matR ^ x.1 * matL ^ x.2).prod := by
    rw [altBraid, map_list_prod, List.map_ofFn, List.map_ofFn]
    congr 2
    ext1 i
    simp only [Function.comp, map_mul, map_inv, map_pow, rep_s1, rep_s2, inv_pow, inv_inv]
  have h4 := (prod_entries (List.ofFn fun i => (p i, q i)) (by
    intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    exact hpq i)).2.2.2 (by
      intro h
      have := congrArg List.length h
      simp at this; omega)
  rw [← h3] at h4
  rw [map_mul, map_zpow, rep_fullTwist, map_one] at h2
  have hs : ((-1 : Matrix.SpecialLinearGroup (Fin 2) ℤ)) ^ m = 1 ∨
      ((-1 : Matrix.SpecialLinearGroup (Fin 2) ℤ)) ^ m = -1 := by
    rcases Int.even_or_odd m with h | h
    · exact Or.inl h.neg_one_zpow
    · exact Or.inr h.neg_one_zpow
  rcases hs with h | h <;> rw [h] at h2
  · rw [one_mul] at h2; rw [h2] at h4; simp at h4
  · have : rep (altBraid p q) = -1 := by
      rw [neg_one_mul] at h2
      exact neg_eq_iff_eq_neg.mp h2
    rw [this] at h4; simp at h4

private def expo : BraidGroup 3 →* Multiplicative ℤ :=
  PresentedGroup.toGroup (f := fun _ => Multiplicative.ofAdd 1) (by
    rintro r (⟨i, j, -, rfl⟩ | ⟨i, j, -, rfl⟩) <;>
      simp only [map_mul, map_inv, FreeGroup.lift_apply_of] <;> decide)

private lemma expo_s1 : expo s1 = Multiplicative.ofAdd 1 := by
  simp only [expo, s1, PresentedGroup.toGroup.of]

private lemma expo_s2 : expo s2 = Multiplicative.ofAdd 1 := by
  simp only [expo, s2, PresentedGroup.toGroup.of]

private lemma matR_zpow (n : ℤ) : (matR ^ n).1 = !![1, n; 0, 1] := by
  obtain ⟨k, rfl | rfl⟩ := n.eq_nat_or_neg
  · rw [zpow_natCast, matR_pow]
  · rw [zpow_neg, zpow_natCast, Matrix.SpecialLinearGroup.coe_inv, matR_pow,
      Matrix.adjugate_fin_two_of, neg_zero]

private lemma matL_zpow (n : ℤ) : (matL ^ n).1 = !![1, 0; n, 1] := by
  obtain ⟨k, rfl | rfl⟩ := n.eq_nat_or_neg
  · rw [zpow_natCast, matL_pow]
  · rw [zpow_neg, zpow_natCast, Matrix.SpecialLinearGroup.coe_inv, matL_pow,
      Matrix.adjugate_fin_two_of, neg_zero]

private lemma trace_eq_of_isConj {A B : Matrix.SpecialLinearGroup (Fin 2) ℤ} (h : IsConj A B) :
    A.1.trace = B.1.trace := by
  obtain ⟨c, rfl⟩ := isConj_iff.mp h
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.trace_mul_comm,
    ← Matrix.SpecialLinearGroup.coe_mul, ← mul_assoc, inv_mul_cancel, one_mul]

/-- The braid `D (s₁ s₂⁻¹)³` is not conjugate to `s₁^p s₂^q` for any integers `p, q`. The exponent
sum would give `p + q = 6`, and the trace of the image in `SL(2, ℤ)` would give `p q = 20`. -/
theorem not_isConj_oddTwist (p q : ℤ) :
    ¬IsConj (fullTwist * (s1 * s2⁻¹) ^ 3) (s1 ^ p * s2 ^ q) := by
  intro h
  have h1 := isConj_iff_eq.mp (expo.map_isConj h)
  have h2 := trace_eq_of_isConj (rep.map_isConj h)
  have h3 : p + q = 6 := by
    simp only [fullTwist, map_mul, map_pow, map_inv, map_zpow, expo_s1, expo_s2] at h1
    have h4 := congrArg Multiplicative.toAdd h1
    simp at h4
    omega
  have h5 : (rep (fullTwist * (s1 * s2⁻¹) ^ 3)).1.trace = -18 := by
    rw [map_mul, rep_fullTwist, map_pow, map_mul, map_inv, rep_s1, rep_s2]
    decide
  have h6 : (rep (s1 ^ p * s2 ^ q)).1.trace = 2 - p * q := by
    rw [map_mul, map_zpow, map_zpow, rep_s1, rep_s2, inv_zpow', Matrix.SpecialLinearGroup.coe_mul,
      matR_zpow, matL_zpow, Matrix.trace_fin_two]
    simp [Matrix.mul_apply, Fin.sum_univ_two]
    ring
  rw [h5, h6] at h2
  obtain rfl : q = 6 - p := by omega
  nlinarith [sq_nonneg (p - 3)]

/-- All conditions of part (B) hold together, those of the stronger bound included. Theorem 5.5 of
Futer, Kalfagianni and Purcell shows that the closure of the braid `D (s₁ s₂⁻¹)³` is hyperbolic, and
this braid has the required form with `m = 1`, `k = 3` and all exponents equal to `1`. -/
theorem odd_twist_witness (h : FKPClosedThreeBraid) :
    ∃ (w : BraidWord 3) (_ : IsHyperbolic (Compl (closedBraid w))) (m : ℤ) (k : ℕ)
      (p q : Fin k → ℕ) (_ : Odd m) (_ : 1 ≤ k) (_ : ∀ i, 1 ≤ p i ∧ 1 ≤ q i),
      IsConj (braidOf w) (fullTwist ^ m * altBraid p q) := by
  let w : BraidWord 3 := (List.replicate 3
    [((⟨0, Nat.zero_lt_two⟩ : Fin (3 - 1)), true), (⟨1, Nat.one_lt_two⟩, true)]).flatten ++ weave 3
  have h1 : braidOf w = fullTwist * (s1 * s2⁻¹) ^ 3 := by
    simp [w, braidOf, weave, fullTwist, s1, s2, List.replicate, pow_succ, mul_assoc]
  have h2 : IsConj (braidOf w)
      (fullTwist ^ (1 : ℤ) * altBraid (k := 3) (fun _ => 1) (fun _ => 1)) := by
    have : altBraid (k := 3) (fun _ => 1) (fun _ => 1) = (s1 * s2⁻¹) ^ 3 := by
      simp [altBraid, List.ofFn_succ, pow_succ, mul_assoc]
    rw [h1, this, zpow_one]
  have h3 : ∀ _ : Fin 3, 1 ≤ 1 ∧ 1 ≤ 1 := fun _ => ⟨le_rfl, le_rfl⟩
  refine ⟨w, (h w).mpr ⟨⟨1, 3, _, _, by norm_num, h3, h2⟩, ?_⟩, 1, 3, _, _, odd_one, by norm_num,
    h3, h2⟩
  rintro ⟨p, q, hpq⟩
  rw [h1] at hpq
  exact not_isConj_oddTwist p q hpq

/-- The exponents `a = b = 1` and `n = 2` and the word `weave 2` satisfy the conditions of the bound
for the powers of `s₁^a s₂^{-b}`. -/
theorem power_braid_volume_gt_witness :
    ∃ (a b n : ℕ) (w : BraidWord 3) (_ : 1 ≤ a) (_ : 1 ≤ b) (_ : 2 ≤ n)
      (_ : IsConj (braidOf w) ((s1 ^ a * (s2 ^ b)⁻¹) ^ n)), True :=
  ⟨1, 1, 2, weave 2, le_rfl, le_rfl, le_rfl,
    by rw [braidOf_weave, pow_one s1, pow_one s2], trivial⟩

/-- The number `N = 2` satisfies the condition on the explicit 5-braids. -/
theorem five_braid_volume_gt_witness : ∃ (N : ℕ) (_ : 2 ≤ N), True := ⟨2, le_rfl, trivial⟩

/-! ## Closed braids -/

/-- The word `fiveWord N` spells the braid `((s₂ s₃ s₂)⁴ s₁⁻¹ s₄⁻¹)ᴺ` on five strands. -/
theorem braidOf_fiveWord (N : ℕ) : braidOf (fiveWord N) =
    ((PresentedGroup.of (1 : Fin (5 - 1)) * PresentedGroup.of (2 : Fin (5 - 1)) *
      PresentedGroup.of (1 : Fin (5 - 1))) ^ 4 * (PresentedGroup.of (0 : Fin (5 - 1)))⁻¹ *
      (PresentedGroup.of (3 : Fin (5 - 1)))⁻¹) ^ N := by
  rw [fiveWord, braidOf_replicate, braidOf_append, braidOf_replicate]
  simp [braidOf, mul_assoc]

/-- The word `(s₁⁸ s₂⁻¹)¹` has nine letters. -/
theorem length_threeWord_one : (threeWord 1).length = 9 := by decide

/-- The word `(s₁⁸ s₂⁻¹)¹` is not empty. -/
theorem threeWord_one_ne_nil : threeWord 1 ≠ [] := by decide

/-- The word `((s₂ s₃ s₂)⁴ s₁⁻¹ s₄⁻¹)¹` has fourteen letters. -/
theorem length_fiveWord_one : (fiveWord 1).length = 14 := by decide

/-- The word `((s₂ s₃ s₂)⁴ s₁⁻¹ s₄⁻¹)¹` is not empty. -/
theorem fiveWord_one_ne_nil : fiveWord 1 ≠ [] := by decide

/-- The matrix of the word `s₁ s₂⁻¹` is `R L`. -/
theorem braidMatrix_weave_one : braidMatrix (weave 1) = matR * matL := by decide

/-- The matrix of the full twist `(s₁ s₂)³` is `-1`. -/
theorem braidMatrix_fullTwist : braidMatrix (List.replicate 3
    [((⟨0, Nat.zero_lt_two⟩ : Fin (3 - 1)), true), (⟨1, Nat.one_lt_two⟩, true)]).flatten = -1 := by
  decide

/-- The matrix of the word `s₁ s₂⁻¹` is not that of the empty word. -/
theorem braidMatrix_ne : braidMatrix (weave 1) ≠ braidMatrix [] := by decide

/-- The word `(s₁ s₂⁻¹)²` has four letters. -/
theorem length_weave_two : (weave 2).length = 4 := by decide

/-- The word `(s₁ s₂⁻¹)¹` is not empty. -/
theorem weave_one_ne_nil : weave 1 ≠ [] := by decide

private abbrev letter : BraidWord 2 := [(⟨0, Nat.one_pos⟩, true)]

/-- Halfway through the letter `(0, true)` one of the two strands is at `1/2 - i/2`. -/
theorem mem_strandPoints_half :
    (1 / 2 - Complex.I / 2 : ℂ) ∈ strandPoints (n := 2) [(⟨0, Nat.one_pos⟩, true)] (1 / 2) := by
  have hf : ⌊(1 / 2 : ℝ) * (letter.length : ℝ)⌋₊ = 0 := by
    rw [Nat.floor_eq_zero]; norm_num
  have he : (((if true = true then (1 : ℝ) else -1) * Real.pi *
      ((1 / 2 : ℝ) * (letter.length : ℝ) - ((0 : ℕ) : ℝ)) : ℝ) : ℂ) * Complex.I =
      Real.pi / 2 * Complex.I := by
    push_cast; norm_num; ring
  simp only [strandPoints, Set.mem_ofPred_eq, hf]
  refine Or.inr ⟨-1 / 2, Or.inr rfl, ?_⟩
  rw [he, Complex.exp_pi_div_two_mul_I]
  push_cast; ring

/-- Halfway through that letter no strand is at `0`. -/
theorem not_mem_strandPoints_half :
    ¬(0 : ℂ) ∈ strandPoints (n := 2) [(⟨0, Nat.one_pos⟩, true)] (1 / 2) := by
  have hf : ⌊(1 / 2 : ℝ) * (letter.length : ℝ)⌋₊ = 0 := by
    rw [Nat.floor_eq_zero]; norm_num
  have he : (((if true = true then (1 : ℝ) else -1) * Real.pi *
      ((1 / 2 : ℝ) * (letter.length : ℝ) - ((0 : ℕ) : ℝ)) : ℝ) : ℂ) * Complex.I =
      Real.pi / 2 * Complex.I := by
    push_cast; norm_num; ring
  simp only [strandPoints, Set.mem_ofPred_eq, hf]
  rintro (⟨j, h1, h2, -⟩ | ⟨δ, h, h0⟩)
  · have := j.2
    simp only at h1 h2
    omega
  · rw [he, Complex.exp_pi_div_two_mul_I] at h0
    have := congrArg Complex.re h0
    rcases h with rfl | rfl <;> norm_num at this

/-- The closure of the trivial braid on one strand contains the point `(0, 1)`. -/
theorem mem_closedBraid (p : S3) (hp : p.1 = (0, 1)) :
    p ∈ closedBraid ([] : BraidWord 1) := by
  refine ⟨0, by norm_num, 0, ?_, 1, one_pos, ?_, ?_⟩
  · exact ⟨0, by simp⟩
  · simp [hp]
  · simp [hp]

/-- A closed braid does not meet its axis. -/
theorem not_mem_axis_of_mem_closedBraid {n : ℕ} (w : BraidWord n) (p : S3)
    (hp : p ∈ closedBraid w) : ¬p ∈ braidAxis := by
  obtain ⟨t, -, ζ, -, r, hr, -, h2⟩ := hp
  intro h
  have h : p.1.2 = 0 := h
  rw [h2] at h
  exact (mul_ne_zero (by exact_mod_cast hr.ne') (Complex.exp_ne_zero _)) h

/-- The axis contains the point `(1, 0)`. -/
theorem mem_braidAxis (p : S3) (hp : p.1 = (1, 0)) : p ∈ braidAxis := by
  show p.1.2 = 0
  rw [hp]

/-- The point `(1, 0)` of the axis is not on a closed braid. -/
theorem not_mem_closedBraid {n : ℕ} (w : BraidWord n) (p : S3) (hp : p.1 = (1, 0)) :
    ¬p ∈ closedBraid w := fun h => not_mem_axis_of_mem_closedBraid w p h (mem_braidAxis p hp)

/-! ## Determinants -/

private def intSeg {n : ℕ} (w : BraidWord n) (c : Fin (w.length + 1) × Fin n) (k j : ℕ) : ℤ :=
  if c.1.val = k ∧ c.2.val = j then 1 else 0

private def intMat {n : ℕ} (w : BraidWord n) :
    Matrix (Fin (w.length + 1) × Fin n) (Fin (w.length + 1) × Fin n) ℤ := fun r c =>
  match w[r.1.val]? with
  | none => intSeg w c r.1.val r.2.val - intSeg w c 0 r.2.val
  | some (i, true) =>
    if r.2.val = i.val then
      2 * intSeg w c r.1.val i.val - intSeg w c r.1.val (i.val + 1) - intSeg w c (r.1.val + 1) i.val
    else if r.2.val = i.val + 1 then
      intSeg w c (r.1.val + 1) (i.val + 1) - intSeg w c r.1.val i.val
    else intSeg w c (r.1.val + 1) r.2.val - intSeg w c r.1.val r.2.val
  | some (i, false) =>
    if r.2.val = i.val then intSeg w c (r.1.val + 1) i.val - intSeg w c r.1.val (i.val + 1)
    else if r.2.val = i.val + 1 then
      2 * intSeg w c r.1.val (i.val + 1) - intSeg w c (r.1.val + 1) (i.val + 1) -
        intSeg w c r.1.val i.val
    else intSeg w c (r.1.val + 1) r.2.val - intSeg w c r.1.val r.2.val

private lemma eval_segment {n : ℕ} (w : BraidWord n) (c : Fin (w.length + 1) × Fin n) (k j : ℕ) :
    (segment w c k j).eval (-1) = intSeg w c k j := by
  unfold segment intSeg; split <;> simp

private lemma eval_matrix {n : ℕ} (w : BraidWord n) (r c : Fin (w.length + 1) × Fin n) :
    (alexanderMatrix w r c).eval (-1) = intMat w r c := by
  rcases h : w[r.1.val]? with _ | ⟨i, _ | _⟩ <;> simp only [alexanderMatrix, intMat, h]
  · simp [eval_segment]
  · split_ifs <;> simp [eval_segment]; ring
  · split_ifs <;> simp [eval_segment]; ring

private lemma linkDet_eq {n : ℕ} (w : BraidWord n) :
    linkDet w = ((intMat w).submatrix
      (fun x : {x : Fin (w.length + 1) × Fin n // ¬(x.1.val = 0 ∧ x.2.val = 0)} => x.1)
      (fun x => x.1)).det.natAbs := by
  unfold linkDet alexanderPoly
  congr 1
  rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
  congr 1
  ext r c
  exact eval_matrix w r.1 c.1

/-- A segment has the coefficient `1` in a relation that names it. -/
theorem segment_self : segment ([] : BraidWord 1) (0, 0) 0 0 = 1 := by simp [segment]

/-- A segment has the coefficient `0`, not `1`, for a segment at another level. -/
theorem segment_ne_one : segment ([] : BraidWord 1) (0, 0) 1 0 ≠ 1 := by simp [segment]

/-- The entries of Alexander's matrix at the crossing of the word `σ₀` on two strands: the
overcrossing arc, in the position `0` before the crossing, has the coefficient `1 - X`. -/
theorem alexanderMatrix_over :
    alexanderMatrix (n := 2) [(⟨0, Nat.one_pos⟩, true)] (0, 0) (0, 0) = 1 - Polynomial.X := by
  simp [alexanderMatrix, segment]

/-- The undercrossing arc after the crossing does not have the coefficient `0`. -/
theorem alexanderMatrix_under_ne_zero :
    alexanderMatrix (n := 2) [(⟨0, Nat.one_pos⟩, true)] (0, 0) (1, 0) ≠ 0 := by
  simp [alexanderMatrix, segment]

/-- The Alexander polynomial of the unknot, as a closed 1-braid, is `1`. -/
theorem alexanderPoly_unknot : alexanderPoly ([] : BraidWord 1) = 1 := by
  have : IsEmpty {x : Fin (([] : BraidWord 1).length + 1) × Fin 1 //
      ¬(x.1.val = 0 ∧ x.2.val = 0)} := ⟨fun ⟨⟨a, b⟩, h⟩ => h (by
        have := a.2; have := b.2; simp at *)⟩
  unfold alexanderPoly
  exact Matrix.det_isEmpty

/-- The Alexander polynomial of the unknot is not `0`. -/
theorem alexanderPoly_unknot_ne_zero : alexanderPoly ([] : BraidWord 1) ≠ 0 := by
  rw [alexanderPoly_unknot]; exact one_ne_zero

/-- The closure of `σ₀` on two strands is an unknot, of determinant `1`. -/
theorem linkDet_unknot : linkDet (n := 2) [(⟨0, Nat.one_pos⟩, true)] = 1 := by
  rw [linkDet_eq]; decide +kernel

/-- The unlink of two components has the determinant `0`. -/
theorem linkDet_unlink : linkDet ([] : BraidWord 2) = 0 := by
  rw [linkDet_eq]; decide +kernel

/-- The Hopf link, the closure of `σ₀²`, has the determinant `2`. -/
theorem linkDet_hopf :
    linkDet (n := 2) [(⟨0, Nat.one_pos⟩, true), (⟨0, Nat.one_pos⟩, true)] = 2 := by
  rw [linkDet_eq]; decide +kernel

/-- The word `σ₀ σ₀⁻¹` closes to the unlink, so its determinant is not `2`. -/
theorem linkDet_cancel_ne_two :
    linkDet (n := 2) [(⟨0, Nat.one_pos⟩, true), (⟨0, Nat.one_pos⟩, false)] ≠ 2 := by
  rw [linkDet_eq]; decide +kernel

/-! ## Definitions that state the published theorems -/

/-- The point over the vertex `1` of the triangle at height `1` belongs to every ideal tetrahedron
of the model. -/
theorem mem_idealTet (β γ : ℝ) : (⟨(1, 1), one_pos⟩ : H3) ∈ idealTet β γ := by
  refine ⟨subset_convexHull ℝ _ (by simp), ?_⟩
  norm_num

/-- A point below the unit hemisphere does not belong to it. -/
theorem not_mem_idealTet (β γ : ℝ) : ¬(⟨(0, 1 / 2), one_half_pos⟩ : H3) ∈ idealTet β γ := by
  rintro ⟨-, h⟩
  norm_num at h

/-- The word `R L` has the product `[[2, 1], [1, 1]]`. -/
theorem wordMat_RL : (wordMat [true, false]).1 = !![2, 1; 1, 1] := by decide

/-- The words `R` and `L` have different products. -/
theorem wordMat_ne : wordMat [true] ≠ wordMat [false] := by decide

/-- The tetrahedron of the first layer, for the letter `R`, meets the edge of slope `(1, 0)` in two
opposite edges. -/
theorem layerAngle_R (θ : Fin 3 → ℝ) : layerAngle 1 true θ ![1, 0] = 2 * θ 0 := by
  have h1 : ¬((![1, 0] : Fin 2 → ℤ) = ![1, 1] ∨ (![1, 0] : Fin 2 → ℤ) = -![1, 1]) := by decide
  have h2 : ¬((![1, 0] : Fin 2 → ℤ) = ![0, 1] ∨ (![1, 0] : Fin 2 → ℤ) = -![0, 1]) := by decide
  have h3 : ¬((![1, 0] : Fin 2 → ℤ) = ![2, 1] ∨ (![1, 0] : Fin 2 → ℤ) = -![2, 1]) := by decide
  simp only [layerAngle, Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec, h1, h2, h3,
    ite_true, ite_false, true_or]
  ring

/-- With positive angles that contribution is not `0`. -/
theorem layerAngle_R_ne_zero (θ : Fin 3 → ℝ) (h : 0 < θ 0) :
    layerAngle 1 true θ ![1, 0] ≠ 0 := by
  rw [layerAngle_R]; positivity

/-- The core of the open solid torus is a tubular circle in it. -/
theorem isTubular_core :
    IsTubular {x : Metric.ball (0 : ℂ) 1 × Circle | (x.1 : ℂ) = 0} 1 fun _ => id := by
  refine ⟨le_rfl, fun _ => Topology.IsOpenEmbedding.id,
    fun i j h => (h (Subsingleton.elim i j)).elim, ?_⟩
  ext x
  exact ⟨fun h => ⟨0, x, h, rfl⟩, fun ⟨_, p, h, e⟩ => e ▸ h⟩

/-- No set is a union of zero tubular circles in the sense of `IsTubular`, which asks for at least
one. -/
theorem not_isTubular_zero {N : Type} [TopologicalSpace N] (C : Set N)
    (h : Fin 0 → Metric.ball (0 : ℂ) 1 × Circle → N) : ¬IsTubular C 0 h :=
  fun H => absurd H.1 (by decide)

/-- The identity is a lift that acts by the identity matrix. -/
theorem isPillowLift_id : IsPillowLift id 1 := by
  refine ⟨fun x y n h i => ?_, fun x y h i => h i⟩
  rw [id, id, h i]
  fin_cases i <;> simp [Fin.sum_univ_two]

/-- The identity does not act by the matrix `R`. -/
theorem not_isPillowLift_id : ¬IsPillowLift id matR := by
  rintro ⟨h, -⟩
  have hx : ¬∃ n : Fin 2 → ℤ, ∀ i, (![1 / 2, 0] : Fin 2 → ℝ) i = n i := by
    rintro ⟨n, hn⟩
    have h0 := hn 0
    simp only [Matrix.cons_val_zero] at h0
    have : (2 * n 0 : ℤ) = 1 := by
      have : (2 * n 0 : ℝ) = 1 := by rw [← h0]; norm_num
      exact_mod_cast this
    omega
  have hy : ¬∃ n : Fin 2 → ℤ, ∀ i, (![1 / 2, 2] : Fin 2 → ℝ) i = n i := by
    rintro ⟨n, hn⟩
    exact hx ⟨![n 0, 0], fun i => by
      fin_cases i
      · simpa using hn 0
      · simp⟩
  have := h ⟨_, hx⟩ ⟨_, hy⟩ ![0, 1] (fun i => by fin_cases i <;> simp) 0
  simp [matR, Fin.sum_univ_two] at this

end StableKnotVolume.Sanity
