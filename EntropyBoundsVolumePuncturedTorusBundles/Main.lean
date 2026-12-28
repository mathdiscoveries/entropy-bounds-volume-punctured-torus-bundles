/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EntropyBoundsVolumePuncturedTorusBundles.PartC

/-!
# The three main theorems

The statements are those of `Challenge.lean`, word for word.
-/

@[expose] public section

noncomputable section

namespace StableKnotVolume


/-- **Part (A).** Let `A ∈ SL(2, ℤ)` with `|trace A| ≥ 3`. Then `M_A` and `M_{-A}` are hyperbolic,
`λ(A) > 1` and `vol M_A ≤ c₀ log λ(A)`. Each of the following is equivalent to equality.

* `A` is conjugate in `GL(2, ℤ)` to `(L R)^k` or `-(L R)^k` for some `k ≥ 1`.
* `M_A` or `M_{-A}` is, as a bundle over the circle, the mapping torus of `(L R)^k` for some
  `k ≥ 1`, that is, a cyclic cover of the figure-eight knot complement `M_{L R}`.
* `M_A` or `M_{-A}` is homeomorphic to such a cover.

The five hypotheses are published theorems. -/
theorem punctured_torus_bundle_volume_le (mostowPrasad : MostowPrasadRigidity)
    (milnor : MilnorIdealVolume) (gueritaudTriangulation : GueritaudTriangulation)
    (gueritaudHyperbolicity : GueritaudHyperbolicity) (futer : FuterVolumeBounds) :
    (∀ A : Matrix.SpecialLinearGroup (Fin 2) ℤ, 3 ≤ |A.1.trace| →
      IsHyperbolic (MappingTorus A) ∧ IsHyperbolic (MappingTorus (-A)) ∧ 1 < stretch A ∧
      vol (MappingTorus A) ≤ c0 * Real.log (stretch A) ∧
      (vol (MappingTorus A) = c0 * Real.log (stretch A) ↔
        ∃ (P : GL (Fin 2) ℤ) (k : ℕ), 1 ≤ k ∧
          (P.1 * A.1 * (P⁻¹).1 = ((matL * matR) ^ k).1 ∨
            P.1 * A.1 * (P⁻¹).1 = -((matL * matR) ^ k).1)) ∧
      (vol (MappingTorus A) = c0 * Real.log (stretch A) ↔
        ∃ (B : Matrix.SpecialLinearGroup (Fin 2) ℤ) (k : ℕ), (B = A ∨ B = -A) ∧ 1 ≤ k ∧
          ∃ e : MappingTorus B ≃ₜ MappingTorus ((matL * matR) ^ k),
            ∀ t, e '' fibre B t = fibre ((matL * matR) ^ k) t) ∧
      (vol (MappingTorus A) = c0 * Real.log (stretch A) ↔
        ∃ (B : Matrix.SpecialLinearGroup (Fin 2) ℤ) (k : ℕ), (B = A ∨ B = -A) ∧ 1 ≤ k ∧
          Nonempty (MappingTorus B ≃ₜ MappingTorus ((matL * matR) ^ k)))) := by
  intro A hA
  obtain ⟨v, h1, h2, h3⟩ := exists_volume mostowPrasad milnor gueritaudTriangulation
    gueritaudHyperbolicity futer hA
  have hle : v ≤ c0 * Real.log (stretch A) := by
    rcases h3 with h | ⟨h, -⟩
    · linarith
    · exact h.le
  have back : (∃ (B : Matrix.SpecialLinearGroup (Fin 2) ℤ) (k : ℕ), (B = A ∨ B = -A) ∧ 1 ≤ k ∧
      Nonempty (MappingTorus B ≃ₜ MappingTorus ((matL * matR) ^ k))) →
      v = c0 * Real.log (stretch A) := by
    rintro ⟨B, k, hB, hk, ⟨e⟩⟩
    exact volume_eq_of_homeomorph mostowPrasad milnor gueritaudTriangulation futer hA h1 h2 hB hk e
  have forth : v = c0 * Real.log (stretch A) → ∃ (B : Matrix.SpecialLinearGroup (Fin 2) ℤ) (k : ℕ),
      (B = A ∨ B = -A) ∧ 1 ≤ k ∧ ∃ P : GL (Fin 2) ℤ, P.1 * B.1 * (P⁻¹).1 =
        ((matL * matR) ^ k).1 := by
    intro h
    rcases h3 with h' | ⟨-, B, k, hB, hk, hc⟩
    · exact absurd h (ne_of_lt (by linarith))
    · exact ⟨B, k, hB, hk, exists_gl_of_isConj hc⟩
  have hv : vol (MappingTorus A) = v := vol_eq mostowPrasad h1
  refine ⟨⟨v, h1⟩, ⟨v, h2⟩, (stretch_spec A hA).1, by rw [hv]; exact hle, ?_, ?_, ?_⟩ <;> rw [hv]
  · constructor
    · intro h
      obtain ⟨B, k, hB, hk, P, hP⟩ := forth h
      refine ⟨P, k, hk, ?_⟩
      rcases hB with rfl | rfl
      · exact Or.inl hP
      · refine Or.inr ?_
        rw [← hP, Matrix.SpecialLinearGroup.coe_neg, Matrix.mul_neg, Matrix.neg_mul, neg_neg]
    · rintro ⟨P, k, hk, hP | hP⟩
      · obtain ⟨e, -⟩ := mappingTorus_homeomorph_of_conj P hP
        exact back ⟨A, k, Or.inl rfl, hk, ⟨e⟩⟩
      · have hP' : P.1 * (-A).1 * (P⁻¹).1 = ((matL * matR) ^ k).1 := by
          rw [Matrix.SpecialLinearGroup.coe_neg, Matrix.mul_neg, Matrix.neg_mul, hP, neg_neg]
        obtain ⟨e, -⟩ := mappingTorus_homeomorph_of_conj P hP'
        exact back ⟨-A, k, Or.inr rfl, hk, ⟨e⟩⟩
  · constructor
    · intro h
      obtain ⟨B, k, hB, hk, P, hP⟩ := forth h
      exact ⟨B, k, hB, hk, mappingTorus_homeomorph_of_conj P hP⟩
    · rintro ⟨B, k, hB, hk, e, -⟩
      exact back ⟨B, k, hB, hk, ⟨e⟩⟩
  · constructor
    · intro h
      obtain ⟨B, k, hB, hk, P, hP⟩ := forth h
      obtain ⟨e, -⟩ := mappingTorus_homeomorph_of_conj P hP
      exact ⟨B, k, hB, hk, ⟨e⟩⟩
    · exact back

/-- **The Kin-Kojima-Takasawa conjecture for the once-punctured torus** (the first equality of
their Conjecture 5.4). Among the once-punctured torus bundles `M_A` with `|trace A| ≥ 3`, the
quotient of the entropy `log λ(A)` by the volume of `M_A` has a least value. It is attained at
`A = L R` and equals `1 / c₀ = 0.4741…`. The five hypotheses are published theorems. -/
theorem kin_kojima_takasawa_punctured_torus (mostowPrasad : MostowPrasadRigidity)
    (milnor : MilnorIdealVolume) (gueritaudTriangulation : GueritaudTriangulation)
    (gueritaudHyperbolicity : GueritaudHyperbolicity) (futer : FuterVolumeBounds) :
    IsLeast {r : ℝ | ∃ A : Matrix.SpecialLinearGroup (Fin 2) ℤ, 3 ≤ |A.1.trace| ∧
        r = Real.log (stretch A) / vol (MappingTorus A)}
      (Real.log (stretch (matL * matR)) / vol (MappingTorus (matL * matR))) ∧
    Real.log (stretch (matL * matR)) / vol (MappingTorus (matL * matR)) = 1 / c0 := by
  have hA := punctured_torus_bundle_volume_le mostowPrasad milnor gueritaudTriangulation
    gueritaudHyperbolicity futer
  have h1 := volume_LR_pow milnor gueritaudTriangulation futer (k := 1) le_rfl
  have h2 := c0_mul_log_stretch_LR_pow (k := 1) le_rfl
  rw [pow_one] at h1 h2
  have h3 := vol_eq mostowPrasad h1
  have hc := c0_pos
  have hv := vTet_pos'
  have h4 : Real.log (stretch (matL * matR)) / vol (MappingTorus (matL * matR)) = 1 / c0 := by
    rw [h3, ← h2]
    have : Real.log (stretch (matL * matR)) ≠ 0 := by
      intro h
      rw [h] at h2
      push_cast at h2
      linarith
    field_simp
  refine ⟨⟨⟨matL * matR, by decide, rfl⟩, ?_⟩, h4⟩
  rintro r ⟨A, hA3, rfl⟩
  obtain ⟨⟨v, h5⟩, -, h6, h7, -⟩ := hA A hA3
  rw [h4]
  rw [vol_eq mostowPrasad h5] at h7 ⊢
  rw [div_le_div_iff₀ hc h5.pos]
  linarith

/-- **The main theorem**, under ten published theorems as hypotheses.

*Constants.* `1.01494 < v_tet < 1.01495`, `2.109135 < c₀ < 2.10914`, so that `c₀` rounds to
`2.10914`, and `4.2182 < 2 c₀ < 4.2183`, `2 c₀ < 2 π`.

*(A)* The statement of `punctured_torus_bundle_volume_le`.

*(B)* Let the closure `K` of the 3-braid `w` be hyperbolic. Then
`vol K < 4 c₀ arsinh (√(det K) / 2)`. If `w` is conjugate to
`D^m s₁^{p₁} s₂^{-q₁} ⋯ s₁^{p_k} s₂^{-q_k}` with `m` odd, `k ≥ 1` and all `pᵢ, qᵢ ≥ 1`, then
`vol K < 4 c₀ arcosh (√(det K) / 2) < 2 c₀ log (det K)`.

*(C)* If `vol K < 4 c arsinh (√(det K) / 2)` for every hyperbolic closed 3-braid `K`, then `c ≥ c₀`.
The closure `Wₙ` of `(s₁ s₂⁻¹)ⁿ` is hyperbolic for all large `n`, and `vol Wₙ / log (det Wₙ)` tends
to `2 c₀` as `n → ∞` through the `n` with `Wₙ` hyperbolic.

*(D)* There are hyperbolic closed 5-braids `K_N` with `det K_N = 0` for all `N` and `vol K_N → ∞`.
So no function `f` satisfies `vol K ≤ f (det K)` for every hyperbolic closed 5-braid `K`.

The closed braids are given by words in the generators, and every braid is spelled by a word. -/
theorem entropy_volume_and_three_braid_determinant (mostowPrasad : MostowPrasadRigidity)
    (milnor : MilnorIdealVolume) (gueritaudTriangulation : GueritaudTriangulation)
    (gueritaudHyperbolicity : GueritaudHyperbolicity) (futer : FuterVolumeBounds)
    (fkpBraidAndAxis : FKPBraidAndAxis) (fkpClosedThreeBraid : FKPClosedThreeBraid)
    (fkpThreeBraidVolume : FKPThreeBraidVolume) (thurston : ThurstonVolumeDecrease)
    (farbMargalit : FarbMargalitFourPunctures) :
    -- Constants
    (1.01494 < vTet ∧ vTet < 1.01495 ∧ 2.109135 < c0 ∧ c0 < 2.10914 ∧
      4.2182 < 2 * c0 ∧ 2 * c0 < 4.2183 ∧ 2 * c0 < 2 * Real.pi) ∧
    -- (A)
    (∀ A : Matrix.SpecialLinearGroup (Fin 2) ℤ, 3 ≤ |A.1.trace| →
      IsHyperbolic (MappingTorus A) ∧ IsHyperbolic (MappingTorus (-A)) ∧ 1 < stretch A ∧
      vol (MappingTorus A) ≤ c0 * Real.log (stretch A) ∧
      (vol (MappingTorus A) = c0 * Real.log (stretch A) ↔
        ∃ (P : GL (Fin 2) ℤ) (k : ℕ), 1 ≤ k ∧
          (P.1 * A.1 * (P⁻¹).1 = ((matL * matR) ^ k).1 ∨
            P.1 * A.1 * (P⁻¹).1 = -((matL * matR) ^ k).1)) ∧
      (vol (MappingTorus A) = c0 * Real.log (stretch A) ↔
        ∃ (B : Matrix.SpecialLinearGroup (Fin 2) ℤ) (k : ℕ), (B = A ∨ B = -A) ∧ 1 ≤ k ∧
          ∃ e : MappingTorus B ≃ₜ MappingTorus ((matL * matR) ^ k),
            ∀ t, e '' fibre B t = fibre ((matL * matR) ^ k) t) ∧
      (vol (MappingTorus A) = c0 * Real.log (stretch A) ↔
        ∃ (B : Matrix.SpecialLinearGroup (Fin 2) ℤ) (k : ℕ), (B = A ∨ B = -A) ∧ 1 ≤ k ∧
          Nonempty (MappingTorus B ≃ₜ MappingTorus ((matL * matR) ^ k)))) ∧
    -- (B)
    (∀ w : BraidWord 3, IsHyperbolic (Compl (closedBraid w)) →
      vol (Compl (closedBraid w)) < 4 * c0 * Real.arsinh (√(linkDet w) / 2) ∧
      ∀ (m : ℤ) (k : ℕ) (p q : Fin k → ℕ), Odd m → 1 ≤ k → (∀ i, 1 ≤ p i ∧ 1 ≤ q i) →
        IsConj (braidOf w) (fullTwist ^ m * altBraid p q) →
        vol (Compl (closedBraid w)) < 4 * c0 * Real.arcosh (√(linkDet w) / 2) ∧
        4 * c0 * Real.arcosh (√(linkDet w) / 2) < 2 * c0 * Real.log (linkDet w)) ∧
    -- (C)
    (∀ c : ℝ, (∀ w : BraidWord 3, IsHyperbolic (Compl (closedBraid w)) →
        vol (Compl (closedBraid w)) < 4 * c * Real.arsinh (√(linkDet w) / 2)) → c0 ≤ c) ∧
    (∀ᶠ n in Filter.atTop, IsHyperbolic (Compl (closedBraid (weave n)))) ∧
    Filter.Tendsto
      (fun n => vol (Compl (closedBraid (weave n))) / Real.log (linkDet (weave n)))
      (Filter.atTop ⊓ Filter.principal {n | IsHyperbolic (Compl (closedBraid (weave n)))})
      (nhds (2 * c0)) ∧
    -- (D)
    (∃ w : ℕ → BraidWord 5,
      (∀ N, IsHyperbolic (Compl (closedBraid (w N))) ∧ linkDet (w N) = 0) ∧
      Filter.Tendsto (fun N => vol (Compl (closedBraid (w N)))) Filter.atTop Filter.atTop) ∧
    ¬∃ f : ℕ → ℝ, ∀ w : BraidWord 5, IsHyperbolic (Compl (closedBraid w)) →
      vol (Compl (closedBraid w)) ≤ f (linkDet w) := by
  have hB : ∀ w : BraidWord 3, IsHyperbolic (Compl (closedBraid w)) →
      vol (Compl (closedBraid w)) < 4 * c0 * Real.arsinh (√(linkDet w) / 2) ∧
      ∀ (m : ℤ) (k : ℕ) (p q : Fin k → ℕ), Odd m → 1 ≤ k → (∀ i, 1 ≤ p i ∧ 1 ≤ q i) →
        IsConj (braidOf w) (fullTwist ^ m * altBraid p q) →
        vol (Compl (closedBraid w)) < 4 * c0 * Real.arcosh (√(linkDet w) / 2) ∧
        4 * c0 * Real.arcosh (√(linkDet w) / 2) < 2 * c0 * Real.log (linkDet w) := by
    rintro w ⟨v, hv⟩
    rw [vol_eq mostowPrasad hv]
    exact closedBraid_bounds mostowPrasad milnor gueritaudTriangulation gueritaudHyperbolicity futer
      fkpBraidAndAxis fkpClosedThreeBraid thurston farbMargalit w hv
  have hD := exists_five_braids mostowPrasad fkpThreeBraidVolume
  refine ⟨constants, punctured_torus_bundle_volume_le mostowPrasad milnor gueritaudTriangulation
    gueritaudHyperbolicity futer, hB,
    fun c hc => c0_le_of_bound mostowPrasad fkpThreeBraidVolume hc,
    eventually_isHyperbolic_weave fkpThreeBraidVolume,
    (tendsto_volume_weave mostowPrasad fkpThreeBraidVolume fun w hw => (hB w hw).1).mono_left
      inf_le_left, hD, ?_⟩
  rintro ⟨f, hf⟩
  obtain ⟨w, h1, h2⟩ := hD
  obtain ⟨N, hN⟩ := (h2.eventually_gt_atTop (f 0)).exists
  have := hf (w N) (h1 N).1
  rw [(h1 N).2] at this
  linarith

end StableKnotVolume
