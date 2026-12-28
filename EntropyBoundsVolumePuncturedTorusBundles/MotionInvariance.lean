/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EntropyBoundsVolumePuncturedTorusBundles.Motions
public import Mathlib.Algebra.Order.Group.MinMax
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Topology.Separation.Hausdorff

/-!
# Homotopic motions sweep out equivalent links

If the points of one motion are moved to the points of another one along straight lines, for all
times at once, and no two points collide on the way, then a homeomorphism of the 3-sphere takes the
link of the first motion to the link of the second one.
-/

@[expose] public section

noncomputable section

namespace StableKnotVolume.Motion

/-! ## Coordinates on the 3-sphere -/

/-- The point of the 3-sphere in the direction `(z, s e^{2 π i t})`. -/
def pt (z : ℂ) (s t : ℝ) : S3 := toS3 (z, s * turn t)

/-- The pair `(z, s turn t)` is not `0` if `z` or `s` is not `0`. -/
theorem pt_pair_ne_zero {z : ℂ} {s : ℝ} (h : z ≠ 0 ∨ s ≠ 0) (t : ℝ) :
    ((z, (s : ℂ) * turn t) : ℂ × ℂ) ≠ 0 := by
  intro h1
  rcases h with h | h
  · exact h (congrArg Prod.fst h1)
  · exact mul_ne_zero (Complex.ofReal_ne_zero.2 h) (turn_ne_zero t) (congrArg Prod.snd h1)

/-- If `z` or `s` is not `0`, a common positive factor of `z` and `s` does not change the point. -/
theorem pt_smul {z : ℂ} {s : ℝ} (h : z ≠ 0 ∨ s ≠ 0) (t : ℝ) {r : ℝ} (hr : 0 < r) :
    pt (r * z) (r * s) t = pt z s t := by
  rw [pt, pt, ← toS3_smul hr (pt_pair_ne_zero h t)]
  congr 1
  refine Prod.ext ?_ ?_
  · rw [Prod.smul_fst, Complex.real_smul]
  · rw [Prod.smul_snd, Complex.real_smul]; push_cast; ring

/-- For `s = 0` the point does not depend on the time. -/
theorem pt_zero (z : ℂ) (t u : ℝ) : pt z 0 t = pt z 0 u := by simp [pt]

/-- If two pairs with `s, s' ≥ 0`, both not `0`, give the same point, then they differ by a positive
factor, and `s = 0` or the times agree on the circle. -/
theorem pt_eq {z z' : ℂ} {s s' t t' : ℝ} (hs : 0 ≤ s) (hs' : 0 ≤ s') (h : z ≠ 0 ∨ s ≠ 0)
    (h' : z' ≠ 0 ∨ s' ≠ 0) (he : pt z s t = pt z' s' t') :
    ∃ r : ℝ, 0 < r ∧ z' = r * z ∧ s' = r * s ∧ (s = 0 ∨ turn t = turn t') := by
  obtain ⟨r, hr, h1⟩ := exists_smul_of_toS3_eq (pt_pair_ne_zero h t) (pt_pair_ne_zero h' t') he
  have h2 : z' = r * z := by simpa using congrArg Prod.fst h1
  have h3 : (s' : ℂ) * turn t' = r * (s * turn t) := by simpa using congrArg Prod.snd h1
  have h4 : s' = r * s := by
    have := congrArg norm h3
    simpa [norm_turn, abs_of_nonneg hs, abs_of_nonneg hs', abs_of_pos hr] using this
  refine ⟨r, hr, h2, h4, or_iff_not_imp_left.2 fun h5 => ?_⟩
  rw [h4] at h3
  push_cast at h3
  have h6 : ((r : ℂ) * s) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') (Complex.ofReal_ne_zero.2 h5)
  exact (mul_left_cancel₀ h6 (by linear_combination h3)).symm

/-- Every point of the 3-sphere is of the form `pt z s t` with `s ≥ 0`, with `t` in `[0, 1]` and
with `z` or `s` not `0`. -/
theorem exists_pt (p : S3) : ∃ (z : ℂ) (s : ℝ) (t : ℝ), 0 ≤ s ∧ t ∈ Set.Icc (0 : ℝ) 1 ∧
    (z ≠ 0 ∨ s ≠ 0) ∧ p = pt z s t := by
  obtain ⟨t, ht, h⟩ := exists_turn p.1.2
  refine ⟨p.1.1, ‖p.1.2‖, t, norm_nonneg _, ht, ?_, ?_⟩
  · by_contra h1
    push Not at h1
    have := p.2
    rw [h1.1, h1.2] at this
    simp at this
  · rw [pt, ← h, Prod.mk.eta, toS3_coe]

/-! ## Homeomorphisms that move the points of each plane -/

/-- A family of bijections of the plane, one for each time and each scale `s ≥ 0`, that is
homogeneous, is the identity for `s = 0`, and matches at the ends of the pieces of time. -/
structure IsFibreMap (m : ℕ) (f : ℕ → ℝ → ℝ → ℂ → ℂ) : Prop where
  cont : ∀ k, Continuous fun x : ℝ × ℝ × ℂ => f k x.1 x.2.1 x.2.2
  glue : ∀ k < m, f k 1 = f (k + 1) 0
  per : f m 0 = f 0 0
  hom : ∀ (k : ℕ) (τ s : ℝ) (z : ℂ) (r : ℝ), 0 < r → f k τ (r * s) (r * z) = r * f k τ s z
  zero : ∀ (k : ℕ) (τ : ℝ) (z : ℂ), f k τ 0 z = z
  bij : ∀ k < m, ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ s, 0 ≤ s → Function.Bijective (f k τ s)

/-- The parameters of the 3-sphere: a piece of time, the parameter in this piece, and the first
coordinate. -/
abbrev Dom (m : ℕ) : Type := Fin m × Set.Icc (0 : ℝ) 1 × Metric.closedBall (0 : ℂ) 1

/-- The modulus of the second coordinate of a point of the 3-sphere with the first one `z`. -/
def height (z : ℂ) : ℝ := √(1 - ‖z‖ ^ 2)

/-- The function `height` is nonnegative. -/
theorem height_nonneg (z : ℂ) : 0 ≤ height z := Real.sqrt_nonneg _

/-- The function `height` is continuous. -/
theorem continuous_height : Continuous height := by unfold height; fun_prop

/-- The numbers `z` and `height z` are not both `0`. -/
theorem height_ne (z : ℂ) : z ≠ 0 ∨ height z ≠ 0 := by
  by_contra h
  push Not at h
  have := h.2
  rw [height, h.1] at this
  simp at this

/-- A positive multiple of a pair `(z, s) ≠ 0` with `s ≥ 0` belongs to the parameters of the
3-sphere, for every `k < m` and every `τ` in `[0, 1]`. -/
theorem exists_dom {m k : ℕ} (hk : k < m) {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) {s : ℝ}
    (hs : 0 ≤ s) {z : ℂ} (h : z ≠ 0 ∨ s ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ ∃ x : Dom m, x.1.val = k ∧ x.2.1.val = τ ∧ x.2.2.val = r * z ∧
      height x.2.2.val = r * s := by
  have h0 : 0 < ‖z‖ ^ 2 + s ^ 2 := by
    rcases h with h | h
    · have := norm_pos_iff.2 h; positivity
    · have := sq_nonneg ‖z‖; positivity
  set a := √(‖z‖ ^ 2 + s ^ 2) with ha
  have h1 : 0 < a := Real.sqrt_pos.2 h0
  have h2 : a ^ 2 = ‖z‖ ^ 2 + s ^ 2 := Real.sq_sqrt h0.le
  have h3 : ‖((a⁻¹ : ℝ) : ℂ) * z‖ = a⁻¹ * ‖z‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_pos.2 h1).le]
  have h4 : 1 - (a⁻¹ * ‖z‖) ^ 2 = (a⁻¹ * s) ^ 2 := by
    field_simp; linarith
  refine ⟨a⁻¹, inv_pos.2 h1, ⟨⟨k, hk⟩, ⟨τ, hτ⟩, ⟨((a⁻¹ : ℝ) : ℂ) * z, ?_⟩⟩, rfl, rfl, rfl, ?_⟩
  · rw [mem_closedBall_zero_iff, h3]
    have h5 := sq_nonneg (a⁻¹ * s)
    have h6 : 0 ≤ a⁻¹ * ‖z‖ := by positivity
    nlinarith
  · show height (((a⁻¹ : ℝ) : ℂ) * z) = _
    rw [height, h3, h4, Real.sqrt_sq (by positivity)]

section Fibred

variable {m : ℕ} {c c' : ℕ → ℝ} {f : ℕ → ℝ → ℝ → ℂ → ℂ}

private theorem IsFibreMap.ne (hf : IsFibreMap m f) {k : ℕ} {τ : ℝ} {s : ℝ} {z : ℂ}
    (h : z ≠ 0 ∨ s ≠ 0) : f k τ s z ≠ 0 ∨ s ≠ 0 := by
  by_cases h1 : s = 0
  · subst h1
    rw [hf.zero]
    exact h
  · exact Or.inr h1

private theorem clock_glue (hc : IsClock m c) (k : ℕ) :
    turn (clockTime c k 1) = turn (clockTime c (k + 1) 0) ∧
      turn (clockTime c m 0) = turn (clockTime c 0 0) := by
  constructor
  · rw [clockTime_one, clockTime_zero]
  · rw [clockTime_zero, clockTime_zero, hc.one, hc.zero, turn_one, turn_zero]

private theorem IsFibreMap.forward (hf : IsFibreMap m f) (hc : IsClock m c) (hc' : IsClock m c')
    {k l : ℕ} (hk : k < m) (hl : l < m) {τ ρ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1)
    (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) {s u : ℝ} (hs : 0 ≤ s) (hu : 0 ≤ u) {z y : ℂ}
    (h : z ≠ 0 ∨ s ≠ 0) (h' : y ≠ 0 ∨ u ≠ 0)
    (he : pt z s (clockTime c k τ) = pt y u (clockTime c l ρ)) :
    pt (f k τ s z) s (clockTime c' k τ) = pt (f l ρ u y) u (clockTime c' l ρ) := by
  obtain ⟨r, hr, rfl, rfl, h1⟩ := pt_eq hs hu h h' he
  rw [hf.hom l ρ s z r hr, pt_smul (hf.ne h) _ hr]
  rcases h1 with rfl | h1
  · rw [hf.zero, hf.zero]; exact pt_zero _ _ _
  · have h2 := hc.glue hk hl hτ hρ h1 (fun k τ => (f k τ, turn (clockTime c' k τ)))
      (fun k hk => Prod.ext (hf.glue k hk) (clock_glue hc' k).1)
      (Prod.ext hf.per (clock_glue hc' 0).2)
    have h3 : f k τ = f l ρ := congrArg Prod.fst h2
    have h4 : turn (clockTime c' k τ) = turn (clockTime c' l ρ) := congrArg Prod.snd h2
    rw [pt, pt, h3, h4]

private theorem IsFibreMap.backward (hf : IsFibreMap m f) (hc : IsClock m c) (hc' : IsClock m c')
    {k l : ℕ} (hk : k < m) (hl : l < m) {τ ρ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1)
    (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) {s u : ℝ} (hs : 0 ≤ s) (hu : 0 ≤ u) {z y : ℂ}
    (h : z ≠ 0 ∨ s ≠ 0) (h' : y ≠ 0 ∨ u ≠ 0)
    (he : pt (f k τ s z) s (clockTime c' k τ) = pt (f l ρ u y) u (clockTime c' l ρ)) :
    pt z s (clockTime c k τ) = pt y u (clockTime c l ρ) := by
  obtain ⟨r, hr, h0, rfl, h1⟩ := pt_eq hs hu (hf.ne h) (hf.ne h') he
  rw [← hf.hom k τ s z r hr] at h0
  rcases h1 with rfl | h1
  · rw [mul_zero, hf.zero, hf.zero] at h0
    rw [h0, pt_smul h _ hr]; exact pt_zero _ _ _
  · have h2 := hc'.glue hk hl hτ hρ h1 (fun k τ => (f k τ, turn (clockTime c k τ)))
      (fun k hk => Prod.ext (hf.glue k hk) (clock_glue hc k).1)
      (Prod.ext hf.per (clock_glue hc 0).2)
    have h3 : f k τ = f l ρ := congrArg Prod.fst h2
    have h4 : turn (clockTime c k τ) = turn (clockTime c l ρ) := congrArg Prod.snd h2
    rw [h3] at h0
    rw [(hf.bij l hl ρ hρ _ hu).1 h0, pt_smul h _ hr, pt, pt, h4]

/-- A fibre map gives a homeomorphism of the 3-sphere, which may also change the clock. -/
theorem IsFibreMap.exists_homeomorph (hf : IsFibreMap m f) (hc : IsClock m c)
    (hc' : IsClock m c') : ∃ Φ : S3 ≃ₜ S3, ∀ k < m, ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ s, 0 ≤ s →
      ∀ z : ℂ, z ≠ 0 ∨ s ≠ 0 →
        Φ (pt z s (clockTime c k τ)) = pt (f k τ s z) s (clockTime c' k τ) := by
  let q : Dom m → S3 := fun x => pt x.2.2.1 (height x.2.2.1) (clockTime c x.1.1 x.2.1.1)
  let g : Dom m → S3 := fun x =>
    pt (f x.1.1 x.2.1.1 (height x.2.2.1) x.2.2.1) (height x.2.2.1) (clockTime c' x.1.1 x.2.1.1)
  have h1 : Continuous fun x : Set.Icc (0 : ℝ) 1 × Metric.closedBall (0 : ℂ) 1 => x.2.1 := by
    fun_prop
  have h2 : Continuous fun x : Set.Icc (0 : ℝ) 1 × Metric.closedBall (0 : ℂ) 1 => height x.2.1 :=
    continuous_height.comp h1
  have h3 : ∀ (c : ℕ → ℝ) (k : ℕ), Continuous fun x : Set.Icc (0 : ℝ) 1 ×
      Metric.closedBall (0 : ℂ) 1 => turn (clockTime c k x.1.1) := fun c k =>
    continuous_turn.comp ((continuous_clockTime c k).comp (by fun_prop))
  have hq : Continuous q := by
    refine continuous_prod_of_discrete_left.2 fun k => ?_
    refine continuous_toS3_comp ?_ fun x => pt_pair_ne_zero (height_ne _) _
    exact h1.prodMk ((Complex.continuous_ofReal.comp h2).mul (h3 c k.1))
  have hg : Continuous g := by
    refine continuous_prod_of_discrete_left.2 fun k => ?_
    refine continuous_toS3_comp ?_ fun x => pt_pair_ne_zero (hf.ne (height_ne _)) _
    have h4 : Continuous fun x : Set.Icc (0 : ℝ) 1 × Metric.closedBall (0 : ℂ) 1 =>
        f k.1 x.1.1 (height x.2.1) x.2.1 :=
      (hf.cont k.1).comp (f := fun x : Set.Icc (0 : ℝ) 1 × Metric.closedBall (0 : ℂ) 1 =>
        (x.1.1, height x.2.1, x.2.1)) (Continuous.prodMk (by fun_prop) (h2.prodMk h1))
    exact h4.prodMk ((Complex.continuous_ofReal.comp h2).mul (h3 c' k.1))
  have hrep : ∀ k < m, ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ s, 0 ≤ s → ∀ z : ℂ, z ≠ 0 ∨ s ≠ 0 →
      ∃ x, q x = pt z s (clockTime c k τ) ∧ g x = pt (f k τ s z) s (clockTime c' k τ) := by
    intro k hk τ hτ s hs z h
    obtain ⟨r, hr, x, h1, h2, h3, h4⟩ := exists_dom hk hτ hs h
    refine ⟨x, ?_, ?_⟩
    · simp only [q, h1, h2, h3]
      rw [← h3, h4, h3, pt_smul h _ hr]
    · simp only [g, h1, h2]
      rw [h4, h3, hf.hom _ _ _ _ _ hr, pt_smul (hf.ne h) _ hr]
  have hqs : Function.Surjective q := by
    intro p
    obtain ⟨z, s, t, hs, ht, h, rfl⟩ := exists_pt p
    obtain ⟨k, hk, τ, hτ, rfl⟩ := hc.exists_piece ht
    obtain ⟨x, h1, -⟩ := hrep k hk τ hτ s hs z h
    exact ⟨x, h1⟩
  have hgs : Function.Surjective g := by
    intro p
    obtain ⟨z, s, t, hs, ht, h, rfl⟩ := exists_pt p
    obtain ⟨k, hk, τ, hτ, rfl⟩ := hc'.exists_piece ht
    obtain ⟨y, rfl⟩ := (hf.bij k hk τ hτ s hs).2 z
    have h' : y ≠ 0 ∨ s ≠ 0 := by
      by_cases h1 : s = 0
      · subst h1; rwa [hf.zero] at h
      · exact Or.inr h1
    obtain ⟨x, -, h1⟩ := hrep k hk τ hτ s hs y h'
    exact ⟨x, h1⟩
  have hqg : ∀ x y, q x = q y → g x = g y := fun x y h =>
    hf.forward hc hc' x.1.2 y.1.2 x.2.1.2 y.2.1.2 (height_nonneg _) (height_nonneg _)
      (height_ne _) (height_ne _) h
  have hgq : ∀ x y, g x = g y → q x = q y := fun x y h =>
    hf.backward hc hc' x.1.2 y.1.2 x.2.1.2 y.2.1.2 (height_nonneg _) (height_nonneg _)
      (height_ne _) (height_ne _) h
  let φ : S3 → S3 := fun p => g (Function.surjInv hqs p)
  have hφ : ∀ x, φ (q x) = g x := fun x => hqg _ _ (Function.surjInv_eq hqs _)
  have hφc : Continuous φ :=
    (Topology.IsQuotientMap.of_surjective_continuous hqs hq).continuous_iff.2
      (hg.congr fun x => (hφ x).symm)
  have hφb : Function.Bijective φ := by
    constructor
    · intro p p' h
      obtain ⟨x, rfl⟩ := hqs p
      obtain ⟨y, rfl⟩ := hqs p'
      rw [hφ, hφ] at h
      exact hgq _ _ h
    · intro p
      obtain ⟨x, rfl⟩ := hgs p
      exact ⟨q x, hφ x⟩
  have : CompactSpace S3 := hqs.compactSpace hq
  refine ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective φ hφb) hφc, ?_⟩
  intro k hk τ hτ s hs z h
  obtain ⟨x, h1, h2⟩ := hrep k hk τ hτ s hs z h
  rw [← h1, ← h2]
  exact hφ x

end Fibred

/-! ## One small move -/

private theorem bijective_add_of_contraction {g : ℂ → ℂ} {K : ℝ} (hK : 0 ≤ K) (hK1 : K < 1)
    (h : ∀ z w, ‖g z - g w‖ ≤ K * ‖z - w‖) : Function.Bijective fun z => z + g z := by
  constructor
  · intro z w hzw
    have h1 : g w - g z = z - w := by linear_combination -hzw
    have h2 := h w z
    rw [h1, norm_sub_rev w z] at h2
    have h3 : ‖z - w‖ = 0 := by nlinarith [norm_nonneg (z - w)]
    exact sub_eq_zero.1 (norm_eq_zero.1 h3)
  · intro w
    have h1 : ContractingWith ⟨K, hK⟩ fun z => w - g z :=
      ⟨by exact_mod_cast hK1, LipschitzWith.of_dist_le_mul fun x y => by
        rw [dist_eq_norm, dist_eq_norm, norm_sub_rev x y]
        have := h y x
        rwa [show w - g x - (w - g y) = g y - g x by ring]⟩
    refine ⟨ContractingWith.fixedPoint _ h1, ?_⟩
    have h2 : w - g (ContractingWith.fixedPoint _ h1) = ContractingWith.fixedPoint _ h1 :=
      h1.fixedPoint_isFixedPt
    show ContractingWith.fixedPoint _ h1 + g (ContractingWith.fixedPoint _ h1) = w
    linear_combination -h2

variable {n : ℕ}

/-- The map of the plane that adds to `z` the sum over `i` of the displacements
`β' k τ i - β k τ i`, each multiplied by the number `max 0 (s - ‖z - s * β k τ i‖ / δ)`. -/
def push (δ : ℝ) (β β' : ℕ → ℝ → Fin n → ℂ) (k : ℕ) (τ s : ℝ) (z : ℂ) : ℂ :=
  z + ∑ i, ((max 0 (s - ‖z - s * β k τ i‖ / δ) : ℝ) : ℂ) * (β' k τ i - β k τ i)

/-- A pair of motions, on the same pieces of time, that match at the ends of the pieces by the same
permutations. -/
structure IsMotionPair (m : ℕ) (β β' : ℕ → ℝ → Fin n → ℂ) : Prop where
  cont : ∀ k i, Continuous fun τ => β k τ i
  cont' : ∀ k i, Continuous fun τ => β' k τ i
  glue : ∀ k < m, ∃ σ : Equiv.Perm (Fin n), ∀ i,
    β k 1 i = β (k + 1) 0 (σ i) ∧ β' k 1 i = β' (k + 1) 0 (σ i)
  per : β m 0 = β 0 0 ∧ β' m 0 = β' 0 0

private theorem push_bijective {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 ≤ ε) (hn : n * ε / δ < 1)
    {β β' : ℕ → ℝ → Fin n → ℂ} {k : ℕ} {τ : ℝ} (h : ∀ i, ‖β' k τ i - β k τ i‖ ≤ ε) (s : ℝ) :
    Function.Bijective (push δ β β' k τ s) := by
  refine bijective_add_of_contraction (K := n * ε / δ) (by positivity) hn fun z w => ?_
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have h1 : ∀ i ∈ Finset.univ, ‖((max 0 (s - ‖z - s * β k τ i‖ / δ) : ℝ) : ℂ) *
      (β' k τ i - β k τ i) - ((max 0 (s - ‖w - s * β k τ i‖ / δ) : ℝ) : ℂ) *
      (β' k τ i - β k τ i)‖ ≤ ‖z - w‖ / δ * ε := by
    intro i _
    rw [← sub_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul ?_ (h i) (norm_nonneg _) (by positivity)
    refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp; positivity) ?_)
    rw [show s - ‖z - s * β k τ i‖ / δ - (s - ‖w - s * β k τ i‖ / δ) =
      (‖w - s * β k τ i‖ - ‖z - s * β k τ i‖) / δ by ring, abs_div, abs_of_pos hδ]
    refine div_le_div_of_nonneg_right ((abs_norm_sub_norm_le _ _).trans ?_) hδ.le
    rw [show w - s * β k τ i - (z - s * β k τ i) = -(z - w) by ring, norm_neg]
  refine (Finset.sum_le_sum h1).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

private theorem isFibreMap_push {m : ℕ} {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 ≤ ε) (hn : n * ε / δ < 1)
    {β β' : ℕ → ℝ → Fin n → ℂ} (hβ : IsMotionPair m β β')
    (h : ∀ k < m, ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ i, ‖β' k τ i - β k τ i‖ ≤ ε) :
    IsFibreMap m (push δ β β') where
  cont k := by
    unfold push
    have h1 := hβ.cont k
    have h2 := hβ.cont' k
    fun_prop
  glue k hk := by
    obtain ⟨σ, hσ⟩ := hβ.glue k hk
    funext s z
    unfold push
    congr 1
    refine Fintype.sum_equiv σ _ _ fun i => ?_
    rw [(hσ i).1, (hσ i).2]
  per := by
    funext s z
    unfold push
    rw [hβ.per.1, hβ.per.2]
  hom k τ s z r hr := by
    unfold push
    rw [mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : ‖(r : ℂ) * z - ((r * s : ℝ) : ℂ) * β k τ i‖ = r * ‖z - s * β k τ i‖ := by
      rw [show (r : ℂ) * z - ((r * s : ℝ) : ℂ) * β k τ i = r * (z - s * β k τ i) by
        push_cast; ring, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
    have h2 : max 0 (r * s - r * ‖z - s * β k τ i‖ / δ) =
        r * max 0 (s - ‖z - s * β k τ i‖ / δ) := by
      rw [mul_max_of_nonneg _ _ hr.le, mul_zero]
      congr 1; ring
    rw [h1, h2]
    push_cast
    ring
  zero k τ z := by
    unfold push
    rw [Finset.sum_eq_zero, add_zero]
    intro i _
    rw [max_eq_left, Complex.ofReal_zero, zero_mul]
    have : 0 ≤ ‖z - ((0 : ℝ) : ℂ) * β k τ i‖ / δ := by positivity
    linarith
  bij k hk τ hτ s _ := push_bijective hδ hε hn (h k hk τ hτ) s

private theorem isFibreMap_id (m : ℕ) : IsFibreMap m fun _ _ _ z => z where
  cont _ := by fun_prop
  glue _ _ := rfl
  per := rfl
  hom _ _ _ _ _ _ := rfl
  zero _ _ _ := rfl
  bij _ _ _ _ _ _ := Function.bijective_id

private theorem push_point {δ : ℝ} (hδ : 0 < δ) {β β' : ℕ → ℝ → Fin n → ℂ} {k : ℕ} {τ : ℝ}
    (h : ∀ i j, i ≠ j → δ ≤ ‖β k τ i - β k τ j‖) (i : Fin n) :
    push δ β β' k τ 1 (β k τ i) = β' k τ i := by
  unfold push
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    rw [max_eq_left, Complex.ofReal_zero, zero_mul]
    have h1 := h i j hj.symm
    rw [Complex.ofReal_one, one_mul, sub_nonpos, one_le_div hδ]
    exact h1
  · intro h1; exact absurd (Finset.mem_univ i) h1

private theorem image_pieceLink {m : ℕ} {c c' : ℕ → ℝ} {f : ℕ → ℝ → ℝ → ℂ → ℂ}
    (hf : IsFibreMap m f) (hc : IsClock m c) (hc' : IsClock m c') {β β' : ℕ → ℝ → Fin n → ℂ}
    (h : ∀ k < m, ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ i, f k τ 1 (β k τ i) = β' k τ i) :
    ∃ Φ : S3 ≃ₜ S3, Φ '' pieceLink m c β = pieceLink m c' β' := by
  obtain ⟨Φ, hΦ⟩ := hf.exists_homeomorph hc hc'
  have key : ∀ k < m, ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ i,
      Φ (toS3 (β k τ i, turn (clockTime c k τ))) = toS3 (β' k τ i, turn (clockTime c' k τ)) := by
    intro k hk τ hτ i
    have h1 := hΦ k hk τ hτ 1 zero_le_one (β k τ i) (Or.inr one_ne_zero)
    rw [h k hk τ hτ i, pt, pt, Complex.ofReal_one, one_mul, one_mul] at h1
    exact h1
  refine ⟨Φ, Set.ext fun p => ⟨?_, ?_⟩⟩
  · rintro ⟨_, ⟨k, hk, τ, hτ, i, rfl⟩, rfl⟩
    exact ⟨k, hk, τ, hτ, i, key k hk τ hτ i⟩
  · rintro ⟨k, hk, τ, hτ, i, rfl⟩
    exact ⟨_, ⟨k, hk, τ, hτ, i, rfl⟩, key k hk τ hτ i⟩

/-! ## The straight-line homotopy -/

/-- The motion at the parameter `s` of the straight-line homotopy from `β` to `β'`. -/
def between (β β' : ℕ → ℝ → Fin n → ℂ) (s : ℝ) (k : ℕ) (τ : ℝ) (i : Fin n) : ℂ :=
  β k τ i + s * (β' k τ i - β k τ i)

private theorem IsMotionPair.between {m : ℕ} {β β' : ℕ → ℝ → Fin n → ℂ}
    (h : IsMotionPair m β β') (s u : ℝ) :
    IsMotionPair m (between β β' s) (between β β' u) where
  cont k i := by
    have h1 := h.cont k i
    have h2 := h.cont' k i
    unfold Motion.between; fun_prop
  cont' k i := by
    have h1 := h.cont k i
    have h2 := h.cont' k i
    unfold Motion.between; fun_prop
  glue k hk := by
    obtain ⟨σ, hσ⟩ := h.glue k hk
    exact ⟨σ, fun i => by unfold Motion.between; rw [(hσ i).1, (hσ i).2]; exact ⟨rfl, rfl⟩⟩
  per := by
    constructor <;> funext i <;> unfold Motion.between <;> rw [h.per.1, h.per.2]

private theorem exists_separation {m : ℕ} {β β' : ℕ → ℝ → Fin n → ℂ} (h : IsMotionPair m β β')
    (hsep : ∀ k < m, ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ i j, i ≠ j →
      between β β' s k τ i ≠ between β β' s k τ j) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ k < m, ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ i j, i ≠ j →
      δ ≤ ‖between β β' s k τ i - between β β' s k τ j‖ := by
  have h1 : ∀ x : Fin m × {p : Fin n × Fin n // p.1 ≠ p.2}, ∃ δ : ℝ, 0 < δ ∧
      ∀ y ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1,
        δ ≤ ‖between β β' y.2 x.1 y.1 x.2.1.1 - between β β' y.2 x.1 y.1 x.2.1.2‖ := by
    intro x
    refine (isCompact_Icc.prod isCompact_Icc).exists_forall_le' ?_ ?_
    · have h2 := h.cont x.1
      have h3 := h.cont' x.1
      unfold between
      fun_prop
    · intro y hy
      exact norm_pos_iff.2 (sub_ne_zero.2 (hsep _ x.1.2 _ hy.1 _ hy.2 _ _ x.2.2))
  choose δ hδ hδ' using h1
  obtain ⟨d, hd, hd'⟩ := (Set.finite_univ (α := Fin m ×
    {p : Fin n × Fin n // p.1 ≠ p.2})).isCompact.exists_forall_le'
      (f := fun x => (δ x : ℝ)) (a := 0) continuous_of_discreteTopology.continuousOn fun x _ => hδ x
  exact ⟨d, hd, fun k hk τ hτ s hs i j hij =>
    (hd' (⟨k, hk⟩, ⟨(i, j), hij⟩) (Set.mem_univ _)).trans (hδ' (⟨k, hk⟩, ⟨(i, j), hij⟩) (τ, s)
      ⟨hτ, hs⟩)⟩

private theorem exists_bound {m : ℕ} {β β' : ℕ → ℝ → Fin n → ℂ} (h : IsMotionPair m β β') :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ k < m, ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ i, ‖β' k τ i - β k τ i‖ ≤ B := by
  have h1 : ∀ x : Fin m × Fin n, ∃ B : ℝ, ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      ‖β' x.1 τ x.2 - β x.1 τ x.2‖ ≤ B := by
    intro x
    refine isCompact_Icc.exists_bound_of_continuousOn ?_
    have h2 := h.cont x.1 x.2
    have h3 := h.cont' x.1 x.2
    fun_prop
  choose B hB using h1
  refine ⟨∑ x, |B x|, Finset.sum_nonneg fun x _ => abs_nonneg _, fun k hk τ hτ i => ?_⟩
  exact ((hB (⟨k, hk⟩, i) τ hτ).trans (le_abs_self _)).trans
    (Finset.single_le_sum (f := fun x => |B x|) (fun x _ => abs_nonneg _)
      (Finset.mem_univ ((⟨k, hk⟩, i) : Fin m × Fin n)))

/-- If no two points collide during the straight-line homotopy between two motions, then a
homeomorphism of the 3-sphere takes the link of the first motion to the link of the second one. The
two motions may have different clocks. -/
theorem exists_homeomorph_pieceLink {m : ℕ} {c c' : ℕ → ℝ} (hc : IsClock m c)
    (hc' : IsClock m c') {β β' : ℕ → ℝ → Fin n → ℂ} (h : IsMotionPair m β β')
    (hsep : ∀ k < m, ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ i j, i ≠ j →
      between β β' s k τ i ≠ between β β' s k τ j) :
    ∃ Φ : S3 ≃ₜ S3, Φ '' pieceLink m c β = pieceLink m c' β' := by
  obtain ⟨δ, hδ, h1⟩ := exists_separation h hsep
  obtain ⟨B, hB, h2⟩ := exists_bound h
  obtain ⟨N, hN⟩ := exists_nat_gt (n * B / δ)
  have hN0 : 0 < (N : ℝ) := lt_of_le_of_lt (by positivity) hN
  have key : ∀ j : ℕ, j ≤ N → ∃ Φ : S3 ≃ₜ S3,
      Φ '' pieceLink m c β = pieceLink m c' (between β β' (j / N)) := by
    intro j
    induction j with
    | zero =>
      intro _
      refine image_pieceLink (isFibreMap_id m) hc hc' fun k _ τ _ i => ?_
      simp [between]
    | succ j ih =>
      intro hj
      obtain ⟨Φ, hΦ⟩ := ih (Nat.le_of_succ_le hj)
      have h3 : (j : ℝ) / N ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by positivity, (div_le_one hN0).2 (by exact_mod_cast Nat.le_of_succ_le hj)⟩
      have h4 : n * (B / N) / δ < 1 := by
        rw [show n * (B / N) / δ = n * B / δ / N by ring, div_lt_one hN0]
        exact hN
      have h5 : ∀ k < m, ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ i,
          ‖between β β' ((j + 1 : ℕ) / N) k τ i - between β β' (j / N) k τ i‖ ≤ B / N := by
        intro k hk τ hτ i
        have h6 : between β β' (((j + 1 : ℕ) : ℝ) / N) k τ i - between β β' ((j : ℝ) / N) k τ i =
            ((1 / N : ℝ) : ℂ) * (β' k τ i - β k τ i) := by
          unfold between
          push_cast
          ring
        rw [h6, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
          one_div_mul_eq_div]
        exact div_le_div_of_nonneg_right (h2 k hk τ hτ i) hN0.le
      obtain ⟨Ψ, hΨ⟩ := image_pieceLink
        (isFibreMap_push hδ (by positivity) h4 (h.between (j / N) ((j + 1 : ℕ) / N)) h5) hc' hc'
        fun k hk τ hτ i => push_point hδ (h1 k hk τ hτ _ h3) i
      refine ⟨Φ.trans Ψ, ?_⟩
      rw [show (Φ.trans Ψ : S3 → S3) = Ψ ∘ Φ from rfl, Set.image_comp, hΦ, hΨ]
  obtain ⟨Φ, hΦ⟩ := key N le_rfl
  refine ⟨Φ, hΦ.trans ?_⟩
  congr 1
  funext k τ i
  unfold between
  rw [div_self hN0.ne']
  push_cast
  ring

/-- A homeomorphism of the 3-sphere restricts to the complements of a set and of its image. -/
def complHomeomorph (Φ : S3 ≃ₜ S3) {K L : Set S3} (h : Φ '' K = L) : Compl K ≃ₜ Compl L :=
  Φ.subtype fun x => by rw [← h, Φ.injective.mem_set_image]

end StableKnotVolume.Motion
