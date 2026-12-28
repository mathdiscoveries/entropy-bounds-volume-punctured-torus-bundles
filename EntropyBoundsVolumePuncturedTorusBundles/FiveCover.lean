/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EntropyBoundsVolumePuncturedTorusBundles.FiveMotions
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Topology.Covering.Quotient

/-!
# The double cover between the two link complements

The map `(z, u) ↦ (z², |u| u)`, projected back to the 3-sphere, doubles the angle about the circle
`z = 0`. It restricts to a double cover from the complement of the link of the motion `0, ± a, ± b`
to the complement of the link of the motion `0, a², b²`. The first complement is path connected.
-/

@[expose] public section

noncomputable section

namespace StableKnotVolume.Motion

/-! ## The squaring map -/

/-- The 3-sphere is compact. -/
theorem compactSpace_S3 : CompactSpace S3 := by
  refine (isCompact_iff_compactSpace (s := {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1})).1
    ((isCompact_closedBall (0 : ℂ × ℂ) 1).of_isClosed_subset
      (isClosed_eq (by fun_prop) continuous_const) fun p hp => ?_)
  have h : ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1 := hp
  rw [mem_closedBall_zero_iff, Prod.norm_def]
  exact max_le (by nlinarith [norm_nonneg p.1, sq_nonneg ‖p.2‖])
    (by nlinarith [norm_nonneg p.2, sq_nonneg ‖p.1‖])

private theorem square_pair_ne_zero {z u : ℂ} (h : ((z, u) : ℂ × ℂ) ≠ 0) :
    ((z ^ 2, (‖u‖ : ℂ) * u) : ℂ × ℂ) ≠ 0 := by
  intro h0
  have h1 : z = 0 := by simpa using congrArg Prod.fst h0
  have h2 : u = 0 := by simpa using congrArg Prod.snd h0
  exact h (by rw [h1, h2]; rfl)

/-- The map of the 3-sphere that is given by `(z, u) ↦ (z², |u| u)`. -/
def square (p : S3) : S3 := toS3 (p.1.1 ^ 2, (‖p.1.2‖ : ℂ) * p.1.2)

/-- The squaring map is continuous. -/
theorem continuous_square : Continuous square :=
  continuous_toS3_comp (by fun_prop) fun p => square_pair_ne_zero (coe_ne_zero p)

private theorem square_toS3 {z u : ℂ} (h : ((z, u) : ℂ × ℂ) ≠ 0) :
    square (toS3 (z, u)) = toS3 (z ^ 2, (‖u‖ : ℂ) * u) := by
  have h1 := inv_pos.2 (size_pos h)
  rw [square, toS3_coe_eq h]
  set r := (size (z, u))⁻¹
  rw [← toS3_smul (pow_pos h1 2) (square_pair_ne_zero h)]
  congr 1
  refine Prod.ext ?_ ?_
  · simp only [Prod.smul_fst, Complex.real_smul]; push_cast; ring
  · simp only [Prod.smul_snd, Complex.real_smul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg h1.le]
    push_cast; ring

/-- For `s ≥ 0` and `z` or `s` not `0`, the squaring map takes `pt z s t` to `pt (z²) (s²) t`. -/
theorem square_pt {z : ℂ} {s : ℝ} (hs : 0 ≤ s) (h : z ≠ 0 ∨ s ≠ 0) (t : ℝ) :
    square (pt z s t) = pt (z ^ 2) (s ^ 2) t := by
  rw [pt, square_toS3 (pt_pair_ne_zero h t), pt]
  congr 2
  rw [norm_mul, norm_turn, Complex.norm_real, Real.norm_of_nonneg hs]
  push_cast; ring

/-- The squaring map is surjective. -/
theorem square_surjective : Function.Surjective square := by
  intro p
  obtain ⟨w, s, t, hs, -, h, rfl⟩ := exists_pt p
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq w (n := 2) two_pos
  refine ⟨pt z √s t, ?_⟩
  rw [square_pt (Real.sqrt_nonneg s), hz, Real.sq_sqrt hs]
  rcases h with h | h
  · left; rintro rfl; exact h (by rw [← hz]; norm_num)
  · right; exact (Real.sqrt_ne_zero hs).2 h

/-- Multiplication of the first coordinate by a sign. -/
def signAct (ε : ℤˣ) (p : S3) : S3 := ⟨(((ε : ℤ) : ℂ) * p.1.1, p.1.2), by
  have h : ‖((ε : ℤ) : ℂ)‖ = 1 := by
    rcases Int.units_eq_one_or ε with rfl | rfl <;> simp
  rw [norm_mul, h, one_mul]
  exact p.2⟩

private theorem square_signAct (ε : ℤˣ) (p : S3) : square (signAct ε p) = square p := by
  have h : ((ε : ℤ) : ℂ) ^ 2 = 1 := by
    rcases Int.units_eq_one_or ε with rfl | rfl <;> simp
  simp only [square, signAct, mul_pow, h, one_mul]

private theorem exists_signAct {p q : S3} (h : square p = square q) :
    ∃ ε : ℤˣ, signAct ε q = p := by
  obtain ⟨r, hr, h1⟩ := exists_smul_of_toS3_eq (square_pair_ne_zero (coe_ne_zero p))
    (square_pair_ne_zero (coe_ne_zero q)) h
  have h2 : q.1.1 ^ 2 = r * p.1.1 ^ 2 := by simpa using congrArg Prod.fst h1
  have h3 : (‖q.1.2‖ : ℂ) * q.1.2 = r * (‖p.1.2‖ * p.1.2) := by simpa using congrArg Prod.snd h1
  have h4 : ‖q.1.1‖ ^ 2 = r * ‖p.1.1‖ ^ 2 := by
    have := congrArg norm h2
    rwa [norm_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr.le] at this
  have h5 : ‖q.1.2‖ ^ 2 = r * ‖p.1.2‖ ^ 2 := by
    have := congrArg norm h3
    simp only [norm_mul, Complex.norm_real, norm_norm, Real.norm_of_nonneg hr.le] at this
    linear_combination this
  have h6 : r = 1 := by linear_combination -p.2 * r + q.2 - h4 - h5
  subst h6
  have h7 : ‖q.1.2‖ = ‖p.1.2‖ := by
    rw [one_mul] at h5
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h5
  have h8 : q.1.2 = p.1.2 := by
    by_cases h9 : p.1.2 = 0
    · rw [h9, norm_zero] at h7
      rw [h9, norm_eq_zero.1 h7]
    · rw [h7, Complex.ofReal_one, one_mul] at h3
      exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h9)) h3
  rw [Complex.ofReal_one, one_mul] at h2
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h2 with h9 | h9
  · exact ⟨1, Subtype.ext (Prod.ext (by simp [signAct, h9]) h8)⟩
  · exact ⟨-1, Subtype.ext (Prod.ext (by simp [signAct, h9]) h8)⟩

/-! ## The two links -/

variable {m : ℕ} {c : ℕ → ℝ}

/-- The radial projection of `(ζ, turn t)` is the point `pt ζ 1 t`. -/
theorem toS3_eq_pt (ζ : ℂ) (t : ℝ) : toS3 (ζ, turn t) = pt ζ 1 t := by
  rw [pt, Complex.ofReal_one, one_mul]

/-- The link of the motion `0, ± a, ± b` is the preimage of the link of the motion `0, a², b²`. -/
theorem square_mem_iff (p : S3) :
    square p ∈ pieceLink m c squareMotion ↔ p ∈ pieceLink m c rootMotion := by
  constructor
  · rintro ⟨k, hk, τ, hτ, j, hj⟩
    obtain ⟨z, s, t, hs, -, h, rfl⟩ := exists_pt p
    rw [square_pt hs h, toS3_eq_pt] at hj
    have h0 : z ^ 2 ≠ 0 ∨ s ^ 2 ≠ 0 :=
      h.imp (fun h => pow_ne_zero 2 h) fun h => pow_ne_zero 2 h
    obtain ⟨r, hr, h1, h2, h3⟩ := pt_eq (by positivity) zero_le_one h0 (Or.inr one_ne_zero) hj
    have hs0 : s ≠ 0 := by rintro rfl; norm_num at h2
    have h4 : turn t = turn (clockTime c k τ) :=
      h3.resolve_left (pow_ne_zero 2 hs0)
    have h5 : ∃ i, z = s * rootMotion k τ i := by
      have h6 : z ^ 2 = s ^ 2 * squareMotion k τ j := by
        have h7 : (1 : ℂ) = r * s ^ 2 := by exact_mod_cast h2
        rw [h1]; linear_combination z ^ 2 * h7
      have h8 : ∀ x : ℂ, z ^ 2 = s ^ 2 * x ^ 2 → z = s * x ∨ z = s * -x := by
        intro x hx
        rcases sq_eq_sq_iff_eq_or_eq_neg.1 (hx.trans (mul_pow _ _ _).symm) with h | h
        · exact Or.inl h
        · exact Or.inr (by rw [h]; ring)
      fin_cases j
      · refine ⟨0, ?_⟩
        rcases h8 0 (h6.trans (by simp [squareMotion])) with h | h
        · exact h
        · rwa [neg_zero] at h
      · rcases h8 (rootA k τ) h6 with h | h
        · exact ⟨1, h⟩
        · exact ⟨2, h⟩
      · rcases h8 (rootB k τ) h6 with h | h
        · exact ⟨3, h⟩
        · exact ⟨4, h⟩
    obtain ⟨i, rfl⟩ := h5
    refine ⟨k, hk, τ, hτ, i, ?_⟩
    rw [toS3_eq_pt, ← pt_smul (Or.inr one_ne_zero) _ (lt_of_le_of_ne hs hs0.symm), mul_one, pt, pt,
      h4]
  · rintro ⟨k, hk, τ, hτ, i, rfl⟩
    rw [toS3_eq_pt, square_pt zero_le_one (Or.inr one_ne_zero), one_pow]
    have h1 : ∃ j, rootMotion k τ i ^ 2 = squareMotion k τ j := by
      fin_cases i
      · exact ⟨0, by simp [rootMotion, squareMotion]⟩
      · exact ⟨1, rfl⟩
      · exact ⟨1, neg_sq _⟩
      · exact ⟨2, rfl⟩
      · exact ⟨2, neg_sq _⟩
    obtain ⟨j, hj⟩ := h1
    exact ⟨k, hk, τ, hτ, j, by rw [toS3_eq_pt, hj]⟩

/-- The action of the signs on the complement of the link of the motion `0, ± a, ± b`. -/
@[implicit_reducible]
def signAction (m : ℕ) (c : ℕ → ℝ) : MulAction ℤˣ (Compl (pieceLink m c rootMotion)) where
  smul ε x := ⟨signAct ε x.1, by
    rw [← square_mem_iff, square_signAct, square_mem_iff]; exact x.2⟩
  one_smul x := Subtype.ext (Subtype.ext (Prod.ext (by
    show (((1 : ℤˣ) : ℤ) : ℂ) * x.1.1.1 = _
    simp) rfl))
  mul_smul ε δ x := Subtype.ext (Subtype.ext (Prod.ext (by
    show (((ε * δ : ℤˣ) : ℤ) : ℂ) * x.1.1.1 = ((ε : ℤ) : ℂ) * (((δ : ℤ) : ℂ) * x.1.1.1)
    push_cast; ring) rfl))

/-- The squaring map between the two link complements. -/
def cover (m : ℕ) (c : ℕ → ℝ) (x : Compl (pieceLink m c rootMotion)) :
    Compl (pieceLink m c squareMotion) :=
  ⟨square x.1, fun h => x.2 ((square_mem_iff x.1).1 h)⟩

/-- The squaring map between the two link complements is a quotient map. -/
theorem isQuotientMap_cover (m : ℕ) (c : ℕ → ℝ) : Topology.IsQuotientMap (cover m c) := by
  have : CompactSpace S3 := compactSpace_S3
  have hcont : Continuous (cover m c) :=
    (continuous_square.comp continuous_subtype_val).subtype_mk _
  refine IsClosedMap.isQuotientMap (fun C hC => ?_) hcont ?_
  · obtain ⟨D, hD, rfl⟩ := isClosed_induced_iff.1 hC
    refine isClosed_induced_iff.2 ⟨square '' D, continuous_square.isClosedMap D hD, ?_⟩
    ext y
    constructor
    · rintro ⟨x, hx, hxy⟩
      exact ⟨⟨x, fun h => y.2 (hxy ▸ (square_mem_iff x).2 h)⟩, hx, Subtype.ext hxy⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x.1, hx, rfl⟩
  · intro y
    obtain ⟨x, hx⟩ := square_surjective y.1
    exact ⟨⟨x, fun h => y.2 (hx ▸ (square_mem_iff x).2 h)⟩, Subtype.ext hx⟩

/-- A point of the complement of the link of the motion `0, ± a, ± b` has a nonzero first
coordinate. -/
theorem fst_ne_zero (hc : IsClock m c) (x : Compl (pieceLink m c rootMotion)) : x.1.1.1 ≠ 0 := by
  obtain ⟨p, hp⟩ := x
  intro h
  change p.1.1 = 0 at h
  obtain ⟨t, ht, h1⟩ := exists_turn p.1.2
  obtain ⟨k, hk, τ, hτ, rfl⟩ := hc.exists_piece ht
  refine hp ⟨k, hk, τ, hτ, 0, ?_⟩
  have h2 := p.2
  rw [h, norm_zero] at h2
  have h3 : ‖p.1.2‖ = 1 := by
    have := norm_nonneg p.1.2
    nlinarith
  rw [h3, Complex.ofReal_one, one_mul] at h1
  rw [← toS3_coe p, ← h1]
  exact congrArg toS3 (Prod.ext h rfl)

/-- The squaring map is a covering map with the group of the two signs. -/
theorem isQuotientCoveringMap_cover (hc : IsClock m c) :
    @IsQuotientCoveringMap _ _ _ _ (cover m c) ℤˣ _ (signAction m c) := by
  let := signAction m c
  have hs : ∀ (ε : ℤˣ) (x : Compl (pieceLink m c rootMotion)), (ε • x).1 = signAct ε x.1 :=
    fun _ _ => rfl
  refine @IsQuotientCoveringMap.mk _ _ _ _ _ _ _ _ (isQuotientMap_cover m c) ⟨fun ε => ?_⟩ ?_ ?_
  · refine Continuous.subtype_mk (f := fun x : Compl (pieceLink m c rootMotion) => signAct ε x.1)
      (Continuous.subtype_mk (by fun_prop) _) _
  · intro x y
    constructor
    · intro h
      obtain ⟨ε, hε⟩ := exists_signAct (congrArg Subtype.val h)
      exact ⟨ε, Subtype.ext hε⟩
    · rintro ⟨ε, rfl⟩
      exact Subtype.ext (square_signAct ε y.1)
  · intro x
    have h0 := fst_ne_zero hc x
    refine ⟨{y | ‖y.1.1.1 - x.1.1.1‖ < ‖x.1.1.1‖}, ?_, ?_⟩
    · refine IsOpen.mem_nhds (isOpen_lt (by fun_prop) continuous_const) ?_
      simpa using h0
    · rintro ε ⟨_, ⟨y, hy, rfl⟩, hz⟩
      rcases Int.units_eq_one_or ε with rfl | rfl
      · rfl
      · exfalso
        have h1 : ‖y.1.1.1 - x.1.1.1‖ < ‖x.1.1.1‖ := hy
        have h2 : ‖(((-1 : ℤˣ) : ℤ) : ℂ) * y.1.1.1 - x.1.1.1‖ < ‖x.1.1.1‖ := hz
        have h3 := norm_add_le (y.1.1.1 - x.1.1.1) ((((-1 : ℤˣ) : ℤ) : ℂ) * y.1.1.1 - x.1.1.1)
        rw [show y.1.1.1 - x.1.1.1 + ((((-1 : ℤˣ) : ℤ) : ℂ) * y.1.1.1 - x.1.1.1) =
          -(2 * x.1.1.1) by push_cast; ring, norm_neg, norm_mul, Complex.norm_ofNat] at h3
        linarith

/-! ## Path connectedness -/

private theorem norm_rootMotion_le (k : ℕ) (τ : ℝ) (i : Fin 5) : ‖rootMotion k τ i‖ ≤ 2 := by
  have h0 : ∀ x, ‖half x‖ = 1 := fun x => Complex.norm_exp_ofReal_mul_I _
  have h1 : ‖(3 / 2 : ℂ)‖ = 3 / 2 := by norm_num
  have h2 : ∀ x, ‖half x / 2‖ = 1 / 2 := fun x => by rw [norm_div, h0]; norm_num
  have hA : ‖rootA k τ‖ ≤ 2 := by
    unfold rootA
    split
    · refine (norm_sub_le _ _).trans ?_
      rw [h1, h2]; norm_num
    · rw [h0]; norm_num
  have hB : ‖rootB k τ‖ ≤ 2 := by
    unfold rootB
    split
    · refine (norm_add_le _ _).trans ?_
      rw [h1, h2]; norm_num
    · norm_num
  fin_cases i
  · simp [rootMotion]
  · exact hA
  · exact (norm_neg _).trans_le hA
  · exact hB
  · exact (norm_neg _).trans_le hB

private theorem pt_not_mem {z : ℂ} {s : ℝ} (t : ℝ) (hs : 0 ≤ s) (h : 2 * s < ‖z‖) :
    pt z s t ∉ pieceLink m c rootMotion := by
  rintro ⟨k, -, τ, -, i, h1⟩
  rw [toS3_eq_pt] at h1
  have h0 : z ≠ 0 := by rintro rfl; rw [norm_zero] at h; linarith
  obtain ⟨r, hr, h2, h3, -⟩ := pt_eq hs zero_le_one (Or.inl h0) (Or.inr one_ne_zero) h1
  have h4 := norm_rootMotion_le k τ i
  rw [h2, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le] at h4
  nlinarith

private theorem countable_plane (hc : IsClock m c) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    {ζ : ℂ | pt ζ 1 t ∈ pieceLink m c rootMotion}.Countable := by
  obtain ⟨k, hk, τ, hτ, rfl⟩ := hc.exists_piece ht
  refine (Set.finite_range (rootMotion k τ)).countable.mono ?_
  rintro ζ ⟨l, hl, ρ, hρ, i, h⟩
  rw [toS3_eq_pt] at h
  obtain ⟨r, hr, h1, h2, h3⟩ := pt_eq zero_le_one zero_le_one (Or.inr one_ne_zero)
    (Or.inr one_ne_zero) h
  rw [mul_one] at h2
  have h4 := hc.glue hk hl hτ hρ (h3.resolve_left one_ne_zero)
    (fun k τ => Set.range (rootMotion k τ)) (fun k hk => by
      obtain ⟨σ, hσ⟩ := (isMotionPair_five m).glue k hk
      rw [show rootMotion k 1 = rootMotion (k + 1) 0 ∘ σ from funext fun i => (hσ i).1]
      exact σ.surjective.range_comp _) (by
      show Set.range (rootMotion m 0) = Set.range (rootMotion 0 0)
      rw [(isMotionPair_five m).per.1])
  have h5 : Set.range (rootMotion k τ) = Set.range (rootMotion l ρ) := h4
  rw [h5]
  exact ⟨i, by rw [h1, ← h2, Complex.ofReal_one, one_mul]⟩

private theorem one_lt_rank : 1 < Module.rank ℝ ℂ := by
  rw [Complex.rank_real_complex]; exact Cardinal.one_lt_two

private theorem joined_base (hc : IsClock m c) {z : ℂ} {s t : ℝ} (hs : 0 ≤ s)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (h : z ≠ 0 ∨ s ≠ 0)
    (hp : pt z s t ∉ pieceLink m c rootMotion) :
    JoinedIn (pieceLink m c rootMotion)ᶜ (pt z s t) (pt 3 0 0) := by
  have n3 : ‖(3 : ℂ)‖ = 3 := by norm_num
  have h30 : (3 : ℂ) ≠ 0 := by norm_num
  rcases eq_or_lt_of_le hs with rfl | hs0
  · have hz : z ≠ 0 := h.resolve_right (fun h => h rfl)
    have h1 : IsPathConnected ((fun z : ℂ => pt z 0 0) '' {0}ᶜ) := by
      refine (isPathConnected_compl_singleton_of_one_lt_rank one_lt_rank 0).image' ?_
      rw [continuousOn_iff_continuous_domRestrict]
      exact continuous_toS3_comp (by fun_prop) fun x => pt_pair_ne_zero (Or.inl x.2) 0
    rw [pt_zero z t 0]
    refine (h1.joinedIn _ ⟨z, hz, rfl⟩ _ ⟨3, h30, rfl⟩).mono ?_
    rintro _ ⟨w, hw, rfl⟩
    exact pt_not_mem 0 le_rfl (by rw [mul_zero]; exact norm_pos_iff.2 hw)
  · have h1 : pt (z / s) 1 t = pt z s t := by
      rw [← pt_smul (Or.inr one_ne_zero) t hs0, mul_one,
        mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hs0.ne')]
    have h2 := (countable_plane hc ht).isPathConnected_compl_of_one_lt_rank one_lt_rank
    have h3 : Continuous fun ζ : ℂ => pt ζ 1 t :=
      continuous_toS3_comp (by fun_prop) fun x => pt_pair_ne_zero (Or.inr one_ne_zero) t
    have h4 : JoinedIn (pieceLink m c rootMotion)ᶜ (pt z s t) (pt 3 1 t) := by
      rw [← h1] at hp ⊢
      refine ((h2.image h3).joinedIn _ ⟨z / s, hp, rfl⟩ _
        ⟨3, pt_not_mem t zero_le_one (by rw [n3]; norm_num), rfl⟩).mono ?_
      rintro _ ⟨w, hw, rfl⟩
      exact hw
    have h5 : Continuous fun σ : ℝ => pt 3 σ t :=
      continuous_toS3_comp (by fun_prop) fun x => pt_pair_ne_zero (Or.inl h30) t
    have h6 := ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, by norm_num⟩).image h5
    have h7 : JoinedIn (pieceLink m c rootMotion)ᶜ (pt 3 1 t) (pt 3 0 t) := by
      refine (h6.joinedIn _ ⟨1, by norm_num, rfl⟩ _ ⟨0, by norm_num, rfl⟩).mono ?_
      rintro _ ⟨σ, hσ, rfl⟩
      exact pt_not_mem t hσ.1 (by rw [n3]; linarith [hσ.2])
    rw [pt_zero 3 0 t]
    exact h4.trans h7

/-- The complement of the link of the motion `0, ± a, ± b` is path connected. -/
theorem pathConnectedSpace_compl (hc : IsClock m c) :
    PathConnectedSpace (Compl (pieceLink m c rootMotion)) := by
  refine (isPathConnected_iff_pathConnectedSpace (F := (pieceLink m c rootMotion)ᶜ)).1
    ⟨pt 3 0 0, pt_not_mem 0 le_rfl (by norm_num), fun {p} hp => ?_⟩
  obtain ⟨z, s, t, hs, ht, h, rfl⟩ := exists_pt p
  exact (joined_base hc hs ht h hp).symm

end StableKnotVolume.Motion
