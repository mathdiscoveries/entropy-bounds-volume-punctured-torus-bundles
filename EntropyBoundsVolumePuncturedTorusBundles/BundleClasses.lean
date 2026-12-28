/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EntropyBoundsVolumePuncturedTorusBundles.CircleMaps
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Topology.LocallyFinite

/-!
# The infinite cyclic cover of a once-punctured torus bundle

The mapping torus `M_A` is homeomorphic to the quotient of `T × ℝ` by the powers of the map
`(x, t) ↦ (A x, t - 1)`. If the trace of `A` is not `2`, then every continuous map `M_A → M_B` lifts
to a continuous map `T × ℝ → T × ℝ`.
-/

@[expose] public section

noncomputable section

namespace StableKnotVolume

open Topology

/-! ## The deck transformation -/

/-- The action of an integer matrix on the torus `(ℝ / ℤ)²`. -/
def torusAct (A : Matrix (Fin 2) (Fin 2) ℤ) (x : Fin 2 → UnitAddCircle) : Fin 2 → UnitAddCircle :=
  fun i => ∑ j, A i j • x j

/-- The product `A B` acts on the torus as `A` after `B`. -/
theorem torusAct_mul (A B : Matrix (Fin 2) (Fin 2) ℤ) (x : Fin 2 → UnitAddCircle) :
    torusAct (A * B) x = torusAct A (torusAct B x) := by
  funext i
  simp only [torusAct, Matrix.mul_apply, Fin.sum_univ_two, add_smul, mul_smul, smul_add]
  abel

/-- The identity matrix acts on the torus as the identity. -/
theorem torusAct_one (x : Fin 2 → UnitAddCircle) : torusAct 1 x = x := by
  funext i
  fin_cases i <;> simp [torusAct, Matrix.one_apply]

/-- Every integer matrix maps the point `0` of the torus to `0`. -/
theorem torusAct_zero (A : Matrix (Fin 2) (Fin 2) ℤ) : torusAct A 0 = 0 := by
  funext i
  simp [torusAct]

/-- The action of an integer matrix on the torus is continuous. -/
theorem torusAct_continuous (A : Matrix (Fin 2) (Fin 2) ℤ) : Continuous (torusAct A) :=
  continuous_pi fun i => continuous_finsetSum _ fun j _ =>
    (continuous_zsmul (A i j)).comp (continuous_apply j)

/-- The action of `A⁻¹` is a left inverse of the action of `A` in `SL(2, ℤ)`. -/
theorem torusAct_inv_left (A : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (x : Fin 2 → UnitAddCircle) : torusAct (A⁻¹).1 (torusAct A.1 x) = x := by
  rw [← torusAct_mul, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
    Matrix.SpecialLinearGroup.coe_one, torusAct_one]

/-- The action of `A⁻¹` is a right inverse of the action of `A` in `SL(2, ℤ)`. -/
theorem torusAct_inv_right (A : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (x : Fin 2 → UnitAddCircle) : torusAct A.1 (torusAct (A⁻¹).1 x) = x := by
  rw [← torusAct_mul, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
    Matrix.SpecialLinearGroup.coe_one, torusAct_one]

/-- A matrix in `SL(2, ℤ)` maps nonzero points of the torus to nonzero points. -/
theorem torusAct_ne_zero (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) {x : Fin 2 → UnitAddCircle}
    (h : x ≠ 0) : torusAct A.1 x ≠ 0 := fun h0 => h <| by
  rw [← torusAct_inv_left A x, h0, torusAct_zero]

/-- The homeomorphism `(x, t) ↦ (A x, t - 1)` of `T × ℝ`. -/
def deck (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) : TorusLine ≃ₜ TorusLine where
  toFun z := (⟨torusAct A.1 z.1.1, torusAct_ne_zero A z.1.2⟩, z.2 - 1)
  invFun z := (⟨torusAct (A⁻¹).1 z.1.1, torusAct_ne_zero A⁻¹ z.1.2⟩, z.2 + 1)
  left_inv _ := Prod.ext (Subtype.ext (torusAct_inv_left A _)) (sub_add_cancel _ _)
  right_inv _ := Prod.ext (Subtype.ext (torusAct_inv_right A _)) (add_sub_cancel_right _ _)
  continuous_toFun := (((torusAct_continuous _).comp
    (continuous_subtype_val.comp continuous_fst)).subtype_mk _).prodMk
      (continuous_snd.sub continuous_const)
  continuous_invFun := (((torusAct_continuous _).comp
    (continuous_subtype_val.comp continuous_fst)).subtype_mk _).prodMk
      (continuous_snd.add continuous_const)

/-- The power `a + b` of the deck transformation is the power `a` after the power `b`. -/
theorem deck_zpow_add (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) (a b : ℤ) (z : TorusLine) :
    (deck A ^ (a + b)) z = (deck A ^ a) ((deck A ^ b) z) := by
  rw [zpow_add]; rfl

/-- The power `-a` of the deck transformation undoes the power `a`. -/
theorem deck_zpow_neg (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) (a : ℤ) (z : TorusLine) :
    (deck A ^ (-a)) ((deck A ^ a) z) = z := by
  rw [← deck_zpow_add, neg_add_cancel, zpow_zero]; rfl

/-- A real function on `T × ℝ` that the deck transformation decreases by `c` is decreased by `k c`
by the `k`-th power of the deck transformation. -/
theorem deck_zpow_apply_of_sub {A : Matrix.SpecialLinearGroup (Fin 2) ℤ} {F : TorusLine → ℝ}
    {c : ℝ} (h : ∀ z, F (deck A z) = F z - c) (k : ℤ) (z : TorusLine) :
    F ((deck A ^ k) z) = F z - k * c := by
  induction k using Int.induction_on generalizing z with
  | zero =>
    rw [zpow_zero]
    change F z = _
    simp
  | succ n ih =>
    rw [deck_zpow_add, ih, zpow_one, h]
    push_cast; ring
  | pred n ih =>
    have h1 := ih ((deck A ^ (-1 : ℤ)) z)
    have h2 := h ((deck A ^ (-1 : ℤ)) z)
    have h3 : deck A ((deck A ^ (-1 : ℤ)) z) = z := by
      have := deck_zpow_add A 1 (-1) z
      rw [zpow_one] at this
      rw [← this]; rfl
    rw [h3] at h2
    rw [sub_eq_add_neg, deck_zpow_add, h1]
    push_cast; linarith

/-- The `k`-th power of the deck transformation takes the real coordinate `t` to `t - k`. -/
theorem deck_zpow_snd (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) (k : ℤ) (z : TorusLine) :
    ((deck A ^ k) z).2 = z.2 - k := by
  have := deck_zpow_apply_of_sub (A := A) (F := fun z => z.2) (c := 1) (fun _ => rfl) k z
  simpa using this

/-! ## The quotient -/

/-- Two points of `T × ℝ` are equivalent if a power of the deck transformation takes one to the
other. -/
def deckSetoid (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Setoid TorusLine where
  r z w := ∃ k : ℤ, w = (deck A ^ k) z
  iseqv :=
    { refl := fun z => ⟨0, by rw [zpow_zero]; rfl⟩
      symm := by
        rintro z w ⟨k, rfl⟩
        exact ⟨-k, (deck_zpow_neg A k z).symm⟩
      trans := by
        rintro z w u ⟨k, rfl⟩ ⟨l, rfl⟩
        exact ⟨l + k, (deck_zpow_add A l k z).symm⟩ }

/-- The quotient of `T × ℝ` by the powers of the deck transformation. -/
abbrev DeckQuotient (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Type := Quotient (deckSetoid A)

/-- The projection of `T × ℝ` to its quotient by the powers of the deck transformation. -/
def deckProj (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) (z : TorusLine) : DeckQuotient A :=
  Quotient.mk _ z

/-- Two points have the same projection if and only if a power of the deck transformation takes the
first to the second. -/
theorem deckProj_eq_iff (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) {z w : TorusLine} :
    deckProj A z = deckProj A w ↔ ∃ k : ℤ, w = (deck A ^ k) z :=
  Quotient.eq (r := deckSetoid A)

/-- The projection to the quotient is continuous. -/
theorem deckProj_continuous (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Continuous (deckProj A) :=
  continuous_quotient_mk'

/-- The projection to the quotient is surjective. -/
theorem deckProj_surjective (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    Function.Surjective (deckProj A) := Quotient.mk_surjective

/-- A point and its image under the deck transformation have the same projection. -/
theorem deckProj_deck (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) (z : TorusLine) :
    deckProj A (deck A z) = deckProj A z :=
  ((deckProj_eq_iff A).2 ⟨1, by rw [zpow_one]⟩).symm

private theorem deckProj_preimage_image (A : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (U : Set TorusLine) : deckProj A ⁻¹' (deckProj A '' U) = ⋃ k : ℤ, (deck A ^ k) ⁻¹' U := by
  ext z
  simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion]
  constructor
  · rintro ⟨w, hw, h⟩
    obtain ⟨k, hk⟩ := (deckProj_eq_iff A).1 h.symm
    exact ⟨k, hk ▸ hw⟩
  · rintro ⟨k, hk⟩
    exact ⟨_, hk, ((deckProj_eq_iff A).2 ⟨k, rfl⟩).symm⟩

/-- The projection to the quotient is a quotient map. -/
theorem deckProj_isQuotientMap (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    IsQuotientMap (deckProj A) := isQuotientMap_quotient_mk'

/-- The projection to the quotient is an open map. -/
theorem deckProj_isOpenMap (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) : IsOpenMap (deckProj A) := by
  intro U hU
  rw [← (deckProj_isQuotientMap A).isOpen_preimage, deckProj_preimage_image]
  exact isOpen_iUnion fun k => hU.preimage (deck A ^ k).continuous

/-- The inclusion of `T × [0, 1]` in `T × ℝ`. -/
def slabIncl (p : PuncturedTorus × unitInterval) : TorusLine := (p.1, p.2.1)

/-- The projection of `T × [0, 1]` to the quotient of `T × ℝ` is a quotient map. -/
theorem slab_isQuotientMap (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    IsQuotientMap (deckProj A ∘ slabIncl) := by
  have hi : Continuous slabIncl :=
    continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  have hcl : IsClosedMap slabIncl :=
    (IsClosedEmbedding.id.prodMap isClosed_Icc.isClosedEmbedding_subtypeVal).isClosedMap
  refine IsClosedMap.isQuotientMap ?_ ((deckProj_continuous A).comp hi) ?_
  · intro C hC
    rw [Set.image_comp, ← (deckProj_isQuotientMap A).isClosed_preimage, deckProj_preimage_image]
    refine LocallyFinite.isClosed_iUnion ?_ fun k => (hcl C hC).preimage (deck A ^ k).continuous
    intro z
    refine ⟨{w | w.2 ∈ Set.Ioo (z.2 - 1) (z.2 + 1)},
      (isOpen_Ioo.preimage continuous_snd).mem_nhds ⟨by linarith, by linarith⟩, ?_⟩
    refine (Set.finite_Icc ⌊z.2 - 3⌋ ⌈z.2 + 3⌉).subset ?_
    rintro k ⟨w, ⟨p, -, hp⟩, hw1, hw2⟩
    have h1 : (p.2 : ℝ) = w.2 - k := by
      rw [← deck_zpow_snd A k w, ← hp]; rfl
    have h2 := p.2.2.1
    have h3 := p.2.2.2
    constructor
    · have := Int.floor_le (z.2 - 3)
      have : ((⌊z.2 - 3⌋ : ℤ) : ℝ) ≤ k := by linarith
      exact_mod_cast this
    · have := Int.le_ceil (z.2 + 3)
      have : (k : ℝ) ≤ ((⌈z.2 + 3⌉ : ℤ) : ℝ) := by linarith
      exact_mod_cast this
  · intro m
    obtain ⟨z, rfl⟩ := deckProj_surjective A m
    have hf : ((deck A ^ ⌊z.2⌋) z).2 = Int.fract z.2 := by rw [deck_zpow_snd]; rfl
    let p : PuncturedTorus × unitInterval :=
      (((deck A ^ ⌊z.2⌋) z).1, ⟨Int.fract z.2, Int.fract_nonneg _, (Int.fract_lt_one _).le⟩)
    have hp : slabIncl p = (deck A ^ ⌊z.2⌋) z := Prod.ext rfl hf.symm
    exact ⟨p, ((deckProj_eq_iff A).2 ⟨⌊z.2⌋, hp⟩).symm⟩

private theorem slabIncl_of_glue {A : Matrix.SpecialLinearGroup (Fin 2) ℤ}
    {p q : PuncturedTorus × unitInterval} (h : torusGlue A p q) :
    slabIncl q = deck A (slabIncl p) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine Prod.ext (Subtype.ext (funext h3)) ?_
  change (q.2 : ℝ) = (p.2 : ℝ) - 1
  rw [h1, h2]; simp

private theorem glue_of_slabIncl {A : Matrix.SpecialLinearGroup (Fin 2) ℤ}
    {p q : PuncturedTorus × unitInterval} (h : slabIncl q = deck A (slabIncl p)) :
    torusGlue A p q := by
  have h2 : (q.2 : ℝ) = (p.2 : ℝ) - 1 := congrArg Prod.snd h
  have a := p.2.2.2
  have b := q.2.2.1
  refine ⟨Subtype.ext ?_, Subtype.ext ?_, fun i => congrFun (congrArg (fun z => z.1.1) h) i⟩
  · change (p.2 : ℝ) = 1; linarith
  · change (q.2 : ℝ) = 0; linarith

/-- The map from the mapping torus of `A` to the quotient of `T × ℝ` that the inclusion of
`T × [0, 1]` in `T × ℝ` induces. -/
def slabMap (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) : MappingTorus A → DeckQuotient A :=
  Quot.lift (deckProj A ∘ slabIncl) fun p q h => by
    simp only [Function.comp_apply]
    rw [slabIncl_of_glue h, deckProj_deck]

/-- The map from the mapping torus of `A` to the quotient of `T × ℝ` is injective. -/
theorem slabMap_injective (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    Function.Injective (slabMap A) := by
  rintro ⟨p⟩ ⟨q⟩ h
  obtain ⟨k, hk⟩ := (deckProj_eq_iff A).1 h
  have h2 : (q.2 : ℝ) = (p.2 : ℝ) - k := by
    rw [← show (slabIncl p).2 = (p.2 : ℝ) from rfl, ← deck_zpow_snd A k, ← hk]; rfl
  have a1 := p.2.2.1; have a2 := p.2.2.2
  have b1 := q.2.2.1; have b2 := q.2.2.2
  have c1 : (k : ℝ) ≤ 1 := by linarith
  have c2 : (-1 : ℝ) ≤ k := by linarith
  have c1' : k ≤ 1 := by exact_mod_cast c1
  have c2' : -1 ≤ k := by exact_mod_cast c2
  obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = -1 := by omega
  · rw [zpow_zero] at hk
    have hk' : slabIncl q = slabIncl p := hk
    have : q = p := Prod.ext (show (slabIncl q).1 = (slabIncl p).1 by rw [hk'])
      (Subtype.ext (show (slabIncl q).2 = (slabIncl p).2 by rw [hk']))
    rw [this]
  · rw [zpow_one] at hk
    exact Quot.sound (glue_of_slabIncl hk)
  · have : slabIncl p = deck A (slabIncl q) := by
      have := deck_zpow_neg A (-1) (slabIncl p)
      rw [← hk, neg_neg, zpow_one] at this
      exact this.symm
    exact (Quot.sound (glue_of_slabIncl this)).symm

/-- The mapping torus `M_A` is homeomorphic to the quotient of `T × ℝ` by the powers of the map
`(x, t) ↦ (A x, t - 1)`. -/
def mappingTorusHomeomorph (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    MappingTorus A ≃ₜ DeckQuotient A :=
  have hc : Continuous (slabMap A) := continuous_quot_lift _ (slab_isQuotientMap A).continuous
  have hq : IsQuotientMap (slabMap A) :=
    IsQuotientMap.of_comp continuous_quot_mk hc (slab_isQuotientMap A)
  let E := Equiv.ofBijective (slabMap A) ⟨slabMap_injective A, hq.surjective⟩
  { E with
    continuous_toFun := hc
    continuous_invFun := hq.continuous_iff.2
      (continuous_id.congr fun m => (E.symm_apply_apply m).symm) }

/-! ## Lifts of maps between bundles -/

/-- The projection of the quotient of `T × ℝ` to the circle, `(x, t) ↦ t`. -/
def deckHeight (B : Matrix.SpecialLinearGroup (Fin 2) ℤ) : DeckQuotient B → UnitAddCircle :=
  Quotient.lift (fun z : TorusLine => (z.2 : UnitAddCircle)) (by
    rintro z w ⟨k, rfl⟩
    rw [deck_zpow_snd]
    exact unitAddCircle_eq_iff.2 ⟨k, by ring⟩)

/-- The projection of the quotient to the circle is continuous. -/
theorem deckHeight_continuous (B : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    Continuous (deckHeight B) :=
  ((AddCircle.continuous_mk' (1 : ℝ)).comp continuous_snd).quotient_lift _

/-- The matrix of the deck transformation `(x, t) ↦ (A x, t - 1)` on classes is `A`. -/
theorem classMatrix_deck (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    classMatrix (deck A : C(TorusLine, TorusLine)) = A.1 := by
  funext i
  have : (torusChar (Pi.single i 1)).comp (deck A : C(TorusLine, TorusLine)) =
      torusChar (A.1 i) := by
    ext z
    change ∑ j, (Pi.single i 1 : Fin 2 → ℤ) j • torusAct A.1 z.1.1 j = _
    rw [Finset.sum_eq_single i]
    · rw [Pi.single_eq_same, one_smul]; rfl
    · intro j _ hj; rw [Pi.single_eq_of_ne hj, zero_smul]
    · simp
  rw [classMatrix, this, circleClass_torusChar]

/-- If the trace of `A` is not `2`, then a continuous map from `T × ℝ` to the circle that is
invariant under the deck transformation of `A` lifts to `ℝ`. -/
theorem liftsToReal_of_invariant {A : Matrix.SpecialLinearGroup (Fin 2) ℤ} (hA : A.1.trace ≠ 2)
    {f : C(TorusLine, UnitAddCircle)} (hf : ∀ z, f (deck A z) = f z) : LiftsToReal f := by
  have h : f.comp (deck A : C(TorusLine, TorusLine)) = f := ContinuousMap.ext hf
  have h1 := circleClass_comp f (deck A : C(TorusLine, TorusLine))
  rw [h, classMatrix_deck] at h1
  refine liftsToReal_of_circleClass_eq_zero (Matrix.eq_zero_of_vecMul_eq_zero (M := A.1 - 1) ?_ ?_)
  · have hd := A.2
    rw [Matrix.det_fin_two] at hd ⊢
    rw [Matrix.trace_fin_two] at hA
    simp only [Matrix.sub_apply, Matrix.one_apply_eq, ne_eq, Matrix.one_apply_ne, Fin.isValue,
      zero_ne_one, one_ne_zero, not_false_eq_true, sub_zero]
    intro h0
    apply hA
    linarith
  · rw [Matrix.vecMul_sub, Matrix.vecMul_one, ← h1, sub_self]

/-- If the trace of `A` is not `2`, then every continuous map from the quotient for `A` to the
quotient for `B` lifts to a continuous map of `T × ℝ` to itself. -/
theorem exists_deck_lift {A B : Matrix.SpecialLinearGroup (Fin 2) ℤ} (hA : A.1.trace ≠ 2)
    (e : C(DeckQuotient A, DeckQuotient B)) :
    ∃ E : C(TorusLine, TorusLine), ∀ z, deckProj B (E z) = e (deckProj A z) := by
  have hc : Continuous fun z => e (deckProj A z) := e.continuous.comp (deckProj_continuous A)
  obtain ⟨s, hs⟩ := liftsToReal_of_invariant hA
    (f := ⟨fun z => deckHeight B (e (deckProj A z)), (deckHeight_continuous B).comp hc⟩)
    (fun z => by simp only [ContinuousMap.coe_mk, deckProj_deck])
  have hs' : ∀ z, deckHeight B (e (deckProj A z)) = (s z : UnitAddCircle) := hs
  have hex : ∀ z, ∃ w, deckProj B w = e (deckProj A z) ∧ w.2 = s z := by
    intro z
    obtain ⟨w, hw⟩ := deckProj_surjective B (e (deckProj A z))
    have h1 : (w.2 : UnitAddCircle) = (s z : UnitAddCircle) := by
      rw [← hs', ← hw]; rfl
    obtain ⟨k, hk⟩ := unitAddCircle_eq_iff.1 h1
    exact ⟨(deck B ^ k) w, by rw [← hw]; exact ((deckProj_eq_iff B).2 ⟨k, rfl⟩).symm, by
      rw [deck_zpow_snd]; linarith⟩
  choose E hE1 hE2 using hex
  refine ⟨⟨E, continuous_iff_continuousAt.2 fun z₀ => ?_⟩, hE1⟩
  intro V hV
  obtain ⟨V', hV', hVo, hV0⟩ := mem_nhds_iff.1 hV
  let U : Set TorusLine := V' ∩ {w | w.2 ∈ Set.Ioo (s z₀ - 1 / 2) (s z₀ + 1 / 2)}
  have hU : IsOpen U := hVo.inter (isOpen_Ioo.preimage continuous_snd)
  have hz0 : E z₀ ∈ U := ⟨hV0, by rw [hE2]; linarith, by rw [hE2]; linarith⟩
  have n1 : ∀ᶠ z in 𝓝 z₀, e (deckProj A z) ∈ deckProj B '' U :=
    hc.continuousAt.eventually_mem ((deckProj_isOpenMap B U hU).mem_nhds ⟨_, hz0, hE1 z₀⟩)
  have n2 : ∀ᶠ z in 𝓝 z₀, s z ∈ Set.Ioo (s z₀ - 1 / 2) (s z₀ + 1 / 2) :=
    s.continuous.continuousAt.eventually_mem (isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩)
  change ∀ᶠ z in 𝓝 z₀, E z ∈ V
  filter_upwards [n1, n2] with z h1 h2
  obtain ⟨w, ⟨hw, hw1, hw2⟩, h⟩ := h1
  obtain ⟨k, hk⟩ := (deckProj_eq_iff B).1 (h.trans (hE1 z).symm)
  have h3 : s z = w.2 - k := by rw [← hE2 z, hk, deck_zpow_snd]
  have h4 := h2.1; have h5 := h2.2
  have c1 : (k : ℝ) < 1 := by linarith
  have c2 : (-1 : ℝ) < k := by linarith
  have c1' : k < 1 := by exact_mod_cast c1
  have c2' : -1 < k := by exact_mod_cast c2
  obtain rfl : k = 0 := by omega
  rw [zpow_zero] at hk
  exact hV' (show E z ∈ V' from hk ▸ hw)

/-- Two continuous maps to `T × ℝ` with the same projection to the quotient differ by a power of the
deck transformation. -/
theorem exists_deck_zpow {B : Matrix.SpecialLinearGroup (Fin 2) ℤ} {φ ψ : C(TorusLine, TorusLine)}
    (h : ∀ z, deckProj B (φ z) = deckProj B (ψ z)) :
    ∃ m : ℤ, ∀ z, ψ z = (deck B ^ m) (φ z) := by
  choose k hk using fun z => (deckProj_eq_iff B).1 (h z)
  have hk' : ∀ z, (φ z).2 - (ψ z).2 = k z := fun z => by
    rw [hk z, deck_zpow_snd]; ring
  obtain ⟨m, hm⟩ := exists_int_of_continuous (h := fun z => (φ z).2 - (ψ z).2)
    ((continuous_snd.comp φ.continuous).sub (continuous_snd.comp ψ.continuous))
    fun z => ⟨k z, hk' z⟩
  refine ⟨m, fun z => ?_⟩
  have : k z = m := by exact_mod_cast (hk' z).symm.trans (hm z)
  rw [← this]; exact hk z

end StableKnotVolume
