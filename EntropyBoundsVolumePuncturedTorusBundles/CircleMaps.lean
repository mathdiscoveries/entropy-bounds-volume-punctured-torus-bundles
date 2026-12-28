/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EntropyBoundsVolumePuncturedTorusBundles.Common
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Topology.Covering.AddCircle
public import Mathlib.Topology.Homotopy.Lifting

/-!
# Maps from the infinite cyclic cover to the circle

Let `T` be the once-punctured torus. Every continuous map `T × ℝ → ℝ / ℤ` is the sum of a unique
character `(x, t) ↦ v₀ x₀ + v₁ x₁` with `v ∈ ℤ²` and of a map that lifts to `ℝ`. So a continuous map
of `T × ℝ` to itself acts on `ℤ²` by an integer matrix, and composition of maps is the product of
matrices.
-/

@[expose] public section

noncomputable section

namespace StableKnotVolume

open Topology

/-- The product `T × ℝ`, where `T` is the once-punctured torus. -/
abbrev TorusLine : Type := PuncturedTorus × ℝ

/-- The real numbers `a` and `b` have the same class in `ℝ / ℤ` if and only if they differ by an
integer. -/
theorem unitAddCircle_eq_iff {a b : ℝ} :
    (a : UnitAddCircle) = (b : UnitAddCircle) ↔ ∃ n : ℤ, a = b + n := by
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n, by simp at hn; linarith⟩
  · rintro ⟨n, hn⟩
    exact ⟨n, by simp [hn]⟩

/-- Every integer has the class `0` in `ℝ / ℤ`. -/
theorem unitAddCircle_intCast (n : ℤ) : ((n : ℝ) : UnitAddCircle) = 0 := by
  rw [AddCircle.coe_eq_zero_iff]
  exact ⟨n, by simp⟩

/-- A continuous real function with integer values on a connected space is constant. -/
theorem exists_int_of_continuous {Y : Type} [TopologicalSpace Y] [PreconnectedSpace Y]
    {h : Y → ℝ} (hc : Continuous h) (hi : ∀ y, ∃ n : ℤ, h y = n) : ∃ n : ℤ, ∀ y, h y = n := by
  choose k hk using hi
  have hk' : h = (Int.cast : ℤ → ℝ) ∘ k := funext hk
  have kc : Continuous k := by
    rw [Int.isClosedEmbedding_coe_real.isInducing.continuous_iff, ← hk']
    exact hc
  rcases isEmpty_or_nonempty Y with hY | ⟨⟨y₀⟩⟩
  · exact ⟨0, fun y => (hY.false y).elim⟩
  · exact ⟨k y₀, fun y => by
      rw [hk y, PreconnectedSpace.constant inferInstance kc (x := y) (y := y₀)]⟩

/-! ## Strips -/

/-- The points `(x, t)` of `ℝ² × ℝ` with `0 < xᵢ < 1`. -/
def strip (i : Fin 2) : Set ((Fin 2 → ℝ) × ℝ) := {v | 0 < v.1 i ∧ v.1 i < 1}

private theorem strip_convex (i : Fin 2) : Convex ℝ (strip i) := by
  intro v hv w hw a b ha hb hab
  simp only [strip, Set.mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul] at *
  constructor
  · rcases ha.eq_or_lt with rfl | ha
    · have : b = 1 := by linarith
      subst this; linarith
    · nlinarith [mul_pos ha hv.1, mul_nonneg hb hw.1.le]
  · rcases ha.eq_or_lt with rfl | ha
    · have : b = 1 := by linarith
      subst this; linarith
    · nlinarith [mul_pos ha (sub_pos.2 hv.2), mul_nonneg hb (sub_pos.2 hw.2).le]

private theorem strip_isOpen (i : Fin 2) : IsOpen (strip i) := by
  have : Continuous fun v : (Fin 2 → ℝ) × ℝ => v.1 i := by fun_prop
  exact (isOpen_lt continuous_const this).inter (isOpen_lt this continuous_const)

private def center : (Fin 2 → ℝ) × ℝ := (fun _ => 1 / 2, 0)

private theorem center_mem (i : Fin 2) : center ∈ strip i := by
  constructor <;> simp only [center] <;> norm_num

/-- A real number `a` with `0 < a < 1` has a nonzero class in `ℝ / ℤ`. -/
theorem unitAddCircle_coe_ne_zero {a : ℝ} (h : 0 < a ∧ a < 1) : (a : UnitAddCircle) ≠ 0 := by
  intro h0
  rw [← AddCircle.coe_zero, unitAddCircle_eq_iff] at h0
  obtain ⟨n, hn⟩ := h0
  rw [zero_add] at hn
  rw [hn] at h
  have h1 : 0 < n := by exact_mod_cast h.1
  have h2 : n < 1 := by exact_mod_cast h.2
  omega

/-- The map from a strip to `T × ℝ`. -/
def stripMap (i : Fin 2) (v : strip i) : TorusLine :=
  (⟨fun j => (v.1.1 j : UnitAddCircle), fun h => unitAddCircle_coe_ne_zero v.2 (congrFun h i)⟩,
    v.1.2)

private theorem stripMap_continuous (i : Fin 2) : Continuous (stripMap i) := by
  unfold stripMap
  refine Continuous.prodMk (Continuous.subtype_mk (continuous_pi fun j => ?_) _) (by fun_prop)
  exact (AddCircle.continuous_mk' 1).comp (by fun_prop)

private theorem stripMap_isOpenMap (i : Fin 2) : IsOpenMap (stripMap i) := by
  intro U hU
  let P : (Fin 2 → ℝ) × ℝ → (Fin 2 → UnitAddCircle) × ℝ :=
    Prod.map (fun x j => (x j : UnitAddCircle)) id
  have hP : IsOpenMap P := by
    refine IsOpenMap.prodMap ?_ IsOpenMap.id
    exact IsOpenMap.piMap (f := fun _ : Fin 2 => ((↑) : ℝ → UnitAddCircle))
      (fun _ => QuotientAddGroup.isOpenMap_coe) (by simp)
  let ι : TorusLine → (Fin 2 → UnitAddCircle) × ℝ := Prod.map Subtype.val id
  have hι : Continuous ι := by fun_prop
  have hinj : Function.Injective ι :=
    Function.Injective.prodMap Subtype.val_injective Function.injective_id
  have key : stripMap i '' U = ι ⁻¹' (P '' (Subtype.val '' U)) := by
    ext z
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨v.1, ⟨v, hv, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨v, hv, rfl⟩, h⟩
      exact ⟨v, hv, hinj h⟩
  rw [key]
  exact (hP _ ((strip_isOpen i).isOpenMap_subtype_val _ hU)).preimage hι

private theorem exists_strip (z : TorusLine) : ∃ i, ∃ v, stripMap i v = z := by
  obtain ⟨⟨x, hx⟩, t⟩ := z
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
  choose y hy using fun j => QuotientAddGroup.mk_surjective (x j)
  have hf : ∀ j, ((Int.fract (y j) : ℝ) : UnitAddCircle) = x j := by
    intro j
    rw [← hy j]
    exact unitAddCircle_eq_iff.2 ⟨-⌊y j⌋, by
      have := Int.floor_add_fract (y j)
      push_cast
      linarith⟩
  have h0 : 0 < Int.fract (y i) := by
    refine lt_of_le_of_ne (Int.fract_nonneg _) fun h => hi ?_
    rw [← hf i, ← h, AddCircle.coe_zero]; rfl
  exact ⟨i, ⟨(fun j => Int.fract (y j), t), h0, Int.fract_lt_one _⟩,
    Prod.ext (Subtype.ext (funext hf)) rfl⟩

/-- The space `T × ℝ` is connected. -/
instance torusLine_connectedSpace : ConnectedSpace TorusLine := by
  have (i : Fin 2) : PreconnectedSpace (strip i) :=
    isPreconnected_iff_preconnectedSpace.1 (strip_convex i).isPreconnected
  have h : ∀ i, IsPreconnected (Set.range (stripMap i)) := fun i =>
    isPreconnected_range (stripMap_continuous i)
  have hu : Set.range (stripMap 0) ∪ Set.range (stripMap 1) = Set.univ := by
    refine Set.eq_univ_of_forall fun z => ?_
    obtain ⟨i, v, hv⟩ := exists_strip z
    fin_cases i
    · exact Or.inl ⟨v, hv⟩
    · exact Or.inr ⟨v, hv⟩
  have h0 : stripMap 0 ⟨center, center_mem 0⟩ ∈ Set.range (stripMap 0) := ⟨_, rfl⟩
  have h1 : stripMap 0 ⟨center, center_mem 0⟩ ∈ Set.range (stripMap 1) :=
    ⟨⟨center, center_mem 1⟩, rfl⟩
  have := IsPreconnected.union _ h0 h1 (h 0) (h 1)
  rw [hu] at this
  exact { isPreconnected_univ := this, toNonempty := ⟨stripMap 0 ⟨center, center_mem 0⟩⟩ }

/-! ## Characters and maps that lift to `ℝ` -/

/-- The character `(x, t) ↦ v₀ x₀ + v₁ x₁` of `T × ℝ`. -/
def torusChar (v : Fin 2 → ℤ) : C(TorusLine, UnitAddCircle) :=
  ⟨fun z => ∑ i, v i • z.1.1 i, continuous_finsetSum _ fun i _ =>
    (continuous_zsmul (v i)).comp
      ((continuous_apply i).comp (continuous_subtype_val.comp continuous_fst))⟩

/-- The value of the character of `v` at `(x, t)` is `v₀ x₀ + v₁ x₁`. -/
theorem torusChar_apply (v : Fin 2 → ℤ) (z : TorusLine) :
    torusChar v z = ∑ i, v i • z.1.1 i := rfl

/-- The continuous map `f` to the circle `ℝ / ℤ` lifts to a continuous map to `ℝ`. -/
def LiftsToReal (f : C(TorusLine, UnitAddCircle)) : Prop :=
  ∃ g : C(TorusLine, ℝ), ∀ z, f z = (g z : UnitAddCircle)

private theorem exists_strip_lift (f : C(TorusLine, UnitAddCircle)) (i : Fin 2) :
    ∃ g : C(strip i, ℝ), ∀ v, (g v : UnitAddCircle) = f (stripMap i v) := by
  have : ContractibleSpace (strip i) := (strip_convex i).contractibleSpace ⟨_, center_mem i⟩
  have : LocallyPathConnectedSpace (strip i) := (strip_isOpen i).locallyPathConnectedSpace
  let F : C(strip i, UnitAddCircle) := f.comp ⟨stripMap i, stripMap_continuous i⟩
  obtain ⟨e, he⟩ := QuotientAddGroup.mk_surjective (F ⟨center, center_mem i⟩)
  obtain ⟨g, ⟨-, hg⟩, -⟩ :=
    (AddCircle.isCoveringMap_coe (1 : ℝ)).existsUnique_continuousMap_lifts F _ e he
  exact ⟨g, fun v => congrFun hg v⟩

private def other (i : Fin 2) : Fin 2 := 1 - i

private theorem eq_or_other (i j : Fin 2) : j = i ∨ j = other i := by
  revert i j; decide

private theorem other_ne (i : Fin 2) : other i ≠ i := by revert i; decide

private theorem other_other (i : Fin 2) : other (other i) = i := by revert i; decide

private def stripShift (i : Fin 2) (n : ℤ) (v : strip i) : strip i :=
  ⟨(v.1.1 + (Pi.single (other i) (n : ℝ) : Fin 2 → ℝ), v.1.2), by
    have : (v.1.1 + (Pi.single (other i) (n : ℝ) : Fin 2 → ℝ)) i = v.1.1 i := by
      simp [Pi.single_eq_of_ne (other_ne i).symm]
    simp only [strip, Set.mem_ofPred_eq, this]
    exact v.2⟩

private theorem stripMap_shift (i : Fin 2) (n : ℤ) (v : strip i) :
    stripMap i (stripShift i n v) = stripMap i v := by
  refine Prod.ext (Subtype.ext (funext fun j => ?_)) rfl
  change (((v.1.1 + (Pi.single (other i) (n : ℝ) : Fin 2 → ℝ)) j : ℝ) : UnitAddCircle) =
    (v.1.1 j : UnitAddCircle)
  rcases eq_or_other i j with rfl | rfl
  · simp [Pi.single_eq_of_ne (other_ne j).symm]
  · simp

private theorem exists_strip_degree (f : C(TorusLine, UnitAddCircle)) (i : Fin 2)
    (g : C(strip i, ℝ)) (hg : ∀ v, (g v : UnitAddCircle) = f (stripMap i v)) :
    ∃ m : ℤ, ∀ v (n : ℤ), g (stripShift i n v) = g v + n * m := by
  have : PreconnectedSpace (strip i) :=
    isPreconnected_iff_preconnectedSpace.1 (strip_convex i).isPreconnected
  have hc : ∀ n, Continuous (stripShift i n) := fun n => by
    unfold stripShift
    fun_prop
  have h : ∀ n : ℤ, ∃ m : ℤ, ∀ v, g (stripShift i n v) - g v = m := fun n =>
    exists_int_of_continuous ((g.continuous.comp (hc n)).sub g.continuous) fun v => by
      have := (hg (stripShift i n v)).trans ((congrArg f (stripMap_shift i n v)).trans (hg v).symm)
      obtain ⟨k, hk⟩ := unitAddCircle_eq_iff.1 this
      exact ⟨k, sub_eq_iff_eq_add'.2 hk⟩
  choose m hm using h
  have hadd : ∀ (a b : ℤ) v, stripShift i (a + b) v = stripShift i a (stripShift i b v) := by
    intro a b v
    refine Subtype.ext (Prod.ext ?_ rfl)
    change v.1.1 + (Pi.single (other i) ((a + b : ℤ) : ℝ) : Fin 2 → ℝ) =
      v.1.1 + (Pi.single (other i) (b : ℝ) : Fin 2 → ℝ) + (Pi.single (other i) (a : ℝ) : Fin 2 → ℝ)
    rw [Int.cast_add, Pi.single_add]
    abel
  have hm' : ∀ a b, m (a + b) = m a + m b := by
    intro a b
    have h1 := hm (a + b) ⟨center, center_mem i⟩
    have h2 := hm a (stripShift i b ⟨center, center_mem i⟩)
    have h3 := hm b ⟨center, center_mem i⟩
    rw [hadd] at h1
    have : (m (a + b) : ℝ) = m a + m b := by linarith
    exact_mod_cast this
  let M : ℤ →+ ℤ := AddMonoidHom.mk' m hm'
  have hM : ∀ n, m n = n * m 1 := fun n => by
    have : M (n • 1) = n • M 1 := map_zsmul M n 1
    rw [smul_eq_mul, mul_one, smul_eq_mul] at this
    exact this
  refine ⟨m 1, fun v n => ?_⟩
  have := hm n v
  rw [hM] at this
  push_cast at this
  linarith

private theorem eq_shift_of_stripMap_eq {i : Fin 2} {v w : strip i}
    (h : stripMap i v = stripMap i w) : ∃ n : ℤ, v = stripShift i n w := by
  have h1 : ∀ j, (v.1.1 j : UnitAddCircle) = (w.1.1 j : UnitAddCircle) := fun j =>
    congrFun (congrArg (fun z : TorusLine => z.1.1) h) j
  have h2 : v.1.2 = w.1.2 := congrArg (fun z : TorusLine => z.2) h
  obtain ⟨n, hn⟩ := unitAddCircle_eq_iff.1 (h1 (other i))
  obtain ⟨k, hk⟩ := unitAddCircle_eq_iff.1 (h1 i)
  have hk0 : k = 0 := by
    have a1 := v.2; have a2 := w.2
    simp only [strip, Set.mem_ofPred_eq] at a1 a2
    have b1 : (k : ℝ) < 1 := by linarith
    have b2 : (-1 : ℝ) < k := by linarith
    have c1 : k < 1 := by exact_mod_cast b1
    have c2 : -1 < k := by exact_mod_cast b2
    omega
  refine ⟨n, Subtype.ext (Prod.ext (funext fun j => ?_) h2)⟩
  rcases eq_or_other i j with rfl | rfl
  · simp [stripShift, Pi.single_eq_of_ne (other_ne j).symm, hk, hk0]
  · simp [stripShift, hn]

/-- Every continuous map from `T × ℝ` to the circle is the sum of a character and of a map that
lifts to `ℝ`. -/
theorem exists_liftsToReal_sub_torusChar (f : C(TorusLine, UnitAddCircle)) :
    ∃ v, LiftsToReal (f - torusChar v) := by
  choose g hg using exists_strip_lift f
  choose m hm using fun i => exists_strip_degree f i (g i) (hg i)
  let d : Fin 2 → ℤ := fun j => m (other j)
  let L : (Fin 2 → ℝ) → ℝ := fun x => ∑ j, d j * x j
  have hL : ∀ x : Fin 2 → ℝ, ((L x : ℝ) : UnitAddCircle) = ∑ j, d j • (x j : UnitAddCircle) := by
    intro x
    simp only [L, Fin.sum_univ_two, AddCircle.coe_add, ← zsmul_eq_mul, AddCircle.coe_zsmul]
  have hLs : ∀ i (n : ℤ) (x : Fin 2 → ℝ),
      L (x + (Pi.single (other i) (n : ℝ) : Fin 2 → ℝ)) = L x + n * m i := by
    intro i n x
    have : ∀ j, (d j : ℝ) * (x + (Pi.single (other i) (n : ℝ) : Fin 2 → ℝ)) j =
        d j * x j + d j * (Pi.single (other i) (n : ℝ) : Fin 2 → ℝ) j := fun j => by
      rw [Pi.add_apply]; ring
    simp only [L, this, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single (other i)]
    · simp only [Pi.single_eq_same, d, other_other]; ring
    · intro j _ hj; rw [Pi.single_eq_of_ne hj, mul_zero]
    · simp
  -- the corrected lifts
  let G : ∀ i, strip i → ℝ := fun i v => g i v - L v.1.1
  have hGc : ∀ i, Continuous (G i) := fun i => by
    simp only [G, L]; fun_prop
  have hG : ∀ i v, ((G i v : ℝ) : UnitAddCircle) = (f - torusChar d) (stripMap i v) := by
    intro i v
    simp only [G, AddCircle.coe_sub, hg, hL]
    rfl
  have hGs : ∀ i v (n : ℤ), G i (stripShift i n v) = G i v := by
    intro i v n
    have : (stripShift i n v).1.1 = v.1.1 + (Pi.single (other i) (n : ℝ) : Fin 2 → ℝ) := rfl
    simp only [G, hm, this, hLs]
    ring
  -- the overlap
  have : PreconnectedSpace ↥(strip 0 ∩ strip 1) := isPreconnected_iff_preconnectedSpace.1
    ((strip_convex 0).inter (strip_convex 1)).isPreconnected
  obtain ⟨c, hc⟩ : ∃ c : ℤ, ∀ v : ↥(strip 0 ∩ strip 1),
      G 0 ⟨v.1, v.2.1⟩ - G 1 ⟨v.1, v.2.2⟩ = c := by
    refine exists_int_of_continuous
      (((hGc 0).comp (by fun_prop)).sub ((hGc 1).comp (by fun_prop))) fun v => ?_
    have h : ((G 0 ⟨v.1, v.2.1⟩ : ℝ) : UnitAddCircle) = ((G 1 ⟨v.1, v.2.2⟩ : ℝ) : UnitAddCircle) :=
      (hG 0 ⟨v.1, v.2.1⟩).trans (hG 1 ⟨v.1, v.2.2⟩).symm
    obtain ⟨k, hk⟩ := unitAddCircle_eq_iff.1 h
    exact ⟨k, sub_eq_iff_eq_add'.2 hk⟩
  let c' : Fin 2 → ℤ := ![0, c]
  let H : (Σ i, strip i) → ℝ := fun p => G p.1 p.2 + c' p.1
  let Q : (Σ i, strip i) → TorusLine := fun p => stripMap p.1 p.2
  have hH : Continuous H := continuous_sigma fun i => by
    change Continuous fun v => G i v + (c' i : ℝ)
    exact (hGc i).add continuous_const
  have hQ : IsQuotientMap Q :=
    (isOpenMap_sigma.2 stripMap_isOpenMap).isQuotientMap (continuous_sigma stripMap_continuous)
      fun z => by obtain ⟨i, v, h⟩ := exists_strip z; exact ⟨⟨i, v⟩, h⟩
  have h01 : ∀ (v : strip 0) (w : strip 1), stripMap 0 v = stripMap 1 w →
      H ⟨0, v⟩ = H ⟨1, w⟩ := by
    intro v w h
    let u : (Fin 2 → ℝ) × ℝ := (![v.1.1 0, w.1.1 1], v.1.2)
    have hu0 : u ∈ strip 0 := v.2
    have hu1 : u ∈ strip 1 := w.2
    have h1 : ∀ j, (v.1.1 j : UnitAddCircle) = (w.1.1 j : UnitAddCircle) := fun j =>
      congrFun (congrArg (fun z : TorusLine => z.1.1) h) j
    have h2 : v.1.2 = w.1.2 := congrArg (fun z : TorusLine => z.2) h
    have e0 : stripMap 0 v = stripMap 0 ⟨u, hu0⟩ := by
      refine Prod.ext (Subtype.ext (funext fun j => ?_)) rfl
      fin_cases j
      · rfl
      · exact h1 1
    have e1 : stripMap 1 w = stripMap 1 ⟨u, hu1⟩ := by
      refine Prod.ext (Subtype.ext (funext fun j => ?_)) h2.symm
      fin_cases j
      · exact (h1 0).symm
      · rfl
    obtain ⟨n0, hn0⟩ := eq_shift_of_stripMap_eq e0
    obtain ⟨n1, hn1⟩ := eq_shift_of_stripMap_eq e1
    have := hc ⟨u, hu0, hu1⟩
    simp only [H, hn0, hn1, hGs, c']
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_zero, add_zero]
    linarith
  have hsame : ∀ i (v w : strip i), stripMap i v = stripMap i w → H ⟨i, v⟩ = H ⟨i, w⟩ := by
    intro i v w h
    obtain ⟨n, rfl⟩ := eq_shift_of_stripMap_eq h
    exact congrArg (· + ((c' i : ℤ) : ℝ)) (hGs i w n)
  have hfac : ∀ p q, Q p = Q q → H p = H q := by
    rintro ⟨i, v⟩ ⟨j, w⟩ h
    fin_cases i <;> fin_cases j
    · exact hsame 0 v w h
    · exact h01 v w h
    · exact (h01 w v h.symm).symm
    · exact hsame 1 v w h
  let K : TorusLine → ℝ := fun z => H (Function.surjInv hQ.surjective z)
  have hK : ∀ p, K (Q p) = H p := fun p =>
    hfac _ _ (Function.surjInv_eq hQ.surjective (Q p))
  have hKc : Continuous K := by
    rw [hQ.continuous_iff]
    exact hH.congr fun p => (hK p).symm
  refine ⟨d, ⟨K, hKc⟩, fun z => ?_⟩
  obtain ⟨p, rfl⟩ := hQ.surjective z
  change _ = ((K (Q p) : ℝ) : UnitAddCircle)
  rw [hK]
  simp only [H, AddCircle.coe_add, unitAddCircle_intCast, add_zero, hG]
  rfl

/-- A character of `T × ℝ` that lifts to `ℝ` is zero. -/
theorem eq_zero_of_liftsToReal_torusChar {v : Fin 2 → ℤ} (h : LiftsToReal (torusChar v)) :
    v = 0 := by
  obtain ⟨g, hg⟩ := h
  funext j
  -- the loop in the coordinate direction `j`
  let l : ℝ → strip (other j) := fun s => ⟨(fun i => if i = j then s else 1 / 2, 0), by
    simp only [strip, Set.mem_ofPred_eq, ite_eq_right (other_ne j)]; norm_num⟩
  have hl : Continuous l := by
    refine Continuous.subtype_mk (Continuous.prodMk (continuous_pi fun i => ?_) continuous_const) _
    by_cases h : i = j
    · simp only [h, ite_true]; exact continuous_id
    · simp only [h, ite_false]; exact continuous_const
  obtain ⟨c, hc⟩ : ∃ c : ℤ, ∀ s : ℝ,
      (∑ i, (v i : ℝ) * (l s).1.1 i) - g (stripMap _ (l s)) = c := by
    refine exists_int_of_continuous ?_ fun s => ?_
    · exact (by fun_prop : Continuous fun s => ∑ i, (v i : ℝ) * (l s).1.1 i).sub
        (g.continuous.comp ((stripMap_continuous _).comp hl))
    · have := hg (stripMap _ (l s))
      have e : ((∑ i, (v i : ℝ) * (l s).1.1 i : ℝ) : UnitAddCircle) =
          torusChar v (stripMap _ (l s)) := by
        simp only [torusChar_apply, Fin.sum_univ_two, AddCircle.coe_add, ← zsmul_eq_mul,
          AddCircle.coe_zsmul]
        rfl
      obtain ⟨k, hk⟩ := unitAddCircle_eq_iff.1 (e.trans this)
      exact ⟨k, by linarith⟩
  have h01 : stripMap _ (l 1) = stripMap _ (l 0) := by
    refine Prod.ext (Subtype.ext (funext fun i => ?_)) rfl
    by_cases h : i = j
    · simp only [stripMap, l, h, ite_true]
      exact unitAddCircle_eq_iff.2 ⟨1, by simp⟩
    · simp only [stripMap, l, h, ite_false]
  have h1 := hc 1
  have h0 := hc 0
  rw [h01, ← h0, sub_left_inj, ← sub_eq_zero, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single j] at h1
  · simp only [l, ite_true] at h1
    simpa using h1
  · intro i _ hi
    simp only [l, hi, ite_false, sub_self]
  · simp

/-! ## The class of a map and the matrix of a self-map -/

/-- The class in `ℤ²` of a continuous map `f` from `T × ℝ` to the circle: the vector `v` such that
the difference of `f` and the character of `v` lifts to `ℝ`. -/
def circleClass (f : C(TorusLine, UnitAddCircle)) : Fin 2 → ℤ :=
  (exists_liftsToReal_sub_torusChar f).choose

/-- The difference of `f` and the character of its class lifts to `ℝ`. -/
theorem circleClass_spec (f : C(TorusLine, UnitAddCircle)) :
    LiftsToReal (f - torusChar (circleClass f)) :=
  (exists_liftsToReal_sub_torusChar f).choose_spec

private theorem torusChar_sub (v w : Fin 2 → ℤ) :
    torusChar (v - w) = torusChar v - torusChar w := by
  ext z
  simp only [ContinuousMap.sub_apply, torusChar_apply, Pi.sub_apply, sub_smul,
    Finset.sum_sub_distrib]

/-- If the difference of `f` and the character of `v` lifts to `ℝ`, then `v` is the class of `f`. -/
theorem circleClass_eq {f : C(TorusLine, UnitAddCircle)} {v : Fin 2 → ℤ}
    (h : LiftsToReal (f - torusChar v)) : circleClass f = v := by
  obtain ⟨g, hg⟩ := h
  obtain ⟨g', hg'⟩ := circleClass_spec f
  rw [← sub_eq_zero]
  refine eq_zero_of_liftsToReal_torusChar ⟨g - g', fun z => ?_⟩
  rw [ContinuousMap.sub_apply, AddCircle.coe_sub, ← hg, ← hg', torusChar_sub]
  simp only [ContinuousMap.sub_apply]
  abel

/-- The class of the character of `v` is `v`. -/
theorem circleClass_torusChar (v : Fin 2 → ℤ) : circleClass (torusChar v) = v :=
  circleClass_eq ⟨0, fun z => by simp⟩

/-- A continuous map from `T × ℝ` to the circle whose class is `0` lifts to `ℝ`. -/
theorem liftsToReal_of_circleClass_eq_zero {f : C(TorusLine, UnitAddCircle)}
    (h : circleClass f = 0) : LiftsToReal f := by
  obtain ⟨g, hg⟩ := circleClass_spec f
  refine ⟨g, fun z => ?_⟩
  rw [← hg, h]
  simp [torusChar_apply]

/-- The matrix by which a continuous self-map `φ` of `T × ℝ` acts on classes: its row `i` is the
class of the coordinate `xᵢ` composed with `φ`. -/
def classMatrix (φ : C(TorusLine, TorusLine)) : Matrix (Fin 2) (Fin 2) ℤ :=
  fun i => circleClass ((torusChar (Pi.single i 1)).comp φ)

/-- The class of `f ∘ φ` is the class of `f`, as a row vector, times the matrix of `φ`. -/
theorem circleClass_comp (f : C(TorusLine, UnitAddCircle)) (φ : C(TorusLine, TorusLine)) :
    circleClass (f.comp φ) = Matrix.vecMul (circleClass f) (classMatrix φ) := by
  obtain ⟨g, hg⟩ := circleClass_spec f
  choose k hk using fun i => circleClass_spec ((torusChar (Pi.single i 1)).comp φ)
  set v := circleClass f
  refine circleClass_eq ⟨g.comp φ + ∑ i, v i • k i, fun z => ?_⟩
  have h1 : ∀ i, (φ z).1.1 i = (k i z : UnitAddCircle) + torusChar (classMatrix φ i) z := by
    intro i
    rw [← hk i z]
    simp only [ContinuousMap.sub_apply, ContinuousMap.comp_apply, torusChar_apply]
    fin_cases i <;> simp [classMatrix]
  have h2 := hg (φ z)
  simp only [ContinuousMap.sub_apply, torusChar_apply, Fin.sum_univ_two, h1] at h2
  simp only [ContinuousMap.sub_apply, ContinuousMap.add_apply, ContinuousMap.comp_apply,
    Fin.sum_univ_two, ContinuousMap.smul_apply, AddCircle.coe_add, AddCircle.coe_zsmul, ← h2,
    torusChar_apply, Matrix.vecMul, dotProduct]
  simp only [smul_add, add_smul, mul_smul]
  abel

/-- The matrix of `φ ∘ ψ` is the matrix of `φ` times the matrix of `ψ`. -/
theorem classMatrix_comp (φ ψ : C(TorusLine, TorusLine)) :
    classMatrix (φ.comp ψ) = classMatrix φ * classMatrix ψ := by
  funext i
  have := circleClass_comp ((torusChar (Pi.single i 1)).comp φ) ψ
  rw [ContinuousMap.comp_assoc] at this
  exact this

/-- The matrix of the identity map is the identity matrix. -/
theorem classMatrix_id : classMatrix (ContinuousMap.id _) = 1 := by
  funext i
  simp only [classMatrix, ContinuousMap.comp_id, circleClass_torusChar]
  funext j
  simp [Matrix.one_apply, Pi.single_apply, eq_comm]

end StableKnotVolume
