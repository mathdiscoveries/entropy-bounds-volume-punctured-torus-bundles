/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Integrals.Log
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Parity
public import Mathlib.Data.List.OfFn
public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Group.FundamentalDomain
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.Covering.Basic
public import Mathlib.Topology.Instances.AddCircle.Real
public import Mathlib.Topology.UnitInterval

/-!
# Entropy, volume and determinants of closed 3-braids: the statement

The main theorem `entropy_volume_and_three_braid_determinant` has four parts.

* (A) `vol M_A ≤ c₀ log λ(A)` for the once-punctured torus bundle `M_A` of `A ∈ SL(2, ℤ)` with
  `|trace A| ≥ 3`, with equality exactly for the conjugates of `± (L R)^k`, `k ≥ 1`.
* (B) `vol K < 4 c₀ arsinh (√(det K) / 2)` for every hyperbolic closed 3-braid `K`, and a stronger
  bound for generic 3-braids with an odd number of full twists.
* (C) The constant in (B) is best possible.
* (D) There is no bound on the volume in terms of the determinant for hyperbolic closed 5-braids.

`punctured_torus_bundle_volume_le` is part (A) alone, with only the hypotheses it needs, and
`kin_kojima_takasawa_punctured_torus` restates its inequality as the value of an infimum. Five more
theorems follow.

* `punctured_torus_bundle_volume_gap`: if equality fails in (A), it fails by at least `1/100`.
* `kin_kojima_takasawa_punctured_disc`: the least quotient of entropy and volume for the disc with
  three punctures.
* `three_braid_volume_lt_two_pi_log_det`: `vol K < 2 π log (det K)` for every hyperbolic closed
  3-braid `K` with `det K ≥ 3`.
* `power_braid_volume_gt`: for `a, b ≥ 1` and `n ≥ 2` the closure of `(s₁^a s₂^{-b})ⁿ` is
  hyperbolic, with a lower bound of the volume.
* `five_braid_volume_gt`: explicit 5-braids for part (D), with a linear lower bound of the volume.

The theorems assume published results that Mathlib lacks. Each is one of the propositions in
Section 5.
-/

@[expose] public section

noncomputable section

namespace StableKnotVolume

open MeasureTheory
open scoped Polynomial

/-! ## 1. Constants -/

/-- The Lobachevsky function `Lob x = -∫₀ˣ log |2 sin t| dt`. -/
def lob (x : ℝ) : ℝ := -∫ t in (0 : ℝ)..x, Real.log |2 * Real.sin t|

/-- `v_tet = -3 ∫₀^{π/3} log (2 sin t) dt`, the volume of the regular ideal tetrahedron. -/
def vTet : ℝ := -3 * ∫ t in (0 : ℝ)..(Real.pi / 3), Real.log (2 * Real.sin t)

/-- `v_oct = -8 ∫₀^{π/4} log (2 sin t) dt`, the volume of the regular ideal octahedron. It occurs
only in the cited theorems `FuterVolumeBounds` and `FKPThreeBraidVolume`. -/
def vOct : ℝ := -8 * ∫ t in (0 : ℝ)..(Real.pi / 4), Real.log (2 * Real.sin t)

/-- The constant `c₀ = v_tet / log g`, where `g = (1 + √5) / 2` is the golden ratio. -/
def c0 : ℝ := vTet / Real.log Real.goldenRatio

/-! ## 2. Hyperbolic 3-space and hyperbolic 3-manifolds -/

/-- Hyperbolic 3-space, the upper half-space of points `(z, t)` with `z ∈ ℂ` and `t > 0`. -/
abbrev H3 : Type := {p : ℂ × ℝ // 0 < p.2}

/-- The hyperbolic distance: `cosh d((z, t), (w, s)) = 1 + (|z - w|² + (t - s)²) / (2 t s)`. -/
def hypDist (p q : H3) : ℝ :=
  Real.arcosh (1 + (‖p.1.1 - q.1.1‖ ^ 2 + (p.1.2 - q.1.2) ^ 2) / (2 * p.1.2 * q.1.2))

/-- Hyperbolic volume on the upper half-space, `t⁻³` times Lebesgue measure. -/
def hypVol : Measure H3 :=
  ((volume : Measure (ℂ × ℝ)).comap Subtype.val).withDensity
    fun p => ENNReal.ofReal (1 / p.1.2 ^ 3)

/-- A bijection of hyperbolic 3-space that preserves the hyperbolic distance, that is, an
isometry. Orientation may be reversed. -/
def IsHypIsometry (g : Equiv.Perm H3) : Prop :=
  ∀ p q : H3, hypDist (g p) (g q) = hypDist p q

/-- `Γ` is a group of isometries of `H³` that acts freely and properly discontinuously. The
quotients `H³ / Γ` by such groups are exactly the complete connected hyperbolic 3-manifolds. -/
def IsHyperbolicGroup (Γ : Subgroup (Equiv.Perm H3)) : Prop :=
  (∀ g ∈ Γ, IsHypIsometry g) ∧
  (∀ g ∈ Γ, ∀ p : H3, g p = p → g = 1) ∧
  ∀ K : Set H3, IsCompact K → {g : Equiv.Perm H3 | g ∈ Γ ∧ (g '' K ∩ K).Nonempty}.Finite

/-- `Γ` has a fundamental domain whose hyperbolic volume is `ENNReal.ofReal v`. For a group of
isometries that acts freely and properly discontinuously, `v` is the volume of `H³ / Γ`. -/
def HasCovolume (Γ : Subgroup (Equiv.Perm H3)) (v : ℝ) : Prop :=
  ∃ F : Set H3, IsFundamentalDomain Γ F hypVol ∧ hypVol F = ENNReal.ofReal v

/-- The space `X` carries a complete hyperbolic metric of finite volume `v`: it is homeomorphic to
`H³ / Γ` for a group `Γ` of isometries that acts freely and properly discontinuously and has
covolume `v`. -/
def HasHypVolume (X : Type) [TopologicalSpace X] (v : ℝ) : Prop :=
  ∃ Γ : Subgroup (Equiv.Perm H3), IsHyperbolicGroup Γ ∧ HasCovolume Γ v ∧
    Nonempty (X ≃ₜ MulAction.orbitRel.Quotient Γ H3)

/-- The space `X` is a hyperbolic 3-manifold: it carries a complete hyperbolic metric of finite
volume. -/
def IsHyperbolic (X : Type) [TopologicalSpace X] : Prop := ∃ v : ℝ, HasHypVolume X v

/-- The volume of a hyperbolic 3-manifold `X`. By `MostowPrasadRigidity` all complete hyperbolic
metrics of finite volume on `X` have the same volume, so the infimum is over a one-point set. If
`X` is not hyperbolic, the value is `0` by convention and carries no meaning. -/
def vol (X : Type) [TopologicalSpace X] : ℝ := sInf {v : ℝ | HasHypVolume X v}

/-! ## 3. Once-punctured torus bundles -/

/-- `L = [[1, 0], [1, 1]]`. -/
def matL : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  ⟨!![1, 0; 1, 1], (Matrix.det_fin_two_of (1 : ℤ) 0 1 1).trans rfl⟩

/-- `R = [[1, 1], [0, 1]]`. -/
def matR : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  ⟨!![1, 1; 0, 1], (Matrix.det_fin_two_of (1 : ℤ) 1 0 1).trans rfl⟩

/-- The once-punctured torus `(ℝ² - ℤ²) / ℤ²`, as the torus `(ℝ / ℤ)²` without the point `0`. -/
abbrev PuncturedTorus : Type := {x : Fin 2 → UnitAddCircle // x ≠ 0}

/-- The gluing of the mapping torus of `A`: `(x, 1)` is glued to `(A x, 0)`, where `A` acts
linearly on the once-punctured torus. -/
def torusGlue (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) (p q : PuncturedTorus × unitInterval) :
    Prop :=
  p.2 = 1 ∧ q.2 = 0 ∧ ∀ i, q.1.1 i = ∑ j, A.1 i j • p.1.1 j

/-- The mapping torus `M_A`: the space `T × [0, 1]` with `(x, 1)` glued to `(A x, 0)`, where `T` is
the once-punctured torus. -/
abbrev MappingTorus (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Type := Quot (torusGlue A)

/-- The fibre of `M_A` over the point `t` of the circle `[0, 1] / (0 ~ 1)`. -/
def fibre (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) (t : unitInterval) : Set (MappingTorus A) :=
  {m | ∃ x : PuncturedTorus, m = Quot.mk (torusGlue A) (x, t)}

/-- `λ(A)`, the largest absolute value of a real eigenvalue of `A`. For `|trace A| ≥ 3` both
eigenvalues are real, and `log λ(A)` is the entropy of the monodromy `A`. -/
def stretch (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) : ℝ :=
  sSup {r : ℝ | ∃ (μ : ℝ) (x : Fin 2 → ℝ), x ≠ 0 ∧
    (A.1.map (Int.cast : ℤ → ℝ)).mulVec x = μ • x ∧ r = |μ|}

/-! ## 4. Braids, closed braids and determinants -/

/-- The braid relations on the generators `σ₀, …, σ_{n-2}` of the braid group on `n` strands. -/
def braidRels (n : ℕ) : Set (FreeGroup (Fin (n - 1))) :=
  {r | (∃ i j : Fin (n - 1), i.val + 1 = j.val ∧
      r = FreeGroup.of i * FreeGroup.of j * FreeGroup.of i *
        (FreeGroup.of j * FreeGroup.of i * FreeGroup.of j)⁻¹) ∨
    ∃ i j : Fin (n - 1), i.val + 2 ≤ j.val ∧
      r = FreeGroup.of i * FreeGroup.of j * (FreeGroup.of j * FreeGroup.of i)⁻¹}

/-- The braid group on `n` strands, by Artin's presentation. -/
abbrev BraidGroup (n : ℕ) : Type := PresentedGroup (braidRels n)

/-- A word in the generators of the braid group on `n` strands and their inverses. The letter
`(i, true)` is the half twist exchanging the strands in the positions `i` and `i + 1`, counted from
`0`, and `(i, false)` is its inverse. -/
abbrev BraidWord (n : ℕ) : Type := List (Fin (n - 1) × Bool)

/-- The braid that a word spells. Every braid is spelled by some word. -/
def braidOf {n : ℕ} (w : BraidWord n) : BraidGroup n :=
  (w.map fun x => if x.2 then PresentedGroup.of x.1 else (PresentedGroup.of x.1)⁻¹).prod

/-- The generator `s₁` of the 3-strand braid group. -/
def s1 : BraidGroup 3 := PresentedGroup.of ⟨0, Nat.zero_lt_two⟩

/-- The generator `s₂` of the 3-strand braid group. -/
def s2 : BraidGroup 3 := PresentedGroup.of ⟨1, Nat.one_lt_two⟩

/-- The full twist `D = (s₁ s₂)³` on three strands. -/
def fullTwist : BraidGroup 3 := (s1 * s2) ^ 3

/-- The 3-braid `s₁^{p₁} s₂^{-q₁} ⋯ s₁^{p_k} s₂^{-q_k}`. In the notation `a₁, …, a_{2k}` for the
exponents, `pᵢ = a_{2i-1}` and `qᵢ = a_{2i}`. -/
def altBraid {k : ℕ} (p q : Fin k → ℕ) : BraidGroup 3 :=
  (List.ofFn fun i => s1 ^ p i * (s2 ^ q i)⁻¹).prod

/-- The braid `b` is conjugate to `D^m s₁^{p₁} s₂^{-q₁} ⋯ s₁^{p_k} s₂^{-q_k}` for some integer `m`,
some `k ≥ 1` and some exponents `pᵢ, qᵢ ≥ 1`. -/
def IsGeneric (b : BraidGroup 3) : Prop :=
  ∃ (m : ℤ) (k : ℕ) (p q : Fin k → ℕ), 1 ≤ k ∧ (∀ i, 1 ≤ p i ∧ 1 ≤ q i) ∧
    IsConj b (fullTwist ^ m * altBraid p q)

/-- The 3-sphere, as the unit sphere of `ℂ²`. -/
abbrev S3 : Type := {p : ℂ × ℂ // ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}

/-- The complement of a subset of the 3-sphere. -/
abbrev Compl (K : Set S3) : Type := {x : S3 // x ∉ K}

/-- The `n` points of the plane that the geometric braid of the word `w` occupies at the time
`t ∈ [0, 1]`. The strands rest at the integers `0, …, n - 1`. The `k`-th of the `w.length` letters
is performed while `t * w.length` runs from `k` to `k + 1`. The letter `(i, ε)` turns the two points
`i` and `i + 1` about their midpoint by the angle `π`, counterclockwise if `ε = true` and clockwise
if `ε = false`. The other points stay where they are. -/
def strandPoints {n : ℕ} (w : BraidWord n) (t : ℝ) : Set ℂ :=
  {ζ | match w[⌊t * w.length⌋₊]? with
    | none => ∃ j : Fin n, ζ = (j.val : ℂ)
    | some (i, ε) =>
      (∃ j : Fin n, j.val ≠ i.val ∧ j.val ≠ i.val + 1 ∧ ζ = (j.val : ℂ)) ∨
      ∃ δ : ℂ, (δ = 1 / 2 ∨ δ = -1 / 2) ∧
        ζ = (i.val : ℂ) + 1 / 2 + δ * Complex.exp (((if ε then 1 else -1) * Real.pi *
          (t * w.length - ⌊t * w.length⌋₊) : ℝ) * Complex.I)}

/-- The closure of the braid of the word `w`, a link in the 3-sphere. The complement of the circle
`p.2 = 0` in the 3-sphere is a solid torus fibred by the planes in which `p.2` has a constant
argument, with the coordinate `p.1 / |p.2|` on each plane. The closed braid meets the plane of
argument `2 π t` in the points of the braid at the time `t`. -/
def closedBraid {n : ℕ} (w : BraidWord n) : Set S3 :=
  {p | ∃ t ∈ Set.Icc (0 : ℝ) 1, ∃ ζ ∈ strandPoints w t, ∃ r : ℝ, 0 < r ∧
    p.1.1 = r * ζ ∧ p.1.2 = r * Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I)}

/-- The axis of a closed braid, an unknotted circle in the 3-sphere. -/
def braidAxis : Set S3 := {p | p.1.2 = 0}

/-- The word `(s₁ s₂⁻¹)ⁿ` on three strands. Its closure is the link `Wₙ`. -/
def weave (n : ℕ) : BraidWord 3 :=
  (List.replicate n
    [((⟨0, Nat.zero_lt_two⟩ : Fin (3 - 1)), true), (⟨1, Nat.one_lt_two⟩, false)]).flatten

/-- The word `(s₁⁸ s₂⁻¹)ᴺ` on three strands. -/
def threeWord (N : ℕ) : BraidWord 3 :=
  (List.replicate N (List.replicate 8 ((⟨0, Nat.zero_lt_two⟩ : Fin (3 - 1)), true) ++
    [(⟨1, Nat.one_lt_two⟩, false)])).flatten

/-- The word `((s₂ s₃ s₂)⁴ s₁⁻¹ s₄⁻¹)ᴺ` on five strands. -/
def fiveWord (N : ℕ) : BraidWord 5 :=
  (List.replicate N ((List.replicate 4
    [((1 : Fin (5 - 1)), true), ((2 : Fin (5 - 1)), true), ((1 : Fin (5 - 1)), true)]).flatten ++
    [((0 : Fin (5 - 1)), false), ((3 : Fin (5 - 1)), false)])).flatten

/-- The matrix of a word on three strands, the product of the matrices of its letters: `R` for `s₁`,
`L⁻¹` for `s₂`, and their inverses for the inverse letters. A 3-braid is a mapping class of the disc
with three punctures. The double cover of the disc branched over the punctures is a torus with one
boundary circle, and there a lift of the mapping class acts on homology by this matrix, up to the
choice of a basis. -/
def braidMatrix (w : BraidWord 3) : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  (w.map fun x => if x.2 then (if x.1.val = 0 then matR else matL⁻¹)
    else (if x.1.val = 0 then matR else matL⁻¹)⁻¹).prod

/-- The coefficient of the segment `c` in a relation that names the segment in position `j` at the
level `k`. The diagram of a closed braid of `m` letters is cut into the segments `(k, j)` with
`0 ≤ k ≤ m`, one for each strand position `j` just before the letter `k` (and after the last letter,
for `k = m`). -/
def segment {n : ℕ} (w : BraidWord n) (c : Fin (w.length + 1) × Fin n) (k j : ℕ) : ℤ[X] :=
  if c.1.val = k ∧ c.2.val = j then 1 else 0

/-- Alexander's matrix of the diagram of the closed braid of the word `w`, with one column for each
segment and one row for each relation. At a crossing with overcrossing arc `a` and undercrossing
arcs `b` (before) and `c` (after), Alexander's relation is `(1 - X) a + X b - c = 0` or
`(1 - X) a + X c - b = 0`, depending on the sign of the crossing. All strands run in the direction
of the braid. For the letter `(i, true)` the overcrossing arc runs from the position `i` to `i + 1`,
for `(i, false)` from `i + 1` to `i`. The other relations identify consecutive segments of one arc,
and the last level with the first. -/
def alexanderMatrix {n : ℕ} (w : BraidWord n) :
    Matrix (Fin (w.length + 1) × Fin n) (Fin (w.length + 1) × Fin n) ℤ[X] := fun r c =>
  let k := r.1.val
  let j := r.2.val
  match w[k]? with
  | none => segment w c k j - segment w c 0 j
  | some (i, true) =>
    if j = i.val then
      (1 - Polynomial.X) * segment w c k i.val + Polynomial.X * segment w c k (i.val + 1) -
        segment w c (k + 1) i.val
    else if j = i.val + 1 then segment w c (k + 1) (i.val + 1) - segment w c k i.val
    else segment w c (k + 1) j - segment w c k j
  | some (i, false) =>
    if j = i.val then segment w c (k + 1) i.val - segment w c k (i.val + 1)
    else if j = i.val + 1 then
      (1 - Polynomial.X) * segment w c k (i.val + 1) +
        Polynomial.X * segment w c (k + 1) (i.val + 1) - segment w c k i.val
    else segment w c (k + 1) j - segment w c k j

/-- The one-variable Alexander polynomial `Δ_K(X)` of the closure `K` of the braid of the word `w`:
the determinant of Alexander's matrix of the diagram after one row and one column are deleted. It is
defined up to a factor `± X ^ j`. -/
def alexanderPoly {n : ℕ} (w : BraidWord n) : ℤ[X] :=
  ((alexanderMatrix w).submatrix
    (fun x : {x : Fin (w.length + 1) × Fin n // ¬(x.1.val = 0 ∧ x.2.val = 0)} => x.1)
    (fun x => x.1)).det

/-- The determinant `det K = |Δ_K(-1)|` of the closure `K` of the braid of the word `w`. -/
def linkDet {n : ℕ} (w : BraidWord n) : ℕ := ((alexanderPoly w).eval (-1)).natAbs

/-! ## 5. Published theorems taken as hypotheses

This section states the ten published theorems that the main theorems take as hypotheses, each as
one proposition. Mathlib lacks them. The section also contains the auxiliary definitions that these
statements need. -/

/-- The Mostow-Prasad rigidity theorem in dimension 3: if two complete hyperbolic 3-manifolds of
finite volume are homeomorphic, then their groups are conjugate by an isometry of `H³`, so the
manifolds are isometric. -/
def MostowPrasadRigidity : Prop :=
  ∀ Γ₁ Γ₂ : Subgroup (Equiv.Perm H3), IsHyperbolicGroup Γ₁ → IsHyperbolicGroup Γ₂ →
    (∃ v, HasCovolume Γ₁ v) → (∃ v, HasCovolume Γ₂ v) →
    Nonempty (MulAction.orbitRel.Quotient Γ₁ H3 ≃ₜ MulAction.orbitRel.Quotient Γ₂ H3) →
    ∃ g : Equiv.Perm H3, IsHypIsometry g ∧ ∀ γ : Equiv.Perm H3, γ ∈ Γ₁ ↔ g * γ * g⁻¹ ∈ Γ₂

/-- The ideal tetrahedron with one vertex at `∞` and the other three at the points `1`, `e^{2iγ}`
and `e^{-2iβ}` of the unit circle: the points of `H³` over that triangle and on or above the unit
hemisphere. For `β, γ > 0` with `β + γ < π` its dihedral angles are `π - β - γ`, `β` and `γ`, each
at two opposite edges. -/
def idealTet (β γ : ℝ) : Set H3 :=
  {p | p.1.1 ∈ convexHull ℝ ({1, Complex.exp ((2 * γ : ℝ) * Complex.I),
      Complex.exp ((-2 * β : ℝ) * Complex.I)} : Set ℂ) ∧ 1 ≤ ‖p.1.1‖ ^ 2 + p.1.2 ^ 2}

/-- Milnor's formula: an ideal tetrahedron with dihedral angles `α, β, γ > 0`, where
`α + β + γ = π`, has the volume `Lob α + Lob β + Lob γ`. -/
def MilnorIdealVolume : Prop :=
  ∀ α β γ : ℝ, 0 < α → 0 < β → 0 < γ → α + β + γ = Real.pi →
    hypVol (idealTet β γ) = ENNReal.ofReal (lob α + lob β + lob γ)

/-- The product of a word in the matrices `R` (for `true`) and `L` (for `false`). -/
def wordMat (W : List Bool) : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  (W.map fun b => if b then matR else matL).prod

/-- The dihedral angles that one tetrahedron of the layered triangulation contributes to the edge of
slope `± s`. Before the layer the punctured torus is triangulated by the edges of slopes `P (1, 0)`,
`P (0, 1)` and `P (1, 1)`. The letter `R` (`right = true`) exchanges `P (0, 1)` for `P (2, 1)`, the
letter `L` exchanges `P (1, 0)` for `P (1, 2)`. The tetrahedron that realises the exchange has two
opposite edges of slope `P (1, 0)` for `R` and `P (0, 1)` for `L`, with the angle `θ 0`, two
opposite edges of slope `P (1, 1)`, with the angle `θ 1`, and the two exchanged edges as the third
opposite pair, with the angle `θ 2`. -/
def layerAngle (P : Matrix.SpecialLinearGroup (Fin 2) ℤ) (right : Bool) (θ : Fin 3 → ℝ)
    (s : Fin 2 → ℤ) : ℝ :=
  let hit : (Fin 2 → ℤ) → ℝ := fun x => if s = P.1.mulVec x ∨ s = -P.1.mulVec x then 1 else 0
  if right then
    2 * θ 0 * hit ![1, 0] + 2 * θ 1 * hit ![1, 1] + θ 2 * (hit ![0, 1] + hit ![2, 1])
  else
    2 * θ 0 * hit ![0, 1] + 2 * θ 1 * hit ![1, 1] + θ 2 * (hit ![1, 0] + hit ![1, 2])

/-- Guéritaud's theorem on the layered triangulation. Let `φ` be the product of a word `W` in `R`
and `L` that contains both letters. The bundle `M_φ` is triangulated by one ideal tetrahedron for
each letter of `W`. The lift of this triangulation to the infinite cyclic cover has the layers
`φ ^ q * W₁ ⋯ W_j` with `q ∈ ℤ` and `0 ≤ j < |W|`. The proposition says that there are positive
dihedral angles `θ j`, with sum `π` in each tetrahedron and sum `2 π` around each edge, and a
complete hyperbolic metric on `M_φ` whose volume is the sum of the volumes of the ideal hyperbolic
tetrahedra with these angles. In Guéritaud's theorem these tetrahedra are glued to that metric. The
proposition does not state the gluing. -/
def GueritaudTriangulation : Prop :=
  ∀ W : List Bool, true ∈ W → false ∈ W →
    ∃ θ : Fin W.length → Fin 3 → ℝ, (∀ j a, 0 < θ j a) ∧
      (∀ j, θ j 0 + θ j 1 + θ j 2 = Real.pi) ∧
      (∀ (i : Fin W.length) (a : Fin 2),
        ∑ᶠ q : ℤ, ∑ j : Fin W.length,
          layerAngle (wordMat W ^ q * wordMat (W.take j.val)) (W.get j) (θ j)
            ((wordMat (W.take i.val)).1.mulVec (Pi.single a 1)) = 2 * Real.pi) ∧
      HasHypVolume (MappingTorus (wordMat W))
        (∑ j, (hypVol (idealTet (θ j 1) (θ j 2))).toReal)

/-- Guéritaud's Theorem 1.1: if `A ∈ SL(2, ℤ)` has two distinct real eigenvalues, that is, if
`|trace A| > 2`, then the once-punctured torus bundle `M_A` is hyperbolic. -/
def GueritaudHyperbolicity : Prop :=
  ∀ A : Matrix.SpecialLinearGroup (Fin 2) ℤ, 2 < |A.1.trace| → IsHyperbolic (MappingTorus A)

/-- Futer's Theorem B.1: for `φ = R^{a₁} L^{b₁} ⋯ R^{aₙ} L^{bₙ}` with `n ≥ 1` and all `aᵢ, bᵢ ≥ 1`,
the volume of `M_φ` is at least `2 n v_tet` and less than `2 n v_oct`. -/
def FuterVolumeBounds : Prop :=
  ∀ (n : ℕ) (a b : Fin n → ℕ), 1 ≤ n → (∀ i, 1 ≤ a i ∧ 1 ≤ b i) →
    ∀ v : ℝ, HasHypVolume (MappingTorus (List.ofFn fun i => matR ^ a i * matL ^ b i).prod) v →
      2 * n * vTet ≤ v ∧ v < 2 * n * vOct

/-- Theorem 5.2 of Futer, Kalfagianni and Purcell: for a 3-braid `w`, the complement of the closed
braid together with its axis is hyperbolic if and only if `w` is generic. -/
def FKPBraidAndAxis : Prop :=
  ∀ w : BraidWord 3,
    IsHyperbolic (Compl (closedBraid w ∪ braidAxis)) ↔ IsGeneric (braidOf w)

/-- Theorem 5.5 of Futer, Kalfagianni and Purcell: the closure of a 3-braid `w` is a hyperbolic link
if and only if `w` is generic and not conjugate to `s₁^p s₂^q` for any integers `p, q`. -/
def FKPClosedThreeBraid : Prop :=
  ∀ w : BraidWord 3, IsHyperbolic (Compl (closedBraid w)) ↔
    IsGeneric (braidOf w) ∧ ¬∃ p q : ℤ, IsConj (braidOf w) (s1 ^ p * s2 ^ q)

/-- The volume bounds in Theorem 5.6 of Futer, Kalfagianni and Purcell. Let the 3-braid `w` be
conjugate to `D^m s₁^{p₁} s₂^{-q₁} ⋯ s₁^{p_k} s₂^{-q_k}` with `m ∈ ℤ`, `k ≥ 1` and all
`pᵢ, qᵢ ≥ 1`, and not conjugate to `s₁^a s₂^b` for any integers `a, b`. Then the closure of `w` is a
hyperbolic link, and its volume lies strictly between `4 k v_tet - 276.6` and `4 k v_oct`. -/
def FKPThreeBraidVolume : Prop :=
  ∀ (w : BraidWord 3) (m : ℤ) (k : ℕ) (p q : Fin k → ℕ), 1 ≤ k → (∀ i, 1 ≤ p i ∧ 1 ≤ q i) →
    IsConj (braidOf w) (fullTwist ^ m * altBraid p q) →
    (¬∃ a b : ℤ, IsConj (braidOf w) (s1 ^ a * s2 ^ b)) →
    ∃ v : ℝ, HasHypVolume (Compl (closedBraid w)) v ∧
      4 * k * vTet - 276.6 < v ∧ v < 4 * k * vOct

/-- `C` is the union of `k ≥ 1` disjoint circles in the space `N`, and `h` gives disjoint open
tubular neighbourhoods of them, each a product of the open unit disc and a circle. If `N` is a
3-manifold, then `N` is obtained from the complement of `C` by Dehn filling: the `i`-th cusp is
filled along the slope that bounds a disc in the `i`-th tube. -/
def IsTubular {N : Type} [TopologicalSpace N] (C : Set N) (k : ℕ)
    (h : Fin k → Metric.ball (0 : ℂ) 1 × Circle → N) : Prop :=
  1 ≤ k ∧ (∀ i, Topology.IsOpenEmbedding (h i)) ∧
    (∀ i j, i ≠ j → Disjoint (Set.range (h i)) (Set.range (h j))) ∧
    C = {x | ∃ i p, (p.1 : ℂ) = 0 ∧ h i p = x}

/-- Theorem 6.5.6 of Thurston's Princeton notes of 1980, *The Geometry and Topology of
Three-Manifolds* (page 138 of the electronic version 1.1 of March 2002): if a complete hyperbolic
3-manifold is obtained from another one, of finite volume, by replacing at least one cusp by a solid
torus, that is, by Dehn filling, then its volume is strictly smaller. Here `N` is the result, and
the manifold that is filled is the complement of the cores `C` of the filling. -/
def ThurstonVolumeDecrease : Prop :=
  ∀ (N : Type) [TopologicalSpace N] [T2Space N] (C : Set N) (k : ℕ)
    (h : Fin k → Metric.ball (0 : ℂ) 1 × Circle → N), IsTubular C k h →
    ∀ v w : ℝ, HasHypVolume N v → HasHypVolume {x : N // x ∉ C} w → v < w

/-- The plane without the integer points, `ℝ² - ℤ²`. Its quotient by the maps `x ↦ ± x + 2 n` with
`n ∈ ℤ²` is the sphere without four points. -/
abbrev PuncturedPlane : Type := {x : Fin 2 → ℝ // ¬∃ n : Fin 2 → ℤ, ∀ i, x i = n i}

/-- The function `F` satisfies the two identities `F (x + 2 n) = F x + 2 B n` for all `n ∈ ℤ²`, and
`F (-x) = - F x`. If `F` is a homeomorphism, then these identities say that it is a lift of a
homeomorphism of the four-punctured sphere `(ℝ² - ℤ²) / (x ~ ± x + 2 n)` that acts on slopes by the
matrix `B` and fixes the puncture below `0`. -/
def IsPillowLift (F : PuncturedPlane → PuncturedPlane) (B : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    Prop :=
  (∀ (x y : PuncturedPlane) (n : Fin 2 → ℤ), (∀ i, y.1 i = x.1 i + 2 * n i) →
    ∀ i, (F y).1 i = (F x).1 i + 2 * ∑ j, (B.1 i j : ℝ) * n j) ∧
  ∀ x y : PuncturedPlane, (∀ i, y.1 i = -x.1 i) → ∀ i, (F y).1 i = -(F x).1 i

/-- The injectivity in Proposition 2.7 of Farb and Margalit, `Mod(S₀,₄) ≅ PSL(2, ℤ) ⋉ (ℤ/2 × ℤ/2)`:
a homeomorphism of the four-punctured sphere that fixes the puncture below `0` and acts on slopes
by `B` is isotopic to the linear map `B`. The homeomorphisms and the isotopy are given by their
lifts to the cover `ℝ² - ℤ²`, which satisfy `IsPillowLift`. -/
def FarbMargalitFourPunctures : Prop :=
  ∀ (F : PuncturedPlane ≃ₜ PuncturedPlane) (B : Matrix.SpecialLinearGroup (Fin 2) ℤ),
    IsPillowLift F B →
    ∃ H : unitInterval → PuncturedPlane ≃ₜ PuncturedPlane,
      Continuous (fun p : unitInterval × PuncturedPlane => H p.1 p.2) ∧
      Continuous (fun p : unitInterval × PuncturedPlane => (H p.1).symm p.2) ∧
      (∀ s, IsPillowLift (H s) B) ∧ H 0 = F ∧
      ∀ (x : PuncturedPlane) (i : Fin 2), (H 1 x).1 i = ∑ j, (B.1 i j : ℝ) * x.1 j

/-! ## 6. The theorems -/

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
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

end StableKnotVolume
