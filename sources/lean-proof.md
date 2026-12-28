# The Lean proof beside the written proof

This file compares the Lean proof with `proof.md`, section by section. The names are those of the namespace
`StableKnotVolume`, and the module that holds a theorem is given in brackets. "Proved" means that the Lean
theorem has the content of the written statement. "Replaced" means that Lean proves something else that does the
same work, and the text says what. "Hypothesis" means a published theorem that the compared theorems assume. A Lean
theorem that uses a hypothesis has it among its arguments.

The compared theorems are `punctured_torus_bundle_volume_le` for (A), `kin_kojima_takasawa_punctured_torus` for
the first equality of the conjecture in Part V, and `entropy_volume_and_three_braid_determinant` for the
constants and (A) to (D). These three are in `Main`. Five more compared theorems are in `Corollaries`. The last
section describes them.

The Lean proof follows the written one for (A) and (B), with changes in single steps. It differs in two places:

- **(C) and the volume in (D).** The written proof uses Theorem F on long Dehn fillings, through Lemma 14. The
  Lean proof uses the hypothesis `FKPThreeBraidVolume`, a volume bound for closed 3-braids of Futer, Kalfagianni
  and Purcell. Theorem F is not used.
- **The 5-braids of (D).** The written proof uses powers of a commutator with a pseudo-Anosov monodromy. The Lean
  proof uses the braids `((s₂ s₃ s₂)⁴ s₁⁻¹ s₄⁻¹)^N` and a double cover. Theorems T and P are not used.

## Part I: the bound (A)

| Written proof | Lean theorem | Relation |
|---|---|---|
| Section 1, Milnor's formula | `MilnorIdealVolume` | Hypothesis, for the tetrahedron in the upper half-space with one vertex at infinity. |
| `v_tet = 3 Lob(π/3)` | `vTet_eq_three_lob` [`Lobachevsky`] | Proved. It is used in the proof of `tetBound_one`. |
| Lemma 1: `V` is concave | `lob_tangent` [`Lobachevsky`] | Replaced by the consequence that is used: the sum of three values of `Lob` lies below its tangent plane at every interior point of the simplex. The proof uses the same quadratic form. |
| Section 2, the function `F` | `tetBound` [`Common`] | The supremum of `G` over positive angles with sum `π`, in place of the maximum over the closed simplex. |
| Lemma 2 (F0) | `tetBound_mono`, `tetBound_swap` [`Lobachevsky`] | Monotonicity and the symmetry in the first two arguments are proved. The scaling rule is not stated as a theorem. |
| Lemma 2 (F1) | `tetBound_one` [`Lobachevsky`] | Replaced: only the value `F(1, 1, 1) = v_tet` is proved. The maximiser for a general triangle is not needed. |
| Lemma 2 (F2) | `tetBound_flat` [`Lobachevsky`] | Proved. |
| Lemma 2 (F3) | `energy_le` [`Lobachevsky`] | Proved, for every number `k` that is at least the three numbers `log A_i - log (2 sin th_i)`, at interior points of the simplex. The bound carries over to `F` by `tetBound_le`. The window certificate uses `lob_tangent` directly. |
| Lemma 3: edge weights bound the volume | `exists_volume_eq_energy` [`Layers`], `energy_le_tetBound` [`Lobachevsky`] | Replaced: the first theorem is an equality for the layered triangulation of a word that contains both `L` and `R`, not for a general triangulation. Its hypotheses are `MilnorIdealVolume` and `GueritaudTriangulation`. For positive edge weights whose period is the length of the word, it writes the volume as a sum of energies minus `2π` times the sum of the logarithms of the weights. The second bounds each energy by `F`. |
| Theorem G (G1) | `exists_isConj_wordMat` [`Words`] | Existence of the word is proved, for trace at least 3. Its uniqueness is not proved and not needed. |
| Theorem G (G2), (G3) | `GueritaudTriangulation` | Hypothesis, for a word that contains both letters. It states what the proof uses: positive angles that satisfy the angle equations, and that the bundle is hyperbolic with the sum of the volumes of the tetrahedra as its volume. It does not state how the tetrahedra are glued. |
| Theorem G (G4) | `GueritaudHyperbolicity` | Hypothesis. |
| Lemma 4 and formula (4.1) | `weighted_angle_sum`, `edgeVec_inj` [`Layers`], `IsSyllables.kept_eq`, `IsSyllables.removed_eq`, `IsSyllables.removed_start`, `IsSyllables.sum_eq` [`Syllables`] | Proved in another form. The edges are numbered by the letters of the word. For each layer the theorems name the edge that the exchange keeps and the edge that it removes, and split a sum over the layers into the syllables. |
| Lemma 5 | `IsSyllables.exists_tails` [`Syllables`] | Replaced: Lean proves that there are numbers `b_i > 0` with `b_i = a_i b_{i+1} + b_{i+2}` and `b_i = λ b_{i+n}`. The quotients `b_i / b_{i+1}` play the part of the continued fractions `t_i`. |
| Lemma 6 | `sum_log_ratio` [`Syllables`] | Proved in logarithmic form, with `t_i = b_i / b_{i+1}`. |
| Lemma 7 | `window_bound` [`CertWindow`] | Replaced: the window inequality holds for every syllable length `a` of the class and every admissible `t`. The proof uses (b). In place of (a), it proves for each window a lower bound that does not depend on `t`, by checking an inequality that is affine in `1/t` at both ends of the interval of `1/t`. The case (c) is treated inside `wordMat_volume` [`WordVolume`]. |
| Lemma 8 | `longWeight`, `wordMat_volume` [`WordVolume`] | Proved inside `WordVolume`, for `a ≥ 4` as in the written proof, by private lemmas. |
| Proposition 9 | `window_bound` [`CertWindow`] | Replaced: `window_bound` says that some valid weight table and some potential satisfy the inequality, with the same `δ = 1/200` and for the same 46655 windows. The table and the potential of its proof are constructed in Lean, as described below. They are not the rational numbers of `proof.md`. The kernel checks them. |
| Theorem 10 | `wordMat_volume` [`WordVolume`] | Replaced: the gain is the constant 1/100 in place of `N'/200`. For a word that contains both letters, either the volume is at most `c₀ log λ(A) - 1/100`, or it is at most `c₀ log λ(A)` and the matrix is conjugate to `(L R)^k` for some `k ≥ 1`. |
| Lemma 11 | `three_le_trace_wordMat` [`Words`], `stretch_spec` [`Stretch`] | Proved. The second theorem holds for every matrix whose trace has absolute value at least 3, and gives `λ(A) > 1`, and that `λ(A) + 1/λ(A)` is the absolute value of the trace. |
| Section 8, sign | `volume_neg` [`TorusCovers`] | Proved with the hypothesis `MostowPrasadRigidity`, by a common cover of `M_A` and `M_{-A}` with two sheets, as in the written proof. |
| Section 8, inequality and strictness | `exists_volume_of_three_le_trace`, `exists_volume` [`PartA`] | Proved. |
| Section 8, equality | `volume_LR_pow` [`PartA`] | Replaced: the volume of the bundle of `(L R)^k` is `2 k v_tet` because the bound just proved and the lower bound in Futer's Theorem B.1 agree. The written proof glues regular ideal tetrahedra. Futer's theorem is the hypothesis `FuterVolumeBounds`. |
| Section 8, `GL(2, ℤ)` | `mappingTorus_homeomorph_of_conj` [`TorusBundle`], `trace_eq_of_gl` [`PartA`] | Replaced: matrices that are conjugate in `GL(2, ℤ)` have homeomorphic bundles, and the same trace. That conjugacy in `GL(2, ℤ)` to a power of `L R` gives conjugacy in `SL(2, ℤ)` is not proved separately. |
| Section 8, the last sentence of (A) | `trace_eq_of_homeomorph`, `stretch_eq_of_homeomorph` [`TraceInvariant`], `volume_eq_of_homeomorph` [`PartA`] | Replaced: if neither trace is 2 and the bundles are homeomorphic, then the traces are equal. The written proof compares the torsion of the first homology, which leaves two possible traces, and excludes one by the inequality. |

**Uniqueness of the volume.** Section 0 says that the hyperbolic metric is unique. Lean derives from the
hypothesis `MostowPrasadRigidity` that the volume is unique (`HasHypVolume.unique` [`HypVolume`]). That a
connected cover with `d` sheets has `d` times the volume is `HasHypVolume.of_covering` [`Covers`]. The written proof uses this fact without a proof.

**The invariance of the trace.** Let `T` be the once-punctured torus. A continuous map from `T × ℝ` to the circle is the sum of a unique
character `(x, t) ↦ v₀ x₀ + v₁ x₁` with `v ∈ ℤ²` and a map that lifts to `ℝ` [`CircleMaps`].
So a continuous map of `T × ℝ` to itself has an integer matrix. A homeomorphism from `M_A` to `M_B` lifts to `T × ℝ` if neither trace is 2 [`BundleClasses`], and its matrix
`P` has a nonzero determinant and satisfies `P A = B P` or `P A = B⁻¹ P`. In both cases the traces are equal.

**The window certificate.** `proof.md` checks Proposition 9 by a program in rounded integer arithmetic. The Lean
package contains its own checker and its proof of correctness.

- *Tables.* `CertWeightData` holds the logarithms of the edge weights as multiples of `10^(-7)`, rounded from the
  table of `proof.md`, and `CertPotentialData` the potential as
  multiples of `π 10^(-7)`. The weights in Lean are the exponentials of these numbers. So
  they are positive, and the products of weights become sums.
- *Values of functions.* `LobachevskySeries` bounds `log (2 sin x)` by `log (2 x)` minus polynomials, and
  `Lob x + x log (2 sin x)` by polynomials, on `(0, π/2]`.
  `CertGrid` proves from them the entries of two tables at the points `π n / 256`, and `CertLog` those of
  a table of logarithms of the positive integers below 900. Between the points the checker interpolates linearly. For
  the logarithm this is a lower bound because the logarithm is concave. For the other two tables it averages the tangent
  inequality at three neighbouring points of the grid.
- *Terms.* `CertCheck` defines the tests. `CertTerm` proves that a successful test of a term bounds `F`, by (F2) or
  by this averaged inequality, which takes the place of (F3). `CertFanData`, `CertFanDataR`, `CertHingeData` and
  `CertHingeDataR` contain the bounds and the points of the simplex. `CertVolume` adds up the terms of a window, and
  `CertEntropy` bounds its entropy term from below.
- *Windows.* `CertRun` evaluates all tests with `decide +kernel`. `CertWindow` proves `window_bound` from them.

## Part II: the bound (B)

| Written proof | Lean theorem | Relation |
|---|---|---|
| Theorem S, normal form of 3-braids | — | Not used. That a braid with a hyperbolic closure is generic is part of the hypothesis `FKPClosedThreeBraid`. |
| Theorem H | `FKPBraidAndAxis`, `FKPClosedThreeBraid` | Two hypotheses, Theorems 5.2 and 5.5 of Futer, Kalfagianni and Purcell. |
| Theorem V | `ThurstonVolumeDecrease` | Hypothesis. |
| Theorem V applied to the axis | `volume_lt_axisComplement` [`AxisTube`] | Proved from the hypothesis, by an explicit tube around the axis: if a closed braid on any number of strands is hyperbolic with and without its axis, then filling the axis decreases the volume. |
| Theorem Bu and formula (9.1) | `linkDet_three` [`Determinant`] | Replaced: for a closed 3-braid with the matrix `M` the determinant is the absolute value of `2 - trace M`. This is proved from Alexander's matrix of the diagram, evaluated at `-1`. The Burau representation for `n` strands is not used. |
| Lemma 12, the monodromy | `axisComplement_homeomorph` [`AxisComplement`] | Proved for every nonempty word on three strands, with the hypothesis `FarbMargalitFourPunctures`: the complement of the closed braid and its axis is homeomorphic to a bundle of four-punctured spheres whose matrix is conjugate in `GL(2, ℤ)` to the matrix of the braid. |
| Lemma 12, the covers | `volume_pillowBundle` [`TorusCovers`] | Proved with the hypothesis `MostowPrasadRigidity`: if both are hyperbolic, the bundle of four-punctured spheres of a matrix `B` has twice the volume of `M_B`. |
| Lemma 12, the statement | `closedBraid_volume_lt` [`PartB`] | Replaced: the theorem states only the consequence (10.1), for a braid `w` with a hyperbolic closure. Its proof uses `volume_axisComplement` [`PartB`], by which the volume of the complement of the closed braid and its axis is `2 vol M_B` for the matrix `B` of `axisComplement_homeomorph`. The positive matrix `A` of the lemma does not occur. The proof uses the absolute value of the trace of `B`. |
| Lemma 13 | `linkDet_three` [`Determinant`], `exists_trace_of_isConj` [`PartB`] | Replaced: the trace of the matrix of the braid is `(-1)^m T` with an integer `T ≥ 3`, and the determinant is the absolute value of 2 minus the trace. That `T` is `λ(A) + 1/λ(A)` is not stated. The proof of `closedBraid_bounds` [`PartB`] uses a number `l > 1` for which `l + 1/l` is the absolute value of the trace. |
| Section 10, formula (10.1) | `closedBraid_volume_lt` [`PartB`] | Proved between its two ends: if the closure is hyperbolic of volume `v`, then `v < 2 c₀ log l` for a number `l > 1` for which `l + 1/l` is the absolute value of the trace of the matrix of the braid. The proof uses `volume_axisComplement` [`PartB`] for the middle equality of (10.1), with `B` in place of `A`. |
| Section 10, the two cases | `arsinh_sqrt_half`, `arcosh_sqrt_half`, `closedBraid_bounds` [`PartB`] | Proved. |

**The monodromy in Lemma 12.** The written proof lifts half twists to Dehn twists of a double cover. The Lean
proof uses an explicit map from the plane onto the sphere that identifies `p` with `± p + 2 n` for `n ∈ ℤ²`
[`PillowMap`, `PillowCover`]. It sends the integer points to `-1`, `1`, `3` and `∞`. Each half twist is an
explicit path of homeomorphisms of the plane and has an explicit lift [`HalfTwist`, `MirrorLift`]. The first
one acts on the translations by `R` and the second by `L⁻¹`. The paths of the letters are glued to one path that
follows the closed braid [`GluedPath`, `BraidTrivialization`]. So the complement of the closed braid and its
axis is the mapping torus of the last homeomorphism [`BraidCover`]. Proposition 2.7 of Farb and Margalit
gives an isotopy from its lift to a linear map, and the isotopy gives a homeomorphism of the mapping tori
[`PillowIsotopy`].

## Part III: the constant is best possible (C)

| Written proof | Lean theorem | Relation |
|---|---|---|
| Theorem F, long Dehn fillings | — | Not used. |
| Lemma 14 | `volume_gt_of_isConj` [`PartC`], `not_isConj_pow` [`BraidAlgebra`] | Replaced: for `a, b ≥ 1` and `n ≥ 2` the closure of `(s₁^a s₂^{-b})^n` is hyperbolic with volume greater than `4 n v_tet - 276.6`. This follows from `FKPThreeBraidVolume`, once `(s₁^a s₂^{-b})^n` is not conjugate to any `s₁^p s₂^q`. Lean proves this by comparing traces and the products of the entries off the diagonal. |
| Section 12, the determinant of `Wₙ` | `linkDet_weave`, `arsinh_weave` [`PartC`] | Proved for `n ≥ 1`. |
| Section 12, `vol M_{s₁ s₂⁻¹} = 4 v_tet` | — | Not used. |
| Section 12, the limit | `eventually_isHyperbolic_weave`, `tendsto_volume_weave` [`PartC`] | Proved. The upper bound comes from (B), the lower one from `eventually_volume_gt`. |
| Section 12, best possible | `c0_le_of_bound` [`PartC`] | Proved, by the lower bound for `vol Wₙ` divided by `n`. |

## Part IV: closed 5-braids (D)

| Written proof | Lean theorem | Relation |
|---|---|---|
| Section 13, the braid `b` and its determinant | `linkDet_five` [`FiveBraidDeterminant`] | Replaced: the closure of `((s₂ s₃ s₂)⁴ s₁⁻¹ s₄⁻¹)^N` has determinant 0 for every `N`. A colouring of the diagram by integers that is not constant lies in the kernel of the matrix. |
| Section 14, Theorems T and P, the curves, `M_b` is hyperbolic | `isQuotientCoveringMap_cover` [`FiveCover`], `fiveWord_volume` [`FiveVolume`] | Replaced: for `N ≥ 1` the complement of this closure is a double cover of the complement of the closure of `(s₁⁸ s₂⁻¹)^N`. If the second has the volume `v`, the first has the volume `2 v`. |
| Section 14, the links `K_N` | `exists_five_braids` [`PartC`] | Replaced: the family above, from a certain `N` on, with volume at least `8 N v_tet - 553.2`. The explicit statement for all `N ≥ 2` is `five_braid_volume_gt` [`Corollaries`]. |
| Section 14, no function `f` | `entropy_volume_and_three_braid_determinant` [`Main`] | Proved, as in the written proof. |

**The double cover.** The map `(z, u) ↦ (z², |u| u)`, projected back to the 3-sphere, doubles the angle around the
circle `z = 0`. Take three strands, of which
one rests at `0` while the other two move and never meet `0`. The preimage consists of the resting strand and
two strands over each of the others, five in all. For `N ≥ 1` the word
`(s₁⁸ s₂⁻¹)^N` describes such a motion of three strands, and `((s₂ s₃ s₂)⁴ s₁⁻¹ s₄⁻¹)^N` its preimage. `Motions`,
`MotionInvariance`, `FiveWords` and `FiveMotions` prove this for the closed braids of `Defs`, by deformations of
the moving points.

## Part V

The first equality of the conjecture of Kin, Kojima and Takasawa is
`kin_kojima_takasawa_punctured_torus` [`Main`]. The second one, for the disc with three punctures, is
proved for braids and their matrices by `kin_kojima_takasawa_punctured_disc` [`Corollaries`]. That these matrices
give the entropy of the pseudo-Anosov classes is classical and not formalized. The numerical tests of Section 16 are not used.

## Five further theorems

These results of the companion paper go beyond the claims (A) to (D). Their theorems are in `Corollaries`.

- `punctured_torus_bundle_volume_gap`. If some run of the word is longer than one letter, it lies in at least two
  of the windows of a period, because a period has at least two runs. Each of these windows gives `1/200`. So
  `wordMat_volume` [`WordVolume`] has the gap `1/100`, and `exists_volume` [`PartA`] carries it to every matrix.
- `kin_kojima_takasawa_punctured_disc`. Let the complement of a closed 3-braid and its axis be hyperbolic. Then
  the braid is generic by `FKPBraidAndAxis`. So `volume_axisComplement` [`PartB`], with its hypotheses
  `MostowPrasadRigidity`, `GueritaudHyperbolicity` and `FarbMargalitFourPunctures`, says that the volume of
  this complement is twice the volume of a once-punctured torus bundle. The bound of
  part (A) for this bundle gives the inequality. For `s₁ s₂⁻¹` the bundle is that of `L R`.
- `three_braid_volume_lt_two_pi_log_det`. With `d = det K ≥ 3`, `arsinh_sqrt_half_le` gives
  `2 arsinh (√d / 2) ≤ log d + log (8/5)`, and `log (8/5) ≤ (4/9) log 3`. The bounds for `c₀` in `Constants` and
  `π > 3.14` give the rest. The braid `(s₁ s₂⁻¹)²` is generic and, by `not_isConj_pow`
  [`BraidAlgebra`], not conjugate to any `s₁^p s₂^q`, so its closure is hyperbolic by `FKPClosedThreeBraid`. Its
  matrix has trace `7`, so the determinant is `5` by `linkDet_three` [`Determinant`].
- `power_braid_volume_gt` is `volume_gt_of_isConj` [`PartC`], stated for the volume.
- `five_braid_volume_gt` puts together `fiveWord_volume` [`FiveVolume`], `linkDet_five` [`FiveBraidDeterminant`],
  `volume_gt_of_isConj` [`PartC`] and the double cover `exists_doubleCover`.
