# Formalization status (`EntropyBoundsVolumePuncturedTorusBundles`)

**Compared theorems proved: 8 of 8. External hypotheses: 10 published theorems, 5 of them for part (A).**

The eight compared theorems of `Challenge.lean` are proved in Lean under the hypotheses that they state. Each
hypothesis is one published theorem that Mathlib lacks, written out as a proposition in Section 5 of
`Challenge.lean`. No step of the package's own proof is a hypothesis, no computation is left outside the kernel,
and `native_decide` is not used.

The transcript `axioms.out` records 548 queries from `Verify.lean`, covering 460 library results
and 88 results in `Sanity.lean`. The only axioms reported are `propext`, `Classical.choice` and
`Quot.sound`. The queries include all eight compared theorems. They omit generated declarations
such as `Aff.ext` and `Aff.ext_iff`.

| # | Compared theorem | Status | Hypotheses |
|---|---|---|---|
| 1 | `punctured_torus_bundle_volume_le` | proved under its hypotheses | the first five below |
| 2 | `kin_kojima_takasawa_punctured_torus` | proved under its hypotheses | the first five below |
| 3 | `entropy_volume_and_three_braid_determinant` | proved under its hypotheses | all ten below |
| 4 | `punctured_torus_bundle_volume_gap` | proved under its hypotheses | the first five below |
| 5 | `kin_kojima_takasawa_punctured_disc` | proved under its hypotheses | the first six below and the tenth |
| 6 | `three_braid_volume_lt_two_pi_log_det` | proved under its hypotheses | all below but the ninth |
| 7 | `power_braid_volume_gt` | proved under its hypotheses | the first and the ninth below |
| 8 | `five_braid_volume_gt` | proved under its hypotheses | the first and the ninth below |

Rows 2 and 5 are the two equalities of Conjecture 5.4 of Eiko Kin, Sadayoshi Kojima and Mitsuhiko Takasawa,
*Entropy vs volume for pseudo-Anosov maps*, arXiv:0812.2941v1. Row 2 is the one for the once-punctured torus. Their
Proposition 5.3 has its case of block length one, for the monodromies `L^a R^b` with `a, b ≥ 1`. Row 5 is the one
for the disc with three punctures, in terms of braids and their matrices, with the limits given at the end of this
file. The conjecture is not a hypothesis of any theorem here.

## The external hypotheses

| # | Name | Published theorem | Used for |
|---|---|---|---|
| 1 | `MostowPrasadRigidity` | Mostow-Prasad rigidity in dimension 3 (Prasad, 1973) | the volume of a hyperbolic 3-manifold is unique |
| 2 | `MilnorIdealVolume` | Milnor, 1982: the volume of an ideal tetrahedron | the volume of a bundle as a sum over tetrahedra |
| 3 | `GueritaudTriangulation` | Guéritaud, 2006, Sections 3 and 4 and the proof of Theorem 1.1: the layered triangulation with its angles | the same |
| 4 | `GueritaudHyperbolicity` | Guéritaud, 2006, Theorem 1.1 | the bundles of matrices of trace at most -3 |
| 5 | `FuterVolumeBounds` | Futer's appendix to Guéritaud, 2006, Theorem B.1 | the volume of the bundle of `(L R)^k` |
| 6 | `FKPBraidAndAxis` | Futer, Kalfagianni and Purcell, 2010, Theorem 5.2 | the complement of a closed 3-braid and its axis is hyperbolic exactly when the braid is generic |
| 7 | `FKPClosedThreeBraid` | Futer, Kalfagianni and Purcell, 2010, Theorem 5.5 | which closed 3-braids are hyperbolic |
| 8 | `ThurstonVolumeDecrease` | Thurston's lecture notes, 1980, Theorem 6.5.6 | filling the axis decreases the volume when both complements are hyperbolic |
| 9 | `FKPThreeBraidVolume` | Futer, Kalfagianni and Purcell, 2010, Theorem 5.6 | parts (C) and (D): hyperbolicity and large volume |
| 10 | `FarbMargalitFourPunctures` | Farb and Margalit, 2012, Proposition 2.7, the injectivity | the complement of a closed 3-braid and its axis as a bundle of four-punctured spheres |

A proof of these theorems in Lean would need hyperbolic geometry in dimension 3 that Mathlib does not contain:
rigidity, ideal triangulations, Dehn filling and mapping class groups.

## What Mathlib does not have, and how the proof does without it

- **Hyperbolic volume.** The package builds the volume of `H³ / Γ` from the upper half-space. It proves that
  isometries preserve the volume, and that a connected cover with `d` sheets has `d` times the volume.
- **The finite computation.** The volume bound rests on one inequality for each of the `6⁶ - 1` windows of six run
  lengths. The kernel checks them in integer arithmetic, with proved bounds for logarithms and for the Lobachevsky
  function.
- **Homology of the bundles.** The package shows that homeomorphic bundles `M_A` and `M_B` with traces
  different from 2 have the same trace. It works with continuous maps to the
  circle and does not use homology groups.
- **Pseudo-Anosov maps.** The 5-braids of part (D) are treated by a double cover of closed 3-braids.

## Limits of the statements

- The bundles are those with `|trace A| ≥ 3`. Nothing is said about the others.
- `kin_kojima_takasawa_punctured_disc` runs over the 3-braids whose mapping torus is hyperbolic, and writes the
  entropy as the logarithm of the stretch factor of a matrix. That these braids are the pseudo-Anosov mapping
  classes of the disc with three punctures, and that this number is their entropy, is classical and not proved here.
- Part (C) says that `Wₙ` is hyperbolic for all large `n`. That `n ≥ 2` is enough is `power_braid_volume_gt`.
