# Entropy bounds volume of punctured torus bundles (Lean 4)

> **Disclosure:** Generated and checked by AI systems. No human mathematician has yet refereed the proof.

A matrix `A` in `SL(2, ℤ)` acts on the once-punctured torus, and gluing the two ends of a thickened
punctured torus by `A` gives a 3-manifold `M_A`. If `|trace A| ≥ 3`, this manifold is hyperbolic and the
gluing map has the topological entropy `log λ(A) > 0`. This package proves the sharp bound
`vol M_A ≤ c₀ log λ(A)` with `c₀ = 2.1091…`, together with its equality case. That is the first equality of
Conjecture 5.4 of Kin, Kojima and Takasawa. For the three-punctured disc, the minimum of the logarithm
of the braid matrix stretch factor divided by the volume of the hyperbolic complement of the closed
3-braid and its axis is `1 / (2 c₀)`. The classical identification with entropy lies outside Lean.
For hyperbolic closed 3-braids the package gives a sharp bound of the volume
by the determinant, and for hyperbolic closed 5-braids it shows that no such bound exists. The theorems assume
published results that Mathlib lacks, each as an explicit hypothesis: five for the bundles and ten for the full
statement.

## Definitions

- `L = [[1, 0], [1, 1]]`, `R = [[1, 1], [0, 1]]`, and `g = (1 + √5) / 2`.
- `v_tet` is the volume of the regular ideal tetrahedron, and `c₀ = v_tet / log g`.
- `λ(A)` is the largest absolute value of a real eigenvalue of `A`.
- `M_A` is the mapping torus of the once-punctured torus with the gluing `(x, 1) ~ (A x, 0)`.
- A space is **hyperbolic of volume `v`** if it is homeomorphic to `H³ / Γ` for a group `Γ` of isometries that
  acts freely and properly discontinuously and has a fundamental domain of finite volume `v`. By Mostow-Prasad
  rigidity `v` depends only on the space.
- A closed braid is given by a word in the generators `s₁, …, s_{n-1}` of the braid group and their inverses. It
  is a subset of the 3-sphere. Its volume is the volume of its complement.
- `det K = |Δ_K(-1)|`, where `Δ_K` is the Alexander polynomial, computed from the diagram of the closed braid.
- `D = (s₁ s₂)³` is the full twist on three strands, and `Wₙ` is the closure of `(s₁ s₂⁻¹)ⁿ`.

## The eight compared theorems

1. `punctured_torus_bundle_volume_le`. Assume Mostow-Prasad rigidity, Milnor's volume formula, Guéritaud's two
   theorems and Futer's volume bounds. Let `|trace A| ≥ 3`. Then `M_A` and `M_{-A}` are hyperbolic, `λ(A) > 1`
   and `vol M_A ≤ c₀ log λ(A)`. Each of the following is equivalent to equality.
   - `A` is conjugate in `GL(2, ℤ)` to `(L R)^k` or `-(L R)^k` for some `k ≥ 1`.
   - `M_A` or `M_{-A}` is homeomorphic to the mapping torus of `(L R)^k` for some `k ≥ 1`, by a homeomorphism
     that maps each fibre to the fibre over the same point of the circle.
   - `M_A` or `M_{-A}` is homeomorphic to the mapping torus of `(L R)^k` for some `k ≥ 1`.

   The manifold `M_{L R}` is the figure-eight knot complement, and the mapping tori of its powers are its cyclic
   covers along the circle.
2. `kin_kojima_takasawa_punctured_torus`. Under the same five hypotheses, the quotients `log λ(A) / vol M_A`
   over all `A` with `|trace A| ≥ 3` have a least value. It is attained at `A = L R` and equals `1 / c₀`.
3. `entropy_volume_and_three_braid_determinant`. Assume the five theorems above and five more: Theorems 5.2,
   5.5 and 5.6 of Futer, Kalfagianni and Purcell, Thurston's theorem that Dehn filling decreases the volume, and
   the injectivity in Proposition 2.7 of Farb and Margalit. Then the following hold.
   - `1.01494 < v_tet < 1.01495`, `2.109135 < c₀ < 2.10914` and `4.2182 < 2 c₀ < 4.2183`, and `2 c₀ < 2 π`.
   - (A) The statement of the first theorem.
   - (B) Every hyperbolic closed 3-braid `K` has `vol K < 4 c₀ arsinh (√(det K) / 2)`. If the braid is conjugate
     to `D^m s₁^{p₁} s₂^{-q₁} ⋯ s₁^{p_k} s₂^{-q_k}` with `m` odd, `k ≥ 1` and all `pᵢ, qᵢ ≥ 1`, then
     `vol K < 4 c₀ arcosh (√(det K) / 2) < 2 c₀ log (det K)`.
   - (C) If `vol K < 4 c arsinh (√(det K) / 2)` holds for every hyperbolic closed 3-braid `K`, then `c ≥ c₀`. The
     link `Wₙ` is hyperbolic for all large `n`, and `vol Wₙ / log (det Wₙ)` tends to `2 c₀` along the `n` for
     which `Wₙ` is hyperbolic.
   - (D) There are hyperbolic closed 5-braids of determinant `0` whose volumes tend to infinity. So no function
     `f` satisfies `vol K ≤ f (det K)` for every hyperbolic closed 5-braid `K`.

4. `punctured_torus_bundle_volume_gap`. Under the five hypotheses of part (A), if `|trace A| ≥ 3` and `A` is
   conjugate in `GL(2, ℤ)` to neither `(L R)^k` nor `-(L R)^k` for any `k ≥ 1`, then
   `vol M_A ≤ c₀ log λ(A) - 1/100`.
5. `kin_kojima_takasawa_punctured_disc`. This states the second equality of Conjecture 5.4, for the disc with
   three punctures, in terms of braids and matrices. A 3-braid is a mapping class of this disc, and its mapping
   torus is the complement of the closed braid and its axis. Under seven hypotheses, the quotients of `log λ` by
   the volume of this complement over all 3-braids for which it is hyperbolic have a least value. Here `λ` is the
   stretch factor of the matrix of the braid. The least value is attained at `s₁ s₂⁻¹` and equals `1 / (2 c₀)`.
   By classical theorems these braids are the pseudo-Anosov ones, and `log λ` is their entropy. The package does
   not prove these two facts.
6. `three_braid_volume_lt_two_pi_log_det`. Under nine hypotheses, every hyperbolic closed 3-braid `K` with
   `det K ≥ 3` has `vol K < 2 π log (det K)`. The closure of `(s₁ s₂⁻¹)²` is such a link, with determinant `5`.
7. `power_braid_volume_gt`. Under two hypotheses, for `a, b ≥ 1` and `n ≥ 2` the closure of any word spelling
   a conjugate of `(s₁^a s₂^{-b})ⁿ` is hyperbolic with volume greater than `4 n v_tet - 276.6`.
8. `five_braid_volume_gt`. Under the same two hypotheses, for `N ≥ 2` let `K_N` be the closure of
   `((s₂ s₃ s₂)⁴ s₁⁻¹ s₄⁻¹)ᴺ` and `J_N` the closure of `(s₁⁸ s₂⁻¹)ᴺ`. Both are hyperbolic, the complement of `K_N`
   is a double cover of the complement of `J_N`, `det K_N = 0`, and `vol K_N = 2 vol J_N > 8 N v_tet - 553.2`.

## How the proof goes

A matrix of trace at least `3` is conjugate to a word in `L` and `R`. Guéritaud's layered triangulation cuts its
bundle into one ideal tetrahedron for each letter. The dihedral angles add up to `2 π` around each edge, so
positive weights on the edges can be inserted without changing the volume. Maximizing over the angles then
bounds the volume by an explicit function of the weights. The weights come from a finite table that looks at
the lengths of three consecutive runs of equal letters, and each run contributes a term that depends on six
consecutive runs.
The logarithm of `λ(A)` also splits into one term for each run. The bound follows from one inequality for each
of the `6⁶ - 1` windows of run lengths, where all lengths from `6` on form one class. The Lean kernel checks
these inequalities in exact integer arithmetic, with a gap of `1/200` in each. The remaining window has six runs
of length one. So equality is possible only if all runs have length one, and then the matrix is conjugate to a
power of `L R`. The matrices `A` and `-A` have the same `λ`, and their bundles have a common double cover.

For a hyperbolic closed 3-braid, the complement of the braid and its axis is a hyperbolic bundle of
four-punctured spheres. It has a double cover that is also a fourfold cover of a once-punctured torus bundle
`M_B`, so its volume is `2 vol M_B`. Both complements are hyperbolic, so filling the axis decreases the volume.
The determinant is `|2 - trace B|`. This gives (B). The links `Wₙ`
have `det Wₙ = (gⁿ - g⁻ⁿ)²`, and for all `n ≥ 2` their volume is greater than `4 n v_tet - 276.6`. This gives
(C). For (D), the closures of
`((s₂ s₃ s₂)⁴ s₁⁻¹ s₄⁻¹)ᴺ` have determinant `0`. For `N ≥ 1` their complements are double covers of the
complements of the closures of `(s₁⁸ s₂⁻¹)ᴺ`, whose volumes tend to infinity.

`sources/lean-proof.md` compares this proof with the written one, lemma by lemma.

## Layout

- `Challenge.lean`: the definitions and the eight statements. `Solution.lean`: the proofs of the same statements.
- `EntropyBoundsVolumePuncturedTorusBundles/`:
  - `Defs.lean`: the definitions, with the same text as in `Challenge.lean`. `Common.lean`: the definitions that
    several modules of the proof share.
  - `HypMeasure.lean`, `HypVolume.lean`, `Covers.lean`: isometries preserve the volume, rigidity makes it unique,
    and a connected cover with `d ≥ 1` sheets has `d` times the volume.
  - `Stretch.lean`, `Words.lean`: the number `λ(A)`, and words in `L` and `R`.
  - `Layers.lean`, `Syllables.lean`: the layered triangulation, its edges, and the runs of equal letters.
  - `Lobachevsky.lean`, `LobachevskySeries.lean`, `Constants.lean`: the maximum over the angles, values of the
    Lobachevsky function, and the bounds for `v_tet` and `c₀`.
  - `CertBase.lean`, `CertLog.lean`, `CertGrid.lean`, `CertCheck.lean`, `CertTerm.lean`, `CertVolume.lean`,
    `CertEntropy.lean`, `CertRun.lean`, `CertWindow.lean`, and the tables `CertLogData.lean`, `CertWeightData.lean`,
    `CertPotentialData.lean`, `CertFanData.lean`, `CertFanDataR.lean`, `CertHingeData.lean`,
    `CertHingeDataR.lean`: the checked inequality for each window.
  - `WordVolume.lean`: the volume bound for a word in `L` and `R`.
  - `CircleMaps.lean`, `BundleClasses.lean`, `TraceInvariant.lean`: homeomorphic bundles have the same
    trace if neither trace is `2`.
  - `TowerCovering.lean`, `AffineGroup.lean`, `TorusBundle.lean`, `TorusCovers.lean`: the common covers of the
    bundles.
  - `PartA.lean`: part (A).
  - `SlitMap.lean`, `PillowMap.lean`, `PillowCover.lean`, `SquareFold.lean`, `MirrorLift.lean`, `PunctureLift.lean`,
    `HalfTwist.lean`, `GluedPath.lean`, `BraidTrivialization.lean`, `BraidCover.lean`, `PillowIsotopy.lean`,
    `AxisComplement.lean`: the complement of a closed 3-braid and its axis as a bundle of four-punctured spheres.
  - `AxisTube.lean`: filling the axis decreases the volume if both complements are hyperbolic.
  - `BraidAlgebra.lean`, `Determinant.lean`: the matrix of a 3-braid, and the determinant of its closure.
  - `PartB.lean`: part (B).
  - `Motions.lean`, `MotionInvariance.lean`, `FiveWords.lean`, `FiveMotions.lean`, `FiveCover.lean`,
    `FiveVolume.lean`, `FiveBraidDeterminant.lean`: the closed 5-braids of part (D).
  - `PartC.lean`: parts (C) and (D). `Main.lean`: the first three compared theorems.
  - `Corollaries.lean`: the other five compared theorems.
  - `Sanity.lean`: examples for the hypotheses and tests of the definitions.
  - `Verify.lean`: the 548 axiom queries recorded in `axioms.out`.

The transcript `axioms.out` records 548 queries from `Verify.lean`, covering 460 library results
and 88 results in `Sanity.lean`. The only axioms reported are `propext`, `Classical.choice` and
`Quot.sound`. The queries include all eight compared theorems. They omit generated declarations
such as `Aff.ext` and `Aff.ext_iff`.

The comparator selects eight theorems and no definitions. The tests in `Sanity.lean` are local checks.
The library has no `sorry` and no `native_decide`. `Challenge.lean` has one `sorry` for each of the eight statements, as the comparison expects.

## Prior Work and Antecedents

- Eiko Kin, Sadayoshi Kojima, Mitsuhiko Takasawa, *[Entropy vs volume for pseudo-Anosov maps](https://arxiv.org/abs/0812.2941)*. Conjecture 5.4 and Proposition 5.3, arXiv:0812.2941v1. The theorem kin_kojima_takasawa_punctured_torus formalizes and proves the first equality of Conjecture 5.4. Part (A) also proves Proposition 5.3 again, which gives the bound for the monodromies L^a R^b with a, b ≥ 1. The theorem kin_kojima_takasawa_punctured_disc proves the second equality, for the disc with three punctures, in terms of braids and matrices. The package does not prove that the matrices give the entropy or which braids are pseudo-Anosov.
- François Guéritaud, David Futer, *[On canonical triangulations of once-punctured torus bundles and two-bridge link complements](https://doi.org/10.2140/gt.2006.10.1239)*. Proposition 2.1, Theorem 1.1, Sections 3 and 4, and Theorem B.1 in the appendix by Futer, Geometry & Topology 10 (2006) 1239-1284, arXiv:math/0406242. The written proof of part (A) invokes Guéritaud’s Proposition 2.1 for the positive-word reduction (G1 in Sections 4 and 8 of sources/proof.md). In Words.lean, exists_isConj_wordMat proves existence directly for trace at least 3 in SL(2, ℤ). The conjugate word in L and R contains both letters. This argument does not require uniqueness. The layered triangulation with its angles, hyperbolicity and Futer’s volume bounds remain three explicit hypotheses. Theorem B.1 also gives sharpness in part (A).
- David Futer, Efstratia Kalfagianni, Jessica S. Purcell, *[Cusp areas of Farey manifolds and applications to knot theory](https://doi.org/10.1093/imrn/rnq037)*. Theorems 5.1, 5.2, 5.5 and 5.6, Int. Math. Res. Not. 2010, no. 23, 4434-4497, arXiv:0808.2716. Three hypotheses of this package, Theorems 5.2, 5.5 and 5.6: hyperbolicity of a closed 3-braid with and without its axis, and volume bounds for closed 3-braids. The written proof in sources/proof.md also takes the normal form of 3-braids from Theorem 5.1. The Lean proof does not use that theorem: closedBraid_volume_lt gets from Theorem 5.5 that a braid with a hyperbolic closure is generic. The lower bound in Theorem 5.6 also shows, with the determinants of the links W_n, that c₀ cannot be lowered in part (B). In Lean, volume_gt_of_isConj applies this lower bound to the powers (s₁^a s₂^{-b})ⁿ with a, b ≥ 1 and n ≥ 2, and c0_le_of_bound proves that c₀ cannot be lowered, with Mostow-Prasad rigidity as a second hypothesis. The statements were read in the arXiv version.
- John W. Milnor, *[Hyperbolic geometry: The first 150 years](https://doi.org/10.1090/S0273-0979-1982-14958-8)*. Bull. Amer. Math. Soc. 6 (1982) 9-24, read only in the zbMATH review by Karl Strubecker. A hypothesis of this package: the volume of an ideal tetrahedron.
- Gopal Prasad, *[Strong rigidity of Q-rank 1 lattices](https://doi.org/10.1007/BF01418789)*. Invent. Math. 21 (1973) 255-286. A hypothesis of this package: Mostow-Prasad rigidity, used in dimension 3.
- William P. Thurston, *[The Geometry and Topology of Three-Manifolds](https://library.slmath.org/books/gt3m/PDF/6.pdf)*. Lecture notes, Princeton University, 1980, Theorem 6.5.6 in the electronic version 1.1. A hypothesis of this package: the volume decreases under Dehn filling.
- Benson Farb, Dan Margalit, *[A Primer on Mapping Class Groups](https://doi.org/10.1515/9781400839049)*. Princeton University Press, 2012, ISBN 978-0-691-14794-9. We use Proposition 2.7 as quoted in Jules Martel, Example 2.5. The book itself was not read. The hypothesis FarbMargalitFourPunctures expresses the following consequence in terms of lifts. Among the orientation-preserving homeomorphisms of the four-punctured sphere (ℝ² - ℤ²) / (x ~ ± x + 2n) that fix the puncture below 0, the action on slopes determines the isotopy class. This is the injectivity in the description of this mapping class group in the book, and axisComplement_homeomorph uses it, for every nonempty word on three strands, in place of a step on the monodromy in the written proof in sources/proof.md. That step also lifts half twists to Dehn twists, where Lean constructs explicit lifts in hasLift_letterHomeo. For part (D) the written proof uses the bigon criterion and Thurston's construction from the book. The Lean proof uses neither: exists_five_braids has other 5-braids and a double cover.
- Sadayoshi Kojima, Greg McShane, *[Normalized entropy versus volume for pseudo-Anosovs](https://doi.org/10.2140/gt.2018.22.2403)*. Theorem 1, Geometry & Topology 22 (2018) 2403-2426, arXiv:1411.6350. A bound of volume by entropy for all surfaces, with the constant 3π|χ| in place of c₀ for the once-punctured torus.
- Stephan D. Burton, *[The determinant and volume of 2-bridge links and alternating 3-braids](https://arxiv.org/abs/1704.02344)*. Theorem 4.1, arXiv:1704.02344. The bound vol(K) < 2π log det(K) for alternating closed 3-braids. The theorem three_braid_volume_lt_two_pi_log_det extends it to 3-braids that are not alternating: with nine published theorems as hypotheses, it proves the bound for every hyperbolic closed 3-braid K with det K ≥ 3, alternating or not. The proof uses part (B).
- Abhijit Champanerkar, Ilya Kofman, Jessica S. Purcell, *[Volume bounds for weaving knots](https://doi.org/10.2140/agt.2016.16.3301)*. Corollary 3.7, Algebraic & Geometric Topology 16 (2016) 3301-3323, arXiv:1506.04139. The volume per crossing of the links W_n tends to 2 v_tet. With the known determinants this is the limit in part (C), which tendsto_volume_weave in PartC.lean proves again by the upper bound of part (B) and the lower bound of Futer, Kalfagianni and Purcell.
- Abhijit Champanerkar, Ilya Kofman, Jessica S. Purcell, *[Geometrically and diagrammatically maximal knots](https://doi.org/10.1112/jlms/jdw062)*. Conjecture 1.10, J. London Math. Soc. 94 (2016) 883-908, arXiv:1411.7915. The conjecture vol(K) < 2π log det(K) for alternating hyperbolic links.
- David Futer, Efstratia Kalfagianni, Jessica S. Purcell, *[Dehn filling, volume, and the Jones polynomial](https://arxiv.org/abs/math/0612138)*. Theorem 1.1, J. Differential Geom. 78 (2008) 429-464. Volume bounds for long Dehn fillings. The first written proof of parts (C) and (D), in sources/proof.md, uses them for powers of a braid. The companion paper and the Lean proof do not. In Lean, c0_le_of_bound, tendsto_volume_weave and exists_five_braids take the lower bound of the volume from the hypothesis FKPThreeBraidVolume, a theorem of the same authors on closed 3-braids, and exists_five_braids also uses a double cover.
- Efstratia Kalfagianni, *[Alexander polynomial, finite type invariants and volume of hyperbolic knots](https://doi.org/10.2140/agt.2004.4.1111)*. Corollary 1.1, Algebraic & Geometric Topology 4 (2004) 1111-1123, arXiv:math/0411384. Hyperbolic knots of large volume with trivial Alexander polynomial, without control of the number of strands.
- Alexander Stoimenow, *[Alexander polynomials and hyperbolic volume of arborescent links](https://arxiv.org/abs/0712.0866)*. Theorem 8.1, arXiv:0712.0866. Hyperbolic arborescent knots of large volume with a prescribed Alexander polynomial.
- Tara Brendle, Dan Margalit, Andrew Putman, *[Generators for the hyperelliptic Torelli group and the kernel of the Burau representation at t = -1](https://doi.org/10.1007/s00222-014-0537-9)*. Theorem C, Invent. Math. 200 (2015) 263-310, arXiv:1211.4018. Generators of the kernel that contains the 5-braid of part (D) in sources/proof.md. The companion paper and the Lean proof use other braids.
- Alexander Stoimenow, *[Graphs, determinants of knots and hyperbolic volume](https://doi.org/10.2140/pjm.2007.232.423)*. Theorem 2.9, Pacific J. Math. 232 (2007) 423-451. Volume and determinant of alternating links, with the Borromean rings, the case W_3, as an example.
- Andrei Egorov, Andrei Vesnin, *[The Vol-Det conjecture for highly twisted alternating links](https://arxiv.org/abs/2411.11711)*. Theorems 1 and 3, arXiv:2411.11711. The bound vol(K) < 2π log det(K) for alternating links with more than eight twists and enough crossings.
- Robert C. Penner, *[A construction of pseudo-Anosov homeomorphisms](https://doi.org/10.1090/S0002-9947-1988-0930079-9)*. Trans. Amer. Math. Soc. 310 (1988) 179-197, abstract only. Background for part (D) in sources/proof.md. The Lean proof does not use pseudo-Anosov maps.
- William P. Thurston, *[Hyperbolic structures on 3-manifolds, II: Surface groups and 3-manifolds which fiber over the circle](https://arxiv.org/abs/math/9801045)*. Theorem 0.1, arXiv:math/9801045. Hyperbolicity of mapping tori of pseudo-Anosov maps. The proof of part (D) in sources/proof.md uses it to show that the mapping torus of its 5-braid is hyperbolic. The companion paper and the Lean proof do not. Lean proves exists_five_braids with other 5-braids: by fiveWord_volume, the complements of their closures have twice the volume of hyperbolic complements of closed 3-braids.
- Joan S. Birman, *[Braids, Links, and Mapping Class Groups](https://doi.org/10.1515/9781400881420)*. Annals of Mathematics Studies 82, Princeton University Press, 1974. The Burau representation and the Alexander polynomial of a closed braid. The written proof in sources/proof.md evaluates this formula at t = -1, for an odd number of strands, and gets from it the determinants in parts (B), (C) and (D). The Lean proof computes the determinant from the diagram: linkDet_three does this for closed 3-braids, and linkDet_five, by an integer colouring, for 5-braids other than those of the written proof.
- Sahil Joshi, Komal Negi, Madeti Prabhakar, *[Some evaluations of Jones polynomials for certain families of weaving knots](https://arxiv.org/abs/2206.03157)*. Theorem 2.5, arXiv:2206.03157. A closed formula for the determinants of the links W_n. The theorem linkDet_weave in PartC.lean proves this formula from the diagram, for use in part (C).
- Sahil Joshi, Madeti Prabhakar, *[Determinants of twisted generalized hybrid weaving knots](https://arxiv.org/abs/2207.14089)*. Corollary 1, arXiv:2207.14089. The same determinants as Lucas numbers minus two. The theorem linkDet_weave in PartC.lean proves them in the form g^(2n) + g^(-2n) - 2.
- Vivek Kumar Singh, Nafaa Chbili, *[Colored HOMFLY-PT polynomials of quasi-alternating 3-braid knots](https://doi.org/10.1016/j.nuclphysb.2022.115800)*. Remark 2, Nucl. Phys. B 980 (2022) 115800, arXiv:2202.09169. It recalls the Lucas formula for the determinants of the links W_n.
- Alexander Stoimenow, *[Properties of closed 3-braids](https://arxiv.org/abs/math/0606435)*. Corollary 4.1, arXiv:math/0606435. Finiteness of 3-braid links with a nonzero Alexander polynomial of given degree.
- Adam Giambrone, *[Semi-adequate closed braids and volume](https://arxiv.org/abs/1406.7337)*. Theorem 1.2, Topology Appl. 198 (2016) 1-21, arXiv:1406.7337. Volume bounds for certain closed 3-braids by the length of a normal form.
- Stefan Friedl, Nicholas Jackson, *[Approximations to the volume of hyperbolic knots](https://arxiv.org/abs/1102.3742)*. arXiv:1102.3742, full text. Computations and heuristics on volume and determinant.
- Abhijit Champanerkar, Ilya Kofman, Matilde Lalín, *[Mahler measure and the Vol-Det Conjecture](https://doi.org/10.1112/jlms.12200)*. Theorem 3, J. London Math. Soc. 99 (2019) 872-900, arXiv:1805.05490. The bound vol(K) < 2π log det(K) for almost all members of certain sequences of alternating links.
- Tetsuya Ito, *[A kernel of a braid group representation yields a knot with trivial knot polynomials](https://doi.org/10.1007/s00209-015-1426-7)*. Theorem 1, Math. Z. 280 (2015) 347-353, arXiv:1402.2028. Hyperbolic knots of large genus and fixed braid index, from a normal subgroup of the braid group.
- John W. Milnor, *[Computation of volume](https://library.slmath.org/books/gt3m/PDF/7.pdf)*. In Thurston's lecture notes, 1980, Theorem 7.2.1 in the electronic version 1.1. The volume of an ideal tetrahedron, with a proof. The companion paper cites this chapter.
- Alexander I. Bobenko, Ulrich Pinkall, Boris Springborn, *[Discrete conformal maps and ideal hyperbolic polyhedra](https://doi.org/10.2140/gt.2015.19.2155)*. Section 4.2, Geometry & Topology 19 (2015) 2155-2215, arXiv:1005.2698. The maximum of volume plus a linear function of the angles of an ideal tetrahedron, as a function of the logarithms of the weights. The companion paper uses this function. In sources/proof.md it is the function F, which bounds the volume in part (A). Lean defines it as tetBound, the supremum over positive angles with sum π. The proof of wordMat_volume bounds the term of each tetrahedron by energy_le_tetBound, for positive edge weights.
- Yi Liu, *[Entropy versus volume via Heegaard diagrams](https://arxiv.org/abs/2312.14255)*. Section 1, Geometry & Topology 30 (2026) 1515-1573, arXiv:2312.14255. Bounds of entropy by volume, the other direction, for certain closed fibred manifolds.
- Thiago de Paiva, Connie On Yu Hui, José Andrés Rodríguez Migueles, *[The Lorenz braid index and hyperbolic volume](https://arxiv.org/abs/2609.14931)*. Section 1, arXiv:2609.14931. The remark that the braid index alone does not bound the volume of a link.
- Joan S. Birman, Tara E. Brendle, *[Braids: a survey](https://arxiv.org/abs/math/0409205)*. Section 4.2, Handbook of Knot Theory (2005) 19-103, arXiv:math/0409205. The reduced Burau matrices and the formula for the Alexander polynomial of a closed braid.
- Cameron Gates Rudd, *[Scalar curvature, volume, and Weil-Petersson translation length](https://arxiv.org/abs/2610.21885)*. Theorem 1, arXiv:2610.21885. A better constant than that of Kojima and McShane, for closed surfaces only.
- Chi Cheuk Tsang, *[On the set of normalized dilatations of fully-punctured pseudo-Anosov maps](https://arxiv.org/abs/2306.10245)*. Theorem 1.7, arXiv:2306.10245. A bound for the number of tetrahedra in a veering triangulation by the normalized dilatation. It bounds the volume of a once-punctured torus bundle by a multiple of the square of λ(A), not by its logarithm.
- Werner Alois Stanggassinger, *[Determinants of amphichiral knots of braid index at most three](https://arxiv.org/abs/2611.18776)*. Theorem 1, arXiv:2611.18776. The determinants of amphichiral knots of braid index at most three, from the trace of the Burau matrix at t = -1. No volumes.
- Simone Flaccovio, *[The volume-determinant inequality for Turk's head links](https://doi.org/10.5281/zenodo.23867651)*. Theorem 1.1, version 3 (2026), doi:10.5281/zenodo.23867651. The bound vol(K) < 2π log det(K) for the Turk's head links with at least three strands and at least two repetitions. With three strands these are the links W_n for n ≥ 2, for which it refers to Burton.
- Miroslav Koci, *[Hyperbolic Volume, Continued Fractions and the Gauss Measure](https://doi.org/10.5281/zenodo.25468224)*. Research Note 27, Theorem 1, version 24072d0 (2026), doi:10.5281/zenodo.25468224. Sharp lower and upper bounds for the volume of the once-punctured torus bundles whose exponents are all 1 or 2, by the numbers of ones and twos and the number of changes between them. The proof also uses windows, potentials and a check with integers. The theorem does not mention the entropy of the monodromy. The note says that it awaits independent review.
- Saul Schleimer, Henry Segerman, *[Veering triangulations of once-punctured torus bundles are unique](https://arxiv.org/abs/2610.32771)*. Theorem 8.1, arXiv:2610.32771. In §8, Theorem 8.1 gives uniqueness of the transverse veering triangulation up to isotopy, reversal of orientation and reversal of the transverse orientation. No bound of the volume.
- Jun Ueki, *[Effective detection of F2-by-Z groups by finite groups](https://arxiv.org/abs/2612.00365)*. Abstract and Section 1, arXiv:2612.00365. Finite groups that distinguish the fundamental groups of two once-punctured torus bundles. No bound of the volume.
- Tomás Correia, *[A computer-assisted proof of the strict volume-determinant inequality for hyperbolic links with a reduced prime alternating diagram of at most ten twists and at least 140 crossings](https://doi.org/10.5281/zenodo.24871989)*. Theorem 3 and Corollary 2, version 4.0 (2026), doi:10.5281/zenodo.24871989. The bound vol(K) < 2π log det(K) for hyperbolic links with a reduced prime alternating diagram of at most nine twist regions, and of at most ten if it has at least 140 crossings.
- Shixuan Li, *[Low dilatation pseudo-Anosovs on punctured surfaces and volume](https://arxiv.org/abs/1912.13299)*. Main Theorem, arXiv:1912.13299. Pseudo-Anosov maps with small entropy and large volume on surfaces of fixed genus at least 2 with many punctures. The once-punctured torus is not treated.
- Alexander Stoimenow, *[Non-triviality of the Jones polynomial and the crossing numbers of amphicheiral knots](https://arxiv.org/abs/math/0606255)*. Proposition 7.2, arXiv:math/0606255. A linear bound for the volume of 3-braid links by a number from the Jones polynomial, with a constant that is not computed.
- Jules Martel, *[Non semi-simple TQFT of the sphere with 4 punctures](https://arxiv.org/abs/2006.07079)*. Example 2.5, arXiv:2006.07079. Example 2.5 cites Proposition 2.7 of Farb and Margalit for the semidirect product description of the mapping class group of the four-punctured sphere. For nonempty words on three strands, axisComplement_homeomorph uses the resulting injectivity on the stabilizer of one puncture as the hypothesis FarbMargalitFourPunctures. The book itself could not be opened.
- Hidetoshi Masai, Ryo Matsuda, *[Numerical analysis on one-dimensional Teichmüller spaces via renormalized volume](https://arxiv.org/abs/2612.08535)*. Section 8, arXiv:2612.08535. Numerical experiments for three 3-braids. They compare a distance from renormalized volume with the volume of the mapping torus.
- OEIS Foundation, *[Alternate Lucas numbers - 2 (sequence A004146)](https://oeis.org/A004146)*. The On-Line Encyclopedia of Integer Sequences, A004146. The Lucas numbers L_{2n} minus two, which are the determinants of the links W_n.

## Relation to these works

Kin, Kojima and Takasawa state the conjecture, and Kojima and McShane bound the volume by the entropy for every
surface with a larger constant. Futer's bounds and those of Futer, Kalfagianni and Purcell already show that
`c₀` cannot be lowered, and the limit in (C) follows from published volumes and determinants of the links `Wₙ`.
The bounds `vol K < 2π log det K` in the literature concern alternating links.
Here `K` is any hyperbolic closed 3-braid, the bound is `vol K < 4 c₀ arsinh (√(det K) / 2)`, and no constant
smaller than `c₀` can take the place of `c₀` in it. Along the hyperbolic links `Wₙ` the quotient
`vol Wₙ / log (det Wₙ)` tends to `2 c₀ = 4.218…`, which is smaller than `2π`. For links with
unrestricted braid index, Kalfagianni and Stoimenow had already
found hyperbolic knots of large volume with a prescribed Alexander polynomial. Part (D) gives hyperbolic closed
5-braids of determinant `0` and large volume.

## Verification

```sh
lake exe cache get
lake build EntropyBoundsVolumePuncturedTorusBundles Challenge Solution
lake env lean EntropyBoundsVolumePuncturedTorusBundles/Verify.lean
```

Companion page: https://mathdiscoveries.org/results/entropy-bounds-volume-punctured-torus-bundles

Note: `READER_CHECKSUMS.json` lists shipped files whose bytes differ from the audited source file: `reader_sha256` is the digest of the shipped file in this repository, and `source_sha256` is the digest of the source file before reader-copy edits. A Lean file whose comments changed after an earlier audit, with its Lean code unchanged, also carries its digest at that audit. `per_file_sha256` in `receipt.json` lists only Lean files, as shipped; for the other files named in `READER_CHECKSUMS.json`, that list is the source. Where there is a folder `paper/`, its own `README.md` names the files there that are copies.
