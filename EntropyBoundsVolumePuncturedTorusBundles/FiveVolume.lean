/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EntropyBoundsVolumePuncturedTorusBundles.FiveCover
public import EntropyBoundsVolumePuncturedTorusBundles.Covers

/-!
# The volume of the closed 5-braids

For `N ≥ 1` the complement of the closure of `((s₂ s₃ s₂)⁴ s₁⁻¹ s₄⁻¹)ᴺ` is a double cover of the
complement of the closure of `(s₁⁸ s₂⁻¹)ᴺ`. So if the second complement is hyperbolic, the first is
hyperbolic with twice the volume.
-/

@[expose] public section

namespace StableKnotVolume

/-- For `N ≥ 1`, if the complement of the closure of `(s₁⁸ s₂⁻¹)ᴺ` carries a complete hyperbolic
metric of finite volume `v`, then the complement of the closure of `((s₂ s₃ s₂)⁴ s₁⁻¹ s₄⁻¹)ᴺ`
carries one of volume `2 v`. -/
theorem fiveWord_volume (N : ℕ) (hN : 1 ≤ N) {v : ℝ}
    (h : HasHypVolume (Compl (closedBraid (threeWord N))) v) :
    HasHypVolume (Compl (closedBraid (fiveWord N))) (2 * v) := by
  obtain ⟨Φ, hΦ⟩ := Motion.exists_homeomorph_threeWord hN
  obtain ⟨Ψ, hΨ⟩ := Motion.exists_homeomorph_fiveWord hN
  have hc := Motion.isClock_clock3 hN
  let := Motion.signAction (5 * N) (Motion.clock3 N)
  have := Motion.pathConnectedSpace_compl hc
  have h1 := HasHypVolume.of_quotientCovering (Motion.isQuotientCoveringMap_cover hc)
    (hasHypVolume_of_homeomorph (Motion.complHomeomorph Φ hΦ) h)
  rw [Nat.card_eq_fintype_card, Fintype.card_units_int, Nat.cast_ofNat] at h1
  exact hasHypVolume_of_homeomorph (Motion.complHomeomorph Ψ hΨ) h1

end StableKnotVolume
