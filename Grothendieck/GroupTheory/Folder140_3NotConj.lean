/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
import Grothendieck.Attr

/-!
# Folder 140-3, pages 537 and 538: `ρ`, `ρ⁻¹` and `σ`, `σ⁻¹` are not conjugate

The Corollaires 1 and 2 of these pages compute the images of `δ_ρ` and `δ_σ` when the group `𝒢` has
`SL(2, ℤ/3)′ = SL(2, ℤ/3)/{±1}`, respectively `SL(2, ℤ/4)`, as a quotient, with
`ρ = (0 1; −1 1)` and `σ = (0 −1; 1 0)`. By the Proposition of page 537 it is enough that `ρ` and
`ρ⁻¹`, respectively `σ` and `σ⁻¹`, are not conjugate in `𝒢`. This last point is what is proved
here, for any group `𝒢` with a homomorphism to these finite groups.

* `norm_ne_neg_one`, `sum_sq_ne_neg_one`: the two impossibilities used on the pages,
  `c² + cd + d² = −1` modulo 3 and `t² + u² = −1` modulo 4;
* `not_isConj_rho`: `ρ` and `ρ⁻¹` are not conjugate; `not_isConj_sigma`: nor `σ` and `σ⁻¹`.

## Not formalised

`δ_ρ`, `δ_σ`, `γ_{ρ,σ}`, and the statements on their images.

## References

* A. Grothendieck, cote 140-3, pp. 537, 538; `docs/review/folder-140-inventory.md`
-/

@[expose] public section

namespace Grothendieck.Folder140_3

open Matrix (SpecialLinearGroup)
open scoped MatrixGroups

/-- Page 537: `c² + cd + d² = −1` is impossible modulo 3. -/
@[montpellier "140-3, 537"]
theorem norm_ne_neg_one : ∀ c d : ZMod 3, c ^ 2 + c * d + d ^ 2 ≠ -1 := by decide

/-- Page 538: `t² + u² = −1` is impossible modulo 4. -/
@[montpellier "140-3, 538"]
theorem sum_sq_ne_neg_one : ∀ t u : ZMod 4, t ^ 2 + u ^ 2 ≠ -1 := by decide

/-- `ρ = (0 1; −1 1)` in `SL(2, ℤ/3)`. -/
def rho3 : SL(2, ZMod 3) := ⟨!![0, 1; -1, 1], by decide⟩

/-- `σ = (0 −1; 1 0)` in `SL(2, ℤ/3)`; it serves to recognise the centre. -/
def sigma3 : SL(2, ZMod 3) := ⟨!![0, -1; 1, 0], by decide⟩

/-- `σ = (0 −1; 1 0)` in `SL(2, ℤ/4)`. -/
def sigma4 : SL(2, ZMod 4) := ⟨!![0, -1; 1, 0], by decide⟩

lemma conj_rho3_ne : ∀ g : SL(2, ZMod 3), ¬ ((g * rho3 * g⁻¹ * rho3) * sigma3 =
    sigma3 * (g * rho3 * g⁻¹ * rho3) ∧ (g * rho3 * g⁻¹ * rho3) * rho3 =
      rho3 * (g * rho3 * g⁻¹ * rho3)) := by
  decide +kernel

lemma conj_sigma4_ne : ∀ g : SL(2, ZMod 4), g * sigma4 * g⁻¹ ≠ sigma4⁻¹ := by decide +kernel

/-- Corollaire 1 of page 537, the point to be checked: if `𝒢` has a homomorphism to
`SL(2, ℤ/3)/{±1}`, the quotient by the centre, that sends `r` to the class of `ρ`, then `r` and
`r⁻¹` are not conjugate in `𝒢`. -/
@[montpellier "140-3, 537"]
theorem not_isConj_rho {G : Type*} [Group G]
    (f : G →* SL(2, ZMod 3) ⧸ Subgroup.center SL(2, ZMod 3)) {r : G} (hr : f r = (rho3 : _ ⧸ _)) :
    ¬ IsConj r r⁻¹ := by
  intro h
  obtain ⟨c, hc⟩ := isConj_iff.1 h
  obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (f c)
  have h1 := congrArg f hc
  rw [map_mul, map_mul, map_inv, map_inv, hr, ← hg] at h1
  have h2 : g * rho3 * g⁻¹ * rho3 ∈ Subgroup.center SL(2, ZMod 3) :=
    (QuotientGroup.eq_one_iff _).1 (mul_eq_one_iff_eq_inv.2 h1)
  rw [Subgroup.mem_center_iff] at h2
  exact conj_rho3_ne g ⟨(h2 _).symm, (h2 _).symm⟩

/-- Corollaire 2 of page 538, the point to be checked: if `𝒢` has a homomorphism to `SL(2, ℤ/4)`
that sends `s` to `σ`, then `s` and `s⁻¹` are not conjugate in `𝒢`. -/
@[montpellier "140-3, 538"]
theorem not_isConj_sigma {G : Type*} [Group G] (f : G →* SL(2, ZMod 4)) {s : G}
    (hs : f s = sigma4) : ¬ IsConj s s⁻¹ := by
  intro h
  obtain ⟨c, hc⟩ := isConj_iff.1 h
  have h1 := congrArg f hc
  rw [map_mul, map_mul, map_inv, map_inv, hs] at h1
  exact conj_sigma4_ne _ h1

end Grothendieck.Folder140_3
