/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
import Grothendieck.Attr

/-!
# Folder 140-3, pages 537 and 538: the images of `δ_ρ` and `δ_σ`

The Proposition of page 537 computes the images in `γ_{ρ,σ}` of the centralisers `Z_ρ`, `Z_σ` of `ρ`
and `σ` in `G_{ρ,σ}`, according to whether `ρ` and `ρ⁻¹`, respectively `σ` and `σ⁻¹`, are conjugate
in `𝒢`. The Corollaires 1 and 2 treat the case where `𝒢` has `SL(2, ℤ/3)′ = SL(2, ℤ/3)/{±1}`,
respectively `SL(2, ℤ/4)`, as a quotient, with `ρ = (0 1; −1 1)` and `σ = (0 −1; 1 0)`, and the case
`σ² = 1`.

* `norm_ne_neg_one`, `sum_sq_ne_neg_one`: the two impossibilities used on the pages,
  `c² + cd + d² = −1` modulo 3 and `t² + u² = −1` modulo 4;
* `not_isConj_rho`: `ρ` and `ρ⁻¹` are not conjugate; `not_isConj_sigma`: nor `σ` and `σ⁻¹`;
* `map_centralizer`: the Proposition of page 537; `corollaire1_p537`, `corollaire2_p538`,
  `corollaire2_p538_mod4`: the two Corollaires.

## Setting of the last three statements

The groups `G_{ρ,σ}` and `γ_{ρ,σ}` of pages 534 and 535 are not constructed. They are replaced by a
group `G`, a subgroup `S`, which stands for `𝒢`, and a homomorphism `δ` of kernel `S`; `δ` is only
assumed surjective where this is said. The property of `ρ` and `σ` that is used is a hypothesis:
for `g` in `G`, `gσg⁻¹` is conjugate in `𝒢` to `σ^χ(g)`, where `χ : G → {±1}` stands for the
composite of `δ`, of `γ_{ρ,σ} → ℤ̂*` and of `ε₂` (`ε₃` for `ρ`). So `γ''_{ρ,σ}` is `δ(Ker χ)`.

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

section Image

variable {G γ : Type*} [Group G] [Group γ] {S : Subgroup G} (δ : G →* γ) (hδ : δ.ker = S)
  (χ : G →* ℤˣ) {s : S}
  (h : ∀ g : G, ∃ x : S, g * s * g⁻¹ = ((x * s ^ (χ g : ℤ) * x⁻¹ : S) : G))

include hδ in
lemma mem_map_centralizer {g : G} (hg : ∃ x : S, g * s * g⁻¹ = ((x * s * x⁻¹ : S) : G)) :
    δ g ∈ (Subgroup.centralizer {(s : G)}).map δ := by
  obtain ⟨x, hx⟩ := hg
  refine ⟨(x : G)⁻¹ * g, ?_, ?_⟩
  · refine Subgroup.mem_centralizer_singleton_iff.2 ?_
    have h1 : g * s = x * s * (x : G)⁻¹ * g := mul_inv_eq_iff_eq_mul.1 hx
    change (x : G)⁻¹ * g * s = s * ((x : G)⁻¹ * g)
    rw [mul_assoc, h1]
    group
  · have : δ (x : G) = 1 := by
      rw [← MonoidHom.mem_ker, hδ]
      exact x.property
    rw [map_mul, map_inv, this, inv_one, one_mul]

include hδ h in
/-- The Proposition of page 537, in the setting of the header; `s` is `σ` (part 2°) or `ρ`
(part 1°). The image `δ(Z_s)` contains `δ(Ker χ)`. It is equal to it if `s` and `s⁻¹` are not
conjugate in `𝒢`; otherwise it is the whole image of `δ`. The « if and only if » of the page follows
when `Ker χ` and `G` have different images, `γ''_{ρ,σ}` being of index 2 in `γ_{ρ,σ}`, (27). -/
@[montpellier "140-3, 537"]
theorem map_centralizer :
    χ.ker.map δ ≤ (Subgroup.centralizer {(s : G)}).map δ ∧
    (¬ IsConj s s⁻¹ → (Subgroup.centralizer {(s : G)}).map δ = χ.ker.map δ) ∧
    (IsConj s s⁻¹ → (Subgroup.centralizer {(s : G)}).map δ = δ.range) := by
  have h1 : χ.ker.map δ ≤ (Subgroup.centralizer {(s : G)}).map δ := by
    rintro _ ⟨g, hg, rfl⟩
    obtain ⟨x, hx⟩ := h g
    rw [MonoidHom.mem_ker.1 hg, Units.val_one, zpow_one] at hx
    exact mem_map_centralizer δ hδ ⟨x, hx⟩
  refine ⟨h1, fun hc => le_antisymm ?_ h1, fun hc => le_antisymm ?_ ?_⟩
  · rintro _ ⟨g, hg, rfl⟩
    refine ⟨g, ?_, rfl⟩
    rcases Int.units_eq_one_or (χ g) with h2 | h2
    · exact h2
    · obtain ⟨x, hx⟩ := h g
      have h3 : g * s * g⁻¹ = s :=
        mul_inv_eq_iff_eq_mul.2 (Subgroup.mem_centralizer_singleton_iff.1 hg)
      rw [h2, h3, Units.val_neg, Units.val_one, zpow_neg_one] at hx
      exact absurd (isConj_iff.2 ⟨x, (Subtype.ext hx).symm⟩).symm hc
  · rintro _ ⟨g, -, rfl⟩
    exact ⟨g, rfl⟩
  · rintro _ ⟨g, rfl⟩
    obtain ⟨x, hx⟩ := h g
    obtain ⟨y, hy⟩ := isConj_iff.1 hc
    rcases Int.units_eq_one_or (χ g) with h2 | h2
    · rw [h2, Units.val_one, zpow_one] at hx
      exact mem_map_centralizer δ hδ ⟨x, hx⟩
    · rw [h2, Units.val_neg, Units.val_one, zpow_neg_one, ← hy] at hx
      refine mem_map_centralizer δ hδ ⟨x * y, hx.trans (congrArg Subtype.val ?_)⟩
      group

include hδ h in
/-- Corollaire 1 of page 537: if `𝒢` has a homomorphism to `SL(2, ℤ/3)/{±1}` that sends `ρ` to the
class of `(0 1; −1 1)`, the image of `δ_ρ` is `γ'_{ρ,σ}`. -/
@[montpellier "140-3, 537"]
theorem corollaire1_p537 (f : S →* SL(2, ZMod 3) ⧸ Subgroup.center SL(2, ZMod 3))
    (hf : f s = (rho3 : _ ⧸ _)) :
    (Subgroup.centralizer {(s : G)}).map δ = χ.ker.map δ :=
  (map_centralizer δ hδ χ h).2.1 (not_isConj_rho f hf)

include hδ h in
/-- Corollaire 2 of page 538, first sentence: if `σ² = 1`, then `Z_σ → γ_{ρ,σ}` is surjective, for
`δ` surjective. -/
@[montpellier "140-3, 538"]
theorem corollaire2_p538 (hs : s ^ 2 = 1) (hsurj : Function.Surjective δ) :
    (Subgroup.centralizer {(s : G)}).map δ = ⊤ := by
  have : s⁻¹ = s := inv_eq_of_mul_eq_one_left (by rw [← sq, hs])
  rw [(map_centralizer δ hδ χ h).2.2 (this.symm ▸ IsConj.refl s)]
  exact MonoidHom.range_eq_top.2 hsurj

include hδ h in
/-- Corollaire 2 of page 538, second sentence: if `𝒢` has a homomorphism to `SL(2, ℤ/4)` that sends
`σ` to `(0 −1; 1 0)`, the image of `δ_σ` is `γ''_{ρ,σ}`. -/
@[montpellier "140-3, 538"]
theorem corollaire2_p538_mod4 (f : S →* SL(2, ZMod 4)) (hf : f s = sigma4) :
    (Subgroup.centralizer {(s : G)}).map δ = χ.ker.map δ :=
  (map_centralizer δ hδ χ h).2.1 (not_isConj_sigma f hf)

end Image

end Grothendieck.Folder140_3
