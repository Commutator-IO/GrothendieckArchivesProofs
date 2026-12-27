/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
import Grothendieck.Attr

/-!
# Folder 71, page 10: an endomorphism `t` of a group on `λ₀, λ₁, λ₂`

Page 10 of folder 71 (« Théorème de Jordan ») is a folded leaf with no visible link to the rest
of the folder, written upside down. It defines `t` by `t(λ₀) = λ₀`,
`t(λ₁) = λ₁λ₂λ₁⁻¹ = λ₀⁻¹λ₂λ₀`, `t(λ₂) = λ₁`, writes « `t² = int(λ₀)` » at the head, and then
computes `t²(λ₁) = int(λ₁λ₂) λ₁ = int(λ₀⁻¹) λ₁` and `t²(λ₂) = t(λ₁) = … = int(λ₁λ₂) λ₂`.
The exponent is 2 throughout (facsimile and second transcription: the same glyph as the index of
`λ₂`, and the clear `t²` of the two pencil lines above); an earlier reading had `t³`.
With his own convention `int(g) x = g x g⁻¹` (the line `int(λ₁λ₂) λ₁ = λ₁λ₂λ₁λ₂⁻¹λ₁⁻¹`) the
computation gives `int(λ₀⁻¹)` where the heading writes `int(λ₀)`; the heading is an aim and the
group is not on the page, so it is not called false.

The group is not named on the page. The two expressions it gives for `t(λ₁)` agree when
`λ₀λ₁λ₂ = 1`, the relation « `int(λ₁λ₂) = int(λ₀⁻¹)` » suggests it, and the model here is the
free group on `λ₁, λ₂` with `λ₀ = (λ₁λ₂)⁻¹` (the fundamental group of the plane minus two points;
the relation and the model are the reading's inference, not the page's).

## Main results

* `t_l0`, `t_l1`, `t_l2`, `l1_conj_eq`: the definition of `t` on the page, and the agreement of
  its two expressions for `t(λ₁)`.
* `t_t`: the page's computation, `t² = int(λ₁λ₂) = int(λ₀⁻¹)`.
* `t_cube_not_inner`: not a statement of the page (it answered the earlier reading `t³`): in
  this model `t³(λ₂)` is not conjugate to `λ₂`, so `t³` is not inner. Kept as a remark.

This is the action of a generator of the braid group on two strands on the free group (the
Hurwitz action), whose square, the full twist, acts by conjugation; the names are the reading's.

## References

* A. Grothendieck, folder 71, p. 10 (transcription `transcripts/71/batch-01.fr.tex`, reading
  `transcripts/71/71.modern.tex` of the edition)
-/

@[expose] public section

namespace Grothendieck.Folder71

/-- `λ₁`, the first generator. -/
def l1 : FreeGroup (Fin 2) := FreeGroup.of 0

/-- `λ₂`, the second generator. -/
def l2 : FreeGroup (Fin 2) := FreeGroup.of 1

/-- `λ₀ = (λ₁λ₂)⁻¹`, so that `λ₀λ₁λ₂ = 1`. -/
def l0 : FreeGroup (Fin 2) := (l1 * l2)⁻¹

/-- The endomorphism `t` of page 10: `λ₁ ↦ λ₁λ₂λ₁⁻¹`, `λ₂ ↦ λ₁`. -/
def t : FreeGroup (Fin 2) →* FreeGroup (Fin 2) := FreeGroup.lift ![l1 * l2 * l1⁻¹, l1]

theorem l0_l1_l2 : l0 * l1 * l2 = 1 := by
  simp [l0, mul_assoc]

/-- Page 10: `t(λ₁) = λ₁λ₂λ₁⁻¹`. -/
@[montpellier "71, 10"]
theorem t_l1 : t l1 = l1 * l2 * l1⁻¹ := by
  simp [t, l1]

/-- Page 10: `t(λ₂) = λ₁`. -/
@[montpellier "71, 10"]
theorem t_l2 : t l2 = l1 := by
  simp [t, l2, l1]

/-- Page 10: `t(λ₀) = λ₀`. -/
@[montpellier "71, 10"]
theorem t_l0 : t l0 = l0 := by
  simp only [l0, map_inv, map_mul, t_l1, t_l2]
  group

/-- Page 10: `λ₁λ₂λ₁⁻¹ = λ₀⁻¹λ₂λ₀` (given `λ₀λ₁λ₂ = 1`). -/
@[montpellier "71, 10"]
theorem l1_conj_eq : l1 * l2 * l1⁻¹ = l0⁻¹ * l2 * l0 := by
  simp only [l0, inv_inv]
  group

/-- Page 10, the computation headed `t²`: `t² = int(λ₁λ₂) = int(λ₀⁻¹)`. -/
@[montpellier "71, 10"]
theorem t_t (g : FreeGroup (Fin 2)) :
    t (t g) = (l1 * l2) * g * (l1 * l2)⁻¹ ∧ t (t g) = l0⁻¹ * g * l0 := by
  have h : t.comp t = (MulAut.conj (l1 * l2)).toMonoidHom := by
    refine FreeGroup.ext_hom _ _ fun i => ?_
    fin_cases i
    · change t (t l1) = (l1 * l2) * l1 * (l1 * l2)⁻¹
      rw [t_l1, map_mul, map_mul, map_inv, t_l1, t_l2]
      group
    · change t (t l2) = (l1 * l2) * l2 * (l1 * l2)⁻¹
      rw [t_l2, t_l1]
      group
  have hg : t (t g) = (l1 * l2) * g * (l1 * l2)⁻¹ := by
    have := DFunLike.congr_fun h g
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at this
    exact this
  refine ⟨hg, ?_⟩
  rw [hg, l0, inv_inv]

/-- The abelianisation `FreeGroup (Fin 2) → ℤ²`. -/
def ab : FreeGroup (Fin 2) →* Multiplicative (Fin 2 → ℤ) :=
  FreeGroup.lift fun i => Multiplicative.ofAdd (Pi.single i 1)

theorem ab_conj (g x : FreeGroup (Fin 2)) : ab (g * x * g⁻¹) = ab x := by
  rw [map_mul, map_mul, map_inv, mul_comm (ab g), mul_assoc, mul_inv_cancel, mul_one]

/-- Not a statement of page 10, whose exponent is 2 (an earlier reading had `t³`): in the free
model `t³(λ₂)` is not conjugate to `λ₂` (its image in `ℤ²` is that of `λ₁`), so `t³` is not
inner. Kept as a remark on the braid action; the page's statement is `t_t`. -/
theorem t_cube_not_inner : ¬ ∃ g, t (t (t l2)) = g * l2 * g⁻¹ := by
  rintro ⟨g, hg⟩
  rw [t_l2, (t_t l1).1] at hg
  have h := congrArg ab hg
  rw [ab_conj, ab_conj] at h
  have h0 := congrArg (fun m : Multiplicative (Fin 2 → ℤ) => (Multiplicative.toAdd m) 0) h
  simp [ab, l1, l2] at h0

end Grothendieck.Folder71
