/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import Grothendieck.GroupTheory.Folder140_3EpsilonGL
public import Grothendieck.GroupTheory.Folder140_4Splitting
import Grothendieck.Attr

/-!
# Folder 140-4, pages 114 and 115: the centre of `𝔖⁺`, and the splittings modulo `μ`

Complements to `Folder140_4Splitting`, with the same notation: `𝔖⁺ = SL(2, ℤ)/[Π₀, Π₀]`,
`H⁺ = SL(2, ℤ)/Π₀`, `M = Π₀/[Π₀, Π₀]`, and `μ = {1, ω}`, where `ω` is the class of `−1`.

* `mem_center_iff`: the second half of (268), `Cent(𝔖⁺) = {1, ω}`;
* `splitting_omega`: a splitting of `𝔖⁺` sends `ω` to `ω` (page 114);
* `splittings_mod_mu`: the end of the Proposition of page 115. The passage to the quotient by `μ` is
  a bijection of the splittings of `𝔖⁺` over `H⁺` onto those of `𝔖⁺/μ` over `𝔖₃`.

As in `Folder140_4Splitting`, only the discrete groups are treated; the page has sheaves of groups
on an arbitrary base.

The pages were located through the transcription of KokunoYumeto/grothendieck-longue-marche
(edition 18, AI-produced, checked by no person) and read on the Montpellier facsimile; page
numbers are ours (the archivists').
-/

@[expose] public section

namespace Grothendieck.Folder140_4Splitting

open CongruenceSubgroup Folder140_1GammaTwo Folder140_4Tower
open Matrix (SpecialLinearGroup)
open scoped MatrixGroups

/-- `ω`, the class of `−1` in `𝔖⁺`. -/
@[montpellier "140-4, 114"]
def omega : SPlus := ((-1 : SL(2, ℤ)) : SPlus)

lemma mem_Pi0_iff (g : SL(2, ℤ)) :
    g ∈ Pi0 ↔ SpecialLinearGroup.map (Int.castRingHom (ZMod 4)) g ∈ V := by
  rw [← Folder140_3.piHat_int]
  rfl

/-- An element of `SL(2, ℤ)` that commutes with `ρ` and `σ` modulo `Π₀` is in `±Π₀`. -/
lemma mem_or_neg_mem {g : SL(2, ℤ)} (hr : (rho * g)⁻¹ * (g * rho) ∈ Pi0)
    (hs : (sigma * g)⁻¹ * (g * sigma) ∈ Pi0) : g ∈ Pi0 ∨ -1 * g ∈ Pi0 := by
  rw [mem_Pi0_iff] at hr hs ⊢
  rw [mem_Pi0_iff]
  simp only [map_mul, map_inv] at hr hs ⊢
  rw [show SpecialLinearGroup.map (Int.castRingHom (ZMod 4)) (-1) = -1 by decide]
  have key : ∀ x : SL(2, ZMod 4),
      (SpecialLinearGroup.map (Int.castRingHom (ZMod 4)) rho * x)⁻¹ *
        (x * SpecialLinearGroup.map (Int.castRingHom (ZMod 4)) rho) ∈ V →
      (SpecialLinearGroup.map (Int.castRingHom (ZMod 4)) sigma * x)⁻¹ *
        (x * SpecialLinearGroup.map (Int.castRingHom (ZMod 4)) sigma) ∈ V →
      x ∈ V ∨ -1 * x ∈ V := by
    decide +kernel
  exact key _ hr hs

lemma omega_comm (x : SPlus) : x * omega = omega * x := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  exact congrArg (QuotientGroup.mk' ⁅Pi0, Pi0⁆) (show g * -1 = -1 * g by simp)

lemma omega_mul_self : omega * omega = 1 :=
  congrArg (QuotientGroup.mk' ⁅Pi0, Pi0⁆) (show (-1 : SL(2, ℤ)) * -1 = 1 by simp)

/-- `ω ≠ 1`. -/
theorem omega_ne_one : omega ≠ 1 := fun h =>
  neg_one_notMem (Pi0_eq ▸ commutator_le_Pi0 ((QuotientGroup.eq_one_iff _).1 h))

/-- (268), second half: the centre of `𝔖⁺` is `{1, ω}`. -/
@[montpellier "140-4, 114"]
theorem mem_center_iff (x : SPlus) : x ∈ Subgroup.center SPlus ↔ x = 1 ∨ x = omega := by
  constructor
  · intro hx
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    have hc := Subgroup.mem_center_iff.1 hx
    have hcomm (y : SL(2, ℤ)) : (y * g)⁻¹ * (g * y) ∈ Pi0 :=
      commutator_le_Pi0 (QuotientGroup.eq.1 (hc (y : SPlus)))
    rcases mem_or_neg_mem (hcomm rho) (hcomm sigma) with h | h
    · left
      exact extPlus.eq_one_of_mem_center ((QuotientGroup.eq_one_iff (N := Pi0) _).2 h) hx
    · right
      have h1 : omega * (g : SPlus) = 1 := by
        refine extPlus.eq_one_of_mem_center ((QuotientGroup.eq_one_iff (N := Pi0) _).2 h) ?_
        exact mul_mem (Subgroup.mem_center_iff.2 omega_comm) hx
      calc (g : SPlus) = omega * (omega * g) := by rw [← mul_assoc, omega_mul_self, one_mul]
        _ = omega := by rw [h1, mul_one]
  · rintro (rfl | rfl)
    · exact one_mem _
    · exact Subgroup.mem_center_iff.2 omega_comm

/-- Page 114: a splitting of `𝔖⁺` over `H⁺` sends the class of `−1` to `ω`. -/
@[montpellier "140-4, 114"]
theorem splitting_omega {t : SL(2, ℤ) ⧸ Pi0 →* SPlus} (ht : ∀ x, proj (t x) = x) :
    t ((-1 : SL(2, ℤ)) : SL(2, ℤ) ⧸ Pi0) = omega := by
  obtain ⟨a₀, a₁, b, -, h, -⟩ := extPlus.exists_triple ht
  have h1 : (-1 : SL(2, ℤ)) = sigma ^ 2 := by decide
  have h2 : ((-1 : SL(2, ℤ)) : SL(2, ℤ) ⧸ Pi0) = proj extPlus.s ^ 2 :=
    congrArg (QuotientGroup.mk' Pi0) h1
  rw [h2, map_pow, h, (extPlus.sq_eq_iff (-b) b).2 rfl]
  exact congrArg (QuotientGroup.mk' ⁅Pi0, Pi0⁆) h1.symm

lemma toBar_omega : toBar omega = 1 :=
  (QuotientGroup.eq_one_iff (N := commPM) _).2 (Or.inr (by
    change - -(1 : SL(2, ℤ)) ∈ _
    rw [neg_neg]
    exact one_mem _))

/-- `t'` is the splitting of `𝔖⁺/μ` deduced from `t` by passage to the quotient by `μ`. -/
@[montpellier "140-4, 115"]
def Induces (t : SL(2, ℤ) ⧸ Pi0 →* SPlus) (t' : SL(2, ℤ) ⧸ Gamma 2 →* SBar) : Prop :=
  ∀ g : SL(2, ℤ), t' g = toBar (t g)

lemma projBar_toBar (g : SL(2, ℤ)) {x : SPlus} (h : proj x = g) : projBar (toBar x) = g := by
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective x
  have h1 : y⁻¹ * g ∈ Pi0 := QuotientGroup.eq.1 h
  exact QuotientGroup.eq.2 (Pi0_le h1)

lemma exists_induced {t : SL(2, ℤ) ⧸ Pi0 →* SPlus} (ht : ∀ x, proj (t x) = x) :
    ∃ t' : SL(2, ℤ) ⧸ Gamma 2 →* SBar, (∀ x, projBar (t' x) = x) ∧ Induces t t' := by
  have h : ∀ g ∈ Gamma 2, (toBar.comp (t.comp (QuotientGroup.mk' Pi0))) g = 1 := by
    intro g hg
    change toBar (t (g : SL(2, ℤ) ⧸ Pi0)) = 1
    rcases (mem_gamma_two_iff g).1 hg with h | h
    · rw [(QuotientGroup.eq_one_iff (N := Pi0) g).2 (Pi0_eq ▸ h), map_one, map_one]
    · have : (g : SL(2, ℤ) ⧸ Pi0) = ((-1 : SL(2, ℤ)) : SL(2, ℤ) ⧸ Pi0) := by
        refine QuotientGroup.eq.2 ?_
        have h2 : g⁻¹ * -1 = (-g)⁻¹ := by rw [inv_neg, mul_neg_one]
        rw [h2]
        exact inv_mem (Pi0_eq ▸ h)
      rw [this, splitting_omega ht, toBar_omega]
  refine ⟨QuotientGroup.lift _ _ h, fun x => ?_, fun g => rfl⟩
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  exact projBar_toBar g (ht _)

/-- The end of the Proposition of page 115, for the discrete groups: the passage to the quotient by
`μ` is a bijection of the splittings of `𝔖⁺` over `H⁺` onto the splittings of `𝔖⁺/μ` over
`SL(2, ℤ)/Γ(2)`, that is `𝔖₃`. -/
@[montpellier "140-4, 115"]
theorem splittings_mod_mu :
    (∀ t : SL(2, ℤ) ⧸ Pi0 →* SPlus, (∀ x, proj (t x) = x) →
      ∃! t' : SL(2, ℤ) ⧸ Gamma 2 →* SBar, (∀ x, projBar (t' x) = x) ∧ Induces t t') ∧
    ∀ t' : SL(2, ℤ) ⧸ Gamma 2 →* SBar, (∀ x, projBar (t' x) = x) →
      ∃! t : SL(2, ℤ) ⧸ Pi0 →* SPlus, (∀ x, proj (t x) = x) ∧ Induces t t' := by
  have uniq {t : SL(2, ℤ) ⧸ Pi0 →* SPlus} {t₁ t₂ : SL(2, ℤ) ⧸ Gamma 2 →* SBar}
      (h₁ : Induces t t₁) (h₂ : Induces t t₂) : t₁ = t₂ := by
    ext g
    exact (h₁ g).trans (h₂ g).symm
  refine ⟨fun t ht => ?_, fun t' ht' => ?_⟩
  · obtain ⟨t', h1, h2⟩ := exists_induced ht
    exact ⟨t', ⟨h1, h2⟩, fun t₂ h => uniq h.2 h2⟩
  · obtain ⟨⟨t₀, ht₀⟩, hconj⟩ := proposition_p115
    obtain ⟨t₀', ht₀', hi₀⟩ := exists_induced ht₀
    obtain ⟨m', ⟨hm', hmt⟩, -⟩ := proposition_p108.2 t₀' t' ht₀' ht'
    obtain ⟨y, rfl⟩ : m' ∈ (toBar.comp inclM).range := by
      rw [show (toBar.comp inclM).range = projBar.ker from extBar.range_eq]
      exact hm'
    have hy : proj (inclM y) = 1 := by
      have : inclM y ∈ proj.ker := inclM_range ▸ ⟨y, rfl⟩
      exact this
    refine ⟨(MulAut.conj (inclM y)).toMonoidHom.comp t₀, ⟨fun x => ?_, fun g => ?_⟩, ?_⟩
    · change proj (inclM y * t₀ x * (inclM y)⁻¹) = x
      rw [map_mul, map_mul, map_inv, hy, one_mul, inv_one, mul_one, ht₀]
    · change _ = toBar (inclM y * t₀ g * (inclM y)⁻¹)
      rw [hmt, hi₀ g, map_mul, map_mul, map_inv]
      rfl
    · rintro t ⟨ht, hi⟩
      obtain ⟨m, ⟨hm, hmt₀⟩, -⟩ := hconj t₀ t ht₀ ht
      obtain ⟨z, rfl⟩ : m ∈ inclM.range := by
        rw [inclM_range]
        exact hm
      have hz : toBar (inclM z) = toBar (inclM y) := by
        refine (proposition_p108.2 t₀' t' ht₀' ht').unique ⟨?_, fun x => ?_⟩ ⟨hm', hmt⟩
        · have : toBar (inclM z) ∈ projBar.ker := extBar.range_eq ▸ ⟨z, rfl⟩
          exact this
        · obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
          rw [hi g, hmt₀, map_mul, map_mul, map_inv, hi₀ g]
      rw [toBar_injOn hz] at hmt₀
      ext x
      exact hmt₀ x

end Grothendieck.Folder140_4Splitting
