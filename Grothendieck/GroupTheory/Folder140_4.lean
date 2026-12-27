/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
import Grothendieck.Attr

/-!
# Folder 140-4, pages 65 and 185: `SL(2, ℤ/12)` and the surjections of `ℤ/3 * ℤ/2` onto `𝔖₃`

Folder 140-4 continues *La Longue Marche à travers la théorie de Galois* (his pages
650bis–787).

* **Page 65** (§ 51, « la tour de Fermat »), Proposition (115)–(117): the quotient
  `SL(2, ℤ)/Π[12] = SL(2, ℤ/12)` is `SL(2, ℤ/4) × SL(2, ℤ/3)`, of order `48 × 24`, and
  (117 a) `𝔰𝔩(2, 𝔽₂) ≃ Ker(SL(2, ℤ/4) → SL(2, ℤ/2))`, which is the Proposition of folder 140-2,
  page 567 (`Grothendieck.Folder140_2.sGammaEquiv`).
* **Page 185** (after his page 740, on page 184), Lemme: in
  `𝔖⁺_{0,3} = ⟨ρ, σ ∣ ρ³ = σ² = 1⟩`, a normal subgroup
  with quotient `𝔖₃` is `Π_{0,3}`; more precisely every surjective homomorphism
  `𝔖⁺_{0,3} → 𝔖₃` is conjugate to the canonical one. His proof uses the presentation: a
  homomorphism whose image has order `≥ 4` sends `ρ`, `σ` to elements of orders 3 and 2, and all
  such pairs in `𝔖₃` are conjugate.

The pages were located through the transcription of KokunoYumeto/grothendieck-longue-marche
(edition 18, `140-4_scan066`, `scan186`–`scan187`, AI-produced, checked by no person) and read
on the Montpellier facsimile; page numbers are ours (the archivists').

## Main results

* `sl12Equiv`: `SL(2, ℤ/12) ≃* SL(2, ℤ/4) × SL(2, ℤ/3)` (115), by the Chinese remainder theorem
  and Mathlib's `Matrix.SpecialLinearGroup.prodEquiv`;
* `card_sl4`, `card_sl3`, `card_sl12`: the orders `48`, `24` and `48 × 24` of (116);
* `S03`: `𝔖⁺_{0,3}`, the free product `ℤ/3 * ℤ/2`, with `rho` and `sigma`; `canonical`: the
  homomorphism to `𝔖₃` sending `ρ` to a 3-cycle and `σ` to a transposition;
* `lemme_p185`: every surjective homomorphism `p : 𝔖⁺_{0,3} → 𝔖₃` is `int(τ) ∘ canonical` for
  some `τ ∈ 𝔖₃`; `ker_eq_of_surjective`: its kernel is that of `canonical`, `Π_{0,3}`.

## Not formalised

The rest of the tower (116) (`Π^•_0`, `Π^•_{00}` and the Sylow 2-subgroup of `SL(2, ℤ/3)`, whose
reading is uncertain) and the tower (114) inside `SL(2, ℤ)`. That the kernel of `canonical` is
free of rank 2 is `Folder140_1GammaTwo.freeEquivKer`. The identification of `𝔖⁺_{0,3}` with
`PSL(2, ℤ)`, (4) of page 184, is in `Folder140_4PSL` (`s03EquivPSL`), from formal-papers'
PaperLib.

## References

* A. Grothendieck, cote 140-4, p. 65 (Proposition, (114)–(117)) and p. 185 (after his p. 740,
  Lemme); located via KokunoYumeto/grothendieck-longue-marche, edition 18;
  `docs/review/folder-140-inventory.md`
-/

@[expose] public section

namespace Grothendieck.Folder140_4

open Matrix

/-! ## `SL(2, ℤ/12)` (page 65) -/

/-- (115) of page 65: `SL(2, ℤ/12) ≃* SL(2, ℤ/4) × SL(2, ℤ/3)`. -/
@[montpellier "140-4, 65"]
noncomputable def sl12Equiv :
    SpecialLinearGroup (Fin 2) (ZMod 12) ≃*
      SpecialLinearGroup (Fin 2) (ZMod 4) × SpecialLinearGroup (Fin 2) (ZMod 3) :=
  (SpecialLinearGroup.mapEquiv (Fin 2)
    (ZMod.chineseRemainder (by norm_num : Nat.Coprime 4 3))).trans
    (SpecialLinearGroup.prodEquiv (Fin 2) (ZMod 4) (ZMod 3))

/-- (116) of page 65: `SL(2, ℤ/4)` has order 48. -/
@[montpellier "140-4, 65"]
theorem card_sl4 : Nat.card (SpecialLinearGroup (Fin 2) (ZMod 4)) = 48 := by
  rw [Nat.card_eq_fintype_card]
  decide

/-- (116) of page 65: `SL(2, ℤ/3)` has order 24. -/
@[montpellier "140-4, 65"]
theorem card_sl3 : Nat.card (SpecialLinearGroup (Fin 2) (ZMod 3)) = 24 := by
  rw [Nat.card_eq_fintype_card]
  decide

/-- (116) of page 65: `SL(2, ℤ/12)` has order `48 × 24`. -/
@[montpellier "140-4, 65"]
theorem card_sl12 : Nat.card (SpecialLinearGroup (Fin 2) (ZMod 12)) = 48 * 24 := by
  rw [Nat.card_congr sl12Equiv.toEquiv, Nat.card_prod, card_sl4, card_sl3]

/-! ## The surjections of `𝔖⁺_{0,3}` onto `𝔖₃` (page 185) -/

/-- `𝔖⁺_{0,3} = ⟨ρ, σ ∣ ρ³ = σ² = 1⟩ = ℤ/3 * ℤ/2`. -/
@[montpellier "140-4, 185"]
abbrev S03 : Type := Monoid.Coprod (Multiplicative (ZMod 3)) (Multiplicative (ZMod 2))

/-- The generator `ρ`, of order 3. -/
def rho : S03 := Monoid.Coprod.inl (Multiplicative.ofAdd 1)

/-- The generator `σ`, of order 2. -/
def sigma : S03 := Monoid.Coprod.inr (Multiplicative.ofAdd 1)

/-- The 3-cycle `0 → 1 → 2 → 0`. -/
def c3 : Equiv.Perm (Fin 3) := finRotate 3

/-- The transposition of `0` and `1`. -/
def t2 : Equiv.Perm (Fin 3) := Equiv.swap 0 1

lemma eq_ofAdd_one_pow {n : ℕ} [NeZero n] (x : Multiplicative (ZMod n)) :
    x = Multiplicative.ofAdd 1 ^ (Multiplicative.toAdd x).val := by
  rw [← ofAdd_nsmul, nsmul_one, ZMod.natCast_zmod_val]
  rfl

lemma hom_ext_zmod {n : ℕ} [NeZero n] {G : Type*} [Monoid G]
    {f g : Multiplicative (ZMod n) →* G}
    (h : f (Multiplicative.ofAdd 1) = g (Multiplicative.ofAdd 1)) : f = g :=
  MonoidHom.ext fun x => by rw [eq_ofAdd_one_pow x, map_pow, map_pow, h]

/-- Two homomorphisms from `𝔖⁺_{0,3}` agreeing on `ρ` and `σ` are equal. -/
lemma hom_ext_S03 {G : Type*} [Monoid G] {f g : S03 →* G} (h₁ : f rho = g rho)
    (h₂ : f sigma = g sigma) : f = g :=
  Monoid.Coprod.hom_ext (hom_ext_zmod h₁) (hom_ext_zmod h₂)

/-- `x ↦ c3 ^ x`, on `ℤ/3`. -/
def hom3 : Multiplicative (ZMod 3) →* Equiv.Perm (Fin 3) where
  toFun x := c3 ^ (Multiplicative.toAdd x).val
  map_one' := rfl
  map_mul' := by decide

/-- `x ↦ t2 ^ x`, on `ℤ/2`. -/
def hom2 : Multiplicative (ZMod 2) →* Equiv.Perm (Fin 3) where
  toFun x := t2 ^ (Multiplicative.toAdd x).val
  map_one' := rfl
  map_mul' := by decide

/-- The canonical homomorphism `𝔖⁺_{0,3} → 𝔖₃`, `ρ ↦ (0 1 2)`, `σ ↦ (0 1)`; its kernel is
`Π_{0,3}`. -/
@[montpellier "140-4, 185"]
def canonical : S03 →* Equiv.Perm (Fin 3) := Monoid.Coprod.lift hom3 hom2

lemma canonical_rho : canonical rho = c3 := rfl

lemma canonical_sigma : canonical sigma = t2 := rfl

lemma rho_pow_three : rho ^ 3 = 1 := by
  rw [rho, ← map_pow]
  exact (map_eq_one_iff _ Monoid.Coprod.inl_injective).2 (by decide)

lemma sigma_sq : sigma ^ 2 = 1 := by
  rw [sigma, ← map_pow]
  exact (map_eq_one_iff _ Monoid.Coprod.inr_injective).2 (by decide)

lemma card_range_le {G H : Type*} [Group G] [Group H] [Finite G] (f : G →* H) :
    Nat.card f.range ≤ Nat.card G :=
  Nat.card_le_card_of_surjective _ f.rangeRestrict_surjective

/-- A surjection onto `𝔖₃` does not kill `ρ`. -/
lemma rho_ne_one {p : S03 →* Equiv.Perm (Fin 3)} (hp : Function.Surjective p) : p rho ≠ 1 := by
  intro h
  have h1 : p.comp Monoid.Coprod.inl = 1 := hom_ext_zmod h
  have hr : p.range = (p.comp Monoid.Coprod.inr).range := by
    rw [Monoid.Coprod.range_eq, h1]
    simp
  have hle := card_range_le (p.comp Monoid.Coprod.inr)
  rw [← hr, MonoidHom.range_eq_top.2 hp, Subgroup.card_top, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card] at hle
  revert hle
  decide

/-- A surjection onto `𝔖₃` does not kill `σ`. -/
lemma sigma_ne_one {p : S03 →* Equiv.Perm (Fin 3)} (hp : Function.Surjective p) :
    p sigma ≠ 1 := by
  intro h
  have h1 : p.comp Monoid.Coprod.inr = 1 := hom_ext_zmod h
  have hr : p.range = (p.comp Monoid.Coprod.inl).range := by
    rw [Monoid.Coprod.range_eq, h1]
    simp
  have hle := card_range_le (p.comp Monoid.Coprod.inl)
  rw [← hr, MonoidHom.range_eq_top.2 hp, Subgroup.card_top, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card] at hle
  revert hle
  decide

lemma exists_conj : ∀ a b : Equiv.Perm (Fin 3), a ^ 3 = 1 ∧ a ≠ 1 ∧ b ^ 2 = 1 ∧ b ≠ 1 →
    ∃ τ : Equiv.Perm (Fin 3), τ * c3 * τ⁻¹ = a ∧ τ * t2 * τ⁻¹ = b := by
  decide

/-- The Lemme of page 185: every surjective homomorphism `𝔖⁺_{0,3} → 𝔖₃` is the canonical one
followed by an inner automorphism of `𝔖₃`. -/
@[montpellier "140-4, 185"]
theorem lemme_p185 (p : S03 →* Equiv.Perm (Fin 3)) (hp : Function.Surjective p) :
    ∃ τ : Equiv.Perm (Fin 3), p = (MulAut.conj τ).toMonoidHom.comp canonical := by
  obtain ⟨τ, h1, h2⟩ := exists_conj (p rho) (p sigma)
    ⟨by rw [← map_pow, rho_pow_three, map_one], rho_ne_one hp,
      by rw [← map_pow, sigma_sq, map_one], sigma_ne_one hp⟩
  refine ⟨τ, hom_ext_S03 ?_ ?_⟩
  · simp [canonical_rho, h1]
  · simp [canonical_sigma, h2]

/-- The Lemme of page 185: a normal subgroup of `𝔖⁺_{0,3}` with quotient `𝔖₃`, that is the
kernel of a surjection onto `𝔖₃`, is the kernel `Π_{0,3}` of the canonical homomorphism. -/
@[montpellier "140-4, 185"]
theorem ker_eq_of_surjective (p : S03 →* Equiv.Perm (Fin 3)) (hp : Function.Surjective p) :
    p.ker = canonical.ker := by
  obtain ⟨τ, rfl⟩ := lemme_p185 p hp
  ext x
  simp [MonoidHom.mem_ker]

end Grothendieck.Folder140_4
