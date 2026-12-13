/-
Copyright (c) 2026 GrothendieckArchivesProofs contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GrothendieckArchivesProofs contributors
-/
module

public import Mathlib
import Grothendieck.Attr

/-!
# Alderliefste, hexagon:2612.00006: the 96 generating pairs of `𝔄₄`

Alderliefste (AI-produced research programme; not checked by a human), *Grothendieck's
elementary operations on the free profinite group of rank two: continuum index by Roman'kov's
theorem and index nine on tetrahedral pairs*, hexagon:2612.00006, version 4 of 11 December 2026 (https://hexagonmath.org/2612.00006v4; the statements used here are those of
version 3, https://hexagonmath.org/2612.00006v3, unchanged in version 4, which cites Lubotzky,
Prop. 7.3, for the lifting lemma instead of proving it): the counts of Theorem `thm-A4` and Lemma
`lem-A4counts` (Section 5, « The tetrahedral operation group »), which are already in versions 1
and 2.

Montpellier folder **85**, page 89 (the paper's « scans 089–091 » are pages 88–90), in the
reading of Commutator-IO/grothendieck-project (`transcripts/85/85.modern.tex`, « Les `96`
systèmes du tétraèdre ; l'exposant `N` (pages 89 et 90) »): the group of elementary operations
acts on the `72 + 24 = 96` Schwarz systems of `H ≃ 𝔄₄`, on `Sch(H)/H`, which has `8` elements,
and modulo `Aut(H) ≃ 𝔖₄` there remain `4`, of types `(3,3,2)`, `(3,2,3)`, `(2,3,3)`, `(3,3,3)`.
The reading's footnote says « Les nombres `96`, `8` et `4` sont confirmés par énumération »; this
file is that enumeration, checked by the kernel. No finding row of `src/content/findings.ts`
covers this page yet. (Issue #107 placed these counts in folder 70, pp. 88–89; they are in
folder 85, as the paper says.)

A Schwarz system of `H` is a generating triple `(ρ₀, ρ₁, ρ₂)` of product one, that is a
generating pair `(A, B)` with `ρ₂ = (AB)⁻¹`; its type is the triple of orders.

## Main results

* `closure_eq_top_iff`: a pair of `𝔄₄` generates it iff it does not commute (`lem-A4counts`
  asks moreover for a nonzero multiplier vector, which non-commutation implies).
* `card_genPair`: `96` generating pairs.
* `card_type`, `type_mem`: each of the four types `(3,3,2)`, `(3,2,3)`, `(2,3,3)`, `(3,3,3)`
  occurs `24` times, and there is no other.
* `card_inner`: `8` classes modulo simultaneous conjugation by `𝔄₄`.
* `conjNormal_bijective`: every automorphism of `𝔄₄` is conjugation by a unique element of
  `𝔖₄`, so `Aut(𝔄₄) ≃ 𝔖₄` (`lem-A4counts`).
* `card_aut`: `4` classes modulo `Aut(𝔄₄)`.

All as the paper and the page state them: no discrepancy.

## Not formalised

The three elementary images of Theorem `thm-A4` (`I ⋊ AGL₂(𝔽₃)` of order `110592` on the `96`
pairs, `GL₂(𝔽₃)` on the `8` classes, `PGL₂(𝔽₃) ≃ 𝔖₄` on the `4`), the image of `Aut(F̂₂)` of order
`995328` and the index nine.

## References

* Alderliefste, hexagon:2612.00006 v4 (= v3), Theorem `thm-A4`, Lemma `lem-A4counts`.
* A. Grothendieck, folder 85, p. 89; modernised reading `transcripts/85/85.modern.tex`.
-/

@[expose] public section

namespace Grothendieck.Alderliefste2612_00006

open Equiv

/-! ### Generating pairs and the two actions -/

section General

variable (G : Type*) [Group G]

/-- The generating pairs `(A, B)` of `G`, that is the Schwarz systems `(A, B, (AB)⁻¹)`. -/
def GenPair : Type _ := {p : G × G // Subgroup.closure {p.1, p.2} = ⊤}

variable {G}

theorem closure_map (φ : MulAut G) (a b : G) :
    Subgroup.closure {φ a, φ b} = (Subgroup.closure {a, b}).map φ.toMonoidHom := by
  rw [MonoidHom.map_closure, Set.image_pair]; rfl

/-- `Aut(G)` acts on the generating pairs. -/
instance : MulAction (MulAut G) (GenPair G) where
  smul φ p := ⟨(φ p.val.1, φ p.val.2), by
    rw [closure_map, p.property, Subgroup.map_top_of_surjective _ φ.surjective]⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

theorem smul_val (φ : MulAut G) (p : GenPair G) : (φ • p).val = (φ p.val.1, φ p.val.2) := rfl

/-- `G` acts on its generating pairs by simultaneous conjugation. -/
instance : MulAction G (GenPair G) := MulAction.compHom _ MulAut.conj

theorem conj_smul_val (g : G) (p : GenPair G) :
    (g • p).val = (g * p.val.1 * g⁻¹, g * p.val.2 * g⁻¹) := rfl

/-- Counting orbits by representatives. -/
theorem card_orbitRel_quotient {M X : Type*} [Group M] [MulAction M X] {k : ℕ} (r : Fin k → X)
    (hsurj : ∀ x, ∃ i, ∃ g : M, g • r i = x) (hinj : ∀ i j, ∀ g : M, g • r i = r j → i = j) :
    Nat.card (MulAction.orbitRel.Quotient M X) = k := by
  let f : Fin k → MulAction.orbitRel.Quotient M X := fun i => Quotient.mk'' (r i)
  have hf : Function.Bijective f := by
    refine ⟨fun i j h => ?_, fun q => ?_⟩
    · obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.1
        (MulAction.orbitRel_apply.1 (Quotient.exact h.symm))
      exact hinj i j g hg
    · obtain ⟨x, rfl⟩ := Quotient.mk''_surjective q
      obtain ⟨i, g, rfl⟩ := hsurj x
      exact ⟨i, Quotient.sound (MulAction.orbitRel_apply.2 ⟨g⁻¹, inv_smul_smul g _⟩)⟩
  rw [← Nat.card_eq_of_bijective f hf, Nat.card_eq_fintype_card, Fintype.card_fin]

end General

/-! ### `𝔄₄` -/

/-- `𝔄₄`, the group of the oriented tetrahedron. -/
abbrev A : Type := alternatingGroup (Fin 4)

theorem card_A : Nat.card A = 12 := by
  rw [Nat.card_eq_fintype_card]; decide

/-- `x₀ = (0 1)(2 3)`. -/
def x₀ : A := ⟨swap 0 1 * swap 2 3, Perm.mem_alternatingGroup.2 (by decide)⟩

/-- `y₀ = (0 1 2)`. -/
def y₀ : A := ⟨swap 0 1 * swap 1 2, Perm.mem_alternatingGroup.2 (by decide)⟩

/-- For a non-commuting pair, seven short words are pairwise distinct. -/
theorem nodup_words : ∀ a b : A, a * b ≠ b * a →
    [a, b, a * a, b * b, a * b, b * a, a * b * (a * b)].Nodup := by
  decide

theorem closure_eq_top_of_ne {a b : A} (h : a * b ≠ b * a) : Subgroup.closure {a, b} = ⊤ := by
  set H := Subgroup.closure ({a, b} : Set A)
  have ha : a ∈ H := Subgroup.subset_closure (by simp)
  have hb : b ∈ H := Subgroup.subset_closure (by simp)
  set l := [a, b, a * a, b * b, a * b, b * a, a * b * (a * b)]
  have hl : (↑l.toFinset : Set A) ⊆ H := by
    intro x hx
    simp only [l, List.coe_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [H, mul_mem, ha, hb]
  have h7 : 7 ≤ Nat.card H :=
    calc 7 = l.toFinset.card := (List.toFinset_card_of_nodup (nodup_words a b h)).symm
      _ = (↑l.toFinset : Set A).ncard := (Set.ncard_coe_finset _).symm
      _ ≤ (H : Set A).ncard := Set.ncard_le_ncard hl (Set.toFinite _)
      _ = Nat.card H := (Nat.card_coe_set_eq (H : Set A)).symm
  have hdvd : Nat.card H ∣ 12 := card_A ▸ Subgroup.card_subgroup_dvd_card H
  have h12 : Nat.card H = Nat.card A := by
    rw [card_A]
    have := Nat.le_of_dvd (by norm_num) hdvd
    interval_cases h : Nat.card H <;> simp_all
  exact Subgroup.card_eq_iff_eq_top H |>.1 h12

/-- **`lem-A4counts`.** A pair of `𝔄₄` generates it iff it does not commute. -/
@[montpellier "85, 89"]
theorem closure_eq_top_iff (a b : A) : Subgroup.closure {a, b} = ⊤ ↔ a * b ≠ b * a := by
  refine ⟨fun h hab => ?_, closure_eq_top_of_ne⟩
  have hc : ({a, b} : Set A).Pairwise Commute := Set.pairwise_pair.2 fun _ => ⟨hab, hab.symm⟩
  have hcc := Subgroup.closure_le_centralizer_centralizer ({a, b} : Set A)
  have := Set.centralizer_centralizer_comm_of_comm hc x₀ (hcc (h ▸ Subgroup.mem_top _)) y₀
    (hcc (h ▸ Subgroup.mem_top _))
  exact absurd this (by decide)

theorem genPair_iff (p : A × A) : Subgroup.closure {p.1, p.2} = ⊤ ↔ p.1 * p.2 ≠ p.2 * p.1 :=
  closure_eq_top_iff _ _

/-- The generating pairs of `𝔄₄` as the non-commuting pairs. -/
def genPairEquiv : GenPair A ≃ {p : A × A // p.1 * p.2 ≠ p.2 * p.1} :=
  Equiv.subtypeEquivRight genPair_iff

set_option maxRecDepth 10000 in
/-- **`96` generating pairs**, the `72 + 24 = 96` Schwarz systems of page 89. -/
@[montpellier "85, 89"]
theorem card_genPair : Nat.card (GenPair A) = 96 := by
  rw [Nat.card_congr genPairEquiv, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

/-! ### Types -/

/-- The order of an element of `𝔄₄`, computed. -/
def ord (x : A) : ℕ := if x = 1 then 1 else if x * x = 1 then 2 else 3

theorem orderOf_eq_ord (x : A) : orderOf x = ord x := by
  have h : ∀ x : A, x = 1 ∨ (x ≠ 1 ∧ x * x = 1) ∨ (x ≠ 1 ∧ x * x ≠ 1 ∧ x * x * x = 1) := by
    decide
  rcases h x with h1 | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · simp [ord, h1]
  · rw [show ord x = 2 by simp [ord, h1, h2]]
    exact orderOf_eq_prime (by rw [sq, h2]) h1
  · rw [show ord x = 3 by simp [ord, h1, h2]]
    exact orderOf_eq_prime (by rw [pow_succ, sq, h3]) h1

/-- The type of a Schwarz system `(A, B, (AB)⁻¹)`: the orders of its three entries. -/
noncomputable def type (p : GenPair A) : ℕ × ℕ × ℕ :=
  (orderOf p.val.1, orderOf p.val.2, orderOf (p.val.1 * p.val.2)⁻¹)

theorem type_eq (p : GenPair A) :
    type p = (ord p.val.1, ord p.val.2, ord (p.val.1 * p.val.2)⁻¹) := by
  simp only [type, orderOf_eq_ord]

/-- The four types of page 89. -/
def types : List (ℕ × ℕ × ℕ) := [(3, 3, 2), (3, 2, 3), (2, 3, 3), (3, 3, 3)]

/-- Every Schwarz system of `𝔄₄` has one of the four types. -/
@[montpellier "85, 89"]
theorem type_mem (p : GenPair A) : type p ∈ types := by
  rw [type_eq]
  obtain ⟨⟨a, b⟩, h⟩ := p
  have key : ∀ a b : A, a * b ≠ b * a → (ord a, ord b, ord (a * b)⁻¹) ∈ types := by decide
  exact key a b ((genPair_iff _).1 h)

/-- **Each type occurs `24` times** (`thm-A4`). -/
@[montpellier "85, 89"]
theorem card_type (t : ℕ × ℕ × ℕ) (ht : t ∈ types) :
    Nat.card {p : GenPair A // type p = t} = 24 := by
  simp only [type_eq]
  refine (Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter
    (fun p : A × A => Subgroup.closure {p.1, p.2} = ⊤)
    (fun p => (ord p.1, ord p.2, ord (p.1 * p.2)⁻¹) = t))).trans ?_
  simp only [genPair_iff]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  revert t; decide

/-! ### Classes -/

/-- Representatives of the eight inner classes, two of each type. -/
def innerRep : Fin 8 → A × A :=
  ![(y₀ * y₀ * x₀, y₀), (x₀ * y₀, y₀ * x₀ * y₀), (y₀ * y₀ * x₀, x₀), (x₀ * y₀, x₀),
    (x₀, y₀ * y₀ * x₀), (x₀, x₀ * y₀), (y₀ * y₀ * x₀, y₀ * x₀ * y₀), (x₀ * y₀, y₀)]

theorem innerRep_ne (i : Fin 8) :
    (innerRep i).1 * (innerRep i).2 ≠ (innerRep i).2 * (innerRep i).1 := by
  revert i; decide

/-- **`8` classes modulo simultaneous conjugation** (`Sch(H)/H` of page 89). -/
@[montpellier "85, 89"]
theorem card_inner : Nat.card (MulAction.orbitRel.Quotient A (GenPair A)) = 8 := by
  refine card_orbitRel_quotient
    (fun i => ⟨innerRep i, (genPair_iff _).2 (innerRep_ne i)⟩) ?_ ?_
  · rintro ⟨⟨a, b⟩, h⟩
    rw [genPair_iff] at h
    have key : ∀ a b : A, a * b ≠ b * a → ∃ i, ∃ g : A,
        g * (innerRep i).1 * g⁻¹ = a ∧ g * (innerRep i).2 * g⁻¹ = b := by decide
    obtain ⟨i, g, h1, h2⟩ := key a b h
    exact ⟨i, g, Subtype.ext (Prod.ext h1 h2)⟩
  · intro i j g h
    have key : ∀ i j, ∀ g : A, g * (innerRep i).1 * g⁻¹ = (innerRep j).1 →
        g * (innerRep i).2 * g⁻¹ = (innerRep j).2 → i = j := by decide
    exact key i j g (congrArg (·.val.1) h) (congrArg (·.val.2) h)

/-- Conjugation by `𝔖₄` on `𝔄₄`. -/
abbrev conjS : Perm (Fin 4) →* MulAut A := MulAut.conjNormal

theorem conjS_apply (c : Perm (Fin 4)) (x : A) : (conjS c x : Perm (Fin 4)) = c * x * c⁻¹ :=
  MulAut.conjNormal_apply c x

theorem closure_x₀_y₀ : Subgroup.closure {x₀, y₀} = ⊤ :=
  (closure_eq_top_iff _ _).2 (by decide)

/-- **`Aut(𝔄₄) ≃ 𝔖₄`** (`lem-A4counts`): every automorphism of `𝔄₄` is conjugation by a unique
element of `𝔖₄`. -/
@[montpellier "85, 89"]
theorem conjNormal_bijective : Function.Bijective conjS := by
  refine ⟨fun c d h => ?_, fun φ => ?_⟩
  · have key : ∀ c d : Perm (Fin 4), (∀ x : A, c * x * c⁻¹ = d * x * d⁻¹) → c = d := by decide
    exact key c d fun x => by rw [← conjS_apply, ← conjS_apply, h]
  · have key : ∀ a b : A, a * a = 1 ∧ a ≠ 1 ∧ b * b * b = 1 ∧ b ≠ 1 →
        ∃ c : Perm (Fin 4), c * (x₀ : Perm (Fin 4)) * c⁻¹ = a ∧
          c * (y₀ : Perm (Fin 4)) * c⁻¹ = b := by
      decide
    have hx : φ x₀ * φ x₀ = 1 := by
      rw [← map_mul]; exact (map_eq_one_iff φ φ.injective).2 (by decide)
    have hy : φ y₀ * φ y₀ * φ y₀ = 1 := by
      rw [← map_mul, ← map_mul]; exact (map_eq_one_iff φ φ.injective).2 (by decide)
    obtain ⟨c, hc1, hc2⟩ := key (φ x₀) (φ y₀) ⟨hx,
      (map_ne_one_iff φ φ.injective).2 (by decide), hy,
      (map_ne_one_iff φ φ.injective).2 (by decide)⟩
    refine ⟨c, MulEquiv.toMonoidHom_injective
      (MonoidHom.eq_of_eqOn_dense closure_x₀_y₀ ?_)⟩
    rintro x (rfl | rfl) <;> apply Subtype.ext
    · exact (conjS_apply c x₀).trans hc1
    · exact (conjS_apply c y₀).trans hc2

/-- Representatives of the four classes modulo `Aut(𝔄₄)`, one of each type. -/
def autRep : Fin 4 → A × A :=
  ![(y₀ * y₀ * x₀, y₀), (y₀ * y₀ * x₀, x₀), (x₀, y₀ * y₀ * x₀), (y₀ * y₀ * x₀, y₀ * x₀ * y₀)]

theorem autRep_ne (i : Fin 4) : (autRep i).1 * (autRep i).2 ≠ (autRep i).2 * (autRep i).1 := by
  revert i; decide

/-- **`4` classes modulo `Aut(𝔄₄) ≃ 𝔖₄`**, of types `(3,3,2)`, `(3,2,3)`, `(2,3,3)`, `(3,3,3)`
(page 89). -/
@[montpellier "85, 89"]
theorem card_aut : Nat.card (MulAction.orbitRel.Quotient (MulAut A) (GenPair A)) = 4 := by
  refine card_orbitRel_quotient (fun i => ⟨autRep i, (genPair_iff _).2 (autRep_ne i)⟩) ?_ ?_
  · rintro ⟨⟨a, b⟩, h⟩
    rw [genPair_iff] at h
    have key : ∀ a b : A, a * b ≠ b * a → ∃ i, ∃ c : Perm (Fin 4),
        c * (autRep i).1 * c⁻¹ = a ∧ c * (autRep i).2 * c⁻¹ = b := by decide
    obtain ⟨i, c, h1, h2⟩ := key a b h
    exact ⟨i, conjS c, Subtype.ext (Prod.ext (Subtype.ext ((conjS_apply _ _).trans h1))
      (Subtype.ext ((conjS_apply _ _).trans h2)))⟩
  · intro i j φ h
    obtain ⟨c, rfl⟩ := conjNormal_bijective.2 φ
    have key : ∀ i j, ∀ c : Perm (Fin 4), c * (autRep i).1 * c⁻¹ = (autRep j).1 →
        c * (autRep i).2 * c⁻¹ = (autRep j).2 → i = j := by decide
    exact key i j c ((conjS_apply _ _).symm.trans (congrArg (fun p => (p.val.1 : Perm (Fin 4))) h))
      ((conjS_apply _ _).symm.trans (congrArg (fun p => (p.val.2 : Perm (Fin 4))) h))

end Grothendieck.Alderliefste2612_00006
