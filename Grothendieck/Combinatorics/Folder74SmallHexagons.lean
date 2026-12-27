/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.Combinatorics.Folder74Positions
import Grothendieck.Attr

/-!
# Folder 74: small hexagons and triads (pages 64, 73)

A *small hexagon* is a hexagon of lines; `lev2 τ`, the six lines linked to exactly two lines of
a triad `τ`, is one (`Folder74Lines.page64_hbar`), and `paveOf τ = τ ∪ lev2 τ` is the unique pavé
containing `τ` (`Folder74Counts.page63`).

## Main results

* `page64_inverse` (p. 64): the inverse bijection hexagons → triads: `τ` is the set of lines off
  `lev2 τ` linked to exactly four of its lines; the two lines of `lev2 τ` not linked to a line of
  `τ` are opposite (not linked, no common neighbour in the hexagon), and the three lines of `τ`
  give the three diagonals.
* `page73_hex` (p. 73): a small hexagon `h = t ∪ t'` formed of two parallel triads lies in a unique
  pavé `P`; `t'' = P ∖ h` is the third parallel triad, and its lines correspond to the diagonals
  of `h`: each is linked to all of `h` but an opposite pair.

## Implementation notes

The kernel computes on `τ₀ = {0, 1, 2}`; the statements are moved by automorphisms.

## References

* A. Grothendieck, folder 74, pp. 64, 73; modernised reading `transcripts/74/74.modern.tex`
-/

@[expose] public section

namespace Grothendieck.Folder74SmallHexagons

open Function Folder69 Folder69Skew Folder74Lines Folder74Counts Folder74Hexagons Folder74Positions

/-- `S` is a pair of opposite vertices of the hexagon `Y`: not linked, with no common neighbour
in `Y`. -/
def OppPair (Y S : Finset (Fin 27)) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ¬ C.Adj a b ∧ ∀ w ∈ Y, ¬ (C.Adj a w ∧ C.Adj b w)

instance (Y S : Finset (Fin 27)) : Decidable (OppPair Y S) := by
  unfold OppPair
  infer_instance

/-- The lines of `Y` not linked to `z`. -/
def nl (Y : Finset (Fin 27)) (z : Fin 27) : Finset (Fin 27) := Y.filter fun y => ¬ C.Adj z y

theorem nl_image (h : C ≃g C) (Y : Finset (Fin 27)) (z : Fin 27) :
    nl (Y.image h) (h z) = (nl Y z).image h := by
  rw [nl, nl, Finset.filter_image]
  exact congrArg (Finset.image h) (Finset.filter_congr fun _ _ => not_congr h.map_adj_iff)

theorem oppPair_image (h : C ≃g C) (Y S : Finset (Fin 27)) :
    OppPair (Y.image h) (S.image h) ↔ OppPair Y S := by
  unfold OppPair
  simp only [Finset.forall_mem_image, h.injective.ne_iff, h.map_adj_iff]

/-- The statement of p. 64 for one triad. -/
def Inv64 (τ : Finset (Fin 27)) : Prop :=
  (∀ z, (z ∉ lev2 τ ∧ ((lev2 τ).filter (C.Adj z)).card = 4) ↔ z ∈ τ) ∧
    (∀ z ∈ τ, (nl (lev2 τ) z).card = 2 ∧ OppPair (lev2 τ) (nl (lev2 τ) z)) ∧
    ∀ z ∈ τ, ∀ z' ∈ τ, nl (lev2 τ) z = nl (lev2 τ) z' → z = z'

instance (τ : Finset (Fin 27)) : Decidable (Inv64 τ) := by
  unfold Inv64
  infer_instance

theorem inv64_τ₀ : Inv64 τ₀ := by
  decide +kernel

theorem inv64_image (h : C ≃g C) (τ : Finset (Fin 27)) : Inv64 (τ.image h) ↔ Inv64 τ := by
  unfold Inv64
  rw [lev2_image, h.surjective.forall, Finset.forall_mem_image, Finset.forall_mem_image]
  simp only [Finset.forall_mem_image, nl_image, oppPair_image, h.injective.mem_finset_image,
    Finset.filter_image, h.map_adj_iff, Finset.card_image_of_injective _ h.injective,
    (Finset.image_injective h.injective).eq_iff, h.injective.eq_iff]

/-- **Page 64.** The inverse of the bijection triads → hexagons, `τ ↦ lev2 τ`: the triad `τ` is
the set of the lines off the hexagon linked to exactly four of its lines; each of them is not
linked to two opposite lines of the hexagon, and the three lines of `τ` give three different
diagonals. -/
@[montpellier "74, 64"]
theorem page64_inverse {τ : Finset (Fin 27)} (hτ : τ ∈ triads) : Inv64 τ := by
  obtain ⟨h, rfl⟩ := triad_transitive hτ
  exact (inv64_image h τ₀).2 inv64_τ₀

/-- The statement of p. 73 for two triads. -/
def Hex73 (t u : Finset (Fin 27)) : Prop :=
  paveOf t \ (t ∪ u) ∈ triads ∧
    (∀ z ∈ paveOf t \ (t ∪ u), (nl (t ∪ u) z).card = 2 ∧ OppPair (t ∪ u) (nl (t ∪ u) z)) ∧
    ∀ z ∈ paveOf t \ (t ∪ u), ∀ z' ∈ paveOf t \ (t ∪ u), nl (t ∪ u) z = nl (t ∪ u) z' → z = z'

instance (t u : Finset (Fin 27)) : Decidable (Hex73 t u) := by
  unfold Hex73
  infer_instance

theorem hex73_image (h : C ≃g C) (t u : Finset (Fin 27)) :
    Hex73 (t.image h) (u.image h) ↔ Hex73 t u := by
  unfold Hex73
  rw [paveOf_image, ← Finset.image_union, ← Finset.image_sdiff _ _ h.injective,
    image_mem_triads_iff]
  simp only [Finset.forall_mem_image, nl_image, oppPair_image,
    Finset.card_image_of_injective _ h.injective, (Finset.image_injective h.injective).eq_iff,
    h.injective.eq_iff]

theorem hex73_τ₀ : ∀ a ∈ lev2 τ₀, ∀ b ∈ lev2 τ₀, ∀ c ∈ lev2 τ₀,
    (∀ x ∈ ({a, b, c} : Finset (Fin 27)), ∀ y ∈ ({a, b, c} : Finset (Fin 27)), ¬ C.Adj x y) →
    ({a, b, c} : Finset (Fin 27)).card = 3 → Hex73 τ₀ {a, b, c} := by
  decide +kernel

/-- **Page 73.** A small hexagon `h = t ∪ t'`, formed of two disjoint triads (each line of `h`
linked to exactly two lines of `h`), lies in a unique pavé `P`, the pavé of `t`; `t'' = P ∖ h` is
a triad, the third parallel triad, and its lines correspond to the diagonals of `h`: each is not
linked to exactly two lines of `h`, opposite, and different lines give different diagonals. -/
@[montpellier "74, 73"]
theorem page73_hex {t u : Finset (Fin 27)} (ht : t ∈ triads) (hu : u ∈ triads)
    (hd : Disjoint t u) (hh : ∀ x ∈ t ∪ u, ((t ∪ u).filter (C.Adj x)).card = 2) :
    paves.filter (t ∪ u ⊆ ·) = {paveOf t} ∧ Hex73 t u := by
  have hsub : u ⊆ lev2 t := fun x hx => by
    have h2 := hh x (Finset.mem_union_right _ hx)
    rw [Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hd)]
      at h2
    have h0 : u.filter (C.Adj x) = ∅ :=
      Finset.filter_eq_empty_iff.2 fun y hy => (mem_triads.1 hu).2 x hx y hy
    rw [h0, Finset.card_empty, add_zero] at h2
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.disjoint_right.1 hd hx, h2⟩
  have hP : t ∪ u ⊆ paveOf t := Finset.union_subset_union (subset_refl t) hsub
  refine ⟨?_, ?_⟩
  · ext P
    rw [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hP', hs⟩
      exact (page63 t ht P).1 ⟨hP', Finset.union_subset_left hs⟩
    · rintro rfl
      exact ⟨((page63 t ht _).2 rfl).1, hP⟩
  · obtain ⟨h, rfl⟩ := triad_transitive ht
    have hu' : u = (u.image h.symm).image h := (symm_image h u).symm
    rw [hu', hex73_image]
    have hs' : u.image h.symm ⊆ lev2 τ₀ := by
      rw [hu', lev2_image, Finset.image_subset_image_iff h.injective] at hsub
      exact hsub
    have ht' : u.image h.symm ∈ triads := image_mem_triads _ hu
    obtain ⟨a, b, c, -, -, -, e⟩ := Finset.card_eq_three.1 (mem_triads.1 ht').1
    have mem : ∀ x ∈ ({a, b, c} : Finset (Fin 27)), x ∈ lev2 τ₀ := fun x hx => hs' (e ▸ hx)
    rw [e] at ht' ⊢
    exact hex73_τ₀ a (mem a (by simp only [Finset.mem_insert, true_or]))
      b (mem b (by simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]))
      c (mem c (by simp only [Finset.mem_insert, Finset.mem_singleton, or_true]))
      (mem_triads.1 ht').2 (mem_triads.1 ht').1

end Grothendieck.Folder74SmallHexagons
