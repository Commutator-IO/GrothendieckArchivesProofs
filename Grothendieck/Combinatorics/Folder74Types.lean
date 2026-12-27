/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.Combinatorics.Folder74Orbits
import Grothendieck.Attr

/-!
# Folder 74: the types of triads, contiguous and « biliées » triads (pages 60–61)

`orb 0`, …, `orb 3` are the four orbits (of sizes `18`, `162`, `216`, `324`) of the group of the
trihexagon `T0` on the triads (`Folder74Orbits.page60_orbits`).

## Main results

* `page60_contig` (p. 60 b)): the two triads contiguous to (linked with) a triad of `orb 3` lie one
  in `orb 3` and one in `orb 1`; those of a triad of `orb 1` both in `orb 3`; those of `orb 2` in
  `orb 2`, those of `orb 0` in `orb 0`.
* `page61_triangles` (p. 61): the same holds for the two triads « biliées » with a given one, so a
  triangle of biliées triads is formed of three triads of `orb 0`, or two of `orb 3` and one of
  `orb 1`, or three of `orb 2`.

## Implementation notes

Read with p. 61 (« deux triades de type I et une de type II, ou de triades de type III ») and the
first sentence of p. 60 b), this gives type I = `orb 3` (324 triads), type II = `orb 1` (162),
type III = `orb 2` (216, the triads meeting each `X_α` in one line, as the bitriangles of type III
of p. 63 meet each `X_α` in a triangle). This attribution is a reading, not a Lean statement; it
is the only one under which the sentence of p. 60 b) on contiguous triads holds. Under it, a
hexagon of triads through a triad of type I is of type `(I, II, I, I, II, I)`, which differs from
the drawing of p. 60 as read, `(I, II, II, I, II, II)`; the hexagon drawn on p. 61 has four I
and two II.

The counts are computed on one triad of each orbit and moved by the group: `nbr_image`.

## References

* A. Grothendieck, folder 74, pp. 60–61; modernised reading `transcripts/74/74.modern.tex`
-/

@[expose] public section

namespace Grothendieck.Folder74Types

open Function Folder69 Folder69Skew Folder74Lines Folder74Counts Folder74Hexagons
  Folder74 Folder74Orders Folder74Groups Folder74Positions Folder74Trihexagon Folder74Orbits

instance (τ σ : Finset (Fin 27)) : Decidable (Linked τ σ) :=
  inferInstanceAs (Decidable (_ ∧ _))

theorem linked_image (g : C ≃g C) (τ σ : Finset (Fin 27)) :
    Linked (τ.image g) (σ.image g) ↔ Linked τ σ := by
  rw [Linked, Linked, Finset.disjoint_image g.injective, ← Finset.image_union]
  simp only [Finset.forall_mem_image, g.map_adj_iff]

theorem bidB_image (g : C ≃g C) (τ σ : Finset (Fin 27)) :
    BidB (τ.image g) (σ.image g) ↔ BidB τ σ := by
  rw [BidB, BidB, Finset.disjoint_image g.injective]
  simp only [Finset.forall_mem_image, Finset.filter_image,
    Finset.card_image_of_injective _ g.injective, g.map_adj_iff]

/-- The triads in relation `R` with `τ`. -/
def nbr (R : Finset (Fin 27) → Finset (Fin 27) → Prop) [∀ τ σ, Decidable (R τ σ)]
    (τ : Finset (Fin 27)) : Finset (Finset (Fin 27)) :=
  triads.filter (R τ)

theorem nbr_image (R : Finset (Fin 27) → Finset (Fin 27) → Prop) [∀ τ σ, Decidable (R τ σ)]
    (g : C ≃g C) (hR : ∀ τ σ, R (τ.image g) (σ.image g) ↔ R τ σ) (τ : Finset (Fin 27)) :
    nbr R (τ.image g) = (nbr R τ).image (Finset.image g) := by
  ext σ
  rw [nbr, nbr, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨hσ, hr⟩
    refine ⟨σ.image g.symm, Finset.mem_filter.2 ⟨image_mem_triads _ hσ, ?_⟩, symm_image g σ⟩
    rw [← hR, symm_image]
    exact hr
  · rintro ⟨σ', hσ', rfl⟩
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hσ'
    exact ⟨image_mem_triads g h1, (hR _ _).2 h2⟩

/-- The number of triads in relation `R` with `τ` lying in the orbit `orb j`. -/
def cnt (R : Finset (Fin 27) → Finset (Fin 27) → Prop) [∀ τ σ, Decidable (R τ σ)]
    (τ : Finset (Fin 27)) (j : Fin 4) : ℕ :=
  ((nbr R τ).filter fun σ => kap σ = vals j).card

theorem cnt_image (R : Finset (Fin 27) → Finset (Fin 27) → Prop) [∀ τ σ, Decidable (R τ σ)]
    {g : C ≃g C} (hg : g ∈ stabT) (hR : ∀ τ σ, R (τ.image g) (σ.image g) ↔ R τ σ)
    (τ : Finset (Fin 27)) (j : Fin 4) : cnt R (τ.image g) j = cnt R τ j := by
  rw [cnt, cnt, nbr_image R g hR, Finset.filter_image,
    Finset.card_image_of_injective _ (Finset.image_injective g.injective)]
  exact congrArg Finset.card (Finset.filter_congr fun σ _ => by rw [kap_image hg])

theorem cnt_orb (R : Finset (Fin 27) → Finset (Fin 27) → Prop) [∀ τ σ, Decidable (R τ σ)]
    (hR : ∀ g : C ≃g C, ∀ τ σ, R (τ.image g) (σ.image g) ↔ R τ σ) {i : Fin 4}
    {τ : Finset (Fin 27)} (hτ : τ ∈ orb i) (j : Fin 4) : cnt R τ j = cnt R (dec (root i)) j := by
  obtain ⟨g, hg, rfl⟩ := orb_sub hτ
  exact cnt_image R hg (hR g) _ j

/-- The table of the counts, the same for linked and for biliées triads. -/
def tab : Fin 4 → Fin 4 → ℕ := ![![2, 0, 0, 0], ![0, 0, 0, 2], ![0, 0, 2, 0], ![0, 1, 0, 1]]

theorem cnt_linked_root : ∀ i j, cnt Linked (dec (root i)) j = tab i j := by
  decide +kernel

theorem cnt_bidB_root : ∀ i j, cnt BidB (dec (root i)) j = tab i j := by
  decide +kernel

/-- **Page 60 b).** The triads contiguous to (linked with) a triad of `orb i` are distributed
among the orbits according to `tab`: for a triad of `orb 3` (type I), one of type I and one of
`orb 1` (type II), « l'une de type I, l'autre de type II ». -/
@[montpellier "74, 60"]
theorem page60_contig {i : Fin 4} {τ : Finset (Fin 27)} (hτ : τ ∈ orb i) (j : Fin 4) :
    ((triads.filter (Linked τ)).filter fun σ => σ ∈ orb j).card = tab i j := by
  rw [← cnt_linked_root i j, ← cnt_orb Linked linked_image hτ j, cnt, nbr]
  refine congrArg Finset.card (Finset.filter_congr fun σ hσ => ?_)
  rw [Finset.mem_filter] at hσ
  rw [triads_eq] at hσ
  obtain ⟨k, -, hk⟩ := Finset.mem_biUnion.1 hσ.1
  rw [kap_orb k σ hk]
  exact ⟨fun h => by rw [← vals_inj ((kap_orb k σ hk).symm.trans (kap_orb j σ h))],
    fun h => by rw [← vals_inj h]; exact hk⟩

/-- **Page 61.** The two triads « biliées » with a triad of `orb i` (`BidB`, equivalent to
`Bidisc` by `bidisc_iff`) are distributed among the orbits according to `tab`; hence a triangle of
biliées triads is formed of three triads of `orb 0` (contained in the `X_α`), or of two triads of
`orb 3` (type I) and one of `orb 1` (type II), or of three triads of `orb 2` (type III). -/
@[montpellier "74, 61"]
theorem page61_triangles {i : Fin 4} {τ : Finset (Fin 27)} (hτ : τ ∈ orb i) (j : Fin 4) :
    ((triads.filter (BidB τ)).filter fun σ => σ ∈ orb j).card = tab i j := by
  rw [← cnt_bidB_root i j, ← cnt_orb BidB bidB_image hτ j, cnt, nbr]
  refine congrArg Finset.card (Finset.filter_congr fun σ hσ => ?_)
  rw [Finset.mem_filter] at hσ
  rw [triads_eq] at hσ
  obtain ⟨k, -, hk⟩ := Finset.mem_biUnion.1 hσ.1
  rw [kap_orb k σ hk]
  exact ⟨fun h => by rw [← vals_inj ((kap_orb k σ hk).symm.trans (kap_orb j σ h))],
    fun h => by rw [← vals_inj h]; exact hk⟩

end Grothendieck.Folder74Types
