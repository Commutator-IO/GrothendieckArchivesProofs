/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.Combinatorics.Folder74Positions
import Grothendieck.Attr
import LeanPool.TwentySevenLines.Squares

/-!
# Folder 74: squares in a pavé (pages 81–85)

`X` is a pavé (a grid `3 × 3`) of the cubic graph `Folder69.C`. A *square* of `X` is an induced
4-cycle: four vertices each linked to exactly two of the others.

## Main results

* `page81_squares`: the squares of `X` are the sets `X ∖ star X a`, `a ∈ X` (two rows and two
  columns), and `page81_centre`: `a` is the *centre* of its square, the only vertex of `X` outside
  it linked to none of its vertices; so squares and vertices correspond.
* `page81_triad`: two non-linked vertices of `X` lie in a unique triad of `X`.
* `page84_antisquares`, `page85_four`, `page85_square`: the anti-squares (sums of two segments)
  of `X` are the `star X a ∖ {a}`, so `C ↦ X ∖ (C ∪ {centre})` is a bijection from the squares
  onto the anti-squares; an anti-square lies in exactly four pavés, a square in only one.
* `page82_sides`, `page82_opp`: the four vertices of `Y = X ∖ (C ∪ {a})` (`C` the square of
  centre `a`) are linked to `a` and each to exactly two vertices of `C`, which form a side; two
  vertices of `Y` are linked if and only if their sides are opposite (disjoint).

## Implementation notes

The kernel computes on `X₀`; the general statements are moved by automorphisms.

## Not formalised

The isomorphisms `Car_d ≃ tria pt`, `Car_s ≃ tria ép` and the diagram of the sets of hexagons;
the universal property `Pl(Pav(C), 𝒳) ≃ Pl(C, 𝒳)` and `Pav(C)° ≃ Pav(C*)` of p. 84.

## References

* A. Grothendieck, folder 74, pp. 81–85; modernised reading `transcripts/74/74.modern.tex`
* lean-pool, `LeanPool.TwentySevenLines` (the proofs taken from there)
-/

@[expose] public section

namespace Grothendieck.Folder74Squares

open Folder69 Folder69Skew Folder74Lines Folder74Counts Folder74Hexagons Folder74Positions

/-- An induced 4-cycle: four vertices, each linked to exactly two of the others. -/
def IsSquare (S : Finset (Fin 27)) : Prop :=
  S.card = 4 ∧ ∀ x ∈ S, (S.filter (C.Adj x)).card = 2

instance : DecidablePred IsSquare := fun _ => inferInstanceAs (Decidable (_ ∧ _))

theorem fimg (h : C ≃g C) (S : Finset (Fin 27)) (y : Fin 27) :
    (S.image h).filter (C.Adj (h y)) = (S.filter (C.Adj y)).image h :=
  LeanPool.TwentySevenLines.filter_adj_image h S y

theorem isSquare_image (h : C ≃g C) (S : Finset (Fin 27)) :
    IsSquare (S.image h) ↔ IsSquare S :=
  LeanPool.TwentySevenLines.isSquare_image h S

theorem sq_img (h : C ≃g C) (X : Finset (Fin 27)) (a : Fin 27) :
    X.image h \ star (X.image h) (h a) = (X \ star X a).image h := by
  rw [star_image, Finset.image_sdiff _ _ h.injective]

theorem y_img (h : C ≃g C) (X : Finset (Fin 27)) (a : Fin 27) :
    (star (X.image h) (h a)).erase (h a) = ((star X a).erase a).image h := by
  rw [star_image, Finset.image_erase h.injective]

theorem sq_X₀ : ∀ p ∈ X₀, ∀ q ∈ X₀, ∀ r ∈ X₀, ∀ s ∈ X₀,
    (insert p {q, r, s} : Finset (Fin 27)).card = 4 →
    (∀ x ∈ (insert p {q, r, s} : Finset (Fin 27)),
      ((insert p {q, r, s} : Finset (Fin 27)).filter (C.Adj x)).card = 2) →
    ∃ a ∈ X₀, (insert p {q, r, s} : Finset (Fin 27)) = X₀ \ star X₀ a := by
  decide +kernel

theorem reg_sq_X₀ :
    ∀ a ∈ X₀, ∀ x ∈ X₀ \ star X₀ a, ((X₀ \ star X₀ a).filter (C.Adj x)).card = 2 :=
  LeanPool.TwentySevenLines.regular_squareOf_pair₀

theorem card_sq_X₀ : ∀ a ∈ X₀, (X₀ \ star X₀ a).card = 4 :=
  LeanPool.TwentySevenLines.card_squareOf_pair₀

theorem sq_X₀' {S : Finset (Fin 27)} (hS : S ⊆ X₀) :
    IsSquare S ↔ ∃ a ∈ X₀, S = X₀ \ star X₀ a :=
  LeanPool.TwentySevenLines.isSquare_pair₀_iff hS

theorem centre_X₀ : ∀ a ∈ X₀,
    X₀.filter (fun b => b ∉ X₀ \ star X₀ a ∧ ∀ y ∈ X₀ \ star X₀ a, ¬ C.Adj b y) = {a} :=
  LeanPool.TwentySevenLines.centre_pair₀

theorem triad_X₀ : ∀ x ∈ X₀, ∀ y ∈ X₀, x ≠ y → ¬ C.Adj x y →
    (X₀.filter fun z => z ≠ x ∧ z ≠ y ∧ ¬ C.Adj x z ∧ ¬ C.Adj y z).card = 1 :=
  LeanPool.TwentySevenLines.skewTriple_pair₀

theorem side_X₀ : ∀ a ∈ X₀, ∀ y ∈ (star X₀ a).erase a, C.Adj a y ∧
    ((X₀ \ star X₀ a).filter (C.Adj y)).card = 2 ∧
    ∀ u ∈ (X₀ \ star X₀ a).filter (C.Adj y), ∀ v ∈ (X₀ \ star X₀ a).filter (C.Adj y),
      u ≠ v → C.Adj u v :=
  LeanPool.TwentySevenLines.side_pair₀

theorem opp_X₀ : ∀ a ∈ X₀, ∀ y ∈ (star X₀ a).erase a, ∀ y' ∈ (star X₀ a).erase a, y ≠ y' →
    (C.Adj y y' ↔
      Disjoint ((X₀ \ star X₀ a).filter (C.Adj y)) ((X₀ \ star X₀ a).filter (C.Adj y'))) :=
  LeanPool.TwentySevenLines.opposite_sides_pair₀

/-- **Page 81.** The squares (induced 4-cycles) of a pavé `X` are the sets `X ∖ star X a`,
`a ∈ X`: two rows and two columns. -/
@[montpellier "74, 81"]
theorem page81_squares {X : Finset (Fin 27)} (hX : X ∈ paves) {S : Finset (Fin 27)}
    (hS : S ⊆ X) : IsSquare S ↔ ∃ a ∈ X, S = X \ star X a :=
  LeanPool.TwentySevenLines.isSquare_iff hX hS

/-- **Page 81.** The centre of the square `X ∖ star X a` is `a`: the only vertex of `X` outside
the square linked to none of its vertices. -/
@[montpellier "74, 81"]
theorem page81_centre {X : Finset (Fin 27)} (hX : X ∈ paves) {a : Fin 27} (ha : a ∈ X) :
    X.filter (fun b => b ∉ X \ star X a ∧ ∀ y ∈ X \ star X a, ¬ C.Adj b y) = {a} :=
  LeanPool.TwentySevenLines.centre_of_square hX ha

/-- **Page 81.** Two non-linked vertices `x`, `y` of a pavé `X` lie in a unique triad of `X`:
there is exactly one vertex of `X` linked to neither. -/
@[montpellier "74, 81"]
theorem page81_triad {X : Finset (Fin 27)} (hX : X ∈ paves) {x y : Fin 27} (hx : x ∈ X)
    (hy : y ∈ X) (hxy : x ≠ y) (hn : ¬ C.Adj x y) :
    (X.filter fun z => z ≠ x ∧ z ≠ y ∧ ¬ C.Adj x z ∧ ¬ C.Adj y z).card = 1 :=
  LeanPool.TwentySevenLines.card_third_skew hX hx hy hxy hn

/-- **Pages 81–82.** Let `C = X ∖ star X a` be the square of centre `a`. Each of the four
vertices of `Y = X ∖ (C ∪ {a})` is linked to `a` and to exactly two vertices of `C`, which are
linked: a side of `C` (« l'ombre sur C d'un pt de Y est un côté de C »). -/
@[montpellier "74, 81, 82"]
theorem page82_sides {X : Finset (Fin 27)} (hX : X ∈ paves) {a : Fin 27} (ha : a ∈ X) :
    ∀ y ∈ (star X a).erase a, C.Adj a y ∧ ((X \ star X a).filter (C.Adj y)).card = 2 ∧
      ∀ u ∈ (X \ star X a).filter (C.Adj y), ∀ v ∈ (X \ star X a).filter (C.Adj y),
        u ≠ v → C.Adj u v :=
  LeanPool.TwentySevenLines.shadow_is_side hX ha

/-- **Page 82.** Two vertices of `Y` are linked if and only if their sides are opposite sides of
the square `C` (disjoint). -/
@[montpellier "74, 82"]
theorem page82_opp {X : Finset (Fin 27)} (hX : X ∈ paves) {a : Fin 27} (ha : a ∈ X) :
    ∀ y ∈ (star X a).erase a, ∀ y' ∈ (star X a).erase a, y ≠ y' →
      (C.Adj y y' ↔
        Disjoint ((X \ star X a).filter (C.Adj y)) ((X \ star X a).filter (C.Adj y'))) :=
  LeanPool.TwentySevenLines.adj_iff_opposite_sides hX ha

/-! ## Anti-squares (pages 84–85) -/

/-- An anti-square: four vertices, each linked to exactly one of the others (a sum of two
segments). -/
def IsAntiSquare (S : Finset (Fin 27)) : Prop :=
  S.card = 4 ∧ ∀ x ∈ S, (S.filter (C.Adj x)).card = 1

instance : DecidablePred IsAntiSquare := fun _ => inferInstanceAs (Decidable (_ ∧ _))

theorem isAntiSquare_image (h : C ≃g C) (S : Finset (Fin 27)) :
    IsAntiSquare (S.image h) ↔ IsAntiSquare S :=
  LeanPool.TwentySevenLines.isAntiSquare_image h S

theorem anti_X₀ : ∀ p ∈ X₀, ∀ q ∈ X₀, ∀ r ∈ X₀, ∀ s ∈ X₀,
    (insert p {q, r, s} : Finset (Fin 27)).card = 4 →
    (∀ x ∈ (insert p {q, r, s} : Finset (Fin 27)),
      ((insert p {q, r, s} : Finset (Fin 27)).filter (C.Adj x)).card = 1) →
    ∃ a ∈ X₀, (insert p {q, r, s} : Finset (Fin 27)) = (star X₀ a).erase a := by
  decide +kernel

theorem anti_star_X₀ : ∀ a ∈ X₀, IsAntiSquare ((star X₀ a).erase a) := by
  decide +kernel

theorem antiSq_X₀ {S : Finset (Fin 27)} (hS : S ⊆ X₀) :
    IsAntiSquare S ↔ ∃ a ∈ X₀, S = (star X₀ a).erase a :=
  LeanPool.TwentySevenLines.isAntiSquare_pair₀_iff hS

/-- **Pages 84–85.** The anti-squares of a pavé `X` are the sets `Y = star X a ∖ {a}`, `a ∈ X`;
with `page81_squares`, `C ↦ X ∖ (C ∪ {centre})` is a bijection from the squares of `X` onto its
anti-squares. -/
@[montpellier "74, 84"]
theorem page84_antisquares {X : Finset (Fin 27)} (hX : X ∈ paves) {S : Finset (Fin 27)}
    (hS : S ⊆ X) : IsAntiSquare S ↔ ∃ a ∈ X, S = (star X a).erase a :=
  LeanPool.TwentySevenLines.isAntiSquare_iff hX hS

theorem four_X₀ : ∀ a ∈ X₀,
    (Finset.univ.filter fun i => (star X₀ a).erase a ⊆ pv i).card = 4 :=
  LeanPool.TwentySevenLines.four_pair₀

theorem one_X₀ : ∀ a ∈ X₀, (Finset.univ.filter fun i => X₀ \ star X₀ a ⊆ pv i).card = 1 :=
  LeanPool.TwentySevenLines.one_pair₀

theorem sub_image (h : C ≃g C) (S Y : Finset (Fin 27)) : S.image h ⊆ Y.image h ↔ S ⊆ Y :=
  Finset.image_subset_image_iff h.injective

/-- **Page 85.** An anti-square of a pavé lies in exactly four pavés (« NB »). -/
@[montpellier "74, 85"]
theorem page85_four {X : Finset (Fin 27)} (hX : X ∈ paves) {a : Fin 27} (ha : a ∈ X) :
    (paves.filter ((star X a).erase a ⊆ ·)).card = 4 :=
  LeanPool.TwentySevenLines.card_trihedralPairs_containing_antiSquare hX ha

/-- **Page 85.** A square of a pavé lies in no other pavé: the pavé it generates is unique, and a
square determines the pointed pavé `(X, centre)`. -/
@[montpellier "74, 85"]
theorem page85_square {X : Finset (Fin 27)} (hX : X ∈ paves) {a : Fin 27} (ha : a ∈ X) :
    (paves.filter (X \ star X a ⊆ ·)).card = 1 :=
  LeanPool.TwentySevenLines.card_trihedralPairs_containing_square hX ha

end Grothendieck.Folder74Squares
