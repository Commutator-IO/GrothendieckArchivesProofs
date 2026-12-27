/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.Combinatorics.Folder74Positions
import Grothendieck.Attr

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
-/

@[expose] public section

namespace Grothendieck.Folder74Squares

open Folder69 Folder69Skew Folder74Lines Folder74Counts Folder74Hexagons Folder74Positions

/-- An induced 4-cycle: four vertices, each linked to exactly two of the others. -/
def IsSquare (S : Finset (Fin 27)) : Prop :=
  S.card = 4 ∧ ∀ x ∈ S, (S.filter (C.Adj x)).card = 2

instance : DecidablePred IsSquare := fun _ => inferInstanceAs (Decidable (_ ∧ _))

theorem fimg (h : C ≃g C) (S : Finset (Fin 27)) (y : Fin 27) :
    (S.image h).filter (C.Adj (h y)) = (S.filter (C.Adj y)).image h := by
  rw [Finset.filter_image]
  exact congrArg (Finset.image h) (Finset.filter_congr fun _ _ => h.map_adj_iff)

theorem isSquare_image (h : C ≃g C) (S : Finset (Fin 27)) :
    IsSquare (S.image h) ↔ IsSquare S := by
  rw [IsSquare, IsSquare, Finset.card_image_of_injective _ h.injective, Finset.forall_mem_image]
  simp only [fimg, Finset.card_image_of_injective _ h.injective]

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
    ∀ a ∈ X₀, ∀ x ∈ X₀ \ star X₀ a, ((X₀ \ star X₀ a).filter (C.Adj x)).card = 2 := by
  decide +kernel

theorem card_sq_X₀ : ∀ a ∈ X₀, (X₀ \ star X₀ a).card = 4 := by
  decide +kernel

theorem sq_X₀' {S : Finset (Fin 27)} (hS : S ⊆ X₀) :
    IsSquare S ↔ ∃ a ∈ X₀, S = X₀ \ star X₀ a := by
  constructor
  · rintro ⟨h4, h2⟩
    obtain ⟨p, hp⟩ : S.Nonempty := Finset.card_pos.1 (by omega)
    have h3 : (S.erase p).card = 3 := by
      rw [Finset.card_erase_of_mem hp, h4]
    obtain ⟨q, r, s, -, -, -, e⟩ := Finset.card_eq_three.1 h3
    have eS : S = insert p {q, r, s} := by
      rw [← e, Finset.insert_erase hp]
    have mem : ∀ x ∈ S.erase p, x ∈ X₀ := fun x hx => hS (Finset.mem_of_mem_erase hx)
    rw [e] at mem
    rw [eS] at h4 h2 ⊢
    exact sq_X₀ p (hS hp) q (mem q (by simp only [Finset.mem_insert, true_or]))
      r (mem r (by simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]))
      s (mem s (by simp only [Finset.mem_insert, Finset.mem_singleton, or_true])) h4 h2
  · rintro ⟨a, ha, rfl⟩
    exact ⟨card_sq_X₀ a ha, reg_sq_X₀ a ha⟩

theorem centre_X₀ : ∀ a ∈ X₀,
    X₀.filter (fun b => b ∉ X₀ \ star X₀ a ∧ ∀ y ∈ X₀ \ star X₀ a, ¬ C.Adj b y) = {a} := by
  decide +kernel

theorem triad_X₀ : ∀ x ∈ X₀, ∀ y ∈ X₀, x ≠ y → ¬ C.Adj x y →
    (X₀.filter fun z => z ≠ x ∧ z ≠ y ∧ ¬ C.Adj x z ∧ ¬ C.Adj y z).card = 1 := by
  decide +kernel

theorem side_X₀ : ∀ a ∈ X₀, ∀ y ∈ (star X₀ a).erase a, C.Adj a y ∧
    ((X₀ \ star X₀ a).filter (C.Adj y)).card = 2 ∧
    ∀ u ∈ (X₀ \ star X₀ a).filter (C.Adj y), ∀ v ∈ (X₀ \ star X₀ a).filter (C.Adj y),
      u ≠ v → C.Adj u v := by
  decide +kernel

theorem opp_X₀ : ∀ a ∈ X₀, ∀ y ∈ (star X₀ a).erase a, ∀ y' ∈ (star X₀ a).erase a, y ≠ y' →
    (C.Adj y y' ↔
      Disjoint ((X₀ \ star X₀ a).filter (C.Adj y)) ((X₀ \ star X₀ a).filter (C.Adj y'))) := by
  decide +kernel

/-- **Page 81.** The squares (induced 4-cycles) of a pavé `X` are the sets `X ∖ star X a`,
`a ∈ X`: two rows and two columns. -/
@[montpellier "74, 81"]
theorem page81_squares {X : Finset (Fin 27)} (hX : X ∈ paves) {S : Finset (Fin 27)}
    (hS : S ⊆ X) : IsSquare S ↔ ∃ a ∈ X, S = X \ star X a := by
  obtain ⟨h, rfl⟩ := pave_transitive hX
  have hS' : S = (S.image h.symm).image h := (symm_image h S).symm
  have hsub : S.image h.symm ⊆ X₀ := fun x hx => by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 (hS hy)
    rwa [h.symm_apply_apply]
  rw [hS', isSquare_image, sq_X₀' hsub]
  constructor
  · rintro ⟨a, ha, e⟩
    exact ⟨h a, Finset.mem_image_of_mem _ ha, by rw [e, sq_img]⟩
  · rintro ⟨b, hb, e⟩
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
    rw [sq_img] at e
    exact ⟨a, ha, Finset.image_injective h.injective e⟩

/-- **Page 81.** The centre of the square `X ∖ star X a` is `a`: the only vertex of `X` outside
the square linked to none of its vertices. -/
@[montpellier "74, 81"]
theorem page81_centre {X : Finset (Fin 27)} (hX : X ∈ paves) {a : Fin 27} (ha : a ∈ X) :
    X.filter (fun b => b ∉ X \ star X a ∧ ∀ y ∈ X \ star X a, ¬ C.Adj b y) = {a} := by
  obtain ⟨h, rfl⟩ := pave_transitive hX
  obtain ⟨a, ha', rfl⟩ := Finset.mem_image.1 ha
  rw [sq_img, Finset.filter_image, ← Finset.image_singleton, ← centre_X₀ a ha']
  refine congrArg (Finset.image h) (Finset.filter_congr fun b _ => ?_)
  rw [h.injective.mem_finset_image, Finset.forall_mem_image]
  simp only [h.map_adj_iff]

/-- **Page 81.** Two non-linked vertices `x`, `y` of a pavé `X` lie in a unique triad of `X`:
there is exactly one vertex of `X` linked to neither. -/
@[montpellier "74, 81"]
theorem page81_triad {X : Finset (Fin 27)} (hX : X ∈ paves) {x y : Fin 27} (hx : x ∈ X)
    (hy : y ∈ X) (hxy : x ≠ y) (hn : ¬ C.Adj x y) :
    (X.filter fun z => z ≠ x ∧ z ≠ y ∧ ¬ C.Adj x z ∧ ¬ C.Adj y z).card = 1 := by
  obtain ⟨h, rfl⟩ := pave_transitive hX
  obtain ⟨x, hx', rfl⟩ := Finset.mem_image.1 hx
  obtain ⟨y, hy', rfl⟩ := Finset.mem_image.1 hy
  rw [Finset.filter_image, Finset.card_image_of_injective _ h.injective,
    ← triad_X₀ x hx' y hy' (fun e => hxy (congrArg h e)) fun e => hn (h.map_adj_iff.2 e)]
  refine congrArg Finset.card (Finset.filter_congr fun z _ => ?_)
  simp only [h.injective.ne_iff, h.map_adj_iff]

/-- **Pages 81–82.** Let `C = X ∖ star X a` be the square of centre `a`. Each of the four
vertices of `Y = X ∖ (C ∪ {a})` is linked to `a` and to exactly two vertices of `C`, which are
linked: a side of `C` (« l'ombre sur C d'un pt de Y est un côté de C »). -/
@[montpellier "74, 81, 82"]
theorem page82_sides {X : Finset (Fin 27)} (hX : X ∈ paves) {a : Fin 27} (ha : a ∈ X) :
    ∀ y ∈ (star X a).erase a, C.Adj a y ∧ ((X \ star X a).filter (C.Adj y)).card = 2 ∧
      ∀ u ∈ (X \ star X a).filter (C.Adj y), ∀ v ∈ (X \ star X a).filter (C.Adj y),
        u ≠ v → C.Adj u v := by
  obtain ⟨h, rfl⟩ := pave_transitive hX
  obtain ⟨a, ha', rfl⟩ := Finset.mem_image.1 ha
  rw [y_img, sq_img]
  simp only [Finset.forall_mem_image, fimg, Finset.card_image_of_injective _ h.injective,
    h.map_adj_iff, h.injective.ne_iff]
  exact side_X₀ a ha'

/-- **Page 82.** Two vertices of `Y` are linked if and only if their sides are opposite sides of
the square `C` (disjoint). -/
@[montpellier "74, 82"]
theorem page82_opp {X : Finset (Fin 27)} (hX : X ∈ paves) {a : Fin 27} (ha : a ∈ X) :
    ∀ y ∈ (star X a).erase a, ∀ y' ∈ (star X a).erase a, y ≠ y' →
      (C.Adj y y' ↔
        Disjoint ((X \ star X a).filter (C.Adj y)) ((X \ star X a).filter (C.Adj y'))) := by
  obtain ⟨h, rfl⟩ := pave_transitive hX
  obtain ⟨a, ha', rfl⟩ := Finset.mem_image.1 ha
  rw [y_img, sq_img]
  simp only [Finset.forall_mem_image, fimg, Finset.disjoint_image h.injective, h.map_adj_iff,
    h.injective.ne_iff]
  exact opp_X₀ a ha'

/-! ## Anti-squares (pages 84–85) -/

/-- An anti-square: four vertices, each linked to exactly one of the others (a sum of two
segments). -/
def IsAntiSquare (S : Finset (Fin 27)) : Prop :=
  S.card = 4 ∧ ∀ x ∈ S, (S.filter (C.Adj x)).card = 1

instance : DecidablePred IsAntiSquare := fun _ => inferInstanceAs (Decidable (_ ∧ _))

theorem isAntiSquare_image (h : C ≃g C) (S : Finset (Fin 27)) :
    IsAntiSquare (S.image h) ↔ IsAntiSquare S := by
  rw [IsAntiSquare, IsAntiSquare, Finset.card_image_of_injective _ h.injective,
    Finset.forall_mem_image]
  simp only [fimg, Finset.card_image_of_injective _ h.injective]

theorem anti_X₀ : ∀ p ∈ X₀, ∀ q ∈ X₀, ∀ r ∈ X₀, ∀ s ∈ X₀,
    (insert p {q, r, s} : Finset (Fin 27)).card = 4 →
    (∀ x ∈ (insert p {q, r, s} : Finset (Fin 27)),
      ((insert p {q, r, s} : Finset (Fin 27)).filter (C.Adj x)).card = 1) →
    ∃ a ∈ X₀, (insert p {q, r, s} : Finset (Fin 27)) = (star X₀ a).erase a := by
  decide +kernel

theorem anti_star_X₀ : ∀ a ∈ X₀, IsAntiSquare ((star X₀ a).erase a) := by
  decide +kernel

theorem antiSq_X₀ {S : Finset (Fin 27)} (hS : S ⊆ X₀) :
    IsAntiSquare S ↔ ∃ a ∈ X₀, S = (star X₀ a).erase a := by
  constructor
  · rintro ⟨h4, h1⟩
    obtain ⟨p, hp⟩ : S.Nonempty := Finset.card_pos.1 (by omega)
    have h3 : (S.erase p).card = 3 := by
      rw [Finset.card_erase_of_mem hp, h4]
    obtain ⟨q, r, s, -, -, -, e⟩ := Finset.card_eq_three.1 h3
    have eS : S = insert p {q, r, s} := by
      rw [← e, Finset.insert_erase hp]
    have mem : ∀ x ∈ S.erase p, x ∈ X₀ := fun x hx => hS (Finset.mem_of_mem_erase hx)
    rw [e] at mem
    rw [eS] at h4 h1 ⊢
    exact anti_X₀ p (hS hp) q (mem q (by simp only [Finset.mem_insert, true_or]))
      r (mem r (by simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]))
      s (mem s (by simp only [Finset.mem_insert, Finset.mem_singleton, or_true])) h4 h1
  · rintro ⟨a, ha, rfl⟩
    exact anti_star_X₀ a ha

/-- **Pages 84–85.** The anti-squares of a pavé `X` are the sets `Y = star X a ∖ {a}`, `a ∈ X`;
with `page81_squares`, `C ↦ X ∖ (C ∪ {centre})` is a bijection from the squares of `X` onto its
anti-squares. -/
@[montpellier "74, 84"]
theorem page84_antisquares {X : Finset (Fin 27)} (hX : X ∈ paves) {S : Finset (Fin 27)}
    (hS : S ⊆ X) : IsAntiSquare S ↔ ∃ a ∈ X, S = (star X a).erase a := by
  obtain ⟨h, rfl⟩ := pave_transitive hX
  have hS' : S = (S.image h.symm).image h := (symm_image h S).symm
  have hsub : S.image h.symm ⊆ X₀ := fun x hx => by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 (hS hy)
    rwa [h.symm_apply_apply]
  rw [hS', isAntiSquare_image, antiSq_X₀ hsub]
  constructor
  · rintro ⟨a, ha, e⟩
    exact ⟨h a, Finset.mem_image_of_mem _ ha, by rw [e, y_img]⟩
  · rintro ⟨b, hb, e⟩
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
    rw [y_img] at e
    exact ⟨a, ha, Finset.image_injective h.injective e⟩

theorem four_X₀ : ∀ a ∈ X₀,
    (Finset.univ.filter fun i => (star X₀ a).erase a ⊆ pv i).card = 4 := by
  decide +kernel

theorem one_X₀ : ∀ a ∈ X₀, (Finset.univ.filter fun i => X₀ \ star X₀ a ⊆ pv i).card = 1 := by
  decide +kernel

theorem sub_image (h : C ≃g C) (S Y : Finset (Fin 27)) : S.image h ⊆ Y.image h ↔ S ⊆ Y :=
  Finset.image_subset_image_iff h.injective

/-- **Page 85.** An anti-square of a pavé lies in exactly four pavés (« NB »). -/
@[montpellier "74, 85"]
theorem page85_four {X : Finset (Fin 27)} (hX : X ∈ paves) {a : Fin 27} (ha : a ∈ X) :
    (paves.filter ((star X a).erase a ⊆ ·)).card = 4 := by
  obtain ⟨h, rfl⟩ := pave_transitive hX
  obtain ⟨a, ha', rfl⟩ := Finset.mem_image.1 ha
  rw [y_img, card_transport h _ (((star X₀ a).erase a) ⊆ ·) fun Y => sub_image h _ Y,
    card_filter_paves]
  exact four_X₀ a ha'

/-- **Page 85.** A square of a pavé lies in no other pavé: the pavé it generates is unique, and a
square determines the pointed pavé `(X, centre)`. -/
@[montpellier "74, 85"]
theorem page85_square {X : Finset (Fin 27)} (hX : X ∈ paves) {a : Fin 27} (ha : a ∈ X) :
    (paves.filter (X \ star X a ⊆ ·)).card = 1 := by
  obtain ⟨h, rfl⟩ := pave_transitive hX
  obtain ⟨a, ha', rfl⟩ := Finset.mem_image.1 ha
  rw [sq_img, card_transport h _ ((X₀ \ star X₀ a) ⊆ ·) fun Y => sub_image h _ Y,
    card_filter_paves]
  exact one_X₀ a ha'

end Grothendieck.Folder74Squares
