/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.Combinatorics.Folder74Positions
import Grothendieck.Attr

/-!
# Folder 74: the couples `(a, u)` of page 62 and the type III of page 63

`X` is a pavé (bitriangle) of the cubic graph `Folder69.C`, `diagT X` its three diagonals
`τ ∪ τ̄` (the set `I` of the page, p. 69 6)).

## Main results

* p. 62: to a couple `(a, u)`, `a ∈ X` and `u` a diagonal of `X`, corresponds the bitriangle
  `bitri X u a` formed of `a`, the four lines of `X` linked to `a` and the four lines of `u` not
  linked to `a`; these are exactly the bitriangles meeting `X` in the « 2-étoile » of `a`
  (`page62_au`), and distinct couples give distinct bitriangles (`page62_au_inj`).
* p. 63: a bitriangle meeting `X` in a triangle (type III) meets each of the two pavés disjoint
  from `X` in a triangle too (`page63_typeIII`); it is the union of three triangles, one in each
  pavé of the trihexagon of `X`.

## Implementation notes

The page's first sentence says that the bitriangles correspond to the couples `(a, u)`; read
with the construction that follows and the count `3 × 9 = 27` of the « 2-étoiles », the couples
describe the twenty-seven bitriangles meeting `X` in a star, and that is what is proved. The
kernel computes on `X₀` and the list `pv` of the 120 pavés; the general statements are moved by
automorphisms.

## Not formalised

The « système transitif d'isomorphismes » between the `I_α` that the type III bitriangles define
(p. 63).

## References

* A. Grothendieck, folder 74, pp. 62–63; modernised reading `transcripts/74/74.modern.tex`
-/

@[expose] public section

namespace Grothendieck.Folder74Couples

open Folder69 Folder69Skew Folder74Lines Folder74Counts Folder74Hexagons Folder74Positions

/-- The bitriangle of a couple `(a, u)`: `a`, the lines of `X` linked to `a`, and the lines of the
diagonal `u` not linked to `a`. -/
def bitri (X u : Finset (Fin 27)) (a : Fin 27) : Finset (Fin 27) :=
  star X a ∪ u.filter fun y => ¬ C.Adj a y

theorem bitri_image (h : C ≃g C) (X u : Finset (Fin 27)) (a : Fin 27) :
    bitri (X.image h) (u.image h) (h a) = (bitri X u a).image h := by
  rw [bitri, bitri, star_image, Finset.image_union, Finset.filter_image]
  exact congrArg ((star X a).image h ∪ ·) (congrArg (Finset.image h)
    (Finset.filter_congr fun _ _ => not_congr h.map_adj_iff))

theorem au_X₀ : ∀ a ∈ X₀, ∀ i : Fin 120,
    (X₀ ∩ pv i = star X₀ a ↔ ∃ j : Fin 3, pv i = bitri X₀ (diagM j) a) := by
  decide +kernel

theorem au_inj_X₀ : ∀ a ∈ X₀, ∀ b ∈ X₀, ∀ j l : Fin 3,
    bitri X₀ (diagM j) a = bitri X₀ (diagM l) b → a = b ∧ j = l := by
  decide +kernel

theorem exists_pv {Y : Finset (Fin 27)} (h : C ≃g C) (hY : Y ∈ paves) :
    ∃ i, Y = (pv i).image h := by
  have hY' : Y.image h.symm ∈ paves := mem_paves.2 (image_isPave h.symm (mem_paves.1 hY))
  rw [paves_eq] at hY'
  obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hY'
  exact ⟨i, by rw [hi, symm_image]⟩

/-- **Page 62.** Let `X` be a bitriangle and `a ∈ X`. The bitriangles `Y` meeting `X` in the
« 2-étoile » of `a` (the two triangles of `X` through `a`) are the `bitri X u a`, `u` one of the
three diagonals of `X`: `a`, the four lines of `X` linked to `a`, and the four lines of `u` not
linked to `a`. -/
@[montpellier "74, 62"]
theorem page62_au {X : Finset (Fin 27)} (hX : X ∈ paves) {a : Fin 27} (ha : a ∈ X)
    {Y : Finset (Fin 27)} (hY : Y ∈ paves) :
    X ∩ Y = star X a ↔ ∃ u ∈ diagT X, Y = bitri X u a := by
  obtain ⟨h, rfl⟩ := pave_transitive hX
  obtain ⟨a, ha', rfl⟩ := Finset.mem_image.1 ha
  obtain ⟨i, rfl⟩ := exists_pv h hY
  rw [star_image, inter_eq_image_iff, au_X₀ a ha' i, diagT_image]
  constructor
  · rintro ⟨j, hj⟩
    refine ⟨(diagM j).image h, Finset.mem_image_of_mem _ ((mem_diagT_X₀ _).2 ⟨j, rfl⟩), ?_⟩
    rw [bitri_image, hj]
  · rintro ⟨_, hu, e⟩
    obtain ⟨u, hu', rfl⟩ := Finset.mem_image.1 hu
    obtain ⟨j, hj⟩ := (mem_diagT_X₀ u).1 hu'
    rw [bitri_image, hj] at e
    exact ⟨j, Finset.image_injective h.injective e⟩

/-- **Page 62.** Distinct couples `(a, u)` give distinct bitriangles. -/
@[montpellier "74, 62"]
theorem page62_au_inj {X : Finset (Fin 27)} (hX : X ∈ paves) {a b : Fin 27} (ha : a ∈ X)
    (hb : b ∈ X) {u v : Finset (Fin 27)} (hu : u ∈ diagT X) (hv : v ∈ diagT X)
    (e : bitri X u a = bitri X v b) : a = b ∧ u = v := by
  obtain ⟨h, rfl⟩ := pave_transitive hX
  obtain ⟨a, ha', rfl⟩ := Finset.mem_image.1 ha
  obtain ⟨b, hb', rfl⟩ := Finset.mem_image.1 hb
  rw [diagT_image] at hu hv
  obtain ⟨u, hu', rfl⟩ := Finset.mem_image.1 hu
  obtain ⟨v, hv', rfl⟩ := Finset.mem_image.1 hv
  obtain ⟨j, hj⟩ := (mem_diagT_X₀ u).1 hu'
  obtain ⟨l, hl⟩ := (mem_diagT_X₀ v).1 hv'
  rw [bitri_image, bitri_image, hj, hl] at e
  obtain ⟨hab, hjl⟩ := au_inj_X₀ a ha' b hb' j l (Finset.image_injective h.injective e)
  refine ⟨congrArg h hab, ?_⟩
  rw [hj, hl, hjl]

/-! ## Page 63: type III -/

theorem typeIII_X₀ : ∀ i : Fin 120,
    ((X₀ ∩ pv i).card = 3 ∧ ∀ x ∈ X₀ ∩ pv i, ∀ y ∈ X₀ ∩ pv i, x ≠ y → C.Adj x y) →
      ((X₁ ∩ pv i).card = 3 ∧ ∀ x ∈ X₁ ∩ pv i, ∀ y ∈ X₁ ∩ pv i, x ≠ y → C.Adj x y) ∧
      ((X₂ ∩ pv i).card = 3 ∧ ∀ x ∈ X₂ ∩ pv i, ∀ y ∈ X₂ ∩ pv i, x ≠ y → C.Adj x y) := by
  decide +kernel

/-- **Page 63.** Type III: a bitriangle `Y` meeting the bitriangle `X` in a triangle meets each
bitriangle `Z` disjoint from `X` (the two other pavés of the trihexagon of `X`) in a triangle; `Y`
is the union of three triangles, one in each. -/
@[montpellier "74, 63"]
theorem page63_typeIII {X Y Z : Finset (Fin 27)} (hX : X ∈ paves) (hY : Y ∈ paves)
    (hZ : Z ∈ paves) (hXZ : Disjoint X Z) (ht : X ∩ Y ∈ triangles) : Z ∩ Y ∈ triangles := by
  obtain ⟨h, rfl⟩ := pave_transitive hX
  obtain ⟨i, rfl⟩ := exists_pv h hY
  obtain ⟨k, rfl⟩ := exists_pv h hZ
  rw [Finset.disjoint_image h.injective] at hXZ
  rw [inter_image, image_mem_triangles_iff, mem_triangles_iff] at ht ⊢
  have hk : pv k ∈ paves := by
    rw [paves_eq]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ k)
  rcases disj_X₀ hk hXZ with e | e <;> rw [e]
  exacts [(typeIII_X₀ i ht).1, (typeIII_X₀ i ht).2]

end Grothendieck.Folder74Couples
