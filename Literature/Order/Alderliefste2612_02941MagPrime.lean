/-
Copyright (c) 2026 GrothendieckArchivesProofs contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GrothendieckArchivesProofs contributors
-/
module

public import Grothendieck.Order.Folder156_8Magasin
public import Mathlib.Tactic.DeriveFintype
import Grothendieck.Attr

/-!
# Alderliefste, hexagon:2612.02941: Mag 1′ – Mag 4′ against Mag 1 – Mag 4

Alderliefste (AI-produced research programme; not checked by a human), hexagon:2612.02941,
version 1 (16 December 2026, https://hexagonmath.org/2612.02941v1), Appendix A, Theorem A.6
(`ax:mag-equivalence`, « The strong relational equivalences ») and Counterexample A.9
(`ax:weak-primed`, « The weak primed and divisible lists »), read in the TeX source posted on
Hexagon. The same two claims are repeated, unchecked, in an AI-written comment of
22 December 2026 on issue 1 of the repository
grothendieck-montpellier-archive (that of the second transcription, Book V).

Montpellier folder 156-8, pages 28–30. Page 28 notes that `≪̊` and `|∘|` give back `≪` by
`(*)`: `X ≪ Y ⟺ ∃ Y', X ≪̊ Y' ≤ Y`, and asks when data `(𝓜, ≤, ≪̊, |∘|)` come from a magasin:
a) `(𝓜, ≤, ≪, |∘|)`, with `≪` defined by `(*)`, is a magasin; b) its interior incidence is the
`≪̊` one started from. Page 29 lists Mag 1′, Mag 2′ a), b), and « Mag 3′, Mag 4′ comme Mag 3,
Mag 4 ». Page 30 rewrites the list, and there Mag 4′ reads: `X ≤ Y`, `X ≠ Y` ⇒ `X |∘| Y`, for
comparable elements only (`Folder156_8.IsMagasin'`), whereas Mag 4 of page 7 asks it for any two
distinct faces `Y, Z ≤ X` of one element. Both transcriptions agree on this: ours and the second
one (Book V) read « comme Mag 3, Mag 4 » on page 29 and the comparable form on page 30; before
`X |∘| Y` on page 30 ours reads a doubtful « non », Book V a struck sign. With « non » the line
would contradict Mag 4 at every strict incidence (`mag4'_neg_discrete`).

## Main results

* `RefOf`: the `≪` of `(*)` (page 28).
* `intLe_refOf_iff` (page 29, b)): under Mag 1′ – Mag 4′ of page 30, the interior incidence of
  `RefOf` is the given `≪̊`.
* `isMagasin_of_isMagasin'` (page 29, a)): Mag 1′ – Mag 4′ **with Mag 4′ read as Mag 4**, as
  page 29 says, give Mag 1 – Mag 4 for `RefOf`. With `isMagasin'_of_isMagasin`
  (`Folder156_Versions`) this is the equivalence of Theorem A.6.
* `Vee`, `vee_isMagasin'`, `vee_not_isMagasin` (Counterexample A.9, first model, in a smaller
  form): with Mag 4′ as written on page 30, Mag 1′ – Mag 4′ do not give a magasin. The point `X`
  with two faces `Y, Z`, `≪̊` the equality, and `|∘|` between comparable distinct elements only:
  Mag 4 fails for `Y, Z`, whatever `≪`.

## Discrepancies

None with the paper: Theorem A.6 states the corrected list with Mag 4 (its (A.M4)) and
Counterexample A.9 says that the comparable-pair Mag 4′ is too weak. The paper's three models
were not checked; `Vee` is ours.

## Not formalised

The paper's other models (the negated Mag 4′, the divisible lists of 156-8 pp. 31–32), and its
statements on atlases, gluing and At Fil.

## References

* A. Grothendieck, folder 156-8, pp. 7, 28–30
* Alderliefste, hexagon:2612.02941v1, Theorem A.6 and Counterexample A.9
-/

@[expose] public section

namespace Literature.Alderliefste2612_02941

open Grothendieck.Folder156_8 (IsMagasin IsMagasin' IntLe)

section General

variable {M : Type*}

/-- `(*)` of page 28: `X ≪ Y` iff `X ≪̊ Y' ≤ Y` for some `Y'`. -/
@[montpellier "156-8, 28"]
def RefOf (le intLe : M → M → Prop) (X Y : M) : Prop := ∃ Y', intLe X Y' ∧ le Y' Y

/-- Mag 4 of page 7: two distinct faces of one element are interiorly disjoint. -/
@[montpellier "156-8, 7"]
def Mag4 (le dis : M → M → Prop) : Prop := ∀ X Y Z, le Y X → le Z X → Y ≠ Z → dis Y Z

variable {le intLe dis : M → M → Prop}

/-- Page 29, b): the interior incidence of the magasin `(𝓜, ≤, ≪, |∘|)` is the `≪̊` started
from. Only Mag 1′ and Mag 2′ a) are used. -/
@[montpellier "156-8, 29"]
theorem intLe_refOf_iff (h : IsMagasin' le intLe dis) {X Y : M} :
    IntLe le (RefOf le intLe) X Y ↔ intLe X Y := by
  constructor
  · rintro ⟨⟨Y', hXY', hY'Y⟩, hmin⟩
    rw [← hmin Y' hY'Y ⟨Y', hXY', h.le_refl Y'⟩]
    exact hXY'
  · intro hXY
    refine ⟨⟨Y, hXY, h.le_refl Y⟩, fun Z hZY hXZ => ?_⟩
    obtain ⟨Z', hXZ', hZ'Z⟩ := hXZ
    have he : Z' = Y := h.mag2'a X Y Z' Y hXZ' (h.le_trans _ _ _ hZ'Z hZY) hXY (h.le_refl Y)
    rw [he] at hZ'Z
    exact h.le_antisymm _ _ hZY hZ'Z

/-- **Page 29, a)**: Mag 1′ – Mag 4′, with Mag 4′ « comme Mag 4 » (page 29), give Mag 1 – Mag 4
for `≪` defined by `(*)`. Mag 4′ of page 30 (comparable elements) is used for the antisymmetry
of `≪`; Mag 4 of page 7 is needed for Mag 4. -/
@[montpellier "156-8, 29"]
theorem isMagasin_of_isMagasin' (h : IsMagasin' le intLe dis) (h4 : Mag4 le dis) :
    IsMagasin le (RefOf le intLe) dis where
  le_refl := h.le_refl
  le_trans := h.le_trans
  le_antisymm := h.le_antisymm
  ref_refl X := ⟨X, h.intLe_refl X, h.le_refl X⟩
  ref_trans X Y Z hXY hYZ := by
    obtain ⟨Y', hXY', hY'Y⟩ := hXY
    obtain ⟨Z', hYZ', hZ'Z⟩ := hYZ
    obtain ⟨Z'', hZ''Z', hY'Z''⟩ := h.mag2'b Y Z' Y' hYZ' hY'Y
    exact ⟨Z'', h.intLe_trans _ _ _ hXY' hY'Z'', h.le_trans _ _ _ hZ''Z' hZ'Z⟩
  ref_antisymm X Y hXY hYX := by
    obtain ⟨Y', hXY', hY'Y⟩ := hXY
    obtain ⟨X', hYX', hX'X⟩ := hYX
    obtain ⟨X'', hX''X', hY'X''⟩ := h.mag2'b Y X' Y' hYX' hY'Y
    have he : X'' = X := h.mag2'a X X X'' X (h.intLe_trans _ _ _ hXY' hY'X'')
      (h.le_trans _ _ _ hX''X' hX'X) (h.intLe_refl X) (h.le_refl X)
    rw [he] at hY'X'' hX''X'
    have hY' : Y' = X := h.intLe_antisymm _ _ hY'X'' hXY'
    rw [hY'] at hY'Y
    have hX' : X' = X := h.le_antisymm _ _ hX'X hX''X'
    rw [hX'] at hYX'
    by_contra hne
    exact h.dis_irrefl Y (h.mag3' X Y Y Y (h.mag4' X Y hY'Y hne) hYX' (h.intLe_refl Y))
  le_ref X Y hXY := ⟨X, h.intLe_refl X, hXY⟩
  mag2 X Y hXY := by
    obtain ⟨Y', hXY', hY'Y⟩ := hXY
    refine ⟨Y', hY'Y, ⟨Y', hXY', h.le_refl Y'⟩, fun W hWY hXW => ?_⟩
    obtain ⟨W', hXW', hW'W⟩ := hXW
    rw [h.mag2'a X Y Y' W' hXY' hY'Y hXW' (h.le_trans _ _ _ hW'W hWY)]
    exact hW'W
  dis_symm := h.dis_symm
  dis_irrefl := h.dis_irrefl
  mag3 X Y X' Y' hd hX hY :=
    h.mag3' X Y X' Y' hd ((intLe_refOf_iff h).1 hX) ((intLe_refOf_iff h).1 hY)
  mag4 := h4

/-- With the doubtful « non » of our transcription, Mag 4′ of page 30 would forbid `X |∘| Y` for
`X < Y`; together with Mag 4 of page 7 this leaves no strict incidence. -/
@[montpellier "156-8, 30"]
theorem mag4'_neg_discrete {ref : M → M → Prop} (h : IsMagasin le ref dis)
    (hneg : ∀ X Y, le X Y → X ≠ Y → ¬ dis X Y) {X Y : M} (hXY : le X Y) : X = Y := by
  by_contra hne
  exact hneg X Y hXY hne (h.mag4 Y X Y hXY (h.le_refl Y) hne)

end General

/-! ## Mag 4′ as written on page 30 is too weak -/

/-- Three elements: `top` and its two faces `l`, `r`. -/
inductive Vee
  /-- The element with two faces. -/
  | top
  /-- The first face. -/
  | l
  /-- The second face. -/
  | r
  deriving DecidableEq, Fintype

namespace Vee

/-- The incidence: equality, `l ≤ top`, `r ≤ top`. -/
def le (X Y : Vee) : Prop := X = Y ∨ Y = top

instance : DecidableRel le := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

/-- The interior disjointness: between comparable distinct elements only. -/
def dis (X Y : Vee) : Prop := X ≠ Y ∧ (X = top ∨ Y = top)

instance : DecidableRel dis := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))

end Vee

/-- `Vee`, with `≪̊` the equality, satisfies Mag 1′ – Mag 4′ as written on page 30. -/
@[montpellier "156-8, 30"]
theorem vee_isMagasin' : IsMagasin' Vee.le Eq Vee.dis where
  le_refl := by decide
  le_trans := by decide
  le_antisymm := by decide
  intLe_refl _ := rfl
  intLe_trans _ _ _ := Eq.trans
  intLe_antisymm _ _ h _ := h
  dis_symm := by decide
  dis_irrefl := by decide
  mag2'a _ _ _ _ h1 _ h2 _ := h1.symm.trans h2
  mag2'b _ _ X' hXY hX' := ⟨X', hXY ▸ hX', rfl⟩
  mag3' _ _ _ _ hd h1 h2 := h1 ▸ h2 ▸ hd
  mag4' := by decide

/-- Mag 4 of page 7 fails in `Vee`: the faces `l` and `r` of `top` are not interiorly
disjoint. -/
theorem vee_not_mag4 : ¬ Mag4 Vee.le Vee.dis := fun h =>
  absurd (h Vee.top Vee.l Vee.r (by decide) (by decide) (by decide)) (by decide)

/-- **Mag 1′ – Mag 4′ of page 30 do not give a magasin**: `Vee` satisfies them, and no
refinement makes it satisfy Mag 1 – Mag 4, in particular not `≪` defined by `(*)`. -/
@[montpellier "156-8, 30"]
theorem vee_not_isMagasin : ¬ ∃ ref, IsMagasin Vee.le ref Vee.dis :=
  fun ⟨_, h⟩ => vee_not_mag4 h.mag4

end Literature.Alderliefste2612_02941
