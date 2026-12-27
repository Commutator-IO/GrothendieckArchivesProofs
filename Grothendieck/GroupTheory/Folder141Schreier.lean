/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import TauCeti.GroupTheory.FreeGroup.Schreier
import Grothendieck.Attr

/-!
# Folder 141, page 11: the index formula `d′ − 1 = n(d − 1)`

The top of page 11 of folder 141 draws `L′ ⊂ L` with the index `n` beside it, `L` with `d`
generators and `L′` with `d′`, and writes `(d′ − 1) = n(d − 1)`, with the example `2 = 2·1` next to
a bouquet of three circles. Under it, `L ≃ π₁(X)` and `L′ ≃ π₁(X′)` stand beside `1 − d` and
`1 − d′`. The page says « gén. » and not « libre »; that `L` is free on the `d` generators is the
reading of the edition, which the bouquet and the numbers `1 − d` (the Euler characteristic of a
bouquet of `d` circles) support. The groups are discrete groups, not profinite ones.

This is Schreier's index formula. Mathlib has the freeness of `L′` (Nielsen–Schreier) and the
finite generation of a subgroup of finite index; the rank is Tau Ceti's
`Subgroup.rank_sub_one_eq_index_mul_rank_sub_one`, proved with Stallings graphs.

## Main results

* `schreier_formula`: for `L` free on `d` generators and `L′ ⊂ L` of finite index `n`, free on `d′`
  generators, `d′ − 1 = n(d − 1)`, in `ℤ` (so that `d = 0`, `L = L′ = 1`, is allowed);
* `exists_basis_schreier`: such an `L′` is free on finitely many generators, whose number is
  given by the formula;
* `schreier_example`: for `d = n = 2`, `d′ = 3`.

## Not formalised

The second half of the picture: the covering `X′ → X` of degree `n` of a bouquet of `d` circles,
the isomorphisms `L ≃ π₁(X)`, `L′ ≃ π₁(X′)`, and `1 − d`, `1 − d′` as the Euler characteristics of
`X` and `X′`. Mathlib does not have the fundamental group of a bouquet of circles.

## References

* A. Grothendieck, cote 141, p. 11; `transcripts/141/batch-01.fr.tex`;
  `docs/review/folder-140-inventory.md`
* TauCetiProject/TauCeti, `TauCeti/GroupTheory/FreeGroup/Schreier.lean`
-/

public section

namespace Grothendieck.Folder141

variable {L : Type*} [Group L] {d : ℕ}

/-- Page 11, `(d′ − 1) = n(d − 1)`: if `L` is free on `d` generators and the subgroup `L′`, of
finite index `n` in `L`, is free on `d′` generators, then `d′ − 1 = n(d − 1)`. -/
@[montpellier "141, 11"]
theorem schreier_formula (b : FreeGroupBasis (Fin d) L) (L' : Subgroup L) [L'.FiniteIndex]
    {d' : ℕ} (b' : FreeGroupBasis (Fin d') L') :
    (d' : ℤ) - 1 = L'.index * ((d : ℤ) - 1) := by
  have : IsFreeGroup L := b.isFreeGroup
  have : Group.FG L := b.fg_iff_finite.2 inferInstance
  have : Group.FG L' := b'.fg_iff_finite.2 inferInstance
  have h := L'.rank_sub_one_eq_index_mul_rank_sub_one
  rwa [b.rank_eq_nat_card, b'.rank_eq_nat_card, Nat.card_fin, Nat.card_fin] at h

/-- Page 11: a subgroup `L′` of finite index `n` of a group `L` free on `d` generators is free on
`d′` generators for some `d′`, and `d′ − 1 = n(d − 1)`. -/
@[montpellier "141, 11"]
theorem exists_basis_schreier (b : FreeGroupBasis (Fin d) L) (L' : Subgroup L)
    [L'.FiniteIndex] :
    ∃ d' : ℕ, Nonempty (FreeGroupBasis (Fin d') L') ∧
      (d' : ℤ) - 1 = L'.index * ((d : ℤ) - 1) := by
  have : IsFreeGroup L := b.isFreeGroup
  have : Group.FG L := b.fg_iff_finite.2 inferInstance
  have : Finite (IsFreeGroup.Generators L') := (IsFreeGroup.basis L').finite_of_fg
  let b' := (IsFreeGroup.basis L').reindex (Finite.equivFin _)
  exact ⟨_, ⟨b'⟩, schreier_formula b L' b'⟩

/-- Page 11, the example `2 = 2·1`: a subgroup of index 2 of a free group on 2 generators, if it is
free on `d′` generators, has `d′ = 3`. -/
@[montpellier "141, 11"]
theorem schreier_example (b : FreeGroupBasis (Fin 2) L) (L' : Subgroup L) (h : L'.index = 2)
    {d' : ℕ} (b' : FreeGroupBasis (Fin d') L') : d' = 3 := by
  have : L'.FiniteIndex := ⟨by omega⟩
  have := schreier_formula b L' b'
  rw [h] at this
  omega

end Grothendieck.Folder141
