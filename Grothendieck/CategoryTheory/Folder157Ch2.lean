/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.CategoryTheory.Filtered.Final
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
public import Mathlib.CategoryTheory.IsConnected
import Grothendieck.Attr

/-!
# Folder 157-1, chapter II: weakly cofiltering categories

Issue #414. Pages are our numbering of folder 157-1 (Montpellier PDF page − 1), checked on
the facsimile.

* **Définition 2.2** (p. 156): `X` is *faiblement filtrante à gauche* (or *irréductible*) if
  `X ≠ ∅` and any two objects `a, b` receive arrows `c → a`, `c → b` from a common `c`
  (`IsWeaklyCofiltering`); `X` is *localement faiblement filtrante* if every `X_{/a}` is
  (`IsLocallyWeaklyCofiltering`). The note « NB » of the page: such an `X` is `0`-connected
  (`IsWeaklyCofiltering.isConnected`), and weak cofiltering does not imply the local version, as
  the example `X = (0 ⇉ 1)` shows (`walkingParallelPair_isWeaklyCofiltering`,
  `not_isLocallyWeaklyCofiltering_walkingParallelPair`).
* **Lemme 2.10** (p. 167): for `S` cofiltering and `a, b ∈ S`, `a × b` is a `0`-connected object
  of `S^`. We state it as the connectedness of the category of spans `a ← x → b`, which is the
  category of elements of `a × b` (`lemma2_10`); it is Mathlib's initiality of the diagonal.
-/

@[expose] public section

namespace Grothendieck.Folder157

open CategoryTheory Limits

universe v u

/-- **Définition 2.2** (p. 156): `X` is *faiblement filtrante à gauche*. -/
@[montpellier "157-1, 156"]
def IsWeaklyCofiltering (X : Type u) [Category.{v} X] : Prop :=
  Nonempty X ∧ ∀ a b : X, ∃ c : X, Nonempty (c ⟶ a) ∧ Nonempty (c ⟶ b)

/-- **Définition 2.2 b)** (p. 156): every `X_{/a}` is weakly cofiltering. -/
@[montpellier "157-1, 156"]
def IsLocallyWeaklyCofiltering (X : Type u) [Category.{v} X] : Prop :=
  ∀ a : X, IsWeaklyCofiltering (Over a)

/-- A cofiltering category is weakly cofiltering. -/
theorem IsCofiltered.isWeaklyCofiltering (X : Type u) [Category.{v} X] [IsCofiltered X] :
    IsWeaklyCofiltering X :=
  ⟨IsCofiltered.nonempty, fun a b =>
    ⟨IsCofiltered.min a b, ⟨IsCofiltered.minToLeft a b⟩, ⟨IsCofiltered.minToRight a b⟩⟩⟩

/-- NB of p. 156: a weakly cofiltering category is `0`-connected. -/
@[montpellier "157-1, 156"]
theorem IsWeaklyCofiltering.isConnected {X : Type u} [Category.{v} X]
    (h : IsWeaklyCofiltering X) : IsConnected X := by
  obtain ⟨⟨j₀⟩, h⟩ := h
  have : Nonempty X := ⟨j₀⟩
  refine IsConnected.of_induct (j₀ := j₀) fun p hp hf j => ?_
  obtain ⟨c, ⟨f⟩, ⟨g⟩⟩ := h j₀ j
  exact (hf g).1 ((hf f).2 hp)

/-- The example of p. 156: `0 ⇉ 1` is weakly cofiltering. -/
@[montpellier "157-1, 156"]
theorem walkingParallelPair_isWeaklyCofiltering : IsWeaklyCofiltering WalkingParallelPair :=
  ⟨⟨.zero⟩, fun a b => ⟨.zero,
    ⟨match a with
      | .zero => WalkingParallelPairHom.id _
      | .one => WalkingParallelPairHom.left⟩,
    ⟨match b with
      | .zero => WalkingParallelPairHom.id _
      | .one => WalkingParallelPairHom.left⟩⟩⟩

/-- The example of p. 156: `X_{/1}` is not weakly cofiltering for `X = (0 ⇉ 1)`. -/
@[montpellier "157-1, 156"]
theorem not_isLocallyWeaklyCofiltering_walkingParallelPair :
    ¬ IsLocallyWeaklyCofiltering WalkingParallelPair := by
  intro h
  obtain ⟨c, ⟨φ⟩, ⟨ψ⟩⟩ := (h .one).2 (Over.mk WalkingParallelPairHom.left)
    (Over.mk WalkingParallelPairHom.right)
  have e := (Over.w φ).trans (Over.w ψ).symm
  obtain ⟨cl, _, ch⟩ := c
  dsimp at e φ ψ
  generalize φ.left = x at e
  generalize ψ.left = y at e
  cases x
  cases y
  cases e

/-- **Lemme 2.10** (p. 167): for `S` cofiltering, the category of spans `a ← x → b` (the
category of elements of `a × b` in `S^`) is connected. -/
@[montpellier "157-1, 167"]
theorem lemma2_10 (S : Type u) [Category.{v} S] [IsCofiltered S] (a b : S) :
    IsConnected (CostructuredArrow (Functor.diag S) (a, b)) :=
  inferInstance

end Grothendieck.Folder157
