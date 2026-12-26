/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Borel
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Opposite
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Bruhat.Decomposition
public import Grothendieck.RepresentationTheory.Folder123KostantAllPairs

/-!
# DRAFT, after the move to Lean v4.37: Kostant's question in every type

**Not built, not checked.** This file waits for the move to Lean v4.37, when Tau Ceti main
(`TauCeti/Algebra/AlgebraicGroup/Chevalley/`, read at 2dfd834 on 14 December 2026) can be
required. Names of Tau Ceti declarations are as read there and may have moved. The `sorry`s are
deliberate: the goal is a statement that compiles, to iterate on.

Folder 123, pp. 21–22: Grothendieck asks Kostant whether, for maximal tori `T`, `T'` in
apposition and Borel subgroups `B ⊇ T`, `B' ⊇ T'`, the two Borel subgroups are in general
position « for some or for all » choices. In type `A` the « for all » question is
`OpenProblems.AbelianVarieties.KostantAllPairsOppositeTypeA`: false for every composite `n`
(`Grothendieck.Alderliefste2612_01515.not_kostantAllPairsOppositeTypeA_of_not_prime`), true for
every prime `n`. Alderliefste hexagon:2612.01515 (AI-produced, unchecked), Theorem A: all pairs
are opposite exactly in types `A_{p-1}` (`p` prime), `B₂` and `G₂`.

## Status, 20 December 2026: the concrete answers are on main

Outside type `A`, the « for all » question is answered on main in concrete matrix models (no Tau
Ceti), each a `Prop` of `OpenProblems/AbelianVarieties.lean` that encodes the Borels through `T`
as the stabilisers of the coordinate flags `F^π` (`π` in the Weyl group, as permutations of the
weight lines), the Borels through `T'` as the stabilisers of the `E'`-stable flags of the right
kind, and general position as the opposition of the flags:

* `B₂ = C₂`, yes: `Grothendieck.Folder123KostantB2.kostantAllPairsOppositeTypeB2`
  (`Sp₄`, PR #256);
* `G₂`, yes: `Grothendieck.Folder123KostantG2.kostantAllPairsOppositeTypeG2` (the 7-dimensional
  representation, PR #256);
* `B₃`, no: `Grothendieck.Folder123KostantB3.not_kostantAllPairsOppositeTypeB3` (`SO₇`,
  `a = (1, 1, 1, 32)`, an explicit Weyl permutation, flag and vector of `V₂ ∩ F^π₅`, PR #262);
* `C₃`, no: `Grothendieck.Folder123KostantC3.not_kostantAllPairsOppositeTypeC3` (`Sp₆`,
  `a = (1, 1, 1, 64)`, PR #262).

The former draft theorem `kostantAllPairsOpposite_B2_G2` (a `sorry`, stated for every `D`, which
is false in types `B₃` and `C₃`) is replaced by these pointers.

## Remaining goal: the comparison

What is left for this file is to show that the Tau Ceti statement `KostantAllPairsOpposite D` is
equivalent to the matrix statement of the same type, so that the concrete theorems answer it:

* the cyclic element `E' = Σᵢ e_{αᵢ} + e_{-θ}` in the Lie algebra of `D` (Tau Ceti has none yet),
  matched with `cyclicElementC n a`, `cyclicElementB n a`, `cyclicElementG2 a` in the standard,
  resp. 7-dimensional, representation;
* `appositionTorus D`, its centraliser for the adjoint action, and the fact that the Borels
  through it are the stabilisers of the `E'`-stable (self-orthogonal, resp. `g2Form`-null) flags;
* `AreOpposite D B B'` read in the representation as the opposition of the two flags, and the
  Borels through `torus D` as the stabilisers of the coordinate flags `F^π`, `π` in the Weyl
  group.

These three comparisons are what the concrete statements assume (their docstrings say so); with
them, `KostantAllPairsOpposite D` would follow for `D` of type `B₂`, `G₂` and fail for `B₃`, `C₃`.

## Plan

1. `T` is the split torus `range (D.torusPoints ℂ)`; the Borel subgroups through `T` are the
   conjugates of `D.borelSubgroup ℂ` by the Weyl subgroup `D.weylSubgroup ℂ`.
2. Kostant's cyclic element `E' = Σᵢ e_{αᵢ} + e_{-θ}` in `t.lieAlgebra ht`, its centraliser `T'`
   in `D.points ℂ` for the adjoint action (to build: Tau Ceti has no cyclic element yet).
3. Two Borel subgroups are opposite when their intersection is a maximal torus
   (`borelSubgroup_inf_map_borelSubgroup_conj_eq_range_torusPoints` for the standard pair).
4. Done on main in matrix models (see the status above): `B₂` and `G₂` (positive), `B₃` and
   `C₃` (negative); type `A` is done in
   `Literature/RepresentationTheory/Alderliefste2612_01515*.lean`. Left: the comparison.
-/

@[expose] public section

open TauCeti TauCeti.DynkinType

namespace Grothendieck.KostantAllTypes

variable {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht)

/-- The split maximal torus `T` of `D(ℂ)`. -/
noncomputable def torus : Subgroup (D.points ℂ) := (D.torusPoints ℂ).range

/-- The Borel subgroups through `T`: the conjugates of the standard Borel subgroup by the Weyl
subgroup. -/
def BorelThroughTorus (B : Subgroup (D.points ℂ)) : Prop :=
  ∃ n ∈ D.weylSubgroup ℂ, B = (D.borelSubgroup ℂ).map (MulAut.conj n).toMonoidHom

/-- DRAFT. The torus `T'` in apposition with `T`: the centraliser of Kostant's cyclic element
for the adjoint action. To be defined once the cyclic element exists. -/
noncomputable def appositionTorus : Subgroup (D.points ℂ) := sorry

/-- The Borel subgroups through `T'`: the conjugates of a Borel subgroup through `T` by an
element carrying `T` to `T'`. -/
def BorelThroughAppositionTorus (B' : Subgroup (D.points ℂ)) : Prop :=
  ∃ g : D.points ℂ, (torus D).map (MulAut.conj g).toMonoidHom = appositionTorus D ∧
    ∃ B, BorelThroughTorus D B ∧ B' = B.map (MulAut.conj g).toMonoidHom

/-- Two Borel subgroups are opposite (in general position) when they are conjugate, by the same
element, to the standard Borel subgroup and its opposite. -/
def AreOpposite (B B' : Subgroup (D.points ℂ)) : Prop :=
  ∃ g : D.points ℂ, B = (D.borelSubgroup ℂ).map (MulAut.conj g).toMonoidHom ∧
    B' = ((D.negativePoints ℂ) ⊔ torus D).map (MulAut.conj g).toMonoidHom

/-- **Grothendieck's question to Kostant, « for all », in every type**, for the Chevalley group
of `D` over `ℂ`. -/
def KostantAllPairsOpposite : Prop :=
  ∀ B B', BorelThroughTorus D B → BorelThroughAppositionTorus D B' → AreOpposite D B B'

/-! The answers outside type `A` are not stated here: they are on main as concrete matrix
theorems (`kostantAllPairsOppositeTypeB2`, `kostantAllPairsOppositeTypeG2`,
`not_kostantAllPairsOppositeTypeB3`, `not_kostantAllPairsOppositeTypeC3`; see the module
docstring). What remains is the comparison of `KostantAllPairsOpposite D` with them. -/

end Grothendieck.KostantAllTypes
