/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.RepresentationTheory.Folder10StableFunctor
import Grothendieck.Attr

/-!
# Folder 10, page 129: the stable functor on finite-dimensional representations

The question at the foot of page 129 concerns ⊗-categories satisfying all the axioms, rigidity
included. `Folder10StableFunctor.lean` answers it with `X ↦ Ker(g - 1) / Im(g - 1)` on all
representations of `ℤ/2`, which are not rigid. Here the functor is restricted to Mathlib's
`FDRep k (ℤ/2)`, finite-dimensional representations, a rigid category.

## Main results

* `mapActionBraided`: a braided functor `F` induces a braided functor `F.mapAction G` between
  categories of `G`-actions.
* `fdStableFunctor`: `FDRep k (ℤ/2) ⥤ ModuleCat k`, the composite of the inclusion of
  finite-dimensional representations and `stableFunctor`; braided in characteristic `2`
  (`fdStableBraided`).
* `fdStableFunctor_not_faithful`: it is not faithful, since it kills the regular representation,
  which is finite-dimensional (`regularFD`).

## Not formalised

The functor is not corestricted to `FGModuleCat k` (that its values are finite-dimensional is not
proved here). Non-exactness is not proved directly.

## References

* A. Grothendieck, cote 10, p. 129; modernised reading `transcripts/10/10.modern.tex`
-/

@[expose] public noncomputable section

namespace Grothendieck.Folder10.StableFunctor

open CategoryTheory MonoidalCategory
open Grothendieck.Folder10.FibreFunctors

universe u

/-- A braided functor induces a braided functor between categories of actions. -/
instance mapActionBraided {V W : Type*} [Category* V] [Category* W] [MonoidalCategory V]
    [MonoidalCategory W] [BraidedCategory V] [BraidedCategory W] (F : V ⥤ W) [F.Braided]
    (G : Type*) [Monoid G] : (F.mapAction G).Braided where
  braided X Y := Action.Hom.ext (Functor.LaxBraided.braided (F := F) X.V Y.V)

variable (k : Type u) [Field k]

/-- Finite-dimensional representations of `ℤ/2`, as representations. -/
abbrev fdForget : FDRep k (Multiplicative (ZMod 2)) ⥤ Rep₂ k :=
  (ModuleCat.isFG k).ι.mapAction (Multiplicative (ZMod 2))

/-- Page 129: `X ↦ Ker(g - 1) / Im(g - 1)` on finite-dimensional representations of `ℤ/2`. -/
abbrev fdStableFunctor : FDRep k (Multiplicative (ZMod 2)) ⥤ ModuleCat.{u} k :=
  fdForget k ⋙ stableFunctor k

variable {k}

/-- In characteristic `2`, `fdStableFunctor` is a braided ⊗-functor. -/
@[instance_reducible]
noncomputable def fdStableBraided (h2 : (2 : k) = 0) : (fdStableFunctor k).Braided :=
  letI := stableBraided h2
  inferInstance

/-- A representation of `ℤ/2` on a finite-dimensional space, as an object of `FDRep`. -/
noncomputable def toFD (X : Rep₂ k) (hX : Module.Finite k X.V) :
    FDRep k (Multiplicative (ZMod 2)) where
  V := ⟨X.V, hX⟩
  ρ := ((ModuleCat.isFG k).fullyFaithfulι.mulEquivEnd ⟨X.V, hX⟩).symm.toMonoidHom.comp X.ρ

variable (k) in
/-- The regular representation of `ℤ/2`, as a finite-dimensional representation. -/
noncomputable def regularFD : FDRep k (Multiplicative (ZMod 2)) :=
  toFD (regular k) (inferInstanceAs (Module.Finite k (k × k)))

/-- Page 129, question at the foot, answered in the negative within rigid categories: in
characteristic `2` the braided ⊗-functor `X ↦ Ker(g - 1) / Im(g - 1)` on finite-dimensional
representations of `ℤ/2` (`FDRep`, rigid) is not faithful: it kills the regular representation. -/
@[montpellier "10, 129"]
theorem fdStableFunctor_not_faithful (h2 : (2 : k) = 0) : ¬ (fdStableFunctor k).Faithful := by
  intro hF
  have hs : Subsingleton ((fdStableFunctor k).obj (regularFD k)) :=
    stable_swap_subsingleton (k := k) h2
  have h : (fdStableFunctor k).map (𝟙 (regularFD k)) = (fdStableFunctor k).map 0 := by
    ext x
    exact Subsingleton.elim _ _
  have h' := congrArg (fun f : regularFD k ⟶ regularFD k => f.hom.hom.hom (1, 0))
    ((fdStableFunctor k).map_injective h)
  exact one_ne_zero (congrArg Prod.fst h')

end Grothendieck.Folder10.StableFunctor
