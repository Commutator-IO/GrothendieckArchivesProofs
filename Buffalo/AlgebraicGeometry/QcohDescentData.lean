/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.CategoryTheory.EffectiveEpi.Basic
public import Mathlib.CategoryTheory.Sites.Descent.DescentData

/-!
# Descent data for quasi-coherent sheaves along a family of morphisms of schemes

The vocabulary needed to state the question p:qcoh of the Buffalo lectures (video
`3ULFIl_2Wis`, 6:26:20; `docs/buffalo-open/article.tex`, Problem p:qcoh) with Mathlib's descent
data: do quasi-coherent sheaves descend along a universal effective epimorphism of schemes? The
propositions themselves are in `OpenProblems/Buffalo.lean`; the affine core of full faithfulness
is proved in `Buffalo/AlgebraicGeometry/QcohDescent.lean`.

## Main definitions

* `modulesPseudofunctor`: the pseudofunctor `Schemeᵒᵖ → Cat`, `X ↦ X.Modules`, `f ↦ f^*`; it is
  Mathlib's `Scheme.Modules.pseudofunctor` (with values in adjunctions) followed by the forgetful
  `Adj.forget₁`, which keeps the left adjoints, the pullbacks.
* `IsUniversalEffectiveEpiFamily f`: every base change of the family `f i : X i ⟶ S` along a
  morphism `T ⟶ S` is an effective epimorphic family (Mathlib's `EffectiveEpiFamily`).
* `IsQuasicoherentDescentData D`: a descent datum for `modulesPseudofunctor` along `f` whose
  sheaves on the `X i` are quasi-coherent.
* `QcohDescentFullyFaithfulFor f`: pulling back is bijective on morphisms between quasi-coherent
  sheaves on `S` and morphisms of their descent data.
* `QcohDescentEffectiveFor f`: every quasi-coherent descent datum along `f` comes, up to
  isomorphism, from a quasi-coherent sheaf on `S`.

## Implementation notes

What the pinned Mathlib has and what it lacks.

* It has the category of descent data `Pseudofunctor.DescentData F f` of a pseudofunctor
  `F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat` along a family `f`, with the comparison functor
  `F.toDescentData f` and the predicates `IsPrestackFor`, `IsStackFor` (full faithfulness,
  equivalence) for a presieve.
* It has the pseudofunctor of sheaves of modules on schemes, `Scheme.Modules.pseudofunctor`, and
  the predicate `SheafOfModules.IsQuasicoherent`.
* It does not have the sub-pseudofunctor of quasi-coherent sheaves: that the pullback of a
  quasi-coherent sheaf along a morphism of schemes is quasi-coherent is not in it (only along
  open immersions, `Scheme.Modules.isQuasicoherent_restrictFunctor`). So descent data of
  quasi-coherent sheaves are written as descent data of sheaves of modules whose components are
  quasi-coherent, and effectivity asks for a quasi-coherent sheaf on the base. Since quasi-coherent
  sheaves form a full subcategory, this is the same question as for the sub-pseudofunctor, once
  stability under pullback is known.
* It does not have universal effective epimorphisms: `IsUniversalEffectiveEpiFamily` is defined
  here from `EffectiveEpiFamily` and the pullbacks of schemes.

The family `f` may have any index type; a single morphism is the case of a one-element index
type. The question of the lecture is about a single morphism; for a family, the coproduct of the
`X i` gives a single morphism with equivalent descent data, since coproducts of schemes are
disjoint and stable under base change (not formalised).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace Buffalo.QcohDescentData

open AlgebraicGeometry

/-- The pseudofunctor `X ↦ X.Modules` on `Schemeᵒᵖ`, with the pullback functors: Mathlib's
`Scheme.Modules.pseudofunctor`, whose values are the adjunctions `f^* ⊣ f_*`, followed by the
forgetful `Adj.forget₁` to the left adjoints. -/
noncomputable abbrev modulesPseudofunctor : Pseudofunctor (LocallyDiscrete Scheme.{u}ᵒᵖ) Cat :=
  Scheme.Modules.pseudofunctor.comp Bicategory.Adj.forget₁

/-- The category attached by `modulesPseudofunctor` to a scheme is that of its sheaves of
modules. -/
abbrev toModules {X : Scheme.{u}} (M : modulesPseudofunctor.obj (.mk (op X))) : X.Modules := M

/-- A sheaf of modules on `X`, as an object of the category `modulesPseudofunctor` attaches
to `X`. -/
abbrev ofModules {X : Scheme.{u}} (M : X.Modules) : modulesPseudofunctor.obj (.mk (op X)) := M

/-- The family `f i : X i ⟶ S` is a universal effective epimorphic family: for every `g : T ⟶ S`,
the base changes `X i ×_S T ⟶ T` form an effective epimorphic family. -/
def IsUniversalEffectiveEpiFamily {ι : Type*} {S : Scheme.{u}} {X : ι → Scheme.{u}}
    (f : ∀ i, X i ⟶ S) : Prop :=
  ∀ ⦃T : Scheme.{u}⦄ (g : T ⟶ S),
    EffectiveEpiFamily (fun i => pullback (f i) g) (fun i => pullback.snd (f i) g)

variable {ι : Type*} {S : Scheme.{u}} {X : ι → Scheme.{u}} (f : ∀ i, X i ⟶ S)

/-- A descent datum of sheaves of modules along `f` whose sheaves on the `X i` are
quasi-coherent. -/
def IsQuasicoherentDescentData (D : modulesPseudofunctor.DescentData f) : Prop :=
  ∀ i, (toModules (D.obj i)).IsQuasicoherent

/-- Pulling back along `f` is fully faithful on quasi-coherent sheaves: for quasi-coherent `M`,
`N` on `S`, the morphisms `M ⟶ N` are in bijection with the morphisms between the descent data
of `M` and `N`. -/
def QcohDescentFullyFaithfulFor : Prop :=
  ∀ M N : S.Modules, M.IsQuasicoherent → N.IsQuasicoherent →
    Function.Bijective
      ((modulesPseudofunctor.toDescentData f).map : (ofModules M ⟶ ofModules N) → _)

/-- Descent of quasi-coherent sheaves along `f` is effective: every descent datum whose sheaves
are quasi-coherent is isomorphic to the descent datum of a quasi-coherent sheaf on `S`. -/
def QcohDescentEffectiveFor : Prop :=
  ∀ D : modulesPseudofunctor.DescentData f, IsQuasicoherentDescentData f D →
    ∃ M : S.Modules, M.IsQuasicoherent ∧
      Nonempty ((modulesPseudofunctor.toDescentData f).obj (ofModules M) ≅ D)

end Buffalo.QcohDescentData
