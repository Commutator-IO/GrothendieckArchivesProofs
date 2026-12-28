/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import StacksFrontier.AlgebraicGeometry.Morphisms.Flat.AffineComparison
public import StacksFrontier.AlgebraicGeometry.Morphisms.FlatMorphisms.FlatLocusBaseChange
public import StacksFrontier.Topology.Sheaves.Modules.Flat.Stalk
import Grothendieck.Attr

/-!
# Buffalo, algebraic geometry, part 08: flat sheaves of modules

`AlgebraicGeometry.IsFlatOver f F` says that the stalk of the `𝒪_X`-module `F` at every point `x` is
flat over `𝒪_{Y, f x}`, for a morphism `f : X ⟶ Y` of ringed spaces.

## Main results

* `Buffalo.AG.Part08.prop_38243_ringed`: a sheaf of modules `F` is flat (`- ⊗ F` is exact) if and
  only if its stalks are flat.
* `Buffalo.AG.Part08.def_38502`: relative flatness, defined on the stalks.
* `Buffalo.AG.Part08.prop_38374_scheme`: `M~` is flat on `Spec A` if and only if `M` is flat.
* `Buffalo.AG.Part08.prop_3624_scheme`: relative flatness descends along a faithfully flat morphism.

## References

* the Buffalo lectures on algebraic geometry (1973), videos `Oqhr-Gt66es` (10:37:23, 10:39:34,
  10:41:42) and `vuys5SNs2eQ` (1:00:24)
* Stacks Project, tags 01U3, 047C, 05NE and 08KT
-/

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace Buffalo.AG.Part08

/-- Oqhr-Gt66es-38502 (10:41:42) [prop] An `𝒪_X`-module `F` is flat relative to `f : X ⟶ Y` when
each of its stalks `F_x` is flat over `𝒪_{Y, f x}`. -/
@[buffalo "Oqhr-Gt66es-38502"]
theorem def_38502 {X Y : RingedSpace.{u}} (f : X ⟶ Y)
    (F : SheafOfModules.{u} ((sheafCompose (Opens.grothendieckTopology X)
      (forget₂ CommRingCat.{u} RingCat.{u})).obj X.sheaf)) :
    IsFlatOver f F ↔ ∀ x : X, IsFlatOverAt f F x := Iff.rfl

noncomputable local instance (X : TopCat.{u}) :
    HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u} :=
  hasSheafifyEssentiallySmallSite _ _

noncomputable local instance (X : TopCat.{u}) :
    (Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{u} :=
  GrothendieckTopology.WEqualsLocallyBijective.ofEssentiallySmall _

/-- The module structure of the stalk of a sheaf of modules over the stalk of the sheaf of
rings. -/
@[implicit_reducible]
noncomputable def stalkModule {X : TopCat.{u}}
    (O : Sheaf (Opens.grothendieckTopology X) CommRingCat.{u})
    (F : _root_.SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf.{u, u, u} O)) (x : X) :
    Module (TopCat.Presheaf.stalk (C := CommRingCat.{u}) (X := X) O.obj x)
      (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) (X := X) F.val.presheaf x) :=
  inferInstanceAs (Module (TopCat.Presheaf.stalk (C := CommRingCat.{u}) (X := X) O.obj x)
    (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) (X := X)
      ((id F.val : _root_.PresheafOfModules.{u}
        (O.obj ⋙ forget₂ CommRingCat.{u} RingCat.{u})).presheaf) x))

/-- Oqhr-Gt66es-38243 (10:37:23) [prop] A sheaf of modules `F` on a ringed space `(X, O)` is flat,
that is the functor `- ⊗ F` is exact, if and only if its stalks are flat over the stalks of `O`. -/
@[buffalo "Oqhr-Gt66es-38243"]
theorem prop_38243_ringed {X : TopCat.{u}}
    (O : Sheaf (Opens.grothendieckTopology X) CommRingCat.{u})
    (F : _root_.SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf.{u, u, u} O)) :
    AlgebraicGeometry.SheafOfModules.IsFlat F ↔
      ∀ x : X,
        @Module.Flat (TopCat.Presheaf.stalk (C := CommRingCat.{u}) (X := X) O.obj x)
          (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) (X := X) F.val.presheaf x) _ _
          (stalkModule O F x) :=
  AlgebraicGeometry.SheafOfModules.isFlat_iff_stalk_flat O F

/-- Oqhr-Gt66es-38374 (10:39:34) [prop] The quasi-coherent module `M~` on `Spec A` is flat if and
only if the `A`-module `M` is flat. -/
@[buffalo "Oqhr-Gt66es-38374"]
theorem prop_38374_scheme {A : CommRingCat.{u}} (M : ModuleCat.{u} A) :
    IsFlatOver (Scheme.Hom.toLRSHom (𝟙 (Spec A))).toShHom (tilde M) ↔ Module.Flat A M := by
  rw [← Spec.map_id]
  constructor
  · intro h
    refine Module.flat_of_localized_maximal M fun P hP => ?_
    exact (isFlatOverAt_spec_tilde_iff_flat_localizedModule (𝟙 A) M rfl ⟨P, hP.isPrime⟩).1
      (h ⟨P, hP.isPrime⟩)
  · intro h q
    refine (isFlatOverAt_spec_tilde_iff_flat_localizedModule (𝟙 A) M rfl q).2 ?_
    exact Module.Flat.trans A (Localization.AtPrime q.asIdeal) _

/-- vuys5SNs2eQ-3624 (1:00:24) [prop] For `g : Y' ⟶ Y` faithfully flat, not necessarily
quasi-compact, and a cartesian square, a quasi-coherent module `F` on `X` is flat over `Y` if and
only if its inverse image `F'` on `X'` is flat over `Y'`. -/
@[buffalo "vuys5SNs2eQ-3624"]
theorem prop_3624_scheme {X Y Y' X' : Scheme.{u}} {f : X ⟶ Y} {g : Y' ⟶ Y} {g' : X' ⟶ X}
    {f' : X' ⟶ Y'} (h : IsPullback g' f' f g)
    (F : SheafOfModules.{u} (structureSheafRing X.toRingedSpace))
    [F.IsQuasicoherent] [Flat g] [Surjective g] :
    IsFlatOver f.toLRSHom.toShHom F ↔ IsFlatOver f'.toLRSHom.toShHom
      ((RingedSpaceModuleAdjunction.modulePullback g'.toLRSHom.toShHom).obj F) := by
  have hs : Surjective g' := MorphismProperty.of_isPullback (P := @Surjective) h.flip ‹_›
  have key := setOf_isFlatOverAt_modulePullback h F
  constructor
  · exact fun hF x' => key.symm.subset (show g' x' ∈ {x | _} from hF (g' x'))
  · intro hF x
    obtain ⟨x', rfl⟩ := hs.surj x
    exact key.subset (hF x')

end Buffalo.AG.Part08
