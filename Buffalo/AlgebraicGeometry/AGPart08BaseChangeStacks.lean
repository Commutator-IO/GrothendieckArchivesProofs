/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import StacksFrontier.AlgebraicGeometry.AffineBaseChangeIso.Reduction
public import StacksFrontier.AlgebraicGeometry.FlatBaseChangeCohomology.Derived.FlatBaseChange
public import StacksFrontier.AlgebraicGeometry.ResolutionsAndBounds.QuasiCoherentExtension
public import StacksFrontier.Topology.Sheaves.Functors.Module.PullbackComp
import Grothendieck.Attr

/-!
# Buffalo, algebraic geometry, parts 07 and 08: direct images and base change

## Main results

* `Buffalo.AG.Part08.baseChangeMap`, `Buffalo.AG.Part08.prop_1625_ringed`: the base change morphism
  `g^* f_* F ⟶ f'_* g'^* F` of a commutative square of ringed spaces, and its characterisation by
  adjunction.
* `Buffalo.AG.Part08.prop_1827_scheme`: it is an isomorphism for `g` flat, `f` quasi-compact and
  quasi-separated, `F` quasi-coherent, and likewise for the higher direct images.
* `Buffalo.AG.Part08.prop_2356_scheme`: the same for `f` affine, without flatness.
* `Buffalo.AG.Part07.prop_24207_scheme`: extension of quasi-coherent modules from a retrocompact
  open subscheme.

## References

* the Buffalo lectures on algebraic geometry (1973), videos `vuys5SNs2eQ` (0:27:05 to 0:39:16) and
  `Oqhr-Gt66es` (6:43:27)
* Stacks Project, tags 02KG, 02KH and 01PE
-/

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry Stacks.AlgebraicGeometry

universe u

namespace Buffalo.AG.Part08

section Ringed

open RingedSpaceModuleAdjunction

variable {X X' S S' : RingedSpace.{u, u}} {f : X ⟶ S} {f' : X' ⟶ S'} {g : S' ⟶ S} {g' : X' ⟶ X}

/-- The canonical isomorphism `f_* g'_* ≅ g_* f'_*` for a commutative square of ringed spaces. -/
noncomputable def directImageSquare (w : g' ≫ f = f' ≫ g) :
    modulePushforward g' ⋙ modulePushforward f ≅ modulePushforward f' ⋙ modulePushforward g :=
  modulePushforwardComp g' f ≪≫ eqToIso (by rw [w]) ≪≫ (modulePushforwardComp f' g).symm

/-- The base change morphism `g^* f_* F ⟶ f'_* g'^* F` of a commutative square of ringed spaces: it
corresponds by adjunction to `f_* F ⟶ f_* g'_* g'^* F ≅ g_* f'_* g'^* F`. -/
noncomputable def baseChangeMap (w : g' ≫ f = f' ≫ g) :
    modulePushforward f ⋙ modulePullback g ⟶ modulePullback g' ⋙ modulePushforward f' where
  app F := ((modulePullbackPushforwardAdjunction g).homEquiv _ _).symm
    ((modulePushforward f).map ((modulePullbackPushforwardAdjunction g').unit.app F) ≫
      (directImageSquare w).hom.app ((modulePullback g').obj F))
  naturality F G φ := by
    have h₁ := (modulePullbackPushforwardAdjunction g').unit.naturality φ
    have h₂ := (directImageSquare w).hom.naturality ((modulePullback g').map φ)
    dsimp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map] at h₁ h₂ ⊢
    rw [← Adjunction.homEquiv_naturality_left_symm, ← Adjunction.homEquiv_naturality_right_symm,
      Category.assoc, ← h₂, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc, h₁]

/-- vuys5SNs2eQ-1625 (0:27:05) [prop] For a commutative square of ringed spaces and a module `F` on
`X` there is a canonical morphism `g^* f_* F ⟶ f'_* g'^* F`, natural in `F`; it is the only one
whose adjoint `f_* F ⟶ g_* f'_* g'^* F` is the direct image of the unit `F ⟶ g'_* g'^* F`. -/
@[buffalo "vuys5SNs2eQ-1625"]
theorem prop_1625_ringed (w : g' ≫ f = f' ≫ g)
    (F : SheafOfModules.{u} (structureSheafRing X)) :
    ∃! θ : (modulePullback g).obj ((modulePushforward f).obj F) ⟶
        (modulePushforward f').obj ((modulePullback g').obj F),
      (modulePullbackPushforwardAdjunction g).unit.app ((modulePushforward f).obj F) ≫
          (modulePushforward g).map θ =
        (modulePushforward f).map ((modulePullbackPushforwardAdjunction g').unit.app F) ≫
          (directImageSquare w).hom.app ((modulePullback g').obj F) := by
  refine ⟨(baseChangeMap w).app F, ?_, fun θ hθ => ?_⟩
  · exact (Adjunction.homEquiv_unit ..).symm.trans (Equiv.apply_symm_apply _ _)
  · have h : (modulePullbackPushforwardAdjunction g).homEquiv _ _ θ =
        (modulePushforward f).map ((modulePullbackPushforwardAdjunction g').unit.app F) ≫
          (directImageSquare w).hom.app ((modulePullback g').obj F) :=
      (Adjunction.homEquiv_unit ..).trans hθ
    exact ((Equiv.symm_apply_eq _).2 h.symm).symm

end Ringed

variable {X X' S S' : Scheme.{u}} {f : X ⟶ S} {f' : X' ⟶ S'} {g : S' ⟶ S} {g' : X' ⟶ X}

/-- vuys5SNs2eQ-1827 (0:30:27) [prop] For a cartesian square with `f` quasi-compact and
quasi-separated, `g` flat and `F` quasi-coherent, `g^* f_* F ⟶ f'_* g'^* F` is an isomorphism, and
so is `g^* R^i f_* F ⟶ R^i f'_* g'^* F` for every `i`. -/
@[buffalo "vuys5SNs2eQ-1827"]
theorem prop_1827_scheme (H : IsPullback g' f' f g) [Flat g] [QuasiCompact f] [QuasiSeparated f]
    (F : X.Modules) [F.IsQuasicoherent] :
    IsIso ((AffinePushforward.baseChangeNatTrans H.w).app F) ∧
      ∀ i : ℤ, IsIso (FlatBaseChangeDerived.higherBaseChangeMap H F i) :=
  ⟨FlatBaseChangeCohomology.isIso_baseChangeNatTrans_of_flat H F,
    fun i => FlatBaseChangeDerived.isIso_higherBaseChangeMap H F i⟩

/-- vuys5SNs2eQ-2356 (0:39:16) [prop] For `f` affine and `F` quasi-coherent, the morphism
`g^* f_* F ⟶ f'_* g'^* F` of a cartesian square is an isomorphism, without flatness. -/
@[buffalo "vuys5SNs2eQ-2356"]
theorem prop_2356_scheme (H : IsPullback g' f' f g) [IsAffineHom f] (F : X.Modules)
    [F.IsQuasicoherent] : IsIso ((AffinePushforward.baseChangeNatTrans H.w).app F) :=
  AffineBaseChangeIso.isIso_baseChangeNatTrans_of_isAffineHom H F

end Buffalo.AG.Part08

namespace Buffalo.AG.Part07

/-- Oqhr-Gt66es-24207 (6:43:27) [prop] Let `U` be a retrocompact open subset of `X`. For a
quasi-coherent `𝒪_U`-module `F` the direct image `i_* F` is quasi-coherent and restricts to `F`; so
`F` is the restriction of a quasi-coherent module on `X`. -/
@[buffalo "Oqhr-Gt66es-24207"]
theorem prop_24207_scheme {X : Scheme.{u}} (U : X.Opens) [QuasiCompact U.ι]
    (F : U.toScheme.Modules) [F.IsQuasicoherent] :
    ((Scheme.Modules.pushforward U.ι).obj F).IsQuasicoherent ∧
      IsIso ((Scheme.Modules.restrictAdjunction U.ι).counit.app F) ∧
      ∃ G : X.Modules, G.IsQuasicoherent ∧ Nonempty (G.restrict U.ι ≅ F) := by
  have h : ((Scheme.Modules.pushforward U.ι).obj F).IsQuasicoherent := inferInstance
  exact ⟨h, inferInstance, _, h, ⟨(Scheme.Modules.restrictFunctorAdjCounitIso U.ι).app F⟩⟩

end Buffalo.AG.Part07
