/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorPowerCoherence
public import StacksFrontier.AlgebraicGeometry.Modules.TensorInvertible
public import StacksFrontier.AlgebraicGeometry.PullbackTensorIso.Composite

/-!
# Buffalo, algebraic geometry, part 07: tensoring by a module and inverse images

The functor `M ↦ M ⊗ J` on the modules on a scheme, and its compatibility with the inverse images
along morphisms of schemes and with their composition, from the AxiomMath/Stacks library.

## Main results

* `Buffalo.AG.Part07.pullbackTwistIso`: the isomorphism `g^*(M ⊗ J) ≅ g^*M ⊗ g^*J`.
* `Buffalo.AG.Part07.pullbackTwistIso_comp`: its compatibility with the composition.

## References

* the Buffalo lectures on algebraic geometry (1973), video `Oqhr-Gt66es`
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace Buffalo.AG.Part07

section Twist

variable {X : Scheme.{u}}

/-- The functor `M ↦ M ⊗ J` on the modules on a scheme. -/
def twistFunctor (J : X.Modules) : X.Modules ⥤ X.Modules :=
  (Stacks.SheafOfModules.Tensor.sheafTensor.{_, _, u, u, u} ⟨X.sheaf.obj,
    Presheaf.isSheaf_of_isSheaf_comp _ (X.sheaf.obj) (forget₂ CommRingCat RingCat)
      (X.ringCatSheaf.property)⟩).flip.obj J

/-- The morphism `M ⊗ J ⟶ M ⊗ J'` given by `J ⟶ J'`. -/
def twistMap (M : X.Modules) {J J' : X.Modules} (b : J ⟶ J') :
    (twistFunctor J).obj M ⟶ (twistFunctor J').obj M :=
  ((Stacks.SheafOfModules.Tensor.sheafTensor.{_, _, u, u, u} ⟨X.sheaf.obj,
    Presheaf.isSheaf_of_isSheaf_comp _ (X.sheaf.obj) (forget₂ CommRingCat RingCat)
      (X.ringCatSheaf.property)⟩).obj M).map b

theorem twistMap_naturality {M M' J J' : X.Modules} (a : M ⟶ M') (b : J ⟶ J') :
    (twistFunctor J).map a ≫ twistMap M' b = twistMap M b ≫ (twistFunctor J').map a :=
  ((Stacks.SheafOfModules.Tensor.sheafTensor.{_, _, u, u, u} ⟨X.sheaf.obj,
    Presheaf.isSheaf_of_isSheaf_comp _ (X.sheaf.obj) (forget₂ CommRingCat RingCat)
      (X.ringCatSheaf.property)⟩).map a).naturality b |>.symm

/-- The isomorphism `M ⊗ J ≅ M ⊗ J'` given by `J ≅ J'`. -/
def twistIso (M : X.Modules) {J J' : X.Modules} (b : J ≅ J') :
    (twistFunctor J).obj M ≅ (twistFunctor J').obj M :=
  ((Stacks.SheafOfModules.Tensor.sheafTensor.{_, _, u, u, u} ⟨X.sheaf.obj,
    Presheaf.isSheaf_of_isSheaf_comp _ (X.sheaf.obj) (forget₂ CommRingCat RingCat)
      (X.ringCatSheaf.property)⟩).obj M).mapIso b

theorem twistIso_hom (M : X.Modules) {J J' : X.Modules} (b : J ≅ J') :
    (twistIso M b).hom = twistMap M b.hom :=
  rfl

theorem isEquivalence_twistFunctor (J : X.Modules)
    [AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property J] :
    (twistFunctor J).IsEquivalence :=
  Scheme.Modules.isEquivalence_invertibleTensorRightFunctor J

theorem isInvertible_twist (L J : X.Modules)
    (hL : AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L)
    (hJ : AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property J) :
    AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property
      ((twistFunctor J).obj L) :=
  have := Stacks.SheafOfModules.IsInvertible.ofAlgebraicGeometry _ _ L hL
  have := Stacks.SheafOfModules.IsInvertible.ofAlgebraicGeometry _ _ J hJ
  Stacks.SheafOfModules.IsInvertible.toAlgebraicGeometry _ _ _
    (Stacks.SheafOfModules.isInvertible_tensorSheaf X.sheaf.obj X.ringCatSheaf.property L J)

/-- If `L ⊗ J` and `J` are invertible, then `L` is invertible. -/
theorem isInvertible_of_twist (L J N : X.Modules) (e : (twistFunctor J).obj L ≅ N)
    (hN : AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property N)
    (hJ : AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property J) :
    AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L := by
  have h₁ := isInvertible_twist N (Scheme.Modules.tensorInverse J) hN
    (Scheme.Modules.isInvertible_tensorInverse J)
  have e' : (twistFunctor (Scheme.Modules.tensorInverse J)).obj N ≅ L :=
    (twistFunctor (Scheme.Modules.tensorInverse J)).mapIso e.symm ≪≫
      Scheme.Modules.tensorInverseCancelIso L J
  have := Stacks.SheafOfModules.IsInvertible.ofAlgebraicGeometry _ _ _ h₁
  exact Stacks.SheafOfModules.IsInvertible.toAlgebraicGeometry _ _ _
    (Stacks.SheafOfModules.isInvertible_of_iso _ _ e')

variable {X' X'' : Scheme.{u}}

/-- The isomorphism `g^*(M ⊗ J) ≅ g^*M ⊗ g^*J`. -/
def pullbackTwistIso (g : X' ⟶ X) (M J : X.Modules) :
    (Scheme.Modules.pullback g).obj ((twistFunctor J).obj M) ≅
      (twistFunctor ((Scheme.Modules.pullback g).obj J)).obj
        ((Scheme.Modules.pullback g).obj M) :=
  Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso g M J

theorem pullbackTwistIso_naturality (g : X' ⟶ X) {M M' : X.Modules} (a : M ⟶ M')
    (J : X.Modules) :
    (Scheme.Modules.pullback g).map ((twistFunctor J).map a) ≫ (pullbackTwistIso g M' J).hom =
      (pullbackTwistIso g M J).hom ≫
        (twistFunctor ((Scheme.Modules.pullback g).obj J)).map
          ((Scheme.Modules.pullback g).map a) := by
  have h := (Stacks.RingedSpace.comparisonNatTrans g.toLRSHom.toShHom).naturality
    ((a, 𝟙 J) : ((M, J) : _ × _) ⟶ (M', J))
  have e₁ : (Functor.uncurry.obj (Stacks.SheafOfModules.Tensor.sheafTensor.{_, _, u, u, u}
      ⟨X.toRingedSpace.presheaf, X.toRingedSpace.IsSheaf⟩)).map
        ((a, 𝟙 J) : ((M, J) : _ × _) ⟶ (M', J)) = (twistFunctor J).map a :=
    (whisker_eq _ (CategoryTheory.Functor.map_id _ J)).trans (Category.comp_id _)
  have e₂ : (Functor.uncurry.obj (Stacks.SheafOfModules.Tensor.sheafTensor.{_, _, u, u, u}
      ⟨X'.toRingedSpace.presheaf, X'.toRingedSpace.IsSheaf⟩)).map
        (((Scheme.Modules.pullback g).map a, (Scheme.Modules.pullback g).map (𝟙 J)) :
          (((Scheme.Modules.pullback g).obj M, (Scheme.Modules.pullback g).obj J) : _ × _) ⟶
            ((Scheme.Modules.pullback g).obj M', (Scheme.Modules.pullback g).obj J)) =
        (twistFunctor ((Scheme.Modules.pullback g).obj J)).map
          ((Scheme.Modules.pullback g).map a) := by
    rw [CategoryTheory.Functor.map_id]
    exact (whisker_eq _ (CategoryTheory.Functor.map_id _ _)).trans (Category.comp_id _)
  exact (eq_whisker (congrArg (Scheme.Modules.pullback g).map e₁.symm) _).trans
    (h.trans (whisker_eq _ e₂))

/-- The two contractions of an iterated inverse image, in Mathlib and in the Stacks library, are
the same. -/
theorem pullbackComp_eq_modulePullbackComp (f : X'' ⟶ X') (g : X' ⟶ X) :
    Scheme.Modules.pullbackComp f g = Stacks.DerivedPullback.Composition.modulePullbackComp
      f.toLRSHom.toShHom g.toLRSHom.toShHom :=
  rfl

/-- The isomorphism `g^*(M ⊗ J) ≅ g^*M ⊗ g^*J` is compatible with the composition of
morphisms. -/
theorem pullbackTwistIso_comp (f : X'' ⟶ X') (g : X' ⟶ X) (M J : X.Modules) :
    (Scheme.Modules.pullbackComp f g).hom.app ((twistFunctor J).obj M) ≫
        (pullbackTwistIso (f ≫ g) M J).hom =
      (Scheme.Modules.pullback f).map (pullbackTwistIso g M J).hom ≫
        (pullbackTwistIso f ((Scheme.Modules.pullback g).obj M)
          ((Scheme.Modules.pullback g).obj J)).hom ≫
        (twistFunctor _).map ((Scheme.Modules.pullbackComp f g).hom.app M) ≫
        twistMap _ ((Scheme.Modules.pullbackComp f g).hom.app J) := by
  rw [pullbackComp_eq_modulePullbackComp]
  exact Stacks.PullbackTensorComposition.comparison_comp f.toLRSHom.toShHom
    g.toLRSHom.toShHom M J

end Twist

end Buffalo.AG.Part07

end
