/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.AlgebraicGeometry.AGPart08BaseChangeStacks
public import StacksFrontier.AlgebraicGeometry.Modules.CoherentPullbackPushforward
public import StacksFrontier.AlgebraicGeometry.Modules.TildeExactness
public import StacksFrontier.AlgebraicGeometry.Scheme.QuasiCoherent.AffineTilde
public import StacksFrontier.Topology.Sheaves.Cohomology.TorAmplitude.FlatSurjectiveDescent
import Grothendieck.Attr

/-!
# Buffalo course, algebraic geometry, part 08: faithfully flat morphisms and inverse images

A morphism of schemes `f : X ⟶ Y` is faithfully flat, that is flat and surjective, if and only if
the inverse image functor `f^*`, from the `𝒪_Y`-modules to the `𝒪_X`-modules, is exact and faithful.
All modules are considered, not only the quasi-coherent ones.

If `f^*` is exact, the flatness of `f` is seen on the direct images `j_* M^~`, where `j` is the
inclusion of an affine open subset of `Y`. If moreover `f^*` is faithful and `y` is a point of `Y`
which is not in the image of `f`, the direct image of the structure sheaf of `Spec κ(y)` is a
nonzero module the inverse image of which vanishes, by flat base change.

## Main results

* `Buffalo.AG.Part08.flat_of_preservesMonomorphisms`: `f` is flat if `f^*` is exact.
* `Buffalo.AG.Part08.faithful_pullback`: `f^*` is faithful if `f` is flat and surjective.
* `Buffalo.AG.Part08.prop_39030_scheme`: the entry of the index.

## References

* the Buffalo lectures on algebraic geometry (1973), video `Oqhr-Gt66es` (10:50:30)
-/

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry TensorProduct
open Stacks.Cohomology.TorAmplitude.FlatDescent

universe u

namespace Buffalo.AG.Part08

theorem mono_map_of_natIso {C D : Type*} [Category* C] [Category* D] {F G : C ⥤ D} (e : F ≅ G)
    {M N : C} (m : M ⟶ N) (h : Mono (F.map m)) : Mono (G.map m) := by
  rw [← NatIso.naturality_1 e m]
  infer_instance

/-- A ring homomorphism `φ : A ⟶ B` is flat if the extension of scalars preserves the injective
homomorphisms. -/
theorem flat_of_mono_extendScalars {A B : CommRingCat.{u}} (φ : A ⟶ B)
    (h : ∀ {M N : ModuleCat.{u} A} (m : M ⟶ N), Mono m →
      Mono ((ModuleCat.extendScalars φ.hom).map m)) :
    φ.hom.Flat := by
  let := φ.hom.toAlgebra
  change Module.Flat A B
  rw [Module.Flat.iff_lTensor_preserves_injective_linearMap']
  intro M N _ _ _ _ m hm
  have h₁ := h (ModuleCat.ofHom m) ((ModuleCat.mono_iff_injective _).2 hm)
  exact (ModuleCat.mono_iff_injective _).1 h₁

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- If `f^*` preserves the monomorphisms, `f` is flat. -/
theorem flat_of_preservesMonomorphisms [(Scheme.Modules.pullback f).PreservesMonomorphisms] :
    Flat f := by
  refine ⟨fun {V} hV {U} hU e => flat_of_mono_extendScalars _ fun {M N} m hm => ?_⟩
  let φ := f.appLE V U e
  let j := hV.fromSpec
  let k := hU.fromSpec
  let h := Spec.map φ
  have hk : PreservesFiniteLimits (Scheme.Modules.pullback k) :=
    preservesFiniteLimits_modulesPullback_of_flat k
  have h₁ : Mono ((tilde.functor _).map m) := inferInstance
  have h₂ : Mono ((Scheme.Modules.pullback k).map ((Scheme.Modules.pullback f).map
      ((Scheme.Modules.pushforward j).map ((tilde.functor _).map m)))) := inferInstance
  let e₁ : Scheme.Modules.pullback f ⋙ Scheme.Modules.pullback k ≅
      Scheme.Modules.pullback j ⋙ Scheme.Modules.pullback h :=
    Scheme.Modules.pullbackComp k f ≪≫
      Scheme.Modules.pullbackCongr (hV.SpecMap_appLE_fromSpec f hU e).symm ≪≫
        (Scheme.Modules.pullbackComp h j).symm
  let e₂ : Scheme.Modules.pushforward j ⋙ Scheme.Modules.pullback f ⋙ Scheme.Modules.pullback k ≅
      Scheme.Modules.pullback h :=
    Functor.isoWhiskerLeft _ e₁ ≪≫ (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (asIso (Scheme.Modules.pullbackPushforwardAdjunction j).counit) _ ≪≫
        Functor.leftUnitor _
  let e₃ : tilde.functor _ ⋙ Scheme.Modules.pushforward j ⋙ Scheme.Modules.pullback f ⋙
      Scheme.Modules.pullback k ≅ ModuleCat.extendScalars φ.hom ⋙ tilde.functor _ :=
    Functor.isoWhiskerLeft _ e₂ ≪≫ pullbackTildeIso _ _ φ
  have h₃ : Mono ((tilde.functor _).map ((ModuleCat.extendScalars φ.hom).map m)) :=
    mono_map_of_natIso e₃ m h₂
  exact (tilde.functor _).mono_of_mono_map h₃

variable {f}

/-- The modules on an empty scheme vanish. -/
theorem isZero_of_isEmpty [IsEmpty X] (M : X.Modules) : IsZero M := by
  rw [IsZero.iff_id_eq_zero]
  refine Scheme.Modules.hom_ext _ _ fun U => ?_
  ext a
  have hU : U = ⊥ := by
    ext x
    exact isEmptyElim x
  have : Subsingleton Γ(X, U) := by
    rw [hU]
    infer_instance
  have : Subsingleton Γ(M, U) := Module.subsingleton Γ(X, U) Γ(M, U)
  exact Subsingleton.elim _ _

variable (f)

/-- If `f` is flat and the inverse image of a nonzero module is never zero, `f` is surjective. -/
theorem surjective_of_isZero [Flat f]
    (h : ∀ M : Y.Modules, IsZero ((Scheme.Modules.pullback f).obj M) → IsZero M) :
    Surjective f := by
  refine ⟨fun y => ?_⟩
  by_contra! hy
  let i := Y.fromSpecResidueField y
  let O : (Spec (Y.residueField y)).Modules := SheafOfModules.unit _
  have : O.IsQuasicoherent := inferInstance
  have he : IsEmpty ↥(pullback i f) := by
    refine ⟨fun z => hy (pullback.snd i f z) ?_⟩
    have h₁ : f (pullback.snd i f z) = i (pullback.fst i f z) := by
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, pullback.condition]
    have h₂ : i (pullback.fst i f z) ∈ Set.range i := ⟨_, rfl⟩
    rw [Scheme.range_fromSpecResidueField] at h₂
    rw [h₁]
    exact h₂
  have hi := (prop_1827_scheme (IsPullback.of_hasPullback i f) O).1
  have h₁ : IsZero ((Scheme.Modules.pullback f).obj ((Scheme.Modules.pushforward i).obj O)) :=
    IsZero.of_iso (Functor.map_isZero (Scheme.Modules.pushforward (pullback.snd i f))
      (isZero_of_isEmpty ((Scheme.Modules.pullback (pullback.fst i f)).obj O)))
        (@asIso _ _ _ _ _ hi)
  have h₂ := (IsZero.iff_id_eq_zero _).1 (h _ h₁)
  have h₃ : (1 : Γ(Spec (Y.residueField y), i ⁻¹ᵁ ⊤)) = 0 :=
    congrArg (fun φ : (Scheme.Modules.pushforward i).obj O ⟶ (Scheme.Modules.pushforward i).obj O =>
      φ.app ⊤ (1 : Γ(Spec (Y.residueField y), i ⁻¹ᵁ ⊤))) h₂
  have : Nonempty ↥(Spec (Y.residueField y)) := inferInstance
  have h₄ : Nontrivial Γ(Spec (Y.residueField y), i ⁻¹ᵁ ⊤) :=
    inferInstanceAs (Nontrivial Γ(Spec (Y.residueField y), ⊤))
  exact one_ne_zero h₃

/-- If `f` is flat and surjective, a module the inverse image of which is zero is zero. -/
theorem isZero_of_isZero_pullback [Flat f] [Surjective f] (M : Y.Modules)
    (hM : IsZero ((Scheme.Modules.pullback f).obj M)) : IsZero M :=
  isZero_of_isZero_modulePullback f.toLRSHom.toShHom f.surjective
    (fun x N => isZero_of_isZero_stalkBaseChange f.toLRSHom.toShHom x (Flat.stalkMap f x)
      (inferInstanceAs (IsLocalHom (f.stalkMap x).hom))
      (inferInstanceAs (IsLocalRing (Y.presheaf.stalk (f x))))
      (inferInstanceAs (IsLocalRing (X.presheaf.stalk x))) N) M hM

/-- If `f` is flat and surjective, the functor `f^*` is faithful. -/
theorem faithful_pullback [Flat f] [Surjective f] : (Scheme.Modules.pullback f).Faithful := by
  have := preservesFiniteLimits_modulesPullback_of_flat f
  have key {M N : Y.Modules} (φ : M ⟶ N) (h : (Scheme.Modules.pullback f).map φ = 0) : φ = 0 := by
    have h₁ : (Scheme.Modules.pullback f).map (factorThruImage φ) ≫
        (Scheme.Modules.pullback f).map (image.ι φ) = 0 := by
      rw [← Functor.map_comp, image.fac, h]
    have h₂ : (Scheme.Modules.pullback f).map (image.ι φ) = 0 :=
      (cancel_epi ((Scheme.Modules.pullback f).map (factorThruImage φ))).1
        (h₁.trans comp_zero.symm)
    have h₃ : IsZero (image φ) :=
      isZero_of_isZero_pullback f _ (IsZero.of_mono_eq_zero _ h₂)
    rw [← image.fac φ, h₃.eq_zero_of_src (image.ι φ), comp_zero]
  refine ⟨fun {M N} φ ψ h => sub_eq_zero.1 (key _ ?_)⟩
  rw [Functor.map_sub, h, sub_self]

/-- Oqhr-Gt66es-39030 (10:50:30) [prop] A morphism of schemes `f : X ⟶ Y` is faithfully flat, that
is flat and surjective, if and only if the inverse image functor `f^*`, from the modules on `Y` to
the modules on `X`, is exact and faithful. The functor `f^*` is always right exact. -/
@[buffalo "Oqhr-Gt66es-39030"]
theorem prop_39030_scheme :
    (Flat f ∧ Surjective f) ↔
      (PreservesFiniteLimits (Scheme.Modules.pullback f) ∧
        PreservesFiniteColimits (Scheme.Modules.pullback f)) ∧
          (Scheme.Modules.pullback f).Faithful := by
  constructor
  · rintro ⟨_, _⟩
    exact ⟨⟨preservesFiniteLimits_modulesPullback_of_flat f, inferInstance⟩, faithful_pullback f⟩
  · rintro ⟨⟨_, _⟩, _⟩
    have := flat_of_preservesMonomorphisms f
    refine ⟨this, surjective_of_isZero f fun M hM => ?_⟩
    rw [IsZero.iff_id_eq_zero] at hM ⊢
    refine (Scheme.Modules.pullback f).map_injective ?_
    exact ((Scheme.Modules.pullback f).map_id M).trans
      (hM.trans ((Scheme.Modules.pullback f).map_zero _ _).symm)

end Buffalo.AG.Part08
