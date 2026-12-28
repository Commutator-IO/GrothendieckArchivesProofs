/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Limits
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
public import Mathlib.CategoryTheory.ObjectProperty.ColimitsOfShape
public import Mathlib.CategoryTheory.ObjectProperty.LimitsOfShape
public import Mathlib.CategoryTheory.Sites.Limits
import Grothendieck.Attr

/-!
# Buffalo, topos theory: tensor product with a direct factor of a free module of finite rank

## Main results

* `tensorFreeIso`: `M ⊗ Oⁿ ≅ Mⁿ` for the tensor product of presheaves of modules;
* `isSheaf_tensor_free`: if `M` is a sheaf, the presheaf `M ⊗ Oⁿ` is a sheaf;
* `isSheaf_tensor_of_retract`: the same for `M ⊗ N`, with `N` a direct factor of `Oⁿ`;
* `tensorRetract`: `M ⊗ N` is the image of the projector of `M ⊗ Oⁿ` induced by that of `Oⁿ`.

## References

* Alexander Grothendieck, *Topos theory*, course at SUNY Buffalo, 1973.
-/

@[expose] public section

universe u v w

open CategoryTheory Limits MonoidalCategory

namespace Buffalo.Topos.Tensor

variable {C : Type v} [Category.{w} C] {O : Cᵒᵖ ⥤ CommRingCat.{u}}

instance : HasFiniteBiproducts (PresheafOfModulesOfCommRing.{u} O) :=
  Abelian.hasFiniteBiproducts

variable (O) in
/-- The constant free module of rank `n`. -/
noncomputable abbrev free (n : ℕ) : PresheafOfModulesOfCommRing.{u} O :=
  ⨁ fun _ : Fin n => 𝟙_ (PresheafOfModulesOfCommRing.{u} O)

variable (M : PresheafOfModulesOfCommRing.{u} O)

/-- PqCQM3Pcl6Q-7746 (2:09:06) [prop], first part: the presheaf tensor product `M ⊗ Oⁿ` is `Mⁿ`. -/
@[buffalo "PqCQM3Pcl6Q-7746"]
noncomputable def tensorFreeIso (n : ℕ) : M ⊗ free O n ≅ ⨁ fun _ : Fin n => M :=
  have := preservesColimitsOfSize_shrink.{0, u, 0, u} (tensorLeft M)
  have : (tensorLeft M).PreservesZeroMorphisms :=
    Functor.preservesZeroMorphisms_of_preserves_initial_object
  have := preservesBiproductsOfShape_of_preservesCoproductsOfShape (J := Fin n) (tensorLeft M)
  (tensorLeft M).mapBiproduct (fun _ : Fin n => 𝟙_ _) ≪≫ biproduct.mapIso fun _ => ρ_ M

/-- The presheaf of modules is a sheaf. -/
def IsSheafOfModules (J : GrothendieckTopology C) (M : PresheafOfModulesOfCommRing.{u} O) : Prop :=
  Presheaf.IsSheaf J ((PresheafOfModules.toPresheaf _).obj M)

variable (J : GrothendieckTopology C) {M}

lemma isSheaf_biproduct (hM : IsSheafOfModules J M) (n : ℕ) :
    IsSheafOfModules J (⨁ fun _ : Fin n => M) :=
  ObjectProperty.prop_of_isLimit (Presheaf.IsSheaf J)
    (isLimitOfPreserves (PresheafOfModules.toPresheaf _)
      (biproduct.isLimit fun _ : Fin n => M)) fun _ => hM

lemma isSheaf_retract {M N : PresheafOfModulesOfCommRing.{u} O} (r : Retract M N)
    (hN : IsSheafOfModules J N) : IsSheafOfModules J M :=
  let r' := r.map (PresheafOfModules.toPresheaf _)
  have : IsSplitMono r'.i := ⟨⟨r'.r, r'.retract⟩⟩
  ObjectProperty.prop_of_isLimit (Presheaf.IsSheaf J) (isSplitMonoEqualizes r'.i) (by
    rintro (_ | _) <;> exact hN)

/-- PqCQM3Pcl6Q-7746 (2:09:06) [prop], first part: if `M` is a sheaf of modules, the presheaf tensor
product `M ⊗ Oⁿ` is already a sheaf. -/
@[buffalo "PqCQM3Pcl6Q-7746"]
theorem isSheaf_tensor_free (hM : IsSheafOfModules J M) (n : ℕ) :
    IsSheafOfModules J (M ⊗ free O n) :=
  isSheaf_retract J (.ofIso (tensorFreeIso M n)) (isSheaf_biproduct J hM n)

variable (M) in
/-- PqCQM3Pcl6Q-7746 (2:09:06) [prop], second part: if `N` is a direct factor of `Oⁿ`, then `M ⊗ N`
is a direct factor of `M ⊗ Oⁿ = Mⁿ`. -/
@[buffalo "PqCQM3Pcl6Q-7746"]
noncomputable def tensorRetract {N : PresheafOfModulesOfCommRing.{u} O} {n : ℕ}
    (r : Retract N (free O n)) :
    Retract (M ⊗ N) (M ⊗ free O n) := r.map (tensorLeft M)

/-- PqCQM3Pcl6Q-7746 (2:09:06) [prop], second part: the projector of `M ⊗ Oⁿ` whose image is `M ⊗ N`
is the one induced by the projector of `Oⁿ` whose image is `N`. -/
@[buffalo "PqCQM3Pcl6Q-7746"]
theorem tensorRetract_projector {N : PresheafOfModulesOfCommRing.{u} O} {n : ℕ}
    (r : Retract N (free O n)) :
    (tensorRetract M r).r ≫ (tensorRetract M r).i = M ◁ (r.r ≫ r.i) :=
  (whiskerLeft_comp M r.r r.i).symm

/-- PqCQM3Pcl6Q-7746 (2:09:06) [prop], second part: if `M` is a sheaf of modules and `N` a direct
factor of `Oⁿ`, the presheaf tensor product `M ⊗ N` is already a sheaf. -/
@[buffalo "PqCQM3Pcl6Q-7746"]
theorem isSheaf_tensor_of_retract (hM : IsSheafOfModules J M)
    {N : PresheafOfModulesOfCommRing.{u} O} {n : ℕ} (r : Retract N (free O n)) :
    IsSheafOfModules J (M ⊗ N) :=
  isSheaf_retract J (tensorRetract M r) (isSheaf_tensor_free J hM n)

end Buffalo.Topos.Tensor
