/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.RepresentationTheory.Folder10KoszulCategory
import Grothendieck.Attr

/-!
# Folder 10, pages 121 and 123: the forgetful functor of graded spaces

Page 121 asks to prove that graded spaces with the Koszul symmetry have no fibre functor, « même
en se bornant aux vectoriels de dimension finie »; page 123 notes that in characteristic `2`
« Koko ne change rien », so that « tous nos ennuis et distinguos disparaissent »: the forgetful
functor `Gradf(k) → Vect(k)`, `X ↦ ⊕ X_n`, is then a fibre functor. `Folder10KoszulCategory.lean`
proves that in characteristic `2` the Koszul symmetry is the plain one; here the forgetful functor
itself is built as a braided functor.

## Main results

* `total`, `totalFunctor`: the total space `⊕ₙ Xₙ` of a graded `k`-vector space, as a functor
  `GradedObject ℤ (ModuleCat k) ⥤ ModuleCat k`; it is faithful (`totalMap_add`: additive on maps;
  Mathlib puts no preadditive structure on graded objects, `Koszul k` has one).
* `totalδ`, `totalη`: the comparison maps `⊕ (X ⊗ Y)ₙ → (⊕ Xₙ) ⊗ (⊕ Yₙ)` and `⊕ 1ₙ → k`, which are
  isomorphisms (`totalμ`, `totalε`) and make `totalFunctor` an oplax monoidal functor, hence a
  monoidal functor (`totalMonoidal`); it respects the plain symmetry (`totalBraided`).
* `koszulForget`: the composite `Koszul k ⥤ ModuleCat k`, additive and faithful, and braided in
  characteristic `2` (`koszulForgetBraided`).
* `FinKoszul k`: the full braided subcategory of graded spaces of finite total dimension, i.e.
  with finitely many nonzero components, all finite-dimensional.
* `finKoszul_no_fibre_functor`: the claim of page 121 on finite-dimensional graded spaces, « même
  en se bornant aux vectoriels de dimension finie »: in characteristic `≠ 2` there is no additive
  faithful braided functor from `FinKoszul k` to `K`-vector spaces.
* `koszul_fibre_functor_of_two`, `finKoszul_fibre_functor_of_two`: in characteristic `2` there is
  a braided additive faithful functor from `Koszul k` (resp. `FinKoszul k`) to `k`-vector spaces
  (resp. with finite-dimensional values): the claim of page 121 fails, as page 123 says.

## Divergences

Page 123 says only that the troubles disappear in characteristic `2`; the fibre functor meant is
the forgetful functor of page 121 (« foncteurs oublis »), which is the one built here. The finite
subcategory is defined by the finite dimension of the total space; that this means finitely many
nonzero finite-dimensional components is standard and not formalised (only
`finiteDimensional_of_finKoszul`, each component is finite-dimensional, is proved).

## References

* A. Grothendieck, cote 10, pp. 121, 123; modernised reading `transcripts/10/10.modern.tex`
-/

@[expose] public noncomputable section

namespace Grothendieck.Folder10.KoszulForget

open CategoryTheory Limits MonoidalCategory GradedObject GradedObject.Monoidal DirectSum
open Grothendieck.Folder10.KoszulCategory

universe u

variable {k : Type u} [Field k]

section Total

variable (X Y Z : GradedObject ℤ (ModuleCat.{u} k))

/-- The total space `⊕ₙ Xₙ` of a graded vector space. -/
abbrev total : ModuleCat.{u} k := ModuleCat.of k (⨁ n, X n)

/-- The inclusion of the component of degree `n` in the total space. -/
def lofHom (n : ℤ) : X n ⟶ total X := ModuleCat.ofHom (DirectSum.lof k ℤ (fun n => X n) n)

variable {X Y Z}

lemma total_hom_ext {M : ModuleCat.{u} k} {f g : total X ⟶ M}
    (h : ∀ n, lofHom X n ≫ f = lofHom X n ≫ g) : f = g :=
  ModuleCat.hom_ext (DirectSum.linearMap_ext k fun n => congrArg ModuleCat.Hom.hom (h n))

lemma lofHom_mono (n : ℤ) : Mono (lofHom X n) :=
  (ModuleCat.mono_iff_injective _).mpr (DirectSum.of_injective n)

/-- The map of total spaces induced by a map of graded objects. -/
def totalMap (f : X ⟶ Y) : total X ⟶ total Y :=
  ModuleCat.ofHom (DirectSum.lmap fun n => (f n).hom)

@[reassoc (attr := simp)]
lemma lofHom_totalMap (f : X ⟶ Y) (n : ℤ) : lofHom X n ≫ totalMap f = f n ≫ lofHom Y n :=
  ModuleCat.hom_ext (LinearMap.ext fun x => DirectSum.lmap_lof (fun n => (f n).hom) n x)

lemma totalMap_add (f g : X ⟶ Y) :
    totalMap (fun n => f n + g n) = totalMap f + totalMap g :=
  total_hom_ext fun n => by
    rw [lofHom_totalMap, Preadditive.comp_add, lofHom_totalMap, lofHom_totalMap]
    exact Preadditive.add_comp _ _ _ (f n) (g n) _

variable (k) in
/-- The total space functor `X ↦ ⊕ₙ Xₙ`, the forgetful functor `Gradf(k) → Vect(k)`. -/
def totalFunctor : GradedObject ℤ (ModuleCat.{u} k) ⥤ ModuleCat.{u} k where
  obj := total
  map := totalMap
  map_id X := total_hom_ext fun n => by
    rw [lofHom_totalMap, categoryOfGradedObjects_id, Category.id_comp, Category.comp_id]
  map_comp f g := total_hom_ext fun n => by
    simp only [lofHom_totalMap, lofHom_totalMap_assoc, categoryOfGradedObjects_comp,
      Category.assoc]

@[reassoc (attr := simp)]
lemma lofHom_map (f : X ⟶ Y) (n : ℤ) :
    lofHom X n ≫ (totalFunctor k).map f = f n ≫ lofHom Y n :=
  lofHom_totalMap f n

instance : (totalFunctor k).Faithful where
  map_injective {X Y} {f g} h := by
    funext n
    have := lofHom_mono (X := Y) n
    rw [← cancel_mono (lofHom Y n), ← lofHom_map, ← lofHom_map, h]

/-! The comparison map `⊕ (X ⊗ Y)ₙ → (⊕ Xₙ) ⊗ (⊕ Yₙ)`. -/

variable (X Y) in
/-- The cotensorator of the total space functor. -/
def totalδ : total (Monoidal.tensorObj X Y) ⟶ total X ⊗ total Y :=
  ModuleCat.ofHom (DirectSum.toModule k ℤ _ fun n =>
    (tensorObjDesc (k := n) fun i j _ => lofHom X i ⊗ₘ lofHom Y j).hom)

@[reassoc (attr := simp)]
lemma lofHom_totalδ (n : ℤ) :
    lofHom (Monoidal.tensorObj X Y) n ≫ totalδ X Y =
      tensorObjDesc (k := n) fun i j _ => lofHom X i ⊗ₘ lofHom Y j :=
  ModuleCat.hom_ext (LinearMap.ext fun x => by
    change DirectSum.toModule k ℤ _ _ ((lofHom (Monoidal.tensorObj X Y) n).hom x) = _
    exact DirectSum.toModule_lof (M := fun n => (Monoidal.tensorObj X Y n).carrier) k n x)

@[reassoc]
lemma ι_lofHom_totalδ (i j n : ℤ) (h : i + j = n) :
    ιTensorObj X Y i j n h ≫ lofHom (Monoidal.tensorObj X Y) n ≫ totalδ X Y =
      lofHom X i ⊗ₘ lofHom Y j := by
  rw [lofHom_totalδ, ι_tensorObjDesc]

lemma tensor_total_ext {M : ModuleCat.{u} k} {f g : total X ⊗ total Y ⟶ M}
    (h : ∀ i j, (lofHom X i ⊗ₘ lofHom Y j) ≫ f = (lofHom X i ⊗ₘ lofHom Y j) ≫ g) : f = g := by
  refine ModuleCat.hom_ext (TensorProduct.ext (DirectSum.linearMap_ext k fun i =>
    LinearMap.ext fun x => DirectSum.linearMap_ext k fun j => LinearMap.ext fun y => ?_))
  exact congrArg (fun φ => ModuleCat.Hom.hom φ (x ⊗ₜ[k] y)) (h i j)

variable (X Y) in
/-- The tensorator of the total space functor, inverse to `totalδ`. -/
def totalμ : total X ⊗ total Y ⟶ total (Monoidal.tensorObj X Y) :=
  ModuleCat.ofHom (TensorProduct.lift (DirectSum.toModule k ℤ _ fun i =>
    LinearMap.flip (DirectSum.toModule k ℤ _ fun j => LinearMap.flip
      ((TensorProduct.mk k (X i) (Y j)).compr₂
        (ιTensorObj X Y i j (i + j) rfl ≫ lofHom (Monoidal.tensorObj X Y) (i + j)).hom))))

lemma totalμ_tmul (i j : ℤ) (x : X i) (y : Y j) :
    (totalμ X Y).hom (lof k ℤ (fun n => X n) i x ⊗ₜ[k] lof k ℤ (fun n => Y n) j y) =
      (ιTensorObj X Y i j (i + j) rfl ≫ lofHom (Monoidal.tensorObj X Y) (i + j)).hom
        (x ⊗ₜ[k] y) := by
  change TensorProduct.lift _ (_ ⊗ₜ[k] _) = _
  rw [TensorProduct.lift.tmul, DirectSum.toModule_lof, LinearMap.flip_apply, DirectSum.toModule_lof,
    LinearMap.flip_apply, LinearMap.compr₂_apply, TensorProduct.mk_apply]

@[reassoc]
lemma tensor_lofHom_totalμ (i j : ℤ) :
    (lofHom X i ⊗ₘ lofHom Y j) ≫ totalμ X Y =
      ιTensorObj X Y i j (i + j) rfl ≫ lofHom (Monoidal.tensorObj X Y) (i + j) :=
  ModuleCat.MonoidalCategory.tensor_ext fun x y => totalμ_tmul i j x y

lemma totalμ_totalδ : totalμ X Y ≫ totalδ X Y = 𝟙 _ :=
  tensor_total_ext fun i j => by
    rw [tensor_lofHom_totalμ_assoc, ι_lofHom_totalδ, Category.comp_id]

lemma totalδ_totalμ : totalδ X Y ≫ totalμ X Y = 𝟙 _ :=
  total_hom_ext fun n => tensorObj_ext _ _ fun i j h => by
    subst h
    rw [ι_lofHom_totalδ_assoc, tensor_lofHom_totalμ, Category.comp_id]

instance : IsIso (totalδ X Y) := ⟨totalμ X Y, totalδ_totalμ, totalμ_totalδ⟩

variable (X Y) in
@[reassoc]
lemma totalδ_natural {X' Y' : GradedObject ℤ (ModuleCat.{u} k)} (f : X ⟶ X') (g : Y ⟶ Y') :
    totalδ X Y ≫ (totalMap f ⊗ₘ totalMap g) = totalMap (Monoidal.tensorHom f g) ≫ totalδ X' Y' :=
  total_hom_ext fun n => tensorObj_ext _ _ fun i j h => by
    simp only [ι_lofHom_totalδ_assoc, lofHom_totalMap_assoc, ι_tensorHom_assoc, ι_lofHom_totalδ,
      MonoidalCategory.tensorHom_comp_tensorHom, lofHom_totalMap]

variable (X Y Z) in
lemma totalδ_assoc :
    totalδ (Monoidal.tensorObj X Y) Z ≫ (totalδ X Y ▷ total Z) ≫
        (α_ (total X) (total Y) (total Z)).hom =
      totalMap (Monoidal.associator X Y Z).hom ≫ totalδ X (Monoidal.tensorObj Y Z) ≫
        (total X ◁ totalδ Y Z) :=
  total_hom_ext fun n => tensorObj₃'_ext _ _ fun i₁ i₂ i₃ h => by
    rw [lofHom_totalMap_assoc, ιTensorObj₃'_associator_hom_assoc]
    simp only [ιTensorObj₃', ιTensorObj₃, Category.assoc, ι_lofHom_totalδ_assoc,
      ι_lofHom_totalδ, ← MonoidalCategory.tensorHom_id, ← MonoidalCategory.id_tensorHom,
      MonoidalCategory.tensorHom_comp_tensorHom_assoc, MonoidalCategory.tensorHom_comp_tensorHom,
      Category.id_comp, Category.comp_id, MonoidalCategory.associator_naturality]

/-! The unit. -/

/-- The counit `⊕ₙ 1ₙ → k`: the projection on the component of degree `0`. -/
def totalη :
    total (Monoidal.tensorUnit : GradedObject ℤ (ModuleCat.{u} k)) ⟶ 𝟙_ (ModuleCat.{u} k) :=
  ModuleCat.ofHom (DirectSum.component k ℤ
      (fun n => (Monoidal.tensorUnit : GradedObject ℤ (ModuleCat.{u} k)) n) 0) ≫
    (tensorUnit₀ (I := ℤ) (C := ModuleCat.{u} k)).hom

/-- The unit `k → ⊕ₙ 1ₙ`, inverse to `totalη`. -/
def totalε :
    𝟙_ (ModuleCat.{u} k) ⟶ total (Monoidal.tensorUnit : GradedObject ℤ (ModuleCat.{u} k)) :=
  (tensorUnit₀ (I := ℤ) (C := ModuleCat.{u} k)).inv ≫ lofHom _ 0

@[reassoc (attr := simp)]
lemma lofHom_totalη :
    lofHom (Monoidal.tensorUnit : GradedObject ℤ (ModuleCat.{u} k)) 0 ≫ totalη =
      (tensorUnit₀ (I := ℤ) (C := ModuleCat.{u} k)).hom := by
  have : lofHom (Monoidal.tensorUnit : GradedObject ℤ (ModuleCat.{u} k)) 0 ≫
      ModuleCat.ofHom (DirectSum.component k ℤ
        (fun n => (Monoidal.tensorUnit : GradedObject ℤ (ModuleCat.{u} k)) n) 0) = 𝟙 _ :=
    ModuleCat.hom_ext (LinearMap.ext fun x => DirectSum.component.lof_self
      (M := fun n => ((Monoidal.tensorUnit : GradedObject ℤ (ModuleCat.{u} k)) n).carrier) k 0 x)
  rw [totalη, reassoc_of% this]

lemma totalε_totalη : totalε ≫ totalη = 𝟙 (𝟙_ (ModuleCat.{u} k)) := by
  rw [totalε, Category.assoc, lofHom_totalη, Iso.inv_hom_id]

lemma totalη_totalε :
    totalη ≫ totalε = 𝟙 (total (Monoidal.tensorUnit : GradedObject ℤ (ModuleCat.{u} k))) :=
  total_hom_ext fun n => by
    by_cases hn : n = 0
    · subst hn
      rw [totalε, lofHom_totalη_assoc, Iso.hom_inv_id_assoc, Category.comp_id]
    · exact (isInitialTensorUnitApply n hn).hom_ext _ _

instance : IsIso (totalη (k := k)) := ⟨totalε, totalη_totalε, totalε_totalη⟩

variable (X) in
lemma totalδ_leftUnitor :
    (λ_ (total X)).inv =
      totalMap (Monoidal.leftUnitor X).inv ≫
        totalδ (Monoidal.tensorUnit : GradedObject ℤ (ModuleCat.{u} k)) X ≫ totalη ▷ total X :=
  total_hom_ext fun n => by
    simp only [lofHom_totalMap_assoc, Monoidal.leftUnitor_inv_apply, Category.assoc,
      ι_lofHom_totalδ_assoc, ← MonoidalCategory.tensorHom_id, ← MonoidalCategory.id_tensorHom,
      MonoidalCategory.tensorHom_comp_tensorHom, lofHom_totalη, Iso.inv_hom_id, Category.id_comp,
      Category.comp_id,
      MonoidalCategory.leftUnitor_inv_naturality]

variable (X) in
lemma totalδ_rightUnitor :
    (ρ_ (total X)).inv =
      totalMap (Monoidal.rightUnitor X).inv ≫
        totalδ X (Monoidal.tensorUnit : GradedObject ℤ (ModuleCat.{u} k)) ≫ total X ◁ totalη :=
  total_hom_ext fun n => by
    simp only [lofHom_totalMap_assoc, Monoidal.rightUnitor_inv_apply, Category.assoc,
      ι_lofHom_totalδ_assoc, ← MonoidalCategory.tensorHom_id, ← MonoidalCategory.id_tensorHom,
      MonoidalCategory.tensorHom_comp_tensorHom, lofHom_totalη, Iso.inv_hom_id, Category.id_comp,
      Category.comp_id,
      MonoidalCategory.rightUnitor_inv_naturality]

variable (k) in
/-- The total space functor is oplax monoidal, with `totalδ` and `totalη`. -/
@[implicit_reducible]
def totalOplax : (totalFunctor k).OplaxMonoidal where
  η := totalη
  δ X Y := totalδ X Y
  δ_natural_left {X Y} f X' := by
    rw [← MonoidalCategory.tensorHom_id, ← (totalFunctor k).map_id]
    exact totalδ_natural X X' f (𝟙 X')
  δ_natural_right {X Y} X' f := by
    rw [← MonoidalCategory.id_tensorHom, ← (totalFunctor k).map_id]
    exact totalδ_natural X' X (𝟙 X') f
  oplax_associativity X Y Z := totalδ_assoc X Y Z
  oplax_left_unitality X := totalδ_leftUnitor X
  oplax_right_unitality X := totalδ_rightUnitor X

/-- The total space functor is a ⊗-functor. -/
instance totalMonoidal : (totalFunctor k).Monoidal :=
  letI := totalOplax k
  haveI : IsIso (Functor.OplaxMonoidal.η (totalFunctor k)) := inferInstanceAs (IsIso totalη)
  haveI (X Y : GradedObject ℤ (ModuleCat.{u} k)) :
      IsIso (Functor.OplaxMonoidal.δ (totalFunctor k) X Y) :=
    inferInstanceAs (IsIso (totalδ X Y))
  Functor.Monoidal.ofOplaxMonoidal _

lemma totalFunctor_δ (X Y : GradedObject ℤ (ModuleCat.{u} k)) :
    Functor.OplaxMonoidal.δ (totalFunctor k) X Y = totalδ X Y := rfl

variable (X Y) in
@[reassoc]
lemma totalδ_braiding :
    totalMap (Monoidal.braiding X Y).hom ≫ totalδ Y X = totalδ X Y ≫ (β_ (total X) (total Y)).hom :=
  total_hom_ext fun n => tensorObj_ext _ _ fun i j h => by
    dsimp only [Monoidal.braiding]
    rw [lofHom_totalMap_assoc, ι_tensorObjDesc_assoc, Category.assoc, ι_lofHom_totalδ,
      ι_lofHom_totalδ_assoc, BraidedCategory.braiding_naturality]

lemma totalFunctor_braiding (X Y : GradedObject ℤ (ModuleCat.{u} k)) :
    (totalFunctor k).map (β_ X Y).hom ≫ Functor.OplaxMonoidal.δ (totalFunctor k) Y X =
      Functor.OplaxMonoidal.δ (totalFunctor k) X Y ≫
        (β_ ((totalFunctor k).obj X) ((totalFunctor k).obj Y)).hom :=
  totalδ_braiding X Y

/-- The total space functor respects the plain symmetry of graded objects. -/
instance totalBraided : (totalFunctor k).Braided where
  braided X Y := by
    rw [← cancel_mono (Functor.OplaxMonoidal.δ (totalFunctor k) Y X), Category.assoc,
      Category.assoc, Functor.Monoidal.μ_δ, Category.comp_id, totalFunctor_braiding,
      Functor.Monoidal.μ_δ_assoc]

end Total

section Koszul

variable (k)

/-- A graded space with the Koszul symmetry, seen as a graded object. -/
abbrev asGraded (X : Koszul k) : GradedObject ℤ (ModuleCat.{u} k) := X

/-- The forgetful functor `Gradf(k) → Vect(k)` on graded spaces with the Koszul symmetry. -/
abbrev koszulForget : Koszul k ⥤ ModuleCat.{u} k := koszulToPlain k ⋙ totalFunctor k

instance : (koszulForget k).Faithful :=
  inferInstanceAs ((𝟭 (GradedObject ℤ (ModuleCat.{u} k)) ⋙ totalFunctor k).Faithful)

instance : (koszulForget k).Additive where
  map_add {X Y f g} := totalMap_add (X := asGraded k X) (Y := asGraded k Y) f g

variable {k}

/-- In characteristic `2`, the forgetful functor respects the Koszul symmetry. -/
@[instance_reducible]
def koszulForgetBraided (h2 : (2 : k) = 0) : (koszulForget k).Braided :=
  letI := koszulToPlainBraided h2
  inferInstance

/-- Page 123: in characteristic `2` « tous nos ennuis et distinguos disparaissent »: the forgetful
functor `X ↦ ⊕ Xₙ` is an additive faithful braided functor from graded spaces with the Koszul
symmetry to `k`-vector spaces, so that the claim of page 121 (`koszul_no_fibre_functor`) needs
the characteristic to be `≠ 2`. -/
@[montpellier "10, 123"]
theorem koszul_fibre_functor_of_two (h2 : (2 : k) = 0) :
    ∃ (F : Koszul k ⥤ ModuleCat.{u} k) (_ : F.Braided), F.Additive ∧ F.Faithful :=
  ⟨koszulForget k, koszulForgetBraided h2, inferInstance, inferInstance⟩

/-! Finite-dimensional graded spaces. -/

variable (k) in
/-- Graded spaces of finite total dimension. -/
def finProp : ObjectProperty (Koszul k) := fun X => Module.Finite k (total (asGraded k X))

instance : (finProp k).IsMonoidal where
  prop_unit := by
    have : Module.Finite k (𝟙_ (ModuleCat.{u} k)) := inferInstanceAs (Module.Finite k k)
    exact Module.Finite.equiv (asIso (totalη (k := k))).toLinearEquiv.symm
  prop_tensor X Y hX hY := by
    have : Module.Finite k (⨁ n, asGraded k X n) := hX
    have : Module.Finite k (⨁ n, asGraded k Y n) := hY
    exact Module.Finite.equiv (M := TensorProduct k (⨁ n, asGraded k X n) (⨁ n, asGraded k Y n))
      (asIso (totalδ (asGraded k X) (asGraded k Y))).toLinearEquiv.symm

variable (k) in
/-- `Gradf(k)` restricted to finite-dimensional graded spaces, with the Koszul symmetry. -/
abbrev FinKoszul : Type (u + 1) := (finProp k).FullSubcategory

/-- Each component of a graded space of finite total dimension is finite-dimensional. -/
lemma finiteDimensional_of_finKoszul (X : FinKoszul k) (n : ℤ) :
    Module.Finite k (asGraded k X.obj n) :=
  have : Module.Finite k (total (asGraded k X.obj)) := X.property
  Module.Finite.of_injective (DirectSum.lof k ℤ (fun n => asGraded k X.obj n) n)
    (DirectSum.of_injective n)

variable (k) in
/-- The odd line has finite total dimension. -/
lemma finite_oddLine : Module.Finite k (total (oddLineG k)) := by
  have : Module.Finite k (oddLineG k 1) :=
    inferInstanceAs (Module.Finite k (PLift ((1 : ℤ) = 1) → k))
  refine Module.Finite.of_surjective (DirectSum.lof k ℤ (fun n => oddLineG k n) 1) fun x => ?_
  induction x using DirectSum.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | of n y =>
    by_cases hn : n = 1
    · subst hn
      exact ⟨y, rfl⟩
    · have := oddLine_subsingleton (k := k) hn
      refine ⟨0, ?_⟩
      rw [map_zero, Subsingleton.elim y 0, map_zero]
  | add a b ha hb =>
    obtain ⟨a', rfl⟩ := ha
    obtain ⟨b', rfl⟩ := hb
    exact ⟨a' + b', map_add _ a' b'⟩

variable (k) in
/-- The odd line `k[1]`, as a finite-dimensional graded space. -/
def finOddLine : FinKoszul k := ⟨oddLine k, finite_oddLine k⟩

/-- Page 121, « même en se bornant aux vectoriels de dimension finie »: in characteristic `≠ 2`
there is no fibre functor even on finite-dimensional graded spaces with the Koszul symmetry.
Stated contrapositively, as `koszul_no_fibre_functor`: an additive faithful braided functor
`FinKoszul k ⥤ ModuleCat K` forces `2 = 0` in `K`. -/
@[montpellier "10, 121"]
theorem finKoszul_no_fibre_functor {K : Type u} [Field K] (F : FinKoszul k ⥤ ModuleCat.{u} K)
    [F.Braided] [F.Additive] [F.Faithful] : (2 : K) = 0 :=
  KoszulFibre.two_eq_zero_of_braided F (finOddLine k)
    (ObjectProperty.hom_ext _ koszul_oddLine)
    fun h => oddLine_id_ne_zero (congrArg (fun f => f.hom) h)

variable (k) in
/-- The forgetful functor on finite-dimensional graded spaces. -/
abbrev finKoszulForget : FinKoszul k ⥤ ModuleCat.{u} k := (finProp k).ι ⋙ koszulForget k

/-- Page 123, on finite-dimensional graded spaces (the setting of page 121, « même en se bornant
aux vectoriels de dimension finie »): in characteristic `2` the forgetful functor is an additive
faithful braided functor to finite-dimensional `k`-vector spaces. -/
@[montpellier "10, 123"]
theorem finKoszul_fibre_functor_of_two (h2 : (2 : k) = 0) :
    ∃ (F : FinKoszul k ⥤ ModuleCat.{u} k) (_ : F.Braided),
      F.Additive ∧ F.Faithful ∧ ∀ X, Module.Finite k (F.obj X) :=
  letI := koszulForgetBraided h2
  ⟨finKoszulForget k, inferInstance, inferInstance, inferInstance, fun X => X.property⟩

end Koszul

end Grothendieck.Folder10.KoszulForget
