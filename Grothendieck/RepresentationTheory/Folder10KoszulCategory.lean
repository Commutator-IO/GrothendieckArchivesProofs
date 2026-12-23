/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.RepresentationTheory.Folder10KoszulFibre
import Grothendieck.Attr

/-!
# Folder 10, pages 121 and 123: graded spaces with the Koszul symmetry

Page 121 changes the symmetry of graded modules « en utilisant la règle de Koszul » and asks to
prove that the resulting ⊗-category has no fibre functor; page 123 adds that in characteristic `2`
« Koko ne change rien ». `Folder10KoszulFibre.lean` proves the claim for any braided category with
an object of self-symmetry `-1`; here the category itself is built.

## Main results

* `koszulBraiding`: on `GradedObject ℤ (ModuleCat k)`, the braiding of Mathlib (no sign) twisted by
  the sign automorphism `signHom`, `(-1)^{ij}` on `X_i ⊗ Y_j`; it satisfies both hexagons
  (`koszul_hexagon_forward`, `koszul_hexagon_reverse`) and is a symmetry (`koszul_symmetry`).
* `Koszul k`: graded `k`-vector spaces `Gradf(k)` with this symmetry, a preadditive symmetric
  monoidal category.
* `oddLine`, `koszul_oddLine`: the line `k` in degree `1` has self-symmetry `-1`.
* `koszul_no_fibre_functor`: an additive faithful braided functor from `Koszul k` to `K`-vector
  spaces exists only if `2 = 0` in `K`: the claim of page 121 in characteristic `≠ 2`.
* `koszul_hom_eq_of_two`: in characteristic `2` the Koszul symmetry is the symmetry of Mathlib
  (page 123); the identity of graded objects is then a braided functor from `Koszul k` to graded
  spaces with the plain symmetry (`koszulToPlainBraided`).

## Not formalised

The forgetful functor `Gradf(k) → Vect(k)`, `X ↦ ⊕ X_n`, as a monoidal functor: Mathlib has no
monoidal structure on the total-space functor of `GradedObject ℤ (ModuleCat k)`. In characteristic
`2` its compatibility with the symmetry is therefore proved only up to that step, through
`koszulToPlainBraided`. The page's « même en se bornant aux vectoriels de dimension finie » asks
for the stronger claim on finite-dimensional graded spaces only; that full monoidal subcategory is
not built (it contains `oddLine`, so `two_eq_zero_of_braided` would apply to it as it stands).

## References

* A. Grothendieck, cote 10, pp. 121, 123; modernised reading `transcripts/10/10.modern.tex`
-/

@[expose] public section

namespace Grothendieck.Folder10.KoszulCategory

open CategoryTheory Limits GradedObject GradedObject.Monoidal
open scoped MonoidalCategory

universe u

variable (k : Type u) [Field k]

/-- The Koszul sign `(-1)^{ij}`, in `k`. -/
def sgn (i j : ℤ) : k := ((i * j).negOnePow : ℤ)

variable {k}

lemma sgn_comm (i j : ℤ) : sgn k i j = sgn k j i := by rw [sgn, sgn, mul_comm]

lemma sgn_add_right (i j l : ℤ) : sgn k i (j + l) = sgn k i j * sgn k i l := by
  rw [sgn, sgn, sgn, mul_add, Int.negOnePow_add, Units.val_mul, Int.cast_mul]

lemma sgn_add_left (i j l : ℤ) : sgn k (i + j) l = sgn k i l * sgn k j l := by
  rw [sgn_comm, sgn_add_right, sgn_comm l i, sgn_comm l j]

lemma sgn_mul_self (i j : ℤ) : sgn k i j * sgn k i j = 1 := by
  rw [sgn, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]

lemma sgn_one_one : sgn k 1 1 = -1 := by
  rw [sgn, mul_one, Int.negOnePow_one, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]

lemma sgn_of_two (h2 : (2 : k) = 0) (i j : ℤ) : sgn k i j = 1 := by
  rcases Int.isUnit_iff.mp (i * j).negOnePow.isUnit with h | h
  · rw [sgn, h, Int.cast_one]
  · rw [sgn, h, Int.cast_neg, Int.cast_one]
    linear_combination -h2

section Graded

variable (X Y Z : GradedObject ℤ (ModuleCat.{u} k))

/-- The sign automorphism of `X ⊗ Y`: `(-1)^{ij}` on `X_i ⊗ Y_j`. -/
noncomputable def signHom : tensorObj X Y ⟶ tensorObj X Y :=
  fun n => tensorObjDesc fun i j h => sgn k i j • ιTensorObj X Y i j n h

@[reassoc]
lemma ι_signHom (i j n : ℤ) (h : i + j = n) :
    ιTensorObj X Y i j n h ≫ signHom X Y n = sgn k i j • ιTensorObj X Y i j n h :=
  ι_tensorObjDesc _ i j h

lemma signHom_signHom : signHom X Y ≫ signHom X Y = 𝟙 _ := by
  refine GradedObject.hom_ext _ _ fun n => tensorObj_ext _ _ fun i j h => ?_
  simp only [categoryOfGradedObjects_comp, ι_signHom_assoc, Linear.smul_comp, ι_signHom,
    smul_smul, sgn_mul_self, one_smul, categoryOfGradedObjects_id, Category.comp_id]

/-- The sign automorphism, as an isomorphism. -/
@[simps]
noncomputable def signIso : tensorObj X Y ≅ tensorObj X Y where
  hom := signHom X Y
  inv := signHom X Y
  hom_inv_id := signHom_signHom X Y
  inv_hom_id := signHom_signHom X Y

variable {X Y Z}

lemma signHom_natural {X' Y' : GradedObject ℤ (ModuleCat.{u} k)} (f : X ⟶ X') (g : Y ⟶ Y') :
    tensorHom f g ≫ signHom X' Y' = signHom X Y ≫ tensorHom f g := by
  refine GradedObject.hom_ext _ _ fun n => tensorObj_ext _ _ fun i j h => ?_
  simp only [categoryOfGradedObjects_comp, ι_tensorHom_assoc, ι_signHom, ι_signHom_assoc,
    Linear.smul_comp, Linear.comp_smul, ι_tensorHom]

variable (X Y Z)

/-- The Koszul symmetry: Mathlib's symmetry of graded objects composed with the sign. -/
noncomputable def koszulBraiding : tensorObj X Y ≅ tensorObj Y X :=
  signIso X Y ≪≫ braiding X Y

lemma koszulBraiding_hom :
    (koszulBraiding X Y).hom = signHom X Y ≫ (braiding X Y).hom := rfl

lemma whiskerRight_comp' {C : Type*} [Category C] [MonoidalCategory C]
    {X₁ X₂ X₃ : GradedObject ℤ C} (f : X₁ ⟶ X₂) (g : X₂ ⟶ X₃) (W : GradedObject ℤ C)
    [HasTensor X₁ W] [HasTensor X₂ W] [HasTensor X₃ W] :
    whiskerRight (f ≫ g) W = whiskerRight f W ≫ whiskerRight g W := by
  rw [Monoidal.tensorHom_comp_tensorHom, Category.comp_id]

lemma whiskerLeft_comp' {C : Type*} [Category C] [MonoidalCategory C]
    {X₁ X₂ X₃ : GradedObject ℤ C} (W : GradedObject ℤ C) (f : X₁ ⟶ X₂) (g : X₂ ⟶ X₃)
    [HasTensor W X₁] [HasTensor W X₂] [HasTensor W X₃] :
    whiskerLeft W (f ≫ g) = whiskerLeft W f ≫ whiskerLeft W g := by
  rw [Monoidal.tensorHom_comp_tensorHom, Category.comp_id]

/-! Signs on the summands of triple tensor products. -/

@[reassoc]
lemma ιTensorObj₃_signHom (i₁ i₂ i₃ j : ℤ) (h : i₁ + i₂ + i₃ = j) :
    ιTensorObj₃ X Y Z i₁ i₂ i₃ j h ≫ signHom X (tensorObj Y Z) j =
      sgn k i₁ (i₂ + i₃) • ιTensorObj₃ X Y Z i₁ i₂ i₃ j h := by
  rw [ιTensorObj₃, Category.assoc, ι_signHom, Linear.comp_smul]

@[reassoc]
lemma ιTensorObj₃'_signHom (i₁ i₂ i₃ j : ℤ) (h : i₁ + i₂ + i₃ = j) :
    ιTensorObj₃' X Y Z i₁ i₂ i₃ j h ≫ signHom (tensorObj X Y) Z j =
      sgn k (i₁ + i₂) i₃ • ιTensorObj₃' X Y Z i₁ i₂ i₃ j h := by
  rw [ιTensorObj₃', Category.assoc, ι_signHom, Linear.comp_smul]

@[reassoc]
lemma ιTensorObj₃'_whiskerRight_signHom (i₁ i₂ i₃ j : ℤ) (h : i₁ + i₂ + i₃ = j) :
    ιTensorObj₃' X Y Z i₁ i₂ i₃ j h ≫ (whiskerRight (signHom X Y) Z) j =
      sgn k i₁ i₂ • ιTensorObj₃' X Y Z i₁ i₂ i₃ j h := by
  rw [ιTensorObj₃', Category.assoc, ι_tensorHom, categoryOfGradedObjects_id,
    MonoidalCategory.tensorHom_id, ← Category.assoc, ← MonoidalCategory.comp_whiskerRight,
    ι_signHom, MonoidalLinear.smul_whiskerRight, Linear.smul_comp]

@[reassoc]
lemma ιTensorObj₃_whiskerLeft_signHom (i₁ i₂ i₃ j : ℤ) (h : i₁ + i₂ + i₃ = j) :
    ιTensorObj₃ X Y Z i₁ i₂ i₃ j h ≫ (whiskerLeft X (signHom Y Z)) j =
      sgn k i₂ i₃ • ιTensorObj₃ X Y Z i₁ i₂ i₃ j h := by
  rw [ιTensorObj₃, Category.assoc, ι_tensorHom, categoryOfGradedObjects_id,
    MonoidalCategory.id_tensorHom, ← Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
    ι_signHom, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp]

/-! The plain braiding on the summands, as in Mathlib's proof of the hexagons. -/

@[reassoc]
lemma ιTensorObj₃'_braiding_associator (i₁ i₂ i₃ j : ℤ) (h : i₁ + i₂ + i₃ = j) :
    ιTensorObj₃' X Y Z i₁ i₂ i₃ j h ≫ (whiskerRight (braiding X Y).hom Z) j ≫
        (associator Y X Z).hom j =
      ((β_ (X i₁) (Y i₂)).hom ▷ Z i₃) ≫ (α_ _ _ _).hom ≫
        ιTensorObj₃ Y X Z i₂ i₁ i₃ j (by rw [add_comm i₂ i₁, h]) := by
  dsimp only [braiding]
  rw [ιTensorObj₃'_eq X Y Z i₁ i₂ i₃ j h _ rfl, Category.assoc, ι_tensorHom_assoc,
    ← MonoidalCategory.tensorHom_id, MonoidalCategory.tensorHom_comp_tensorHom_assoc,
    Category.id_comp, ι_tensorObjDesc, categoryOfGradedObjects_id,
    MonoidalCategory.comp_tensor_id, Category.assoc, MonoidalCategory.tensorHom_id,
    MonoidalCategory.tensorHom_id,
    ← ιTensorObj₃'_eq_assoc Y X Z i₂ i₁ i₃ j (by rw [add_comm i₂ i₁, h]) (i₁ + i₂)
      (add_comm i₂ i₁), ιTensorObj₃'_associator_hom]

@[reassoc]
lemma ιTensorObj₃_braiding_associator (i₁ i₂ i₃ j : ℤ) (h : i₁ + i₂ + i₃ = j) :
    ιTensorObj₃ X Y Z i₁ i₂ i₃ j h ≫ (whiskerLeft X (braiding Y Z).hom) j ≫
        (associator X Z Y).inv j =
      (X i₁ ◁ (β_ (Y i₂) (Z i₃)).hom) ≫ (α_ _ _ _).inv ≫
        ιTensorObj₃' X Z Y i₁ i₃ i₂ j (by rw [add_assoc, add_comm i₃, ← add_assoc, h]) := by
  dsimp only [braiding]
  rw [ιTensorObj₃_eq X Y Z i₁ i₂ i₃ j h _ rfl, Category.assoc, ι_tensorHom_assoc,
    ← MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom_assoc,
    Category.id_comp, ι_tensorObjDesc, categoryOfGradedObjects_id,
    MonoidalCategory.id_tensor_comp, Category.assoc, MonoidalCategory.id_tensorHom,
    MonoidalCategory.id_tensorHom,
    ← ιTensorObj₃_eq_assoc X Z Y i₁ i₃ i₂ j (by rw [add_assoc, add_comm i₃, ← add_assoc, h])
      (i₂ + i₃) (add_comm _ _), ιTensorObj₃_associator_inv]

lemma koszul_hexagon_forward :
    (associator X Y Z).hom ≫ (koszulBraiding X (tensorObj Y Z)).hom ≫
        (associator Y Z X).hom =
      whiskerRight (koszulBraiding X Y).hom Z ≫ (associator Y X Z).hom ≫
        whiskerLeft Y (koszulBraiding X Z).hom := by
  have e := Monoidal.hexagon_forward X Y Z
  refine GradedObject.hom_ext _ _ fun j => tensorObj₃'_ext _ _ fun i₁ i₂ i₃ h => ?_
  have e' := congrArg (fun φ => ιTensorObj₃' X Y Z i₁ i₂ i₃ j h ≫ φ j) e
  simp only [categoryOfGradedObjects_comp] at e'
  rw [koszulBraiding_hom, koszulBraiding_hom, koszulBraiding_hom, whiskerRight_comp',
    whiskerLeft_comp']
  simp only [categoryOfGradedObjects_comp, Category.assoc]
  rw [ιTensorObj₃'_associator_hom_assoc, ιTensorObj₃_signHom_assoc, Linear.smul_comp,
    Linear.comp_smul, ← ιTensorObj₃'_associator_hom_assoc,
    ιTensorObj₃'_whiskerRight_signHom_assoc,
    Linear.smul_comp, ιTensorObj₃'_braiding_associator_assoc,
    ιTensorObj₃_whiskerLeft_signHom_assoc,
    Linear.smul_comp, Linear.comp_smul, Linear.comp_smul,
    ← ιTensorObj₃'_braiding_associator_assoc, e', smul_smul, sgn_add_right]

lemma koszul_hexagon_reverse :
    (associator X Y Z).inv ≫ (koszulBraiding (tensorObj X Y) Z).hom ≫
        (associator Z X Y).inv =
      whiskerLeft X (koszulBraiding Y Z).hom ≫ (associator X Z Y).inv ≫
        whiskerRight (koszulBraiding X Z).hom Y := by
  have e := Monoidal.hexagon_reverse X Y Z
  refine GradedObject.hom_ext _ _ fun j => tensorObj₃_ext _ _ fun i₁ i₂ i₃ h => ?_
  have e' := congrArg (fun φ => ιTensorObj₃ X Y Z i₁ i₂ i₃ j h ≫ φ j) e
  simp only [categoryOfGradedObjects_comp] at e'
  rw [koszulBraiding_hom, koszulBraiding_hom, koszulBraiding_hom, whiskerRight_comp',
    whiskerLeft_comp']
  simp only [categoryOfGradedObjects_comp, Category.assoc]
  rw [ιTensorObj₃_associator_inv_assoc, ιTensorObj₃'_signHom_assoc, Linear.smul_comp,
    Linear.comp_smul, ← ιTensorObj₃_associator_inv_assoc, ιTensorObj₃_whiskerLeft_signHom_assoc,
    Linear.smul_comp, ιTensorObj₃_braiding_associator_assoc,
    ιTensorObj₃'_whiskerRight_signHom_assoc,
    Linear.smul_comp, Linear.comp_smul, Linear.comp_smul,
    ← ιTensorObj₃_braiding_associator_assoc, e', smul_smul, sgn_add_left, mul_comm]

lemma koszul_symmetry : (koszulBraiding X Y).hom ≫ (koszulBraiding Y X).hom = 𝟙 _ := by
  refine GradedObject.hom_ext _ _ fun n => tensorObj_ext _ _ fun i j h => ?_
  dsimp only [koszulBraiding_hom, braiding]
  simp only [categoryOfGradedObjects_comp, Category.assoc, ι_signHom_assoc, Linear.smul_comp,
    ι_tensorObjDesc_assoc, ι_signHom_assoc, Linear.comp_smul, ι_tensorObjDesc,
    SymmetricCategory.symmetry_assoc, smul_smul, sgn_comm j i, sgn_mul_self, one_smul,
    categoryOfGradedObjects_id, Category.comp_id]

variable {X Y Z} in
lemma koszul_naturality_left {X' : GradedObject ℤ (ModuleCat.{u} k)} (f : X ⟶ X') :
    whiskerRight f Z ≫ (koszulBraiding X' Z).hom = (koszulBraiding X Z).hom ≫ whiskerLeft Z f := by
  rw [koszulBraiding_hom, koszulBraiding_hom, ← Category.assoc, signHom_natural, Category.assoc,
    Monoidal.braiding_naturality_left, Category.assoc]

variable {Y Z} in
lemma koszul_naturality_right (f : Y ⟶ Z) :
    whiskerLeft X f ≫ (koszulBraiding X Z).hom = (koszulBraiding X Y).hom ≫ whiskerRight f X := by
  rw [koszulBraiding_hom, koszulBraiding_hom, ← Category.assoc, signHom_natural, Category.assoc,
    Monoidal.braiding_naturality_right, Category.assoc]

/-- Page 123: in characteristic `2` the Koszul rule changes nothing. -/
@[montpellier "10, 123"]
theorem koszul_hom_eq_of_two (h2 : (2 : k) = 0) :
    (koszulBraiding X Y).hom = (braiding X Y).hom := by
  have : signHom X Y = 𝟙 _ := by
    refine GradedObject.hom_ext _ _ fun n => tensorObj_ext _ _ fun i j h => ?_
    rw [ι_signHom, sgn_of_two h2, one_smul, categoryOfGradedObjects_id, Category.comp_id]
  rw [koszulBraiding_hom, this, Category.id_comp]

end Graded

variable (k)

/-- Graded `k`-vector spaces `Gradf(k)`, graded by `ℤ`, with the Koszul symmetry. -/
def Koszul : Type (u + 1) := GradedObject ℤ (ModuleCat.{u} k)

noncomputable instance : Category (Koszul k) :=
  inferInstanceAs (Category (GradedObject ℤ (ModuleCat.{u} k)))

noncomputable instance : MonoidalCategory (Koszul k) :=
  inferInstanceAs (MonoidalCategory (GradedObject ℤ (ModuleCat.{u} k)))

instance : Preadditive (Koszul k) where
  homGroup X Y := @Pi.addCommGroup ℤ (fun i => (X : GradedObject ℤ (ModuleCat.{u} k)) i ⟶ Y i)
    fun _ => inferInstance
  add_comp _ _ _ f f' g := funext fun i => Preadditive.add_comp _ _ _ (f i) (f' i) (g i)
  comp_add _ _ _ f g g' := funext fun i => Preadditive.comp_add _ _ _ (f i) (g i) (g' i)

/-- Page 121: the symmetry of graded spaces « en utilisant la règle de Koszul ». -/
noncomputable instance : BraidedCategory (Koszul k) where
  braiding X Y := koszulBraiding X Y
  braiding_naturality_left f _ := koszul_naturality_left f
  braiding_naturality_right X _ _ f := koszul_naturality_right X f
  hexagon_forward X Y Z := koszul_hexagon_forward X Y Z
  hexagon_reverse X Y Z := koszul_hexagon_reverse X Y Z

noncomputable instance : SymmetricCategory (Koszul k) :=
  { (inferInstance : BraidedCategory (Koszul k)) with symmetry := fun X Y => koszul_symmetry X Y }

/-- The line `k` placed in degree `1`, as a graded object. -/
def oddLineG : GradedObject ℤ (ModuleCat.{u} k) := fun n => ModuleCat.of k (PLift (n = 1) → k)

/-- The odd line `k[1]` of `Koszul k`. -/
def oddLine : Koszul k := oddLineG k

variable {k}

lemma oddLine_subsingleton {n : ℤ} (hn : n ≠ 1) :
    Subsingleton (oddLineG k n) :=
  ⟨fun _ _ => funext fun p => absurd p.down hn⟩

lemma oddLine_eq (x : PLift ((1 : ℤ) = 1) → k) : x = x ⟨rfl⟩ • fun _ => (1 : k) := by
  funext p
  rw [Pi.smul_apply, smul_eq_mul, mul_one]

lemma tmul_comm_line (x y : PLift ((1 : ℤ) = 1) → k) : y ⊗ₜ[k] x = x ⊗ₜ[k] y := by
  rw [oddLine_eq x, oddLine_eq y, TensorProduct.smul_tmul_smul, TensorProduct.smul_tmul_smul,
    mul_comm]

lemma braiding_oddLine_one :
    (β_ (oddLineG k 1) (oddLineG k 1)).hom = 𝟙 _ := by
  refine ModuleCat.MonoidalCategory.tensor_ext fun x y => ?_
  rw [ModuleCat.MonoidalCategory.braiding_hom_apply, ModuleCat.id_apply]
  exact tmul_comm_line x y

/-- The odd line has self-symmetry `-1` for the Koszul rule. -/
theorem koszul_oddLine : (β_ (oddLine k) (oddLine k)).hom = -(𝟙 (oddLine k ⊗ oddLine k)) := by
  refine GradedObject.hom_ext _ _ fun n => tensorObj_ext _ _ fun i j h => ?_
  change ιTensorObj (oddLineG k) (oddLineG k) i j n h ≫
      (signHom (oddLineG k) (oddLineG k) ≫ (braiding (oddLineG k) (oddLineG k)).hom) n =
    ιTensorObj (oddLineG k) (oddLineG k) i j n h ≫
      (-(𝟙 (tensorObj (oddLineG k) (oddLineG k) n)))
  rw [Preadditive.comp_neg, Category.comp_id, categoryOfGradedObjects_comp, ι_signHom_assoc,
    Linear.smul_comp]
  dsimp only [braiding]
  rw [ι_tensorObjDesc]
  by_cases hij : i = 1 ∧ j = 1
  · obtain ⟨rfl, rfl⟩ := hij
    rw [sgn_one_one, braiding_oddLine_one, Category.id_comp, neg_smul, one_smul]
  · refine ModuleCat.MonoidalCategory.tensor_ext fun x y => ?_
    have h0 : x ⊗ₜ[k] y = 0 := by
      rcases not_and_or.mp hij with hi | hj
      · have := oddLine_subsingleton (k := k) hi
        rw [Subsingleton.elim x 0, TensorProduct.zero_tmul]
      · have := oddLine_subsingleton (k := k) hj
        rw [Subsingleton.elim y 0, TensorProduct.tmul_zero]
    rw [h0, map_zero, map_zero]

lemma oddLine_id_ne_zero : 𝟙 (oddLine k) ≠ 0 := by
  intro h
  have h1 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (congrFun h 1)) fun _ => (1 : k)
  change (fun _ => (1 : k)) = (0 : PLift ((1 : ℤ) = 1) → k) at h1
  exact one_ne_zero (congrFun h1 ⟨rfl⟩)

/-- Page 121, « A prouver » (« ??? »), in characteristic `≠ 2`: graded spaces with the Koszul
symmetry have no fibre functor over any field `K`. Stated contrapositively: an additive faithful
braided functor `Koszul k ⥤ ModuleCat K` forces `2 = 0` in `K`. In characteristic `2` the claim
fails, by `koszul_hom_eq_of_two` (page 123). -/
@[montpellier "10, 121"]
theorem koszul_no_fibre_functor {K : Type*} [Field K] (F : Koszul k ⥤ ModuleCat K) [F.Braided]
    [F.Additive] [F.Faithful] : (2 : K) = 0 :=
  KoszulFibre.two_eq_zero_of_braided F (oddLine k) koszul_oddLine oddLine_id_ne_zero

variable (k) in
/-- The identity of graded objects, from the Koszul symmetry to Mathlib's. -/
noncomputable def koszulToPlain : Koszul k ⥤ GradedObject ℤ (ModuleCat.{u} k) := 𝟭 _

/-- The identity of graded objects is a ⊗-functor from `Koszul k`. -/
noncomputable def koszulToPlainCoreMonoidal : (koszulToPlain k).CoreMonoidal where
  εIso := Iso.refl _
  μIso _ _ := Iso.refl _
  associativity _ _ _ := by
    erw [Iso.refl_hom, Iso.refl_hom, Iso.refl_hom, Iso.refl_hom, MonoidalCategory.id_whiskerRight,
      MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.id_comp]
  left_unitality _ := by
    erw [Iso.refl_hom, Iso.refl_hom, MonoidalCategory.id_whiskerRight, Category.id_comp,
      Category.id_comp]
    rfl
  right_unitality _ := by
    erw [Iso.refl_hom, Iso.refl_hom, MonoidalCategory.whiskerLeft_id, Category.id_comp,
      Category.id_comp]
    rfl

noncomputable instance : (koszulToPlain k).Monoidal :=
  (koszulToPlainCoreMonoidal (k := k)).toMonoidal

/-- Page 123: in characteristic `2`, the identity of graded objects is a braided functor from the
Koszul symmetry to the plain one. -/
@[instance_reducible]
noncomputable def koszulToPlainBraided (h2 : (2 : k) = 0) : (koszulToPlain k).Braided where
  toMonoidal := inferInstance
  braided X Y := by
    change 𝟙 _ ≫ (koszulBraiding X Y).hom = (braiding X Y).hom ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id, koszul_hom_eq_of_two X Y h2]

end Grothendieck.Folder10.KoszulCategory
