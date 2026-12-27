/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import Grothendieck.RepresentationTheory.Folder10TensorCategories
import Grothendieck.Attr

/-!
# Folder 10, pages 117–119 and 156: the axioms of a ⊗-category, one at a time

The typescript of pp. 117–119 separates the data of a ⊗-category (a bifunctor `⊗`, an
associativity constraint `φ`, a commutativity constraint `ψ`, a unit `(𝟙, u, v)`) and postulates
their compatibilities two by two. Mathlib's `MonoidalCategory` bundles `φ`, the unit and the
triangle axiom, so here each constraint is stated for a bare bifunctor `T : C ⥤ C ⥤ C`, and each
statement uses only the constraints it needs. The unit is `TensorCategories.UnitData`.

## Main results

* `left_eq_right_iff`, `left_eq_right_and_comm_unit` (p. 117): with `v(X) = u(X) ψ(X, 𝟙)`,
  `u(𝟙) = v(𝟙)` iff `ψ(𝟙, 𝟙) = id`, and both follow from the pentagon and the triangle.
* `existsUnique_unitIso` (p. 117): two units satisfying the triangle axiom are related by a
  unique isomorphism compatible with `u, u'`, and it is compatible with `v, v'`.
  `twistUnit_not_compatible`: without the triangle axiom it need not exist.
* `triangle_not_consequence` (p. 119): the triangle axiom does not follow from the others.
* `endUnit_tensor`, `endUnit_mul_comm`, `leftAction_eq_rightAction`, `endUnit_bilinear`
  (p. 119): `End(𝟙)` is commutative, acts on the category on both sides, and `⊗` is
  `End(𝟙)`-bilinear in a ⊗-category.
* `unitCondition_unique`, `unit_of_tensor` (p. 118): the isomorphism `F(𝟙) ≃ 𝟙'` of a ⊗-functor
  is unique, and a morphism compatible with `c` whose component at `𝟙` is invertible is compatible
  with it.
* `endEquivFamilies`, `endFamilies_closed_complete` (p. 156, Lemma I): the endomorphisms of a
  functor to vector spaces form a closed, complete subring of `∏ End(F(X))`.

## References

* A. Grothendieck, cote 10, pp. 117–119, 156
* G. M. Kelly, *On MacLane's conditions for coherence of natural associativities,
  commutativities, etc.*, J. Algebra 1 (1964).
-/

@[expose] public section

namespace Grothendieck.Folder10.Axioms

open CategoryTheory MonoidalCategory Limits

section Constraints

section Compatibilities

open Grothendieck.Folder10.TensorCategories

variable {C : Type*} [Category C] {T : C ⥤ C ⥤ C}

/-- An associativity constraint for a bifunctor `T`: a natural isomorphism
`φ(X, Y, Z) : (X ⊗ Y) ⊗ Z ≃ X ⊗ (Y ⊗ Z)` satisfying the pentagon axiom. -/
structure AssocConstraint (T : C ⥤ C ⥤ C) where
  /-- The isomorphism `φ(X, Y, Z)`. -/
  φ : ∀ X Y Z, (T.obj ((T.obj X).obj Y)).obj Z ≅ (T.obj X).obj ((T.obj Y).obj Z)
  /-- `φ` is natural in the first variable. -/
  nat₁ : ∀ {X X'} (f : X ⟶ X') (Y Z), (T.map ((T.map f).app Y)).app Z ≫ (φ X' Y Z).hom =
    (φ X Y Z).hom ≫ (T.map f).app ((T.obj Y).obj Z)
  /-- `φ` is natural in the second variable. -/
  nat₂ : ∀ (X) {Y Y'} (g : Y ⟶ Y') (Z), (T.map ((T.obj X).map g)).app Z ≫ (φ X Y' Z).hom =
    (φ X Y Z).hom ≫ (T.obj X).map ((T.map g).app Z)
  /-- `φ` is natural in the third variable. -/
  nat₃ : ∀ (X Y) {Z Z'} (h : Z ⟶ Z'), (T.obj ((T.obj X).obj Y)).map h ≫ (φ X Y Z').hom =
    (φ X Y Z).hom ≫ (T.obj X).map ((T.obj Y).map h)
  /-- The pentagon axiom. -/
  pentagon : ∀ X Y Z W, (T.map (φ X Y Z).hom).app W ≫ (φ X ((T.obj Y).obj Z) W).hom ≫
      (T.obj X).map (φ Y Z W).hom =
    (φ ((T.obj X).obj Y) Z W).hom ≫ (φ X Y ((T.obj Z).obj W)).hom

/-- A commutativity constraint for a bifunctor `T`: a natural isomorphism
`ψ(X, Y) : X ⊗ Y ≃ Y ⊗ X` with `ψ(Y, X) ψ(X, Y) = id`. -/
structure CommConstraint (T : C ⥤ C ⥤ C) where
  /-- The isomorphism `ψ(X, Y)`. -/
  ψ : ∀ X Y, (T.obj X).obj Y ≅ (T.obj Y).obj X
  /-- `ψ` is natural in the first variable. -/
  nat₁ : ∀ {X X'} (f : X ⟶ X') (Y),
    (T.map f).app Y ≫ (ψ X' Y).hom = (ψ X Y).hom ≫ (T.obj Y).map f
  /-- `ψ` is natural in the second variable. -/
  nat₂ : ∀ (X) {Y Y'} (g : Y ⟶ Y'),
    (T.obj X).map g ≫ (ψ X Y').hom = (ψ X Y).hom ≫ (T.map g).app X
  /-- `ψ(Y, X) ψ(X, Y) = id`. -/
  symm : ∀ X Y, (ψ X Y).hom ≫ (ψ Y X).hom = 𝟙 _

/-- The hexagon axiom: compatibility between `φ` and `ψ`. -/
def Hexagon (A : AssocConstraint T) (B : CommConstraint T) : Prop :=
  ∀ X Y Z, (A.φ X Y Z).hom ≫ (B.ψ X ((T.obj Y).obj Z)).hom ≫ (A.φ Y Z X).hom =
    (T.map (B.ψ X Y).hom).app Z ≫ (A.φ Y X Z).hom ≫ (T.obj Y).map (B.ψ X Z).hom

/-- The triangle axiom `v(X) ⊗ Y = (X ⊗ u(Y)) φ(X, 𝟙, Y)`: compatibility between `φ` and
`(e, u, v)`. -/
def Triangle (A : AssocConstraint T) (e : C) (u : T.obj e ≅ 𝟭 C) (v : T.flip.obj e ≅ 𝟭 C) : Prop :=
  ∀ X Y, (A.φ X e Y).hom ≫ (T.obj X).map (u.hom.app Y) = (T.map (v.hom.app X)).app Y

/-- Compatibility between `ψ` and the unit: `v(X) = u(X) ψ(X, 𝟙)`. -/
def UnitComm (B : CommConstraint T) (e : C) (u : T.obj e ≅ 𝟭 C) (v : T.flip.obj e ≅ 𝟭 C) : Prop :=
  ∀ X, v.hom.app X = (B.ψ X e).hom ≫ u.hom.app X

/-- The Mathlib monoidal category defined by an associativity constraint and a unit that satisfy
the triangle axiom. -/
@[reducible]
def AssocConstraint.monoidal (A : AssocConstraint T) {e : C} {u : T.obj e ≅ 𝟭 C}
    {v : T.flip.obj e ≅ 𝟭 C} (h : Triangle A e u v) : MonoidalCategory C where
  tensorObj X Y := (T.obj X).obj Y
  whiskerLeft X _ _ f := (T.obj X).map f
  whiskerRight f Y := (T.map f).app Y
  tensorUnit := e
  associator := A.φ
  leftUnitor X := u.app X
  rightUnitor X := v.app X
  tensorHom_def _ _ := rfl
  id_tensorHom_id _ _ := by simp
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := by simp
  whiskerLeft_id _ _ := by simp
  id_whiskerRight _ _ := by simp
  associator_naturality f g h := by
    simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc]
    rw [A.nat₃, reassoc_of% (A.nat₂ _ g), reassoc_of% (A.nat₁ f)]
  leftUnitor_naturality f := u.hom.naturality f
  rightUnitor_naturality f := v.hom.naturality f
  pentagon := A.pentagon
  triangle := h

/-- Kelly's first formula, `u(X ⊗ Y) φ(𝟙, X, Y) = u(X) ⊗ Y`: a consequence of the pentagon and
the triangle. -/
theorem kelly_left (A : AssocConstraint T) {e : C} {u : T.obj e ≅ 𝟭 C} {v : T.flip.obj e ≅ 𝟭 C}
    (h : Triangle A e u v) (X Y : C) :
    (A.φ e X Y).hom ≫ u.hom.app ((T.obj X).obj Y) = (T.map (u.hom.app X)).app Y :=
  letI := A.monoidal h
  (leftUnitor_whiskerRight X Y).symm

/-- Kelly's second formula, `v(X ⊗ Y) = (X ⊗ v(Y)) φ(X, Y, 𝟙)`. -/
theorem kelly_right (A : AssocConstraint T) {e : C} {u : T.obj e ≅ 𝟭 C} {v : T.flip.obj e ≅ 𝟭 C}
    (h : Triangle A e u v) (X Y : C) :
    (A.φ X Y e).hom ≫ (T.obj X).map (v.hom.app Y) = v.hom.app ((T.obj X).obj Y) :=
  letI := A.monoidal h
  (rightUnitor_tensor_hom X Y).symm

/-- The right unit isomorphism `v(X) = u(X) ψ(X, 𝟙)` defined by `u` and `ψ`. -/
def rightOfLeft (B : CommConstraint T) {e : C} (u : T.obj e ≅ 𝟭 C) : T.flip.obj e ≅ 𝟭 C :=
  NatIso.ofComponents (fun X => B.ψ X e ≪≫ u.app X) fun {X Y} f => by
    have h1 := B.nat₁ f e
    have h2 := u.hom.naturality f
    dsimp at h1 h2 ⊢
    rw [reassoc_of% h1, h2, Category.assoc]

lemma unitComm_rightOfLeft (B : CommConstraint T) {e : C} (u : T.obj e ≅ 𝟭 C) :
    UnitComm B e u (rightOfLeft B u) := fun _ => rfl

/-- Page 117: with `v(X) = u(X) ψ(X, 𝟙)`, one has `u(𝟙) = v(𝟙)` if and only if
`ψ(𝟙, 𝟙) = id`. No associativity is assumed. -/
@[montpellier "10, 117"]
theorem left_eq_right_iff (B : CommConstraint T) {e : C} (u : T.obj e ≅ 𝟭 C) :
    u.hom.app e = (rightOfLeft B u).hom.app e ↔ (B.ψ e e).hom = 𝟙 _ := by
  change u.hom.app e = (B.ψ e e).hom ≫ u.hom.app e ↔ _
  constructor
  · intro h
    rw [← cancel_mono (u.hom.app e), ← h, Category.id_comp]
  · intro h
    rw [h, Category.id_comp]

/-- If `φ` is an associativity constraint and `(𝟙, u, v)` satisfies the triangle axiom, then
`u(𝟙) = v(𝟙)`. -/
theorem left_eq_right_of_triangle (A : AssocConstraint T) {e : C} {u : T.obj e ≅ 𝟭 C}
    {v : T.flip.obj e ≅ 𝟭 C} (h : Triangle A e u v) : u.hom.app e = v.hom.app e :=
  letI := A.monoidal h
  unitors_equal (C := C)

/-- With `v(X) = u(X) ψ(X, 𝟙)`, the pentagon and the triangle give both `u(𝟙) = v(𝟙)` and
`ψ(𝟙, 𝟙) = id`. The hexagon is not needed. -/
theorem left_eq_right_and_comm_unit (A : AssocConstraint T) (B : CommConstraint T) {e : C}
    (u : T.obj e ≅ 𝟭 C) (h : Triangle A e u (rightOfLeft B u)) :
    u.hom.app e = (rightOfLeft B u).hom.app e ∧ (B.ψ e e).hom = 𝟙 _ :=
  have h1 := left_eq_right_of_triangle A h
  ⟨h1, (left_eq_right_iff B u).1 h1⟩

/-- The composite `𝟙 → 𝟙 ⊗ 𝟙' → 𝟙'` of `v'(𝟙)⁻¹` and `u(𝟙')`. -/
def unitIso (D D' : UnitData T) : D.e ≅ D'.e := (D'.v.app D.e).symm ≪≫ D.u.app D'.e

/-- An isomorphism of units is compatible with the right unit isomorphisms `v`, `v'`. -/
def RightCompatible (D D' : UnitData T) (w : D.e ≅ D'.e) : Prop :=
  ∀ X, (T.obj X).map w.hom ≫ D'.v.hom.app X = D.v.hom.app X

/-- Page 117: any isomorphism of units compatible with `u` and `u'` is the composite `unitIso`.
No associativity is assumed. -/
@[montpellier "10, 117"]
theorem eq_unitIso_of_compatible (D D' : UnitData T) (w : D.e ≅ D'.e)
    (hw : D.LeftCompatible D' w) : w = unitIso D D' := by
  ext
  exact D.hom_eq_of_compatible D' w hw

/-- If both units satisfy the triangle axiom, `unitIso` is compatible with `u` and `u'`. -/
theorem unitIso_leftCompatible (A : AssocConstraint T) (D D' : UnitData T)
    (h : Triangle A D.e D.u D.v) (h' : Triangle A D'.e D'.u D'.v) :
    D.LeftCompatible D' (unitIso D D') := by
  intro X
  have e1 : (T.map (D'.v.hom.app D.e)).app X ≫ (T.map (D'.v.inv.app D.e)).app X = 𝟙 _ := by
    rw [← NatTrans.comp_app, ← Functor.map_comp, Iso.hom_inv_id_app]; simp
  have e2 : (T.map (unitIso D D').hom).app X =
      (T.map (D'.v.inv.app D.e)).app X ≫ (T.map (D.u.hom.app D'.e)).app X := by
    rw [← NatTrans.comp_app, ← Functor.map_comp]; rfl
  have : Epi ((T.map (D'.v.hom.app D.e)).app X) := inferInstance
  rw [← cancel_epi ((T.map (D'.v.hom.app D.e)).app X), e2, Category.assoc, reassoc_of% e1,
    ← kelly_left A h, ← h' D.e X, Category.assoc, Category.assoc]
  exact congrArg _ (D.u.hom.naturality (D'.u.hom.app X)).symm

/-- If both units satisfy the triangle axiom, `unitIso` is compatible with `v` and `v'`. -/
theorem unitIso_rightCompatible (A : AssocConstraint T) (D D' : UnitData T)
    (h : Triangle A D.e D.u D.v) (h' : Triangle A D'.e D'.u D'.v) :
    RightCompatible D D' (unitIso D D') := by
  intro X
  have e1 : (T.obj X).map (D'.v.hom.app D.e) ≫ (T.obj X).map (D'.v.inv.app D.e) = 𝟙 _ := by
    rw [← Functor.map_comp, Iso.hom_inv_id_app]; simp
  have e2 : (T.obj X).map (unitIso D D').hom =
      (T.obj X).map (D'.v.inv.app D.e) ≫ (T.obj X).map (D.u.hom.app D'.e) := by
    rw [← Functor.map_comp]; rfl
  rw [← cancel_epi ((T.obj X).map (D'.v.hom.app D.e)), e2, Category.assoc, reassoc_of% e1,
    ← cancel_epi (A.φ X D.e D'.e).hom, reassoc_of% (h X D'.e), reassoc_of% (kelly_right A h' X D.e)]
  exact D'.v.hom.naturality (D.v.hom.app X)

/-- Page 117: two units compatible with the same associativity constraint are related by a unique
isomorphism compatible with `u` and `u'`; it is also compatible with `v` and `v'`. The page does
not state the triangle hypothesis, without which this fails (`twistUnit_not_compatible`). -/
@[montpellier "10, 117"]
theorem existsUnique_unitIso (A : AssocConstraint T) (D D' : UnitData T)
    (h : Triangle A D.e D.u D.v) (h' : Triangle A D'.e D'.u D'.v) :
    (∃! w : D.e ≅ D'.e, D.LeftCompatible D' w) ∧ D.LeftCompatible D' (unitIso D D') ∧
      RightCompatible D D' (unitIso D D') :=
  ⟨⟨unitIso D D', unitIso_leftCompatible A D D' h h', eq_unitIso_of_compatible D D'⟩,
    unitIso_leftCompatible A D D' h h', unitIso_rightCompatible A D D' h h'⟩

end Compatibilities

section TriangleIndependent

variable {C : Type*} [Category C] [MonoidalCategory C]

/-- The associativity constraint of a monoidal category. -/
def assocOf (C : Type*) [Category C] [MonoidalCategory C] :
    AssocConstraint (curriedTensor C) where
  φ := α_
  nat₁ f Y Z := by simp
  nat₂ X _ _ g Z := by simp
  nat₃ X Y _ _ h := by simp
  pentagon X Y Z W := by simp

/-- The commutativity constraint of a symmetric monoidal category. -/
def commOf (C : Type*) [Category C] [MonoidalCategory C] [SymmetricCategory C] :
    CommConstraint (curriedTensor C) where
  ψ := β_
  nat₁ f Y := by simp
  nat₂ X _ _ g := by simp
  symm X Y := by simp

lemma hexagon_of (C : Type*) [Category C] [MonoidalCategory C] [SymmetricCategory C] :
    Hexagon (assocOf C) (commOf C) := fun X Y Z =>
  BraidedCategory.hexagon_forward X Y Z

/-- The unit of a monoidal category, with `u` and `v` multiplied by an automorphism `α` of the
identity functor that is the identity on `𝟙`. -/
def twistUnit (α : 𝟭 C ≅ 𝟭 C) (h : α.hom.app (𝟙_ C) = 𝟙 _) :
    Grothendieck.Folder10.TensorCategories.UnitData (curriedTensor C) where
  e := 𝟙_ C
  u := NatIso.ofComponents (fun X => λ_ X ≪≫ α.app X) fun {X Y} f => by
    have := α.hom.naturality f
    dsimp at this ⊢
    rw [leftUnitor_naturality_assoc, this, Category.assoc]
  v := NatIso.ofComponents (fun X => ρ_ X ≪≫ α.app X) fun {X Y} f => by
    have := α.hom.naturality f
    dsimp at this ⊢
    rw [rightUnitor_naturality_assoc, this, Category.assoc]
  u_eq_v := by ext; simp [h, unitors_equal]

lemma twistUnit_unitComm [SymmetricCategory C] (α : 𝟭 C ≅ 𝟭 C) (h : α.hom.app (𝟙_ C) = 𝟙 _) :
    UnitComm (commOf C) (twistUnit α h).e (twistUnit α h).u (twistUnit α h).v := fun X => by
  simp [twistUnit, commOf]

/-- The twisted unit satisfies the triangle axiom only for `α = id`. -/
theorem twistUnit_triangle_imp (α : 𝟭 C ≅ 𝟭 C) (h : α.hom.app (𝟙_ C) = 𝟙 _)
    (ht : Triangle (assocOf C) (twistUnit α h).e (twistUnit α h).u (twistUnit α h).v) (X : C) :
    α.hom.app X = 𝟙 X := by
  have h1 := ht X (𝟙_ C)
  simp only [twistUnit, assocOf, curriedTensor_obj_obj, NatIso.ofComponents_hom_app, Iso.trans_hom,
    Iso.app_hom, h, curriedTensor_obj_map, curriedTensor_map_app, comp_whiskerRight] at h1
  have h2 : (α.hom.app X) ▷ 𝟙_ C = 𝟙 _ := by
    rw [← cancel_epi ((ρ_ X).hom ▷ 𝟙_ C)]
    erw [← h1]
    simp
  have h3 := rightUnitor_naturality (α.hom.app X)
  dsimp at h3 h2
  rw [h2, Category.id_comp] at h3
  rw [← cancel_epi (ρ_ X).hom, ← h3]
  exact (Category.comp_id _).symm

/-- Without the triangle axiom, two units need not be related by an isomorphism compatible with
`u` and `u'`: between the usual unit and the twisted one there is one only for `α = id`. -/
theorem twistUnit_not_compatible (α : 𝟭 C ≅ 𝟭 C) (h : α.hom.app (𝟙_ C) = 𝟙 _)
    (w : 𝟙_ C ≅ 𝟙_ C) (hw : (twistUnit (Iso.refl (𝟭 C)) rfl).LeftCompatible (twistUnit α h) w)
    (X : C) : α.hom.app X = 𝟙 X := by
  have key : ∀ X, w.hom ▷ X ≫ (λ_ X).hom ≫ α.hom.app X = (λ_ X).hom := fun X => by
    have := hw X
    dsimp [twistUnit] at this
    simpa using this
  have h1 : w.hom ▷ 𝟙_ C = 𝟙 _ := by
    have := key (𝟙_ C)
    rw [h] at this
    dsimp at this
    rw [Category.comp_id] at this
    rw [← cancel_mono (λ_ (𝟙_ C)).hom, this, Category.id_comp]
  have h2 : w.hom = 𝟙 _ := by
    have := rightUnitor_naturality w.hom
    rw [h1, Category.id_comp] at this
    rw [← cancel_epi (ρ_ (𝟙_ C)).hom, ← this, Category.comp_id]
  have := key X
  rw [h2, id_whiskerRight, Category.id_comp] at this
  rw [← cancel_epi (λ_ X).hom]
  exact this.trans (Category.comp_id _).symm

/-- The action of the central element `-1` on the representations of `{±1}`. -/
noncomputable def signTwist : 𝟭 (Rep.{0} ℚ ℤˣ) ≅ 𝟭 (Rep.{0} ℚ ℤˣ) where
  hom := { app := fun A => A.applyAsHom (-1), naturality := fun _ _ f =>
    (Rep.applyAsHom_comm f _).symm }
  inv := { app := fun A => A.applyAsHom (-1), naturality := fun _ _ f =>
    (Rep.applyAsHom_comm f _).symm }
  hom_inv_id := by
    ext A x
    simp [← mul_apply_eq_comp, ← map_mul]
  inv_hom_id := by
    ext A x
    simp [← mul_apply_eq_comp, ← map_mul]

lemma signTwist_unit : signTwist.hom.app (𝟙_ (Rep.{0} ℚ ℤˣ)) = 𝟙 _ := by
  rfl

/-- `ℚ` with `{±1}` acting by the sign. -/
noncomputable def signRep : Rep.{0} ℚ ℤˣ :=
  Rep.of (X := ℚ) (((Algebra.lmul ℚ ℚ).toMonoidHom).comp
    ((Int.castRingHom ℚ).toMonoidHom.comp (Units.coeHom ℤ)))

lemma signTwist_ne : signTwist.hom.app signRep ≠ 𝟙 _ := by
  intro h
  have h1 := congrArg (fun f => f.hom (show signRep.V from (1 : ℚ))) h
  have h2 : (((-1 : ℤˣ) : ℤ) : ℚ) * 1 = 1 := h1
  norm_num at h2

/-- Page 119: the triangle axiom is not a consequence of the other axioms (« je pense que non »).
On the additive category of representations of `{±1}` over `ℚ`, that is, of `ℤ/2`-graded spaces,
with its usual biadditive `⊗`, `φ`, `ψ`, there is a unit compatible with `ψ` for which the
triangle fails. -/
@[montpellier "10, 119"]
theorem triangle_not_consequence :
    ∃ (C : Type 1) (_ : Category.{0} C) (_ : Preadditive C) (_ : HasFiniteBiproducts C)
      (T : C ⥤ C ⥤ C) (_ : ∀ X, (T.obj X).Additive) (_ : ∀ X, (T.flip.obj X).Additive)
      (A : AssocConstraint T) (B : CommConstraint T)
      (D : Grothendieck.Folder10.TensorCategories.UnitData T),
      Hexagon A B ∧ UnitComm B D.e D.u D.v ∧ ¬ Triangle A D.e D.u D.v :=
  ⟨Rep.{0} ℚ ℤˣ, inferInstance, inferInstance, Abelian.hasFiniteBiproducts, curriedTensor _,
    fun _ => ⟨MonoidalPreadditive.whiskerLeft_add _ _⟩,
    fun _ => ⟨MonoidalPreadditive.add_whiskerRight _ _⟩,
    assocOf _, commOf _, twistUnit signTwist signTwist_unit, hexagon_of _,
    twistUnit_unitComm _ _, fun h => signTwist_ne (twistUnit_triangle_imp _ _ h _)⟩

end TriangleIndependent

section UnitEndomorphisms

open Grothendieck.Folder10.TensorCategories

variable {C : Type*} [Category C] {T : C ⥤ C ⥤ C}

/-- Page 119: for a unit of a bifunctor, with no associativity and no commutativity, and
`a, b ∈ End(𝟙)`, `a ⊗ b` is `ab` through `u(𝟙) = v(𝟙)`, and also `ba`. -/
@[montpellier "10, 119"]
theorem endUnit_tensor (D : UnitData T) (a b : End D.e) :
    D.u.inv.app D.e ≫ (T.map a.asHom).app D.e ≫ (T.obj D.e).map b.asHom ≫ D.u.hom.app D.e =
        (a * b).asHom ∧
      D.u.inv.app D.e ≫ (T.map a.asHom).app D.e ≫ (T.obj D.e).map b.asHom ≫ D.u.hom.app D.e =
        (b * a).asHom := by
  obtain ⟨a⟩ := a
  obtain ⟨b⟩ := b
  have huv : D.u.hom.app D.e = D.v.hom.app D.e := congrArg Iso.hom D.u_eq_v
  have ha : (T.map a).app D.e ≫ D.u.hom.app D.e = D.u.hom.app D.e ≫ a := by
    rw [huv]; exact D.v.hom.naturality a
  have hb : (T.obj D.e).map b ≫ D.u.hom.app D.e = D.u.hom.app D.e ≫ b := D.u.hom.naturality b
  have hu : ∀ {Z} (f : D.e ⟶ Z), D.u.inv.app D.e ≫ D.u.hom.app D.e ≫ f = f := fun f =>
    Iso.inv_hom_id_app_assoc D.u D.e f
  constructor
  · change _ = b ≫ a
    rw [← NatTrans.naturality_assoc, ha, ← Category.assoc ((T.obj D.e).map b), hb,
      Category.assoc, hu]
  · change _ = a ≫ b
    rw [hb, ← Category.assoc ((T.map a).app D.e), ha, Category.assoc, hu]

/-- Page 119: `End(𝟙)` is commutative, with no associativity or commutativity constraint. -/
@[montpellier "10, 119"]
theorem endUnit_mul_comm (D : UnitData T) (a b : End D.e) : a * b = b * a :=
  End.ext ((endUnit_tensor D a b).1.symm.trans (endUnit_tensor D a b).2)

/-- Page 119: the left action of `End(𝟙)`, `a ↦ u(X) (a ⊗ X) u(X)⁻¹`, by endomorphisms of the
identity functor. -/
def leftAction (D : UnitData T) : End D.e →* End (𝟭 C) where
  toFun a := .of (D.u.inv ≫ T.map a.asHom ≫ D.u.hom)
  map_one' := End.ext (by simp)
  map_mul' a b := End.ext (by simp)

/-- Page 119: the right action of `End(𝟙)`, `a ↦ v(X) (X ⊗ a) v(X)⁻¹`. -/
def rightAction (D : UnitData T) : End D.e →* End (𝟭 C) where
  toFun a := .of (D.v.inv ≫ T.flip.map a.asHom ≫ D.v.hom)
  map_one' := End.ext (by simp)
  map_mul' a b := End.ext (by simp)

lemma leftAction_app (D : UnitData T) (a : End D.e) (X : C) :
    (leftAction D a).asHom.app X =
      D.u.inv.app X ≫ (T.map a.asHom).app X ≫ D.u.hom.app X := rfl

lemma rightAction_app (D : UnitData T) (a : End D.e) (X : C) :
    (rightAction D a).asHom.app X =
      D.v.inv.app X ≫ (T.obj X).map a.asHom ≫ D.v.hom.app X := rfl

/-- Page 119: the two actions of `End(𝟙)` coincide when a commutativity constraint is compatible
with the unit. -/
@[montpellier "10, 119"]
theorem leftAction_eq_rightAction (D : UnitData T) (B : CommConstraint T)
    (h : UnitComm B D.e D.u D.v) : leftAction D = rightAction D := by
  ext a X
  have hv : D.v.inv.app X = D.u.inv.app X ≫ (B.ψ X D.e).inv := by
    rw [← cancel_mono (D.v.hom.app X), Iso.inv_hom_id_app, h X]
    simp
  change (leftAction D a).asHom.app X = (rightAction D a).asHom.app X
  rw [leftAction_app, rightAction_app, hv, h X, Category.assoc, reassoc_of% (B.nat₂ X a.asHom),
    Iso.inv_hom_id_assoc]

end UnitEndomorphisms

section TensorFunctors

open Grothendieck.Folder10.TensorCategories

variable {C C' : Type*} [Category C] [Category C'] {T : C ⥤ C ⥤ C} {T' : C' ⥤ C' ⥤ C'}

/-- A functor `F` with a natural isomorphism `c(X, Y) : F(X ⊗ Y) ≃ F(X) ⊗ F(Y)`. -/
structure TensorFunctor (T : C ⥤ C ⥤ C) (T' : C' ⥤ C' ⥤ C') where
  /-- The functor. -/
  F : C ⥤ C'
  /-- The isomorphism `c(X, Y)`. -/
  c : ∀ X Y, F.obj ((T.obj X).obj Y) ≅ (T'.obj (F.obj X)).obj (F.obj Y)
  /-- `c` is natural in the first variable. -/
  nat₁ : ∀ {X X'} (f : X ⟶ X') (Y), F.map ((T.map f).app Y) ≫ (c X' Y).hom =
    (c X Y).hom ≫ (T'.map (F.map f)).app (F.obj Y)
  /-- `c` is natural in the second variable. -/
  nat₂ : ∀ (X) {Y Y'} (g : Y ⟶ Y'), F.map ((T.obj X).map g) ≫ (c X Y').hom =
    (c X Y).hom ≫ (T'.obj (F.obj X)).map (F.map g)

/-- Condition c) of page 118 on `i : F(𝟙) ≃ 𝟙'`:
`F(u(X)) = u'(F(X)) (i ⊗ F(X)) c(𝟙, X)` for all `X`. -/
def UnitCondition (G : TensorFunctor T T') (D : UnitData T) (D' : UnitData T')
    (i : G.F.obj D.e ≅ D'.e) : Prop :=
  ∀ X, G.F.map (D.u.hom.app X) =
    (G.c D.e X).hom ≫ (T'.map i.hom).app (G.F.obj X) ≫ D'.u.hom.app (G.F.obj X)

/-- `- ⊗ Z` is faithful when `Z` is isomorphic to the unit. -/
lemma eq_of_tensor_eq (D' : UnitData T') {X Y Z : C'} (j : Z ≅ D'.e) {a b : X ⟶ Y}
    (h : (T'.map a).app Z = (T'.map b).app Z) : a = b := by
  have h1 : (T'.map a).app D'.e = (T'.map b).app D'.e := by
    rw [← cancel_epi ((T'.obj X).map j.hom), (T'.map a).naturality, (T'.map b).naturality, h]
  have ha := D'.v.hom.naturality a
  have hb := D'.v.hom.naturality b
  dsimp at ha hb
  rw [h1, hb] at ha
  exact ((cancel_epi _).1 ha).symm

/-- Page 118: the isomorphism `i : F(𝟙) ≃ 𝟙'` of condition c) is unique. -/
@[montpellier "10, 118"]
theorem unitCondition_unique (G : TensorFunctor T T') (D : UnitData T) (D' : UnitData T')
    (i i' : G.F.obj D.e ≅ D'.e) (h : UnitCondition G D D' i) (h' : UnitCondition G D D' i') :
    i = i' := by
  ext
  refine eq_of_tensor_eq D' (Z := G.F.obj D.e) i ?_
  have h1 := (h D.e).symm.trans (h' D.e)
  rw [cancel_epi] at h1
  exact (cancel_mono _).1 h1

/-- Page 118, 3): a morphism `f` of ⊗-functors that satisfies a) (compatibility with `c`) and
whose component at `𝟙` is an isomorphism satisfies b) (`i_G f(𝟙) = i_F`). Only the units are
used. -/
theorem unit_of_tensor (G₁ G₂ : TensorFunctor T T') (D : UnitData T) (D' : UnitData T')
    (i₁ : G₁.F.obj D.e ≅ D'.e) (i₂ : G₂.F.obj D.e ≅ D'.e) (h₁ : UnitCondition G₁ D D' i₁)
    (h₂ : UnitCondition G₂ D D' i₂) (f : G₁.F ⟶ G₂.F)
    (hf : ∀ X Y, f.app ((T.obj X).obj Y) ≫ (G₂.c X Y).hom =
      (G₁.c X Y).hom ≫ (T'.map (f.app X)).app (G₁.F.obj Y) ≫ (T'.obj (G₂.F.obj X)).map (f.app Y))
    [IsIso (f.app D.e)] : f.app D.e ≫ i₂.hom = i₁.hom := by
  refine eq_of_tensor_eq D' (Z := G₁.F.obj D.e) i₁ ?_
  have h1 := f.naturality (D.u.hom.app D.e)
  dsimp only [Functor.id_obj] at h1
  rw [h₁ D.e, h₂ D.e, reassoc_of% (hf D.e D.e)] at h1
  simp only [Category.assoc] at h1
  rw [cancel_epi] at h1
  have h2 := D'.u.hom.naturality (f.app D.e)
  dsimp at h2
  rw [← h2, NatTrans.naturality_assoc] at h1
  rw [Functor.map_comp, NatTrans.comp_app,
    ← cancel_mono ((T'.obj D'.e).map (f.app D.e) ≫ D'.u.hom.app (G₂.F.obj D.e))]
  simpa only [Category.assoc] using h1.symm

end TensorFunctors

end Constraints

section LinearOverUnit

variable {C : Type*} [Category C] [MonoidalCategory C]

/-- The action of `a ∈ End(𝟙)` on an object `X`: `u(X) (a ⊗ X) u(X)⁻¹`. -/
def unitAct (a : End (𝟙_ C)) (X : C) : X ⟶ X := (λ_ X).inv ≫ a.asHom ▷ X ≫ (λ_ X).hom

lemma unitAct_natural (a : End (𝟙_ C)) {X Y : C} (f : X ⟶ Y) :
    unitAct a X ≫ f = f ≫ unitAct a Y := by
  simp only [unitAct, Category.assoc]
  rw [← leftUnitor_naturality, ← whisker_exchange_assoc, leftUnitor_inv_naturality_assoc]

/-- `(a · X) ⊗ Y = a · (X ⊗ Y)`. -/
lemma unitAct_whiskerRight (a : End (𝟙_ C)) (X Y : C) :
    unitAct a X ▷ Y = unitAct a (X ⊗ Y) := by
  simp [unitAct]

/-- `X ⊗ (a · Y) = a · (X ⊗ Y)`: this uses the symmetry. -/
lemma whiskerLeft_unitAct [SymmetricCategory C] (a : End (𝟙_ C)) (X Y : C) :
    X ◁ unitAct a Y = unitAct a (X ⊗ Y) := by
  rw [← cancel_mono (β_ X Y).hom, BraidedCategory.braiding_naturality_right, unitAct_whiskerRight,
    unitAct_natural]

/-- Page 119: `End(𝟙)` is a commutative ring. -/
@[reducible]
def endUnitCommRing (C : Type*) [Category C] [Preadditive C] [MonoidalCategory C] :
    CommRing (End (𝟙_ C)) where
  mul_comm a b := End.ext (Grothendieck.Folder10.TensorCategories.endUnit_comm b.asHom a.asHom)

/-- Page 119: the category is `End(𝟙)`-linear by `a · f = u(Y) (a ⊗ Y) u(Y)⁻¹ f`. -/
@[reducible]
def endUnitLinear (C : Type*) [Category C] [Preadditive C] [MonoidalCategory C]
    [MonoidalPreadditive C] : Linear (End (𝟙_ C)) C where
  homModule X Y :=
    { smul := fun a f => f ≫ unitAct a Y
      one_smul := fun f => by
        change f ≫ unitAct 1 Y = f
        simp [unitAct]
      mul_smul := fun a b f => by
        change f ≫ unitAct (a * b) Y = (f ≫ unitAct b Y) ≫ unitAct a Y
        simp [unitAct]
      smul_zero := fun a => zero_comp
      smul_add := fun a f g => Preadditive.add_comp _ _ _ _ _ _
      add_smul := fun a b f => by
        change f ≫ unitAct (a + b) Y = f ≫ unitAct a Y + f ≫ unitAct b Y
        have h : (a + b).asHom = a.asHom + b.asHom := rfl
        simp [unitAct, h]
      zero_smul := fun f => by
        change f ≫ unitAct 0 Y = 0
        simp [unitAct] }
  smul_comp X Y Z a f g := by
    change (f ≫ unitAct a Y) ≫ g = (f ≫ g) ≫ unitAct a Z
    rw [Category.assoc, unitAct_natural, Category.assoc]
  comp_smul X Y Z f a g := (Category.assoc _ _ _).symm

/-- Page 119: in a ⊗-category (additive, with `⊗` biadditive, `φ`, `ψ` and a unit), `⊗` is
bilinear over `k = End(𝟙)`. -/
@[montpellier "10, 119"]
theorem endUnit_bilinear [Preadditive C] [MonoidalPreadditive C] [SymmetricCategory C] :
    letI := endUnitLinear C
    MonoidalLinear (End (𝟙_ C)) C := by
  let := endUnitLinear C
  refine ⟨fun X {Y Z} a f => ?_, fun a {Y Z} f X => ?_⟩
  · change X ◁ (f ≫ unitAct a Z) = X ◁ f ≫ unitAct a (X ⊗ Z)
    rw [whiskerLeft_comp, whiskerLeft_unitAct]
  · change (f ≫ unitAct a Z) ▷ X = f ▷ X ≫ unitAct a (Z ⊗ X)
    rw [comp_whiskerRight, unitAct_whiskerRight]

end LinearOverUnit

section FibreFunctorEndomorphisms

universe v u w

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C]

/-- Page 156, Lemma I: the families `(u_X)`, `u_X ∈ End_k(F(X))`, with `F(f) u_X = u_Y F(f)` for
all `f : X → Y`, as a subalgebra of `∏ End_k(F(X))`. -/
def endFamilies (F : C ⥤ ModuleCat.{w} k) : Subalgebra k (∀ X, Module.End k (F.obj X)) where
  carrier := {a | ∀ ⦃X Y : C⦄ (f : X ⟶ Y), (F.map f).hom ∘ₗ a X = a Y ∘ₗ (F.map f).hom}
  mul_mem' {a b} ha hb X Y f := by
    change (F.map f).hom ∘ₗ (a X ∘ₗ b X) = (a Y ∘ₗ b Y) ∘ₗ (F.map f).hom
    rw [← LinearMap.comp_assoc, ha f, LinearMap.comp_assoc, hb f, LinearMap.comp_assoc]
  add_mem' {a b} ha hb X Y f := by
    change (F.map f).hom ∘ₗ (a X + b X) = (a Y + b Y) ∘ₗ (F.map f).hom
    rw [LinearMap.comp_add, LinearMap.add_comp, ha f, hb f]
  algebraMap_mem' r X Y f := by
    ext x
    simp [Algebra.algebraMap_eq_smul_one]

/-- Page 156, Lemma I: the ring of endomorphisms of the functor `F` is this subalgebra. -/
@[montpellier "10, 156"]
def endEquivFamilies (F : C ⥤ ModuleCat.{w} k) : End F ≃+* endFamilies F where
  toFun η := ⟨fun X => (η.asHom.app X).hom, fun X Y f => by
    exact (congrArg ModuleCat.Hom.hom (η.asHom.naturality f)).symm⟩
  invFun a := .of (NatTrans.mk (fun X => ModuleCat.ofHom (a.val X)) fun X Y f => by
    ext1
    simpa using (a.property f).symm)
  left_inv η := rfl
  right_inv a := rfl
  map_mul' η θ := rfl
  map_add' η θ := rfl

/-- Page 156, Lemma I: the ring `End(F)` is closed in `∏ End_k(F(X))` with the product topology
(each `End_k(F(X))` discrete) and complete. No finiteness of the `F(X)` is needed. -/
@[montpellier "10, 156"]
theorem endFamilies_closed_complete (F : C ⥤ ModuleCat.{w} k) :
    letI : ∀ X, UniformSpace (Module.End k (F.obj X)) := fun _ => ⊥
    IsClosed (endFamilies F : Set (∀ X, Module.End k (F.obj X))) ∧
      IsComplete (endFamilies F : Set (∀ X, Module.End k (F.obj X))) := by
  let : ∀ X, UniformSpace (Module.End k (F.obj X)) := fun _ => ⊥
  have : ∀ X, DiscreteUniformity (Module.End k (F.obj X)) := fun _ => ⟨rfl⟩
  have hc : IsClosed (endFamilies F : Set (∀ X, Module.End k (F.obj X))) := by
    have : (endFamilies F : Set (∀ X, Module.End k (F.obj X))) =
        ⋂ (X : C) (Y : C) (f : X ⟶ Y), (fun a => (a X, a Y)) ⁻¹'
          {p | (F.map f).hom ∘ₗ p.1 = p.2 ∘ₗ (F.map f).hom} := by
      ext a
      simp only [Set.mem_iInter]
      rfl
    rw [this]
    refine isClosed_iInter fun X => isClosed_iInter fun Y => isClosed_iInter fun f => ?_
    exact (isClosed_discrete _).preimage ((continuous_apply X).prodMk (continuous_apply Y))
  exact ⟨hc, hc.isComplete⟩

end FibreFunctorEndomorphisms

end Grothendieck.Folder10.Axioms
