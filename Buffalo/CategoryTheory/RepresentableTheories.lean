/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.RelativeLimits
import Grothendieck.Attr

/-!
# The 2-Yoneda lemma for the theories represented by the categories of `Cat_D`

A category `R` of `Cat_D` represents the theory `T_R : C ↦ Hom_D(R, C)`, a strict 2-functor from
`Cat_D` to the categories. The morphisms of theories are the pseudonatural transformations
(`TheoryHom`), and the 2-cells are the modifications (`TheoryHom.Modification`). The value at the
identity of `R` is an equivalence from the category of the morphisms `T_R ⟶ T_R'` to
`Hom_D(R', R)` (`TheoryHom.eval_isEquivalence`): the 2-functor `R ↦ T_R`, contravariant, is fully
faithful in the sense of 2-categories, so that the representable theories are 2-equivalent to the
opposite of `Cat_D`. The proof is the usual one.

## References

* the Buffalo lectures on topos theory (1973), video `4gynb9uTEE4`, 1:58:34
-/

@[expose] public section

universe w t v u

open CategoryTheory Limits Functor

namespace Buffalo.RelativeLimits

noncomputable section

variable (D : ShapeClass.{w, t})

section Post

variable {D} {R : Type u} [Category.{v} R] {C C' : Type u} [Category.{v} C] [Category.{v} C']

/-- Composition with a `D`-functor `F : C ⥤ C'`: the action of `F` on the theory represented by
`R`. -/
def post (R : Type u) [Category.{v} R] (F : DFunctor D C C') :
    DFunctor D R C ⥤ DFunctor D R C' where
  obj r := ⟨r.obj ⋙ F.obj, r.property.comp D F.property⟩
  map τ := ObjectProperty.homMk (Functor.whiskerRight τ.hom F.obj)
  map_id _ := ObjectProperty.hom_ext _ (Functor.whiskerRight_id' _)
  map_comp _ _ := ObjectProperty.hom_ext _ (Functor.whiskerRight_comp _ _ _)

/-- The action of a transformation `F ⟶ F'` on the theory represented by `R`. -/
def postMap {F F' : DFunctor D C C'} (σ : F ⟶ F') (r : DFunctor D R C) :
    (post R F).obj r ⟶ (post R F').obj r :=
  ObjectProperty.homMk (Functor.whiskerLeft r.obj σ.hom)

variable (D C) in
/-- The identity, a `D`-functor. -/
def idD : DFunctor D C C := ⟨𝟭 C, isDFunctor_id D C⟩

/-- The composite of two `D`-functors. -/
def compD {C'' : Type u} [Category.{v} C''] (F : DFunctor D C C') (G : DFunctor D C' C'') :
    DFunctor D C C'' :=
  ⟨F.obj ⋙ G.obj, F.property.comp D G.property⟩

/-- `r ⋙ 𝟭 ≅ r`. -/
def postId (r : DFunctor D R C) : (post R (idD D C)).obj r ≅ r :=
  ObjectProperty.isoMk _ r.obj.rightUnitor

/-- `r ⋙ (F ⋙ G) ≅ (r ⋙ F) ⋙ G`. -/
def postComp {C'' : Type u} [Category.{v} C''] (F : DFunctor D C C') (G : DFunctor D C' C'')
    (r : DFunctor D R C) : (post R (compD F G)).obj r ≅ (post R G).obj ((post R F).obj r) :=
  ObjectProperty.isoMk _ (Functor.associator r.obj F.obj G.obj).symm

/-- `𝟭 ⋙ r ≅ r`. -/
def idPost (r : DFunctor D R C) : (post R r).obj (idD D R) ≅ r :=
  ObjectProperty.isoMk _ r.obj.leftUnitor

theorem comp_eq_comp_iso {a b c d : C} (i : a ⟶ b) (e : b ≅ c) (y : b ⟶ d) :
    i ≫ y = (i ≫ e.hom) ≫ e.inv ≫ y := by simp

end Post

/-- A morphism `T_R ⟶ T_R'` of theories on `Cat_D`: a pseudonatural transformation from
`C ↦ Hom_D(R, C)` to `C ↦ Hom_D(R', C)`. -/
structure TheoryHom (R R' : Type u) [Category.{v} R] [Category.{v} R'] where
  /-- The functor `T_R(C) ⥤ T_R'(C)`. -/
  app (C : Type u) [Category.{v} C] [HasDLimits D C] : DFunctor D R C ⥤ DFunctor D R' C
  /-- The compatibility with a `D`-functor `F : C ⥤ C'`. -/
  nat {C C' : Type u} [Category.{v} C] [Category.{v} C'] [HasDLimits D C] [HasDLimits D C']
    (F : DFunctor D C C') (r : DFunctor D R C) :
    (post R' F).obj ((app C).obj r) ≅ (app C').obj ((post R F).obj r)
  nat_naturality {C C' : Type u} [Category.{v} C] [Category.{v} C'] [HasDLimits D C]
    [HasDLimits D C'] (F : DFunctor D C C') {r s : DFunctor D R C} (τ : r ⟶ s) :
    (post R' F).map ((app C).map τ) ≫ (nat F s).hom =
      (nat F r).hom ≫ (app C').map ((post R F).map τ)
  nat_two {C C' : Type u} [Category.{v} C] [Category.{v} C'] [HasDLimits D C]
    [HasDLimits D C'] {F F' : DFunctor D C C'} (σ : F ⟶ F') (r : DFunctor D R C) :
    postMap σ ((app C).obj r) ≫ (nat F' r).hom = (nat F r).hom ≫ (app C').map (postMap σ r)
  nat_id {C : Type u} [Category.{v} C] [HasDLimits D C] (r : DFunctor D R C) :
    (nat (idD D C) r).hom ≫ (app C).map (postId r).hom = (postId ((app C).obj r)).hom
  nat_comp {C C' C'' : Type u} [Category.{v} C] [Category.{v} C'] [Category.{v} C'']
    [HasDLimits D C] [HasDLimits D C'] [HasDLimits D C''] (F : DFunctor D C C')
    (G : DFunctor D C' C'') (r : DFunctor D R C) :
    (nat (compD F G) r).hom ≫ (app C'').map (postComp F G r).hom =
      (postComp F G ((app C).obj r)).hom ≫ (post R' G).map (nat F r).hom ≫
        (nat G ((post R F).obj r)).hom

namespace TheoryHom

variable {D} {R R' : Type u} [Category.{v} R] [Category.{v} R']

/-- A 2-cell between morphisms of theories: a modification. -/
@[ext]
structure Modification (s s' : TheoryHom D R R') where
  /-- The components. -/
  app (C : Type u) [Category.{v} C] [HasDLimits D C] (r : DFunctor D R C) :
    (s.app C).obj r ⟶ (s'.app C).obj r
  naturality (C : Type u) [Category.{v} C] [HasDLimits D C] {r r' : DFunctor D R C}
    (τ : r ⟶ r') : (s.app C).map τ ≫ app C r' = app C r ≫ (s'.app C).map τ
  comm {C C' : Type u} [Category.{v} C] [Category.{v} C'] [HasDLimits D C] [HasDLimits D C']
    (F : DFunctor D C C') (r : DFunctor D R C) :
    (post R' F).map (app C r) ≫ (s'.nat F r).hom = (s.nat F r).hom ≫ app C' ((post R F).obj r)

instance : Category (TheoryHom D R R') where
  Hom := Modification
  id s := ⟨fun _ _ _ _ => 𝟙 _, by simp, by simp⟩
  comp m m' := ⟨fun C _ _ r => m.app C r ≫ m'.app C r,
    fun C _ _ r r' τ => by
      rw [← Category.assoc, m.naturality, Category.assoc, m'.naturality, Category.assoc],
    fun F r => by
      rw [Functor.map_comp, Category.assoc, m'.comm, ← Category.assoc, m.comm, Category.assoc]⟩

variable (R R') in
/-- The value at the identity of `R`. -/
def eval [HasDLimits D R] : TheoryHom D R R' ⥤ DFunctor D R' R where
  obj s := (s.app R).obj (idD D R)
  map m := m.app R (idD D R)

variable [HasDLimits D R]

/-- A morphism of theories is determined by its value `L` at the identity: `T_R(C) ⥤ T_R'(C)` is
`r ↦ L ⋙ r`. -/
def evalIso (s : TheoryHom D R R') {C : Type u} [Category.{v} C] [HasDLimits D C]
    (r : DFunctor D R C) : (post R' r).obj ((eval R R').obj s) ≅ (s.app C).obj r :=
  s.nat r (idD D R) ≪≫ (s.app C).mapIso (idPost r)

theorem app_eq {s s' : TheoryHom D R R'} (m : s ⟶ s') {C : Type u} [Category.{v} C]
    [HasDLimits D C] (r : DFunctor D R C) :
    (s.evalIso r).hom ≫ m.app C r = (post R' r).map ((eval R R').map m) ≫ (s'.evalIso r).hom := by
  change ((s.nat r (idD D R)).hom ≫ (s.app C).map (idPost r).hom) ≫ m.app C r =
    (post R' r).map (m.app R (idD D R)) ≫ (s'.nat r (idD D R)).hom ≫ (s'.app C).map (idPost r).hom
  rw [Category.assoc, m.naturality, ← Category.assoc, ← m.comm, Category.assoc]

theorem evalIso_naturality (s : TheoryHom D R R') {C : Type u} [Category.{v} C] [HasDLimits D C]
    {r r' : DFunctor D R C} (τ : r ⟶ r') :
    postMap τ ((eval R R').obj s) ≫ (s.evalIso r').hom = (s.evalIso r).hom ≫ (s.app C).map τ := by
  change postMap τ ((s.app R).obj (idD D R)) ≫ (s.nat r' (idD D R)).hom ≫
    (s.app C).map (idPost r').hom = ((s.nat r (idD D R)).hom ≫ (s.app C).map (idPost r).hom) ≫ _
  rw [← Category.assoc, s.nat_two, Category.assoc, Category.assoc, ← Functor.map_comp,
    ← Functor.map_comp]
  congr 2
  exact ObjectProperty.hom_ext _ (NatTrans.ext (funext fun x =>
    (Category.comp_id _).trans (Category.id_comp _).symm))

theorem evalIso_post (s : TheoryHom D R R') {C C' : Type u} [Category.{v} C] [Category.{v} C']
    [HasDLimits D C] [HasDLimits D C'] (F : DFunctor D C C') (r : DFunctor D R C) :
    (s.evalIso ((post R F).obj r)).hom =
      (post R' F).map (s.evalIso r).hom ≫ (s.nat F r).hom := by
  have h₁ : (idPost ((post R F).obj r)).hom =
      (postComp r F (idD D R)).hom ≫ (post R F).map (idPost r).hom :=
    ObjectProperty.hom_ext _ (NatTrans.ext (funext fun x =>
      ((Category.id_comp _).trans (F.obj.map_id _)).symm))
  have h₂ := s.nat_comp r F (idD D R)
  have h₃ := s.nat_naturality F (idPost r).hom
  have h₄ : (postComp r F ((s.app R).obj (idD D R))).hom ≫
      (post R' F).map (s.nat r (idD D R)).hom = (post R' F).map (s.nat r (idD D R)).hom :=
    ObjectProperty.hom_ext _ (NatTrans.ext (funext fun x => Category.id_comp _))
  change (s.nat (compD r F) (idD D R)).hom ≫ (s.app C').map (idPost ((post R F).obj r)).hom =
    (post R' F).map ((s.nat r (idD D R)).hom ≫ (s.app C).map (idPost r).hom) ≫ (s.nat F r).hom
  rw [h₁, Functor.map_comp, ← Category.assoc, h₂, Functor.map_comp, Category.assoc, Category.assoc,
    Category.assoc, h₃, ← Category.assoc, h₄]
  rfl

theorem evalIso_id (s : TheoryHom D R R') :
    (s.evalIso (idD D R)).hom = (postId ((eval R R').obj s)).hom := s.nat_id (idD D R)

/-- The morphism of theories defined by a `D`-functor `L : R' ⥤ R`: composition with `L`. -/
def ofFunctor (L : DFunctor D R' R) : TheoryHom D R R' where
  app C _ _ :=
    { obj := fun r => ⟨L.obj ⋙ r.obj, L.property.comp D r.property⟩
      map := fun τ => ObjectProperty.homMk (Functor.whiskerLeft L.obj τ.hom) }
  nat F r := ObjectProperty.isoMk _ (Functor.associator L.obj r.obj F.obj)
  nat_naturality F r s τ := ObjectProperty.hom_ext _ (NatTrans.ext (funext fun x =>
    (Category.comp_id _).trans (Category.id_comp _).symm))
  nat_two σ r := ObjectProperty.hom_ext _ (NatTrans.ext (funext fun x =>
    (Category.comp_id _).trans (Category.id_comp _).symm))
  nat_id r := ObjectProperty.hom_ext _ (NatTrans.ext (funext fun x => Category.id_comp _))
  nat_comp F G r := by
    refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun x => ?_))
    change 𝟙 _ ≫ 𝟙 _ = 𝟙 _ ≫ G.obj.map (𝟙 _) ≫ 𝟙 _
    simp

/-- 4gynb9uTEE4-7114 (1:58:34) [prop] **The 2-Yoneda lemma** for the theories on `Cat_D`: the
category of the morphisms `T_R ⟶ T_R'` between the theories represented by `R` and `R'`
(pseudonatural transformations and modifications) is equivalent to `Hom_D(R', R)`, by the value at
the identity of `R`. So the 2-functor `R ↦ T_R`, from the opposite of `Cat_D` to the theories, is
fully faithful, and it is a 2-equivalence onto the representable theories. -/
@[buffalo "4gynb9uTEE4-7114"]
theorem eval_isEquivalence : (eval (D := D) R R').IsEquivalence where
  faithful := ⟨fun {s s'} m m' h => Modification.ext (by
    funext C _ _ r
    refine (cancel_epi (s.evalIso r).hom).1 ?_
    rw [app_eq m, app_eq m', h])⟩
  full := ⟨fun {s s'} σ => by
    have key {C : Type u} [Category.{v} C] [HasDLimits D C] {r r' : DFunctor D R C} (τ : r ⟶ r') :
        postMap τ ((eval R R').obj s) ≫ (post R' r').map σ =
          (post R' r).map σ ≫ postMap τ ((eval R R').obj s') :=
      ObjectProperty.hom_ext _ (NatTrans.ext (funext fun x => (τ.hom.naturality _).symm))
    refine ⟨⟨fun C _ _ r => (s.evalIso r).inv ≫ (post R' r).map σ ≫ (s'.evalIso r).hom,
      fun C _ _ r r' τ => ?_, fun {C C'} _ _ _ _ F r => ?_⟩, ?_⟩
    · refine (cancel_epi (s.evalIso r).hom).1 ?_
      rw [← Category.assoc, ← evalIso_naturality]
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
      rw [← evalIso_naturality, ← Category.assoc, key, Category.assoc]
    · have h : (post R' F).map (s.evalIso r).inv ≫ (s.evalIso ((post R F).obj r)).hom =
          (s.nat F r).hom := by
        rw [evalIso_post, ← Category.assoc, ← Functor.map_comp, Iso.inv_hom_id,
          CategoryTheory.Functor.map_id, Category.id_comp]
      have h' : (post R' F).map ((s.evalIso r).inv ≫ (post R' r).map σ ≫ (s'.evalIso r).hom) ≫
          (s'.nat F r).hom = (post R' F).map (s.evalIso r).inv ≫
            (post R' ((post R F).obj r)).map σ ≫ (s'.evalIso ((post R F).obj r)).hom := by
        rw [evalIso_post s']
        simp only [Functor.map_comp, Category.assoc]
        rfl
      exact h'.trans ((comp_eq_comp_iso _ (s.evalIso ((post R F).obj r)) _).trans
        (congrArg (· ≫ _) h))
    · change (s.evalIso (idD D R)).inv ≫ (post R' (idD D R)).map σ ≫
        (s'.evalIso (idD D R)).hom = σ
      refine (Iso.inv_comp_eq _).2 ?_
      rw [evalIso_id, evalIso_id]
      exact ObjectProperty.hom_ext _ (NatTrans.ext (funext fun x =>
        (Category.comp_id _).trans (Category.id_comp _).symm))⟩
  essSurj := ⟨fun L => ⟨ofFunctor L, ⟨postId L⟩⟩⟩

end TheoryHom

end

end Buffalo.RelativeLimits
