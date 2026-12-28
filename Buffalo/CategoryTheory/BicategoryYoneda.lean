/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.CategoryTheory.Bicategory.Yoneda
public import Mathlib.CategoryTheory.Bicategory.Functor.Cat
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# The bicategorical Yoneda lemma

Let `B` be a bicategory, `R` an object of `B` and `T` a pseudofunctor from `B` to `Cat`. We define
the pseudofunctor `corep R : C ↦ (R ⟶ C)` and prove that the evaluation at the identity of `R`,
`(corep R ⟶ T) ⥤ T(R)`, is an equivalence of categories, the source being the category of the
strong transformations and of their modifications.

This is an auxiliary statement for the Buffalo lectures on topos theory.
-/

@[expose] public section

universe w v u

open CategoryTheory Bicategory Pseudofunctor StrongTrans

namespace Buffalo.Bicat

variable {B : Type u} [Bicategory.{w, v} B]

lemma cat_ext {C D : Cat.{w, v}} {F G : C ⟶ D} {a b : F ⟶ G}
    (h : ∀ X : C, a.toNatTrans.app X = b.toNatTrans.app X) : a = b :=
  Cat.Hom₂.ext (NatTrans.ext (funext h))

/-- The pseudofunctor `C ↦ (R ⟶ C)` represented by `R`. -/
def corep (R : B) : B ⥤ᵖ Cat.{w, v} where
  toPrelaxFunctor := PrelaxFunctor.mkOfHomFunctors (fun C => Cat.of (R ⟶ C))
    (fun C D => postcomposingCat R C D)
  mapId C := rightUnitorNatIsoCat R C
  mapComp f g := (associatorNatIsoLeftCat R f g).symm
  map₂_whisker_left f _ _ η := cat_ext fun (k : R ⟶ _) => by
    change k ◁ f ◁ η = (α_ _ _ _).inv ≫ (k ≫ f) ◁ η ≫ (α_ _ _ _).hom
    simp
  map₂_whisker_right η h := cat_ext fun (k : R ⟶ _) => by
    change k ◁ η ▷ h = (α_ _ _ _).inv ≫ (k ◁ η) ▷ h ≫ (α_ _ _ _).hom
    simp
  map₂_associator f g h := cat_ext fun (k : R ⟶ _) => by
    change k ◁ (α_ f g h).hom = (α_ _ _ _).inv ≫ (α_ _ _ _).inv ▷ h ≫ 𝟙 _ ≫
      (α_ (k ≫ f) g h).hom ≫ (α_ _ _ _).hom
    simp
  map₂_left_unitor f := cat_ext fun (k : R ⟶ _) => by
    change k ◁ (λ_ f).hom = (α_ _ _ _).inv ≫ (ρ_ k).hom ▷ f ≫ 𝟙 _
    simp
  map₂_right_unitor f := cat_ext fun (k : R ⟶ _) => by
    change k ◁ (ρ_ f).hom = (α_ _ _ _).inv ≫ (ρ_ (k ≫ f)).hom ≫ 𝟙 _
    simp

variable (T : B ⥤ᵖ Cat.{w, v}) (R : B)

/-- The evaluation at the identity of `R`. -/
def evId : (corep R ⟶ T) ⥤ T.obj R where
  obj η := (η.app R).toFunctor.obj (𝟙 R)
  map Γ := (Γ.as.app R).toNatTrans.app (𝟙 R)

variable {R}

section Laws

variable {T}

lemma map₂_whiskerRight_app {a b c : B} {f g : a ⟶ b} (α : f ⟶ g) (h : b ⟶ c) (x : T.obj a) :
    (T.map₂ (α ▷ h)).toNatTrans.app x ≫ (T.mapComp g h).hom.toNatTrans.app x =
      (T.mapComp f h).hom.toNatTrans.app x ≫
        (T.map h).toFunctor.map ((T.map₂ α).toNatTrans.app x) := by
  have h1 : (T.map₂ (α ▷ h)).toNatTrans.app x = (T.mapComp f h).hom.toNatTrans.app x ≫
      (T.map h).toFunctor.map ((T.map₂ α).toNatTrans.app x) ≫
        (T.mapComp g h).inv.toNatTrans.app x :=
    congrArg (fun k => k.toNatTrans.app x) (T.map₂_whisker_right α h)
  rw [h1, Category.assoc, Category.assoc, Cat.Hom.inv_hom_id_toNatTrans_app]
  erw [Category.comp_id]

lemma map₂_whiskerLeft_app {a b c : B} (f : a ⟶ b) {g h : b ⟶ c} (α : g ⟶ h) (x : T.obj a) :
    (T.map₂ (f ◁ α)).toNatTrans.app x ≫ (T.mapComp f h).hom.toNatTrans.app x =
      (T.mapComp f g).hom.toNatTrans.app x ≫
        (T.map₂ α).toNatTrans.app ((T.map f).toFunctor.obj x) := by
  have h1 : (T.map₂ (f ◁ α)).toNatTrans.app x = (T.mapComp f g).hom.toNatTrans.app x ≫
      (T.map₂ α).toNatTrans.app ((T.map f).toFunctor.obj x) ≫
        (T.mapComp f h).inv.toNatTrans.app x :=
    congrArg (fun k => k.toNatTrans.app x) (T.map₂_whisker_left f α)
  rw [h1, Category.assoc, Category.assoc, Cat.Hom.inv_hom_id_toNatTrans_app]
  erw [Category.comp_id]

lemma map₂_rightUnitor_app {a b : B} (f : a ⟶ b) (x : T.obj a) :
    (T.map₂ (ρ_ f).hom).toNatTrans.app x = (T.mapComp f (𝟙 b)).hom.toNatTrans.app x ≫
      (T.mapId b).hom.toNatTrans.app ((T.map f).toFunctor.obj x) :=
  (congrArg (fun k => k.toNatTrans.app x) (T.map₂_right_unitor f)).trans
    (congrArg (_ ≫ ·) (Category.comp_id _))

lemma map₂_associator_inv_app {a b c d : B} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) (x : T.obj a) :
    (T.map₂ (α_ f g h).inv).toNatTrans.app x ≫ (T.mapComp (f ≫ g) h).hom.toNatTrans.app x ≫
        (T.map h).toFunctor.map ((T.mapComp f g).hom.toNatTrans.app x) =
      (T.mapComp f (g ≫ h)).hom.toNatTrans.app x ≫
        (T.mapComp g h).hom.toNatTrans.app ((T.map f).toFunctor.obj x) := by
  have h1 : (T.map₂ (α_ f g h).hom).toNatTrans.app x =
      (T.mapComp (f ≫ g) h).hom.toNatTrans.app x ≫
        (T.map h).toFunctor.map ((T.mapComp f g).hom.toNatTrans.app x) ≫ 𝟙 _ ≫
        (T.mapComp g h).inv.toNatTrans.app ((T.map f).toFunctor.obj x) ≫
        (T.mapComp f (g ≫ h)).inv.toNatTrans.app x :=
    congrArg (fun k => k.toNatTrans.app x) (T.map₂_associator f g h)
  have h2 : (T.map₂ (α_ f g h).hom).toNatTrans.app x ≫
      (T.mapComp f (g ≫ h)).hom.toNatTrans.app x ≫
        (T.mapComp g h).hom.toNatTrans.app ((T.map f).toFunctor.obj x) =
      (T.mapComp (f ≫ g) h).hom.toNatTrans.app x ≫
        (T.map h).toFunctor.map ((T.mapComp f g).hom.toNatTrans.app x) := by
    rw [h1]
    simp only [Category.assoc, Cat.Hom.inv_hom_id_toNatTrans_app_assoc, Category.id_comp,
      Cat.Hom.inv_hom_id_toNatTrans_app]
    erw [Category.comp_id]
  have h3 : (T.map₂ (α_ f g h).inv).toNatTrans.app x ≫
      (T.map₂ (α_ f g h).hom).toNatTrans.app x = 𝟙 _ := by
    have h4 := congrArg (fun k => k.toNatTrans.app x) (T.map₂_comp (α_ f g h).inv (α_ f g h).hom)
    rw [Iso.inv_hom_id, T.map₂_id] at h4
    exact h4.symm
  rw [← h2, ← Category.assoc, h3, Category.id_comp]

end Laws

/-- The strong transformation `f ↦ T(f)(x)`. -/
def ofElt (x : T.obj R) : corep R ⟶ T where
  app C := Functor.toCatHom
    { obj := fun f : R ⟶ C => (T.map f).toFunctor.obj x
      map := fun α => (T.map₂ α).toNatTrans.app x }
  naturality {C D} g := Cat.Hom.isoMk (NatIso.ofComponents
    (fun f : R ⟶ C => (Cat.Hom.toNatIso (T.mapComp f g)).app x)
    fun {_ _} α => map₂_whiskerRight_app α g x)
  naturality_naturality {C D f g} η := cat_ext fun (h : R ⟶ C) => map₂_whiskerLeft_app h η x
  naturality_id C := cat_ext fun (h : R ⟶ C) => by
    change (T.mapComp h (𝟙 C)).hom.toNatTrans.app x ≫
        (T.mapId C).hom.toNatTrans.app ((T.map h).toFunctor.obj x) =
      (T.map₂ (ρ_ h).hom).toNatTrans.app x ≫ 𝟙 _ ≫ 𝟙 _
    rw [map₂_rightUnitor_app, Category.comp_id, Category.comp_id]
  naturality_comp {C D E} f g := cat_ext fun (h : R ⟶ C) => by
    change (T.mapComp h (f ≫ g)).hom.toNatTrans.app x ≫
        (T.mapComp f g).hom.toNatTrans.app ((T.map h).toFunctor.obj x) =
      (T.map₂ (α_ h f g).inv).toNatTrans.app x ≫ 𝟙 _ ≫
        (T.mapComp (h ≫ f) g).hom.toNatTrans.app x ≫ 𝟙 _ ≫
        (T.map g).toFunctor.map ((T.mapComp h f).hom.toNatTrans.app x) ≫ 𝟙 _
    rw [Category.id_comp, Category.id_comp, Category.comp_id, map₂_associator_inv_app]

variable (R) in
/-- The functor `x ↦ (f ↦ T(f)(x))`. -/
def ofEltFunctor : T.obj R ⥤ (corep R ⟶ T) where
  obj := ofElt T
  map {x y} a := ⟨{ app := fun C => NatTrans.toCatHom₂
                      { app := fun f : R ⟶ C => (T.map f).toFunctor.map a
                        naturality := fun f g α => ((T.map₂ α).toNatTrans.naturality a).symm }
                    naturality := fun {C D} g => cat_ext fun (f : R ⟶ C) =>
                      (T.mapComp f g).hom.toNatTrans.naturality a }⟩
  map_id x := by
    ext C f
    exact (T.map f).toFunctor.map_id x
  map_comp a b := by
    ext C f
    exact (T.map f).toFunctor.map_comp a b

section Unit

lemma aux₁ {K : Type*} [Category* K] {a b c d c' d' : K} {p : a ⟶ b} {q : b ⟶ c} {n : c ⟶ d}
    {r : a ⟶ c'} {s : c' ⟶ c} {n' : c' ⟶ d'} {t : d' ⟶ d} (h₀ : p ≫ q = r ≫ s)
    (h₁ : s ≫ n = n' ≫ t) : p ≫ q ≫ n = (r ≫ n') ≫ t := by
  rw [Category.assoc, ← h₁, ← Category.assoc, h₀, Category.assoc]

lemma aux₂ {K : Type*} [Category* K] {a b c d e f g : K} {l : a ⟶ b} {n : b ⟶ c} {m : c ⟶ d}
    {p : b ⟶ e} {q : e ⟶ f} {r : f ⟶ d} {w : a ⟶ e} {s : a ⟶ g} {t : g ⟶ f} {z : g ⟶ d}
    (h₁ : n ≫ m = p ≫ 𝟙 _ ≫ q ≫ 𝟙 _ ≫ r ≫ 𝟙 _) (h₂ : w ≫ q = s ≫ t) (h₃ : l ≫ p = w)
    (h₄ : z = t ≫ r) : (l ≫ n) ≫ m = s ≫ z := by
  subst h₃ h₄
  rw [Category.assoc, h₁, ← reassoc_of% h₂]
  simp

variable {T} (η : corep R ⟶ T)

/-- The isomorphism `η_C(f) ≅ T(f)(η_R(𝟙))`. -/
def unitApp {C : B} (f : R ⟶ C) :
    (η.app C).toFunctor.obj f ≅ (T.map f).toFunctor.obj ((evId T R).obj η) :=
  (η.app C).toFunctor.mapIso (λ_ f).symm ≪≫ (Cat.Hom.toNatIso (η.naturality f)).app (𝟙 R)

lemma unitApp_hom {C : B} (f : R ⟶ C) : (unitApp η f).hom =
    (η.app C).toFunctor.map (λ_ f).inv ≫ (η.naturality f).hom.toNatTrans.app (𝟙 R) := rfl

lemma unitApp_naturality {C : B} {f g : R ⟶ C} (α : f ⟶ g) :
    (η.app C).toFunctor.map α ≫ (unitApp η g).hom =
      (unitApp η f).hom ≫ (T.map₂ α).toNatTrans.app ((evId T R).obj η) := by
  have h1 : (η.app C).toFunctor.map (𝟙 R ◁ α) ≫ (η.naturality g).hom.toNatTrans.app (𝟙 R) =
      (η.naturality f).hom.toNatTrans.app (𝟙 R) ≫
        (T.map₂ α).toNatTrans.app ((evId T R).obj η) :=
    congrArg (fun k => k.toNatTrans.app (𝟙 R)) (η.naturality_naturality α)
  refine aux₁ (K := T.obj C) ?_ h1
  exact ((η.app C).toFunctor.map_comp _ _).symm.trans
    ((congrArg (η.app C).toFunctor.map (leftUnitor_inv_naturality α)).trans
      ((η.app C).toFunctor.map_comp _ _))

lemma unitApp_comp {C D : B} (f : R ⟶ C) (g : C ⟶ D) :
    (unitApp η (f ≫ g)).hom ≫ (T.mapComp f g).hom.toNatTrans.app ((evId T R).obj η) =
      (η.naturality g).hom.toNatTrans.app f ≫ (T.map g).toFunctor.map (unitApp η f).hom := by
  have h1 : (η.naturality (f ≫ g)).hom.toNatTrans.app (𝟙 R) ≫
      (T.mapComp f g).hom.toNatTrans.app ((evId T R).obj η) =
      (η.app D).toFunctor.map (α_ (𝟙 R) f g).inv ≫ 𝟙 _ ≫
        (η.naturality g).hom.toNatTrans.app (𝟙 R ≫ f) ≫ 𝟙 _ ≫
        (T.map g).toFunctor.map ((η.naturality f).hom.toNatTrans.app (𝟙 R)) ≫ 𝟙 _ :=
    congrArg (fun k => k.toNatTrans.app (𝟙 R)) (η.naturality_comp f g)
  have h2 : (η.app D).toFunctor.map ((λ_ f).inv ▷ g) ≫
      (η.naturality g).hom.toNatTrans.app (𝟙 R ≫ f) =
      (η.naturality g).hom.toNatTrans.app f ≫
        (T.map g).toFunctor.map ((η.app C).toFunctor.map (λ_ f).inv) :=
    (η.naturality g).hom.toNatTrans.naturality (X := (f : R ⟶ C)) (λ_ f).inv
  refine aux₂ (K := T.obj D) h1 h2 ?_ ((T.map g).toFunctor.map_comp _ _)
  refine ((η.app D).toFunctor.map_comp _ _).symm.trans (congrArg (η.app D).toFunctor.map ?_)
  exact (leftUnitor_inv_whiskerRight f g).symm

/-- The strong transformation `η` is determined by `η_R(𝟙)`. -/
def unitIso : η ≅ ofElt T ((evId T R).obj η) :=
  isoMk (fun C => Cat.Hom.isoMk (NatIso.ofComponents (fun f : R ⟶ C => unitApp η f)
    fun {_ _} α => unitApp_naturality η α))
    fun {C _} g => cat_ext fun (f : R ⟶ C) => unitApp_comp η f g

end Unit

/-- **Bicategorical Yoneda lemma**: the evaluation at the identity of `R` is an equivalence between
the category of the strong transformations from `C ↦ (R ⟶ C)` to `T` and the category `T(R)`. -/
def yonedaEquivalence : CategoryTheory.Equivalence (corep R ⟶ T) (T.obj R) :=
  CategoryTheory.Equivalence.mk (evId T R) (ofEltFunctor T R)
    (NatIso.ofComponents (fun η => unitIso η) fun {η θ} Γ => by
      ext C f
      change R ⟶ C at f
      change (Γ.as.app C).toNatTrans.app f ≫ (unitApp θ f).hom =
        (unitApp η f).hom ≫ (T.map f).toFunctor.map ((Γ.as.app R).toNatTrans.app (𝟙 R))
      have h1 : (Γ.as.app C).toNatTrans.app (𝟙 R ≫ f) ≫
          (θ.naturality f).hom.toNatTrans.app (𝟙 R) =
          (η.naturality f).hom.toNatTrans.app (𝟙 R) ≫
            (T.map f).toFunctor.map ((Γ.as.app R).toNatTrans.app (𝟙 R)) :=
        congrArg (fun k => k.toNatTrans.app (𝟙 R)) (Γ.as.naturality f)
      have h2 : (η.app C).toFunctor.map (λ_ f).inv ≫ (Γ.as.app C).toNatTrans.app (𝟙 R ≫ f) =
          (Γ.as.app C).toNatTrans.app f ≫ (θ.app C).toFunctor.map (λ_ f).inv :=
        (Γ.as.app C).toNatTrans.naturality (X := (f : R ⟶ C)) (λ_ f).inv
      exact aux₁ (K := T.obj C) h2.symm h1)
    (NatIso.ofComponents (fun x => (Cat.Hom.toNatIso (T.mapId R)).app x)
      fun {x y} a => (T.mapId R).hom.toNatTrans.naturality a)

/-! ## Strong transformations which are pointwise equivalences -/

section Pointwise

variable {F G : B ⥤ᵖ Cat.{w, v}} (η : F ⟶ G)

/-- The component `η_D(F(f)(x)) ≅ G(f)(η_C(x))` of a strong transformation. -/
def nat {C D : B} (f : C ⟶ D) (x : F.obj C) :
    (η.app D).toFunctor.obj ((F.map f).toFunctor.obj x) ≅
      (G.map f).toFunctor.obj ((η.app C).toFunctor.obj x) :=
  (Cat.Hom.toNatIso (η.naturality f)).app x

lemma nat_naturality {C D : B} (f : C ⟶ D) {x y : F.obj C} (a : x ⟶ y) :
    (η.app D).toFunctor.map ((F.map f).toFunctor.map a) ≫ (nat η f y).hom =
      (nat η f x).hom ≫ (G.map f).toFunctor.map ((η.app C).toFunctor.map a) :=
  (η.naturality f).hom.toNatTrans.naturality a

lemma nat_map₂ {C D : B} {f g : C ⟶ D} (α : f ⟶ g) (x : F.obj C) :
    (η.app D).toFunctor.map ((F.map₂ α).toNatTrans.app x) ≫ (nat η g x).hom =
      (nat η f x).hom ≫ (G.map₂ α).toNatTrans.app ((η.app C).toFunctor.obj x) :=
  congrArg (fun k => k.toNatTrans.app x) (η.naturality_naturality α)

lemma nat_id (C : B) (x : F.obj C) :
    (nat η (𝟙 C) x).hom ≫ (G.mapId C).hom.toNatTrans.app ((η.app C).toFunctor.obj x) =
      (η.app C).toFunctor.map ((F.mapId C).hom.toNatTrans.app x) := by
  have h : (nat η (𝟙 C) x).hom ≫ (G.mapId C).hom.toNatTrans.app ((η.app C).toFunctor.obj x) =
      (η.app C).toFunctor.map ((F.mapId C).hom.toNatTrans.app x) ≫ 𝟙 _ ≫ 𝟙 _ :=
    congrArg (fun k => k.toNatTrans.app x) (η.naturality_id C)
  rw [h]
  erw [Category.comp_id, Category.comp_id]

lemma nat_comp {C D E : B} (f : C ⟶ D) (g : D ⟶ E) (x : F.obj C) :
    (nat η (f ≫ g) x).hom ≫ (G.mapComp f g).hom.toNatTrans.app ((η.app C).toFunctor.obj x) =
      (η.app E).toFunctor.map ((F.mapComp f g).hom.toNatTrans.app x) ≫
        (nat η g ((F.map f).toFunctor.obj x)).hom ≫ (G.map g).toFunctor.map (nat η f x).hom := by
  have h : (nat η (f ≫ g) x).hom ≫
      (G.mapComp f g).hom.toNatTrans.app ((η.app C).toFunctor.obj x) =
      (η.app E).toFunctor.map ((F.mapComp f g).hom.toNatTrans.app x) ≫ 𝟙 _ ≫
        (nat η g ((F.map f).toFunctor.obj x)).hom ≫ 𝟙 _ ≫
          (G.map g).toFunctor.map (nat η f x).hom ≫ 𝟙 _ :=
    congrArg (fun k => k.toNatTrans.app x) (η.naturality_comp f g)
  rw [h]
  erw [Category.comp_id, Category.id_comp, Category.id_comp]

variable (e : ∀ C, (η.app C).toFunctor.IsEquivalence)

/-- The equivalence `F(C) ≌ G(C)`. -/
noncomputable def ptw (C : B) :
    CategoryTheory.Equivalence (F.obj C) (G.obj C) :=
  have := e C
  (η.app C).toFunctor.asEquivalence

include e in
lemma ptw_inj {C : B} {x y : F.obj C} {a b : x ⟶ y}
    (h : (η.app C).toFunctor.map a = (η.app C).toFunctor.map b) : a = b :=
  (ptw η e C).functor.map_injective h

/-- The counit `η_C(θ_C(y)) ≅ y`. -/
noncomputable def cou {C : B} (y : G.obj C) :
    (η.app C).toFunctor.obj ((ptw η e C).inverse.obj y) ≅ y :=
  (ptw η e C).counitIso.app y

lemma cou_naturality {C : B} {y z : G.obj C} (a : y ⟶ z) :
    (η.app C).toFunctor.map ((ptw η e C).inverse.map a) ≫ (cou η e z).hom =
      (cou η e y).hom ≫ a :=
  (ptw η e C).counit.naturality a

/-- The unit `x ≅ θ_C(η_C(x))`. -/
noncomputable def uni {C : B} (x : F.obj C) :
    x ≅ (ptw η e C).inverse.obj ((η.app C).toFunctor.obj x) :=
  (ptw η e C).unitIso.app x

lemma map_uni {C : B} (x : F.obj C) :
    (η.app C).toFunctor.map (uni η e x).hom ≫ (cou η e ((η.app C).toFunctor.obj x)).hom = 𝟙 _ :=
  (ptw η e C).functor_unit_comp x

/-- The naturality isomorphism of the inverse. -/
noncomputable def invNat {C D : B} (f : C ⟶ D) (y : G.obj C) :
    (ptw η e D).inverse.obj ((G.map f).toFunctor.obj y) ≅
      (F.map f).toFunctor.obj ((ptw η e C).inverse.obj y) :=
  (ptw η e D).fullyFaithfulFunctor.preimageIso
    (cou η e _ ≪≫ ((G.map f).toFunctor.mapIso (cou η e y)).symm ≪≫ (nat η f _).symm)

lemma map_invNat {C D : B} (f : C ⟶ D) (y : G.obj C) :
    (η.app D).toFunctor.map (invNat η e f y).hom ≫ (nat η f _).hom ≫
      (G.map f).toFunctor.map (cou η e y).hom = (cou η e _).hom := by
  have h : (η.app D).toFunctor.map (invNat η e f y).hom = (cou η e _).hom ≫
      (G.map f).toFunctor.map (cou η e y).inv ≫ (nat η f _).inv :=
    (ptw η e D).fullyFaithfulFunctor.map_preimage _
  rw [h, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, ← Functor.map_comp, Iso.inv_hom_id,
    CategoryTheory.Functor.map_id, Category.comp_id]

/-- Two arrows to `F(f)(θ_C(y))` are equal if their images in `G(f)(y)` are. -/
lemma to_inv_ext {C D : B} (f : C ⟶ D) (y : G.obj C) {x : F.obj D}
    {a b : x ⟶ (F.map f).toFunctor.obj ((ptw η e C).inverse.obj y)}
    (h : (η.app D).toFunctor.map a ≫ (nat η f _).hom ≫ (G.map f).toFunctor.map (cou η e y).hom =
      (η.app D).toFunctor.map b ≫ (nat η f _).hom ≫ (G.map f).toFunctor.map (cou η e y).hom) :
    a = b := by
  refine ptw_inj η e ?_
  rwa [← Category.assoc, ← Category.assoc, cancel_mono, cancel_mono] at h

/-- Two arrows to `θ_C(y)` are equal if their images in `y` are. -/
lemma to_inv_ext' {C : B} (y : G.obj C) {x : F.obj C} {a b : x ⟶ (ptw η e C).inverse.obj y}
    (h : (η.app C).toFunctor.map a ≫ (cou η e y).hom =
      (η.app C).toFunctor.map b ≫ (cou η e y).hom) : a = b :=
  ptw_inj η e ((cancel_mono _).1 h)

lemma invNat_naturality {C D : B} (f : C ⟶ D) {y z : G.obj C} (a : y ⟶ z) :
    (ptw η e D).inverse.map ((G.map f).toFunctor.map a) ≫ (invNat η e f z).hom =
      (invNat η e f y).hom ≫ (F.map f).toFunctor.map ((ptw η e C).inverse.map a) := by
  refine to_inv_ext η e f z ?_
  rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, map_invNat,
    reassoc_of% nat_naturality η f, ← Functor.map_comp, cou_naturality, cou_naturality,
    Functor.map_comp, ← map_invNat η e f y]
  simp only [Category.assoc]

lemma invNat_map₂ {C D : B} {f g : C ⟶ D} (α : f ⟶ g) (y : G.obj C) :
    (ptw η e D).inverse.map ((G.map₂ α).toNatTrans.app y) ≫ (invNat η e g y).hom =
      (invNat η e f y).hom ≫ (F.map₂ α).toNatTrans.app ((ptw η e C).inverse.obj y) := by
  refine to_inv_ext η e g y ?_
  rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, map_invNat,
    reassoc_of% nat_map₂ η α, cou_naturality, ← map_invNat η e f y]
  simp only [Category.assoc]
  congr 2
  exact ((G.map₂ α).toNatTrans.naturality (cou η e y).hom)

lemma invNat_id (C : B) (y : G.obj C) :
    (invNat η e (𝟙 C) y).hom ≫ (F.mapId C).hom.toNatTrans.app ((ptw η e C).inverse.obj y) =
      (ptw η e C).inverse.map ((G.mapId C).hom.toNatTrans.app y) := by
  refine to_inv_ext' η e y ?_
  rw [Functor.map_comp, cou_naturality, ← map_invNat η e (𝟙 C) y, ← nat_id]
  simp only [Category.assoc]
  congr 2
  exact ((G.mapId C).hom.toNatTrans.naturality (cou η e y).hom).symm

lemma invNat_comp {C D E : B} (f : C ⟶ D) (g : D ⟶ E) (y : G.obj C) :
    (invNat η e (f ≫ g) y).hom ≫ (F.mapComp f g).hom.toNatTrans.app ((ptw η e C).inverse.obj y) =
      (ptw η e E).inverse.map ((G.mapComp f g).hom.toNatTrans.app y) ≫
        (invNat η e g ((G.map f).toFunctor.obj y)).hom ≫
          (F.map g).toFunctor.map (invNat η e f y).hom := by
  refine ptw_inj η e ?_
  rw [← cancel_mono ((nat η g ((F.map f).toFunctor.obj ((ptw η e C).inverse.obj y))).hom ≫
      (G.map g).toFunctor.map (nat η f _).hom ≫
        (G.map g).toFunctor.map ((G.map f).toFunctor.map (cou η e y).hom))]
  have h1 : (η.app E).toFunctor.map ((F.mapComp f g).hom.toNatTrans.app _) ≫
      (nat η g ((F.map f).toFunctor.obj ((ptw η e C).inverse.obj y))).hom ≫
      (G.map g).toFunctor.map (nat η f _).hom ≫
        (G.map g).toFunctor.map ((G.map f).toFunctor.map (cou η e y).hom) =
      (nat η (f ≫ g) _).hom ≫ (G.map (f ≫ g)).toFunctor.map (cou η e y).hom ≫
        (G.mapComp f g).hom.toNatTrans.app y := by
    have h2 : (G.map (f ≫ g)).toFunctor.map (cou η e y).hom ≫
        (G.mapComp f g).hom.toNatTrans.app y =
        (G.mapComp f g).hom.toNatTrans.app _ ≫
          (G.map g).toFunctor.map ((G.map f).toFunctor.map (cou η e y).hom) :=
      (G.mapComp f g).hom.toNatTrans.naturality (cou η e y).hom
    rw [h2, reassoc_of% nat_comp η f g]
  have h3 : (η.app E).toFunctor.map ((F.map g).toFunctor.map (invNat η e f y).hom) ≫
      (nat η g ((F.map f).toFunctor.obj ((ptw η e C).inverse.obj y))).hom ≫
      (G.map g).toFunctor.map (nat η f _).hom ≫
        (G.map g).toFunctor.map ((G.map f).toFunctor.map (cou η e y).hom) =
      (nat η g _).hom ≫ (G.map g).toFunctor.map (cou η e ((G.map f).toFunctor.obj y)).hom := by
    rw [reassoc_of% nat_naturality η g, ← map_invNat η e f y, Functor.map_comp, Functor.map_comp]
  rw [Functor.map_comp, Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc,
    Category.assoc, h1, h3, map_invNat, cou_naturality, ← map_invNat η e (f ≫ g) y]
  simp only [Category.assoc]

/-- The inverse of a strong transformation which is pointwise an equivalence. -/
noncomputable def ptwInv : G ⟶ F where
  app C := (ptw η e C).inverse.toCatHom
  naturality {C D} f := Cat.Hom.isoMk (NatIso.ofComponents (fun y : G.obj C => invNat η e f y)
    fun {_ _} a => invNat_naturality η e f a)
  naturality_naturality {C _ _ _} α := cat_ext fun (y : G.obj C) => invNat_map₂ η e α y
  naturality_id C := cat_ext fun (y : G.obj C) => by
    change (invNat η e (𝟙 C) y).hom ≫ (F.mapId C).hom.toNatTrans.app ((ptw η e C).inverse.obj y) =
      (ptw η e C).inverse.map ((G.mapId C).hom.toNatTrans.app y) ≫ 𝟙 _ ≫ 𝟙 _
    rw [invNat_id]
    erw [Category.comp_id, Category.comp_id]
  naturality_comp {C D E} f g := cat_ext fun (y : G.obj C) => by
    change (invNat η e (f ≫ g) y).hom ≫
        (F.mapComp f g).hom.toNatTrans.app ((ptw η e C).inverse.obj y) =
      (ptw η e E).inverse.map ((G.mapComp f g).hom.toNatTrans.app y) ≫ 𝟙 _ ≫
        (invNat η e g ((G.map f).toFunctor.obj y)).hom ≫ 𝟙 _ ≫
          (F.map g).toFunctor.map (invNat η e f y).hom ≫ 𝟙 _
    rw [invNat_comp]
    erw [Category.comp_id, Category.id_comp, Category.id_comp]

lemma aux₃ {K : Type*} [Category* K] {a b c d : K} {p : a ⟶ d} {q : a ⟶ b} {r : b ⟶ c}
    {s : c ⟶ d} (h : p = q ≫ r ≫ s) :
    p ≫ 𝟙 _ ≫ 𝟙 _ = (𝟙 _ ≫ q ≫ 𝟙 _ ≫ r ≫ 𝟙 _) ≫ s := by simp [h]

lemma aux₄ {K : Type*} [Category* K] {a b c d : K} {p : a ⟶ b} {q : b ⟶ c} {r : c ⟶ d}
    {s : a ⟶ d} (h : p ≫ q ≫ r = s) :
    p ≫ (𝟙 _ ≫ q ≫ 𝟙 _ ≫ r ≫ 𝟙 _) = (𝟙 _ ≫ 𝟙 _) ≫ s := by simp [← h]

/-- The isomorphism `θη ≅ 1`. -/
noncomputable def ptwCounit : ptwInv η e ≫ η ≅ 𝟙 G :=
  isoMk (fun C => Cat.Hom.isoMk (NatIso.ofComponents (fun y : G.obj C => cou η e y)
    fun {_ _} a => cou_naturality η e a)) fun {C D} f => cat_ext fun (y : G.obj C) => by
      change (cou η e ((G.map f).toFunctor.obj y)).hom ≫ 𝟙 _ ≫ 𝟙 _ =
        (𝟙 _ ≫ (η.app D).toFunctor.map (invNat η e f y).hom ≫ 𝟙 _ ≫ (nat η f _).hom ≫ 𝟙 _) ≫
          (G.map f).toFunctor.map (cou η e y).hom
      refine aux₃ (K := G.obj D) ?_
      exact (map_invNat η e f y).symm

/-- The isomorphism `1 ≅ ηθ`. -/
noncomputable def ptwUnit : 𝟙 F ≅ η ≫ ptwInv η e :=
  isoMk (fun C => Cat.Hom.isoMk (NatIso.ofComponents (fun x : F.obj C => uni η e x)
    fun {_ _} a => (ptw η e C).unit.naturality a)) fun {C D} f => cat_ext fun (x : F.obj C) => by
      change (uni η e ((F.map f).toFunctor.obj x)).hom ≫
        (𝟙 _ ≫ (ptw η e D).inverse.map (nat η f x).hom ≫ 𝟙 _ ≫ (invNat η e f _).hom ≫ 𝟙 _) =
          (𝟙 _ ≫ 𝟙 _) ≫ (F.map f).toFunctor.map (uni η e x).hom
      refine aux₄ (K := F.obj D) ?_
      refine to_inv_ext η e f _ ?_
      rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, map_invNat,
        cou_naturality, reassoc_of% map_uni η e, reassoc_of% nat_naturality η f,
        ← Functor.map_comp, map_uni, CategoryTheory.Functor.map_id, Category.comp_id]

/-- A strong transformation between pseudofunctors to `Cat` which is pointwise an equivalence of
categories is an equivalence in the bicategory of pseudofunctors. -/
noncomputable def ptwEquivalence : Bicategory.Equivalence F G :=
  .mkOfAdjointifyCounit (ptwUnit η e) (ptwCounit η e)

end Pointwise

end Buffalo.Bicat
