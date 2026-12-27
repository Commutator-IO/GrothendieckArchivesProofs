/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.CategoryTheory.Folder114
public import Mathlib.CategoryTheory.Comma.Arrow
public import Mathlib.CategoryTheory.Adjunction.Comma
public import Mathlib.CategoryTheory.Comma.Over.Basic
import Grothendieck.Attr

/-!
# Folder 157-2, chapter VI: Proposition 2 of p. 100 (`f ∈ W ⟺ f^o ∈ W`)

Issue #414. **Proposition 2** of p. 100 (checked on the facsimile): for `f : X → Y` in `Cat`,
`f ∈ W` iff `f^o : X^o → Y^o` is in `W`. The page derives it from L 4 bis (« n'utilise que
L4 »), referring to an argument of 157-1.

Here `W` is a fundamental localiser (`Folder114.LocalisateurFondamental`, LA–LC), and the proof
goes through the category `Tordu A` of arrows `a → b` of `A`, a morphism `(a → b) → (a' → b')`
being a pair `a' → a`, `b → b'` making the square commute; this category does not occur on the
page. The projections `Tordu A → A` and `Tordu A → A^o` are in `W` (their categories over an
object are `W`-aspherical), and `Tordu f` commutes with both.

* `mem_iff_of_natTrans`: two functors joined by a natural transformation are both in `W` or
  both not (through the arrow category `Arrow B`).
* `mem_of_isLeftAdjoint`, `aspherique_of_initial`.
* `prop2_p100`: `W f ↔ W f.op`.
* `theoremeA_dual`: LC with the categories `c\A` under objects (the page: « L4 bis implique
  l'axiome dual »), and `aspherique_op_iff`.
-/

@[expose] public section

namespace Grothendieck.Folder157

open CategoryTheory Limits Grothendieck.Folder114

universe u

variable {W : ClasseDeFoncteurs.{u}}

section Adjonctions

variable (hW : LocalisateurFondamental W)
include hW

/-- A left adjoint is in `W` (LB and LC). -/
theorem mem_of_isLeftAdjoint {A B : Type u} [Category.{u} A] [Category.{u} B] {F : A ⥤ B}
    {G : B ⥤ A} (adj : F ⊣ G) : W F := by
  refine hW.theoremeA F (𝟭 B) fun b => ?_
  have : HasTerminal (CostructuredArrow (F ⋙ 𝟭 B) b) :=
    (mkTerminalOfRightAdjoint G adj b).hasTerminal
  have : HasTerminal (CostructuredArrow (𝟭 B) b) :=
    (CostructuredArrow.mkIdTerminal (S := 𝟭 B) (Y := b)).hasTerminal
  exact hW.of_comp_right _ (Functor.star _) (hW.final _) (hW.final _)

end Adjonctions

section Fleches

variable (B : Type u) [Category.{u} B]

/-- `b ↦ id_b`, `B → Arrow B`. -/
@[simps]
def versFleches : B ⥤ Arrow B where
  obj b := Arrow.mk (𝟙 b)
  map f := Arrow.homMk f f (by
    change f ≫ 𝟙 _ = 𝟙 _ ≫ f
    rw [Category.comp_id, Category.id_comp])

/-- `Arrow B → B`, the target, is left adjoint to `b ↦ id_b`. -/
def adjBut : Arrow.rightFunc ⊣ versFleches B :=
  Adjunction.mkOfHomEquiv
    { homEquiv x b :=
        { toFun g := Arrow.homMk (x.hom ≫ g) g (by
            change _ ≫ 𝟙 _ = _
            exact Category.comp_id _)
          invFun m := m.right
          left_inv _ := rfl
          right_inv m := by
            have := Arrow.w m
            change m.left ≫ 𝟙 _ = _ at this
            rw [Category.comp_id] at this
            ext
            · exact this.symm
            · rfl }
      homEquiv_naturality_left_symm _ _ := rfl
      homEquiv_naturality_right _ _ := by
        ext
        · exact (Category.assoc _ _ _).symm
        · rfl }

/-- `b ↦ id_b` is left adjoint to the source `Arrow B → B`. -/
def adjSource : versFleches B ⊣ Arrow.leftFunc :=
  Adjunction.mkOfHomEquiv
    { homEquiv b x :=
        { toFun m := m.left
          invFun g := Arrow.homMk g (g ≫ x.hom) (by
            change _ = 𝟙 b ≫ _
            exact (Category.id_comp _).symm)
          left_inv m := by
            have h : m.left ≫ x.hom = m.right :=
              (Arrow.w m).trans (Category.id_comp (X := b) _)
            ext
            · rfl
            · exact h
          right_inv _ := rfl }
      homEquiv_naturality_left_symm f g := Comma.hom_ext _ _ rfl (Category.assoc f g _)
      homEquiv_naturality_right _ _ := rfl }

end Fleches

/-- The functor `A → Arrow B` of a natural transformation `α : F → G`. -/
@[simps]
def flecheDe {A B : Type u} [Category.{u} A] [Category.{u} B] {F G : A ⥤ B} (α : F ⟶ G) :
    A ⥤ Arrow B where
  obj a := Arrow.mk (α.app a)
  map f := Arrow.homMk (F.map f) (G.map f) (α.naturality f)

section Homotopie

variable (hW : LocalisateurFondamental W)
include hW

/-- Two functors joined by a natural transformation are both in `W` or both not. -/
theorem mem_iff_of_natTrans {A B : Type u} [Category.{u} A] [Category.{u} B] {F G : A ⥤ B}
    (α : F ⟶ G) : W F ↔ W G := by
  have hs : W (Arrow.leftFunc (C := B)) :=
    hW.of_comp_left _ _ (mem_of_isLeftAdjoint hW (adjSource B)) (hW.id_mem B)
  have ht : W (Arrow.rightFunc (C := B)) := mem_of_isLeftAdjoint hW (adjBut B)
  have eF : F = flecheDe α ⋙ Arrow.leftFunc := rfl
  have eG : G = flecheDe α ⋙ Arrow.rightFunc := rfl
  constructor
  · intro h
    rw [eF] at h
    rw [eG]
    exact hW.comp_mem _ _ (hW.of_comp_right _ _ hs h) ht
  · intro h
    rw [eG] at h
    rw [eF]
    exact hW.comp_mem _ _ (hW.of_comp_right _ _ ht h) hs

/-- A right adjoint is in `W`. -/
theorem mem_of_isRightAdjoint {A B : Type u} [Category.{u} A] [Category.{u} B] {F : A ⥤ B}
    {G : B ⥤ A} (adj : F ⊣ G) : W G :=
  hW.of_comp_left _ _ (mem_of_isLeftAdjoint hW adj)
    ((mem_iff_of_natTrans hW adj.unit).1 (hW.id_mem A))

end Homotopie

section Contraction

variable (hW : LocalisateurFondamental W)
include hW

/-- A category `C` with an endofunctor `Φ` receiving arrows `id → Φ` and `T → Φ` (`T` an
object) is `W`-aspherical. -/
theorem aspherique_of_contraction {C : Type u} [Category.{u} C] (T : C) (Φ : C ⥤ C)
    (η : 𝟭 C ⟶ Φ) (κ : (Functor.const C).obj T ⟶ Φ) : Aspherique W C := by
  have h1 : W Φ := (mem_iff_of_natTrans hW η).1 (hW.id_mem C)
  have h2 : W (Functor.star C ⋙ (Functor.const (Discrete PUnit.{u + 1})).obj T) :=
    (mem_iff_of_natTrans hW κ).2 h1
  exact hW.retract ((Functor.const (Discrete PUnit.{u + 1})).obj T) (Functor.star C)
    (Functor.punit_ext' _ _) h2

/-- A category with an initial object is `W`-aspherical. -/
theorem aspherique_of_initial (A : Type u) [Category.{u} A] [HasInitial A] :
    Aspherique W A :=
  aspherique_of_contraction hW (⊥_ A) (𝟭 A) (𝟙 _)
    { app _ := initial.to _
      naturality _ _ _ := initial.hom_ext _ _ }

end Contraction

/-! ### Twisted arrows -/

/-- The category of arrows `a → b` of `A`, a morphism `(a → b) → (a' → b')` being a pair
`a' → a`, `b → b'` with the evident square commuting. -/
structure Tordu (A : Type u) [Category.{u} A] where
  /-- The source. -/
  src : A
  /-- The target. -/
  tgt : A
  /-- The arrow. -/
  hom : src ⟶ tgt

namespace Tordu

variable {A : Type u} [Category.{u} A]

/-- Morphisms of `Tordu A`. -/
@[ext]
structure Hom (x y : Tordu A) where
  /-- On the sources, contravariantly. -/
  src : y.src ⟶ x.src
  /-- On the targets. -/
  tgt : x.tgt ⟶ y.tgt
  w : src ≫ x.hom ≫ tgt = y.hom

attribute [reassoc] Hom.w

instance : Category.{u} (Tordu A) where
  Hom := Hom
  id x := ⟨𝟙 _, 𝟙 _, by rw [Category.id_comp, Category.comp_id]⟩
  comp f g := ⟨g.src ≫ f.src, f.tgt ≫ g.tgt, by
    rw [← g.w, ← f.w]
    simp only [Category.assoc]⟩
  id_comp _ := Hom.ext (Category.comp_id _) (Category.id_comp _)
  comp_id _ := Hom.ext (Category.id_comp _) (Category.comp_id _)
  assoc _ _ _ := Hom.ext (Category.assoc _ _ _).symm (Category.assoc _ _ _)

@[ext]
lemma hom_ext {x y : Tordu A} {f g : x ⟶ y} (h₁ : Hom.src f = Hom.src g)
    (h₂ : Hom.tgt f = Hom.tgt g) : f = g :=
  Hom.ext h₁ h₂

@[simp]
lemma id_src (x : Tordu A) : Hom.src (𝟙 x) = 𝟙 x.src := rfl

@[simp]
lemma id_tgt (x : Tordu A) : Hom.tgt (𝟙 x) = 𝟙 x.tgt := rfl

@[simp]
lemma comp_src {x y z : Tordu A} (f : x ⟶ y) (g : y ⟶ z) :
    Hom.src (f ≫ g) = Hom.src g ≫ Hom.src f := rfl

@[simp]
lemma comp_tgt {x y z : Tordu A} (f : x ⟶ y) (g : y ⟶ z) :
    Hom.tgt (f ≫ g) = Hom.tgt f ≫ Hom.tgt g := rfl

variable (A) in
/-- The target, `Tordu A → A`. -/
abbrev cible : Tordu A ⥤ A where
  obj x := x.tgt
  map f := Hom.tgt f

variable (A) in
/-- The source, `Tordu A → A^o`. -/
abbrev source : Tordu A ⥤ Aᵒᵖ where
  obj x := Opposite.op x.src
  map f := (Hom.src f).op

/-- `Tordu f : Tordu X → Tordu Y`. -/
@[simps]
def map {B : Type u} [Category.{u} B] (f : A ⥤ B) : Tordu A ⥤ Tordu B where
  obj x := ⟨f.obj x.src, f.obj x.tgt, f.map x.hom⟩
  map m := ⟨f.map (Hom.src m), f.map (Hom.tgt m), by
    rw [← f.map_comp, ← f.map_comp, Hom.w]⟩

variable (A) in
/-- `Tordu A → Tordu A^o`, `(a → b) ↦ (b → a)` in `A^o`. -/
@[simps]
def versOp : Tordu A ⥤ Tordu Aᵒᵖ where
  obj x := ⟨Opposite.op x.tgt, Opposite.op x.src, x.hom.op⟩
  map m := ⟨(Hom.tgt m).op, (Hom.src m).op, by
    rw [← op_comp, ← op_comp, Category.assoc, Hom.w]⟩

variable (A) in
/-- `Tordu A^o → Tordu A`, inverse to `versOp A`. -/
@[simps]
def deOp : Tordu Aᵒᵖ ⥤ Tordu A where
  obj y := ⟨y.tgt.unop, y.src.unop, y.hom.unop⟩
  map m := ⟨(Hom.tgt m).unop, (Hom.src m).unop, by
    rw [← unop_comp, ← unop_comp, Category.assoc, Hom.w]⟩

end Tordu

namespace Tordu

variable {A : Type u} [Category.{u} A] (c : A)

/-- The object `(c → c, id)` over `c`. -/
abbrev objT : CostructuredArrow (cible A ⋙ 𝟭 A) c :=
  CostructuredArrow.mk (Y := (⟨c, c, 𝟙 c⟩ : Tordu A)) (𝟙 c)

/-- `((a → b), b → c) ↦ ((a → c), id_c)`. -/
def phi : CostructuredArrow (cible A ⋙ 𝟭 A) c ⥤ CostructuredArrow (cible A ⋙ 𝟭 A) c where
  obj x := CostructuredArrow.mk (Y := (⟨x.left.src, c, x.left.hom ≫ x.hom⟩ : Tordu A)) (𝟙 c)
  map {x y} m := CostructuredArrow.homMk
    (⟨Hom.src (x := x.left) (y := y.left) m.left, 𝟙 c, by
      have h : Hom.tgt (x := x.left) (y := y.left) m.left ≫ y.hom = x.hom :=
        CostructuredArrow.w m
      change Hom.src m.left ≫ (x.left.hom ≫ x.hom) ≫ 𝟙 c = y.left.hom ≫ y.hom
      rw [← Hom.w m.left, Category.comp_id, Category.assoc, Category.assoc,
        h]⟩ : Tordu.Hom (⟨x.left.src, c, x.left.hom ≫ x.hom⟩ : Tordu A)
          ⟨y.left.src, c, y.left.hom ≫ y.hom⟩)
    (by
      change 𝟙 c ≫ 𝟙 c = 𝟙 c
      rw [Category.comp_id])
  map_id _ := CostructuredArrow.hom_ext _ _ (Tordu.hom_ext rfl rfl)
  map_comp _ _ := CostructuredArrow.hom_ext _ _ (Tordu.hom_ext rfl (Category.comp_id _).symm)

/-- `id → phi c`. -/
def eta : 𝟭 _ ⟶ phi c where
  app x := CostructuredArrow.homMk
    (⟨𝟙 x.left.src, x.hom, by
      change 𝟙 _ ≫ x.left.hom ≫ x.hom = x.left.hom ≫ x.hom
      rw [Category.id_comp]⟩ : Tordu.Hom x.left (⟨x.left.src, c, x.left.hom ≫ x.hom⟩ : Tordu A))
    (by
      change x.hom ≫ 𝟙 c = x.hom
      rw [Category.comp_id])
  naturality x y m := by
    have h : Hom.tgt (x := x.left) (y := y.left) m.left ≫ y.hom = x.hom := CostructuredArrow.w m
    ext
    · change 𝟙 _ ≫ Hom.src m.left = Hom.src m.left ≫ 𝟙 _
      rw [Category.id_comp, Category.comp_id]
    · change Hom.tgt m.left ≫ y.hom = x.hom ≫ 𝟙 c
      rw [Category.comp_id, h]

/-- `objT c → phi c`. -/
def kappa : (Functor.const _).obj (objT c) ⟶ phi c where
  app x := CostructuredArrow.homMk
    (⟨x.left.hom ≫ x.hom, 𝟙 c, by
      change (x.left.hom ≫ x.hom) ≫ 𝟙 c ≫ 𝟙 c = x.left.hom ≫ x.hom
      rw [Category.id_comp, Category.comp_id]⟩ :
      Tordu.Hom (⟨c, c, 𝟙 c⟩ : Tordu A) (⟨x.left.src, c, x.left.hom ≫ x.hom⟩ : Tordu A))
    (by
      change 𝟙 c ≫ 𝟙 c = 𝟙 c
      rw [Category.comp_id])
  naturality x y m := by
    have h : Hom.tgt (x := x.left) (y := y.left) m.left ≫ y.hom = x.hom := CostructuredArrow.w m
    ext
    · change (y.left.hom ≫ y.hom) ≫ 𝟙 c = Hom.src m.left ≫ x.left.hom ≫ x.hom
      rw [← Hom.w m.left, Category.comp_id, Category.assoc, Category.assoc, h]
    · rfl

end Tordu

section Prop2

open Tordu

variable (hW : LocalisateurFondamental W)
include hW

/-- The categories over an object `c` of `A` for `Tordu A → A` are `W`-aspherical. -/
theorem aspherique_tranche_cible {A : Type u} [Category.{u} A] (c : A) :
    Aspherique W (CostructuredArrow (cible A ⋙ 𝟭 A) c) :=
  aspherique_of_contraction hW (Tordu.objT c) (Tordu.phi c) (Tordu.eta c) (Tordu.kappa c)

/-- `Tordu A → A` is in `W`. -/
theorem cible_mem (A : Type u) [Category.{u} A] : W (cible A) := by
  refine hW.theoremeA (cible A) (𝟭 A) fun c => ?_
  have : HasTerminal (CostructuredArrow (𝟭 A) c) :=
    (CostructuredArrow.mkIdTerminal (S := 𝟭 A) (Y := c)).hasTerminal
  exact hW.of_comp_right _ (Functor.star _) (hW.final _) (aspherique_tranche_cible hW c)

/-- `Tordu A → A^o` is in `W`. -/
theorem source_mem (A : Type u) [Category.{u} A] : W (source A) := by
  have e : versOp A ⋙ deOp A = 𝟭 _ := rfl
  have e' : deOp A ⋙ versOp A = 𝟭 _ := rfl
  have h : W (versOp A) := hW.retract (deOp A) (versOp A) e' (e ▸ hW.id_mem _)
  have es : source A = versOp A ⋙ cible Aᵒᵖ := rfl
  rw [es]
  exact hW.comp_mem _ _ h (cible_mem hW _)

/-- **Proposition 2** of p. 100: `f ∈ W ⟺ f^o ∈ W`, for `W` fundamental. -/
@[montpellier "157-2, 100"]
theorem prop2_p100 {X Y : Type u} [Category.{u} X] [Category.{u} Y] (f : X ⥤ Y) :
    W f ↔ W f.op := by
  have hc : cible X ⋙ f = Tordu.map f ⋙ cible Y := rfl
  have hs : source X ⋙ f.op = Tordu.map f ⋙ source Y := rfl
  have key : W f ↔ W (Tordu.map f) := by
    constructor
    · intro h
      have := hW.comp_mem _ _ (cible_mem hW X) h
      rw [hc] at this
      exact hW.of_comp_right _ _ (cible_mem hW Y) this
    · intro h
      have := hW.comp_mem _ _ h (cible_mem hW Y)
      rw [← hc] at this
      exact hW.of_comp_left _ _ (cible_mem hW X) this
  have key' : W f.op ↔ W (Tordu.map f) := by
    constructor
    · intro h
      have := hW.comp_mem _ _ (source_mem hW X) h
      rw [hs] at this
      exact hW.of_comp_right _ _ (source_mem hW Y) this
    · intro h
      have := hW.comp_mem _ _ h (source_mem hW Y)
      rw [← hs] at this
      exact hW.of_comp_left _ _ (source_mem hW X) this
  exact key.trans key'.symm

end Prop2

section Dual

variable (hW : LocalisateurFondamental W)
include hW

/-- The dual of LC (theorem A over a base, with the categories under objects): for
`v : A → B` over `w : B → C`, if every `c\A → c\B` is in `W`, then `v` is. -/
theorem theoremeA_dual {A B C : Type u} [Category.{u} A] [Category.{u} B] [Category.{u} C]
    (v : A ⥤ B) (w : B ⥤ C) (h : ∀ c : C, W (StructuredArrow.pre c v w)) : W v := by
  refine (prop2_p100 hW v).2 (hW.theoremeA v.op w.op fun c' => ?_)
  have e1 : W (StructuredArrow.toCostructuredArrow (v ⋙ w) c'.unop) :=
    mem_of_isLeftAdjoint hW (structuredArrowOpEquivalence (v ⋙ w) c'.unop).toAdjunction
  have e2 : W (StructuredArrow.toCostructuredArrow w c'.unop) :=
    mem_of_isLeftAdjoint hW (structuredArrowOpEquivalence w c'.unop).toAdjunction
  have sq : (StructuredArrow.pre c'.unop v w).op ⋙ StructuredArrow.toCostructuredArrow w c'.unop =
      StructuredArrow.toCostructuredArrow (v ⋙ w) c'.unop ⋙
        CostructuredArrow.pre v.op w.op c' := rfl
  have h1 := hW.comp_mem _ _ ((prop2_p100 hW _).1 (h c'.unop)) e2
  rw [sq] at h1
  exact hW.of_comp_left _ _ e1 h1

/-- The category `(Discrete PUnit)^o` is `W`-aspherical. -/
theorem aspherique_punit_op : Aspherique W (Discrete PUnit.{u + 1})ᵒᵖ :=
  aspherique_of_contraction hW (Opposite.op ⟨⟨⟩⟩) (𝟭 _) (𝟙 _)
    { app X := Quiver.Hom.op (⟨Subsingleton.elim _ _⟩ : X.unop ⟶ ⟨⟨⟩⟩)
      naturality _ _ _ := Quiver.Hom.unop_inj (Subsingleton.elim _ _) }

/-- `A` is `W`-aspherical iff `A^o` is. -/
theorem aspherique_op_iff (A : Type u) [Category.{u} A] :
    Aspherique W A ↔ Aspherique W Aᵒᵖ := by
  have e : Functor.star Aᵒᵖ = (Functor.star A).op ⋙ Functor.star _ := Functor.punit_ext' _ _
  unfold Aspherique
  rw [prop2_p100 hW, e]
  exact ⟨fun h => hW.comp_mem _ _ h (aspherique_punit_op hW),
    fun h => hW.of_comp_right _ _ (aspherique_punit_op hW) h⟩

end Dual

end Grothendieck.Folder157
