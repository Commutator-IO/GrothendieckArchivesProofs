/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.BicategoryLimits
public import Buffalo.CategoryTheory.ToposTheories
import Grothendieck.Attr

/-!
# Buffalo, topos theory: 2-limits in `Cat_D`, categories of constructions

## Main results

* `TwoLimit`, `twoLimitEquiv`: the 2-limit of a pseudofunctor to `Cat`, as a category of cartesian
  sections, and its universal property;
* `twoLimit_inCatDEta`, `isDFunctor_twoLimit_iff`: `Cat_D` has the 2-limits, computed in `Cat`;
* `construction_inCatDEta`: the category of the constructions on a theory is in `Cat_D`;
* `realisationFunctor`: the canonical functor `T(C) → Hom_D(R_T, C)`.

## References

* the Buffalo lectures on topos theory (1973), video `PqCQM3Pcl6Q`, 7:02:13–7:54:27
-/

@[expose] public section

universe w v u

open CategoryTheory Limits Bicategory Pseudofunctor StrongTrans

namespace Buffalo.Topos.Theories

open Buffalo.Topos.Part04 Buffalo.Bicat

/-! ## Strong transformations with values in `Cat_D` -/

section General

variable {B : Type u} [Bicategory.{w, v} B] {F G : B ⥤ᵖ Cat.{w, v}}

/-- A morphism of strong transformations is invertible if its components are. -/
lemma isIso_of_modApp {η θ : F ⟶ G} (Γ : η ⟶ θ) (h : ∀ C x, IsIso (modApp Γ C x)) : IsIso Γ :=
  ⟨⟨{ app := fun C => NatTrans.toCatHom₂
        { app := fun x : F.obj C => @inv _ _ _ _ (modApp Γ C x) (h C x)
          naturality := fun x y a => by
            have := h C x
            have := h C y
            rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp]
            exact (modApp_naturality Γ C a).symm }
      naturality := fun {C D} f => cat_ext fun (x : F.obj C) => by
        have := h C x
        have := h D ((F.map f).toFunctor.obj x)
        change inv (modApp Γ D _) ≫ (nat η f x).hom =
          (nat θ f x).hom ≫ (G.map f).toFunctor.map (inv (modApp Γ C x))
        rw [IsIso.inv_comp_eq, ← Category.assoc, modApp_nat, Category.assoc, ← Functor.map_comp,
          IsIso.hom_inv_id, CategoryTheory.Functor.map_id, Category.comp_id] }⟩,
    mod_ext fun C x => @IsIso.hom_inv_id _ _ _ _ (modApp Γ C x) (h C x),
    mod_ext fun C x => @IsIso.inv_hom_id _ _ _ _ (modApp Γ C x) (h C x)⟩

variable (D : DSpec)

section

variable (hD : ∀ C, HasD D (G.obj C))
  (hG : ∀ {C C' : B} (f : C ⟶ C'), IsDFunctor D (G.map f).toFunctor)

include hD hG

lemma hasD_strongTrans : HasD D (F ⟶ G) := by
  constructor
  · intro i
    have := fun C => (hD C).1 i
    have := fun {C C' : B} (f : C ⟶ C') => (hG f).1 i
    exact hasLimitsOfShape F G _
  · intro i
    have := fun C => (hD C).2 i
    have := fun {C C' : B} (f : C ⟶ C') => (hG f).2 i
    exact hasColimitsOfShape F G _

lemma isDFunctor_evalAt (C : B) (x : F.obj C) : IsDFunctor D (evalAt F G C x) := by
  constructor
  · intro i
    have := fun C => (hD C).1 i
    have := fun {C C' : B} (f : C ⟶ C') => (hG f).1 i
    exact preservesLimitsOfShape_evalAt F G _ C x
  · intro i
    have := fun C => (hD C).2 i
    have := fun {C C' : B} (f : C ⟶ C') => (hG f).2 i
    exact preservesColimitsOfShape_evalAt F G _ C x

/-- A functor to the category of the strong transformations `F ⟶ G` commutes with the `D`-limits
and `D`-colimits if and only if its evaluations do. -/
lemma isDFunctor_iff_evalAt {X : Type*} [Category* X] (Φ : X ⥤ (F ⟶ G)) :
    IsDFunctor D Φ ↔ ∀ C x, IsDFunctor D (Φ ⋙ evalAt F G C x) := by
  refine ⟨fun h C x => h.comp D (isDFunctor_evalAt D hD hG C x),
    fun h => ⟨fun i => ?_, fun i => ?_⟩⟩
  · have h1 := (hasD_strongTrans (F := F) D hD hG).1 i
    refine ⟨fun {K} => ⟨fun {c} hc => ⟨?_⟩⟩⟩
    let l := (limit.isLimit (K ⋙ Φ)).lift (Φ.mapCone c)
    have h2 : IsIso l := isIso_of_modApp _ fun C x => by
      have := (isDFunctor_evalAt (F := F) D hD hG C x).1 i
      have := (h C x).1 i
      let t : (evalAt F G C x).mapCone (Φ.mapCone c) ⟶
          (evalAt F G C x).mapCone (limit.cone (K ⋙ Φ)) :=
        ⟨(evalAt F G C x).map l, fun j => ((evalAt F G C x).map_comp _ _).symm.trans
          (congrArg (evalAt F G C x).map ((limit.isLimit (K ⋙ Φ)).fac _ j))⟩
      have h3 : IsIso t := IsLimit.hom_isIso (isLimitOfPreserves (Φ ⋙ evalAt F G C x) hc)
        (isLimitOfPreserves (evalAt F G C x) (limit.isLimit (K ⋙ Φ))) t
      exact (Cone.forget _).map_isIso t
    exact @IsLimit.ofPointIso _ _ _ _ _ _ _ (limit.isLimit (K ⋙ Φ)) h2
  · have h1 := (hasD_strongTrans (F := F) D hD hG).2 i
    refine ⟨fun {K} => ⟨fun {c} hc => ⟨?_⟩⟩⟩
    let l := (colimit.isColimit (K ⋙ Φ)).desc (Φ.mapCocone c)
    have h2 : IsIso l := isIso_of_modApp _ fun C x => by
      have := (isDFunctor_evalAt (F := F) D hD hG C x).2 i
      have := (h C x).2 i
      let t : (evalAt F G C x).mapCocone (colimit.cocone (K ⋙ Φ)) ⟶
          (evalAt F G C x).mapCocone (Φ.mapCocone c) :=
        ⟨(evalAt F G C x).map l, fun j => ((evalAt F G C x).map_comp _ _).symm.trans
          (congrArg (evalAt F G C x).map ((colimit.isColimit (K ⋙ Φ)).fac _ j))⟩
      have h3 : IsIso t := IsColimit.hom_isIso
        (isColimitOfPreserves (evalAt F G C x) (colimit.isColimit (K ⋙ Φ)))
        (isColimitOfPreserves (Φ ⋙ evalAt F G C x) hc) t
      exact (Cocone.forget _).map_isIso t
    exact @IsColimit.ofPointIso _ _ _ _ _ _ _ (colimit.isColimit (K ⋙ Φ)) h2

end

/-- If the categories `G(C)` belong to `Cat_{D,η}` and the functors `G(f)` are `D`-functors, the
category of the strong transformations `F ⟶ G` belongs to `Cat_{D,η}`. -/
theorem inCatDEta_strongTrans {E : Set ExactnessProperty} (hD : ∀ C, InCatDEta D E (G.obj C))
    (hG : ∀ {C C' : B} (f : C ⟶ C'), IsDFunctor D (G.map f).toFunctor) :
    InCatDEta D E (F ⟶ G) :=
  ⟨hasD_strongTrans D (fun C => (hD C).1) hG, fun e he φ hφ _ _ s hs => isIso_of_modApp _ fun C x =>
    (hD C).2 e he (φ ⋙ evalAt F G C x)
      (hφ.comp D (isDFunctor_evalAt D (fun C => (hD C).1) hG C x)) s hs⟩

end General

/-! ## 2-limits -/

section TwoLimit

variable {I : Type u} [Bicategory.{v, v} I]

variable (I) in
/-- The constant pseudofunctor. -/
def constCat (X : Cat.{v, v}) : I ⥤ᵖ Cat.{v, v} where
  obj _ := X
  map _ := (𝟭 X).toCatHom
  map₂ _ := 𝟙 _
  mapId _ := Iso.refl _
  mapComp _ _ := Iso.refl _
  map₂_whisker_left _ _ _ _ := cat_ext fun _ => aux₁ (𝟙 _)
  map₂_whisker_right _ _ := cat_ext fun _ => aux₁ (𝟙 _)
  map₂_associator _ _ _ := cat_ext fun _ => aux₂ (𝟭 X)
  map₂_left_unitor _ := cat_ext fun _ => aux₃ (𝟭 X)
  map₂_right_unitor _ := cat_ext fun _ => aux₁ (𝟙 _)

/-- The final category. -/
abbrev ptCat : Cat.{v, v} := Cat.of (Discrete PUnit.{v + 1})

/-- PqCQM3Pcl6Q-25570 (7:06:10) [def] The 2-inverse limit of a pseudofunctor `F : I → Cat`: the
category of the cartesian sections of `F`, that is of the families of objects `x_i` of `F(i)` with
isomorphisms `x_j ≅ F(f)(x_i)` for `f : i → j`, compatible with the composition: these are the
strong transformations from the constant pseudofunctor with value the final category to `F`. -/
@[buffalo "PqCQM3Pcl6Q-25570"]
abbrev TwoLimit (F : I ⥤ᵖ Cat.{v, v}) : Type _ := constCat I ptCat ⟶ F

variable (F : I ⥤ᵖ Cat.{v, v})

/-- The `i`-th projection of the 2-limit. -/
abbrev TwoLimit.proj (i : I) : TwoLimit F ⥤ F.obj i := evalAt (constCat I ptCat) F i ⟨PUnit.unit⟩

/-- The isomorphism `x_j ≅ F(f)(x_i)`. -/
def TwoLimit.trans (x : TwoLimit F) {i j : I} (f : i ⟶ j) :
    (TwoLimit.proj F j).obj x ≅ (F.map f).toFunctor.obj ((TwoLimit.proj F i).obj x) :=
  nat x f ⟨PUnit.unit⟩

section Universal

section Aux

variable {K : Type*} [Category* K] {a b c : K}

lemma aux₄ {p p' : a ⟶ a} (h : p = 𝟙 _) (h' : p' = 𝟙 _) : p = p' ≫ 𝟙 _ ≫ 𝟙 _ := by simp [h, h']

lemma aux₅ {p p' : a ⟶ a} {q : a ⟶ b} {r : b ⟶ c} (h : p = 𝟙 _) (h' : p' = 𝟙 _) :
    p ≫ q ≫ r = p' ≫ 𝟙 _ ≫ q ≫ 𝟙 _ ≫ r ≫ 𝟙 _ := by simp [h, h']

lemma aux₆ {p : a ⟶ a} {q : a ⟶ b} {r : b ⟶ b} (h : p = 𝟙 _) (h' : r = 𝟙 _) :
    p ≫ q = q ≫ r := by simp [h, h']

end Aux

variable {F} {X : Cat.{v, v}}

/-- The strong transformation associated with a functor to the 2-limit. -/
def ofFunctor (Φ : X ⥤ TwoLimit F) : constCat I X ⟶ F where
  app i := (Φ ⋙ TwoLimit.proj F i).toCatHom
  naturality {i j} f := Cat.Hom.isoMk (NatIso.ofComponents
    (fun x : X => TwoLimit.trans F (Φ.obj x) f) fun {_ _} a => modApp_nat (Φ.map a) f _)
  naturality_naturality {i j f g} α := cat_ext fun (x : X) => by
    refine Eq.trans ?_ (nat_map₂ (Φ.obj x) α ⟨PUnit.unit⟩)
    exact congrArg (· ≫ _) (((Φ ⋙ TwoLimit.proj F j).map_id x).trans
      (((Φ.obj x).app j).toFunctor.map_id _).symm)
  naturality_id i := cat_ext fun (x : X) => by
    refine (nat_id (Φ.obj x) i ⟨PUnit.unit⟩).trans ?_
    exact aux₄ (((Φ.obj x).app i).toFunctor.map_id _) ((Φ ⋙ TwoLimit.proj F i).map_id x)
  naturality_comp {_ _ k} f g := cat_ext fun (x : X) => by
    refine (nat_comp (Φ.obj x) f g ⟨PUnit.unit⟩).trans ?_
    exact aux₅ (((Φ.obj x).app k).toFunctor.map_id _) ((Φ ⋙ TwoLimit.proj F k).map_id x)

/-- The cartesian section `(η_i(x))`. -/
def section_ (η : constCat I X ⟶ F) (x : X) : TwoLimit F where
  app i := ((Functor.const _).obj ((η.app i).toFunctor.obj x)).toCatHom
  naturality {i j} f := Cat.Hom.isoMk (NatIso.ofComponents (fun _ => nat η f x)
    fun _ => aux₆ rfl ((F.map f).toFunctor.map_id _))
  naturality_naturality {i j f g} α := cat_ext fun y => by
    refine Eq.trans ?_ (nat_map₂ η α x)
    exact congrArg (· ≫ _) ((η.app j).toFunctor.map_id x).symm
  naturality_id i := cat_ext fun y => by
    refine (nat_id η i x).trans ?_
    exact aux₄ ((η.app i).toFunctor.map_id x) rfl
  naturality_comp {_ _ k} f g := cat_ext fun y => by
    refine (nat_comp η f g x).trans ?_
    exact aux₅ ((η.app k).toFunctor.map_id x) rfl

/-- A morphism of cartesian sections, given by its components. -/
def sectionHom {η θ : constCat I X ⟶ F} {x y : X}
    (p : ∀ i, (η.app i).toFunctor.obj x ⟶ (θ.app i).toFunctor.obj y)
    (hp : ∀ {i j : I} (f : i ⟶ j),
      p j ≫ (nat θ f y).hom = (nat η f x).hom ≫ (F.map f).toFunctor.map (p i)) :
    section_ η x ⟶ section_ θ y where
  as :=
    { app := fun i => NatTrans.toCatHom₂
        { app := fun _ => p i
          naturality := fun _ _ _ => (Category.id_comp _).trans (Category.comp_id _).symm }
      naturality := fun f => cat_ext fun _ => hp f }

/-- The functor to the 2-limit associated with a strong transformation. -/
def toFunctor (η : constCat I X ⟶ F) : X ⥤ TwoLimit F where
  obj := section_ η
  map a := sectionHom (fun i => (η.app i).toFunctor.map a) fun f => nat_naturality η f a
  map_id x := mod_ext fun i _ => (η.app i).toFunctor.map_id x
  map_comp a b := mod_ext fun i _ => (η.app i).toFunctor.map_comp a b

variable (F X) in
/-- PqCQM3Pcl6Q-25570 (7:06:10) [def] The universal property of the 2-limit: the functors from `X`
to the 2-limit of `F` correspond to the strong transformations from the constant pseudofunctor with
value `X` to `F`. -/
@[buffalo "PqCQM3Pcl6Q-25570"]
def twoLimitEquiv : CategoryTheory.Equivalence (X ⥤ TwoLimit F) (constCat I X ⟶ F) :=
  CategoryTheory.Equivalence.mk
    { obj := ofFunctor
      map := fun {Φ Ψ} t => ⟨{ app := fun i => NatTrans.toCatHom₂ (Functor.whiskerRight t _)
                               naturality := fun f => cat_ext fun x => modApp_nat (t.app x) f _ }⟩
      map_id := fun Φ => mod_ext fun i x => rfl
      map_comp := fun a b => mod_ext fun i x => rfl }
    { obj := toFunctor
      map := fun {η θ} Γ =>
        { app := fun x => sectionHom (fun i => modApp Γ i x) fun f => modApp_nat Γ f x
          naturality := fun x y a => mod_ext fun i _ => modApp_naturality Γ i a }
      map_id := fun Φ => NatTrans.ext (funext fun x => mod_ext fun i _ => rfl)
      map_comp := fun a b => NatTrans.ext (funext fun x => mod_ext fun i _ => rfl) }
    (NatIso.ofComponents (fun Φ => NatIso.ofComponents (fun x =>
        isoMk (fun i => Cat.Hom.isoMk (NatIso.ofComponents (fun _ => Iso.refl _)
          fun {a b} k => by
            obtain ⟨⟨⟩⟩ := a
            obtain ⟨⟨⟩⟩ := b
            obtain rfl : k = 𝟙 _ := rfl
            exact aux₆ (((Φ.obj x).app i).toFunctor.map_id ⟨PUnit.unit⟩) rfl))
          fun {_ _} f => cat_ext fun _ => aux₆ rfl ((F.map f).toFunctor.map_id _))
        fun {_ _} a => mod_ext fun _ _ => (Category.comp_id _).trans (Category.id_comp _).symm)
      fun {_ _} t => NatTrans.ext (funext fun _ => mod_ext fun _ _ =>
        (Category.comp_id _).trans (Category.id_comp _).symm))
    (NatIso.ofComponents (fun η => isoMk (fun i => Cat.Hom.isoMk
      (NatIso.ofComponents (fun _ => Iso.refl _)
        fun _ => (Category.comp_id _).trans (Category.id_comp _).symm))
        fun {_ _} f => cat_ext fun _ => aux₆ rfl ((F.map f).toFunctor.map_id _))
      fun {_ _} Γ => mod_ext fun _ _ => (Category.comp_id _).trans (Category.id_comp _).symm)

end Universal

/-- PqCQM3Pcl6Q-25333 (7:02:13) [prop] If the categories `F(i)` are in `Cat_{D,η}` and the
functors `F(f)` are `D`-functors, the 2-limit of `F` in `Cat` is in `Cat_{D,η}`: its limits of type
`D'`, its colimits of type `D''` and its exactness properties are checked componentwise. -/
@[buffalo "PqCQM3Pcl6Q-25333"]
theorem twoLimit_inCatDEta (D : DSpec) (E : Set ExactnessProperty)
    (hD : ∀ i, InCatDEta D E (F.obj i))
    (hF : ∀ {i j : I} (f : i ⟶ j), IsDFunctor D (F.map f).toFunctor) :
    InCatDEta D E (TwoLimit F) ∧ ∀ i, IsDFunctor D (TwoLimit.proj F i) :=
  ⟨inCatDEta_strongTrans D hD hF, fun i => isDFunctor_evalAt D (fun C => (hD C).1) hF i _⟩

/-- PqCQM3Pcl6Q-25333 (7:02:13) [prop] ... and it is the 2-limit in `Cat_{D,η}`: a functor to the
2-limit is a `D`-functor if and only if its components are. -/
@[buffalo "PqCQM3Pcl6Q-25333"]
theorem isDFunctor_twoLimit_iff (D : DSpec) (hD : ∀ i, HasD D (F.obj i))
    (hF : ∀ {i j : I} (f : i ⟶ j), IsDFunctor D (F.map f).toFunctor) {X : Type*} [Category* X]
    (Φ : X ⥤ TwoLimit F) : IsDFunctor D Φ ↔ ∀ i, IsDFunctor D (Φ ⋙ TwoLimit.proj F i) :=
  (isDFunctor_iff_evalAt D hD hF Φ).trans (forall_congr' fun _ => ⟨fun h => h _, fun h _ => h⟩)

end TwoLimit

/-! ## The category of the constructions -/

section Constructions

variable {D : DSpec} {η : Set ExactnessProperty} (T : Theory.{w} D η)

/-- PqCQM3Pcl6Q-28164 (7:49:24) [prop] The category of the constructions on any theory `T` has the
limits of type `D'` and the colimits of type `D''` and satisfies the exactness properties of `η`.
(It is in `Cat_{D,η}` up to the size of the set of its objects.) -/
@[buffalo "PqCQM3Pcl6Q-28164"]
theorem construction_inCatDEta : InCatDEta D η (Construction T) :=
  inCatDEta_strongTrans D (G := tau D η) (fun C => C.has) fun f => f.property

/-- PqCQM3Pcl6Q-28164 (7:49:24) [prop] ... these limits and colimits are computed objectwise: for
`x` a realisation of `T` in `C`, the functor `c ↦ c(x)` commutes with them. -/
@[buffalo "PqCQM3Pcl6Q-28164"]
theorem isDFunctor_evalConstruction (C : CatD.{w} D η) (x : T.obj C) :
    IsDFunctor D (evalAt T (tau D η) C x) :=
  isDFunctor_evalAt D (G := tau D η) (fun C => C.has.1) (fun f => f.property) C x

/-- PqCQM3Pcl6Q-28467 (7:54:27) [prop] The canonical functor `T(C) → Hom_D(R_T, C)`, for `R_T` the
category of the constructions on `T`: a realisation `x` is sent to `c ↦ c(x)`. -/
@[buffalo "PqCQM3Pcl6Q-28467"]
def realisationFunctor (C : CatD.{w} D η) : T.obj C ⥤
    ObjectProperty.FullSubcategory fun Φ : Construction T ⥤ C.carrier => IsDFunctor D Φ where
  obj x := ⟨evalAt T (tau D η) C x, isDFunctor_evalConstruction T C x⟩
  map a := ObjectProperty.homMk
    { app := fun c => (c.app C).toFunctor.map a
      naturality := fun _ _ Γ => (modApp_naturality Γ C a).symm }
  map_id x := ObjectProperty.hom_ext _ (NatTrans.ext (funext fun c => (c.app C).toFunctor.map_id x))
  map_comp a b := ObjectProperty.hom_ext _
    (NatTrans.ext (funext fun c => (c.app C).toFunctor.map_comp a b))

/-- PqCQM3Pcl6Q-28467 (7:54:27) [prop] The functor `T(C) → Hom_D(R_T, C)` is natural in `C`. -/
@[buffalo "PqCQM3Pcl6Q-28467"]
def realisationNat {C C' : CatD.{w} D η} (f : C ⟶ C') :
    (T.map f).toFunctor ⋙ realisationFunctor T C' ⋙ ObjectProperty.ι _ ≅
      realisationFunctor T C ⋙ ObjectProperty.ι _ ⋙ (Functor.whiskeringRight _ _ _).obj f.obj :=
  NatIso.ofComponents (fun x => NatIso.ofComponents (fun c => nat c f x)
    fun Γ => modApp_nat Γ f x) fun a => NatTrans.ext (funext fun c => nat_naturality c f a)

end Constructions

/-! ## 2-fibre products in a bicategory -/

section TwoPullback

variable {B : Type u} [Bicategory.{w, v} B] {X Y S : B} (f : X ⟶ S) (g : Y ⟶ S)

/-- An object `P` with morphisms to `X` and `Y` and an isomorphism between the composites to
`S`. -/
structure TwoSquare where
  /-- The object. -/
  pt : B
  /-- The morphism to `X`. -/
  fst : pt ⟶ X
  /-- The morphism to `Y`. -/
  snd : pt ⟶ Y
  /-- The isomorphism between the composites. -/
  iso : fst ≫ f ≅ snd ≫ g

variable {f g}

/-- The functor from `Hom(Z, P)` to `Hom(Z, X) ×²_{Hom(Z, S)} Hom(Z, Y)`. -/
def TwoSquare.compare (c : TwoSquare f g) (Z : B) :
    (Z ⟶ c.pt) ⥤ CategoricalPullback (postcomp Z f) (postcomp Z g) where
  obj h := ⟨h ≫ c.fst, h ≫ c.snd, α_ _ _ _ ≪≫ whiskerLeftIso h c.iso ≪≫ (α_ _ _ _).symm⟩
  map {h k} a := ⟨a ▷ c.fst, a ▷ c.snd, by
    change a ▷ c.fst ▷ f ≫ (α_ _ _ _).hom ≫ k ◁ c.iso.hom ≫ (α_ _ _ _).inv =
      ((α_ _ _ _).hom ≫ h ◁ c.iso.hom ≫ (α_ _ _ _).inv) ≫ a ▷ c.snd ▷ g
    rw [associator_naturality_left_assoc, ← whisker_exchange_assoc, associator_inv_naturality_left]
    simp only [Category.assoc]⟩

/-- PqCQM3Pcl6Q-21430 (5:57:10) [def] In a bicategory, the 2-fibre product of `X` and `Y` over `S`:
an object `P` with morphisms to `X` and `Y` and an isomorphism of the composites to `S`, such that
the functor `Hom(Z, P) → Hom(Z, X) ×²_{Hom(Z, S)} Hom(Z, Y)` is an equivalence for every `Z`. -/
@[buffalo "PqCQM3Pcl6Q-21430"]
def TwoSquare.IsTwoPullback (c : TwoSquare f g) : Prop := ∀ Z, (c.compare Z).IsEquivalence

/-- The square of `c` as an object of the 2-fibre product of the categories of morphisms. -/
def TwoSquare.toObj (c : TwoSquare f g) :
    CategoricalPullback (postcomp c.pt f) (postcomp c.pt g) := ⟨c.fst, c.snd, c.iso⟩

/-- A 1-morphism `u` from `c` to `c'`, compatible with the squares by an isomorphism. -/
abbrev TwoSquare.Compat (c c' : TwoSquare f g) (u : c.pt ⟶ c'.pt) :=
  (c'.compare c.pt).obj u ≅ c.toObj

lemma compat_aux {P P' P'' : B} {u : P ⟶ P'} {v : P' ⟶ P''} {p : P ⟶ X} {p' : P' ⟶ X}
    {p'' : P'' ⟶ X} {q : P ⟶ Y} {q' : P' ⟶ Y} {q'' : P'' ⟶ Y} {i : p ≫ f ⟶ q ≫ g}
    {i' : p' ≫ f ⟶ q' ≫ g} {i'' : p'' ≫ f ⟶ q'' ≫ g} {a₁ : u ≫ p' ⟶ p} {a₂ : u ≫ q' ⟶ q}
    {b₁ : v ≫ p'' ⟶ p'} {b₂ : v ≫ q'' ⟶ q'}
    (ha : a₁ ▷ f ≫ i = ((α_ _ _ _).hom ≫ u ◁ i' ≫ (α_ _ _ _).inv) ≫ a₂ ▷ g)
    (hb : b₁ ▷ f ≫ i' = ((α_ _ _ _).hom ≫ v ◁ i'' ≫ (α_ _ _ _).inv) ≫ b₂ ▷ g) :
    ((α_ _ _ _).hom ≫ u ◁ b₁ ≫ a₁) ▷ f ≫ i =
      ((α_ _ _ _).hom ≫ (u ≫ v) ◁ i'' ≫ (α_ _ _ _).inv) ≫
        ((α_ _ _ _).hom ≫ u ◁ b₂ ≫ a₂) ▷ g := by
  simp only [comp_whiskerRight, Category.assoc] at ha hb ⊢
  rw [ha, whisker_assoc_assoc, Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc, hb]
  simp

/-- The composition of the compatible 1-morphisms. -/
def TwoSquare.Compat.comp {c c' c'' : TwoSquare f g} {u : c.pt ⟶ c'.pt} {v : c'.pt ⟶ c''.pt}
    (a : c.Compat c' u) (b : c'.Compat c'' v) : c.Compat c'' (u ≫ v) :=
  CategoricalPullback.mkIso
    (α_ _ _ _ ≪≫ whiskerLeftIso u ((CategoricalPullback.π₁ _ _).mapIso b) ≪≫
      (CategoricalPullback.π₁ _ _).mapIso a)
    (α_ _ _ _ ≪≫ whiskerLeftIso u ((CategoricalPullback.π₂ _ _).mapIso b) ≪≫
      (CategoricalPullback.π₂ _ _).mapIso a) (compat_aux a.hom.w b.hom.w)

/-- The identity is compatible. -/
def TwoSquare.Compat.id (c : TwoSquare f g) : c.Compat c (𝟙 _) :=
  CategoricalPullback.mkIso (λ_ _) (λ_ _) (by
    change (λ_ _).hom ▷ f ≫ c.iso.hom =
      ((α_ _ _ _).hom ≫ 𝟙 _ ◁ c.iso.hom ≫ (α_ _ _ _).inv) ≫ (λ_ _).hom ▷ g
    simp)

/-- PqCQM3Pcl6Q-21430 (5:57:10) [def] The 2-fibre product is determined up to equivalence: between
two 2-fibre products there is an equivalence compatible with the projections and with the
isomorphisms of the composites to `S`. -/
@[buffalo "PqCQM3Pcl6Q-21430"]
theorem TwoSquare.exists_equivalence {c c' : TwoSquare f g} (h : c.IsTwoPullback)
    (h' : c'.IsTwoPullback) :
    ∃ e : Bicategory.Equivalence c.pt c'.pt, Nonempty (c.Compat c' e.hom) := by
  have := h' c.pt
  have := h c'.pt
  have := h c.pt
  have := h' c'.pt
  let u := (c'.compare c.pt).objPreimage c.toObj
  let a : c.Compat c' u := (c'.compare c.pt).objObjPreimageIso c.toObj
  let v := (c.compare c'.pt).objPreimage c'.toObj
  let b : c'.Compat c v := (c.compare c'.pt).objObjPreimageIso c'.toObj
  exact ⟨.mkOfAdjointifyCounit
    ((c.compare c.pt).preimageIso (TwoSquare.Compat.id c ≪≫ (a.comp b).symm))
    ((c'.compare c'.pt).preimageIso ((b.comp a) ≪≫ (TwoSquare.Compat.id c').symm)), ⟨a⟩⟩

/-- PqCQM3Pcl6Q-21430 (5:57:10) [def] ... and this equivalence is unique up to a unique
isomorphism. -/
@[buffalo "PqCQM3Pcl6Q-21430"]
theorem TwoSquare.existsUnique_iso {c c' : TwoSquare f g} (h' : c'.IsTwoPullback)
    {u v : c.pt ⟶ c'.pt} (a : c.Compat c' u) (b : c.Compat c' v) :
    ∃! e : u ≅ v, (c'.compare c.pt).mapIso e ≪≫ b = a := by
  have := h' c.pt
  refine ⟨(c'.compare c.pt).preimageIso (a ≪≫ b.symm), ?_, fun e he => ?_⟩
  · ext1; simp
  · refine Iso.ext ((c'.compare c.pt).map_injective ?_)
    have h1 := congrArg Iso.hom he
    simp only [Iso.trans_hom, Functor.mapIso_hom] at h1
    simp [← h1]

end TwoPullback

/-! ## The naive fibre product of categories -/

section Naive

variable {X S Y : Type*} [Category* X] [Category* S] [Category* Y] (f : X ⥤ S) (g : Y ⥤ S)

/-- The pairs `(x, y)` with `f(x) = g(y)`. -/
@[ext]
structure NaivePullback where
  /-- The object of `X`. -/
  fst : X
  /-- The object of `Y`. -/
  snd : Y
  /-- The equality in `S`. -/
  eq : f.obj fst = g.obj snd

/-- The morphisms of the naive fibre product: the pairs `(a, b)` with `f(a) = g(b)`, up to the
equalities of the sources and of the targets. -/
@[ext]
structure NaivePullback.Hom (p q : NaivePullback f g) where
  /-- The morphism of `X`. -/
  fst : p.fst ⟶ q.fst
  /-- The morphism of `Y`. -/
  snd : p.snd ⟶ q.snd
  /-- The equality in `S`. -/
  eq : f.map fst ≫ eqToHom q.eq = eqToHom p.eq ≫ g.map snd

/-- The naive fibre product of categories. -/
instance : Category (NaivePullback f g) where
  Hom := NaivePullback.Hom f g
  id p := ⟨𝟙 _, 𝟙 _, by simp⟩
  comp a b := ⟨a.fst ≫ b.fst, a.snd ≫ b.snd, by simp [b.eq, reassoc_of% a.eq]⟩

/-- The functor from the naive fibre product to the 2-fibre product. -/
def naiveToTwo : NaivePullback f g ⥤ CategoricalPullback f g where
  obj p := ⟨p.fst, p.snd, eqToIso p.eq⟩
  map a := ⟨a.fst, a.snd, by simpa using a.eq⟩

/-- PqCQM3Pcl6Q-21085 (5:51:25) [prop] The naive fibre product `X ×_S Y` is equivalent to the
2-fibre product if `f : X → S` lifts the isomorphisms, in particular if `f` is fibred
(`naiveToTwo_isEquivalence_of_isFibered`). -/
@[buffalo "PqCQM3Pcl6Q-21085"]
theorem naiveToTwo_isEquivalence
    (hf : ∀ (x : X) (s : S) (e : f.obj x ≅ s), ∃ (x' : X) (e' : x ≅ x') (h : f.obj x' = s),
      f.map e'.hom ≫ eqToHom h = e.hom) : (naiveToTwo f g).IsEquivalence where
  faithful := ⟨fun {p q} a b h => NaivePullback.Hom.ext
    (congrArg (fun k => CategoricalPullback.Hom.fst k) h)
    (congrArg (fun k => CategoricalPullback.Hom.snd k) h)⟩
  full := ⟨fun {p q} a => ⟨⟨a.fst, a.snd, by simpa [naiveToTwo] using a.w⟩, rfl⟩⟩
  essSurj := ⟨fun p => by
    obtain ⟨q, h, hq, ⟨e⟩⟩ := twoFibre_iso_strict f g hf p
    let r : (naiveToTwo f g).obj ⟨q.fst, q.snd, h⟩ ≅ q :=
      CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) (by simp [naiveToTwo, hq])
    exact ⟨⟨q.fst, q.snd, h⟩, ⟨r ≪≫ e.symm⟩⟩⟩

/-- PqCQM3Pcl6Q-21085 (5:51:25) [prop] If `X → S` is fibred, the naive fibre product is equivalent
to the 2-fibre product. -/
@[buffalo "PqCQM3Pcl6Q-21085"]
theorem naiveToTwo_isEquivalence_of_isFibered [f.IsFibered] :
    (naiveToTwo f g).IsEquivalence :=
  naiveToTwo_isEquivalence f g fun x s e => by
    obtain ⟨b, φ, hφ⟩ := IsPreFibered.exists_isCartesian f rfl e.inv
    have h1 : IsIso φ := Functor.IsStronglyCartesian.isIso_of_base_isIso f e.inv φ
    refine ⟨b, (asIso φ).symm, IsHomLift.domain_eq f e.inv φ, ?_⟩
    have h2 := IsHomLift.fac' f e.inv φ
    rw [← cancel_epi (f.map φ)]
    simp [h2]

end Naive

end Buffalo.Topos.Theories
