/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.ToposTwoColimitBase

/-!
# Buffalo, topos theory: the kind of structure attached to a diagram of topoi

Let `F` be a diagram of topoi and inverse image functors, and `B` a small base of `F`. The objects
of `B` form a small category `B.Total` over the index category; the functors out of it which are
left exact and send the epimorphic families to epimorphic families on each fibre, and which invert
the cocartesian arrows, are the structures of a kind `B.sketch` defined by finite limits and
colimits.

## Main results

* `isColimit_of_lexCont`: a left exact functor sending the covering families to epimorphic ones
  commutes with the colimits given by the covering sieves;
* `SmallBase.sketch_isModel_iff`.

## References

* Alexander Grothendieck, *Topos theory*, course at SUNY Buffalo, 1973.
-/

@[expose] public section

universe v u w

open CategoryTheory Limits Bicategory

namespace Buffalo.Topos.TwoColim

open Buffalo.Topos.Part02 Buffalo.Topos.Exactness Buffalo.Topos.Classify Buffalo.Bicat

section Colimit

variable {C : Type v} [SmallCategory C] [HasFiniteLimits C] (J : GrothendieckTopology C)
  {E : Type w} [Category.{v} E]

/-- A left exact functor with values in a topos which sends the covering families to epimorphic
families commutes with the colimits given by the covering sieves. -/
theorem isColimit_of_lexCont (hE : IsGiraudTopos E) {F : C ⥤ E} (hF : LexCont J E F) {X : C}
    {S : Sieve X} (hS : S ∈ J X) : Nonempty (IsColimit (F.mapCocone S.arrows.cocone)) := by
  have := hF.1
  have := hE.finiteLimits
  have key (s : Cocone (S.arrows.diagram ⋙ F)) : ∃ t : F.obj X ⟶ s.pt,
      ∀ (Y : C) (f : Y ⟶ X) (hf : S f), F.map f ≫ t = s.ι.app ⟨Over.mk f, hf⟩ := by
    obtain ⟨t, ht⟩ := (isGiraudTopos_iff.1 hE).glue
      (fun f : (Σ d : C, {f : d ⟶ X // S f}) => F.map f.2.val)
      (fun u v h => hF.2 S hS u v fun {d} f hf => h ⟨d, f, hf⟩)
      (fun f => s.ι.app ⟨Over.mk f.2.val, f.2.property⟩)
      fun j k {P} a b hab => by
        let p := pullback.fst j.2.val k.2.val
        let q := pullback.snd j.2.val k.2.val
        have hp : S (p ≫ j.2.val) := S.downward_closed j.2.property p
        have h1 : IsPullback (F.map p) (F.map q) (F.map j.2.val) (F.map k.2.val) :=
          (IsPullback.of_hasPullback _ _).map F
        let A : S.arrows.category := ⟨Over.mk (p ≫ j.2.val), hp⟩
        let α : A ⟶ ⟨Over.mk j.2.val, j.2.property⟩ := ObjectProperty.homMk (Over.homMk p)
        let β : A ⟶ ⟨Over.mk k.2.val, k.2.property⟩ :=
          ObjectProperty.homMk (Over.homMk q pullback.condition.symm)
        have h2 : F.map p ≫ s.ι.app ⟨Over.mk j.2.val, j.2.property⟩ = s.ι.app A := s.w α
        have h3 : F.map q ≫ s.ι.app ⟨Over.mk k.2.val, k.2.property⟩ = s.ι.app A := s.w β
        rw [← h1.lift_fst a b hab, Category.assoc]
        refine (congrArg (h1.lift a b hab ≫ ·) (h2.trans h3.symm)).trans ?_
        rw [← Category.assoc, h1.lift_snd]
    exact ⟨t, fun Y f hf => ht ⟨Y, f, hf⟩⟩
  exact ⟨{
    desc s := (key s).choose
    fac s j := (key s).choose_spec _ j.obj.hom j.property
    uniq s m hm := hF.2 S hS _ _ fun Y f hf =>
      (hm ⟨Over.mk f, hf⟩).trans ((key s).choose_spec Y f hf).symm }⟩

omit [HasFiniteLimits C] in
lemma epi_of_isColimit {F : C ⥤ E} {X : C} {S : Sieve X}
    (h : IsColimit (F.mapCocone S.arrows.cocone)) {Z : E} (g k : F.obj X ⟶ Z)
    (hgk : ∀ ⦃Y : C⦄ (f : Y ⟶ X), S f → F.map f ≫ g = F.map f ≫ k) : g = k :=
  h.hom_ext fun j => hgk j.obj.hom j.property

end Colimit

/-! ## Cones and cocones -/

section Cones

variable (C : Type v) [SmallCategory C]

/-- A finite cone of `C`. -/
structure FinCone : Type (max 1 v) where
  /-- The shape. -/
  shape : Type
  /-- The arrows of the shape. -/
  cat : SmallCategory shape
  /-- The shape is finite. -/
  fin : FinCategory shape
  /-- The diagram. -/
  diag : shape ⥤ C
  /-- The cone. -/
  cone : Cone diag

/-- A small cocone of `C`. -/
structure SmallCocone : Type (v + 1) where
  /-- The shape. -/
  shape : Type v
  /-- The arrows of the shape. -/
  cat : SmallCategory shape
  /-- The diagram. -/
  diag : shape ⥤ C
  /-- The cocone. -/
  cocone : Cocone diag

variable {C}

attribute [instance] FinCone.cat FinCone.fin SmallCocone.cat

/-- An arrow, as a cone over the diagram formed by its target. -/
noncomputable def FinCone.ofArrow {X Y : C} (u : X ⟶ Y) : FinCone C where
  shape := Discrete PUnit
  cat := inferInstance
  fin := inferInstance
  diag := (Functor.const _).obj Y
  cone := ⟨X, (Functor.const _).map u⟩

lemma FinCone.isLimit_ofArrow_iff {X Y : C} (u : X ⟶ Y) {E : Type*} [Category* E] (M : C ⥤ E) :
    Nonempty (IsLimit (M.mapCone (FinCone.ofArrow u).cone)) ↔ IsIso (M.map u) := by
  constructor
  · rintro ⟨h⟩
    let s : Cone ((Functor.const (Discrete PUnit)).obj Y ⋙ M) := ⟨M.obj Y, { app := fun _ => 𝟙 _ }⟩
    have h1 : h.lift s ≫ M.map u = 𝟙 _ := h.fac s ⟨PUnit.unit⟩
    refine ⟨h.lift s, h.hom_ext fun j => ?_, h1⟩
    change (M.map u ≫ h.lift s) ≫ M.map u = 𝟙 _ ≫ M.map u
    rw [Category.assoc, h1, Category.comp_id, Category.id_comp]
  · rintro ⟨w, hw, hw'⟩
    exact ⟨{
      lift s := s.π.app ⟨PUnit.unit⟩ ≫ w
      fac s j := (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hw').trans (Category.comp_id _))
      uniq s m hm := ((Category.comp_id m).symm.trans (congrArg (m ≫ ·) hw.symm)).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ w) (hm ⟨PUnit.unit⟩))) }⟩

end Cones

/-! ## The base as a category -/

variable {K : Type v} [SmallCategory K] {F : LocallyDiscrete K ⥤ᵖ Cat.{v, u}} (B : SmallBase F)

namespace SmallBase

/-- The full subcategory of `F(k)` formed by the objects of the base. -/
abbrev Fib (k : K) : Type v := InducedCategory (F.obj ⟨k⟩) (B.G k)

/-- The inclusion. -/
abbrev incl (k : K) : B.Fib k ⥤ F.obj ⟨k⟩ := inducedFunctor (B.G k)

instance (k : K) : HasFiniteLimits (B.Fib k) := B.hasFiniteLimits k

/-- The objects of the base, in `∫ F`. -/
def totalObj (x : Σ k, B.S k) : Pseudofunctor.Grothendieck F := ⟨x.1, B.G x.1 x.2⟩

/-- The full subcategory of `∫ F` formed by the objects of the base. -/
abbrev Total : Type v := InducedCategory (Pseudofunctor.Grothendieck F) B.totalObj

/-- The inclusion. -/
abbrev totalIncl : B.Total ⥤ Pseudofunctor.Grothendieck F := inducedFunctor B.totalObj

/-- The inclusion of a fibre. -/
def fibIncl (k : K) : B.Fib k ⥤ B.Total where
  obj s := (⟨k, s⟩ : Σ k, B.S k)
  map φ := InducedCategory.homMk ((fib F k).map φ.hom)
  map_id s := by
    ext1
    exact (fib F k).map_id _
  map_comp φ ψ := by
    ext1
    exact (fib F k).map_comp _ _

variable (hF : ∀ k, IsGiraudTopos (F.obj ⟨k⟩))

/-- The topology of the epimorphic families on a fibre. -/
noncomputable abbrev top (k : K) : GrothendieckTopology (B.Fib k) :=
  have := (hF k).finiteLimits
  giraudTopology (isGiraudTopos_iff.1 (hF k)) (B.generates k)

/-- The cones given by the finite limits of the fibres and by the cocartesian arrows. -/
inductive IsCone : FinCone B.Total → Prop
  | fibre (k : K) (S : Type) [SmallCategory S] [FinCategory S] (D : S ⥤ B.Fib k) :
      IsCone ⟨S, inferInstance, inferInstance, D ⋙ B.fibIncl k,
        (B.fibIncl k).mapCone (limit.cone D)⟩
  | cart {X Y : B.Total} (u : X ⟶ Y) (hu : cocartesian F u.hom) : IsCone (.ofArrow u)

/-- The cocones given by the epimorphic families of the fibres. -/
inductive IsCocone : SmallCocone B.Total → Prop
  | fibre (k : K) (X : B.Fib k) (S : Sieve X) (hS : S ∈ B.top hF k X) :
      IsCocone ⟨S.arrows.category, inferInstance, S.arrows.diagram ⋙ B.fibIncl k,
        (B.fibIncl k).mapCocone S.arrows.cocone⟩

/-- The kind of structure attached to `F`. -/
def sketch : Sketch.{max 1 (v + 1), v} B.Total where
  Lim := ULift.{v + 1} {c : FinCone B.Total // B.IsCone c}
  limShape c := c.down.val.shape
  limCat c := c.down.val.cat
  limFin c := c.down.val.fin
  limDiag c := c.down.val.diag
  limCone c := c.down.val.cone
  Col := {c : SmallCocone B.Total // B.IsCocone hF c}
  colShape c := c.val.shape
  colCat c := c.val.cat
  colDiag c := c.val.diag
  colCocone c := c.val.cocone

variable {E : Type w} [Category.{v} E]

/-- The functors out of the base which are left exact and send the epimorphic families to
epimorphic families on the fibres, and invert the cocartesian arrows. -/
def IsRealisation : ObjectProperty (B.Total ⥤ E) := fun M =>
  (∀ k, LexCont (B.top hF k) E (B.fibIncl k ⋙ M)) ∧
    ∀ ⦃X Y : B.Total⦄ (u : X ⟶ Y), cocartesian F u.hom → IsIso (M.map u)

/-- They are the structures of the kind `B.sketch`. -/
theorem sketch_isModel_iff (hE : IsGiraudTopos E) (M : B.Total ⥤ E) :
    (B.sketch hF).IsModel M ↔ B.IsRealisation hF M := by
  constructor
  · intro h
    refine ⟨fun k => ⟨⟨fun S _ _ => ⟨fun {D} => ?_⟩⟩, fun X S hS Z g g' hg => ?_⟩,
      fun X Y u hu => ?_⟩
    · exact preservesLimit_of_preserves_limit_cone (limit.isLimit D)
        (h.1 ⟨⟨_, IsCone.fibre k S D⟩⟩).some
    · exact epi_of_isColimit (F := B.fibIncl k ⋙ M) (h.2 ⟨_, IsCocone.fibre k X S hS⟩).some g g' hg
    · exact (FinCone.isLimit_ofArrow_iff u M).1 (h.1 ⟨⟨_, IsCone.cart u hu⟩⟩)
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨_, h⟩⟩
      cases h with
      | fibre k S D =>
        have := (h1 k).1
        have h3 : IsLimit ((B.fibIncl k ⋙ M).mapCone (limit.cone D)) :=
          isLimitOfPreserves _ (limit.isLimit D)
        exact ⟨h3⟩
      | cart u hu => exact (FinCone.isLimit_ofArrow_iff u M).2 (h2 u hu)
    · rintro ⟨_, h⟩
      cases h with
      | fibre k X S hS => exact isColimit_of_lexCont (B.top hF k) hE (h1 k) hS

end SmallBase

end Buffalo.Topos.TwoColim
