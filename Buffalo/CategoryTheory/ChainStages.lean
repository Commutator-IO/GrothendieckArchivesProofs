/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.StrictCocones
public import Buffalo.CategoryTheory.ChainEquivalence
public import Buffalo.CategoryTheory.TwoColimitsExistence
public import Buffalo.CategoryTheory.SmallClassRules
import Grothendieck.Attr

/-!
# Categories over a category of `Cat_D`, and the steps towards it

Let `R` be a category of `Cat_D`. We consider the categories `S` with a functor `S ⥤ R`; the
morphisms are the functors with an isomorphism between the functors to `R`. For a small class `D`
and under hypothesis (H), given an essentially small `S` in `Cat_D` with a `D`-functor to `R`, we
construct:

* a step `S ⥤ S'` which adjoins all the arrows of `R` between the images of the objects of `S`
  (`exists_step_map`);
* a step `S ⥤ S'` which makes equal all the pairs of arrows of `S` with the same image in `R`
  (`exists_step_eq`);
* the 2-colimit in `Cat_D` of a chain of such categories, with a cocone in the strict sense
  (`exists_limit_stage`).

Only the constructions on essentially small categories are used (`HasSmallRules`). They exist for
every small class `D` (`hasRules_of_small`), and the theorems whose names end in `_of_rules` or
`_of_isSmall` do not suppose (H).

## References

* the companion article on problem three, `docs/problem-three/article.tex`, §4, second proof
* the Buffalo lectures on topos theory (1973), video `4gynb9uTEE4`, 2:03:54
-/

@[expose] public section

universe w t v u v₀ u₀ v₁ u₁

open CategoryTheory Limits Functor

namespace Buffalo.RelativeLimits

noncomputable section

/-! ## Categories over `R` -/

/-- A category with a functor to `R`. -/
structure Slice (R : Type u) [Category.{v} R] where
  /-- The category. -/
  cat : Cat.{v, u}
  /-- The functor to `R`. -/
  fn : cat ⥤ R

namespace Slice

variable {R : Type u} [Category.{v} R]

/-- A functor with an isomorphism between the functors to `R`. -/
structure Hom (X Y : Slice R) where
  /-- The functor. -/
  fn : X.cat ⟶ Y.cat
  /-- The isomorphism. -/
  iso : fn.toFunctor ⋙ Y.fn ≅ X.fn

theorem Hom.ext_app {X Y : Slice R} {f g : Hom X Y} (h : f.fn = g.fn)
    (h' : ∀ x, f.iso.hom.app x = Y.fn.map (eqToHom (congrArg (fun a => a.toFunctor.obj x) h)) ≫
      g.iso.hom.app x) : f = g := by
  obtain ⟨F, i⟩ := f
  obtain ⟨G, j⟩ := g
  obtain rfl : F = G := h
  obtain rfl : i = j := Iso.ext (NatTrans.ext (funext fun x => (h' x).trans (by simp)))
  rfl

/-- Composition. -/
def Hom.comp {X Y Z : Slice R} (f : Hom X Y) (g : Hom Y Z) : Hom X Z where
  fn := f.fn ≫ g.fn
  iso := isoWhiskerLeft f.fn.toFunctor g.iso ≪≫ f.iso

theorem Hom.mk_congr {X Y : Slice R} {F : X.cat ⟶ Y.cat} {i j : F.toFunctor ⋙ Y.fn ≅ X.fn}
    (h : ∀ x, i.hom.app x = j.hom.app x) : (⟨F, i⟩ : Hom X Y) = ⟨F, j⟩ := by
  obtain rfl : i = j := Iso.ext (NatTrans.ext (funext h))
  rfl

instance : Category (Slice R) where
  Hom := Hom
  id _ := ⟨𝟙 _, Iso.refl _⟩
  comp := Hom.comp
  id_comp f := Hom.mk_congr (F := f.fn) (j := f.iso) fun _ => Category.comp_id _
  comp_id f := Hom.mk_congr (F := f.fn) (j := f.iso) fun _ => Category.id_comp _
  assoc f g h := Hom.mk_congr (F := f.fn ≫ g.fn ≫ h.fn) fun _ => (Category.assoc _ _ _).symm

/-- The functor of a morphism. -/
abbrev func {X Y : Slice R} (f : X ⟶ Y) : X.cat ⥤ Y.cat := f.fn.toFunctor

theorem app_congr {X Y : Slice R} {f g : X ⟶ Y} (h : f = g) (x : X.cat) :
    f.iso.hom.app x = Y.fn.map (eqToHom (congrArg (fun a => (func a).obj x) h)) ≫
      g.iso.hom.app x := by
  subst h
  simp

theorem comp_app {X Y Z : Slice R} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X.cat) :
    (f ≫ g).iso.hom.app x = g.iso.hom.app ((func f).obj x) ≫ f.iso.hom.app x := rfl

/-- The underlying category. -/
def forget : Slice R ⥤ Cat.{v, u} where
  obj X := X.cat
  map f := f.fn
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The functor to `R` defined on the Grothendieck construction. -/
def total : Grothendieck (forget (R := R)) ⥤ R where
  obj p := p.base.fn.obj p.fiber
  map {p q} f := f.base.iso.inv.app p.fiber ≫ q.base.fn.map f.fiber
  map_id p := by
    refine (Category.id_comp _).trans ?_
    exact CategoryTheory.Functor.map_id _ _
  map_comp {p q r} f g := by
    have h₁ : (f ≫ g).base.iso.inv.app p.fiber =
      f.base.iso.inv.app p.fiber ≫ g.base.iso.inv.app ((func f.base).obj p.fiber) := rfl
    have h₂ : r.base.fn.map (f ≫ g).fiber =
        r.base.fn.map ((func g.base).map f.fiber) ≫ r.base.fn.map g.fiber := by
      refine (congrArg r.base.fn.map (Category.id_comp _)).trans ?_
      exact r.base.fn.map_comp _ _
    have h₃ := g.base.iso.inv.naturality f.fiber
    refine (congrArg₂ (· ≫ ·) h₁ h₂).trans ?_
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    refine congrArg (f.base.iso.inv.app p.fiber ≫ ·) ?_
    refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
    exact congrArg (· ≫ r.base.fn.map g.fiber) h₃.symm

variable {K : Type w} [LinearOrder K] (F : K ⥤ Slice R)

/-- The pseudo-cocone with vertex `R` defined by a chain of categories over `R`. -/
def toR : Grothendieck (F ⋙ forget) ⥤ R := Grothendieck.pre forget F ⋙ total

/-- Its restriction to a stage. -/
def ιToR (k : K) : Grothendieck.ι (F ⋙ forget) k ⋙ toR F ≅ (F.obj k).fn :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun {x y} f => by
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    have e : (func (F.map (𝟙 k))).obj x = x :=
      congrArg (fun a => (func a).obj x) (F.map_id k)
    have h : (F.map (𝟙 k)).iso.hom.app x = (F.obj k).fn.map (eqToHom e) :=
      (app_congr (F.map_id k) x).trans (Category.comp_id _)
    change (F.map (𝟙 k)).iso.inv.app x ≫ (F.obj k).fn.map (eqToHom e ≫ f) = (F.obj k).fn.map f
    have h₁ : (F.obj k).fn.map (eqToHom e ≫ f) =
        (F.map (𝟙 k)).iso.hom.app x ≫ (F.obj k).fn.map f :=
      ((F.obj k).fn.map_comp _ _).trans (congrArg (· ≫ (F.obj k).fn.map f) h.symm)
    refine (congrArg ((F.map (𝟙 k)).iso.inv.app x ≫ ·) h₁).trans ?_
    refine (Category.assoc _ _ _).symm.trans ?_
    exact (congrArg (· ≫ (F.obj k).fn.map f) ((F.map (𝟙 k)).iso.inv_hom_id_app x)).trans
      (Category.id_comp _)

end Slice

/-! ## The steps -/

section Steps

variable {D : ShapeClass.{v, t}} {R : Type u} [Category.{v} R]

/-- The conditions on the stages. -/
structure IsGood (D : ShapeClass.{v, t}) (X : Slice R) : Prop where
  hasDLimits : HasDLimits D X.cat
  isDFunctor : IsDFunctor D X.fn
  essentiallySmall : EssentiallySmall.{v} X.cat

/-- Condition (G) for a family which contains all the objects. -/
theorem conditionG_of_surjective {D : ShapeClass.{w, t}} {S : Type u₁} [Category.{v₁} S]
    {I : Type w} {o : I → S} (ho : ∀ a, ∃ x, Nonempty (o x ≅ a)) : ConditionG D o := by
  intro P _ hI _ _ X
  obtain ⟨x, ⟨e⟩⟩ := ho X
  exact P.prop_of_iso e (hI x)

/-- The objects of a small model. -/
def smallObj (S : Type u) [Category.{v} S] [EssentiallySmall.{v} S] : SmallModel.{v} S → S :=
  (equivSmallModel.{v} S).inverse.obj

theorem smallObj_surjective (S : Type u) [Category.{v} S] [EssentiallySmall.{v} S] (a : S) :
    ∃ x, Nonempty (smallObj S x ≅ a) :=
  ⟨_, ⟨((equivSmallModel.{v} S).unitIso.app a).symm⟩⟩

theorem IsStep.essentiallySmall (hD : D.IsSmall) {S S' : Type u} [Category.{v} S] [Category.{v} S']
    [HasDLimits D S'] [EssentiallySmall.{v} S] {F : S ⥤ S'} (hF : IsStep D F) :
    EssentiallySmall.{v} S' :=
  (hF.conditionG D (conditionG_of_surjective (smallObj_surjective S))).essentiallySmall hD

/-- The arrows of `R` between images of objects of `X` come from arrows of `Y`. -/
def LiftsArrows {X Y : Slice R} (m : X ⟶ Y) : Prop :=
  ∀ (x y : X.cat) (u : X.fn.obj x ⟶ X.fn.obj y),
    ∃ g : (Slice.func m).obj x ⟶ (Slice.func m).obj y,
      Y.fn.map g = m.iso.hom.app x ≫ u ≫ m.iso.inv.app y

/-- The arrows of `X` with the same image in `R` become equal in `Y`. -/
def Identifies {X Y : Slice R} (m : X ⟶ Y) : Prop :=
  ∀ (x y : X.cat) (f g : x ⟶ y), X.fn.map f = X.fn.map g →
    (Slice.func m).map f = (Slice.func m).map g

/-- The free constructions exist for the essentially small categories of `Cat_D`. -/
abbrev HasSmallRules (D : ShapeClass.{v, t}) : Prop :=
  HasRules.{v, t, v, u} D fun R _ => HasDLimits D R ∧ EssentiallySmall.{v} R

omit [Category.{v} R] in
theorem HypothesisH.hasSmallRules (hD : D.IsSmall) (hH : HypothesisH.{v, t, v, u} D) :
    HasSmallRules.{t, v, u} D where
  envelope I := by
    obtain ⟨R, _, j, h⟩ := hH.envelope (Discrete I)
    have := h.hasDLimits
    exact ⟨R, _, j, ⟨this, (h.conditionG D).essentiallySmall hD⟩, h⟩
  arrowAdjunction R _ κ a b := fun ⟨_, _⟩ => by
    obtain ⟨R', _, F, γ, h⟩ := hH.arrowAdjunction R κ a b
    have := h.hasDLimits
    have hs : IsStep D F := .inr (.inr ⟨κ, _, _, γ, h⟩)
    exact ⟨R', _, F, γ, ⟨this, hs.essentiallySmall hD⟩, h⟩
  equalisation R _ κ a b f g := fun ⟨_, _⟩ => by
    obtain ⟨R', _, F, h⟩ := hH.equalisation R κ a b f g
    have := h.hasDLimits
    have hs : IsStep D F := .inr (.inl ⟨κ, _, _, _, _, h⟩)
    exact ⟨R', _, F, ⟨this, hs.essentiallySmall hD⟩, h⟩
  localisation R _ κ s := fun ⟨_, _⟩ => by
    obtain ⟨R', _, F, h⟩ := hH.localisation R κ s
    have := h.hasDLimits
    have hs : IsStep D F := .inl ⟨κ, s, h⟩
    exact ⟨R', _, F, ⟨this, hs.essentiallySmall hD⟩, h⟩

theorem exists_step_map_of_rules [HasDLimits D R] (hG : HasSmallRules.{t, v, u} D)
    {X : Slice R} (hX : IsGood D X) : ∃ (Y : Slice R) (m : X ⟶ Y),
    IsGood D Y ∧ IsDFunctor D (Slice.func m) ∧ IsStep D (Slice.func m) ∧ LiftsArrows m := by
  have := hX.hasDLimits
  have := hX.essentiallySmall
  let o := smallObj X.cat
  let κ := Σ p : SmallModel.{v} X.cat × SmallModel.{v} X.cat,
    (X.fn.obj (o p.1) ⟶ X.fn.obj (o p.2))
  obtain ⟨R', _, F, γ, ⟨_, hR'⟩, h⟩ := hG.arrowAdjunction X.cat κ (fun k => o k.1.1)
    (fun k => o k.1.2) ⟨inferInstance, inferInstance⟩
  have := h.hasDLimits
  obtain ⟨r, e, hr, he⟩ := h.exists_lift R X.fn (fun k => k.2) hX.isDFunctor
  have hs : IsStep D F := .inr (.inr ⟨κ, _, _, γ, h⟩)
  let Y : Slice R := ⟨Cat.of R', r⟩
  let m : X ⟶ Y := ⟨F.toCatHom, e⟩
  refine ⟨Y, m, ⟨h.hasDLimits, hr, hR'⟩, h.isDFunctor, hs, fun x y u => ?_⟩
  obtain ⟨a, ⟨i⟩⟩ := smallObj_surjective X.cat x
  obtain ⟨b, ⟨j⟩⟩ := smallObj_surjective X.cat y
  let k : κ := ⟨(a, b), X.fn.map i.hom ≫ u ≫ X.fn.map j.inv⟩
  refine ⟨F.map i.inv ≫ γ k ≫ F.map j.hom, ?_⟩
  have h₁ : r.map (γ k) = e.hom.app (o a) ≫ (X.fn.map i.hom ≫ u ≫ X.fn.map j.inv) ≫
      e.inv.app (o b) := by
    refine Eq.trans ?_ (Category.assoc _ _ _)
    refine Eq.trans ?_ (congrArg (· ≫ e.inv.app (o b)) (he k))
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    exact ((congrArg (r.map (γ k) ≫ ·) (e.hom_inv_id_app (o b))).trans (Category.comp_id _)).symm
  have h₂ : r.map (F.map i.inv) ≫ e.hom.app (o a) = e.hom.app x ≫ X.fn.map i.inv :=
    e.hom.naturality i.inv
  have h₃ : X.fn.map j.hom ≫ e.inv.app y = e.inv.app (o b) ≫ r.map (F.map j.hom) :=
    e.inv.naturality j.hom
  change r.map (F.map i.inv ≫ γ k ≫ F.map j.hom) = e.hom.app x ≫ u ≫ e.inv.app y
  rw [Functor.map_comp, Functor.map_comp, h₁]
  simp only [Category.assoc]
  rw [← h₃, reassoc_of% h₂, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc, i.inv_hom_id,
    j.inv_hom_id]
  simp

theorem exists_step_eq_of_rules [HasDLimits D R] (hG : HasSmallRules.{t, v, u} D)
    {X : Slice R} (hX : IsGood D X) : ∃ (Y : Slice R) (m : X ⟶ Y),
    IsGood D Y ∧ IsDFunctor D (Slice.func m) ∧ IsStep D (Slice.func m) ∧ Identifies m := by
  have := hX.hasDLimits
  have := hX.essentiallySmall
  let o := smallObj X.cat
  let κ := Σ p : SmallModel.{v} X.cat × SmallModel.{v} X.cat,
    {q : (o p.1 ⟶ o p.2) × (o p.1 ⟶ o p.2) // X.fn.map q.1 = X.fn.map q.2}
  obtain ⟨R', _, F, ⟨_, hR'⟩, h⟩ := hG.equalisation X.cat κ (fun k => o k.1.1)
    (fun k => o k.1.2) (fun k => k.2.val.1) (fun k => k.2.val.2) ⟨inferInstance, inferInstance⟩
  have := h.hasDLimits
  obtain ⟨r, hr, ⟨e⟩⟩ := h.exists_lift R X.fn hX.isDFunctor (fun k => k.2.property)
  have hs : IsStep D F := .inr (.inl ⟨κ, _, _, _, _, h⟩)
  let Y : Slice R := ⟨Cat.of R', r⟩
  let m : X ⟶ Y := ⟨F.toCatHom, e⟩
  refine ⟨Y, m, ⟨h.hasDLimits, hr, hR'⟩, h.isDFunctor, hs, fun x y f g u => ?_⟩
  obtain ⟨a, ⟨i⟩⟩ := smallObj_surjective X.cat x
  obtain ⟨b, ⟨j⟩⟩ := smallObj_surjective X.cat y
  have := h.map_eq ⟨(a, b), ⟨(i.hom ≫ f ≫ j.inv, i.hom ≫ g ≫ j.inv), by simp [u]⟩⟩
  change F.map f = F.map g
  dsimp only at this
  rw [Functor.map_comp, Functor.map_comp, Functor.map_comp, Functor.map_comp] at this
  rw [← cancel_epi (F.map i.hom), ← cancel_mono (F.map j.inv), Category.assoc, Category.assoc, this]

theorem exists_step_map (hD : D.IsSmall) (hH : HypothesisH.{v, t, v, u} D) [HasDLimits D R]
    {X : Slice R} (hX : IsGood D X) : ∃ (Y : Slice R) (m : X ⟶ Y),
    IsGood D Y ∧ IsDFunctor D (Slice.func m) ∧ IsStep D (Slice.func m) ∧ LiftsArrows m :=
  exists_step_map_of_rules (hH.hasSmallRules hD) hX

theorem exists_step_eq (hD : D.IsSmall) (hH : HypothesisH.{v, t, v, u} D) [HasDLimits D R]
    {X : Slice R} (hX : IsGood D X) : ∃ (Y : Slice R) (m : X ⟶ Y),
    IsGood D Y ∧ IsDFunctor D (Slice.func m) ∧ IsStep D (Slice.func m) ∧ Identifies m :=
  exists_step_eq_of_rules (hH.hasSmallRules hD) hX

end Steps

/-! ## The limit stages -/

section Limit

variable {D : ShapeClass.{w, t}}

/-- The property of being a 2-colimit is invariant under an equivalence of the vertex. -/
theorem IsBicolimitD.of_isEquivalence {K : Type u₀} [Category.{v₀} K] {Ψ : K ⥤ Cat.{v, u}}
    {X X' : Type u} [Category.{v} X] [Category.{v} X'] {G : Grothendieck Ψ ⥤ X}
    (hG : IsBicolimitD D Ψ X G) (G' : Grothendieck Ψ ⥤ X') (q : X' ⥤ X) [q.IsEquivalence]
    (e : G' ⋙ q ≅ G) : IsBicolimitD D Ψ X' G' := by
  have := hG.hasDLimits
  let Q := q.asEquivalence
  have hq : IsDFunctor D q := isDFunctor_of_isEquivalence q
  have hQ : IsDFunctor D Q.inverse := isDFunctor_of_isEquivalence Q.inverse
  let e' : G ⋙ Q.inverse ≅ G' := isoWhiskerRight e.symm Q.inverse ≪≫
    isoWhiskerLeft G' Q.unitIso.symm ≪≫ rightUnitor G'
  refine ⟨⟨fun k => ?_, fun k => ?_⟩, ⟨fun f hf => ?_, fun k => ?_⟩, fun C _ _ G₁ hG₁ => ?_,
    fun C _ _ r r' hr hr' => ?_⟩
  · have := hG.hasDLimits.hasLimitsOfShape k
    exact Adjunction.hasLimitsOfShape_of_equivalence q
  · have := hG.hasDLimits.hasColimitsOfShape k
    exact Adjunction.hasColimitsOfShape_of_equivalence q
  · have := hG.isPseudoCocone.1 f hf
    have : IsIso (q.map (G'.map f)) := (NatIso.isIso_map_iff e f).2 this
    exact isIso_of_reflects_iso _ q
  · exact ((hG.isPseudoCocone.2 k).comp D hQ).of_iso D (isoWhiskerLeft (Grothendieck.ι Ψ k) e')
  · obtain ⟨r, hr, ⟨i⟩⟩ := hG.exists_lift C G₁ hG₁
    exact ⟨q ⋙ r, hq.comp D hr, ⟨isoWhiskerRight e r ≪≫ i⟩⟩
  · have h₁ := hG.bijective C (Q.inverse ⋙ r) (Q.inverse ⋙ r') (hQ.comp D hr) (hQ.comp D hr')
    let W := (whiskeringLeft _ _ C).obj Q.inverse
    have h₂ : Function.Bijective (fun τ : r ⟶ r' => whiskerLeft Q.inverse τ) :=
      ⟨W.map_injective (X := r) (Y := r'), W.map_surjective (X := r) (Y := r')⟩
    have h₃ := ((isoWhiskerRight e' r).homCongr (isoWhiskerRight e' r')).bijective
    have h₄ : (fun τ : r ⟶ r' => whiskerLeft G' τ) =
        (fun τ => (isoWhiskerRight e' r).homCongr (isoWhiskerRight e' r') τ) ∘
          (fun τ : Q.inverse ⋙ r ⟶ Q.inverse ⋙ r' =>
            (show (G ⋙ Q.inverse) ⋙ r ⟶ (G ⋙ Q.inverse) ⋙ r' from whiskerLeft G τ)) ∘
              fun τ => whiskerLeft Q.inverse τ := by
      funext τ
      refine NatTrans.ext (funext fun x => ?_)
      change τ.app (G'.obj x) = r.map (e'.inv.app x) ≫ τ.app ((G ⋙ Q.inverse).obj x) ≫
        r'.map (e'.hom.app x)
      rw [← τ.naturality, ← Category.assoc, ← r.map_comp, Iso.inv_hom_id_app, r.map_id,
        Category.id_comp]
    have h₅ := h₃.comp (h₁.comp h₂)
    exact h₄ ▸ h₅

variable {R : Type (v + 1)} [Category.{v} R] {D : ShapeClass.{v, t}}

theorem isPseudoCoconeD_toR {K : Type v} [LinearOrder K] (F : K ⥤ Slice R)
    (hF : ∀ k, IsDFunctor D (F.obj k).fn) :
    IsPseudoCoconeD D (F ⋙ Slice.forget) (Slice.toR F) := by
  refine ⟨fun {x y} f hf => ?_, fun k => (hF k).of_iso D (Slice.ιToR F k).symm⟩
  have : IsIso ((F.obj y.base).fn.map f.fiber) :=
    @Functor.map_isIso _ _ _ _ _ _ (F.obj y.base).fn f.fiber hf
  exact IsIso.comp_isIso' ((F.map f.base).iso.symm.app x.fiber).isIso_hom this

theorem map_eqToHom_comp {A B : Type*} [Category* A] [Category* B] (F : A ⥤ B) {x y : A}
    (h : x = y) (h' : y = x) : F.map (eqToHom h) ≫ F.map (eqToHom h') = 𝟙 _ := by
  subst h
  simp

theorem eq_comp_of_square {A : Type*} [Category* A] {w x y z : A} (a : w ⟶ x) (a' : x ⟶ w)
    (t : w ⟶ y) (i : y ⟶ z) (i' : z ⟶ y) (s : x ⟶ z) (ha : a ≫ a' = 𝟙 _) (hi : i' ≫ i = 𝟙 _)
    (h : a' ≫ t = s ≫ i') : t ≫ i = a ≫ s := by
  have : t = a ≫ s ≫ i' := by rw [← h, ← Category.assoc, ha, Category.id_comp]
  rw [this, Category.assoc, Category.assoc, hi, Category.comp_id]

/-- A 2-colimit in `Cat_D` of a chain of categories over `R` can be replaced by a strict cocone of
categories over `R`, whose vertex is equivalent to the given one. -/
theorem exists_strict_stage [HasDLimits D R] {K : Type v} [LinearOrder K] (F : K ⥤ Slice R)
    (hF : ∀ k, IsDFunctor D (F.obj k).fn) {X : Type (v + 1)} [Category.{v} X]
    {G : Grothendieck (F ⋙ Slice.forget) ⥤ X} (hG : IsBicolimitD D (F ⋙ Slice.forget) X G) :
    ∃ c : Cocone F, (HasDLimits D c.pt.cat ∧ IsDFunctor D c.pt.fn ∧ Nonempty (c.pt.cat ≌ X)) ∧
      (∀ k, IsDFunctor D (Slice.func (c.ι.app k))) ∧
        IsBicolimitD D (F ⋙ Slice.forget) c.pt.cat
          (coconeFunctor (F ⋙ Slice.forget) (Slice.forget.mapCocone c)) := by
  let Ψ := F ⋙ Slice.forget
  obtain ⟨ψ, hψ, ⟨e₁⟩⟩ := hG.exists_lift R (Slice.toR F)
    (isPseudoCoconeD_toR F hF)
  obtain ⟨c, q, hq, ⟨e⟩⟩ := exists_strict_cocone Ψ G hG.isPseudoCocone.1
  have hc := hG.of_isEquivalence (coconeFunctor Ψ c) q e
  let Θ : coconeFunctor Ψ c ⋙ q ⋙ ψ ≅ Slice.toR F := isoWhiskerRight e ψ ≪≫ e₁
  let l (k : K) : leg c k ⋙ q ⋙ ψ ≅ (F.obj k).fn :=
    isoWhiskerRight (ιTot c k).symm (q ⋙ ψ) ≪≫ isoWhiskerLeft (Grothendieck.ι Ψ k) Θ ≪≫
      Slice.ιToR F k
  have hl (k : K) (x : Ψ.obj k) : (l k).hom.app x = Θ.hom.app ⟨k, x⟩ := by
    refine Eq.trans (b := (q ⋙ ψ).map (𝟙 _) ≫ Θ.hom.app ⟨k, x⟩ ≫ 𝟙 _) rfl ?_
    refine (congrArg (· ≫ Θ.hom.app ⟨k, x⟩ ≫ 𝟙 _) ((q ⋙ ψ).map_id _)).trans ?_
    exact (Category.id_comp _).trans (Category.comp_id _)
  let Y : Slice R := ⟨c.pt, q ⋙ ψ⟩
  let s : Cocone F :=
    { pt := Y
      ι :=
        { app := fun k => ⟨c.ι.app k, l k⟩
          naturality := fun j k f => Slice.Hom.ext_app (c.ι.naturality f) fun x => by
            let y := (Slice.func (F.map f)).obj x
            let u : (⟨j, x⟩ : Grothendieck Ψ) ⟶ ⟨k, y⟩ := ⟨f, 𝟙 _⟩
            have h₁ : (q ⋙ ψ).map ((tot c).map u) ≫ Θ.hom.app ⟨k, y⟩ =
                Θ.hom.app ⟨j, x⟩ ≫ (Slice.toR F).map u := Θ.hom.naturality u
            have h₂ : (Slice.toR F).map u = (F.map f).iso.inv.app x :=
              (congrArg ((F.map f).iso.inv.app x ≫ ·) ((F.obj k).fn.map_id y)).trans
                (Category.comp_id _)
            have h₃ : (tot c).map u = eqToHom (push_eq c ⟨j, x⟩ (leOfHom f)).symm :=
              (tot_map c u).trans ((congrArg (_ ≫ ·) ((leg c k).map_id y)).trans
                (Category.comp_id _))
            rw [h₂, h₃] at h₁
            have h₄ := eq_comp_of_square ((q ⋙ ψ).map (eqToHom (push_eq c ⟨j, x⟩ (leOfHom f)))) _
              _ ((F.map f).iso.hom.app x) _ _
              (map_eqToHom_comp (q ⋙ ψ) _ _)
              ((F.map f).iso.inv_hom_id_app x) h₁
            refine (congrArg (· ≫ (F.map f).iso.hom.app x) (hl k y)).trans (h₄.trans ?_)
            exact congrArg ((q ⋙ ψ).map (eqToHom (push_eq c ⟨j, x⟩ (leOfHom f))) ≫ ·)
              ((hl j x).symm.trans (Category.id_comp _).symm) } }
  exact ⟨s, ⟨hc.hasDLimits, (isDFunctor_of_isEquivalence q).comp D hψ, ⟨q.asEquivalence⟩⟩,
    fun k => (hc.isPseudoCocone.2 k).of_iso D (ιTot c k), hc⟩

/-- The 2-colimit in `Cat_D` of a chain of good categories over `R`, given by a strict cocone, for a
small class `D`, without hypothesis (H). -/
theorem exists_limit_stage_of_isSmall (hD : D.IsSmall) [HasDLimits D R]
    {K : Type v} [LinearOrder K] (F : K ⥤ Slice R) (hF : ∀ k, IsGood D (F.obj k)) :
    ∃ c : Cocone F, IsGood D c.pt ∧ (∀ k, IsDFunctor D (Slice.func (c.ι.app k))) ∧
      IsBicolimitD D (F ⋙ Slice.forget) c.pt.cat
        (coconeFunctor (F ⋙ Slice.forget) (Slice.forget.mapCocone c)) := by
  let Ψ := F ⋙ Slice.forget
  have (k : K) : HasDLimits D (Ψ.obj k) := (hF k).hasDLimits
  have (k : K) : EssentiallySmall.{v} (Ψ.obj k) := (hF k).essentiallySmall
  obtain ⟨X, _, G, hG, _⟩ := exists_isBicolimitD.{v, t, v + 1} hD Ψ
  obtain ⟨c, ⟨h₁, h₂, ⟨e⟩⟩, h₃, h₄⟩ := exists_strict_stage F (fun k => (hF k).isDFunctor) hG
  exact ⟨c, ⟨h₁, h₂, essentiallySmall_of_fully_faithful e.functor⟩, h₃, h₄⟩

/-- The 2-colimit in `Cat_D` of a chain of good categories over `R`, given by a strict cocone. -/
theorem exists_limit_stage (hD : D.IsSmall) (hH : HypothesisH.{v, t, v, v + 1} D) [HasDLimits D R]
    {K : Type v} [LinearOrder K] (F : K ⥤ Slice R) (hF : ∀ k, IsGood D (F.obj k)) :
    ∃ c : Cocone F, IsGood D c.pt ∧ (∀ k, IsDFunctor D (Slice.func (c.ι.app k))) ∧
      IsBicolimitD D (F ⋙ Slice.forget) c.pt.cat
        (coconeFunctor (F ⋙ Slice.forget) (Slice.forget.mapCocone c)) :=
  have _ := hH
  exists_limit_stage_of_isSmall hD F hF

end Limit

end

end Buffalo.RelativeLimits
