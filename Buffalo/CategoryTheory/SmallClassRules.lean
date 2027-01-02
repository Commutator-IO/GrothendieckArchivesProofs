/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.InitialModels
public import Buffalo.CategoryTheory.TwoColimitsExistence
public import Mathlib.CategoryTheory.Category.ULift
import Grothendieck.Attr

/-!
# The free constructions in `Cat_D` for a small class `D`

Let `D` be a small class of limits and colimits. We prove, without hypothesis (H), that the free
constructions exist for the essentially small categories of `Cat_D`: envelopes, localisations,
equalisations, adjunctions of arrows (`hasRules_of_small`), and 2-colimits of small diagrams
(`exists_isBicolimitD`). They are the universal models of `exists_universal_model`.

Hypothesis (H) itself (`HypothesisH`) is not proved: it is also about the categories which are not
essentially small.

## Main results

* `exists_isEnvelope`: the envelope of an essentially small category;
* `hasRules_of_small`: the free constructions for the essentially small categories;
* `exists_isBicolimitD`: the 2-colimits of the small diagrams of essentially small categories;
* `isDAlgebraic_iff_essentiallySmall_of_isSmall`, `exists_isTwoColimit_of_isSmall`: the algebraic
  objects of `Cat_D` and their 2-colimits, without hypothesis (H).

## References

* the Buffalo lectures on topos theory (1973), video `PqCQM3Pcl6Q`, 5:43:33, 7:11:55, 9:17:10, and
  video `4gynb9uTEE4`, 2:08:14, 2:50:40
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

universe w t v u v₀ u₀ ℓ ℓ₁

open CategoryTheory Limits Functor
open Buffalo.Topos.Envelope

namespace Buffalo.RelativeLimits

noncomputable section

variable {D : ShapeClass.{w, t}}

/-! ## The universal model in a larger universe -/

/-- `j : A ⥤ E` is a universal model of `S`: restriction along `j` is an equivalence from the
`D`-functors `E ⥤ C` to the models of `S` in `C`. -/
structure IsUniversalModel {A : Type u₀} [Category.{v₀} A] (S : Spec.{w, t, v₀, u₀, ℓ} D A)
    {E : Type u} [Category.{v} E] (j : A ⥤ E) : Prop where
  hasDLimits : HasDLimits D E
  isModel : S.IsModel j
  exists_lift (C : Type u) [Category.{v} C] [HasDLimits D C] (G : A ⥤ C) : S.IsModel G →
    ∃ r : E ⥤ C, IsDFunctor D r ∧ Nonempty (j ⋙ r ≅ G)
  bijective (C : Type u) [Category.{v} C] [HasDLimits D C] : WhiskerBijective D j C

/-- The universal model, as a category of the same universe as the categories of `Cat_D` which are
considered. -/
theorem exists_isUniversalModel (hD : D.IsSmall) {A : Type u₀} [Category.{v₀} A]
    [EssentiallySmall.{w} A] (S : Spec.{w, t, v₀, u₀, ℓ} D A) :
    ∃ (E : Type (max w u)) (_ : Category.{w} E) (j : A ⥤ E), IsUniversalModel S j ∧
      EssentiallySmall.{w} E ∧ ConditionG D
        (fun x : SmallModel.{w} A => j.obj ((equivSmallModel.{w} A).inverse.obj x)) := by
  obtain ⟨E, _, j, h, hj, hG, hu⟩ := exists_universal_model.{w, t, max w u} hD S
  let _ : Category.{w} (ULift.{u} E) := uliftCategory E
  let e : E ≌ ULift.{u} E := ULift.equivalence
  have he : IsDFunctor D e.functor := isDFunctor_of_isEquivalence _
  have he' : IsDFunctor D e.inverse := isDFunctor_of_isEquivalence _
  refine ⟨ULift.{u} E, uliftCategory E, j ⋙ e.functor, ⟨⟨fun k => ?_, fun k => ?_⟩, hj.comp he,
    fun C _ _ G hG => ?_, fun C _ _ r r' hr hr' => ?_⟩, ⟨E, _, ⟨e.symm⟩⟩, ?_⟩
  · have := h.hasLimitsOfShape k
    exact Adjunction.hasLimitsOfShape_of_equivalence e.inverse
  · have := h.hasColimitsOfShape k
    exact Adjunction.hasColimitsOfShape_of_equivalence e.inverse
  · obtain ⟨r, hr, ⟨i⟩⟩ := (hu C).1 G hG
    exact ⟨e.inverse ⋙ r, he'.comp D hr, ⟨i⟩⟩
  · let W := (whiskeringLeft E _ C).obj e.functor
    exact ((hu C).2 _ _ (he.comp D hr) (he.comp D hr')).comp
      (f := fun τ : r ⟶ r' => whiskerLeft e.functor τ) ⟨W.map_injective, W.map_surjective⟩
  · intro P _ hI hlim hcolim X
    have hP := hG (P.inverseImage e.functor) inferInstance hI
      (fun k => have := hlim k; have := he.1 k; inferInstance)
      (fun k => have := hcolim k; have := he.2 k; inferInstance) X.down
    exact hP

/-! ## The constructions -/

section Constructions

variable (D) in
/-- No condition. -/
def Axioms.none (A : Type u₀) [Category.{v₀} A] : Axioms.{w, t, ℓ, v₀, u₀} D A where
  L := PEmpty
  shapeL l := l.elim
  diagL l := l.elim
  cone l := l.elim
  M := PEmpty
  shapeM m := m.elim
  diagM m := m.elim
  cocone m := m.elim

/-- PqCQM3Pcl6Q-20613 (5:43:33) [rem, partial] **Existence of the envelopes.** If the classes `D'`
and `D''` are both small, every essentially small category `A` has a `D`-envelope `j : A ⥤ E`. It is
obtained by adjoining the limits of type `D'` and the colimits of type `D''`: every full subcategory
of `E` which contains the image of `A` and is stable under isomorphisms, under these limits and
under these colimits is `E` (condition (G)). Moreover `E` is essentially small. (The lecture
supposes only that `D'` or `D''` is small; this is not proved here.) -/
@[buffalo "PqCQM3Pcl6Q-20613"]
theorem exists_isEnvelope (hD : D.IsSmall) (A : Type u₀) [Category.{v₀} A]
    [EssentiallySmall.{w} A] :
    ∃ (E : Type (max w u)) (_ : Category.{w} E) (j : A ⥤ E), IsEnvelope D j ∧
      EssentiallySmall.{w} E ∧
      ∀ P : ObjectProperty E, P.IsClosedUnderIsomorphisms → (∀ a, P (j.obj a)) →
        (∀ k, P.IsClosedUnderLimitsOfShape (D.limShape k)) →
        (∀ k, P.IsClosedUnderColimitsOfShape (D.colimShape k)) → ∀ X, P X := by
  obtain ⟨E, _, j, h, hE, hG⟩ := exists_isUniversalModel.{w, t, u, v₀, u₀, 0} hD
    (⟨Axioms.none D A, fun _ _ _ => False, fun _ _ _ _ => False⟩ : Spec D A)
  exact ⟨E, _, j, ⟨h.hasDLimits, fun C _ _ G => h.exists_lift C G
    ⟨⟨fun l => l.elim, fun m => m.elim⟩, fun _ hf => hf.elim, fun _ _ hf => hf.elim⟩,
    h.bijective⟩, hE, fun P hP hI => hG P hP fun _ => hI _⟩

variable {R : Type (max w u)} [Category.{w} R] [HasDLimits D R]

theorem isModel_allImageAxioms_iff {A : Type u₀} [Category.{v₀} A] (H : R ⥤ A)
    {C : Type (max w u)} [Category.{w} C] (G : A ⥤ C) :
    (imageAxioms (D := D) id id H).IsModel G ↔ IsDFunctor D (H ⋙ G) :=
  isModel_imageAxioms_iff id id H G

variable [EssentiallySmall.{w} R]

/-- The localisations of the essentially small categories. -/
theorem exists_isDLocalisation (hD : D.IsSmall) {κ : Type ℓ₁} (s : κ → Arrow R) :
    ∃ (R' : Type (max w u)) (_ : Category.{w} R') (F : R ⥤ R'),
      (HasDLimits D R' ∧ EssentiallySmall.{w} R') ∧ IsDLocalisation D s F := by
  let S : Spec D R := ⟨imageAxioms id id (𝟭 R), fun _ _ f => ∃ k, Arrow.mk f = s k,
    fun _ _ _ _ => False⟩
  have hS {C : Type (max w u)} [Category.{w} C] (G : R ⥤ C) :
      S.IsModel G ↔ IsDFunctor D G ∧ ∀ k, IsIso (G.map (s k).hom) := by
    refine ⟨fun h => ⟨(isModel_allImageAxioms_iff _ G).1 h.ax, fun k => h.inv _ ⟨k, rfl⟩⟩,
      fun h => ⟨(isModel_allImageAxioms_iff _ G).2 h.1, ?_, fun _ _ hf => hf.elim⟩⟩
    rintro x y f ⟨k, hk⟩
    have := h.2 k
    rw [← hk] at this
    exact this
  obtain ⟨R', _, F, h, hR, -⟩ := exists_isUniversalModel.{w, t, u} hD S
  exact ⟨R', _, F, ⟨h.hasDLimits, hR⟩, h.hasDLimits, ((hS F).1 h.isModel).1,
    ((hS F).1 h.isModel).2, fun C _ _ ψ hψ hs => h.exists_lift C ψ ((hS ψ).2 ⟨hψ, hs⟩),
    h.bijective⟩

/-- The equalisations of the essentially small categories. -/
theorem exists_isDEqualisation (hD : D.IsSmall) {κ : Type ℓ₁} {a b : κ → R}
    (f g : ∀ k, a k ⟶ b k) : ∃ (R' : Type (max w u)) (_ : Category.{w} R') (F : R ⥤ R'),
      (HasDLimits D R' ∧ EssentiallySmall.{w} R') ∧ IsDEqualisation D f g F := by
  let S : Spec D R := ⟨imageAxioms id id (𝟭 R), fun _ _ _ => False,
    fun _ _ p q => ∃ k, Arrow.mk p = Arrow.mk (f k) ∧ Arrow.mk q = Arrow.mk (g k)⟩
  have hS {C : Type (max w u)} [Category.{w} C] (G : R ⥤ C) :
      S.IsModel G ↔ IsDFunctor D G ∧ ∀ k, G.map (f k) = G.map (g k) := by
    refine ⟨fun h => ⟨(isModel_allImageAxioms_iff _ G).1 h.ax,
      fun k => h.rel _ _ ⟨k, rfl, rfl⟩⟩,
      fun h => ⟨(isModel_allImageAxioms_iff _ G).2 h.1, fun _ hf => hf.elim, ?_⟩⟩
    rintro x y p q ⟨k, hp, hq⟩
    cases hp
    cases eq_of_heq (heq_of_mk_eq hq)
    exact h.2 k
  obtain ⟨R', _, F, h, hR, -⟩ := exists_isUniversalModel.{w, t, u} hD S
  exact ⟨R', _, F, ⟨h.hasDLimits, hR⟩, h.hasDLimits, ((hS F).1 h.isModel).1,
    ((hS F).1 h.isModel).2, fun C _ _ ψ hψ hs => h.exists_lift C ψ ((hS ψ).2 ⟨hψ, hs⟩),
    h.bijective⟩

/-- PqCQM3Pcl6Q-25915 (7:11:55) [prop, partial] **Existence of 2-colimits in `Cat_D`.** If the
classes `D'` and `D''` are small, every small diagram of essentially small categories of `Cat_D` has
a 2-colimit in `Cat_D`, which is essentially small. (The lecture states it for all the diagrams and
for every `D`.) -/
@[buffalo "PqCQM3Pcl6Q-25915"]
theorem exists_isBicolimitD (hD : D.IsSmall) {K : Type w} [SmallCategory K]
    (Ψ : K ⥤ Cat.{w, max w u}) [∀ k, HasDLimits D (Ψ.obj k)]
    [∀ k, EssentiallySmall.{w} (Ψ.obj k)] :
    ∃ (X : Type (max w u)) (_ : Category.{w} X) (G : Grothendieck Ψ ⥤ X),
      IsBicolimitD D Ψ X G ∧ EssentiallySmall.{w} X := by
  have := essentiallySmall_grothendieck Ψ
  obtain ⟨E, _, j, hj, _, -⟩ := exists_isEnvelope.{w, t, u} hD (Grothendieck Ψ)
  have := hj.hasDLimits
  obtain ⟨X, _, F, ⟨-, hX⟩, hF⟩ := exists_isDLocalisation.{w, t, u} hD (exactness (D := D) Ψ j)
  exact ⟨X, _, j ⋙ F, isBicolimitD_of_envelope hj hF, hX⟩

end Constructions

/-! ## The adjunction of arrows -/

section Arrows

variable {R : Type u} [Category.{w} R] {κ : Type w}

/-- The category `R` with, for each `k`, a new object with arrows to `a k` and `b k`. -/
inductive Spans (_a _b : κ → R) : Type (max u w)
  /-- An object of `R`. -/
  | of (x : R)
  /-- A new object. -/
  | new (k : κ)

namespace Spans

variable {a b : κ → R}

/-- The arrows. -/
def Hom : Spans a b → Spans a b → Type w
  | of x, of y => x ⟶ y
  | of _, new _ => PEmpty
  | new k, of y => (a k ⟶ y) ⊕ (b k ⟶ y)
  | new k, new l => ULift (PLift (k = l))

/-- The composition. -/
def comp : ∀ {x y z : Spans a b}, Hom x y → Hom y z → Hom x z
  | of _, of _, of _, f, g => CategoryStruct.comp (obj := R) f g
  | new _, of _, of _, f, g =>
    Sum.map (CategoryStruct.comp (obj := R) · g) (CategoryStruct.comp (obj := R) · g) f
  | new _, new _, of _, f, g => f.down.down ▸ g
  | new _, new _, new _, f, g => ⟨⟨f.down.down.trans g.down.down⟩⟩
  | _, of _, new _, _, g => PEmpty.elim g
  | of _, new _, _, f, _ => PEmpty.elim f

instance : Category (Spans a b) where
  Hom := Hom
  id
    | of x => 𝟙 x
    | new _ => ⟨⟨rfl⟩⟩
  comp := comp
  id_comp {x y} f := by
    cases x <;> cases y
    · exact Category.id_comp (obj := R) f
    · exact PEmpty.elim f
    · rfl
    · rfl
  comp_id {x y} f := by
    cases x <;> cases y
    · exact Category.comp_id (obj := R) f
    · exact PEmpty.elim f
    · obtain f | f := f
      · exact congrArg Sum.inl (Category.comp_id f)
      · exact congrArg Sum.inr (Category.comp_id f)
    · rfl
  assoc {x y z t} f g h := by
    cases x <;> cases y <;> cases z <;> cases t <;>
      first
      | exact PEmpty.elim f
      | exact PEmpty.elim g
      | exact PEmpty.elim h
      | exact Category.assoc (obj := R) f g h
      | (obtain f | f := f
         · exact congrArg Sum.inl (Category.assoc f g h)
         · exact congrArg Sum.inr (Category.assoc f g h))
      | (obtain ⟨⟨rfl⟩⟩ := f; rfl)

/-- The inclusion of `R`. -/
def incl (a b : κ → R) : R ⥤ Spans a b where
  obj := of
  map f := f

/-- The new arrow to `a k`. -/
def fst (k : κ) : (new k : Spans a b) ⟶ of (a k) := Sum.inl (𝟙 (a k))

/-- The new arrow to `b k`. -/
def snd (k : κ) : (new k : Spans a b) ⟶ of (b k) := Sum.inr (𝟙 (b k))

theorem inl_eq {k : κ} {y : R} (f : a k ⟶ y) :
    (Sum.inl f : Hom (new k) (of y)) = (fst k ≫ (incl a b).map f : (new k : Spans a b) ⟶ of y) :=
  congrArg Sum.inl (Category.id_comp f).symm

theorem inr_eq {k : κ} {y : R} (f : b k ⟶ y) :
    (Sum.inr f : Hom (new k) (of y)) = (snd k ≫ (incl a b).map f : (new k : Spans a b) ⟶ of y) :=
  congrArg Sum.inr (Category.id_comp f).symm

variable {C : Type u} [Category.{w} C]

/-- The functor given by a functor on `R` and by arrows. -/
def desc (ψ : R ⥤ C) (β : ∀ k, ψ.obj (a k) ⟶ ψ.obj (b k)) : Spans a b ⥤ C where
  obj
    | of x => ψ.obj x
    | new k => ψ.obj (a k)
  map {x y} f := match x, y, f with
    | of _, of _, f => ψ.map f
    | new _, of _, .inl f => ψ.map f
    | new k, of _, .inr f => β k ≫ ψ.map f
    | new _, new _, f => eqToHom (by rw [f.down.down])
    | of _, new _, f => PEmpty.elim f
  map_id x := by
    cases x
    · exact ψ.map_id _
    · rfl
  map_comp {x y z} f g := by
    cases x <;> cases y <;> cases z <;>
      first
      | exact PEmpty.elim f
      | exact PEmpty.elim g
      | exact ψ.map_comp _ _
      | (obtain f | f := f
         · exact ψ.map_comp f g
         · exact (congrArg (β _ ≫ ·) (ψ.map_comp f g)).trans (Category.assoc _ _ _).symm)
      | (obtain ⟨⟨rfl⟩⟩ := f; exact (Category.id_comp _).symm)

/-- The transformation given by its restriction to `R`, if the arrows to the `a k` are inverted. -/
def homMk {G G' : Spans a b ⥤ C} [∀ k, IsIso (G'.map (fst (a := a) (b := b) k))]
    (σ : incl a b ⋙ G ⟶ incl a b ⋙ G')
    (h : ∀ k, G.map (snd k) ≫ σ.app (b k) =
      (G.map (fst k) ≫ σ.app (a k) ≫ inv (G'.map (fst k))) ≫ G'.map (snd k)) : G ⟶ G' where
  app
    | of x => σ.app x
    | new k => G.map (fst k) ≫ σ.app (a k) ≫ inv (G'.map (fst k))
  naturality x y f := by
    cases x with
    | of x =>
      cases y with
      | of y => exact σ.naturality (X := x) (Y := y) f
      | new l => exact PEmpty.elim f
    | new k =>
      cases y with
      | of y =>
        obtain f | f := f
        · rw [inl_eq]
          have := σ.naturality f
          dsimp at this ⊢
          simp [this]
        · rw [inr_eq]
          have := σ.naturality f
          dsimp at this ⊢
          rw [G.map_comp, G'.map_comp, Category.assoc, this, ← Category.assoc, h k,
            Category.assoc]
      | new l =>
        obtain ⟨⟨rfl⟩⟩ := f
        exact (congrArg (· ≫ _) (G.map_id _)).trans ((Category.id_comp _).trans
          ((Category.comp_id _).symm.trans (congrArg (_ ≫ ·) (G'.map_id _).symm)))

instance [LocallySmall.{w} R] [EssentiallySmall.{w} R] : EssentiallySmall.{w} (Spans a b) := by
  rw [essentiallySmall_iff]
  refine ⟨?_, inferInstance⟩
  let q : SmallModel.{w} R ⊕ κ → Skeleton (Spans a b)
    | .inl x => toSkeleton (of ((equivSmallModel.{w} R).inverse.obj x))
    | .inr k => toSkeleton (new k)
  refine small_of_surjective (f := q) fun y => ?_
  obtain ⟨x | k, rfl⟩ := Quotient.mk_surjective y
  · exact ⟨.inl ((equivSmallModel.{w} R).functor.obj x), Quotient.sound
      ⟨(incl a b).mapIso ((equivSmallModel.{w} R).unitIso.app x).symm⟩⟩
  · exact ⟨.inr k, rfl⟩

end Spans

end Arrows

/-- The adjunctions of arrows to the essentially small categories. -/
theorem exists_isArrowAdjunction (hD : D.IsSmall) {R : Type (max w u)} [Category.{w} R]
    [HasDLimits D R] [EssentiallySmall.{w} R] {κ : Type w} (a b : κ → R) :
    ∃ (R' : Type (max w u)) (_ : Category.{w} R') (F : R ⥤ R')
      (γ : ∀ k, F.obj (a k) ⟶ F.obj (b k)),
      (HasDLimits D R' ∧ EssentiallySmall.{w} R') ∧ IsArrowAdjunction D a b F γ := by
  let S : Spec D (Spans a b) := ⟨imageAxioms id id (Spans.incl a b),
    fun _ _ f => ∃ k, Arrow.mk f = Arrow.mk (Spans.fst (a := a) (b := b) k),
    fun _ _ _ _ => False⟩
  have hS {C : Type (max w u)} [Category.{w} C] (G : Spans a b ⥤ C) : S.IsModel G ↔
      IsDFunctor D (Spans.incl a b ⋙ G) ∧ ∀ k, IsIso (G.map (Spans.fst (a := a) (b := b) k)) := by
    refine ⟨fun h => ⟨(isModel_allImageAxioms_iff _ G).1 h.ax, fun k => h.inv _ ⟨k, rfl⟩⟩,
      fun h => ⟨(isModel_allImageAxioms_iff _ G).2 h.1, ?_, fun _ _ hf => hf.elim⟩⟩
    rintro x y f ⟨k, hk⟩
    cases hk
    exact h.2 k
  obtain ⟨R', _, j, h, hR, -⟩ := exists_isUniversalModel.{w, t, u} hD S
  have hj := ((hS j).1 h.isModel).2
  refine ⟨R', _, Spans.incl a b ⋙ j, fun k => inv (j.map (Spans.fst k)) ≫ j.map (Spans.snd k),
    ⟨h.hasDLimits, hR⟩, h.hasDLimits, ((hS j).1 h.isModel).1, fun C _ _ ψ β hψ => ?_,
    fun C _ _ r r' hr hr' σ τ hστ => ?_, fun C _ _ r r' σ hr hr' hσ => ?_⟩
  · obtain ⟨r, hr, ⟨e⟩⟩ := h.exists_lift C (Spans.desc ψ β) ((hS _).2 ⟨hψ, fun k => by
      change IsIso (ψ.map (𝟙 (a k)))
      infer_instance⟩)
    refine ⟨r, isoWhiskerLeft (Spans.incl a b) e, hr, fun k => ?_⟩
    have h₁ := e.hom.naturality (Spans.fst k)
    have h₂ := e.hom.naturality (Spans.snd k)
    have e₁ : (Spans.desc ψ β).map (Spans.fst k) = 𝟙 _ := ψ.map_id _
    have e₂ : (Spans.desc ψ β).map (Spans.snd k) = β k :=
      (congrArg (β k ≫ ·) (ψ.map_id _)).trans (Category.comp_id _)
    rw [e₁] at h₁
    rw [e₂] at h₂
    change r.map (inv (j.map (Spans.fst k)) ≫ j.map (Spans.snd k)) ≫ e.hom.app (.of (b k)) =
      e.hom.app (.of (a k)) ≫ β k
    rw [r.map_comp, r.map_inv, Category.assoc, IsIso.inv_comp_eq]
    refine h₂.trans ?_
    rw [← Category.assoc]
    exact congrArg (· ≫ β k) ((Category.comp_id _).symm.trans h₁.symm)
  · refine (h.bijective C r r' hr hr').1 (NatTrans.ext (funext fun x => ?_))
    have key (x : R) : σ.app (j.obj (.of x)) = τ.app (j.obj (.of x)) :=
      congrArg (fun α => α.app x) hστ
    cases x with
    | of x => exact key x
    | new k =>
      change σ.app _ = τ.app _
      rw [← cancel_mono (r'.map (j.map (Spans.fst k))), ← σ.naturality, ← τ.naturality, key]
  · have (k : κ) : IsIso ((j ⋙ r').map (Spans.fst (a := a) (b := b) k)) :=
      inferInstanceAs (IsIso (r'.map (j.map (Spans.fst k))))
    let σ' : j ⋙ r ⟶ j ⋙ r' := Spans.homMk σ fun k => by
      have := hσ k
      rw [r.map_comp, r'.map_comp, r.map_inv, r'.map_inv, Category.assoc,
        IsIso.inv_comp_eq] at this
      refine this.trans ?_
      simp only [Category.assoc]
      rfl
    obtain ⟨τ, hτ⟩ := (h.bijective C r r' hr hr').2 σ'
    exact ⟨τ, NatTrans.ext (funext fun x => congrArg (fun α => α.app (.of x)) hτ)⟩

/-- **The rules for the essentially small categories.** If the classes `D'` and `D''` are small, the
free constructions exist for the essentially small categories of `Cat_D`. -/
theorem hasRules_of_small (hD : D.IsSmall) : HasRules.{w, t, w, max w u} D
    (fun R _ => HasDLimits D R ∧ EssentiallySmall.{w} R) where
  envelope I := by
    obtain ⟨E, _, j, hj, hE, -⟩ := exists_isEnvelope.{w, t, u} hD (Discrete I)
    exact ⟨E, _, j, ⟨hj.hasDLimits, hE⟩, hj⟩
  arrowAdjunction _ _ _ a b := fun ⟨_, _⟩ => exists_isArrowAdjunction.{w, t, u} hD a b
  equalisation _ _ _ _ _ f g := fun ⟨_, _⟩ => exists_isDEqualisation.{w, t, u} hD f g
  localisation _ _ _ s := fun ⟨_, _⟩ => exists_isDLocalisation.{w, t, u} hD s

/-- 4gynb9uTEE4-10240 (2:50:40) [prop, partial] If the classes `D'` and `D''` are small, the
restriction to `Cat_D` of an algebraic theory on `Cat_{D₀}` is algebraic, for every small family
`D₀` of members of `D`: this is `isDAlgebraic_restriction` without hypothesis on the existence of
the free constructions. (The lecture does not suppose `D` small.) -/
@[buffalo "4gynb9uTEE4-10240"]
theorem isDAlgebraic_restriction_of_small (hD : D.IsSmall) {L₀ M₀ : Type ℓ₁}
    (a : L₀ → D.LimIndex) (b : M₀ → D.ColimIndex)
    [Small.{w} L₀] [Small.{w} M₀] {R : Type (max w u)} [Category.{w} R]
    [HasDLimits (D.sub a b) R] (hR : IsDAlgebraic (D.sub a b) R) :
    ∃ (R' : Type (max w u)) (_ : Category.{w} R') (j : R ⥤ R'),
      IsRelativeEnvelope (D.sub a b) D j ∧ IsDAlgebraic D R' :=
  isDAlgebraic_restriction a b (hasRules_of_small.{w, t, u} hD) hR

/-! ## Algebraic theories -/

/-- 4gynb9uTEE4-7694 (2:08:14) [prop] If `D'` and `D''` are small, the algebraic objects of `Cat_D`
are exactly the essentially small ones. The problems one and two are solvable for these categories
(`hasRules_of_small`), and there is no other hypothesis. -/
@[buffalo "4gynb9uTEE4-7694"]
theorem isDAlgebraic_iff_essentiallySmall_of_isSmall (hD : D.IsSmall) (R : Type (max w u))
    [Category.{w} R] [HasDLimits D R] : IsDAlgebraic D R ↔ EssentiallySmall.{w} R := by
  constructor
  · rintro ⟨I, i, hi⟩
    exact (hi.conditionG D).essentiallySmall hD
  · intro _
    have e := (equivSmallModel.{w} R).symm
    have : HasDLimits D (SmallModel.{w} R) := ⟨fun k =>
      have := HasDLimits.hasLimitsOfShape (D := D) (C := R) k
      Adjunction.hasLimitsOfShape_of_equivalence e.functor, fun k =>
      have := HasDLimits.hasColimitsOfShape (D := D) (C := R) k
      Adjunction.hasColimitsOfShape_of_equivalence e.functor⟩
    exact ⟨_, _, isDBasic_of_small hD (hasRules_of_small.{w, t, u} hD) e⟩

/-- PqCQM3Pcl6Q-33430 (9:17:10) [prop] For a small class `D`, the 2-limit of a small diagram of
algebraic theories is an algebraic theory: it is represented by the 2-colimit `X` of the `Φ(k)`,
which is algebraic, and the union of the bases satisfies condition (G) in `X`. This is
`exists_isTwoColimit_of_small` without hypothesis (H). -/
@[buffalo "PqCQM3Pcl6Q-33430"]
theorem exists_isTwoColimit_of_isSmall {D : ShapeClass.{v, t}} (hD : D.IsSmall) {K : Type v}
    [SmallCategory K] (Φ : K ⥤ Cat.{v, v + 1}) [∀ k, HasDLimits D (Φ.obj k)]
    (hΦ : ∀ {k l : K} (f : k ⟶ l), IsDFunctor D (Φ.map f).toFunctor) {I : K → Type v}
    (i : ∀ k, I k → Φ.obj k) (hi : ∀ k, IsDBasic D (i k)) :
    ∃ (X : Type (v + 1)) (_ : Category.{v} X)
      (ξ : CartesianSections (cohomPseudo D Φ.toPseudofunctor' hΦ X)),
      IsTwoColimit X ξ ∧ IsDAlgebraic D X ∧
        ConditionG D (fun x : Σ k, I k => (ξ.obj.obj (.op x.1)).obj.obj (i x.1 x.2)) := by
  have (k : K) : EssentiallySmall.{v} (Φ.obj k) := ((hi k).conditionG D).essentiallySmall hD
  obtain ⟨X, _, G, h, hX⟩ := exists_isBicolimitD.{v, t, v + 1} hD Φ
  have := h.hasDLimits
  exact ⟨X, _, _, h.isTwoColimit hΦ,
    (isDAlgebraic_iff_essentiallySmall_of_isSmall.{v, t, v + 1} hD X).2 hX,
    h.conditionG_sigma i fun k => (hi k).conditionG⟩

end

end Buffalo.RelativeLimits
