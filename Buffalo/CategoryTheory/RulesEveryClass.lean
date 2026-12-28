/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.SmallCores
import Grothendieck.Attr

/-!
# The rules for the categories with a small presentation, for every class `D`

Let `D` be any class of limits and colimits with small shapes. We prove, without hypothesis (H),
that the envelopes of the small sets, the localisations, the equalisations and the adjunctions of
small families of arrows exist in `Cat_D` for the categories with a small presentation, and that
they have a small presentation (`hasRules_hasSmallPresentation`).

The data of a step on `R` are small, so they belong to a core `P` of `R`, which is an essentially
small category; the step is the universal model of a small family of conditions on `P`.

## Universes

The shapes, the sets of indices and the sets of arrows are in `Type w`, the objects of the
categories of `Cat_D` are in `Type (w + 1)`, and `D` is indexed by `Type (w + 1)`.

## References

* the Buffalo lectures on topos theory (1973), video `PqCQM3Pcl6Q`, 5:43:33 and 7:11:55
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

universe w u v u₀ v₀ u₁ v₁

open CategoryTheory Limits Functor

namespace Buffalo.RelativeLimits

noncomputable section

variable {D : ShapeClass.{w, w + 1}}

/-- The universal model of a small family of conditions on an essentially small category exists, and
has a small presentation. -/
theorem exists_isUniversalModel_hasSmallPresentation {B : Type u₀} [Category.{v₀} B]
    [EssentiallySmall.{w} B] (S : Spec.{w, w + 1, v₀, u₀, w + 1} D B) [hL : Small.{w} S.ax.L]
    [hM : Small.{w} S.ax.M] : ∃ (R : Type (w + 1)) (_ : Category.{w} R) (j : B ⥤ R),
      IsUniversalModel S j ∧ HasSmallPresentation D R := by
  let e := equivSmallModel.{w} B
  have : Small.{w} (S.push e.functor).ax.L := hL
  have : Small.{w} (S.push e.functor).ax.M := hM
  obtain ⟨R, _, j, h, -⟩ := exists_isUniversalModel_of_small (S.push e.functor)
  have key (X : Type (w + 1)) [Category.{w} X] [HasDLimits D X] :
      IsUniversalFor S (e.functor ⋙ j) X := (h.isUniversalFor X).of_push
  exact ⟨R, _, e.functor ⋙ j, ⟨h.hasDLimits, (S.isModel_push_iff _ _).1 h.isModel,
    fun X _ _ => (key X).exists_lift, fun X _ _ => (key X).bijective⟩,
    _, _, _, j, hL, hM, h⟩

/-! ## The limits of a core as conditions -/

section CoreAxioms

variable (a : Set D.LimIndex) (b : Set D.ColimIndex) {P : Type u₁} [Category.{v₁} P]
  [EssentiallySmall.{w} P] [h : HasDLimits (D.subset a b) P] {B : Type u₀} [Category.{v₀} B]

/-- The images by `H : P ⥤ B` of the limits and the colimits of `P` with shapes in the subclass, for
the diagrams of a small model of `P`. -/
def coreAxioms (H : P ⥤ B) : Axioms.{w, w + 1, w + 1, v₀, u₀} D B where
  L := Σ i : a, (D.limShape i.val ⥤ SmallModel.{w} P)
  shapeL l := l.1.val
  diagL l := (l.2 ⋙ (equivSmallModel.{w} P).inverse) ⋙ H
  cone l :=
    have : HasLimitsOfShape (D.limShape l.1.val) P := h.hasLimitsOfShape l.1
    H.mapCone (limit.cone (l.2 ⋙ (equivSmallModel.{w} P).inverse))
  M := Σ i : b, (D.colimShape i.val ⥤ SmallModel.{w} P)
  shapeM l := l.1.val
  diagM l := (l.2 ⋙ (equivSmallModel.{w} P).inverse) ⋙ H
  cocone l :=
    have : HasColimitsOfShape (D.colimShape l.1.val) P := h.hasColimitsOfShape l.1
    H.mapCocone (colimit.cocone (l.2 ⋙ (equivSmallModel.{w} P).inverse))

variable {a b}

theorem small_coreAxioms_L (hs : (D.subset a b).IsSmall) (H : P ⥤ B) :
    Small.{w} (coreAxioms a b H).L :=
  have : Small.{w} a := hs.1
  inferInstanceAs (Small.{w} (Σ i : a, (D.limShape i.val ⥤ SmallModel.{w} P)))

theorem small_coreAxioms_M (hs : (D.subset a b).IsSmall) (H : P ⥤ B) :
    Small.{w} (coreAxioms a b H).M :=
  have : Small.{w} b := hs.2
  inferInstanceAs (Small.{w} (Σ i : b, (D.colimShape i.val ⥤ SmallModel.{w} P)))

theorem isModel_coreAxioms_iff {X : Type u} [Category.{v} X] {H : P ⥤ B} (G : B ⥤ X) :
    (coreAxioms a b H).IsModel G ↔ IsDFunctor (D.subset a b) (H ⋙ G) := by
  constructor
  · rintro ⟨h₁, h₂⟩
    refine ⟨fun i => ⟨fun {F} => ?_⟩, fun i => ⟨fun {F} => ?_⟩⟩
    · have := h.hasLimitsOfShape i
      have : PreservesLimit (F ⋙ (equivSmallModel.{w} P).functor ⋙
          (equivSmallModel.{w} P).inverse) (H ⋙ G) :=
        preservesLimit_of_preserves_limit_cone (limit.isLimit _)
          (h₁ ⟨i, F ⋙ (equivSmallModel.{w} P).functor⟩).some
      exact preservesLimit_of_iso_diagram (H ⋙ G)
        (isoWhiskerLeft F (equivSmallModel.{w} P).unitIso.symm)
    · have := h.hasColimitsOfShape i
      have : PreservesColimit (F ⋙ (equivSmallModel.{w} P).functor ⋙
          (equivSmallModel.{w} P).inverse) (H ⋙ G) :=
        preservesColimit_of_preserves_colimit_cocone (colimit.isColimit _)
          (h₂ ⟨i, F ⋙ (equivSmallModel.{w} P).functor⟩).some
      exact preservesColimit_of_iso_diagram (H ⋙ G)
        (isoWhiskerLeft F (equivSmallModel.{w} P).unitIso.symm)
  · intro hG
    refine ⟨fun ⟨i, F⟩ => ?_, fun ⟨i, F⟩ => ?_⟩
    · have : HasLimitsOfShape (D.limShape i.val) P := h.hasLimitsOfShape i
      have : PreservesLimitsOfShape (D.limShape i.val) (H ⋙ G) := hG.1 i
      have t := isLimitOfPreserves (H ⋙ G)
        (limit.isLimit (F ⋙ (equivSmallModel.{w} P).inverse))
      exact ⟨t⟩
    · have : HasColimitsOfShape (D.colimShape i.val) P := h.hasColimitsOfShape i
      have : PreservesColimitsOfShape (D.colimShape i.val) (H ⋙ G) := hG.2 i
      have t := isColimitOfPreserves (H ⋙ G)
        (colimit.isColimit (F ⋙ (equivSmallModel.{w} P).inverse))
      exact ⟨t⟩

end CoreAxioms

/-! ## The steps -/

section Steps

variable {R : Type (w + 1)} [Category.{w} R]

/-- Every small family of objects is in a core. -/
theorem HasSmallPresentation.exists_isCore (h : HasSmallPresentation D R) {κ : Type w}
    (X : κ → R) : ∃ (a : Set D.LimIndex) (b : Set D.ColimIndex) (P : ObjectProperty R),
      IsCore D a b P ∧ ∀ k, P (X k) := by
  obtain ⟨A, _, S, j, _, _, h⟩ := h
  have h₀ : (D.subset ∅ ∅).IsSmall :=
    ⟨inferInstanceAs (Small.{w} (∅ : Set _)), inferInstanceAs (Small.{w} (∅ : Set _))⟩
  obtain ⟨a, b, hs, -, -, ha, hb, hX⟩ := h.exists_generated h₀ X
  exact ⟨a, b, _, h.isCore_generated hs ha hb, hX⟩

variable {a : Set D.LimIndex} {b : Set D.ColimIndex} {P : ObjectProperty R}

/-- An isomorphism between the restrictions to a core extends. -/
theorem IsCore.exists_iso (hP : IsCore D a b P) {X : Type (w + 1)} [Category.{w} X]
    [HasDLimits D X] {r r' : R ⥤ X} (hr : IsDFunctor D r) (hr' : IsDFunctor D r')
    (σ : P.ι ⋙ r ≅ P.ι ⋙ r') : ∃ τ : r ≅ r', whiskerLeft P.ι τ.hom = σ.hom := by
  obtain ⟨τ, hτ⟩ := (hP.bijective X r r' hr hr').2 σ.hom
  obtain ⟨τ', hτ'⟩ := (hP.bijective X r' r hr' hr).2 σ.inv
  refine ⟨⟨τ, τ', (hP.bijective X r r hr hr).1 ?_, (hP.bijective X r' r' hr' hr').1 ?_⟩, hτ⟩
  · change whiskerLeft P.ι τ ≫ whiskerLeft P.ι τ' = 𝟙 _
    exact (congrArg₂ (· ≫ ·) hτ hτ').trans σ.hom_inv_id
  · change whiskerLeft P.ι τ' ≫ whiskerLeft P.ι τ = 𝟙 _
    exact (congrArg₂ (· ≫ ·) hτ' hτ).trans σ.inv_hom_id

/-- The universal model of conditions on a core, as a functor on the whole category. -/
theorem IsCore.exists_lift_model (hP : IsCore D a b P)
    {S : Spec.{w, w + 1, w, w + 1, w + 1} D P.FullSubcategory}
    (hS : ∀ (X : Type (w + 1)) [Category.{w} X] (G : P.FullSubcategory ⥤ X), S.IsModel G →
      IsDFunctor (D.subset a b) G)
    {R' : Type (w + 1)} [Category.{w} R'] {j : P.FullSubcategory ⥤ R'}
    (h : IsUniversalModel S j) : ∃ F : R ⥤ R', IsDFunctor D F ∧ Nonempty (P.ι ⋙ F ≅ j) ∧
      (∀ (X : Type (w + 1)) [Category.{w} X] [HasDLimits D X] (ψ : R ⥤ X), IsDFunctor D ψ →
        S.IsModel (P.ι ⋙ ψ) → ∃ r : R' ⥤ X, IsDFunctor D r ∧ Nonempty (F ⋙ r ≅ ψ)) ∧
      ∀ (X : Type (w + 1)) [Category.{w} X] [HasDLimits D X], WhiskerBijective D F X := by
  have := h.hasDLimits
  obtain ⟨F, hF, ⟨c⟩⟩ := hP.exists_lift R' j (hS R' j h.isModel)
  refine ⟨F, hF, ⟨c⟩, fun X _ _ ψ hψ hm => ?_, fun X _ _ r r' hr hr' => ?_⟩
  · obtain ⟨r, hr, ⟨e⟩⟩ := h.exists_lift X _ hm
    obtain ⟨τ, -⟩ := hP.exists_iso (hF.comp D hr) hψ (isoWhiskerRight c r ≪≫ e)
    exact ⟨r, hr, ⟨τ⟩⟩
  · exact (Function.Bijective.of_comp_iff' (hP.bijective X (F ⋙ r) (F ⋙ r') (hF.comp D hr)
      (hF.comp D hr')) _).1 (((h.isUniversalFor X).of_iso c.symm).bijective r r' hr hr')

/-- The localisations of the categories with a small presentation. -/
theorem HasSmallPresentation.exists_isDLocalisation (h : HasSmallPresentation D R) {κ : Type w}
    (s : κ → Arrow R) : ∃ (R' : Type (w + 1)) (_ : Category.{w} R') (F : R ⥤ R'),
      HasSmallPresentation D R' ∧ IsDLocalisation D s F := by
  obtain ⟨a, b, P, hP, hX⟩ := h.exists_isCore (Sum.elim (fun k => (s k).left) fun k => (s k).right)
  have := hP.essentiallySmall
  have := hP.hasDLimits
  let s' (k : κ) : (⟨_, hX (.inl k)⟩ : P.FullSubcategory) ⟶ ⟨_, hX (.inr k)⟩ :=
    ObjectProperty.homMk (s k).hom
  let S : Spec D P.FullSubcategory := ⟨coreAxioms a b (𝟭 _),
    fun _ _ f => ∃ k, Arrow.mk f = Arrow.mk (s' k), fun _ _ _ _ => False⟩
  have hS (X : Type (w + 1)) [Category.{w} X] (G : P.FullSubcategory ⥤ X) :
      S.IsModel G ↔ IsDFunctor (D.subset a b) G ∧ ∀ k, IsIso (G.map (s' k)) := by
    refine ⟨fun h => ⟨(isModel_coreAxioms_iff G).1 h.ax, fun k => h.inv _ ⟨k, rfl⟩⟩,
      fun h => ⟨(isModel_coreAxioms_iff G).2 h.1, ?_, fun _ _ hf => hf.elim⟩⟩
    rintro x y f ⟨k, hk⟩
    cases hk
    exact h.2 k
  have : Small.{w} S.ax.L := small_coreAxioms_L hP.small _
  have : Small.{w} S.ax.M := small_coreAxioms_M hP.small _
  obtain ⟨R', _, j, hj, hR'⟩ := exists_isUniversalModel_hasSmallPresentation S
  obtain ⟨F, hF, ⟨c⟩, h₁, h₂⟩ := hP.exists_lift_model (fun X _ G hG => ((hS X G).1 hG).1) hj
  exact ⟨R', _, F, hR', hj.hasDLimits, hF, fun k =>
    (NatIso.isIso_map_iff c (s' k)).2 (((hS R' j).1 hj.isModel).2 k),
    fun X _ _ ψ hψ hs => h₁ X ψ hψ ((hS X _).2 ⟨hP.isDFunctor_ι.comp _ hψ.subset, hs⟩), h₂⟩

/-- The equalisations of the categories with a small presentation. -/
theorem HasSmallPresentation.exists_isDEqualisation (h : HasSmallPresentation D R) {κ : Type w}
    {x y : κ → R} (f g : ∀ k, x k ⟶ y k) :
    ∃ (R' : Type (w + 1)) (_ : Category.{w} R') (F : R ⥤ R'),
      HasSmallPresentation D R' ∧ IsDEqualisation D f g F := by
  obtain ⟨a, b, P, hP, hX⟩ := h.exists_isCore (Sum.elim x y)
  have := hP.essentiallySmall
  have := hP.hasDLimits
  let f' (k : κ) : (⟨_, hX (.inl k)⟩ : P.FullSubcategory) ⟶ ⟨_, hX (.inr k)⟩ :=
    ObjectProperty.homMk (f k)
  let g' (k : κ) : (⟨_, hX (.inl k)⟩ : P.FullSubcategory) ⟶ ⟨_, hX (.inr k)⟩ :=
    ObjectProperty.homMk (g k)
  let S : Spec D P.FullSubcategory := ⟨coreAxioms a b (𝟭 _), fun _ _ _ => False,
    fun _ _ p q => ∃ k, Arrow.mk p = Arrow.mk (f' k) ∧ Arrow.mk q = Arrow.mk (g' k)⟩
  have hS (X : Type (w + 1)) [Category.{w} X] (G : P.FullSubcategory ⥤ X) :
      S.IsModel G ↔ IsDFunctor (D.subset a b) G ∧ ∀ k, G.map (f' k) = G.map (g' k) := by
    refine ⟨fun h => ⟨(isModel_coreAxioms_iff G).1 h.ax, fun k => h.rel _ _ ⟨k, rfl, rfl⟩⟩,
      fun h => ⟨(isModel_coreAxioms_iff G).2 h.1, fun _ hf => hf.elim, ?_⟩⟩
    rintro x y p q ⟨k, hp, hq⟩
    cases hp
    cases eq_of_heq (heq_of_mk_eq hq)
    exact h.2 k
  have : Small.{w} S.ax.L := small_coreAxioms_L hP.small _
  have : Small.{w} S.ax.M := small_coreAxioms_M hP.small _
  obtain ⟨R', _, j, hj, hR'⟩ := exists_isUniversalModel_hasSmallPresentation S
  obtain ⟨F, hF, ⟨c⟩, h₁, h₂⟩ := hP.exists_lift_model (fun X _ G hG => ((hS X G).1 hG).1) hj
  refine ⟨R', _, F, hR', hj.hasDLimits, hF, fun k => ?_,
    fun X _ _ ψ hψ hs => h₁ X ψ hψ ((hS X _).2 ⟨hP.isDFunctor_ι.comp _ hψ.subset, hs⟩), h₂⟩
  have e₁ := c.hom.naturality (f' k)
  have e₂ := c.hom.naturality (g' k)
  rw [((hS R' j).1 hj.isModel).2 k, ← e₂] at e₁
  exact (cancel_mono (c.hom.app _)).1 e₁

/-- The adjunctions of arrows to the categories with a small presentation. -/
theorem HasSmallPresentation.exists_isArrowAdjunction (h : HasSmallPresentation D R) {κ : Type w}
    (x y : κ → R) : ∃ (R' : Type (w + 1)) (_ : Category.{w} R') (F : R ⥤ R')
      (γ : ∀ k, F.obj (x k) ⟶ F.obj (y k)),
      HasSmallPresentation D R' ∧ IsArrowAdjunction D x y F γ := by
  obtain ⟨a, b, P, hP, hX⟩ := h.exists_isCore (Sum.elim x y)
  have := hP.essentiallySmall
  have := hP.hasDLimits
  let x' (k : κ) : P.FullSubcategory := ⟨x k, hX (.inl k)⟩
  let y' (k : κ) : P.FullSubcategory := ⟨y k, hX (.inr k)⟩
  let S : Spec D (Spans x' y') := ⟨coreAxioms a b (Spans.incl x' y'),
    fun _ _ f => ∃ k, Arrow.mk f = Arrow.mk (Spans.fst (a := x') (b := y') k),
    fun _ _ _ _ => False⟩
  have hS (X : Type (w + 1)) [Category.{w} X] (G : Spans x' y' ⥤ X) : S.IsModel G ↔
      IsDFunctor (D.subset a b) (Spans.incl x' y' ⋙ G) ∧
        ∀ k, IsIso (G.map (Spans.fst (a := x') (b := y') k)) := by
    refine ⟨fun h => ⟨(isModel_coreAxioms_iff G).1 h.ax, fun k => h.inv _ ⟨k, rfl⟩⟩,
      fun h => ⟨(isModel_coreAxioms_iff G).2 h.1, ?_, fun _ _ hf => hf.elim⟩⟩
    rintro x y f ⟨k, hk⟩
    cases hk
    exact h.2 k
  have : Small.{w} S.ax.L := small_coreAxioms_L hP.small _
  have : Small.{w} S.ax.M := small_coreAxioms_M hP.small _
  obtain ⟨R', _, j, hj, hR'⟩ := exists_isUniversalModel_hasSmallPresentation S
  have := hj.hasDLimits
  have hfst := ((hS R' j).1 hj.isModel).2
  obtain ⟨F, hF, ⟨c⟩⟩ := hP.exists_lift R' (Spans.incl x' y' ⋙ j) ((hS R' j).1 hj.isModel).1
  let γ' (k : κ) : j.obj (.of (x' k)) ⟶ j.obj (.of (y' k)) :=
    inv (j.map (Spans.fst k)) ≫ j.map (Spans.snd k)
  let γ (k : κ) : F.obj (x k) ⟶ F.obj (y k) :=
    c.hom.app (x' k) ≫ γ' k ≫ c.inv.app (y' k)
  have hγ (k : κ) : γ k ≫ c.hom.app (y' k) = c.hom.app (x' k) ≫ γ' k := by
    simp only [γ, Category.assoc]
    rw [Iso.inv_hom_id_app]
    exact congrArg (_ ≫ ·) (Category.comp_id _)
  refine ⟨R', _, F, γ, hR', hj.hasDLimits, hF, fun X _ _ ψ β hψ => ?_,
    fun X _ _ r r' hr hr' σ τ hστ => ?_, fun X _ _ r r' σ hr hr' hσ => ?_⟩
  · obtain ⟨r, hr, ⟨e⟩⟩ := hj.exists_lift X (Spans.desc (P.ι ⋙ ψ) β)
      ((hS X _).2 ⟨hP.isDFunctor_ι.comp _ hψ.subset, fun k => by
        change IsIso ((P.ι ⋙ ψ).map (𝟙 (x' k)))
        infer_instance⟩)
    obtain ⟨τ, hτ⟩ := hP.exists_iso (hF.comp D hr) hψ
      (isoWhiskerRight c r ≪≫ isoWhiskerLeft (Spans.incl x' y') e)
    have hτ' (p : P.FullSubcategory) :
        τ.hom.app p.obj = r.map (c.hom.app p) ≫ e.hom.app (.of p) := NatTrans.congr_app hτ p
    refine ⟨r, τ, hr, fun k => ?_⟩
    have h₁ := e.hom.naturality (Spans.fst (a := x') (b := y') k)
    have h₂ := e.hom.naturality (Spans.snd (a := x') (b := y') k)
    have e₁ : (Spans.desc (P.ι ⋙ ψ) β).map (Spans.fst (a := x') (b := y') k) = 𝟙 _ :=
      (P.ι ⋙ ψ).map_id _
    have e₂ : (Spans.desc (P.ι ⋙ ψ) β).map (Spans.snd (a := x') (b := y') k) = β k :=
      (congrArg (β k ≫ ·) ((P.ι ⋙ ψ).map_id _)).trans (Category.comp_id _)
    rw [e₁] at h₁
    rw [e₂] at h₂
    have h₃ : r.map (γ' k) ≫ e.hom.app (.of (y' k)) = e.hom.app (.of (x' k)) ≫ β k := by
      rw [r.map_comp, r.map_inv, Category.assoc, IsIso.inv_comp_eq]
      refine h₂.trans ?_
      rw [← Category.assoc]
      exact congrArg (· ≫ β k) ((Category.comp_id _).symm.trans h₁.symm)
    have hx : τ.hom.app (x k) = _ := hτ' (x' k)
    have hy : τ.hom.app (y k) = _ := hτ' (y' k)
    rw [hx, hy, Category.assoc, ← h₃, ← Category.assoc, ← Category.assoc,
      ← r.map_comp, ← r.map_comp, hγ]
  · refine (hj.bijective X r r' hr hr').1 (NatTrans.ext (funext fun z => ?_))
    have key (p : P.FullSubcategory) : σ.app (j.obj (.of p)) = τ.app (j.obj (.of p)) := by
      have h₁ : σ.app (F.obj p.obj) = τ.app (F.obj p.obj) := NatTrans.congr_app hστ p.obj
      rw [← cancel_epi (r.map (c.hom.app p))]
      exact (σ.naturality (c.hom.app p)).trans ((congrArg (· ≫ _) h₁).trans
        (τ.naturality (c.hom.app p)).symm)
    cases z with
    | of p => exact key p
    | new k =>
      change σ.app _ = τ.app _
      rw [← cancel_mono (r'.map (j.map (Spans.fst k))), ← σ.naturality, ← τ.naturality, key]
  · have (k : κ) : IsIso ((j ⋙ r').map (Spans.fst (a := x') (b := y') k)) :=
      inferInstanceAs (IsIso (r'.map (j.map (Spans.fst k))))
    let σ₀ : Spans.incl x' y' ⋙ j ⋙ r ⟶ Spans.incl x' y' ⋙ j ⋙ r' :=
      whiskerRight c.inv r ≫ whiskerLeft P.ι σ ≫ whiskerRight c.hom r'
    have hσ₀ (p : P.FullSubcategory) :
        r.map (c.hom.app p) ≫ σ₀.app p = σ.app p.obj ≫ r'.map (c.hom.app p) := by
      change r.map (c.hom.app p) ≫ r.map (c.inv.app p) ≫ σ.app p.obj ≫ r'.map (c.hom.app p) = _
      rw [← Category.assoc, ← r.map_comp, Iso.hom_inv_id_app, r.map_id, Category.id_comp]
    have hσ' (k : κ) : r.map (γ k) ≫ σ.app (y' k).obj = σ.app (x' k).obj ≫ r'.map (γ k) := hσ k
    have hγσ (k : κ) : r.map (γ' k) ≫ σ₀.app (y' k) = σ₀.app (x' k) ≫ r'.map (γ' k) := by
      rw [← cancel_epi (r.map (c.hom.app (x' k))), ← Category.assoc, ← r.map_comp, ← hγ,
        r.map_comp, Category.assoc, hσ₀, ← Category.assoc, hσ' k, Category.assoc, ← r'.map_comp,
        hγ, r'.map_comp]
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hσ₀ (x' k)).symm).trans
        (Category.assoc _ _ _))
    let σ' : j ⋙ r ⟶ j ⋙ r' := Spans.homMk σ₀ fun k => by
      have := hγσ k
      rw [r.map_comp, r'.map_comp, r.map_inv, r'.map_inv, Category.assoc,
        IsIso.inv_comp_eq] at this
      refine this.trans ?_
      simp only [Category.assoc]
      rfl
    obtain ⟨τ, hτ⟩ := (hj.bijective X r r' hr hr').2 σ'
    refine ⟨τ, (hP.bijective X (F ⋙ r) (F ⋙ r') (hF.comp D hr) (hF.comp D hr')).1
      (NatTrans.ext (funext fun p => ?_))⟩
    have h₁ : τ.app (j.obj (.of p)) = σ₀.app p := NatTrans.congr_app hτ (.of p)
    change τ.app (F.obj p.obj) = σ.app p.obj
    rw [← cancel_mono (r'.map (c.hom.app p)), ← hσ₀, ← h₁]
    exact (τ.naturality (c.hom.app p)).symm

variable (D) in
/-- The envelopes of the small sets have a small presentation. -/
theorem exists_isEnvelope_hasSmallPresentation (I : Type w) :
    ∃ (E : Type (w + 1)) (_ : Category.{w} E) (j : Discrete I ⥤ E),
      HasSmallPresentation D E ∧ IsEnvelope D j := by
  let S : Spec.{w, w + 1, w, w, w + 1} D (Discrete I) :=
    ⟨Axioms.none _ _, fun _ _ _ => False, fun _ _ _ _ => False⟩
  have : Small.{w} S.ax.L := inferInstanceAs (Small.{w} PEmpty)
  have : Small.{w} S.ax.M := inferInstanceAs (Small.{w} PEmpty)
  obtain ⟨E, _, j, h, hE⟩ := exists_isUniversalModel_hasSmallPresentation S
  exact ⟨E, _, j, hE, h.hasDLimits, fun C _ _ G => h.exists_lift C G
    ⟨⟨fun l => l.elim, fun m => m.elim⟩, fun _ hf => hf.elim, fun _ _ hf => hf.elim⟩,
    h.bijective⟩

variable (D) in
/-- **The rules for every class `D`**: the envelopes of the small sets, the adjunctions of arrows,
the equalisations and the localisations exist for the categories with a small presentation, and have
a small presentation. -/
theorem hasRules_hasSmallPresentation :
    HasRules.{w, w + 1, w, w + 1} D (fun R _ => HasSmallPresentation D R) where
  envelope := exists_isEnvelope_hasSmallPresentation D
  arrowAdjunction _ _ _ x y h := h.exists_isArrowAdjunction x y
  equalisation _ _ _ _ _ f g h := h.exists_isDEqualisation f g
  localisation _ _ _ s h := h.exists_isDLocalisation s

end Steps

end

end Buffalo.RelativeLimits
