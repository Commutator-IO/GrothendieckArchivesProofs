/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.CellularCategories
public import Buffalo.CategoryTheory.AccessibleGeneration
import Grothendieck.Attr

/-!
# Lifts of a basic sequence along a faithful functor

Let `D` be any class of limits and colimits, `E` a category of `Cat_D` with a basic family
`i : I → E`, and `V : P ⥤ E` a faithful `D`-functor. Suppose that `P` has a class `Fr` of objects,
the free ones, such that every morphism `V A ⟶ V B` between free objects comes from `P`, that every
object of `E` is the image of a free object, and that the free objects are stable under the limits
and colimits of `D` with fewer than `κ` vertices. If the regular cardinal `κ` is large enough,
which only depends on the basic sequence, then `V` has a section which is a `D`-functor.

The section is built along the basic sequence. No sketch and no hypothesis on `D` are needed: the
data of the steps form a small set of objects, each of which is reached from `I` by operations with
fewer than `κ` vertices, by condition (G).

## Main results

* `Bounded`: the objects reached from a family by the operations with fewer than `κ` vertices;
* `ConditionG.exists_bounded`: condition (G) gives a cardinal for each object;
* `exists_transfer`: the uniqueness of the lifts;
* `IsDBasic.exists_section`: the theorem.
-/

set_option backward.isDefEq.respectTransparency false

@[expose] public section

universe t v u u₀ v₀

open CategoryTheory Limits Functor Cardinal

namespace Buffalo.RelativeLimits

noncomputable section

variable {D : ShapeClass.{v, t}}

/-! ## Operations of bounded size -/

section Bounded

variable {R : Type u} [Category.{v} R] {I : Type v}

/-- `X` is in every class of objects which contains the `b x`, and is stable under isomorphism and
under the limits and colimits of `D` with fewer than `κ` vertices. -/
def Bounded (D : ShapeClass.{v, t}) (κ : Cardinal.{v}) (b : I → R) : ObjectProperty R := fun X =>
  ∀ P : ObjectProperty R, P.IsClosedUnderIsomorphisms → (∀ x, P (b x)) →
    (∀ k, HasCardinalLT (D.limShape k) κ → P.IsClosedUnderLimitsOfShape (D.limShape k)) →
    (∀ k, HasCardinalLT (D.colimShape k) κ → P.IsClosedUnderColimitsOfShape (D.colimShape k)) →
    P X

variable {b : I → R}

theorem Bounded.mono {κ κ' : Cardinal.{v}} (h : κ ≤ κ') {X : R} (hX : Bounded D κ b X) :
    Bounded D κ' b X := fun P h₁ h₂ h₃ h₄ =>
  hX P h₁ h₂ (fun k hk => h₃ k (hk.of_le h)) (fun k hk => h₄ k (hk.of_le h))

/-- Under condition (G) every object is reached by operations of bounded size. -/
theorem ConditionG.exists_bounded (hb : ConditionG D b) (X : R) :
    ∃ κ : Cardinal.{v}, Bounded D κ b X := by
  refine hb (fun X => ∃ κ : Cardinal.{v}, Bounded D κ b X) ⟨fun {X Y} e ⟨κ, h⟩ => ⟨κ, ?_⟩⟩
    (fun x => ⟨0, fun P _ h _ _ => h x⟩) (fun k => ⟨fun X ⟨p⟩ => ?_⟩) (fun k => ⟨fun X ⟨p⟩ => ?_⟩) X
  · exact fun P h₁ h₂ h₃ h₄ => P.prop_of_iso e (h P h₁ h₂ h₃ h₄)
  · choose f hf using p.prop_diag_obj
    obtain ⟨κ, -, h₁, h₂⟩ := Buffalo.Topos.Part06.exists_regular_ge f (D.limShape k)
    refine ⟨κ, fun P h₃ h₄ h₅ h₆ => ?_⟩
    have := h₅ k h₂
    exact P.prop_of_isLimit p.isLimit fun j => (hf j).mono (h₁ j) P h₃ h₄ h₅ h₆
  · choose f hf using p.prop_diag_obj
    obtain ⟨κ, -, h₁, h₂⟩ := Buffalo.Topos.Part06.exists_regular_ge f (D.colimShape k)
    refine ⟨κ, fun P h₃ h₄ h₅ h₆ => ?_⟩
    have := h₆ k h₂
    exact P.prop_of_isColimit p.isColimit fun j => (hf j).mono (h₁ j) P h₃ h₄ h₅ h₆

/-- A bound for a small family of objects. -/
theorem ConditionG.exists_bounded_family (hb : ConditionG D b) {T : Type v} (X : T → R) :
    ∃ κ : Cardinal.{v}, ∀ x, Bounded D κ b (X x) := by
  choose f hf using fun x => hb.exists_bounded (X x)
  obtain ⟨κ, -, h, -⟩ := Buffalo.Topos.Part06.exists_regular_ge f PUnit
  exact ⟨κ, fun x => (hf x).mono (h x)⟩

variable {R' : Type u} [Category.{v} R']

/-- A step whose data have their sources and targets in the class `W`. -/
def IsStepIn (D : ShapeClass.{v, t}) (W : ObjectProperty R) (F : R ⥤ R') : Prop :=
  (∃ (κ : Type v) (s : κ → Arrow R), (∀ k, W (s k).left ∧ W (s k).right) ∧
    IsDLocalisation D s F) ∨
  (∃ (κ : Type v) (a b : κ → R) (f g : ∀ k, a k ⟶ b k), IsDEqualisation D f g F) ∨
  ∃ (κ : Type v) (a b : κ → R) (γ : ∀ k, F.obj (a k) ⟶ F.obj (b k)),
    (∀ k, W (a k) ∧ W (b k)) ∧ IsArrowAdjunction D a b F γ

theorem IsStep.exists_isStepIn (hb : ConditionG D b) {F : R ⥤ R'} (h : IsStep D F) :
    ∃ κ₀ : Cardinal.{v}, ∀ κ ≥ κ₀, IsStepIn D (Bounded D κ b) F := by
  rcases h with ⟨T, s, h⟩ | ⟨T, a, a', f, g, h⟩ | ⟨T, a, a', γ, h⟩
  · obtain ⟨κ₀, h₀⟩ := hb.exists_bounded_family
      (Sum.elim (fun k => (s k).left) fun k => (s k).right)
    exact ⟨κ₀, fun κ hκ => .inl ⟨T, s, fun k => ⟨(h₀ (.inl k)).mono hκ, (h₀ (.inr k)).mono hκ⟩, h⟩⟩
  · exact ⟨0, fun κ _ => .inr (.inl ⟨T, a, a', f, g, h⟩)⟩
  · obtain ⟨κ₀, h₀⟩ := hb.exists_bounded_family (Sum.elim a a')
    exact ⟨κ₀, fun κ hκ => .inr (.inr ⟨T, a, a', γ,
      fun k => ⟨(h₀ (.inl k)).mono hκ, (h₀ (.inr k)).mono hκ⟩, h⟩)⟩

end Bounded

/-! ## Free objects -/

variable {P : Type u} [Category.{v} P] {E : Type u} [Category.{v} E] (V : P ⥤ E)

/-- A class of free objects for `V : P ⥤ E`, up to the cardinal `κ`. -/
structure IsFreeClass (D : ShapeClass.{v, t}) (κ : Cardinal.{v}) (Fr : ObjectProperty P) :
    Prop where
  iso : Fr.IsClosedUnderIsomorphisms
  exists_map {A B : P} (hA : Fr A) (hB : Fr B) (f : V.obj A ⟶ V.obj B) : ∃ g, V.map g = f
  exists_obj (X : E) : ∃ A, Fr A ∧ Nonempty (V.obj A ≅ X)
  limits (k : D.LimIndex) : HasCardinalLT (D.limShape k) κ →
    Fr.IsClosedUnderLimitsOfShape (D.limShape k)
  colimits (k : D.ColimIndex) : HasCardinalLT (D.colimShape k) κ →
    Fr.IsClosedUnderColimitsOfShape (D.colimShape k)

variable {V} {κ : Cardinal.{v}} {Fr : ObjectProperty P}

section

variable {R : Type u} [Category.{v} R] {I : Type v} {b : I → R}

theorem Bounded.free (hF : IsFreeClass V D κ Fr) {F : R ⥤ P} (h : IsDFunctor D F)
    (hb : ∀ x, Fr (F.obj (b x))) {X : R} (hX : Bounded D κ b X) : Fr (F.obj X) := by
  have := hF.iso
  exact hX (Fr.inverseImage F) inferInstance hb
    (fun k hk => have := hF.limits k hk; have := h.1 k; inferInstance)
    (fun k hk => have := hF.colimits k hk; have := h.2 k; inferInstance)

/-- The uniqueness of the lifts: a transformation between the images in `E` of two `D`-functors
`R ⥤ P`, which send a family with condition (G) to free objects, comes from `P`. -/
theorem exists_transfer [V.Faithful] (hV : IsDFunctor D V) (hF : IsFreeClass V D κ Fr)
    (hb : ConditionG D b) {F F' : R ⥤ P} (h : IsDFunctor D F) (h' : IsDFunctor D F')
    (hf : ∀ x, Fr (F.obj (b x))) (hf' : ∀ x, Fr (F'.obj (b x))) (σ : F ⋙ V ⟶ F' ⋙ V) :
    ∃ τ : F ⟶ F', ∀ X, V.map (τ.app X) = σ.app X := by
  have key : ∀ X, ∃ g : F.obj X ⟶ F'.obj X, V.map g = σ.app X := by
    refine hb (fun X => ∃ g : F.obj X ⟶ F'.obj X, V.map g = σ.app X) ⟨fun {X Y} e ⟨g, hg⟩ => ?_⟩
      (fun x => hF.exists_map (hf x) (hf' x) _) (fun k => ⟨fun X ⟨p⟩ => ?_⟩)
      (fun k => ⟨fun X ⟨p⟩ => ?_⟩)
    · refine ⟨F.map e.inv ≫ g ≫ F'.map e.hom, ?_⟩
      have h₁ : V.map (F.map e.hom) ≫ σ.app Y = σ.app X ≫ V.map (F'.map e.hom) :=
        σ.naturality e.hom
      rw [V.map_comp, V.map_comp, hg, ← h₁, ← V.map_comp_assoc, ← F.map_comp, e.inv_hom_id,
        F.map_id, V.map_id, Category.id_comp]
    · choose g hg using p.prop_diag_obj
      have := h'.1 k
      have := hV.1 k
      let c := isLimitOfPreserves F' p.isLimit
      let c' := isLimitOfPreserves V c
      have hn (j : D.limShape k) (j' : D.limShape k) (a : j ⟶ j') :
          V.map (F.map (p.diag.map a)) ≫ σ.app _ = σ.app _ ≫ V.map (F'.map (p.diag.map a)) :=
        σ.naturality (p.diag.map a)
      let d : Cone (p.diag ⋙ F') :=
        { pt := F.obj X
          π :=
            { app := fun j => F.map (p.π.app j) ≫ g j
              naturality := fun j j' a => V.map_injective (by
                have h₁ := p.π.naturality a
                replace h₁ : p.π.app j' = p.π.app j ≫ p.diag.map a :=
                  (Category.id_comp _).symm.trans h₁
                change V.map (𝟙 _ ≫ F.map (p.π.app j') ≫ g j') =
                  V.map ((F.map (p.π.app j) ≫ g j) ≫ F'.map (p.diag.map a))
                rw [Category.id_comp, V.map_comp, V.map_comp, V.map_comp, hg, hg, h₁, F.map_comp,
                  V.map_comp, Category.assoc, Category.assoc, hn]) } }
      refine ⟨c.lift d, c'.hom_ext fun j => ?_⟩
      have h₂ : c.lift d ≫ F'.map (p.π.app j) = F.map (p.π.app j) ≫ g j := c.fac d j
      change V.map _ ≫ V.map (F'.map (p.π.app j)) = σ.app X ≫ V.map (F'.map (p.π.app j))
      rw [← V.map_comp, h₂, V.map_comp, hg]
      exact σ.naturality (p.π.app j)
    · choose g hg using p.prop_diag_obj
      have := h.2 k
      have := hV.2 k
      let c := isColimitOfPreserves F p.isColimit
      let c' := isColimitOfPreserves V c
      have hn (j : D.colimShape k) (j' : D.colimShape k) (a : j ⟶ j') :
          V.map (F.map (p.diag.map a)) ≫ σ.app _ = σ.app _ ≫ V.map (F'.map (p.diag.map a)) :=
        σ.naturality (p.diag.map a)
      let d : Cocone (p.diag ⋙ F) :=
        { pt := F'.obj X
          ι :=
            { app := fun j => g j ≫ F'.map (p.ι.app j)
              naturality := fun j j' a => V.map_injective (by
                have h₁ := p.ι.naturality a
                replace h₁ : p.diag.map a ≫ p.ι.app j' = p.ι.app j :=
                  h₁.trans (Category.comp_id _)
                change V.map (F.map (p.diag.map a) ≫ g j' ≫ F'.map (p.ι.app j')) =
                  V.map ((g j ≫ F'.map (p.ι.app j)) ≫ 𝟙 _)
                rw [Category.comp_id, V.map_comp, V.map_comp, V.map_comp, hg, hg, ← h₁,
                  F'.map_comp, V.map_comp, ← Category.assoc, hn, Category.assoc]) } }
      refine ⟨c.desc d, c'.hom_ext fun j => ?_⟩
      have h₂ : F.map (p.ι.app j) ≫ c.desc d = g j ≫ F'.map (p.ι.app j) := c.fac d j
      change V.map (F.map (p.ι.app j)) ≫ V.map _ = V.map (F.map (p.ι.app j)) ≫ σ.app X
      rw [← V.map_comp, h₂, V.map_comp, hg]
      exact (σ.naturality (p.ι.app j)).symm
  choose g hg using key
  exact ⟨{ app := g
           naturality := fun X Y f => V.map_injective (by
             rw [V.map_comp, V.map_comp, hg, hg]
             exact σ.naturality f) }, hg⟩

/-- The same for isomorphisms. -/
theorem exists_transfer_iso [V.Faithful] (hV : IsDFunctor D V) (hF : IsFreeClass V D κ Fr)
    (hb : ConditionG D b) {F F' : R ⥤ P} (h : IsDFunctor D F) (h' : IsDFunctor D F')
    (hf : ∀ x, Fr (F.obj (b x))) (hf' : ∀ x, Fr (F'.obj (b x))) (σ : F ⋙ V ≅ F' ⋙ V) :
    ∃ τ : F ≅ F', ∀ X, V.map (τ.hom.app X) = σ.hom.app X := by
  obtain ⟨τ, hτ⟩ := exists_transfer hV hF hb h h' hf hf' σ.hom
  obtain ⟨τ', hτ'⟩ := exists_transfer hV hF hb h' h hf' hf σ.inv
  refine ⟨⟨τ, τ', ?_, ?_⟩, hτ⟩
  · ext X
    refine V.map_injective ?_
    rw [NatTrans.comp_app, V.map_comp, hτ, hτ', NatTrans.id_app, V.map_id]
    exact σ.hom_inv_id_app X
  · ext X
    refine V.map_injective ?_
    rw [NatTrans.comp_app, V.map_comp, hτ, hτ', NatTrans.id_app, V.map_id]
    exact σ.inv_hom_id_app X

/-- `G : R ⥤ E` has a lift to `P` which is a `D`-functor and sends the `b x` to free objects. -/
def HasFreeLift (D : ShapeClass.{v, t}) (V : P ⥤ E) (Fr : ObjectProperty P) (b : I → R)
    (G : R ⥤ E) : Prop :=
  ∃ F : R ⥤ P, IsDFunctor D F ∧ (∀ x, Fr (F.obj (b x))) ∧ Nonempty (F ⋙ V ≅ G)

end

/-- Two `D`-functors with isomorphic restrictions are isomorphic. -/
theorem WhiskerBijective.nonempty_iso' {R₀ : Type u₀} [Category.{v₀} R₀] {R : Type u}
    [Category.{v} R] {F : R₀ ⥤ R} (hF : WhiskerBijective D F E) {G H : R ⥤ E}
    (hG : IsDFunctor D G) (hH : IsDFunctor D H) (e : F ⋙ G ≅ F ⋙ H) : Nonempty (G ≅ H) := by
  obtain ⟨α, hα⟩ := (hF G H hG hH).2 e.hom
  obtain ⟨β, hβ⟩ := (hF H G hH hG).2 e.inv
  dsimp only at hα hβ
  refine ⟨⟨α, β, (hF G G hG hG).1 ?_, (hF H H hH hH).1 ?_⟩⟩
  · change whiskerLeft F (α ≫ β) = whiskerLeft F (𝟙 G)
    rw [whiskerLeft_comp, hα, hβ, e.hom_inv_id, whiskerLeft_id']
  · change whiskerLeft F (β ≫ α) = whiskerLeft F (𝟙 H)
    rw [whiskerLeft_comp, hα, hβ, e.inv_hom_id, whiskerLeft_id']

/-! ## The stages -/

section Stages

variable {R R' : Type u} [Category.{v} R] [Category.{v} R'] {I : Type v} [HasDLimits D P]
  [HasDLimits D E] (hV : IsDFunctor D V) (hF : IsFreeClass V D κ Fr)

include hV hF

/-- The envelope. -/
theorem IsEnvelope.hasFreeLift {j : Discrete I ⥤ R} (hj : IsEnvelope D j) {G : R ⥤ E}
    (hG : IsDFunctor D G) : HasFreeLift D V Fr (fun x => j.obj ⟨x⟩) G := by
  have := hF.iso
  choose A hA e using fun x => hF.exists_obj (G.obj (j.obj ⟨x⟩))
  obtain ⟨r, hr, ⟨i⟩⟩ := hj.exists_lift P (Discrete.functor A)
  refine ⟨r, hr, fun x => Fr.prop_of_iso (i.app ⟨x⟩).symm (hA x), ?_⟩
  exact (hj.bijective E).nonempty_iso' (hr.comp D hV) hG
    (Discrete.natIso fun x => V.mapIso (i.app x) ≪≫ (e x.as).some)

/-- The steps. -/
theorem IsStepIn.hasFreeLift [V.Faithful] {b : I → R} {L : R ⥤ R'}
    (hL : IsStepIn D (Bounded D κ b) L) {G : R' ⥤ E} (hG : IsDFunctor D G)
    (h : HasFreeLift D V Fr b (L ⋙ G)) : HasFreeLift D V Fr (fun x => L.obj (b x)) G := by
  have := hF.iso
  obtain ⟨F, hFD, hf, ⟨φ⟩⟩ := h
  rcases hL with ⟨T, s, hs, h⟩ | ⟨T, a, a', f, g, h⟩ | ⟨T, a, a', γ, hs, h⟩
  · obtain ⟨r, hr, ⟨e⟩⟩ := h.exists_lift P F hFD fun k => by
      have h₁ := (hs k).1.free hF hFD hf
      have h₂ := (hs k).2.free hF hFD hf
      have := h.isIso_map k
      have h₃ : IsIso ((F ⋙ V).map (s k).hom) :=
        (NatIso.isIso_map_iff φ (s k).hom).2 (inferInstanceAs (IsIso (G.map (L.map (s k).hom))))
      obtain ⟨m, hm⟩ := hF.exists_map h₂ h₁ (inv ((F ⋙ V).map (s k).hom))
      exact ⟨m, V.map_injective (by
          rw [V.map_comp, hm, V.map_id]
          exact IsIso.hom_inv_id ((F ⋙ V).map (s k).hom)),
        V.map_injective (by
          rw [V.map_comp, hm, V.map_id]
          exact IsIso.inv_hom_id ((F ⋙ V).map (s k).hom))⟩
    exact ⟨r, hr, fun x => Fr.prop_of_iso (e.app _).symm (hf x),
      (h.bijective E).nonempty_iso' (hr.comp D hV) hG
        ((Functor.associator _ _ _).symm ≪≫ isoWhiskerRight e V ≪≫ φ)⟩
  · obtain ⟨r, hr, ⟨e⟩⟩ := h.exists_lift P F hFD fun k => V.map_injective (by
      have h₁ : V.map (F.map (f k)) ≫ φ.hom.app _ = φ.hom.app _ ≫ G.map (L.map (f k)) :=
        φ.hom.naturality _
      have h₂ : V.map (F.map (g k)) ≫ φ.hom.app _ = φ.hom.app _ ≫ G.map (L.map (g k)) :=
        φ.hom.naturality _
      rw [← cancel_mono (φ.hom.app _), h₁, h₂, h.map_eq])
    exact ⟨r, hr, fun x => Fr.prop_of_iso (e.app _).symm (hf x),
      (h.bijective E).nonempty_iso' (hr.comp D hV) hG
        ((Functor.associator _ _ _).symm ≪≫ isoWhiskerRight e V ≪≫ φ)⟩
  · choose β hβ using fun k => hF.exists_map ((hs k).1.free hF hFD hf) ((hs k).2.free hF hFD hf)
      (φ.hom.app (a k) ≫ G.map (γ k) ≫ φ.inv.app (a' k))
    obtain ⟨r, e, hr, he⟩ := h.exists_lift P F β hFD
    let σ : L ⋙ r ⋙ V ≅ L ⋙ G :=
      (Functor.associator _ _ _).symm ≪≫ isoWhiskerRight e V ≪≫ φ
    have hσ (X : R) : σ.hom.app X = V.map (e.hom.app X) ≫ φ.hom.app X := Category.id_comp _
    have hσ₁ (k : T) : (r ⋙ V).map (γ k) ≫ σ.hom.app (a' k) = σ.hom.app (a k) ≫ G.map (γ k) := by
      rw [hσ, hσ, Functor.comp_map, ← V.map_comp_assoc, he, V.map_comp, hβ]
      simp only [Category.assoc]
      refine congrArg (V.map (e.hom.app (a k)) ≫ ·) (congrArg (φ.hom.app (a k) ≫ ·) ?_)
      exact (congrArg (G.map (γ k) ≫ ·) (φ.inv_hom_id_app (a' k))).trans (Category.comp_id _)
    have hσ₂ (k : T) : G.map (γ k) ≫ σ.inv.app (a' k) = σ.inv.app (a k) ≫ (r ⋙ V).map (γ k) := by
      rw [← cancel_epi (σ.hom.app (a k)), ← Category.assoc, ← hσ₁, Category.assoc,
        σ.hom_inv_id_app, σ.hom_inv_id_app_assoc]
      exact Category.comp_id _
    have hrV := hr.comp D hV
    obtain ⟨α, hα⟩ := h.surjective E _ _ σ.hom hrV hG hσ₁
    obtain ⟨α', hα'⟩ := h.surjective E _ _ σ.inv hG hrV hσ₂
    refine ⟨r, hr, fun x => Fr.prop_of_iso (e.app _).symm (hf x), ⟨α, α',
      h.injective E _ _ hrV hrV ?_, h.injective E _ _ hG hG ?_⟩⟩
    · change whiskerLeft L (α ≫ α') = whiskerLeft L (𝟙 _)
      rw [whiskerLeft_comp, hα, hα', σ.hom_inv_id, whiskerLeft_id']
    · change whiskerLeft L (α' ≫ α) = whiskerLeft L (𝟙 _)
      rw [whiskerLeft_comp, hα, hα', σ.inv_hom_id, whiskerLeft_id']

section Limit

variable {K : Type u₀} [SmallCategory K] {Ψ : K ⥤ Cat.{v, u}} {Q : Grothendieck Ψ ⥤ R}
  {G : R ⥤ E} {b : I → R}

omit hV hF [HasDLimits D P] [HasDLimits D E] in
/-- The image of a transition morphism, for a pseudo-cocone. -/
theorem isIso_transition (hQ : IsPseudoCoconeD D Ψ Q) {k l : K} (f : k ⟶ l) :
    IsIso (whiskerRight (Grothendieck.ιNatTrans f) (Q ⋙ G)) :=
  have (X : Ψ.obj k) : IsIso ((whiskerRight (Grothendieck.ιNatTrans f) (Q ⋙ G)).app X) := by
    have := hQ.1 ((Grothendieck.ιNatTrans f).app X) (inferInstanceAs (IsIso (𝟙 _)))
    exact inferInstanceAs (IsIso (G.map (Q.map ((Grothendieck.ιNatTrans f).app X))))
  NatIso.isIso_of_isIso_app _

/-- The 2-colimits: the lifts on the stages are compatible, because they are unique. -/
theorem IsBicolimitD.hasFreeLift [V.Faithful] (hQ : IsBicolimitD D Ψ R Q) (hG : IsDFunctor D G)
    (hΨ : ∀ {k l : K} (f : k ⟶ l), IsDFunctor D (Ψ.map f).toFunctor) (b' : ∀ k, I → Ψ.obj k)
    (hb' : ∀ k, ConditionG D (b' k)) (e : ∀ k x, Q.obj ⟨k, b' k x⟩ ≅ b x)
    (he : ∀ {k l : K} (f : k ⟶ l) x, (Ψ.map f).toFunctor.obj (b' k x) = b' l x) (k₀ : K)
    (h : ∀ k, HasFreeLift D V Fr (b' k) (Grothendieck.ι Ψ k ⋙ Q ⋙ G)) :
    HasFreeLift D V Fr b G := by
  have := hF.iso
  choose F hFD hf φ using h
  replace φ k := (φ k).some
  have hτ {k l : K} (f : k ⟶ l) : ∃ τ : F k ≅ (Ψ.map f).toFunctor ⋙ F l, ∀ X,
      V.map (τ.hom.app X) = (φ k).hom.app X ≫ G.map (Q.map ((Grothendieck.ιNatTrans f).app X)) ≫
        (φ l).inv.app ((Ψ.map f).toFunctor.obj X) := by
    have := isIso_transition (G := G) hQ.isPseudoCocone f
    exact exists_transfer_iso hV hF (hb' k) (hFD k) ((hΨ f).comp D (hFD l)) (hf k)
      (fun x => by
        change Fr ((F l).obj ((Ψ.map f).toFunctor.obj (b' k x)))
        rw [he]
        exact hf l x)
      (φ k ≪≫ asIso (whiskerRight (Grothendieck.ιNatTrans f) (Q ⋙ G)) ≪≫
        isoWhiskerLeft (Ψ.map f).toFunctor (φ l).symm)
  choose τ hτ using @hτ
  let m {p q : Grothendieck Ψ} (f : p ⟶ q) :
      (F p.base).obj p.fiber ⟶ (F q.base).obj q.fiber :=
    (τ f.base).hom.app p.fiber ≫ (F q.base).map f.fiber
  have hm {p q : Grothendieck Ψ} (f : p ⟶ q) : V.map (m f) =
      (φ p.base).hom.app p.fiber ≫ G.map (Q.map f) ≫ (φ q.base).inv.app q.fiber := by
    have h₁ : (Grothendieck.ιNatTrans f.base).app p.fiber ≫ (Grothendieck.ι Ψ q.base).map f.fiber =
        f := by
      refine Grothendieck.ext _ _ (Category.comp_id _) ?_
      change eqToHom _ ≫ eqToHom _ ≫ (Ψ.map (𝟙 _)).toFunctor.map (𝟙 _) ≫ eqToHom _ ≫ f.fiber = _
      exact (eqToHom_trans₃ _ _ _ _ rfl _).trans (Category.id_comp _)
    have h₂ : (φ q.base).inv.app _ ≫ V.map ((F q.base).map f.fiber) =
        G.map (Q.map ((Grothendieck.ι Ψ q.base).map f.fiber)) ≫ (φ q.base).inv.app _ :=
      ((φ q.base).inv.naturality f.fiber).symm
    change V.map (_ ≫ _) = _
    rw [V.map_comp, hτ, Category.assoc, Category.assoc, h₂, ← G.map_comp_assoc, ← Q.map_comp]
    exact congrArg (fun t => (φ p.base).hom.app p.fiber ≫ G.map (Q.map t) ≫ _) h₁
  let H : Grothendieck Ψ ⥤ P :=
    { obj := fun p => (F p.base).obj p.fiber
      map := m
      map_id := fun p => V.map_injective (by
        refine (hm (𝟙 p)).trans ?_
        rw [show G.map (Q.map (𝟙 p)) = 𝟙 _ from (Q ⋙ G).map_id p, V.map_id]
        exact (congrArg (_ ≫ ·) (Category.id_comp _)).trans ((φ p.base).hom_inv_id_app p.fiber))
      map_comp := fun {p q r} f g => V.map_injective (by
        refine (hm (f ≫ g)).trans ?_
        rw [V.map_comp, hm f, hm g, show Q.map (f ≫ g) = _ from Q.map_comp f g, G.map_comp,
          Category.assoc, Category.assoc, Category.assoc]
        refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_)
        exact ((φ q.base).inv_hom_id_app_assoc q.fiber _).symm) }
  have hH : IsPseudoCoconeD D Ψ H := by
    refine ⟨fun {p q} f hf => ?_, fun k => (hFD k).of_iso D
      (show F k ≅ Grothendieck.ι Ψ k ⋙ H from NatIso.ofComponents (fun X => Iso.refl _)
        (fun {X Y} g => V.map_injective ?_))⟩
    · exact inferInstanceAs (IsIso ((τ f.base).hom.app p.fiber ≫ (F q.base).map f.fiber))
    · have h₁ : V.map ((F k).map g) ≫ (φ k).hom.app Y =
          (φ k).hom.app X ≫ G.map (Q.map ((Grothendieck.ι Ψ k).map g)) := (φ k).hom.naturality g
      change V.map ((F k).map g ≫ 𝟙 _) = V.map (𝟙 _ ≫ m ((Grothendieck.ι Ψ k).map g))
      rw [Category.comp_id, Category.id_comp, hm, ← Category.assoc]
      change _ = (_ ≫ _) ≫ (φ k).inv.app Y
      refine Eq.trans ?_ (congrArg (· ≫ (φ k).inv.app Y) h₁)
      rw [Category.assoc]
      exact ((congrArg (_ ≫ ·) ((φ k).hom_inv_id_app Y)).trans (Category.comp_id _)).symm
  obtain ⟨r, hr, ⟨i⟩⟩ := hQ.exists_lift P H hH
  refine ⟨r, hr, fun x => Fr.prop_of_iso ((i.app ⟨k₀, b' k₀ x⟩).symm ≪≫ r.mapIso (e k₀ x))
    (hf k₀ x), ?_⟩
  refine (hQ.bijective E).nonempty_iso' (hr.comp D hV) hG
    ((Functor.associator _ _ _).symm ≪≫ isoWhiskerRight i V ≪≫
      NatIso.ofComponents (fun p => (φ p.base).app p.fiber) (fun {p q} f => ?_))
  change V.map (m f) ≫ (φ q.base).hom.app q.fiber = (φ p.base).hom.app p.fiber ≫ G.map (Q.map f)
  rw [hm, Category.assoc, Category.assoc]
  exact congrArg (_ ≫ ·) ((congrArg (_ ≫ ·) ((φ q.base).inv_hom_id_app q.fiber)).trans
    (Category.comp_id _))

end Limit

end Stages

/-! ## The theorem -/

namespace BasicSequence

attribute [local instance] linearOrder orderBot orderTop succOrder wellFoundedLT

variable {I : Type v} {i : I → E} (s : BasicSequence D i)

/-- The functor from a stage to the end. -/
def toEnd (j : s.J) : s.Φ.obj j ⥤ E := (s.Φ.map (homOfLE le_top)).toFunctor ⋙ s.equiv.functor

theorem isDFunctor_toEnd (j : s.J) : IsDFunctor D (s.toEnd j) :=
  (s.isDFunctor _).comp D ⟨fun _ => inferInstance, fun _ => inferInstance⟩

theorem comp_toEnd {j j' : s.J} (h : j ⟶ j') :
    (s.Φ.map h).toFunctor ⋙ s.toEnd j' = s.toEnd j := by
  rw [toEnd, toEnd, ← Functor.assoc, ← Cat.Hom.comp_toFunctor, ← s.Φ.map_comp]
  rfl

/-- The functors to the end have a lift on every stage. -/
theorem hasFreeLift [V.Faithful] [HasDLimits D P] [HasDLimits D E] (hV : IsDFunctor D V)
    (hF : IsFreeClass V D κ Fr) (hs : ∀ (j : s.J) (_ : ¬ IsMax j), IsStepIn D
      (Bounded D κ (s.stage j)) (s.Φ.map (homOfLE (Order.le_succ j))).toFunctor) (j : s.J) :
    HasFreeLift D V Fr (s.stage j) (s.toEnd j) := by
  have hstage {j j' : s.J} (h : j ⟶ j') (x : I) :
      (s.Φ.map h).toFunctor.obj (s.stage j x) = s.stage j' x := obj_map_comp_eq _ _ _ _ _
  induction j using SuccOrder.limitRecOn with
  | isMin j hj =>
    obtain rfl := hj.eq_bot
    have h := s.isEnvelope.hasFreeLift hV hF (s.isDFunctor_toEnd ⊥)
    have h₁ : s.stage ⊥ = fun x => s.base.obj ⟨x⟩ := funext fun x => by simp [stage]
    rwa [h₁]
  | succ j hj ih =>
    have h := (hs j hj).hasFreeLift hV hF (s.isDFunctor_toEnd _) (by rwa [s.comp_toEnd])
    have h₁ : s.stage (Order.succ j) =
        fun x => (s.Φ.map (homOfLE (Order.le_succ j))).toFunctor.obj (s.stage j x) :=
      funext fun x => (hstage _ x).symm
    rwa [h₁]
  | isSuccLimit j hj ih =>
    refine IsBicolimitD.hasFreeLift hV hF (s.isBicolimit j hj) (s.isDFunctor_toEnd j)
      (fun f => s.isDFunctor _) (fun k => s.stage k.val) (fun k => s.conditionG_stage k.val)
      (fun k x => eqToIso (hstage _ x)) (fun f x => hstage _ x) ⟨⊥, hj.bot_lt⟩ (fun k => ?_)
    have h := ih k.val k.property
    rw [← s.comp_toEnd (homOfLE k.property.le)] at h
    obtain ⟨F, h₁, h₂, ⟨φ⟩⟩ := h
    let Ψ : Set.Iio j ⥤ Cat.{v, u} := (Set.principalSegIio j).monotone.functor ⋙ s.Φ
    let c : Cocone Ψ := (Set.principalSegIio j).cocone s.Φ
    let ζ : (c.ι.app k).toFunctor ≅ Grothendieck.ι Ψ k ⋙ coconeFunctor Ψ c :=
      NatIso.ofComponents (fun X => Iso.refl _) (fun {X Y} g => (Category.comp_id _).trans
        ((coconeFunctor_map_ι c k g).symm.trans (Category.id_comp _).symm))
    exact ⟨F, h₁, h₂, ⟨φ ≪≫ isoWhiskerRight ζ (s.toEnd j)⟩⟩

/-- The data of all the steps are bounded by one cardinal. -/
theorem exists_isStepIn : ∃ κ₀ : Cardinal.{v}, ∀ κ ≥ κ₀, ∀ (j : s.J) (_ : ¬ IsMax j), IsStepIn D
    (Bounded D κ (s.stage j)) (s.Φ.map (homOfLE (Order.le_succ j))).toFunctor := by
  have h (j : s.J) : ∃ κ₀ : Cardinal.{v}, ∀ κ ≥ κ₀, ¬ IsMax j → IsStepIn D
      (Bounded D κ (s.stage j)) (s.Φ.map (homOfLE (Order.le_succ j))).toFunctor := by
    by_cases hj : IsMax j
    · exact ⟨0, fun _ _ h => (h hj).elim⟩
    · obtain ⟨κ₀, h₀⟩ := (s.isStep j hj).exists_isStepIn (s.conditionG_stage j)
      exact ⟨κ₀, fun κ hκ _ => h₀ κ hκ⟩
  choose f hf using h
  obtain ⟨κ₀, -, h₀, -⟩ := Buffalo.Topos.Part06.exists_regular_ge f PUnit
  exact ⟨κ₀, fun κ hκ j hj => hf j κ ((h₀ j).trans hκ) hj⟩

include s in
/-- The theorem for a given basic sequence, see `IsDBasic.exists_section`. -/
theorem exists_section [HasDLimits D E] (X : E) :
    ∃ κ₀ : Cardinal.{v}, ∀ κ ≥ κ₀, ∀ (P : Type u) [Category.{v} P] [HasDLimits D P]
      (V : P ⥤ E) [V.Faithful] (Fr : ObjectProperty P), IsDFunctor D V → IsFreeClass V D κ Fr →
        ∃ F : E ⥤ P, IsDFunctor D F ∧ Fr (F.obj X) ∧ Nonempty (F ⋙ V ≅ 𝟭 E) := by
  obtain ⟨κ₁, h₁⟩ := s.exists_isStepIn
  obtain ⟨κ₂, h₂⟩ := (s.conditionG_stage (⊤ : s.J)).exists_bounded (s.equiv.inverse.obj X)
  refine ⟨max κ₁ κ₂, fun κ hκ P _ _ V _ Fr hV hF => ?_⟩
  have := hF.iso
  obtain ⟨F, hFD, hf, ⟨φ⟩⟩ := s.hasFreeLift hV hF (h₁ κ ((le_max_left _ _).trans hκ)) ⊤
  refine ⟨s.equiv.inverse ⋙ F, IsDFunctor.comp D ⟨fun _ => inferInstance, fun _ => inferInstance⟩
    hFD, (h₂.mono ((le_max_right _ _).trans hκ)).free hF hFD hf, ⟨?_⟩⟩
  have h₃ : s.toEnd (⊤ : s.J) = s.equiv.functor := by
    have h₄ : homOfLE (le_top : (⊤ : s.J) ≤ ⊤) = 𝟙 _ := rfl
    rw [BasicSequence.toEnd, h₄, s.Φ.map_id]
    rfl
  exact Functor.associator _ _ _ ≪≫ isoWhiskerLeft _ (φ ≪≫ eqToIso h₃) ≪≫ s.equiv.counitIso

end BasicSequence

/-- Let `i : I → E` be basic, and let `X` be an object of `E`. There is a cardinal `κ₀` such that,
for every `κ ≥ κ₀` and every faithful `D`-functor `V : P ⥤ E` with a class `Fr` of free objects up
to `κ`, there is a `D`-functor `F : E ⥤ P` which is a section of `V`, up to isomorphism, and such
that `F X` is free. -/
theorem IsDBasic.exists_section [HasDLimits D E] {I : Type v} {i : I → E} (hi : IsDBasic D i)
    (X : E) : ∃ κ₀ : Cardinal.{v}, ∀ κ ≥ κ₀, ∀ (P : Type u) [Category.{v} P] [HasDLimits D P]
      (V : P ⥤ E) [V.Faithful] (Fr : ObjectProperty P), IsDFunctor D V → IsFreeClass V D κ Fr →
        ∃ F : E ⥤ P, IsDFunctor D F ∧ Fr (F.obj X) ∧ Nonempty (F ⋙ V ≅ 𝟭 E) :=
  hi.some.exists_section X

end

end Buffalo.RelativeLimits
