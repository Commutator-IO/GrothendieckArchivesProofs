/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.OppositeAlgebraic
import Grothendieck.Attr

/-!
# Morphisms of theories and restriction to a smaller 2-category

Let `D₀` and `D` be two classes of limits, and let `j : R ⥤ R'` be the envelope of a category `R`
of `Cat_{D₀}` under the limits of `D`, keeping those of `D₀`: `R'` represents the restriction to
`Cat_D` of the theory represented by `R`. By the 2-Yoneda lemma, the morphisms of theories
`T_R ⟶ T_S` are the `D₀`-functors `S ⥤ R`, and restriction is composition with `j`.

The lectures say that restriction `Hom(T_R, T_S) ⥤ Hom(T'_R, T'_S)` is in general neither
faithful, nor full, nor essentially surjective, for 2-categories of categories which are not
specified. Here:

* when `D₀` and `D` contain limits only, `j` is fully faithful (`fullyFaithful_of_limits`), hence
  restriction is faithful and full (`restriction_full_faithful`), for all `R` and `S`;
* it is not essentially surjective in general, for `D₀` empty and `D` the small limits
  (`restriction_not_essSurj`).

These two statements and their proofs are ours, not the lecturer's.

## References

* the Buffalo lectures on topos theory (1973), video `4gynb9uTEE4`, 3:01:55
-/

@[expose] public section

universe w t t₀ v u₁

open CategoryTheory Limits Functor

namespace Buffalo.RelativeLimits

noncomputable section

section Limits

variable {D₀ : ShapeClass.{w, t₀}} {D : ShapeClass.{w, t}} [IsEmpty D₀.ColimIndex]
  [IsEmpty D.ColimIndex]

/-- A covariant representable functor commutes with limits. -/
theorem isDFunctor_coyoneda (D : ShapeClass.{w, t}) [IsEmpty D.ColimIndex] {R : Type u₁}
    [Category.{v} R] (x : R) : IsDFunctor D (coyoneda.obj (.op x)) :=
  ⟨fun _ => inferInstance, fun i => isEmptyElim i⟩

instance hasDLimits_type (D : ShapeClass.{v, t}) : HasDLimits D (Type v) :=
  ⟨fun _ => inferInstance, fun _ => inferInstance⟩

end Limits

section FullyFaithful

variable {D₀ : ShapeClass.{v, t₀}} {D : ShapeClass.{v, t}} [IsEmpty D₀.ColimIndex]
  [IsEmpty D.ColimIndex] {R R' : Type (v + 1)} [Category.{v} R] [Category.{v} R'] {j : R ⥤ R'}

/-- The action of `j` on the arrows from `x`. -/
def mapFrom (j : R ⥤ R') (x : R) :
    coyoneda.obj (.op x) ⟶ j ⋙ coyoneda.obj (.op (j.obj x)) where
  app _ := TypeCat.ofHom fun g => j.map g
  naturality _ _ f := by ext g; exact j.map_comp g f

/-- When only limits are considered, a category `R` of `Cat_{D₀}` is a full subcategory of its
envelope in `Cat_D`: the functors `Hom(x, -)` and the elements of `Hom(j x, j y)` are extended by
the universal property. -/
theorem bijective_map_of_limits (h : IsRelativeEnvelope D₀ D j) (x y : R) :
    Function.Bijective (j.map : (x ⟶ y) → (j.obj x ⟶ j.obj y)) := by
  obtain ⟨H, hH, ⟨e⟩⟩ :=
    h.exists_lift (Type v) (coyoneda.obj (.op x)) (isDFunctor_coyoneda D₀ x)
  let σ : j ⋙ H ⟶ j ⋙ coyoneda.obj (.op (j.obj x)) :=
    e.hom ≫ mapFrom j x
  obtain ⟨α, hα⟩ := (h.bijective (Type v) H _ hH (isDFunctor_coyoneda D (j.obj x))).2 σ
  let ξ : H.obj (j.obj x) := e.inv.app x (𝟙 x)
  have hξ {z : R} (f : x ⟶ z) : e.hom.app z (H.map (j.map f) ξ) = f := by
    refine (NatTrans.naturality_apply e.hom f ξ).trans ?_
    have : e.hom.app x ξ = 𝟙 x := by simp [ξ]
    rw [this]
    exact Category.id_comp f
  have hσ {z : R} (a : H.obj (j.obj z)) : α.app (j.obj z) a = j.map (e.hom.app z a) :=
    congrArg (fun t => (t.app z) a) hα
  have hξ' {z : R'} (φ : j.obj x ⟶ z) : α.app z (H.map φ ξ) = φ := by
    refine (NatTrans.naturality_apply α φ ξ).trans ?_
    have : e.hom.app x ξ = 𝟙 x := by simp [ξ]
    rw [hσ, this, CategoryTheory.Functor.map_id]
    exact Category.id_comp φ
  constructor
  · intro f g hfg
    rw [← hξ f, ← hξ g, hfg]
  · intro φ
    exact ⟨e.hom.app y (H.map φ ξ), (hσ _).symm.trans (hξ' φ)⟩

/-- When only limits are considered, `j` is fully faithful. -/
theorem fullyFaithful_of_limits (h : IsRelativeEnvelope D₀ D j) : j.Full ∧ j.Faithful :=
  ⟨⟨fun φ => (bijective_map_of_limits h _ _).2 φ⟩,
    ⟨fun hfg => (bijective_map_of_limits h _ _).1 hfg⟩⟩

/-- Restriction of the morphisms of theories `T_R ⟶ T_S`, which are the `D₀`-functors `S ⥤ R`, to
the `D₀`-functors `S ⥤ R'`. -/
def restriction (S : Type (v + 1)) [Category.{v} S] (hj : IsDFunctor D₀ j) :
    DFunctor D₀ S R ⥤ DFunctor D₀ S R' where
  obj r := ⟨r.obj ⋙ j, r.property.comp D₀ hj⟩
  map τ := ObjectProperty.homMk (Functor.whiskerRight τ.hom j)
  map_id _ := ObjectProperty.hom_ext _ (Functor.whiskerRight_id' _)
  map_comp _ _ := ObjectProperty.hom_ext _ (Functor.whiskerRight_comp _ _ _)

/-- 4gynb9uTEE4-10915 (3:01:55) [cex], corrected: when only limits are considered, restriction to
`Cat_D` is faithful and full on the morphisms between the theories represented by `R` and `S`. The
statement and the proof are ours. -/
@[buffalo "4gynb9uTEE4-10915"]
theorem restriction_full_faithful (h : IsRelativeEnvelope D₀ D j) (S : Type (v + 1))
    [Category.{v} S] :
    (restriction S h.isDFunctor).Full ∧ (restriction S h.isDFunctor).Faithful := by
  obtain ⟨_, _⟩ := fullyFaithful_of_limits h
  refine ⟨⟨fun {r s} τ => ?_⟩, ⟨fun {r s τ τ'} e => ?_⟩⟩
  · let W := (Functor.FullyFaithful.ofFullyFaithful j).whiskeringRight S
    exact ⟨ObjectProperty.homMk (W.preimage (X := r.obj) (Y := s.obj) τ.hom),
      ObjectProperty.hom_ext _ (W.map_preimage (X := r.obj) (Y := s.obj) τ.hom)⟩
  · exact ObjectProperty.hom_ext _ (NatTrans.ext (funext fun x => j.map_injective
      (congrArg (fun t => t.hom.app x) e)))

end FullyFaithful

/-! ## Restriction is not essentially surjective -/

section NotEssSurj

/-- The empty category, in a large universe. -/
inductive EmptyCat : Type (v + 1)

instance : Category.{v} EmptyCat.{v} where
  Hom _ _ := PUnit
  id _ := .unit
  comp _ _ := .unit

/-- The point, in a large universe. -/
inductive PointCat : Type (v + 1)
  | pt

instance : Category.{v} PointCat.{v} where
  Hom _ _ := PUnit
  id _ := .unit
  comp _ _ := .unit

instance (x y : PointCat.{v}) : Unique (x ⟶ y) := inferInstanceAs (Unique PUnit)

/-- The functor from the empty category. -/
def fromEmpty (C : Type u₁) [Category.{v} C] : EmptyCat.{v} ⥤ C where
  obj x := x.casesOn
  map {x _} _ := x.casesOn
  map_id x := x.casesOn
  map_comp {x _ _} _ _ := x.casesOn

/-- In the point, every cone is a limit cone. -/
def pointIsLimit {J : Type v} [SmallCategory J] {F : J ⥤ PointCat.{v}} (c : Cone F) :
    IsLimit c where
  lift _ := default
  fac _ _ := Subsingleton.elim _ _
  uniq _ _ _ := Subsingleton.elim _ _

/-- A limit cone of an empty diagram is terminal. -/
def isTerminalOfEmpty {C : Type u₁} [Category.{v} C] {F : Discrete PEmpty.{v + 1} ⥤ C}
    {c : Cone F} (hc : IsLimit c) : IsTerminal c.pt :=
  IsTerminal.ofUniqueHom (fun Y => hc.lift ⟨Y, ⟨fun x => x.as.elim, fun x => x.as.elim⟩⟩)
    fun _ _ => hc.hom_ext fun x => x.as.elim

/-- The envelope of the empty category under small limits is the point. -/
theorem empty_isRelativeEnvelope : IsRelativeEnvelope ShapeClass.empty.{v, v + 1}
    ShapeClass.limits.{v} (fromEmpty PointCat.{v}) where
  hasDLimits := ⟨fun _ => ⟨fun F => ⟨⟨⟨⟨.pt, ⟨fun _ => default, fun _ _ _ => rfl⟩⟩,
    pointIsLimit _⟩⟩⟩⟩, fun i => i.elim⟩
  isDFunctor := isDFunctor_empty _
  exists_lift C _ _ G _ := by
    have := (hasDLimits_limits_iff C).1 inferInstance
    let T : C := limit ((Discrete.functor PEmpty.elim : Discrete PEmpty.{v + 1} ⥤ C))
    have hT : IsTerminal T := isTerminalOfEmpty (limit.isLimit _)
    refine ⟨(Functor.const _).obj T, ⟨fun i => ⟨fun {F} => ⟨fun {c} _ => ⟨?_⟩⟩⟩,
      fun i => i.elim⟩, ⟨NatIso.ofComponents (fun x => x.casesOn) fun {x _} _ => by cases x⟩⟩
    exact ⟨fun s => hT.from _, fun _ _ => hT.hom_ext _ _, fun _ _ _ => hT.hom_ext _ _⟩
  bijective C _ _ r r' _ hr' := by
    have := (isDFunctor_limits_iff r').1 hr'
    have ht (x : PointCat.{v}) : IsTerminal (r'.obj x) :=
      isTerminalOfEmpty (c := r'.mapCone (F := Discrete.functor PEmpty.elim)
        ⟨x, ⟨fun x => x.as.elim, fun x => x.as.elim⟩⟩) (isLimitOfPreserves r' (pointIsLimit _))
    constructor
    · intro τ τ' _
      ext x
      exact (ht x).hom_ext _ _
    · intro σ
      exact ⟨⟨fun x => (ht x).from _, fun _ _ _ => (ht _).hom_ext _ _⟩,
        NatTrans.ext (funext fun x => x.casesOn)⟩

/-- 4gynb9uTEE4-10915 (3:01:55) [cex] Restriction is not essentially surjective in general: for `D₀`
empty and `D` the small limits, let `R` be empty and `S` be the point; there is no morphism
`T_R ⟶ T_S`, and there is one after restriction. The example is ours. -/
@[buffalo "4gynb9uTEE4-10915"]
theorem restriction_not_essSurj : ¬ (restriction PointCat.{v}
    empty_isRelativeEnvelope.{v}.isDFunctor).EssSurj := by
  intro h
  obtain ⟨r, -⟩ := h.mem_essImage ⟨𝟭 _, isDFunctor_empty _⟩
  exact (r.obj.obj .pt).casesOn

end NotEssSurj

end

end Buffalo.RelativeLimits
