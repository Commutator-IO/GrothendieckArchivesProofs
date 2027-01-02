/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.AccessibleSubcategories
public import Mathlib.CategoryTheory.Inserter.Limits
public import Mathlib.CategoryTheory.Presentable.Comma
public import Mathlib.CategoryTheory.Limits.Pi
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
import Grothendieck.Attr

/-!
# Buffalo, topos theory: inserters, equifiers and iso-comma categories of accessible categories

Let `G`, `H : A ⥤ B` be accessible functors between accessible categories. We prove that the
following categories are accessible:

* the full subcategory of the `x` such that `α.app x` is an isomorphism, for `α : G ⟶ H`
  (`isIsoAt_isAccessibleCategory`);
* the full subcategory of the `x` such that `α.app x = β.app x`, for `α`, `β : G ⟶ H`
  (`equalAt_isAccessibleCategory`);
* the category of the pairs `(x, φ : G x ⟶ H x)`, Mathlib's `Inserter G H`
  (`inserter_isAccessibleCategory`);
* the category of the triples `(x, y, φ : F x ≅ G y)`, Mathlib's `CategoricalPullback F G`, for
  accessible functors `F : A ⥤ B` and `G : C ⥤ B` (`categoricalPullback_isAccessibleCategory`).

With the small products (`pi_isAccessibleCategory`) these are the ingredients of the 2-limits of
accessible categories, entry 4gynb9uTEE4-4931 of `docs/buffalo-topos/index.tex`. The statements of
this file are not entries of the index.

## References

* the Buffalo lectures on topos theory (1973), video `4gynb9uTEE4`, 1:22:11
* [Makkai, M. and Paré, R., *Accessible categories: the foundations of categorical model
  theory*][Makkai_Pare_1989], 5.1
-/

@[expose] public section

universe w v u u₁ u₂ u₃

open CategoryTheory Limits Opposite Functor Cardinal

namespace Buffalo.Topos.Envelope

noncomputable section

namespace FunctorAccessible

/-! ## Arrows from a presentable object to `G x` -/

section Factorization

variable (κ : Cardinal.{w}) [Fact κ.IsRegular] {A : Type u₁} [Category.{w} A]
  [IsCardinalAccessibleCategory A κ]

/-- The inclusion of the small category of `κ`-presentable objects. -/
local notation "𝐢" => smallPresentableι κ

/-- Every object is a `κ`-filtered colimit of `κ`-presentable objects, indexed by a functor with
values in the small category of these. -/
theorem exists_presentation (x : A) :
    ∃ (J : Type w) (_ : SmallCategory J) (_ : IsCardinalFiltered J κ)
      (D : J ⥤ SmallPresentable κ A) (c : Cocone (D ⋙ 𝐢 A)), Nonempty (IsColimit c) ∧ c.pt = x := by
  obtain ⟨J, _, _, ⟨p⟩⟩ := (smallPresentableι_generator κ A).exists_colimitsOfShape x
  let D : J ⥤ (isCardinalPresentable A κ).FullSubcategory :=
    (isCardinalPresentable A κ).lift p.diag (fun j =>
      (smallPresentableι_generator κ A).le_isCardinalPresentable _ (p.prop_diag_obj j))
  let e : (D ⋙ (equivSmallModel _).functor) ⋙ 𝐢 A ≅ p.diag :=
    isoWhiskerRight (isoWhiskerLeft D (equivSmallModel _).unitIso.symm)
      (isCardinalPresentable A κ).ι
  exact ⟨J, inferInstance, inferInstance, D ⋙ (equivSmallModel _).functor,
    (Cocone.precompose e.hom).obj (Cocone.mk _ p.ι),
    ⟨(IsColimit.precomposeHomEquiv e _).symm p.isColimit⟩, rfl⟩

variable {κ}
variable {B : Type u₂} [Category.{w} B] (G : A ⥤ B) [G.IsCardinalAccessible κ]
  {q : B} [IsCardinalPresentable q κ]

theorem exists_over (x : A) : ∃ p, Nonempty ((𝐢 A).obj p ⟶ x) := by
  obtain ⟨J, _, _, D, c, ⟨hc⟩, rfl⟩ := exists_presentation κ x
  have := IsCardinalFiltered.nonempty J κ
  exact ⟨D.obj (Classical.arbitrary J), ⟨c.ι.app _⟩⟩

theorem exists_factorization {x : A} {p : SmallPresentable κ A} (ξ : (𝐢 A).obj p ⟶ x)
    (η : q ⟶ G.obj x) : ∃ (p' : SmallPresentable κ A) (v : p ⟶ p') (ξ' : (𝐢 A).obj p' ⟶ x)
      (η' : q ⟶ G.obj ((𝐢 A).obj p')), (𝐢 A).map v ≫ ξ' = ξ ∧ η' ≫ G.map ξ' = η := by
  obtain ⟨J, _, _, D, c, ⟨hc⟩, rfl⟩ := exists_presentation κ x
  have := smallPresentable_isCardinalPresentable κ A p
  have := G.preservesColimitsOfShape_of_isCardinalAccessible κ J
  obtain ⟨j₀, ξ₀, rfl⟩ := IsCardinalPresentable.exists_hom_of_isColimit κ hc ξ
  obtain ⟨j, a, η', hη⟩ := IsCardinalPresentable.exists_hom_above_of_isColimit κ
    (isColimitOfPreserves G hc) η j₀
  refine ⟨D.obj j, (𝐢 A).preimage ξ₀ ≫ D.map a, c.ι.app j, η', ?_, hη⟩
  rw [Functor.map_comp, Functor.map_preimage, Category.assoc]
  exact congrArg (ξ₀ ≫ ·) (c.w a)

theorem exists_equalization {x : A} {p : SmallPresentable κ A} (ξ : (𝐢 A).obj p ⟶ x)
    (η η' : q ⟶ G.obj ((𝐢 A).obj p)) (h : η ≫ G.map ξ = η' ≫ G.map ξ) :
    ∃ (p' : SmallPresentable κ A) (v : p ⟶ p') (ξ' : (𝐢 A).obj p' ⟶ x),
      (𝐢 A).map v ≫ ξ' = ξ ∧ η ≫ G.map ((𝐢 A).map v) = η' ≫ G.map ((𝐢 A).map v) := by
  obtain ⟨J, _, _, D, c, ⟨hc⟩, rfl⟩ := exists_presentation κ x
  have := smallPresentable_isCardinalPresentable κ A p
  have := G.preservesColimitsOfShape_of_isCardinalAccessible κ J
  obtain ⟨j₀, ξ₀, rfl⟩ := IsCardinalPresentable.exists_hom_of_isColimit κ hc ξ
  obtain ⟨j, a, ha⟩ := IsCardinalPresentable.exists_eq_of_isColimit' κ
    (isColimitOfPreserves G hc) (η ≫ G.map ξ₀) (η' ≫ G.map ξ₀) (by
      simpa only [Category.assoc, ← G.map_comp, Functor.mapCocone_ι_app] using h)
  refine ⟨D.obj j, (𝐢 A).preimage ξ₀ ≫ D.map a, c.ι.app j, ?_, ?_⟩
  · rw [Functor.map_comp, Functor.map_preimage, Category.assoc]
    exact congrArg (ξ₀ ≫ ·) (c.w a)
  · rw [Functor.map_comp, Functor.map_preimage, G.map_comp, ← Category.assoc, ← Category.assoc]
    exact ha

end Factorization

/-! ## Inverters and equifiers -/

section Inverter

variable {A : Type u₁} [Category.{w} A] {B : Type u₂} [Category.{w} B] {G H : A ⥤ B}

/-- The objects at which a natural transformation is an isomorphism. -/
def isIsoAt (α : G ⟶ H) : ObjectProperty A := fun x => IsIso (α.app x)

/-- The objects at which two natural transformations are equal. -/
def equalAt (α β : G ⟶ H) : ObjectProperty A := fun x => α.app x = β.app x

variable (κ : Cardinal.{w}) [Fact κ.IsRegular] [IsCardinalAccessibleCategory A κ]
  [IsCardinalAccessibleCategory B κ] [G.IsCardinalAccessible κ] [H.IsCardinalAccessible κ]

/-- The inclusion of the small category of `κ`-presentable objects. -/
local notation "𝐢" => smallPresentableι κ

variable {κ} in
theorem ext_of_presentable {y z : B} {f g : y ⟶ z}
    (h : ∀ (q : SmallPresentable κ B) (η : (𝐢 B).obj q ⟶ y), η ≫ f = η ≫ g) : f = g := by
  refine (nerve κ B).map_injective ?_
  ext d η
  exact h d.unop η

variable {κ} in
theorem isIso_of_presentable {y z : B} {f : y ⟶ z}
    (h : ∀ (q : SmallPresentable κ B) (ζ : (𝐢 B).obj q ⟶ z), ∃ η, η ≫ f = ζ)
    (h' : ∀ (q : SmallPresentable κ B) (η η' : (𝐢 B).obj q ⟶ y), η ≫ f = η' ≫ f → η = η') :
    IsIso f := by
  refine @isIso_of_reflects_iso _ _ _ _ _ _ f (nerve κ B) ?_ _
  refine (NatTrans.isIso_iff_isIso_app _).2 (fun d => ?_)
  rw [isIso_iff_bijective]
  exact ⟨fun η η' e => h' d.unop η η' e, fun ζ => h d.unop ζ⟩

variable (α β : G ⟶ H)

variable (G) in
/-- The arrows from a `κ`-presentable object to `G p`, `p` being `κ`-presentable. -/
abbrev ArrowsTo : Type w := Σ (q : SmallPresentable κ B) (p : SmallPresentable κ A),
  ((𝐢 B).obj q ⟶ G.obj ((𝐢 A).obj p))

/-- The arrows along which `ζ` lifts to `G`. -/
def liftArrows (ω : ArrowsTo H κ) (p' : SmallPresentable κ A) (v : ω.2.1 ⟶ p') : Prop :=
  ∃ η : (𝐢 B).obj ω.1 ⟶ G.obj ((𝐢 A).obj p'), η ≫ α.app _ = ω.2.2 ≫ H.map ((𝐢 A).map v)

/-- The pairs of arrows from a `κ`-presentable object to `G p` with the same image in `H p`. -/
abbrev PairsTo : Type w := Σ (q : SmallPresentable κ B) (p : SmallPresentable κ A),
  {z : ((𝐢 B).obj q ⟶ G.obj ((𝐢 A).obj p)) × ((𝐢 B).obj q ⟶ G.obj ((𝐢 A).obj p)) //
    z.1 ≫ α.app _ = z.2 ≫ α.app _}

/-- The arrows along which `η` and `η'` become equal. -/
def eqArrows (ω : PairsTo κ α) (p' : SmallPresentable κ A) (v : ω.2.1 ⟶ p') : Prop :=
  ω.2.2.val.1 ≫ G.map ((𝐢 A).map v) = ω.2.2.val.2 ≫ G.map ((𝐢 A).map v)

theorem isIsoAt_eq : isIsoAt α = factorsThrough κ (fun ω : ArrowsTo H κ => ω.2.1) (liftArrows κ α) ⊓
    factorsThrough κ (fun ω : PairsTo κ α => ω.2.1) (eqArrows κ α) := by
  have hq := smallPresentable_isCardinalPresentable κ B
  ext x
  constructor
  · intro (hx : IsIso (α.app x))
    refine ⟨?_, ?_⟩
    · rintro ⟨q, p, ζ⟩ (ξ : (𝐢 A).obj p ⟶ x)
      obtain ⟨p₁, v₁, ξ₁, η₁, rfl, h₁⟩ := exists_factorization G ξ (ζ ≫ H.map ξ ≫ inv (α.app x))
      obtain ⟨p₂, v₂, ξ₂, rfl, h₂⟩ := exists_equalization H ξ₁ (η₁ ≫ α.app _)
        (ζ ≫ H.map ((𝐢 A).map v₁)) (by
          rw [Category.assoc, ← α.naturality, ← Category.assoc, h₁]
          simp)
      refine ⟨p₂, v₁ ≫ v₂, ξ₂, ⟨η₁ ≫ G.map ((𝐢 A).map v₂), ?_⟩, by simp⟩
      rw [Category.assoc, α.naturality, ← Category.assoc, h₂]
      simp
    · rintro ⟨q, p, ⟨η, η'⟩, h⟩ (ξ : (𝐢 A).obj p ⟶ x)
      obtain ⟨p₁, v₁, ξ₁, h₁, h₂⟩ := exists_equalization G ξ η η' (by
        rw [← cancel_mono (α.app x)]
        simp only [Category.assoc, α.naturality]
        exact (Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ H.map ξ) h).trans (Category.assoc _ _ _)))
      exact ⟨p₁, v₁, ξ₁, h₂, h₁⟩
  · rintro ⟨h₁, h₂⟩
    refine isIso_of_presentable (κ := κ) (fun q ζ => ?_) (fun q η η' h => ?_)
    · obtain ⟨p₀, ⟨ξ₀⟩⟩ := exists_over (κ := κ) x
      obtain ⟨p, -, ξ, ζ', -, rfl⟩ := exists_factorization H ξ₀ ζ
      obtain ⟨p₁, v₁, ξ₁, ⟨η, hη⟩, rfl⟩ := h₁ ⟨q, p, ζ'⟩ ξ
      refine ⟨η ≫ G.map ξ₁, ?_⟩
      rw [Category.assoc, α.naturality, ← Category.assoc, hη]
      simp
    · obtain ⟨p₀, ⟨ξ₀⟩⟩ := exists_over (κ := κ) x
      obtain ⟨p, -, ξ, η, -, rfl⟩ := exists_factorization G ξ₀ η
      obtain ⟨p', v, ξ, η', rfl, rfl⟩ := exists_factorization G ξ η'
      obtain ⟨p₁, v₁, ξ₁, rfl, e₁⟩ := exists_equalization H ξ
        (η ≫ G.map ((𝐢 A).map v) ≫ α.app _) (η' ≫ α.app _) (by
          simpa only [Category.assoc, ← α.naturality, G.map_comp] using h)
      obtain ⟨p₂, v₂, ξ₂, h₂, rfl⟩ := h₂ ⟨q, p₁,
        ⟨η ≫ G.map ((𝐢 A).map v) ≫ G.map ((𝐢 A).map v₁), η' ≫ G.map ((𝐢 A).map v₁)⟩, by
          simpa only [Category.assoc, ← α.naturality] using e₁⟩ ξ₁
      have h₂ := congrArg (· ≫ G.map ξ₂) h₂
      simpa only [G.map_comp, Category.assoc] using h₂

/-- The arrows along which `η ≫ α` and `η ≫ β` become equal. -/
def eqArrows' (ω : ArrowsTo G κ) (p' : SmallPresentable κ A) (v : ω.2.1 ⟶ p') : Prop :=
  ω.2.2 ≫ α.app _ ≫ H.map ((𝐢 A).map v) = ω.2.2 ≫ β.app _ ≫ H.map ((𝐢 A).map v)

theorem equalAt_eq : equalAt α β =
    factorsThrough κ (fun ω : ArrowsTo G κ => ω.2.1) (eqArrows' κ α β) := by
  have hq := smallPresentable_isCardinalPresentable κ B
  ext x
  constructor
  · rintro (hx : α.app x = β.app x) ⟨q, p, η⟩ (ξ : (𝐢 A).obj p ⟶ x)
    obtain ⟨p₁, v₁, ξ₁, h₁, h₂⟩ := exists_equalization H ξ (η ≫ α.app _) (η ≫ β.app _) (by
      simp only [Category.assoc, ← NatTrans.naturality, hx])
    exact ⟨p₁, v₁, ξ₁, (Category.assoc _ _ _).symm.trans (h₂.trans (Category.assoc _ _ _)),
      h₁⟩
  · intro h
    refine ext_of_presentable (κ := κ) (fun q η => ?_)
    obtain ⟨p₀, ⟨ξ₀⟩⟩ := exists_over (κ := κ) x
    obtain ⟨p, -, ξ, η, -, rfl⟩ := exists_factorization G ξ₀ η
    obtain ⟨p₁, v₁, ξ₁, h₁, rfl⟩ := h ⟨q, p, η⟩ ξ
    have h₁ : η ≫ α.app _ ≫ H.map ((𝐢 A).map v₁) = η ≫ β.app _ ≫ H.map ((𝐢 A).map v₁) := h₁
    have h₁ := congrArg (· ≫ H.map ξ₁) h₁
    simpa only [Category.assoc, NatTrans.naturality, H.map_comp] using h₁

end Inverter

section Main

variable {A : Type u₁} [Category.{w} A] [IsAccessibleCategory.{w} A] {B : Type u₂} [Category.{w} B]
  [IsAccessibleCategory.{w} B] {G H : A ⥤ B} [G.IsAccessible.{w}] [H.IsAccessible.{w}]

variable (G H) in
theorem exists_cardinal_pair : ∃ (κ : Cardinal.{w}) (_ : Fact κ.IsRegular),
    IsCardinalAccessibleCategory A κ ∧ IsCardinalAccessibleCategory B κ ∧
      G.IsCardinalAccessible κ ∧ H.IsCardinalAccessible κ := by
  have (i : Bool) : (cond i G H).IsAccessible.{w} := by cases i <;> assumption
  obtain ⟨κ, _, h₁, h₂, h₃, -⟩ :=
    IsCardinalAccessibleCategory.uniformization_of_small (fun i : Bool => cond i G H)
  exact ⟨κ, inferInstance, h₁, h₂, h₃ true, h₃ false⟩

/-- The full subcategory of an accessible category defined by the condition that `α.app x` is an
isomorphism, for a natural transformation `α` between accessible functors, is accessible. -/
theorem isIsoAt_isAccessibleCategory (α : G ⟶ H) :
    IsAccessibleCategory.{w} (isIsoAt α).FullSubcategory ∧ (isIsoAt α).ι.IsAccessible.{w} := by
  obtain ⟨κ, _, _, _, _, _⟩ := exists_cardinal_pair G H
  have h₀ : ℵ₀ ≤ κ := IsRegular.aleph0_le Fact.out
  refine fullSubcategory_isAccessible_of_isOperational κ A _ _
    ((isOperational_liftsElements h₀ (fun ω : ArrowsTo H κ => ω.2.1) (liftArrows κ α)).inf
      (isOperational_liftsElements h₀ (fun ω : PairsTo κ α => ω.2.1) (eqArrows κ α))) (fun x => ?_)
  rw [isIsoAt_eq κ α]
  rfl

/-- The full subcategory of an accessible category defined by the condition `α.app x = β.app x`,
for two natural transformations `α`, `β` between accessible functors, is accessible. -/
theorem equalAt_isAccessibleCategory (α β : G ⟶ H) :
    IsAccessibleCategory.{w} (equalAt α β).FullSubcategory ∧ (equalAt α β).ι.IsAccessible.{w} := by
  obtain ⟨κ, _, _, _, _, _⟩ := exists_cardinal_pair G H
  rw [equalAt_eq κ α β]
  exact factorsThrough_isAccessibleCategory κ A _ _

end Main

/-! ## Binary products -/

section Prod

variable {A : Type u₁} [Category.{w} A] {B : Type u₂} [Category.{w} B]
  {C : Type u₃} [Category.{w} C]

/-- A cocone in a product is a colimit if its projections are. -/
def isColimitProd {J : Type w} [SmallCategory J] {K : J ⥤ A × B} {c : Cocone K}
    (h₁ : IsColimit ((CategoryTheory.Prod.fst A B).mapCocone c))
    (h₂ : IsColimit ((CategoryTheory.Prod.snd A B).mapCocone c)) : IsColimit c where
  desc s := (h₁.desc ((CategoryTheory.Prod.fst A B).mapCocone s),
    h₂.desc ((CategoryTheory.Prod.snd A B).mapCocone s))
  fac s j := Prod.ext (h₁.fac ((CategoryTheory.Prod.fst A B).mapCocone s) j)
    (h₂.fac ((CategoryTheory.Prod.snd A B).mapCocone s) j)
  uniq s m hm := Prod.ext
    (h₁.uniq ((CategoryTheory.Prod.fst A B).mapCocone s) m.1
      (fun j => congrArg _root_.Prod.fst (hm j)))
    (h₂.uniq ((CategoryTheory.Prod.snd A B).mapCocone s) m.2
      (fun j => congrArg _root_.Prod.snd (hm j)))

theorem prod'_isAccessible (F : C ⥤ A) (G : C ⥤ B) [F.IsAccessible.{w}] [G.IsAccessible.{w}] :
    (F.prod' G).IsAccessible.{w} := by
  obtain ⟨κ₁, _, _⟩ := IsAccessible.exists_cardinal F
  obtain ⟨κ₂, _, _⟩ := IsAccessible.exists_cardinal G
  have : Fact (κ₁ ⊔ κ₂).IsRegular := ⟨iteInduction (fun _ => Fact.out) (fun _ => Fact.out)⟩
  have := F.isCardinalAccessible_of_le (show κ₁ ≤ κ₁ ⊔ κ₂ by simp)
  have := G.isCardinalAccessible_of_le (show κ₂ ≤ κ₁ ⊔ κ₂ by simp)
  refine ⟨κ₁ ⊔ κ₂, inferInstance, ⟨fun J _ _ => ⟨fun {K} => ⟨fun {c} hc => ?_⟩⟩⟩⟩
  have := F.preservesColimitsOfShape_of_isCardinalAccessible (κ₁ ⊔ κ₂) J
  have := G.preservesColimitsOfShape_of_isCardinalAccessible (κ₁ ⊔ κ₂) J
  exact ⟨isColimitProd (isColimitOfPreserves F hc) (isColimitOfPreserves G hc)⟩

/-- The category with one object, as a product of an empty family. -/
def Pt : Type (w + 1) := ∀ _ : PEmpty.{w + 1}, Type w

instance : Category.{w} Pt.{w} := CategoryTheory.pi (fun _ : PEmpty.{w + 1} => Type w)

instance : IsAccessibleCategory.{w} Pt.{w} :=
  have (_ : PEmpty.{w + 1}) : IsAccessibleCategory.{w} (Type w) := inferInstance
  pi_isAccessibleCategory (fun _ : PEmpty.{w + 1} => Type w)

/-- The object of `Pt`. -/
def Pt.pt : Pt.{w} := fun i => i.elim

instance (x y : Pt.{w}) : Unique (x ⟶ y) where
  default := fun i => i.elim
  uniq _ := funext (fun i => i.elim)

variable (A B) in
/-- A product of two categories as a comma category. -/
def prodToComma : A × B ⥤ Comma ((Functor.const A).obj Pt.pt) ((Functor.const B).obj Pt.pt) where
  obj x := ⟨x.1, x.2, 𝟙 _⟩
  map f := { left := f.1, right := f.2, w := Subsingleton.elim _ _ }

instance : (prodToComma A B).IsEquivalence where
  faithful := ⟨fun h => Prod.ext (congrArg CommaMorphism.left h) (congrArg CommaMorphism.right h)⟩
  full := ⟨fun f => ⟨(f.left, f.right), rfl⟩⟩
  essSurj := ⟨fun c => ⟨(c.left, c.right),
    ⟨Comma.isoMk (Iso.refl _) (Iso.refl _) (Subsingleton.elim _ _)⟩⟩⟩

instance isAccessible_const {E : Type u₁} [Category.{v} E] (X : B) :
    ((Functor.const E).obj X).IsAccessible.{w} :=
  have : Fact (ℵ₀ : Cardinal.{w}).IsRegular := ⟨isRegular_aleph0⟩
  ⟨ℵ₀, inferInstance, ⟨fun J _ _ => ⟨fun {K} => ⟨fun {c} hc => ⟨by
    have h := isFiltered_of_isCardinalFiltered J (ℵ₀ : Cardinal.{w})
    have (j : J) : IsIso ((((Functor.const E).obj X).mapCocone c).ι.app j) := by
      dsimp
      infer_instance
    exact Functor.IsEventuallyConstantFrom.isColimitOfIsIso
      (i₀ := h.nonempty.some) (fun _ _ => by dsimp; infer_instance) _⟩⟩⟩⟩⟩

theorem isAccessible_of_preserves {E : Type u₁} [Category.{v} E] (F : E ⥤ B)
    [PreservesColimitsOfSize.{w, w} F] : F.IsAccessible.{w} :=
  have : Fact (ℵ₀ : Cardinal.{w}).IsRegular := ⟨isRegular_aleph0⟩
  ⟨ℵ₀, inferInstance, inferInstance⟩

instance prod_isAccessibleCategory [IsAccessibleCategory.{w} A] [IsAccessibleCategory.{w} B] :
    IsAccessibleCategory.{w} (A × B) :=
  (prodToComma A B).asEquivalence.symm.isAccessibleCategory

end Prod

/-! ## Inserters and categorical pullbacks -/

section Inserter

variable {A : Type u₁} [Category.{w} A] {B : Type u₂} [Category.{w} B] {C : Type u₃}
  [Category.{w} C]

/-- The arrow `x ⟶ y` underlying an object `(x, y, x ⟶ y, G x ⟶ H y)`. -/
def insArrow (G H : A ⥤ B) : Comma.fst ((𝟭 A).prod' G) ((𝟭 A).prod' H) ⟶
    Comma.snd ((𝟭 A).prod' G) ((𝟭 A).prod' H) where
  app c := c.hom.1
  naturality _ _ f := congrArg _root_.Prod.fst f.w

/-- The functor `(x, φ) ↦ (x, x, 𝟙, φ)`. -/
def insToComma (G H : A ⥤ B) : Inserter G H ⥤ Comma ((𝟭 A).prod' G) ((𝟭 A).prod' H) where
  obj x := ⟨x.obj, x.obj, (𝟙 x.obj, x.hom)⟩
  map f :=
    { left := f.hom
      right := f.hom
      w := Prod.ext ((Category.comp_id f.hom).trans (Category.id_comp f.hom).symm) f.comm }

/-- The functor `(x, φ) ↦ (x, x, 𝟙, φ)`, with values in the full subcategory of the `(x, y, s, θ)`
with `s` an isomorphism. -/
def insFunctor (G H : A ⥤ B) : Inserter G H ⥤ (isIsoAt (insArrow G H)).FullSubcategory :=
  ObjectProperty.lift _ (insToComma G H) (fun x => by
    change IsIso (𝟙 x.obj)
    infer_instance)

instance (G H : A ⥤ B) : (insFunctor G H).IsEquivalence where
  faithful := ⟨fun h => Inserter.hom_ext (congrArg (fun k => k.hom.left) h)⟩
  full := ⟨fun {x y} f => by
    have h₁ : f.hom.left = f.hom.right := (Category.comp_id _).symm.trans
      ((congrArg _root_.Prod.fst f.hom.w).trans (Category.id_comp _))
    refine ⟨⟨f.hom.left, (congrArg _root_.Prod.snd f.hom.w).trans
      (congrArg (fun k => x.hom ≫ H.map k) h₁.symm)⟩, ?_⟩
    ext
    · rfl
    · exact h₁⟩
  essSurj := ⟨fun c => by
    let s : c.obj.left ⟶ c.obj.right := c.obj.hom.1
    have hs : IsIso s := c.property
    let e : c.obj.left ≅ c.obj.right := @asIso _ _ _ _ s hs
    refine ⟨⟨(c.obj.hom.2 ≫ H.map e.inv : G.obj c.obj.left ⟶ H.obj c.obj.left)⟩,
      ⟨ObjectProperty.isoMk _ (Comma.isoMk (Iso.refl _) e ?_)⟩⟩
    refine Prod.ext ?_ ?_
    · rfl
    · change G.map (𝟙 _) ≫ c.obj.hom.2 = (c.obj.hom.2 ≫ H.map e.inv) ≫ H.map e.hom
      rw [Category.assoc, ← H.map_comp, e.inv_hom_id, H.map_id, G.map_id, Category.id_comp]
      exact (Category.comp_id _).symm⟩

variable [IsAccessibleCategory.{w} A] [IsAccessibleCategory.{w} B] [IsAccessibleCategory.{w} C]

/-- The category of the pairs `(x, G x ⟶ H x)`, for accessible functors `G`, `H` between accessible
categories, is accessible, as is the functor `(x, φ) ↦ x`. -/
theorem inserter_isAccessibleCategory (G H : A ⥤ B) [G.IsAccessible.{w}] [H.IsAccessible.{w}] :
    IsAccessibleCategory.{w} (Inserter G H) ∧ (Inserter.proj G H).IsAccessible.{w} := by
  have : Functor.IsAccessible.{w} (𝟭 A) := isAccessible_of_preserves _
  have := prod'_isAccessible (𝟭 A) G
  have := prod'_isAccessible (𝟭 A) H
  have := (isIsoAt_isAccessibleCategory (insArrow G H)).1
  refine ⟨(insFunctor G H).asEquivalence.symm.isAccessibleCategory, ?_⟩
  obtain ⟨κ, _, _, _, _, _⟩ := exists_cardinal_pair G H
  refine ⟨κ, inferInstance, ⟨fun J _ _ => ?_⟩⟩
  have := G.preservesColimitsOfShape_of_isCardinalAccessible κ J
  have := HasCardinalFilteredColimits.hasColimitsOfShape A κ J
  infer_instance

/-- The functor from a categorical pullback to the comma category. -/
def isoToComma (F : A ⥤ B) (G : C ⥤ B) : CategoricalPullback F G ⥤ Comma F G where
  obj x := ⟨x.fst, x.snd, x.iso.hom⟩
  map f := { left := f.fst, right := f.snd, w := f.w }

/-- Categorical pullbacks as full subcategories of comma categories. -/
def isoCommaFunctor (F : A ⥤ B) (G : C ⥤ B) :
    CategoricalPullback F G ⥤ (isIsoAt (Comma.natTrans F G)).FullSubcategory :=
  ObjectProperty.lift _ (isoToComma F G) (fun x => by
    change IsIso x.iso.hom
    infer_instance)

instance (F : A ⥤ B) (G : C ⥤ B) : (isoCommaFunctor F G).IsEquivalence where
  faithful := ⟨fun h => CategoricalPullback.hom_ext (congrArg (fun k => k.hom.left) h)
    (congrArg (fun k => k.hom.right) h)⟩
  full := ⟨fun {x y} f => ⟨⟨f.hom.left, f.hom.right, f.hom.w⟩, rfl⟩⟩
  essSurj := ⟨fun c =>
    have : IsIso c.obj.hom := c.property
    ⟨⟨c.obj.left, c.obj.right, asIso c.obj.hom⟩, ⟨ObjectProperty.isoMk _
      (Comma.isoMk (Iso.refl _) (Iso.refl _) (by
        change F.map (𝟙 _) ≫ c.obj.hom = c.obj.hom ≫ G.map (𝟙 _)
        rw [F.map_id, G.map_id, Category.id_comp, Category.comp_id]))⟩⟩⟩

/-- The 2-fibre product (iso-comma category) of accessible categories along accessible functors is
accessible, as are its projections. -/
theorem categoricalPullback_isAccessibleCategory (F : A ⥤ B) (G : C ⥤ B) [F.IsAccessible.{w}]
    [G.IsAccessible.{w}] : IsAccessibleCategory.{w} (CategoricalPullback F G) ∧
      (CategoricalPullback.π₁ F G).IsAccessible.{w} ∧
      (CategoricalPullback.π₂ F G).IsAccessible.{w} := by
  obtain ⟨h₁, h₂⟩ := isIsoAt_isAccessibleCategory (Comma.natTrans F G)
  have h₃ := (isoCommaFunctor F G).asEquivalence.symm.isAccessibleCategory
  have h₄ : (isoCommaFunctor F G).IsAccessible.{w} := isAccessible_of_preserves _
  exact ⟨h₃, inferInstanceAs (IsAccessible.{w} ((isoCommaFunctor F G ⋙ ObjectProperty.ι _) ⋙
      Comma.fst F G)), inferInstanceAs (IsAccessible.{w} ((isoCommaFunctor F G ⋙
      ObjectProperty.ι _) ⋙ Comma.snd F G))⟩

end Inserter

end FunctorAccessible

end

end Buffalo.Topos.Envelope
