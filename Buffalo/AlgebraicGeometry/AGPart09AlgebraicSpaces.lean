/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.AlgebraicGeometry.AGPart09QuotientGroupSheaf
public import Mathlib.AlgebraicGeometry.Sites.Proetale
import Grothendieck.Attr

/-!
# Buffalo course, algebraic geometry, part 09: quotient sheaves of relations, algebraic spaces

Let `R ⇉ X` be an equivalence relation in a category with a subcanonical topology `J`: for every
`T`, the pairs of points `T ⟶ X` which come from a point `T ⟶ R` form an equivalence relation, and
`R ⟶ X × X` is a monomorphism. The quotient sheaf `X/R` always exists, as a sheaf of sets of a
universe in which the presheaves of sets have associated sheaves. For the schemes of the universe
`u` and the fpqc or étale topology, the sets of the universe `u + 1` suffice.

An algebraic space is the quotient of a scheme `X` by an equivalence relation `R ⇉ X` with étale
projections, for the étale topology. No condition is put on the diagonal: it is not assumed to be
quasi-compact.

## Main results

* `Buffalo.AG.Part09.exists_isRelationQuotient`: the quotient sheaf exists.
* `Buffalo.AG.Part09.IsRelationQuotient.exists_unique_desc`: its universal property.
* `Buffalo.AG.Part09.prop_24410_scheme`: the entry of the index on the quotients of schemes.
* `Buffalo.AG.Part09.IsAlgebraicSpace`: the definition of the algebraic spaces.
* `Buffalo.AG.Part09.isAlgebraicSpace_scheme`: a scheme is an algebraic space.
* `Buffalo.AG.Part09.exists_isAlgebraicSpace`: every étale equivalence relation defines one.

## References

* the Buffalo lectures on algebraic geometry (1973), video `3ULFIl_2Wis` (6:33:49 and 6:46:50)
-/

@[expose] public section

open CategoryTheory Opposite

universe w v u

namespace Buffalo.AG.Part09

section Relation

variable {C : Type u} [Category.{v} C]

/-- The morphisms `d₀, d₁ : R ⟶ X` define an equivalence relation on `X`: a point of `R` is
determined by its two images, and the pairs of points of `X` with values in `T` which come from `R`
form an equivalence relation, for every `T`. -/
structure IsEquivalenceRelation {R X : C} (d₀ d₁ : R ⟶ X) : Prop where
  hom_ext : ∀ {T : C} (a b : T ⟶ R), a ≫ d₀ = b ≫ d₀ → a ≫ d₁ = b ≫ d₁ → a = b
  equivalence : ∀ T : C, Equivalence fun x y : T ⟶ X => ∃ r : T ⟶ R, r ≫ d₀ = x ∧ r ≫ d₁ = y

/-- The morphism `π : X ⟶ Q` makes the sheaf of sets `Q` the quotient of `X` by the relation
`d₀, d₁ : R ⟶ X`: it is an epimorphism of sheaves, and two points of `X` have the same image if and
only if they are related, that is `R = X ×_Q X`. -/
structure IsRelationQuotient (J : GrothendieckTopology C) {R X : C} (d₀ d₁ : R ⟶ X)
    {Q : Cᵒᵖ ⥤ Type (max w v)} (π : uliftYoneda.{w}.obj X ⟶ Q) : Prop where
  isSheaf : Presieve.IsSheaf J Q
  isLocallySurjective : Presheaf.IsLocallySurjective J π
  eq_iff : ∀ {T : C} (x y : T ⟶ X), π.app (op T) ⟨x⟩ = π.app (op T) ⟨y⟩ ↔
    ∃ r : T ⟶ R, r ≫ d₀ = x ∧ r ≫ d₁ = y

variable {J : GrothendieckTopology C} {R X : C} {d₀ d₁ : R ⟶ X}

/-- The relation is local: two points of `X` which are related on a covering are related. -/
theorem IsEquivalenceRelation.of_local [J.Subcanonical] (h : IsEquivalenceRelation d₀ d₁) {T : C}
    {S : Sieve T} (hS : S ∈ J T) (x y : T ⟶ X)
    (H : ∀ ⦃V : C⦄ (f : V ⟶ T), S f → ∃ r : V ⟶ R, r ≫ d₀ = f ≫ x ∧ r ≫ d₁ = f ≫ y) :
    ∃ r : T ⟶ R, r ≫ d₀ = x ∧ r ≫ d₁ = y := by
  have hR : Presieve.IsSheaf J (yoneda.obj R) :=
    GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _
  have hX : Presieve.IsSheaf J (yoneda.obj X) :=
    GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _
  let ξ : Presieve.FamilyOfElements (yoneda.obj R) S.arrows := fun V f hf => (H f hf).choose
  have hξ₀ {V : C} (f : V ⟶ T) (hf : S f) : (H f hf).choose ≫ d₀ = f ≫ x :=
    (H f hf).choose_spec.1
  have hξ₁ {V : C} (f : V ⟶ T) (hf : S f) : (H f hf).choose ≫ d₁ = f ≫ y :=
    (H f hf).choose_spec.2
  have hξ : ξ.Compatible := by
    intro V₁ V₂ W g₁ g₂ f₁ f₂ h₁ h₂ e
    change g₁ ≫ (H f₁ h₁).choose = g₂ ≫ (H f₂ h₂).choose
    apply h.hom_ext
    · rw [Category.assoc, Category.assoc, hξ₀ f₁ h₁, hξ₀ f₂ h₂, reassoc_of% e]
    · rw [Category.assoc, Category.assoc, hξ₁ f₁ h₁, hξ₁ f₂ h₂, reassoc_of% e]
  obtain ⟨r, hr, -⟩ := hR S hS ξ hξ
  have hr {V : C} (f : V ⟶ T) (hf : S f) : f ≫ r = (H f hf).choose := hr f hf
  refine ⟨r, eq_of_forall_map_eq hX hS fun V f hf => ?_, eq_of_forall_map_eq hX hS fun V f hf => ?_⟩
  · change f ≫ r ≫ d₀ = f ≫ x
    rw [← hξ₀ f hf, ← hr f hf, Category.assoc]
  · change f ≫ r ≫ d₁ = f ≫ y
    rw [← hξ₁ f hf, ← hr f hf, Category.assoc]

/-- The equivalence relation on the points of `X` with values in `T`. -/
def IsEquivalenceRelation.setoid (h : IsEquivalenceRelation d₀ d₁) (T : C) : Setoid (T ⟶ X) :=
  ⟨_, h.equivalence T⟩

/-- The presheaf `T ↦ X(T)/R(T)`. -/
def relationPresheaf (h : IsEquivalenceRelation d₀ d₁) : Cᵒᵖ ⥤ Type (max w v) where
  obj T := ULift.{w} (Quotient (h.setoid T.unop))
  map {T V} f := ↾fun q => ⟨Quotient.map (sa := h.setoid T.unop) (sb := h.setoid V.unop)
    (fun x => f.unop ≫ x) (by
      rintro x y ⟨r, rfl, rfl⟩
      exact ⟨f.unop ≫ r, Category.assoc _ _ _, Category.assoc _ _ _⟩) q.down⟩
  map_id T := by
    refine ConcreteCategory.hom_ext _ _ fun ⟨q⟩ => ?_
    induction q using Quotient.inductionOn with
    | h x =>
      exact congrArg (fun z => ULift.up (Quotient.mk (h.setoid T.unop) z))
        (Category.id_comp x)
  map_comp {T V W} f g := by
    refine ConcreteCategory.hom_ext _ _ fun ⟨q⟩ => ?_
    induction q using Quotient.inductionOn with
    | h x =>
      exact congrArg (fun z => ULift.up (Quotient.mk (h.setoid W.unop) z))
        (Category.assoc g.unop f.unop x)

/-- The projection of `X` onto the presheaf `T ↦ X(T)/R(T)`. -/
def relationPresheafπ (h : IsEquivalenceRelation d₀ d₁) :
    uliftYoneda.{w}.obj X ⟶ relationPresheaf.{w} h where
  app T := ↾fun x => ⟨Quotient.mk (h.setoid T.unop) x.down⟩
  naturality _ _ _ := rfl

/-- The quotient sheaf `X/R` exists: it is the sheaf associated with `T ↦ X(T)/R(T)`. -/
theorem exists_isRelationQuotient [J.Subcanonical] [HasWeakSheafify J (Type (max w v))]
    [J.WEqualsLocallyBijective (Type (max w v))] (h : IsEquivalenceRelation d₀ d₁) :
    ∃ (Q : Cᵒᵖ ⥤ Type (max w v)) (π : uliftYoneda.{w}.obj X ⟶ Q),
      IsRelationQuotient J d₀ d₁ π := by
  refine ⟨sheafify J (relationPresheaf.{w} h), relationPresheafπ h ≫ toSheafify J _,
    (isSheaf_iff_isSheaf_of_type _ _).1 ((presheafToSheaf J _).obj _).property, ?_,
    fun {T} x y => ?_⟩
  · have : Presheaf.IsLocallySurjective J (relationPresheafπ.{w} h) :=
      Presheaf.isLocallySurjective_of_surjective _ _ fun T => by
        rintro ⟨q⟩
        obtain ⟨x, rfl⟩ := Quotient.exists_rep q
        exact ⟨⟨x⟩, rfl⟩
    exact Presheaf.isLocallySurjective_comp J _ _
  · constructor
    · intro hxy
      have h₁ := Presheaf.equalizerSieve_mem J (toSheafify J (relationPresheaf.{w} h))
        ((relationPresheafπ h).app (op T) ⟨x⟩) ((relationPresheafπ h).app (op T) ⟨y⟩) hxy
      refine h.of_local h₁ x y fun V f hf => ?_
      have hf : ULift.up.{w} (Quotient.mk (h.setoid V) (f ≫ x)) =
        ULift.up (Quotient.mk (h.setoid V) (f ≫ y)) := hf
      exact Quotient.exact (s := h.setoid V) (congrArg ULift.down hf)
    · intro hxy
      have h₁ : (relationPresheafπ.{w} h).app (op T) ⟨x⟩ = (relationPresheafπ h).app (op T) ⟨y⟩ :=
        congrArg ULift.up (Quotient.sound (s := h.setoid T) hxy)
      exact congrArg ((toSheafify J (relationPresheaf.{w} h)).app (op T)) h₁

/-- The universal property of the quotient sheaf: the morphisms from `X/R` to a sheaf of sets `F`
are the sections of `F` over `X` with the same inverse images on `R`. -/
theorem IsRelationQuotient.exists_unique_desc {Q : Cᵒᵖ ⥤ Type (max w v)}
    {π : uliftYoneda.{w}.obj X ⟶ Q} (h : IsRelationQuotient J d₀ d₁ π)
    {F : Cᵒᵖ ⥤ Type (max w v)} (hF : Presieve.IsSheaf J F) (φ : uliftYoneda.{w}.obj X ⟶ F)
    (hφ : uliftYoneda.{w}.map d₀ ≫ φ = uliftYoneda.{w}.map d₁ ≫ φ) :
    ∃! ψ : Q ⟶ F, π ≫ ψ = φ := by
  have := h.isLocallySurjective
  obtain ⟨ψ, hψ⟩ := exists_desc π hF φ (by
    rintro ⟨T⟩ ⟨x⟩ ⟨y⟩ hxy
    obtain ⟨r, rfl, rfl⟩ := (h.eq_iff x y).1 hxy
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hφ (op T)) ⟨r⟩)
  refine ⟨ψ, ?_, fun ψ' hψ' => desc_unique (J := J) π hF ψ' ψ fun U x => ?_⟩
  · ext U x
    exact hψ U x
  · rw [hψ]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hψ' U) x

/-- The two inverse images on `R` of the projection onto the quotient sheaf are equal. -/
theorem IsRelationQuotient.w {Q : Cᵒᵖ ⥤ Type (max w v)} {π : uliftYoneda.{w}.obj X ⟶ Q}
    (h : IsRelationQuotient J d₀ d₁ π) :
    uliftYoneda.{w}.map d₀ ≫ π = uliftYoneda.{w}.map d₁ ≫ π := by
  ext T r
  exact (h.eq_iff _ _).2 ⟨r.down, rfl, rfl⟩

/-- The quotient sheaf is unique up to isomorphism. -/
theorem IsRelationQuotient.exists_iso {Q Q' : Cᵒᵖ ⥤ Type (max w v)}
    {π : uliftYoneda.{w}.obj X ⟶ Q} {π' : uliftYoneda.{w}.obj X ⟶ Q'}
    (h : IsRelationQuotient J d₀ d₁ π) (h' : IsRelationQuotient J d₀ d₁ π') :
    ∃ e : Q ≅ Q', π ≫ e.hom = π' := by
  obtain ⟨a, ha, -⟩ := h.exists_unique_desc h'.isSheaf π' h'.w
  obtain ⟨b, hb, -⟩ := h'.exists_unique_desc h.isSheaf π h.w
  refine ⟨⟨a, b, ?_, ?_⟩, ha⟩
  · exact (h.exists_unique_desc h.isSheaf π h.w).unique (by rw [reassoc_of% ha, hb])
      (Category.comp_id _)
  · exact (h'.exists_unique_desc h'.isSheaf π' h'.w).unique (by rw [reassoc_of% hb, ha])
      (Category.comp_id _)

end Relation

open AlgebraicGeometry

/-- 3ULFIl_2Wis-24410 (6:46:50) [prop] For every equivalence relation `R ⇉ X` of schemes, the
quotient `X/R` exists as an fpqc sheaf of sets, whether or not it is representable by a scheme; it
has the universal property of the quotient. The schemes are those of the universe `u`, and the sets
those of the universe `u + 1`. -/
@[buffalo "3ULFIl_2Wis-24410"]
theorem prop_24410_scheme {R X : Scheme.{u}} {d₀ d₁ : R ⟶ X} (h : IsEquivalenceRelation d₀ d₁) :
    ∃ (Q : Scheme.{u}ᵒᵖ ⥤ Type (u + 1)) (π : uliftYoneda.{u + 1}.obj X ⟶ Q),
      IsRelationQuotient Scheme.fpqcTopology d₀ d₁ π ∧
        ∀ F : Scheme.{u}ᵒᵖ ⥤ Type (u + 1), Presieve.IsSheaf Scheme.fpqcTopology F →
          ∀ φ : uliftYoneda.{u + 1}.obj X ⟶ F,
            uliftYoneda.{u + 1}.map d₀ ≫ φ = uliftYoneda.{u + 1}.map d₁ ≫ φ →
              ∃! ψ : Q ⟶ F, π ≫ ψ = φ := by
  obtain ⟨Q, π, hπ⟩ := exists_isRelationQuotient.{u + 1} (J := Scheme.fpqcTopology) h
  exact ⟨Q, π, hπ, fun F hF φ hφ => hπ.exists_unique_desc hF φ hφ⟩

/-- The étale topology on the category of schemes is subcanonical. -/
theorem subcanonical_etaleTopology : Scheme.etaleTopology.{u}.Subcanonical :=
  .of_le Scheme.etaleTopology_le_proetaleTopology

/-- 3ULFIl_2Wis-23629 (6:33:49) [def] An algebraic space is a sheaf of sets for the étale topology
on the category of schemes which is the quotient of a scheme `X` by an equivalence relation
`R ⇉ X` whose two projections are étale. -/
@[buffalo "3ULFIl_2Wis-23629"]
def IsAlgebraicSpace (F : Scheme.{u}ᵒᵖ ⥤ Type (max w u)) : Prop :=
  ∃ (R X : Scheme.{u}) (d₀ d₁ : R ⟶ X) (π : uliftYoneda.{w}.obj X ⟶ F),
    IsEquivalenceRelation d₀ d₁ ∧ Etale d₀ ∧ Etale d₁ ∧
      IsRelationQuotient Scheme.etaleTopology d₀ d₁ π

/-- A scheme is an algebraic space: it is the quotient of itself by the relation of equality. -/
theorem isAlgebraicSpace_scheme (X : Scheme.{u}) : IsAlgebraicSpace (uliftYoneda.{w}.obj X) := by
  have := subcanonical_etaleTopology.{u}
  refine ⟨X, X, 𝟙 X, 𝟙 X, 𝟙 _, ⟨fun a b e _ => ?_, fun T => ⟨fun x => ?_, ?_, ?_⟩⟩, inferInstance,
    inferInstance, ?_, inferInstance, fun {T} x y => ?_⟩
  · simpa using e
  · exact ⟨x, Category.comp_id x, Category.comp_id x⟩
  · rintro x y ⟨r, rfl, rfl⟩
    exact ⟨r, rfl, rfl⟩
  · rintro x y z ⟨r, rfl, rfl⟩ ⟨s, hs, rfl⟩
    exact ⟨s, hs, rfl⟩
  · exact (isSheaf_iff_isSheaf_of_type _ _).1
      (Scheme.etaleTopology.uliftYoneda.{w}.obj X).property
  · constructor
    · intro e
      have e : ULift.up.{w} x = ULift.up y := e
      cases e
      exact ⟨x, Category.comp_id x, Category.comp_id x⟩
    · rintro ⟨r, rfl, rfl⟩
      rfl

/-- Every equivalence relation `R ⇉ X` of schemes with étale projections defines an algebraic
space, unique up to isomorphism, with values in the sets of the universe `u + 1`. -/
theorem exists_isAlgebraicSpace {R X : Scheme.{u}} {d₀ d₁ : R ⟶ X}
    (h : IsEquivalenceRelation d₀ d₁) [Etale d₀] [Etale d₁] :
    ∃ (F : Scheme.{u}ᵒᵖ ⥤ Type (u + 1)) (π : uliftYoneda.{u + 1}.obj X ⟶ F),
      IsAlgebraicSpace.{u + 1} F ∧ IsRelationQuotient Scheme.etaleTopology d₀ d₁ π := by
  have := subcanonical_etaleTopology.{u}
  obtain ⟨F, π, hπ⟩ := exists_isRelationQuotient.{u + 1} (J := Scheme.etaleTopology) h
  exact ⟨F, π, ⟨R, X, d₀, d₁, π, h, inferInstance, inferInstance, hπ⟩, hπ⟩

end Buffalo.AG.Part09
