/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.ToposInduced
public import Mathlib.CategoryTheory.Adjunction.Limits
import Grothendieck.Attr

/-!
# Buffalo, topos theory: dominating morphisms, pretopoi, elementary exactness properties

## Main results

* `dominating_tfae`: the direct image functor of a morphism of topoi `f` preserves the initial
  object if and only if `f` factors through no proper closed subtopos;
* `IsPretopos`: pretopoi; `IsGiraudTopos.isPretopos`: a topos is a pretopos;
* `ElementaryExactness`: elementary exactness properties;
* `ElementaryExactness.holds_of_equivalence`: they are invariant under equivalences.

## References

* Alexander Grothendieck, *Topos theory*, course at SUNY Buffalo, 1973.
-/

@[expose] public section

universe v u u' w

open CategoryTheory Limits

namespace Buffalo.Topos.Exactness

open Buffalo.Topos.Part02

/-! ## Dominating morphisms -/

/-- The initial objects of a topos are strict. -/
lemma isInitial_of_hom {E : Type u} [Category.{v} E] (hE : IsGiraudTopos E) {I A : E}
    (hI : IsInitial I) (f : A ⟶ I) : Nonempty (IsInitial A) :=
  isInitial_of_universal (isGiraudTopos_iff.1 hE).universal_coproduct hI f

/-- A topos has an initial object. -/
lemma hasInitial_of_isGiraudTopos {E : Type u} [Category.{v} E] (hE : IsGiraudTopos E) :
    HasInitial E :=
  have := (show ∀ J : Type v, HasColimitsOfShape (Discrete J) E from fun _ =>
    have := hE.coproducts; inferInstance) PEmpty
  hasColimitsOfShape_of_equivalence
    (Discrete.equivalence (Equiv.equivOfIsEmpty PEmpty.{v + 1} PEmpty.{1}))

section Dominating

variable {R : Type u} [Category.{v} R] {E : Type u'} [Category.{v} E]

/-- The closed subtopos complementary to a subobject `V` of the final object: its objects are the
`X` such that the projection `X × V → V` is an isomorphism (those whose restriction to the open
subtopos `V` is final). -/
def closedPart [HasBinaryProducts R] (V : R) : ObjectProperty R :=
  fun X => IsIso (prod.snd : X ⨯ V ⟶ V)

variable (hR : IsGiraudTopos R) (hE : IsGiraudTopos E) {F : R ⥤ E} {G : E ⥤ R}

include hR in
/-- The closed subtopos complementary to `V` is proper if and only if `V` is not initial. -/
lemma closedPart_eq_top_iff [HasBinaryProducts R] (V : R) :
    (∀ X, closedPart V X) ↔ Nonempty (IsInitial V) := by
  have := hasInitial_of_isGiraudTopos hR
  constructor
  · intro h
    have : IsIso (prod.snd : (⊥_ R) ⨯ V ⟶ V) := h (⊥_ R)
    exact isInitial_of_hom hR initialIsInitial (inv prod.snd ≫ (prod.fst : (⊥_ R) ⨯ V ⟶ _))
  · rintro ⟨hV⟩ X
    obtain ⟨h1⟩ := isInitial_of_hom hR hV (prod.snd : X ⨯ V ⟶ V)
    have h2 : (prod.snd : X ⨯ V ⟶ V) = (h1.uniqueUpToIso hV).hom := h1.hom_ext _ _
    change IsIso (prod.snd : X ⨯ V ⟶ V)
    rw [h2]
    infer_instance

include hE in
/-- A morphism of topoi, with inverse image `F` and direct image `G`, factors through the closed
subtopos complementary to `V` if and only if the inverse image of `V` is initial. -/
lemma factors_closedPart_iff [HasBinaryProducts R] (adj : F ⊣ G) (V : R) :
    (∀ A, closedPart V (G.obj A)) ↔ Nonempty (IsInitial (F.obj V)) := by
  have := hasInitial_of_isGiraudTopos hE
  constructor
  · intro h
    have : IsIso (prod.snd : G.obj (⊥_ E) ⨯ V ⟶ V) := h (⊥_ E)
    exact isInitial_of_hom hE initialIsInitial
      ((adj.homEquiv _ _).symm (inv prod.snd ≫ (prod.fst : G.obj (⊥_ E) ⨯ V ⟶ _)))
  · rintro ⟨hV⟩ A
    refine ⟨prod.lift ((adj.homEquiv _ _) (hV.to A)) (𝟙 V), ?_, prod.lift_snd _ _⟩
    refine prod.hom_ext ?_ (by simp)
    obtain ⟨h1⟩ := isInitial_of_hom hE hV (F.map (prod.snd : G.obj A ⨯ V ⟶ V))
    exact (adj.homEquiv _ _).symm.injective (h1.hom_ext _ _)

include hR hE in
/-- PqCQM3Pcl6Q-14625 (4:03:45) [prop], for topoi: let `f : E → R` be a morphism of topoi, with
inverse image `F` and direct image `G`. The following are equivalent: `G` preserves the initial
objects; a subobject `V` of the final object of `R` whose inverse image is initial is initial; `f`
is dominating, that is, factors through no proper closed subtopos of `R`. -/
@[buffalo "PqCQM3Pcl6Q-14625"]
theorem dominating_tfae [HasFiniteLimits R] [HasInitial E] (adj : F ⊣ G) :
    [Nonempty (IsInitial (G.obj (⊥_ E))),
      ∀ V : R, Mono (terminal.from V) → Nonempty (IsInitial (F.obj V)) → Nonempty (IsInitial V),
      ∀ V : R, Mono (terminal.from V) → (∀ A, closedPart V (G.obj A)) →
        ∀ X, closedPart V X].TFAE := by
  tfae_have 1 → 2 := by
    rintro ⟨h⟩ V _ ⟨hV⟩
    exact isInitial_of_hom hR h ((adj.homEquiv _ _) (hV.to (⊥_ E)))
  tfae_have 2 → 1 := by
    intro h
    have hs : ∀ {A : E} (a b : A ⟶ ⊥_ E), a = b := fun {A} a b => by
      obtain ⟨hA⟩ := isInitial_of_hom hE initialIsInitial a
      exact hA.hom_ext _ _
    refine h _ ⟨fun a b _ => (adj.homEquiv _ _).symm.injective (hs _ _)⟩ ?_
    exact isInitial_of_hom hE initialIsInitial ((adj.homEquiv _ _).symm (𝟙 _))
  tfae_have 2 ↔ 3 := by
    refine forall_congr' fun V => forall_congr' fun _ => ?_
    rw [factors_closedPart_iff hE adj V, closedPart_eq_top_iff hR V]
  tfae_finish

end Dominating

/-! ## Pretopoi -/

/-- PqCQM3Pcl6Q-26908 (7:28:28) [ex] A pretopos: a category with finite inverse and direct limits,
with the exactness properties of topoi: the finite sums are disjoint and universal, the equivalence
relations are effective and have universal quotients. -/
@[buffalo "PqCQM3Pcl6Q-26908"]
structure IsPretopos (E : Type u) [Category.{v} E] : Prop where
  finiteLimits : HasFiniteLimits E
  finiteColimits : HasFiniteColimits E
  universal_coproduct : ∀ {ι : Type v} [Finite ι] {Xs : ι → E} (c : Cofan Xs), IsColimit c →
    IsUniversalColimit c
  mono_inj : ∀ {ι : Type v} [Finite ι] {Xs : ι → E} (c : Cofan Xs), IsColimit c →
    ∀ i, Mono (c.inj i)
  disjoint : ∀ {ι : Type v} [Finite ι] {Xs : ι → E} (c : Cofan Xs), IsColimit c →
    ∀ i j, i ≠ j → ∀ {P : E} (a : P ⟶ Xs i) (b : P ⟶ Xs j), a ≫ c.inj i = b ≫ c.inj j →
      Nonempty (IsInitial P)
  quotient : ∀ {R Y : E} (r₁ r₂ : R ⟶ Y), IsEquivRel r₁ r₂ →
    ∃ c : Cofork r₁ r₂, Nonempty (IsColimit c) ∧ IsPullback r₁ r₂ c.π c.π ∧ IsUniversalColimit c

/-- PqCQM3Pcl6Q-26908 (7:28:28) [ex] A topos is a pretopos. -/
@[buffalo "PqCQM3Pcl6Q-26908"]
theorem _root_.Buffalo.Topos.Part02.IsGiraudTopos.isPretopos {E : Type u} [Category.{v} E]
    [HasFiniteColimits E] (hE : IsGiraudTopos E) : IsPretopos E :=
  have h := isGiraudTopos_iff.1 hE
  ⟨h.finiteLimits, inferInstance, h.universal_coproduct, h.mono_inj, h.disjoint, h.quotient⟩

/-! ## Elementary exactness properties -/

/-- A family of diagrams in `Δ`, each with a cone to it. -/
structure ConeFamily (Δ : Type w) [Category.{w} Δ] where
  /-- The indices. -/
  ι : Type w
  /-- The shapes of the diagrams. -/
  shape : ι → Type w
  [cat : ∀ i, SmallCategory (shape i)]
  /-- The diagrams. -/
  diag (i : ι) : shape i ⥤ Δ
  /-- The cones, with vertices in `Δ`. -/
  cone (i : ι) : Cone (diag i)

/-- A family of diagrams in `Δ`, each with a cocone under it. -/
structure CoconeFamily (Δ : Type w) [Category.{w} Δ] where
  /-- The indices. -/
  ι : Type w
  /-- The shapes of the diagrams. -/
  shape : ι → Type w
  [cat : ∀ i, SmallCategory (shape i)]
  /-- The diagrams. -/
  diag (i : ι) : shape i ⥤ Δ
  /-- The cocones, with vertices in `Δ`. -/
  cocone (i : ι) : Cocone (diag i)

attribute [instance] ConeFamily.cat CoconeFamily.cat

variable {Δ : Type w} [Category.{w} Δ] {C : Type u} [Category.{v} C] {C' : Type u'}
  [Category.{v} C']

/-- The functor `F : Δ ⥤ C` sends the cones of the family to limit cones. -/
def ConeFamily.AreLimits (K : ConeFamily Δ) (F : Δ ⥤ C) : Prop :=
  ∀ i, Nonempty (IsLimit (F.mapCone (K.cone i)))

/-- The functor `F : Δ ⥤ C` sends the cocones of the family to colimit cocones. -/
def CoconeFamily.AreColimits (K : CoconeFamily Δ) (F : Δ ⥤ C) : Prop :=
  ∀ i, Nonempty (IsColimit (F.mapCocone (K.cocone i)))

/-- PqCQM3Pcl6Q-23134 (6:25:34) [def] An elementary exactness property: a diagram type `Δ`, families
of diagrams `Δ'_i` and `Δ''_j` in `Δ` with cones to vertices `x'_i` and `x''_j` (hypotheses), and
families of diagrams `Λ'_α` and `Λ''_β` with vertices `y'_α` and `y''_β` (conclusions). -/
@[buffalo "PqCQM3Pcl6Q-23134"]
structure ElementaryExactness where
  /-- The diagram type. -/
  Δ : Type w
  [cat : SmallCategory Δ]
  /-- The cones assumed to be limits. -/
  hypLim : ConeFamily Δ
  /-- The cocones assumed to be colimits. -/
  hypColim : CoconeFamily Δ
  /-- The cones which must be limits. -/
  conclLim : ConeFamily Δ
  /-- The cocones which must be colimits. -/
  conclColim : CoconeFamily Δ

attribute [instance] ElementaryExactness.cat

/-- PqCQM3Pcl6Q-23134 (6:25:34) [def] The property is satisfied by the category `C`: each
realisation of `Δ` in `C` which makes each `x'_i` a limit and each `x''_j` a colimit of the
corresponding diagrams makes each `y'_α` a limit and each `y''_β` a colimit. -/
@[buffalo "PqCQM3Pcl6Q-23134"]
def ElementaryExactness.Holds (P : ElementaryExactness.{w}) (C : Type u) [Category.{v} C] :
    Prop :=
  ∀ F : P.Δ ⥤ C, P.hypLim.AreLimits F → P.hypColim.AreColimits F →
    P.conclLim.AreLimits F ∧ P.conclColim.AreColimits F

lemma ConeFamily.areLimits_comp_iff (K : ConeFamily Δ) (F : Δ ⥤ C) (e : C ⥤ C')
    [e.IsEquivalence] : K.AreLimits (F ⋙ e) ↔ K.AreLimits F :=
  forall_congr' fun _ => ⟨fun ⟨h⟩ => ⟨isLimitOfReflects e h⟩, fun ⟨h⟩ => ⟨isLimitOfPreserves e h⟩⟩

lemma CoconeFamily.areColimits_comp_iff (K : CoconeFamily Δ) (F : Δ ⥤ C) (e : C ⥤ C')
    [e.IsEquivalence] : K.AreColimits (F ⋙ e) ↔ K.AreColimits F :=
  forall_congr' fun _ =>
    ⟨fun ⟨h⟩ => ⟨isColimitOfReflects e h⟩, fun ⟨h⟩ => ⟨isColimitOfPreserves e h⟩⟩

lemma ConeFamily.areLimits_of_iso (K : ConeFamily Δ) {F F' : Δ ⥤ C} (e : F ≅ F')
    (h : K.AreLimits F) : K.AreLimits F' := fun _ =>
  ⟨IsLimit.mapConeEquiv e (h _).some⟩

lemma CoconeFamily.areColimits_of_iso (K : CoconeFamily Δ) {F F' : Δ ⥤ C} (e : F ≅ F')
    (h : K.AreColimits F) : K.AreColimits F' := fun _ =>
  ⟨IsColimit.mapCoconeEquiv e (h _).some⟩

/-- An elementary exactness property is invariant under the equivalences of categories. -/
theorem ElementaryExactness.holds_of_equivalence (P : ElementaryExactness.{w}) (e : C ≌ C')
    (h : P.Holds C) : P.Holds C' := fun F h1 h2 => by
  have h3 := h (F ⋙ e.inverse) ((P.hypLim.areLimits_comp_iff F _).2 h1)
    ((P.hypColim.areColimits_comp_iff F _).2 h2)
  exact ⟨(P.conclLim.areLimits_comp_iff F _).1 h3.1,
    (P.conclColim.areColimits_comp_iff F _).1 h3.2⟩

end Buffalo.Topos.Exactness
