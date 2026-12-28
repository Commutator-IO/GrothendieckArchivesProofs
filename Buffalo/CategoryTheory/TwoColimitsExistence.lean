/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.EnvelopeChange
public import Buffalo.CategoryTheory.TwoColimits
import Grothendieck.Attr

/-!
# Combining theories: the construction of the 2-colimits in `Cat_D`

Let `Ψ` be a diagram of categories of `Cat_D`. Following the recipe of the lectures for the 2-sum
of a family, take the envelope `E` in `Cat_D` of the Grothendieck construction `∫ Ψ` (for a family,
the disjoint union), and invert the arrows of `E` which express that the `Ψ(k) ⥤ E` are
`D`-functors, together with the images of the cocartesian arrows. The result is the 2-colimit
(`isBicolimitD_of_envelope`).

For a small class `D`, under hypothesis (H), it follows that every small diagram of algebraic
objects has a 2-colimit, that it is algebraic, and that the union of bases of the `Ψ(k)` satisfies
condition (G) in it (`exists_isBicolimitD_of_small`): the 2-limits, in particular the products, of
small diagrams of algebraic theories are algebraic theories.

## Main results

* `isBicolimitD_of_envelope`: the construction, for any `D` for which the envelope and the
  localisation exist;
* `IsBicolimitD.conditionG_sigma`: condition (G) for the union of the bases;
* `exists_isBicolimitD_of_small`, `exists_isTwoColimit_of_small`: existence and algebraicity, for a
  small class `D`, under (H);
* `isTwoSum_isEquivalence`: for a family, the 2-colimit represents the product of the theories.

## References

* the Buffalo lectures on topos theory (1973), video `PqCQM3Pcl6Q`, 9:12:18, 9:17:10, and video
  `4gynb9uTEE4`, 1:57:30
-/

@[expose] public section

universe w t v u v₀ u₀ v₁ u₁ ℓ

open CategoryTheory Limits Functor
open Buffalo.Topos.Envelope

namespace Buffalo.RelativeLimits

noncomputable section

variable {D : ShapeClass.{w, t}}

/-! ## The construction -/

section Construction

variable {K : Type u₁} [Category.{v₁} K] (Ψ : K ⥤ Cat.{v, u}) [∀ k, HasDLimits D (Ψ.obj k)]
  {E X : Type u} [Category.{v} E] [Category.{v} X] [HasDLimits D E]

/-- The cocartesian arrows of `∫ Ψ`. -/
abbrev CocartesianArrow : Type _ := {f : Arrow (Grothendieck Ψ) // IsIso f.hom.fiber}

/-- The arrows of the envelope `E` of `∫ Ψ` to be inverted: the images of the cocartesian arrows,
and the arrows expressing the defect of exactness of the `Ψ(k) ⥤ E`. -/
def exactness (j : Grothendieck Ψ ⥤ E) :
    CocartesianArrow Ψ ⊕ (Σ k, (allImageAxioms (D := D) (𝟭 (Ψ.obj k))).L ⊕
      (allImageAxioms (D := D) (𝟭 (Ψ.obj k))).M) → Arrow E
  | .inl f => Arrow.mk (j.map f.val.hom)
  | .inr k => comparison (allImageAxioms (𝟭 (Ψ.obj k.1))) (Grothendieck.ι Ψ k.1 ⋙ j) k.2

variable {Ψ}

theorem isPseudoCoconeD_iff_exactness {j : Grothendieck Ψ ⥤ E} {C : Type u} [Category.{v} C]
    {r : E ⥤ C} (hr : IsDFunctor D r) :
    IsPseudoCoconeD D Ψ (j ⋙ r) ↔ ∀ i, IsIso (r.map (exactness (D := D) Ψ j i).hom) := by
  have hk (k : K) : IsDFunctor D (Grothendieck.ι Ψ k ⋙ j ⋙ r) ↔
      ∀ i, IsIso (r.map (exactness (D := D) Ψ j (.inr ⟨k, i⟩)).hom) :=
    (isModel_imageAxioms_iff id id (𝟭 (Ψ.obj k)) ((Grothendieck.ι Ψ k ⋙ j) ⋙ r)).symm.trans
      (isModel_iff _ (Grothendieck.ι Ψ k ⋙ j) hr)
  constructor
  · rintro ⟨h, h'⟩ (⟨f, hf⟩ | ⟨k, i⟩)
    · exact h f.hom hf
    · exact (hk k).1 (h' k) i
  · intro h
    exact ⟨fun {x y} f hf => h (.inl ⟨Arrow.mk f, hf⟩), fun k => (hk k).2 fun i => h (.inr ⟨k, i⟩)⟩

/-- **The construction of the 2-colimits** in `Cat_D`: the localisation, at the arrows expressing
exactness, of the envelope of `∫ Ψ`. -/
theorem isBicolimitD_of_envelope {j : Grothendieck Ψ ⥤ E} (hj : IsEnvelope D j) {F : E ⥤ X}
    (hF : IsDLocalisation D (exactness (D := D) Ψ j) F) : IsBicolimitD D Ψ X (j ⋙ F) where
  hasDLimits := hF.hasDLimits
  isPseudoCocone := (isPseudoCoconeD_iff_exactness hF.isDFunctor).2 hF.isIso_map
  exists_lift C _ _ G hG := by
    obtain ⟨r, hr, ⟨e⟩⟩ := hj.exists_lift C G
    have h : IsPseudoCoconeD D Ψ (j ⋙ r) :=
      ⟨fun f hf => have := hG.1 f hf; (NatIso.isIso_map_iff e f).2 this,
        fun k => (hG.2 k).of_iso D (isoWhiskerLeft _ e.symm)⟩
    obtain ⟨r', hr', ⟨e'⟩⟩ := hF.exists_lift C r hr ((isPseudoCoconeD_iff_exactness hr).1 h)
    exact ⟨r', hr', ⟨Functor.associator _ _ _ ≪≫ isoWhiskerLeft j e' ≪≫ e⟩⟩
  bijective C _ _ r r' hr hr' :=
    (hj.bijective C _ _ (hF.isDFunctor.comp D hr) (hF.isDFunctor.comp D hr')).comp
      (hF.bijective C r r' hr hr')

end Construction

/-! ## Condition (G) for the union of the bases -/

/-- If each `i' k : I k → Ψ k` satisfies (G), then so does the family of all the `i' k x` in the
2-colimit. -/
theorem IsBicolimitD.conditionG_sigma {K : Type w} [Category.{v₁} K] {Ψ : K ⥤ Cat.{v, u}}
    {X : Type u} [Category.{v} X] {G : Grothendieck Ψ ⥤ X} (hG : IsBicolimitD D Ψ X G)
    {I : K → Type w} (i' : ∀ k, I k → Ψ.obj k) (hi' : ∀ k, ConditionG D (i' k)) :
    ConditionG D (fun x : Σ k, I k => G.obj ⟨x.1, i' x.1 x.2⟩) := by
  intro P _ hI hlim hcolim X
  have := hG.hasDLimits
  have hP : ∀ p, P (G.obj p) := by
    rintro ⟨k, y⟩
    have hk := hG.isPseudoCocone.2 k
    exact hi' k (P.inverseImage (Grothendieck.ι Ψ k ⋙ G)) inferInstance (fun x => hI ⟨k, x⟩)
      (fun k' => have := hlim k'; have := hk.1 k'; inferInstance)
      (fun k' => have := hcolim k'; have := hk.2 k'; inferInstance) y
  have hι := isDFunctor_ι D P hlim hcolim
  have := hasDLimits_fullSubcategory D P hlim hcolim
  have hG' : IsPseudoCoconeD D Ψ (P.lift G hP) := by
    refine ⟨fun f hf => ?_, fun k => isDFunctor_of_comp_ι D ?_⟩
    · have : IsIso (P.ι.map ((P.lift G hP).map f)) := hG.isPseudoCocone.1 f hf
      exact isIso_of_reflects_iso _ P.ι
    · exact (hG.isPseudoCocone.2 k).of_iso D
        (isoWhiskerLeft _ (P.liftCompιIso G hP).symm ≪≫ (Functor.associator _ _ _).symm)
  obtain ⟨r, hr, ⟨e'⟩⟩ := hG.exists_lift P.FullSubcategory (P.lift G hP) hG'
  obtain ⟨f⟩ := (hG.bijective _).nonempty_iso D (hr.comp D hι) (isDFunctor_id D _)
    (liftIso hP e')
  exact P.prop_of_iso (f.app X) (r.obj X).property

/-! ## Existence for a small class `D` -/

section Existence

/-- The envelope of a small category `A` satisfies (G), for the family of the objects of `A`. -/
theorem IsEnvelope.conditionG_functor {A : Type u₀} [Category.{v₀} A] {R : Type u} [Category.{v} R]
    {I : Type w} {o : I → A} (ho : ∀ a, ∃ x, Nonempty (o x ≅ a)) {j : A ⥤ R}
    (hj : IsEnvelope D j) : ConditionG D (fun x => j.obj (o x)) := by
  intro P _ hI hlim hcolim X
  have := hj.hasDLimits
  have hP (a : A) : P (j.obj a) := by
    obtain ⟨x, ⟨e⟩⟩ := ho a
    exact P.prop_of_iso (j.mapIso e) (hI x)
  have hι := isDFunctor_ι D P hlim hcolim
  have := hasDLimits_fullSubcategory D P hlim hcolim
  obtain ⟨r, hr, ⟨e'⟩⟩ := hj.exists_lift P.FullSubcategory (P.lift j hP)
  obtain ⟨f⟩ := (hj.bijective _).nonempty_iso D (hr.comp D hι) (isDFunctor_id D _)
    (liftIso hP e')
  exact P.prop_of_iso (f.app X) (r.obj X).property

/-- The envelope of a category depends only on the category up to equivalence. -/
theorem IsEnvelope.of_equivalence {A : Type u₀} [Category.{v₀} A] {B : Type u₁} [Category.{v₁} B]
    {R : Type u} [Category.{v} R] {j : A ⥤ R} (hj : IsEnvelope D j) (e : A ≌ B) :
    IsEnvelope D (e.inverse ⋙ j) where
  hasDLimits := hj.hasDLimits
  exists_lift C _ _ G := by
    obtain ⟨r, hr, ⟨e'⟩⟩ := hj.exists_lift C (e.functor ⋙ G)
    exact ⟨r, hr, ⟨isoWhiskerLeft e.inverse e' ≪≫ (Functor.associator _ _ _).symm ≪≫
      isoWhiskerRight e.counitIso G ≪≫ leftUnitor G⟩⟩
  bijective C _ _ r r' hr hr' := by
    let W := (whiskeringLeft B A C).obj e.inverse
    have h : Function.Bijective (fun τ : j ⋙ r ⟶ j ⋙ r' => Functor.whiskerLeft e.inverse τ) :=
      ⟨W.map_injective (X := j ⋙ r) (Y := j ⋙ r'), W.map_surjective (X := j ⋙ r) (Y := j ⋙ r')⟩
    exact h.comp (hj.bijective C r r' hr hr')

theorem isIso_map_iff_of_arrow_iso {A : Type u₀} [Category.{v₀} A] {B : Type u₁} [Category.{v₁} B]
    (F : A ⥤ B) {f g : Arrow A} (e : f ≅ g) : IsIso (F.map f.hom) ↔ IsIso (F.map g.hom) :=
  Arrow.isIso_hom_iff_isIso_hom_of_isIso (F.mapArrow.mapIso e).hom

/-- For a small class `D` and under (H), an essentially small category of `Cat_D` has a
localisation at any family of arrows. -/
theorem HypothesisH.exists_localisation (hH : HypothesisH.{w, t, v, u} D) {R : Type u}
    [Category.{v} R] [HasDLimits D R] [EssentiallySmall.{w} R] {κ : Type ℓ} (s : κ → Arrow R) :
    ∃ (R' : Type u) (_ : Category.{v} R') (F : R ⥤ R'), IsDLocalisation D s F := by
  let e := equivSmallModel.{w} R
  let κ' : Type w :=
    {a : Arrow (SmallModel.{w} R) // ∃ k, Nonempty (s k ≅ e.inverse.mapArrow.obj a)}
  let s' : κ' → Arrow R := fun a => e.inverse.mapArrow.obj a.val
  have key {C : Type u} [Category.{v} C] (F : R ⥤ C) :
      (∀ k, IsIso (F.map (s k).hom)) ↔ ∀ a, IsIso (F.map (s' a).hom) := by
    constructor
    · rintro h ⟨a, k, ⟨i⟩⟩
      exact (isIso_map_iff_of_arrow_iso F i).1 (h k)
    · intro h k
      let i : s k ≅ e.inverse.mapArrow.obj (e.functor.mapArrow.obj (s k)) :=
        Arrow.isoMk (e.unitIso.app _) (e.unitIso.app _) (e.unitIso.hom.naturality (s k).hom).symm
      exact (isIso_map_iff_of_arrow_iso F i).2 (h ⟨_, k, ⟨i⟩⟩)
  obtain ⟨R', _, F, hF⟩ := hH.localisation R κ' s'
  exact ⟨R', _, F, hF.hasDLimits, hF.isDFunctor, (key F).2 hF.isIso_map,
    fun C _ _ ψ hψ h => hF.exists_lift C ψ hψ ((key ψ).1 h), hF.bijective⟩

/-- The Grothendieck construction of a small diagram of essentially small categories is essentially
small. -/
theorem essentiallySmall_grothendieck {K : Type v} [SmallCategory K] (Ψ : K ⥤ Cat.{v, u})
    [∀ k, EssentiallySmall.{v} (Ψ.obj k)] : EssentiallySmall.{v} (Grothendieck Ψ) := by
  rw [essentiallySmall_iff]
  refine ⟨?_, inferInstance⟩
  let q (x : Σ k, SmallModel.{v} (Ψ.obj k)) : Skeleton (Grothendieck Ψ) :=
    toSkeleton ((Grothendieck.ι Ψ x.1).obj ((equivSmallModel.{v} (Ψ.obj x.1)).inverse.obj x.2))
  refine small_of_surjective (f := q) fun y => ?_
  obtain ⟨⟨k, p⟩, rfl⟩ := Quotient.mk_surjective y
  exact ⟨⟨k, (equivSmallModel.{v} (Ψ.obj k)).functor.obj p⟩, Quotient.sound
    ⟨(Grothendieck.ι Ψ k).mapIso ((equivSmallModel.{v} (Ψ.obj k)).unitIso.app p).symm⟩⟩

/-- For a small class `D` and under (H): a small diagram of algebraic categories, with bases
`i k : I k → Ψ k` satisfying (G), has a 2-colimit `X` in `Cat_D`; `X` is algebraic, and the union of
the bases satisfies (G) in `X`. -/
theorem exists_isBicolimitD_of_small {D : ShapeClass.{v, t}} (hD : D.IsSmall)
    (hH : HypothesisH.{v, t, v, u} D) {K : Type v} [SmallCategory K] (Ψ : K ⥤ Cat.{v, u})
    [∀ k, HasDLimits D (Ψ.obj k)] {I : K → Type v} (i : ∀ k, I k → Ψ.obj k)
    (hi : ∀ k, ConditionG D (i k)) :
    ∃ (X : Type u) (_ : Category.{v} X) (G : Grothendieck Ψ ⥤ X), IsBicolimitD D Ψ X G ∧
      IsDAlgebraic D X ∧ ConditionG D (fun x : Σ k, I k => G.obj ⟨x.1, i x.1 x.2⟩) := by
  have (k : K) : EssentiallySmall.{v} (Ψ.obj k) := (hi k).essentiallySmall hD
  have := essentiallySmall_grothendieck Ψ
  let e := (equivSmallModel.{v} (Grothendieck Ψ)).symm
  obtain ⟨E, _, j, hj⟩ := hH.envelope (SmallModel.{v} (Grothendieck Ψ))
  have := hj.hasDLimits
  have hE : ConditionG D (fun x => j.obj x) :=
    hj.conditionG_functor (o := fun x : SmallModel.{v} (Grothendieck Ψ) => x)
      fun a => ⟨a, ⟨Iso.refl _⟩⟩
  have := hE.essentiallySmall hD
  obtain ⟨X, _, F, hF⟩ := hH.exists_localisation (exactness (D := D) Ψ (e.inverse ⋙ j))
  have h := isBicolimitD_of_envelope (hj.of_equivalence e) hF
  have hG := h.conditionG_sigma i hi
  have := h.hasDLimits
  exact ⟨X, _, _, h, (isDAlgebraic_iff_essentiallySmall hD hH X).2 (hG.essentiallySmall hD), hG⟩

/-- 4gynb9uTEE4-7050 (1:57:30) and PqCQM3Pcl6Q-33430 (9:17:10) [prop] For a small class `D` and
under (H), the 2-limit of a small diagram of algebraic theories is an algebraic theory: it is
represented by the 2-colimit `X` of the `Φ(k)`, which is algebraic, and the union of the bases
satisfies condition (G) in `X`. (The index category may be any small category.) -/
@[buffalo "PqCQM3Pcl6Q-33430", buffalo "4gynb9uTEE4-7050"]
theorem exists_isTwoColimit_of_small {D : ShapeClass.{v, t}} (hD : D.IsSmall)
    (hH : HypothesisH.{v, t, v, v + 1} D) {K : Type v} [SmallCategory K]
    (Φ : K ⥤ Cat.{v, v + 1}) [∀ k, HasDLimits D (Φ.obj k)]
    (hΦ : ∀ {k l : K} (f : k ⟶ l), IsDFunctor D (Φ.map f).toFunctor) {I : K → Type v}
    (i : ∀ k, I k → Φ.obj k) (hi : ∀ k, IsDBasic D (i k)) :
    ∃ (X : Type (v + 1)) (_ : Category.{v} X)
      (ξ : CartesianSections (cohomPseudo D Φ.toPseudofunctor' hΦ X)),
      IsTwoColimit X ξ ∧ IsDAlgebraic D X ∧
        ConditionG D (fun x : Σ k, I k => (ξ.obj.obj (.op x.1)).obj.obj (i x.1 x.2)) := by
  obtain ⟨X, _, G, h, h', hG⟩ :=
    exists_isBicolimitD_of_small hD hH Φ i fun k => (hi k).conditionG
  exact ⟨X, _, _, h.isTwoColimit hΦ, h', hG⟩

/-- 4gynb9uTEE4-7050 (1:57:30) [prop, partial] The case of a common base `I`: if the transition
functors `Φ(k) ⥤ Φ(l)` are compatible with functions `i k : I → Φ(k)` which satisfy condition (G),
for instance bases, and if the diagram is connected, then `I → X` satisfies condition (G) in the
2-colimit `X`. (That `I` itself is a base of `X` is not proved here. That `X` exists and is
algebraic, for a small class `D` and under (H), is `exists_isTwoColimit_of_small`.)

It is also 4gynb9uTEE4-451 (0:07:31) [prop, partial], if « strictly cogenerating » is read as
condition (G), generation under iterated limits. -/
@[buffalo "4gynb9uTEE4-7050", buffalo "4gynb9uTEE4-451"]
theorem conditionG_common_base {D : ShapeClass.{w, t}} {K : Type u₁} [Category.{v₁} K]
    [IsConnected K] {Ψ : K ⥤ Cat.{v, u}} {X : Type u} [Category.{v} X] {G : Grothendieck Ψ ⥤ X}
    (h : IsBicolimitD D Ψ X G) {I : Type w} (i : ∀ k, I → Ψ.obj k) (hi : ∀ k, ConditionG D (i k))
    (c : ∀ {k l : K} (f : k ⟶ l) (x : I), Nonempty ((Ψ.map f).toFunctor.obj (i k x) ≅ i l x))
    (k₀ : K) : ConditionG D (fun x => G.obj ⟨k₀, i k₀ x⟩) := by
  have key (x : I) (k : K) : Nonempty (G.obj ⟨k, i k x⟩ ≅ G.obj ⟨k₀, i k₀ x⟩) := by
    refine Nonempty.elim (α := Nonempty (G.obj ⟨k, i k x⟩ ≅ G.obj ⟨k₀, i k₀ x⟩)) ?_ fun h => h
    refine isPreconnected_induction (Z := fun k => Nonempty (G.obj ⟨k, i k x⟩ ≅
      G.obj ⟨k₀, i k₀ x⟩)) (fun {k l} f => ?_) (fun {k l} f => ?_) (j₀ := k₀) ⟨Iso.refl _⟩ k
    · rintro ⟨e⟩
      obtain ⟨a⟩ := c f x
      let m : (⟨k, i k x⟩ : Grothendieck Ψ) ⟶ ⟨l, (Ψ.map f).toFunctor.obj (i k x)⟩ := ⟨f, 𝟙 _⟩
      have : IsIso (G.map m) := h.isPseudoCocone.1 m (inferInstanceAs (IsIso (𝟙 _)))
      exact ⟨(G.mapIso ((Grothendieck.ι Ψ l).mapIso a)).symm ≪≫
        (asIso (G.map m)).symm ≪≫ e⟩
    · rintro ⟨e⟩
      obtain ⟨a⟩ := c f x
      let m : (⟨k, i k x⟩ : Grothendieck Ψ) ⟶ ⟨l, (Ψ.map f).toFunctor.obj (i k x)⟩ := ⟨f, 𝟙 _⟩
      have : IsIso (G.map m) := h.isPseudoCocone.1 m (inferInstanceAs (IsIso (𝟙 _)))
      exact ⟨asIso (G.map m) ≪≫ G.mapIso ((Grothendieck.ι Ψ l).mapIso a) ≪≫ e⟩
  exact h.conditionG D i hi fun k x => (key x k).some

end Existence

/-! ## Families of theories -/

section Families

variable {D : ShapeClass.{w, t}} {ι : Type u₁} (R : ι → Type u) [∀ α, Category.{v} (R α)]

/-- A family of categories, as a diagram on a discrete category. -/
abbrev famDiagram : Discrete ι ⥤ Cat.{v, u} := Discrete.functor fun α => Cat.of (R α)

variable {R}

theorem famDiagram_comp {C : Type u} [Category.{v} C] (ψ : ∀ α, R α ⥤ C) {k l : Discrete ι}
    (f : k ⟶ l) : ψ k.as = ((famDiagram R).map f).toFunctor ⋙ ψ l.as := by
  obtain ⟨k⟩ := k
  obtain ⟨l⟩ := l
  obtain rfl : k = l := Discrete.eq_of_hom f
  obtain rfl : f = 𝟙 _ := Subsingleton.elim _ _
  rw [(famDiagram R).map_id]
  rfl

theorem famDiagram_map {C : Type u} [Category.{v} C] (ψ : ∀ α, R α ⥤ C) {k l : Discrete ι}
    (f : k ⟶ l) {x y : R k.as} (h : x ⟶ y) :
    (ψ l.as).map (((famDiagram R).map f).toFunctor.map h) =
      eqToHom (Functor.congr_obj (famDiagram_comp ψ f) x).symm ≫ (ψ k.as).map h ≫
        eqToHom (Functor.congr_obj (famDiagram_comp ψ f) y) := by
  have := Functor.congr_hom (famDiagram_comp ψ f) h
  rw [this]
  simp

/-- The functor on the disjoint union defined by functors `R α ⥤ C`. -/
def famDesc {C : Type u} [Category.{v} C] (ψ : ∀ α, R α ⥤ C) : Grothendieck (famDiagram R) ⥤ C where
  obj x := (ψ x.base.as).obj x.fiber
  map {x y} f := eqToHom (Functor.congr_obj (famDiagram_comp ψ f.base) x.fiber) ≫
    (ψ y.base.as).map f.fiber
  map_id x := by
    rw [Grothendieck.id_fiber, eqToHom_map]
    exact (eqToHom_trans _ _).trans (eqToHom_refl _ rfl)
  map_comp {x y z} f g := by
    rw [Grothendieck.comp_fiber]
    have h := famDiagram_map ψ g.base f.fiber
    simp only [Functor.map_comp, eqToHom_map, Category.assoc]
    rw [h]
    simp only [Category.assoc, eqToHom_trans_assoc]

theorem eqToHom_comp_map {A : Type u₀} [Category.{v₀} A] {B : Type u₁} [Category.{v₁} B]
    (F : A ⥤ B) {a b c : A} (h : a = b) (f : b ⟶ c) (h' : F.obj b = F.obj a) :
    eqToHom h' ≫ F.map (eqToHom h ≫ f) = F.map f := by
  subst h
  simp

theorem eqToHom_comp₃ {A : Type u₀} [Category.{v₀} A] {a b c d : A} (h₁ : a = b) (h₂ : b = c)
    (h₃ : c = a) (f : a ⟶ d) : eqToHom h₁ ≫ eqToHom h₂ ≫ eqToHom h₃ ≫ f = f := by
  subst h₁ h₂
  simp

/-- `famDesc ψ` restricts to `ψ α` on `R α`. -/
def famDescIso {C : Type u} [Category.{v} C] (ψ : ∀ α, R α ⥤ C) (α : ι) :
    Grothendieck.ι (famDiagram R) ⟨α⟩ ⋙ famDesc ψ ≅ ψ α :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun {x y} h => by
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    exact eqToHom_comp_map (ψ α) _ h _)

theorem famDesc_isPseudoCoconeD {C : Type u} [Category.{v} C] {ψ : ∀ α, R α ⥤ C}
    (hψ : ∀ α, IsDFunctor D (ψ α)) : IsPseudoCoconeD D (famDiagram R) (famDesc ψ) :=
  ⟨fun {x y} f hf => IsIso.comp_isIso'
    (eqToIso (Functor.congr_obj (famDiagram_comp ψ f.base) x.fiber)).isIso_hom
    (@Functor.map_isIso _ _ _ _ _ _ (ψ y.base.as) f.fiber hf),
    fun k => (hψ k.as).of_iso D (famDescIso ψ k.as).symm⟩

/-- An arrow of the disjoint union comes from an arrow of one of the categories. -/
theorem famDiagram_exists_map {α : ι} {p q : R α}
    (f : (Grothendieck.ι (famDiagram R) ⟨α⟩).obj p ⟶ (Grothendieck.ι (famDiagram R) ⟨α⟩).obj q) :
    ∃ h : p ⟶ q, (Grothendieck.ι (famDiagram R) ⟨α⟩).map h = f := by
  have hb : f.base = 𝟙 _ := Subsingleton.elim _ _
  have e : p = ((famDiagram R).map f.base).toFunctor.obj p :=
    (congrArg (fun m : (⟨α⟩ : Discrete ι) ⟶ ⟨α⟩ => ((famDiagram R).map m).toFunctor.obj p) hb).trans
      (Functor.congr_obj (congrArg Cat.Hom.toFunctor ((famDiagram R).map_id ⟨α⟩)) p) |>.symm
  refine ⟨eqToHom e ≫ f.fiber, ?_⟩
  refine Grothendieck.ext _ _ hb.symm ?_
  exact eqToHom_comp₃ (A := R α) _ _ _ f.fiber

/-- The components `R α ⥤ X` of a functor on the disjoint union. -/
abbrev famInc {X : Type u} [Category.{v} X] (G : Grothendieck (famDiagram R) ⥤ X) (α : ι) :
    R α ⥤ X :=
  Grothendieck.ι (famDiagram R) ⟨α⟩ ⋙ G

/-- The restriction `Hom_D(X, C) ⥤ ∏ Hom_D(R α, C)`. -/
def famRestrict {X : Type u} [Category.{v} X] {G : Grothendieck (famDiagram R) ⥤ X}
    (hG : IsPseudoCoconeD D (famDiagram R) G) (C : Type u) [Category.{v} C] :
    DFunctor D X C ⥤ ∀ α, DFunctor D (R α) C where
  obj r α := ⟨famInc G α ⋙ r.obj, (hG.2 ⟨α⟩).comp D r.property⟩
  map τ α := ObjectProperty.homMk (Functor.whiskerLeft (famInc G α) τ.hom)

/-- PqCQM3Pcl6Q-33138 (9:12:18) [def] The 2-sum `X` in `Cat_D` of a family of categories `R α`
represents the product of the theories represented by the `R α`:
`Hom_D(X, C) ≌ ∏ Hom_D(R α, C)`. By `isBicolimitD_of_envelope`, it is obtained from the disjoint
union by taking its envelope in `Cat_D` and by inverting the arrows expressing exactness. -/
@[buffalo "PqCQM3Pcl6Q-33138"]
theorem isTwoSum_isEquivalence {X : Type u} [Category.{v} X] {G : Grothendieck (famDiagram R) ⥤ X}
    (h : IsBicolimitD D (famDiagram R) X G) (C : Type u) [Category.{v} C] [HasDLimits D C] :
    (famRestrict h.isPseudoCocone C).IsEquivalence where
  faithful := ⟨fun {r r' τ τ'} e => ObjectProperty.hom_ext _
    ((h.bijective C r.obj r'.obj r.property r'.property).1 (NatTrans.ext (funext fun x =>
      congrArg (fun t => (t x.base.as).hom.app x.fiber) e)))⟩
  full := ⟨fun {r r'} σ => by
    let σ' : G ⋙ r.obj ⟶ G ⋙ r'.obj :=
      { app := fun x => (σ x.base.as).hom.app x.fiber
        naturality := by
          rintro ⟨⟨a⟩, p⟩ ⟨⟨b⟩, q⟩ f
          obtain rfl : a = b := Discrete.eq_of_hom f.base
          obtain ⟨m, rfl⟩ := famDiagram_exists_map (R := R) (α := a) (p := p) (q := q) f
          exact (σ a).hom.naturality m }
    obtain ⟨τ, hτ⟩ := (h.bijective C r.obj r'.obj r.property r'.property).2 σ'
    exact ⟨ObjectProperty.homMk τ, funext fun α => ObjectProperty.hom_ext _
      (NatTrans.ext (funext fun p => congrArg (fun t => t.app ⟨⟨α⟩, p⟩) hτ))⟩⟩
  essSurj := ⟨fun ψ => by
    obtain ⟨r, hr, ⟨e⟩⟩ := h.exists_lift C (famDesc fun α => (ψ α).obj)
      (famDesc_isPseudoCoconeD fun α => (ψ α).property)
    exact ⟨⟨r, hr⟩, ⟨Pi.isoMk fun α => ObjectProperty.isoMk _
      (Functor.associator _ _ _ ≪≫ isoWhiskerLeft _ e ≪≫ famDescIso _ α)⟩⟩⟩

/-- PqCQM3Pcl6Q-33138 (9:12:18) [def, partial] For a small class `D` and under (H), the product of a
small family of algebraic theories, with bases `i α : I α → R α`, is algebraic: it is represented by
the 2-sum `X`, which exists and is algebraic, and `∐ I α → X` satisfies condition (G). (That
`∐ I α` itself is a base of `X`, in the sense of the transfinite sequences, is not proved here.) -/
@[buffalo "PqCQM3Pcl6Q-33138"]
theorem exists_twoSum_of_small {D : ShapeClass.{v, t}} (hD : D.IsSmall)
    (hH : HypothesisH.{v, t, v, u} D) {ι : Type v} (R : ι → Type u) [∀ α, Category.{v} (R α)]
    [hR : ∀ α, HasDLimits D (R α)] {I : ι → Type v} (i : ∀ α, I α → R α)
    (hi : ∀ α, IsDBasic D (i α)) :
    ∃ (X : Type u) (_ : Category.{v} X) (G : Grothendieck (famDiagram R) ⥤ X)
      (hG : IsPseudoCoconeD D (famDiagram R) G), HasDLimits D X ∧
        (∀ (C : Type u) [Category.{v} C] [HasDLimits D C], (famRestrict hG C).IsEquivalence) ∧
          IsDAlgebraic D X ∧ ConditionG D (fun x : Σ α, I α => (famInc G x.1).obj (i x.1 x.2)) := by
  have (k : Discrete ι) : HasDLimits D ((famDiagram R).obj k) := hR k.as
  obtain ⟨X, _, G, h, h', hG⟩ := exists_isBicolimitD_of_small hD hH (famDiagram R)
    (fun k => i k.as) fun k => (hi k.as).conditionG
  refine ⟨X, _, G, h.isPseudoCocone, h.hasDLimits, fun C _ _ => isTwoSum_isEquivalence h C, h', ?_⟩
  intro P hP hI hl hc
  exact hG P hP (fun x => hI ⟨x.1.as, x.2⟩) hl hc

end Families

end

end Buffalo.RelativeLimits
