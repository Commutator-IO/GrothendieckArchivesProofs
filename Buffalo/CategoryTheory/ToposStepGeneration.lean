/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.ToposCollage
public import Buffalo.CategoryTheory.ToposStep
import Grothendieck.Attr

/-!
# Buffalo, topos theory: what generates a topos after the adjunction of arrows

The entry 6683 of the index says that, if a topos `R'` is deduced from a topos `R` by adjoining
arrows, the images of the objects of `R` generate `R'`. This is false (see
`Buffalo.CategoryTheory.GenerationByProducts`). We prove a corrected statement, which is ours: the
finite limits in `R'` of diagrams made of images of objects of `R` generate `R'`; so do the
subobjects of the images of the objects of `R`.

## Main definitions

* `CoveredBy P X`: the arrows to `X` whose source satisfies `P` form an epimorphic family.

## Main results

* `exists_lexHull`: a small set of objects is contained in a small full subcategory stable under
  finite limits;
* `IsStep.coveredBy`: a class of objects of `R'` which is stable under finite limits and contains
  the images of the objects of `R` generates `R'`;
* `IsStep.coveredBy_subobjects`: the subobjects of the images of the objects of `R` generate `R'`.

## References

* Alexander Grothendieck, *Topos theory*, course at SUNY Buffalo, 1973.
-/

@[expose] public section

universe v w

open CategoryTheory Limits Opposite

namespace Buffalo.Topos.Step

open Buffalo.Topos.Part02 Buffalo.Topos.Exactness Buffalo.Topos.Classify Buffalo.Topos.TwoColim

/-! ## Small subcategories stable under finite limits -/

/-- The closure under finite limits of a small family of objects is the essential image of a small
full subcategory with finite limits. -/
theorem exists_lexHull {B : Type w} [Category.{v} B] [HasFiniteLimits B] {ι : Type v} (G : ι → B) :
    ∃ (C : Type v) (_ : SmallCategory C) (_ : HasFiniteLimits C) (i : C ⥤ B) (_ : i.Full)
      (_ : i.Faithful) (_ : PreservesFiniteLimits i),
      (∀ c, (ObjectProperty.ofObj G).limitsClosure lexShape (i.obj c)) ∧
        ∀ s, ∃ c, Nonempty (i.obj c ≅ G s) := by
  let P₀ : ObjectProperty B := ObjectProperty.ofObj G
  let P : ObjectProperty B := P₀.limitsClosure lexShape
  have h0 : ∀ s, P (G s) := fun s =>
    P₀.le_limitsClosure lexShape _ (ObjectProperty.ofObj_apply _ s)
  have : ∀ b, Small.{v} (lexShape b) := fun b => match b with
    | true => inferInstanceAs (Small.{v} WalkingCospan)
    | false => inferInstanceAs (Small.{v} (Discrete PEmpty))
  have : ObjectProperty.EssentiallySmall.{v} P := by
    dsimp only [P]
    infer_instance
  have : P.IsClosedUnderLimitsOfShape WalkingCospan :=
    inferInstanceAs ((P₀.limitsClosure lexShape).IsClosedUnderLimitsOfShape (lexShape true))
  have : P.IsClosedUnderLimitsOfShape (Discrete PEmpty) :=
    inferInstanceAs ((P₀.limitsClosure lexShape).IsClosedUnderLimitsOfShape (lexShape false))
  have h1 : HasPullbacks P.FullSubcategory := inferInstance
  have h2 : HasTerminal P.FullSubcategory := inferInstance
  have h3 : HasFiniteLimits P.FullSubcategory := hasFiniteLimits_of_hasTerminal_and_pullbacks
  have h4 : PreservesLimitsOfShape WalkingCospan P.ι := inferInstance
  have h5 : PreservesLimitsOfShape (Discrete PEmpty) P.ι := inferInstance
  have h6 : PreservesFiniteLimits P.ι := preservesFiniteLimits_of_preservesTerminal_and_pullbacks _
  let q := equivSmallModel.{v} P.FullSubcategory
  exact ⟨SmallModel.{v} P.FullSubcategory, inferInstance,
    ⟨fun _ _ _ => Adjunction.hasLimitsOfShape_of_equivalence q.inverse⟩, q.inverse ⋙ P.ι,
    inferInstance, inferInstance, comp_preservesFiniteLimits _ _,
    fun c => (q.inverse.obj c).property, fun s => ⟨q.functor.obj ⟨G s, h0 s⟩,
      ⟨P.ι.mapIso (q.unitIso.app _).symm⟩⟩⟩

/-! ## The objects covered by a class of objects -/

section Covered

variable {X : Type w} [Category.{v} X]

/-- The arrows with target `A` whose source satisfies `P` form an epimorphic family. -/
def CoveredBy (P : ObjectProperty X) : ObjectProperty X := fun A =>
  ∀ ⦃Z : X⦄ (f g : A ⟶ Z), (∀ ⦃Q : X⦄, P Q → ∀ a : Q ⟶ A, a ≫ f = a ≫ g) → f = g

variable {P : ObjectProperty X}

lemma CoveredBy.of_prop {A : X} (h : P A) : CoveredBy P A := fun _ f g H => by
  simpa using H h (𝟙 A)

lemma CoveredBy.trans {P' : ObjectProperty X} (h : ∀ A, P A → CoveredBy P' A) {A : X}
    (hA : CoveredBy P A) : CoveredBy P' A := fun _ f g H => hA f g fun Q hQ a =>
  h Q hQ _ _ fun Q' hQ' a' => by simpa only [Category.assoc] using H hQ' (a' ≫ a)

/-- The epimorphic families of a topos are universal, even if they are not small. -/
lemma CoveredBy.pullback (hX : IsGiraudTopos X) {A T : X} (hA : CoveredBy P A) (t : T ⟶ A)
    {Z : X} (f g : T ⟶ Z) (H : ∀ ⦃S Q : X⦄ (k : S ⟶ T) (q : S ⟶ Q) (a : Q ⟶ A), P Q →
      k ≫ t = q ≫ a → k ≫ f = k ≫ g) : f = g := by
  have := hX.finiteLimits
  obtain ⟨ι, G, hG⟩ := hX.generator
  let κ := Σ s : ι, {k : G s ⟶ A // ∃ (Q : X) (_ : P Q) (q : G s ⟶ Q) (a : Q ⟶ A), k = q ≫ a}
  have h1 : IsCover fun x : κ => x.2.val := (isGiraudTopos_iff.1 hX).cover_of_jointlyEpi _
    fun u v h => hA u v fun Q hQ a => hG _ _ fun s q => by
      simpa only [Category.assoc] using h ⟨s, q ≫ a, Q, hQ, q, a, rfl⟩
  refine h1 t f g fun ⟨s, k, Q, hQ, q, a, hk⟩ S l l' hl => H l (l' ≫ q) a hQ ?_
  rw [hl, Category.assoc]
  exact congrArg (l' ≫ ·) hk

/-- A class of objects stable under subobjects, which contains a final object and the products of
two of its objects. -/
structure IsSubClosed (P : ObjectProperty X) : Prop where
  mono : ∀ ⦃A B : X⦄ (m : A ⟶ B) [Mono m], P B → P A
  terminal : ∃ A, P A ∧ Nonempty (IsTerminal A)
  prod : ∀ ⦃A B : X⦄, P A → P B → ∃ c : BinaryFan A B, P c.pt ∧ Nonempty (IsLimit c)

variable (hX : IsGiraudTopos X) (hP : IsSubClosed P)

include hP in
lemma CoveredBy.of_isTerminal {A : X} (hA : IsTerminal A) : CoveredBy P A := by
  obtain ⟨B, hB, ⟨hB'⟩⟩ := hP.terminal
  exact .of_prop (hP.mono (hB'.uniqueUpToIso hA).inv hB)

include hX hP in
/-- The fibre products of objects covered by `P` are covered by `P`. -/
lemma CoveredBy.of_isPullback {A B C D : X} {f : A ⟶ C} {g : B ⟶ C} {p : D ⟶ A} {q : D ⟶ B}
    (h : IsPullback p q f g) (hA : CoveredBy P A) (hB : CoveredBy P B) : CoveredBy P D := by
  have := hX.finiteLimits
  intro Z u v H
  refine hA.pullback hX p u v fun S Q k x a hQ hk => ?_
  refine hB.pullback hX (k ≫ q) _ _ fun S' Q' k' x' a' hQ' hk' => ?_
  obtain ⟨c, hc, ⟨hl⟩⟩ := hP.prod hQ hQ'
  -- the subobject `Q ×_C Q'` of the product
  let E := equalizer (c.fst ≫ a ≫ f) (c.snd ≫ a' ≫ g)
  let m : E ⟶ c.pt := equalizer.ι _ _
  have hm : (m ≫ c.fst ≫ a) ≫ f = (m ≫ c.snd ≫ a') ≫ g := by
    simpa only [Category.assoc] using equalizer.condition (c.fst ≫ a ≫ f) (c.snd ≫ a' ≫ g)
  obtain ⟨l, h1, h2⟩ := BinaryFan.IsLimit.lift' hl (k' ≫ x) x'
  have h3 : l ≫ c.fst ≫ a = (k' ≫ k) ≫ p := by
    rw [reassoc_of% h1, Category.assoc, hk]
  have h4 : l ≫ c.snd ≫ a' = (k' ≫ k) ≫ q := by
    rw [reassoc_of% h2, Category.assoc, hk']
  let r : S' ⟶ E := equalizer.lift l (by
    have h5 := congrArg (· ≫ f) h3
    have h6 := congrArg (· ≫ g) h4
    simp only [Category.assoc] at h5 h6
    rw [h5, h6, h.w])
  have hr : r ≫ m = l := equalizer.lift_ι _ _
  have h5 : k' ≫ k = r ≫ h.lift _ _ hm := h.hom_ext
    (by rw [← h3, Category.assoc, h.lift_fst, reassoc_of% hr])
    (by rw [← h4, Category.assoc, h.lift_snd, reassoc_of% hr])
  rw [← Category.assoc, ← Category.assoc, h5, Category.assoc, Category.assoc,
    H (hP.mono m hc) (h.lift _ _ hm)]

include hX hP in
/-- If `P` is stable under subobjects and finite products, the finite limits of objects covered by
`P` are covered by `P`. -/
theorem limitsClosure_le_coveredBy {P₀ : ObjectProperty X} (h : P₀ ≤ CoveredBy P) :
    P₀.limitsClosure lexShape ≤ CoveredBy P := by
  have := hX.finiteLimits
  have hiso : (CoveredBy P).IsClosedUnderIsomorphisms := ⟨fun {A B} e hA Z f g H => by
    rw [← cancel_epi e.hom]
    exact hA _ _ fun Q hQ a => by simpa only [Category.assoc] using H hQ (a ≫ e.hom)⟩
  have h1 (b : Bool) : (CoveredBy P).IsClosedUnderLimitsOfShape (lexShape b) := match b with
    | true => ⟨fun A ⟨pr⟩ => by
        have h2 := IsPullback.of_isLimit_cone pr.isLimit
        exact .of_isPullback hX hP h2 (pr.prop_diag_obj _) (pr.prop_diag_obj _)⟩
    | false => ⟨fun A ⟨pr⟩ => .of_isTerminal hP
        (have : IsEmpty (lexShape false) := inferInstanceAs (IsEmpty (Discrete PEmpty))
         isLimitEquivIsTerminalOfIsEmpty _ _ pr.isLimit)⟩
  exact ObjectProperty.limitsClosure_le h

end Covered

/-! ## The adjunction of arrows and axioms -/

section Main

variable {R R' : Type (v + 1)} [Category.{v} R] [Category.{v} R'] {F : R ⥤ R'} {H : Type v}
  {S T : H → R} {u : ∀ h, F.obj (S h) ⟶ F.obj (T h)} {Sig : MorphismProperty R}

/-- Correction (ours) of the entry ORG14LNb5gE-6683 (1:51:23) of the index. Let the topos `R'` be
deduced from the topos `R` by the adjunction of arrows between images of objects of `R`, and of
axioms. A class of objects of `R'` which contains the images of the objects of `R` and is stable
under finite limits generates `R'`: every object of `R'` is covered by objects of this class. So the
finite limits of diagrams made of images of objects of `R` and of arrows of `R'` generate `R'`,
whereas the images themselves need not (`Endo.not_generated_by_images`). -/
@[buffalo "ORG14LNb5gE-6683"]
theorem IsStep.coveredBy (hF : IsStep F S T u Sig) (hR : IsGiraudTopos R) (hR' : IsGiraudTopos R')
    (P : ObjectProperty R') [P.IsClosedUnderIsomorphisms]
    [∀ b, P.IsClosedUnderLimitsOfShape (lexShape b)] (hP : ∀ r, P (F.obj r)) (X : R') :
    CoveredBy P X := by
  have := hR.finiteLimits
  have := hR'.finiteLimits
  have := hF.isInverseImage.1
  obtain ⟨ι, G, hG⟩ := hR.generator
  obtain ⟨C, _, _, i, _, _, _, -, hi⟩ := exists_lexHull (Sum.elim G (Sum.elim S T))
  obtain ⟨D, _, _, M, _, _, _, hM, hM'⟩ := exists_lexHull (i ⋙ F).obj
  choose q hq using hM'
  let q' c := (hq c).some
  choose s hs using fun h => hi (.inr (.inl h))
  choose t ht using fun h => hi (.inr (.inr h))
  let es h : i.obj (s h) ≅ S h := (hs h).some
  let et h : i.obj (t h) ≅ T h := (ht h).some
  have hgen : Generates i := fun X Y f g h => hG f g fun a k => by
    obtain ⟨c, ⟨e⟩⟩ := hi (.inl a)
    let e' : i.obj c ≅ G a := e
    have h1 := h c (e'.hom ≫ k)
    rw [Category.assoc, Category.assoc] at h1
    exact (cancel_epi e'.hom).1 h1
  let hff := Functor.FullyFaithful.ofFullyFaithful M
  let j : C ⥤ D :=
    { obj := q
      map f := hff.preimage ((q' _).hom ≫ (i ⋙ F).map f ≫ (q' _).inv)
      map_id c := hff.map_injective (by simp)
      map_comp f g := hff.map_injective (by simp) }
  let φ : j ⋙ M ≅ i ⋙ F := NatIso.ofComponents q' fun f => by simp [j]
  have h1 : PreservesFiniteLimits (j ⋙ M) := by
    have : PreservesFiniteLimits (i ⋙ F) := comp_preservesFiniteLimits _ _
    exact preservesFiniteLimits_of_natIso φ.symm
  have h2 : PreservesFiniteLimits j :=
    ⟨fun J _ _ => have := h1.preservesFiniteLimits J
      preservesLimitsOfShape_of_reflects_of_preserves j M⟩
  have h3 := hF.separating hR hR' hgen es et j M φ
    (fun h => hff.preimage (φ.hom.app (s h) ≫ F.map (es h).hom ≫ u h ≫ F.map (et h).inv ≫
      φ.inv.app (t h))) fun h => by
        have h4 : F.map (et h).inv ≫ F.map (et h).hom = 𝟙 _ := by
          rw [← F.map_comp, Iso.inv_hom_id, F.map_id]
        rw [hff.map_preimage]
        simp [h4]
  intro Z f g h
  refine h3 f g fun d a => h ?_ a
  refine ObjectProperty.limitsClosure_le (P := ObjectProperty.ofObj (i ⋙ F).obj) ?_ _ (hM d)
  rintro _ ⟨c⟩
  exact hP _

/-- The subobjects of the images by `F` of the objects of `R`. -/
def SubImage (F : R ⥤ R') : ObjectProperty R' := fun A => ∃ (r : R) (m : A ⟶ F.obj r), Mono m

lemma subImage_isSubClosed (hR : IsGiraudTopos R) (hR' : IsGiraudTopos R')
    (hF : IsInverseImage R R' F) : IsSubClosed (SubImage F) := by
  have := hR.finiteLimits
  have := hR'.finiteLimits
  have := hF.1
  refine ⟨fun A B m _ ⟨r, m', _⟩ => ⟨r, m ≫ m', mono_comp _ _⟩, ?_, ?_⟩
  · exact ⟨F.obj (⊤_ R), ⟨_, 𝟙 _, inferInstance⟩, ⟨terminalIsTerminal.isTerminalObj F⟩⟩
  · rintro A B ⟨r, m, _⟩ ⟨r', m', _⟩
    exact ⟨BinaryFan.mk (prod.fst : A ⨯ B ⟶ A) prod.snd,
      ⟨r ⨯ r', prod.map m m' ≫ (PreservesLimitPair.iso F r r').inv, mono_comp _ _⟩,
      ⟨prodIsProd A B⟩⟩

/-- Correction (ours) of the entry ORG14LNb5gE-6683 (1:51:23) of the index, second form. Let the
topos `R'` be deduced from the topos `R` by the adjunction of arrows between images of objects of
`R`, and of axioms. Every object of `R'` is covered by subobjects of images of objects of `R`. -/
@[buffalo "ORG14LNb5gE-6683"]
theorem IsStep.coveredBy_subobjects (hF : IsStep F S T u Sig) (hR : IsGiraudTopos R)
    (hR' : IsGiraudTopos R') (X : R') : CoveredBy (SubImage F) X := by
  have hS := subImage_isSubClosed hR hR' hF.isInverseImage
  let P := (CoveredBy (SubImage F)).limitsClosure lexShape
  refine (hF.coveredBy hR hR' P (fun r => ObjectProperty.le_limitsClosure _ _ _
    (.of_prop ⟨r, 𝟙 _, inferInstance⟩)) X).trans fun A hA => ?_
  exact limitsClosure_le_coveredBy hR' hS le_rfl A hA

end Main

end Buffalo.Topos.Step
