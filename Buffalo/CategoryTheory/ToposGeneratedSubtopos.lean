/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.ToposSketches
public import Mathlib.CategoryTheory.Sites.DenseSubsite.InducedTopology
import Grothendieck.Attr

/-!
# Buffalo, topos theory: a topos as a subtopos of an enveloping topos

Let `J` be a small full subcategory of a topos `R` whose objects generate `R`. Then `R` is a
subtopos of the topos which classifies the functors out of `J`; if `J` is stable under finite
products, it is a subtopos of the topos `ρ(J)` which classifies the functors commuting with finite
products.

## Main results

* `exists_topology_of_generates`: `R` is a subtopos of `DiagramTopos J`;
* `exists_topology_of_products`: ... and of `ρ(J)` if `J` is stable under finite products;
* `locTopology_eq`, `exists_axioms`: every subtopos is defined by axioms of invertibility, and the
  theory represented by `R` is obtained from `J`, the finite products and such axioms.

## References

* Alexander Grothendieck, *Topos theory*, course at SUNY Buffalo, 1973.
-/

@[expose] public section

universe v w

open CategoryTheory Limits Opposite

namespace Buffalo.Topos.Classify

open Buffalo.Topos.Part02 Buffalo.Topos.Exactness

variable {R : Type w} [Category.{v} R]

/-! ## A site for a topos -/

section Site

variable {C : Type v} [SmallCategory C] (u : C ⥤ R) {ι : Type*} (a : ι → C)

/-- The functor `u` with values in the full subcategory of its images. -/
def toImage : C ⥤ InducedCategory R u.obj where
  obj c := c
  map f := InducedCategory.homMk (u.map f)
  map_id c := by ext; exact u.map_id c
  map_comp f g := by ext; exact u.map_comp f g

variable {u a}
  (hu : ∀ i c, Function.Bijective (u.map : (a i ⟶ c) → (u.obj (a i) ⟶ u.obj c)))
  (hg : ∀ (X Y : R) (f g : X ⟶ Y), (∀ i (h : u.obj (a i) ⟶ X), h ≫ f = h ≫ g) → f = g)

include hg in
lemma generates_inducedFunctor : Generates (inducedFunctor u.obj) :=
  fun X Y f g h => hg X Y f g fun i k => h (a i) k

variable [HasFiniteLimits R] (hR : GiraudAxioms R)

/-- The topology on the full subcategory of the images of `u`. -/
abbrev imagesTopology : GrothendieckTopology (InducedCategory R u.obj) :=
  giraudTopology hR (generates_inducedFunctor hg)

include hu in
lemma isDense : (toImage u).IsCoverDense (imagesTopology hg hR) ∧
    (toImage u).IsLocallyFull (imagesTopology hg hR) ∧
    (toImage u).IsLocallyFaithful (imagesTopology hg hR) := by
  refine ⟨⟨fun U => ?_⟩, ⟨fun {U V} f => ?_⟩, ⟨fun {U V} f₁ f₂ e => ?_⟩⟩
  · refine (GrothendieckTopology.covering_of_eq_top _ ?_)
    rw [← Sieve.id_mem_iff_eq_top]
    exact Presieve.in_coverByImage (toImage u) (Y := U) (𝟙 _)
  · refine fun T s t h => hg _ _ _ _ fun i k => ?_
    obtain ⟨m, rfl⟩ := (hu i U).2 k
    obtain ⟨m', hm'⟩ := (hu i V).2 (u.map m ≫ f.hom)
    exact h ((toImage u).map m) ⟨a i, m, 𝟙 _, ⟨m', by ext; exact hm'⟩, (Category.id_comp _).symm⟩
  · refine fun T s t h => hg _ _ _ _ fun i k => ?_
    obtain ⟨m, rfl⟩ := (hu i U).2 k
    refine h ((toImage u).map m) ⟨a i, m, 𝟙 _, (hu i V).1 ?_, (Category.id_comp _).symm⟩
    have := congrArg (fun z => z.hom) e
    exact (u.map_comp _ _).trans ((congrArg (u.map m ≫ ·) this).trans (u.map_comp _ _).symm)

include hu hg hR in
/-- For the topology on `C` induced by the epimorphic families of `R`, the sheaves on `C` form a
category equivalent to `R`, by an equivalence which extends `u`. -/
theorem exists_equivalence : ∃ (K : GrothendieckTopology C) (e : Sheaf K (Type v) ≌ R),
    Nonempty (genObj K ⋙ e.functor ≅ u) := by
  obtain ⟨h1, h2, h3⟩ := isDense hu hg hR
  let T := imagesTopology hg hR
  let G := toImage u
  let K := G.inducedTopology T
  have h4 : G.IsDenseSubsite K T := inferInstance
  have h5 : (G.sheafPushforwardContinuous (Type v) K T).IsEquivalence := inferInstance
  let e : R ≌ Sheaf K (Type v) := (giraudEquivalence hR (generates_inducedFunctor hg)).trans
    (G.sheafPushforwardContinuous (Type v) K T).asEquivalence
  let φ : yoneda ⟶ (u ⋙ e.functor) ⋙ sheafToPresheaf K (Type v) :=
    { app := fun c =>
        { app := fun d => ↾fun k : d.unop ⟶ c => u.map k
          naturality := fun d d' f => by
            ext k
            exact u.map_comp _ _ }
      naturality := fun c c' f => by
        ext d k
        exact u.map_comp _ _ }
  have hK {X : C} (S : Sieve X) : S ∈ K X ↔ S.functorPushforward G ∈ T (G.obj X) :=
    G.mem_inducedTopology_iff_of_isCoverDense T S
  have hφ (c : C) : IsIso ((presheafToSheaf K (Type v)).map (φ.app c)) := by
    refine (GrothendieckTopology.W_iff _ _).1
      ((GrothendieckTopology.W_iff_isLocallyBijective _ _).2 ⟨⟨fun {X} x y h => ?_⟩, ⟨fun y => ?_⟩⟩)
    · refine (hK _).2 (h3.functorPushforward_equalizer_mem x y ?_)
      ext
      exact h
    · refine (hK _).2 ?_
      rename_i X
      refine T.superset_covering (Sieve.functorPushforward_monotone _ _ ?_)
        (h2.functorPushforward_imageSieve_mem (U := X) (V := c) (InducedCategory.homMk y))
      rintro d f ⟨l, hl⟩
      exact ⟨l, congrArg (fun z => z.hom) hl⟩
  let ψ : genObj K ≅ u ⋙ e.functor :=
    @asIso _ _ _ _ (Functor.whiskerRight φ (presheafToSheaf K (Type v)))
        (@NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ hφ) ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (u ⋙ e.functor) (asIso (sheafificationAdjunction K (Type v)).counit) ≪≫
      Functor.rightUnitor _
  exact ⟨K, e.symm, ⟨Functor.isoWhiskerRight ψ e.inverse ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft u e.unitIso.symm ≪≫ Functor.rightUnitor _⟩⟩

end Site

/-! ## The axioms which define a subtopos -/

section Axioms

variable {C : Type v} [SmallCategory C] {T K : GrothendieckTopology C}

/-- Every topology `K` finer than `T` is the smallest one, among those finer than `T`, which
inverts the arrows of `Sh(C, T)` inverted by `K`: every subtopos is defined by axioms of
invertibility. -/
theorem locTopology_eq (h : T ≤ K) :
    locTopology T (fun _ _ (u : _ ⟶ _) => K.W u.hom) = K := by
  refine le_antisymm (sInf_le ⟨h, fun A B u hu => hu⟩) (le_sInf fun K' hK' X S hS => ?_)
  let F := presheafToSheaf T (Type v)
  have hT (P : Cᵒᵖ ⥤ Type v) {L : GrothendieckTopology C} (hL : T ≤ L) :
      L.W (toSheafify T P) := by
    have h1 := (GrothendieckTopology.W_iff_isLocallyBijective _ _).1 (T.W_toSheafify P)
    refine (GrothendieckTopology.W_iff_isLocallyBijective _ _).2
      ⟨⟨fun {X} a b hab => hL _ (h1.1.equalizerSieve_mem a b hab)⟩, ⟨fun b => ?_⟩⟩
    exact hL _ (h1.2.imageSieve_mem b)
  let g := S.functorInclusion
  have hg : K.W g := by
    refine (GrothendieckTopology.W_iff_isLocallyBijective _ _).2
      ⟨⟨fun {Y} a b hab => ?_⟩, ⟨fun {Y} b => ?_⟩⟩
    · obtain rfl : a = b := Subtype.ext hab
      exact K.covering_of_eq_top (Sieve.ext fun _ _ => by simp [Presheaf.equalizerSieve])
    · refine K.superset_covering ?_ (K.pullback_stable b hS)
      exact fun Z f hf => ⟨⟨f ≫ b, hf⟩, rfl⟩
  have hsq : g ≫ toSheafify T _ = toSheafify T _ ≫ (F.map g).hom := toSheafify_naturality T g
  have h2 : K.W (F.map g).hom :=
    (K.W.precomp_iff _ _ (hT _ h)).1 (hsq ▸ K.W.comp_mem _ _ hg (hT _ h))
  have h3 : K'.W (F.map g).hom := hK'.2 (F.map g) h2
  have h4 : K'.W g :=
    (K'.W.postcomp_iff _ _ (hT _ hK'.1)).1 (hsq ▸ K'.W.comp_mem _ _ (hT _ hK'.1) h3)
  have h5 := ((GrothendieckTopology.W_iff_isLocallyBijective _ _).1 h4).2.imageSieve_mem (𝟙 X)
  refine K'.superset_covering ?_ h5
  rintro Z f ⟨⟨t, ht⟩, ht'⟩
  have : t = f := ht'.trans (Category.comp_id f)
  exact this ▸ ht

end Axioms

/-! ## Subtopoi of the enveloping topoi -/

section Envelope

variable {J : Type v} [SmallCategory J]

instance : (LexEnvelope.incl J).Full :=
  inferInstanceAs (opOp J ⋙ (FinCompletion.incl Jᵒᵖ ⋙ (LexEnvelope.equiv J).functor).op).Full

instance : (LexEnvelope.incl J).Faithful :=
  inferInstanceAs (opOp J ⋙ (FinCompletion.incl Jᵒᵖ ⋙ (LexEnvelope.equiv J).functor).op).Faithful

/-- A left exact functor out of the envelope of `J` whose restriction to `J` is fully faithful is
bijective on the arrows whose source is in `J`. -/
lemma bijective_map [HasFiniteLimits R] {i : J ⥤ R} [i.Full] [i.Faithful] {u : LexEnvelope J ⥤ R}
    [PreservesFiniteLimits u] (e : LexEnvelope.incl J ⋙ u ≅ i) (x : J) (c : LexEnvelope J) :
    Function.Bijective
      (u.map : ((LexEnvelope.incl J).obj x ⟶ c) →
        (u.obj ((LexEnvelope.incl J).obj x) ⟶ u.obj c)) := by
  let I := LexEnvelope.incl J
  let F₁ : LexEnvelope J ⥤ Type v := coyoneda.obj (op (I.obj x))
  let F₂ : LexEnvelope J ⥤ Type v := u ⋙ coyoneda.obj (op (u.obj (I.obj x)))
  have h1 : PreservesFiniteLimits F₁ := inferInstance
  have h2 : PreservesFiniteLimits F₂ := comp_preservesFiniteLimits _ _
  let ψ : F₁ ⟶ F₂ :=
    { app := fun c => ↾fun k : I.obj x ⟶ c => u.map k
      naturality := fun c d f => by
        ext k
        exact u.map_comp _ _ }
  let A := ObjectProperty.FullSubcategory fun F : LexEnvelope J ⥤ Type v => PreservesFiniteLimits F
  let ψ' : (⟨F₁, h1⟩ : A) ⟶ ⟨F₂, h2⟩ := ObjectProperty.homMk ψ
  have hf : (I ⋙ u).FullyFaithful := (Functor.FullyFaithful.ofFullyFaithful i).ofIso e.symm
  have h3 (y : J) : Function.Bijective (u.map : (I.obj x ⟶ I.obj y) → _) := by
    have h4 : Function.Bijective ((I ⋙ u).map : (x ⟶ y) → _) := hf.map_bijective x y
    exact (Function.Bijective.of_comp_iff _
      ((Functor.FullyFaithful.ofFullyFaithful I).map_bijective x y)).1 h4
  have h5 : IsIso ((LexEnvelope.restrict J (Type v)).map ψ') := by
    have (y : J) : IsIso (((LexEnvelope.restrict J (Type v)).map ψ').app y) :=
      (isIso_iff_bijective _).2 (h3 y)
    exact NatIso.isIso_of_isIso_app _
  have h6 : IsIso ψ' := isIso_of_reflects_iso ψ' (LexEnvelope.restrict J (Type v))
  have h7 : IsIso ψ := inferInstanceAs (IsIso ((ObjectProperty.ι _).map ψ'))
  exact (isIso_iff_bijective (ψ.app c)).1 (NatIso.isIso_app_of_isIso ψ c)

/-- A topos `R` generated by a small full subcategory `J` is a subtopos of the topos which
classifies the functors out of `J`: it is the topos of the sheaves for a topology on the envelope
of `J`, and the arrow from `R` to the classifying topos corresponds to the inclusion of `J`. -/
theorem exists_topology_of_generates (hR : IsGiraudTopos R) (i : J ⥤ R) [i.Full] [i.Faithful]
    (hi : Generates i) : ∃ (K : GrothendieckTopology (LexEnvelope J)) (e : Sheaf K (Type v) ≌ R),
      Nonempty (universalDiagram J ⋙ (sheafToPresheaf ⊥ (Type v) ⋙
        presheafToSheaf K (Type v)) ⋙ e.functor ≅ i) := by
  have := hR.finiteLimits
  have := hasLimits_of_isGiraudTopos hR
  let u := (LexEnvelope.restrictEquiv J R).inverse.obj i
  have hu : PreservesFiniteLimits u.obj := u.property
  let ε : LexEnvelope.incl J ⋙ u.obj ≅ i := (LexEnvelope.restrictEquiv J R).counitIso.app i
  obtain ⟨K, e, ⟨f⟩⟩ := exists_equivalence (u := u.obj) (a := (LexEnvelope.incl J).obj)
    (bijective_map ε) (fun X Y f g h => hi _ _ _ _ fun c k => by
      have := h c (ε.hom.app c ≫ k)
      rwa [Category.assoc, Category.assoc, cancel_epi] at this) (isGiraudTopos_iff.1 hR)
  exact ⟨K, e, ⟨Functor.isoWhiskerLeft (LexEnvelope.incl J) (Functor.isoWhiskerRight
    (Functor.isoWhiskerLeft yoneda (genObjLE bot_le)) e.functor ≪≫ f) ≪≫ ε⟩⟩

variable [HasFiniteProducts J]

/-- ORG14LNb5gE-7732 (2:08:52) [prop] Let `J` be a small full subcategory of a topos `R`, stable
under finite products, whose objects generate `R` (for example the finite products of the objects of
a family). Then `R` is a subtopos of the topos `ρ(J)` which classifies the functors out of `J`
commuting with finite products: it is the topos of the sheaves for a topology finer than that of
`ρ(J)`, and the universal model of `ρ(J)` restricts to the inclusion of `J` in `R`. -/
@[buffalo "ORG14LNb5gE-7732"]
theorem exists_topology_of_products (hR : IsGiraudTopos R) (i : J ⥤ R) [i.Full] [i.Faithful]
    [PreservesFiniteProducts i] (hi : Generates i) :
    ∃ K : GrothendieckTopology (LexEnvelope J), locTopology ⊥ (productSketch J).Arr ≤ K ∧
      ∃ e : Sheaf K (Type v) ≌ R, Nonempty ((productSketch J).universalModel ⋙
        (sheafToPresheaf _ (Type v) ⋙ presheafToSheaf K (Type v)) ⋙ e.functor ≅ i) := by
  obtain ⟨K, e, ⟨f⟩⟩ := exists_topology_of_generates hR i hi
  let G : InvIm (DiagramTopos J) R :=
    ⟨(sheafToPresheaf ⊥ (Type v) ⋙ presheafToSheaf K (Type v)) ⋙ e.functor,
      have := (sheafify_isInverseImage (bot_le (a := K))).1
      have := (sheafify_isInverseImage (bot_le (a := K))).2
      ⟨comp_preservesFiniteLimits _ _, inferInstance⟩⟩
  have hG : (productSketch J).IsModel (universalDiagram J ⋙ G.obj) :=
    (productSketch_isModel_iff J _).2 (⟨fun n => preservesLimitsOfShape_of_natIso f.symm⟩)
  have hK : locTopology ⊥ (productSketch J).Arr ≤ K := by
    refine sInf_le ⟨bot_le, fun A B u hu => ?_⟩
    have h1 : IsIso (e.functor.map ((presheafToSheaf K (Type v)).map u.hom)) :=
      ((productSketch J).isModel_iff G).1 hG u hu
    exact (GrothendieckTopology.W_iff _ _).2 (isIso_of_reflects_iso _ e.functor)
  refine ⟨K, hK, e, ⟨?_ ≪≫ f⟩⟩
  exact Functor.isoWhiskerLeft (universalDiagram J ⋙ sheafToPresheaf ⊥ (Type v))
    (Functor.isoWhiskerRight (genObjLE hK) e.functor)

/-- ORG14LNb5gE-7213 (2:00:13) [prop] Let `J` be a small full subcategory of a topos `R`, stable
under finite products, whose objects generate `R`. The theory represented by `R` is obtained in
three steps, without transfinite recursion: the functors out of `J` (arrows between the objects of
`J`), which commute with the finite products, and which satisfy a class of axioms, each of which
asks that an arrow of `ρ(J)` be inverted. -/
@[buffalo "ORG14LNb5gE-7213"]
theorem exists_axioms (hR : IsGiraudTopos R) (i : J ⥤ R) [i.Full] [i.Faithful]
    [PreservesFiniteProducts i] (hi : Generates i) :
    ∃ Sig : MorphismProperty (productSketch J).Classifying,
      ∀ (E : Type w) [Category.{v} E], IsGiraudTopos E →
        Nonempty (InvIm R E ≌ (InvImInverting _ Sig E).FullSubcategory) := by
  obtain ⟨K, hK, e, -⟩ := exists_topology_of_products hR i hi
  refine ⟨fun _ _ (u : _ ⟶ _) => K.W u.hom, fun E _ hE => ⟨?_⟩⟩
  have he : IsInverseImage _ _ e.functor := ⟨inferInstance, inferInstance⟩
  refine (InvIm.precomp (E := E) he).asEquivalence.trans ?_
  have := localizationEquiv (locTopology ⊥ (productSketch J).Arr)
    (fun _ _ (u : _ ⟶ _) => K.W u.hom) hE
  rwa [locTopology_eq hK] at this

end Envelope

end Buffalo.Topos.Classify
