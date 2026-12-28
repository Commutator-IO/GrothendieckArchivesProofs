/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.ToposBasicFamilies
public import Buffalo.CategoryTheory.ToposGeneratedSubtopos
public import Buffalo.CategoryTheory.ToposStepExistence
import Grothendieck.Attr

/-!
# Buffalo, topos theory: every topos represents an algebraic theory

Let `R` be a topos and `B : I → R` a family of objects whose finite products generate `R`. Then `B`
is basic for an algebraic theory: `R` is obtained from the topos which classifies the families of
objects indexed by `I` by adjoining arrows, namely all the arrows of `R` between the finite products
of the `B i`, then by two steps where one adjoins axioms.

## Main results

* `isFree_yoneda`: the topos of presheaves on `J₀ I` is the first topos of the construction;
* `exists_isStep_products`: the first class of axioms;
* `isBasic_of_generates`: a family whose finite products generate is basic;
* `exists_isBasic`: every topos has a basic family.

## References

* Alexander Grothendieck, *Topos theory*, course at SUNY Buffalo, 1973.
-/

@[expose] public section

universe v

open CategoryTheory Limits Opposite

namespace Buffalo.Topos.Step

open Buffalo.Topos.Part02 Buffalo.Topos.Exactness Buffalo.Topos.Classify Buffalo.Topos.TwoColim

/-! ## Presheaves -/

section Presheaves

variable {C : Type v} [SmallCategory C]

lemma presheaf_isGiraudTopos : IsGiraudTopos (Cᵒᵖ ⥤ Type v) :=
  isGiraudTopos_of_equivalence (sheafBotEquivalence (Type v)) (sheaf_isGiraudTopos ⊥)

variable [HasFiniteLimits C] {E : Type (v + 1)} [Category.{v} E] (hE : IsGiraudTopos E)

include hE in
lemma exists_lex {M : C ⥤ E} (hM : PreservesFiniteLimits M) :
    ∃ G : InvIm (Cᵒᵖ ⥤ Type v) E, Nonempty (yoneda ⋙ G.obj ≅ M) := by
  let q := presheafClassifiesLex (C := C) hE
  exact ⟨q.inverse.obj ⟨M, hM⟩, ⟨(ObjectProperty.ι _).mapIso (q.counitIso.app ⟨M, hM⟩)⟩⟩

include hE in
lemma exists_lex_map (G₁ G₂ : InvIm (Cᵒᵖ ⥤ Type v) E)
    (a : yoneda ⋙ G₁.obj ⟶ yoneda ⋙ G₂.obj) :
    ∃ b : G₁.obj ⟶ G₂.obj, Functor.whiskerLeft yoneda b = a := by
  let q := presheafClassifiesLex (C := C) hE
  obtain ⟨b, hb⟩ := q.functor.map_surjective (X := G₁) (Y := G₂) (ObjectProperty.homMk a)
  exact ⟨b.hom, congrArg (fun k => k.hom) hb⟩

include hE in
lemma lex_map_ext {G₁ G₂ : InvIm (Cᵒᵖ ⥤ Type v) E} {b b' : G₁.obj ⟶ G₂.obj}
    (h : Functor.whiskerLeft yoneda b = Functor.whiskerLeft yoneda b') : b = b' := by
  let q := presheafClassifiesLex (C := C) hE
  have h1 : q.functor.map (ObjectProperty.homMk b : G₁ ⟶ G₂) =
      q.functor.map (ObjectProperty.homMk b') := ObjectProperty.hom_ext _ h
  exact congrArg (fun k => k.hom) (q.functor.map_injective h1)

include hE in
lemma exists_lex_iso (G₁ G₂ : InvIm (Cᵒᵖ ⥤ Type v) E) (a : yoneda ⋙ G₁.obj ≅ yoneda ⋙ G₂.obj) :
    ∃ b : G₁.obj ≅ G₂.obj, Functor.whiskerLeft yoneda b.hom = a.hom := by
  obtain ⟨b, hb⟩ := exists_lex_map hE G₁ G₂ a.hom
  obtain ⟨b', hb'⟩ := exists_lex_map hE G₂ G₁ a.inv
  exact ⟨⟨b, b', lex_map_ext hE (G₁ := G₁) (G₂ := G₁) (by
      rw [Functor.whiskerLeft_comp, hb, hb', Iso.hom_inv_id, Functor.whiskerLeft_id']),
    lex_map_ext hE (G₁ := G₂) (G₂ := G₂) (by
      rw [Functor.whiskerLeft_comp, hb, hb', Iso.inv_hom_id, Functor.whiskerLeft_id'])⟩, hb⟩

/-- The first topos of the construction: the topos of presheaves on `J₀ I`. -/
theorem isFree_yoneda (I : Type v) :
    IsFree (R := (J₀ I)ᵒᵖ ⥤ Type v) fun i : I => yoneda.obj (J₀.gen i) where
  exists_lift hE X :=
    ⟨(familiesClassified I hE).inverse.obj X,
      fun i => ⟨Pi.isoApp ((familiesClassified I hE).counitIso.app X) i⟩⟩
  exists_map hE G₁ G₂ a := by
    obtain ⟨b, hb⟩ := (familiesClassified I hE).functor.map_surjective (X := G₁) (Y := G₂) a
    exact ⟨b.hom, fun i => congrFun hb i⟩
  map_ext hE G₁ G₂ b b' h := by
    have h1 : (familiesClassified I hE).functor.map (ObjectProperty.homMk b : G₁ ⟶ G₂) =
        (familiesClassified I hE).functor.map (ObjectProperty.homMk b') := funext h
    exact congrArg (fun k => k.hom) ((familiesClassified I hE).functor.map_injective h1)

end Presheaves

/-! ## The arrows between the images of a functor -/

section Images

variable {C : Type v} [SmallCategory C] [HasFiniteLimits C] {R : Type (v + 1)} [Category.{v} R]
  (m : C ⥤ R)

/-- The full subcategory of the images of `m`, indexed by the objects of `C`. -/
abbrev Img : Type v := InducedCategory R m.obj

variable [HasFiniteLimits R] [PreservesFiniteLimits m]

instance : PreservesFiniteLimits (toImage m) :=
  have : PreservesFiniteLimits (toImage m ⋙ inducedFunctor m.obj) := ‹PreservesFiniteLimits m›
  ⟨fun S _ _ => preservesLimitsOfShape_of_reflects_of_preserves _ (inducedFunctor m.obj)⟩

omit [HasFiniteLimits C] [HasFiniteLimits R] [PreservesFiniteLimits m] in
/-- A finite product of images is the image of a product. -/
lemma img_exists_isLimit {n : ℕ} (K : Discrete (Fin n) ⥤ Img m) :
    ∃ K' : Discrete (Fin n) ⥤ C, Nonempty (K' ⋙ toImage m ≅ K) :=
  ⟨Discrete.functor fun a => K.obj ⟨a⟩, ⟨Discrete.natIso fun _ => Iso.refl _⟩⟩

instance : HasFiniteProducts (Img m) where
  out n := ⟨fun K => by
    obtain ⟨K', ⟨e⟩⟩ := img_exists_isLimit m K
    have : HasLimit (K' ⋙ toImage m) :=
      ⟨⟨⟨_, isLimitOfPreserves (toImage m) (limit.isLimit K')⟩⟩⟩
    exact hasLimit_of_iso e⟩

omit [HasFiniteLimits R] in
/-- A functor out of the category of images commutes with the finite products as soon as its
restriction to `C` does. -/
lemma img_preserves {E : Type*} [Category* E] (M : Img m ⥤ E)
    (hM : PreservesFiniteProducts (toImage m ⋙ M)) : PreservesFiniteProducts M where
  preserves n := ⟨fun {K} => by
    obtain ⟨K', ⟨e⟩⟩ := img_exists_isLimit m K
    have h1 : PreservesLimit (K' ⋙ toImage m) M :=
      preservesLimit_of_preserves_limit_cone (isLimitOfPreserves (toImage m) (limit.isLimit K'))
        (isLimitOfPreserves (toImage m ⋙ M) (limit.isLimit K'))
    exact preservesLimit_of_iso_diagram M e⟩

instance : PreservesFiniteProducts (inducedFunctor m.obj) :=
  img_preserves m _ (inferInstanceAs (PreservesFiniteProducts m))

/-- The indices of the arrows of `R` between the images of the objects of `C`. -/
abbrev ImgArr : Type v := Σ (c d : C), (m.obj c ⟶ m.obj d)

omit [HasFiniteLimits C] [HasFiniteLimits R] [PreservesFiniteLimits m] in
lemma conj_aux {E : Type*} [Category* E] {A A' B B' : E} {x : A ⟶ A'} {x' : A' ⟶ A}
    {a : A ⟶ B} {y : B ⟶ B'} [Mono y] {b : A' ⟶ B'} {b' : A ⟶ B} (hb : b = x' ≫ a ≫ y)
    (h : x ≫ x' = 𝟙 _) (h' : x ≫ b = b' ≫ y) : b' = a := by
  rw [← cancel_mono y, ← h', hb, reassoc_of% h]

omit [HasFiniteLimits C] [HasFiniteLimits R] [PreservesFiniteLimits m] in
lemma three_aux {E : Type*} [Category* E] {A B D A' B' D' : E} {a : A ⟶ A'} {b : B ⟶ B'}
    {f : A' ⟶ B'} {g : B' ⟶ D'} {b' : B' ⟶ B} {d : D' ⟶ D} (h : b' ≫ b = 𝟙 _) :
    (a ≫ f ≫ b') ≫ b ≫ g ≫ d = a ≫ (f ≫ g) ≫ d := by
  simp only [Category.assoc]
  rw [reassoc_of% h]

end Images

/-! ## The first axioms -/

section FirstAxioms

variable {I : Type v} {R : Type (v + 1)} [Category.{v} R] [HasFiniteLimits R]
  (m : J₀ I ⥤ R) [PreservesFiniteLimits m]

variable {R₁ : Type (v + 1)} [Category.{v} R₁] {F : ((J₀ I)ᵒᵖ ⥤ Type v) ⥤ R₁}
  {u : ∀ h : ImgArr m, F.obj (yoneda.obj h.1) ⟶ F.obj (yoneda.obj h.2.1)}
  (hF : IsStep F (fun h : ImgArr m => yoneda.obj h.1) (fun h => yoneda.obj h.2.1) u ⊥)

include hF in
omit [HasFiniteLimits R] in
/-- The topos `R₁`, deduced from the presheaves on `J₀ I` by adjoining all the arrows of `R` between
the images of the objects of `J₀ I`, gives the topos which classifies the functors commuting with
the finite products out of the category of images, by the adjunction of axioms. -/
theorem exists_isStep_products (hR₁ : IsGiraudTopos R₁) (S T : PEmpty.{v + 1} → R₁) :
    ∃ (Sig : MorphismProperty R₁) (F₂ : R₁ ⥤ (productSketch (Img m)).Classifying),
      IsStep F₂ S T (fun h => h.elim) Sig ∧
      Nonempty (yoneda ⋙ F ⋙ F₂ ≅ toImage m ⋙ (productSketch (Img m)).universalModel) := by
  let Sk := productSketch (Img m)
  let k := toImage m
  let U : Img m ⥤ Sk.Classifying := Sk.universalModel
  have hU : PreservesFiniteProducts U := (productSketch_isModel_iff _ _).1 Sk.universalModel_isModel
  have hQ : IsGiraudTopos Sk.Classifying := sheaf_isGiraudTopos _
  have := hR₁.finiteLimits
  have := hQ.finiteLimits
  have hFl := hF.isInverseImage.1
  -- the functor `F₂`
  obtain ⟨F₀, ⟨θ⟩⟩ := exists_lex hQ (M := k ⋙ U) (J₀.preservesFiniteLimits_of_products _)
  obtain ⟨F₂, e, he⟩ := hF.exists_lift hQ F₀ (fun _ _ _ h => h.elim) fun h =>
    θ.hom.app h.1 ≫ U.map (InducedCategory.homMk h.2.2 : k.obj h.1 ⟶ k.obj h.2.1) ≫
      θ.inv.app h.2.1
  have := F₂.property.1
  let D : J₀ I ⥤ R₁ := yoneda ⋙ F
  let ψ : D ⋙ F₂.obj ≅ k ⋙ U := Functor.isoWhiskerLeft yoneda e ≪≫ θ
  have hψ (h : ImgArr m) : F₂.obj.map (u h) ≫ ψ.hom.app h.2.1 =
      ψ.hom.app h.1 ≫ U.map (InducedCategory.homMk h.2.2 : k.obj h.1 ⟶ k.obj h.2.1) := by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (he h)).trans ?_)
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans ?_))))
    exact (congrArg (_ ≫ ·) (θ.inv_hom_id_app _)).trans (Category.comp_id _)
  let Sig : MorphismProperty R₁ := fun _ _ f => IsIso (F₂.obj.map f)
  -- the equalities of arrows between the `D c` are checked after `F₂`
  have key {E : Type (v + 1)} [Category.{v} E] (G : InvIm R₁ E) (hG : Sig.IsInvertedBy G.obj)
      {X Y : R₁} (f g : X ⟶ Y) (h : F₂.obj.map f = F₂.obj.map g) : G.obj.map f = G.obj.map g := by
    have := G.property.1
    exact (map_eq_iff_isIso _ _ _).2 (hG _ ((map_eq_iff_isIso _ _ _).1 h))
  have hψ' (h : ImgArr m) : F₂.obj.map (u h) =
      ψ.hom.app h.1 ≫ U.map (InducedCategory.homMk h.2.2 : k.obj h.1 ⟶ k.obj h.2.1) ≫
        ψ.inv.app h.2.1 := by
    refine Eq.trans ?_ ((congrArg (· ≫ _) (hψ h)).trans (Category.assoc _ _ _))
    exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (ψ.hom_inv_id_app _)).trans
      (Category.comp_id _))).symm
  have u_id (c : J₀ I) : F₂.obj.map (u ⟨c, c, 𝟙 _⟩) = F₂.obj.map (𝟙 (D.obj c)) := by
    refine (hψ' _).trans (Eq.trans ?_ (F₂.obj.map_id _).symm)
    refine (congrArg (_ ≫ ·) ((congrArg (· ≫ _) (U.map_id (k.obj c))).trans
      (Category.id_comp _))).trans ?_
    exact ψ.hom_inv_id_app c
  have u_comp {c d d' : J₀ I} (f : m.obj c ⟶ m.obj d) (g : m.obj d ⟶ m.obj d') :
      F₂.obj.map (u ⟨c, d', f ≫ g⟩) = F₂.obj.map (u ⟨c, d, f⟩ ≫ u ⟨d, d', g⟩) := by
    refine Eq.trans ?_ (F₂.obj.map_comp _ _).symm
    rw [hψ' ⟨c, d, f⟩, hψ' ⟨d, d', g⟩, hψ']
    refine Eq.trans ?_ (three_aux (ψ.inv_hom_id_app d)).symm
    exact congrArg (_ ≫ ·) (congrArg (· ≫ _) (U.map_comp
      (InducedCategory.homMk f : k.obj c ⟶ k.obj d) (InducedCategory.homMk g)))
  have u_map {c d : J₀ I} (f : c ⟶ d) : F₂.obj.map (u ⟨c, d, m.map f⟩) = F₂.obj.map (D.map f) := by
    have h1 : F₂.obj.map (D.map f) ≫ ψ.hom.app d = ψ.hom.app c ≫ U.map (k.map f) :=
      ψ.hom.naturality f
    exact (cancel_mono (ψ.hom.app d)).1 ((hψ ⟨c, d, m.map f⟩).trans h1.symm)
  refine ⟨Sig, F₂.obj, ⟨F₂.property, fun _ _ _ h => h, ?_, ?_, ?_⟩, ⟨ψ⟩⟩
  · intro E _ hE G hG _
    let M : Img m ⥤ E :=
      { obj := fun c => G.obj.obj (D.obj c)
        map := fun {c d} f => G.obj.map (u ⟨c, d, f.hom⟩)
        map_id := fun c => (key G hG _ _ (u_id c)).trans (G.obj.map_id _)
        map_comp := fun f g => (key G hG _ _ (u_comp f.hom g.hom)).trans (G.obj.map_comp _ _) }
    let μ : k ⋙ M ≅ D ⋙ G.obj := NatIso.ofComponents (fun c => Iso.refl _) fun {c d} f =>
      (Category.comp_id _).trans ((key G hG _ _ (u_map f)).trans (Category.id_comp _).symm)
    have hM : PreservesFiniteProducts M := by
      have := G.property.1
      have h1 : PreservesFiniteLimits (D ⋙ G.obj) :=
        have : PreservesFiniteLimits D := comp_preservesFiniteLimits _ _
        comp_preservesFiniteLimits _ _
      have h2 : PreservesFiniteLimits (k ⋙ M) := preservesFiniteLimits_of_natIso μ.symm
      exact img_preserves m M inferInstance
    let q := Sk.classified hE
    have hM' : Sk.IsModel M := (productSketch_isModel_iff _ _).2 hM
    let G' := q.inverse.obj ⟨M, hM'⟩
    let ε : U ⋙ G'.obj ≅ M := (ObjectProperty.ι _).mapIso (q.counitIso.app ⟨M, hM'⟩)
    let G'₂ : InvIm R₁ E := ⟨F₂.obj ⋙ G'.obj, isInverseImage_comp F₂.property G'.property⟩
    let a₀ : D ⋙ G'₂.obj ≅ D ⋙ G.obj :=
      Functor.isoWhiskerRight ψ G'.obj ≪≫ Functor.isoWhiskerLeft k ε ≪≫ μ
    obtain ⟨a, ha⟩ := exists_lex_iso hE
      ⟨F ⋙ G'₂.obj, isInverseImage_comp hF.isInverseImage G'₂.property⟩
      ⟨F ⋙ G.obj, isInverseImage_comp hF.isInverseImage G.property⟩ a₀
    have ha' (c : J₀ I) : a.hom.app (yoneda.obj c) =
        G'.obj.map (ψ.hom.app c) ≫ ε.hom.app (k.obj c) :=
      (NatTrans.congr_app ha c).trans (congrArg (_ ≫ ·) (Category.comp_id _))
    obtain ⟨b⟩ := hF.exists_iso hE G'₂ G a fun h => by
      have h1 : G'.obj.map (F₂.obj.map (u h)) ≫ G'.obj.map (ψ.hom.app h.2.1) =
          G'.obj.map (ψ.hom.app h.1) ≫ G'.obj.map (U.map (InducedCategory.homMk h.2.2)) :=
        (G'.obj.map_comp _ _).symm.trans ((congrArg G'.obj.map (hψ h)).trans
          (G'.obj.map_comp _ _))
      have h2 : G'.obj.map (U.map (InducedCategory.homMk h.2.2 : k.obj h.1 ⟶ k.obj h.2.1)) ≫
          ε.hom.app (k.obj h.2.1) = ε.hom.app (k.obj h.1) ≫ G.obj.map (u h) :=
        ε.hom.naturality _
      change G'.obj.map (F₂.obj.map (u h)) ≫ a.hom.app (yoneda.obj h.2.1) =
        a.hom.app (yoneda.obj h.1) ≫ G.obj.map (u h)
      rw [ha', ha']
      exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h1)).trans
        ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h2).trans (Category.assoc _ _ _).symm))
    exact ⟨G', b, fun h => h.elim⟩
  · intro E _ hE G₁ G₂ a _
    let q := Sk.classified hE
    let β : U ⋙ G₁.obj ⟶ U ⋙ G₂.obj :=
      { app := fun c => G₁.obj.map (ψ.inv.app c) ≫ a.app (D.obj c) ≫ G₂.obj.map (ψ.hom.app c)
        naturality := fun c d f => by
          have h1 : U.map f ≫ ψ.inv.app d = ψ.inv.app c ≫ F₂.obj.map (u ⟨c, d, f.hom⟩) := by
            rw [hψ' ⟨c, d, f.hom⟩]
            exact ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
              (ψ.inv_hom_id_app c)).trans (Category.id_comp _))).symm
          exact square_aux₂ (a.naturality (u ⟨c, d, f.hom⟩))
            ((G₁.obj.map_comp _ _).symm.trans ((congrArg G₁.obj.map h1).trans
              (G₁.obj.map_comp _ _)))
            ((G₂.obj.map_comp _ _).symm.trans ((congrArg G₂.obj.map (hψ ⟨c, d, f.hom⟩)).trans
              (G₂.obj.map_comp _ _))) }
    obtain ⟨b, hb⟩ := q.functor.map_surjective (X := G₁) (Y := G₂) (ObjectProperty.homMk β)
    refine ⟨b.hom, hF.map_ext hE
      (G₁ := ⟨F₂.obj ⋙ G₁.obj, isInverseImage_comp F₂.property G₁.property⟩)
      (G₂ := ⟨F₂.obj ⋙ G₂.obj, isInverseImage_comp F₂.property G₂.property⟩) _ _
      (lex_map_ext hE
        (G₁ := ⟨F ⋙ F₂.obj ⋙ G₁.obj, isInverseImage_comp hF.isInverseImage
          (isInverseImage_comp F₂.property G₁.property)⟩)
        (G₂ := ⟨F ⋙ F₂.obj ⋙ G₂.obj, isInverseImage_comp hF.isInverseImage
          (isInverseImage_comp F₂.property G₂.property)⟩) (NatTrans.ext (funext fun c => ?_)))⟩
    have h1 : b.hom.app (U.obj (k.obj c)) = β.app (k.obj c) :=
      NatTrans.congr_app (congrArg (fun z => z.hom) hb) _
    have h2 : G₁.obj.map (ψ.hom.app c) ≫ G₁.obj.map (ψ.inv.app c) = 𝟙 _ :=
      (G₁.obj.map_comp _ _).symm.trans ((congrArg G₁.obj.map (ψ.hom_inv_id_app c)).trans
        (G₁.obj.map_id _))
    have h3 : IsIso (G₂.obj.map (ψ.hom.app c)) := inferInstance
    exact conj_aux (y := G₂.obj.map (ψ.hom.app c)) h1 h2 (b.hom.naturality (ψ.hom.app c))
  · intro E _ hE G₁ G₂ b b' h
    let q := Sk.classified hE
    have h1 : q.functor.map (ObjectProperty.homMk b : G₁ ⟶ G₂) =
        q.functor.map (ObjectProperty.homMk b') := by
      refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun c => ?_))
      let c₀ : J₀ I := c
      have h2 : b.app (F₂.obj.obj (D.obj c₀)) = b'.app (F₂.obj.obj (D.obj c₀)) :=
        NatTrans.congr_app h (D.obj c₀)
      have h5 : IsIso (G₁.obj.map (ψ.hom.app c₀)) := inferInstance
      exact (cancel_epi (G₁.obj.map (ψ.hom.app c₀))).1 ((b.naturality (ψ.hom.app c₀)).trans
        ((congrArg (· ≫ G₂.obj.map (ψ.hom.app c₀)) h2).trans
          (b'.naturality (ψ.hom.app c₀)).symm))
    exact congrArg (fun z => z.hom) (q.functor.map_injective h1)

end FirstAxioms

/-! ## The families whose finite products generate -/

section Main

variable {I : Type v} {R : Type (v + 1)} [Category.{v} R]

/-- ORG14LNb5gE-3843 (1:04:03) [thm] (b), one of the two implications. Let `B : I → R` be a family
of objects of a topos. If the finite products of the `B i` generate `R`, then `B` is basic for an
algebraic theory. The converse is false (`Endo.not_generated_by_powers`): only the subobjects of
these products generate (`IsBasic.coveredBy_subProd`). -/
@[buffalo "ORG14LNb5gE-3843"]
theorem isBasic_of_generates (hR : IsGiraudTopos R) (B : I → R) [HasFiniteProducts R]
    (hB : Generates (J₀.extend B)) : IsBasic B := by
  have := hR.finiteLimits
  let m := J₀.extend B
  obtain ⟨R₁, _, hR₁, F, u, hF⟩ := exists_adjoin_arrows (presheaf_isGiraudTopos (C := J₀ I))
    (H := ImgArr m) (fun h => yoneda.obj h.1) fun h => yoneda.obj h.2.1
  obtain ⟨Sig, F₂, hF₂, ⟨e₂⟩⟩ := exists_isStep_products m hF hR₁ (fun h => h.elim) fun h => h.elim
  let i : Img m ⥤ R := inducedFunctor m.obj
  obtain ⟨K, hK, e, ⟨f⟩⟩ := exists_topology_of_products hR i
    fun X Y f g h => hB X Y f g fun c k => h c k
  have h1 : ∀ K', locTopology (locTopology ⊥ (productSketch (Img m)).Arr)
      (fun _ _ (u : _ ⟶ _) => K.W u.hom) = K' →
      ∀ S T : PEmpty.{v + 1} → Sheaf (locTopology ⊥ (productSketch (Img m)).Arr) (Type v),
      IsStep (sheafToPresheaf (locTopology ⊥ (productSketch (Img m)).Arr) (Type v) ⋙
        presheafToSheaf K' (Type v)) S T (fun h => h.elim) (fun _ _ (u : _ ⟶ _) => K.W u.hom) := by
    rintro _ rfl S T
    exact isStep_locFunctor _ _ S T
  have h2 := (h1 K (locTopology_eq hK) (fun h : PEmpty => h.elim)
    fun h => h.elim).comp_equivalence e
  have b₀ : IsBasic fun i : I => yoneda.obj (J₀.gen i) := .free presheaf_isGiraudTopos
    (isFree_yoneda I)
  have b₁ := IsBasic.step b₀ hR₁ hF fun i => ⟨Iso.refl _⟩
  have b₂ := IsBasic.step b₁ (sheaf_isGiraudTopos _) hF₂ fun i => ⟨Iso.refl _⟩
  refine IsBasic.step b₂ hR h2 fun x => ⟨?_⟩
  exact (_ ⋙ e.functor).mapIso (e₂.app (J₀.gen x)) ≪≫ f.app ((toImage m).obj (J₀.gen x)) ≪≫
    J₀.extendGenIso B x

/-- ORG14LNb5gE-3843 (1:04:03) [thm] (a), one of the two implications. Every topos `R` represents an
algebraic theory: there is a small family of objects of `R` which is basic. The other implication is
part of the construction, the steps of which exist among the topoi (`exists_adjoin_arrows`,
`exists_adjoin_axioms`, `exists_topos_twoColimit`). -/
@[buffalo "ORG14LNb5gE-3843"]
theorem exists_isBasic (hR : IsGiraudTopos R) : ∃ (I : Type v) (B : I → R), IsBasic B := by
  have := hR.finiteLimits
  obtain ⟨I, B, hB⟩ := hR.generator
  exact ⟨I, B, isBasic_of_generates hR B
    (generates_of_contains hB fun i => ⟨J₀.gen i, ⟨J₀.extendGenIso B i⟩⟩)⟩

end Main

end Buffalo.Topos.Step
