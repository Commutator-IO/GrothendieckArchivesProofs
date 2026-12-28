/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.ToposStepGeneration
public import Mathlib.CategoryTheory.PathCategory.Basic
public import Mathlib.CategoryTheory.Quotient
import Grothendieck.Attr

/-!
# Buffalo, topos theory: existence of the steps of the construction of algebraic theories

Let `R` be a topos. Given two families `S` and `T` of objects of `R`, there is a topos `R'` deduced
from `R` by adjoining arrows from `S h` to `T h`; given a class of arrows of `R`, there is a topos
deduced from `R` by inverting them.

## Main definitions

* `Adj s t`: the category deduced from a category `C` by adjoining freely arrows `s h ⟶ t h`.

## Main results

* `exists_adjoin_arrows`: existence of the adjunction of arrows;
* `isStep_of_reflective`: an inverse image whose right adjoint is fully faithful is the adjunction
  of the axioms which it satisfies;
* `exists_adjoin_axioms`: existence of the adjunction of axioms.

## References

* Alexander Grothendieck, *Topos theory*, course at SUNY Buffalo, 1973.
-/

@[expose] public section

universe v w

open CategoryTheory Limits Opposite

namespace Buffalo.Topos.Step

open Buffalo.Topos.Part02 Buffalo.Topos.Exactness Buffalo.Topos.Classify Buffalo.Topos.TwoColim

/-! ## The free adjunction of arrows to a category -/

section Adj

variable {C : Type v} [SmallCategory C] {H : Type v} (s t : H → C)

/-- The objects of `C`, with the arrows of `C` and one arrow `s h ⟶ t h` for each `h`. -/
@[nolint unusedArguments]
def ArrowQuiver (_s _t : H → C) : Type v := C

instance : Quiver.{v} (ArrowQuiver s t) where
  Hom a b := ((show C from a) ⟶ (show C from b)) ⊕ {h : H // s h = a ∧ t h = b}

/-- An arrow of `C`. -/
def oldPath {a b : C} (f : a ⟶ b) : (show Paths (ArrowQuiver s t) from a) ⟶ b :=
  (Paths.of (ArrowQuiver s t)).map (X := a) (Y := b) (.inl f)

/-- A new arrow. -/
def newPath (h : H) : (show Paths (ArrowQuiver s t) from s h) ⟶ t h :=
  (Paths.of (ArrowQuiver s t)).map (X := s h) (Y := t h) (.inr ⟨h, rfl, rfl⟩)

/-- The relations: the arrows of `C` keep their composition. -/
inductive AdjRel : HomRel (Paths (ArrowQuiver s t))
  | id (a : C) : AdjRel (oldPath s t (𝟙 a)) (𝟙 _)
  | comp {a b c : C} (f : a ⟶ b) (g : b ⟶ c) :
      AdjRel (oldPath s t (f ≫ g)) (oldPath s t f ≫ oldPath s t g)

/-- The category deduced from `C` by adjoining freely an arrow `s h ⟶ t h` for each `h`. -/
abbrev Adj : Type v := CategoryTheory.Quotient (AdjRel s t)

/-- The functor from `C`. -/
def Adj.of : C ⥤ Adj s t where
  obj a := ⟨a⟩
  map f := (CategoryTheory.Quotient.functor _).map (oldPath s t f)
  map_id a := CategoryTheory.Quotient.sound _ (.id a)
  map_comp f g := (CategoryTheory.Quotient.sound _ (.comp f g)).trans
    (CategoryTheory.Functor.map_comp _ _ _)

/-- The arrows which are added. -/
def Adj.new (h : H) : (Adj.of s t).obj (s h) ⟶ (Adj.of s t).obj (t h) :=
  (CategoryTheory.Quotient.functor _).map (newPath s t h)

variable {s t} {E : Type*} [Category* E]

/-- The functor on the paths defined by a functor on `C` and by arrows. -/
def Adj.pathLift (A : C ⥤ E) (x : ∀ h, A.obj (s h) ⟶ A.obj (t h)) :
    Paths (ArrowQuiver s t) ⥤ E :=
  Paths.lift
    { obj := fun a => A.obj a
      map := fun f => match f with
        | .inl f => A.map f
        | .inr ⟨h, h1, h2⟩ => eqToHom (congrArg A.obj h1.symm) ≫ x h ≫
            eqToHom (congrArg A.obj h2) }

lemma Adj.pathLift_old (A : C ⥤ E) (x : ∀ h, A.obj (s h) ⟶ A.obj (t h)) {a b : C} (f : a ⟶ b) :
    (Adj.pathLift A x).map (oldPath s t f) = A.map f :=
  Paths.lift_toPath _ _

/-- The functor on `Adj s t` defined by a functor on `C` and by arrows. -/
def Adj.lift (A : C ⥤ E) (x : ∀ h, A.obj (s h) ⟶ A.obj (t h)) : Adj s t ⥤ E :=
  CategoryTheory.Quotient.lift _ (Adj.pathLift A x) fun a b f g h => by
    induction h with
    | id a => exact (Adj.pathLift_old A x _).trans (A.map_id a)
    | comp f g =>
      exact (Adj.pathLift_old A x _).trans ((A.map_comp f g).trans
        (((Adj.pathLift A x).map_comp _ _).trans (congrArg₂ (· ≫ ·)
          (Adj.pathLift_old A x f) (Adj.pathLift_old A x g))).symm)

/-- Its restriction to `C`. -/
def Adj.liftIso (A : C ⥤ E) (x : ∀ h, A.obj (s h) ⟶ A.obj (t h)) :
    Adj.of s t ⋙ Adj.lift A x ≅ A :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun f =>
    (Category.comp_id _).trans ((Adj.pathLift_old A x f).trans (Category.id_comp _).symm)

lemma Adj.lift_new (A : C ⥤ E) (x : ∀ h, A.obj (s h) ⟶ A.obj (t h)) (h : H) :
    (Adj.lift A x).map (Adj.new s t h) = x h := by
  refine (Paths.lift_toPath _ _).trans ?_
  exact (Category.id_comp _).trans (Category.comp_id _)

/-- A morphism between the restrictions to `C`, compatible with the new arrows, extends. -/
lemma Adj.exists_map {M N : Adj s t ⥤ E} (a : Adj.of s t ⋙ M ⟶ Adj.of s t ⋙ N)
    (ha : ∀ h, M.map (Adj.new s t h) ≫ a.app (t h) = a.app (s h) ≫ N.map (Adj.new s t h)) :
    ∃ b : M ⟶ N, ∀ c, b.app ((Adj.of s t).obj c) = a.app c := by
  refine ⟨CategoryTheory.Quotient.natTransLift _
    { app := fun c => a.app c, naturality := ?_ }, fun c => rfl⟩
  intro c d f
  induction f using Paths.induction with
  | id =>
    refine (congrArg (· ≫ _) (CategoryTheory.Functor.map_id _ _)).trans ?_
    refine (Category.id_comp _).trans ((Category.comp_id _).symm.trans
      (congrArg (a.app _ ≫ ·) ?_))
    exact (CategoryTheory.Functor.map_id (CategoryTheory.Quotient.functor _ ⋙ N) _).symm
  | comp p q hp =>
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
    refine (Category.assoc _ _ _).trans ?_
    have hq : (CategoryTheory.Quotient.functor _ ⋙ M).map ((Paths.of _).map q) ≫ a.app _ =
        a.app _ ≫ (CategoryTheory.Quotient.functor _ ⋙ N).map ((Paths.of _).map q) := by
      match q with
      | .inl f => exact a.naturality f
      | .inr ⟨h, h1, h2⟩ =>
        subst h1 h2
        exact ha h
    exact (congrArg (_ ≫ ·) hq).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) hp).trans (Category.assoc _ _ _)))

end Adj

/-! ## Transport -/

section Transport

variable {R R' : Type (v + 1)} [Category.{v} R] [Category.{v} R'] {F : R ⥤ R'} {H : Type v}
  {S T : H → R} {u : ∀ h, F.obj (S h) ⟶ F.obj (T h)} {Sig : MorphismProperty R}

/-- The sources and the targets of the arrows which are added matter up to isomorphism. -/
lemma IsStep.congr (hF : IsStep F S T u Sig) {S' T' : H → R} (eS : ∀ h, S h ≅ S' h)
    (eT : ∀ h, T h ≅ T' h) :
    IsStep F S' T' (fun h => F.map (eS h).inv ≫ u h ≫ F.map (eT h).hom) Sig where
  isInverseImage := hF.isInverseImage
  inverts := hF.inverts
  exists_lift hE G hG t := by
    obtain ⟨G', e, h⟩ := hF.exists_lift hE G hG fun h =>
      G.obj.map (eS h).hom ≫ t h ≫ G.obj.map (eT h).inv
    refine ⟨G', e, fun k => ?_⟩
    have h1 : G'.obj.map (F.map (eT k).hom) ≫ e.hom.app (T' k) =
      e.hom.app (T k) ≫ G.obj.map (eT k).hom := e.hom.naturality (eT k).hom
    have h2 : G'.obj.map (F.map (eS k).inv) ≫ e.hom.app (S k) =
      e.hom.app (S' k) ≫ G.obj.map (eS k).inv := e.hom.naturality (eS k).inv
    simp only [Functor.map_comp, Category.assoc]
    rw [h1, reassoc_of% (h k), reassoc_of% h2]
    simp [← Functor.map_comp_assoc, ← Functor.map_comp]
  exists_map hE G₁ G₂ a ha := hF.exists_map hE G₁ G₂ a fun k => by
    have h1 : G₁.obj.map (F.map (eT k).hom) ≫ a.app (T' k) =
      a.app (T k) ≫ G₂.obj.map (F.map (eT k).hom) := a.naturality (eT k).hom
    have h2 : G₁.obj.map (F.map (eS k).inv) ≫ a.app (S k) =
      a.app (S' k) ≫ G₂.obj.map (F.map (eS k).inv) := a.naturality (eS k).inv
    have h3 := ha k
    simp only [Functor.map_comp, Category.assoc] at h3
    rw [h1, ← reassoc_of% h2] at h3
    have h4 : IsIso (G₁.obj.map (F.map (eS k).inv)) := inferInstance
    have h5 : IsIso (G₂.obj.map (F.map (eT k).hom)) := inferInstance
    rw [cancel_epi, ← Category.assoc, ← Category.assoc, cancel_mono] at h3
    exact h3
  map_ext := hF.map_ext

/-- A step can be composed with an equivalence at its end. -/
lemma IsStep.comp_equivalence (hF : IsStep F S T u Sig) {R'' : Type (v + 1)} [Category.{v} R'']
    (e : R' ≌ R'') : IsStep (F ⋙ e.functor) S T (fun h => e.functor.map (u h)) Sig where
  isInverseImage := isInverseImage_comp hF.isInverseImage ⟨inferInstance, inferInstance⟩
  inverts X Y f hf := by
    have := hF.inverts f hf
    exact inferInstanceAs (IsIso (e.functor.map (F.map f)))
  exists_lift hE G hG t := by
    obtain ⟨G', i, h⟩ := hF.exists_lift hE G hG t
    refine ⟨⟨e.inverse ⋙ G'.obj, isInverseImage_comp ⟨inferInstance, inferInstance⟩ G'.property⟩,
      Functor.isoWhiskerLeft F (Functor.isoWhiskerRight e.unitIso.symm G'.obj) ≪≫ i, fun k => ?_⟩
    have h1 : G'.obj.map (e.inverse.map (e.functor.map (u k))) ≫
        G'.obj.map (e.unitIso.inv.app (F.obj (T k))) =
        G'.obj.map (e.unitIso.inv.app (F.obj (S k))) ≫ G'.obj.map (u k) := by
      rw [← Functor.map_comp, ← Functor.map_comp]
      exact congrArg G'.obj.map (e.unitIso.inv.naturality (u k))
    change G'.obj.map (e.inverse.map (e.functor.map (u k))) ≫
        G'.obj.map (e.unitIso.inv.app (F.obj (T k))) ≫ i.hom.app (T k) =
      (G'.obj.map (e.unitIso.inv.app (F.obj (S k))) ≫ i.hom.app (S k)) ≫ t k
    rw [reassoc_of% h1, h, Category.assoc]
  exists_map hE G₁ G₂ a ha := by
    let G₁' : InvIm R' _ := ⟨e.functor ⋙ G₁.obj, isInverseImage_comp
      ⟨inferInstance, inferInstance⟩ G₁.property⟩
    let G₂' : InvIm R' _ := ⟨e.functor ⋙ G₂.obj, isInverseImage_comp
      ⟨inferInstance, inferInstance⟩ G₂.property⟩
    obtain ⟨b, hb⟩ := hF.exists_map hE G₁' G₂' a ha
    obtain ⟨b', hb'⟩ := ((Functor.whiskeringLeft _ _ _).obj e.functor).map_surjective
      (X := G₁.obj) (Y := G₂.obj) b
    exact ⟨b', (congrArg (Functor.whiskerLeft F) hb').trans hb⟩
  map_ext hE G₁ G₂ b b' h := by
    let G₁' : InvIm R' _ := ⟨e.functor ⋙ G₁.obj, isInverseImage_comp
      ⟨inferInstance, inferInstance⟩ G₁.property⟩
    let G₂' : InvIm R' _ := ⟨e.functor ⋙ G₂.obj, isInverseImage_comp
      ⟨inferInstance, inferInstance⟩ G₂.property⟩
    exact ((Functor.whiskeringLeft _ _ _).obj e.functor).map_injective
      (hF.map_ext hE (G₁ := G₁') (G₂ := G₂') _ _ h)

/-- A step can be composed with an equivalence at its beginning, if one adds no arrow. -/
lemma IsStep.equivalence_comp {S T : PEmpty.{v + 1} → R}
    {u : ∀ h, F.obj (S h) ⟶ F.obj (T h)} (hF : IsStep F S T u Sig) {R₀ : Type (v + 1)}
    [Category.{v} R₀] (e : R₀ ≌ R) (Sig' : MorphismProperty R₀)
    (h : ∀ {E : Type (v + 1)} [Category.{v} E], IsGiraudTopos E → ∀ G : InvIm R E,
      Sig'.IsInvertedBy (e.functor ⋙ G.obj) ↔ Sig.IsInvertedBy G.obj)
    (h' : Sig'.IsInvertedBy (e.functor ⋙ F)) (S' T' : PEmpty.{v + 1} → R₀) :
    IsStep (e.functor ⋙ F) S' T' (fun h => h.elim) Sig' where
  isInverseImage := isInverseImage_comp ⟨inferInstance, inferInstance⟩ hF.isInverseImage
  inverts := h'
  exists_lift {E} _ hE G hG t := by
    let G₀ : InvIm R E := ⟨e.inverse ⋙ G.obj,
      isInverseImage_comp ⟨inferInstance, inferInstance⟩ G.property⟩
    let i : e.functor ⋙ G₀.obj ≅ G.obj := Functor.isoWhiskerRight e.unitIso.symm G.obj
    have h1 : Sig'.IsInvertedBy (e.functor ⋙ G₀.obj) := fun X Y f hf =>
      (NatIso.isIso_map_iff i f).2 (hG f hf)
    obtain ⟨G', j, -⟩ := hF.exists_lift hE G₀ ((h hE G₀).1 h1) fun h => h.elim
    exact ⟨G', Functor.isoWhiskerLeft e.functor j ≪≫ i, fun h => h.elim⟩
  exists_map hE G₁ G₂ a ha := by
    obtain ⟨a', ha'⟩ := ((Functor.whiskeringLeft _ _ _).obj e.functor).map_surjective
      (X := F ⋙ G₁.obj) (Y := F ⋙ G₂.obj) a
    obtain ⟨b, hb⟩ := hF.exists_map hE G₁ G₂ a' fun h => h.elim
    exact ⟨b, (congrArg (Functor.whiskerLeft e.functor) hb).trans ha'⟩
  map_ext hE G₁ G₂ b b' h := hF.map_ext hE _ _
    (((Functor.whiskeringLeft _ _ _).obj e.functor).map_injective h)

end Transport

/-! ## Generators -/

lemma generates_of_contains {R : Type (v + 1)} [Category.{v} R] {ι : Type v} {G : ι → R}
    (hG : IsSeparatingFamily G) {C : Type v} [SmallCategory C] {i : C ⥤ R}
    (hi : ∀ a, ∃ c, Nonempty (i.obj c ≅ G a)) : Generates i := fun X Y f g h =>
  hG f g fun a k => by
    obtain ⟨c, ⟨e⟩⟩ := hi a
    have h1 := h c (e.hom ≫ k)
    rw [Category.assoc, Category.assoc] at h1
    exact (cancel_epi e.hom).1 h1

/-- The restriction to a small generating full subcategory, stable under finite limits, extends the
functors. -/
lemma exists_restrict {R E : Type (v + 1)} [Category.{v} R] [Category.{v} E]
    (hR : IsGiraudTopos R) (hE : IsGiraudTopos E) {C : Type v} [SmallCategory C]
    [HasFiniteLimits R] [HasFiniteLimits C]
    {i : C ⥤ R} [i.Full] [i.Faithful] [PreservesFiniteLimits i]
    (hi : Generates i) {M : C ⥤ E} (hM : LexCont (giraudTopology (isGiraudTopos_iff.1 hR) hi) E M) :
    ∃ G : InvIm R E, Nonempty (i ⋙ G.obj ≅ M) := by
  have := restrictTo_isEquivalence (isGiraudTopos_iff.1 hR) hi hE
  let q := restrictTo (isGiraudTopos_iff.1 hR) hi E
  exact ⟨q.objPreimage ⟨M, hM⟩, ⟨(ObjectProperty.ι _).mapIso (q.objObjPreimageIso ⟨M, hM⟩)⟩⟩

lemma exists_restrict_map {R E : Type (v + 1)} [Category.{v} R] [Category.{v} E]
    (hR : IsGiraudTopos R) (hE : IsGiraudTopos E) {C : Type v} [SmallCategory C]
    [HasFiniteLimits R] [HasFiniteLimits C]
    {i : C ⥤ R} [i.Full] [i.Faithful] [PreservesFiniteLimits i]
    (hi : Generates i) (G₁ G₂ : InvIm R E) (a : i ⋙ G₁.obj ⟶ i ⋙ G₂.obj) :
    ∃ b : G₁.obj ⟶ G₂.obj, Functor.whiskerLeft i b = a := by
  have := restrictTo_isEquivalence (isGiraudTopos_iff.1 hR) hi hE
  let q := restrictTo (isGiraudTopos_iff.1 hR) hi E
  obtain ⟨b, hb⟩ := q.map_surjective (X := G₁) (Y := G₂) (ObjectProperty.homMk a)
  exact ⟨b.hom, congrArg (fun k => k.hom) hb⟩

lemma restrict_map_ext {R E : Type (v + 1)} [Category.{v} R] [Category.{v} E]
    (hR : IsGiraudTopos R) (hE : IsGiraudTopos E) {C : Type v} [SmallCategory C]
    [HasFiniteLimits R] [HasFiniteLimits C]
    {i : C ⥤ R} [i.Full] [i.Faithful] [PreservesFiniteLimits i]
    (hi : Generates i) {G₁ G₂ : InvIm R E} {b b' : G₁.obj ⟶ G₂.obj}
    (h : Functor.whiskerLeft i b = Functor.whiskerLeft i b') : b = b' := by
  have := restrictTo_isEquivalence (isGiraudTopos_iff.1 hR) hi hE
  let q := restrictTo (isGiraudTopos_iff.1 hR) hi E
  have h1 : q.map (ObjectProperty.homMk b : G₁ ⟶ G₂) = q.map (ObjectProperty.homMk b') :=
    ObjectProperty.hom_ext _ h
  exact congrArg (fun k => k.hom) (q.map_injective h1)

/-! ## The adjunction of axioms -/

section Axioms

/-- The localization of a topos of sheaves is the adjunction of the axioms. -/
theorem isStep_locFunctor {C : Type v} [SmallCategory C] (J : GrothendieckTopology C)
    (Sig : MorphismProperty (Sheaf J (Type v))) (S T : PEmpty.{v + 1} → Sheaf J (Type v)) :
    IsStep (locFunctor J Sig) S T (fun h => h.elim) Sig where
  isInverseImage := sheafify_isInverseImage (le_locTopology J Sig)
  inverts := locFunctor_inverts J Sig
  exists_lift hE G hG t := by
    let q := localizationEquiv J Sig hE
    exact ⟨q.inverse.obj ⟨G, hG⟩, (IsInverseImage _ _).ι.mapIso
      ((InvImInverting J Sig _).ι.mapIso (q.counitIso.app ⟨G, hG⟩)), fun h => h.elim⟩
  exists_map hE G₁ G₂ a ha := by
    let q := localizationEquiv J Sig hE
    obtain ⟨b, hb⟩ := q.functor.map_surjective (X := G₁) (Y := G₂)
      (ObjectProperty.homMk (ObjectProperty.homMk a))
    exact ⟨b.hom, congrArg (fun k => k.hom.hom) hb⟩
  map_ext hE G₁ G₂ b b' h := by
    let q := localizationEquiv J Sig hE
    have h1 : q.functor.map (ObjectProperty.homMk b : G₁ ⟶ G₂) =
        q.functor.map (ObjectProperty.homMk b') :=
      ObjectProperty.hom_ext _ (ObjectProperty.hom_ext _ h)
    exact congrArg (fun k => k.hom) (q.functor.map_injective h1)

variable {R : Type (v + 1)} [Category.{v} R]

/-- Existence of a step of the construction of the algebraic theories: for a topos `R` and a class
`Sig` of arrows of `R`, there is a topos deduced from `R` by the adjunction of the axioms which ask
that the arrows of `Sig` be inverted. -/
@[buffalo "ORG14LNb5gE-6100"]
theorem exists_adjoin_axioms (hR : IsGiraudTopos R) (Sig : MorphismProperty R)
    (S T : PEmpty.{v + 1} → R) :
    ∃ (R' : Type (v + 1)) (_ : Category.{v} R') (_ : IsGiraudTopos R') (F : R ⥤ R'),
      IsStep F S T (fun h => h.elim) Sig := by
  have := hR.finiteLimits
  obtain ⟨ι, G, hG⟩ := hR.generator
  obtain ⟨C, _, _, i, _, _, _, -, hi'⟩ := exists_lexHull G
  have hi := generates_of_contains hG hi'
  let e := giraudEquivalence (isGiraudTopos_iff.1 hR) hi
  exact ⟨_, _, sheaf_isGiraudTopos _, _,
    (isStep_locFunctor _ (Sig.map e.functor) (fun h => h.elim) fun h => h.elim).equivalence_comp
      (u := fun h => h.elim) e Sig
      (fun _ G => (MorphismProperty.IsInvertedBy.map_iff _ _ G.obj).symm)
      ((MorphismProperty.IsInvertedBy.map_iff _ _ _).1 (locFunctor_inverts _ _)) S T⟩

end Axioms

/-! ## The adjunction of arrows -/

section Arrows

variable {C : Type v} [SmallCategory C] [HasFiniteLimits C] (J : GrothendieckTopology C)
  {H : Type v} (s t : H → C)

/-- The conditions: the restriction to `C` is left exact and sends the covering families of `C` to
colimits. -/
noncomputable def arrowSketch : Sketch.{max 1 v, v} (Adj s t) where
  Lim := FinDiag C
  limShape i := i.shape
  limCat i := i.cat
  limFin i := i.fin
  limDiag i := i.diag ⋙ Adj.of s t
  limCone i := (Adj.of s t).mapCone (limit.cone i.diag)
  Col := Covering J
  colShape i := i.sieve.arrows.category
  colCat _ := inferInstance
  colDiag i := i.sieve.arrows.diagram ⋙ Adj.of s t
  colCocone i := (Adj.of s t).mapCocone i.sieve.arrows.cocone

lemma arrowSketch_isModel_iff {E : Type*} [Category.{v} E] (hE : IsGiraudTopos E)
    (M : Adj s t ⥤ E) : (arrowSketch J s t).IsModel M ↔ LexCont J E (Adj.of s t ⋙ M) := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨⟨fun S _ _ => ⟨fun {G} => ?_⟩⟩, fun X S hS Z g h H => ?_⟩
    · exact preservesLimit_of_preserves_limit_cone (limit.isLimit G) (h1 ⟨S, G⟩).some
    · have h3 : Nonempty (IsColimit ((Adj.of s t ⋙ M).mapCocone S.arrows.cocone)) := h2 ⟨X, S, hS⟩
      exact h3.some.hom_ext fun j => H j.obj.hom j.property
  · intro h
    have h1 := h.1
    refine ⟨fun (i : FinDiag C) => ?_, fun i => isColimit_of_lexCont J hE h i.sieve i.mem⟩
    have h3 : Nonempty (IsLimit ((Adj.of s t ⋙ M).mapCone (limit.cone i.diag))) :=
      ⟨isLimitOfPreserves (Adj.of s t ⋙ M) (limit.isLimit i.diag)⟩
    exact h3

variable {R : Type (v + 1)} [Category.{v} R]

omit [SmallCategory C] [HasFiniteLimits C] in
lemma square_aux₂ {E : Type*} [Category* E] {A A' B B' P P' Q Q' : E} {x : A ⟶ B} {y : A' ⟶ B'}
    {p : P ⟶ Q} {q : P' ⟶ Q'} {f : A ⟶ P} {g : B ⟶ Q} {f' : P' ⟶ A'} {g' : Q' ⟶ B'}
    {α : P ⟶ P'} {β : Q ⟶ Q'} (h : p ≫ β = α ≫ q) (h₁ : x ≫ g = f ≫ p) (h₂ : q ≫ g' = f' ≫ y) :
    x ≫ g ≫ β ≫ g' = (f ≫ α ≫ f') ≫ y := by
  rw [reassoc_of% h₁, reassoc_of% h, h₂]
  simp only [Category.assoc]

/-- Existence of a step of the construction of the algebraic theories: for a topos `R` and two
families `S` and `T` of objects of `R`, there is a topos deduced from `R` by the adjunction of
arrows from `S h` to `T h`. -/
theorem exists_adjoin_arrows (hR : IsGiraudTopos R) {H : Type v} (S T : H → R) :
    ∃ (R' : Type (v + 1)) (_ : Category.{v} R') (_ : IsGiraudTopos R') (F : R ⥤ R')
      (u : ∀ h, F.obj (S h) ⟶ F.obj (T h)), IsStep F S T u ⊥ := by
  have := hR.finiteLimits
  obtain ⟨ι, G, hG⟩ := hR.generator
  obtain ⟨C, _, _, i, _, _, _, -, hi'⟩ := exists_lexHull (Sum.elim G (Sum.elim S T))
  have hi := generates_of_contains hG fun a => hi' (.inl a)
  choose s hs using fun h => hi' (.inr (.inl h))
  choose t ht using fun h => hi' (.inr (.inr h))
  have hR' := isGiraudTopos_iff.1 hR
  let J := giraudTopology hR' hi
  let Sk := arrowSketch J s t
  have hP : IsGiraudTopos Sk.Classifying := sheaf_isGiraudTopos _
  let j := Adj.of s t
  have hU := (arrowSketch_isModel_iff J s t hP Sk.universalModel).1 Sk.universalModel_isModel
  obtain ⟨F, ⟨e⟩⟩ := exists_restrict hR hP hi hU
  let es h : i.obj (s h) ≅ S h := (hs h).some
  let et h : i.obj (t h) ≅ T h := (ht h).some
  let u₀ h : F.obj.obj (i.obj (s h)) ⟶ F.obj.obj (i.obj (t h)) :=
    e.hom.app (s h) ≫ Sk.universalModel.map (Adj.new s t h) ≫ e.inv.app (t h)
  refine ⟨_, _, hP, F.obj, _, IsStep.congr (S := fun h => i.obj (s h)) (T := fun h => i.obj (t h))
    (u := u₀) ⟨F.property, fun _ _ _ h => h.elim, ?_, ?_, ?_⟩ es et⟩
  · intro E _ hE G _ x
    let M : Adj s t ⥤ E := Adj.lift (i ⋙ G.obj) x
    have hM : Sk.IsModel M := (arrowSketch_isModel_iff J s t hE M).2
      ((restrict_lexCont hR' hi E G).of_iso _ (Adj.liftIso (i ⋙ G.obj) x).symm)
    let q := Sk.classified hE
    let G' := q.inverse.obj ⟨M, hM⟩
    let e₁ : Sk.universalModel ⋙ G'.obj ≅ M := (ObjectProperty.ι _).mapIso (q.counitIso.app ⟨M, hM⟩)
    let e₂ : i ⋙ F.obj ⋙ G'.obj ≅ i ⋙ G.obj := Functor.isoWhiskerRight e G'.obj ≪≫
      Functor.isoWhiskerLeft (Adj.of s t) e₁ ≪≫ Adj.liftIso _ x
    let FG : InvIm R E := ⟨F.obj ⋙ G'.obj, isInverseImage_comp F.property G'.property⟩
    obtain ⟨a, ha⟩ := exists_restrict_map hR hE hi FG G e₂.hom
    obtain ⟨b, hb⟩ := exists_restrict_map hR hE hi G FG e₂.inv
    have hab : a ≫ b = 𝟙 _ := restrict_map_ext hR hE hi (G₁ := FG) (G₂ := FG) (by
      rw [Functor.whiskerLeft_comp, ha, hb, Iso.hom_inv_id, Functor.whiskerLeft_id'])
    have hba : b ≫ a = 𝟙 _ := restrict_map_ext hR hE hi (G₁ := G) (G₂ := G) (by
      rw [Functor.whiskerLeft_comp, ha, hb, Iso.inv_hom_id, Functor.whiskerLeft_id'])
    refine ⟨G', ⟨a, b, hab, hba⟩, fun h => ?_⟩
    have ha' (c : C) : a.app (i.obj c) = G'.obj.map (e.hom.app c) ≫ e₁.hom.app (j.obj c) :=
      (NatTrans.congr_app ha c).trans (congrArg (_ ≫ ·) (Category.comp_id _))
    have h1 := e₁.hom.naturality (Adj.new s t h)
    have h2 : M.map (Adj.new s t h) = x h := Adj.lift_new (i ⋙ G.obj) x h
    have h3 : G'.obj.map (e.inv.app (t h)) ≫ G'.obj.map (e.hom.app (t h)) = 𝟙 _ := by
      rw [← Functor.map_comp, Iso.inv_hom_id_app]
      exact G'.obj.map_id _
    change G'.obj.map (u₀ h) ≫ a.app (i.obj (t h)) = a.app (i.obj (s h)) ≫ x h
    rw [ha', ha', ← h2]
    dsimp only [u₀]
    rw [Functor.map_comp, Functor.map_comp]
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ?_).trans (Category.assoc _ _ _).symm)
    refine Eq.trans ?_ h1
    refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h3).trans (Category.id_comp _))
  · intro E _ hE G₁ G₂ a ha
    let q := Sk.classified hE
    let a₁ : Adj.of s t ⋙ Sk.universalModel ⋙ G₁.obj ⟶ Adj.of s t ⋙ Sk.universalModel ⋙ G₂.obj :=
      Functor.whiskerRight e.inv G₁.obj ≫ Functor.whiskerLeft i a ≫
        Functor.whiskerRight e.hom G₂.obj
    obtain ⟨b, hb⟩ := Adj.exists_map (M := Sk.universalModel ⋙ G₁.obj)
      (N := Sk.universalModel ⋙ G₂.obj) a₁ fun h => by
        have h1 : G₁.obj.map (u₀ h) ≫ a.app (i.obj (t h)) =
          a.app (i.obj (s h)) ≫ G₂.obj.map (u₀ h) := ha h
        have h2 : Sk.universalModel.map (Adj.new s t h) ≫ e.inv.app (t h) =
            e.inv.app (s h) ≫ u₀ h :=
          ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (e.inv_hom_id_app (s h))).trans
            (Category.id_comp _))).symm
        have h3 : u₀ h ≫ e.hom.app (t h) =
            e.hom.app (s h) ≫ Sk.universalModel.map (Adj.new s t h) := by
          refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans ?_))
          exact (congrArg (_ ≫ ·) (e.inv_hom_id_app (t h))).trans (Category.comp_id _)
        exact square_aux₂ h1 ((G₁.obj.map_comp _ _).symm.trans ((congrArg G₁.obj.map h2).trans
          (G₁.obj.map_comp _ _))) ((G₂.obj.map_comp _ _).symm.trans ((congrArg G₂.obj.map h3).trans
          (G₂.obj.map_comp _ _)))
    obtain ⟨b', hb'⟩ := q.functor.map_surjective (X := G₁) (Y := G₂) (ObjectProperty.homMk b)
    refine ⟨b'.hom, restrict_map_ext hR hE hi
      (G₁ := ⟨F.obj ⋙ G₁.obj, isInverseImage_comp F.property G₁.property⟩)
      (G₂ := ⟨F.obj ⋙ G₂.obj, isInverseImage_comp F.property G₂.property⟩) ?_⟩
    refine NatTrans.ext (funext fun c => ?_)
    have h2 : b'.hom.app (Sk.universalModel.obj (j.obj c)) = a₁.app c :=
      (NatTrans.congr_app (congrArg (fun k => k.hom) hb') _).trans (hb c)
    have h3 : G₁.obj.map (e.hom.app c) ≫ G₁.obj.map (e.inv.app c) = 𝟙 _ := by
      rw [← Functor.map_comp, Iso.hom_inv_id_app]
      exact G₁.obj.map_id _
    have h4 : G₁.obj.map (e.hom.app c) ≫ b'.hom.app (Sk.universalModel.obj (j.obj c)) =
      b'.hom.app (F.obj.obj (i.obj c)) ≫ G₂.obj.map (e.hom.app c) := b'.hom.naturality _
    refine (cancel_mono (G₂.obj.map (e.hom.app c))).1
      (h4.symm.trans ((congrArg (_ ≫ ·) h2).trans ?_))
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h3).trans (Category.id_comp _))
  · intro E _ hE G₁ G₂ b b' h
    let q := Sk.classified hE
    have h1 : q.functor.map (ObjectProperty.homMk b : G₁ ⟶ G₂) =
        q.functor.map (ObjectProperty.homMk b') := by
      refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun c => ?_))
      let c₀ : C := c.as
      change b.app (Sk.universalModel.obj (j.obj c₀)) = b'.app (Sk.universalModel.obj (j.obj c₀))
      have h2 : b.app (F.obj.obj (i.obj c₀)) = b'.app (F.obj.obj (i.obj c₀)) :=
        NatTrans.congr_app h (i.obj c₀)
      have h3 := b.naturality (e.hom.app c₀)
      have h4 := b'.naturality (e.hom.app c₀)
      have h5 : IsIso (G₁.obj.map (e.hom.app c₀)) := inferInstance
      exact (cancel_epi (G₁.obj.map (e.hom.app c₀))).1
        (h3.trans ((congrArg (· ≫ G₂.obj.map (e.hom.app c₀)) h2).trans h4.symm))
    exact congrArg (fun k => k.hom) (q.functor.map_injective h1)

end Arrows

end Buffalo.Topos.Step
