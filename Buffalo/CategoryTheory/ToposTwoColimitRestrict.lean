/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.ToposTwoColimitModel

/-!
# Buffalo, topos theory: the 2-cocones of inverse images under a diagram of topoi

Let `F` be a diagram of topoi and inverse image functors, and `E` a topos. The functors `∫ F ⥤ E`
which invert the cocartesian arrows and whose restriction to each `F(k)` is an inverse image functor
are determined by their restriction to a small base of `F`.

## Main results

* `IsTopCocone`: these functors;
* `restrictBase_isEquivalence`: they correspond to the realisations of the base.

## References

* Alexander Grothendieck, *Topos theory*, course at SUNY Buffalo, 1973.
-/

@[expose] public section

universe v u w

open CategoryTheory Limits Bicategory

namespace Buffalo.Topos.TwoColim

open Buffalo.Topos.Part02 Buffalo.Topos.Exactness Buffalo.Topos.Classify Buffalo.Bicat

variable {K : Type v} [SmallCategory K] {F : LocallyDiscrete K ⥤ᵖ Cat.{v, u}}

variable (F) in
/-- The functors `∫ F ⥤ E` which invert the cocartesian arrows and whose restriction to each `F(k)`
is an inverse image functor: the 2-cocones of inverse images under `F` with vertex `E`. -/
def IsTopCocone (E : Type w) [Category.{v} E] : ObjectProperty (Pseudofunctor.Grothendieck F ⥤ E) :=
  fun H => (∀ k, IsInverseImage _ _ (fib F k ⋙ H)) ∧ (cocartesian F).IsInvertedBy H

variable (B : SmallBase F) (hF : ∀ k, IsGiraudTopos (F.obj ⟨k⟩)) {E : Type w} [Category.{v} E]

/-! ## Inverse images out of a fibre -/

section Fibre

variable (hE : IsGiraudTopos E) {k : K}

include hF hE in
/-- Two morphisms between inverse images are equal if they agree on the base. -/
lemma ext_incl {A A' : F.obj ⟨k⟩ ⥤ E} (hA : IsInverseImage _ _ A) (hA' : IsInverseImage _ _ A')
    {α β : A ⟶ A'} (h : ∀ s, α.app (B.G k s) = β.app (B.G k s)) : α = β := by
  have := (hF k).finiteLimits
  have := restrictTo_isEquivalence (isGiraudTopos_iff.1 (hF k)) (B.generates k) hE
  let R := restrictTo (isGiraudTopos_iff.1 (hF k)) (B.generates k) E
  have h1 : R.map (ObjectProperty.homMk α : (⟨A, hA⟩ : InvIm _ E) ⟶ ⟨A', hA'⟩) =
      R.map (ObjectProperty.homMk β) :=
    ObjectProperty.hom_ext _ (NatTrans.ext (funext h))
  exact congrArg (fun t => t.hom) (R.map_injective h1)

include hF hE in
/-- A morphism between the restrictions to the base extends. -/
lemma exists_extend {A A' : F.obj ⟨k⟩ ⥤ E} (hA : IsInverseImage _ _ A)
    (hA' : IsInverseImage _ _ A') (γ : B.incl k ⋙ A ⟶ B.incl k ⋙ A') :
    ∃ α : A ⟶ A', ∀ s, α.app (B.G k s) = γ.app s := by
  have := (hF k).finiteLimits
  have := restrictTo_isEquivalence (isGiraudTopos_iff.1 (hF k)) (B.generates k) hE
  let R := restrictTo (isGiraudTopos_iff.1 (hF k)) (B.generates k) E
  let γ' : R.obj ⟨A, hA⟩ ⟶ R.obj ⟨A', hA'⟩ := ObjectProperty.homMk γ
  obtain ⟨α, hα⟩ := R.map_surjective γ'
  exact ⟨α.hom, fun s => congrArg (fun t => t.hom.app s) hα⟩

include hF hE in
/-- ... and an isomorphism extends to an isomorphism. -/
lemma isIso_of_incl {A A' : F.obj ⟨k⟩ ⥤ E} (hA : IsInverseImage _ _ A)
    (hA' : IsInverseImage _ _ A') (α : A ⟶ A') (h : ∀ s, IsIso (α.app (B.G k s))) : IsIso α := by
  have h1 : IsIso (Functor.whiskerLeft (B.incl k) α) :=
    @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ h
  obtain ⟨β, hβ⟩ := exists_extend B hF hE hA' hA (inv (Functor.whiskerLeft (B.incl k) α))
  refine ⟨β, ext_incl B hF hE hA hA fun s => ?_, ext_incl B hF hE hA' hA' fun s => ?_⟩
  · refine (congrArg (_ ≫ ·) (hβ s)).trans ?_
    exact NatTrans.congr_app (IsIso.hom_inv_id (Functor.whiskerLeft (B.incl k) α)) s
  · refine (congrArg (· ≫ _) (hβ s)).trans ?_
    exact NatTrans.congr_app (IsIso.inv_hom_id (Functor.whiskerLeft (B.incl k) α)) s

include hF hE in
/-- Every left exact functor out of the base of `F(k)` which sends the epimorphic families to
epimorphic families extends to an inverse image. -/
lemma exists_inverseImage (P : B.Fib k ⥤ E) (hP : LexCont (B.top hF k) E P) :
    ∃ A : F.obj ⟨k⟩ ⥤ E, IsInverseImage _ _ A ∧ Nonempty (B.incl k ⋙ A ≅ P) := by
  have := (hF k).finiteLimits
  have := restrictTo_isEquivalence (isGiraudTopos_iff.1 (hF k)) (B.generates k) hE
  let R := restrictTo (isGiraudTopos_iff.1 (hF k)) (B.generates k) E
  obtain ⟨A, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage (F := R) ⟨P, hP⟩
  exact ⟨A.obj, A.property, ⟨(ObjectProperty.ι _).mapIso e⟩⟩

end Fibre

lemma isInverseImage_comp {A₁ A₂ A₃ : Type*} [Category* A₁] [Category* A₂] [Category* A₃]
    {G : A₁ ⥤ A₂} {H : A₂ ⥤ A₃} (hG : IsInverseImage _ _ G) (hH : IsInverseImage _ _ H) :
    IsInverseImage _ _ (G ⋙ H) := by
  have := hG.1
  have := hG.2
  have := hH.1
  have := hH.2
  exact ⟨comp_preservesFiniteLimits _ _, inferInstance⟩

/-! ## The restriction to the base -/

lemma restrictBase_prop {H : Pseudofunctor.Grothendieck F ⥤ E} (hH : IsTopCocone F E H) :
    B.IsRealisation hF (B.totalIncl ⋙ H) :=
  ⟨fun k =>
    have := (hF k).finiteLimits
    restrict_lexCont (isGiraudTopos_iff.1 (hF k)) (B.generates k) E ⟨_, hH.1 k⟩,
    fun _ _ u hu => hH.2 u.hom hu⟩

variable (E) in
/-- The restriction to the base. -/
def restrictBase :
    (IsTopCocone F E).FullSubcategory ⥤ (B.IsRealisation hF (E := E)).FullSubcategory :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ (Functor.whiskeringLeft _ _ _).obj B.totalIncl)
    fun H => restrictBase_prop B hF H.property

/-- The cocartesian arrow of the base over an arrow of `K`. -/
def cartBase {i j : K} (f : i ⟶ j) (s : B.S i) :
    (B.fibIncl i).obj s ⟶ (B.fibIncl j).obj (B.tr f s) :=
  InducedCategory.homMk ⟨f, (B.trIso f s).inv⟩

lemma cartBase_hom {i j : K} (f : i ⟶ j) (s : B.S i) : (cartBase B f s).hom =
    cart f (B.G i s) ≫ (fib F j).map (B.trIso f s).inv :=
  (cart_fib (cartBase B f s).hom).symm

lemma cocartesian_cartBase {i j : K} (f : i ⟶ j) (s : B.S i) :
    cocartesian F (cartBase B f s).hom :=
  inferInstanceAs (IsIso (B.trIso f s).inv)

variable (hT : ∀ {i j : K} (f : i ⟶ j), IsInverseImage _ _ (trans F f)) (hE : IsGiraudTopos E)

include hF hE in
lemma restrictBase_faithful : (restrictBase B hF E).Faithful :=
  ⟨fun {H H'} α β h => by
    refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun X => ?_))
    have h1 : Functor.whiskerLeft (fib F X.base) α.hom = Functor.whiskerLeft (fib F X.base) β.hom :=
      ext_incl B hF hE (H.property.1 _) (H'.property.1 _) fun s =>
        congrArg (fun t => t.hom.app (⟨X.base, s⟩ : Σ k, B.S k)) h
    exact NatTrans.congr_app h1 X.fiber⟩

include hT hE in
lemma restrictBase_full : (restrictBase B hF E).Full := by
  refine ⟨fun {H H'} γ' => ?_⟩
  let γ : B.totalIncl ⋙ H.obj ⟶ B.totalIncl ⋙ H'.obj := γ'.hom
  have h0 (k : K) := exists_extend B hF hE (H.property.1 k) (H'.property.1 k)
    (Functor.whiskerLeft (B.fibIncl k) γ)
  choose β hβ using h0
  have hcart {i j : K} (f : i ⟶ j) (x : F.obj ⟨i⟩) : H.obj.map (cart f x) ≫
      (β j).app ((trans F f).obj x) = (β i).app x ≫ H'.obj.map (cart f x) := by
    let a : fib F i ⋙ H.obj ⟶ trans F f ⋙ fib F j ⋙ H'.obj :=
      { app := fun x => H.obj.map (cart f x) ≫ (β j).app ((trans F f).obj x)
        naturality := fun x y φ => by
          refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
          refine (congrArg (· ≫ _) ((H.obj.map_comp _ _).symm.trans
            ((congrArg H.obj.map (fib_cart f φ)).trans (H.obj.map_comp _ _)))).trans ?_
          exact (Category.assoc _ _ _).trans
            (congrArg (_ ≫ ·) ((β j).naturality ((trans F f).map φ))) }
    let b : fib F i ⋙ H.obj ⟶ trans F f ⋙ fib F j ⋙ H'.obj :=
      { app := fun x => (β i).app x ≫ H'.obj.map (cart f x)
        naturality := fun x y φ => by
          refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
          refine (congrArg (· ≫ _) ((β i).naturality φ)).trans ?_
          refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
          exact (H'.obj.map_comp _ _).symm.trans
            ((congrArg H'.obj.map (fib_cart f φ)).trans (H'.obj.map_comp _ _)) }
    have hab : a = b := by
      refine ext_incl B hF hE (H.property.1 i)
        (isInverseImage_comp (hT f) (H'.property.1 j)) fun s => ?_
      have h1 := γ.naturality (cartBase B f s)
      have h2 := (β j).naturality (B.trIso f s).inv
      have h3 : IsIso (H'.obj.map ((fib F j).map (B.trIso f s).inv)) := inferInstance
      refine (cancel_mono (H'.obj.map ((fib F j).map (B.trIso f s).inv))).1 ?_
      refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h2.symm).trans ?_)
      refine (congrArg (fun t => _ ≫ _ ≫ t) (hβ j _)).trans ?_
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
        ((H.obj.map_comp _ _).symm.trans (congrArg H.obj.map (cartBase_hom B f s).symm))).trans
          (h1.trans ?_))
      refine (congrArg (_ ≫ ·) ((congrArg H'.obj.map (cartBase_hom B f s)).trans
        (H'.obj.map_comp _ _))).trans ((Category.assoc _ _ _).symm.trans ?_)
      exact congrArg (fun t => (t ≫ _) ≫ _) (hβ i s).symm
    exact NatTrans.congr_app hab x
  refine ⟨ObjectProperty.homMk
    { app := fun X => (β X.base).app X.fiber
      naturality := fun X Y u => ?_ },
    ObjectProperty.hom_ext _ (NatTrans.ext (funext fun X => hβ X.1 X.2))⟩
  have h (L : Pseudofunctor.Grothendieck F ⥤ E) :
      L.map u = L.map (cart u.base X.fiber) ≫ L.map ((fib F Y.base).map u.fiber) :=
    (congrArg L.map (cart_fib u).symm).trans (L.map_comp _ _)
  refine (congrArg (· ≫ _) (h H.obj)).trans (Eq.trans ?_ (congrArg (_ ≫ ·) (h H'.obj)).symm)
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (_ ≫ ·) ((β Y.base).naturality u.fiber)).trans ?_
  refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
  exact congrArg (· ≫ _) (hcart u.base X.fiber)

end Buffalo.Topos.TwoColim
