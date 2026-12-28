/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.ToposTwoColimitRestrict
import Grothendieck.Attr

/-!
# Buffalo, topos theory: the 2-colimits of topoi for the inverse images

Let `F` be a pseudofunctor from a small category `K` to the topoi and the inverse image functors.
There is a topos `X`, with a 2-cocone of inverse images `F(k) ⥤ X`, which is the 2-colimit of `F`
for the inverse images: for every topos `E`, the inverse images `X ⥤ E` correspond to the 2-cocones
of inverse images under `F` with vertex `E`. In terms of the morphisms of topoi, whose direction is
opposite to that of the inverse images, `X` is the 2-limit of the topoi `F(k)`; no hypothesis is
made on `K`, which need not be filtered.

## Main results

* `restrictBase_isEquivalence`: the 2-cocones of inverse images under `F` are the structures of a
  kind defined by finite limits and colimits;
* `topCoconeEquiv`: comparison with the 2-cocones of the file `GrothendieckTwoColimit`;
* `exists_topos_twoColimit`: the 2-colimit.

## References

* Alexander Grothendieck, *Topos theory*, course at SUNY Buffalo, 1973.
-/

@[expose] public section

universe v u w

open CategoryTheory Limits Bicategory

namespace Buffalo.Topos.TwoColim

open Buffalo.Topos.Part02 Buffalo.Topos.Exactness Buffalo.Topos.Classify Buffalo.Bicat

variable {K : Type v} [SmallCategory K] {F : LocallyDiscrete K ⥤ᵖ Cat.{v, u}}
  (B : SmallBase F) (hF : ∀ k, IsGiraudTopos (F.obj ⟨k⟩)) {E : Type w} [Category.{v} E]

/-! ## Extension of a realisation of the base -/

lemma comp_aux {x₀ x₁ x₁' x₂ x₂' x₃ y₀ y₁ y₂ : E} {a : x₀ ⟶ x₁} {b : x₁ ⟶ x₁'} {c : x₁' ⟶ y₁}
    {d : x₀ ⟶ y₀} {m : y₀ ⟶ y₁} {s : x₁' ⟶ x₂'} {t : x₂' ⟶ x₃} {p : x₃ ⟶ y₂} {q : y₁ ⟶ y₂}
    {k : x₁ ⟶ x₂} {l : x₂ ⟶ x₂'} (h1 : (a ≫ b) ≫ c = d ≫ m) (h2 : (s ≫ t) ≫ p = c ≫ q)
    (h3 : b ≫ s = k ≫ l) : (a ≫ k) ≫ (l ≫ t) ≫ p = d ≫ m ≫ q := by
  rw [← Category.assoc d, ← h1, Category.assoc (a ≫ b), ← h2]
  simp only [Category.assoc]
  rw [reassoc_of% h3]

lemma ess_aux {x₀ x₁ x₂ y₀ y₁ y₂ z₀ z₁ : E} {a : x₀ ⟶ x₁} {b : x₁ ⟶ x₂} {p₀ : x₀ ⟶ y₀}
    {p₁ : x₁ ⟶ y₁} {p₂ : x₂ ⟶ y₂} {s : y₀ ⟶ y₁} {t : y₁ ⟶ y₂} {e₀ : y₀ ⟶ z₀} {e₁ : y₂ ⟶ z₁}
    {m : z₀ ⟶ z₁} (h1 : a ≫ p₁ = p₀ ≫ s) (h2 : b ≫ p₂ = p₁ ≫ t) (h3 : (s ≫ t) ≫ e₁ = e₀ ≫ m) :
    (a ≫ b) ≫ p₂ ≫ e₁ = (p₀ ≫ e₀) ≫ m := by
  rw [Category.assoc p₀, ← h3, Category.assoc a, reassoc_of% h2, reassoc_of% h1, Category.assoc s]

section Extend

variable {M : B.Total ⥤ E} {A : ∀ k, F.obj ⟨k⟩ ⥤ E} (e : ∀ k, B.incl k ⋙ A k ≅ B.fibIncl k ⋙ M)

/-- The compatibility between comparison morphisms `θ` and the realisation `M`. -/
def Compat (θ : ∀ (i j : K) (f : i ⟶ j), A i ⟶ trans F f ⋙ A j) : Prop :=
  ∀ ⦃X Y : B.Total⦄ (w : X ⟶ Y), ((θ _ _ w.hom.base).app (B.G X.fst X.snd) ≫
    (A Y.fst).map w.hom.fiber) ≫ (e Y.fst).hom.app Y.snd = (e X.fst).hom.app X.snd ≫ M.map w

variable (hT : ∀ {i j : K} (f : i ⟶ j), IsInverseImage _ _ (trans F f)) (hE : IsGiraudTopos E)
  (hA : ∀ k, IsInverseImage _ _ (A k))

include hF hT hE hA in
/-- The comparison isomorphisms exist. -/
lemma exists_compat (hM : ∀ ⦃X Y : B.Total⦄ (u : X ⟶ Y), cocartesian F u.hom → IsIso (M.map u)) :
    ∃ θ : ∀ (i j : K) (f : i ⟶ j), A i ⟶ trans F f ⋙ A j, Compat B e θ ∧
      ∀ (i j : K) (f : i ⟶ j), IsIso (θ i j f) := by
  have hw {i j : K} (f : i ⟶ j) {s : B.S i} {Y : B.S j}
      (φ : (trans F f).obj (B.G i s) ⟶ B.G j Y) :
      cartBase B f s ≫ (B.fibIncl j).map (InducedCategory.homMk ((B.trIso f s).hom ≫ φ)) =
        InducedCategory.homMk (⟨f, φ⟩ : (⟨i, B.G i s⟩ : Pseudofunctor.Grothendieck F) ⟶
          ⟨j, B.G j Y⟩) := by
    ext1
    refine (congrArg (· ≫ _) (cartBase_hom B f s)).trans ?_
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (((fib F j).map_comp _ _).symm.trans
      (congrArg (fib F j).map ?_))).trans (cart_fib
        (⟨f, φ⟩ : (⟨i, B.G i s⟩ : Pseudofunctor.Grothendieck F) ⟶ ⟨j, B.G j Y⟩)))
    exact Iso.inv_hom_id_assoc _ _
  let γ {i j : K} (f : i ⟶ j) (s : B.S i) : (A i).obj (B.G i s) ⟶
      (A j).obj ((trans F f).obj (B.G i s)) :=
    (e i).hom.app s ≫ M.map (cartBase B f s) ≫ (e j).inv.app (B.tr f s) ≫
      (A j).map (B.trIso f s).hom
  have hγ {i j : K} (f : i ⟶ j) (s : B.S i) (Y : B.S j)
      (φ : (trans F f).obj (B.G i s) ⟶ B.G j Y) :
      (γ f s ≫ (A j).map φ) ≫ (e j).hom.app Y = (e i).hom.app s ≫ M.map
        (InducedCategory.homMk (⟨f, φ⟩ : (⟨i, B.G i s⟩ : Pseudofunctor.Grothendieck F) ⟶
          ⟨j, B.G j Y⟩) : (B.fibIncl i).obj s ⟶ (B.fibIncl j).obj Y) := by
    let r := InducedCategory.homMk (F := B.G j) (X := B.tr f s) (Y := Y)
      ((B.trIso f s).hom ≫ φ)
    have h1 : (A j).map ((B.trIso f s).hom ≫ φ) ≫ (e j).hom.app Y =
      (e j).hom.app (B.tr f s) ≫ M.map ((B.fibIncl j).map r) := (e j).hom.naturality r
    have h2 : (e j).inv.app (B.tr f s) ≫ (e j).hom.app (B.tr f s) = 𝟙 _ :=
      NatTrans.congr_app (e j).inv_hom_id _
    rw [← hw f φ, M.map_comp]
    simp only [γ, Category.assoc]
    refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_)
    refine (congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) ((A j).map_comp _ _).symm).trans h1))).trans ?_
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h2).trans (Category.id_comp _))
  have key (i j : K) (f : i ⟶ j) : ∃ t : A i ⟶ trans F f ⋙ A j, ∀ s, t.app (B.G i s) = γ f s := by
    refine exists_extend B hF hE (hA i) (isInverseImage_comp (hT f) (hA j))
      { app := fun s => γ f s
        naturality := fun s s' φ => ?_ }
    have h1 : (A i).map φ.hom ≫ (e i).hom.app s' = (e i).hom.app s ≫ M.map ((B.fibIncl i).map φ) :=
      (e i).hom.naturality φ
    have h2 := hγ f s (B.tr f s') ((trans F f).map φ.hom ≫ (B.trIso f s').inv)
    have h3 := hγ f s' (B.tr f s') (B.trIso f s').inv
    refine (cancel_mono ((A j).map (B.trIso f s').inv ≫ (e j).hom.app (B.tr f s'))).1 ?_
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      ((Category.assoc _ _ _).symm.trans h3)).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h1).trans ?_)
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (M.map_comp _ _).symm).trans ?_)
    refine Eq.trans ?_ (h2.symm.trans ?_)
    · refine congrArg (fun z => _ ≫ M.map z) ?_
      ext1
      refine (congrArg (_ ≫ ·) (cartBase_hom B f s')).trans ?_
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (fib_cart f φ.hom)).trans ?_)
      refine (Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) ((fib F j).map_comp _ _).symm).trans ?_)
      exact cart_fib (⟨f, (trans F f).map φ.hom ≫ (B.trIso f s').inv⟩ :
        (⟨i, B.G i s⟩ : Pseudofunctor.Grothendieck F) ⟶ ⟨j, B.G j (B.tr f s')⟩)
    · refine (congrArg (fun z => (_ ≫ z) ≫ _) ((A j).map_comp _ _)).trans ?_
      exact (congrArg (· ≫ _) (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _)
  choose θ hθ using key
  refine ⟨θ, fun X Y w => ?_, fun i j f => ?_⟩
  · refine (congrArg (fun z => (z ≫ _) ≫ _) (hθ _ _ w.hom.base X.snd)).trans ?_
    exact hγ w.hom.base X.snd Y.snd w.hom.fiber
  · refine isIso_of_incl B hF hE (hA i) (isInverseImage_comp (hT f) (hA j)) _ fun s => ?_
    have := hM _ (cocartesian_cartBase B f s)
    rw [hθ]
    exact inferInstanceAs (IsIso (_ ≫ _ ≫ _ ≫ _))

include hF hT hE hA in
/-- The comparison isomorphisms define a 2-cocone. -/
lemma exists_twoCocone {θ : ∀ (i j : K) (f : i ⟶ j), A i ⟶ trans F f ⋙ A j}
    (hθ : Compat B e θ) (hi : ∀ (i j : K) (f : i ⟶ j), IsIso (θ i j f)) :
    ∃ c : TwoCocone F E, ∃ a : ∀ k, c.app k ≅ A k, ∀ (i j : K) (f : i ⟶ j) (x : F.obj ⟨i⟩),
      (c.iso f x).hom ≫ (a j).hom.app _ = (a i).hom.app x ≫ (θ i j f).app x := by
  have hid (i : K) (x : F.obj ⟨i⟩) :
      (θ i i (𝟙 i)).app x ≫ (A i).map ((F.mapId ⟨i⟩).hom.toNatTrans.app x) = 𝟙 _ := by
    let a : A i ⟶ A i :=
      { app := fun x => (θ i i (𝟙 i)).app x ≫ (A i).map ((F.mapId ⟨i⟩).hom.toNatTrans.app x)
        naturality := fun x y φ => by
          refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
            ((θ i i (𝟙 i)).naturality φ)).trans ?_)
          refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
          refine congrArg (_ ≫ ·) ?_
          exact ((A i).map_comp _ _).symm.trans ((congrArg (A i).map (mapId_naturality i φ)).trans
            ((A i).map_comp _ _)) }
    have ha : a = 𝟙 _ := by
      refine ext_incl B hF hE (hA i) (hA i) fun s => ?_
      refine (cancel_mono ((e i).hom.app s)).1 ?_
      refine (hθ (𝟙 ((B.fibIncl i).obj s))).trans ?_
      exact ((congrArg (_ ≫ ·) (M.map_id _)).trans (Category.comp_id _)).trans
        (Category.id_comp _).symm
    exact NatTrans.congr_app ha x
  have hcomp {i j k : K} (f : i ⟶ j) (g : j ⟶ k) (x : F.obj ⟨i⟩) :
      (θ i k (f ≫ g)).app x ≫ (A k).map ((F.mapComp f.toLoc g.toLoc).hom.toNatTrans.app x) =
        (θ i j f).app x ≫ (θ j k g).app ((trans F f).obj x) := by
    let a : A i ⟶ trans F f ⋙ trans F g ⋙ A k :=
      { app := fun x => (θ i k (f ≫ g)).app x ≫
          (A k).map ((F.mapComp f.toLoc g.toLoc).hom.toNatTrans.app x)
        naturality := fun x y φ => by
          refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
            ((θ i k (f ≫ g)).naturality φ)).trans ?_)
          refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
          refine congrArg (_ ≫ ·) ?_
          exact ((A k).map_comp _ _).symm.trans ((congrArg (A k).map
            ((F.mapComp f.toLoc g.toLoc).hom.toNatTrans.naturality φ)).trans
              ((A k).map_comp _ _)) }
    have ha : a = θ i j f ≫ Functor.whiskerLeft (trans F f) (θ j k g) := by
      refine ext_incl B hF hE (hA i)
        (isInverseImage_comp (hT f) (isInverseImage_comp (hT g) (hA k))) fun s => ?_
      let t := B.tr f s
      let r := B.tr g t
      let α := (B.trIso f s).inv
      let β := (B.trIso g t).inv
      let w₁ := cartBase B f s
      let w₂ := cartBase B g t
      refine (cancel_mono ((A k).map ((trans F g).map α ≫ β) ≫ (e k).hom.app r)).1 ?_
      have h1 : ((θ i j f).app (B.G i s) ≫ (A j).map α) ≫ (e j).hom.app t =
        (e i).hom.app s ≫ M.map w₁ := hθ w₁
      have h2 : ((θ j k g).app (B.G j t) ≫ (A k).map β) ≫ (e k).hom.app r =
        (e j).hom.app t ≫ M.map w₂ := hθ w₂
      have h3 : ((θ i k (f ≫ g)).app (B.G i s) ≫ (A k).map
          ((F.mapComp f.toLoc g.toLoc).hom.toNatTrans.app (B.G i s) ≫ (trans F g).map α ≫ β)) ≫
            (e k).hom.app r = (e i).hom.app s ≫ M.map (w₁ ≫ w₂) := hθ (w₁ ≫ w₂)
      have h4 : (A j).map α ≫ (θ j k g).app (B.G j t) =
        (θ j k g).app ((trans F f).obj (B.G i s)) ≫ (A k).map ((trans F g).map α) :=
        (θ j k g).naturality α
      have h5 : ((θ i j f).app (B.G i s) ≫ (θ j k g).app ((trans F f).obj (B.G i s))) ≫
          (A k).map ((trans F g).map α ≫ β) ≫ (e k).hom.app r =
            (e i).hom.app s ≫ M.map (w₁ ≫ w₂) := by
        refine (congrArg (fun z => _ ≫ z ≫ _) ((A k).map_comp _ _)).trans ?_
        exact (comp_aux h1 h2 h4).trans (congrArg (_ ≫ ·) (M.map_comp _ _).symm)
      refine Eq.trans ?_ (h3.trans h5.symm)
      refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
      refine congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_))
      exact ((A k).map_comp _ _).symm
    exact NatTrans.congr_app ha x
  exact ⟨{ app := A
           iso := fun {i j} f x => (@asIso _ _ _ _ (θ i j f) (hi i j f)).app x
           naturality := fun {i j} f x y φ => (θ i j f).naturality φ
           iso_id := hid
           iso_comp := hcomp }, fun k => Iso.refl _, fun i j f x =>
    (Category.comp_id _).trans (Category.id_comp _).symm⟩

end Extend

/-! ## The 2-cocones are the structures of a kind -/

variable (hT : ∀ {i j : K} (f : i ⟶ j), IsInverseImage _ _ (trans F f)) (hE : IsGiraudTopos E)

lemma isInverseImage_of_iso {A₁ A₂ : Type*} [Category* A₁] [Category* A₂] {G H : A₁ ⥤ A₂}
    (e : G ≅ H) (h : IsInverseImage _ _ G) : IsInverseImage _ _ H := by
  have := h.1
  have := h.2
  exact ⟨preservesFiniteLimits_of_natIso e, Functor.isLeftAdjoint_of_iso e⟩

/-- The components of an isomorphism of 2-cocones. -/
def appIso {c d : TwoCocone F E} (ψ : c ≅ d) (k : K) : c.app k ≅ d.app k where
  hom := ψ.hom.app k
  inv := ψ.inv.app k
  hom_inv_id := congrArg (fun z : TwoCocone.Hom _ _ => z.app k) ψ.hom_inv_id
  inv_hom_id := congrArg (fun z : TwoCocone.Hom _ _ => z.app k) ψ.inv_hom_id

instance : ObjectProperty.IsClosedUnderIsomorphisms
    fun c : TwoCocone F E => ∀ k, IsInverseImage _ _ (c.app k) where
  of_iso ψ h k := isInverseImage_of_iso (appIso ψ k) (h k)

include hT hE in
lemma restrictBase_essSurj : (restrictBase B hF E).EssSurj := by
  refine ⟨fun M => ?_⟩
  choose A hA e using fun k => exists_inverseImage B hF hE _ (M.property.1 k)
  let e k := (e k).some
  obtain ⟨θ, hθ, hi⟩ := exists_compat B hF e hT hE hA M.property.2
  obtain ⟨c, a, ha⟩ := exists_twoCocone B hF e hT hE hA hθ hi
  obtain ⟨G, ⟨ψ⟩⟩ := Functor.EssSurj.mem_essImage (F := toTwoCocone F E) c
  let p (k : K) : fib F k ⋙ G.obj ≅ A k := appIso ψ k ≪≫ a k
  have hp {i j : K} (f : i ⟶ j) (x : F.obj ⟨i⟩) : G.obj.map (cart f x) ≫ (p j).hom.app _ =
      (p i).hom.app x ≫ (θ i j f).app x := by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (ψ.hom.comm f x).symm).trans ?_)
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (ha i j f x)).trans
      (Category.assoc _ _ _).symm)
  have hG : IsTopCocone F E G.obj := ⟨fun k => isInverseImage_of_iso (p k).symm (hA k), G.property⟩
  refine ⟨⟨G.obj, hG⟩, ⟨ObjectProperty.isoMk _ (NatIso.ofComponents
    (fun X => (p X.fst).app (B.G X.fst X.snd) ≪≫ (e X.fst).app X.snd) fun {X Y} w => ?_)⟩⟩
  have h1 : G.obj.map w.hom = G.obj.map (cart w.hom.base (B.G X.fst X.snd)) ≫
      G.obj.map ((fib F Y.fst).map w.hom.fiber) :=
    (congrArg G.obj.map (cart_fib w.hom).symm).trans (G.obj.map_comp _ _)
  have h2 : G.obj.map ((fib F Y.fst).map w.hom.fiber) ≫ (p Y.fst).hom.app (B.G Y.fst Y.snd) =
      (p Y.fst).hom.app _ ≫ (A Y.fst).map w.hom.fiber := (p Y.fst).hom.naturality w.hom.fiber
  have h3 := hp w.hom.base (B.G X.fst X.snd)
  have h4 := hθ w
  refine (congrArg (· ≫ _) h1).trans ?_
  exact ess_aux h3 h2 h4

include hT hE in
/-- The 2-cocones of inverse images under `F` with vertex `E` correspond to the realisations of the
base, hence to the structures of the kind `B.sketch` in `E`. -/
theorem restrictBase_isEquivalence : (restrictBase B hF E).IsEquivalence where
  faithful := restrictBase_faithful B hF hE
  full := restrictBase_full B hF hT hE
  essSurj := restrictBase_essSurj B hF hT hE

variable (F E) in
/-- The functors `∫ F ⥤ E` of `IsTopCocone` are the 2-cocones under `F` with vertex `E`, in the
sense of `TwoCocone`, whose components are inverse images. -/
noncomputable def topCoconeEquiv : (IsTopCocone F E).FullSubcategory ≌
    ObjectProperty.FullSubcategory fun c : TwoCocone F E => ∀ k, IsInverseImage _ _ (c.app k) := by
  let P : ObjectProperty ((cocartesian F).FunctorsInverting E) := fun G =>
    ∀ k, IsInverseImage _ _ (fib F k ⋙ G.obj)
  let a : (IsTopCocone F E).FullSubcategory ≌ P.FullSubcategory :=
    { functor := ObjectProperty.lift _ (ObjectProperty.lift _ (ObjectProperty.ι _)
        fun H => H.property.2) fun H => H.property.1
      inverse := ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ ObjectProperty.ι _)
        fun H => ⟨H.property, H.obj.property⟩
      unitIso := Iso.refl _
      counitIso := Iso.refl _ }
  exact a.trans ((functorsInvertingEquiv F E).congrFullSubcategory rfl)

/-! ## The 2-colimit -/

/-- The composite of a 2-cocone of inverse images with an inverse image. -/
def IsTopCocone.compose {X : Type*} [Category.{v} X] {ξ : Pseudofunctor.Grothendieck F ⥤ X}
    (hξ : IsTopCocone F X ξ) (E : Type w) [Category.{v} E] :
    InvIm X E ⥤ (IsTopCocone F E).FullSubcategory :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ (Functor.whiskeringLeft _ _ _).obj ξ) fun G =>
    ⟨fun k => (isInverseImage_comp (hξ.1 k) G.property :
        IsInverseImage _ _ ((fib F k ⋙ ξ) ⋙ G.obj)), fun _ _ u hu => by
      have := hξ.2 u hu
      exact inferInstanceAs (IsIso (G.obj.map (ξ.map u)))⟩

/-- ORG14LNb5gE-5022 (1:23:42) [prop] Let `F` be a small diagram of topoi and inverse image functors
(a pseudofunctor out of a small category `K`, not necessarily filtered). There are a topos `X` and a
2-cocone `ξ` of inverse images `F(k) ⥤ X` such that, for every topos `E`, the composition with `ξ`
is an equivalence from the category of the inverse images `X ⥤ E` to the category of the 2-cocones
of inverse images under `F` with vertex `E`: `X` is the 2-colimit of `F` for the inverse images,
that is, the 2-limit of the topoi `F(k)` for the morphisms of topoi. -/
@[buffalo "ORG14LNb5gE-5022"]
theorem exists_topos_twoColimit (hF : ∀ k, IsGiraudTopos (F.obj ⟨k⟩))
    (hT : ∀ {i j : K} (f : i ⟶ j), IsInverseImage _ _ (F.map f.toLoc).toFunctor) :
    ∃ (X : Type (v + 1)) (_ : Category.{v} X) (_ : IsGiraudTopos X)
      (ξ : Pseudofunctor.Grothendieck F ⥤ X) (hξ : IsTopCocone F X ξ),
      ∀ (E : Type w) [Category.{v} E], IsGiraudTopos E → (hξ.compose E).IsEquivalence := by
  obtain ⟨B⟩ := nonempty_smallBase F hF
  let S := B.sketch hF
  have hX : IsGiraudTopos S.Classifying := sheaf_isGiraudTopos _
  have h1 : (restrictBase B hF S.Classifying).IsEquivalence :=
    restrictBase_isEquivalence B hF hT hX
  let U : (B.IsRealisation hF (E := S.Classifying)).FullSubcategory :=
    ⟨S.universalModel, (B.sketch_isModel_iff hF hX _).1 S.universalModel_isModel⟩
  obtain ⟨ξ, ⟨a⟩⟩ := Functor.EssSurj.mem_essImage (F := restrictBase B hF S.Classifying) U
  refine ⟨S.Classifying, inferInstance, hX, ξ.obj, ξ.property, fun E _ hE => ?_⟩
  have h2 : (restrictBase B hF E).IsEquivalence := restrictBase_isEquivalence B hF hT hE
  let q : InvIm S.Classifying E ≌ (B.IsRealisation hF (E := E)).FullSubcategory :=
    (S.classified hE).trans (ObjectProperty.fullSubcategoryCongr
      (funext fun M => propext (B.sketch_isModel_iff hF hE M)))
  let b : B.totalIncl ⋙ ξ.obj ≅ S.universalModel := (ObjectProperty.ι _).mapIso a
  let r : ξ.property.compose E ⋙ restrictBase B hF E ≅ q.functor :=
    NatIso.ofComponents (fun G => ObjectProperty.isoMk _
      ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight b G.obj)) fun {G G'} α => by
        ext c
        refine (congrArg (_ ≫ ·) (Category.id_comp _)).trans (Eq.trans ?_
          (congrArg (· ≫ _) (Category.id_comp _)).symm)
        exact (α.hom.naturality (b.hom.app c)).symm
  have h3 : (ξ.property.compose E ⋙ restrictBase B hF E).IsEquivalence :=
    Functor.isEquivalence_of_iso r.symm
  exact Functor.isEquivalence_of_comp_right _ (restrictBase B hF E)

end Buffalo.Topos.TwoColim
