/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.FilteredLexColimit
public import Buffalo.CategoryTheory.ToposTwoColimitRestrict
public import Mathlib.CategoryTheory.Localization.CalculusOfFractions

/-!
# Buffalo, topos theory: the stages of a filtered 2-colimit

Over a filtered category `K`, the cocartesian arrows of the category `∫ F` attached to a
pseudofunctor `F` admit a calculus of fractions. So the category obtained from a small base of a
filtered diagram of topoi by inverting the cocartesian arrows has finite limits, which are computed
at the stages.

## Main results

* `exists_fill`, `fill_unique`: the factorisations through a cocartesian arrow;
* `isStage_loc`: the localised category is the filtered 2-colimit of the fibres of the base.

## References

* Alexander Grothendieck, *Topos theory*, course at SUNY Buffalo, 1973.
-/

@[expose] public section

universe v u w

open CategoryTheory Limits Bicategory

namespace Buffalo.Topos.TwoColim

open Buffalo.Topos.Part02 Buffalo.Topos.Exactness Buffalo.Topos.Classify Buffalo.Bicat

variable {K : Type v} [SmallCategory K] {F : LocallyDiscrete K ⥤ᵖ Cat.{v, u}}

/-! ## The factorisations through a cocartesian arrow -/

section Fill

lemma cart_fib_injective {i j : K} {f : i ⟶ j} {x : F.obj ⟨i⟩} {y : F.obj ⟨j⟩}
    {v w : (trans F f).obj x ⟶ y}
    (h : cart f x ≫ (fib F j).map v = cart f x ≫ (fib F j).map w) : v = w := by
  let u (v : (trans F f).obj x ⟶ y) : (⟨i, x⟩ : Pseudofunctor.Grothendieck F) ⟶ ⟨j, y⟩ := ⟨f, v⟩
  have h1 : u v = u w := (cart_fib (u v)).symm.trans (h.trans (cart_fib (u w)))
  exact eq_of_heq (Pseudofunctor.Grothendieck.Hom.mk.inj h1).2

lemma mapComp_hom_inv {i j k : K} (f : i ⟶ j) (g : j ⟶ k) (x : F.obj ⟨i⟩) :
    (F.mapComp f.toLoc g.toLoc).hom.toNatTrans.app x ≫
      (F.mapComp f.toLoc g.toLoc).inv.toNatTrans.app x = 𝟙 _ :=
  NatTrans.congr_app (congrArg (fun z => z.toNatTrans) (F.mapComp f.toLoc g.toLoc).hom_inv_id) x

lemma mapComp_inv_hom {i j k : K} (f : i ⟶ j) (g : j ⟶ k) (x : F.obj ⟨i⟩) :
    (F.mapComp f.toLoc g.toLoc).inv.toNatTrans.app x ≫
      (F.mapComp f.toLoc g.toLoc).hom.toNatTrans.app x = 𝟙 _ :=
  NatTrans.congr_app (congrArg (fun z => z.toNatTrans) (F.mapComp f.toLoc g.toLoc).inv_hom_id) x

/-- The composition of an arrow of `∫ F` with an arrow of given components. -/
lemma comp_mk {X Y Z : Pseudofunctor.Grothendieck F} (s : X ⟶ Y) (b : Y.base ⟶ Z.base)
    (w : (trans F b).obj Y.fiber ⟶ Z.fiber) :
    s ≫ (⟨b, w⟩ : Y ⟶ Z) = cart (s.base ≫ b) X.fiber ≫ (fib F Z.base).map
      ((F.mapComp s.base.toLoc b.toLoc).hom.toNatTrans.app X.fiber ≫
        (trans F b).map s.fiber ≫ w) :=
  (cart_fib (s ≫ (⟨b, w⟩ : Y ⟶ Z))).symm

/-- An arrow out of the source of a cocartesian arrow `s` factors through `s` as soon as its base
does, and with a given base. -/
lemma exists_fill {X Y Z : Pseudofunctor.Grothendieck F} (s : X ⟶ Y) (hs : cocartesian F s)
    (φ : X ⟶ Z) (b : Y.base ⟶ Z.base) (h : φ.base = s.base ≫ b) :
    ∃ ψ : Y ⟶ Z, ψ.base = b ∧ s ≫ ψ = φ := by
  obtain ⟨φb, φf⟩ := φ
  obtain rfl : φb = s.base ≫ b := h
  have : IsIso s.fiber := hs
  refine ⟨⟨b, (trans F b).map (inv s.fiber) ≫
    (F.mapComp s.base.toLoc b.toLoc).inv.toNatTrans.app X.fiber ≫ φf⟩, rfl, ?_⟩
  rw [comp_mk]
  refine Eq.trans (congrArg (fun z => cart (s.base ≫ b) X.fiber ≫ (fib F Z.base).map z) ?_)
    (cart_fib (⟨s.base ≫ b, φf⟩ : X ⟶ Z))
  have h1 : (trans F b).map s.fiber ≫ (trans F b).map (inv s.fiber) = 𝟙 _ := by
    rw [← Functor.map_comp, IsIso.hom_inv_id]
    exact (trans F b).map_id _
  rw [reassoc_of% h1]
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ φf) (mapComp_hom_inv s.base b X.fiber)).trans (Category.id_comp _))

/-- This factorisation is unique. -/
lemma fill_unique {X Y Z : Pseudofunctor.Grothendieck F} (s : X ⟶ Y) (hs : cocartesian F s)
    (ψ ψ' : Y ⟶ Z) (hb : ψ.base = ψ'.base) (h : s ≫ ψ = s ≫ ψ') : ψ = ψ' := by
  obtain ⟨b, w⟩ := ψ
  obtain ⟨b', w'⟩ := ψ'
  obtain rfl : b = b' := hb
  have : IsIso s.fiber := hs
  rw [comp_mk, comp_mk] at h
  have h1 := congrArg ((F.mapComp s.base.toLoc b.toLoc).inv.toNatTrans.app X.fiber ≫ ·)
    (cart_fib_injective h)
  have h2 (z : (trans F b).obj Y.fiber ⟶ Z.fiber) :
      (F.mapComp s.base.toLoc b.toLoc).inv.toNatTrans.app X.fiber ≫
        (F.mapComp s.base.toLoc b.toLoc).hom.toNatTrans.app X.fiber ≫
          (trans F b).map s.fiber ≫ z = (trans F b).map s.fiber ≫ z :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (mapComp_inv_hom s.base b X.fiber)).trans (Category.id_comp _))
  have h3 := (h2 w).symm.trans (h1.trans (h2 w'))
  exact congrArg (fun z => (⟨b, z⟩ : Y ⟶ Z)) ((cancel_epi _).1 h3)

lemma cocartesian_comp {X Y Z : Pseudofunctor.Grothendieck F} {s : X ⟶ Y} {t : Y ⟶ Z}
    (hs : cocartesian F s) (ht : cocartesian F t) : cocartesian F (s ≫ t) := by
  have : IsIso s.fiber := hs
  have : IsIso t.fiber := ht
  have : IsIso ((F.mapComp s.base.toLoc t.base.toLoc).hom.toNatTrans.app X.fiber) :=
    ⟨_, mapComp_hom_inv _ _ _, mapComp_inv_hom _ _ _⟩
  exact inferInstanceAs (IsIso ((F.mapComp s.base.toLoc t.base.toLoc).hom.toNatTrans.app X.fiber ≫
    (trans F t.base).map s.fiber ≫ t.fiber))

lemma cocartesian_id (X : Pseudofunctor.Grothendieck F) : cocartesian F (𝟙 X) :=
  ⟨(F.mapId ⟨X.base⟩).inv.toNatTrans.app X.fiber,
    NatTrans.congr_app (congrArg (fun z => z.toNatTrans) (F.mapId ⟨X.base⟩).hom_inv_id) X.fiber,
    NatTrans.congr_app (congrArg (fun z => z.toNatTrans) (F.mapId ⟨X.base⟩).inv_hom_id) X.fiber⟩

end Fill

/-! ## The calculus of fractions -/

variable (B : SmallBase F)

/-- The cocartesian arrows of the base. -/
def cocB : MorphismProperty B.Total := fun _ _ u => cocartesian F u.hom

instance : (cocB B).IsMultiplicative where
  id_mem _ := cocartesian_id _
  comp_mem _ _ hs ht := cocartesian_comp hs ht

instance [IsFiltered K] : (cocB B).HasLeftCalculusOfFractions where
  exists_leftFraction X Y φ := by
    obtain ⟨l, r, r', h⟩ := IsFiltered.span φ.s.hom.base φ.f.hom.base
    let c : (B.fibIncl Y.1).obj Y.2 ⟶ (B.fibIncl l).obj (B.tr r' Y.2) := cartBase B r' Y.2
    obtain ⟨ψ, -, hψ⟩ := exists_fill φ.s.hom φ.hs (φ.f.hom ≫ c.hom) r h.symm
    exact ⟨⟨InducedCategory.homMk ψ, c, cocartesian_cartBase B r' Y.2⟩,
      InducedCategory.hom_ext hψ.symm⟩
  ext X' X Y f₁ f₂ s hs h := by
    let c : (B.fibIncl Y.1).obj Y.2 ⟶ (B.fibIncl _).obj
      (B.tr (IsFiltered.coeqHom f₁.hom.base f₂.hom.base) Y.2) := cartBase B _ Y.2
    refine ⟨_, c, cocartesian_cartBase B _ Y.2, InducedCategory.hom_ext ?_⟩
    refine fill_unique s.hom hs _ _ (IsFiltered.coeq_condition _ _) ?_
    have h1 := congrArg (fun z => z.hom ≫ c.hom) h
    exact (Category.assoc _ _ _).symm.trans (h1.trans (Category.assoc _ _ _))

/-! ## The transition functors of the base -/

/-- The transition functors of the base. -/
def baseTrans (i j : K) (f : i ⟶ j) : B.Fib i ⥤ B.Fib j where
  obj s := B.tr f s
  map {s t} φ := InducedCategory.homMk
    ((B.trIso f s).hom ≫ (trans F f).map φ.hom ≫ (B.trIso f t).inv)
  map_id s := by
    ext1
    refine (congrArg (fun z => (B.trIso f s).hom ≫ z ≫ (B.trIso f s).inv)
      ((trans F f).map_id _)).trans ?_
    exact (congrArg (_ ≫ ·) (Category.id_comp _)).trans (B.trIso f s).hom_inv_id
  map_comp {s t r} φ ψ := by
    ext1
    refine (congrArg (fun z => (B.trIso f s).hom ≫ z ≫ (B.trIso f r).inv)
      ((trans F f).map_comp φ.hom ψ.hom)).trans ?_
    change _ = ((B.trIso f s).hom ≫ (trans F f).map φ.hom ≫ (B.trIso f t).inv) ≫
      (B.trIso f t).hom ≫ (trans F f).map ψ.hom ≫ (B.trIso f r).inv
    simp

/-- They are induced by those of `F`. -/
def baseTransIso {i j : K} (f : i ⟶ j) :
    baseTrans B i j f ⋙ B.incl j ≅ B.incl i ⋙ trans F f :=
  NatIso.ofComponents (fun s => B.trIso f s) fun {s t} φ => by
    change ((B.trIso f s).hom ≫ (trans F f).map φ.hom ≫ (B.trIso f t).inv) ≫
      (B.trIso f t).hom = (B.trIso f s).hom ≫ (trans F f).map φ.hom
    simp

lemma cartBase_naturality {i j : K} (f : i ⟶ j) {s t : B.Fib i} (φ : s ⟶ t) :
    (B.fibIncl i).map φ ≫ cartBase B f t =
      cartBase B f s ≫ (B.fibIncl j).map ((baseTrans B i j f).map φ) := by
  ext1
  change (fib F i).map φ.hom ≫ (cartBase B f t).hom = (cartBase B f s).hom ≫ (fib F j).map
    ((B.trIso f s).hom ≫ (trans F f).map φ.hom ≫ (B.trIso f t).inv)
  let m := (trans F f).map φ.hom ≫ (B.trIso f t).inv
  have h1 : (fib F i).map φ.hom ≫ (cartBase B f t).hom = cart f (B.G i s) ≫ (fib F j).map m := by
    refine (congrArg ((fib F i).map φ.hom ≫ ·) (cartBase_hom B f t)).trans ?_
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (fib_cart f φ.hom)).trans ?_)
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((fib F j).map_comp _ _).symm)
  refine h1.trans (Eq.symm ?_)
  refine (congrArg (· ≫ (fib F j).map ((B.trIso f s).hom ≫ m)) (cartBase_hom B f s)).trans ?_
  refine (Category.assoc _ _ _).trans (congrArg (cart f (B.G i s) ≫ ·) ?_)
  exact ((fib F j).map_comp _ _).symm.trans
    (congrArg (fib F j).map ((B.trIso f s).inv_hom_id_assoc m))

variable (hF : ∀ k, IsGiraudTopos (F.obj ⟨k⟩))

include hF in
lemma preservesFiniteLimits_incl (k : K) : PreservesFiniteLimits (B.incl k) :=
  have := (hF k).finiteLimits
  (restrict_lexCont (isGiraudTopos_iff.1 (hF k)) (B.generates k) _
    ⟨𝟭 _, ⟨inferInstance, inferInstance⟩⟩).1

variable (hT : ∀ {i j : K} (f : i ⟶ j), IsInverseImage _ _ (trans F f))

include hF hT in
lemma preservesFiniteLimits_baseTrans (i j : K) (f : i ⟶ j) :
    PreservesFiniteLimits (baseTrans B i j f) := by
  have := preservesFiniteLimits_incl B hF i
  have := preservesFiniteLimits_incl B hF j
  have := (hT f).1
  have h1 : PreservesFiniteLimits (B.incl i ⋙ trans F f) := comp_preservesFiniteLimits _ _
  have h2 : PreservesFiniteLimits (baseTrans B i j f ⋙ B.incl j) :=
    preservesFiniteLimits_of_natIso (baseTransIso B f).symm
  exact preservesFiniteLimits_of_reflects_of_preserves _ (B.incl j)

/-! ## The localised category -/

/-- The category obtained from the base by inverting the cocartesian arrows. -/
noncomputable abbrev Loc : Type v := (cocB B).Localization

/-- The functor from a fibre of the base to the localised category. -/
noncomputable abbrev toLoc (k : K) : B.Fib k ⥤ Loc B := B.fibIncl k ⋙ (cocB B).Q

/-- The compatibility with the transition functors. -/
noncomputable def toLocIso (i j : K) (f : i ⟶ j) :
    toLoc B i ≅ baseTrans B i j f ⋙ toLoc B j :=
  NatIso.ofComponents (fun s => Localization.isoOfHom (cocB B).Q (cocB B) (cartBase B f s)
    (cocartesian_cartBase B f s)) fun {s t} φ => by
      refine ((cocB B).Q.map_comp _ _).symm.trans ?_
      exact (congrArg (cocB B).Q.map (cartBase_naturality B f φ)).trans ((cocB B).Q.map_comp _ _)

/-- An arrow of the base is a cocartesian arrow followed by an arrow of a fibre. -/
lemma exists_fibre {i j : K} {a : B.S i} {b : B.S j}
    (u : (B.fibIncl i).obj a ⟶ (B.fibIncl j).obj b) (f : i ⟶ j) (h : u.hom.base = f) :
    ∃ v : (baseTrans B i j f).obj a ⟶ (b : B.Fib j),
      u = cartBase B f a ≫ (B.fibIncl j).map v ∧ (cocartesian F u.hom → IsIso v) := by
  subst h
  let w : (trans F u.hom.base).obj (B.G i a) ⟶ B.G j b := u.hom.fiber
  let v : (baseTrans B i j u.hom.base).obj a ⟶ (b : B.Fib j) :=
    InducedCategory.homMk ((B.trIso u.hom.base a).hom ≫ w)
  refine ⟨v, ?_, fun h => ?_⟩
  · ext1
    refine (cart_fib u.hom).symm.trans (Eq.symm ?_)
    refine (congrArg (· ≫ (fib F j).map ((B.trIso u.hom.base a).hom ≫ w))
      (cartBase_hom B u.hom.base a)).trans ?_
    refine (Category.assoc _ _ _).trans (congrArg (cart u.hom.base (B.G i a) ≫ ·) ?_)
    exact ((fib F j).map_comp _ _).symm.trans
      (congrArg (fib F j).map ((B.trIso u.hom.base a).inv_hom_id_assoc w))
  · have h1 : IsIso ((B.incl j).map v) := IsIso.comp_isIso' (Iso.isIso_hom _) h
    exact isIso_of_reflects_iso v (B.incl j)

lemma fibIncl_cancel {i j : K} {a : B.S i} {b : B.S j} {f : i ⟶ j}
    {v w : (baseTrans B i j f).obj a ⟶ (b : B.Fib j)}
    (h : cartBase B f a ≫ (B.fibIncl j).map v = cartBase B f a ≫ (B.fibIncl j).map w) : v = w := by
  have h1 := fill_unique (cartBase B f a).hom (cocartesian_cartBase B f a)
    ((B.fibIncl j).map v).hom ((B.fibIncl j).map w).hom rfl (congrArg (fun z => z.hom) h)
  have h2 : cart (𝟙 j) (B.G j (B.tr f a)) ≫ (fib F j).map
      ((F.mapId ⟨j⟩).hom.toNatTrans.app _ ≫ v.hom) = cart (𝟙 j) (B.G j (B.tr f a)) ≫ (fib F j).map
      ((F.mapId ⟨j⟩).hom.toNatTrans.app _ ≫ w.hom) :=
    (cart_fib ((B.fibIncl j).map v).hom).trans
      (h1.trans (cart_fib ((B.fibIncl j).map w).hom).symm)
  have h3 := cart_fib_injective h2
  let m : (trans F (𝟙 j)).obj (B.G j (B.tr f a)) ⟶ B.G j (B.tr f a) :=
    (F.mapId ⟨j⟩).hom.toNatTrans.app _
  have : IsIso m := cocartesian_id (⟨j, B.G j (B.tr f a)⟩ : Pseudofunctor.Grothendieck F)
  exact InducedCategory.hom_ext ((cancel_epi m).1 h3)

/-- The category obtained from the base of a filtered diagram of topoi by inverting the cocartesian
arrows is the filtered 2-colimit of the fibres. -/
theorem isStage_loc [IsFiltered K] : IsStage (baseTrans B) (toLoc B) (toLocIso B) where
  obj c k := by
    obtain ⟨⟨i, a⟩, ⟨e⟩⟩ := (Localization.essSurj (cocB B).Q (cocB B)).mem_essImage c
    exact ⟨IsFiltered.max k i, IsFiltered.leftToMax _ _, B.tr (IsFiltered.rightToMax k i) a,
      ⟨e.symm ≪≫ (toLocIso B i _ (IsFiltered.rightToMax k i)).app a⟩⟩
  hom {k x y} h := by
    obtain ⟨φ, hφ⟩ := Localization.exists_leftFraction (cocB B).Q (cocB B) h
    obtain @⟨⟨l, c⟩, f, s, hs⟩ := φ
    let e := IsFiltered.coeqHom f.hom.base s.hom.base
    let g := f.hom.base ≫ e
    obtain ⟨v, hv, -⟩ := exists_fibre B (f ≫ cartBase B e c) g rfl
    obtain ⟨w, hw, hw'⟩ := exists_fibre B (s ≫ cartBase B e c) g
      (IsFiltered.coeq_condition _ _).symm
    have : IsIso w := hw' (cocartesian_comp hs (cocartesian_cartBase B e c))
    refine ⟨_, g, v ≫ inv w, ?_⟩
    have h1 : h ≫ (cocB B).Q.map s = (cocB B).Q.map f := by
      rw [hφ]
      exact MorphismProperty.LeftFraction.map_comp_map_s _ _ _
    let Q := (cocB B).Q
    have h2 := (Q.map_comp _ _).symm.trans ((congrArg Q.map hv).trans (Q.map_comp _ _))
    have h3 := (Q.map_comp _ _).symm.trans ((congrArg Q.map hw).trans (Q.map_comp _ _))
    let c₁ := Q.map (cartBase B g x)
    let c₂ := Q.map (cartBase B g y)
    let v' := (toLoc B _).map v
    let w' := (toLoc B _).map w
    change h ≫ c₂ = c₁ ≫ (toLoc B _).map (v ≫ inv w)
    have h4 : c₁ ≫ v' = h ≫ c₂ ≫ w' := by
      refine h2.symm.trans ((congrArg (· ≫ _) h1.symm).trans ?_)
      exact (Category.assoc _ _ _).trans (congrArg (h ≫ ·) h3)
    have h5 : (toLoc B _).map (v ≫ inv w) ≫ w' = v' := by
      rw [← Functor.map_comp, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    refine (cancel_mono w').1 ?_
    exact (Category.assoc _ _ _).trans (h4.symm.trans ((congrArg (c₁ ≫ ·) h5).symm.trans
      (Category.assoc _ _ _).symm))
  eq {k x y} v w h := by
    obtain ⟨⟨j, c⟩, s, hs, h1⟩ := (MorphismProperty.map_eq_iff_postcomp (cocB B).Q (cocB B) _ _).1 h
    obtain ⟨r, hr, hr'⟩ := exists_fibre B s s.hom.base rfl
    have : IsIso r := hr' hs
    refine ⟨j, s.hom.base, (cancel_mono r).1 (fibIncl_cancel B ?_)⟩
    have h2 (q : x ⟶ y) : (B.fibIncl k).map q ≫ s = cartBase B s.hom.base x ≫
        (B.fibIncl j).map ((baseTrans B k j s.hom.base).map q ≫ r) := by
      refine (congrArg ((B.fibIncl k).map q ≫ ·) hr).trans ?_
      refine (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) (cartBase_naturality B s.hom.base q)).trans ?_)
      exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((B.fibIncl j).map_comp _ _).symm)
    exact (h2 v).symm.trans (h1.trans (h2 w))

end Buffalo.Topos.TwoColim
