/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Literature.PursuingStacks.Expansions

/-!
# Relative `J`-cellular maps of models, for a basic localizer

Let `C` be a globular theory with a cellular presentation and `W` a basic localizer.

* `presheafWeq_sequence`: the union of a sequence of injective maps of presheaves whose composites
  are weak equivalences is one;
* `exists_expansion`: a pushout of a coproduct of inclusions of sources `D_n ⟶ D_{n+1}` is an
  `Expansion`;
* `presheafWeq_of_sourceMaps`: for a relative `J`-cellular map `X ⟶ Y` of models, the functor
  `C/X ⥤ C/Y` is in `W`. In hexagon:2612.06611 this is drawn from Theorem 4.3 (c), with classifying
  spaces; the proof here is ours, and `X` is any model;
* `exists_sourceFactorization`: the small object argument for the inclusions of sources.
-/

@[expose] public section

namespace Literature.PursuingStacks

open CategoryTheory CategoryTheory.Limits Opposite LeanPool.HomotopyTheoryOfCategories

variable {W : MorphismProperty Cat.{0, 0}}

/-! ## Unions of sequences of presheaves -/

section Sequence

variable {A : Type} [SmallCategory A]

/-- **Union of a sequence** of injective maps of presheaves in `W_Â`. -/
theorem presheafWeq_sequence (hW : IsBasicLocalizer W) (F : ℕ ⥤ Aᵒᵖ ⥤ Type) (Z : Aᵒᵖ ⥤ Type)
    (c : ∀ n, F.obj n ⟶ Z) (hc : ∀ {m n : ℕ} (h : m ⟶ n), F.map h ≫ c n = c m)
    (hinj : ∀ n a, Function.Injective ((c n).app a))
    (hsurj : ∀ a (z : Z.obj a), ∃ n x, (c n).app a x = z)
    (H : ∀ n, presheafWeq A W (F.map (homOfLE (Nat.zero_le n)))) : presheafWeq A W (c 0) := by
  classical
  have hle : ∀ {m n : ℕ}, m ≤ n → imageProp (c m) ≤ imageProp (c n) := by
    rintro m n h t ⟨x, hx⟩
    refine ⟨(F.map (homOfLE h)).app _ x, ?_⟩
    exact (congrArg (fun f : F.obj m ⟶ Z ↦ f.app _ x) (hc (homOfLE h))).trans hx
  have hex : ∀ t : CostructuredArrow yoneda Z, ∃ n, imageProp (c n) t := fun t ↦ hsurj _ _
  let rk : ∀ t, (⊤ : ObjectProperty (CostructuredArrow yoneda Z)) t → ℕ :=
    fun t _ ↦ Nat.find (hex t)
  have hS : ∀ n t, imageProp (c n) t ↔
      ∃ h : (⊤ : ObjectProperty (CostructuredArrow yoneda Z)) t, rk t h ≤ n := fun n t ↦
    ⟨fun h ↦ ⟨trivial, Nat.find_min' _ h⟩, fun ⟨_, h⟩ ↦ hle h _ (Nat.find_spec (hex t))⟩
  have hE : ∀ n, W (imageLift (c n)).toCatHom := fun n ↦ by
    have := imageLift_isEquivalence (c n) (hinj n)
    exact mem_of_isLeftAdjoint hW _
  have step : ∀ n, W (ObjectProperty.ιOfLE
      (steps_mono hS (bot_le (a := n)))).toCatHom := by
    intro n
    let α : CostructuredArrow.map (F.map (homOfLE (Nat.zero_le n))) ⋙ imageLift (c n) ⟶
        imageLift (c 0) ⋙ ObjectProperty.ιOfLE (hle (Nat.zero_le n)) :=
      { app := fun t ↦ ObjectProperty.homMk (CostructuredArrow.homMk (𝟙 _) (by
          refine (congrArg (· ≫ _) (yoneda.map_id _)).trans ((Category.id_comp _).trans ?_)
          exact (congrArg (t.hom ≫ ·) (hc (homOfLE (Nat.zero_le n)))).symm.trans
            (Category.assoc _ _ _).symm))
        naturality := fun s t f ↦ by
          ext
          exact (Category.comp_id _).trans (Category.id_comp _).symm }
    have h := (mem_iff_of_natTrans hW α).1 (hW.comp_mem _ (imageLift (c n)).toCatHom (H n) (hE n))
    exact hW.of_precomp (imageLift (c 0)).toCatHom _ (hE 0) h
  have hU := mem_union hS hW (fun {s t} _ _ f ↦ Nat.find_min' _
    (imageProp_hom _ f (Nat.find_spec (hex t)))) step le_top
  have : (⊤ : ObjectProperty (CostructuredArrow yoneda Z)).ι.IsEquivalence :=
    { essSurj := ⟨fun a ↦ ⟨⟨a, trivial⟩, ⟨Iso.refl _⟩⟩⟩ }
  exact hW.comp_mem (imageLift (c 0)).toCatHom _ (hE 0)
    (hW.comp_mem _ (⊤ : ObjectProperty (CostructuredArrow yoneda Z)).ι.toCatHom hU
      (mem_of_isLeftAdjoint hW _))

end Sequence

namespace Coherators

open OAI.Grothendieck

variable {C : GlobularTheory.{0}}

/-! ## Pushouts of coproducts of the inclusions of sources -/

section Pushouts

variable (C) in
/-- The inclusions of the sources of the disks. -/
noncomputable def sourceMaps : MorphismProperty C.Model :=
  MorphismProperty.ofHoms (GlobularTheory.Model.J C)

/-- The cell given by a map from a disk. -/
noncomputable def cellMap {X : C.Model} {n : ℕ} (u : GlobularTheory.Model.disk C n ⟶ X) :
    Diag X (Shape.globe n) := GlobularTheory.Model.cellEquiv X n u

/-- The map from a disk given by a cell. -/
noncomputable def ofCell {X : C.Model} {n : ℕ} (x : Diag X (Shape.globe n)) :
    GlobularTheory.Model.disk C n ⟶ X := (GlobularTheory.Model.cellEquiv X n).symm x

theorem ofCell_cellMap {X : C.Model} {n : ℕ} (u : GlobularTheory.Model.disk C n ⟶ X) :
    ofCell (cellMap u) = u := Equiv.symm_apply_apply _ _

theorem cellMap_ofCell {X : C.Model} {n : ℕ} (x : Diag X (Shape.globe n)) :
    cellMap (ofCell x) = x := Equiv.apply_symm_apply _ _

theorem ap_cellMap {X Y : C.Model} {n : ℕ} (u : GlobularTheory.Model.disk C n ⟶ X) (f : X ⟶ Y) :
    ap f (cellMap u) = cellMap (u ≫ f) := rfl

theorem source_cellMap {X : C.Model} {n : ℕ} (u : GlobularTheory.Model.disk C (n + 1) ⟶ X) :
    X.eval (C.base (Shape.source n)) (cellMap u) = cellMap (GlobularTheory.Model.J C n ≫ u) :=
  (GlobularTheory.Model.cellEquiv_J n u).symm

theorem ofCell_comp {X Y : C.Model} {n : ℕ} (x : Diag X (Shape.globe n)) (f : X ⟶ Y) :
    ofCell x ≫ f = ofCell (ap f x) := by
  rw [← cellMap_ofCell x, ap_cellMap, ofCell_cellMap, ofCell_cellMap]

theorem J_ofCell {X : C.Model} {n : ℕ} (x : Diag X (Shape.globe (n + 1))) :
    GlobularTheory.Model.J C n ≫ ofCell x = ofCell (X.eval (C.base (Shape.source n)) x) := by
  rw [← cellMap_ofCell x, source_cellMap, ofCell_cellMap, ofCell_cellMap]

/-- A pushout of a coproduct of inclusions of sources is an expansion. -/
theorem exists_expansion {Y X : C.Model} {i : Y ⟶ X}
    (hi : (MorphismProperty.coproducts.{0} (sourceMaps C)).pushouts i) :
    Nonempty (Expansion i) := by
  obtain ⟨A, B, p, a, b, hp, sq⟩ := hi
  rw [MorphismProperty.coproducts_iff] at hp
  obtain ⟨I, hp⟩ := hp
  obtain ⟨F, G, c₁, c₂, h₁, h₂, f, hf⟩ := hp
  have hf' : ∀ k : I, ∃ (n : ℕ) (e : F.obj ⟨k⟩ ≅ GlobularTheory.Model.disk C n)
      (e' : G.obj ⟨k⟩ ≅ GlobularTheory.Model.disk C (n + 1)),
      f.app ⟨k⟩ ≫ e'.hom = e.hom ≫ GlobularTheory.Model.J C n := by
    intro k
    obtain ⟨n, hn⟩ := (MorphismProperty.ofHoms_iff _ _).1 (hf ⟨k⟩)
    let e := eqToIso hn
    exact ⟨n, Arrow.leftFunc.mapIso e, Arrow.rightFunc.mapIso e, e.hom.w.symm⟩
  choose n e e' he using hf'
  have hp : ∀ j, c₁.ι.app j ≫ h₁.desc (Cocone.mk _ (f ≫ c₂.ι)) = f.app j ≫ c₂.ι.app j :=
    fun j ↦ h₁.fac _ j
  generalize h₁.desc (Cocone.mk _ (f ≫ c₂.ι)) = p at sq hp
  refine ⟨
    { ι := I
      dim := n
      base := fun k ↦ cellMap ((e k).inv ≫ c₁.ι.app ⟨k⟩ ≫ a)
      cell := fun k ↦ cellMap ((e' k).inv ≫ c₂.ι.app ⟨k⟩ ≫ b)
      source := fun k ↦ ?_
      desc := fun {Z} g d hd ↦ ?_
      hom_ext := fun {Z} g g' h h' ↦ ?_ }⟩
  · have h : GlobularTheory.Model.J C (n k) ≫ (e' k).inv = (e k).inv ≫ f.app ⟨k⟩ := by
      rw [Iso.comp_inv_eq, Category.assoc, he, Iso.inv_hom_id_assoc]
    rw [source_cellMap, ap_cellMap, reassoc_of% h, ← reassoc_of% (hp ⟨k⟩), Category.assoc,
      Category.assoc, sq.w]
  · let m : c₂.pt ⟶ Z := h₂.desc (Cocone.mk Z (Discrete.natTrans fun k ↦
      (e' k.as).hom ≫ ofCell (d k.as)))
    have hm : ∀ k : I, c₂.ι.app ⟨k⟩ ≫ m = (e' k).hom ≫ ofCell (d k) := fun k ↦ h₂.fac _ ⟨k⟩
    have w : a ≫ g = p ≫ m := by
      refine h₁.hom_ext fun ⟨k⟩ ↦ ?_
      rw [← Category.assoc _ p, hp, Category.assoc, hm, reassoc_of% (he k), J_ofCell, hd,
        ap_cellMap, ofCell_cellMap]
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
    refine ⟨sq.desc g m w, sq.inl_desc _ _ _, fun k ↦ ?_⟩
    rw [ap_cellMap, Category.assoc, Category.assoc, sq.inr_desc, hm, Iso.inv_hom_id_assoc,
      cellMap_ofCell]
  · refine sq.hom_ext h (h₂.hom_ext fun ⟨k⟩ ↦ ?_)
    have h := congrArg ofCell (h' k)
    rw [ap_cellMap, ap_cellMap, ofCell_cellMap, ofCell_cellMap, Category.assoc, Category.assoc,
      Category.assoc, Category.assoc, Iso.cancel_iso_inv_left] at h
    exact h

end Pushouts

/-! ## The trivial cofibrations -/

section Cofibrations

attribute [local instance] Cardinal.fact_isRegular_aleph0 Cardinal.orderBotAleph0OrdToType

/-- The presheaf functor preserves filtered colimits. -/
theorem preservesFilteredColimits (C : GlobularTheory.{0}) :
    PreservesFilteredColimitsOfSize.{0, 0} (GlobularTheory.Model.presheafFunctor C) :=
  Functor.IsFinitelyAccessible_iff_preservesFilteredColimitsOfSize.mp inferInstance

variable (C) in
/-- The small object argument applies to the inclusions of sources. -/
instance sourceMaps_smallObject :
    (sourceMaps C).IsCardinalForSmallObjectArgument Cardinal.aleph0.{0} where
  isSmall := by unfold sourceMaps; infer_instance
  preservesColimit := by
    rintro _ _ _ _ _ ⟨i⟩ g hg
    have := GlobularTheory.Model.disk_finitelyPresentable C i
    infer_instance

/-- **Relative `J`-cellular maps** (sequences of pushouts of coproducts of the inclusions of
sources) are weak equivalences of presheaves, for every basic localizer. -/
theorem presheafWeq_of_sourceMaps (hW : IsBasicLocalizer W) (P : C.CellularPresentation)
    {X' Y' : C.Model} (g : X' ⟶ Y') (hg : ((MorphismProperty.coproducts.{0}
      (sourceMaps C)).pushouts).transfiniteCompositionsOfShape ℕ g) :
    presheafWeq C.Obj W (show X'.presheaf ⟶ Y'.presheaf from g) := by
  obtain ⟨t⟩ := hg
  have := hW.containsIdentities
  have := hW.twoOutOfThree
  have : (presheafWeq C.Obj W).ContainsIdentities :=
    inferInstanceAs (W.inverseImage (iAFunctor C.Obj)).ContainsIdentities
  have : (presheafWeq C.Obj W).HasTwoOutOfThreeProperty :=
    inferInstanceAs (W.inverseImage (iAFunctor C.Obj)).HasTwoOutOfThreeProperty
  have hK : ∀ n, Nonempty (Expansion (t.F.map (homOfLE (Order.le_succ n)))) := fun n ↦
    exists_expansion (t.map_mem n (not_isMax n))
  have hstep : ∀ n, presheafWeq C.Obj W (show (t.F.obj 0).presheaf ⟶ (t.F.obj n).presheaf from
      t.F.map (homOfLE (Nat.zero_le n))) ∧ ∀ (m : ℕ) (S : Shape), Function.Injective
        (ap (t.F.map (homOfLE (Nat.le_add_right m n))) (S := S)) := by
    intro n
    induction n with
    | zero =>
      refine ⟨?_, fun m S y z h ↦ ?_⟩
      · have e : t.F.map (homOfLE (Nat.zero_le 0)) = 𝟙 _ := t.F.map_id 0
        rw [e]
        exact (presheafWeq C.Obj W).id_mem (t.F.obj 0).presheaf
      · have e : t.F.map (homOfLE (Nat.le_add_right m 0)) = 𝟙 _ := t.F.map_id m
        rw [e] at h
        exact h
    | succ n ih =>
      refine ⟨?_, fun m S ↦ ?_⟩
      · have e : t.F.map (homOfLE (Nat.zero_le (n + 1))) =
            t.F.map (homOfLE (Nat.zero_le n)) ≫ t.F.map (homOfLE (Order.le_succ n)) :=
          t.F.map_comp _ _
        rw [e]
        exact (presheafWeq C.Obj W).comp_mem _ _ ih.1 ((hK n).some.presheafWeq hW P)
      · have e : t.F.map (homOfLE (Nat.le_add_right m (n + 1))) =
            t.F.map (homOfLE (Nat.le_add_right m n)) ≫ t.F.map (homOfLE (Order.le_succ (m + n))) :=
          t.F.map_comp _ _
        rw [e]
        exact ((hK (m + n)).some.ap_injective P).comp (ih.2 m S)
  have := preservesFilteredColimits C
  have hcolim := isColimitOfPreserves (GlobularTheory.Model.presheafFunctor C) t.isColimit
  have hev : ∀ a, IsColimit (((evaluation C.Objᵒᵖ Type).obj a).mapCocone
      ((GlobularTheory.Model.presheafFunctor C).mapCocone (Cocone.mk _ t.incl))) := fun a ↦
    isColimitOfPreserves _ hcolim
  have hseq := presheafWeq_sequence hW (t.F ⋙ GlobularTheory.Model.presheafFunctor C) Y'.presheaf
    (fun n ↦ t.incl.app n) (fun h ↦ (t.incl.naturality h).trans (Category.comp_id _)) ?_ ?_
    fun n ↦ (hstep n).1
  · have e : g = t.isoBot.inv ≫ t.incl.app ⊥ := t.fac.symm
    rw [e]
    refine (presheafWeq C.Obj W).comp_mem _ _ ?_ hseq
    let G := GlobularTheory.Model.presheafFunctor C ⋙ iAFunctor C.Obj
    refine hW.retract (G.map t.isoBot.hom) (G.map t.isoBot.inv) ?_ ?_
    · rw [← G.map_comp, Iso.hom_inv_id, G.map_id]
    · rw [← G.map_comp, Iso.inv_hom_id, G.map_id]
      exact W.id_mem _
  · intro n a x y h
    obtain ⟨m, k, hk⟩ := (Types.FilteredColimit.isColimit_eq_iff' (hev a) x y).1 h
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le (leOfHom k)
    exact (hstep l).2 n a.unop.shape hk
  · intro a z
    exact Types.jointly_surjective_of_isColimit (hev a) z

/-- Factorization of a map of models into a relative `J`-cellular map and a map with the lifting
property for the inclusions of sources. -/
theorem exists_sourceFactorization {X Y : C.Model} (f : X ⟶ Y) :
    ∃ (Z : C.Model) (i : X ⟶ Z) (p : Z ⟶ Y), i ≫ p = f ∧
      ((MorphismProperty.coproducts.{0} (sourceMaps C)).pushouts).transfiniteCompositionsOfShape
        ℕ i ∧ (sourceMaps C).rlp.llp i ∧ (sourceMaps C).rlp p := by
  let e : ℕ ≃o Cardinal.aleph0.{0}.ord.ToType :=
    ULift.orderIso.{0}.symm.trans
      (OrderIso.ofRelIsoLT (Nonempty.some (by simp [← Ordinal.type_eq])))
  refine ⟨_, SmallObject.ιObj (sourceMaps C) Cardinal.aleph0 f,
    SmallObject.πObj (sourceMaps C) Cardinal.aleph0 f, SmallObject.ιObj_πObj _ _ _, ?_,
    SmallObject.llp_rlp_ιObj _ _ _, SmallObject.rlp_πObj _ _ _⟩
  rw [MorphismProperty.transfiniteCompositionsOfShape_eq_of_orderIso _ e]
  exact SmallObject.transfiniteCompositionsOfShape_ιObj _ _ _

end Cofibrations

end Coherators

end Literature.PursuingStacks
