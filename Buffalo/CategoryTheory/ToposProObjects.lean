/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.ToposClassifiedPoints
public import Buffalo.CategoryTheory.ToposObjectSubtopoi
public import Mathlib.CategoryTheory.Limits.Indization.Category
public import Mathlib.CategoryTheory.ObjectProperty.Equivalence
public import Mathlib.Topology.Sheaves.Stalks
import Grothendieck.Attr

/-!
# Buffalo, topos theory: pro-objects and points

## Main results

* `isFlatFunctor_iff_isIndObject`: for a small category `C`, a functor `F : C ⥤ Set` extends to a
  fibre functor of `Ĉ` if and only if it is a filtered colimit of functors `Hom(c, -)`;
* `proEquivPoints`: the category of the points of `Ĉ` is equivalent to the category of the
  pro-objects of `C`;
* `stalkIsoHomPro`: the fibre functor at a point `y` of a space is represented by the pro-object of
  the open neighbourhoods of `y`.

## References

* Alexander Grothendieck, *Topos theory*, course at SUNY Buffalo, 1973.
-/

@[expose] public section

universe v

open CategoryTheory Limits Opposite TopologicalSpace

namespace Buffalo.Topos.Classify

open Buffalo.Topos.Part03 Buffalo.Topos.Exactness Buffalo.Topos.Part02

variable (C : Type v) [SmallCategory C]

/-- The category of the pro-objects of `C`: the opposite of the category of the ind-objects of the
opposite category. -/
abbrev ProCat (C : Type*) [Category* C] := (Ind Cᵒᵖ)ᵒᵖ

section Flat

variable {C}

/-- An element of the value at `P` of a functor commuting with colimits comes from a representable
presheaf. -/
lemma exists_yoneda_lift (G : (Cᵒᵖ ⥤ Type v) ⥤ Type v) [G.IsLeftAdjoint] (P : Cᵒᵖ ⥤ Type v)
    (z : G.obj P) : ∃ (d : C) (t : yoneda.obj d ⟶ P) (w : G.obj (yoneda.obj d)),
      G.map t w = z := by
  have : PreservesColimitsOfSize.{v, v} G :=
    (Adjunction.ofIsLeftAdjoint G).leftAdjoint_preservesColimits
  obtain ⟨j, w, hw⟩ := Types.jointly_surjective _
    (isColimitOfPreserves G (denseAtYoneda P)) z
  exact ⟨j.left, j.hom, w, hw⟩

variable (F : C ⥤ Type v)

/-- The functor `F` seen as a presheaf on the opposite category. -/
abbrev unopPresheaf : (Cᵒᵖ)ᵒᵖ ⥤ Type v := unopUnop C ⋙ F

variable {F}

lemma exists_elt_of_isFlat (h : IsFlatFunctor C (Type v) F) : ∃ d, Nonempty (F.obj d) := by
  obtain ⟨G, ⟨h1, h2⟩, ⟨e⟩⟩ := h
  have ht : IsTerminal (G.obj (⊤_ _)) := terminalIsTerminal.isTerminalObj G
  obtain ⟨d, -, w, -⟩ := exists_yoneda_lift G (⊤_ _)
    ((ht.uniqueUpToIso Types.isTerminalPUnit).inv PUnit.unit)
  exact ⟨d, ⟨e.hom.app d w⟩⟩

lemma exists_pair_of_isFlat (h : IsFlatFunctor C (Type v) F) {c c' : C} (x : F.obj c)
    (x' : F.obj c') : ∃ (d : C) (w : F.obj d) (f : d ⟶ c) (f' : d ⟶ c'),
      F.map f w = x ∧ F.map f' w = x' := by
  obtain ⟨G, ⟨h1, h2⟩, ⟨e⟩⟩ := h
  have he {c c' : C} (f : c ⟶ c') (x : G.obj (yoneda.obj c)) :
      e.hom.app c' (G.map (yoneda.map f) x) = F.map f (e.hom.app c x) :=
    NatTrans.naturality_apply e.hom f x
  have hl := mapIsLimitOfPreservesOfIsLimit G _ _ (prodIsProd (yoneda.obj c) (yoneda.obj c'))
  let a : PUnit.{v + 1} ⟶ G.obj (yoneda.obj c) := ↾fun _ => e.inv.app c x
  let a' : PUnit.{v + 1} ⟶ G.obj (yoneda.obj c') := ↾fun _ => e.inv.app c' x'
  let k := hl.lift (BinaryFan.mk a a')
  have k1 : k ≫ G.map prod.fst = a := hl.fac (BinaryFan.mk a a') ⟨WalkingPair.left⟩
  have k2 : k ≫ G.map prod.snd = a' := hl.fac (BinaryFan.mk a a') ⟨WalkingPair.right⟩
  obtain ⟨d, t, w, hw⟩ := exists_yoneda_lift G _ (k PUnit.unit)
  obtain ⟨f, hf⟩ := yoneda.map_surjective (t ≫ prod.fst)
  obtain ⟨f', hf'⟩ := yoneda.map_surjective (t ≫ prod.snd)
  refine ⟨d, e.hom.app d w, f, f', ?_, ?_⟩
  · rw [← he, hf, G.map_comp]
    refine (congrArg (fun z => e.hom.app c (G.map prod.fst z)) hw).trans ?_
    refine (congrArg (e.hom.app c) (ConcreteCategory.congr_hom k1 PUnit.unit)).trans ?_
    exact ConcreteCategory.congr_hom (e.inv_hom_id_app c) x
  · rw [← he, hf', G.map_comp]
    refine (congrArg (fun z => e.hom.app c' (G.map prod.snd z)) hw).trans ?_
    refine (congrArg (e.hom.app c') (ConcreteCategory.congr_hom k2 PUnit.unit)).trans ?_
    exact ConcreteCategory.congr_hom (e.inv_hom_id_app c') x'

lemma exists_eq_of_isFlat (h : IsFlatFunctor C (Type v) F) {c c' : C} (f g : c ⟶ c')
    (x : F.obj c) (hx : F.map f x = F.map g x) :
    ∃ (d : C) (w : F.obj d) (k : d ⟶ c), F.map k w = x ∧ k ≫ f = k ≫ g := by
  obtain ⟨G, ⟨h1, h2⟩, ⟨e⟩⟩ := h
  have he {c c' : C} (f : c ⟶ c') (x : G.obj (yoneda.obj c)) :
      e.hom.app c' (G.map (yoneda.map f) x) = F.map f (e.hom.app c x) :=
    NatTrans.naturality_apply e.hom f x
  have he' (f : c ⟶ c') (x : F.obj c) :
      G.map (yoneda.map f) (e.inv.app c x) = e.inv.app c' (F.map f x) :=
    (NatTrans.naturality_apply e.inv f x).symm
  have hl := isLimitForkMapOfIsLimit G _ (equalizerIsEqualizer (yoneda.map f) (yoneda.map g))
  let a : PUnit.{v + 1} ⟶ G.obj (yoneda.obj c) := ↾fun _ => e.inv.app c x
  have ha : a ≫ G.map (yoneda.map f) = a ≫ G.map (yoneda.map g) := by
    ext
    exact (he' f x).trans ((congrArg (e.inv.app c') hx).trans (he' g x).symm)
  let k := hl.lift (Fork.ofι a ha)
  have k1 : k ≫ G.map (equalizer.ι _ _) = a := hl.fac (Fork.ofι a ha) WalkingParallelPair.zero
  obtain ⟨d, t, w, hw⟩ := exists_yoneda_lift G _ (k PUnit.unit)
  obtain ⟨m, hm⟩ := yoneda.map_surjective (t ≫ equalizer.ι _ _)
  refine ⟨d, e.hom.app d w, m, ?_, yoneda.map_injective ?_⟩
  · rw [← he, hm, G.map_comp]
    refine (congrArg (fun z => e.hom.app c (G.map (equalizer.ι _ _) z)) hw).trans ?_
    refine (congrArg (e.hom.app c) (ConcreteCategory.congr_hom k1 PUnit.unit)).trans ?_
    exact ConcreteCategory.congr_hom (e.inv_hom_id_app c) x
  · rw [yoneda.map_comp, yoneda.map_comp, hm, Category.assoc, Category.assoc,
      equalizer.condition]

theorem isFiltered_of_isFlatFunctor (h : IsFlatFunctor C (Type v) F) :
    IsFiltered (CostructuredArrow yoneda (unopPresheaf F)) := by
  let mk (d : C) (w : F.obj d) : CostructuredArrow yoneda (unopPresheaf F) :=
    CostructuredArrow.mk (Y := op d) (yonedaEquiv.symm w)
  let elt (X : CostructuredArrow yoneda (unopPresheaf F)) : F.obj X.left.unop := yonedaEquiv X.hom
  have toMk (X : CostructuredArrow yoneda (unopPresheaf F)) (d : C) (w : F.obj d)
      (f : d ⟶ X.left.unop) (hf : F.map f w = elt X) : ∃ k : X ⟶ mk d w, k.left = f.op := by
    refine ⟨CostructuredArrow.homMk f.op (yonedaEquiv.injective ?_), rfl⟩
    rw [← yonedaEquiv_naturality]
    exact (congrArg (F.map f) (yonedaEquiv.apply_symm_apply
      (show (unopPresheaf F).obj (op (op d)) from w))).trans hf
  have hu {X Y : CostructuredArrow yoneda (unopPresheaf F)} (u : X ⟶ Y) :
      F.map u.left.unop (elt Y) = elt X := by
    have h1 := congrArg yonedaEquiv (CostructuredArrow.w u)
    rwa [← yonedaEquiv_naturality] at h1
  have : Nonempty (CostructuredArrow yoneda (unopPresheaf F)) := by
    obtain ⟨d, ⟨w⟩⟩ := exists_elt_of_isFlat h
    exact ⟨mk d w⟩
  exact
    { cocone_objs := fun X Y => by
        obtain ⟨d, w, f, f', h1, h2⟩ := exists_pair_of_isFlat h (elt X) (elt Y)
        obtain ⟨k, -⟩ := toMk X d w f h1
        obtain ⟨k', -⟩ := toMk Y d w f' h2
        exact ⟨mk d w, k, k', trivial⟩
      cocone_maps := fun X Y u u' => by
        obtain ⟨d, w, m, h1, h2⟩ := exists_eq_of_isFlat h u.left.unop u'.left.unop (elt Y)
          ((hu u).trans (hu u').symm)
        obtain ⟨k, hk⟩ := toMk Y d w m h1
        refine ⟨mk d w, k, CostructuredArrow.hom_ext _ _ ?_⟩
        rw [CostructuredArrow.comp_left, CostructuredArrow.comp_left, hk]
        exact congrArg Quiver.Hom.op h2 }

theorem isFlatFunctor_of_isIndObject (h : IsIndObject (unopPresheaf F)) :
    IsFlatFunctor C (Type v) F := by
  let P := h.presentation
  let D : P.I ⥤ (Cᵒᵖ ⥤ Type v) ⥤ Type v := P.F ⋙ evaluation Cᵒᵖ (Type v)
  have hD : ∀ i, IsInverseImage _ _ (D.obj i) := fun i =>
    ⟨inferInstanceAs (PreservesFiniteLimits ((evaluation Cᵒᵖ (Type v)).obj (P.F.obj i))),
      inferInstanceAs ((evaluation Cᵒᵖ (Type v)).obj (P.F.obj i)).IsLeftAdjoint⟩
  have hG : IsInverseImage _ _ (colimit D) := by
    have := (filteredColimits_invIm (R := Cᵒᵖ ⥤ Type v)
      (isGiraudTopos_of_equivalence (sheafBotEquivalence _) (sheaf_isGiraudTopos _))
      (point_isGiraudTopos.{v}) P.I).1
    exact ObjectProperty.prop_colimit _ _ hD
  let W : ((Cᵒᵖ ⥤ Type v) ⥤ Type v) ⥤ C ⥤ Type v := (Functor.whiskeringLeft _ _ _).obj yoneda
  let V : ((Cᵒᵖ)ᵒᵖ ⥤ Type v) ⥤ C ⥤ Type v := (Functor.whiskeringLeft _ _ _).obj (opOp C)
  let e : D ⋙ W ≅ (P.F ⋙ yoneda) ⋙ V := NatIso.ofComponents (fun i => NatIso.ofComponents
    (fun c => (opEquiv (op c) (P.F.obj i)).symm.toIso) fun f => rfl) fun g => rfl
  refine ⟨colimit D, hG, ⟨?_⟩⟩
  exact (preservesColimitIso W D) ≪≫ HasColimit.isoOfNatIso e ≪≫
    (preservesColimitIso V (P.F ⋙ yoneda)).symm ≪≫
      V.mapIso ((colimit.isColimit _).coconePointUniqueUpToIso P.coconeIsColimit)

variable (F) in
/-- PqCQM3Pcl6Q-9126 (2:32:06) [prop] A functor `F : C ⥤ Set` is the restriction to `C` of a fibre
functor of the topos `Ĉ` if and only if it is a filtered colimit of functors `Hom(c, -)`, that is
an ind-object of `Cᵒᵖ`. -/
@[buffalo "PqCQM3Pcl6Q-9126"]
theorem isFlatFunctor_iff_isIndObject :
    IsFlatFunctor C (Type v) F ↔ IsIndObject (unopPresheaf F) :=
  ⟨fun h => have := isFiltered_of_isFlatFunctor h
    have : FinallySmall.{v} (CostructuredArrow yoneda (unopPresheaf F)) :=
      finallySmall_of_essentiallySmall _
    isIndObject_of_isFiltered_of_finallySmall _, isFlatFunctor_of_isIndObject⟩

end Flat

/-- The category of the restrictions to `C` of the fibre functors of `Ĉ` is equivalent to the
category of the ind-objects of `Cᵒᵖ`. -/
noncomputable def flatEquivInd : (IsFlatFunctor C (Type v)).FullSubcategory ≌ Ind Cᵒᵖ :=
  (((opOpEquivalence C).symm.congrLeft (E := Type v)).congrFullSubcategory
    (Q := IsIndObject) (funext fun _ => propext (isFlatFunctor_iff_isIndObject _).symm)).trans
      (Ind.equivalence Cᵒᵖ).symm

/-- PqCQM3Pcl6Q-9126 (2:32:06) [prop] For `C` a small category, the category of the points of the
topos `Ĉ` (the morphisms of topoi from the point to `Ĉ`) is equivalent to the category `Pro(C)`. -/
@[buffalo "PqCQM3Pcl6Q-9126"]
noncomputable def proEquivPoints : TopMor (Type v) (Cᵒᵖ ⥤ Type v) ≌ ProCat C :=
  pointsClassified (presheafClassifies.trans (flatEquivInd C))

/-! ## The pro-object of the neighbourhoods of a point -/

section Stalk

/-- The functor from a category to its category of pro-objects. -/
noncomputable def proYoneda (A : Type*) [Category* A] : A ⥤ ProCat A := opOp A ⋙ Ind.yoneda.op

/-- The arrows from a pro-object to a constant one, as the values of an ind-object of the opposite
category. -/
noncomputable def homProIso {A : Type*} [Category* A] (P : ProCat A) :
    proYoneda A ⋙ coyoneda.obj (op P) ≅ opOp A ⋙ (Ind.inclusion Aᵒᵖ).obj P.unop :=
  NatIso.ofComponents (fun F => ((opEquiv _ _).trans
    ((Ind.inclusion.fullyFaithful (C := Aᵒᵖ)).homEquiv.trans
      (((Ind.yonedaCompInclusion.app (op F)).homFromEquiv).trans yonedaEquiv))).toIso)
    fun {F G} f => by
      ext k
      let k' : Ind.yoneda.obj (op F) ⟶ P.unop := k.unop
      change yonedaEquiv (Ind.yonedaCompInclusion.inv.app (op G) ≫
          (Ind.inclusion _).map (Ind.yoneda.map f.op ≫ k')) =
        ((Ind.inclusion _).obj P.unop).map f.op.op (yonedaEquiv
          (Ind.yonedaCompInclusion.inv.app (op F) ≫ (Ind.inclusion _).map k'))
      rw [yonedaEquiv_naturality, Functor.map_comp, ← Category.assoc, ← Category.assoc]
      exact congrArg (fun z => yonedaEquiv (z ≫ (Ind.inclusion _).map k'))
        (Ind.yonedaCompInclusion.inv.naturality f.op).symm

variable {Y : TopCat.{v}} (y : Y)

/-- The pro-object of the category of the presheaves on `Y` given by the presheaves represented by
the open neighbourhoods of `y` (the category of the open subsets being embedded in that of the
presheaves by the functor of Yoneda). -/
noncomputable def nhdsPro : ProCat (TopCat.Presheaf (Type v) Y) :=
  op ((Ind.lim (OpenNhds y)ᵒᵖ).obj ((OpenNhds.inclusion y).op ⋙ yoneda.op))

/-- PqCQM3Pcl6Q-886 (0:14:46) [prop] For a point `y` of a space `Y`, the fibre functor `F ↦ F_y` is
represented by the pro-object of the open neighbourhoods of `y`:
`F_y = colim F(U) = Hom(“lim” U, F)`. -/
@[buffalo "PqCQM3Pcl6Q-886"]
noncomputable def stalkIsoHomPro : TopCat.Presheaf.stalkFunctor (Type v) y ≅
    proYoneda (TopCat.Presheaf (Type v) Y) ⋙ coyoneda.obj (op (nhdsPro y)) := by
  let D := (OpenNhds.inclusion y).op ⋙ (yoneda (C := Opens Y)).op
  let e1 : (Ind.inclusion _).obj ((Ind.lim (OpenNhds y)ᵒᵖ).obj D) ≅ (D ⋙ yoneda).flip ⋙ colim :=
    Ind.limCompInclusion.app D ≪≫ colimitIsoFlipCompColim _
  let e2 : opOp (TopCat.Presheaf (Type v) Y) ⋙ (D ⋙ yoneda).flip ≅
      (Functor.whiskeringLeft _ _ _).obj (OpenNhds.inclusion y).op :=
    NatIso.ofComponents (fun F => NatIso.ofComponents
      (fun U => ((opEquiv _ _).trans yonedaEquiv).toIso) fun f => by
        ext k
        exact (yonedaEquiv_naturality (Quiver.Hom.unop k) _).symm) fun f => by
      ext U k
      rfl
  exact (Functor.isoWhiskerRight e2.symm colim) ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ e1.symm ≪≫ (homProIso (nhdsPro y)).symm

end Stalk

end Buffalo.Topos.Classify
