/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.ToposRepresentability
public import Buffalo.CategoryTheory.ToposPart03b
public import Mathlib.CategoryTheory.Idempotents.Basic
import Grothendieck.Attr

/-!
# Buffalo, topos theory: points and essential morphisms of the topoi of presheaves

`C` is a small category and `Ĉ` its category of presheaves of sets.

## Main results

* `evalHomEquiv`: the morphisms `F(d) → F(c)` natural in `F` are the arrows `c → d`;
* `essential_iff_retract`: a functor `Ĉ → Set` commuting with small colimits commutes with small
  limits if and only if it is a retract of the evaluation at an object of `C`;
* `essential_iff_eval`: if `C` is idempotent complete, it is then an evaluation;
* `essentialMorphism_iff`: if `C'` is idempotent complete, a functor `Ĉ' → Ĉ` commuting with small
  limits and colimits is the restriction along a functor `C → C'`.

## References

* the Buffalo lectures on topos theory (1973), video `PqCQM3Pcl6Q`, 1:13:27, 2:30:00, 2:33:09
-/

@[expose] public section

universe u

open CategoryTheory Limits Opposite TypeCat

namespace Buffalo.Topos.PresheafPoints

open Buffalo.Topos.Part03 Buffalo.Topos.Exactness

noncomputable section

variable {C : Type u} [SmallCategory C]

/-- The evaluation `F ↦ F(c)`. -/
abbrev ev (c : C) : (Cᵒᵖ ⥤ Type u) ⥤ Type u := (evaluation Cᵒᵖ (Type u)).obj (op c)

/-- The map `F(d) → F(c)` defined by an arrow `c → d`. -/
def evMap {c d : C} (f : c ⟶ d) : ev d ⟶ ev c := (evaluation Cᵒᵖ (Type u)).map f.op

/-- PqCQM3Pcl6Q-9000 (2:30:00) [prop] The functor from `C` to the category of points of `Ĉ`,
`c ↦ (F ↦ F(c))`, is fully faithful: the arrows `c → d` are the maps `F(d) → F(c)` natural in `F`
(the morphisms of points `ε_c → ε_d` are the morphisms of fibre functors `ε_d^* → ε_c^*`). -/
@[buffalo "PqCQM3Pcl6Q-9000"]
def evalHomEquiv (c d : C) : (c ⟶ d) ≃ (ev d ⟶ ev c) where
  toFun := evMap
  invFun η := η.app (yoneda.obj d) (𝟙 d)
  left_inv f := Category.comp_id f
  right_inv η := by
    ext F x
    obtain ⟨a, rfl⟩ := (yonedaEquiv : (yoneda.obj d ⟶ F) ≃ F.obj (op d)).surjective x
    have h1 := NatTrans.naturality_apply η a (𝟙 d)
    change F.map (η.app (yoneda.obj d) (𝟙 d) : c ⟶ d).op (a.app (op d) (𝟙 d)) =
      η.app F (a.app (op d) (𝟙 d))
    refine Eq.trans ?_ h1.symm
    have h2 := NatTrans.naturality_apply a (η.app (yoneda.obj d) (𝟙 d) : c ⟶ d).op (𝟙 d)
    refine h2.symm.trans (congrArg (a.app (op c)) ?_)
    exact Category.comp_id _

/-- An element of the value of a functor commuting with small colimits comes from the value of the
functor on a representable presheaf. -/
lemma exists_yoneda (φ : (Cᵒᵖ ⥤ Type u) ⥤ Type u) [PreservesColimitsOfSize.{u, u} φ]
    (F : Cᵒᵖ ⥤ Type u) (a : φ.obj F) :
    ∃ (c : C) (k : yoneda.obj c ⟶ F) (t : φ.obj (yoneda.obj c)), φ.map k t = a := by
  obtain ⟨j, t, ht⟩ := Types.jointly_surjective_of_isColimit
    (isColimitOfPreserves φ (denseAtYoneda F)) a
  exact ⟨j.left, j.hom, t, ht⟩

/-- A functor `Ĉ → Set` commuting with small limits is representable. -/
lemma exists_corepresenting (φ : (Cᵒᵖ ⥤ Type u) ⥤ Type u) [PreservesLimitsOfSize.{u, u} φ] :
    ∃ P : Cᵒᵖ ⥤ Type u, Nonempty (coyoneda.obj (op P) ≅ φ) := by
  let e := sheafBotEquivalence (C := C) (Type u)
  have h1 : PreservesLimitsOfSize.{u, u} e.functor :=
    e.symm.toAdjunction.rightAdjoint_preservesLimits
  have h2 : PreservesLimitsOfSize.{u, u} (e.functor ⋙ φ) := comp_preservesLimits _ _
  have h3 := isRightAdjoint_of_preservesLimits (⊥ : GrothendieckTopology C) (e.functor ⋙ φ)
  have h4 : (e.inverse ⋙ e.functor ⋙ φ).IsRightAdjoint := inferInstance
  have h5 : φ.IsRightAdjoint := Functor.isRightAdjoint_of_iso
    ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight e.counitIso _ ≪≫
      Functor.leftUnitor _)
  let adj := Adjunction.ofIsRightAdjoint φ
  refine ⟨φ.leftAdjoint.obj PUnit.{u + 1}, ⟨NatIso.ofComponents (fun F =>
    ((adj.homEquiv PUnit.{u + 1} F).trans
      ⟨fun k => k PUnit.unit, fun x => ↾fun _ => x, fun _ => rfl, fun _ => rfl⟩).toIso)
    fun f => ?_⟩⟩
  ext k
  exact ConcreteCategory.congr_hom (adj.homEquiv_naturality_right k f) PUnit.unit

/-- PqCQM3Pcl6Q-9189 (2:33:09) [prop] A fibre functor `φ` on `Ĉ` commutes with small limits (the
point is essential) if and only if it is a retract of the evaluation at an object `c` of `C`, that
is of the functor represented by `h_c`. (Only the commutation of `φ` with small colimits is
used.) -/
@[buffalo "PqCQM3Pcl6Q-9189"]
theorem essential_iff_retract (φ : (Cᵒᵖ ⥤ Type u) ⥤ Type u) [PreservesColimitsOfSize.{u, u} φ] :
    Nonempty (PreservesLimitsOfSize.{u, u} φ) ↔
      ∃ (c : C) (i : φ ⟶ ev c) (r : ev c ⟶ φ), i ≫ r = 𝟙 φ := by
  constructor
  · rintro ⟨_⟩
    obtain ⟨P, ⟨α⟩⟩ := exists_corepresenting φ
    obtain ⟨c, a, t, ht⟩ := exists_yoneda φ P (α.hom.app P (𝟙 P))
    let t' : P ⟶ yoneda.obj c := α.inv.app _ t
    have h1 : t' ≫ a = 𝟙 P := by
      have h2 := NatTrans.naturality_apply α.inv a t
      rw [ht] at h2
      exact h2.symm.trans (ConcreteCategory.congr_hom (α.hom_inv_id_app P) (𝟙 P))
    let β : coyoneda.obj (op (yoneda.obj c)) ≅ ev c :=
      NatIso.ofComponents (fun F => yonedaEquiv.toIso) fun f => by
        ext k
        exact yonedaEquiv_comp k f
    refine ⟨c, α.inv ≫ coyoneda.map a.op ≫ β.hom, β.inv ≫ coyoneda.map t'.op ≫ α.hom, ?_⟩
    rw [Category.assoc, Category.assoc, Iso.hom_inv_id_assoc, ← Functor.map_comp_assoc, ← op_comp,
      h1, op_id, CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id]
  · rintro ⟨c, i, r, h⟩
    have hir (F) (x : φ.obj F) : r.app F (i.app F x) = x :=
      ConcreteCategory.congr_hom (NatTrans.congr_app h F) x
    refine ⟨⟨fun {J _} => ⟨fun {K} => ⟨fun {s} hs => ?_⟩⟩⟩⟩
    rw [Types.isLimit_iff]
    intro x hx
    have h1 := (Types.isLimit_iff _).1 ⟨isLimitOfPreserves (ev c) hs⟩
      (fun j => i.app (K.obj j) (x j)) (fun {j j'} f =>
        (NatTrans.naturality_apply i (K.map f) (x j)).symm.trans
          (congrArg (i.app (K.obj j')) (hx f)))
    obtain ⟨y, hy, hu⟩ := h1
    refine ⟨r.app s.pt y, fun j => ?_, fun x' hx' => ?_⟩
    · refine (NatTrans.naturality_apply r (s.π.app j) y).symm.trans ?_
      exact (congrArg (r.app (K.obj j)) (hy j)).trans (hir _ _)
    · rw [← hu (i.app s.pt x') fun j => ?_, hir]
      refine (NatTrans.naturality_apply i (s.π.app j) x').symm.trans ?_
      exact congrArg (i.app (K.obj j)) (hx' j)

lemma evMap_comp {c d e : C} (f : c ⟶ d) (g : d ⟶ e) : evMap (f ≫ g) = evMap g ≫ evMap f :=
  (evaluation Cᵒᵖ (Type u)).map_comp g.op f.op

lemma evMap_id (c : C) : evMap (𝟙 c) = 𝟙 (ev c) := (evaluation Cᵒᵖ (Type u)).map_id (op c)

/-- PqCQM3Pcl6Q-9189 (2:33:09) [prop], idempotent complete case: if the idempotents of `C` split,
the essential points of `Ĉ` are the evaluations at the objects of `C`. -/
@[buffalo "PqCQM3Pcl6Q-9189"]
theorem essential_iff_eval [IsIdempotentComplete C] (φ : (Cᵒᵖ ⥤ Type u) ⥤ Type u)
    [PreservesColimitsOfSize.{u, u} φ] :
    Nonempty (PreservesLimitsOfSize.{u, u} φ) ↔ ∃ c : C, Nonempty (φ ≅ ev c) := by
  constructor
  · intro h
    obtain ⟨c, i, r, h⟩ := (essential_iff_retract φ).1 h
    obtain ⟨p, hp⟩ := (evalHomEquiv c c).surjective (r ≫ i)
    change evMap p = r ≫ i at hp
    have hpp : p ≫ p = p := (evalHomEquiv c c).injective (by
      change evMap (p ≫ p) = evMap p
      rw [evMap_comp, hp, Category.assoc, reassoc_of% h])
    obtain ⟨d, j, q, hjq, hqj⟩ := IsIdempotentComplete.idempotents_split c p hpp
    refine ⟨d, ⟨⟨i ≫ evMap j, evMap q ≫ r, ?_, ?_⟩⟩⟩
    · rw [Category.assoc, ← Category.assoc (evMap j), ← evMap_comp, hqj, hp, Category.assoc, h,
        Category.comp_id, h]
    · rw [Category.assoc, ← Category.assoc r, ← hp, ← evMap_comp, ← evMap_comp, ← hqj]
      have h7 : (j ≫ q ≫ j) ≫ q = 𝟙 d := by simp [hjq]
      rw [h7, evMap_id]
  · rintro ⟨c, ⟨α⟩⟩
    exact ⟨preservesLimits_of_natIso α.symm⟩

/-! ## Essential morphisms of topoi of presheaves -/

section Morphism

variable {C' : Type u} [SmallCategory C'] [IsIdempotentComplete C']
  (Φ : (C'ᵒᵖ ⥤ Type u) ⥤ (Cᵒᵖ ⥤ Type u)) [PreservesLimitsOfSize.{u, u} Φ]
  [PreservesColimitsOfSize.{u, u} Φ]

lemma exists_eval (c : C) : ∃ d : C', Nonempty (Φ ⋙ ev c ≅ ev d) := by
  have h1 : PreservesLimitsOfSize.{u, u} (Φ ⋙ ev c) := comp_preservesLimits _ _
  have h2 : PreservesColimitsOfSize.{u, u} (Φ ⋙ ev c) := comp_preservesColimits _ _
  exact (essential_iff_eval _).1 ⟨h1⟩

/-- The object `u(c)` of `C'`. -/
def essObj (c : C) : C' := (exists_eval Φ c).choose

/-- The isomorphism `Φ(F)(c) ≅ F(u(c))`. -/
def essIso (c : C) : Φ ⋙ ev c ≅ ev (essObj Φ c) := (exists_eval Φ c).choose_spec.some

/-- The arrow `u(c) → u(d)`. -/
def essMap {c d : C} (k : c ⟶ d) : essObj Φ c ⟶ essObj Φ d :=
  (evalHomEquiv _ _).symm ((essIso Φ d).inv ≫ Functor.whiskerLeft Φ (evMap k) ≫ (essIso Φ c).hom)

lemma evMap_essMap {c d : C} (k : c ⟶ d) : evMap (essMap Φ k) =
    (essIso Φ d).inv ≫ Functor.whiskerLeft Φ (evMap k) ≫ (essIso Φ c).hom :=
  (evalHomEquiv _ _).apply_symm_apply _

/-- The functor `u : C → C'` attached to an essential morphism of topoi of presheaves. -/
def essFunctor : C ⥤ C' where
  obj := essObj Φ
  map := essMap Φ
  map_id c := (evalHomEquiv _ _).injective (by
    change evMap _ = evMap _
    rw [evMap_essMap, evMap_id, evMap_id, Functor.whiskerLeft_id']
    erw [Category.id_comp]
    exact (essIso Φ c).inv_hom_id)
  map_comp {c d e} k l := (evalHomEquiv _ _).injective (by
    change evMap _ = evMap _
    rw [evMap_comp, evMap_essMap, evMap_essMap, evMap_essMap, evMap_comp,
      Functor.whiskerLeft_comp]
    simp only [Category.assoc, Iso.hom_inv_id_assoc])

/-- `Φ` is the restriction along the functor `u`. -/
def essFunctorIso : Φ ≅ restr (essFunctor Φ) :=
  NatIso.ofComponents (fun F => NatIso.ofComponents (fun c => (essIso Φ c.unop).app F)
    fun {c d} k => by
      have h1 := NatTrans.congr_app (evMap_essMap Φ k.unop) F
      have h2 : (essIso Φ c.unop).hom ≫ evMap (essMap Φ k.unop) =
          Functor.whiskerLeft Φ (evMap k.unop) ≫ (essIso Φ d.unop).hom := by
        rw [evMap_essMap, Iso.hom_inv_id_assoc]
      exact (NatTrans.congr_app h2 F).symm)
    fun f => by
      ext c x
      exact NatTrans.naturality_apply (essIso Φ c.unop).hom f x

end Morphism

/-- PqCQM3Pcl6Q-4407 (1:13:27) [prop], the essential morphisms: for `C'` idempotent complete, a
functor `Φ : Ĉ' → Ĉ` commutes with small limits and colimits (that is, it is the inverse image of a
morphism of topoi `Ĉ → Ĉ'` which commutes with all small limits) if and only if it is isomorphic to
the restriction along a functor `u : C → C'`. (The functor `u ↦ u^*` is fully faithful:
`Part03.restrMapEquiv`.) -/
@[buffalo "PqCQM3Pcl6Q-4407"]
theorem essentialMorphism_iff {C' : Type u} [SmallCategory C'] [IsIdempotentComplete C']
    (Φ : (C'ᵒᵖ ⥤ Type u) ⥤ (Cᵒᵖ ⥤ Type u)) :
    (Nonempty (PreservesLimitsOfSize.{u, u} Φ) ∧ Nonempty (PreservesColimitsOfSize.{u, u} Φ)) ↔
      ∃ v : C ⥤ C', Nonempty (Φ ≅ restr v) := by
  constructor
  · rintro ⟨⟨_⟩, ⟨_⟩⟩
    exact ⟨essFunctor Φ, ⟨essFunctorIso Φ⟩⟩
  · rintro ⟨v, ⟨α⟩⟩
    exact ⟨⟨preservesLimits_of_natIso α.symm⟩, ⟨preservesColimits_of_natIso α.symm⟩⟩

end

end Buffalo.Topos.PresheafPoints
