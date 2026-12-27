/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.CategoryTheory.Groupoid
public import Mathlib.CategoryTheory.Limits.Constructions.EpiMono
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
public import Mathlib.CategoryTheory.Limits.Shapes.FunctorToTypes
public import Mathlib.CategoryTheory.Limits.Types.Colimits
public import Mathlib.CategoryTheory.Limits.Types.Coproducts
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic
public import Mathlib.CategoryTheory.Subfunctor.Image
public import Mathlib.Tactic.TFAE
import Grothendieck.Attr

/-!
# The 1-connected objects of a multigaloisian topos (folder 140-2, pages 6–7)

A multigaloisian topos, page 5, is a category equivalent to the category `Ĉ` of the presheaves of
sets on a groupoid `C`. Page 7 states, for an object `S` of such a topos, the equivalence of:

* a) `S` is 1-connected: it is 0-connected, and every object of `ℰ/S` is constant (on the page:
  every locally constant object; in a multigaloisian topos all the objects are locally constant);
* b) `S` is 0-connected and projective;
* c) the functor `T ↦ Hom(S, T)` is a fibre functor, « il commute aux `lim` quelconques »
  (the inductive limits);
* d) `ℰ/S` is equivalent to the topos of the point, the category of sets;
* e) for `ℰ = Ĉ`, `S` is representable.

This file proves it for `ℰ = Ĉ`, `C` a small groupoid: `prop_1_5`. The main step is
`isRepresentable_of_section`: if a map `h_c → S` from a representable presheaf has a section, it is
an isomorphism, because an endomorphism of `h_c` is one.

## References

* A. Grothendieck, folder 140-2 (*La Longue Marche à travers la théorie de Galois*),
  pp. 5–8, facsimile
-/

@[expose] public noncomputable section

namespace Grothendieck.Folder140_2Multigalois

open CategoryTheory Limits Opposite

universe u

variable {C : Type u} [Groupoid.{u} C]

/-- The object `S` is 0-connected, page 6: it is not initial, and if `S ≃ S' ⨿ S''`, then `S'` or
`S''` is initial. -/
@[montpellier "140-2, 6"]
def ZeroConnected {E : Type*} [Category* E] (S : E) : Prop :=
  IsEmpty (IsInitial S) ∧ ∀ (A B : E) (i : A ⟶ S) (j : B ⟶ S), IsColimit (BinaryCofan.mk i j) →
    Nonempty (IsInitial A) ∨ Nonempty (IsInitial B)

/-- The constant object of `ℰ/F` with value the set `I`: the projection `F × I → F`. -/
def cst (F : Cᵒᵖ ⥤ Type u) : Type u ⥤ Over F where
  obj I := Over.mk (Y := FunctorToTypes.prod F ((Functor.const _).obj I)) FunctorToTypes.prod.fst
  map h := Over.homMk (FunctorToTypes.prod.lift FunctorToTypes.prod.fst
    (FunctorToTypes.prod.snd ≫ (Functor.const _).map h))

/-- The object `F` of `Ĉ` is 1-connected, pages 6 and 7: it is 0-connected, and every object of
`Ĉ/F` is constant. -/
@[montpellier "140-2, 7"]
def OneConnected (F : Cᵒᵖ ⥤ Type u) : Prop :=
  ZeroConnected F ∧ ∀ T : Over F, ∃ I, Nonempty (T ≅ (cst F).obj I)

/-! ### Presheaves, point by point -/

/-- A presheaf without elements is initial. -/
theorem nonempty_isInitial (F : Cᵒᵖ ⥤ Type u) (h : ∀ U, IsEmpty (F.obj U)) :
    Nonempty (IsInitial F) :=
  ⟨IsInitial.ofUniqueHom (fun G => { app U := ↾fun x => ((h U).false x).elim
                                     naturality U V f := by ext x; exact ((h U).false x).elim })
    fun G m => by ext U x; exact ((h U).false x).elim⟩

/-- The empty presheaf. -/
def emp : Cᵒᵖ ⥤ Type u := (Functor.const _).obj PEmpty

theorem isEmpty_of_isInitial {F : Cᵒᵖ ⥤ Type u} (h : IsInitial F) (U : Cᵒᵖ) : IsEmpty (F.obj U) :=
  ⟨fun x => PEmpty.elim ((h.to (emp (C := C))).app U x)⟩

/-- If a map `h_c → F` has a section, then `F` is representable. -/
theorem isRepresentable_of_section {F : Cᵒᵖ ⥤ Type u} {c : C} (g : yoneda.obj c ⟶ F)
    (s : F ⟶ yoneda.obj c) (h : s ≫ g = 𝟙 F) : F.IsRepresentable := by
  obtain ⟨e, he⟩ := yoneda.map_surjective (g ≫ s)
  have h1 : IsIso (g ≫ s) := he ▸ inferInstance
  have h2 : g ≫ s = 𝟙 _ := by
    rw [← cancel_mono (g ≫ s), Category.assoc, reassoc_of% h, Category.id_comp]
  exact Functor.IsRepresentable.mk' (X := c) ⟨g, s, h2, h⟩

/-! ### The implications -/

/-- c) implies b). -/
theorem zeroConnected_projective {F : Cᵒᵖ ⥤ Type u}
    (h : PreservesColimitsOfSize.{0, 0} (coyoneda.obj (op F))) :
    ZeroConnected F ∧ Projective F := by
  refine ⟨⟨⟨fun hi => ?_⟩, fun A B i j hc => ?_⟩, ?_⟩
  · have h1 := IsInitial.isInitialObj (coyoneda.obj (op F)) F hi
    exact PEmpty.elim (h1.to PEmpty (𝟙 F))
  · have h1 := (Types.binaryCofan_isColimit_iff _).1
      ⟨mapIsColimitOfPreservesOfIsColimit (coyoneda.obj (op F)) i j hc⟩
    have h2 : ∀ U, _ := fun U => (Types.binaryCofan_isColimit_iff _).1
      ⟨mapIsColimitOfPreservesOfIsColimit ((evaluation _ (Type u)).obj U) i j hc⟩
    have h3 : (𝟙 F : F ⟶ F) ∈ (⊤ : Set (F ⟶ F)) := trivial
    rw [← h1.2.2.sup_eq_top] at h3
    rcases h3 with ⟨a, ha⟩ | ⟨a, ha⟩
    · have ha' : a ≫ i = 𝟙 F := ha
      refine Or.inr (nonempty_isInitial B fun U => ⟨fun b => ?_⟩)
      refine Set.disjoint_left.1 (h2 U).2.2.disjoint ⟨a.app U (j.app U b), ?_⟩ ⟨b, rfl⟩
      exact congrArg (fun m : F ⟶ F => m.app U (j.app U b)) ha'
    · have ha' : a ≫ j = 𝟙 F := ha
      refine Or.inl (nonempty_isInitial A fun U => ⟨fun b => ?_⟩)
      refine Set.disjoint_left.1 (h2 U).2.2.disjoint ⟨b, rfl⟩ ⟨a.app U (i.app U b), ?_⟩
      exact congrArg (fun m : F ⟶ F => m.app U (i.app U b)) ha'
  · rw [Projective.projective_iff_preservesEpimorphisms_coyoneda_obj]
    infer_instance

theorem ZeroConnected.exists_elt {F : Cᵒᵖ ⥤ Type u} (h : ZeroConnected F) :
    ∃ U, Nonempty (F.obj U) := by
  by_contra h1
  exact h.1.false (nonempty_isInitial F fun U => not_nonempty_iff.1 fun h2 => h1 ⟨U, h2⟩).some

/-- The complement of a subfunctor, for presheaves on a groupoid. -/
def coSub {F : Cᵒᵖ ⥤ Type u} (G : Subfunctor F) : Subfunctor F where
  obj U := (G.obj U)ᶜ
  map := by
    intro U V f x hx hx'
    have h1 := G.map (inv f.unop).op hx'
    rw [Set.mem_preimage, ← Functor.map_comp_apply] at h1
    have h2 : f ≫ (inv f.unop).op = 𝟙 U := Quiver.Hom.unop_inj (IsIso.inv_hom_id f.unop)
    rw [h2, Functor.map_id_apply] at h1
    exact hx h1

/-- `F` is the sum of a subfunctor and of its complement. -/
theorem isColimit_coSub {F : Cᵒᵖ ⥤ Type u} (G : Subfunctor F) :
    Nonempty (IsColimit (BinaryCofan.mk G.ι (coSub G).ι)) := by
  refine ⟨evaluationJointlyReflectsColimits _ fun U => ?_⟩
  refine (isColimitMapCoconeBinaryCofanEquiv ((evaluation _ (Type u)).obj U) _ _).symm
    ((Types.binaryCofan_isColimit_iff _).2 ⟨fun a b h => Subtype.ext h, fun a b h => Subtype.ext h,
      ?_⟩).some
  have h1 : Set.range (((evaluation _ (Type u)).obj U).map G.ι) = G.obj U := Subtype.range_coe
  have h2 : Set.range (((evaluation _ (Type u)).obj U).map (coSub G).ι) = (G.obj U)ᶜ :=
    Subtype.range_coe
  change IsCompl (Set.range (((evaluation _ (Type u)).obj U).map G.ι))
    (Set.range (((evaluation _ (Type u)).obj U).map (coSub G).ι))
  rw [h1, h2]
  exact isCompl_compl

/-- b) implies e). -/
theorem isRepresentable_of_projective {F : Cᵒᵖ ⥤ Type u} (h : ZeroConnected F) [Projective F] :
    F.IsRepresentable := by
  obtain ⟨U, ⟨x⟩⟩ := h.exists_elt
  let g : yoneda.obj U.unop ⟶ F := yonedaEquiv.symm x
  have hx : x ∈ (Subfunctor.range g).obj U := ⟨𝟙 _, yonedaEquiv.apply_symm_apply x⟩
  have hg : Epi g := by
    rcases h.2 _ _ _ _ (isColimit_coSub (Subfunctor.range g)).some with h1 | h1
    · obtain ⟨h1⟩ := h1
      exact ((isEmpty_of_isInitial h1 U).false ⟨x, hx⟩).elim
    · obtain ⟨h1⟩ := h1
      refine (Subfunctor.epi_iff_range_eq_top g).2 (Subfunctor.ext (funext fun V => ?_))
      refine Set.eq_univ_of_forall fun y => by_contra fun hy => ?_
      exact (isEmpty_of_isInitial h1 V).false ⟨y, hy⟩
  exact isRepresentable_of_section g (Projective.factorThru (𝟙 F) g)
    (Projective.factorThru_comp _ _)

/-- a) implies e). -/
theorem isRepresentable_of_oneConnected {F : Cᵒᵖ ⥤ Type u} (h : OneConnected F) :
    F.IsRepresentable := by
  obtain ⟨U, ⟨x⟩⟩ := h.1.exists_elt
  let g : yoneda.obj U.unop ⟶ F := yonedaEquiv.symm x
  obtain ⟨I, ⟨φ⟩⟩ := h.2 (Over.mk g)
  let i : I := (φ.hom.left.app U (𝟙 U.unop)).2
  let t : F ⟶ ((cst F).obj I).left := FunctorToTypes.prod.lift (𝟙 F)
    ({ app _ := ↾fun _ => i } : F ⟶ (Functor.const _).obj I)
  have h1 : φ.inv.left ≫ g = ((cst F).obj I).hom := Over.w φ.inv
  refine isRepresentable_of_section g (t ≫ φ.inv.left) ?_
  rw [Category.assoc, h1]
  rfl

section Repr

variable {F : Cᵒᵖ ⥤ Type u} {c : C} (e : F.RepresentableBy c)

include e

/-- e) implies c). -/
theorem preserves_of_representableBy :
    PreservesColimitsOfSize.{u, u} (coyoneda.obj (op F)) := by
  let α : (evaluation Cᵒᵖ (Type u)).obj (op c) ≅ coyoneda.obj (op F) :=
    NatIso.ofComponents (fun T => (yonedaEquiv.symm.trans e.toIso.homFromEquiv).toIso)
      fun f => by
        ext x
        change e.toIso.inv ≫ yonedaEquiv.symm _ = (e.toIso.inv ≫ yonedaEquiv.symm x) ≫ f
        rw [Category.assoc]
        congr 1
        exact (yonedaEquiv_symm_naturality_right _ f x).symm
  exact preservesColimits_of_natIso α

/-- If `F` is representable, every object of `Ĉ/F` is constant. -/
theorem constant_of_representableBy (T : Over F) : ∃ I, Nonempty (T ≅ (cst F).obj I) := by
  let x : F.obj (op c) := e.homEquiv (𝟙 c)
  let π : T.left ⟶ F := T.hom
  have he : ∀ {d : C} (f : d ⟶ c), F.map f.op x = e.homEquiv f := fun f => by
    rw [← e.homEquiv_comp, Category.comp_id]
  let I : Type u := {t : T.left.obj (op c) // π.app _ t = x}
  let ψ : ((cst F).obj I).left ⟶ T.left :=
    { app U := ↾fun z => T.left.map (e.homEquiv.symm z.1).op z.2.val
      naturality U V f := by
        ext ⟨y, t⟩
        have h1 : (e.homEquiv.symm (F.map f y)).op = (e.homEquiv.symm y).op ≫ f :=
          congrArg Quiver.Hom.op (e.comp_homEquiv_symm y f.unop).symm
        exact (congrArg (fun k => T.left.map k t.val) h1).trans
          (Functor.map_comp_apply _ _ _ _) }
  have hψ : ψ ≫ π = FunctorToTypes.prod.fst := by
    ext U z
    change π.app U (T.left.map _ z.2.val) = z.1
    rw [NatTrans.naturality_apply, z.2.property, he, Equiv.apply_symm_apply]
  have hiso : IsIso ψ := by
    refine (NatTrans.isIso_iff_isIso_app _).2 fun U => (isIso_iff_bijective _).2 ⟨?_, fun t => ?_⟩
    · intro z w hzw
      have h1 : z.1 = w.1 := by
        have h2 := congrArg (π.app U) hzw
        rw [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, hψ] at h2
        exact h2
      refine Prod.ext h1 (Subtype.ext ?_)
      have h3 : T.left.map (e.homEquiv.symm z.1).op z.2.val =
          T.left.map (e.homEquiv.symm w.1).op w.2.val := hzw
      rw [h1] at h3
      exact ((isIso_iff_bijective (T.left.map (e.homEquiv.symm w.1).op)).1 inferInstance).1 h3
    · let f : U.unop ⟶ c := e.homEquiv.symm (π.app U t)
      have h1 : F.map f.op x = π.app U t := by rw [he, Equiv.apply_symm_apply]
      refine ⟨⟨π.app U t, ⟨T.left.map (inv f.op) t, ?_⟩⟩, ?_⟩
      · rw [NatTrans.naturality_apply, ← h1, ← Functor.map_comp_apply, IsIso.hom_inv_id,
          Functor.map_id_apply]
      · change T.left.map f.op (T.left.map (inv f.op) t) = t
        rw [← Functor.map_comp_apply, IsIso.inv_hom_id, Functor.map_id_apply]
  exact ⟨I, ⟨(Over.isoMk (asIso ψ) hψ).symm⟩⟩

/-- e) implies d). -/
theorem isEquivalence_cst : (cst F).IsEquivalence where
  faithful := ⟨fun {I J} f g h => by
    ext i
    have h1 := congrArg (fun m => (m.left.app (op c) (e.homEquiv (𝟙 c), i)).2) h
    exact h1⟩
  full := ⟨fun {I J} m => by
    let x : F.obj (op c) := e.homEquiv (𝟙 c)
    let m' : FunctorToTypes.prod F ((Functor.const _).obj I) ⟶
      FunctorToTypes.prod F ((Functor.const _).obj J) := m.left
    refine ⟨↾fun i => (m'.app (op c) (x, i)).2, ?_⟩
    ext U ⟨y, i⟩
    have h1 : (m'.app U (y, i)).1 = y := congrArg (fun k => k.app U (y, i)) (Over.w m)
    refine Prod.ext h1.symm ?_
    have h2 : F.map (e.homEquiv.symm y).op x = y := by
      rw [← e.homEquiv_comp, Category.comp_id, Equiv.apply_symm_apply]
    let w : (FunctorToTypes.prod F ((Functor.const _).obj I)).obj (op c) :=
      show F.obj (op c) × I from (x, i)
    have h3 := NatTrans.naturality_apply m' (e.homEquiv.symm y).op w
    change m'.app U (F.map _ x, i) = _ at h3
    rw [h2] at h3
    exact (congrArg Prod.snd h3).symm⟩
  essSurj := ⟨fun T => by
    obtain ⟨I, ⟨φ⟩⟩ := constant_of_representableBy e T
    exact ⟨I, ⟨φ.symm⟩⟩⟩

end Repr

/-- d) implies e). -/
theorem isRepresentable_of_equivalence {F : Cᵒᵖ ⥤ Type u} (Ψ : Over F ≌ Type u) :
    F.IsRepresentable := by
  -- an object of `Ĉ/F` which is not initial receives a map from the final object
  have key : ∀ T : Over F, (∃ U, Nonempty (T.left.obj U)) → Nonempty (Over.mk (𝟙 F) ⟶ T) := by
    rintro T ⟨U, ⟨t⟩⟩
    have h1 : Nonempty (Ψ.functor.obj T) := by
      by_contra h2
      rw [not_nonempty_iff] at h2
      let hi : IsInitial (emp (C := C)) :=
        (nonempty_isInitial emp fun _ => inferInstanceAs (IsEmpty PEmpty)).some
      let V : Over F := Over.mk (hi.to F)
      let m : T ⟶ V := Ψ.functor.preimage (↾fun x => (h2.false x).elim)
      exact PEmpty.elim (show PEmpty from m.left.app U t)
    exact ⟨Ψ.functor.preimage (↾fun _ => h1.some)⟩
  have h1 : ∃ U, Nonempty (F.obj U) := by
    by_contra h2
    have h3 : ∀ U, IsEmpty (F.obj U) := fun U => not_nonempty_iff.1 fun h4 => h2 ⟨U, h4⟩
    have h4 : ∀ T V : Over F, Nonempty (T ⟶ V) := fun T V => by
      have h5 : ∀ U, IsEmpty (T.left.obj U) := fun U => ⟨fun t => (h3 U).false (T.hom.app U t)⟩
      have h6 := (nonempty_isInitial _ h5).some
      exact ⟨Over.homMk (h6.to _) (h6.hom_ext _ _)⟩
    have m := (h4 (Ψ.inverse.obj PUnit) (Ψ.inverse.obj PEmpty)).some
    exact PEmpty.elim (Ψ.inverse.preimage m PUnit.unit)
  obtain ⟨U, ⟨x⟩⟩ := h1
  let g : yoneda.obj U.unop ⟶ F := yonedaEquiv.symm x
  obtain ⟨s⟩ := key (Over.mk g) ⟨U, ⟨𝟙 U.unop⟩⟩
  exact isRepresentable_of_section g s.left (Over.w s)

/-- **Page 7**, prop. 1.5, for an object `F` of the multigaloisian topos `Ĉ`, `C` a small groupoid.
The following conditions are equivalent: a) `F` is 1-connected; b) `F` is 0-connected and
projective; c) the functor `T ↦ Hom(F, T)` commutes with the inductive limits; d) `Ĉ/F` is
equivalent to the category of sets; e) `F` is representable. -/
@[montpellier "140-2, 7"]
theorem prop_1_5 (F : Cᵒᵖ ⥤ Type u) :
    [OneConnected F, ZeroConnected F ∧ Projective F,
      PreservesColimitsOfSize.{u, u} (coyoneda.obj (op F)), Nonempty (Over F ≌ Type u),
      F.IsRepresentable].TFAE := by
  tfae_have 1 → 5 := isRepresentable_of_oneConnected
  tfae_have 5 → 3 := fun ⟨_, ⟨e⟩⟩ => preserves_of_representableBy e
  tfae_have 3 → 2 := fun _ => zeroConnected_projective
    (preservesColimitsOfSize_shrink.{0, u, 0, u} (coyoneda.obj (op F)))
  tfae_have 2 → 5 := fun ⟨h, _⟩ => isRepresentable_of_projective h
  tfae_have 5 → 4 := fun ⟨_, ⟨e⟩⟩ => by
    have := isEquivalence_cst e
    exact ⟨(cst F).asEquivalence.symm⟩
  tfae_have 4 → 5 := fun ⟨Ψ⟩ => isRepresentable_of_equivalence Ψ
  tfae_have 5 → 1 := fun h => by
    obtain ⟨_, ⟨e⟩⟩ := id h
    exact ⟨(tfae_3_to_2 (tfae_5_to_3 h)).1, constant_of_representableBy e⟩
  tfae_finish

end Grothendieck.Folder140_2Multigalois
