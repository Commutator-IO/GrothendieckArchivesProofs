/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.ToposPart02b
public import Buffalo.Topology.FibreFunctors
import Grothendieck.Attr

/-!
# Buffalo, topos theory: torsors under a sheaf of groups

A torsor under a group object `G` of a category with finite products is an object `P` with an
action of `G` such that `G × P → P × P` is an isomorphism and `P → 1` an epimorphism
(`IsTorsorObj`). A functor which commutes with finite products and preserves epimorphisms sends
torsors to torsors; on a space, a sheaf with an action of a sheaf of groups is a torsor if and only
if its stalks are; and a torsor is trivial if and only if it has a global section.

## Main results

* `IsTorsorObj.map`, `pullback_torsor`: the inverse image of a `G`-torsor is an `f^*G`-torsor.
* `torsor_iff_stalks`: a `G`-sheaf is a torsor if and only if its stalks are.
* `trivial_iff_section`: a torsor is trivial if and only if it has a global section.

## References

* Alexander Grothendieck, *Topos theory*, course at SUNY Buffalo, 1973.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory TopologicalSpace Opposite

noncomputable section

universe v₁ v₂ u₁ u₂ u

namespace Buffalo.Topos.Torsor

open Buffalo.Topos Buffalo.Topos.Part02 Buffalo.Topos.Etale

section General

variable {C : Type u₁} [Category.{v₁} C] [CartesianMonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [CartesianMonoidalCategory D]

open scoped Obj

/-- The action of `F(G)` on `F(P)` defined by an action of `G` on `P`, for a functor `F` which
commutes with finite products. -/
def mapAct (F : C ⥤ D) [F.Monoidal] {G P : C} (act : G ⊗ P ⟶ P) : F.obj G ⊗ F.obj P ⟶ F.obj P :=
  Functor.LaxMonoidal.μ F G P ≫ F.map act

lemma lift_mapAct (F : C ⥤ D) [F.Monoidal] {G P : C} (act : G ⊗ P ⟶ P) :
    lift (mapAct F act) (snd (F.obj G) (F.obj P)) ≫ Functor.LaxMonoidal.μ F P P =
      Functor.LaxMonoidal.μ F G P ≫ F.map (lift act (snd G P)) := by
  rw [← cancel_mono (Functor.OplaxMonoidal.δ F P P), Category.assoc, Functor.Monoidal.μ_δ,
    Category.comp_id]
  apply CartesianMonoidalCategory.hom_ext
  · simp [mapAct]
  · simp

/-- A functor which commutes with finite products and preserves epimorphisms sends a `G`-torsor to
an `F(G)`-torsor. -/
theorem _root_.Buffalo.Topos.Part02.IsTorsorObj.map (F : C ⥤ D) [F.Monoidal]
    [F.PreservesEpimorphisms] {G P : C} [GrpObj G] {act : G ⊗ P ⟶ P} (h : IsTorsorObj G P act) :
    IsTorsorObj (F.obj G) (F.obj P) (mapAct F act) where
  one_act := by
    have h1 := congrArg F.map h.one_act
    simp only [Functor.map_comp, CategoryTheory.Functor.map_id] at h1
    rw [← h1, ← Functor.LaxMonoidal.left_unitality_inv]
    simp [mapAct]
  mul_act := by
    have h1 := congrArg F.map h.mul_act
    simp only [Functor.map_comp] at h1
    simp only [mapAct, Functor.obj.μ_def, comp_whiskerRight, Category.assoc,
      Functor.LaxMonoidal.μ_natural_left_assoc, h1, MonoidalCategory.whiskerLeft_comp,
      Functor.LaxMonoidal.μ_natural_right_assoc]
    rw [Functor.LaxMonoidal.associativity_assoc]
  isIso := by
    have := h.isIso
    have h2 : IsIso (lift (mapAct F act) (snd (F.obj G) (F.obj P)) ≫
        Functor.LaxMonoidal.μ F P P) := by
      rw [lift_mapAct]; infer_instance
    exact IsIso.of_isIso_comp_right _ (Functor.LaxMonoidal.μ F P P)
  epi := by
    have := h.epi
    have h2 : toUnit (F.obj P) = F.map (toUnit P) ≫ Functor.OplaxMonoidal.η F :=
      toUnit_unique _ _
    rw [h2]
    infer_instance

/-- A `G`-torsor `P` is trivial if it is isomorphic, with its action, to `G` acting on itself by
left translations. -/
def IsTrivialTorsor (G P : C) [GrpObj G] (act : G ⊗ P ⟶ P) : Prop :=
  ∃ e : G ≅ P, G ◁ e.hom ≫ act = MonObj.mul ≫ e.hom

variable {G P : C} [GrpObj G] {act : G ⊗ P ⟶ P}

/-- The map `g ↦ g s` defined by a global section `s` of `P`. -/
def orbitMap (act : G ⊗ P ⟶ P) (s : 𝟙_ C ⟶ P) : G ⟶ P := lift (𝟙 G) (toUnit G ≫ s) ≫ act

omit [GrpObj G] in
lemma comp_orbitMap (act : G ⊗ P ⟶ P) (s : 𝟙_ C ⟶ P) {T : C} (g : T ⟶ G) :
    g ≫ orbitMap act s = lift g (toUnit T ≫ s) ≫ act := by
  rw [orbitMap, comp_lift_assoc, Category.comp_id, ← Category.assoc, toUnit_unique (g ≫ toUnit G)]

lemma isIso_orbitMap (h : IsTorsorObj G P act) (s : 𝟙_ C ⟶ P) : IsIso (orbitMap act s) := by
  have := h.isIso
  rw [isIso_iff_yoneda_map_bijective]
  intro T
  refine ⟨fun a b hab => ?_, fun p => ?_⟩
  · have hab' : lift a (toUnit T ≫ s) ≫ act = lift b (toUnit T ≫ s) ≫ act := by
      rw [← comp_orbitMap, ← comp_orbitMap]; exact hab
    have h1 : lift a (toUnit T ≫ s) = lift b (toUnit T ≫ s) := by
      rw [← cancel_mono (lift act (snd G P)), comp_lift, comp_lift, hab', lift_snd, lift_snd]
    simpa using congrArg (· ≫ fst G P) h1
  · let q := lift p (toUnit T ≫ s) ≫ inv (lift act (snd G P))
    have hq : q ≫ lift act (snd G P) = lift p (toUnit T ≫ s) := by
      rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    have h1 : q ≫ act = p := by simpa using congrArg (· ≫ fst P P) hq
    have h2 : q ≫ snd G P = toUnit T ≫ s := by simpa using congrArg (· ≫ snd P P) hq
    refine ⟨q ≫ fst G P, ?_⟩
    change (q ≫ fst G P) ≫ orbitMap act s = p
    rw [comp_orbitMap, ← h2, ← comp_lift, lift_fst_snd, Category.comp_id, h1]

/-- URU5jgTvjhU-9530 (2:38:50) [prop] A torsor is trivial, that is isomorphic to `G` acting on
itself by translations, if and only if it has a global section. -/
@[buffalo "URU5jgTvjhU-9530"]
theorem trivial_iff_section (h : IsTorsorObj G P act) :
    IsTrivialTorsor G P act ↔ Nonempty (𝟙_ C ⟶ P) := by
  refine ⟨fun ⟨e, _⟩ => ⟨MonObj.one ≫ e.hom⟩, fun ⟨s⟩ => ?_⟩
  have := isIso_orbitMap h s
  refine ⟨asIso (orbitMap act s), ?_⟩
  change G ◁ orbitMap act s ≫ act = MonObj.mul ≫ orbitMap act s
  have h1 : G ◁ orbitMap act s =
      lift (𝟙 _) (toUnit (G ⊗ G) ≫ s) ≫ (α_ G G P).hom ≫ G ◁ act := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp only [whiskerLeft_snd, Category.assoc]
      rw [comp_orbitMap]
      have h2 : (α_ G G P).hom ≫ snd G (G ⊗ P) = snd G G ▷ P := by
        apply CartesianMonoidalCategory.hom_ext <;> simp
      rw [← Category.assoc (α_ G G P).hom, h2, lift_whiskerRight_assoc, Category.id_comp]
  rw [h1, Category.assoc, Category.assoc, ← h.mul_act, comp_orbitMap, ← Category.assoc]
  congr 1
  apply CartesianMonoidalCategory.hom_ext <;> simp

end General

section Sheaves

variable {X Y : TopCat.{u}}

-- On sheaves of sets, only the monoidal structure given by finite products is used.
attribute [-instance] ObjectProperty.fullMonoidalSubcategory

/-- The stalk functor on sheaves of sets. -/
abbrev stalkAt (X : TopCat.{u}) (x : X) : TopCat.Sheaf (Type u) X ⥤ Type u :=
  TopCat.Sheaf.forget (Type u) X ⋙ TopCat.Presheaf.stalkFunctor (Type u) x

instance (x : X) : PreservesFiniteLimits (stalkAt X x) := Equivariant.stalk_preservesFiniteLimits x

/-- The stalk functors commute with finite products. -/
instance stalkMonoidal (x : X) : (stalkAt X x).Monoidal :=
  Functor.Monoidal.ofChosenFiniteProducts _

instance (x : X) : (stalkAt X x).PreservesEpimorphisms where
  preserves φ hφ := (epi_iff_surjective _).2 ((Part01.sheaf_epi_iff_stalks φ).1 hφ x)

lemma isIso_of_stalks {F G : TopCat.Sheaf (Type u) X} (φ : F ⟶ G)
    (h : ∀ x, IsIso ((stalkAt X x).map φ)) : IsIso φ := by
  have (x : X) : IsIso ((TopCat.Presheaf.stalkFunctor (Type u) x).map φ.hom) := h x
  exact TopCat.Presheaf.isIso_of_stalkFunctor_map_iso φ

open scoped Obj

/-- URU5jgTvjhU-9338 (2:35:38) [def] A torsor under a sheaf of groups `G` on a space is a `G`-sheaf
`P` such that `G × P → P × P` is an isomorphism and `P → 1` an epimorphism of sheaves; the sets
`P(U)` may be empty. -/
@[buffalo "URU5jgTvjhU-9338"]
abbrev IsSheafTorsor (G P : TopCat.Sheaf (Type u) X) [GrpObj G] (act : G ⊗ P ⟶ P) : Prop :=
  IsTorsorObj G P act

/-- URU5jgTvjhU-9402 (2:36:42) [prop] A sheaf of sets `P` with an action of a sheaf of groups `G` is
a `G`-torsor if and only if each stalk `P_x` is a `G_x`-torsor. (That a morphism of sheaves is an
epimorphism if and only if it is one on stalks is `Part01.sheaf_epi_iff_stalks`.) -/
@[buffalo "URU5jgTvjhU-9402"]
theorem torsor_iff_stalks (G P : TopCat.Sheaf (Type u) X) [GrpObj G] (act : G ⊗ P ⟶ P)
    (h₁ : (λ_ P).inv ≫ (MonObj.one ▷ P) ≫ act = 𝟙 P)
    (h₂ : (MonObj.mul ▷ P) ≫ act = (α_ G G P).hom ≫ (G ◁ act) ≫ act) :
    IsSheafTorsor G P act ↔ ∀ x : X, IsTorsorObj ((stalkAt X x).obj G) ((stalkAt X x).obj P)
      (mapAct (stalkAt X x) act) := by
  refine ⟨fun h x => h.map _, fun h => ⟨h₁, h₂, ?_, ?_⟩⟩
  · refine isIso_of_stalks _ fun x => ?_
    have := (h x).isIso
    have h3 := lift_mapAct (stalkAt X x) act
    have h4 : IsIso (Functor.LaxMonoidal.μ (stalkAt X x) G P ≫
        (stalkAt X x).map (lift act (snd G P))) := by
      rw [← h3]; infer_instance
    exact IsIso.of_isIso_comp_left (Functor.LaxMonoidal.μ (stalkAt X x) G P) _
  · refine (Part01.sheaf_epi_iff_stalks _).2 fun x => ?_
    have h3 := (epi_iff_surjective _).1 (h x).epi
    intro t
    have h5 : (stalkAt X x).map (toUnit P) = toUnit _ ≫ Functor.LaxMonoidal.ε (stalkAt X x) := by
      rw [← cancel_mono (Functor.OplaxMonoidal.η (stalkAt X x))]
      exact toUnit_unique _ _
    obtain ⟨a, ha⟩ := h3 ((Functor.OplaxMonoidal.η (stalkAt X x)) t)
    refine ⟨a, ?_⟩
    refine (ConcreteCategory.congr_hom h5 a).trans ?_
    refine (congrArg (Functor.LaxMonoidal.ε (stalkAt X x)) ha).trans ?_
    exact ConcreteCategory.congr_hom (Functor.Monoidal.η_ε (stalkAt X x)) t

/-- The inverse image functor commutes with finite products. -/
instance pullbackMonoidal (f : X ⟶ Y) : (TopCat.Sheaf.pullback (Type u) f).Monoidal :=
  Functor.Monoidal.ofChosenFiniteProducts _

/-- URU5jgTvjhU-21139 (5:52:19) [prop] `f^*` commutes with finite limits and colimits; so the
inverse image of a `G`-torsor is an `f^*G`-torsor. -/
@[buffalo "URU5jgTvjhU-21139"]
theorem pullback_torsor (f : X ⟶ Y) {G P : TopCat.Sheaf (Type u) Y} [GrpObj G] {act : G ⊗ P ⟶ P}
    (h : IsTorsorObj G P act) :
    IsTorsorObj ((TopCat.Sheaf.pullback (Type u) f).obj G)
      ((TopCat.Sheaf.pullback (Type u) f).obj P)
      (mapAct (TopCat.Sheaf.pullback (Type u) f) act) :=
  have := (TopCat.Sheaf.pullbackPushforwardAdjunction (Type u) f).isLeftAdjoint
  h.map _

end Sheaves

end Buffalo.Topos.Torsor
