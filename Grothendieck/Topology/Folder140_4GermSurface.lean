/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.Topology.Folder140_4GermGalois
public import Grothendieck.Topology.Folder140_4GermPunctured
import Grothendieck.Attr

/-!
# Folder 140-4, page 247: the coverings of the punctured germ of a surface

For a point `x` of a surface `X`, page 247 says that the category `Rev(D_x*)` of the
coverings of the punctured germ `D_x*` is galoisian with an abelian group, and that the universal
coverings of `D_x*` form a connected groupoid. This file proves it, for a topological surface.

## Main results

* `oneConnected_of_iso`: a germ isomorphic to a `1`-connected germ is `1`-connected;
* `isUniversal_pb`: the inverse image of a universal covering by an isomorphism of germs is
  universal;
* `exists_isUniversal_surface`: `D_x*` has a universal covering;
* `surface_galoisian`: for every `1`-connected germ `T` over `D_x*`, the category of the coverings
  of `D_x*` is equivalent by the fibre functor to that of the sets with an action of `π₁(D_x*, T)`,
  and this group is isomorphic to `ℤ`.

## References

* A. Grothendieck, folder 140-4 (*La Longue Marche à travers la théorie de Galois*), p. 247,
  facsimile; `docs/review/folder-140-inventory.md`
-/

@[expose] public noncomputable section

namespace Grothendieck.Folder140_4Germs

open CategoryTheory Topology Filter Set

universe u

namespace Cov

open SpaceGerm

variable {𝒮 𝒯 : SpaceGerm.{u}} (f : 𝒯 ⟶ 𝒮)

/-! ## The inverse image of the constant coverings -/

/-- The morphism from the constant covering to the inverse image of the constant covering. -/
def constPbRep (F : Type u) : RevRep (constCov 𝒯 F) (pb f (constCov 𝒮 F)) where
  W := pbBase f (constCov 𝒮 F)
  W_mem := (pb f (constCov 𝒮 F)).base_mem
  toFun x := ⟨(⟨x.val.1, x.property⟩, ((repOf f).toFun ⟨x.val.1, x.property.choose⟩, x.val.2)), rfl⟩
  continuous_toFun := Continuous.subtype_mk ((Continuous.subtype_mk
    ((continuous_fst_constCov 𝒯 F).comp continuous_subtypeVal) _).prodMk
      (Continuous.prodMk (X := 𝒮) (Y := Disc F) ((repOf f).continuous_toFun.comp
        (Continuous.subtype_mk ((continuous_fst_constCov 𝒯 F).comp continuous_subtypeVal) _))
          ((continuous_snd_constCov 𝒯 F).comp continuous_subtypeVal))) _
  proj_toFun _ := rfl

/-- The inverse of `constPbRep`. -/
def pbConstRep (F : Type u) : RevRep (pb f (constCov 𝒮 F)) (constCov 𝒯 F) where
  W := univ
  W_mem := univ_mem
  toFun z := (z.val.val.1.val, z.val.val.2.2)
  continuous_toFun := Continuous.prodMk (X := 𝒯) (Y := Disc F)
    (continuous_subtypeVal.comp (continuous_fst.comp
      (continuous_subtypeVal.comp continuous_subtypeVal)))
    ((continuous_snd_constCov 𝒮 F).comp (continuous_snd.comp
      (continuous_subtypeVal.comp continuous_subtypeVal)))
  proj_toFun _ := rfl

/-- The inverse image of a constant covering is constant. -/
def constPbIso (F : Type u) : constCov 𝒯 F ≅ pb f (constCov 𝒮 F) where
  hom := (constPbRep f F).hom
  inv := (pbConstRep f F).hom
  hom_inv_id := (RevRep.hom_eq_iff (f := (constPbRep f F).comp (pbConstRep f F))
    (g := RevRep.id _)).2 ⟨_, (constPbRep f F).W_mem, fun _ hx =>
      ⟨⟨hx, mem_univ _⟩, mem_univ _, rfl⟩⟩
  inv_hom_id := (RevRep.hom_eq_iff (f := (pbConstRep f F).comp (constPbRep f F))
    (g := RevRep.id _)).2 ⟨_, (constPbRep f F).W_mem, fun z hz =>
      ⟨⟨mem_univ _, hz⟩, mem_univ _, Subtype.ext (Prod.ext rfl
        (Prod.ext (congrArg Subtype.val z.property) rfl))⟩⟩

/-- Two morphisms to an inverse image agree if they agree after the projection. -/
lemma comp_pbHom {A A' : Cov 𝒮} {B B' : Cov 𝒯} (h : A ⟶ A') (g : B ⟶ B') (v : B ⟶ pb f A)
    (v' : B' ⟶ pb f A') (H : (Over.map f).map (toOver.map g) ≫ (Over.map f).map (toOver.map v') ≫
      counit f A' = (Over.map f).map (toOver.map v) ≫ counit f A ≫ toOver.map h) :
    g ≫ v' = v ≫ pbHom f h := by
  refine toOver.map_injective (pb_ext f ?_)
  rw [toOver.map_comp, toOver.map_comp, Functor.map_comp, Functor.map_comp, Category.assoc,
    Category.assoc, H]
  exact congrArg (fun k => (Over.map f).map (toOver.map v) ≫ k) (pbHom_counit f h).symm

/-- The inverse image commutes with the functor (48). -/
def constPb : const 𝒯 ≅ const 𝒮 ⋙ pullback f :=
  NatIso.ofComponents (constPbIso f) fun {F F'} g => by
    refine comp_pbHom f ((const 𝒮).map g) ((const 𝒯).map g) (constPbIso f F).hom
      (constPbIso f F').hom (Over.OverMorphism.ext ?_)
    exact Rep.hom_eq_iff.2 ⟨_, preimage_mem_comap (constPbRep f F).W_mem, fun x hx =>
      ⟨⟨mem_univ _, hx, mem_univ _⟩, ⟨hx, mem_univ _, mem_univ _⟩, rfl⟩⟩

variable {f}

/-- A germ isomorphic to a `1`-connected germ is `1`-connected. -/
theorem oneConnected_of_iso (e : 𝒯 ≅ 𝒮) (h : OneConnected 𝒮) : OneConnected 𝒯 := by
  have h1 : (const 𝒮).IsEquivalence := h
  have h2 := pullback_isEquivalence e.hom
  exact Functor.isEquivalence_of_iso (constPb e.hom).symm

/-- The inverse image of a universal covering by an isomorphism of germs is universal. -/
theorem isUniversal_pb [IsIso f] {X : Cov 𝒮} (hX : IsUniversal X) : IsUniversal (pb f X) := by
  have h1 := isIso_counit f X
  have h2 : IsIso (pbSnd f X).hom := inferInstanceAs (IsIso ((Over.forget 𝒮).map (counit f X)))
  refine ⟨oneConnected_of_iso (asIso (pbSnd f X).hom) hX.1, ?_⟩
  refine mem_of_superset ((repOf f).preimage_mem _ (inter_mem hX.2 X.base_mem)) ?_
  rintro t ⟨h, ⟨x, hx⟩, h'⟩
  exact ⟨⟨(⟨t, h, h'⟩, x), Subtype.ext hx.symm⟩, rfl⟩

/-! ## The surfaces -/

/-- The exponential is a universal covering of the punctured germ of `ℂ` at `0`. -/
@[montpellier "140-4, 247"]
theorem isUniversal_expCov : IsUniversal expCov := by
  refine ⟨oneConnected_expCov, mem_of_superset univ_mem fun z _ => ?_⟩
  exact ⟨Complex.log z.val, Subtype.ext (Complex.exp_log z.property)⟩

section Surface

variable (X : Type) [TopologicalSpace X] [ChartedSpace ℂ X] (x : X)

/-- The isomorphism of `D_x*` with the punctured germ of `ℂ` at `0` defined by a chart. -/
def surfaceIso : residual X {x} ≅ punctured :=
  residualIso ((chartAt ℂ x).trans (Homeomorph.addRight (-chartAt ℂ x x)).toOpenPartialHomeomorph)
    (x := x) (by simp) (by simp)

/-- Page 247: the punctured germ `D_x*` of a surface has a universal covering. -/
@[montpellier "140-4, 247"]
theorem exists_isUniversal_surface : ∃ D : Cov (residual X {x}), IsUniversal D :=
  ⟨pb (surfaceIso X x).hom expCov, isUniversal_pb isUniversal_expCov⟩

/-- Page 247: for a point `x` of a surface `X`, the category `Rev(D_x*)` is galoisian, with an
abelian group. For every `1`-connected germ `T` over `D_x*`, the fibre functor is an
equivalence with the category of the sets with an action of `π₁(D_x*, T)`, and this group is
isomorphic to `ℤ`. -/
@[montpellier "140-4, 247"]
theorem surface_galoisian (T : Over (residual X {x})) (hT : OneConnected T.left) :
    (actBy (MonoidHom.id (piOne T))).IsEquivalence ∧ Nonempty (piOne T ≃* Multiplicative ℤ) := by
  obtain ⟨D, hD⟩ := exists_isUniversal_surface X x
  refine ⟨fibre_isEquivalence hD hT, ?_⟩
  let f := (surfaceIso X x).inv
  let T' : Over (residual X {x}) := (Over.map f).obj (toOver.obj expCov)
  obtain ⟨j⟩ := hD.exists_lift hT
  obtain ⟨j'⟩ := hD.exists_lift (T := T') oneConnected_expCov
  exact ⟨(autEquivPiOne hD hT j).symm.trans
    ((autEquivPiOne hD (T := T') oneConnected_expCov j').trans
      ((piOneOfIso f _).trans piOnePunctured))⟩

end Surface

end Cov

end Grothendieck.Folder140_4Germs
