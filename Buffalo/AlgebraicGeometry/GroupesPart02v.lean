/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
import Grothendieck.Attr

/-!
# Buffalo lectures, algebraic groups, part 2: open morphisms and inverse limits

Entry `3ULFIl_2Wis-976` of `docs/buffalo-groupes/index.tex` (session of 11 July 1973).

## Main results

* `isOpenMap_of_isLimit`: the limit of a cofiltered system of `S`-schemes, open over `S`, with
  affine transition morphisms which are dominant on the fibres above `S`, is open over `S`.

## Implementation notes

An open set of the limit is locally the inverse image of an affine open set `V` of some `X_i`. Its
image in `S` is the image of `V`: the part of the limit above `V` and a point `s` of the image of
`V` is a limit of non-empty affine schemes, hence is not empty.

## References

* the Buffalo lectures on algebraic groups (1973), video `3ULFIl_2Wis`
-/

@[expose] public section

namespace Buffalo.Groupes.Part02

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology

universe u

variable {I : Type u} [Category.{u} I] [IsCofiltered I] {S : Scheme.{u}} (D : I ⥤ Scheme.{u})
  (t : D ⟶ (Functor.const I).obj S) (c : Cone D) (hc : IsLimit c)
  [∀ {i j} (f : i ⟶ j), IsAffineHom (D.map f)]

include hc in
/-- A morphism `W → X_i` from an affine scheme lifts, at some point, to the limit, if it does so to
each `X_j` above `X_i`. -/
theorem exists_point_of_isLimit {i : I} {W : Scheme.{u}} [IsAffine W] (w : W ⟶ D.obj i)
    (h : ∀ (j : I) (f : j ⟶ i), ∃ (y : D.obj j) (z : W), D.map f y = w z) :
    ∃ (x : c.pt) (z : W), c.π.app i x = w z := by
  let D' : Over i ⥤ Scheme.{u} := Over.post D ⋙ Over.pullback w ⋙ Over.forget _
  let c' : Cone D' := (Over.pullback w ⋙ Over.forget _).mapCone ((Over.conePost _ _).obj c)
  have := IsCofiltered.isConnected (C := I)
  let hc' : IsLimit c' :=
    isLimitOfPreserves (Over.pullback w ⋙ Over.forget _) (Over.isLimitConePost _ hc)
  have h1 : ∀ j, IsAffine (D'.obj j) := fun j ↦ by
    change IsAffine (pullback (D.map j.hom) w)
    have : IsAffineHom (pullback.snd (D.map j.hom) w) := inferInstance
    exact isAffine_of_isAffineHom (pullback.snd (D.map j.hom) w)
  have h2 : ∀ {j j'} (f : j ⟶ j'), IsAffineHom (D'.map f) := fun f ↦ inferInstance
  have h3 : ∀ j, Nonempty (D'.obj j) := fun j ↦ by
    obtain ⟨y, z, hyz⟩ := h j.left j.hom
    obtain ⟨p, -, -⟩ := Scheme.Pullback.exists_preimage_pullback y z hyz
    exact ⟨p⟩
  obtain ⟨p⟩ := Scheme.nonempty_of_isLimit D' c' hc'
  change (pullback (c.π.app i) w : Scheme.{u}) at p
  refine ⟨pullback.fst (c.π.app i) w p, pullback.snd (c.π.app i) w p, ?_⟩
  rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, pullback.condition]

include hc in
/-- 3ULFIl_2Wis-976 (0:16:16) [prop] Let `X` be the limit of a cofiltered system of `S`-schemes
`X_i` (with affine transition morphisms) such that the morphisms `X_i → S` are open and that the
transition morphisms are dominant on each fibre above `S`. Then `X → S` is open. -/
@[buffalo "3ULFIl_2Wis-976"]
theorem isOpenMap_of_isLimit (ho : ∀ i, IsOpenMap (t.app i))
    (hd : ∀ {i j : I} (f : i ⟶ j) (s : S),
      t.app j ⁻¹' {s} ⊆ closure (D.map f '' (t.app i ⁻¹' {s})))
    (g : c.pt ⟶ S) (hg : ∀ i, c.π.app i ≫ t.app i = g) : IsOpenMap g := by
  rw [isOpenMap_iff_nhds_le]
  intro x N hN
  obtain ⟨U, hU, hUo, hxU⟩ := mem_nhds_iff.1 (Filter.mem_map.1 hN)
  obtain ⟨_, ⟨_, ⟨i, V, hV, rfl⟩, rfl⟩, hxV, hVU⟩ :=
    (isBasis_preimage_isAffineOpen D c hc).exists_subset_of_mem_open hxU hUo
  obtain ⟨_, ⟨S₀, hS₀, rfl⟩, hxS₀, -⟩ :=
    S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (g x)) isOpen_univ
  have hx : t.app i (c.π.app i x) = g x := by rw [← hg i, Scheme.Hom.comp_apply]
  obtain ⟨_, ⟨V₁, hV₁, rfl⟩, hxV₁, hVV₁⟩ :=
    (D.obj i).isBasis_affineOpens.exists_subset_of_mem_open
      (show c.π.app i x ∈ (V ⊓ t.app i ⁻¹ᵁ S₀ : (D.obj i).Opens) from
        ⟨hxV, by
          change t.app i (c.π.app i x) ∈ S₀
          rwa [hx]⟩) (V ⊓ t.app i ⁻¹ᵁ S₀).isOpen
  refine Filter.mem_of_superset ((ho i V₁ V₁.isOpen).mem_nhds ⟨_, hxV₁, hx⟩) ?_
  rintro s ⟨v, hv, rfl⟩
  -- the fibre of `V₁` above the point
  let ιS : (S₀ : Scheme.{u}) ⟶ S := Scheme.Opens.ι S₀
  let ιV : (V₁ : Scheme.{u}) ⟶ D.obj i := Scheme.Opens.ι V₁
  let s := t.app i v
  let a : (V₁ : Scheme.{u}) ⟶ S₀ := IsOpenImmersion.lift ιS (ιV ≫ t.app i) (by
    rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
      show Set.range ιS = S₀ from Scheme.Opens.range_ι S₀,
      show Set.range ιV = V₁ from Scheme.Opens.range_ι V₁]
    exact Set.image_subset_iff.2 fun y hy ↦ (hVV₁ hy).2)
  have ha : a ≫ ιS = ιV ≫ t.app i := IsOpenImmersion.lift_fac _ _ _
  have : IsAffine (V₁ : Scheme.{u}) := hV₁
  have : IsAffine (S₀ : Scheme.{u}) := hS₀
  let v' : (V₁ : Scheme.{u}) := ⟨v, hv⟩
  let W : Scheme.{u} := a.fiber (a v')
  have hW : IsAffine W := by
    have : IsAffineHom (a.fiberToSpecResidueField (a v')) := by
      change IsAffineHom (pullback.snd _ _)
      infer_instance
    exact isAffine_of_isAffineHom (a.fiberToSpecResidueField (a v'))
  have hv' : ιS (a v') = s := by
    rw [← Scheme.Hom.comp_apply, ha, Scheme.Hom.comp_apply]
    rfl
  obtain ⟨y, z, hyz⟩ := exists_point_of_isLimit D c hc (a.fiberι (a v') ≫ ιV) (by
    intro j f
    obtain ⟨_, hy, y, hys, rfl⟩ := mem_closure_iff.1 (hd f s (show v ∈ t.app i ⁻¹' {s} from rfl))
      V₁ V₁.isOpen hv
    have h1 : t.app i (D.map f y) = s := by
      have := t.naturality f
      rw [← Scheme.Hom.comp_apply, this]
      exact hys
    have h2 : (⟨D.map f y, hy⟩ : (V₁ : Scheme.{u})) ∈ Set.range (a.fiberι (a v')) := by
      rw [Scheme.Hom.range_fiberι]
      refine ιS.isEmbedding.injective ?_
      have h3 : ∀ z, ιS (a z) = t.app i (ιV z) := fun z ↦ by
        rw [← Scheme.Hom.comp_apply, ha, Scheme.Hom.comp_apply]
      exact ((h3 _).trans h1).trans hv'.symm
    obtain ⟨z, hz⟩ := h2
    refine ⟨y, z, ?_⟩
    rw [Scheme.Hom.comp_apply, hz]
    rfl)
  have h3 : c.π.app i y ∈ V₁ := by
    rw [hyz, Scheme.Hom.comp_apply]
    exact (a.fiberι (a v') z).property
  have h4 : g y = s := by
    rw [← hg i, Scheme.Hom.comp_apply, hyz, Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, ← ha,
      Scheme.Hom.comp_apply, ← hv']
    exact congrArg _ ((a.range_fiberι (a v')).le ⟨z, rfl⟩)
  have h5 : y ∈ g ⁻¹' N := hU (hVU (hVV₁ h3).1)
  change s ∈ N
  rw [← h4]
  exact h5

end Buffalo.Groupes.Part02
