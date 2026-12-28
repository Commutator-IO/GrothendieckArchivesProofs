/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.AlgebraicGeometry.GroupesPart03Stacks
public import Buffalo.AlgebraicGeometry.GroupesPart03g
import Grothendieck.Attr

/-!
# Buffalo, algebraic groups, Part 03: products of open sets in a group scheme

Entries `3ULFIl_2Wis-14584`, `-14648`, `-14734` and `-14802` of `docs/buffalo-groupes/index.tex`,
for the trivial torsor `X = G` with `G` locally of finite type over a field.

## Main results

* `mulSet_isClopen`: for `U`, `V` open in `G`, the product `U V` is open and closed.
* `mulSet_specializes`, `connectedComponent_subset_mulSet`: `U V` is stable under specialization and
  is a union of connected components of `G`.
* `exists_clopen_compact`: `G` is a union of open and closed quasi-compact subsets.

## Implementation notes

The product `U V` is the image of `U × V`, a subset of the scheme `G × G`, under the multiplication.
Over an algebraically closed field, a rational point `z` of the component of a rational point
`u v` of `U V` is again a product, because the open sets `U` and `z V⁻¹` both meet the irreducible
component of `u`.

## References

* the Buffalo lectures on algebraic groups (1973), video `3ULFIl_2Wis`
-/

@[expose] public section

namespace Buffalo.Groupes.Part03

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
  TopologicalSpace Topology

universe u

variable {k : Type u} [Field k]

/-- The product `U V` of two subsets of a group scheme: the image under the multiplication
`G × G → G` of the set of points whose projections lie in `U` and `V`. -/
noncomputable def mulSet (G : Over (Spec (.of k))) [GrpObj G] (U V : Set G.left) : Set G.left :=
  μ[G].left '' ((fst G G).left ⁻¹' U ∩ (snd G G).left ⁻¹' V)

theorem mulSet_isOpen (G : Over (Spec (.of k))) [GrpObj G] {U V : Set G.left} (hU : IsOpen U)
    (hV : IsOpen V) : IsOpen (mulSet G U V) :=
  mul_isOpenMap_general G _ ((hU.preimage (fst G G).left.continuous).inter
    (hV.preimage (snd G G).left.continuous))

theorem pt_mul_mem {G : Over (Spec (.of k))} [GrpObj G] {U V : Set G.left}
    {u v : 𝟙_ (Over (Spec (.of k))) ⟶ G} (hu : pt u ∈ U) (hv : pt v ∈ V) :
    pt (u * v) ∈ mulSet G U V := by
  refine ⟨pt (lift u v), ⟨?_, ?_⟩, ?_⟩
  · change (fst G G).left (pt (lift u v)) ∈ U
    rwa [← pt_comp, lift_fst]
  · change (snd G G).left (pt (lift u v)) ∈ V
    rwa [← pt_comp, lift_snd]
  · rw [← pt_comp, Hom.mul_def]

/-- Over an algebraically closed field, `U V` contains the connected component of each of its
points. -/
theorem component_subset_of_isAlgClosed [IsAlgClosed k] (G : Grp (Over (Spec (.of k))))
    [LocallyOfFiniteType G.X.hom] {U V : Set G.X.left} (hU : IsOpen U) (hV : IsOpen V)
    {x : G.X.left} (hx : x ∈ mulSet G.X U V) : connectedComponent x ⊆ mulSet G.X U V := by
  have hJ := LocallyOfFiniteType.jacobsonSpace G.X.hom
  have hG2 : LocallyOfFiniteType (G.X ⊗ G.X).hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.fst G.X.hom G.X.hom ≫ G.X.hom))
  have hJ2 := LocallyOfFiniteType.jacobsonSpace (G.X ⊗ G.X).hom
  have hW := mulSet_isOpen G.X hU hV
  have hC : IsOpen (connectedComponent x) := (component_irreducible G x).2.2
  obtain ⟨w, ⟨hwC, hwW⟩, hwc⟩ := nonempty_inter_closedPoints
    (Z := connectedComponent x ∩ mulSet G.X U V) ⟨x, mem_connectedComponent, hx⟩
    (hC.inter hW).isLocallyClosed
  obtain ⟨w₀, rfl⟩ := exists_pt hwc
  obtain ⟨q, hq, hqw⟩ := hwW
  obtain ⟨q', ⟨hq'w, hq'⟩, hqc⟩ := nonempty_inter_closedPoints
    (Z := μ[G.X].left ⁻¹' {pt w₀} ∩ ((fst G.X G.X).left ⁻¹' U ∩ (snd G.X G.X).left ⁻¹' V))
    ⟨q, hqw, hq⟩ (((isClosed_pt w₀).preimage μ[G.X].left.continuous).isLocallyClosed.inter
      ((hU.preimage (fst G.X G.X).left.continuous).inter
        (hV.preimage (snd G.X G.X).left.continuous)).isLocallyClosed)
  obtain ⟨q₀, rfl⟩ := exists_pt hqc
  let u := q₀ ≫ fst G.X G.X
  let v := q₀ ≫ snd G.X G.X
  have hu : pt u ∈ U := by
    rw [pt_comp]
    exact hq'.1
  have hv : pt v ∈ V := by
    rw [pt_comp]
    exact hq'.2
  have huv : u * v = w₀ := by
    refine pt_injective ?_
    have h : lift u v = q₀ := by
      rw [← comp_lift, lift_fst_snd, Category.comp_id]
    rw [Hom.mul_def, h, pt_comp]
    exact hq'w
  by_contra hnot
  obtain ⟨z, hz, hzc⟩ := nonempty_inter_closedPoints
    (Z := connectedComponent x ∩ (mulSet G.X U V)ᶜ)
    (by
      obtain ⟨z, hz, hz'⟩ := Set.not_subset.mp hnot
      exact ⟨z, hz, hz'⟩)
    (hC.isLocallyClosed.inter hW.isClosed_compl.isLocallyClosed)
  obtain ⟨z₀, rfl⟩ := exists_pt hzc
  refine hz.2 ?_
  -- `z v⁻¹` lies in the component of `u`
  have h1 : pt (z₀ * v⁻¹) ∈ connectedComponent (pt u) := by
    have h2 := (isPreconnected_connectedComponent (x := x)).image _
      (rightTranslation v⁻¹).left.continuous.continuousOn
    refine h2.subset_connectedComponent ⟨pt w₀, hwC, ?_⟩ ⟨pt z₀, hz.1, ?_⟩
    · rw [← pt_comp, comp_rightTranslation, ← huv, mul_inv_cancel_right]
    · rw [← pt_comp, comp_rightTranslation]
  -- the open set of the `g` with `g⁻¹ z ∈ V`
  let φ : G.X ⟶ G.X := ι[G.X] ≫ rightTranslation z₀
  have hφ : ∀ a : 𝟙_ (Over (Spec (.of k))) ⟶ G.X, φ.left (pt a) = pt (a⁻¹ * z₀) := fun a ↦ by
    rw [← pt_comp, ← Category.assoc, comp_rightTranslation, Hom.inv_def]
  have hirr := (component_irreducible G (pt u)).1
  have hO : IsOpen (φ.left ⁻¹' V) := hV.preimage φ.left.continuous
  have h3 : (connectedComponent (pt u) ∩ (U ∩ φ.left ⁻¹' V)).Nonempty := by
    refine hirr.2 U (φ.left ⁻¹' V) hU hO ⟨pt u, mem_connectedComponent, hu⟩
      ⟨pt (z₀ * v⁻¹), h1, ?_⟩
    rw [Set.mem_preimage, hφ, mul_inv_rev, inv_inv, inv_mul_cancel_right]
    exact hv
  obtain ⟨y, ⟨hyU, hyV⟩, hyc⟩ := nonempty_inter_closedPoints
    (h3.mono Set.inter_subset_right) (hU.inter hO).isLocallyClosed
  obtain ⟨u', rfl⟩ := exists_pt hyc
  rw [Set.mem_preimage, hφ] at hyV
  have h4 := pt_mul_mem hyU hyV
  rwa [mul_inv_cancel_left] at h4

/-- A set which contains the connected components of its points is closed, when these components
are open. -/
theorem isClosed_of_component_subset {X : Type*} [TopologicalSpace X] {W : Set X}
    (ho : ∀ x : X, IsOpen (connectedComponent x)) (hW : ∀ x ∈ W, connectedComponent x ⊆ W) :
    IsClosed W := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  refine fun x hx ↦ Filter.mem_of_superset ((ho x).mem_nhds mem_connectedComponent) ?_
  intro y hy hyW
  refine hx (hW y hyW ?_)
  rw [← connectedComponent_eq hy]
  exact mem_connectedComponent

variable (G : Grp (Over (Spec (.of k)))) [LocallyOfFiniteType G.X.hom]

/-- 3ULFIl_2Wis-14734 (4:05:34) [prop] **If `G` is locally of finite type over a field and `U`, `V`
are open in `G`, the product `U V` is closed**, as well as open. (The case `X = G` of the trivial
torsor.) -/
@[buffalo "3ULFIl_2Wis-14734"]
theorem mulSet_isClopen {U V : Set G.X.left} (hU : IsOpen U) (hV : IsOpen V) :
    IsClopen (mulSet G.X U V) := by
  refine ⟨?_, mulSet_isOpen G.X hU hV⟩
  let Ω := AlgebraicClosure k
  let g : Spec (.of Ω) ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k Ω))
  let F := Over.pullback g
  let GΩ : Grp (Over (Spec (.of Ω))) := F.mapGrp.obj G
  have hf : LocallyOfFiniteType GΩ.X.hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd G.X.hom g))
  let π : GΩ.X.left ⟶ G.X.left := pullback.fst G.X.hom g
  let π₂ : (F.obj (G.X ⊗ G.X)).left ⟶ (G.X ⊗ G.X).left := pullback.fst (G.X ⊗ G.X).hom g
  have hg : IsIntegralHom g := by
    rw [IsIntegralHom.SpecMap_iff]
    exact algebraMap_isIntegral_iff.mpr inferInstance
  have h1 : Surjective g := ⟨fun y ↦ ⟨default, Subsingleton.elim (α := PrimeSpectrum k) _ _⟩⟩
  have h2 : Surjective π₂ := fst_mem @Surjective (G.X ⊗ G.X).hom g h1
  have h3 : IsIntegralHom π := fst_mem @IsIntegralHom G.X.hom g hg
  -- compatibility of `π` with the projections and the multiplication
  have hπ : ∀ (f : G.X ⊗ G.X ⟶ G.X) y, π ((F.map f).left y) = f.left (π₂ y) := fun f y ↦ by
    have h := (isPullback_baseChange f g).w
    exact ((Scheme.Hom.comp_apply _ _ _).symm.trans congr($(h.symm) y)).trans
      (Scheme.Hom.comp_apply _ _ _)
  let L : GΩ.X ⊗ GΩ.X ⟶ F.obj (G.X ⊗ G.X) := Functor.LaxMonoidal.μ F G.X G.X
  have hL0 : IsIso L := inferInstanceAs (IsIso (Functor.LaxMonoidal.μ F G.X G.X))
  have hL : IsIso L.left := inferInstanceAs (IsIso ((Over.forget _).map L))
  have hfst : ∀ y, (F.map (fst G.X G.X)).left (L.left y) = (fst GΩ.X GΩ.X).left y := fun y ↦ by
    have h : L ≫ F.map (fst G.X G.X) = fst GΩ.X GΩ.X := Functor.Monoidal.μ_fst F G.X G.X
    rw [← h]
    exact (Scheme.Hom.comp_apply _ _ _).symm
  have hsnd : ∀ y, (F.map (snd G.X G.X)).left (L.left y) = (snd GΩ.X GΩ.X).left y := fun y ↦ by
    have h : L ≫ F.map (snd G.X G.X) = snd GΩ.X GΩ.X := Functor.Monoidal.μ_snd F G.X G.X
    rw [← h]
    exact (Scheme.Hom.comp_apply _ _ _).symm
  have hmul : ∀ y, (F.map μ[G.X]).left (L.left y) = μ[GΩ.X].left y := fun y ↦ by
    have h : μ[GΩ.X] = L ≫ F.map μ[G.X] := rfl
    rw [h]
    exact (Scheme.Hom.comp_apply _ _ _).symm
  have key : mulSet G.X U V = π '' mulSet GΩ.X (π ⁻¹' U) (π ⁻¹' V) := by
    ext w
    constructor
    · rintro ⟨q, ⟨hqU, hqV⟩, rfl⟩
      obtain ⟨y, rfl⟩ := π₂.surjective q
      obtain ⟨y, rfl⟩ := L.left.surjective y
      refine ⟨μ[GΩ.X].left y, ⟨y, ⟨?_, ?_⟩, rfl⟩, ?_⟩
      · change π ((fst GΩ.X GΩ.X).left y) ∈ U
        rw [← hfst, hπ]
        exact hqU
      · change π ((snd GΩ.X GΩ.X).left y) ∈ V
        rw [← hsnd, hπ]
        exact hqV
      · rw [← hmul, hπ]
    · rintro ⟨_, ⟨y, ⟨hyU, hyV⟩, rfl⟩, rfl⟩
      refine ⟨π₂ (L.left y), ⟨?_, ?_⟩, ?_⟩
      · change (fst G.X G.X).left (π₂ (L.left y)) ∈ U
        rw [← hπ, hfst]
        exact hyU
      · change (snd G.X G.X).left (π₂ (L.left y)) ∈ V
        rw [← hπ, hsnd]
        exact hyV
      · rw [← hπ, hmul]
  rw [key]
  refine π.isClosedMap _ (isClosed_of_component_subset
    (fun y ↦ (component_irreducible GΩ y).2.2) fun y hy ↦ ?_)
  exact component_subset_of_isAlgClosed GΩ (hU.preimage π.continuous) (hV.preimage π.continuous) hy

/-- 3ULFIl_2Wis-14648 (4:04:08) [prop] For `G` locally of finite type and `X = G`, the product `U V`
of two open sets is stable under specialization. -/
@[buffalo "3ULFIl_2Wis-14648"]
theorem mulSet_specializes {U V : Set G.X.left} (hU : IsOpen U) (hV : IsOpen V) {x y : G.X.left}
    (h : x ⤳ y) (hx : x ∈ mulSet G.X U V) : y ∈ mulSet G.X U V :=
  h.mem_closed (mulSet_isClopen G hU hV).1 hx

/-- 3ULFIl_2Wis-14584 (4:03:04) [prop] For `G` locally of finite type and `X = G`, the product `U V`
of two open sets contains the irreducible (= connected) component of each of its points: it is a
union of cosets of `G⁰`. -/
@[buffalo "3ULFIl_2Wis-14584"]
theorem connectedComponent_subset_mulSet {U V : Set G.X.left} (hU : IsOpen U) (hV : IsOpen V)
    {x : G.X.left} (hx : x ∈ mulSet G.X U V) : connectedComponent x ⊆ mulSet G.X U V :=
  (mulSet_isClopen G hU hV).connectedComponent_subset hx

/-- 3ULFIl_2Wis-14802 (4:06:42) [prop] For `G` locally of finite type and `X = G`, `X` is a union of
open sets which are also closed and quasi-compact. -/
@[buffalo "3ULFIl_2Wis-14802"]
theorem exists_clopen_compact (x : G.X.left) : ∃ W : Set G.X.left, x ∈ W ∧ IsClopen W ∧
    IsCompact W :=
  ⟨connectedComponent x, mem_connectedComponent,
    ⟨isClosed_connectedComponent, (components_compact G x).2⟩, (components_compact G x).1⟩

end Buffalo.Groupes.Part03
