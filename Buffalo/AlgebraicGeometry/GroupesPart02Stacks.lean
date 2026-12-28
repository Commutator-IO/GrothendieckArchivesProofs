/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.AlgebraicGeometry.GroupesPart02d
public import StacksFrontier.AlgebraicGeometry.GroupScheme.OverField.IdentityComponent
public import StacksFrontier.AlgebraicGeometry.GroupScheme.Subgroups.Defs
import Grothendieck.Attr
import StacksFrontier.AlgebraicGeometry.GroupScheme.OverFieldProperties.Reduction
import StacksFrontier.AlgebraicGeometry.Morphisms.Open.OverField
import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.ConnectedCriterion
import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.ConnectedFiniteSeparable
import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.ConnectedPoint
import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.ReducedProduct

/-!
# Buffalo, algebraic groups, Part 02: connected components of groups over a field

Entries `3ULFIl_2Wis-119` to `3ULFIl_2Wis-2663` of `docs/buffalo-groupes/index.tex` (session of
11 July 1973): geometrically connected schemes over a field `k`, the connected component `G⁰` of
the neutral element, and the reduction of a group scheme over a perfect field.

## Main results

* `isOpen_connectedComponent_of_locallyNoetherian`: connected components are open.
* `identity_geometricallyConnected`: `G⁰` is geometrically connected.
* `identity_isOpen_subgroup`: `G⁰` is an open subgroup scheme, for `G` locally of finite type.
* `identity_reduced_subgroup`: `G⁰_red` is a closed subgroup scheme, for `k` perfect.

## Implementation notes

The general facts on schemes over a field come from the Lean library of the Stacks project (tags
0383, 0389, 04KV, 056R, 047R). `G⁰` is the set `connectedComponent (identityPoint k G)`.

## References

* the Buffalo lectures on algebraic groups (1973), video `3ULFIl_2Wis`
* [Stacks Project](https://stacks.math.columbia.edu), tags 0383, 0389, 04KV, 056R, 047R
-/

@[expose] public section


namespace Buffalo.Groupes.Part02

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
  TopologicalSpace

universe u

variable {k : Type u} [Field k]

/-- _3ULFIl_2Wis-119 (0:01:59) [prop] A `k`-scheme `X` is geometrically connected as soon as (and
only if) `X_{k'}` is connected for every finite separable extension `k'` of `k`. -/
@[buffalo "3ULFIl_2Wis-119"]
theorem geometricallyConnected_iff_finite_separable {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) :
    GeometricallyConnected f ↔
      ∀ (k' : Type u) [Field k'] [Algebra k k'] [FiniteDimensional k k']
        [Algebra.IsSeparable k k'],
        ConnectedSpace ↥(pullback f (Spec.map (CommRingCat.ofHom (algebraMap k k')))) :=
  geometricallyConnected_iff_forall_finite_separable f

/-- _3ULFIl_2Wis-575 (0:09:35) [prop] Every morphism `X → Spec k`, `k` a field, is universally
open. -/
@[buffalo "3ULFIl_2Wis-575"]
theorem universallyOpen_over_field {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) : UniversallyOpen f :=
  universallyOpen_of_field k f

/-- _3ULFIl_2Wis-1393 (0:23:13) [prop] If `X` is a connected `k`-scheme and there is a
`k`-morphism `Z → X` with `Z` geometrically connected (hence non-empty), then `X` is geometrically
connected. -/
@[buffalo "3ULFIl_2Wis-1393"]
theorem geometricallyConnected_of_hom {X Z : Scheme.{u}} (f : X ⟶ Spec (.of k)) (g : Z ⟶ X)
    [ConnectedSpace X] [GeometricallyConnected (g ≫ f)] : GeometricallyConnected f :=
  geometricallyConnected_of_comp_of_connectedSpace k g f

/-- _3ULFIl_2Wis-1999 (0:33:19) [prop] A connected group scheme `G` over `k` is geometrically
connected, since it has the rational point `e`. -/
@[buffalo "3ULFIl_2Wis-1999"]
theorem grp_geometricallyConnected (G : Over (Spec (.of k))) [GrpObj G] [ConnectedSpace G.left] :
    GeometricallyConnected G.hom :=
  geometricallyConnected_of_connectedSpace_of_section G.hom η[G].left (by
    simpa only [Over.tensorUnit_hom] using Over.w η[G])

/-! ## Connected components -/

/-- In a space covered by noetherian open subsets, the connected components are open. -/
theorem isOpen_connectedComponent_of_locallyNoetherian {X : Type*} [TopologicalSpace X]
    (h : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ NoetherianSpace U) (x : X) :
    IsOpen (connectedComponent x) := by
  rw [isOpen_iff_mem_nhds]
  intro y hy
  obtain ⟨U, hU, hyU, hn⟩ := h y
  let F : Set (Set U) := {Z | Z ∈ irreducibleComponents U ∧ (⟨y, hyU⟩ : U) ∉ Z}
  have hF : F.Finite := NoetherianSpace.finite_irreducibleComponents.subset fun Z hZ ↦ hZ.1
  have hc : IsClosed (⋃₀ F) := by
    rw [Set.sUnion_eq_biUnion]
    exact hF.isClosed_biUnion fun Z hZ ↦ isClosed_of_mem_irreducibleComponents Z hZ.1
  have ho : IsOpen (Subtype.val '' (⋃₀ F)ᶜ) := hU.isOpenMap_subtypeVal _ hc.isOpen_compl
  refine Filter.mem_of_superset (ho.mem_nhds ⟨⟨y, hyU⟩, ?_, rfl⟩) ?_
  · rintro ⟨Z, hZ, hyZ⟩
    exact hZ.2 hyZ
  · rintro _ ⟨z, hz, rfl⟩
    have hz' : (⟨y, hyU⟩ : U) ∈ irreducibleComponent z := by
      by_contra hc
      exact hz ⟨_, ⟨irreducibleComponent_mem_irreducibleComponents z, hc⟩,
        mem_irreducibleComponent⟩
    have hs := ((isIrreducible_irreducibleComponent (x := z)).isPreirreducible.isPreconnected.image
      Subtype.val continuous_subtypeVal.continuousOn).subset_connectedComponent ⟨_, hz', rfl⟩
    rw [connectedComponent_eq hy]
    exact hs ⟨z, mem_irreducibleComponent, rfl⟩

/-- A locally noetherian scheme is covered by noetherian open subsets. -/
theorem exists_noetherian_nhd (X : Scheme.{u}) [IsLocallyNoetherian X] (x : X) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ NoetherianSpace U := by
  obtain ⟨U, hU, hx, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := x) trivial
  have := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  exact ⟨U, U.isOpen, hx, noetherianSpace_of_isAffineOpen U hU⟩

/-! ## The identity component -/

variable (G : Grp (Over (Spec (.of k))))

/-- The point `e` lies in the image of a morphism through which the unit section factors. -/
theorem identityPoint_mem_range {H : Over (Spec (.of k))} (g : H ⟶ G.X)
    (e : 𝟙_ (Over (Spec (.of k))) ⟶ H) (he : e ≫ g = η[G.X]) :
    identityPoint k G ∈ Set.range g.left := by
  let x : Spec (.of k) := default
  refine ⟨e.left x, ?_⟩
  have hp := congrArg (fun f ↦ f.left x) he
  simp only [Over.comp_left, Scheme.Hom.comp_apply] at hp
  simpa [identityPoint] using hp

/-- A connected scheme mapping to `G` and through which the unit section factors maps to `G⁰`. -/
theorem range_subset_identity {H : Over (Spec (.of k))} [ConnectedSpace H.left] (g : H ⟶ G.X)
    (e : 𝟙_ (Over (Spec (.of k))) ⟶ H) (he : e ≫ g = η[G.X]) :
    Set.range g.left ⊆ connectedComponent (identityPoint k G) :=
  (isConnected_range g.left.continuous).subset_connectedComponent (identityPoint_mem_range G g e he)

/-- If `H` is connected and the unit section of `G` factors through `j : H → G`, then `H × H` is
connected, and `(x, y) ↦ j(x) j(y)` and `x ↦ j(x)⁻¹` take their values in `G⁰`. -/
theorem mul_inv_range {H : Over (Spec (.of k))} [ConnectedSpace H.left] (j : H ⟶ G.X)
    (e : 𝟙_ (Over (Spec (.of k))) ⟶ H) (he : e ≫ j = η[G.X]) :
    Set.range ((j ⊗ₘ j) ≫ μ[G.X]).left ⊆ connectedComponent (identityPoint k G) ∧
      Set.range (j ≫ ι[G.X]).left ⊆ connectedComponent (identityPoint k G) := by
  constructor
  · have h1 : GeometricallyConnected H.hom :=
      geometricallyConnected_of_connectedSpace_of_section H.hom e.left (by
        simpa only [Over.tensorUnit_hom] using Over.w e)
    have h2 : UniversallyOpen H.hom := universallyOpen_of_field k _
    have : ConnectedSpace (H ⊗ H).left :=
      inferInstanceAs (ConnectedSpace ↥(pullback H.hom H.hom))
    refine range_subset_identity G _ (lift e e) ?_
    have h1 : η[G.X] = 1 := by rw [Hom.one_def, toUnit_unit, Category.id_comp]
    rw [← Category.assoc, lift_map, he, ← Hom.mul_def, h1]
    exact mul_one _
  · refine range_subset_identity G _ e ?_
    rw [← Category.assoc, he, GrpObj.one_inv]

/-- The reduced closed subscheme with underlying space `G⁰`. -/
noncomputable def identityIdeal : G.X.left.IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal
    ⟨connectedComponent (identityPoint k G), isClosed_connectedComponent⟩

theorem range_identityIdeal :
    Set.range (identityIdeal G).subschemeι = connectedComponent (identityPoint k G) := by
  rw [Scheme.IdealSheafData.range_subschemeι]
  simp [identityIdeal, Scheme.IdealSheafData.coe_support_vanishingIdeal]

/-- A scheme embedded in `G` with image `G⁰` is connected. -/
theorem connectedSpace_of_range {H : Scheme.{u}} (f : H ⟶ G.X.left)
    (hf : Topology.IsEmbedding f) (h : Set.range f = connectedComponent (identityPoint k G)) :
    ConnectedSpace H := by
  have hpre : _root_.IsPreconnected (Set.univ : Set H) := by
    apply hf.isInducing.isPreconnected_image.mp
    rw [Set.image_univ, h]
    exact isPreconnected_connectedComponent
  obtain ⟨x, -⟩ : identityPoint k G ∈ Set.range f := h ▸ mem_connectedComponent
  have : PreconnectedSpace H := ⟨hpre⟩
  exact ⟨⟨x⟩⟩

/-- A morphism from a reduced `k`-scheme to `G` with image in `G⁰` factors through `G⁰_red`. -/
theorem factor_identity {T : Over (Spec (.of k))} [IsReduced T.left] (g : T ⟶ G.X)
    (h : Set.range g.left ⊆ connectedComponent (identityPoint k G)) :
    ∃ g' : T ⟶ Over.mk ((identityIdeal G).subschemeι ≫ G.X.hom),
      g' ≫ Over.homMk (identityIdeal G).subschemeι = g := by
  obtain ⟨g', hg'⟩ :=
    (Scheme.IdealSheafData.exists_lift_subschemeι_iff_range_subset_support (identityIdeal G)
      g.left).2 (by rwa [← Scheme.IdealSheafData.range_subschemeι, range_identityIdeal])
  refine ⟨Over.homMk g' ?_, Over.OverMorphism.ext hg'⟩
  change g' ≫ (identityIdeal G).subschemeι ≫ G.X.hom = T.hom
  exact ((reassoc_of% hg') G.X.hom).trans g.w

theorem unit_factor_identity :
    ∃ e : 𝟙_ (Over (Spec (.of k))) ⟶ Over.mk ((identityIdeal G).subschemeι ≫ G.X.hom),
      e ≫ Over.homMk (identityIdeal G).subschemeι = η[G.X] := by
  have : IsReduced (𝟙_ (Over (Spec (.of k)))).left := inferInstanceAs (IsReduced (Spec (.of k)))
  have : ConnectedSpace (𝟙_ (Over (Spec (.of k)))).left :=
    inferInstanceAs (ConnectedSpace (PrimeSpectrum k))
  exact factor_identity G η[G.X] (range_subset_identity G _ (𝟙 _) (Category.id_comp _))

/-- _3ULFIl_2Wis-2067 (0:34:27) [prop] The connected component `G⁰` of the neutral element, with
the induced reduced structure, is geometrically connected. -/
@[buffalo "3ULFIl_2Wis-2067"]
theorem identity_geometricallyConnected :
    GeometricallyConnected ((identityIdeal G).subschemeι ≫ G.X.hom) := by
  have := connectedSpace_of_range G _ (identityIdeal G).subschemeι.isEmbedding
    (range_identityIdeal G)
  obtain ⟨e, -⟩ := unit_factor_identity G
  exact geometricallyConnected_of_connectedSpace_of_section _ e.left (Over.w e)

/-- _3ULFIl_2Wis-2141 (0:35:41) [prop] If `G` is locally of finite type over `k`, then `G⁰` is open
in `G` and, with the induced open structure, it is a subgroup scheme of `G`. -/
@[buffalo "3ULFIl_2Wis-2141"]
theorem identity_isOpen_subgroup [LocallyOfFiniteType G.X.hom] :
    ∃ U : G.X.left.Opens, (U : Set G.X.left) = connectedComponent (identityPoint k G) ∧
      ∃ H : OpenSubgroupScheme G, ∃ e : Over.mk (U.ι ≫ G.X.hom) ≅ H.carrier.X,
        Over.homMk U.ι = e.hom ≫ H.ι.hom.hom := by
  have : IsLocallyNoetherian G.X.left := LocallyOfFiniteType.isLocallyNoetherian G.X.hom
  let U : G.X.left.Opens := ⟨connectedComponent (identityPoint k G),
    isOpen_connectedComponent_of_locallyNoetherian (exists_noetherian_nhd G.X.left) _⟩
  refine ⟨U, rfl, ?_⟩
  let j : Over.mk (U.ι ≫ G.X.hom) ⟶ G.X := Over.homMk U.ι
  have : IsOpenImmersion j.left := inferInstanceAs (IsOpenImmersion U.ι)
  have hU : Set.range U.ι = connectedComponent (identityPoint k G) := U.range_ι
  have : ConnectedSpace (Over.mk (U.ι ≫ G.X.hom)).left :=
    connectedSpace_of_range G U.ι U.ι.isOpenEmbedding.isEmbedding hU
  have hf {T : Over (Spec (.of k))} (g : T ⟶ G.X)
      (h : Set.range g.left ⊆ connectedComponent (identityPoint k G)) : ∃ g', g' ≫ j = g := by
    have h' : Set.range g.left ⊆ Set.range U.ι := hU ▸ h
    refine ⟨Over.homMk (IsOpenImmersion.lift U.ι g.left h') ?_,
      Over.OverMorphism.ext (IsOpenImmersion.lift_fac U.ι g.left h')⟩
    change IsOpenImmersion.lift U.ι g.left h' ≫ U.ι ≫ G.X.hom = T.hom
    exact ((reassoc_of% IsOpenImmersion.lift_fac U.ι g.left h') G.X.hom).trans g.w
  have : ConnectedSpace (𝟙_ (Over (Spec (.of k)))).left :=
    inferInstanceAs (ConnectedSpace (PrimeSpectrum k))
  obtain ⟨e, he⟩ := hf η[G.X] (range_subset_identity G _ (𝟙 _) (Category.id_comp _))
  obtain ⟨h1, h2⟩ := mul_inv_range G j e he
  exact (isOpenSubgroupScheme_iff_factor G j).2 ⟨⟨e, he⟩, hf _ h1, hf _ h2⟩

/-- _3ULFIl_2Wis-2396 (0:39:56) [prop] If `k` is perfect, `G⁰` with its reduced structure is a
closed subgroup scheme of `G`. -/
@[buffalo "3ULFIl_2Wis-2396"]
theorem identity_reduced_subgroup [PerfectField k] :
    ∃ H : ClosedSubgroupScheme G,
      ∃ e : Over.mk ((identityIdeal G).subschemeι ≫ G.X.hom) ≅ H.carrier.X,
        Over.homMk (identityIdeal G).subschemeι = e.hom ≫ H.ι.hom.hom := by
  let H : Over (Spec (.of k)) := Over.mk ((identityIdeal G).subschemeι ≫ G.X.hom)
  let j : H ⟶ G.X := Over.homMk (identityIdeal G).subschemeι
  have : IsClosedImmersion j.left :=
    inferInstanceAs (IsClosedImmersion (identityIdeal G).subschemeι)
  have : IsReduced H.left := Scheme.IdealSheafData.isReduced_subscheme_vanishingIdeal _
  have : IsReduced (H ⊗ H).left := isReduced_pullback_over_perfectField H.hom H.hom
  have : ConnectedSpace H.left := connectedSpace_of_range G _
    (identityIdeal G).subschemeι.isEmbedding (range_identityIdeal G)
  obtain ⟨e, he⟩ := unit_factor_identity G
  obtain ⟨h1, h2⟩ := mul_inv_range G j e he
  exact (isClosedSubgroupScheme_iff_factor G j).2
    ⟨⟨e, he⟩, factor_identity G _ h1, factor_identity G _ h2⟩

/-- _3ULFIl_2Wis-2663 (0:44:23) [prop] If `k` is perfect, `G_red` is a closed subgroup scheme of
`G`. -/
@[buffalo "3ULFIl_2Wis-2663"]
theorem reduced_subgroup [PerfectField k] :
    ∃ H : ClosedSubgroupScheme G,
      ∃ e : Over.mk ((Scheme.IdealSheafData.vanishingIdeal
          (⊤ : Closeds G.X.left)).subschemeι ≫ G.X.hom) ≅ H.carrier.X,
        Over.homMk (Scheme.IdealSheafData.vanishingIdeal (⊤ : Closeds G.X.left)).subschemeι =
          e.hom ≫ H.ι.hom.hom :=
  exists_closedSubgroupScheme_reduction G

/-- _3ULFIl_2Wis-2460 (0:41:00) [prop] A morphism from a reduced scheme `X` to `Y` factors through
a closed subscheme `Y'` as soon as it does so set-theoretically. -/
@[buffalo "3ULFIl_2Wis-2460"]
theorem factor_closedSubscheme_iff {X Y : Scheme.{u}} [IsReduced X] (I : Y.IdealSheafData)
    (f : X ⟶ Y) :
    (∃ g : X ⟶ I.subscheme, g ≫ I.subschemeι = f) ↔ Set.range f ⊆ (I.support : Set Y) :=
  Scheme.IdealSheafData.exists_lift_subschemeι_iff_range_subset_support I f

/-- _3ULFIl_2Wis-2460 (0:41:00) [prop] Over a perfect field, a product of reduced schemes is
reduced. -/
@[buffalo "3ULFIl_2Wis-2460"]
theorem isReduced_product [PerfectField k] {X Y : Scheme.{u}} (f : X ⟶ Spec (.of k))
    (g : Y ⟶ Spec (.of k)) [IsReduced X] [IsReduced Y] : IsReduced (pullback f g) :=
  isReduced_pullback_over_perfectField f g

end Buffalo.Groupes.Part02
