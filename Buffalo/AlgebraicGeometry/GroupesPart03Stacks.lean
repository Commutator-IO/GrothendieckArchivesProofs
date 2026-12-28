/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.AlgebraicGeometry.GroupesPart02Stacks
public import Buffalo.AlgebraicGeometry.GroupesPart03b
public import Buffalo.AlgebraicGeometry.GroupesPart03c
import Grothendieck.Attr
import StacksFrontier.AlgebraicGeometry.GroupScheme.OverField.IdentitySubgroup
import StacksFrontier.AlgebraicGeometry.GroupScheme.OverField.Multiplication
import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.Reduced
import StacksFrontier.Topology.Connected.ClopenIntersection

/-!
# Buffalo, algebraic groups, Part 03: components of a group scheme over a field

Entries `3ULFIl_2Wis-8898`, `-13739`, `-13803`, `-13937`, `-14253`, `-14392`, `-14933`, `-18681`,
`-18745` of `docs/buffalo-groupes/index.tex` (sessions of 2, 10 and 11 July 1973).

## Main results

* `connectedComponent_eq_iInter`: components as intersections of open and closed subsets.
* `components_eq_irreducibleComponents`: for `G` locally of finite type over a field, the
  connected components are the irreducible components; they are open and quasi-compact.
* `reduced_smooth`, `identity_reduced_smooth`: `G_red` and `G⁰_red` are smooth, `k` perfect.
* `identity_subgroup`: `G⁰` is a closed subgroup scheme, for every group scheme over a field.

## Implementation notes

The existence and the geometric irreducibility of the neutral component come from the Lean library
of the Stacks project (tag 0B7R); so do tags 005F, 030V, 047J.

## References

* the Buffalo lectures on algebraic groups (1973), video `3ULFIl_2Wis`
* [Stacks Project](https://stacks.math.columbia.edu), tags 005F, 030V, 047J, 0B7R
-/

@[expose] public section

namespace Buffalo.Groupes.Part03

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
  TopologicalSpace Buffalo.Groupes.Part02

universe u

/-- A property stable under base change passes to the first projection. -/
theorem fst_mem (P : MorphismProperty Scheme.{u}) [P.IsStableUnderBaseChange] {X Y S : Scheme.{u}}
    (f : X ⟶ S) (g : Y ⟶ S) (h : P g) : P (pullback.fst f g) := P.pullback_fst f g h

/-! ## Topology -/

/-- 3ULFIl_2Wis-8898 (2:28:18) [prop] In a quasi-compact scheme, supposed quasi-separated, the
connected component of a point is the intersection of the open and closed subsets containing it.
(Quasi-separatedness, automatic for group schemes over a field, is an added hypothesis; without it
the statement is false, see `cex_8898` in `GroupesPart03DoubledCex`.) -/
@[buffalo "3ULFIl_2Wis-8898"]
theorem connectedComponent_eq_iInter (X : Scheme.{u}) [CompactSpace X] [QuasiSeparatedSpace X]
    (x : X) : connectedComponent x = ⋂ U : {U : Set X // IsClopen U ∧ x ∈ U}, U.val := by
  refine connectedComponent_eq_iInter_isClopen_of_compactSpace
    (B := {U : Set X | IsOpen U ∧ IsCompact U}) ?_ (fun U hU ↦ hU.2)
    (fun U V hU hU' hV hV' ↦ QuasiSeparatedSpace.inter_isCompact U V hU hU' hV hV') x
  exact isTopologicalBasis_of_isOpen_of_nhds (fun U hU ↦ hU.1) fun y U hy hU ↦ by
    obtain ⟨_, ⟨V, hV, rfl⟩, hyV, hVU⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open hy hU
    exact ⟨V, ⟨V.isOpen, hV.isCompact⟩, hyV, hVU⟩

/-- An irreducible connected component is an irreducible component. -/
theorem mem_irreducibleComponents_of_isIrreducible {X : Type*} [TopologicalSpace X] {x : X}
    (h : IsIrreducible (connectedComponent x)) : connectedComponent x ∈ irreducibleComponents X :=
  ⟨h, fun _ (hZ : IsIrreducible _) hle ↦
    hZ.isConnected.isPreconnected.subset_connectedComponent (hle mem_connectedComponent)⟩

/-- 3ULFIl_2Wis-13937 (3:52:17) [prop] In a locally noetherian space, the connected components are
the irreducible components iff only one irreducible component passes through each point. -/
@[buffalo "3ULFIl_2Wis-13937"]
theorem connected_eq_irreducible_iff_locally {X : Type*} [TopologicalSpace X]
    (hX : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ NoetherianSpace U) :
    (∀ x : X, connectedComponent x ∈ irreducibleComponents X) ↔
      ∀ x : X, ∀ Z₁ ∈ irreducibleComponents X, ∀ Z₂ ∈ irreducibleComponents X,
        x ∈ Z₁ → x ∈ Z₂ → Z₁ = Z₂ := by
  constructor
  · intro h x Z₁ h₁ Z₂ h₂ hx₁ hx₂
    have e : ∀ Z ∈ irreducibleComponents X, x ∈ Z → Z = connectedComponent x := fun Z hZ hxZ ↦
      have hsub := (hZ.1 : IsIrreducible Z).isConnected.isPreconnected.subset_connectedComponent hxZ
      le_antisymm hsub (hZ.2 (h x).1 hsub)
    rw [e Z₁ h₁ hx₁, e Z₂ h₂ hx₂]
  · intro h x
    let Z := irreducibleComponent x
    have hZ : Z ∈ irreducibleComponents X := irreducibleComponent_mem_irreducibleComponents x
    have hopen : IsOpen Z := by
      rw [isOpen_iff_mem_nhds]
      intro y hy
      obtain ⟨U, hU, hyU, hn⟩ := hX y
      let F : Set (Set U) := {W | W ∈ irreducibleComponents U ∧ (⟨y, hyU⟩ : U) ∉ W}
      have hF : F.Finite := NoetherianSpace.finite_irreducibleComponents.subset fun W hW ↦ hW.1
      have hc : IsClosed (⋃₀ F) := by
        rw [Set.sUnion_eq_biUnion]
        exact hF.isClosed_biUnion fun W hW ↦ isClosed_of_mem_irreducibleComponents W hW.1
      have ho : IsOpen (Subtype.val '' (⋃₀ F)ᶜ) := hU.isOpenMap_subtypeVal _ hc.isOpen_compl
      refine Filter.mem_of_superset (ho.mem_nhds ⟨⟨y, hyU⟩, ?_, rfl⟩) ?_
      · rintro ⟨W, hW, hyW⟩
        exact hW.2 hyW
      · rintro _ ⟨z, hz, rfl⟩
        have hz' : (⟨y, hyU⟩ : U) ∈ irreducibleComponent z := by
          by_contra hc
          exact hz ⟨_, ⟨irreducibleComponent_mem_irreducibleComponents z, hc⟩,
            mem_irreducibleComponent⟩
        have hirr : IsIrreducible (Subtype.val '' irreducibleComponent z : Set X) :=
          isIrreducible_irreducibleComponent.image _ continuous_subtypeVal.continuousOn
        obtain ⟨T, hT, hsub⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible _ hirr
        rw [h y Z hZ T hT hy (hsub ⟨_, hz', rfl⟩)]
        exact hsub ⟨z, mem_irreducibleComponent, rfl⟩
    have : connectedComponent x = Z := le_antisymm
      (IsClopen.connectedComponent_subset ⟨isClosed_irreducibleComponent, hopen⟩
        mem_irreducibleComponent)
      ((hZ.1 : IsIrreducible Z).isConnected.isPreconnected.subset_connectedComponent
        mem_irreducibleComponent)
    rw [this]
    exact hZ

/-! ## The neutral component -/

section Identity

variable {k : Type u} [Field k] (G : Grp (Over (Spec (.of k))))

/-- 3ULFIl_2Wis-18681 (5:11:21) [prop] For every group scheme `G` over a field (no finiteness),
`G⁰` is the underlying space of a closed subgroup scheme of `G`, flat over `G` (its structure sheaf
is the induced one) and geometrically irreducible. -/
@[buffalo "3ULFIl_2Wis-18681"]
theorem identity_subgroup : ∃ H : ClosedSubgroupScheme G,
    Set.range H.ι.hom.hom.left = connectedComponent (identityPoint k G) ∧
      Flat H.ι.hom.hom.left ∧ GeometricallyIrreducible H.carrier.X.hom :=
  ⟨identityComponent k G, identityComponent_range k G, identityComponent_flat k G,
    identityComponent_geometricallyIrreducible k G⟩

/-- 3ULFIl_2Wis-14933 (4:08:53) [prop] The connected component of the neutral element of a group
scheme over a field is irreducible and quasi-compact. -/
@[buffalo "3ULFIl_2Wis-14933"]
theorem identity_irreducible_compact :
    IsIrreducible (connectedComponent (identityPoint k G)) ∧
      IsCompact (connectedComponent (identityPoint k G)) := by
  let H := identityComponent k G
  have hr := identityComponent_range k G
  have := H.isClosedImmersion
  have : ConnectedSpace H.carrier.X.left :=
    connectedSpace_of_range G H.ι.hom.hom.left H.ι.hom.hom.left.isEmbedding hr
  have : IrreducibleSpace H.carrier.X.left := irreducibleSpace_of_connectedSpace H.carrier.X
  have : CompactSpace H.carrier.X.left := identityComponent_compactSpace k G
  rw [← hr, ← Set.image_univ]
  exact ⟨(IrreducibleSpace.isIrreducible_univ _).image _
    H.ι.hom.hom.left.continuous.continuousOn, isCompact_univ.image H.ι.hom.hom.left.continuous⟩

/-- Over an algebraically closed field, the components are translates of the neutral one. -/
theorem component_of_isAlgClosed [IsAlgClosed k] [LocallyOfFiniteType G.X.hom] (y : G.X.left) :
    IsIrreducible (connectedComponent y) ∧ IsCompact (connectedComponent y) := by
  have : IsLocallyNoetherian G.X.left := LocallyOfFiniteType.isLocallyNoetherian G.X.hom
  have := LocallyOfFiniteType.jacobsonSpace G.X.hom
  have hopen := isOpen_connectedComponent_of_locallyNoetherian (exists_noetherian_nhd G.X.left) y
  obtain ⟨z, hz, hzc⟩ := nonempty_inter_closedPoints ⟨y, mem_connectedComponent⟩
    hopen.isLocallyClosed
  let z' : 𝟙_ (Over (Spec (.of k))) ⟶ G.X :=
    Over.homMk _ ((pointEquivClosedPoint G.X.hom).symm ⟨z, hzc⟩).property
  have hz' : z'.left (IsLocalRing.closedPoint k) = z :=
    congrArg Subtype.val ((pointEquivClosedPoint G.X.hom).apply_symm_apply ⟨z, hzc⟩)
  let α := GrpObj.mulRight z'
  have hα : η[G.X] ≫ α.hom = z' := by
    have h0 : η[G.X] = 1 := by rw [Hom.one_def, toUnit_unit, Category.id_comp]
    have h1 : η[G.X] ≫ α.hom = η[G.X] * z' := by
      rw [Hom.mul_def]
      simp [α, GrpObj.mulRight, comp_lift_assoc]
    rw [h1, h0, _root_.one_mul]
  have h1 : α.hom.left (identityPoint k G) = z := by
    rw [← hz']
    have hid : identityPoint k G = η[G.X].left (default : Spec (.of k)) := by
      simp [identityPoint]
    have h2 : α.hom.left (η[G.X].left (default : Spec (.of k))) =
        z'.left (default : Spec (.of k)) := congr(($hα).left (default : Spec (.of k)))
    have h0 : (default : Spec (.of k)) = IsLocalRing.closedPoint k :=
      Subsingleton.elim (α := PrimeSpectrum k) _ _
    rw [hid]
    exact h2.trans (congrArg (fun x : Spec (.of k) ↦ z'.left x) h0)
  let β : G.X.left ≃ₜ G.X.left := ((Over.forget _).mapIso α).hom.homeomorph
  have h3 : connectedComponent y = β '' connectedComponent (identityPoint k G) := by
    rw [connectedComponent_eq hz]
    have h4 := β.isQuotientMap.image_connectedComponent (fun x ↦ by
      exact β.isConnected_preimage.mpr isConnected_singleton) (identityPoint k G)
    rw [h4]
    exact congrArg connectedComponent h1.symm
  rw [h3]
  have h5 := identity_irreducible_compact G
  exact ⟨h5.1.image _ β.continuous.continuousOn, h5.2.image β.continuous⟩

/-- Over any field, for `G` locally of finite type, the connected components are irreducible,
quasi-compact and open. -/
theorem component_irreducible [LocallyOfFiniteType G.X.hom] (x : G.X.left) :
    IsIrreducible (connectedComponent x) ∧ IsCompact (connectedComponent x) ∧
      IsOpen (connectedComponent x) := by
  have : IsLocallyNoetherian G.X.left := LocallyOfFiniteType.isLocallyNoetherian G.X.hom
  refine (fun h ↦ ⟨h.1, h.2, isOpen_connectedComponent_of_locallyNoetherian
    (exists_noetherian_nhd G.X.left) x⟩ : _ ∧ _ → _) ?_
  let Ω := AlgebraicClosure k
  let g : Spec (.of Ω) ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k Ω))
  let GΩ : Grp (Over (Spec (.of Ω))) := (Over.pullback g).mapGrp.obj G
  have hf : LocallyOfFiniteType GΩ.X.hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd G.X.hom g))
  let π : GΩ.X.left ⟶ G.X.left := pullback.fst G.X.hom g
  have hg : IsIntegralHom g := by
    rw [IsIntegralHom.SpecMap_iff]
    exact algebraMap_isIntegral_iff.mpr inferInstance
  have h1 : Surjective g := ⟨fun y ↦ ⟨default, Subsingleton.elim (α := PrimeSpectrum k) _ _⟩⟩
  have h2 : Surjective π := fst_mem @Surjective G.X.hom g h1
  have h3 : IsIntegralHom π := fst_mem @IsIntegralHom G.X.hom g hg
  have h4 : UniversallyOpen g := universallyOpen_over_field g
  have h5 : UniversallyOpen π := fst_mem @UniversallyOpen G.X.hom g h4
  have : IsLocallyNoetherian GΩ.X.left := LocallyOfFiniteType.isLocallyNoetherian GΩ.X.hom
  obtain ⟨y, rfl⟩ := π.surjective x
  have hD := component_of_isAlgClosed GΩ y
  have hopen := isOpen_connectedComponent_of_locallyNoetherian (exists_noetherian_nhd GΩ.X.left) y
  have hclopen : IsClopen (π '' connectedComponent y) :=
    ⟨π.isClosedMap _ isClosed_connectedComponent, π.isOpenMap _ hopen⟩
  have h6 : connectedComponent (π y) = π '' connectedComponent y := by
    refine le_antisymm (hclopen.connectedComponent_subset ⟨y, mem_connectedComponent, rfl⟩) ?_
    exact (isPreconnected_connectedComponent.image _
      π.continuous.continuousOn).subset_connectedComponent ⟨y, mem_connectedComponent, rfl⟩
  rw [h6]
  exact ⟨hD.1.image _ π.continuous.continuousOn, hD.2.image π.continuous⟩

/-- 3ULFIl_2Wis-13803 (3:50:03) [prop] **If `G` is locally of finite type over `k`, the connected
components of `G` are its irreducible components.** -/
@[buffalo "3ULFIl_2Wis-13803"]
theorem components_eq_irreducibleComponents [LocallyOfFiniteType G.X.hom] :
    Set.range (connectedComponent : G.X.left → Set G.X.left) =
      irreducibleComponents G.X.left := by
  ext Z
  constructor
  · rintro ⟨x, rfl⟩
    exact mem_irreducibleComponents_of_isIrreducible (component_irreducible G x).1
  · intro hZ
    obtain ⟨x, hx⟩ := (hZ.1 : IsIrreducible Z).nonempty
    have hsub := (hZ.1 : IsIrreducible Z).isConnected.isPreconnected.subset_connectedComponent hx
    exact ⟨x, le_antisymm (hZ.2 (component_irreducible G x).1 hsub) hsub⟩

/-- 3ULFIl_2Wis-14933 (4:08:53) [prop] For `G` locally of finite type over a field, all the
connected components are quasi-compact (and open). -/
@[buffalo "3ULFIl_2Wis-14933"]
theorem components_compact [LocallyOfFiniteType G.X.hom] (x : G.X.left) :
    IsCompact (connectedComponent x) ∧ IsOpen (connectedComponent x) :=
  (component_irreducible G x).2

/-! ## Reduction over a perfect field -/

/-- 3ULFIl_2Wis-13739 (3:48:59) [prop] If `k` is perfect, `G_red` is a closed subgroup scheme of
`G`, geometrically reduced, and smooth if `G` is locally of finite type. (Geometric normality
without finiteness hypothesis is `reduced_geomNormal`, in `GroupesPart03zz`.) -/
@[buffalo "3ULFIl_2Wis-13739"]
theorem reduced_smooth [PerfectField k] :
    ∃ H : ClosedSubgroupScheme G,
      (∃ e : Over.mk ((Scheme.IdealSheafData.vanishingIdeal
          (⊤ : Closeds G.X.left)).subschemeι ≫ G.X.hom) ≅ H.carrier.X,
        Over.homMk (Scheme.IdealSheafData.vanishingIdeal (⊤ : Closeds G.X.left)).subschemeι =
          e.hom ≫ H.ι.hom.hom) ∧
      GeometricallyReduced H.carrier.X.hom ∧
      (LocallyOfFiniteType G.X.hom → Smooth H.carrier.X.hom) := by
  obtain ⟨H, e, he⟩ := reduced_subgroup G
  have h1 : IsReduced ((Over.forget _).obj (Over.mk ((Scheme.IdealSheafData.vanishingIdeal
      (⊤ : Closeds G.X.left)).subschemeι ≫ G.X.hom))) :=
    Scheme.IdealSheafData.isReduced_subscheme_vanishingIdeal _
  have : IsReduced H.carrier.X.left :=
    isReduced_of_isOpenImmersion ((Over.forget _).mapIso e).inv
  have hred : GeometricallyReduced H.carrier.X.hom :=
    geometricallyReduced_of_isReduced H.carrier.X.hom
  refine ⟨H, ⟨e, he⟩, hred, fun _ ↦ ?_⟩
  have := H.isClosedImmersion
  have : LocallyOfFiniteType H.carrier.X.hom := by
    rw [← Over.w H.ι.hom.hom]
    infer_instance
  let _ : GrpObj (Over.mk H.carrier.X.hom) := H.carrier.grp
  exact smooth_of_grpObj H.carrier.X.hom

/-- 3ULFIl_2Wis-18745 (5:12:25) [prop] Over a perfect field, `G⁰_red` is a closed subgroup scheme
of `G`, geometrically connected, and smooth if `G` is locally of finite type. (The assertions on the
quotients `G/G⁰` and `G⁰/G⁰_red` are not proved here.) -/
@[buffalo "3ULFIl_2Wis-18745"]
theorem identity_reduced_smooth [PerfectField k] :
    ∃ H : ClosedSubgroupScheme G,
      Set.range H.ι.hom.hom.left = connectedComponent (identityPoint k G) ∧
      IsReduced H.carrier.X.left ∧ GeometricallyConnected H.carrier.X.hom ∧
      (LocallyOfFiniteType G.X.hom → Smooth H.carrier.X.hom) := by
  obtain ⟨H, e, he⟩ := identity_reduced_subgroup G
  have h1 : IsReduced ((Over.forget _).obj (Over.mk ((identityIdeal G).subschemeι ≫ G.X.hom))) :=
    Scheme.IdealSheafData.isReduced_subscheme_vanishingIdeal _
  have h2 : IsReduced H.carrier.X.left :=
    isReduced_of_isOpenImmersion ((Over.forget _).mapIso e).inv
  have hr : Set.range H.ι.hom.hom.left = connectedComponent (identityPoint k G) := by
    have h3 : H.ι.hom.hom.left = e.inv.left ≫ (identityIdeal G).subschemeι := by
      have h4 : H.ι.hom.hom = e.inv ≫ Over.homMk (identityIdeal G).subschemeι := by
        rw [he, Iso.inv_hom_id_assoc]
      exact congrArg CommaMorphism.left h4
    have h5 : IsIso e.inv.left := (inferInstance : IsIso ((Over.forget _).mapIso e).inv)
    rw [h3, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
      e.inv.left.surjective.range_eq, Set.image_univ, range_identityIdeal]
  have := H.isClosedImmersion
  have : ConnectedSpace H.carrier.X.left :=
    connectedSpace_of_range G H.ι.hom.hom.left H.ι.hom.hom.left.isEmbedding hr
  have hred : GeometricallyReduced H.carrier.X.hom :=
    geometricallyReduced_of_isReduced H.carrier.X.hom
  refine ⟨H, hr, h2, grp_geometricallyConnected H.carrier.X, fun _ ↦ ?_⟩
  have : LocallyOfFiniteType H.carrier.X.hom := by
    rw [← Over.w H.ι.hom.hom]
    infer_instance
  let _ : GrpObj (Over.mk H.carrier.X.hom) := H.carrier.grp
  exact smooth_of_grpObj H.carrier.X.hom

end Identity

/-! ## Multiplication and actions -/

section Actions

variable {k : Type u} [Field k]

/-- 3ULFIl_2Wis-14253 (3:57:33) [prop] For *every* group scheme over a field, the composition law
`G × G → G` is open. -/
@[buffalo "3ULFIl_2Wis-14253"]
theorem mul_isOpenMap_general (G : Over (Spec (.of k))) [GrpObj G] : IsOpenMap μ[G].left :=
  isOpenMap_mul G

/-- 3ULFIl_2Wis-14392 (3:59:52) [prop] If `(g, x) ↦ (g x, x)` is an isomorphism `G × X ≅ X × X`,
the action `G × X → X` is universally open and flat, and faithfully flat if `X ≠ ∅`. No finiteness
is assumed on `G` or `X`. -/
@[buffalo "3ULFIl_2Wis-14392"]
theorem action_open_faithfullyFlat (G X : Over (Spec (.of k)))
    (a : G ⊗ X ⟶ X) [IsIso (lift a (snd G X))] :
    UniversallyOpen a.left ∧ Flat a.left ∧ (Nonempty X.left → Surjective a.left) := by
  have hX : UniversallyOpen X.hom := universallyOpen_over_field X.hom
  have e : a = lift a (snd G X) ≫ fst X X := by simp
  have h1 : IsIso (lift a (snd G X)).left :=
    inferInstanceAs (IsIso ((Over.forget (Spec (.of k))).map (lift a (snd G X))))
  have h2 : Flat (fst X X).left := inferInstanceAs (Flat (pullback.fst X.hom X.hom))
  have h3 : UniversallyOpen (fst X X).left := fst_mem @UniversallyOpen X.hom X.hom hX
  rw [e, Over.comp_left]
  refine ⟨inferInstance, inferInstance, fun ⟨x⟩ ↦ ?_⟩
  have h4 : Surjective X.hom := ⟨fun y ↦ ⟨x, Subsingleton.elim (α := PrimeSpectrum k) _ _⟩⟩
  have h5 : Surjective (fst X X).left := fst_mem @Surjective X.hom X.hom h4
  infer_instance

end Actions

end Buffalo.Groupes.Part03
