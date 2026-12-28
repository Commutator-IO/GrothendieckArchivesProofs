/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.AlgebraicGeometry.GroupesPart03Stacks
public import Buffalo.AlgebraicGeometry.GroupesPart03g
import Grothendieck.Attr
import StacksFrontier.AlgebraicGeometry.GroupScheme.OverField.IdentitySubgroup

/-!
# Buffalo, algebraic groups, Part 03: the image of the neutral component

Entry `3ULFIl_2Wis-17079` of `docs/buffalo-groupes/index.tex`, for groups of finite type.

## Main results

* `image_identityComponent`: if a homomorphism `f : G → H` between groups of finite type over a
  field is generalizing at one point, then `f(G⁰) = H⁰`.

## Implementation notes

The image of `f` is closed; if `f` is generalizing at `x`, it contains the generic point of the
component of `f(x)`, hence this component. Over an algebraically closed field this irreducible
component is contained in one of the finitely many closed sets `f(g G⁰) = f(g) f(G⁰)`, and a
translation gives `H⁰ ⊆ f(G⁰)`.

## References

* the Buffalo lectures on algebraic groups (1973), video `3ULFIl_2Wis`
-/

@[expose] public section

namespace Buffalo.Groupes.Part03

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
  TopologicalSpace Topology

universe u

variable {k : Type u} [Field k]

/-- Right translations permute the connected components of the rational points. -/
theorem rightTranslation_image_component (G : Over (Spec (.of k))) [GrpObj G]
    (a b : 𝟙_ (Over (Spec (.of k))) ⟶ G) :
    (rightTranslation a).left '' connectedComponent (pt b) = connectedComponent (pt (b * a)) := by
  have h : ∀ a b : 𝟙_ (Over (Spec (.of k))) ⟶ G,
      (rightTranslation a).left '' connectedComponent (pt b) ⊆ connectedComponent (pt (b * a)) :=
    fun a b ↦ (isPreconnected_connectedComponent.image _
      (rightTranslation a).left.continuous.continuousOn).subset_connectedComponent
        ⟨pt b, mem_connectedComponent, by rw [← pt_comp, comp_rightTranslation]⟩
  refine (h a b).antisymm fun z hz ↦ ?_
  have h1 := h a⁻¹ (b * a) ⟨z, hz, rfl⟩
  rw [mul_inv_cancel_right] at h1
  refine ⟨_, h1, ?_⟩
  have h2 : (rightTranslation a⁻¹).left ≫ (rightTranslation a).left = 𝟙 G.left := by
    rw [← Over.comp_left, rightTranslation_comp, inv_mul_cancel, rightTranslation_one]
    rfl
  exact (Scheme.Hom.comp_apply _ _ _).symm.trans congr($h2 z)

theorem identityPoint_eq_unit (G : Grp (Over (Spec (.of k)))) :
    identityPoint k G = η[G.X].left (default : Spec (.of k)) := by
  simp [identityPoint]

theorem identityPoint_eq_pt (G : Grp (Over (Spec (.of k)))) :
    identityPoint k G = pt (1 : 𝟙_ (Over (Spec (.of k))) ⟶ G.X) := by
  have h0 : η[G.X] = 1 := by rw [Hom.one_def, toUnit_unit, Category.id_comp]
  have h1 : (default : Spec (.of k)) = IsLocalRing.closedPoint k :=
    Subsingleton.elim (α := PrimeSpectrum k) _ _
  rw [identityPoint_eq_unit, h0]
  exact congrArg (fun x : Spec (.of k) ↦ (1 : 𝟙_ (Over (Spec (.of k))) ⟶ G.X).left x) h1

section AlgClosed

variable [IsAlgClosed k] {G H : Grp (Over (Spec (.of k)))} [LocallyOfFiniteType G.X.hom]
  [LocallyOfFiniteType H.X.hom] [QuasiCompact G.X.hom] [QuasiCompact H.X.hom] (f : G ⟶ H)

/-- The image of the component of a rational point is closed. -/
theorem isClosed_image_component (a : 𝟙_ (Over (Spec (.of k))) ⟶ G.X) :
    f.hom.hom.left '' connectedComponent (pt a) =
        (rightTranslation (a ≫ f.hom.hom)).left ''
          (f.hom.hom.left '' connectedComponent (pt (1 : 𝟙_ (Over (Spec (.of k))) ⟶ G.X))) ∧
      IsClosed (f.hom.hom.left '' connectedComponent (pt a)) := by
  have h1 : f.hom.hom.left '' connectedComponent (pt a) =
      (rightTranslation (a ≫ f.hom.hom)).left ''
        (f.hom.hom.left '' connectedComponent (pt (1 : 𝟙_ (Over (Spec (.of k))) ⟶ G.X))) := by
    have h2 := rightTranslation_image_component G.X a 1
    rw [_root_.one_mul] at h2
    rw [← h2, Set.image_image, Set.image_image]
    refine Set.image_congr fun x _ ↦ ?_
    have h3 : (rightTranslation a).left ≫ f.hom.hom.left =
        f.hom.hom.left ≫ (rightTranslation (a ≫ f.hom.hom)).left := by
      rw [← Over.comp_left, ← Over.comp_left, rightTranslation_hom]
    exact ((Scheme.Hom.comp_apply _ _ _).symm.trans congr($h3 x)).trans
      (Scheme.Hom.comp_apply _ _ _)
  refine ⟨h1, ?_⟩
  let K := identityComponent k G
  have := K.isClosedImmersion
  have hw : K.ι.hom.hom.left ≫ G.X.hom = K.carrier.X.hom := Over.w K.ι.hom.hom
  have hK1 : LocallyOfFiniteType K.carrier.X.hom := by
    rw [← hw]
    infer_instance
  have hK2 : QuasiCompact K.carrier.X.hom := by
    rw [← hw]
    infer_instance
  have h4 : IsClosed (Set.range (K.ι ≫ f).hom.hom.left) :=
    isClosed_range_of_isAlgClosed (K.ι ≫ f).hom.hom
  have h5 : Set.range (K.ι ≫ f).hom.hom.left =
      f.hom.hom.left '' connectedComponent (pt (1 : 𝟙_ (Over (Spec (.of k))) ⟶ G.X)) := by
    have h6 : (K.ι ≫ f).hom.hom.left = K.ι.hom.hom.left ≫ f.hom.hom.left := rfl
    rw [h6, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, ← identityPoint_eq_pt,
      ← identityComponent_range k G]
  rw [h1, ← h5]
  have : IsIso (rightTranslation (a ≫ f.hom.hom)).left :=
    inferInstanceAs (IsIso ((Over.forget _).map (rightTranslation (a ≫ f.hom.hom))))
  exact (rightTranslation (a ≫ f.hom.hom)).left.homeomorph.isClosedMap _ h4

/-- If the image contains a component, the neutral component is the image of the neutral
component. -/
theorem image_component_of_isAlgClosed {y : H.X.left}
    (hy : connectedComponent y ⊆ Set.range f.hom.hom.left) :
    f.hom.hom.left '' connectedComponent (identityPoint k G) =
      connectedComponent (identityPoint k H) := by
  have hJ := LocallyOfFiniteType.jacobsonSpace G.X.hom
  have hcG : CompactSpace G.X.left := QuasiCompact.compactSpace_of_compactSpace G.X.hom
  have hN : IsLocallyNoetherian G.X.left := LocallyOfFiniteType.isLocallyNoetherian G.X.hom
  have hGn : IsNoetherian G.X.left := {}
  have hGn' : NoetherianSpace G.X.left := inferInstance
  have hsub : ∀ a : 𝟙_ (Over (Spec (.of k))) ⟶ G.X,
      f.hom.hom.left '' connectedComponent (pt a) ⊆ connectedComponent (pt (a ≫ f.hom.hom)) :=
    fun a ↦ (isPreconnected_connectedComponent.image _
      f.hom.hom.left.continuous.continuousOn).subset_connectedComponent
        ⟨pt a, mem_connectedComponent, (pt_comp _ _).symm⟩
  have hpt : ∀ x : G.X.left, ∃ a : 𝟙_ (Over (Spec (.of k))) ⟶ G.X,
      connectedComponent x = connectedComponent (pt a) := fun x ↦ by
    obtain ⟨z, hz, hzc⟩ := nonempty_inter_closedPoints ⟨x, mem_connectedComponent⟩
      (component_irreducible G x).2.2.isLocallyClosed
    obtain ⟨a, rfl⟩ := exists_pt hzc
    exact ⟨a, connectedComponent_eq hz⟩
  have hfin : (Set.range (connectedComponent : G.X.left → Set G.X.left)).Finite := by
    rw [components_eq_irreducibleComponents G]
    exact NoetherianSpace.finite_irreducibleComponents
  have hfin' := hfin.image fun C ↦ f.hom.hom.left '' C
  obtain ⟨Z, hZ, hyZ⟩ := isIrreducible_iff_sUnion_isClosed.mp (component_irreducible H y).1
    hfin'.toFinset (fun Z hZ ↦ by
      obtain ⟨_, ⟨x, rfl⟩, rfl⟩ := hfin'.mem_toFinset.mp hZ
      obtain ⟨a, ha⟩ := hpt x
      dsimp only
      rw [ha]
      exact (isClosed_image_component f a).2) (by
      rw [hfin'.coe_toFinset]
      intro z hz
      obtain ⟨x, rfl⟩ := hy hz
      exact ⟨_, ⟨_, ⟨x, rfl⟩, rfl⟩, x, mem_connectedComponent, rfl⟩)
  obtain ⟨_, ⟨x, rfl⟩, rfl⟩ := hfin'.mem_toFinset.mp hZ
  obtain ⟨a, ha⟩ := hpt x
  dsimp only at hyZ
  rw [ha] at hyZ
  have h1 : connectedComponent y = connectedComponent (pt (a ≫ f.hom.hom)) :=
    (connectedComponent_eq (hsub a (hyZ mem_connectedComponent))).symm
  rw [h1, (isClosed_image_component f a).1] at hyZ
  rw [identityPoint_eq_pt, identityPoint_eq_pt]
  refine Set.Subset.antisymm ?_ fun z hz ↦ ?_
  · have h2 := hsub 1
    rwa [one_comp] at h2
  · have h3 := rightTranslation_image_component H.X (a ≫ f.hom.hom) 1
    rw [_root_.one_mul] at h3
    obtain ⟨w, hw, hwz⟩ := hyZ (h3 ▸ ⟨z, hz, rfl⟩ :
      (rightTranslation (a ≫ f.hom.hom)).left z ∈ connectedComponent (pt (a ≫ f.hom.hom)))
    have : IsIso (rightTranslation (a ≫ f.hom.hom)).left :=
      inferInstanceAs (IsIso ((Over.forget _).map (rightTranslation (a ≫ f.hom.hom))))
    exact (rightTranslation (a ≫ f.hom.hom)).left.homeomorph.injective hwz ▸ hw

end AlgClosed

/-- The projection `G_K → G` maps the component of `y` onto the component of its image. -/
theorem component_baseChange (G : Grp (Over (Spec (.of k)))) [LocallyOfFiniteType G.X.hom]
    {K : Type u} [Field K] [Algebra k K] [Algebra.IsIntegral k K]
    (y : (pullback G.X.hom (Spec.map (CommRingCat.ofHom (algebraMap k K))) : Scheme.{u})) :
    connectedComponent (pullback.fst G.X.hom (Spec.map (CommRingCat.ofHom (algebraMap k K))) y) =
      pullback.fst G.X.hom (Spec.map (CommRingCat.ofHom (algebraMap k K))) ''
        connectedComponent y := by
  let g : Spec (.of K) ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k K))
  let GK : Grp (Over (Spec (.of K))) := (Over.pullback g).mapGrp.obj G
  have hf : LocallyOfFiniteType GK.X.hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd G.X.hom g))
  let π : GK.X.left ⟶ G.X.left := pullback.fst G.X.hom g
  have hg : IsIntegralHom g := by
    rw [IsIntegralHom.SpecMap_iff]
    exact algebraMap_isIntegral_iff.mpr inferInstance
  have h3 : IsIntegralHom π := pullback_fst_mem @IsIntegralHom G.X.hom g hg
  have h5 : UniversallyOpen π :=
    pullback_fst_mem @UniversallyOpen G.X.hom g (Part02.universallyOpen_over_field g)
  have hopen := (component_irreducible GK y).2.2
  have hclopen : IsClopen (π '' connectedComponent y) :=
    ⟨π.isClosedMap _ isClosed_connectedComponent, π.isOpenMap _ hopen⟩
  refine le_antisymm (hclopen.connectedComponent_subset ⟨y, mem_connectedComponent, rfl⟩) ?_
  exact (isPreconnected_connectedComponent.image _
    π.continuous.continuousOn).subset_connectedComponent ⟨y, mem_connectedComponent, rfl⟩

/-- The projection `G_K → G` maps the neutral point to the neutral point. -/
theorem identityPoint_baseChange (G : Grp (Over (Spec (.of k)))) {K : Type u} [Field K]
    [Algebra k K] :
    pullback.fst G.X.hom (Spec.map (CommRingCat.ofHom (algebraMap k K)))
      (identityPoint K ((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap k K)))).mapGrp.obj
        G)) = identityPoint k G := by
  let g : Spec (.of K) ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k K))
  let F := Over.pullback g
  let GK : Grp (Over (Spec (.of K))) := F.mapGrp.obj G
  let w : (F.obj (𝟙_ (Over (Spec (.of k))))).left :=
    (Functor.LaxMonoidal.ε F).left (default : Spec (.of K))
  have h1 : η[GK.X].left (default : Spec (.of K)) = (F.map η[G.X]).left w := by
    have h : η[GK.X] = Functor.LaxMonoidal.ε F ≫ F.map η[G.X] := rfl
    rw [h]
    exact Scheme.Hom.comp_apply _ _ _
  have h2 := (isPullback_baseChange η[G.X] g).w
  have h3 : pullback.fst G.X.hom g ((F.map η[G.X]).left w) =
      η[G.X].left (pullback.fst (𝟙_ (Over (Spec (.of k)))).hom g w) :=
    ((Scheme.Hom.comp_apply _ _ _).symm.trans congr($(h2.symm) w)).trans
      (Scheme.Hom.comp_apply _ _ _)
  rw [identityPoint_eq_unit G, identityPoint_eq_unit]
  refine (congrArg (pullback.fst G.X.hom g) h1).trans (h3.trans ?_)
  exact congrArg (fun x : Spec (.of k) ↦ η[G.X].left x)
    (Subsingleton.elim (α := PrimeSpectrum k) _ _)

/-- 3ULFIl_2Wis-17079 (4:44:39) [prop] **If a homomorphism `f : G → H` between groups of finite type
over a field is generalizing at one point `x` (every generalization of `f(x)` is the image of a
generalization of `x`), then `f(G⁰) = H⁰`.** The finiteness of `G` and `H` is an added
hypothesis. -/
@[buffalo "3ULFIl_2Wis-17079"]
theorem image_identityComponent {G H : Grp (Over (Spec (.of k)))} [LocallyOfFiniteType G.X.hom]
    [LocallyOfFiniteType H.X.hom] [QuasiCompact G.X.hom] [QuasiCompact H.X.hom] (f : G ⟶ H)
    (x : G.X.left)
    (hx : ∀ y, y ⤳ f.hom.hom.left x → ∃ x', x' ⤳ x ∧ f.hom.hom.left x' = y) :
    f.hom.hom.left '' connectedComponent (identityPoint k G) =
      connectedComponent (identityPoint k H) := by
  -- the image contains the component of `f x`
  have hsub : connectedComponent (f.hom.hom.left x) ⊆ Set.range f.hom.hom.left := by
    obtain ⟨y, hy⟩ := QuasiSober.sober (component_irreducible H (f.hom.hom.left x)).1
      isClosed_connectedComponent
    have hy' : closure {y} = connectedComponent (f.hom.hom.left x) := hy
    obtain ⟨x', -, hx'⟩ := hx y (specializes_iff_mem_closure.mpr (hy' ▸ mem_connectedComponent))
    rw [← hy']
    exact closure_minimal (Set.singleton_subset_iff.mpr ⟨x', hx'⟩)
      (isClosed_range_hom f.hom.hom)
  let Ω := AlgebraicClosure k
  let g : Spec (.of Ω) ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k Ω))
  let F := Over.pullback g
  let GΩ : Grp (Over (Spec (.of Ω))) := F.mapGrp.obj G
  let HΩ : Grp (Over (Spec (.of Ω))) := F.mapGrp.obj H
  let fΩ : GΩ ⟶ HΩ := F.mapGrp.map f
  have : LocallyOfFiniteType GΩ.X.hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd G.X.hom g))
  have : LocallyOfFiniteType HΩ.X.hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd H.X.hom g))
  have : QuasiCompact GΩ.X.hom := inferInstanceAs (QuasiCompact (pullback.snd G.X.hom g))
  have : QuasiCompact HΩ.X.hom := inferInstanceAs (QuasiCompact (pullback.snd H.X.hom g))
  let πG : GΩ.X.left ⟶ G.X.left := pullback.fst G.X.hom g
  let πH : HΩ.X.left ⟶ H.X.left := pullback.fst H.X.hom g
  have hpb : IsPullback πG fΩ.hom.hom.left f.hom.hom.left πH := isPullback_baseChange f.hom.hom g
  have h1 : Surjective g := ⟨fun y ↦ ⟨default, Subsingleton.elim (α := PrimeSpectrum k) _ _⟩⟩
  have h2 : Surjective πH := pullback_fst_mem @Surjective H.X.hom g h1
  have hπ : ∀ z, πH (fΩ.hom.hom.left z) = f.hom.hom.left (πG z) := fun z ↦
    ((Scheme.Hom.comp_apply _ _ _).symm.trans congr($(hpb.w.symm) z)).trans
      (Scheme.Hom.comp_apply _ _ _)
  obtain ⟨y, hy⟩ := πH.surjective (f.hom.hom.left x)
  have hsubΩ : connectedComponent y ⊆ Set.range fΩ.hom.hom.left := by
    intro z hz
    have h3 : πH z ∈ connectedComponent (πH y) := by
      rw [show connectedComponent (πH y) = πH '' connectedComponent y from
        component_baseChange H y]
      exact ⟨z, hz, rfl⟩
    rw [hy] at h3
    obtain ⟨a, ha⟩ := hsub h3
    obtain ⟨w, -, hw⟩ := Scheme.Pullback.exists_preimage_pullback a z ha
    exact ⟨hpb.isoPullback.inv w, ((Scheme.Hom.comp_apply _ _ _).symm.trans
      congr($(hpb.isoPullback_inv_snd) w)).trans hw⟩
  have key := image_component_of_isAlgClosed fΩ hsubΩ
  have hG : connectedComponent (identityPoint k G) =
      πG '' connectedComponent (identityPoint Ω GΩ) := by
    rw [← identityPoint_baseChange G (K := Ω)]
    exact component_baseChange G _
  have hH : connectedComponent (identityPoint k H) =
      πH '' connectedComponent (identityPoint Ω HΩ) := by
    rw [← identityPoint_baseChange H (K := Ω)]
    exact component_baseChange H _
  rw [hG, hH, ← key, Set.image_image, Set.image_image]
  exact Set.image_congr fun z _ ↦ (hπ z).symm

end Buffalo.Groupes.Part03
