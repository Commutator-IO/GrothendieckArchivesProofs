/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import Buffalo.AlgebraicGeometry.GroupesPart03Stacks
public import Buffalo.AlgebraicGeometry.GroupesPart03l
import Grothendieck.Attr

/-!
# Buffalo lectures, algebraic groups, part 3: the neutral component as a projective limit

Entries `3ULFIl_2Wis-18681` and `-18745` of `docs/buffalo-groupes/index.tex` (session of
11 July 1973).

## Main definitions

* `ClopenNhd x`: the open and closed subschemes of `X` which contain `x`.
* `clopenDiagram x`, `clopenCone`: the inverse system of these subschemes, and the cone defined by a
  subscheme contained in all of them.

## Main results

* `component_eq_iInter`: in a group scheme over a field, without finiteness hypothesis, the
  connected component of a point is the intersection of the open and closed subsets containing it.
* `identity_isLimit`: `G⁰` is the projective limit of the open and closed subschemes of `G` which
  contain it, and its structure sheaf is induced by that of `G`.
* `identity_reduced_radicial`: over a perfect field, `G⁰_red → G⁰` is bijective on the points with
  values in every field.

## References

* the Buffalo lectures on algebraic groups (1973), video `3ULFIl_2Wis`
-/

@[expose] public section

namespace Buffalo.Groupes.Part03

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
  TopologicalSpace Buffalo.Groupes.Part02 Part02.EtalePi

universe u

section Scheme

variable {X Z T : Scheme.{u}}

/-- A flat closed immersion `Z → X` is determined by its image: a morphism `T → X` whose image is
contained in that of `Z` factors through `Z`. -/
theorem exists_factor_of_flat (i : Z ⟶ X) [IsClosedImmersion i] [Flat i] (f : T ⟶ X)
    (h : Set.range f ⊆ Set.range i) : ∃ g : T ⟶ Z, g ≫ i = f := by
  have h1 : Surjective (pullback.fst f i) := ⟨fun t ↦ by
    obtain ⟨z, hz⟩ := h ⟨t, rfl⟩
    obtain ⟨p, hp, -⟩ := Scheme.Pullback.exists_preimage_pullback t z hz.symm
    exact ⟨p, hp⟩⟩
  have h2 : Flat (pullback.fst f i) := fst_mem @Flat f i ‹_›
  have h3 : IsClosedImmersion (pullback.fst f i) := fst_mem @IsClosedImmersion f i ‹_›
  have h4 := Flat.isIso_of_surjective_of_mono (pullback.fst f i)
  exact ⟨inv (pullback.fst f i) ≫ pullback.snd f i, by
    rw [Category.assoc, ← pullback.condition, IsIso.inv_hom_id_assoc]⟩

/-- The structure sheaf of a flat closed subscheme is the sheaf induced on its image. -/
theorem isIso_stalkMap_of_flat (i : Z ⟶ X) [IsClosedImmersion i] [Flat i] (z : Z) :
    IsIso (i.stalkMap z) := by
  rw [ConcreteCategory.isIso_iff_bijective]
  refine ⟨?_, i.stalkMap_surjective z⟩
  algebraize [(i.stalkMap z).hom]
  have h1 : Module.Flat (X.presheaf.stalk (i z)) (Z.presheaf.stalk z) := Flat.stalkMap i z
  have h2 : IsLocalHom (algebraMap (X.presheaf.stalk (i z)) (Z.presheaf.stalk z)) :=
    i.toLRSHom.prop z
  have h3 : Module.FaithfullyFlat (X.presheaf.stalk (i z)) (Z.presheaf.stalk z) :=
    Module.FaithfullyFlat.of_flat_of_isLocalHom
  exact FaithfulSMul.algebraMap_injective _ _

/-- The open and closed subschemes of `X` which contain `x`. -/
abbrev ClopenNhd (x : X) : Type u := {U : X.Opens // IsClosed (U : Set X) ∧ x ∈ U}

instance (x : X) : IsCodirectedOrder (ClopenNhd x) where
  directed U V := ⟨⟨U.val ⊓ V.val, U.property.1.inter V.property.1, U.property.2, V.property.2⟩,
    (inf_le_left : U.val ⊓ V.val ≤ U.val), (inf_le_right : U.val ⊓ V.val ≤ V.val)⟩

instance (x : X) : Nonempty (ClopenNhd x) := ⟨⟨⊤, isClosed_univ, trivial⟩⟩

/-- The inverse system of the open and closed subschemes of `X` which contain `x`. -/
noncomputable def clopenDiagram (x : X) : ClopenNhd x ⥤ Scheme.{u} where
  obj U := U.val
  map {U V} f := X.homOfLE (show U.val ≤ V.val from leOfHom f)
  map_id U := X.homOfLE_rfl U.val
  map_comp f g := (X.homOfLE_homOfLE (leOfHom f) (leOfHom g)).symm

/-- The inclusion in `X` of a member of the diagram. -/
noncomputable def clopenι (x : X) (U : ClopenNhd x) : (clopenDiagram x).obj U ⟶ X := U.val.ι

theorem range_clopenι (x : X) (U : ClopenNhd x) : Set.range (clopenι x U) = U.val :=
  U.val.range_ι

instance (x : X) (U : ClopenNhd x) : IsOpenImmersion (clopenι x U) :=
  inferInstanceAs (IsOpenImmersion U.val.ι)

instance (x : X) (U : ClopenNhd x) : IsClosedImmersion (clopenι x U) := by
  refine .of_isPreimmersion _ ?_
  rw [range_clopenι]
  exact U.property.1

theorem clopenDiagram_map_ι (x : X) {U V : ClopenNhd x} (f : U ⟶ V) :
    (clopenDiagram x).map f ≫ clopenι x V = clopenι x U := X.homOfLE_ι (leOfHom f)

instance (x : X) {U V : ClopenNhd x} (f : U ⟶ V) : IsAffineHom ((clopenDiagram x).map f) := by
  have h3 : IsClosedImmersion ((clopenDiagram x).map f ≫ clopenι x V) := by
    rw [clopenDiagram_map_ι]
    infer_instance
  have : IsClosedImmersion ((clopenDiagram x).map f) := .of_comp _ (clopenι x V)
  infer_instance

/-- The cone defined by a morphism `Z → X` with image in all the open and closed subsets which
contain `x`. -/
noncomputable def clopenCone (x : X) (i : Z ⟶ X) (h : ∀ U : ClopenNhd x, Set.range i ⊆ U.val) :
    Cone (clopenDiagram x) where
  pt := Z
  π :=
    { app := fun U ↦ IsOpenImmersion.lift (clopenι x U) i (by
        rw [range_clopenι]
        exact h U)
      naturality := fun U V f ↦ by
        rw [← cancel_mono (clopenι x V)]
        change (𝟙 Z ≫ _) ≫ _ = (_ ≫ _) ≫ _
        rw [Category.id_comp, Category.assoc, clopenDiagram_map_ι, IsOpenImmersion.lift_fac,
          IsOpenImmersion.lift_fac] }

theorem clopenCone_π (x : X) (i : Z ⟶ X) (h : ∀ U : ClopenNhd x, Set.range i ⊆ U.val)
    (U : ClopenNhd x) :
    (show Z ⟶ (clopenDiagram x).obj U from (clopenCone x i h).π.app U) ≫ clopenι x U = i :=
  IsOpenImmersion.lift_fac _ _ _

/-- A flat closed subscheme whose image is the intersection of the open and closed subsets which
contain `x` is the limit of the corresponding subschemes. -/
theorem clopenCone_isLimit (x : X) (i : Z ⟶ X) [IsClosedImmersion i] [Flat i]
    (h : ∀ U : ClopenNhd x, Set.range i ⊆ U.val)
    (h' : ⋂ U : ClopenNhd x, (U.val : Set X) ⊆ Set.range i) :
    Nonempty (IsLimit (clopenCone x i h)) := by
  let U₀ : ClopenNhd x := ⟨⊤, isClosed_univ, trivial⟩
  let a (s : Cone (clopenDiagram x)) (U : ClopenNhd x) : s.pt ⟶ (clopenDiagram x).obj U :=
    s.π.app U
  have key : ∀ (s : Cone (clopenDiagram x)) (U : ClopenNhd x),
      a s U ≫ clopenι x U = a s U₀ ≫ clopenι x U₀ := fun s U ↦ by
    have h1 : a s U ≫ (clopenDiagram x).map (homOfLE (show U ≤ U₀ from fun _ _ ↦ trivial)) =
      a s U₀ := s.w _
    rw [← h1, Category.assoc, clopenDiagram_map_ι]
  have hf : ∀ s : Cone (clopenDiagram x), ∃ g : s.pt ⟶ Z, g ≫ i = a s U₀ ≫ clopenι x U₀ := by
    refine fun s ↦ exists_factor_of_flat i _ fun y ⟨t, ht⟩ ↦ h' (Set.mem_iInter.2 fun U ↦ ?_)
    rw [← key s U, Scheme.Hom.comp_apply] at ht
    rw [← ht, ← range_clopenι]
    exact ⟨_, rfl⟩
  choose g hg using hf
  refine ⟨⟨g, fun s U ↦ ?_, fun s m hm ↦ ?_⟩⟩
  · refine (cancel_mono (clopenι x U)).1 ?_
    exact ((Category.assoc _ _ _).trans (congrArg (g s ≫ ·) (clopenCone_π x i h U))).trans
      ((hg s).trans (key s U).symm)
  · refine (cancel_mono i).1 (Eq.trans ?_ (hg s).symm)
    have h1 : m ≫ (clopenCone x i h).π.app U₀ = a s U₀ := hm U₀
    exact ((congrArg (m ≫ ·) (clopenCone_π x i h U₀).symm).trans
      (Category.assoc _ _ _).symm).trans (congrArg (· ≫ clopenι x U₀) h1)

end Scheme

section Group

variable {k : Type u} [Field k]

/-- 3ULFIl_2Wis-8898 (2:28:18) [prop] In a group scheme over a field, without any finiteness
hypothesis, the connected component of a point `x` is the intersection of the open and closed
subsets containing `x`. -/
@[buffalo "3ULFIl_2Wis-8898"]
theorem component_eq_iInter (G : Over (Spec (.of k))) [GrpObj G] (x : G.left) :
    connectedComponent x = ⋂ U : ClopenNhd x, (U.val : Set G.left) := by
  refine Set.Subset.antisymm (Set.subset_iInter fun U ↦
    IsClopen.connectedComponent_subset ⟨U.property.1, U.val.isOpen⟩ U.property.2) fun y hy ↦ ?_
  let := ModObj.regular G
  obtain ⟨W, hxW, hW, hWc⟩ := torsor_exists_clopen_compact G (isTorsor_regular G) x
  let V : G.left.Opens := ⟨W, hW.isOpen⟩
  have : CompactSpace V := isCompact_iff_compactSpace.1 hWc
  have h0 : IsSeparated G.hom := isSeparated_over_field G
  have : QuasiSeparatedSpace V := by
    have : QuasiSeparated (V.ι ≫ G.hom) := inferInstance
    exact quasiSeparatedSpace_of_quasiSeparated (V.ι ≫ G.hom)
  have hyW : y ∈ W := Set.mem_iInter.1 hy ⟨V, hW.isClosed, hxW⟩
  have h1 : (⟨y, hyW⟩ : (V : Scheme.{u})) ∈
      connectedComponent (⟨x, hxW⟩ : (V : Scheme.{u})) := by
    refine (connectedComponent_eq_iInter V.toScheme _).ge (Set.mem_iInter.2 fun ⟨U, hU, hxU⟩ ↦ ?_)
    have h2 : IsClosed (V.ι '' U) :=
      (hW.isClosed.isClosedEmbedding_subtypeVal.isClosedMap _ hU.isClosed)
    obtain ⟨z, hz, hzy⟩ := Set.mem_iInter.1 hy
      ⟨⟨V.ι '' U, V.ι.isOpenEmbedding.isOpenMap _ hU.isOpen⟩, h2, ⟨_, hxU, rfl⟩⟩
    have h3 : z = ⟨y, hyW⟩ := V.ι.isOpenEmbedding.injective hzy
    rwa [← h3]
  exact (isPreconnected_connectedComponent.image V.ι
    V.ι.continuous.continuousOn).subset_connectedComponent ⟨_, mem_connectedComponent, rfl⟩
      ⟨_, h1, rfl⟩

/-- 3ULFIl_2Wis-18681 (5:11:21) [prop] For every group scheme `G` over a field, the neutral
component `G⁰` is the underlying space of a closed subgroup scheme, with the structure sheaf induced
by that of `G`; it is the limit of the filtered inverse system of the open and closed subschemes of
`G` which contain it, whose transition morphisms are affine. -/
@[buffalo "3ULFIl_2Wis-18681"]
theorem identity_isLimit (G : Grp (Over (Spec (.of k)))) :
    ∃ H : ClosedSubgroupScheme G,
      Set.range H.ι.hom.hom.left = connectedComponent (identityPoint k G) ∧
      (∀ z, IsIso (H.ι.hom.hom.left.stalkMap z)) ∧
      (∀ {U V : ClopenNhd (identityPoint k G)} (f : U ⟶ V),
        IsAffineHom ((clopenDiagram (identityPoint k G)).map f)) ∧
      ∃ h : ∀ U : ClopenNhd (identityPoint k G), Set.range H.ι.hom.hom.left ⊆ U.val,
        Nonempty (IsLimit (clopenCone (identityPoint k G) H.ι.hom.hom.left h)) := by
  obtain ⟨H, h1, h2, -⟩ := identity_subgroup G
  have := H.isClosedImmersion
  have h3 := component_eq_iInter G.X (identityPoint k G)
  refine ⟨H, h1, isIso_stalkMap_of_flat _, inferInstance, fun U ↦ ?_, ?_⟩
  · rw [h1, h3]
    exact Set.iInter_subset _ U
  · refine clopenCone_isLimit _ _ _ ?_
    rw [h1, h3]

/-- 3ULFIl_2Wis-18745 (5:12:25) [prop] Over a perfect field, `G⁰_red` is a closed subgroup scheme
of `G` contained in `G⁰`. The inclusion `G⁰_red → G⁰` is a surjective closed immersion, and
`G⁰_red(K) = G⁰(K)` for every extension `K` of `k`: all the points of `G⁰/G⁰_red` with values in a
field are trivial. -/
@[buffalo "3ULFIl_2Wis-18745"]
theorem identity_reduced_radicial [PerfectField k] (G : Grp (Over (Spec (.of k)))) :
    ∃ (H N : ClosedSubgroupScheme G) (j : N.carrier ⟶ H.carrier), j ≫ H.ι = N.ι ∧
      Set.range H.ι.hom.hom.left = connectedComponent (identityPoint k G) ∧
      Flat H.ι.hom.hom.left ∧ IsReduced N.carrier.X.left ∧
      GeometricallyConnected N.carrier.X.hom ∧
      (LocallyOfFiniteType G.X.hom → Smooth N.carrier.X.hom) ∧
      IsClosedImmersion j.hom.hom.left ∧ Surjective j.hom.hom.left ∧
      ∀ (K : Type u) [Field K] [Algebra k K],
        Function.Bijective fun x : sp k K ⟶ N.carrier.X ↦ x ≫ j.hom.hom := by
  obtain ⟨H, h1, h2, -⟩ := identity_subgroup G
  obtain ⟨N, h3, h4, h5, h6⟩ := identity_reduced_smooth G
  have := H.isClosedImmersion
  have := N.isClosedImmersion
  obtain ⟨g, hg⟩ := exists_factor_of_flat H.ι.hom.hom.left N.ι.hom.hom.left (by rw [h1, h3])
  let g' : N.carrier.X ⟶ H.carrier.X := Over.homMk g (by
    rw [← Over.w H.ι.hom.hom, ← Category.assoc, hg, Over.w])
  have hg' : g' ≫ H.ι.hom.hom = N.ι.hom.hom := by
    ext : 1
    exact hg
  have hm : Mono H.ι.hom.hom := (Over.forget _).mono_of_mono_map
    (inferInstance : Mono H.ι.hom.hom.left)
  have h7 : IsMonHom g' := by
    refine ⟨?_, ?_⟩
    · rw [← cancel_mono H.ι.hom.hom, Category.assoc, hg', IsMonHom.one_hom, IsMonHom.one_hom]
    · rw [← cancel_mono H.ι.hom.hom, Category.assoc, Category.assoc, hg', IsMonHom.mul_hom,
        IsMonHom.mul_hom, ← Category.assoc, tensorHom_comp_tensorHom, hg']
  have h8 : IsClosedImmersion g := by
    have : IsClosedImmersion (g ≫ H.ι.hom.hom.left) := by rwa [hg]
    exact .of_comp g H.ι.hom.hom.left
  have h9 : Surjective g := ⟨fun z ↦ by
    obtain ⟨n, hn⟩ : H.ι.hom.hom.left z ∈ Set.range N.ι.hom.hom.left := by
      rw [h3, ← h1]
      exact ⟨z, rfl⟩
    refine ⟨n, H.ι.hom.hom.left.isEmbedding.injective ?_⟩
    rw [← Scheme.Hom.comp_apply, hg, hn]⟩
  refine ⟨H, N, Grp.homMk g', ?_, h1, h2, h4, h5, h6, h8, h9, fun K _ _ ↦ ⟨fun x y h ↦ ?_,
    fun y ↦ ?_⟩⟩
  · ext : 2
    exact congrArg CommaMorphism.left hg'
  · have h10 : Mono g := inferInstance
    have : Mono g' := (Over.forget _).mono_of_mono_map h10
    exact (cancel_mono g').1 h
  · have h10 : Surjective (pullback.fst y.left g) := fst_mem @Surjective _ _ h9
    have h11 : IsClosedImmersion (pullback.fst y.left g) := fst_mem @IsClosedImmersion _ _ h8
    have h12 : IsReduced (sp k K).left := inferInstanceAs (IsReduced (Spec (.of K)))
    have h13 := isIso_of_isClosedImmersion_of_surjective (pullback.fst y.left g)
    have h14 : (inv (pullback.fst y.left g) ≫ pullback.snd y.left g) ≫ g = y.left := by
      rw [Category.assoc, ← pullback.condition, IsIso.inv_hom_id_assoc]
    refine ⟨Over.homMk (inv (pullback.fst y.left g) ≫ pullback.snd y.left g) ?_, ?_⟩
    · rw [← Over.w g', ← Over.w y, ← Category.assoc]
      exact congrArg (· ≫ H.carrier.X.hom) h14
    · ext : 1
      exact h14

end Group

end Buffalo.Groupes.Part03
