/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import Buffalo.AlgebraicGeometry.GroupesPart03s
public import Buffalo.AlgebraicGeometry.GroupesPart03eStacks
import Grothendieck.Attr
import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.ConnectedSeparablyClosed

/-!
# Buffalo lectures, algebraic groups, part 3: the profinite group `G/G⁰`

Entry `3ULFIl_2Wis-8752` of `docs/buffalo-groupes/index.tex` (session of 2 July 1973).

Let `G` be an arbitrary group scheme over `k`, and `Ω` a separable closure of `k`. The lecture
defines `G/G⁰` as `π₀(G/k)`. We construct the group with an action of `π = Gal(Ω/k)` to which this
pro-étale group corresponds: the space `π₀(G_Ω)` of the connected components of `G_Ω`.

## Main definitions

* `GeomPiZero G Ω`: the space of the connected components of `G_Ω`, with the quotient topology.

## Main results

* `mk_eq_of_fst_snd`: over a separably closed field, `π₀(X × Y) = π₀(X) × π₀(Y)`.
* the instances `Group`, `IsTopologicalGroup`, `TotallySeparatedSpace`, `LocallyCompactSpace` (and
  `CompactSpace` if `G` is quasi-compact), `MulDistribMulAction` and `ContinuousSMul` for
  `GeomPiZero G Ω`.
* `geomPiZero_profinite`: the summary.

## Implementation notes

The group law is characterised by `GeomPiZero.mk_mul`: for every `k`-scheme `T`, the map
`G(T) × Ω(T) → π₀(G_Ω)` defined by a point of `T` is multiplicative in the first variable.

## References

* the Buffalo lectures on algebraic groups (1973), video `3ULFIl_2Wis`
-/

@[expose] public section

namespace Buffalo.Groupes.Part03

open CategoryTheory hiding ConnectedComponents ConnectedComponents.mk
open CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
  TopologicalSpace Topology TensorProduct Buffalo.Groupes.Part02 Part02.EtalePi

universe u

/-! ## Components of a product over a separably closed field -/

section Product

variable {K : Type u} [Field K] [IsSepClosed K]

/-- Over a separably closed field, two points of a product are in the same connected component as
soon as their projections are. -/
theorem mk_eq_of_fst_snd {A B : Scheme.{u}} (a : A ⟶ Spec (.of K)) (b : B ⟶ Spec (.of K))
    (z z' : (pullback a b : Scheme.{u}))
    (h : ConnectedComponents.mk (pullback.fst a b z) = ConnectedComponents.mk (pullback.fst a b z'))
    (h' : ConnectedComponents.mk (pullback.snd a b z) =
      ConnectedComponents.mk (pullback.snd a b z')) :
    ConnectedComponents.mk z = ConnectedComponents.mk z' := by
  -- a component, with its reduced structure
  have key : ∀ {A : Scheme.{u}} (x : A), ∃ (C : Scheme.{u}) (i : C ⟶ A), ConnectedSpace C ∧
      Set.range i = connectedComponent x := by
    intro A x
    let I := Scheme.IdealSheafData.vanishingIdeal
      (⟨connectedComponent x, isClosed_connectedComponent⟩ : Closeds A)
    have hr : Set.range I.subschemeι = connectedComponent x := by
      rw [Scheme.IdealSheafData.range_subschemeι,
        Scheme.IdealSheafData.coe_support_vanishingIdeal]
      rfl
    refine ⟨I.subscheme, I.subschemeι, ?_, hr⟩
    have h1 : _root_.IsPreconnected (Set.univ : Set I.subscheme) := by
      refine I.subschemeι.isEmbedding.isInducing.isPreconnected_image.1 ?_
      rw [Set.image_univ, hr]
      exact isPreconnected_connectedComponent
    obtain ⟨c, -⟩ : x ∈ Set.range I.subschemeι := hr ▸ mem_connectedComponent
    have : PreconnectedSpace I.subscheme := ⟨h1⟩
    exact ⟨⟨c⟩⟩
  obtain ⟨C, i, hC, hi⟩ := key (pullback.fst a b z')
  obtain ⟨C', i', hC', hi'⟩ := key (pullback.snd a b z')
  have h1 : GeometricallyConnected (i ≫ a) := (geometricallyConnected_iff_connectedSpace K _).2 hC
  have h2 : UniversallyOpen (i ≫ a) := Part02.universallyOpen_over_field _
  have h3 : ConnectedSpace ↥(pullback (i ≫ a) (i' ≫ b)) := inferInstance
  let j : pullback (i ≫ a) (i' ≫ b) ⟶ pullback a b :=
    pullback.map _ _ _ _ i i' (𝟙 _) (Category.comp_id _) (Category.comp_id _)
  have h4 : Set.range j = pullback.fst a b ⁻¹' Set.range i ∩ pullback.snd a b ⁻¹' Set.range i' :=
    Scheme.Pullback.range_map _ _ _ _ _ _ _ _ _
  rw [hi, hi'] at h4
  have h5 : z ∈ Set.range j := by
    rw [h4]
    exact ⟨ConnectedComponents.coe_eq_coe'.1 h, ConnectedComponents.coe_eq_coe'.1 h'⟩
  have h6 : z' ∈ Set.range j := by
    rw [h4]
    exact ⟨mem_connectedComponent, mem_connectedComponent⟩
  exact ConnectedComponents.coe_eq_coe'.2
    ((isPreconnected_range j.continuous).subset_connectedComponent h6 h5)

end Product

variable {k : Type u} [Field k] (Ω : Type u) [Field Ω] [Algebra k Ω]

/-- The square which expresses that `(X × Y)_W = X_W ×_W Y_W`. -/
theorem isPullback_whiskerRight_fst_snd (X Y W : Over (Spec (.of k))) :
    IsPullback (fst X Y ▷ W) (snd X Y ▷ W) (snd X W) (snd Y W) := by
  refine ⟨⟨by simp⟩, ⟨PullbackCone.IsLimit.mk _
    (fun s ↦ lift (lift (s.fst ≫ fst _ _) (s.snd ≫ fst _ _)) (s.fst ≫ snd _ _)) (fun s ↦ ?_)
    (fun s ↦ ?_) (fun s m h h' ↦ ?_)⟩⟩
  · ext1 <;> simp
  · ext1
    · simp
    · simpa using s.condition
  · ext1
    · ext1
      · simp [← h]
      · simp [← h']
    · simp [← h]

/-- `π₀((X × Y)_Ω) → π₀(X_Ω) × π₀(Y_Ω)` is injective. -/
theorem geom_mk_eq [IsSepClosed Ω] (X Y : Over (Spec (.of k)))
    (z z' : ((X ⊗ Y) ⊗ sp k Ω).left)
    (h : ConnectedComponents.mk ((fst X Y ▷ sp k Ω).left z) =
      ConnectedComponents.mk ((fst X Y ▷ sp k Ω).left z'))
    (h' : ConnectedComponents.mk ((snd X Y ▷ sp k Ω).left z) =
      ConnectedComponents.mk ((snd X Y ▷ sp k Ω).left z')) :
    ConnectedComponents.mk z = ConnectedComponents.mk z' := by
  have hsq : IsPullback (fst X Y ▷ sp k Ω).left (snd X Y ▷ sp k Ω).left (snd X (sp k Ω)).left
    (snd Y (sp k Ω)).left := (isPullback_whiskerRight_fst_snd X Y (sp k Ω)).map (Over.forget _)
  have h1 : ∀ w, pullback.fst (snd X (sp k Ω)).left (snd Y (sp k Ω)).left (hsq.isoPullback.hom w) =
      (fst X Y ▷ sp k Ω).left w := fun w ↦ by
    rw [← Scheme.Hom.comp_apply, hsq.isoPullback_hom_fst]
  have h2 : ∀ w, pullback.snd (snd X (sp k Ω)).left (snd Y (sp k Ω)).left (hsq.isoPullback.hom w) =
      (snd X Y ▷ sp k Ω).left w := fun w ↦ by
    rw [← Scheme.Hom.comp_apply, hsq.isoPullback_hom_snd]
  have h3 := mk_eq_of_fst_snd (K := Ω) (snd X (sp k Ω)).left (snd Y (sp k Ω)).left
    (hsq.isoPullback.hom z) (hsq.isoPullback.hom z') (by rw [h1, h1, h]) (by rw [h2, h2, h'])
  have h4 := congrArg hsq.isoPullback.inv.continuous.connectedComponentsMap h3
  have h5 : ∀ w, hsq.isoPullback.inv (hsq.isoPullback.hom w) = w := fun w ↦ by
    rw [← Scheme.Hom.comp_apply, Iso.hom_inv_id]
    rfl
  have h6 : ∀ w, hsq.isoPullback.inv.continuous.connectedComponentsMap
      (ConnectedComponents.mk (hsq.isoPullback.hom w)) = ConnectedComponents.mk w := fun w ↦
    congrArg ConnectedComponents.mk (h5 w)
  rwa [h6, h6] at h4

/-- `(X × Y)_Ω → X_Ω × Y_Ω` is surjective. -/
theorem geom_exists (X Y : Over (Spec (.of k))) (x : (X ⊗ sp k Ω).left) (y : (Y ⊗ sp k Ω).left) :
    ∃ z, (fst X Y ▷ sp k Ω).left z = x ∧ (snd X Y ▷ sp k Ω).left z = y :=
  exists_point_of_isPullback ((isPullback_whiskerRight_fst_snd X Y (sp k Ω)).map (Over.forget _))
    x y (Subsingleton.elim (α := PrimeSpectrum Ω) _ _)

/-! ## The group of the components of `G_Ω` -/

/-- 3ULFIl_2Wis-8752 (2:25:52) [def] The space `π₀(G_Ω)` of the connected components of `G_Ω`, for
an arbitrary group scheme `G` over `k` and an extension `Ω` of `k`, supposed to be a separable
closure in the applications. With its group structure and the action of `π = Gal(Ω/k)`, it defines
the pro-étale group `G/G⁰ = π₀(G/k)` of the lecture. -/
@[buffalo "3ULFIl_2Wis-8752"]
def GeomPiZero (G : Over (Spec (.of k))) : Type u := ConnectedComponents (G ⊗ sp k Ω).left

namespace GeomPiZero

variable {Ω} {G : Over (Spec (.of k))}

/-- The class of a point of `G_Ω`. -/
noncomputable def mk (x : (G ⊗ sp k Ω).left) : GeomPiZero Ω G := ConnectedComponents.mk x

theorem mk_surjective : Function.Surjective (mk : (G ⊗ sp k Ω).left → GeomPiZero Ω G) :=
  ConnectedComponents.surjective_coe

instance : TopologicalSpace (GeomPiZero Ω G) :=
  inferInstanceAs (TopologicalSpace (ConnectedComponents (G ⊗ sp k Ω).left))

theorem isQuotientMap_mk : IsQuotientMap (mk : (G ⊗ sp k Ω).left → GeomPiZero Ω G) :=
  ConnectedComponents.isQuotientMap_coe

theorem mk_eq_mk {x y : (G ⊗ sp k Ω).left} :
    (mk x : GeomPiZero Ω G) = mk y ↔ x ∈ connectedComponent y := ConnectedComponents.coe_eq_coe'

/-- The class of a point of `G_Ω` with values in `T`, at a point of `T`. -/
noncomputable def cl {T : Over (Spec (.of k))} (w : T ⟶ sp k Ω) (t : T.left) (g : T ⟶ G) :
    GeomPiZero Ω G := mk ((lift g w).left t)

theorem cl_comp {T T' : Over (Spec (.of k))} (f : T' ⟶ T) (w : T ⟶ sp k Ω) (t : T'.left)
    (g : T ⟶ G) : cl w (f.left t) g = cl (f ≫ w) t (f ≫ g) := by
  rw [cl, cl, ← comp_lift]
  exact congrArg mk (Scheme.Hom.comp_apply _ _ _).symm

theorem mk_eq_cl (x : (G ⊗ sp k Ω).left) : mk x = cl (snd _ _) x (fst G _) := by
  rw [cl, lift_fst_snd]
  rfl

variable [GrpObj G]

section Law

variable [IsSepClosed Ω]

variable (Ω G) in
theorem exists_mul : ∃ m : GeomPiZero Ω G → GeomPiZero Ω G → GeomPiZero Ω G,
    ∀ {T : Over (Spec (.of k))} (w : T ⟶ sp k Ω) (t : T.left) (g h : T ⟶ G),
      cl w t (g * h) = m (cl w t g) (cl w t h) := by
  have h1 : ∀ a b : GeomPiZero Ω G, ∃ z : ((G ⊗ G) ⊗ sp k Ω).left,
      mk ((fst G G ▷ sp k Ω).left z) = a ∧ mk ((snd G G ▷ sp k Ω).left z) = b := by
    intro a b
    obtain ⟨x, rfl⟩ := mk_surjective a
    obtain ⟨y, rfl⟩ := mk_surjective b
    obtain ⟨z, rfl, rfl⟩ := geom_exists Ω G G x y
    exact ⟨z, rfl, rfl⟩
  choose z hz hz' using h1
  refine ⟨fun a b ↦ mk ((μ[G] ▷ sp k Ω).left (z a b)), fun {T} w t g h ↦ ?_⟩
  let l : T ⟶ (G ⊗ G) ⊗ sp k Ω := lift (lift g h) w
  have e : ∀ f : G ⊗ G ⟶ G, (f ▷ sp k Ω).left (l.left t) = (lift (lift g h ≫ f) w).left t := by
    intro f
    have : l ≫ f ▷ sp k Ω = lift (lift g h ≫ f) w := by simp [l]
    rw [← this]
    exact (Scheme.Hom.comp_apply _ _ _).symm
  have h2 := geom_mk_eq Ω G G (l.left t) (z (cl w t g) (cl w t h))
    (((congrArg mk (e _)).trans (by rw [lift_fst]; rfl)).trans (hz _ _).symm)
    (((congrArg mk (e _)).trans (by rw [lift_snd]; rfl)).trans (hz' _ _).symm)
  have h3 := congrArg (compMap (μ[G] ▷ sp k Ω)) h2
  exact (congrArg mk (e μ[G])).symm.trans h3

omit [GrpObj G] [IsSepClosed Ω] in
theorem exists_points₃ (a b c : GeomPiZero Ω G) : ∃ (T : Over (Spec (.of k))) (w : T ⟶ sp k Ω)
    (t : T.left) (f g h : T ⟶ G), cl w t f = a ∧ cl w t g = b ∧ cl w t h = c := by
  obtain ⟨x, rfl⟩ := mk_surjective a
  obtain ⟨y, rfl⟩ := mk_surjective b
  obtain ⟨z, rfl⟩ := mk_surjective c
  obtain ⟨p, rfl, rfl⟩ := geom_exists Ω G G x y
  obtain ⟨q, rfl, rfl⟩ := geom_exists Ω (G ⊗ G) G p z
  have e : ∀ {X Y : Over (Spec (.of k))} (f : X ⟶ Y) (q : (X ⊗ sp k Ω).left),
      (lift (fst _ _ ≫ f) (snd _ _)).left q = (f ▷ sp k Ω).left q := by
    intro X Y f q
    have : lift (fst _ _ ≫ f) (snd _ _) = f ▷ sp k Ω := by ext1 <;> simp
    rw [this]
  refine ⟨_, snd _ _, q, fst _ _ ≫ fst _ _ ≫ fst _ _, fst _ _ ≫ fst _ _ ≫ snd _ _,
    fst _ _ ≫ snd _ _, ?_, ?_, ?_⟩
  · refine congrArg mk ((e _ q).trans ?_)
    rw [comp_whiskerRight]
    exact Scheme.Hom.comp_apply _ _ _
  · refine congrArg mk ((e _ q).trans ?_)
    rw [comp_whiskerRight]
    exact Scheme.Hom.comp_apply _ _ _
  · exact congrArg mk (e _ q)

noncomputable instance : Mul (GeomPiZero Ω G) := ⟨(exists_mul Ω G).choose⟩

/-- The class of the neutral point. -/
noncomputable instance : One (GeomPiZero Ω G) :=
  ⟨cl (𝟙 _) (default : PrimeSpectrum Ω) (1 : sp k Ω ⟶ G)⟩

noncomputable instance : Inv (GeomPiZero Ω G) := ⟨compMap (ι[G] ▷ sp k Ω)⟩

/-- The group law of `π₀(G_Ω)` is induced by that of `G`. -/
theorem cl_mul {T : Over (Spec (.of k))} (w : T ⟶ sp k Ω) (t : T.left) (g h : T ⟶ G) :
    cl w t (g * h) = cl w t g * cl w t h := (exists_mul Ω G).choose_spec w t g h

omit [IsSepClosed Ω] in
theorem cl_one {T : Over (Spec (.of k))} (w : T ⟶ sp k Ω) (t : T.left) :
    cl w t (1 : T ⟶ G) = 1 := by
  have h1 : w.left t = (default : PrimeSpectrum Ω) := Subsingleton.elim (α := PrimeSpectrum Ω) _ _
  have h2 := cl_comp w (𝟙 _) t (1 : sp k Ω ⟶ G)
  rw [h1, Category.comp_id, MonObj.comp_one] at h2
  exact h2.symm

omit [IsSepClosed Ω] in
theorem cl_inv {T : Over (Spec (.of k))} (w : T ⟶ sp k Ω) (t : T.left) (g : T ⟶ G) :
    cl w t g⁻¹ = (cl w t g)⁻¹ := by
  have : lift g w ≫ ι[G] ▷ sp k Ω = lift g⁻¹ w := by simp [Hom.inv_def]
  rw [cl, ← this]
  exact congrArg mk (Scheme.Hom.comp_apply _ _ _)

/-- 3ULFIl_2Wis-8752 (2:25:52) [def] The group structure of `π₀(G_Ω)`, characterised by `cl_mul`:
it is induced by the group law of `G`. -/
@[buffalo "3ULFIl_2Wis-8752"]
noncomputable instance : Group (GeomPiZero Ω G) where
  mul_assoc a b c := by
    obtain ⟨T, w, t, f, g, h, rfl, rfl, rfl⟩ := exists_points₃ a b c
    simp only [← cl_mul, _root_.mul_assoc]
  one_mul a := by
    obtain ⟨x, rfl⟩ := mk_surjective a
    rw [mk_eq_cl, ← cl_one (snd _ _) x, ← cl_mul, _root_.one_mul]
  mul_one a := by
    obtain ⟨x, rfl⟩ := mk_surjective a
    rw [mk_eq_cl, ← cl_one (snd _ _) x, ← cl_mul, _root_.mul_one]
  inv_mul_cancel a := by
    obtain ⟨x, rfl⟩ := mk_surjective a
    rw [mk_eq_cl, ← cl_inv, ← cl_mul, inv_mul_cancel, cl_one]

theorem mk_mul (z : ((G ⊗ G) ⊗ sp k Ω).left) : (mk ((μ[G] ▷ sp k Ω).left z) : GeomPiZero Ω G) =
    mk ((fst G G ▷ sp k Ω).left z) * mk ((snd G G ▷ sp k Ω).left z) := by
  have e : ∀ f : G ⊗ G ⟶ G, cl (snd _ _) z (fst _ _ ≫ f) =
      (mk ((f ▷ sp k Ω).left z) : GeomPiZero Ω G) := fun f ↦ by
    have : lift (fst _ _ ≫ f) (snd _ _) = f ▷ sp k Ω := by ext1 <;> simp
    rw [cl, this]
  rw [← e, ← e, ← e, ← cl_mul]
  congr 1
  rw [Hom.mul_def, ← comp_lift, lift_fst_snd, Category.comp_id]

end Law

/-! ### Topology -/

section Topology

omit [GrpObj G] in
/-- An open and closed subset of `G_Ω` is the inverse image of an open and closed subset of
`π₀(G_Ω)`. -/
theorem clopen_image {U : Set (G ⊗ sp k Ω).left} (hU : IsClopen U) :
    mk ⁻¹' (mk '' U : Set (GeomPiZero Ω G)) = U ∧
      IsClopen (mk '' U : Set (GeomPiZero Ω G)) := by
  have h1 : mk ⁻¹' (mk '' U : Set (GeomPiZero Ω G)) = U := by
    refine Set.Subset.antisymm ?_ (Set.subset_preimage_image _ _)
    rintro x ⟨y, hy, hxy⟩
    exact hU.connectedComponent_subset hy (mk_eq_mk.1 hxy.symm)
  refine ⟨h1, ?_⟩
  rw [← isQuotientMap_mk.isClopen_preimage, h1]
  exact hU

variable (Ω G) in
/-- The group scheme `G_Ω` over `Ω`. -/
noncomputable abbrev geomGrp : Grp (Over (Spec (.of Ω))) :=
  (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap k Ω)))).mapGrp.obj ⟨G⟩

theorem component_eq (x : (G ⊗ sp k Ω).left) :
    connectedComponent x = ⋂ U : ClopenNhd x, (U.val : Set (G ⊗ sp k Ω).left) :=
  component_eq_iInter (geomGrp Ω G).X x

theorem exists_clopen_compact (x : (G ⊗ sp k Ω).left) :
    ∃ W : Set (G ⊗ sp k Ω).left, x ∈ W ∧ IsClopen W ∧ IsCompact W :=
  let := ModObj.regular (geomGrp Ω G).X
  torsor_exists_clopen_compact (geomGrp Ω G).X (isTorsor_regular (geomGrp Ω G).X) x

instance : TotallySeparatedSpace (GeomPiZero Ω G) := by
  refine ⟨fun a _ b _ hab ↦ ?_⟩
  obtain ⟨x, rfl⟩ := mk_surjective a
  obtain ⟨y, rfl⟩ := mk_surjective b
  have h1 : y ∉ connectedComponent x := fun h ↦ hab (mk_eq_mk.2 h).symm
  rw [component_eq, Set.mem_iInter, not_forall] at h1
  obtain ⟨U, hU⟩ := h1
  have h2 : IsClopen (U.val : Set (G ⊗ sp k Ω).left) := ⟨U.property.1, U.val.isOpen⟩
  obtain ⟨h3, h4⟩ := clopen_image h2
  refine ⟨_, _, h4.isOpen, h4.compl.isOpen, ⟨x, U.property.2, rfl⟩, fun h ↦ hU ?_,
    (Set.union_compl_self _).ge, disjoint_compl_right⟩
  have h5 : y ∈ mk ⁻¹' (mk '' (U.val : Set (G ⊗ sp k Ω).left) : Set (GeomPiZero Ω G)) := h
  rwa [h3] at h5

instance : LocallyCompactSpace (GeomPiZero Ω G) := by
  have : WeaklyLocallyCompactSpace (GeomPiZero Ω G) := ⟨fun a ↦ by
    obtain ⟨x, rfl⟩ := mk_surjective a
    obtain ⟨W, hx, hW, hWc⟩ := exists_clopen_compact x
    exact ⟨_, hWc.image isQuotientMap_mk.continuous,
      (clopen_image hW).2.isOpen.mem_nhds ⟨x, hx, rfl⟩⟩⟩
  infer_instance

omit [GrpObj G] in
instance [CompactSpace G.left] : CompactSpace (GeomPiZero Ω G) := by
  have h0 : QuasiCompact (sp k Ω).hom :=
    inferInstanceAs (QuasiCompact (Spec.map (CommRingCat.ofHom (algebraMap k Ω))))
  have h1 : QuasiCompact (fst G (sp k Ω)).left := pullback_fst_mem @QuasiCompact _ _ h0
  have h2 : CompactSpace (G ⊗ sp k Ω).left :=
    QuasiCompact.compactSpace_of_compactSpace (fst G (sp k Ω)).left
  exact mk_surjective.compactSpace isQuotientMap_mk.continuous

omit [GrpObj G] in
/-- The part of `G_Ω × G_Ω` above two quasi-compact open subsets is quasi-compact. -/
theorem isCompact_prod {W W' : Set (G ⊗ sp k Ω).left} (hW : IsOpen W) (hWc : IsCompact W)
    (hW' : IsOpen W') (hWc' : IsCompact W') :
    IsCompact ((fst G G ▷ sp k Ω).left ⁻¹' W ∩ (snd G G ▷ sp k Ω).left ⁻¹' W') := by
  let V : (G ⊗ sp k Ω).left.Opens := ⟨W, hW⟩
  let V' : (G ⊗ sp k Ω).left.Opens := ⟨W', hW'⟩
  have : CompactSpace V := isCompact_iff_compactSpace.1 hWc
  have : CompactSpace V' := isCompact_iff_compactSpace.1 hWc'
  let p := (snd G (sp k Ω)).left
  have hsq : IsPullback (fst G G ▷ sp k Ω).left (snd G G ▷ sp k Ω).left p p :=
    (isPullback_whiskerRight_fst_snd G G (sp k Ω)).map (Over.forget _)
  have : QuasiCompact (V'.ι ≫ p) :=
    (quasiCompact_iff_compactSpace (Y := Spec (.of Ω)) (f := V'.ι ≫ p)).2 this
  have h1 : CompactSpace ↥(pullback (V.ι ≫ p) (V'.ι ≫ p)) :=
    QuasiCompact.compactSpace_of_compactSpace (pullback.fst (V.ι ≫ p) (V'.ι ≫ p))
  let j : pullback (V.ι ≫ p) (V'.ι ≫ p) ⟶ pullback p p :=
    pullback.map _ _ _ _ V.ι V'.ι (𝟙 _) (Category.comp_id _) (Category.comp_id _)
  have h2 : Set.range j =
      pullback.fst p p ⁻¹' Set.range V.ι ∩ pullback.snd p p ⁻¹' Set.range V'.ι :=
    Scheme.Pullback.range_map _ _ _ _ _ _ _ _ _
  rw [Scheme.Opens.range_ι, Scheme.Opens.range_ι] at h2
  have h3 : Set.range (j ≫ hsq.isoPullback.inv) =
      (fst G G ▷ sp k Ω).left ⁻¹' W ∩ (snd G G ▷ sp k Ω).left ⁻¹' W' := by
    ext z
    have h4 : z ∈ Set.range (j ≫ hsq.isoPullback.inv) ↔ hsq.isoPullback.hom z ∈ Set.range j := by
      constructor
      · rintro ⟨w, rfl⟩
        refine ⟨w, ?_⟩
        rw [← Scheme.Hom.comp_apply, Category.assoc, Iso.inv_hom_id, Category.comp_id]
      · rintro ⟨w, hw⟩
        refine ⟨w, ?_⟩
        rw [Scheme.Hom.comp_apply, hw, ← Scheme.Hom.comp_apply, Iso.hom_inv_id]
        rfl
    rw [h4, h2, Set.mem_inter_iff, Set.mem_inter_iff, Set.mem_preimage, Set.mem_preimage,
      ← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hsq.isoPullback_hom_fst,
      hsq.isoPullback_hom_snd]
    rfl
  rw [← h3]
  exact isCompact_range (j ≫ hsq.isoPullback.inv).continuous

variable [IsSepClosed Ω]

instance : IsTopologicalGroup (GeomPiZero Ω G) where
  continuous_mul := by
    refine continuous_iff_continuousAt.2 fun ⟨a, b⟩ ↦ continuousAt_def.2 fun N hN ↦ ?_
    obtain ⟨V, hVN, hV, habV⟩ := mem_nhds_iff.1 hN
    obtain ⟨x, rfl⟩ := mk_surjective a
    obtain ⟨y, rfl⟩ := mk_surjective b
    obtain ⟨W, hx, hW, hWc⟩ := exists_clopen_compact x
    obtain ⟨W', hy, hW', hWc'⟩ := exists_clopen_compact y
    let K₀ := (fst G G ▷ sp k Ω).left ⁻¹' W ∩ (snd G G ▷ sp k Ω).left ⁻¹' W'
    let φ : ((G ⊗ G) ⊗ sp k Ω).left → GeomPiZero Ω G × GeomPiZero Ω G := fun z ↦
      (mk ((fst G G ▷ sp k Ω).left z), mk ((snd G G ▷ sp k Ω).left z))
    have hφ : Continuous φ :=
      (isQuotientMap_mk.continuous.comp (fst G G ▷ sp k Ω).left.continuous).prodMk
        (isQuotientMap_mk.continuous.comp (snd G G ▷ sp k Ω).left.continuous)
    let M : Set ((G ⊗ G) ⊗ sp k Ω).left := {z | mk ((μ[G] ▷ sp k Ω).left z) ∈ V}
    have hM : IsOpen M :=
      hV.preimage (isQuotientMap_mk.continuous.comp (μ[G] ▷ sp k Ω).left.continuous)
    have hC : IsClosed (φ '' (K₀ \ M)) :=
      (((isCompact_prod hW.isOpen hWc hW'.isOpen hWc').diff hM).image hφ).isClosed
    have hO : IsOpen (((mk '' W : Set (GeomPiZero Ω G)) ×ˢ (mk '' W' : Set (GeomPiZero Ω G))) \
        φ '' (K₀ \ M)) :=
      ((clopen_image hW).2.isOpen.prod (clopen_image hW').2.isOpen).sdiff hC
    refine Filter.mem_of_superset (hO.mem_nhds ⟨⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩⟩, ?_⟩) ?_
    · rintro ⟨z, ⟨-, hz⟩, hzxy⟩
      refine hz ?_
      change mk _ ∈ V
      have h1 : mk ((fst G G ▷ sp k Ω).left z) = (mk x : GeomPiZero Ω G) := congrArg Prod.fst hzxy
      have h2 : mk ((snd G G ▷ sp k Ω).left z) = (mk y : GeomPiZero Ω G) := congrArg Prod.snd hzxy
      rw [mk_mul, h1, h2]
      exact habV
    · rintro ⟨a', b'⟩ ⟨⟨⟨x', hx', rfl⟩, ⟨y', hy', rfl⟩⟩, h⟩
      obtain ⟨z, rfl, rfl⟩ := geom_exists Ω G G x' y'
      by_contra hne
      refine h ⟨z, ⟨⟨hx', hy'⟩, fun hz ↦ hne (hVN ?_)⟩, rfl⟩
      change mk _ * mk _ ∈ V
      rw [← mk_mul]
      exact hz
  continuous_inv := (ι[G] ▷ sp k Ω).left.continuous.connectedComponentsMap_continuous

end Topology

/-! ### Galois action -/

section Galois

/-- An open and closed subset `U` of `X_Ω` is locally stable under an open subgroup of `π`. -/
theorem exists_locally_stable [Algebra.IsIntegral k Ω] (X : Over (Spec (.of k)))
    {U₁ : Set (X ⊗ sp k Ω).left} (hU₁ : IsClopen U₁) (y₀ : (X ⊗ sp k Ω).left) :
    ∃ H : Subgroup Gal(Ω/k), IsOpen (H : Set Gal(Ω/k)) ∧ ∃ V ∈ 𝓝 y₀,
      ∀ σ ∈ H, ∀ z ∈ V, z ∈ U₁ → (twist X σ).left z ∈ U₁ := by
  obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤)
    (x := (fst X (sp k Ω)).left y₀) trivial
  let A := Γ(X.left, U)
  let j : Spec A ⟶ X.left := hU.fromSpec
  obtain ⟨a, ha⟩ := Spec.map_surjective (j ≫ X.hom)
  let _ : Algebra k A := a.hom.toAlgebra
  have haA : CommRingCat.ofHom (algebraMap k A) = a := rfl
  let B := A ⊗[k] Ω
  let SB : Over (Spec (.of k)) := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k B)))
  let iA : (A : Type u) →ₐ[k] B := Algebra.TensorProduct.includeLeft
  let iΩ : Ω →ₐ[k] B := Algebra.TensorProduct.includeRight
  let gA : SB ⟶ X := Over.homMk (Spec.map (CommRingCat.ofHom iA.toRingHom) ≫ j) (by
    rw [Category.assoc, ← ha, ← haA, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun f ↦ Spec.map (CommRingCat.ofHom f)) iA.comp_algebraMap)
  let gΩ : SB ⟶ sp k Ω := Over.homMk (Spec.map (CommRingCat.ofHom iΩ.toRingHom)) (by
    dsimp only [Over.mk_hom]
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun f ↦ Spec.map (CommRingCat.ofHom f)) iΩ.comp_algebraMap)
  let g : SB ⟶ X ⊗ sp k Ω := lift gA gΩ
  -- the points of `Spec B`
  have hd : ∀ y : (X ⊗ sp k Ω).left, (fst X (sp k Ω)).left y ∈ U →
      ∃ d : PrimeSpectrum B, g.left d = y := by
    intro y hy
    obtain ⟨F, _, _, i, hi⟩ := exists_residue_point (X ⊗ sp k Ω) y
    have hr : Set.range (i ≫ fst X (sp k Ω)).left ⊆ Set.range j := by
      rintro _ ⟨z, rfl⟩
      rw [Subsingleton.elim (α := PrimeSpectrum F) z default, hU.range_fromSpec]
      change (fst X (sp k Ω)).left (i.left (default : PrimeSpectrum F)) ∈ U
      rw [hi]
      exact hy
    obtain ⟨l, hl⟩ := Spec.map_surjective (IsOpenImmersion.lift j _ hr)
    have hlj : Spec.map l ≫ j = (i ≫ fst X (sp k Ω)).left := by
      rw [hl]
      exact IsOpenImmersion.lift_fac _ _ _
    have hla : a ≫ l = CommRingCat.ofHom (algebraMap k F) := by
      apply Spec.map_injective
      rw [Spec.map_comp, ha, ← Category.assoc, hlj]
      exact Over.w (i ≫ fst X (sp k Ω))
    let l' : (A : Type u) →ₐ[k] F := { l.hom with commutes' := fun r ↦ congr($hla r) }
    obtain ⟨m, hm⟩ := spMap_surjective (i ≫ snd X (sp k Ω))
    let p : B →ₐ[k] F := Algebra.TensorProduct.productMap l' m
    let P : sp k F ⟶ SB := Over.homMk (Spec.map (CommRingCat.ofHom p.toRingHom)) (by
      dsimp only [SB, Over.mk_hom]
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
      exact congrArg (fun f ↦ Spec.map (CommRingCat.ofHom f)) p.comp_algebraMap)
    have h1 : P ≫ g = i := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, lift_fst]
        ext : 1
        rw [← hlj]
        change Spec.map _ ≫ Spec.map _ ≫ j = _
        rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
        congr 2
        ext r
        exact (Algebra.TensorProduct.productMap_left_apply l' m r)
      · rw [Category.assoc, lift_snd, ← hm]
        ext : 1
        change Spec.map _ ≫ Spec.map _ = Spec.map _
        rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
        congr 2
        ext r
        exact (Algebra.TensorProduct.productMap_right_apply l' m r)
    exact ⟨P.left (default : PrimeSpectrum F), by rw [← hi, ← h1]; rfl⟩
  obtain ⟨e, -, he⟩ := PrimeSpectrum.exists_idempotent_basicOpen_eq_of_isClopen
    (hU₁.preimage g.left.continuous)
  obtain ⟨H, hH, hfix⟩ := exists_open_fixing (k := k) (Ω := Ω) e
  refine ⟨H, hH, (fst X (sp k Ω)).left ⁻¹' U,
    (U.isOpen.preimage (fst X (sp k Ω)).left.continuous).mem_nhds hxU, fun σ hσ y hy hyU ↦ ?_⟩
  obtain ⟨d, rfl⟩ := hd y hy
  let θ : B →ₐ[k] B := Algebra.TensorProduct.map (AlgHom.id k A) σ.toAlgHom
  let Θ : SB ⟶ SB := Over.homMk (Spec.map (CommRingCat.ofHom θ.toRingHom)) (by
    dsimp only [SB, Over.mk_hom]
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun f ↦ Spec.map (CommRingCat.ofHom f)) θ.comp_algebraMap)
  have hΘ : Θ ≫ g = g ≫ twist X σ := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, Category.assoc, twist, whiskerLeft_fst, lift_fst]
      ext : 1
      change Spec.map _ ≫ Spec.map _ ≫ j = Spec.map _ ≫ j
      rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      congr 3
      ext r
      change θ (r ⊗ₜ 1) = r ⊗ₜ 1
      rw [Algebra.TensorProduct.map_tmul, map_one]
      rfl
    · rw [Category.assoc, Category.assoc, twist, whiskerLeft_snd, lift_snd, ← Category.assoc,
        lift_snd]
      ext : 1
      change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      congr 2
  have h1 : d ∈ (PrimeSpectrum.basicOpen e : Set (PrimeSpectrum B)) := by
    rw [← he]
    exact hyU
  have h2 : Θ.left d ∈ (PrimeSpectrum.basicOpen e : Set (PrimeSpectrum B)) := by
    change θ e ∉ d.asIdeal
    rw [hfix σ hσ]
    exact h1
  rw [← he] at h2
  have h3 : (twist X σ).left (g.left d) = g.left (Θ.left d) := congr(($hΘ).left d).symm
  rw [h3]
  exact h2

/-- A quasi-compact open and closed subset of `X_Ω` is stable under an open subgroup of `π`. -/
theorem exists_stable [Algebra.IsIntegral k Ω] (X : Over (Spec (.of k)))
    {U : Set (X ⊗ sp k Ω).left} (hU : IsClopen U) (hUc : IsCompact U) :
    ∃ H : Subgroup Gal(Ω/k), IsOpen (H : Set Gal(Ω/k)) ∧
      ∀ σ ∈ H, ∀ z ∈ U, (twist X σ).left z ∈ U := by
  obtain ⟨H, hH, h⟩ : ∃ H : Subgroup Gal(Ω/k), IsOpen (H : Set Gal(Ω/k)) ∧
      ∀ σ ∈ H, ∀ z ∈ U, z ∈ U → (twist X σ).left z ∈ U := by
    refine hUc.induction_on (p := fun s ↦ ∃ H : Subgroup Gal(Ω/k), IsOpen (H : Set Gal(Ω/k)) ∧
      ∀ σ ∈ H, ∀ z ∈ s, z ∈ U → (twist X σ).left z ∈ U) ⟨⊤, isOpen_univ, by simp⟩ ?_ ?_ ?_
    · exact fun s t hst ⟨H, hH, h⟩ ↦ ⟨H, hH, fun σ hσ z hz ↦ h σ hσ z (hst hz)⟩
    · rintro s t ⟨H, hH, h⟩ ⟨H', hH', h'⟩
      exact ⟨H ⊓ H', hH.inter hH', fun σ hσ z hz ↦ hz.elim (h σ hσ.1 z) (h' σ hσ.2 z)⟩
    · intro y _
      obtain ⟨H, hH, V, hV, h⟩ := exists_locally_stable X hU y
      exact ⟨V, mem_nhdsWithin_of_mem_nhds hV, H, hH, h⟩
  exact ⟨H, hH, fun σ hσ z hz ↦ h σ hσ z hz hz⟩

noncomputable instance : MulAction Gal(Ω/k) (GeomPiZero Ω G) := componentsAction G

omit [GrpObj G] in
theorem smul_mk (σ : Gal(Ω/k)) (x : (G ⊗ sp k Ω).left) :
    σ • (mk x : GeomPiZero Ω G) = mk ((twist G σ⁻¹).left x) := rfl

omit [GrpObj G] in
theorem smul_cl (σ : Gal(Ω/k)) {T : Over (Spec (.of k))} (w : T ⟶ sp k Ω) (t : T.left)
    (g : T ⟶ G) : σ • cl w t g = cl (w ≫ spMap (σ⁻¹).toAlgHom) t g := by
  have h : lift g w ≫ twist G σ⁻¹ = lift g (w ≫ spMap (σ⁻¹).toAlgHom) := by simp [twist]
  rw [cl, smul_mk, cl, ← h]
  exact congrArg mk (Scheme.Hom.comp_apply _ _ _).symm

variable [IsSepClosed Ω]

/-- The Galois group acts on `π₀(G_Ω)` by automorphisms of groups. -/
noncomputable instance : MulDistribMulAction Gal(Ω/k) (GeomPiZero Ω G) where
  smul_mul σ a b := by
    obtain ⟨T, w, t, f, g, -, rfl, rfl, -⟩ := exists_points₃ a b b
    rw [← cl_mul, smul_cl, smul_cl, smul_cl, cl_mul]
  smul_one σ := by
    let o : (sp k Ω).left := (default : PrimeSpectrum Ω)
    rw [← cl_one (𝟙 (sp k Ω)) o, smul_cl, cl_one, cl_one]

omit [GrpObj G] [IsSepClosed Ω] in
theorem continuous_smul_left (σ : Gal(Ω/k)) : Continuous fun c : GeomPiZero Ω G ↦ σ • c :=
  (twist G σ⁻¹).left.continuous.connectedComponentsMap_continuous

omit [IsSepClosed Ω] in
instance [Algebra.IsIntegral k Ω] : ContinuousSMul Gal(Ω/k) (GeomPiZero Ω G) where
  continuous_smul := by
    refine continuous_iff_continuousAt.2 fun ⟨σ, c⟩ ↦ continuousAt_def.2 fun N hN ↦ ?_
    obtain ⟨y, hy⟩ := mk_surjective (σ • c)
    obtain ⟨W, hyW, hW, hWc⟩ := exists_clopen_compact y
    have h1 : N ∩ mk '' W ∈ 𝓝 (σ • c) :=
      Filter.inter_mem hN ((clopen_image hW).2.isOpen.mem_nhds ⟨y, hyW, hy⟩)
    obtain ⟨O, hO, hcO, hON⟩ := (isTopologicalBasis_isClopen
      (X := GeomPiZero Ω G)).mem_nhds_iff.1 h1
    have hO : IsClopen O := hO
    have h2 : IsClopen (mk ⁻¹' O : Set (G ⊗ sp k Ω).left) :=
      hO.preimage isQuotientMap_mk.continuous
    have h3 : IsCompact (mk ⁻¹' O : Set (G ⊗ sp k Ω).left) :=
      hWc.of_isClosed_subset h2.isClosed fun z hz ↦ by
        have h4 : z ∈ mk ⁻¹' (mk '' W : Set (GeomPiZero Ω G)) := (hON hz).2
        rwa [(clopen_image hW).1] at h4
    obtain ⟨H, hH, h⟩ := exists_stable G h2 h3
    have h5 : IsOpen {τ : Gal(Ω/k) | τ * σ⁻¹ ∈ H} := hH.preimage (continuous_mul_const σ⁻¹)
    have h6 : IsOpen {c' : GeomPiZero Ω G | σ • c' ∈ O} := hO.isOpen.preimage
      (continuous_smul_left σ)
    refine Filter.mem_of_superset ((h5.prod h6).mem_nhds
      ⟨by simp, hcO⟩) ?_
    rintro ⟨τ, c'⟩ ⟨hτ, hc'⟩
    refine (hON ?_).1
    obtain ⟨z, hz⟩ := mk_surjective (σ • c')
    have h7 : τ • c' = (τ * σ⁻¹) • σ • c' := by rw [smul_smul, inv_mul_cancel_right]
    change τ • c' ∈ O
    rw [h7, ← hz, smul_mk]
    refine h _ (H.inv_mem hτ) z ?_
    change mk z ∈ O
    rw [hz]
    exact hc'

end Galois

/-- 3ULFIl_2Wis-8752 (2:25:52) [def] Let `Ω` be a separable closure of `k`. For every group scheme
`G` over `k`, the connected components of `G_Ω` form a locally compact totally disconnected group,
with a continuous action of `π = Gal(Ω/k)` by automorphisms; the group law is induced by that of
`G`. If `G` is quasi-compact, this group is profinite. -/
@[buffalo "3ULFIl_2Wis-8752"]
theorem geomPiZero_profinite [IsSepClosure k Ω] (G : Over (Spec (.of k))) [GrpObj G] :
    have : IsSepClosed Ω := IsSepClosure.sep_closed k
    IsTopologicalGroup (GeomPiZero Ω G) ∧ TotallyDisconnectedSpace (GeomPiZero Ω G) ∧
      LocallyCompactSpace (GeomPiZero Ω G) ∧
      (CompactSpace G.left → CompactSpace (GeomPiZero Ω G)) ∧
      ContinuousSMul Gal(Ω/k) (GeomPiZero Ω G) ∧
      ∀ (σ : Gal(Ω/k)) (a b : GeomPiZero Ω G), σ • (a * b) = σ • a * σ • b := by
  have : IsSepClosed Ω := IsSepClosure.sep_closed k
  have : Algebra.IsSeparable k Ω := IsSepClosure.separable
  exact ⟨inferInstance, inferInstance, inferInstance, fun _ ↦ inferInstance, inferInstance,
    fun σ a b ↦ smul_mul' σ a b⟩

end GeomPiZero

end Buffalo.Groupes.Part03
