/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import Buffalo.AlgebraicGeometry.GroupesPart03zv
import Grothendieck.Attr

/-!
# Buffalo lectures, algebraic groups, part 3: pro-étale groups and profinite groups

Entry `3ULFIl_2Wis-17948` of `docs/buffalo-groupes/index.tex` (session of 11 July 1973). Let `Ω`
be a separable closure of `k` and `π = Gal(Ω/k)`.

## Main definitions

* `ProEtaleGrp k`: the category of the pro-étale groups over `k`.
* `PiProfiniteGrp π`: the category of the profinite groups with a continuous action of `π`.
* `ptsFunctor k Ω : ProEtaleGrp k ⥤ PiProfiniteGrp Gal(Ω/k)`: the functor `G ↦ G(Ω)`.

## Main results

* `ptsFunctor_isEquivalence`: this functor is an equivalence.
* `forgetAction_isEquivalence`: over a separably closed field, the action disappears.
* `exists_stable_openNormal`: a profinite group with a continuous action of `π` has arbitrarily
  small open normal subgroups stable under `π`: it is the projective limit of finite groups with an
  action of `π`, which correspond to the finite étale groups.

## References

* the Buffalo lectures on algebraic groups (1973), video `3ULFIl_2Wis`
-/

@[expose] public section

namespace Buffalo.Groupes.Part03

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
  TensorProduct Topology Buffalo.Groupes.Part02.EtalePi

universe u

variable {k : Type u} [Field k]

variable (k) in
/-- 3ULFIl_2Wis-17948 (4:59:08) [prop] The category of the pro-étale groups over `k`: the group
schemes whose underlying scheme is affine and pro-étale. -/
@[buffalo "3ULFIl_2Wis-17948"]
abbrev ProEtaleGrp :=
  ObjectProperty.FullSubcategory fun G : Grp (Over (Spec (.of k))) ↦ IsProEtale G.X

/-- 3ULFIl_2Wis-17948 (4:59:08) [prop] A profinite group with a continuous action of `π` by
automorphisms. -/
@[buffalo "3ULFIl_2Wis-17948"]
structure PiProfiniteGrp (π : Type u) [Group π] [TopologicalSpace π] where
  /-- The profinite group. -/
  grp : ProfiniteGrp.{u}
  /-- The action of `π`. -/
  [action : MulDistribMulAction π grp]
  [continuousSMul : ContinuousSMul π grp]

namespace PiProfiniteGrp

variable {π : Type u} [Group π] [TopologicalSpace π]

attribute [instance] action continuousSMul

/-- A continuous homomorphism which commutes with the actions of `π`. -/
@[ext]
structure Hom (A B : PiProfiniteGrp π) where
  /-- The continuous homomorphism. -/
  hom : A.grp →ₜ* B.grp
  smul (σ : π) (a : A.grp) : hom (σ • a) = σ • hom a

instance : Category (PiProfiniteGrp π) where
  Hom := Hom
  id A := ⟨ContinuousMonoidHom.id A.grp, fun _ _ ↦ rfl⟩
  comp f g := ⟨g.hom.comp f.hom, fun σ a ↦ (congrArg g.hom (f.smul σ a)).trans (g.smul σ _)⟩

theorem hom_ext {A B : PiProfiniteGrp π} {f g : A ⟶ B} (h : ∀ a, f.hom a = g.hom a) : f = g :=
  Hom.ext (ContinuousMonoidHom.ext h)

/-- An equivariant isomorphism of topological groups. -/
def isoMk {A B : PiProfiniteGrp π} (e : A.grp ≃ₜ* B.grp) (he : ∀ (σ : π) a, e (σ • a) = σ • e a) :
    A ≅ B where
  hom := ⟨⟨e.toMonoidHom, e.continuous_toFun⟩, he⟩
  inv := ⟨⟨e.symm.toMonoidHom, e.continuous_invFun⟩, fun σ b ↦ e.injective (by
    refine (e.apply_symm_apply _).trans ((he σ _).trans ?_).symm
    exact congrArg (σ • ·) (e.apply_symm_apply b))⟩
  hom_inv_id := hom_ext fun a ↦ e.symm_apply_apply a
  inv_hom_id := hom_ext fun b ↦ e.apply_symm_apply b

end PiProfiniteGrp

section Equivalence

variable (k) (Ω : Type u) [Field Ω] [Algebra k Ω] [IsSepClosure k Ω]

/-- The profinite group `G(Ω)`, with the action of `π`. -/
noncomputable def ptsObj (G : Grp (Over (Spec (.of k)))) (hG : IsProEtale G.X) :
    PiProfiniteGrp Gal(Ω/k) :=
  haveI := isTopologicalGroup_pts (Ω := Ω) hG
  haveI := compactSpace_pts (Ω := Ω) hG
  haveI := totallySeparatedSpace_pts (Ω := Ω) hG
  haveI : Algebra.IsSeparable k Ω := IsSepClosure.separable
  haveI := continuousSMul_pts (Ω := Ω) hG
  letI : MulDistribMulAction Gal(Ω/k) (sp k Ω ⟶ G.X) :=
    { smul_mul := smul_mul_pts
      smul_one := fun _ ↦ MonObj.comp_one _ }
  { grp := ProfiniteGrp.of (sp k Ω ⟶ G.X)
    action := ‹MulDistribMulAction Gal(Ω/k) (sp k Ω ⟶ G.X)›
    continuousSMul := ‹ContinuousSMul Gal(Ω/k) (sp k Ω ⟶ G.X)› }

/-- 3ULFIl_2Wis-17948 (4:59:08) [prop] The functor `G ↦ G(Ω)` from the pro-étale groups over `k` to
the profinite groups with a continuous action of `π = Gal(Ω/k)`. -/
@[buffalo "3ULFIl_2Wis-17948"]
noncomputable def ptsFunctor : ProEtaleGrp k ⥤ PiProfiniteGrp Gal(Ω/k) where
  obj G := ptsObj k Ω G.obj G.property
  map {G H} f :=
    { hom :=
        { toFun := fun x : sp k Ω ⟶ G.obj.X ↦ (x ≫ f.hom.hom.hom : sp k Ω ⟶ H.obj.X)
          map_one' := MonObj.one_comp f.hom.hom.hom
          map_mul' := fun x y ↦ MonObj.mul_comp x y f.hom.hom.hom
          continuous_toFun := continuous_comp_right f.hom.hom.hom }
      smul := fun σ x ↦ smul_comp σ (show sp k Ω ⟶ G.obj.X from x) f.hom.hom.hom }
  map_id G := PiProfiniteGrp.hom_ext fun x ↦ Category.comp_id (show sp k Ω ⟶ G.obj.X from x)
  map_comp f g := PiProfiniteGrp.hom_ext fun x ↦
    (Category.assoc (show sp k Ω ⟶ _ from x) f.hom.hom.hom g.hom.hom.hom).symm

instance : (ptsFunctor k Ω).Faithful where
  map_injective {G H f g} h := by
    ext : 3
    exact congrArg CommaMorphism.left (hom_ext_pts (Ω := Ω) G.property H.property fun x ↦
      DFunLike.congr_fun (congrArg PiProfiniteGrp.Hom.hom h) x)

instance : (ptsFunctor k Ω).Full where
  map_surjective {G H} m := by
    let m' : (sp k Ω ⟶ G.obj.X) → (sp k Ω ⟶ H.obj.X) := fun x ↦ m.hom x
    obtain ⟨f, hf⟩ := exists_hom_of_pts (Ω := Ω) G.property H.property m'
      m.hom.continuous_toFun m.smul
    have hmul : ∀ x y, m' (x * y) = m' x * m' y := fun x y ↦ map_mul m.hom _ _
    have : IsMonHom f := by
      refine ⟨hom_ext_pts (Ω := Ω) isProEtale_unit H.property fun x ↦ ?_,
        hom_ext_pts (Ω := Ω) (G.property.prod G.property) H.property fun z ↦ ?_⟩
      · have h1 : ∀ (K : Over (Spec (.of k))) [GrpObj K], x ≫ η[K] = 1 := fun K _ ↦ by
          rw [Hom.one_def, toUnit_unique x (toUnit _)]
        rw [← Category.assoc, h1, h1, hf]
        exact map_one m.hom
      · have h1 : z ≫ μ[G.obj.X] = (z ≫ fst _ _) * (z ≫ snd _ _) := by
          rw [Hom.mul_def, ← comp_lift, lift_fst_snd, Category.comp_id]
        have h2 : z ≫ (f ⊗ₘ f) ≫ μ[H.obj.X] = ((z ≫ fst _ _) ≫ f) * ((z ≫ snd _ _) ≫ f) := by
          rw [Hom.mul_def, ← Category.assoc]
          congr 1
          ext1 <;> simp
        rw [← Category.assoc, h1, h2, hf, hf, hf, hmul]
    exact ⟨ObjectProperty.homMk (Grp.homMk f), PiProfiniteGrp.hom_ext hf⟩

instance : (ptsFunctor k Ω).EssSurj where
  mem_essImage Γ := by
    obtain ⟨G, _, hG, e, he, he'⟩ := exists_grpObj_of_action (k := k) (Ω := Ω) Γ.grp
    let e' : Γ.grp ≃ₜ* (sp k Ω ⟶ G) := { e with map_mul' := he }
    exact ⟨⟨⟨G⟩, hG⟩, ⟨(PiProfiniteGrp.isoMk (B := ptsObj k Ω ⟨G⟩ hG) e' he').symm⟩⟩

/-- 3ULFIl_2Wis-17948 (4:59:08) [prop] **Let `Ω` be a separable closure of `k`. The functor
`G ↦ G(Ω)` is an equivalence between the pro-étale groups over `k` and the profinite groups with a
continuous action of `π = Gal(Ω/k)`.** -/
@[buffalo "3ULFIl_2Wis-17948"]
instance ptsFunctor_isEquivalence : (ptsFunctor k Ω).IsEquivalence where

/-- 3ULFIl_2Wis-17948 (4:59:08) [prop] The functor which forgets the action of `π`. -/
@[buffalo "3ULFIl_2Wis-17948"]
def forgetAction (π : Type u) [Group π] [TopologicalSpace π] : PiProfiniteGrp π ⥤ ProfiniteGrp where
  obj A := A.grp
  map f := ProfiniteGrp.ofHom f.hom

/-- 3ULFIl_2Wis-17948 (4:59:08) [prop] If `k` is separably closed, the Galois group is trivial and
the pro-étale groups over `k` correspond to the profinite groups. -/
@[buffalo "3ULFIl_2Wis-17948"]
theorem forgetAction_isEquivalence [IsSepClosed k] :
    (forgetAction Gal(k/k)).IsEquivalence ∧
      (ptsFunctor k k ⋙ forgetAction Gal(k/k)).IsEquivalence := by
  have h1 : ∀ σ : Gal(k/k), σ = 1 := fun σ ↦ AlgEquiv.ext fun x ↦ σ.commutes x
  have h2 : (forgetAction Gal(k/k)).IsEquivalence :=
    { faithful := ⟨fun {A B f g} h ↦ PiProfiniteGrp.hom_ext fun a ↦ ConcreteCategory.congr_hom h a⟩
      full := ⟨fun {A B} f ↦ ⟨⟨f.hom, fun σ a ↦ by
        rw [h1 σ, one_smul, one_smul]⟩, rfl⟩⟩
      essSurj := ⟨fun Γ ↦ by
        let a : MulDistribMulAction Gal(k/k) Γ :=
          { smul := fun _ x ↦ x
            one_smul := fun _ ↦ rfl
            mul_smul := fun _ _ _ ↦ rfl
            smul_mul := fun _ _ _ ↦ rfl
            smul_one := fun _ ↦ rfl }
        have : ContinuousSMul Gal(k/k) Γ := ⟨continuous_snd⟩
        exact ⟨⟨Γ⟩, ⟨Iso.refl _⟩⟩⟩ }
  exact ⟨h2, inferInstance⟩

/-- 3ULFIl_2Wis-17948 (4:59:08) [prop] In a profinite group `Γ` with a continuous action of a
compact group `π`, the open normal subgroups stable under `π` form a basis of neighbourhoods of the
neutral element. So `Γ` is the projective limit of its finite quotients with an action of `π`, and a
pro-étale group is the projective limit of finite étale groups. -/
@[buffalo "3ULFIl_2Wis-17948"]
theorem exists_stable_openNormal {π : Type u} [Group π] [TopologicalSpace π] [CompactSpace π]
    (Γ : PiProfiniteGrp π) {U : Set Γ.grp} (hU : U ∈ 𝓝 1) :
    ∃ N : OpenNormalSubgroup Γ.grp, (N : Set Γ.grp) ⊆ U ∧ ∀ (σ : π), ∀ a ∈ N, σ • a ∈ N := by
  obtain ⟨V, hV, hVo, h1V⟩ := mem_nhds_iff.1 hU
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hVo h1V
  -- the intersection of the conjugates of `N` by `π`
  let M : Subgroup Γ.grp := ⨅ σ : π, N.toSubgroup.comap (MulDistribMulAction.toMonoidHom Γ.grp σ)
  have hM : ∀ a, a ∈ M ↔ ∀ σ : π, σ • a ∈ N := fun a ↦ Subgroup.mem_iInf
  have hMo : IsOpen (M : Set Γ.grp) := by
    refine Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_
    have h2 : ∀ᶠ a : Γ.grp in 𝓝 1, ∀ σ ∈ (Set.univ : Set π), σ • a ∈ N := by
      refine isCompact_univ.eventually_forall_of_forall_eventually fun σ _ ↦ ?_
      have : Filter.Tendsto (fun z : Γ.grp × π ↦ z.2 • z.1) (𝓝 (1, σ)) (𝓝 1) := by
        have h3 : Continuous fun z : Γ.grp × π ↦ z.2 • z.1 := continuous_snd.smul continuous_fst
        have h4 : Filter.Tendsto (fun z : Γ.grp × π ↦ z.2 • z.1) (𝓝 (1, σ))
          (𝓝 (σ • (1 : Γ.grp))) := h3.tendsto (1, σ)
        rwa [smul_one] at h4
      exact this (N.isOpen'.mem_nhds N.one_mem')
    exact Filter.mem_of_superset h2 fun a ha ↦ (hM a).2 fun σ ↦ ha σ (Set.mem_univ σ)
  have hMn : M.Normal := ⟨fun a ha g ↦ (hM _).2 fun σ ↦ by
    rw [smul_mul', smul_mul', smul_inv']
    exact N.isNormal'.conj_mem _ ((hM a).1 ha σ) _⟩
  refine ⟨⟨⟨M, hMo⟩, hMn⟩, fun a ha ↦ hV (hN ?_), fun σ a ha ↦ (hM _).2 fun τ ↦ ?_⟩
  · have := (hM a).1 ha 1
    rwa [one_smul] at this
  · rw [smul_smul]
    exact (hM a).1 ha _

end Equivalence

end Buffalo.Groupes.Part03
