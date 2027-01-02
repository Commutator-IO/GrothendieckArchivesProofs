/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import Buffalo.AlgebraicGeometry.GroupesPart02k
public import Buffalo.AlgebraicGeometry.GroupesPart03zu
import Grothendieck.Attr

/-!
# Buffalo lectures, algebraic groups, part 3: points of affine pro-étale schemes

Let `Ω` be a separable closure of `k` and `π = Gal(Ω/k)`. This file prepares entry
`3ULFIl_2Wis-17948` of `docs/buffalo-groupes/index.tex` (session of 11 July 1973), concluded in
`GroupesPart03zw`.

## Main definitions

* `IsProEtale X`: the `k`-scheme `X` is affine and pro-étale.
* the topology of pointwise convergence on `X(Ω)`.

## Main results

* `hom_ext_pts`, `exists_hom_of_pts`, `exists_isProEtale`: the affine pro-étale `k`-schemes
  correspond to the compact totally disconnected spaces with a continuous action of `π`.
* `exists_grpObj_of_action`: every profinite group with a continuous action of `π` is the group of
  points of a pro-étale group.

## References

* the Buffalo lectures on algebraic groups (1973), video `3ULFIl_2Wis`
-/

@[expose] public section

namespace Buffalo.Groupes.Part03

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
  TensorProduct Topology Buffalo.Groupes.Part02.EtalePi

universe u

variable {k : Type u} [Field k]

/-! ## Affine pro-étale schemes -/

section SpecOver

variable {A B C : Type u} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B] [CommRing C]
  [Algebra k C]

variable (k A) in
/-- `Spec A` as a `k`-scheme. -/
noncomputable abbrev specOver : Over (Spec (.of k)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k A)))

/-- The morphism `Spec B → Spec A` defined by `A → B`. -/
noncomputable def specHom (f : A →ₐ[k] B) : specOver k B ⟶ specOver k A :=
  Over.homMk (Spec.map (CommRingCat.ofHom f.toRingHom)) (by
    dsimp only [Over.mk_hom]
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    exact f.comp_algebraMap)

theorem specHom_comp (f : A →ₐ[k] B) (g : B →ₐ[k] C) :
    specHom (g.comp f) = specHom g ≫ specHom f := by
  ext : 1
  change Spec.map (CommRingCat.ofHom (g.toRingHom.comp f.toRingHom)) = Spec.map _ ≫ Spec.map _
  rw [CommRingCat.ofHom_comp, Spec.map_comp]

theorem specHom_bijective : Function.Bijective (specHom : (A →ₐ[k] B) → _) := by
  constructor
  · intro f g h
    have h1 : CommRingCat.ofHom f.toRingHom = CommRingCat.ofHom g.toRingHom :=
      Spec.map_injective (congrArg CommaMorphism.left h)
    ext x
    exact congr($h1 x)
  · intro h
    obtain ⟨φ, hφ⟩ := Spec.map_surjective h.left
    have h1 : CommRingCat.ofHom (algebraMap k A) ≫ φ = CommRingCat.ofHom (algebraMap k B) := by
      apply Spec.map_injective
      rw [Spec.map_comp, hφ]
      exact Over.w h
    refine ⟨{ φ.hom with commutes' := fun x ↦ congr($h1 x) }, ?_⟩
    ext : 1
    exact hφ

end SpecOver

/-- A `k`-scheme is affine and pro-étale if it is the spectrum of an ind-étale algebra, a union of
finite étale subalgebras. -/
def IsProEtale (X : Over (Spec (.of k))) : Prop :=
  ∃ (A : Type u) (_ : CommRing A) (_ : Algebra k A), IsIndEtale k A ∧ Nonempty (X ≅ specOver k A)

theorem IsProEtale.of_iso {X Y : Over (Spec (.of k))} (h : IsProEtale X) (e : Y ≅ X) :
    IsProEtale Y := by
  obtain ⟨A, _, _, hA, ⟨i⟩⟩ := h
  exact ⟨A, _, _, hA, ⟨e ≪≫ i⟩⟩

/-- The tensor product of two ind-étale algebras is ind-étale. -/
theorem isIndEtale_tensor {A B : Type u} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
    (hA : IsIndEtale k A) (hB : IsIndEtale k B) : IsIndEtale k (A ⊗[k] B) := by
  have hmap : ∀ {C : Type u} [CommRing C] [Algebra k C] (_ : IsIndEtale k C) (f : C →ₐ[k] A ⊗[k] B)
      (c : C), ∃ S : Subalgebra k (A ⊗[k] B), Algebra.Etale k S ∧ f c ∈ S := by
    intro C _ _ hC f c
    obtain ⟨S, hS, hc⟩ := hC c
    exact ⟨S.map f, etale_of_surjective (f.subalgebraMap S) (f.subalgebraMap_surjective S),
      ⟨c, hc, rfl⟩⟩
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul a b =>
    obtain ⟨S, hS, ha⟩ := hmap hA Algebra.TensorProduct.includeLeft a
    obtain ⟨T, hT, hb⟩ := hmap hB Algebra.TensorProduct.includeRight b
    refine ⟨S ⊔ T, etale_sup hS hT, ?_⟩
    have h1 : a ⊗ₜ[k] b = (a ⊗ₜ 1) * (1 ⊗ₜ b) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, _root_.mul_one, _root_.one_mul]
    rw [h1]
    exact mul_mem ((le_sup_left : S ≤ S ⊔ T) ha) ((le_sup_right : T ≤ S ⊔ T) hb)
  | add x y hx hy =>
    obtain ⟨S, hS, hx⟩ := hx
    obtain ⟨T, hT, hy⟩ := hy
    exact ⟨S ⊔ T, etale_sup hS hT,
      add_mem ((le_sup_left : S ≤ S ⊔ T) hx) ((le_sup_right : T ≤ S ⊔ T) hy)⟩

theorem IsProEtale.prod {X Y : Over (Spec (.of k))} (hX : IsProEtale X) (hY : IsProEtale Y) :
    IsProEtale (X ⊗ Y) := by
  obtain ⟨A, _, _, hA, ⟨i⟩⟩ := hX
  obtain ⟨B, _, _, hB, ⟨j⟩⟩ := hY
  refine ⟨A ⊗[k] B, _, _, isIndEtale_tensor hA hB, 
    ⟨(i ⊗ᵢ j) ≪≫ Over.isoMk (pullbackSpecIso k A B) ?_⟩⟩
  have h1 : (pullbackSpecIso k A B).hom ≫ Spec.map (CommRingCat.ofHom (algebraMap k (A ⊗[k] B))) =
      pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k A)))
        (Spec.map (CommRingCat.ofHom (algebraMap k B))) ≫
          Spec.map (CommRingCat.ofHom (algebraMap k A)) := by
    rw [← Iso.eq_inv_comp, ← Category.assoc, pullbackSpecIso_inv_fst, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp]
  exact h1

theorem isProEtale_unit : IsProEtale (𝟙_ (Over (Spec (.of k)))) := by
  have h1 : Spec.map (CommRingCat.ofHom (algebraMap k k)) = 𝟙 (Spec (.of k)) := by
    rw [Algebra.algebraMap_self]
    exact Spec.map_id _
  have h2 : specOver k k = Over.mk (𝟙 (Spec (.of k))) := congrArg Over.mk h1
  exact ⟨k, _, _, isIndEtale_of_etale, ⟨eqToIso h2.symm⟩⟩

/-! ## The space of points -/

section Points

variable {Ω : Type u} [Field Ω] [Algebra k Ω]

/-- The topology of pointwise convergence on `X(Ω)`: the coarsest topology for which the value of
each global function is locally constant. -/
instance (X : Over (Spec (.of k))) : TopologicalSpace (sp k Ω ⟶ X) :=
  .generateFrom {U | ∃ (a : Γ(X.left, ⊤)) (c : Γ((sp k Ω).left, ⊤)), U = {x | x.left.appTop a = c}}

theorem continuous_comp_right {X Y : Over (Spec (.of k))} (f : X ⟶ Y) :
    Continuous fun x : sp k Ω ⟶ X ↦ x ≫ f := by
  refine continuous_generateFrom_iff.2 ?_
  rintro _ ⟨a, c, rfl⟩
  refine .basic _ ⟨f.left.appTop a, c, Set.ext fun x ↦ ?_⟩
  change (x.left ≫ f.left).appTop a = c ↔ x.left.appTop (f.left.appTop a) = c
  rw [Scheme.Hom.comp_appTop]
  rfl

/-- An isomorphism induces a homeomorphism on the points. -/
noncomputable def isoPts {X Y : Over (Spec (.of k))} (e : X ≅ Y) :
    (sp k Ω ⟶ X) ≃ₜ (sp k Ω ⟶ Y) where
  toFun x := x ≫ e.hom
  invFun y := y ≫ e.inv
  left_inv x := by simp
  right_inv y := by simp
  continuous_toFun := continuous_comp_right e.hom
  continuous_invFun := continuous_comp_right e.inv

/-- The points of `Spec A` are the homomorphisms `A → Ω`. -/
noncomputable def specPts (A : Type u) [CommRing A] [Algebra k A] :
    GPts k Ω A ≃ₜ (sp k Ω ⟶ specOver k A) := by
  let f : GPts k Ω A → (sp k Ω ⟶ specOver k A) := fun φ ↦ specHom (show A →ₐ[k] Ω from φ)
  have key : ∀ φ a, (f φ).left.appTop ((Scheme.ΓSpecIso (.of A)).inv a) =
      (Scheme.ΓSpecIso (.of Ω)).inv (φ.val a) := fun φ a ↦ by
    have := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (show A →ₐ[k] Ω from φ).toRingHom)
    exact congr($(this.symm) a)
  have hA : Function.Bijective (Scheme.ΓSpecIso (.of A)).inv :=
    ConcreteCategory.bijective_of_isIso _
  have hΩ : Function.Bijective (Scheme.ΓSpecIso (.of Ω)).inv :=
    ConcreteCategory.bijective_of_isIso _
  refine ⟨Equiv.ofBijective f specHom_bijective, ?_, ?_⟩
  · refine continuous_generateFrom_iff.2 ?_
    rintro _ ⟨a, c, rfl⟩
    obtain ⟨a, rfl⟩ := hA.2 a
    obtain ⟨c, rfl⟩ := hΩ.2 c
    refine .basic _ ⟨a, c, Set.ext fun φ ↦ ?_⟩
    exact (Eq.congr_left (key φ a)).trans hΩ.1.eq_iff
  · refine continuous_generateFrom_iff.2 ?_
    rintro _ ⟨a, c, rfl⟩
    refine .basic _ ⟨(Scheme.ΓSpecIso (.of A)).inv a, (Scheme.ΓSpecIso (.of Ω)).inv c,
      Set.ext fun x ↦ ?_⟩
    obtain ⟨φ, rfl⟩ := (Equiv.ofBijective f specHom_bijective).surjective x
    change ((Equiv.ofBijective f specHom_bijective).symm
      (Equiv.ofBijective f specHom_bijective φ)).val a = c ↔ _
    rw [Equiv.symm_apply_apply]
    exact ((Eq.congr_left (key φ a)).trans hΩ.1.eq_iff).symm

theorem specPts_apply {A : Type u} [CommRing A] [Algebra k A] (φ : GPts k Ω A) :
    specPts A φ = specHom (show A →ₐ[k] Ω from φ) := rfl

theorem specPts_smul {A : Type u} [CommRing A] [Algebra k A] (σ : Gal(Ω/k)) (φ : GPts k Ω A) :
    specPts A (σ • φ) = σ • specPts A φ :=
  specHom_comp (show A →ₐ[k] Ω from φ) σ.toAlgHom

theorem specPts_comp {A B : Type u} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
    (f : B →ₐ[k] A) (φ : GPts k Ω A) :
    specPts A φ ≫ specHom f = specPts B ((show A →ₐ[k] Ω from φ).comp f) :=
  (specHom_comp f (show A →ₐ[k] Ω from φ)).symm

variable {X Y : Over (Spec (.of k))}

theorem totallySeparatedSpace_pts (hX : IsProEtale X) : TotallySeparatedSpace (sp k Ω ⟶ X) := by
  obtain ⟨A, _, _, -, ⟨i⟩⟩ := hX
  let e : GPts k Ω A ≃ₜ (sp k Ω ⟶ X) := (specPts A).trans (isoPts i).symm
  refine ⟨fun x _ y _ hxy ↦ ?_⟩
  obtain ⟨u, v, hu, hv, hx, hy, huv, hd⟩ := TotallySeparatedSpace.isTotallySeparated_univ
    (Set.mem_univ (e.symm x)) (Set.mem_univ (e.symm y)) (e.symm.injective.ne hxy)
  exact ⟨e.symm ⁻¹' u, e.symm ⁻¹' v, hu.preimage e.symm.continuous, hv.preimage e.symm.continuous,
    hx, hy, fun z _ ↦ huv (Set.mem_univ (e.symm z)), hd.preimage _⟩

theorem continuousSMul_pts [Algebra.IsIntegral k Ω] (hX : IsProEtale X) :
    ContinuousSMul Gal(Ω/k) (sp k Ω ⟶ X) := by
  obtain ⟨A, _, _, -, ⟨i⟩⟩ := hX
  let e : GPts k Ω A ≃ₜ (sp k Ω ⟶ X) := (specPts A).trans (isoPts i).symm
  have he : ∀ (σ : Gal(Ω/k)) φ, e (σ • φ) = σ • e φ := fun σ φ ↦ by
    change specPts A (σ • φ) ≫ i.inv = _
    rw [specPts_smul, smul_comp]
    rfl
  refine ⟨?_⟩
  have h1 : (fun z : Gal(Ω/k) × (sp k Ω ⟶ X) ↦ z.1 • z.2) =
      fun z ↦ e (z.1 • e.symm z.2) := by
    funext z
    rw [he, e.apply_symm_apply]
  rw [h1]
  exact e.continuous.comp (continuous_fst.smul (e.symm.continuous.comp continuous_snd))

variable [IsSepClosure k Ω]

omit [IsSepClosure k Ω] in
theorem compactSpace_pts (hX : IsProEtale X) : CompactSpace (sp k Ω ⟶ X) := by
  obtain ⟨A, _, _, hA, ⟨i⟩⟩ := hX
  have := GPts.compactSpace (Ω := Ω) hA
  exact ((specPts A).trans (isoPts i).symm).compactSpace

/-- Two morphisms between affine pro-étale schemes are equal if they agree on the points. -/
theorem hom_ext_pts (hX : IsProEtale X) (hY : IsProEtale Y) {f g : X ⟶ Y}
    (h : ∀ x : sp k Ω ⟶ X, x ≫ f = x ≫ g) : f = g := by
  obtain ⟨A, _, _, hA, ⟨i⟩⟩ := hX
  obtain ⟨B, _, _, -, ⟨j⟩⟩ := hY
  obtain ⟨f', hf⟩ := specHom_bijective.2 (i.inv ≫ f ≫ j.hom)
  obtain ⟨g', hg⟩ := specHom_bijective.2 (i.inv ≫ g ≫ j.hom)
  have h1 : f' = g' := AlgHom.ext fun b ↦ by
    refine (evalPts_bijective k Ω A hA).1 (Subtype.ext (LocallyConstant.ext fun φ ↦ ?_))
    have h2 : specPts A φ ≫ specHom f' = specPts A φ ≫ specHom g' := by
      have := h (specPts A φ ≫ i.inv)
      rw [hf, hg, ← Category.assoc, ← Category.assoc, ← Category.assoc, ← Category.assoc, this]
    rw [specPts_comp, specPts_comp] at h2
    exact congrArg (fun ψ : GPts k Ω B ↦ ψ.val b) ((specPts B).injective h2)
  have h3 : i.inv ≫ f ≫ j.hom = i.inv ≫ g ≫ j.hom := by rw [← hf, ← hg, h1]
  exact (cancel_mono j.hom).1 ((cancel_epi i.inv).1 h3)

/-- A continuous equivariant map between the spaces of points of affine pro-étale schemes comes
from a morphism. -/
theorem exists_hom_of_pts (hX : IsProEtale X) (hY : IsProEtale Y)
    (m : (sp k Ω ⟶ X) → (sp k Ω ⟶ Y)) (hm : Continuous m)
    (hm' : ∀ (σ : Gal(Ω/k)) x, m (σ • x) = σ • m x) : ∃ f : X ⟶ Y, ∀ x, x ≫ f = m x := by
  obtain ⟨A, _, _, hA, ⟨i⟩⟩ := hX
  obtain ⟨B, _, _, -, ⟨j⟩⟩ := hY
  let m' : GPts k Ω A → GPts k Ω B := fun φ ↦ (specPts B).symm (m (specPts A φ ≫ i.inv) ≫ j.hom)
  have h1 : Continuous m' := (specPts B).symm.continuous.comp ((continuous_comp_right j.hom).comp
    (hm.comp ((continuous_comp_right i.inv).comp (specPts A).continuous)))
  obtain ⟨f, hf⟩ := exists_algHom_of_equivariant k Ω hA m' h1 fun σ φ ↦ by
    apply (specPts B).injective
    rw [specPts_smul, Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply, specPts_smul,
      smul_comp, hm', smul_comp]
  refine ⟨i.hom ≫ specHom f ≫ j.inv, fun x ↦ ?_⟩
  obtain ⟨φ, hφ⟩ := (specPts A).surjective (x ≫ i.hom)
  have h2 : m' φ = (show A →ₐ[k] Ω from φ).comp f := GPts.ext (hf φ)
  have h3 : specPts A φ ≫ specHom f = m x ≫ j.hom := by
    rw [specPts_comp]
    refine (congrArg (specPts B) h2.symm).trans ?_
    rw [Homeomorph.apply_symm_apply, hφ, Category.assoc, i.hom_inv_id, Category.comp_id]
  rw [← Category.assoc, ← hφ, ← Category.assoc, h3, Category.assoc, j.hom_inv_id, Category.comp_id]

/-- Every compact totally disconnected space with a continuous action of `π` is the space of points
of an affine pro-étale scheme. -/
theorem exists_isProEtale (P : Type u) [TopologicalSpace P] [CompactSpace P] [T2Space P]
    [TotallyDisconnectedSpace P] [MulAction Gal(Ω/k) P] [ContinuousSMul Gal(Ω/k) P] :
    ∃ (X : Over (Spec (.of k))) (_ : IsProEtale X) (e : P ≃ₜ (sp k Ω ⟶ X)),
      ∀ (σ : Gal(Ω/k)) p, e (σ • p) = σ • e p :=
  ⟨specOver k (eqvFun k Ω P), ⟨_, _, _, isIndEtale_eqvFun k Ω P, ⟨Iso.refl _⟩⟩,
    (pointEvalHomeo P).trans (specPts _), fun σ p ↦
      (congrArg (specPts _) (pointEval_smul σ p)).trans (specPts_smul σ _)⟩

variable (Ω) in
/-- The points of a product. -/
noncomputable def prodPts (hX : IsProEtale X) (hY : IsProEtale Y) :
    (sp k Ω ⟶ X ⊗ Y) ≃ₜ (sp k Ω ⟶ X) × (sp k Ω ⟶ Y) :=
  have := compactSpace_pts (Ω := Ω) (hX.prod hY)
  have := totallySeparatedSpace_pts (Ω := Ω) hX
  have := totallySeparatedSpace_pts (Ω := Ω) hY
  Continuous.homeoOfEquivCompactToT2
    (f := { toFun := fun z ↦ (z ≫ fst X Y, z ≫ snd X Y)
            invFun := fun z ↦ lift z.1 z.2
            left_inv := fun z ↦ by simp
            right_inv := fun z ↦ by simp })
    ((continuous_comp_right (fst X Y)).prodMk (continuous_comp_right (snd X Y)))

end Points

/-! ## Groups -/

section Groups

variable {Ω : Type u} [Field Ω] [Algebra k Ω] [IsSepClosure k Ω]

omit [IsSepClosure k Ω] in
/-- The points of a pro-étale group form a topological group. -/
theorem isTopologicalGroup_pts {G : Over (Spec (.of k))} [GrpObj G] (hG : IsProEtale G) :
    IsTopologicalGroup (sp k Ω ⟶ G) where
  continuous_mul := by
    have h1 : (fun z : (sp k Ω ⟶ G) × (sp k Ω ⟶ G) ↦ z.1 * z.2) =
      fun z ↦ (prodPts Ω hG hG).symm z ≫ μ[G] := rfl
    rw [h1]
    exact (continuous_comp_right μ[G]).comp (prodPts Ω hG hG).symm.continuous
  continuous_inv := continuous_comp_right ι[G]

omit [IsSepClosure k Ω] in
theorem smul_mul_pts {G : Over (Spec (.of k))} [GrpObj G] (σ : Gal(Ω/k)) (x y : sp k Ω ⟶ G) :
    σ • (x * y) = σ • x * σ • y := MonObj.comp_mul _ _ _

/-- Every profinite group with a continuous action of `π` is the group of points of a pro-étale
group. -/
theorem exists_grpObj_of_action (Γ : Type u) [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    [CompactSpace Γ] [TotallyDisconnectedSpace Γ] [MulDistribMulAction Gal(Ω/k) Γ]
    [ContinuousSMul Gal(Ω/k) Γ] :
    ∃ (G : Over (Spec (.of k))) (_ : GrpObj G) (_ : IsProEtale G) (e : Γ ≃ₜ (sp k Ω ⟶ G)),
      (∀ a b, e (a * b) = e a * e b) ∧ ∀ (σ : Gal(Ω/k)) a, e (σ • a) = σ • e a := by
  have : T2Space Γ := inferInstance
  obtain ⟨X, hX, e, he⟩ := exists_isProEtale (k := k) (Ω := Ω) Γ
  have he' : ∀ (σ : Gal(Ω/k)) x, e.symm (σ • x) = σ • e.symm x := fun σ x ↦ by
    apply e.injective
    rw [he, e.apply_symm_apply, e.apply_symm_apply]
  obtain ⟨m₀, hm⟩ := exists_hom_of_pts (hX.prod hX) hX
    (fun z : sp k Ω ⟶ X ⊗ X ↦ e (e.symm (z ≫ fst X X) * e.symm (z ≫ snd X X)))
    (e.continuous.comp ((e.symm.continuous.comp (continuous_comp_right _)).mul
      (e.symm.continuous.comp (continuous_comp_right _)))) fun σ z ↦ by
        rw [smul_comp, smul_comp, he', he', ← smul_mul', he]
  obtain ⟨u₀, hu⟩ := exists_hom_of_pts isProEtale_unit hX
    (fun _ : sp k Ω ⟶ 𝟙_ _ ↦ e 1) continuous_const fun σ _ ↦ by rw [← he, smul_one]
  obtain ⟨i₀, hi⟩ := exists_hom_of_pts hX hX (fun x : sp k Ω ⟶ X ↦ e (e.symm x)⁻¹)
    (e.continuous.comp e.symm.continuous.inv) fun σ x ↦ by rw [he', ← smul_inv', he]
  let G : GrpObj X :=
    { one := u₀
      mul := m₀
      one_mul := hom_ext_pts (Ω := Ω) (isProEtale_unit.prod hX) hX fun z ↦ by
        rw [← Category.assoc, hm, Category.assoc, Category.assoc, whiskerRight_fst,
          whiskerRight_snd, ← Category.assoc, hu, e.symm_apply_apply, _root_.one_mul,
          e.apply_symm_apply, leftUnitor_hom]
      mul_one := hom_ext_pts (Ω := Ω) (hX.prod isProEtale_unit) hX fun z ↦ by
        rw [← Category.assoc, hm, Category.assoc, Category.assoc, whiskerLeft_fst,
          whiskerLeft_snd, ← Category.assoc z (snd _ _), hu, e.symm_apply_apply, _root_.mul_one,
          e.apply_symm_apply, rightUnitor_hom]
      mul_assoc := hom_ext_pts (Ω := Ω) ((hX.prod hX).prod hX) hX fun z ↦ by
        rw [← Category.assoc, hm, Category.assoc, Category.assoc, whiskerRight_fst,
          whiskerRight_snd, ← Category.assoc, hm, e.symm_apply_apply]
        have h1 : ∀ t : sp k Ω ⟶ X ⊗ X ⊗ X, t ≫ X ◁ m₀ ≫ m₀ = e (e.symm (t ≫ fst _ _) *
            (e.symm (t ≫ snd _ _ ≫ fst _ _) * e.symm (t ≫ snd _ _ ≫ snd _ _))) := fun t ↦ by
          rw [← Category.assoc, hm, Category.assoc, Category.assoc, whiskerLeft_fst,
            whiskerLeft_snd, ← Category.assoc t, hm, e.symm_apply_apply, Category.assoc,
            Category.assoc]
        rw [← Category.assoc z, h1, ← _root_.mul_assoc]
        simp only [Category.assoc, associator_hom_fst, associator_hom_snd_fst,
          associator_hom_snd_snd]
      inv := i₀
      left_inv := hom_ext_pts (Ω := Ω) hX hX fun x ↦ by
        rw [← Category.assoc, hm, Category.assoc, Category.assoc, lift_fst, lift_snd, hi,
          e.symm_apply_apply, Category.comp_id, inv_mul_cancel, ← Category.assoc, hu]
      right_inv := hom_ext_pts (Ω := Ω) hX hX fun x ↦ by
        rw [← Category.assoc, hm, Category.assoc, Category.assoc, lift_fst, lift_snd, hi,
          e.symm_apply_apply, Category.comp_id, mul_inv_cancel, ← Category.assoc, hu] }
  refine ⟨X, G, hX, e, fun a b ↦ ?_, he⟩
  have h1 : μ[X] = m₀ := rfl
  rw [Hom.mul_def, h1, hm, lift_fst, lift_snd, e.symm_apply_apply, e.symm_apply_apply]

end Groups

end Buffalo.Groupes.Part03
