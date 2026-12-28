/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import StacksFrontier.AlgebraicGeometry.Limits.DescendingMorphisms.Etale
public import StacksFrontier.AlgebraicGeometry.Limits.DescendingMorphisms.Flat
public import StacksFrontier.AlgebraicGeometry.Limits.DescendingMorphisms.Surjective
public import Buffalo.CategoryTheory.PresheafCohomology
import Grothendieck.Attr

/-!
# Properties of algebras of finite presentation and filtering limits of rings

Let `K` be the colimit of a filtering system of rings `K_j`, let `A₀` be an algebra of finite
presentation over one of them, `K_{j₀}`, and let `A = K ⊗ A₀`, `A_j = K_j ⊗ A₀` for `j` after `j₀`.
For several properties of morphisms of schemes, `Spec A ⟶ Spec K` has the property if and only if
`Spec A_j ⟶ Spec K_j` has it for all `j` after some index: surjective (the fibres are nonempty),
flat, smooth, étale, unramified. The proofs are applications of the theorems on the limits of
schemes of the library of the Stacks project (tags 07RR, 04AI, 0C0C, 07RP). The properties of the
geometric fibres are in `Buffalo.AlgebraicGeometry.LimitFibres`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Topology
open scoped TensorProduct

universe u

namespace Buffalo.Topos.Part03

section BaseChange

variable {R S : CommRingCat.{u}} (φ : R ⟶ S) (A : Type u) [CommRing A] [Algebra R A]

/-- The morphism `Spec (S ⊗ A) ⟶ Spec S` for an `R`-algebra `A` and a homomorphism `R ⟶ S`. -/
noncomputable def baseChangeHom :
    letI := φ.hom.toAlgebra
    Spec (.of (S ⊗[R] A)) ⟶ Spec S :=
  letI := φ.hom.toAlgebra
  Spec.map (CommRingCat.ofHom (algebraMap S (S ⊗[R] A)))

/-- The scheme `Spec (S ⊗ A)` is the fibre product of `Spec A` and `Spec S` over `Spec R`. -/
lemma isPullback_baseChangeHom :
    letI := φ.hom.toAlgebra
    IsPullback (Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight : A →ₐ[R] S ⊗[R] A).toRingHom))
      (baseChangeHom φ A) (Spec.map (CommRingCat.ofHom (algebraMap R A))) (Spec.map φ) := by
  let := φ.hom.toAlgebra
  exact ((CommRingCat.isPushout_tensorProduct R S A).op.map Scheme.Spec).flip.flip

/-- The structure morphism of `Spec A`, as a morphism over `Spec R`. -/
noncomputable def overHom : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A))) ⟶
    Over.mk (𝟙 (Spec R)) :=
  Over.homMk (Spec.map (CommRingCat.ofHom (algebraMap R A)))

/-- The base change in the categories of schemes over a base and the tensor product of rings. -/
lemma overHom_iff (P : MorphismProperty Scheme.{u}) [P.RespectsIso] :
    P ((Over.pullback (Spec.map φ)).map (overHom A)).left ↔ P (baseChangeHom φ A) := by
  have h : ((Over.pullback (Spec.map φ)).map (overHom A)).left ≫
      pullback.snd (𝟙 (Spec R)) (Spec.map φ) =
        pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap R A))) (Spec.map φ) :=
    pullback.lift_snd _ _ _
  rw [← P.cancel_right_of_respectsIso _ (pullback.snd (𝟙 (Spec R)) (Spec.map φ)), h,
    ← (isPullback_baseChangeHom φ A).isoPullback_inv_snd, P.cancel_left_of_respectsIso]

/-- The base change along a composite. -/
lemma baseChangeHom_comp (P : MorphismProperty Scheme.{u}) [P.IsStableUnderBaseChange]
    {T : CommRingCat.{u}} (ψ : S ⟶ T) (h : P (baseChangeHom φ A)) :
    P (baseChangeHom (φ ≫ ψ) A) := by
  have h1 := isPullback_baseChangeHom (φ ≫ ψ) A
  rw [Spec.map_comp] at h1
  exact P.of_isPullback (IsPullback.of_right' h1 (isPullback_baseChangeHom φ A)) h

end BaseChange

section Limit

variable {J : Type u} [SmallCategory J] {D : J ⥤ CommRingCat.{u}} (c : Cocone D)
  (j₀ : J) (A₀ : Type u) [CommRing A₀] [Algebra (D.obj j₀) A₀]

/-- The property `P` of the algebra `K ⊗ A₀` over the colimit `K` of the rings `K_j` is equivalent
to the property `P` of the algebras `K_j ⊗ A₀` over `K_j`, for all `j` after some index. -/
def IffLargeStages (P : MorphismProperty Scheme.{u}) : Prop :=
  P (baseChangeHom (c.ι.app j₀) A₀) ↔
    ∃ (j : J) (f : j₀ ⟶ j), ∀ (k : J) (g : j ⟶ k), P (baseChangeHom (D.map (f ≫ g)) A₀)

variable {c}

/-- For a property stable under base change it is enough to find one index. -/
lemma iffLargeStages_of_exists (P : MorphismProperty Scheme.{u}) [P.IsStableUnderBaseChange]
    (h : P (baseChangeHom (c.ι.app j₀) A₀) →
      ∃ (j : J) (f : j₀ ⟶ j), P (baseChangeHom (D.map f) A₀)) : IffLargeStages c j₀ A₀ P := by
  refine ⟨fun h1 => ?_, fun ⟨j, f, hf⟩ => ?_⟩
  · obtain ⟨j, f, hf⟩ := h h1
    refine ⟨j, f, fun k g => ?_⟩
    rw [D.map_comp]
    exact baseChangeHom_comp _ A₀ P _ hf
  · have h1 := baseChangeHom_comp _ A₀ P (c.ι.app j) (hf j (𝟙 j))
    rwa [c.w] at h1

variable (D) in
/-- The structure morphism of `Spec A₀`, over the object of index `j₀` of the system of schemes. -/
noncomputable abbrev stageHom :
    (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap (D.obj j₀) A₀))) :
      Over ((D.op ⋙ Scheme.Spec).obj (op j₀))) ⟶ Over.mk (𝟙 (Spec (D.obj j₀))) :=
  overHom (R := D.obj j₀) A₀

instance (j : Jᵒᵖ) : IsAffine ((D.op ⋙ Scheme.Spec).obj j) :=
  inferInstanceAs (IsAffine (Spec (D.obj j.unop)))

instance {j k : Jᵒᵖ} (g : j ⟶ k) : IsAffineHom ((D.op ⋙ Scheme.Spec).map g) :=
  inferInstanceAs (IsAffineHom (Spec.map (D.map g.unop)))

instance {R : CommRingCat.{u}} (A : Type u) [CommRing A] [Algebra R A] :
    IsAffine (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A)))).left :=
  inferInstanceAs (IsAffine (Spec _))

instance {R : CommRingCat.{u}} : IsAffine (Over.mk (𝟙 (Spec R))).left :=
  inferInstanceAs (IsAffine (Spec _))

variable (hc : IsColimit c) [Algebra.FinitePresentation (D.obj j₀) A₀]

include hc in
/-- The descent of a property from the theorem on the limits of schemes. -/
lemma iffLargeStages_of_over (P : MorphismProperty Scheme.{u}) [P.IsStableUnderBaseChange]
    (h : ∀ (_ : IsLimit (Scheme.Spec.mapCone c.op))
      (_ : LocallyOfFinitePresentation (stageHom D j₀ A₀).left),
      P ((Over.pullback ((Scheme.Spec.mapCone c.op).π.app (op j₀))).map
        (stageHom D j₀ A₀)).left →
        ∃ (j : J) (f : j₀ ⟶ j), P ((Over.pullback (Spec.map (D.map f))).map
          (stageHom D j₀ A₀)).left) :
    IffLargeStages c j₀ A₀ P := by
  refine iffLargeStages_of_exists j₀ A₀ P fun h1 => ?_
  have h2 : LocallyOfFinitePresentation (stageHom D j₀ A₀).left := by
    change LocallyOfFinitePresentation (Spec.map _)
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)]
    exact RingHom.finitePresentation_algebraMap.2 ‹_›
  obtain ⟨j, f, hf⟩ := h (isLimitOfPreserves Scheme.Spec hc.op) h2
    ((overHom_iff (R := D.obj j₀) (c.ι.app j₀) A₀ P).2 h1)
  exact ⟨j, f, (overHom_iff (R := D.obj j₀) _ A₀ P).1 hf⟩

variable [IsFiltered J]

include hc in
/-- PqCQM3Pcl6Q-8734 (2:25:34) [prop] Let `K` be the colimit of a filtering system of rings `K_j`
and `A₀` an algebra of finite presentation over `K_{j₀}`. Then `K ⊗ A₀` is flat over `K` if and
only if `K_j ⊗ A₀` is flat over `K_j` for all `j` after some index. -/
@[buffalo "PqCQM3Pcl6Q-8734", buffalo "PqCQM3Pcl6Q-8431"]
theorem iffLargeStages_flat : IffLargeStages c j₀ A₀ @Flat := by
  refine iffLargeStages_of_over j₀ A₀ hc _ fun hl _ h => ?_
  obtain ⟨j, f, hf⟩ := exists_flat_baseChange_of_limitBaseChange (D.op ⋙ Scheme.Spec)
    (Scheme.Spec.mapCone c.op) (op j₀) _ _ (stageHom D j₀ A₀) hl
  exact ⟨j.unop, f.unop, hf⟩

include hc in
/-- PqCQM3Pcl6Q-8431 (2:20:31) [prop], smooth algebras. -/
@[buffalo "PqCQM3Pcl6Q-8431"]
theorem iffLargeStages_smooth : IffLargeStages c j₀ A₀ @Smooth := by
  refine iffLargeStages_of_over j₀ A₀ hc _ fun hl _ h => ?_
  obtain ⟨j, f, hf⟩ := exists_smooth_baseChange_of_smooth_limitBaseChange (D.op ⋙ Scheme.Spec)
    (Scheme.Spec.mapCone c.op) (op j₀) _ _ (stageHom D j₀ A₀) hl
  exact ⟨j.unop, f.unop, hf⟩

include hc in
/-- PqCQM3Pcl6Q-8431 (2:20:31) [prop], étale algebras. -/
@[buffalo "PqCQM3Pcl6Q-8431"]
theorem iffLargeStages_etale : IffLargeStages c j₀ A₀ @Etale := by
  refine iffLargeStages_of_over j₀ A₀ hc _ fun hl _ h => ?_
  obtain ⟨j, hf⟩ := exists_etale_pullback_of_isLimit (D.op ⋙ Scheme.Spec)
    (Scheme.Spec.mapCone c.op) hl (op j₀) _ _ (stageHom D j₀ A₀)
  exact ⟨j.left.unop, j.hom.unop, hf⟩

include hc in
/-- PqCQM3Pcl6Q-8431 (2:20:31) [prop], unramified algebras: the module of the differentials is
zero. -/
@[buffalo "PqCQM3Pcl6Q-8431"]
theorem iffLargeStages_unramified : IffLargeStages c j₀ A₀ @FormallyUnramified := by
  refine iffLargeStages_of_over j₀ A₀ hc _ fun hl _ h => ?_
  have : LocallyOfFiniteType (stageHom D j₀ A₀).left := inferInstance
  have h0 := MorphismProperty.of_isPullback (P := @LocallyOfFiniteType)
    (isPullback_baseChangeHom (c.ι.app j₀) A₀) this
  have : MorphismProperty.RespectsIso (@LocallyOfFiniteType : MorphismProperty Scheme.{u}) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  have h1 : Unramified
      ((Over.pullback ((Scheme.Spec.mapCone c.op).π.app (op j₀))).map (stageHom D j₀ A₀)).left :=
    (unramified_iff_locallyOfFiniteType_and_formallyUnramified _).2
      ⟨(overHom_iff (R := D.obj j₀) (c.ι.app j₀) A₀ @LocallyOfFiniteType).2 h0, h⟩
  obtain ⟨j, f, hf⟩ := exists_unramified_baseChange_of_unramified_limitBaseChange
    (D.op ⋙ Scheme.Spec) (Scheme.Spec.mapCone c.op) (op j₀) _ _ (stageHom D j₀ A₀) hl
  exact ⟨j.unop, f.unop, ((unramified_iff_locallyOfFiniteType_and_formallyUnramified _).1 hf).2⟩

include hc in
/-- PqCQM3Pcl6Q-8431 (2:20:31) [prop], surjective morphisms, or morphisms with nonempty fibres. -/
@[buffalo "PqCQM3Pcl6Q-8431"]
theorem iffLargeStages_surjective : IffLargeStages c j₀ A₀ @Surjective := by
  refine iffLargeStages_of_over j₀ A₀ hc _ fun hl _ h => ?_
  obtain ⟨j, f, hf⟩ := exists_surjective_baseChange_of_surjective_limitBaseChange
    (D.op ⋙ Scheme.Spec) (Scheme.Spec.mapCone c.op) hl (op j₀) _ _ (stageHom D j₀ A₀)
  exact ⟨j.unop, f.unop, hf⟩

end Limit

/-- The flatness of the morphism of schemes is the flatness of the algebra. -/
lemma flat_baseChangeHom_iff {R S : CommRingCat.{u}} (φ : R ⟶ S) (A : Type u) [CommRing A]
    [Algebra R A] : Flat (baseChangeHom φ A) ↔
      letI := φ.hom.toAlgebra
      Module.Flat S (S ⊗[R] A) := by
  let := φ.hom.toAlgebra
  refine (HasRingHomProperty.Spec_iff (P := @Flat)).trans ?_
  exact RingHom.flat_algebraMap_iff

/-- PqCQM3Pcl6Q-8734 (2:25:34) [prop] Let `K` be the colimit of a filtering system of rings `K_j`
and `A` a flat `K`-algebra of finite presentation. Then there are an index `j` and a flat
`K_j`-algebra `A'` of finite presentation such that `K ⊗ A' ≃ A`. -/
@[buffalo "PqCQM3Pcl6Q-8734"]
theorem exists_flat_model {J : Type u} [SmallCategory J] [IsFiltered J] {D : J ⥤ CommRingCat.{u}}
    {c : Cocone D} (hc : IsColimit c) (A : Type u) [CommRing A] [Algebra c.pt A]
    [Algebra.FinitePresentation c.pt A] [Module.Flat c.pt A] :
    ∃ (j : J) (A' : Type u) (_ : CommRing A') (_ : Algebra (D.obj j) A'),
      Algebra.FinitePresentation (D.obj j) A' ∧ Module.Flat (D.obj j) A' ∧
        letI : Algebra (D.obj j) c.pt := (c.ι.app j).hom.toAlgebra
        Nonempty (c.pt ⊗[D.obj j] A' ≃ₐ[c.pt] A) := by
  obtain ⟨j₀, A₀, _, _, h₀, ⟨e⟩⟩ := PresheafCohomology.exists_model hc A
  let _ : Algebra (D.obj j₀) c.pt := (c.ι.app j₀).hom.toAlgebra
  have h2 : Module.Flat c.pt (c.pt ⊗[D.obj j₀] A₀) := .of_linearEquiv e.toLinearEquiv
  have h1 : Flat (baseChangeHom (c.ι.app j₀) A₀) :=
    (flat_baseChangeHom_iff _ A₀).2 h2
  obtain ⟨j, f, hf⟩ := (iffLargeStages_flat j₀ A₀ hc).1 h1
  have h2 := (flat_baseChangeHom_iff _ A₀).1 (hf j (𝟙 j))
  rw [Category.comp_id] at h2
  let _ : Algebra (D.obj j₀) (D.obj j) := (D.map f).hom.toAlgebra
  let _ : Algebra (D.obj j) c.pt := (c.ι.app j).hom.toAlgebra
  have : IsScalarTower (D.obj j₀) (D.obj j) c.pt := IsScalarTower.of_algebraMap_eq fun x =>
    (ConcreteCategory.congr_hom (c.w f) x).symm
  exact ⟨j, D.obj j ⊗[D.obj j₀] A₀, inferInstance, inferInstance, inferInstance, h2,
    ⟨(Algebra.TensorProduct.cancelBaseChange (D.obj j₀) (D.obj j) c.pt c.pt A₀).trans e⟩⟩

end Buffalo.Topos.Part03
