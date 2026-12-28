/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import StacksFrontier.AlgebraicGeometry.Descent.Modules.EffectiveDescent
public import StacksFrontier.AlgebraicGeometry.Descent.Modules.FaithfullyFlatEffectiveDescent
public import StacksFrontier.AlgebraicGeometry.Descent.Modules.InvariantsInverseFunctor
public import StacksFrontier.AlgebraicGeometry.Descent.QuasiCoherent.FpqcEffectiveUnconditional
public import StacksFrontier.AlgebraicGeometry.Descent.QuasiCoherent.FpqcStack
import Grothendieck.Attr

/-!
# Buffalo, algebraic geometry, part 08: descent of quasi-coherent modules

The fibred category of quasi-coherent modules over the schemes is the pseudofunctor
`Stacks.Descent.qcohPseudofunctor`, and `CategoryTheory.Pseudofunctor.DescentData` is the category
of its descent data relative to a family of morphisms. For one morphism `g : S' ⟶ S` we write
`Buffalo.AG.Part08.descentFunctor g` for the functor `M ↦ (g^* M, can)`.

## Main results

* `Buffalo.AG.Part08.thm_7970_scheme`, `Buffalo.AG.Part08.thm_6533_scheme`: a faithfully flat
  quasi-compact morphism is of effective descent for the quasi-coherent modules.
* `Buffalo.AG.Part08.prop_6732_scheme`: the functor is fully faithful if and only if the morphisms
  descend.
* `Buffalo.AG.Part08.prop_6865_scheme`: the cocycle condition of the canonical datum.
* `Buffalo.AG.Part08.prop_8760_scheme`, `Buffalo.AG.Part08.prop_8840_scheme`,
  `Buffalo.AG.Part08.prop_8903_scheme`: open coverings, refinement, morphisms with a section.
* `Buffalo.AG.Part08.thm_9876_datum`, `Buffalo.AG.Part08.prop_10004_datum`: the affine case, with
  descent data on `A' ⊗ A'` and the descended module as a kernel.

## Implementation notes

The descent data of Mathlib ask for the gluing isomorphism `p₁^* M' ≅ p₂^* M'` over every scheme `Y`
with two morphisms `p₁, p₂ : Y ⟶ S'` equalized by `g`, compatibly with base change in `Y`; this is
the same as one isomorphism over `S' ×_S S'`.

## References

* the Buffalo lectures on algebraic geometry (1973), video `vuys5SNs2eQ` (1:46:48 to 2:46:44)
* Stacks Project, tags 023G, 023N and 023T
-/

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry Opposite TensorProduct Stacks.Descent

universe u

namespace Buffalo.AG.Part08

section Generic

open Bicategory

universe v' v u₁ u₂

variable {C : Type u₂} [Category.{v} C] {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u₁}} {S S' : C}
  {g : S' ⟶ S}

/-- The two inverse images of a morphism `φ` between the objects of two descent data relative to `g`
coincide, up to the gluing isomorphisms; stated over every `Y` with two morphisms to `S'` equalized
by `g`. -/
def CompatibleHom (D₁ D₂ : F.DescentData (fun _ : PUnit.{1} => g)) (φ : D₁.obj ⟨⟩ ⟶ D₂.obj ⟨⟩) :
    Prop :=
  ∀ ⦃Y : C⦄ (q : Y ⟶ S) (p₁ p₂ : Y ⟶ S') (h₁ : p₁ ≫ g = q) (h₂ : p₂ ≫ g = q),
    (F.map p₁.op.toLoc).toFunctor.map φ ≫ D₂.hom (i₁ := ⟨⟩) (i₂ := ⟨⟩) q p₁ p₂ h₁ h₂ =
      D₁.hom (i₁ := ⟨⟩) (i₂ := ⟨⟩) q p₁ p₂ h₁ h₂ ≫ (F.map p₂.op.toLoc).toFunctor.map φ

theorem compatibleHom_hom {D₁ D₂ : F.DescentData (fun _ : PUnit.{1} => g)} (Φ : D₁ ⟶ D₂) :
    CompatibleHom D₁ D₂ (Φ.hom ⟨⟩) :=
  fun _ q p₁ p₂ h₁ h₂ => Φ.comm q p₁ p₂ h₁ h₂

/-- The morphism of descent data defined by a compatible morphism. -/
def CompatibleHom.toHom {D₁ D₂ : F.DescentData (fun _ : PUnit.{1} => g)}
    {φ : D₁.obj ⟨⟩ ⟶ D₂.obj ⟨⟩} (h : CompatibleHom D₁ D₂ φ) : D₁ ⟶ D₂ where
  hom _ := φ
  comm _ q _ _ p₁ p₂ h₁ h₂ := h q p₁ p₂ h₁ h₂

theorem CompatibleHom.toHom_hom {D₁ D₂ : F.DescentData (fun _ : PUnit.{1} => g)}
    {φ : D₁.obj ⟨⟩ ⟶ D₂.obj ⟨⟩} (h : CompatibleHom D₁ D₂ φ) : h.toHom.hom ⟨⟩ = φ := rfl

theorem descentHom_ext {D₁ D₂ : F.DescentData (fun _ : PUnit.{1} => g)} {Φ Ψ : D₁ ⟶ D₂}
    (h : Φ.hom ⟨⟩ = Ψ.hom ⟨⟩) : Φ = Ψ :=
  Pseudofunctor.DescentData.hom_ext fun _ => h

end Generic

/-- The fibred category of the quasi-coherent modules is a stack for the fpqc topology. -/
instance isStack_qcoh : qcohPseudofunctor.{u}.IsStack Scheme.fpqcTopology.{u} :=
  isStack_qcohPseudofunctor_of_forall_isEffective fun f hf D =>
    QuasicoherentDescentData.isEffective_fpqcPrecoverage ⟨_, _, f⟩ hf D

/-- The category of the quasi-coherent modules on `S`, as the value of the fibred category. -/
abbrev QCohOn (S : Scheme.{u}) : Type _ := qcohPseudofunctor.{u}.obj (.mk (op S))

/-- The inverse image functor `g^*` on the quasi-coherent modules. -/
noncomputable abbrev qcohPullback {S S' : Scheme.{u}} (g : S' ⟶ S) : QCohOn S ⥤ QCohOn S' :=
  (qcohPseudofunctor.{u}.map g.op.toLoc).toFunctor

/-- The functor `M ↦ (g^* M, can)` from the quasi-coherent modules on `S` to the quasi-coherent
modules on `S'` with a descent datum relative to `g : S' ⟶ S`. -/
noncomputable abbrev descentFunctor {S S' : Scheme.{u}} (g : S' ⟶ S) :
    QCohOn S ⥤ qcohPseudofunctor.{u}.DescentData (fun _ : PUnit.{1} => g) :=
  qcohPseudofunctor.{u}.toDescentData (fun _ : PUnit.{1} => g)

/-- The sieve generated by a faithfully flat quasi-compact morphism is covering for the fpqc
topology. -/
theorem generate_singleton_mem {S S' : Scheme.{u}} (g : S' ⟶ S) [Flat g] [Surjective g]
    [QuasiCompact g] : Sieve.generate (Presieve.singleton g) ∈ Scheme.fpqcTopology.{u} S :=
  Precoverage.generate_mem_toGrothendieck g.singleton_mem_fpqcPrecoverage

/-- vuys5SNs2eQ-6533 (1:48:53) [thm] A faithfully flat quasi-compact morphism is a descent morphism
and even a morphism of effective descent for the quasi-coherent modules. -/
@[buffalo "vuys5SNs2eQ-6533"]
theorem thm_6533_scheme {S S' : Scheme.{u}} (g : S' ⟶ S) [Flat g] [Surjective g]
    [QuasiCompact g] :
    qcohPseudofunctor.{u}.IsPrestackFor (Presieve.singleton g) ∧
      qcohPseudofunctor.{u}.IsStackFor (Presieve.singleton g) :=
  have h := qcohPseudofunctor.{u}.isStackFor _ (generate_singleton_mem g)
  ⟨h.isPrestackFor, h⟩

/-- vuys5SNs2eQ-7970 (2:12:50) [thm] For `g : S' ⟶ S` faithfully flat and quasi-compact, `g^*`
induces an equivalence between the quasi-coherent modules on `S` and the quasi-coherent modules on
`S'` with a descent datum. -/
@[buffalo "vuys5SNs2eQ-7970"]
theorem thm_7970_scheme {S S' : Scheme.{u}} (g : S' ⟶ S) [Flat g] [Surjective g]
    [QuasiCompact g] : (descentFunctor g).IsEquivalence := by
  rw [← Pseudofunctor.isStackFor_ofArrows_iff, Presieve.ofArrows_pUnit]
  exact (thm_6533_scheme g).2

/-- The two inverse images on `S' ×_S S'` of a morphism `φ : g^* M ⟶ g^* N` coincide, up to the
canonical isomorphisms; stated over every `Y` with two morphisms to `S'` equalized by `g`. -/
def InverseImagesAgree {S S' : Scheme.{u}} (g : S' ⟶ S) {M N : QCohOn S}
    (φ : (qcohPullback g).obj M ⟶ (qcohPullback g).obj N) : Prop :=
  CompatibleHom ((descentFunctor g).obj M) ((descentFunctor g).obj N) φ

/-- vuys5SNs2eQ-6408 (1:46:48) [prop] The sequence `Hom(M, N) ⟶ Hom(M', N') ⇉ Hom(M'', N'')` is a
complex, and for `g` faithfully flat and quasi-compact it is exact; in particular the first arrow is
then injective. -/
@[buffalo "vuys5SNs2eQ-6408"]
theorem prop_6408_scheme {S S' : Scheme.{u}} (g : S' ⟶ S) (M N : QCohOn S) :
    (∀ ψ : M ⟶ N, InverseImagesAgree g ((qcohPullback g).map ψ)) ∧
    (∀ [Flat g] [Surjective g] [QuasiCompact g],
      Function.Injective (fun ψ : M ⟶ N => (qcohPullback g).map ψ) ∧
      ∀ φ : (qcohPullback g).obj M ⟶ (qcohPullback g).obj N, InverseImagesAgree g φ →
        ∃ ψ : M ⟶ N, (qcohPullback g).map ψ = φ) := by
  refine ⟨fun ψ => compatibleHom_hom ((descentFunctor g).map ψ), ?_⟩
  intro _ _ _
  have := thm_7970_scheme g
  refine ⟨fun ψ ψ' h => (descentFunctor g).map_injective (descentHom_ext h), fun φ hφ => ?_⟩
  have hφ : CompatibleHom ((descentFunctor g).obj M) ((descentFunctor g).obj N) φ := hφ
  obtain ⟨ψ, hψ⟩ := (descentFunctor g).map_surjective hφ.toHom
  exact ⟨ψ, congrArg (fun k : (descentFunctor g).obj M ⟶ (descentFunctor g).obj N =>
    k.hom ⟨⟩) hψ⟩

/-- vuys5SNs2eQ-6732 (1:52:12) [prop] The functor `M ↦ (g^* M, can)` is fully faithful if and only
if `g` is a descent morphism: every morphism `g^* M ⟶ g^* N` whose two inverse images agree comes
from a unique morphism `M ⟶ N`. -/
@[buffalo "vuys5SNs2eQ-6732"]
theorem prop_6732_scheme {S S' : Scheme.{u}} (g : S' ⟶ S) :
    Nonempty (descentFunctor g).FullyFaithful ↔
      ∀ (M N : QCohOn S) (φ : (qcohPullback g).obj M ⟶ (qcohPullback g).obj N),
        InverseImagesAgree g φ → ∃! ψ : M ⟶ N, (qcohPullback g).map ψ = φ := by
  constructor
  · rintro ⟨h⟩ M N φ hφ
    have hφ : CompatibleHom ((descentFunctor g).obj M) ((descentFunctor g).obj N) φ := hφ
    refine ⟨h.preimage hφ.toHom, congrArg (fun k : (descentFunctor g).obj M ⟶
      (descentFunctor g).obj N => k.hom ⟨⟩) (h.map_preimage hφ.toHom),
      fun ψ hψ => h.map_injective ?_⟩
    rw [h.map_preimage]
    exact descentHom_ext hψ
  · intro h
    have : (descentFunctor g).Faithful := ⟨fun {M N} ψ ψ' e =>
      (h M N ((qcohPullback g).map ψ) ((prop_6408_scheme g M N).1 ψ)).unique rfl
        (congrArg (fun k : (descentFunctor g).obj M ⟶ (descentFunctor g).obj N =>
          k.hom ⟨⟩) e).symm⟩
    have : (descentFunctor g).Full := ⟨fun {M N} Φ => by
      obtain ⟨ψ, hψ, -⟩ := h M N (Φ.hom ⟨⟩) (compatibleHom_hom Φ)
      exact ⟨ψ, descentHom_ext hψ⟩⟩
    exact ⟨.ofFullyFaithful _⟩

/-- vuys5SNs2eQ-6865 (1:54:25) [prop] The gluing isomorphism of a module `(M', c)` which comes from
`S` satisfies the cocycle condition: over `S' ×_S S' ×_S S'`, and over every `Y` with three
morphisms to `S'` equalized by `g`, one has `q₁₃^* c = q₂₃^* c ∘ q₁₂^* c`. -/
@[buffalo "vuys5SNs2eQ-6865"]
theorem prop_6865_scheme {S S' : Scheme.{u}} (g : S' ⟶ S) (M : QCohOn S) {Y : Scheme.{u}}
    (q : Y ⟶ S) (p₁ p₂ p₃ : Y ⟶ S') (h₁ : p₁ ≫ g = q) (h₂ : p₂ ≫ g = q) (h₃ : p₃ ≫ g = q) :
    let c := fun (a b : Y ⟶ S') (ha : a ≫ g = q) (hb : b ≫ g = q) =>
      ((descentFunctor g).obj M).hom (i₁ := ⟨⟩) (i₂ := ⟨⟩) q a b ha hb
    c p₁ p₂ h₁ h₂ ≫ c p₂ p₃ h₂ h₃ = c p₁ p₃ h₁ h₃ :=
  ((descentFunctor g).obj M).hom_comp q p₁ p₂ p₃ h₁ h₂ h₃

/-- vuys5SNs2eQ-8760 (2:26:00) [prop] For an open covering `(S_i)` of `S`, the family of the
inclusions, and the morphism `∐ S_i ⟶ S`, are of effective descent for the quasi-coherent
modules. -/
@[buffalo "vuys5SNs2eQ-8760"]
theorem prop_8760_scheme {S : Scheme.{u}} {ι : Type u} (U : ι → S.Opens) (hU : ⨆ i, U i = ⊤) :
    qcohPseudofunctor.{u}.IsStackFor (Presieve.ofArrows _ fun i => (U i).ι) ∧
      qcohPseudofunctor.{u}.IsStackFor (Presieve.singleton (Sigma.desc fun i => (U i).ι)) := by
  have h : Sieve.generate (Presieve.ofArrows _ fun i => (U i).ι) ∈ Scheme.fpqcTopology.{u} S := by
    refine Scheme.zariskiTopology_le_fpqcTopology S ?_
    exact Precoverage.generate_mem_toGrothendieck (S.openCoverOfIsOpenCover U hU).mem₀
  refine ⟨qcohPseudofunctor.{u}.isStackFor _ h, qcohPseudofunctor.{u}.isStackFor _
    (Scheme.fpqcTopology.{u}.superset_covering ?_ h)⟩
  rw [Sieve.generate_le_iff]
  rintro _ _ ⟨i⟩
  exact ⟨_, Sigma.ι (fun i => (U i).toScheme) i, _, ⟨⟩, Sigma.ι_comp_desc _ _⟩

/-- vuys5SNs2eQ-8840 (2:27:20) [prop] If a morphism of descent (resp. effective descent) `p` factors
through `g : S' ⟶ S`, then `g` is of descent (resp. effective descent) for the quasi-coherent
modules. Descent is understood universally: `p` is covering for a topology `J` relative to which
the morphisms of quasi-coherent modules descend. -/
@[buffalo "vuys5SNs2eQ-8840"]
theorem prop_8840_scheme {T S S' : Scheme.{u}} (p : T ⟶ S) (g : S' ⟶ S) (h : T ⟶ S')
    (hp : h ≫ g = p) (J : GrothendieckTopology Scheme.{u}) [qcohPseudofunctor.{u}.IsPrestack J]
    (hJ : Sieve.generate (Presieve.singleton p) ∈ J S) :
    qcohPseudofunctor.{u}.IsPrestackFor (Presieve.singleton g) ∧
      (qcohPseudofunctor.{u}.IsStackFor (Presieve.singleton p) →
        qcohPseudofunctor.{u}.IsStackFor (Presieve.singleton g)) := by
  have hle : Sieve.generate (Presieve.singleton p) ≤ Sieve.generate (Presieve.singleton g) := by
    rw [Sieve.generate_le_iff]
    rintro _ _ ⟨⟩
    exact ⟨_, h, _, ⟨⟩, hp⟩
  refine ⟨?_, fun hs => ?_⟩
  · simpa using qcohPseudofunctor.{u}.isPrestackFor' _ (J.superset_covering hle hJ)
  · have : qcohPseudofunctor.{u}.IsStackFor (Sieve.generate (Presieve.singleton p)).arrows := by
      simpa using hs
    simpa using Pseudofunctor.IsStackFor.of_le' _ this hJ hle

/-- vuys5SNs2eQ-8840 (2:27:20) [prop] For affine schemes no other hypothesis is needed: let
`R ⟶ A ⟶ B` be ring maps such that `R ⟶ B` is a descent morphism for modules. Then `R ⟶ A` is a
descent morphism, and it is even of effective descent. Indeed `R ⟶ B` is universally injective,
hence `R ⟶ A` also, and this property characterizes the morphisms of effective descent. -/
@[buffalo "vuys5SNs2eQ-8840"]
theorem prop_8840_affine (R A B : Type u) [CommRing R] [CommRing A] [CommRing B] [Algebra R A]
    [Algebra R B] [Algebra A B] [IsScalarTower R A B]
    (h : ModuleCat.IsDescentMorphismForModules.{u, u, u} R B) :
    ModuleCat.IsDescentMorphismForModules.{u, u, u} R A ∧
      ModuleCat.IsEffectiveDescentMorphismForModules.{u, u, u} R A := by
  have h1 := (ModuleCat.isDescentMorphismForModules_iff_universallyInjective R B).1 h
  have h2 : Algebra.UniversallyInjective R A := fun Q _ _ ↦ by
    have h3 : Algebra.linearMap R B =
        (IsScalarTower.toAlgHom R A B).toLinearMap ∘ₗ Algebra.linearMap R A :=
      LinearMap.ext fun r ↦ IsScalarTower.algebraMap_apply R A B r
    have h4 := h1 Q
    rw [h3, LinearMap.rTensor_comp] at h4
    exact Function.Injective.of_comp h4
  exact ⟨(ModuleCat.isDescentMorphismForModules_iff_universallyInjective R A).2 h2,
    (ModuleCat.isEffectiveDescentMorphismForModules_iff_universallyInjective R A).2 h2⟩

/-- vuys5SNs2eQ-8903 (2:28:23) [prop] A morphism `g : S' ⟶ S` which has a section is of effective
descent for the quasi-coherent modules. -/
@[buffalo "vuys5SNs2eQ-8903"]
theorem prop_8903_scheme {S S' : Scheme.{u}} (g : S' ⟶ S) (s : S ⟶ S') (hs : s ≫ g = 𝟙 S) :
    qcohPseudofunctor.{u}.IsStackFor (Presieve.singleton g) := by
  refine qcohPseudofunctor.{u}.isStackFor (J := Scheme.fpqcTopology.{u}) _ ?_
  convert Scheme.fpqcTopology.{u}.top_mem S
  rw [← Sieve.id_mem_iff_eq_top]
  exact ⟨_, s, _, ⟨⟩, hs⟩

/-- vuys5SNs2eQ-9876 (2:44:36) [thm] For `A ⟶ A'` faithfully flat, `M ↦ M ⊗ A'` is an equivalence
between the `A`-modules and the `A'`-modules with a descent datum, that is an isomorphism
`M' ⊗ A' ≃ A' ⊗ M'` over `A' ⊗ A'` with the cocycle condition; the inverse functor takes the
invariants. -/
@[buffalo "vuys5SNs2eQ-9876"]
theorem thm_9876_datum (A A' : Type u) [CommRing A] [CommRing A'] [Algebra A A']
    [Module.FaithfullyFlat A A'] :
    ∃ e : ModuleCat.{u} A ≌ ModuleCat.DescentData.{u, u, u} A A',
      e.functor = (ModuleCat.baseExtension.{u, u, u} A A').functor ∧
        e.inverse = ModuleCat.pushforward A A' :=
  ⟨Stacks.Descent.faithfullyFlatInvariantsEquivalence.{u, u} A A', rfl, rfl⟩

/-- vuys5SNs2eQ-10004 (2:46:44) [prop] The module `M` descended from an `A'`-module `M'` with a
descent datum `φ` is the kernel of the double arrow `M' ⇉ A' ⊗ M'`, `m ↦ φ (m ⊗ 1)` and
`m ↦ 1 ⊗ m`, and `A' ⊗ M ≃ M'` by `a ⊗ m ↦ a m`. -/
@[buffalo "vuys5SNs2eQ-10004"]
theorem prop_10004_datum (A A' : Type u) [CommRing A] [CommRing A'] [Algebra A A']
    [Module.FaithfullyFlat A A'] (D : ModuleCat.DescentData.{u, u, u} A A') :
    ∃ M : Submodule A (ModuleCat.restrictModule A A' D.module),
      (∀ m, m ∈ M ↔ D.transition (m ⊗ₜ[A] (1 : A')) = (1 : A') ⊗ₜ[A] m) ∧
      ∃ e : (A' ⊗[A] M) ≃ₗ[A'] D.module, ∀ (a : A') (m : M), e (a ⊗ₜ m) = a • (m.val : D.module) :=
  ⟨ModuleCat.invariantSubmodule A A' D, fun _ => Iff.rfl,
    ModuleCat.DescentData.invariantsBaseChangeEquiv A A' D,
    ModuleCat.DescentData.invariantsBaseChangeEquiv_tmul A A' D⟩

end Buffalo.AG.Part08
