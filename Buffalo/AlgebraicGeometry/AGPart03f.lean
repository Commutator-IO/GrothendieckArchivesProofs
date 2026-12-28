/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.CategoryTheory.Sites.Descent.DescentData
public import Mathlib.RingTheory.Spectrum.Prime.TensorProduct
public import StacksFrontier.Topology.Sheaves.Basis.OnBasis
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.AlgebraicGeometry.StructureSheaf
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
import Grothendieck.Attr
import Mathlib.Algebra.Category.Ring.Under.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Opposites
import Mathlib.RingTheory.Localization.Module

/-!
# Buffalo, algebraic geometry, part 03: equivalences of categories around `Spec A`

Complements to `AGPart03b.lean` and `AGPart03c.lean`: the entries whose statement is an equivalence
of categories, or a property of the category of affine schemes over a base.

## Main results

* `prop_15270_equivalence`: `A_f`-modules are the `A`-modules on which `f` acts bijectively.
* `prop_13646_equivalence`: sheaves on `Spec A` are the sheaves on the basis of the `X_f`.
* `prop_593_extensive`: finite sums of affine schemes over `K` are disjoint and universal.
* `prop_2288_ring`: base change along a quotient followed by a localization.
* `prop_5614_effective`: a morphism with a section is of effective descent for every pseudofunctor.

## Implementation notes

The equivalence for sheaves on a basis is Stacks 009O (`StacksFrontier.Topology.Sheaves.Basis`);
its sheaf condition is for coverings of a basic open set by basic open sets, and says that a
family of sections which agree on every basic open set contained in two members of the covering
comes from a unique section. A fibred category is given by a pseudofunctor to `Cat`, as in Mathlib.
-/

@[expose] public section

noncomputable section

universe u v v' u'

open CategoryTheory TensorProduct Opposite Limits

namespace Buffalo.AG.Part03

/-! ### `A_f`-modules -/

section AwayModules

variable {A : Type u} [CommRing A] (f : A)

/-- The `A`-modules on which `f` acts bijectively. -/
def bijectiveAction : ObjectProperty (ModuleCat.{u} A) :=
  fun M => Function.Bijective fun x : M => f • x

/-- An `A_f`-module, regarded as an `A`-module on which `f` acts bijectively. -/
def awayModules : ModuleCat.{u} (Localization.Away f) ⥤ (bijectiveAction f).FullSubcategory :=
  (bijectiveAction f).lift (ModuleCat.restrictScalars (algebraMap A (Localization.Away f)))
    fun M => by
      have h : IsUnit (algebraMap A (Localization.Away f) f) :=
        IsLocalization.Away.algebraMap_isUnit f
      have h' : Function.Bijective fun x : M => algebraMap A (Localization.Away f) f • x :=
        h.smul_bijective
      exact h'

/-- _lTf_L0yvrU-15270 (4:14:30) [prop] Giving an `A_f`-module is equivalent to giving an `A`-module
on which `f` acts bijectively: restriction of scalars is an equivalence of the category of
`A_f`-modules with the category of these `A`-modules. -/
@[buffalo "_lTf_L0yvrU-15270"]
theorem prop_15270_equivalence : (awayModules f).IsEquivalence := by
  have hfaith : (awayModules f).Faithful := inferInstanceAs (ObjectProperty.lift _ _ _).Faithful
  have hfull : (awayModules f).Full := by
    refine ⟨fun {M N} g => ?_⟩
    let _ : Module A M := Module.compHom M (algebraMap A (Localization.Away f))
    let _ : Module A N := Module.compHom N (algebraMap A (Localization.Away f))
    have : IsScalarTower A (Localization.Away f) M := .of_algebraMap_smul fun _ _ => rfl
    have : IsScalarTower A (Localization.Away f) N := .of_algebraMap_smul fun _ _ => rfl
    let g' : M →ₗ[A] N := g.hom.hom
    exact ⟨ModuleCat.ofHom (g'.extendScalarsOfIsLocalization (Submonoid.powers f)
      (Localization.Away f)), rfl⟩
  have hsurj : (awayModules f).EssSurj := by
    refine ⟨fun M => ⟨ModuleCat.of (Localization.Away f)
      (LocalizedModule (Submonoid.powers f) M.obj), ⟨?_⟩⟩⟩
    have hbij : ∀ x : Submonoid.powers f, IsUnit (algebraMap A (Module.End A M.obj) x) := by
      rintro ⟨_, n, rfl⟩
      rw [map_pow]
      exact ((Module.End.isUnit_iff (algebraMap A (Module.End A M.obj) f)).2 M.property).pow n
    have hid : IsLocalizedModule (Submonoid.powers f) (LinearMap.id : M.obj →ₗ[A] M.obj) :=
      ⟨hbij, fun y => ⟨(y, 1), one_smul _ _⟩, fun h => ⟨1, congrArg _ h⟩⟩
    let e : LocalizedModule (Submonoid.powers f) M.obj ≃ₗ[A] M.obj :=
      IsLocalizedModule.iso (Submonoid.powers f) (LinearMap.id : M.obj →ₗ[A] M.obj)
    have hs : ∀ (a : A) (x : LocalizedModule (Submonoid.powers f) M.obj),
        e (algebraMap A (Localization.Away f) a • x) = a • e x := by
      intro a x
      rw [algebraMap_smul, map_smul]
    let e' : (ModuleCat.restrictScalars (algebraMap A (Localization.Away f))).obj
        (ModuleCat.of (Localization.Away f) (LocalizedModule (Submonoid.powers f) M.obj)) ≃+
          M.obj := e.toAddEquiv
    exact ObjectProperty.isoMk _ (LinearEquiv.toModuleIso (e'.toLinearEquiv hs))
  exact ⟨hfaith, hfull, hsurj⟩

end AwayModules

/-! ### Sheaves on the basis of the `X_f` -/

section Basis

open TopologicalSpace Stacks.OpensBasis

/-- The basis of the open sets `X_f` of `Spec A`. -/
def basicOpens (A : Type u) [CommRing A] : Set (Opens (AlgebraicGeometry.PrimeSpectrum.Top A)) :=
  Set.range PrimeSpectrum.basicOpen

/-- _lTf_L0yvrU-13646 (3:47:26) [prop] A sheaf on `X = Spec A` is equivalent to a contravariant
functor on the open sets `X_f` satisfying the sheaf condition for coverings of an `X_f` by
`X_{f_i}`: the restriction functor is an equivalence of categories. -/
@[buffalo "_lTf_L0yvrU-13646"]
theorem prop_13646_equivalence (A : Type u) [CommRing A] :
    (restrictFunctor (X := AlgebraicGeometry.PrimeSpectrum.Top A) (basicOpens A)
      PrimeSpectrum.isBasis_basic_opens).IsEquivalence :=
  restrictFunctor_isEquivalence _ _

end Basis

/-! ### Finite sums of affine schemes over a base -/

/-- thSz9ZHDK9o-593 (0:09:53) [prop] In the category of affine schemes over `K` (the opposite of the
category of `K`-algebras), finite sums are disjoint and universal: the category is finitary
extensive. -/
@[buffalo "thSz9ZHDK9o-593"]
theorem prop_593_extensive (K : Type u) [CommRing K] :
    FinitaryExtensive (CommAlgCat.{u} K)ᵒᵖ := by
  let F : (Under (CommRingCat.of K))ᵒᵖ ⥤ AlgebraicGeometry.Scheme.{u} :=
    (Under.forget _).op ⋙ AlgebraicGeometry.Scheme.Spec
  have h1 : PreservesLimitsOfShape WalkingCospan F := by
    have : PreservesLimitsOfShape WalkingCospan (Under.forget (CommRingCat.of K)).op :=
      preservesLimitsOfShape_op _ _
    infer_instance
  have h2 : PreservesColimitsOfShape (Discrete WalkingPair) F := by
    have : PreservesColimitsOfShape (Discrete WalkingPair) (Under.forget (CommRingCat.of K)).op :=
      preservesColimitsOfShape_op _ _
    infer_instance
  have h4 : F.ReflectsIsomorphisms := by
    refine ⟨fun g hg => ?_⟩
    have h8 : IsIso (AlgebraicGeometry.Scheme.Spec.map
        ((Under.forget (CommRingCat.of K)).op.map g)) := hg
    have h5 : IsIso ((Under.forget (CommRingCat.of K)).op.map g) :=
      isIso_of_reflects_iso _ AlgebraicGeometry.Scheme.Spec
    have h6 : IsIso ((Under.forget (CommRingCat.of K)).map g.unop) := (isIso_op_iff _).1 h5
    have h7 : IsIso g.unop := isIso_of_reflects_iso _ (Under.forget (CommRingCat.of K))
    exact (isIso_unop_iff g).1 h7
  have h3 : FinitaryExtensive (Under (CommRingCat.of K))ᵒᵖ :=
    finitaryExtensive_of_preserves_and_reflects_isomorphism F
  let e := (commAlgCatEquivUnder (CommRingCat.of K)).op
  exact finitaryExtensive_of_preserves_and_reflects_isomorphism e.functor

/-! ### Base change along a quotient followed by a localization -/

/-- thSz9ZHDK9o-2288 (0:38:08) [prop] Let `C` be a localization of a quotient `A/J`, and `B` an
`A`-algebra. Then `Spec (B ⊗_A C) → Spec B` is injective and the topology of `Spec (B ⊗_A C)` is
induced by that of `Spec B`; moreover `Spec (B ⊗_A C)` is the fibre product of the topological
spaces `Spec B` and `Spec C` over `Spec A`: it is a subspace of the product, and its image is the
set of the pairs with the same image in `Spec A`. -/
@[buffalo "thSz9ZHDK9o-2288"]
theorem prop_2288_ring {A B C : Type u} [CommRing A] [CommRing B] [CommRing C] [Algebra A B]
    [Algebra A C] (J : Ideal A) (S : Submonoid (A ⧸ J)) [Algebra (A ⧸ J) C]
    [IsScalarTower A (A ⧸ J) C] [IsLocalization S C] :
    Topology.IsEmbedding (PrimeSpectrum.comap (algebraMap B (B ⊗[A] C))) ∧
      Topology.IsEmbedding (PrimeSpectrum.tensorProductTo A B C) ∧
      Set.range (PrimeSpectrum.tensorProductTo A B C) =
        {p | p.1.comap (algebraMap A B) = p.2.comap (algebraMap A C)} := by
  have hs : (algebraMap A C).SurjectiveOnStalks := by
    rw [IsScalarTower.algebraMap_eq A (A ⧸ J) C]
    exact (RingHom.surjectiveOnStalks_of_isLocalization S C).comp
      (RingHom.surjectiveOnStalks_of_surjective Ideal.Quotient.mk_surjective)
  have hC : Topology.IsEmbedding (PrimeSpectrum.comap (algebraMap A C)) := by
    rw [IsScalarTower.algebraMap_eq A (A ⧸ J) C, PrimeSpectrum.comap_comp]
    exact (PrimeSpectrum.isClosedEmbedding_comap_of_surjective _ _
      Ideal.Quotient.mk_surjective).isEmbedding.comp
      (PrimeSpectrum.localization_comap_isEmbedding C S)
  have h2 := PrimeSpectrum.isEmbedding_tensorProductTo_of_surjectiveOnStalks A B C hs
  have hsq : ∀ q : PrimeSpectrum (B ⊗[A] C),
      (PrimeSpectrum.tensorProductTo A B C q).1.comap (algebraMap A B) =
        (PrimeSpectrum.tensorProductTo A B C q).2.comap (algebraMap A C) := by
    intro q
    refine PrimeSpectrum.ext (Ideal.ext fun a => ?_)
    change algebraMap A B a ⊗ₜ[A] (1 : C) ∈ q.asIdeal ↔ (1 : B) ⊗ₜ[A] algebraMap A C a ∈ q.asIdeal
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
  refine ⟨⟨?_, ?_⟩, h2, ?_⟩
  · refine ⟨le_antisymm (PrimeSpectrum.continuous_comap _).le_induced ?_⟩
    rw [h2.eq_induced, instTopologicalSpaceProd, induced_inf, induced_compose, induced_compose]
    refine le_inf le_rfl ?_
    rw [hC.eq_induced, induced_compose]
    have : PrimeSpectrum.comap (algebraMap A C) ∘ (Prod.snd ∘ PrimeSpectrum.tensorProductTo A B C) =
        PrimeSpectrum.comap (algebraMap A B) ∘ PrimeSpectrum.comap (algebraMap B (B ⊗[A] C)) :=
      funext fun q => (hsq q).symm
    rw [this, ← induced_compose]
    exact induced_mono (PrimeSpectrum.continuous_comap _).le_induced
  · intro p q h
    refine h2.injective (Prod.ext h (hC.injective ?_))
    rw [← hsq, ← hsq]
    exact congrArg _ h
  · refine Set.ext fun p => ⟨?_, fun h => ?_⟩
    · rintro ⟨q, rfl⟩
      exact hsq q
    · obtain ⟨z, h1, h2⟩ := AlgebraicGeometry.Scheme.Pullback.exists_preimage_pullback
        (f := AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap A B)))
        (g := AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap A C))) p.1 p.2 h
      refine ⟨(AlgebraicGeometry.pullbackSpecIso A B C).hom z, Prod.ext ?_ ?_⟩
      · rw [← AlgebraicGeometry.pullbackSpecIso_hom_fst] at h1
        exact h1
      · rw [← AlgebraicGeometry.pullbackSpecIso_hom_snd] at h2
        exact h2

/-! ### Morphisms with a section -/

section Descent

open Pseudofunctor

variable {C : Type u} [Category.{v} C] (F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v', u'})

/-- Descent along the identity of `S` is effective. -/
theorem isEquivalence_toDescentData_id (S : C) :
    (F.toDescentData (fun _ : Unit => 𝟙 S)).IsEquivalence := by
  let i : (F.map (𝟙 S).op.toLoc).toFunctor ≅ 𝟭 _ := Cat.Hom.toNatIso (F.mapId (.mk (op S)))
  have h1 : (F.map (𝟙 S).op.toLoc).toFunctor.IsEquivalence :=
    Functor.isEquivalence_of_iso i.symm
  have hfaith : (F.toDescentData (fun _ : Unit => 𝟙 S)).Faithful :=
    ⟨fun {M N g h} hgh => (F.map (𝟙 S).op.toLoc).toFunctor.map_injective
      (congrArg (fun φ => DescentData.Hom.hom φ ()) hgh)⟩
  have hfull : (F.toDescentData (fun _ : Unit => 𝟙 S)).Full :=
    ⟨fun {M N} φ => ⟨(F.map (𝟙 S).op.toLoc).toFunctor.preimage (φ.hom ()),
      DescentData.hom_ext fun _ => (F.map (𝟙 S).op.toLoc).toFunctor.map_preimage _⟩⟩
  have hsurj : (F.toDescentData (fun _ : Unit => 𝟙 S)).EssSurj := by
    refine ⟨fun D => ⟨D.obj (), ⟨DescentData.isoMk (fun _ => i.app (D.obj ())) ?_⟩⟩⟩
    rintro Y q ⟨⟩ ⟨⟩ g h hg hh
    obtain rfl : g = q := by simpa using hg
    obtain rfl : h = g := by simpa using hh
    have hself : D.hom h h h (i₁ := ()) (i₂ := ()) = 𝟙 _ := D.hom_self (i := ()) h h (by simp)
    rw [hself]
    simp [Pseudofunctor.toDescentData, DescentData.ofObj]
  exact ⟨hfaith, hfull, hsurj⟩

/-- thSz9ZHDK9o-5614 (1:33:34) [prop] If `f : X ⟶ S` admits a section, it is a morphism of effective
descent for every fibred category (given as a pseudofunctor `F` to `Cat`): the functor from `F(S)`
to the category of descent data along `f` is an equivalence. -/
@[buffalo "thSz9ZHDK9o-5614"]
theorem prop_5614_effective {X S : C} (f : X ⟶ S) (s : S ⟶ X) (hs : s ≫ f = 𝟙 S) :
    (F.toDescentData (fun _ : Unit => f)).IsEquivalence := by
  have h₁ : Sieve.ofArrows (fun _ : Unit => X) (fun _ => f) = ⊤ := by
    refine Sieve.id_mem_iff_eq_top.1 ?_
    rw [← hs]
    exact Sieve.downward_closed _ (Sieve.ofArrows_mk (fun _ : Unit => X) (fun _ => f) ()) s
  have h₂ : Sieve.ofArrows (fun _ : Unit => S) (fun _ => 𝟙 S) = ⊤ :=
    Sieve.id_mem_iff_eq_top.1 (Sieve.ofArrows_mk _ _ ())
  exact (DescentData.isEquivalence_toDescentData_iff_of_sieve_eq F _ _ (h₁.trans h₂.symm)).2
    (isEquivalence_toDescentData_id F S)

end Descent

end Buffalo.AG.Part03
