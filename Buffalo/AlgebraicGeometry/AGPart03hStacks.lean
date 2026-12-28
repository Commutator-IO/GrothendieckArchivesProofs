/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.AlgebraicGeometry.AGPart04a
public import StacksFrontier.AlgebraicGeometry.Descent.Modules.FaithfullyFlatEffective
public import StacksFrontier.RingTheory.Localization.Glueing.Modules
import Grothendieck.Attr

/-!
# Buffalo, algebraic geometry, parts 03 and 04: effective descent of modules

A faithfully flat homomorphism `A → A'` is of effective descent for modules: the category of
`A`-modules is equivalent to the category of `A'`-modules with a descent datum relative to `A`.
Special case of the completion of a noetherian local ring. Gluing of modules on a finite covering
by basic open subsets.

The descent data are those of the `StacksFrontier` library (`ModuleCat.DescentData`, tag 08WY): an
`A'`-module `M'` with an isomorphism `M' ⊗_A A' ≃ A' ⊗_A M'` of `A' ⊗_A A'`-modules satisfying the
cocycle condition over `A' ⊗_A A' ⊗_A A'`.

## References

* the Buffalo lectures on algebraic geometry (1973), 13 June 1973, video `thSz9ZHDK9o`, 1:25:03,
  1:34:40 and 2:23:44 (`docs/buffalo-ag/index.tex`)
* [Stacks Project](https://stacks.math.columbia.edu), tags 00EQ, 08WY and 023N
-/

@[expose] public section

open CategoryTheory TensorProduct IsLocalRing

universe u

namespace Buffalo.AG.Part03

noncomputable section

section Descent

variable (A A' : Type u) [CommRing A] [CommRing A'] [Algebra A A'] [Module.FaithfullyFlat A A']

/-- The functor `M ↦ M ⊗_A A'` to the modules with a descent datum is an equivalence. -/
theorem isEquivalence_canonicalFunctor :
    (ModuleCat.canonicalFunctor.{u, u, u} A A').IsEquivalence :=
  ModuleCat.isEffectiveDescentMorphismForModules_of_faithfullyFlat.{u, u} A A'

/-- thSz9ZHDK9o-5680 (1:34:40) [prop] If `A → A'` is faithfully flat, `Spec A' → Spec A` is of
effective descent for modules: `M ↦ M ⊗_A A'`, with its canonical descent datum, is an equivalence
of the category of `A`-modules with the category of `A'`-modules with a descent datum. -/
@[buffalo "thSz9ZHDK9o-5680"]
def prop_5680_descentData : ModuleCat.{u} A ≌ ModuleCat.DescentData.{u, u, u} A A' :=
  have := isEquivalence_canonicalFunctor A A'
  (ModuleCat.canonicalFunctor.{u, u, u} A A').asEquivalence

/-- The module with descent datum attached to `M` is `A' ⊗_A M`, and the isomorphism over
`A' ⊗_A A'` is `(a ⊗ m) ⊗ b ↦ a ⊗ (b ⊗ m)`. -/
theorem prop_5680_functor : (prop_5680_descentData A A').functor =
    ModuleCat.canonicalFunctor.{u, u, u} A A' := rfl

/-- Every module with descent datum comes from an `A`-module, and this module is unique up to an
isomorphism, unique if it is required to be compatible with the given identifications. -/
theorem existsUnique_module (D : ModuleCat.DescentData.{u, u, u} A A') :
    (∃ M, Nonempty ((ModuleCat.canonicalFunctor.{u, u, u} A A').obj M ≅ D)) ∧
      ∀ (M M' : ModuleCat.{u} A) (φ : (ModuleCat.canonicalFunctor.{u, u, u} A A').obj M ≅ D)
        (φ' : (ModuleCat.canonicalFunctor.{u, u, u} A A').obj M' ≅ D),
        ∃! e : M ≅ M', (ModuleCat.canonicalFunctor.{u, u, u} A A').mapIso e ≪≫ φ' = φ := by
  let F := ModuleCat.canonicalFunctor.{u, u, u} A A'
  have hF : F.IsEquivalence := isEquivalence_canonicalFunctor A A'
  refine ⟨⟨F.objPreimage D, ⟨F.objObjPreimageIso D⟩⟩, fun M M' φ φ' => ?_⟩
  have key : ∀ e : M ≅ M', F.mapIso e ≪≫ φ' = φ ↔ F.mapIso e = φ ≪≫ φ'.symm := fun e => by
    constructor
    · rintro rfl
      rw [Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl]
    · intro h
      rw [h, Iso.trans_assoc, Iso.symm_self_id, Iso.trans_refl]
  refine ⟨F.preimageIso (φ ≪≫ φ'.symm), (key _).2 (Iso.ext (F.map_preimage _)), fun e he => ?_⟩
  refine Iso.ext (F.map_injective ?_)
  exact (congrArg Iso.hom ((key e).1 he)).trans (F.map_preimage _).symm

end Descent

/-- thSz9ZHDK9o-8624 (2:23:44) [prop] If `A` is local noetherian, `Â` is faithfully flat over
`A`, and an `Â`-module with a descent datum relative to `A → Â` comes from an `A`-module `M`, which
is unique up to a unique isomorphism compatible with the data. -/
@[buffalo "thSz9ZHDK9o-8624"]
theorem prop_8624_descent (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A] :
    Module.FaithfullyFlat A (AdicCompletion (maximalIdeal A) A) ∧
      ∀ D : ModuleCat.DescentData.{u, u, u} A (AdicCompletion (maximalIdeal A) A),
        (∃ M, Nonempty ((ModuleCat.canonicalFunctor.{u, u, u} A _).obj M ≅ D)) ∧
        ∀ (M M' : ModuleCat.{u} A) (φ : (ModuleCat.canonicalFunctor.{u, u, u} A _).obj M ≅ D)
          (φ' : (ModuleCat.canonicalFunctor.{u, u, u} A _).obj M' ≅ D),
          ∃! e : M ≅ M', (ModuleCat.canonicalFunctor.{u, u, u} A _).mapIso e ≪≫ φ' = φ := by
  have := Part04.prop_8624 A
  exact ⟨this, fun D => existsUnique_module A _ D⟩

/-- thSz9ZHDK9o-5103 (1:25:03) [prop] Gluing of modules: given a finite family `f i` of elements
of `A`, modules `M i` over the `A_{f i}` and isomorphisms `ψ i j : (M i)_{f j} ≃ (M j)_{f i}`
satisfying the cocycle condition on the `A_{f i f j f k}` (`ModuleGluingData`), there is an
`A`-module `M` with homomorphisms `p i : M → M i` that identify `M i` with `M_{f i}` and are
compatible with the `ψ i j`. (It is not necessary for this that the `X_{f i}` cover `X`.) -/
@[buffalo "thSz9ZHDK9o-5103"]
theorem prop_5103_gluing {A : Type u} [CommRing A] {ι : Type u} [Finite ι] (f : ι → A)
    (D : ModuleGluingData.{u, u, u} ι f) :
    ∃ (M : Type u) (_ : AddCommGroup M) (_ : Module A M) (p : ∀ i, M →ₗ[A] D.M i),
      (∀ i, IsLocalizedModule (Submonoid.powers (f i)) (p i)) ∧
      ∀ i j m, D.ψ i j (LocalizedModule.mkLinearMap (Submonoid.powers (f j)) (D.M i) (p i m)) =
        LocalizedModule.mkLinearMap (Submonoid.powers (f i)) (D.M j) (p j m) := by
  classical
  have := Fintype.ofFinite ι
  exact ⟨D.gluedModule, inferInstance, inferInstance, D.proj, D.proj_isLocalizedModule,
    fun i j m => D.psi_apply_of_mem_gluedModule m i j⟩

end

end Buffalo.AG.Part03
