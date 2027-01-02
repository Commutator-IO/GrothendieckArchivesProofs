/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import StacksFrontier.AlgebraicGeometry.Descent.EffectiveEpi.QuasicoherentSectionsEqualizer.SquareZeroDescent
public import StacksFrontier.AlgebraicGeometry.Descent.Modules.EffectiveDescent
import Grothendieck.Attr

/-!
# Theorems A and B of the note on quasi-coherent descent, affine case, for modules

The companion article on p:qcoh (`docs/qcoh-descent/article.tex`) proves that pulling back
quasi-coherent sheaves along a universal effective epimorphism of schemes is fully faithful
(Theorem A), and effective when the morphism is quasi-compact (Theorem B, Mesablishvili). Its
Proposition p:affine treats a morphism of affine schemes `Spec B → Spec A`: being a universal
effective epimorphism of affine schemes makes `A → B` pure (Stacks 0EUA), and descent of modules
along a pure ring map is effective (Stacks 08XA). This file assembles these two library results:
a universal effective epimorphism of affine schemes is an effective descent morphism for
modules, which is Theorems A and B for an affine morphism with affine target, in the language of
modules.

## Main results

* `Buffalo.QcohDescentAffine.universallyInjective_of_isUniversalEffectiveEpi`: if `f : U ⟶ X`
  is a universal effective epimorphism of affine schemes (in the sense of the Stacks library,
  `StacksEffectiveEpi.IsUniversalEffectiveEpiFamily` on the one-member family), the ring map
  `Γ(X) → Γ(U)` is universally injective (pure). This is the half « (b) ⇒ (d) » of the note's
  Proposition p:affine; the Stacks library proves it through the square-zero extension and the
  affine line, the argument of Step 3 of Theorem A
  (`tensor_eq_zero_of_universalEffectiveEpiFamily_affine`, namespace
  `AlgebraicGeometry.SectionsEqualizer`).
* `Buffalo.QcohDescentAffine.isEffectiveDescentMorphismForModules_of_isUniversalEffectiveEpi`:
  **Theorems A and B, affine case, for modules**: base extension from `Γ(X)`-modules to descent
  data of `Γ(U)`-modules is an equivalence of categories (fully faithful: Theorem A; essentially
  surjective: Theorem B), by Stacks 08XA
  (`ModuleCat.isEffectiveDescentMorphismForModules_iff_universallyInjective`).

## Not formalised

* The passage from modules to quasi-coherent sheaves on `Spec`, that is, from the descent data
  of modules of the Stacks library to Mathlib's `Pseudofunctor.DescentData` of sheaves of modules
  used in `OpenProblems/BuffaloQcoh.lean` (`QcohDescentFullyFaithfulFor`,
  `QcohDescentEffectiveFor`); and from universal effective epimorphisms of schemes (Mathlib's
  `EffectiveEpiFamily` of the base changes, `IsUniversalEffectiveEpiFamily` there) to those of
  affine schemes in the sense of the Stacks library, the step « (a) ⇒ (b) » of Proposition
  p:affine.
* The non-affine cases: Steps 1 and 5 of Theorem A (Zariski localisation on the target, colimits
  of descent data) and Steps 1–6 of Theorem B (a finite affine cover of the source, gluing of
  descended modules). Mathlib has quasi-coherent sheaves on schemes and the pullback
  pseudofunctor, but not the Zariski-local nature of descent data nor the gluing of
  quasi-coherent sheaves along an open cover in a form these steps can use.

## References

* the note on quasi-coherent descent, `docs/qcoh-descent/article.tex`, Proposition p:affine,
  Theorems t:A and t:B
* Stacks Project, Tags 0EUA, 08XA
-/

@[expose] public section

universe u

open CategoryTheory TensorProduct AlgebraicGeometry

namespace Buffalo.QcohDescentAffine

/-- **Stacks 0EUA, one half, for one morphism.** If `f : U ⟶ X` is a universal effective
epimorphism of affine schemes, the ring map `Γ(X) → Γ(U)` is universally injective: for every
`Γ(X)`-module `Q`, `Γ(X) ⊗ Q → Γ(U) ⊗ Q` is injective. -/
theorem universallyInjective_of_isUniversalEffectiveEpi {X U : AffineScheme.{u}} (f : U ⟶ X)
    (h : StacksEffectiveEpi.IsUniversalEffectiveEpiFamily (fun _ : PUnit.{u + 1} => U)
      (fun _ => f)) :
    letI := f.hom.appTop.hom.toAlgebra
    Algebra.UniversallyInjective Γ(X.obj, ⊤) Γ(U.obj, ⊤) := by
  let _ : Algebra Γ(X.obj, ⊤) Γ(U.obj, ⊤) := f.hom.appTop.hom.toAlgebra
  intro Q _ _
  let : Module Γ(X.obj, ⊤)ᵐᵒᵖ Q :=
    Module.compHom Q (RingEquiv.toOpposite Γ(X.obj, ⊤)).symm.toRingHom
  let : IsCentralScalar Γ(X.obj, ⊤) Q := ⟨by intro r x; rfl⟩
  have hmk : Function.Injective
      (TensorProduct.mk Γ(X.obj, ⊤) Γ(U.obj, ⊤) Q (1 : Γ(U.obj, ⊤))) := by
    rw [injective_iff_map_eq_zero]
    intro m hm
    exact SectionsEqualizer.tensor_eq_zero_of_universalEffectiveEpiFamily_affine X
      (fun _ : PUnit.{u + 1} => U) (fun _ => f) h Q m (fun _ => hm)
  have hfac : (Algebra.linearMap Γ(X.obj, ⊤) Γ(U.obj, ⊤)).rTensor Q =
      TensorProduct.mk Γ(X.obj, ⊤) Γ(U.obj, ⊤) Q 1 ∘ₗ
        (TensorProduct.lid Γ(X.obj, ⊤) Q).toLinearMap := by
    ext q
    simp
  rw [hfac, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap]
  exact hmk.comp (TensorProduct.lid Γ(X.obj, ⊤) Q).injective

/-- **Theorems A and B of the note on quasi-coherent descent, affine case, for modules.** A
universal effective epimorphism of affine schemes `f : U ⟶ X` is an effective descent morphism
for modules: base extension from `Γ(X)`-modules to descent data of `Γ(U)`-modules is an
equivalence of categories (Stacks 08XA, from `universallyInjective_of_isUniversalEffectiveEpi`). -/
theorem isEffectiveDescentMorphismForModules_of_isUniversalEffectiveEpi {X U : AffineScheme.{u}}
    (f : U ⟶ X)
    (h : StacksEffectiveEpi.IsUniversalEffectiveEpiFamily (fun _ : PUnit.{u + 1} => U)
      (fun _ => f)) :
    letI := f.hom.appTop.hom.toAlgebra
    ModuleCat.IsEffectiveDescentMorphismForModules.{u, u, u} Γ(X.obj, ⊤) Γ(U.obj, ⊤) := by
  let _ : Algebra Γ(X.obj, ⊤) Γ(U.obj, ⊤) := f.hom.appTop.hom.toAlgebra
  exact (ModuleCat.isEffectiveDescentMorphismForModules_iff_universallyInjective _ _).mpr
    (universallyInjective_of_isUniversalEffectiveEpi f h)

end Buffalo.QcohDescentAffine
