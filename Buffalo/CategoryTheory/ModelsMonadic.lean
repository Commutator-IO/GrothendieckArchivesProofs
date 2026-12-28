/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/

module

public import Mathlib.CategoryTheory.Monad.Monadicity
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers
public import Buffalo.CategoryTheory.Birkhoff
public import Buffalo.CategoryTheory.ContinuousModels
public import LeanPool.ManySortedBirkhoff.Monadic
import Grothendieck.Attr

/-!
# Buffalo, topos theory: the models of a theory with finite products are monadic

Let `R` be a small category with finite products, every object of which is a finite product of
objects of a family `b : I → R` of base objects, and let `S` be the category of the models of `R` in
sets. We prove that the functor `S ⥤ Set^I`, `M ↦ (M(b_i))_i`, has a left adjoint and is monadic, by
Beck's theorem (Mathlib). Entry 4gynb9uTEE4-24233 of `docs/buffalo-topos/index.tex`.

The proofs are in lean-pool, project `ManySortedBirkhoff`, to which they were contributed from this
repository; this file keeps the names used here.

## References

* the Buffalo lectures on topos theory (1973), video `4gynb9uTEE4`, 6:43:53
-/

@[expose] public section

universe w v u

open CategoryTheory Limits Opposite Functor

namespace Buffalo.Topos.Envelope

noncomputable section

variable (R : Type u) [SmallCategory R]

/-- The category of the models in sets of the theory `R`. -/
@[reducible] alias ModelCat := LeanPool.ManySortedBirkhoff.ModelCat

/-- The finite discrete categories. -/
@[reducible] alias finShape := LeanPool.ManySortedBirkhoff.finShape

/-- The shape `(Discrete (Fin n))ᵒᵖ` is `Discrete (Fin n)`. -/
@[reducible] alias finShapeEquiv := LeanPool.ManySortedBirkhoff.finShapeEquiv

/-- The equivalence `Hom(R, Set) ≃ Hom(Rᵒᵖᵒᵖ, Set)`. -/
@[reducible] alias opOpFunctors := LeanPool.ManySortedBirkhoff.opOpFunctors

/-- The models of `R` are the functors considered in `Buffalo.CategoryTheory.ContinuousModels`. -/
theorem isModel_eq : (modelProperty (C := Rᵒᵖ) finShape.{u}).inverseImage (opOpFunctors R).functor =
    (IsModel (R := R) : ObjectProperty (R ⥤ Type u)) := by
  ext M
  constructor
  · intro h
    refine ⟨fun n => ?_⟩
    have : PreservesLimitsOfShape (finShape.{u} ⟨n⟩)ᵒᵖ (unopUnop R ⋙ M) := h ⟨n⟩
    have : PreservesLimitsOfShape (Discrete (Fin n)) (unopUnop R ⋙ M) :=
      preservesLimitsOfShape_of_equiv (finShapeEquiv ⟨n⟩) _
    exact preservesLimitsOfShape_of_natIso (F := opOp R ⋙ unopUnop R ⋙ M)
      (NatIso.ofComponents (fun _ => Iso.refl _) (fun f =>
        (Category.comp_id _).trans (Category.id_comp _).symm))
  · intro h n
    have : PreservesFiniteProducts M := h
    have : PreservesLimitsOfShape (finShape n)ᵒᵖ M :=
      preservesLimitsOfShape_of_equiv (finShapeEquiv n).symm _
    exact comp_preservesLimitsOfShape (unopUnop R) M

/-- The category of models is reflective in the category of functors `R ⥤ Set`. -/
alias isRightAdjoint_ι_isModel := LeanPool.ManySortedBirkhoff.isRightAdjoint_ι_isModel

section Monadic

variable {R} {I : Type u} (b : I → R)

/-- The functor `S ⥤ Set^I`, `M ↦ (M(b_i))_i`. -/
@[reducible] alias baseValues := LeanPool.ManySortedBirkhoff.baseValues

/-- Every object of `R` is a finite product of objects `b i`. -/
abbrev IsBase : Prop := LeanPool.ManySortedBirkhoff.IsBase b

variable {b}

alias baseValues_reflectsIsomorphisms := LeanPool.ManySortedBirkhoff.baseValues_reflectsIsomorphisms

section Split

variable (hb : IsBase b) {M N : R ⥤ Type u} (hM : IsModel M) (hN : IsModel N) (f g : M ⟶ N)
  (Z : I → Type u) (e : ∀ i, N.obj (b i) → Z i) (s : ∀ i, Z i → N.obj (b i))
  (t : ∀ i, N.obj (b i) → M.obj (b i))
  (hfg : ∀ i x, e i (f.app _ x) = e i (g.app _ x))
  (hg : ∀ i y, g.app _ (t i y) = y) (hf : ∀ i y, f.app _ (t i y) = s i (e i y))

include hb hM hN hfg hg hf in
/-- The splittings at the base objects define, for every object `r`, a map `T : N(r) → M(r)` such
that `g T = 1` and `f T f = f T g`. -/
theorem exists_splitting (r : R) : ∃ T : N.obj r → M.obj r, (∀ y, g.app r (T y) = y) ∧
    ∀ x, f.app r (T (f.app r x)) = f.app r (T (g.app r x)) :=
  LeanPool.ManySortedBirkhoff.exists_splitting hb hM hN f g Z e s t hfg hg hf r

include hb hM hN hfg hg hf in
/-- The coequalizer, computed argumentwise, is a model. -/
theorem isModel_coequalizer [HasFiniteProducts R] {Q : R ⥤ Type u} (π : N ⟶ Q)
    (w : f ≫ π = g ≫ π) (hQ : IsColimit (Cofork.ofπ π w)) : IsModel Q :=
  LeanPool.ManySortedBirkhoff.isModel_coequalizer hb hM hN f g Z e s t hfg hg hf π w hQ

end Split

/-- 4gynb9uTEE4-24233 (6:43:53) [prop] Let `S` be the category of the models in sets of a small
category `R` with finite products, every object of which is a finite product of base objects `b_i`,
`i ∈ I`. The functor `S ⥤ Set^I`, `M ↦ (M(b_i))`, that is, `X ↦ (Hom(i, X))_i`, has a left adjoint
and is monadic. -/
@[buffalo "4gynb9uTEE4-24233"]
theorem baseValues_monadic [HasFiniteProducts R] (hb : IsBase b) :
    (baseValues b).IsRightAdjoint ∧ Nonempty (MonadicRightAdjoint (baseValues b)) :=
  LeanPool.ManySortedBirkhoff.baseValues_monadic hb

end Monadic

end

end Buffalo.Topos.Envelope
