/-
Copyright (c) 2026 GrothendieckArchivesProofs contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GrothendieckArchivesProofs contributors
-/
module

public import LeanPool.HomotopyTheoryOfCategories.Localizer
public import LeanPool.HomotopyTheoryOfCategories.Presheaf
public import Mathlib.CategoryTheory.Adjunction.Comma

/-!
# *Pursuing Stacks*, §§ 44, 64, 73: first statements on test categories and basic localizers

Step 2 of issue #412, begun. The statements are those of the published text, A. Grothendieck,
*Pursuing Stacks* (SMF, vol. I, ed. G. Maltsiniotis, 2022; arXiv:2111.01000v2), cited by section
number; they were checked against the arXiv source (the SMF volume was not seen). The inventory
`Literature/PursuingStacks/inventory.md` lists the others. The definitions are lean-pool's
(`LeanPool.HomotopyTheoryOfCategories`): a basic localizer `W` is a class of functors between
small categories satisfying weak saturation, the final-object axiom and the localisation axiom over
a base (`IsBasicLocalizer`), and the test notions are relative to `W`, as in § 65.

* § 44, opening: the implications strict test category ⇒ test category ⇒ weak test category, and
  test category ⇒ local test category (`isTestCategory_of_isStrictTestCategory`,
  `isWeakTestCategory_of_isTestCategory`, `isLocalTestCategory_of_isTestCategory`). That they are
  strict implications is not formalised.
* § 64, the proposition after L d): a `W`-aspheric small category `C` is `W`-aspheric over the
  final object, i.e. every projection `C × X → X` is in `W` (`mem_snd_of_isAspherical`); with the
  final-object axiom this gives the homotopy axiom L 2) in the form « `T × X → X` is in `W` when `T`
  has a final object », which § 64 derives from L 1), L 3), L 4) (`mem_snd_of_hasTerminal`).
* § 73, the proposition on adjoint pairs: a functor with a right adjoint is `W`-aspheric
  (`isAsphericalFunctor_of_isLeftAdjoint`); lean-pool's `mem_of_isLeftAdjoint` gives that it is in
  `W`, which is weaker.

The proof of § 64 is ours: the slice of `C × X → X` over `x` maps to `C` by a functor with a right
adjoint `c ↦ ((c, x), 𝟙 x)`, so the slice is aspheric and the projection is aspheric.

## Not formalised

The equivalent forms of weak, local and strict test categories (§ 44 a–c, § 65 B–D), test
functors (§ 44 d, § 65 E–F), §§ 46–47, and everything that needs homotopy intervals in `Â` or the
Lawvere object.

## References

* A. Grothendieck, *Pursuing Stacks*, §§ 44, 64, 65, 73 (arXiv:2111.01000v2)
* G. Maltsiniotis, *La théorie de l'homotopie de Grothendieck*, Astérisque 301 (2005)
* D.-C. Cisinski, « Le localisateur fondamental minimal », Cahiers Top. Géom. Diff. Catég. 45 (2004)
-/

@[expose] public section

namespace Literature.PursuingStacks

open CategoryTheory CategoryTheory.Limits LeanPool.HomotopyTheoryOfCategories

universe u

section Trilogy

variable {A : Type u} [SmallCategory A] {W : MorphismProperty Cat.{u, u}}

/-- *Pursuing Stacks*, § 44: a strict test category is a test category. -/
theorem isTestCategory_of_isStrictTestCategory (h : IsStrictTestCategory A W) :
    IsTestCategory A W :=
  h.1

/-- *Pursuing Stacks*, § 44: a test category is a weak test category. -/
theorem isWeakTestCategory_of_isTestCategory (h : IsTestCategory A W) :
    IsWeakTestCategory A W :=
  h.1

/-- *Pursuing Stacks*, § 44 b: a test category is a local test category. -/
theorem isLocalTestCategory_of_isTestCategory (h : IsTestCategory A W) :
    IsLocalTestCategory A W :=
  h.2

end Trilogy

section LeftAdjoint

variable {W : MorphismProperty Cat.{u, u}}

/-- *Pursuing Stacks*, § 73: a functor between small categories that has a right adjoint is
`W`-aspheric for every basic localizer `W` (each slice `A/b` has the final object given by the
counit at `b`). -/
theorem isAsphericalFunctor_of_isLeftAdjoint (hW : IsBasicLocalizer W) {A B : Type u}
    [SmallCategory A] [SmallCategory B] (F : A ⥤ B) [F.IsLeftAdjoint] :
    IsAsphericalFunctor W F := fun b ↦
  have := isLeftAdjoint_iff_hasTerminal_costructuredArrow (F := F) |>.1 inferInstance b
  hW.aspherical_of_hasTerminal _

end LeftAdjoint

section Product

variable (C X : Type u) [SmallCategory C] [SmallCategory X] (x : X)

/-- The functor from the slice of `C × X → X` over `x` to `C`: `((c, y), y ⟶ x) ↦ c`. -/
def sliceFst : CostructuredArrow (CategoryTheory.Prod.snd C X) x ⥤ C :=
  CostructuredArrow.proj _ _ ⋙ CategoryTheory.Prod.fst C X

/-- Its right adjoint: `c ↦ ((c, x), 𝟙 x)`. -/
def sliceIncl : C ⥤ CostructuredArrow (CategoryTheory.Prod.snd C X) x where
  obj c := CostructuredArrow.mk (Y := (c, x)) (𝟙 x)
  map g := CostructuredArrow.homMk (Prod.mkHom g (𝟙 x))

/-- `sliceFst ⊣ sliceIncl`: a map `((c, y), f) ⟶ ((c', x), 𝟙 x)` is a map `c ⟶ c'` together
with `f`. -/
def sliceAdj : sliceFst C X x ⊣ sliceIncl C X x :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun Y c ↦
        { toFun := fun g ↦ CostructuredArrow.homMk (Prod.mkHom g Y.hom) (Category.comp_id _)
          invFun := fun φ ↦ φ.left.1
          left_inv := fun _ ↦ rfl
          right_inv := fun φ ↦ by
            ext
            · rfl
            · exact ((Category.comp_id _).symm.trans φ.w).symm }
      homEquiv_naturality_right := fun _ _ ↦
        CostructuredArrow.hom_ext _ _ (Prod.hom_ext rfl (Category.comp_id _).symm) }

variable {W : MorphismProperty Cat.{u, u}}

/-- *Pursuing Stacks*, § 64, the proposition after L d): for a basic localizer `W`, a
`W`-aspheric small category `C` is `W`-aspheric over the final object: the projection
`C × X → X` is in `W` for every small category `X`. -/
theorem mem_snd_of_isAspherical (hW : IsBasicLocalizer W) (hC : IsAspherical W C) :
    W (CategoryTheory.Prod.snd C X).toCatHom := by
  refine mem_of_isAsphericalFunctor hW _ fun x ↦ ?_
  have := (sliceAdj C X x).isLeftAdjoint
  have e : (sliceFst C X x).toCatHom ≫ (Functor.star C).toCatHom =
      (Functor.star (CostructuredArrow (CategoryTheory.Prod.snd C X) x)).toCatHom :=
    congrArg Functor.toCatHom (Functor.punit_ext' _ _)
  change W (Functor.star (CostructuredArrow (CategoryTheory.Prod.snd C X) x)).toCatHom
  rw [← e]
  exact hW.comp_mem _ _ (mem_of_isLeftAdjoint hW _) hC

/-- *Pursuing Stacks*, § 64: the homotopy axiom L 2) follows from L 1), L 3), L 4). Here `T` is
any small category with a final object, `Δ₁` in the text. -/
theorem mem_snd_of_hasTerminal (hW : IsBasicLocalizer W) (T : Type u) [SmallCategory T]
    [HasTerminal T] : W (CategoryTheory.Prod.snd T X).toCatHom :=
  mem_snd_of_isAspherical T X hW (hW.aspherical_of_hasTerminal T)

end Product

end Literature.PursuingStacks
