/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import StacksFrontier.AlgebraicGeometry.Spaces.FibreSectionsAlgebraicEtale
public import StacksFrontier.AlgebraicGeometry.Spaces.FiniteLocallyFreeRepresentableChart
import Grothendieck.Attr

/-!
# Folder 91, pages 53, 55–58: the Weil restriction along a finite locally free morphism

Finding `91-weil-restriction-finite-etale-criterion`. For `t : T → U` finite locally free and a
`T`-scheme `T'`, the pages use the Weil restriction `Res_{T/U}(T')` as an object over `U`, and,
for `T'` étale over `T`, as an étale one. This file proves both, on the big fppf site of a base
scheme `S`, from Stacks tags 05YF and 05XR, and the étaleness of `Res_{T/U}(T'') → Res_{T/U}(T')`
for `T'' → T'` étale over `T` (Stacks tag 05YD), the étale half of condition (ii) of p. 53.

## Main results

* `isFiniteLocallyFree_schemeSpaceMap`: a morphism of the site that is finite, flat and locally
  of finite presentation on underlying schemes is finite locally free as a morphism of algebraic
  spaces (Stacks tags 02KB, 03ZU).
* `isAlgebraicSpace_weilRestriction`: for `t : T → U` finite locally free and any
  `x : T' → T`, `Res_{T/U}(T')` is an algebraic space over `S` (Stacks tag 05YF).
* `isAlgebraicSpace_isEtale_weilRestriction` (main theorem): if moreover `x` is étale,
  `Res_{T/U}(T')` is an algebraic space and its projection to `U` is étale (Stacks tag 05XR).
* `isEtale_weilRestrictionMap`: for `g : T'' → T'` étale over `T`, the morphism
  `Res_{T/U}(T'') → Res_{T/U}(T')` is representable by algebraic spaces and étale
  (Stacks tag 05YD).

## Hypotheses

* `T`, `T'`, `U` are objects of the big fppf site over `S`: schemes over `S` below the site's
  size bound. The restriction of scalars is the functor of pairs `(a, b)`, `a : V → U` and
  `b : V ×_U T → T'` over `T` (`Space.restrictionOfScalars`, Stacks tag 05YA); this is the
  functor of points `V ↦ Hom_T(V ×_U T, T')` of `OpenProblems.Findings.Folder91`, read on the
  site rather than on all schemes over `U`.
* Nothing else: no separatedness, no hypothesis on `ν`.

## Not formalised

* Finiteness of `Res_{T/U}(T')` for `T'` finite étale when `ν` is locally constant, that it is
  then a scheme, and the equivalences (i)–(iv) of p. 53
  (`OpenProblems.Findings.Folder91.WeilRestrictionFiniteEtaleTFAE`): the Stacks library gives
  algebraicity and étaleness only, not finiteness or representability by a scheme.
* The relative `π₀` of pp. 55–58 (`OpenProblems.Findings.Folder91.RelativeConnectedComponents`).

## References

* A. Grothendieck, folder 91, pp. 53, 55–58 (finding `91-weil-restriction-finite-etale-criterion`)
* Stacks Project, tags 05YF, 05XR, 05YD, 05YA, 03ZU, 02KB
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace Grothendieck.Folder91

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- A morphism `t` of the big fppf site over `S` that is finite, flat and locally of finite
presentation on underlying schemes is finite locally free as a morphism of algebraic spaces
(Stacks tags 02KB, 03ZU). -/
theorem isFiniteLocallyFree_schemeSpaceMap {T U : BigFppfOver B S hS} (t : T ⟶ U)
    [IsFinite ((BigFppfOver.toScheme B S hS).map t)]
    [Flat ((BigFppfOver.toScheme B S hS).map t)]
    [LocallyOfFinitePresentation ((BigFppfOver.toScheme B S hS).map t)] :
    Space.IsFiniteLocallyFree B S hS (schemeSpaceMap t) := by
  have ht : Stacks.Morphisms.IsFiniteLocallyFree ((BigFppfOver.toScheme B S hS).map t) :=
    (Stacks.Morphisms.isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation _).2
      ⟨inferInstance, inferInstance, inferInstance⟩
  have h := (Space.presheaf_yoneda_map_iff B S hS
    Stacks.Morphisms.isFiniteLocallyFree_isStableUnderBaseChange t).2 ht
  exact (Space.presheaf_iff_isFiniteLocallyFree B S hS (schemeSpaceMap t) h.rep).1 h

/-- Reading morphisms of the site as morphisms of algebraic spaces respects composition. -/
theorem schemeSpaceMap_comp_schemeSpaceMap {T'' T' T : BigFppfOver B S hS} (g : T'' ⟶ T')
    (x : T' ⟶ T) : schemeSpaceMap g ≫ schemeSpaceMap x = schemeSpaceMap (g ≫ x) :=
  ObjectProperty.hom_ext _ (yoneda.map_comp g x).symm

/-- `91-weil-restriction-finite-etale-criterion` (folder 91, p. 53), representability. For
`t : T → U` finite locally free and any `x : T' → T` in the big fppf site over `S`, the Weil
restriction `Res_{T/U}(T')` is an algebraic space over `S` (Stacks tag 05YF). Proved, with no
hypothesis beyond the page's. -/
@[montpellier "91, 53"]
theorem isAlgebraicSpace_weilRestriction {T' T U : BigFppfOver B S hS} (x : T' ⟶ T)
    (t : T ⟶ U) [IsFinite ((BigFppfOver.toScheme B S hS).map t)]
    [Flat ((BigFppfOver.toScheme B S hS).map t)]
    [LocallyOfFinitePresentation ((BigFppfOver.toScheme B S hS).map t)] :
    IsAlgebraicSpace B S hS
      (Space.restrictionOfScalars B S hS (schemeSpaceMap x) (schemeSpaceMap t)).presheaf :=
  Space.isAlgebraicSpace_restrictionOfScalars_of_isFiniteLocallyFree_source B S hS _ _
    (isFiniteLocallyFree_schemeSpaceMap B S hS t)

/-- `91-weil-restriction-finite-etale-criterion` (folder 91, p. 53), étaleness. For
`t : T → U` finite locally free and `x : T' → T` étale in the big fppf site over `S`, the Weil
restriction `Res_{T/U}(T')` is an algebraic space over `S` and its projection to `U` is étale
(Stacks tag 05XR). Proved, with no hypothesis beyond the page's; finiteness over `U` is not. -/
@[montpellier "91, 53"]
theorem isAlgebraicSpace_isEtale_weilRestriction {T' T U : BigFppfOver B S hS} (x : T' ⟶ T)
    (t : T ⟶ U) [IsFinite ((BigFppfOver.toScheme B S hS).map t)]
    [Flat ((BigFppfOver.toScheme B S hS).map t)]
    [LocallyOfFinitePresentation ((BigFppfOver.toScheme B S hS).map t)]
    [Etale ((BigFppfOver.toScheme B S hS).map x)] :
    IsAlgebraicSpace B S hS
        (Space.restrictionOfScalars B S hS (schemeSpaceMap x) (schemeSpaceMap t)).presheaf ∧
      Space.IsEtale B S hS
        (Space.restrictionOfScalars B S hS (schemeSpaceMap x) (schemeSpaceMap t)).projection :=
  Space.isAlgebraicSpace_isEtale_restrictionOfScalars_of_isPullback B S hS (schemeSpaceMap t)
    (isFiniteLocallyFree_schemeSpaceMap B S hS t) U (schemeSpace T) (schemeSpace T')
    (schemeSpaceMap t) (schemeSpaceMap x) (𝟙 _) (𝟙 _) (IsPullback.of_id_snd (f := yoneda.map t))
    (Space.isEtale_of_presheaf_etale B S hS
      ((Space.presheaf_yoneda_map_etale_iff B S hS x).2 inferInstance))

/-- `91-weil-restriction-finite-etale-criterion` (folder 91, p. 53), the étale half of
condition (ii). For `t : T → U` finite locally free, `x : T' → T` and `g : T'' → T'` étale in the
big fppf site over `S`, the morphism `Res_{T/U}(T'') → Res_{T/U}(T')` induced by `g` is
representable by algebraic spaces and étale (Stacks tag 05YD). Proved; that it is finite when
`g` is, which (ii) asks, is not. -/
@[montpellier "91, 53"]
theorem isEtale_weilRestrictionMap {T'' T' T U : BigFppfOver B S hS} (g : T'' ⟶ T')
    (x : T' ⟶ T) (t : T ⟶ U) [IsFinite ((BigFppfOver.toScheme B S hS).map t)]
    [Flat ((BigFppfOver.toScheme B S hS).map t)]
    [LocallyOfFinitePresentation ((BigFppfOver.toScheme B S hS).map t)]
    [Etale ((BigFppfOver.toScheme B S hS).map g)] :
    ∃ hrep : Space.IsRepresentableByAlgebraicSpaces B S hS
        (Space.restrictionOfScalarsMap (schemeSpaceMap g)
          (schemeSpaceMap_comp_schemeSpaceMap B S hS g x) (schemeSpaceMap t)).1,
      Space.HasProperty B S hS (fun _ _ f ↦ Space.IsEtale B S hS f.hom)
        (Space.restrictionOfScalarsMap (schemeSpaceMap g)
          (schemeSpaceMap_comp_schemeSpaceMap B S hS g x) (schemeSpaceMap t)).1 hrep := by
  have hg : Space.IsEtale B S hS (schemeSpaceMap g).hom :=
    Space.isEtale_of_presheaf_etale B S hS
      ((Space.presheaf_yoneda_map_etale_iff B S hS g).2 inferInstance)
  have ht := isFiniteLocallyFree_schemeSpaceMap B S hS t
  exact ⟨_, Space.hasProperty_isEtale_restrictionOfScalarsMap_of_isFiniteLocallyFree B S hS _ _ _
    hg ht⟩

end Grothendieck.Folder91
