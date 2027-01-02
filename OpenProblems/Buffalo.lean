/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.CategoryTheory.Category.Cat.Colimit
public import Mathlib.CategoryTheory.Presentable.LocallyPresentable
public import Mathlib.CategoryTheory.Sites.Limits
public import Mathlib.CategoryTheory.Sites.Types
public import Mathlib.RingTheory.TensorProduct.Maps
public import StacksFrontier.CategoryTheory.Sites.Topos.MorphismOfTopoi
public import Buffalo.AlgebraicGeometry.GroupSchemeApproximation
public import Buffalo.CategoryTheory.ExactnessSequents
public import Buffalo.CategoryTheory.RelativeLimits
public import Buffalo.CategoryTheory.SemigroupObjects
public import Mathlib.Topology.NoetherianSpace
import Grothendieck.Attr

/-!
# The questions of the Buffalo lectures (1973), stated as propositions

The source is the note on the open problems of the Buffalo lectures
(`docs/buffalo-open/article.tex` in the edition's repository): thirteen `problem` environments and
its section « Effectivity ». Each question that the libraries can express is a `def … : Prop`,
and a `def` asserts nothing; the only theorems here relate the readings of problem three to one
another. Each docstring gives the question in our
words, its label, its source (YouTube video id and time), its status as the note gives it, and the
choices made in writing it down. Most of these questions are settled, several against the
lecturer's expectation; the `Prop` then states *his* expectation, and the docstring says that it
is false and why. The arguments of the note marked as the edition's own have not been checked by
a specialist.

## Main definitions

* `PresheafToposConjecture` (p:presheaf): false; refuted in Lean (`not_presheafToposConjecture`,
  `Buffalo/CategoryTheory/PresheafTopos.lean`).
* `PushforwardWithRightAdjointIsEquivalence` (p:fshriek): false; refuted in Lean
  (`not_pushforwardWithRightAdjointIsEquivalence`).
* `AlgebraicTheoriesAreRepresentable` (p:representable): false (yes for small `R` and small `D`,
  under (H), `Buffalo/CategoryTheory/PresentedAlgebraic.lean`); refuted in Lean
  (`algebraicTheoriesAreRepresentable_false`, `Buffalo/CategoryTheory/SetNotAlgebraic.lean`).
* `EnvelopeLocalisationSmallClasses` (p:envelope): the answer of the literature for small classes.
* `ProblemThree` (p:three, under hypothesis (H), as on the board): refuted by the note only
  where (H) holds, which for all small limits is not known; `ProblemThreeFiniteLimitsColimits`,
  its case of finite limits with all small colimits: false without (H), hence equivalent to the
  failure of (H) for this class (`Literature/CategoryTheory/Alderliefste2612_04454SetNotAlgebraic`).
* `ProblemThreeUnconditional` (p:three with (H) dropped), `ProblemThreeUnconditionalLimits` (its
  case of all small limits): false by the companion article; refuted in Lean
  (`problemThreeUnconditional_false`, `problemThreeUnconditionalLimits_false`,
  `Buffalo/CategoryTheory/SetNotAlgebraic.lean`), from `SetIsNotAlgebraic`, proved there.
* `ColimitOfSmallAccessibleIsAccessible` (p:colim): a special case (strict colimits of small
  categories); false; refuted in Lean in universe `0`
  (`not_colimitOfSmallAccessibleIsAccessible`).
* `ReflectiveLimitClosedIsAccessible` (p:reflective): open in ZFC as far as the note knows.
* `AccessibleSelfDualIsPoint` (p:dual): false; refuted in Lean (`not_accessibleSelfDualIsPoint`).
* `ExactnessPropertiesAreFactorisationConditions` (p:exactness, first question): false as
  literally read, over all properties invariant under equivalence (the trivial category); the
  definitions are in `Buffalo/CategoryTheory/ExactnessSequents.lean`; refuted in Lean
  (`not_exactnessPropertiesAreFactorisationConditions`).
* `ImmersionDescendsFpqc` (p:immersion, first question): false.
* p:qcoh is stated in `OpenProblems/BuffaloQcoh.lean`: `QcohDescentEffective` (first question:
  open in ZFC; false under the continuum hypothesis, by the note's own argument),
  `QcohDescentFullyFaithful` (second question: true, by the note's own argument) and
  `QcohDescentEffectiveOfQuasiCompact` (quasi-compact case: true, Mesablishvili). It is a separate
  module because the imports it needs (sheaves of modules on schemes) slow the instance search of
  `PresheafToposConjecture` beyond the default limit.
* `PerrinExtension`, `PerrinApproximation` (p:perrin, « the main conjecture »): true (Perrin
  1976), not proved here; the definitions are in
  `Buffalo/AlgebraicGeometry/GroupSchemeApproximation.lean`.
* `FiniteEquivalenceRelationsEffective` (§ Effectivity): false (Venken 1971); refuted in Lean
  (`Grothendieck.EffectiveVenken.not_finiteEquivalenceRelationsEffective`,
  `Grothendieck/AlgebraicGeometry/EffectiveVenkenQuestion.lean`), and again, on an algebra of
  dimension 12, by `Grothendieck.EffectiveNagata12.not_finiteEquivalenceRelationsEffective`.

The second questions of the problems, and the smaller questions answered in the note:

* `SemigroupsAreMonoidsIsFactorisationProperty` (p:exactness, second question): true as read
  here; proved (`semigroupsAreMonoidsIsFactorisationProperty`,
  `Buffalo/CategoryTheory/SemigroupFactorisation.lean`).
* `ProblemThreeOnlyAxioms` (p:three, second question): open as far as the note found, positive
  in the locally presentable case.
* `SubschemeDescentExact` (p:immersion, second question): false.
* `NoetherianSpectrumOfPrimeACC`, `SchemeHasClosedPoint`, `LocalOfUniqueClosedPoint` (side
  questions of the algebraic geometry course): false, false, false.

## Status in Lean

Each proposition is settled in Lean, or open in Lean for the reason given:

* proved: `SemigroupsAreMonoidsIsFactorisationProperty`, `SetIsNotAlgebraic` (which is not a
  question of the lectures; `setIsNotAlgebraic`, `Buffalo/CategoryTheory/SetNotAlgebraic.lean`);
* refuted: `PresheafToposConjecture`, `PushforwardWithRightAdjointIsEquivalence`,
  `AccessibleSelfDualIsPoint`,
  `ExactnessPropertiesAreFactorisationConditions`, `ColimitOfSmallAccessibleIsAccessible` (in
  universe `0`), `FiniteEquivalenceRelationsEffective`, and, by `setIsNotAlgebraic`,
  `AlgebraicTheoriesAreRepresentable`, `ProblemThreeUnconditional` and
  `ProblemThreeUnconditionalLimits` (the last two in universe `0`);
* false, open in Lean: `ImmersionDescendsFpqc` and `SubschemeDescentExact` (need the scheme
  `Spec ∏_p ℤ_(p)`, the identification `∏_q ℤ_(q)/p ≅ 𝔽_p` and fpqc descent of morphisms),
  `NoetherianSpectrumOfPrimeACC` (an infinite product of fields; the comparison of its spectrum
  with the Stone–Čech compactification is not written), `SchemeHasClosedPoint` and
  `LocalOfUniqueClosedPoint` (need a scheme without closed point, Stacks 01IY, not in Mathlib);
* true, open in Lean: `EnvelopeLocalisationSmallClasses` (Kelly's transfinite constructions and
  two-dimensional monad theory), `PerrinExtension`, `PerrinApproximation` (no quotients of group
  schemes in Mathlib), and in `BuffaloQcoh.lean`
  `QcohDescentFullyFaithful` and `QcohDescentEffectiveOfQuasiCompact` (their affine cases in
  module form are proved; see that file);
* open, and open in Lean: `ProblemThree` (whether (H) holds for all small limits),
  `ProblemThreeFiniteLimitsColimits`, `ProblemThreeOnlyAxioms`,
  `ReflectiveLimitClosedIsAccessible` (open in ZFC as far as the note found), and
  `QcohDescentEffective` (announced false in ZFC, not refereed).

## Not formalised

* p:classifying (classifying topoi of algebraic structures): a programme, not a question, so no
  `Prop` here. Its first two points are theorems for geometric theories, proved in
  `Buffalo/CategoryTheory/ClassifyingTopoi.lean` from lean-pool's classifying-topoi library:
  every geometric theory has a classifying topos with a universal model
  (`exists_classifyingTopos`), and added axioms correspond to subtopoi
  (`exists_topology_of_quotient`, `exists_quotient_of_topology`). The third point, on the
  homotopy type of the classifying topos, cannot be stated: neither Mathlib nor lean-pool defines
  the homotopy type of a topos, so Moerdijk's theorem (the presheaf topos on a small category `C`
  has the weak homotopy type of `|N C|`) is out of reach. lean-pool has the topos side for groups
  (the presheaf topos on `SingleObj G` classifies `G`-torsors,
  `LeanPool.ClassifyingTopoi.isClassifyingSite_genericTorsor`); Mathlib has the space side.
  `Buffalo/CategoryTheory/ClassifyingSpaceNerve.lean` defines `classifyingSpace C = |N C|` and
  records that the homotopy category of `N C` is `C` (`homotopyCategory_nerve`,
  `homotopyCategory_nerve_singleObj`: « `π₁ (B G) = G` » combinatorially).
* p:exactness, the rest: the question is for « exactness properties », which is not a formal
  notion. `ExactnessPropertiesAreFactorisationConditions` reads it over all properties invariant
  under equivalence, and `Buffalo/CategoryTheory/ExactnessSequents.lean` refutes that reading
  (`not_forall_isFactorisationProperty`: every factorisation condition holds in the trivial
  category). The property-by-property question is `IsFactorisationProperty P`; it is proved for
  « has a terminal object » (`terminalSequent_holds_iff`). Regularity (Jacqmin and Janelidze,
  Example 1.11) is not written.
  The second question is answered, not stated: « every semigroup object is a
  monoid » holds only in the trivial category. `Buffalo/CategoryTheory/SemigroupObjects.lean`
  proves it for a category with a terminal object and binary products
  (`everySemigroupIsMonoid_iff`: every object is terminal;
  `nonempty_equivalence_punit_of_everySemigroupIsMonoid`: the category is equivalent to the
  point), and with units on one side only (`everySemigroupHasLeftUnit_iff`,
  `everySemigroupHasRightUnit_iff`): a left unit for `pr₁` on each object suffices, and the
  uniqueness of units is never used.
* p:representable, p:envelope, p:three: the 2-category `Cat_D` of categories with `D`-limits and
  `D`-colimits, the free constructions in it (envelopes, localisations, equalisations, adjunction
  of arrows, 2-colimits), hypothesis (H), and the notions « basic », « algebraic » and condition
  (G) are not in Mathlib; they are defined in `Buffalo/CategoryTheory/RelativeLimits.lean`, by
  their 2-universal properties, and the three problems are stated with them below. That `Set` is
  not algebraic for all small limits is proved in `Buffalo/CategoryTheory/SetNotAlgebraic.lean`.
  The existence results behind p:envelope (Kelly; Blackwell, Kelly and Power), for small `D`, are
  not formalised. For `D` all small limits, the constructions are proved to exist among the
  categories whose opposite is locally presentable (`Buffalo.RelativeLimits.hasRules_limits`,
  `Buffalo/CategoryTheory/OppositeAlgebraic.lean`), which are the algebraic ones
  (`Buffalo.RelativeLimits.isDAlgebraic_limits_iff`); this is not (H).
  « Basic implies (G) » is
  proved for every `D` and without (H) (`Buffalo.RelativeLimits.IsDBasic.conditionG`).
* p:three (« problem three »): `Buffalo/CategoryTheory/ProblemThree.lean` proves the concrete
  halves of the counterexample `{2} → Set` for all small limits: every set is in bijection with an
  equaliser of maps between powers of `2` (`equivEqualizer`), the saturation of `{2}` under limits
  is everything at its second stage and misses `Fin 3` at its first (`saturation_two`,
  `not_saturation_one`), condition (G) holds (`conditionG`, restated with the definitions of
  `RelativeLimits.lean` as `Buffalo.RelativeLimits.conditionG_bool`), and `2` is not presentable
  in `Setᵒᵖ` (`not_isCardinalPresentable`, `not_isPresentable`). That `Set` is not
  algebraic (`SetIsNotAlgebraic`) is `setIsNotAlgebraic`, in
  `Buffalo/CategoryTheory/SetNotAlgebraic.lean`, and the refutation, without (H), is complete
  (`problemThreeUnconditionalLimits_false`).
* p:perrin: Mathlib has group objects in `Over (Spec k)` but no quotients of group schemes; the
  extension is therefore stated through the quotient map and its kernel (a fibre product), and
  the limit as a limit of the underlying schemes. Only the trivial case of a group of finite type
  is proved (`GroupScheme.isAffineExtension_id`).
* p:qcoh (descent of quasi-coherent sheaves along universal effective epimorphisms of schemes):
  stated in `OpenProblems/BuffaloQcoh.lean` with Mathlib's `Pseudofunctor.DescentData`
  (`QcohDescentEffective` and its two companions); the vocabulary is in
  `Buffalo/AlgebraicGeometry/QcohDescentData.lean`. Mathlib has no sub-pseudofunctor of
  quasi-coherent sheaves (stability of quasi-coherence under pullback is missing) and no universal
  effective epimorphisms; both are worked around there.
  The open part is effectivity along a universal effective epimorphism that is not
  quasi-compact, in ZFC alone. `Buffalo/AlgebraicGeometry/QcohDescent.lean` proves the affine core
  of full faithfulness: if `N → B ⊗_A N ⇉ B ⊗_A B ⊗_A N` is an equaliser, base change on
  homomorphisms into `N` is bijective (`descend_bijective`), with the converse for `M = A`
  (`isEqualizer_iff_bijective`) and the equivalence of the condition for all modules with purity
  (`equalizerCondition_iff_isPure`).
* The second question of p:immersion (exactness of descent of subschemes without
  retrocompactness) is stated loosely in the lecture; the same counterexample answers it, and
  it is not written separately.

## References

* the Buffalo lectures (1973)
* the note on the open problems of the Buffalo lectures (`docs/buffalo-open/article.tex`)
* Venken (1971); Perrin (1976)
* Kelly (1982), Blackwell, Kelly and Power (1989): envelopes and localisations in `Cat_D`
-/

@[expose] public section


open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct

universe v u

namespace OpenProblems.Buffalo

/-! ## Topoi -/

section Topoi

variable (E : Type u) [Category.{v} E]

/-- Condition (A) of the note on p:presheaf: an arbitrary (small) product of epimorphisms is an
epimorphism. -/
def ProductsOfEpisAreEpi [HasLimitsOfSize.{v, v} E] : Prop :=
  ∀ (ι : Type v) (X Y : ι → E) (f : ∀ i, X i ⟶ Y i), (∀ i, Epi (f i)) → Epi (Limits.Pi.map f)

/-- Condition (B) of the note on p:presheaf: arbitrary (small) products distribute over arbitrary
sums, that is, the canonical map `∐_{s ∈ ∏ᵢ Iᵢ} ∏ᵢ X i (s i) ⟶ ∏ᵢ ∐_{j ∈ Iᵢ} X i j` is an
isomorphism. -/
def ProductsDistributeOverCoproducts [HasLimitsOfSize.{v, v} E] [HasColimitsOfSize.{v, v} E] :
    Prop :=
  ∀ (ι : Type v) (I : ι → Type v) (X : ∀ i, I i → E),
    IsIso (Sigma.desc fun s : (∀ i, I i) =>
      (Limits.Pi.map fun i => Sigma.ι (X i) (s i) : ∏ᶜ (fun i => X i (s i)) ⟶ ∏ᶜ fun i => ∐ X i))

end Topoi

/-- **p:presheaf** (topos course, video `PqCQM3Pcl6Q`, 1:24:13–1:28:00 and 7:31:49–7:33:15).
Grothendieck suspected that the presheaf topoi are characterised by two infinitary exactness
properties of `Set`: products of epimorphisms epimorphic, products distributive over sums. The
two are the conditions he means, not examples; at 7:31:49 he calls the topoi with both his
« essential topoi » (his own name, not the essential geometric morphisms of later usage) and
conjectures that they are the presheaf topoi, « at least when they have generators ». Stated here
for the Grothendieck topoi `Sheaf J (Type u)` on a small site: if they satisfy (A)
`ProductsOfEpisAreEpi` and (B) `ProductsDistributeOverCoproducts`, they are equivalent to
presheaves on a small category.

Status: false, by the note's own argument; refuted in Lean (`not_presheafToposConjecture`), with
the sheaves on the ordered set `ℚ` where the `b < a` cover `a`. In the note, the sheaves on `[0,1)`
for the topology of the intervals `[0,a)` satisfy (A) and (B), since that frame is a complete
chain, but have no nonzero projective object. What (A) and (B) together characterise is not
settled by the note: Lucyshyn-Wright (1.5.5) shows that the totally distributive topoi of
Rosebrugh and Wood with a small dense generator are exactly the essential subtopoi of presheaf
topoi, but that (A) and (B) amount to total distributivity is neither in the lecture nor proved.

Choice: the exactness properties « of `Set` » are read as exactly (A) and (B), the two the
lecture names; universes are those of the site (`C : Type u`, sheaves of `Type u`). The reading is
argued from the lecture: at 1:24:13–1:28:00 he names these two properties as the ones that
together characterise the presheaf topoi and imply the other exactness properties of `Set`, and at
7:31:49 he defines his « essential topoi » by these two and conjectures that they are the presheaf
topoi. A wider reading, over every infinitary exactness property of `Set`, has no formal content,
« exactness property » not being a formal notion (see p:exactness and
`ExactnessPropertiesAreFactorisationConditions`); read over all properties of `Set` invariant
under equivalence, it would make the answer trivially yes (a topos with every property of `Set`
is equivalent to `Set`, a presheaf topos), which is not his question. -/
@[buffalo "PqCQM3Pcl6Q-5182"]
def PresheafToposConjecture : Prop :=
  ∀ (C : Type u) [SmallCategory C] (J : GrothendieckTopology C),
    ProductsOfEpisAreEpi (Sheaf J (Type u)) →
    ProductsDistributeOverCoproducts (Sheaf J (Type u)) →
    ∃ (D : Type u) (_ : SmallCategory D), Nonempty (Sheaf J (Type u) ≌ (Dᵒᵖ ⥤ Type u))

/-- **p:fshriek** (topos course, video `PqCQM3Pcl6Q`, 4:05:50). Grothendieck had « a feeling » that
the direct image `f_*` of a morphism of topoi cannot have a right adjoint `f^!` on sheaves of sets
unless `f` is an equivalence. Stated for morphisms of topoi (`MorphismOfTopoi` of the Stacks
library: an adjunction `f⁻¹ ⊣ f_*` with `f⁻¹` left exact) between sheaf topoi on small sites.

Status: false. For the open point of the Sierpiński space, `j_*` is the diagonal `A ↦ (A → A)`
and has the global-sections functor as right adjoint; more generally the global-sections functor
of presheaves on a category with a terminal object has a right adjoint (local topoi, Johnstone and
Moerdijk 1989). Refuted in Lean on the two-element chain with the topology `⊥`, by the morphism
`Sh → Set → Sh` whose direct image is `F ↦ const F(⊤)`
(`not_pushforwardWithRightAdjointIsEquivalence`,
`Buffalo/CategoryTheory/PushforwardRightAdjoint.lean`). -/
@[buffalo "PqCQM3Pcl6Q-14750"]
def PushforwardWithRightAdjointIsEquivalence : Prop :=
  ∀ (C D : Type u) [SmallCategory C] [SmallCategory D] (J : GrothendieckTopology C)
    (K : GrothendieckTopology D) (f : MorphismOfTopoi (Sheaf J (Type u)) (Sheaf K (Type u))),
    f.pushforward.IsLeftAdjoint → f.pushforward.IsEquivalence

/-! ## Algebraic theories relative to a class of limits -/

section AlgebraicTheories

open _root_.Buffalo.RelativeLimits

/-- **p:representable** (topos course, video `PqCQM3Pcl6Q`, 8:34:57). For a class `D` of limits
and colimits, Grothendieck calls a theory algebraic if it is built from a set of base objects by
stepwise rules in `Cat_D` (the free `D`-envelope, adjoining arrows, imposing axioms), and asks
whether the algebraic theories are exactly the theories `C ↦ Hom_D(R, C)` 2-represented by the
objects `R` of `Cat_D`. An algebraic theory is represented by the category it builds, so the
question is whether every `R` in `Cat_D` is algebraic (`IsDAlgebraic`, from
`Buffalo/CategoryTheory/RelativeLimits.lean`).

Status: false. Yes for small `R`, by his own argument (adjoin the arrows of a skeleton to the
envelope of its objects, equalise the relations, invert the comparison maps of the small set of
`D`-diagrams), which is the presentation of small categories with limits by sketches. No in
general: for `D` all small limits, `R = Set` is representable, with `Setᵒᵖ` as its category of
models in `Set`, which is not accessible, while stepwise theories have locally presentable
categories of models; he gives this example himself on 10 July. That `Set` is not
algebraic is `setIsNotAlgebraic` (`Buffalo/CategoryTheory/SetNotAlgebraic.lean`), and the
refutation is `algebraicTheoriesAreRepresentable_false`, in the same file, through the reduction
`not_algebraicTheoriesAreRepresentable` (`Buffalo/CategoryTheory/ShortRefutations.lean`). The case
of a small `R` and a small `D`, under (H), is `Buffalo.RelativeLimits.isDBasic_of_small`
(`Buffalo/CategoryTheory/PresentedAlgebraic.lean`).

Choices: one universe, small = `Type v`, `Cat_D` the categories `R : Type (v + 1)` with
`[Category.{v} R]`; `D` any class of shapes in `Type v`, possibly large (index in
`Type (v + 1)`); no hypothesis (H), which an `R` that is algebraic does not need. -/
@[buffalo "PqCQM3Pcl6Q-30897"]
def AlgebraicTheoriesAreRepresentable : Prop :=
  ∀ (D : ShapeClass.{v, v + 1}) (R : Type (v + 1)) [Category.{v} R] [HasDLimits D R],
    IsDAlgebraic D R

/-- The envelope problem and the localisation problem are solvable in `Cat_D`: every small
category has a free `D`-completion (`IsEnvelope`), and every object of `Cat_D` has a localisation
in `Cat_D` at every small family of arrows (`IsDLocalisation`), with values in `Type (v + 1)`. -/
def EnvelopesAndLocalisationsExist (D : ShapeClass.{v, v + 1}) : Prop :=
  (∀ (A : Type v) [SmallCategory A],
    ∃ (R : Type (v + 1)) (_ : Category.{v} R) (j : A ⥤ R), IsEnvelope D j) ∧
  ∀ (R : Type (v + 1)) [Category.{v} R] [HasDLimits D R] (κ : Type v) (s : κ → Arrow R),
    ∃ (R' : Type (v + 1)) (_ : Category.{v} R') (F : R ⥤ R'), IsDLocalisation D s F

/-- **p:envelope** (topos course, video `PqCQM3Pcl6Q`, 10:03:06). For which classes `D` are the
envelope problem (the free `D`-completion of a category) and the localisation problem in `Cat_D`
solvable? He knows them for finite limits and for topoi, and not for additive, abelian or
Karoubian categories. Stated as the answer of the note: for every small class `D`
(`ShapeClass.IsSmall`), `EnvelopesAndLocalisationsExist D`.

Status: settled for small `D` by Kelly's transfinite constructions and two-dimensional monad
theory (Kelly 1982, Blackwell, Kelly and Power 1989), with explicit answers: the idempotent
completion for Karoubian categories, the biproduct completion of the free preadditive category
for additive ones, the free abelian category of Freyd and Adelman, the exact completion of Carboni
and Celia Magno. For a large class, such as all small limits, the answers depend on size: a
localisation of a large category need not be locally small. In
`Buffalo/CategoryTheory/RelativeLimits.lean`, for the empty class, the identity is an envelope
(`isEnvelope_id`) and Mathlib's localisations are localisations in `Cat_D`
(`isDLocalisation_of_isLocalization`); for `D` the finite categories, `Cat_D` is that of the
categories with finite limits and the left exact functors (`hasDLimits_finiteLimits_iff`,
`isDFunctor_finiteLimits_iff`).

Choices: the index of `D` is in `Type (v + 1)` so that the classes compare with those of the
other problems, and smallness is `ShapeClass.IsSmall`; envelopes are asked for small categories,
localisations at small families of arrows, both with values in `Type (v + 1)`. -/
@[buffalo "PqCQM3Pcl6Q-36186"]
def EnvelopeLocalisationSmallClasses : Prop :=
  ∀ D : ShapeClass.{v, v + 1}, D.IsSmall → EnvelopesAndLocalisationsExist D

/-- Problem three for the class `D`, assuming hypothesis (H) (« problems one and two solved »):
a map `i : I → R` from a small set to an object of `Cat_D` is basic (`IsDBasic`) if and only if
it satisfies condition (G) (`ConditionG`). -/
def ProblemThreeFor (D : ShapeClass.{v, v + 1}) : Prop :=
  HypothesisH.{v, v + 1, v, v + 1} D →
    ∀ (I : Type v) (R : Type (v + 1)) [Category.{v} R] [HasDLimits D R] (i : I → R),
      IsDBasic D i ↔ ConditionG D i

/-- **p:three** (« problem three », video `4gynb9uTEE4`, 2:03:54 and 2:10:23). Assuming that the
free constructions exist in `Cat_D` (hypothesis (H)), is `I → R` basic if and only if every
strictly full subcategory of `R` stable under `D`-limits and `D`-colimits and containing the
image of `I` is `R` itself (condition (G))? Stated for every class `D`.

Status: false in this generality where (H) holds, and settled without (H), by the companion
article on problem three (the edition's own, not checked by a specialist). Basic implies (G) for
every `D`; `I → R` is basic if and only if (G) holds and `R` is algebraic, for every `D` and
without (H) (`Buffalo.RelativeLimits.isDBasic_iff`); for a small
class `D` the equivalence holds with the base fixed, and also for Grothendieck topoi. For `D` all
small limits it fails: `{2} → Set` satisfies (G) (`Buffalo.RelativeLimits.conditionG_bool`, from
`Buffalo.ProblemThree.conditionG`) and `Set` is not algebraic (`setIsNotAlgebraic`,
`Buffalo/CategoryTheory/SetNotAlgebraic.lean`). Whether (H) itself holds for all small limits is
not settled there, so this refutes `ProblemThreeFor ShapeClass.limits` only together with (H):
where (H) fails, `ProblemThreeFor D` holds vacuously. The question with (H) dropped, which the
counterexample refutes outright, is `ProblemThreeUnconditional` (`problemThreeUnconditional_false`).
Proved: « basic implies (G) » for every `D`, without (H)
(`Buffalo.RelativeLimits.IsDBasic.conditionG`), and that (G) makes restriction to `I` faithful
(`Buffalo.RelativeLimits.ConditionG.whiskerLeft_injective`).

Choices: as for `AlgebraicTheoriesAreRepresentable`; chains are strict functors to `Cat` with
2-colimits at limit stages, tested on pseudo-cocones (`Buffalo.RelativeLimits.BasicSequence`). -/
@[buffalo "4gynb9uTEE4-7434"]
def ProblemThree : Prop :=
  ∀ D : ShapeClass.{v, v + 1}, ProblemThreeFor D

/-- **p:three**, a mixed large class (Theorem 8.1 of the companion article): problem three for
finite limits and all small colimits, with no exactness condition. By the reduction of the
companion article it asks whether every `R` in this `Cat_D` that satisfies (G) for some small `I`
is algebraic; for instance whether `Setᵒᵖ`, in which `{2}` satisfies (G) under colimits alone, is
algebraic.

Status: without hypothesis (H) the answer is no, proved in Lean: `{2}` satisfies (G) in `Setᵒᵖ`
and is not basic (`not_problemThreeUnconditionalFor_finiteLimitsColimits`, in
`Literature/CategoryTheory/Alderliefste2612_04454SetNotAlgebraic.lean`). With (H), as stated here,
the statement therefore holds if and only if (H) fails for this class, which is not known:
localisations and 2-colimits of chains may fail to be locally small. -/
@[buffalo "4gynb9uTEE4-7434"]
def ProblemThreeFiniteLimitsColimits : Prop :=
  ProblemThreeFor ShapeClass.finiteLimitsColimits.{v}

/-- The converse direction of problem three for the class `D`, with no hypothesis (H): every map
`i : I → R` from a small set to an object of `Cat_D` that satisfies condition (G) is basic. -/
def ConditionGImpliesBasic (D : ShapeClass.{v, v + 1}) : Prop :=
  ∀ (I : Type v) (R : Type (v + 1)) [Category.{v} R] [HasDLimits D R] (i : I → R),
    ConditionG D i → IsDBasic D i

/-- Problem three for the class `D` with hypothesis (H) dropped: `i : I → R` is basic if and only
if it satisfies (G). `ProblemThreeFor D` is `HypothesisH D → ProblemThreeUnconditionalFor D`
(`problemThreeFor_iff`), so this is stronger, and it does not become vacuous where (H) fails. Its
forward half is a theorem for every `D` (`Buffalo.RelativeLimits.IsDBasic.conditionG`), so it is
equivalent to `ConditionGImpliesBasic D` (`problemThreeUnconditionalFor_iff`). -/
def ProblemThreeUnconditionalFor (D : ShapeClass.{v, v + 1}) : Prop :=
  ∀ (I : Type v) (R : Type (v + 1)) [Category.{v} R] [HasDLimits D R] (i : I → R),
    IsDBasic D i ↔ ConditionG D i

/-- **p:three without (H)** (video `4gynb9uTEE4`, 2:03:54). The question of `ProblemThree` with
« problems one and two solved » removed from the hypotheses: for every class `D`, every small `I`
and every `i : I → R` in `Cat_D`, is `i` basic if and only if it satisfies (G)? On the board the
question is asked under (H) (`ProblemThree`); this is the reading in which the counterexample of
the companion article refutes it without knowing whether (H) holds, since « basic » only asks
that the steps actually used exist. It implies `ProblemThree`
(`ProblemThreeUnconditional.problemThree`).

Status: false, by the companion article (Theorem 7.5, the edition's own, not checked by a
specialist): for `D` all small limits, `{2} → Set` satisfies (G) and `Set` is not algebraic. Proved
here: the forward half for every `D`, without (H) (`Buffalo.RelativeLimits.IsDBasic.conditionG`),
and the reduction of the counterexample to « `Set` is not algebraic »
(`not_problemThreeUnconditional`, from `SetIsNotAlgebraic`, in
`Buffalo/CategoryTheory/ProblemThreeUnconditional.lean`). `SetIsNotAlgebraic` is proved in
`Buffalo/CategoryTheory/SetNotAlgebraic.lean`, hence the refutation without hypothesis,
`problemThreeUnconditional_false`; see `ProblemThreeUnconditionalLimits`. -/
@[buffalo "4gynb9uTEE4-7434"]
def ProblemThreeUnconditional : Prop :=
  ∀ D : ShapeClass.{v, v + 1}, ProblemThreeUnconditionalFor D

/-- **p:three without (H), for all small limits**: `ProblemThreeUnconditionalFor` at
`D = ShapeClass.limits`, the class of the counterexample `{2} → Set`.

Status: false, by Theorem 7.5 of the companion article, which uses no part of (H). In Lean it is
refuted by `problemThreeUnconditionalLimits_false`
(`Buffalo/CategoryTheory/SetNotAlgebraic.lean`): `not_problemThreeUnconditionalLimits`
(`Buffalo/CategoryTheory/ProblemThreeUnconditional.lean`) derives its negation (in the universe of
`Type`) from `SetIsNotAlgebraic`, using condition (G) for `{2} → Set`
(`Buffalo.RelativeLimits.conditionG_bool`) and nothing about (H), and
`setIsNotAlgebraic` proves the latter. -/
@[buffalo "4gynb9uTEE4-7434"]
def ProblemThreeUnconditionalLimits : Prop :=
  ProblemThreeUnconditionalFor ShapeClass.limits.{v}

/-- **`Set` is not algebraic** for `D` all small limits: no map from a small set to `Set` (here
`Type v`, an object of `Cat_D`) is basic. This is the ingredient of the refutation of
`ProblemThreeUnconditionalLimits`; it is not a question of the lectures.

Status: true, by the companion article (Proposition 7.4 and Theorem 7.5, dually: an algebraic
cocomplete category is a full reflective subcategory of a presheaf category closed under
`λ`-filtered colimits, by Kelly's sketches, so its objects are presentable, while `2` is not
presentable in `Setᵒᵖ`). Proved in Lean:
`setIsNotAlgebraic` (`Buffalo/CategoryTheory/SetNotAlgebraic.lean`), by another way than the
sketches: the opposites of the stages of a basic sequence are locally presentable, by the 2-limits
of locally presentable categories (`Buffalo/CategoryTheory/OppositePresentable.lean`), and `2` is
not presentable in `Setᵒᵖ` (`Buffalo.ProblemThree.not_isPresentable`). -/
def SetIsNotAlgebraic : Prop :=
  ¬ IsDAlgebraic ShapeClass.limits.{v} (Type v)

/-- `ProblemThreeFor D` is `ProblemThreeUnconditionalFor D` under (H). -/
theorem problemThreeFor_iff (D : ShapeClass.{v, v + 1}) :
    ProblemThreeFor D ↔ (HypothesisH.{v, v + 1, v, v + 1} D → ProblemThreeUnconditionalFor D) :=
  Iff.rfl

/-- Without (H), problem three for `D` is its converse direction: basic implies (G) always. -/
theorem problemThreeUnconditionalFor_iff (D : ShapeClass.{v, v + 1}) :
    ProblemThreeUnconditionalFor D ↔ ConditionGImpliesBasic D :=
  ⟨fun h I R _ _ i => (h I R i).2,
    fun h I R _ _ i => ⟨fun hi => hi.conditionG D, h I R i⟩⟩

theorem ProblemThreeUnconditionalFor.problemThreeFor {D : ShapeClass.{v, v + 1}}
    (h : ProblemThreeUnconditionalFor D) : ProblemThreeFor D :=
  fun _ => h

theorem ProblemThreeUnconditional.problemThree (h : ProblemThreeUnconditional.{v}) :
    ProblemThree.{v} :=
  fun D => (h D).problemThreeFor

/-- A step of a basic sequence that adjoins no arrow: a localisation or an equalisation, the two
ways of imposing axioms. -/
def IsAxiomStep {R : Type (v + 1)} [Category.{v} R] {R' : Type (v + 1)} [Category.{v} R']
    (D : ShapeClass.{v, v + 1}) (F : R ⥤ R') : Prop :=
  (∃ (κ : Type v) (s : κ → Arrow R), IsDLocalisation D s F) ∨
  ∃ (κ : Type v) (a b : κ → R) (f g : ∀ k, a k ⟶ b k), IsDEqualisation D f g F

/-- `i : I → R` is basic through axioms only: it has a basic sequence all of whose successor
steps are localisations or equalisations (`IsAxiomStep`), no arrow being adjoined. -/
def IsDBasicByAxioms (D : ShapeClass.{v, v + 1}) {I : Type v} {R : Type (v + 1)}
    [Category.{v} R] (i : I → R) : Prop :=
  ∃ s : BasicSequence D i,
    letI := s.linearOrder; letI := s.succOrder
    ∀ (j : s.J), ¬ IsMax j → IsAxiomStep D (s.Φ.map (homOfLE (Order.le_succ j))).toFunctor

/-- **p:three**, second question (video `4gynb9uTEE4`, 2:03:54 and 2:10:23): « conjecturally, can
`I` be enlarged so that no arrows remain to be adjoined, only axioms? » Stated for every class
`D`: if `i : I → R` is basic, some `i' : I' → R` extending it along a map `e : I → I'` is basic
through axioms only (`IsDBasicByAxioms`).

Status: open in general as far as the note found. The note gives a positive answer in the
locally presentable case by Gabriel–Ulmer duality (taking for `I` the opposite of the
`λ`-presentable objects, the category of models is that of the `λ`-continuous functors on `I`,
so that only axioms remain to be imposed); not formalised: Mathlib has locally presentable
categories but not Gabriel–Ulmer duality. Open in Lean.

Choices: as for `ProblemThree`, without hypothesis (H); « enlarged » is an extension along any
map `e : I → I'`, not necessarily injective. -/
def ProblemThreeOnlyAxioms : Prop :=
  ∀ (D : ShapeClass.{v, v + 1}) (I : Type v) (R : Type (v + 1)) [Category.{v} R] [HasDLimits D R]
    (i : I → R), IsDBasic D i →
    ∃ (I' : Type v) (e : I → I') (i' : I' → R), (∀ x, i' (e x) = i x) ∧ IsDBasicByAxioms D i'

end AlgebraicTheories

/-! ## Accessible categories -/

/-- **p:colim**, special case (video `4gynb9uTEE4`, 1:31:03). The question: is a small 2-colimit
in `Cat` of accessible categories accessible? Stated here only for *strict* colimits of *small*
categories, in Mathlib's `Cat.{v, v}`, with no condition on the functors of the diagram: a special
case, chosen because Mathlib has strict colimits of small categories and no 2-colimits. (Proved
nearby, for the 2-limits: a small 2-limit of accessible categories and functors is accessible,
`Buffalo.Topos.Envelope.cartesianSections_isAccessibleCategory`,
`Buffalo/CategoryTheory/SectionsAccessible.lean`.)

Status: false, by the note's own example, which is a strict pushout of small categories along
accessible functors and so refutes this special case too: the free category on `a : u → v`,
`b : v → w`, `h : u → w`, mapped to the chain `0 < 1 < 2` and to the free monoid on `t`
(`a, b, h ↦ t`),
has as pushout the one-object category with endomorphisms `{1, t}`, `t = t²`, in which the
idempotent `t` does not split. Directed colimits along accessible full embeddings are accessible
(Paré and Rosický 2013). Refuted in Lean in universe `0`
(`not_colimitOfSmallAccessibleIsAccessible`, `Buffalo/CategoryTheory/ColimitAccessible.lean`) by
a variant of the note's example that avoids the free monoid, whose accessibility is not immediate
in Mathlib: the wide coequaliser of the three functors `[1] ⥤ [2]` onto the arrows of the chain,
two finite chains (accessible: `isCardinalAccessibleCategory_of_wellFoundedGT`), has the same
non-split idempotent; accessible categories split idempotents
(`isIdempotentComplete_of_isAccessibleCategory`). -/
@[buffalo "4gynb9uTEE4-5463"]
def ColimitOfSmallAccessibleIsAccessible : Prop :=
  ∀ (I : Type v) [SmallCategory I] (F : I ⥤ Cat.{v, v}),
    (∀ i, IsAccessibleCategory.{v} (F.obj i)) → IsAccessibleCategory.{v} (colimit F : Cat.{v, v})

/-- **p:reflective** (video `4gynb9uTEE4`, 1:51:31). Is a full subcategory of an accessible
category, closed under (small) limits and whose inclusion has a left adjoint, itself accessible?

Status: open in ZFC alone, as far as the note found. Yes when the inclusion is moreover accessible
(for a locally presentable ambient category, Adámek and Rosický 2.78), and yes under Vopěnka's
principle for a locally presentable ambient category (Adámek and Rosický, ch. 6).

Choices: « accessible » is Mathlib's `IsAccessibleCategory.{v}` (κ-accessible for some regular
`κ`, cardinals in the universe of the morphisms); « stable under limits » is closure under limits
of every small shape, which also makes the subcategory replete. -/
@[buffalo "4gynb9uTEE4-6691"]
def ReflectiveLimitClosedIsAccessible : Prop :=
  ∀ (C : Type u) [Category.{v} C] [IsAccessibleCategory.{v} C] (P : ObjectProperty C),
    (∀ (J : Type v) [SmallCategory J], P.IsClosedUnderLimitsOfShape J) →
    P.ι.IsRightAdjoint → IsAccessibleCategory.{v} P.FullSubcategory

/-- **p:dual** (video `4gynb9uTEE4`, 4:48:17). Grothendieck guessed that a category `E` such that
`E` and `Eᵒᵖ` are both accessible is equivalent to the point.

Status: false: the two-element chain is small and idempotent complete, as is its opposite, so
both are accessible. With small colimits in `E` (his setting) `E` is a complete lattice
(Gabriel and Ulmer, Satz 7.13). Refuted in Lean, with the discrete category on two objects,
which is its own opposite up to `IsDiscrete` (`not_accessibleSelfDualIsPoint`,
`Buffalo/CategoryTheory/ShortRefutations.lean`). -/
@[buffalo "4gynb9uTEE4-17297"]
def AccessibleSelfDualIsPoint : Prop :=
  ∀ (E : Type u) [Category.{v} E], IsAccessibleCategory.{v} E → IsAccessibleCategory.{v} Eᵒᵖ →
    Nonempty (E ≌ Discrete PUnit.{u + 1})

/-! ## Exactness properties -/

/-- **p:exactness**, first question (topos course, video `PqCQM3Pcl6Q`, 8:38:47 and 8:46:26, a
discussion with the room after the session). Can every exactness property be written as « every
`D`-functor `I → C` factors through a given `D`-functor `I → I'` »? A factorisation condition is
a `Buffalo.Exactness.Sequent`: sketches `A`, `B` (small categories with designated cones and
cocones), a functor `u : A → B` carrying the designated ones of `A` to those of `B`, and the
condition that every model `G` of `A` in `C` is isomorphic to `u ⋙ H` for a model `H` of `B`.
« Exactness property » is not a formal notion; it is read here as « property of categories
invariant under equivalence », and the question as: every such property is equivalent to a set
of factorisation conditions (`IsFactorisationProperty`).

Status: false as read here, and the reading is too wide: every factorisation condition holds in
the trivial category (take `H` constant), so « some object is not terminal » is not a factorisation
property (`Buffalo.Exactness.not_forall_isFactorisationProperty`). Jacqmin and Janelidze (2021)
formalise the question with exactness sequents of finite sketches, which cover the first-order
exactness properties (regular, exact, Mal'tsev, additive, abelian, extensive, …) and not
higher-order ones such as having enough projectives; « first-order exactness property » being
defined that way, the question has become a definition. The refutation as read here is
`not_exactnessPropertiesAreFactorisationConditions`, in
`Buffalo/CategoryTheory/ShortRefutations.lean`. What can be proved is case by case: « has a
terminal object » is `terminalSequent` (`terminalSequent_holds_iff`).

Choices: the sketches are in universe `0` (Jacqmin and Janelidze use finite ones); the properties
are of categories with objects in `Type u` and morphisms in `Type v`. -/
@[buffalo "PqCQM3Pcl6Q-31127"]
def ExactnessPropertiesAreFactorisationConditions : Prop :=
  ∀ P : (E : Type u) → [Category.{v} E] → Prop, Buffalo.Exactness.IsInvariant P →
    Buffalo.Exactness.IsFactorisationProperty.{0} P

/-- The property of categories of the second question of p:exactness: the category has a
terminal object and binary products, so that semigroup and monoid objects make sense, and every
semigroup object is a monoid (`Buffalo.SemigroupObjects.EverySemigroupIsMonoid`). -/
def SemigroupsAreMonoids (E : Type u) [Category.{v} E] : Prop :=
  ∃ (_ : HasTerminal E) (_ : HasBinaryProducts E), Buffalo.SemigroupObjects.EverySemigroupIsMonoid E

/-- **p:exactness**, second question (topos course, video `PqCQM3Pcl6Q`, 8:46:26, a discussion
with the room): is « every semigroup object is a monoid » an exactness property? Read, as the
first question, with factorisation conditions in the sense of Jacqmin and Janelidze
(`Buffalo.Exactness.IsFactorisationProperty`), for the property `SemigroupsAreMonoids` (finite
products, and every semigroup object a monoid).

Status: true as read here, proved (`semigroupsAreMonoidsIsFactorisationProperty`,
`Buffalo/CategoryTheory/SemigroupFactorisation.lean`). The property holds only in the trivial
categories (`Buffalo.SemigroupObjects.everySemigroupIsMonoid_iff`, the note's own argument with the
left-zero multiplication), and « there is a terminal object » and « every object is terminal »
are factorisation conditions, the second by the sketch with one object made terminal. So the
answer is yes, for a degenerate reason; the note answers the question by that triviality.

Choice: the sketches are in universe `0`, as in `ExactnessPropertiesAreFactorisationConditions`. -/
def SemigroupsAreMonoidsIsFactorisationProperty : Prop :=
  Buffalo.Exactness.IsFactorisationProperty.{0} SemigroupsAreMonoids.{u, v}

/-! ## Algebraic geometry -/

/-- **p:immersion**, first question (algebraic geometry course, video `vuys5SNs2eQ`, 3:31:11; see
also 2:59:31). Grothendieck believed that immersions which are not quasi-compact still descend
along a faithfully flat quasi-compact morphism: if `X' → X` is flat, surjective and quasi-compact
and the base change `Z ×_X X' → X'` of `i : Z → X` is an immersion, `i` is an immersion.

Status: false. Open, closed and quasi-compact immersions descend along fpqc coverings and all
immersions along fppf ones (Stacks 02L3, 02L6, 02L8, 02YM), but the disjoint union of the
`Spec 𝔽_p` over `Spec ℤ` is not an immersion and becomes one after the faithfully flat base change
`Spec ∏_p ℤ_(p) → Spec ℤ` (a comment of August 2026 on Stacks tag 02YL, not refereed; the note
found no earlier published counterexample).

Choice: the base change is `pullback.snd i p`, and the hypothesis on `p` is Mathlib's `Flat`,
`Surjective` and `QuasiCompact`. -/
@[buffalo "vuys5SNs2eQ-12671"]
def ImmersionDescendsFpqc : Prop :=
  ∀ {X X' Z : Scheme.{u}} (p : X' ⟶ X) (i : Z ⟶ X), Flat p → Surjective p → QuasiCompact p →
    IsImmersion (pullback.snd i p) → IsImmersion i

/-- **p:immersion**, second question (algebraic geometry course, video `vuys5SNs2eQ`, 2:59:31,
« you asked for an open problem »): is descent of subschemes exact without retrocompactness?
Stated as effectivity of descent for immersions along a flat, surjective, quasi-compact
`p : X' ⟶ X`: if an immersion `i' : Z' ⟶ X'` has isomorphic pullbacks, over `X' ×_X X'`, along
the two projections, it is, up to isomorphism over `X'`, the pullback of an immersion into `X`.

Status: false (the note): the same counterexample as for `ImmersionDescendsFpqc`, the closed
points of `Spec ℤ` after the faithfully flat base change `Spec ∏_p ℤ_(p) → Spec ℤ`: their
subscheme carries a descent datum (it is pulled back from `⊔_p Spec 𝔽_p`), and an immersion
descending it would be isomorphic over `Spec ℤ` to `⊔_p Spec 𝔽_p → Spec ℤ` by fpqc descent of
morphisms, which is not an immersion. Open in Lean, for the reasons given for
`ImmersionDescendsFpqc`.

Choices: the descent datum is reduced to the existence of an isomorphism over `X' ×_X X'`
between the two pullbacks, without the cocycle condition: for subschemes, which have no
automorphisms over the base, the cocycle condition is automatic; « exact » is read as
effectivity, the injectivity half (two immersions with isomorphic pullbacks are isomorphic) being
true by fpqc descent of morphisms. -/
def SubschemeDescentExact : Prop :=
  ∀ {X X' Z' : Scheme.{u}} (p : X' ⟶ X) (i' : Z' ⟶ X'), Flat p → Surjective p →
    QuasiCompact p → IsImmersion i' →
    (∃ e : pullback i' (pullback.fst p p) ≅ pullback i' (pullback.snd p p),
      e.hom ≫ pullback.snd i' (pullback.snd p p) = pullback.snd i' (pullback.fst p p)) →
    ∃ (Z : Scheme.{u}) (i : Z ⟶ X) (_ : IsImmersion i) (e : pullback i p ≅ Z'),
      e.hom ≫ i' = pullback.snd i p

section Perrin

open Buffalo.GroupSchemes

/-- **p:perrin**, « the main conjecture », first form (group-schemes course, video `3ULFIl_2Wis`,
5:04:48). A connected group scheme `G` over a field `k` is an extension of a group of finite
type by an affine group, the quotient map faithfully flat and quasi-compact: there is a
homomorphism `φ : G ⟶ Q` of group schemes, flat, surjective and quasi-compact, with `Q` of finite
type over `k` and kernel `G ×_Q Spec k` affine (`GroupScheme.IsAffineExtension`).

Status: true, proved by Perrin (Bull. Soc. Math. France 104 (1976)) for every quasi-compact group
scheme over a field; a connected one is quasi-compact, as Grothendieck recalls just after the
statement. Not proved here; the case of a group of finite type is
`GroupScheme.isAffineExtension_id`.

Choices: a group scheme over `k` is a group object of `Over (Spec k)` (Mathlib's
`Grp (Over (Spec k))`). Mathlib has no quotients of group schemes, so the quotient is replaced
by the quotient map: a faithfully flat quasi-compact homomorphism is the fpqc quotient of `G` by
its kernel. « Separable » in the note's statement is dropped: if it renders « séparé », every
group scheme over a field is separated (its unit section, a rational point, is closed). -/
@[buffalo "3ULFIl_2Wis-18288"]
def PerrinExtension : Prop :=
  ∀ (k : Type u) [Field k] (G : GroupScheme k), ConnectedSpace G.scheme →
    ∃ (Q : GroupScheme k) (φ : G ⟶ Q), GroupScheme.IsAffineExtension φ

/-- **p:perrin**, « the main conjecture », second form (group-schemes course, video `3ULFIl_2Wis`,
5:04:48): a connected group scheme over a field is a filtered (projective) limit of groups of
finite type with affine transition maps (`GroupScheme.IsAffineApproximation`: a cofiltered diagram
of group schemes of finite type with affine transition maps, and a cone of homomorphisms from `G`
which is a limit cone of the underlying schemes).

Status: true, proved by Perrin (1976): every quasi-compact group scheme over a field is a
filtered limit of algebraic quotients with affine kernels, the transition maps affine from some
index on (restricting the diagram below that index, which is initial in a cofiltered category,
makes them all affine). Not proved here.

Choice: the limit is taken in schemes, not in group schemes; the cone is one of homomorphisms. -/
@[buffalo "3ULFIl_2Wis-18288"]
def PerrinApproximation : Prop :=
  ∀ (k : Type u) [Field k] (G : GroupScheme k), ConnectedSpace G.scheme →
    G.IsAffineApproximation

end Perrin

/-! ## Smaller questions of the algebraic geometry course -/

/-- A question of the algebraic geometry course (video `51wmmpHand0`, 7:42:27): is a Noetherian
spectrum (the ascending chain condition on radical ideals) the same as the ascending chain
condition on prime ideals? Stated as the nontrivial direction: if the primes of `R` satisfy the
ascending chain condition (`WellFoundedGT` on `PrimeSpectrum R`, ordered by inclusion), is
`Spec R` a Noetherian space?

Status: false, by the note's own argument: an infinite product of fields has only maximal primes,
so the chain condition holds, and an infinite spectrum that is Hausdorff, hence not Noetherian.
Open in Lean: the zero-dimensionality of the product and the Hausdorff property of its spectrum
are not assembled here. -/
def NoetherianSpectrumOfPrimeACC : Prop :=
  ∀ (R : Type u) [CommRing R], WellFoundedGT (PrimeSpectrum R) →
    TopologicalSpace.NoetherianSpace (PrimeSpectrum R)

/-- A question of the algebraic geometry course (video `Oqhr-Gt66es`, 0:10:49): can a nonempty
scheme have no closed point? Stated as the expectation that it cannot.

Status: false: a nonempty scheme without closed point exists (Stacks 01IY). Open in Lean: the
construction is not in Mathlib. Every nonempty quasi-compact scheme has a closed point. -/
def SchemeHasClosedPoint : Prop :=
  ∀ X : Scheme.{u}, Nonempty X → ∃ x : X, IsClosed ({x} : Set X)

/-- A statement of the algebraic geometry course (video `Oqhr-Gt66es`, after 0:10:49): the local
schemes (spectra of local rings) are the schemes with a unique closed point.

Status: false in general, by the note's own argument: `W ⊔ Spec k`, with `W` a scheme without
closed point, has a unique closed point and is not local; true for quasi-compact schemes. Open in
Lean, as `SchemeHasClosedPoint`. -/
def LocalOfUniqueClosedPoint : Prop :=
  ∀ X : Scheme.{u}, (∃! x : X, IsClosed ({x} : Set X)) →
    ∃ (R : CommRingCat.{u}) (_ : IsLocalRing R), Nonempty (X ≅ Spec R)

/-! ## Effectivity -/

section Effectivity

variable (k : Type u) [Field k] (B : Type u) [CommRing B] [Algebra k B]

/-- `b ↦ b ⊗ 1 - 1 ⊗ b`. -/
noncomputable def diag : B →ₗ[k] B ⊗[k] B :=
  (TensorProduct.mk k B B).flip 1 - TensorProduct.mk k B B 1

/-- The projections `pr₁₂, pr₁₃, pr₂₃ : X × X × X → X × X` for `X = Spec B`, on rings, with
`B ⊗ B ⊗ B` bracketed as `B ⊗ (B ⊗ B)`. -/
noncomputable def pr₁₂ : B ⊗[k] B →ₐ[k] B ⊗[k] (B ⊗[k] B) :=
  Algebra.TensorProduct.productMap Algebra.TensorProduct.includeLeft
    (Algebra.TensorProduct.includeRight.comp Algebra.TensorProduct.includeLeft)

@[inherit_doc pr₁₂]
noncomputable def pr₁₃ : B ⊗[k] B →ₐ[k] B ⊗[k] (B ⊗[k] B) :=
  Algebra.TensorProduct.productMap Algebra.TensorProduct.includeLeft
    (Algebra.TensorProduct.includeRight.comp Algebra.TensorProduct.includeRight)

@[inherit_doc pr₁₂]
noncomputable def pr₂₃ : B ⊗[k] B →ₐ[k] B ⊗[k] (B ⊗[k] B) :=
  Algebra.TensorProduct.productMap
    (Algebra.TensorProduct.includeRight.comp Algebra.TensorProduct.includeLeft)
    (Algebra.TensorProduct.includeRight.comp Algebra.TensorProduct.includeRight)

/-- The closed subscheme `R = V(I)` of `X × X`, `X = Spec B`, is an equivalence relation: it
contains the diagonal, is symmetric, and `pr₁₃(R ×_X R) ⊆ R`, written on ideals. -/
def IsEquivalenceRelationIdeal (I : Ideal (B ⊗[k] B)) : Prop :=
  I ≤ RingHom.ker (Algebra.TensorProduct.lmul' k (S := B)).toRingHom ∧
    I.map (Algebra.TensorProduct.comm k B B).toRingEquiv.toRingHom ≤ I ∧
    I.map (pr₁₃ k B).toRingHom ≤ I.map (pr₁₂ k B).toRingHom ⊔ I.map (pr₂₃ k B).toRingHom

/-- The relation `V(I)` is effective: `I` is the ideal of `X ×_{X/R} X`, generated by the
`b ⊗ 1 - 1 ⊗ b` with `b` in the ring of invariants `B^R = {b | b ⊗ 1 - 1 ⊗ b ∈ I}`. -/
def IsEffectiveIdeal (I : Ideal (B ⊗[k] B)) : Prop :=
  I = Ideal.span (diag k B '' {b | diag k B b ∈ I})

end Effectivity

/-- **§ Effectivity** (group-schemes video `3ULFIl_2Wis`, 6:59:50). Asked for open problems,
Grothendieck gave the question of FGA (1961): is every finite equivalence relation on a finite
scheme over a field effective? He suspected not. Stated for `X = Spec B`, `B` a finite
`k`-algebra, and a closed equivalence relation `R = V(I) ⊆ X × X`; `R` is then finite over `X`,
and the quotient `X/R = Spec B^R` exists, so effectivity is `I = J_{B^R}`.

Status: false over every field, by Venken (C. R. Acad. Sci. Paris 272 (1971), Corollary 3.1), on
a local Artin algebra of dimension 33; refuted in Lean as
`Grothendieck.EffectiveVenken.not_finiteEquivalenceRelationsEffective`
(`Grothendieck/AlgebraicGeometry/EffectiveVenkenQuestion.lean`), from Venken's example checked in
`Grothendieck/AlgebraicGeometry/EffectiveVenken.lean` (`venken_not_effective`, for the algebra
`B K` and its ideal `venkenRel K`, with the same projections and invariants as here) and the
finiteness of `B K` over `K` (`module_finite`). A second example, of length 15 (16 in
characteristic 2), is in the edition's note on effectivity; it is not formalised. A third, of
length 12, `k[m, n, x]/(m², mn, n², x⁴)` with `I = J_C + (nx³ ⊗ x² − nx² ⊗ x³)`,
`C = k[m, n, mx + nx²]` (hexagon:2612.04453, Theorem dim12-nagata, AI-produced and checked by no
person), is formalised in `Grothendieck/AlgebraicGeometry/EffectiveNagata12.lean` and
`EffectiveNagata12Question.lean`: equivalence relation, invariants exactly `C`, not effective.
-/
@[buffalo "3ULFIl_2Wis-25190"]
def FiniteEquivalenceRelationsEffective : Prop :=
  ∀ (k : Type u) [Field k] (B : Type u) [CommRing B] [Algebra k B], Module.Finite k B →
    ∀ I : Ideal (B ⊗[k] B), IsEquivalenceRelationIdeal k B I → IsEffectiveIdeal k B I

end OpenProblems.Buffalo
