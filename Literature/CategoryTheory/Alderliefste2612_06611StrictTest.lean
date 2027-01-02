/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Literature.PursuingStacks.ContractibleModels
public import Literature.PursuingStacks.DiskContractible
public import Literature.PursuingStacks.TotallyAspheric

/-!
# Alderliefste, hexagon:2612.06611: coherators as strict test categories, conjectures A and B

Alderliefste (AI-produced research programme; not checked by a human), hexagon:2612.06611,
version 1 (23 December 2026, https://hexagonmath.org/2612.06611v1), *Coherators are strict test
categories: Maltsiniotis's conjectures on Grothendieck's ∞-groupoids*. For a coherator `C`, whose
models are the `∞`-groupoids of *Pursuing Stacks*, §§ 5–13, Maltsiniotis proposed in 2007:

* (A) `C` is a strict test category;
* (B) a map of `∞`-groupoids `X → Y` is a weak equivalence if and only if `C/X ⥤ C/Y` is one, that
  is, a weak equivalence of presheaves on `C`.

The paper announces both (Theorem 1.1), by reduction to one input, the elementary expansions
(its Theorem 5.1, lean-pool's `OAI.Grothendieck.elementary_expansion`). This file states A and B on
the definitions of this repository and proves **A for lean-pool's coherators and every basic
localizer** (`conjectureA`), through Theorem 5.5 (a) (`asphericModelsFor`). The plan is the paper's;
the step that the paper takes from the cellular resolution of `C/X` (Theorem 4.3) is replaced by a
combinatorial argument of ours, in `Literature.PursuingStacks.ModelCofibrations` and the files it
imports. One direction of B is proved in `Alderliefste2612_06611WeakEquivalences`; the other is not
proved. We also observe that B implies A, coherator by coherator.

## The definitions, against the paper's

* *Coherators.* `GlobularTheory.IsCoherator` is lean-pool's, in the convention of Ara and Henry:
  arities are the globular sums, and a pair of parallel maps `D_n → S` is filled when `S` has height
  at most `n + 1`. The paper calls these « bounded coherators » and shows that they are coherators
  in its sense (Lemma 5.2 (b)); it has no bound and allows more arities. So the statements below are
  special cases of its Theorem 1.1.
* *Weak equivalences of models.* `GlobularTheory.Model.WeakEquivalence` (bijections on components
  and on all homotopy groups) is Definition 3.1.
* *Weak equivalences of categories.* The paper uses classifying spaces. We use lean-pool's `Winfty`,
  the smallest basic localizer. By a theorem of Cisinski (2004) the two classes agree; this is not
  formalised here. The statements are first given for a class `W`, and the implications are proved
  for every basic localizer `W`.
* *Strict test categories.* lean-pool's `IsStrictTestCategory` asks that the localisation functor of
  presheaves preserve binary products; the paper asks for a totally aspheric test category. The two
  are equivalent (*Pursuing Stacks*, § 65 D), which is not formalised; the direction used here is
  `Literature.PursuingStacks.isStrictTestCategory_of_separatingInterval`.
* *Contractible models* are those whose globular set satisfies lean-pool's `HasFillers`: every
  boundary, the empty one included, is the boundary of a cell.
* *The homotopy hypothesis.* `OpenProblems.InfinityGroupoids.HomotopyHypothesisFor` says that `Π_∞`
  induces an equivalence `Ho(Top) ≌ Ho(Mod C)`. Theorem 1.2 of the paper adds that `X ↦ C/X` induces
  the inverse; that half, with `Cat[W⁻¹]` for homotopy types, is `ElementsHypothesisFor`. The paper
  cites a Lean development of the homotopy hypothesis for coherators of the bounded kind
  (https://github.com/cadamcat/homotopy-hypothesis-lean4, version 1.0.0), which is not
  imported here. We read its statement, which is for the same coherators and implies
  `HomotopyHypothesisFor` up to a translation that is not formalised; we did not compile it.

## Main definitions

* `ConjectureAFor W C`, `ConjectureBFor W C hC`, `ConjectureA`, `ConjectureB`.
* `AsphericModelsFor W C`: Theorem 5.5 (a), `C/X` is aspheric for every contractible model `X`.
* `ElementsHypothesisFor W C hC`: the functor `X ↦ C/X` induces `Ho(Mod C) ≌ Cat[W⁻¹]`.

## Main results

* `asphericModelsFor`: Theorem 5.5 (a) for a coherator and any basic localizer.
* `conjectureA`: every coherator is a strict test category; `conjectureAFor_of_isCoherator` for any
  basic localizer.
* `asphericModelsFor_of_conjectureBFor`: B implies Theorem 5.5 (a). The free model on the `0`-disk
  is contractible and `C/D₀` has a final object; B carries asphericity to the final model and from
  there to every contractible model.
* `conjectureAFor_of_asphericModelsFor`: Theorem 5.5 (a) implies A; this is Theorem 6.1 of the
  paper with its proof, for coherators. The interval is the model `S ↦ Top(|S|, |D₁|)` of the
  theory of glued disks (Example 6.3), restricted along a morphism from `C`, instead of the paper's
  `⟨{0, 1}⟩`.
* `conjectureAFor_of_conjectureBFor`, `conjectureA_of_conjectureB`: B implies A.

## Not formalised

The direction of conjecture B that recovers weak equivalences of models from weak equivalences of
categories, the resolution of `C/X` by cells as the paper states it (Lemma 4.1 to Theorem 4.3,
about classifying spaces), and Theorem 5.5 for arities other than the globular sums; for the
contractible theories over the globular sums, see `Alderliefste2612_06611Theories`. The failure of
Conjecture C (Section 10) is not stated.

## References

* hexagon:2612.06611v1, Sections 1, 5, 6 and 7
* G. Maltsiniotis, « Infini groupoïdes d'après Grothendieck », preprint, 2007
* D. Ara, « On the homotopy theory of Grothendieck ∞-groupoids », J. Pure Appl. Algebra 217 (2013),
  arXiv:1206.2941
* D.-C. Cisinski, « Le localisateur fondamental minimal », Cahiers Top. Géom. Diff. Catég. 45 (2004)
* A. Grothendieck, *Pursuing Stacks*, §§ 5–13, 44, 65 (arXiv:2111.01000v2)
-/

@[expose] public section

namespace Literature.Alderliefste2612_06611

open CategoryTheory CategoryTheory.Limits Opposite LeanPool.HomotopyTheoryOfCategories
open OAI.Grothendieck OpenProblems.InfinityGroupoids Literature.PursuingStacks
open Literature.PursuingStacks.Coherators Literature.PursuingStacks.Coherators.Disks

universe v

section Statements

/-- **Conjecture A for a globular theory `C` and a class `W`** of weak equivalences of categories:
`C` is a strict `W`-test category. -/
def ConjectureAFor (W : MorphismProperty Cat.{0, 0}) (C : GlobularTheory.{0}) : Prop :=
  IsStrictTestCategory C.Obj W

/-- **Conjecture B for a coherator `C` and a class `W`**: a map of models `X → Y` is a weak
equivalence if and only if `C/X ⥤ C/Y` is in `W`. -/
def ConjectureBFor (W : MorphismProperty Cat.{0, 0}) (C : GlobularTheory.{0})
    (hC : C.IsCoherator) : Prop :=
  ∀ (X Y : C.Model) (f : X ⟶ Y), GlobularTheory.Model.WeakEquivalence hC f ↔
    presheafWeq C.Obj W (show X.presheaf ⟶ Y.presheaf from f)

/-- **Theorem 5.5 (a) of the paper, for `C` and `W`**: if `X` is a contractible model, `C/X` is
`W`-aspheric. -/
def AsphericModelsFor (W : MorphismProperty Cat.{0, 0}) (C : GlobularTheory.{0}) : Prop :=
  ∀ X : C.Model, X.underlying.HasFillers → IsAsphericalPresheaf W X.presheaf

/-- The functor `X ↦ C/X` from models to small categories. -/
def elementsFunctor (C : GlobularTheory.{0}) : C.Model ⥤ Cat.{0, 0} where
  obj X := (iAFunctor C.Obj).obj X.presheaf
  map {X Y} f := (iAFunctor C.Obj).map (show X.presheaf ⟶ Y.presheaf from f)
  map_id X := (iAFunctor C.Obj).map_id X.presheaf
  map_comp {X Y Z} f g := (iAFunctor C.Obj).map_comp (show X.presheaf ⟶ Y.presheaf from f)
    (show Y.presheaf ⟶ Z.presheaf from g)

/-- **The homotopy hypothesis through categories of elements**, for `C` and `W` (Theorem 1.2 of the
paper, one of the two functors): `X ↦ C/X` followed by the localisation of `Cat` at `W` is a
localisation of the models at their weak equivalences.

Status: announced by the paper for coherators and the weak equivalences of categories; not proved
here. -/
def ElementsHypothesisFor (W : MorphismProperty Cat.{0, 0}) (C : GlobularTheory.{0})
    (hC : C.IsCoherator) : Prop :=
  (elementsFunctor C ⋙ W.Q).IsLocalization (modelWeakEquivalences hC)

/-- **Conjecture A** (Maltsiniotis 2007), for the coherators of lean-pool's convention: every
coherator is a strict test category.

Status: announced by hexagon:2612.06611 (AI-produced, not checked by a person); proved below,
`conjectureA`, for these coherators and for the class `Winfty`. -/
def ConjectureA : Prop :=
  ∀ C : GlobularTheory.{0}, C.IsCoherator → ConjectureAFor Winfty C

/-- **Conjecture B** (Maltsiniotis 2007), for the coherators of lean-pool's convention: a map of
`∞`-groupoids is a weak equivalence if and only if it is one on categories of elements.

Status: announced by hexagon:2612.06611 (AI-produced, not checked by a person); not proved here. -/
def ConjectureB : Prop :=
  ∀ (C : GlobularTheory.{0}) (hC : C.IsCoherator), ConjectureBFor Winfty C hC

end Statements

section Models

variable {C : GlobularTheory.{v}}

/-- The product of two models. -/
def prodModel (X Y : C.Model) : C.Model where
  presheaf := FunctorToTypes.prod X.presheaf Y.presheaf
  sums S b h hl hr := by
    obtain ⟨hX, hX₁, hX₂⟩ := (Types.isPullback_iff _ _ _ _).1 (X.sums S b h hl hr)
    obtain ⟨hY, hY₁, hY₂⟩ := (Types.isPullback_iff _ _ _ _).1 (Y.sums S b h hl hr)
    refine (Types.isPullback_iff _ _ _ _).2 ⟨?_, ?_, ?_⟩
    · ext x
      exacts [ConcreteCategory.congr_hom hX x.1, ConcreteCategory.congr_hom hY x.2]
    · rintro x y ⟨h₁, h₂⟩
      exact Prod.ext (hX₁ _ _ ⟨congrArg Prod.fst h₁, congrArg Prod.fst h₂⟩)
        (hY₁ _ _ ⟨congrArg Prod.snd h₁, congrArg Prod.snd h₂⟩)
    · intro x y e
      obtain ⟨z, hz₁, hz₂⟩ := hX₂ x.1 y.1 (congrArg Prod.fst e)
      obtain ⟨w, hw₁, hw₂⟩ := hY₂ x.2 y.2 (congrArg Prod.snd e)
      exact ⟨(z, w), Prod.ext hz₁ hw₁, Prod.ext hz₂ hw₂⟩

/-- The product of two contractible models is contractible. -/
theorem hasFillers_prodModel {X Y : C.Model} (hX : X.underlying.HasFillers)
    (hY : Y.underlying.HasFillers) : (prodModel X Y).underlying.HasFillers := by
  intro n b
  cases n with
  | zero =>
    obtain ⟨x, -⟩ := hX 0 PUnit.unit
    obtain ⟨y, -⟩ := hY 0 PUnit.unit
    exact ⟨(x, y), rfl⟩
  | succ n =>
    obtain ⟨⟨⟨x, y⟩, ⟨x', y'⟩⟩, hb⟩ := b
    have hx : X.underlying.Parallel n x x' := by
      cases n with
      | zero => trivial
      | succ n => exact ⟨congrArg Prod.fst hb.1, congrArg Prod.fst hb.2⟩
    have hy : Y.underlying.Parallel n y y' := by
      cases n with
      | zero => trivial
      | succ n => exact ⟨congrArg Prod.snd hb.1, congrArg Prod.snd hb.2⟩
    obtain ⟨z, hz₁, hz₂⟩ := hX.joined hx
    obtain ⟨w, hw₁, hw₂⟩ := hY.joined hy
    exact ⟨(z, w), Subtype.ext (Prod.ext (Prod.ext hz₁ hw₁) (Prod.ext hz₂ hw₂))⟩

variable (C) in
/-- The final model. -/
def pointModel : C.Model where
  presheaf := (Functor.const _).obj PUnit
  sums _ _ _ _ _ := (Types.isPullback_iff _ _ _ _).2
    ⟨rfl, fun _ _ _ ↦ Subsingleton.elim (α := PUnit) _ _, fun _ _ _ ↦ ⟨PUnit.unit, rfl, rfl⟩⟩

variable (C) in
/-- The final model is contractible. -/
theorem hasFillers_pointModel : (pointModel C).underlying.HasFillers := by
  intro n b
  refine ⟨PUnit.unit, ?_⟩
  cases n with
  | zero => rfl
  | succ n => exact Subtype.ext (Prod.ext rfl rfl)

/-- The map to the final model. -/
def toPoint (X : C.Model) : X ⟶ pointModel C :=
  show X.presheaf ⟶ (pointModel C).presheaf from
    { app := fun _ ↦ ↾fun _ ↦ PUnit.unit
      naturality := fun _ _ _ ↦ rfl }

/-- A map between contractible models is a weak equivalence (Proposition 3.3 (c) of the paper,
one direction). -/
theorem weakEquivalence_of_hasFillers (hC : C.IsCoherator) {X Y : C.Model} (f : X ⟶ Y)
    (hX : X.underlying.HasFillers) (hY : Y.underlying.HasFillers) :
    GlobularTheory.Model.WeakEquivalence hC f := by
  refine GlobularTheory.Model.weakEquivalence_of_exactBoundaryTest hC f fun n b y hy ↦ ?_
  obtain ⟨x, hx⟩ := hX n b
  refine ⟨x, hx, hY.joined ?_⟩
  rw [GlobularSet.parallel_iff_boundary_eq, ← GlobularSet.Hom.boundary_app, hx, hy]

variable {D : GlobularTheory.{v}} (a : GlobularTheory.Morphism C D)

/-- The functor of a morphism of theories. -/
def theoryFunctor : C.Obj ⥤ D.Obj where
  obj S := ⟨S.shape⟩
  map f := a.map f
  map_id S := a.map_id S.shape
  map_comp f g := a.map_comp f g

theorem theoryFunctor_arity {S T : Shape} (f : S ⟶ T) :
    (theoryFunctor a).map (C.toTheoryData.arity.map f) = D.toTheoryData.arity.map f :=
  a.map_base f

/-- The restriction `χ^* X` of a model along a morphism of theories. -/
def restrictModel (X : D.Model) : C.Model where
  presheaf := (theoryFunctor a).op ⋙ X.presheaf
  sums S b h hl hr := by
    change IsPullback
      (X.presheaf.map ((theoryFunctor a).map (C.toTheoryData.arity.map (S.inl b h hl hr))).op)
      (X.presheaf.map ((theoryFunctor a).map (C.toTheoryData.arity.map (S.inr b h hl hr))).op)
      (X.presheaf.map ((theoryFunctor a).map (C.toTheoryData.arity.map (S.seam hl))).op)
      (X.presheaf.map ((theoryFunctor a).map (C.toTheoryData.arity.map (Shape.face hr false))).op)
    rw [theoryFunctor_arity, theoryFunctor_arity, theoryFunctor_arity, theoryFunctor_arity]
    exact X.sums S b h hl hr

/-- The restriction of a contractible model is contractible: it has the same globular set. -/
theorem hasFillers_restrictModel (X : D.Model) (hX : X.underlying.HasFillers) :
    (restrictModel a X).underlying.HasFillers := by
  have e : ∀ {m n : ℕ} (k : Globe.mk m ⟶ Globe.mk n) (x : X.underlying.Cell n),
      (restrictModel a X).presheaf.map (C.globes.map k).op x =
        X.presheaf.map (D.globes.map k).op x := fun k x ↦
    congrArg (fun g ↦ X.presheaf.map (Quiver.Hom.op g) x) (theoryFunctor_arity a _)
  let i : GlobularSet.Hom (restrictModel a X).underlying X.underlying :=
    { app := fun _ x ↦ x
      source_app := fun n x ↦ e (Globe.source n) x
      target_app := fun n x ↦ e (Globe.target n) x }
  let r : GlobularSet.Hom X.underlying (restrictModel a X).underlying :=
    { app := fun _ x ↦ x
      source_app := fun n x ↦ (e (Globe.source n) x).symm
      target_app := fun n x ↦ (e (Globe.target n) x).symm }
  exact hX.retract i r rfl

/-- In a theory whose admissible pairs have fillers, the `1`-disk is a contractible model. -/
theorem hasFillers_disk_one (hD : Contractible D) :
    (GlobularTheory.Model.freeShape D (Shape.globe 1)).underlying.HasFillers := by
  intro n b
  cases n with
  | zero => exact ⟨D.base (Shape.source 0), rfl⟩
  | succ n =>
    obtain ⟨⟨f, g⟩, hb⟩ := b
    have hp : D.Parallel n f g := by
      cases n <;> exact hb
    obtain ⟨z, h₁, h₂⟩ := hD ⟨n, Shape.globe 1, Nat.succ_le_succ (Nat.zero_le n), f, g, hp⟩
    exact ⟨z, Subtype.ext (Prod.ext h₁ h₂)⟩

end Models

section Interval

variable {C : GlobularTheory.{0}} (a : GlobularTheory.Morphism C topTheory)

/-- The model `S ↦ Top(|S|, |D₁|)` of `C`. -/
noncomputable def intervalModel : C.Model :=
  restrictModel a (GlobularTheory.Model.freeShape topTheory (Shape.globe 1))

theorem hasFillers_intervalModel : (intervalModel a).underlying.HasFillers :=
  hasFillers_restrictModel a _ (hasFillers_disk_one topTheory_contractible)

/-- The constant map `|S| → |D₁|` at a point. -/
noncomputable def constAt (S : Shape) (x : diskShapes.obj (Shape.globe 1)) :
    diskShapes.obj S ⟶ diskShapes.obj (Shape.globe 1) :=
  TopCat.ofHom (ContinuousMap.const _ x)

theorem exists_ne_point : ∃ x y : diskShapes.obj (Shape.globe 1), x ≠ y := by
  let p : TopCat.disk.{0} 1 := ULift.up ⟨0, by simp⟩
  let q : TopCat.disk.{0} 1 := ULift.up ⟨EuclideanSpace.single 0 1, by simp⟩
  have hpq : p ≠ q := fun h ↦ by
    have := congrArg (fun z : TopCat.disk.{0} 1 ↦ z.down.val 0) h
    simp [p, q] at this
  refine ⟨(globeIso 1).inv p, (globeIso 1).inv q, fun h ↦ hpq ?_⟩
  have := congrArg (globeIso 1).hom h
  simpa using this

/-- `S ↦ Top(|S|, |D₁|)` with two distinct constant maps is a separating interval on `C`. -/
noncomputable def interval : SeparatingInterval C.Obj where
  I := (intervalModel a).presheaf
  e₀ S := constAt S.shape exists_ne_point.choose
  e₁ S := constAt S.shape exists_ne_point.choose_spec.choose
  map_e₀ _ := rfl
  map_e₁ _ := rfl
  ne S h := by
    have := contractibleSpace_diskShapes S.shape.snd
    obtain ⟨x⟩ : Nonempty (diskShapes.obj S.shape) := inferInstance
    exact exists_ne_point.choose_spec.choose_spec
      (ConcreteCategory.congr_hom (show constAt _ _ = constAt _ _ from h) x)

end Interval

section Results

variable {W : MorphismProperty Cat.{0, 0}} (hW : IsBasicLocalizer W) {C : GlobularTheory.{0}}
  (hC : C.IsCoherator)

include hW in
/-- **B implies Theorem 5.5 (a)**, for a coherator `C` and a basic localizer `W`: `C/X` is aspheric
for every contractible model `X`. -/
theorem asphericModelsFor_of_conjectureBFor (hB : ConjectureBFor W C hC) :
    AsphericModelsFor W C := by
  have key : ∀ X : C.Model, X.underlying.HasFillers →
      (IsAsphericalPresheaf W X.presheaf ↔ IsAsphericalPresheaf W (pointModel C).presheaf) :=
    fun X hX ↦ isAsphericalPresheaf_iff_of_mem hW _
      ((hB _ _ (toPoint X)).1 (weakEquivalence_of_hasFillers hC _ hX (hasFillers_pointModel C)))
  intro X hX
  exact (key X hX).2 ((key _ (GlobularTheory.Model.freeShape_hasFillers C hC (Shape.globe 0))).1
    (isAsphericalPresheaf_yoneda hW _))

include hW hC in
/-- **Theorem 5.5 (a) implies A**, for a coherator `C` and a basic localizer `W` (Theorem 6.1 of the
paper): the product of two representables and the interval are contractible models. -/
theorem conjectureAFor_of_asphericModelsFor (h : AsphericModelsFor W C) : ConjectureAFor W C := by
  obtain ⟨P⟩ := hC.1
  obtain ⟨a⟩ := exists_morphism_of_contractible P topTheory_contractible
  refine isStrictTestCategory_of_separatingInterval hW ⟨?_, fun S T ↦ ?_⟩ (interval a)
    (h _ (hasFillers_intervalModel a))
  · have : ∀ S, Unique ((pointModel C).presheaf.obj S) := fun _ ↦
      inferInstanceAs (Unique PUnit)
    have := isEquivalence_proj (X := (pointModel C).presheaf)
    exact (isAspherical_iff_of_isEquivalence hW (CostructuredArrow.proj yoneda _)).1
      (h _ (hasFillers_pointModel C))
  · exact h _ (hasFillers_prodModel
      (GlobularTheory.Model.freeShape_hasFillers C hC S.shape)
      (GlobularTheory.Model.freeShape_hasFillers C hC T.shape))

include hW in
/-- **B implies A**, coherator by coherator. -/
theorem conjectureAFor_of_conjectureBFor (hB : ConjectureBFor W C hC) : ConjectureAFor W C :=
  conjectureAFor_of_asphericModelsFor hW hC (asphericModelsFor_of_conjectureBFor hW hC hB)

include hW hC in
/-- **Theorem 5.5 (a) of the paper**, for a coherator `C` of lean-pool's convention and every basic
localizer `W`: `C/X` is `W`-aspheric for every contractible model `X`. -/
theorem asphericModelsFor : AsphericModelsFor W C :=
  isAsphericalPresheaf_of_hasFillers hW hC

include hW hC in
/-- **Conjecture A for a coherator and any basic localizer**: a coherator of lean-pool's convention
is a strict `W`-test category. -/
theorem conjectureAFor_of_isCoherator : ConjectureAFor W C :=
  conjectureAFor_of_asphericModelsFor hW hC (asphericModelsFor hW hC)

/-- **Conjecture A** (Theorem 6.1 of the paper), for lean-pool's coherators, which are the bounded
ones over the globular sums, and the smallest basic localizer. That this localizer is the class of
functors inducing weak equivalences of classifying spaces is a theorem of Cisinski, not formalised
here. -/
theorem conjectureA : ConjectureA := fun _ hC ↦
  conjectureAFor_of_isCoherator isBasicLocalizer_Winfty hC

/-- **B implies A.** The conclusion is `conjectureA`, which needs no hypothesis; this is the short
direct argument. -/
theorem conjectureA_of_conjectureB (hB : ConjectureB) : ConjectureA := fun C hC ↦
  conjectureAFor_of_conjectureBFor isBasicLocalizer_Winfty hC (hB C hC)

end Results

end Literature.Alderliefste2612_06611
