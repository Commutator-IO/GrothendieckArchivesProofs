/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.CategoryTheory.Localization.Predicate
public import Mathlib.Topology.Category.TopCat.Sphere
public import Mathlib.Topology.Homotopy.HomotopyGroup
public import LeanPool.GrothendieckElementaryExpansion.ElementaryExpansion
import Grothendieck.Attr

/-!
# c:hh: the homotopy hypothesis for Grothendieck ∞-groupoids, and Henry's elementary expansions

Conjecture c:hh of the note on the open problems of the Montpellier notes
(`docs/problems/article.tex`; folder 134-2, pp. 42–46, 48–51, 145–149, 167–170, letters to Breen
of 1975): `∞`-groupoids, up to weak equivalence, are the same as homotopy types. For
Grothendieck's globular `∞`-groupoids in Maltsiniotis's formulation (the models of a coherator),
Ara's form of it says that the functor `Π_∞` from spaces to `∞`-groupoids induces an equivalence
of the categories localised at the weak equivalences. Henry reduced it, for a fixed coherator, to
one statement on elementary expansions (Henry 2016, Conj. 5.3.3 and Cor. 5.3.13).

Globular theories, coherators, their models, the disks `D_n` with the source inclusions
`J_n : D_n → D_{n+1}`, cellular models and weak equivalences of models (bijections on components
and on all based homotopy quotients) are those of lean-pool's
`LeanPool.GrothendieckElementaryExpansion` (namespace `OAI.Grothendieck`, imported from
`openai/math`, lean-pool PR 1492).

## Main definitions

* `ElementaryExpansionFor C hC`, `ElementaryExpansion`: Henry's statement, for one coherator and
  for all of them. For a coherator `C`, a cellular model `X` and a
  pushout square `a : D_n → X`, `J_n`, `i : X → Y`, `b : D_{n+1} → Y` (adding to `X` a new
  `n`-cell parallel to the `n`-cell `a` and an `(n+1)`-cell from `a` to it), `i` is a weak
  equivalence. Status: **proved** (`elementaryExpansion`), by lean-pool's
  `OAI.Grothendieck.elementary_expansion`, machine-checked in lean-pool.
* `IsWeakHomotopyEquivalence`, `topWeakEquivalences`: weak homotopy equivalences of spaces, on
  Mathlib's cubical homotopy groups.
* `hemisphere`, `DiskRealization`: a realisation of a globular theory in spaces that sends the
  globular sums to pushouts and the globes to the disks `D^n` with their hemisphere inclusions
  (Ara 2013, Examples 1.5.2); `piInfty R : TopCat ⥤ C.Model` is the functor `Π_∞^R`,
  `X ↦ Hom(R(-), X)`.
* `HomotopyHypothesisFor C hC R`, `HomotopyHypothesis`: `Π_∞^R` composed with the localisation of
  the models at their weak equivalences is a localisation of `TopCat` at the weak homotopy
  equivalences. Status: open. An OpenAI preprint of 24 September 2026, not peer-reviewed,
  announces a proof for the coherators of the Ara–Henry convention; only the elementary-expansion
  step is formalised.
* `HenryReduction`: for every coherator `C`, `ElementaryExpansionFor C hC` implies
  `HomotopyHypothesisFor C hC R` for every `R`, Henry's Cor. 5.3.13 coherator by coherator, stated
  as a `Prop`; none of Henry's argument is in it. Status: open in Lean. Since the elementary
  expansions hold for every coherator, it implies `HomotopyHypothesis`
  (`homotopyHypothesis_of_henryReduction`).

## What is proved, exactly

`OAI.Grothendieck.elementary_expansion` has four hypotheses, all of them explicit: `C` is a
coherator (`IsCoherator`: `C` has a cellular presentation, a sequence of free extensions by
fillers of admissible pairs starting from an initial theory, and every admissible pair, two
parallel maps `D_n → S` with `S` of height at most `n + 1`, has a filler in `C`); `X` is cellular
(`IsCellular`: a transfinite composite of boundary attachments starting from an initial model); the
square is a pushout of models; `n` is arbitrary. Nothing is assumed beyond these hypotheses: the
existence of coherators, the comparison with spaces and the deduction of the homotopy hypothesis
are not part of it. Its conclusion `WeakEquivalence hC i` is a bijection on components and on the
based homotopy quotients of every dimension at every base point; these quotients are groups and a
weak equivalence induces isomorphisms of them (`homotopyGroupIsoOfWeakEquivalence`, lean-pool).

## Choices

* `C.IsCoherator` is lean-pool's, with the admissibility condition by height (the convention that
  lean-pool's card calls Ara–Henry's); it is not Maltsiniotis's original condition on all parallel
  pairs, and the statements here are about the coherators of this convention.
* The homotopy hypothesis is stated in universe `0` (spaces in `TopCat.{0}`, theories and models in
  `Type`), and for every disk realisation `R`.
* The disks and hemisphere inclusions are written here on Mathlib's `TopCat.disk`, after lean-pool's
  `LeanPool.GrothendieckInfinityGroupoids.Basic`, which this file does not import (that module stops
  on a deprecated name under the Mathlib of this repository).

## References

* the note on the open problems (`docs/problems/article.tex`), conjecture c:hh
* A. Grothendieck, folder 134-2, pp. 42–46 (letter to Breen of 5 February 1975)
* D. Ara, « On the homotopy theory of Grothendieck ∞-groupoids », J. Pure Appl. Algebra 217 (2013),
  1237–1278, arXiv:1206.2941
* S. Henry, « Algebraic models of homotopy types and the homotopy hypothesis », 2016,
  arXiv:1609.04622, Conj. 5.3.3, Cor. 5.3.13
* OpenAI, `openai/math` (commit 25d68c0), preprint of 24 September 2026, not peer-reviewed; its Lean
  files in lean-pool, `LeanPool/GrothendieckElementaryExpansion`, machine-checked there
-/

@[expose] public section

universe v

open CategoryTheory Limits Topology.Homotopy
open OAI.Grothendieck

namespace OpenProblems.InfinityGroupoids

/-! ## Henry's elementary expansions -/

/-- **Henry's elementary-expansion statement for a coherator `C`** (Henry 2016, Conj. 5.3.3): in a
pushout square of models of `C`
```
D_n ──a──> X
 │J_n      │i
 v         v
D_{n+1} ─b─> Y
```
with `X` cellular, `i` is a weak equivalence.

Status: proved for every coherator of lean-pool's convention, `elementaryExpansion`. -/
def ElementaryExpansionFor (C : GlobularTheory.{v}) (hC : C.IsCoherator) : Prop :=
  ∀ (X : C.Model), X.IsCellular →
    ∀ (n : ℕ) (a : GlobularTheory.Model.disk C n ⟶ X) (Y : C.Model) (i : X ⟶ Y)
      (b : GlobularTheory.Model.disk C (n + 1) ⟶ Y),
      IsPushout a (GlobularTheory.Model.J C n) i b → GlobularTheory.Model.WeakEquivalence hC i

/-- **Henry's elementary-expansion statement** (Henry 2016, Conj. 5.3.3), for every coherator of
lean-pool's convention.

Status: proved, `elementaryExpansion`. -/
def ElementaryExpansion : Prop :=
  ∀ (C : GlobularTheory.{v}) (hC : C.IsCoherator), ElementaryExpansionFor C hC

/-- Henry's statement holds: lean-pool's `OAI.Grothendieck.elementary_expansion` (lean-pool PR
1492, from `openai/math`). -/
theorem elementaryExpansion : ElementaryExpansion.{v} :=
  fun C hC X hX n a Y i b square => elementary_expansion C hC X hX n a Y i b square

/-! ## Spaces -/

section Spaces

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The map `π_0(X) → π_0(Y)` induced by a continuous map. -/
def zerothHomotopyMap (f : C(X, Y)) : ZerothHomotopy X → ZerothHomotopy Y :=
  Quotient.map (sa := pathSetoid X) (sb := pathSetoid Y) f fun _ _ h => h.map f.continuous

/-- The map `π_n(X, x) → π_n(Y, f x)` induced by a continuous map, on Mathlib's cubical homotopy
groups. -/
def homotopyGroupMap (f : C(X, Y)) (n : ℕ) (x : X) :
    HomotopyGroup (Fin n) X x → HomotopyGroup (Fin n) Y (f x) :=
  Quotient.map (fun p => ⟨f.comp p.val, fun y hy => congrArg f (p.property y hy)⟩)
    fun _ _ h => h.comp_continuousMap f

/-- A **weak homotopy equivalence**: a bijection on path components and on every homotopy group
at every base point. -/
def IsWeakHomotopyEquivalence (f : C(X, Y)) : Prop :=
  Function.Bijective (zerothHomotopyMap f) ∧
    ∀ (x : X) (n : ℕ), Function.Bijective (homotopyGroupMap f n x)

end Spaces

/-- The weak homotopy equivalences, as a class of morphisms of `TopCat`. -/
def topWeakEquivalences : MorphismProperty TopCat.{0} :=
  fun _ _ f => IsWeakHomotopyEquivalence f.hom

/-! ## Disks and the functor `Π_∞` -/

/-- The point `(x, ±√(1 - ‖x‖²))` of `ℝ^{n+1}`: sign `+` for `ε = false` (source), `-` for
`ε = true` (target) (Ara 2013, Examples 1.5.2). -/
noncomputable def hemiPoint (n : ℕ) (ε : Bool) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (fun i => x i)
    ((bif ε then -1 else 1) * Real.sqrt (1 - ‖x‖ ^ 2)))

theorem norm_hemiPoint_le (n : ℕ) (ε : Bool) {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ ≤ 1) :
    ‖hemiPoint n ε x‖ ≤ 1 := by
  have h0 : 0 ≤ 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  have hs : ((bif ε then (-1 : ℝ) else 1) * Real.sqrt (1 - ‖x‖ ^ 2)) ^ 2 = 1 - ‖x‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt h0]
    cases ε
    · rw [Bool.cond_false, one_pow, one_mul]
    · rw [Bool.cond_true, neg_one_sq, one_mul]
  have hsq : ‖hemiPoint n ε x‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc]
    simp only [hemiPoint, PiLp.toLp_apply, Fin.snoc_castSucc, Fin.snoc_last]
    rw [hs, ← EuclideanSpace.real_norm_sq_eq]
    ring
  nlinarith [norm_nonneg (hemiPoint n ε x)]

theorem continuous_hemiPoint (n : ℕ) (ε : Bool) : Continuous (hemiPoint n ε) := by
  unfold hemiPoint
  fun_prop

/-- The hemisphere inclusion `D^n → D^{n+1}` of side `ε` on Mathlib's disks. -/
noncomputable def hemisphere (n : ℕ) (ε : Bool) : TopCat.disk.{0} n ⟶ TopCat.disk.{0} (n + 1) :=
  TopCat.ofHom
    ⟨ULift.map (fun p : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 =>
        (⟨hemiPoint n ε p.val, mem_closedBall_zero_iff.2
          (norm_hemiPoint_le n ε (mem_closedBall_zero_iff.1 p.property))⟩ :
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)),
      continuous_uliftMap _
        (Continuous.subtype_mk ((continuous_hemiPoint n ε).comp continuous_subtypeVal) _)⟩

/-- A **disk realisation** of a globular theory `C` in spaces: a functor `R` from `C` to `TopCat`
that sends the globular sums to pushouts, the `n`-globe to the disk `D^n`, and the source and
target inclusions of the globes to the hemisphere inclusions (Ara 2013, §5). -/
structure DiskRealization (C : GlobularTheory.{0}) where
  /-- The realisation functor. -/
  functor : C.Obj ⥤ TopCat.{0}
  sums : ∀ (S : Shape) (b h : ℕ) (hl : b < S.1) (hr : b < h),
    IsPushout (functor.map (C.toTheoryData.arity.map (S.seam hl)))
      (functor.map (C.toTheoryData.arity.map (Shape.face hr false)))
      (functor.map (C.toTheoryData.arity.map (S.inl b h hl hr)))
      (functor.map (C.toTheoryData.arity.map (S.inr b h hl hr)))
  /-- The realisation of the `n`-globe is the disk `D^n`. -/
  disk : ∀ n, functor.obj (C.globes.obj (Globe.mk n)) ≅ TopCat.disk.{0} n
  face : ∀ (n : ℕ) (ε : Bool),
    functor.map (C.globes.map (Globe.face (Nat.lt_succ_self n) ε)) ≫ (disk (n + 1)).hom =
      (disk n).hom ≫ hemisphere n ε

/-- The model `Hom(R(-), X)` of `C` attached to a space `X`. -/
noncomputable def piInftyObj {C : GlobularTheory.{0}} (R : DiskRealization C) (X : TopCat.{0}) :
    C.Model where
  presheaf := R.functor.op ⋙ yoneda.obj X
  sums S b h hl hr := ((R.sums S b h hl hr).op.map (yoneda.obj X)).flip

/-- **The functor `Π_∞^R`** from spaces to models of `C`, `X ↦ Hom(R(-), X)`. -/
noncomputable def piInfty {C : GlobularTheory.{0}} (R : DiskRealization C) :
    TopCat.{0} ⥤ C.Model where
  obj X := piInftyObj R X
  map f := Functor.whiskerLeft R.functor.op (yoneda.map f)
  map_id X := (congrArg (Functor.whiskerLeft R.functor.op) (yoneda.map_id X)).trans
    (Functor.whiskerLeft_id' R.functor.op)
  map_comp f g := (congrArg (Functor.whiskerLeft R.functor.op) (yoneda.map_comp f g)).trans
    (Functor.whiskerLeft_comp R.functor.op _ _)

/-- The weak equivalences of models of a coherator, as a class of morphisms. -/
def modelWeakEquivalences {C : GlobularTheory.{v}} (hC : C.IsCoherator) :
    MorphismProperty C.Model :=
  fun _ _ f => GlobularTheory.Model.WeakEquivalence hC f

/-! ## The homotopy hypothesis -/

/-- **The homotopy hypothesis for `C` and `R`** (Ara's form): `Π_∞^R`, followed by the
localisation of the models of `C` at their weak equivalences, is a localisation of `TopCat` at the
weak homotopy equivalences; that is, `Π_∞^R` sends weak homotopy equivalences to weak equivalences
and induces an equivalence `Ho(Top) ≌ Ho(C-Mod)`.

Status: open (see `HomotopyHypothesis`). -/
def HomotopyHypothesisFor (C : GlobularTheory.{0}) (hC : C.IsCoherator) (R : DiskRealization C) :
    Prop :=
  (piInfty R ⋙ (modelWeakEquivalences hC).Q).IsLocalization topWeakEquivalences

/-- **c:hh, the homotopy hypothesis** (folder 134-2, pp. 42–46): for every coherator `C` of
lean-pool's convention and every disk realisation `R` of `C`, `Π_∞^R` induces an equivalence
between the homotopy category of spaces and that of the models of `C`.

Status: open. Announced for the coherators of the Ara–Henry convention by an OpenAI preprint of
24 September 2026, not peer-reviewed; its elementary-expansion step is `elementaryExpansion`,
machine-checked in lean-pool; the deduction (Henry 2016, Cor. 5.3.13) and the comparison with
spaces are not formalised here. A separate Lean development
(https://github.com/cadamcat/homotopy-hypothesis-lean4, version 1.0.0, Lean v4.34.1) states a
theorem for the same coherators which would give this one after a translation of the realisations;
we read its statement, and neither compiled nor imported it. -/
@[montpellier "134-2, 42–46"]
def HomotopyHypothesis : Prop :=
  ∀ (C : GlobularTheory.{0}) (hC : C.IsCoherator) (R : DiskRealization C),
    HomotopyHypothesisFor C hC R

/-- **Henry's reduction** (Henry 2016, Cor. 5.3.13), coherator by coherator: for every
coherator `C` of lean-pool's convention, if the elementary expansions of `C` are weak equivalences,
then the homotopy hypothesis holds for `C` and every disk realisation `R`.

This states Henry's deduction as a `Prop`; it contains none of his argument.

Status: open in Lean. -/
def HenryReduction : Prop :=
  ∀ (C : GlobularTheory.{0}) (hC : C.IsCoherator), ElementaryExpansionFor C hC →
    ∀ R : DiskRealization C, HomotopyHypothesisFor C hC R

/-- Since `ElementaryExpansionFor C hC` holds for every coherator (`elementaryExpansion`), Henry's
reduction implies the homotopy hypothesis. -/
theorem homotopyHypothesis_of_henryReduction (h : HenryReduction) : HomotopyHypothesis :=
  fun C hC R => h C hC (elementaryExpansion C hC) R

end OpenProblems.InfinityGroupoids
