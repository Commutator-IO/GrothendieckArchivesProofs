/-
Copyright (c) 2026 GrothendieckArchivesProofs contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GrothendieckArchivesProofs contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Sifted
public import Mathlib.CategoryTheory.Filtered.Final
import Grothendieck.Attr

/-!
# Alderliefste, hexagon:2611.01026: filtered = sifted with common successors

Alderliefste (AI-produced research programme; not checked by a human), hexagon:2611.01026,
version 4 (10 December 2026, https://hexagonmath.org/2611.01026v4), *Totally aspherical categories
need not have exact colimits*: Proposition 2.6 (`prop:sifted`), « A non-empty connected category is
filtered if and only if it is total and sifted », read in the TeX source posted on Hexagon.

Folder 158, pp. 52–53 and 70 (Pursuing derivators): Grothendieck asks whether a totally aspherical
(« total ») category, one all of whose final functors go to weakly contractible categories, is
filtered. The paper's proof of Proposition 2.6 uses totality only through one combinatorial
consequence (its Lemma 2.3 and Proposition 2.2): in the category of elements `(p, p)\Δ` of
`A(p, −) × A(p, −)`, which is an action component of `A`, any two objects have a common successor.
Weak contractibility and the homology of nerves are not in Mathlib, so this file proves the
proposition with that consequence as the hypothesis:

* `isFiltered_of_isSifted`: a sifted category in which every `(p, p)\Δ` has common successors is
  filtered;
* `commonSuccessors_of_isFiltered`: conversely, in a filtered category every `(p, p)\Δ` has common
  successors (and the category is sifted, `IsFiltered.isSifted`);
* `isFiltered_iff`: filtered ⇔ sifted and every `(p, p)\Δ` has common successors.

So « total ⇒ filtered » for sifted categories reduces to « total ⇒ common successors in action
components », which is the homological part of the paper (Lemma 2.3, through `H₁` and
Mayer–Vietoris).

## Discrepancies

None found.

## Not formalised

Totality itself (weak contractibility of nerves), Proposition 2.2 (total ⇔ every action component
weakly contractible), Lemma 2.3 (vanishing `H₁` gives common successors), quasi-filteredness, and
the paper's main examples (ordered two-graphs, the separation of filtered, exact and total).

## References

* A. Grothendieck, Pursuing Derivators (Les Dérivateurs), folder 158, pp. 52–53 and 70
* Alderliefste, hexagon:2611.01026v4, Proposition 2.6
* J. Adámek, J. Rosický, « On sifted colimits and generalized varieties », TAC 8 (2001)
-/

@[expose] public section

namespace Literature.Alderliefste2611_01026

open CategoryTheory Functor

universe v u

variable {A : Type u} [Category.{v} A]

/-- Any two objects of `D` have a common successor. -/
def CommonSuccessors (D : Type*) [Category D] : Prop :=
  ∀ x y : D, ∃ z : D, Nonempty (x ⟶ z) ∧ Nonempty (y ⟶ z)

/-- The object `(q, f, g)` of `(p, p)\Δ`. -/
abbrev pairArrow {p q : A} (f g : p ⟶ q) : StructuredArrow (p, p) (diag A) :=
  StructuredArrow.mk (Y := q) ((f, g) : (p, p) ⟶ (q, q))

/-- **Sifted with common successors ⇒ filtered** (Proposition 2.6, the direction from « total and
sifted »). -/
@[montpellier "158, 52–53"]
theorem isFiltered_of_isSifted [IsSifted A]
    (h : ∀ p : A, CommonSuccessors (StructuredArrow (p, p) (diag A))) : IsFiltered A := by
  have hne : Nonempty A := IsSifted.nonempty
  refine @IsFiltered.mk A _ ⟨fun a b => ?_, fun {p q} f g => ?_⟩ hne
  · have : Nonempty (StructuredArrow (a, b) (diag A)) :=
      (Final.out (F := diag A) (a, b)).is_nonempty
    obtain ⟨X⟩ := this
    exact ⟨X.right, X.hom.1, X.hom.2, trivial⟩
  · obtain ⟨z, ⟨m⟩, ⟨m'⟩⟩ := h p (pairArrow f g) (pairArrow f f)
    have hm := StructuredArrow.w m
    have hm' := StructuredArrow.w m'
    have h1 : f ≫ m.right = z.hom.1 := congrArg Prod.fst hm
    have h2 : g ≫ m.right = z.hom.2 := congrArg Prod.snd hm
    have h3 : f ≫ m'.right = z.hom.1 := congrArg Prod.fst hm'
    have h4 : f ≫ m'.right = z.hom.2 := congrArg Prod.snd hm'
    exact ⟨z.right, m.right, by rw [h1, h2, ← h3, h4]⟩

/-- **Filtered ⇒ common successors in `(p, p)\Δ`.** -/
theorem commonSuccessors_of_isFiltered [IsFiltered A] (p : A) :
    CommonSuccessors (StructuredArrow (p, p) (diag A)) := by
  intro x y
  set q := x.right
  set q' := y.right
  set a : q ⟶ IsFiltered.max q q' := IsFiltered.leftToMax q q'
  set b : q' ⟶ IsFiltered.max q q' := IsFiltered.rightToMax q q'
  set e1 := IsFiltered.coeqHom (x.hom.1 ≫ a) (y.hom.1 ≫ b)
  set e2 := IsFiltered.coeqHom (x.hom.2 ≫ a ≫ e1) (y.hom.2 ≫ b ≫ e1)
  have k1 : x.hom.1 ≫ a ≫ e1 ≫ e2 = y.hom.1 ≫ b ≫ e1 ≫ e2 := by
    simp only [← Category.assoc]
    rw [IsFiltered.coeq_condition (x.hom.1 ≫ a) (y.hom.1 ≫ b)]
  have k2 : x.hom.2 ≫ a ≫ e1 ≫ e2 = y.hom.2 ≫ b ≫ e1 ≫ e2 := by
    have := IsFiltered.coeq_condition (x.hom.2 ≫ a ≫ e1) (y.hom.2 ≫ b ≫ e1)
    simpa only [Category.assoc] using this
  refine ⟨pairArrow (x.hom.1 ≫ a ≫ e1 ≫ e2) (x.hom.2 ≫ a ≫ e1 ≫ e2),
    ⟨StructuredArrow.homMk (a ≫ e1 ≫ e2) ?_⟩, ⟨StructuredArrow.homMk (b ≫ e1 ≫ e2) ?_⟩⟩
  · rfl
  · exact Prod.ext k1.symm k2.symm

/-- **Proposition 2.6, in combinatorial form**: a category is filtered iff it is sifted and every
`(p, p)\Δ` has common successors. -/
@[montpellier "158, 52–53"]
theorem isFiltered_iff :
    IsFiltered A ↔ IsSifted A ∧ ∀ p : A, CommonSuccessors (StructuredArrow (p, p) (diag A)) :=
  ⟨fun _ => ⟨IsFiltered.isSifted, commonSuccessors_of_isFiltered⟩,
    fun ⟨_, h⟩ => isFiltered_of_isSifted h⟩

end Literature.Alderliefste2611_01026
