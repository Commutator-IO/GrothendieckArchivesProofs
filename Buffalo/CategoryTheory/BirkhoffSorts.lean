/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/

module

public import Buffalo.CategoryTheory.Birkhoff
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Set.Finite.Range
public import LeanPool.ManySortedBirkhoff.Counterexample
import Grothendieck.Attr

/-!
# Buffalo, topos theory: Birkhoff's theorem with infinitely many base objects

For a theory defined by finite products with infinitely many base objects, a class of models stable
under products, submodels and quotients need not be defined by equations, so that the entry
4gynb9uTEE4-24608 of `docs/buffalo-topos/index.tex` needs a hypothesis (one base object, or
stability under filtered unions). The counterexample is the empty structure on a sequence of base
objects: the theory `SortTheory` is the opposite of the category of finite sets over `ℕ`, its models
are the sequences of sets `(A_n)`, and the class is that of the sequences such that one of the `A_n`
is empty or all the `A_n` have at most one element. That a condition is needed for infinitely many
sorts is known (reference below); we do not know whether this example is in the literature.

The proofs are in lean-pool, project `ManySortedBirkhoff`, to which they were contributed from this
repository; this file keeps the names used here.

## References

* the Buffalo lectures on topos theory (1973), video `4gynb9uTEE4`, 6:37:33 and 6:50:08
* J. Adámek, J. Rosický, E. M. Vitale, *Birkhoff's variety theorem in many sorts*, Algebra
  Universalis 68 (2012)
-/

@[expose] public section

universe u

open CategoryTheory Limits Opposite Functor

namespace Buffalo.Topos.Envelope

noncomputable section

/-- The objects `X_{a(0)} × ⋯ × X_{a(k-1)}` of the theory of the sequences of objects `X_n`: the
finite sequences of integers. -/
@[reducible] alias SortTheory := LeanPool.ManySortedBirkhoff.SortTheory

abbrev SortTheory.len (self : SortTheory) :=
  @LeanPool.ManySortedBirkhoff.SortTheory.len self

abbrev SortTheory.sort (self : SortTheory) :=
  @LeanPool.ManySortedBirkhoff.SortTheory.sort self

alias SortTheory.instHasFiniteProducts :=
  LeanPool.ManySortedBirkhoff.SortTheory.instHasFiniteProducts
@[reducible] alias SortTheory.instSmallCategory :=
  LeanPool.ManySortedBirkhoff.SortTheory.instSmallCategory
alias SortTheory.mk := LeanPool.ManySortedBirkhoff.SortTheory.mk

namespace SortTheory

/-- An arrow `X_{a(0)} × ⋯ × X_{a(k-1)} ⟶ X_{b(0)} × ⋯ × X_{b(l-1)}` is a map `φ` from the indices
of `b` to those of `a` with `a ∘ φ = b`. -/
abbrev Hom (r s : SortTheory) :=
  LeanPool.ManySortedBirkhoff.SortTheory.Hom r s

abbrev Hom.map {r s : SortTheory} (self : Hom r s) :=
  @LeanPool.ManySortedBirkhoff.SortTheory.Hom.map _ _ self

theorem Hom.w {r s : SortTheory} (self : Hom r s) :
    type_of% (@LeanPool.ManySortedBirkhoff.SortTheory.Hom.w _ _ self) :=
  LeanPool.ManySortedBirkhoff.SortTheory.Hom.w self

alias Hom.ext := LeanPool.ManySortedBirkhoff.SortTheory.Hom.ext
alias Hom.ext_iff := LeanPool.ManySortedBirkhoff.SortTheory.Hom.ext_iff
alias Hom.mk := LeanPool.ManySortedBirkhoff.SortTheory.Hom.mk

/-- The base object `X_n`. -/
@[reducible] alias base := LeanPool.ManySortedBirkhoff.SortTheory.base

/-- The projections of `X_{a(0)} × ⋯ × X_{a(k-1)}`. -/
abbrev proj (r : SortTheory) (i : Fin r.len) : r ⟶ base (r.sort i) :=
  LeanPool.ManySortedBirkhoff.SortTheory.proj r i

/-- The object `a` is the product of the `X_{a(i)}`: `SortTheory` is a theory with base objects the
`X_n`. -/
abbrev isLimitProj (r : SortTheory) : IsLimit (Fan.mk r r.proj) :=
  LeanPool.ManySortedBirkhoff.SortTheory.isLimitProj r

section Products

variable {n : ℕ} (X : Fin n → SortTheory)

/-- The bijection of the indices of the concatenated sequence with those of the sequences. -/
abbrev prodEquiv : (Σ j : Fin n, Fin (X j).len) ≃ Fin (Fintype.card (Σ j : Fin n, Fin (X j).len)) :=
  LeanPool.ManySortedBirkhoff.SortTheory.prodEquiv X

/-- The product of a finite family of objects: the concatenated sequence. -/
abbrev prodFan : Fan X := LeanPool.ManySortedBirkhoff.SortTheory.prodFan X

/-- The concatenated sequence is the product. -/
abbrev isLimitProdFan : IsLimit (prodFan X) :=
  LeanPool.ManySortedBirkhoff.SortTheory.isLimitProdFan X

end Products

/-- The class of the models `(A_n)` such that some `A_n` is empty or that all the `A_n` have at most
one element. -/
@[reducible] alias smallClass := LeanPool.ManySortedBirkhoff.SortTheory.smallClass

alias isModel_piFunctor := LeanPool.ManySortedBirkhoff.SortTheory.isModel_piFunctor

/-- This class is stable under products, submodels and quotients. -/
alias smallClass_isBirkhoffClass :=
  LeanPool.ManySortedBirkhoff.SortTheory.smallClass_isBirkhoffClass

/-- The representable model `Hom(r, -)` is in the class: only finitely many sorts occur in `r`. -/
theorem smallClass_coyoneda (r : SortTheory) : smallClass (coyoneda.obj (op r)) :=
  LeanPool.ManySortedBirkhoff.SortTheory.smallClass_coyoneda r

/-- The model all the terms of which are the set with two elements. -/
@[reducible] alias boolModel := LeanPool.ManySortedBirkhoff.SortTheory.boolModel

alias isModel_boolModel := LeanPool.ManySortedBirkhoff.SortTheory.isModel_boolModel

/-- Birkhoff's theorem fails for infinitely many base objects (4gynb9uTEE4-24608, 6:50:08): the
class `smallClass` of models of the theory of the sequences of objects is stable under products,
submodels and quotients, every equation satisfied by its members is trivial, hence satisfied by
all models, but it does not contain all the models. -/
@[buffalo "4gynb9uTEE4-24608"]
theorem birkhoff_fails_infinitely_many_sorts : IsBirkhoffClass smallClass ∧
    (∀ {r s : SortTheory} (f g : r ⟶ s), IsEquation smallClass f g → f = g) ∧
    IsModel boolModel ∧ ¬ smallClass boolModel :=
  LeanPool.ManySortedBirkhoff.SortTheory.birkhoff_fails_infinitely_many_sorts

end SortTheory

end

end Buffalo.Topos.Envelope
