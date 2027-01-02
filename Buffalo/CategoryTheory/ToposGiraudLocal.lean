/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.PseudoToposLocal

/-!
# Local arguments in a category satisfying Giraud's axioms

This file contains the lemmas, which are ours, used in
`Buffalo.CategoryTheory.ToposGiraudConverse` for Giraud's theorem. They hold without the axiom on
generators: the proofs are in `Buffalo.CategoryTheory.PseudoToposLocal`.

## Main results

* `GiraudAxioms.balanced`: a monomorphism which is an epimorphism is an isomorphism;
* `GiraudAxioms.exists_factor`: every morphism is a quotient by an effective equivalence relation
  followed by a monomorphism;
* `GiraudAxioms.cover_of_epi`: the epimorphisms are universal;
* `GiraudAxioms.glue`: gluing of morphisms along an epimorphic family.

## References

* the Buffalo lectures on topos theory (1973), video `URU5jgTvjhU`, 9:46:33–9:53:11
-/

@[expose] public section

universe v u

open CategoryTheory Limits

namespace Buffalo.Topos.Exactness

open Buffalo.Topos.Part02

variable {E : Type u} [Category.{v} E]

section Coproducts

variable [HasFiniteLimits E] (hE : GiraudAxioms E)

include hE

/-- The decomposition of an object above a coproduct. -/
lemma GiraudAxioms.decomp {ι : Type v} {Ys : ι → E} {c : Cofan Ys} (hc : IsColimit c) {Z : E}
    (a : Z ⟶ c.pt) :
    Nonempty (IsColimit (Cofan.mk Z fun j => pullback.fst a (c.inj j))) :=
  hE.toPseudo.decomp hc a

/-- Two morphisms are equal if they are so on the pieces of a decomposition. -/
lemma GiraudAxioms.decomp_ext {ι : Type v} {Ys : ι → E} {c : Cofan Ys} (hc : IsColimit c)
    {Z T : E} (a : Z ⟶ c.pt) {u v : Z ⟶ T}
    (h : ∀ j {P : E} (g : P ⟶ Z) (g' : P ⟶ Ys j), g ≫ a = g' ≫ c.inj j → g ≫ u = g ≫ v) :
    u = v :=
  hE.toPseudo.decomp_ext hc a h

omit [HasFiniteLimits E] in
/-- Two morphisms from the source of `a` and `b`, which land in distinct summands, are equal. -/
lemma GiraudAxioms.eq_of_ne {ι : Type v} {Ys : ι → E} {c : Cofan Ys} (hc : IsColimit c)
    {i j : ι} (hij : i ≠ j) {Z T : E} {a : Z ⟶ Ys i} {b : Z ⟶ Ys j}
    (h : a ≫ c.inj i = b ≫ c.inj j) (u v : Z ⟶ T) : u = v :=
  hE.toPseudo.eq_of_ne hc hij h u v

end Coproducts

variable [HasFiniteLimits E] (hE : GiraudAxioms E)

include hE

/-- In a category satisfying Giraud's axioms, a monomorphism which is an epimorphism is an
isomorphism. -/
theorem GiraudAxioms.balanced {A X : E} (m : A ⟶ X) [Mono m] [Epi m] : IsIso m :=
  hE.toPseudo.balanced m

/-- The quotient by an equivalence relation is a cover. -/
lemma GiraudAxioms.cover_quotient {R Y : E} {r₁ r₂ : R ⟶ Y} (hr : IsEquivRel r₁ r₂)
    {c : Cofork r₁ r₂} (hc : IsColimit c) : IsCover fun _ : Unit => c.π :=
  hE.toPseudo.cover_quotient hr hc

/-- Every morphism `p` is the composite of a cover `q` and a monomorphism; a morphism from the
source of `p` which has the same value on two elements with the same image by `p` factors through
`q`. -/
theorem GiraudAxioms.exists_factor {Y X : E} (p : Y ⟶ X) :
    ∃ (Q : E) (q : Y ⟶ Q) (m : Q ⟶ X), q ≫ m = p ∧ Mono m ∧ (IsCover fun _ : Unit => q) ∧
      ∀ {T : E} (t : Y ⟶ T), (∀ {Z : E} (a b : Z ⟶ Y), a ≫ p = b ≫ p → a ≫ t = b ≫ t) →
        ∃ t' : Q ⟶ T, q ≫ t' = t :=
  hE.toPseudo.exists_factor p

/-- The epimorphisms are covers. -/
theorem GiraudAxioms.cover_of_epi {Y X : E} (p : Y ⟶ X) [Epi p] : IsCover fun _ : Unit => p :=
  hE.toPseudo.cover_of_epi p

/-- A jointly epimorphic family is a cover. -/
theorem GiraudAxioms.cover_of_jointlyEpi {κ : Type v} {Ys : κ → E} {X : E} (g : ∀ j, Ys j ⟶ X)
    (hg : ∀ {T : E} (u v : X ⟶ T), (∀ j, g j ≫ u = g j ≫ v) → u = v) : IsCover g :=
  hE.toPseudo.cover_of_jointlyEpi g hg

/-- Gluing of morphisms along a jointly epimorphic family. -/
theorem GiraudAxioms.glue {κ : Type v} {Ys : κ → E} {X : E} (g : ∀ j, Ys j ⟶ X)
    (hg : ∀ {T : E} (u v : X ⟶ T), (∀ j, g j ≫ u = g j ≫ v) → u = v) {T : E} (x : ∀ j, Ys j ⟶ T)
    (hx : ∀ j k {P : E} (a : P ⟶ Ys j) (b : P ⟶ Ys k), a ≫ g j = b ≫ g k → a ≫ x j = b ≫ x k) :
    ∃ t : X ⟶ T, ∀ j, g j ≫ t = x j :=
  hE.toPseudo.glue g hg x hx

end Buffalo.Topos.Exactness
