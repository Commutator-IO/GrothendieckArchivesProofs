/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.Order.Concept
public import Mathlib.Order.Heyting.Regular
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import Grothendieck.Attr

/-!
# Folder 156-7, page 98: the supports are not the regular elements of a Heyting algebra

On page 98 of chapter VII (« Analysis situs (troisième mouture) », 23–26 June 1986) the path
`A' — A — B — B'`, with disjointness read as adjacency, refutes the Lemme 3 of page 97, which is
the orthomodular law (« Rideau… »); this is `Folder156_7.path_lemma3_false` on sets. The
supports, the parts `S = ∁ ∁ S`, are the extents of the concept lattice of the relation.

Here the consequence used in the context article: the supports of this graph do not form a
distributive lattice, so they are not order-isomorphic to the regular elements (the fixed points
of `¬¬`) of any Heyting algebra, which always form a Boolean algebra (Mathlib's
`Heyting.Regular`). In particular they are not the double-negation closed parts of a locale, nor
the `¬¬`-closed subobjects of an object of a topos, although the supports are defined, like
them, by taking twice a complement.

## Main statements

* `not_orthomodular`: the computation of page 98 in the concept lattice;
* `not_distrib`: the supports are not distributive;
* `not_regular`: no order isomorphism with `Heyting.Regular H`, for any Heyting algebra `H`.

The last two statements, and the comparison with double negation, are the edition's.

## References

* A. Grothendieck, *Vers une géométrie des formes*, chapter VII, Folder 156-7, pp. 97–98
* B. Ganter, R. Wille, *Formal Concept Analysis*, Springer, 1999 (concept lattices of a relation)
-/

@[expose] public section

namespace Grothendieck.Folder156_7.Regular

open Order
/-- The graph of 156-7, p. 98: the chain `A' — A — B — B'`, vertices `0 = A'`, `1 = A`,
`2 = B`, `3 = B'`. Adjacency is the disjointness relation `∥`. -/
def adj : Fin 4 → Fin 4 → Prop := fun x y ↦
  (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) ∨ (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1) ∨
  (x = 2 ∧ y = 3) ∨ (x = 3 ∧ y = 2)

/-- Supports are the closed sets for `S ↦ ∁ ∁ S`, with `∁ S` the vertices adjacent to all of
`S`; since `adj` is symmetric they are the extents of the concept lattice of `adj`. -/
abbrev Supp := Concept (Fin 4) (Fin 4) adj

/-- `supp A = {A}`, with complement `{A', B}`. -/
def sA : Supp := ⟨{1}, {0, 2}, by ext x; fin_cases x <;> simp [upperPolar, adj],
  by ext x; fin_cases x <;> simp [lowerPolar, adj]⟩

/-- `supp B = {B}`. -/
def sB : Supp := ⟨{2}, {1, 3}, by ext x; fin_cases x <;> simp [upperPolar, adj],
  by ext x; fin_cases x <;> simp [lowerPolar, adj]⟩

/-- `∁ supp A = {A', B}`. -/
def cA : Supp := ⟨{0, 2}, {1}, by ext x; fin_cases x <;> simp [upperPolar, adj],
  by ext x; fin_cases x <;> simp [lowerPolar, adj]⟩

lemma cA_extent_eq_sA_intent : cA.extent = sA.intent := rfl

lemma sB_le_cA : sB ≤ cA := by
  change sB.extent ⊆ cA.extent
  intro x hx; simp_all [sB, cA]

lemma extent_sup (c d : Supp) : (c ⊔ d).extent = lowerPolar adj (c.intent ∩ d.intent) := by
  rw [← Concept.intent_sup, Concept.lowerPolar_intent]

/-- Lemme 3 of 156-7, p. 97 (the orthomodular law) fails, as p. 98 says:
`supp B ≤ ∁ supp A` but `(supp A ∨ supp B) ∧ ∁ supp A = ∁ supp A ≠ supp B`. -/
@[montpellier "156-7, 97–98"]
theorem not_orthomodular : sB ≤ cA ∧ (sA ⊔ sB) ⊓ cA ≠ sB := by
  refine ⟨sB_le_cA, fun h ↦ ?_⟩
  have := congrArg Concept.extent h
  rw [Concept.extent_inf, extent_sup] at this
  have h0 : (0 : Fin 4) ∈ lowerPolar adj (sA.intent ∩ sB.intent) ∩ cA.extent := by
    refine ⟨?_, by simp [cA]⟩
    intro b hb; simp [sA, sB] at hb; omega
  rw [this] at h0; simp [sB] at h0

/-- The supports of p. 98 do not form a distributive lattice. -/
theorem not_distrib : cA ⊓ (sA ⊔ sB) ≠ cA ⊓ sA ⊔ cA ⊓ sB := by
  intro h
  have := congrArg Concept.extent h
  rw [Concept.extent_inf, extent_sup, extent_sup, Concept.intent_inf, Concept.intent_inf]
    at this
  have h0 : (0 : Fin 4) ∈ cA.extent ∩ lowerPolar adj (sA.intent ∩ sB.intent) := by
    refine ⟨by simp [cA], ?_⟩
    intro b hb; simp [sA, sB] at hb; omega
  rw [this] at h0
  have h3 : (3 : Fin 4) ∈ upperPolar adj (cA.extent ∩ sA.extent) ∩
      upperPolar adj (cA.extent ∩ sB.extent) := by
    constructor
    · intro a ha; simp [cA, sA] at ha
    · intro a ha; simp [cA, sB] at ha; simp [ha, adj]
  have := h0 h3
  simp [adj] at this

/-- Hence the supports are not, as an ordered set, the regular (`¬¬`-fixed) elements of any
Heyting algebra: those always form a Boolean algebra (`Heyting.Regular`), which is
distributive. In particular they are not the double-negation closed parts of a locale or of
the subobjects of an object of a topos. -/
theorem not_regular (H : Type*) [HeytingAlgebra H] : IsEmpty (Supp ≃o Heyting.Regular H) := by
  refine ⟨fun e ↦ not_distrib (e.injective ?_)⟩
  rw [e.map_inf, e.map_sup, e.map_sup, e.map_inf, e.map_inf, inf_sup_left]

end Grothendieck.Folder156_7.Regular
