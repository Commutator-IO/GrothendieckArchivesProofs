/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.Order.Folder156_7Ficelle

/-!
# Folder 156-7: the supports of the grids `m × n` are neither modular nor orthomodular

The finding `156-7-two-strand-supports-not-distributive` (issue
Commutator-IO/grothendieck-project#247) states, as the edition's own computation and not on the
pages 81–83, that on the finite grids `m × n` with `m, n ≥ 2` other than `2 × 2` the lattice of
supports of the two-strand string is neither modular nor orthomodular. The supports are the
concepts of strict comparability on `I × I'` (`Supports`, `Folder156_7Ficelle.lean`), with the
orthocomplement `A ↦ A^⊥` (`orth`); « orthomodular » is the orthomodular law for this
orthocomplement: `a ≤ b → a ∨ (b ∧ a^⊥) = b`. `Folder156_7Ficelle.lean` proves the claim on the
`5 × 5` grid only; this file proves it for every `m × n`, and shows that the `2 × 2` grid is a
genuine exception: its lattice of supports is distributive. All of this is the edition's
complement, not on the pages.

**The witness.** For two adjacent lieux on an antidiagonal, `z = (x, y)` and `z' = (x', y')` with
`x ⋖ x'` in `I` and `y' ⋖ y` in `I'` (each covers the other), the support `b = A_z ∨ A_{z'}`
contains no lieu strictly comparable to `z`, so `b ∧ A_z^⊥ = ∅`, whatever the chains. If moreover
`z` is not an anti-corner (`x` least and `y` greatest), then `z' ∉ A_z`, so `A_z < b` while
`A_z ∨ (b ∧ A_z^⊥) = A_z`: the orthomodular law fails, and so does the modular law, since
`A_z ∨ A_z^⊥` is the greatest support. On `Fin m × Fin n` take `z = (0, 1)`, `z' = (1, 0)` when
`n ≥ 3`, and `z = (1, 1)`, `z' = (2, 0)` when `m ≥ 3`. On `2 × 2` the only such pair is
`(0, 1)`, `(1, 0)`, and `(0, 1)` is an anti-corner. The corner triple of the `5 × 5` check
(`(1, 3)`, `(3, 1)`) is not adjacent; adjacency is what makes the witness uniform.

## Main results

* `sup_lieu_inf_orth_eq_bot`: `(A_z ∨ A_{z'}) ∧ A_z^⊥ = ⊥` for `x ⋖ x'`, `y' ⋖ y`;
* `sup_lieu_ne_lieu`: `A_z ∨ A_{z'} ≠ A_z` when `z` is not an anti-corner;
* `not_orthomodular_of_covBy`, `not_modular_of_covBy`: for any two chains carrying such a pair,
  the supports are neither orthomodular nor modular;
* `grid_not_orthomodular`, `grid_not_modular`: the claim of the finding, for `Fin m × Fin n`
  with `2 ≤ m`, `2 ≤ n`, `(m, n) ≠ (2, 2)`;
* `fin2_inf_sup_le`, `fin2_isModularLattice`, `fin2_orthomodular`: the `2 × 2` supports are
  distributive, hence modular and orthomodular;
* `grid_isModularLattice_iff`, `grid_orthomodular_iff`: for `m, n ≥ 2`, the supports of
  `m × n` are modular, or orthomodular, exactly when `m = n = 2`.

## Not formalised

The witness needs covering pairs, so it says nothing about dense chains: whether the supports of
`]0, 1[ × ]0, 1[` are orthomodular or modular is left open (with these `z`, `z'` replaced by
non-adjacent ones, the lieux `(x, q)` with `y' < q < y` lie in `A_z ∨ A_{z'}` and are comparable
to `z`). The grids with a side `1` (a chain, where all parts are supports) are not treated, nor
the reading of `<` strict on both coordinates beyond the `5 × 5` grid.

## References

* A. Grothendieck, *Vers une géométrie des formes*, chapter VII, « Analysis situs (troisième
  mouture) » (23–26 June 1986), Folder 156-7, pp. 81–83 (finding
  `156-7-two-strand-supports-not-distributive`)
* B. Ganter, R. Wille, *Formal Concept Analysis*, Springer, 1999 (concept lattices of a relation)
-/

@[expose] public section

namespace Grothendieck.Folder156_7

open Set

section Ficelle

variable {I I' : Type*} [LinearOrder I] [LinearOrder I']

theorem mem_intent_lieu {z w : I × I'} : w ∈ (lieu z).intent ↔ nested z w := by
  simp [lieu, mem_upperPolar_iff]

variable {x x' : I} {y y' : I'}

/-- For two adjacent lieux `z = (x, y)`, `z' = (x', y')` on an antidiagonal (`x ⋖ x'`,
`y' ⋖ y`), no lieu of `A_z ∨ A_{z'}` is strictly comparable to `z`:
`(A_z ∨ A_{z'}) ∧ A_z^⊥ = ⊥`. -/
theorem sup_lieu_inf_orth_eq_bot (hx : x ⋖ x') (hy : y' ⋖ y) :
    (lieu (x, y) ⊔ lieu (x', y')) ⊓ orth (lieu (x, y)) = ⊥ := by
  refine Concept.ext ?_
  rw [Concept.extent_inf, extent_bot_supports, eq_empty_iff_forall_notMem]
  rintro ⟨p, q⟩ ⟨hw, hzw⟩
  have hu := mem_extent_lieu_sup_lieu.1 hw
  have hzw : nested (x, y) (p, q) := mem_intent_lieu.1 hzw
  by_cases h' : nested (x', y') (p, q)
  · exact not_nested_self _ (hu _ hzw h')
  have hx1 := hx.lt
  have hy1 := hy.lt
  rcases hzw with hlt | hlt
  · obtain ⟨h1, h2⟩ := Prod.mk_le_mk.1 hlt.le
    have h3 : p < x' := lt_of_not_ge fun k => h' (.inl (Prod.lt_iff.2 (.inr ⟨k, by order⟩)))
    have h4 : p = x := le_antisymm (not_lt.1 fun k => hx.2 k h3) h1
    have h5 : y < q := lt_of_le_of_ne h2 fun k => hlt.ne (by rw [k, h4])
    rcases hu (x', y) (.inl (Prod.lt_iff.2 (.inl ⟨hx1, le_rfl⟩)))
      (.inl (Prod.lt_iff.2 (.inr ⟨le_rfl, hy1⟩))) with k | k <;>
      obtain ⟨k1, k2⟩ := Prod.mk_le_mk.1 k.le <;> order
  · obtain ⟨h1, h2⟩ := Prod.mk_le_mk.1 hlt.le
    have h3 : y' < q := lt_of_not_ge fun k => h' (.inr (Prod.lt_iff.2 (.inl ⟨by order, k⟩)))
    have h4 : q = y := le_antisymm h2 (not_lt.1 fun k => hy.2 h3 k)
    have h5 : p < x := lt_of_le_of_ne h1 fun k => hlt.ne (by rw [k, h4])
    rcases hu (x, y') (.inr (Prod.lt_iff.2 (.inr ⟨le_rfl, hy1⟩)))
      (.inr (Prod.lt_iff.2 (.inl ⟨hx1, le_rfl⟩))) with k | k <;>
      obtain ⟨k1, k2⟩ := Prod.mk_le_mk.1 k.le <;> order

/-- `z' ∉ A_z`, so `A_z ∨ A_{z'} ≠ A_z`, when `x < x'`, `y' < y` and `z = (x, y)` is not an
anti-corner (`x` least and `y` greatest). -/
theorem sup_lieu_ne_lieu (hx : x < x') (hy : y' < y) (hz : ¬ IsMin x ∨ ¬ IsMax y) :
    lieu (x, y) ⊔ lieu (x', y') ≠ lieu (x, y) := fun h => by
  have hw : (x', y') ∈ (lieu (x, y)).extent :=
    h ▸ mem_extent_lieu_sup_lieu.2 fun _ _ k => k
  exact hz.elim (fun k => (snd_le_of_mem hw k).not_gt hy) fun k => (le_fst_of_mem hw k).not_gt hx

/-- **The supports are not orthomodular** as soon as the chains carry two adjacent lieux
`z = (x, y)`, `z' = (x', y')` on an antidiagonal with `z` not an anti-corner: `A_z ≤ A_z ∨ A_{z'}`
but `A_z ∨ ((A_z ∨ A_{z'}) ∧ A_z^⊥) = A_z ≠ A_z ∨ A_{z'}`. -/
theorem not_orthomodular_of_covBy (hx : x ⋖ x') (hy : y' ⋖ y) (hz : ¬ IsMin x ∨ ¬ IsMax y) :
    ¬ ∀ a b : Supports I I', a ≤ b → a ⊔ b ⊓ orth a = b := fun h => by
  have := h _ _ (le_sup_left : lieu (x, y) ≤ lieu (x, y) ⊔ lieu (x', y'))
  rw [sup_lieu_inf_orth_eq_bot hx hy, sup_bot_eq] at this
  exact sup_lieu_ne_lieu hx.lt hy.lt hz this.symm

/-- A modular lattice of supports is orthomodular, since `a ∨ a^⊥` is the greatest support. -/
theorem orthomodular_of_isModularLattice (h : IsModularLattice (Supports I I')) :
    ∀ a b : Supports I I', a ≤ b → a ⊔ b ⊓ orth a = b := fun a b hab => by
  have := h.sup_inf_le_assoc_of_le (orth a) hab
  rw [sup_orth, top_inf_eq, inf_comm] at this
  exact le_antisymm (sup_le hab inf_le_left) this

/-- **The supports are not modular** under the hypotheses of `not_orthomodular_of_covBy`. -/
theorem not_modular_of_covBy (hx : x ⋖ x') (hy : y' ⋖ y) (hz : ¬ IsMin x ∨ ¬ IsMax y) :
    ¬ IsModularLattice (Supports I I') :=
  fun h => not_orthomodular_of_covBy hx hy hz (orthomodular_of_isModularLattice h)

end Ficelle

section Grids

theorem fin_covBy {m : ℕ} (i : ℕ) (h : i + 1 < m) :
    (⟨i, by omega⟩ : Fin m) ⋖ ⟨i + 1, h⟩ :=
  ⟨Fin.mk_lt_mk.2 (Nat.lt_succ_self i), fun c h1 h2 => by
    rw [Fin.lt_def] at h1 h2
    exact absurd h2 (by simp only at h1 h2 ⊢; omega)⟩

/-- **The claim of the finding.** On the grid `m × n` with `m, n ≥ 2` and `(m, n) ≠ (2, 2)`, the
supports are not orthomodular. -/
theorem grid_not_orthomodular {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (h : ¬ (m = 2 ∧ n = 2)) :
    ¬ ∀ a b : Supports (Fin m) (Fin n), a ≤ b → a ⊔ b ⊓ orth a = b := by
  rcases Nat.lt_or_ge 2 n with h3 | h3
  · exact not_orthomodular_of_covBy (fin_covBy 0 (by omega)) (fin_covBy 0 (by omega))
      (.inr (not_isMax_iff.2 ⟨⟨2, h3⟩, Fin.mk_lt_mk.2 (by omega)⟩))
  · exact not_orthomodular_of_covBy (fin_covBy 1 (by omega)) (fin_covBy 0 (by omega))
      (.inl (not_isMin_iff.2 ⟨⟨0, by omega⟩, Fin.mk_lt_mk.2 (by omega)⟩))

/-- **The claim of the finding.** On the grid `m × n` with `m, n ≥ 2` and `(m, n) ≠ (2, 2)`, the
supports are not modular. -/
theorem grid_not_modular {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (h : ¬ (m = 2 ∧ n = 2)) :
    ¬ IsModularLattice (Supports (Fin m) (Fin n)) :=
  fun k => grid_not_orthomodular hm hn h (orthomodular_of_isModularLattice k)

/-- The key computation for the `2 × 2` grid, on the `Finset`s closed under the double polar. -/
theorem fin2_polarF_distrib :
    ∀ A B C : Finset (Fin 2 × Fin 2),
      A ∩ polarF nested (polarF nested B ∩ polarF nested C) ⊆
        polarF nested (polarF nested (A ∩ B) ∩ polarF nested (A ∩ C)) ∨
      polarF nested (polarF nested A) ≠ A := by
  decide +kernel

/-- **The `2 × 2` grid is the exception: its supports are distributive.** -/
theorem fin2_inf_sup_le (a b c : Supports (Fin 2) (Fin 2)) : a ⊓ (b ⊔ c) ≤ a ⊓ b ⊔ a ⊓ c := by
  classical
  have fin (d : Supports (Fin 2) (Fin 2)) :
      ∃ D : Finset (Fin 2 × Fin 2), (D : Set (Fin 2 × Fin 2)) = d.extent :=
    ⟨d.extent.toFinset, by simp⟩
  obtain ⟨⟨A, hA⟩, ⟨B, hB⟩, ⟨C, hC⟩⟩ := And.intro (fin a) (And.intro (fin b) (fin c))
  have hcl : polarF nested (polarF nested A) = A := by
    rw [← Finset.coe_inj, coe_polarF, coe_polarF, hA, ← upperPolar_eq_lowerPolar a.extent,
      a.upperPolar_extent, a.lowerPolar_intent]
  rw [← Concept.extent_subset_extent_iff]
  simp only [Concept.extent_sup, Concept.extent_inf, Concept.intent_inf, ← b.upperPolar_extent,
    ← c.upperPolar_extent, ← hA, ← hB, ← hC, upperPolar_eq_lowerPolar, ← Finset.coe_inter,
    ← coe_polarF, Finset.coe_subset]
  exact (fin2_polarF_distrib A B C).resolve_right (not_not.2 hcl)

/-- The supports of the `2 × 2` grid form a modular lattice. -/
theorem fin2_isModularLattice : IsModularLattice (Supports (Fin 2) (Fin 2)) :=
  ⟨fun {x y z} hxz => by
    rw [inf_comm]
    exact (fin2_inf_sup_le z x y).trans (sup_le_sup inf_le_right (le_of_eq (inf_comm z y)))⟩

/-- The supports of the `2 × 2` grid are orthomodular. -/
theorem fin2_orthomodular :
    ∀ a b : Supports (Fin 2) (Fin 2), a ≤ b → a ⊔ b ⊓ orth a = b :=
  orthomodular_of_isModularLattice fin2_isModularLattice

/-- For `m, n ≥ 2`, the supports of `m × n` are modular exactly on the `2 × 2` grid. -/
theorem grid_isModularLattice_iff {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    IsModularLattice (Supports (Fin m) (Fin n)) ↔ m = 2 ∧ n = 2 := by
  refine ⟨fun k => not_not.1 fun h => grid_not_modular hm hn h k, ?_⟩
  rintro ⟨rfl, rfl⟩
  exact fin2_isModularLattice

/-- For `m, n ≥ 2`, the supports of `m × n` are orthomodular exactly on the `2 × 2` grid. -/
theorem grid_orthomodular_iff {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    (∀ a b : Supports (Fin m) (Fin n), a ≤ b → a ⊔ b ⊓ orth a = b) ↔ m = 2 ∧ n = 2 := by
  refine ⟨fun k => not_not.1 fun h => grid_not_orthomodular hm hn h k, ?_⟩
  rintro ⟨rfl, rfl⟩
  exact fin2_orthomodular

end Grids

end Grothendieck.Folder156_7
