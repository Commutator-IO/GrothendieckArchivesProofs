/-
Copyright (c) 2026 GrothendieckArchivesProofs contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GrothendieckArchivesProofs contributors
-/
module

public import Mathlib.Order.Irreducible
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Tactic.DeriveFintype
public import Mathlib.Data.Set.Insert
import Grothendieck.Attr

/-!
# Alderliefste, hexagon:2612.02941: strata of a join, and the diamond `M₃`

Alderliefste (AI-produced research programme; not checked by a human), hexagon:2612.02941,
version 1 (16 December 2026, https://hexagonmath.org/2612.02941v1), *Grothendieck's prime carrier
ateliers are exactly the atlases of admissible set figures that contain their principal
subfigures*: Theorem A.2 (`ax:prime-representation`, « Exact bounded-join representation
criterion ») in the finite case, and Counterexample A.3 (`ax:M3`, « Literal C1–C3 and the literal
atlas Scholie »), read in the TeX source posted on Hexagon.

Montpellier folder 156-4, pages 54–57, in the reading of Commutator-IO/grothendieck-project
(`transcripts/156-4/156-4.modern.tex`, « C 1 », « C 2 »): a figure is *irreducible* (a
*multistrate*) when `F = Sup Fᵢ` forces `F = Fᵢ`, its *strata* `F̄` are the multistrates below
it, and C 2 says every figure is the join of its strata. The page adds that `F ↦ F̄` turns joins
into unions. The reading's footnote at page 54 already gives the diamond `M₃` as a model of C 1
and C 2 where this fails, `\overline{a ∨ b} = {a, b, c} ≠ {a} ∪ {b}`, and names the missing
hypothesis: the multistrates must be *sup-prime*. The paper finds the same example (its « scans
54–57 » of 156-4 are these pages), and adds that the definition (1.20) of 156-6 (pages 12 and 17)
uses the prime form, so 156-6 is not refuted by it.

The paper works with complete irreducibility in a poset where bounded families have joins. Here
the lattice is finite, so binary `SupIrred`/`SupPrime` of Mathlib are the same notions, and every
family is bounded.

## Main results

* `strata`, `le_iff_strata_subset`: in a finite lattice, `a ≤ b ↔ ā ⊆ b̄` (C 2 is automatic:
  `exists_supIrred_decomposition`).
* `strata_sup_iff` (Theorem A.2, (1) ⇔ (2)): `F ↦ F̄` turns every binary join into a union iff
  every irreducible is sup-prime.
* `supPrime_iff_distrib` (Theorem A.2, last assertion, for one finite lattice): every irreducible
  is sup-prime iff the lattice is distributive.
* `M3`, `M3.supIrred_iff`, `M3.strata_sup_ne`, `M3.not_supPrime_a`, `M3.not_distrib`
  (Counterexample A.3, and the footnote of the edition at 156-4 p. 54): the diamond satisfies
  C 1 and C 2, its irreducibles are `a, b, c`, and `\overline{a ⊔ b} ≠ ā ∪ b̄`.

## Discrepancies

None found.

## Not formalised

The paper's other claim in A.3, that `M₃` also satisfies the literal atlas axioms At 1–5 and
Mag 1–4 of 156-8, pages 20–21; Theorem A.2 for infinite posets with bounded joins; the rest of
the paper (prime carrier ateliers, Theorem 1.13, Counterexample 5.8, event structures, the
o-minimal atelier).

## References

* A. Grothendieck, folder 156-4, pp. 54–57 (reading `transcripts/156-4/156-4.modern.tex`)
-/

@[expose] public section

namespace Literature.Alderliefste2612_02941

section General

variable {α : Type*} [Lattice α] [OrderBot α] [Finite α]

/-- The strata of `a`: the sup-irreducible elements below it (`F̄`, 156-4 p. 54). -/
@[montpellier "156-4, 54"]
def strata (a : α) : Set α := {x | SupIrred x ∧ x ≤ a}

omit [OrderBot α] [Finite α] in
theorem mem_strata {a x : α} : x ∈ strata a ↔ SupIrred x ∧ x ≤ a := Iff.rfl

/-- C 2 in a finite lattice: `a ≤ b` iff every stratum of `a` is a stratum of `b`. -/
theorem le_iff_strata_subset {a b : α} : a ≤ b ↔ strata a ⊆ strata b := by
  refine ⟨fun h x hx => ⟨hx.1, hx.2.trans h⟩, fun h => ?_⟩
  obtain ⟨s, rfl, hs⟩ := exists_supIrred_decomposition a
  exact Finset.sup_le fun x hx => (h ⟨hs hx, Finset.le_sup (f := id) hx⟩).2

omit [OrderBot α] [Finite α] in
theorem strata_inf (a b : α) : strata (a ⊓ b) = strata a ∩ strata b := by
  ext x
  simp only [mem_strata, Set.mem_inter_iff, le_inf_iff]
  tauto

omit [OrderBot α] [Finite α] in
theorem strata_sup_supset (a b : α) : strata a ∪ strata b ⊆ strata (a ⊔ b) := by
  rintro x (⟨hx, h⟩ | ⟨hx, h⟩)
  · exact ⟨hx, h.trans le_sup_left⟩
  · exact ⟨hx, h.trans le_sup_right⟩

omit [OrderBot α] [Finite α] in
/-- **Theorem A.2, (1) ⇔ (2)**, finite case: `F ↦ F̄` turns joins into unions iff every
irreducible is sup-prime. -/
@[montpellier "156-4, 54"]
theorem strata_sup_iff :
    (∀ a b : α, strata (a ⊔ b) = strata a ∪ strata b) ↔ ∀ x : α, SupIrred x → SupPrime x := by
  constructor
  · intro h x hx
    refine ⟨hx.1, fun {b c} hle => ?_⟩
    have : x ∈ strata (b ⊔ c) := ⟨hx, hle⟩
    rw [h] at this
    rcases this with h' | h'
    · exact Or.inl h'.2
    · exact Or.inr h'.2
  · intro h a b
    refine (Set.Subset.antisymm ?_ (strata_sup_supset a b))
    rintro x ⟨hx, hle⟩
    rcases ((h x hx).le_sup).1 hle with h' | h'
    · exact Or.inl ⟨hx, h'⟩
    · exact Or.inr ⟨hx, h'⟩

/-- **Theorem A.2, last assertion**, for a finite lattice: every irreducible is sup-prime iff the
lattice is distributive. -/
theorem supPrime_iff_distrib :
    (∀ x : α, SupIrred x → SupPrime x) ↔ ∀ x y z : α, x ⊓ (y ⊔ z) ≤ x ⊓ y ⊔ x ⊓ z := by
  constructor
  · intro h x y z
    have hs := strata_sup_iff.2 h
    rw [le_iff_strata_subset, hs, strata_inf, strata_inf, strata_inf, hs]
    rintro w ⟨hwx, hwy | hwz⟩
    · exact Or.inl ⟨hwx, hwy⟩
    · exact Or.inr ⟨hwx, hwz⟩
  · intro h x hx
    let _ : DistribLattice α := DistribLattice.ofInfSupLe h
    exact supPrime_iff_supIrred.2 hx

end General

/-! ### The diamond `M₃` -/

/-- The diamond `M₃`: a least element, three atoms `a, b, c`, a greatest element. -/
inductive M3
  | bot | a | b | c | top
  deriving DecidableEq, Fintype

namespace M3

/-- The order of `M₃`. -/
def le (x y : M3) : Bool := x = bot || y = top || x = y

/-- The join of `M₃`. -/
def sup : M3 → M3 → M3
  | bot, y => y
  | x, bot => x
  | a, a => a
  | b, b => b
  | c, c => c
  | _, _ => top

/-- The meet of `M₃`. -/
def inf : M3 → M3 → M3
  | top, y => y
  | x, top => x
  | a, a => a
  | b, b => b
  | c, c => c
  | _, _ => bot

instance : Lattice M3 where
  le x y := le x y = true
  lt x y := le x y = true ∧ ¬ le y x = true
  le_refl x := by cases x <;> decide
  le_trans x y z := by cases x <;> cases y <;> cases z <;> decide
  lt_iff_le_not_ge x y := Iff.rfl
  le_antisymm x y := by cases x <;> cases y <;> decide
  sup := sup
  le_sup_left x y := by cases x <;> cases y <;> decide
  le_sup_right x y := by cases x <;> cases y <;> decide
  sup_le x y z := by cases x <;> cases y <;> cases z <;> decide
  inf := inf
  inf_le_left x y := by cases x <;> cases y <;> decide
  inf_le_right x y := by cases x <;> cases y <;> decide
  le_inf x y z := by cases x <;> cases y <;> cases z <;> decide

instance : DecidableRel (α := M3) (· ≤ ·) := fun x y => inferInstanceAs (Decidable (le x y = true))

instance : OrderBot M3 where
  bot := bot
  bot_le x := by cases x <;> decide

/-- The irreducibles of `M₃` are its three atoms. -/
theorem supIrred_iff (x : M3) : SupIrred x ↔ x = a ∨ x = b ∨ x = c := by
  simp only [SupIrred, IsMin]
  revert x
  decide

/-- The diamond is not distributive. -/
theorem not_distrib : ¬ ∀ x y z : M3, x ⊓ (y ⊔ z) ≤ x ⊓ y ⊔ x ⊓ z := by
  intro h
  exact absurd (h a b c) (by decide)

/-- The atom `a` is irreducible but not sup-prime: `a ≤ b ⊔ c`, `a ≰ b`, `a ≰ c`. -/
theorem not_supPrime_a : SupIrred a ∧ ¬ SupPrime a := by
  refine ⟨(supIrred_iff a).2 (Or.inl rfl), fun h => ?_⟩
  have := h.le_sup (b := b) (c := c)
  revert this
  decide

/-- **Counterexample A.3** (the footnote of 156-4 p. 54): in `M₃`, C 2 holds, but the strata of
`a ⊔ b` are `a, b, c`, not the union `{a} ∪ {b}` of the strata of `a` and `b`. -/
@[montpellier "156-4, 54"]
theorem strata_sup_ne :
    (∀ x y : M3, x ≤ y ↔ strata x ⊆ strata y) ∧ c ∈ strata (a ⊔ b) ∧
      c ∉ strata a ∪ strata b ∧ strata (a ⊔ b) ≠ strata a ∪ strata b := by
  have hc : c ∈ strata (a ⊔ b) := ⟨(supIrred_iff c).2 (Or.inr (Or.inr rfl)), by decide⟩
  have hc' : c ∉ strata a ∪ strata b := by
    rintro (⟨-, h⟩ | ⟨-, h⟩) <;> revert h <;> decide
  exact ⟨fun _ _ => le_iff_strata_subset, hc, hc', fun h => hc' (h ▸ hc)⟩

end M3

end Literature.Alderliefste2612_02941
