/-
Copyright (c) 2026 GrothendieckArchivesProofs contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GrothendieckArchivesProofs contributors
-/
module

public import Literature.Order.Alderliefste2612_02941PrimeStrata
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic.TFAE
import Grothendieck.Attr

/-!
# Alderliefste, hexagon:2612.02941: finite figures as configurations of an event structure

Alderliefste (AI-produced research programme; not checked by a human), hexagon:2612.02941,
version 1 (16 December 2026, https://hexagonmath.org/2612.02941v1): Theorem 1.9
(`thm:events`, « The event-structure class ») and the example that follows its proof in § 6
(« Irreducibility alone is insufficient »), read in the TeX source posted on Hexagon.

Folders 156-4 and 156-6: the figures of « Vers une géométrie des formes » and their multistrates
(the sup-irreducible figures), with the deployment `F ↦ F̄` of a figure into its strata. The
theorem says that, in the finite case, the following are equivalent: every principal ideal is
distributive; every multistrate is prime; deployment identifies the figures with the finite
downward-closed pairwise compatible sets of multistrates, that is with the configurations of a
prime event structure with binary conflict.

This file proves the equivalence for a finite lattice, where every family is bounded and every
pair compatible, so that the configurations are the downward-closed sets of irreducibles:
`tfae_distrib_supPrime_strata_surjective`. The earlier file
`Alderliefste2612_02941PrimeStrata.lean` gave the first two conditions (Theorem A.2); the new one
is the third, `strata_surjective_iff`. The paper's counterexample, the lattice
`0 < d < a, b, c < 1`, shows that irreducibility alone does not make a downward-closed set of
irreducibles a deployment: `{d, a, b}` is not one (`D3.not_exists_strata_eq`).

## Main results

* `exists_strata_eq_of_supPrime`: if every irreducible is prime, every downward-closed set of
  irreducibles is the deployment of its join.
* `strata_surjective_iff`: every downward-closed set of irreducibles is a deployment iff every
  irreducible is prime.
* `tfae_distrib_supPrime_strata_surjective`: Theorem 1.9 for a finite lattice.
* `D3`, `D3.supIrred_iff`, `D3.not_exists_strata_eq`: the paper's example.

## Discrepancies

None found.

## Not formalised

Theorem 1.9 for a poset in which only bounded families have joins, with compatibility as
pairwise boundedness; the dictionary with event structures (configurations, binary conflict,
finite causes) and Proposition 6.1 (the configuration domain and its supports); Counterexample
5.8 (the principal-subfigure clause of the Théorème-Scholie, 156-6 scan 32), which needs the
paper's prime carrier ateliers.

## References

* A. Grothendieck, folders 156-4 (pp. 54–57) and 156-6 (scans 12, 17, 32–34)
* Alderliefste, hexagon:2612.02941v1, Theorem 1.9 and § 6
-/

@[expose] public section

namespace Literature.Alderliefste2612_02941

section General

variable {α : Type*} [Lattice α] [OrderBot α] [Finite α]

/-- A set of irreducibles closed downward among irreducibles (a configuration, when all pairs are
compatible). -/
def IsConfiguration (S : Set α) : Prop :=
  (∀ x ∈ S, SupIrred x) ∧ ∀ x ∈ S, ∀ y, SupIrred y → y ≤ x → y ∈ S

omit [OrderBot α] [Finite α] in
theorem isConfiguration_strata (a : α) : IsConfiguration (strata a) :=
  ⟨fun _ hx => hx.1, fun _ hx _ hy hyx => ⟨hy, hyx.trans hx.2⟩⟩

/-- If every irreducible is prime, a configuration is the deployment of its join. -/
theorem exists_strata_eq_of_supPrime (h : ∀ x : α, SupIrred x → SupPrime x) {S : Set α}
    (hS : IsConfiguration S) : ∃ a : α, strata a = S := by
  classical
  have := Fintype.ofFinite α
  refine ⟨(Finset.univ.filter (· ∈ S)).sup id, ?_⟩
  ext y
  constructor
  · rintro ⟨hy, hle⟩
    obtain ⟨x, hx, hyx⟩ := ((h y hy).le_finset_sup).1 hle
    exact hS.2 x (Finset.mem_filter.1 hx).2 y hy hyx
  · intro hy
    exact ⟨hS.1 y hy, Finset.le_sup (f := id) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hy⟩)⟩

/-- **Every configuration is a deployment iff every irreducible is prime.** -/
@[montpellier "156-4, 54"]
theorem strata_surjective_iff :
    (∀ S : Set α, IsConfiguration S → ∃ a : α, strata a = S) ↔
      ∀ x : α, SupIrred x → SupPrime x := by
  refine ⟨fun h x hx => ⟨hx.1, fun {b c} hle => ?_⟩,
    fun h S hS => exists_strata_eq_of_supPrime h hS⟩
  have hU : IsConfiguration (strata b ∪ strata c) := by
    refine ⟨fun y hy => ?_, fun y hy z hz hzy => ?_⟩
    · rcases hy with hy | hy <;> exact hy.1
    · rcases hy with hy | hy
      · exact Or.inl ⟨hz, hzy.trans hy.2⟩
      · exact Or.inr ⟨hz, hzy.trans hy.2⟩
  obtain ⟨d, hd⟩ := h _ hU
  have hbd : b ≤ d := le_iff_strata_subset.2 (hd ▸ Set.subset_union_left)
  have hcd : c ≤ d := le_iff_strata_subset.2 (hd ▸ Set.subset_union_right)
  have hx' : x ∈ strata d := ⟨hx, hle.trans (sup_le hbd hcd)⟩
  rw [hd] at hx'
  rcases hx' with hx' | hx'
  · exact Or.inl hx'.2
  · exact Or.inr hx'.2

/-- **Theorem 1.9 for a finite lattice.** The lattice is distributive iff every irreducible is
prime iff deployment is onto the configurations. -/
@[montpellier "156-4, 54"]
theorem tfae_distrib_supPrime_strata_surjective :
    List.TFAE [∀ x y z : α, x ⊓ (y ⊔ z) ≤ x ⊓ y ⊔ x ⊓ z,
      ∀ x : α, SupIrred x → SupPrime x,
      ∀ S : Set α, IsConfiguration S → ∃ a : α, strata a = S] := by
  tfae_have 1 ↔ 2 := supPrime_iff_distrib.symm
  tfae_have 2 ↔ 3 := strata_surjective_iff.symm
  tfae_finish

end General

/-! ### The paper's example: `0 < d < a, b, c < 1` -/

/-- The lattice `0 < d < a, b, c < 1`, with `a, b, c` incomparable. -/
inductive D3
  | bot | d | a | b | c | top
  deriving DecidableEq, Fintype

namespace D3

/-- The rank: `0, 1, 2, 2, 2, 3`. -/
def rank : D3 → ℕ
  | bot => 0 | d => 1 | a => 2 | b => 2 | c => 2 | top => 3

/-- The order. -/
def le (x y : D3) : Bool := x = y || (rank x < rank y && (rank x ≤ 1 || y = top))

/-- The join. -/
def sup (x y : D3) : D3 :=
  if le x y then y else if le y x then x else if rank x ≤ 1 then y else if rank y ≤ 1 then x
  else top

/-- The meet. -/
def inf (x y : D3) : D3 :=
  if le x y then x else if le y x then y else if rank x ≤ 1 then x else if rank y ≤ 1 then y
  else if x = bot ∨ y = bot then bot else d

instance : Lattice D3 where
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

instance : DecidableRel (α := D3) (· ≤ ·) := fun x y => inferInstanceAs (Decidable (le x y = true))

instance : OrderBot D3 where
  bot := bot
  bot_le x := by cases x <;> decide

/-- The irreducibles are `d, a, b, c`. -/
theorem supIrred_iff (x : D3) : SupIrred x ↔ x = d ∨ x = a ∨ x = b ∨ x = c := by
  simp only [SupIrred, IsMin]
  revert x
  decide

/-- `{d, a, b}` is a configuration: a downward-closed set of irreducibles. -/
theorem isConfiguration_dab : IsConfiguration ({d, a, b} : Set D3) := by
  refine ⟨fun x hx => ?_, fun x hx y hy hyx => ?_⟩
  · rcases hx with rfl | rfl | rfl <;> simp [supIrred_iff]
  · rw [supIrred_iff] at hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
      first | exact absurd hyx (by decide) | simp

/-- **Irreducibility alone is insufficient**: `{d, a, b}` is not a deployment, since any figure
above `a` and `b` is `1`, whose strata contain `c`. -/
@[montpellier "156-4, 54"]
theorem not_exists_strata_eq : ¬ ∃ x : D3, strata x = {d, a, b} := by
  rintro ⟨x, hx⟩
  have ha : a ≤ x := (hx ▸ (show a ∈ ({d, a, b} : Set D3) by simp) : a ∈ strata x).2
  have hb : b ≤ x := (hx ▸ (show b ∈ ({d, a, b} : Set D3) by simp) : b ∈ strata x).2
  have htop : x = top := by revert ha hb; cases x <;> decide
  have hc : c ∈ strata x := ⟨(supIrred_iff c).2 (by simp), by rw [htop]; decide⟩
  rw [hx] at hc
  simp at hc

/-- Hence `D3` is not distributive and some irreducible of it is not prime. -/
theorem not_distrib : ¬ ∀ x y z : D3, x ⊓ (y ⊔ z) ≤ x ⊓ y ⊔ x ⊓ z := fun h =>
  not_exists_strata_eq
    (strata_surjective_iff.2 (supPrime_iff_distrib.2 h) _ isConfiguration_dab)

end D3

end Literature.Alderliefste2612_02941
