/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib

/-!
# Alderliefste, hexagon:2612.04455: the column filter, a coherent family that is not trivial

Alderliefste (AI-produced research programme; not checked by a human), hexagon:2612.04455,
version 2 (19 December 2026, https://hexagonmath.org/2612.04455v2), *Adding at least `ℵ₂` Cohen
reals makes every free ultrafilter cover of `Spec ℤ` effective for quasi-coherent descent*.
This file and its continuations `Alderliefste2612_04455Descent`,
`Alderliefste2612_04455Equalizer` and `Alderliefste2612_04455Tall` were written from the working
paper of Gemini 4 Neon behind it (*Quasi-coherent descent fails in ZFC along the Fubini-filter
canonical covering of the spectrum of the integers and is independent of ZFC along ultrafilter
coverings*), whose labels they keep. In version 2 its Theorem `fubini` is the Column example
(Proposition `main`) with the descent datum of Proposition `effect`, and its Theorem `filter-char`
and Lemma `claim-I` are Proposition `cover`, condition (F2) below being the tallness of the dual
ideal. Version 2 keeps the column example as background (Zixuan He had announced a ZFC
counterexample for general filters); its main theorem, effectivity along every free ultrafilter
after adding at least `ℵ₂` Cohen reals, is not formalised.

The first question of the Buffalo note on quasi-coherent descent (`QcohDescentEffective`,
`OpenProblems/BuffaloQcoh.lean`) asks whether quasi-coherent sheaves descend effectively along
every universal effective epimorphism of schemes. The note answers no under the continuum
hypothesis, along the family `{Spec ℤ_A → Spec ℤ}_{A ∈ U}` for a nonprincipal ultrafilter `U` on
the primes: a descent datum built from a family `g = (g_A)_{A ∈ U}`, `g_A ∈ ∏_{p ∉ A} ℤ/p`, is
effective if and only if `g` is trivial (Proposition 5.3 of the note).

hexagon:2612.04455 (AI-produced, checked by no person) replaces `U` by the Fubini filter
`Fin × Fin`: arrange the primes in countably many infinite columns, and keep the sets `A` whose
complement meets only finitely many columns in an infinite set. The family is still a universal
effective epimorphism (the paper's Theorem `filter-char`), and the paper writes down a coherent
family that is not trivial, with no hypothesis beyond ZFC. This file checks that combinatorial
core, for any index type partitioned into infinite columns by `col : ι → ℕ`, then for the primes
with values in `ℤ/p`.

## Main results

* `fubini`: the Fubini filter; `fubini_neBot`, `fubini_le_cofinite` (it is proper and contains
  the cofinite filter, condition (F1));
* `finite_of_forall_inter_compl`: condition (F2), a set meeting every complement of a member in
  a finite set is finite (the property of ultrafilters that the note's Lemma 5.1 uses);
* `Coherent`, `IsTrivial`: coherent and trivial families (the note, Proposition 5.3);
* `fubiniFamily_coherent`, `fubiniFamily_not_isTrivial`: `g_A` equal to `o` on the columns that
  `Aᶜ` meets in an infinite set and to `z` elsewhere is coherent, and not trivial when `z ≠ o`
  everywhere;
* `primes_fubini`: the same on the primes, with `g_A(p) ∈ {0, 1} ⊂ ℤ/p`.

The proof of non-triviality follows the paper: a trivialising `k` equals `1` somewhere in each
column; removing one such point per column gives a member `A` on which `g_A = 0 ≠ k` everywhere.

## Not formalised

* The paper's Theorem `filter-char`: (F2) is equivalent to the family `{Spec ℤ_A → Spec ℤ}_{A ∈ F}`
  being a universal effective epimorphism (in `Aff` in ZF, in `Sch` in ZF + BPI), through the
  module equalizer and the argument of Stacks 0EUE–0EUG.
* The descent datum `N_A = ℤ_A ⊕ ⊕_{p ∉ A} ℤ/p` and the direction « effective ⇒ trivial » of the
  note's Proposition 5.3 are in `Alderliefste2612_04455Descent`. With the theorem above,
  `¬ QcohDescentEffective` would follow.
* The paper's second theorem (Cohen model): along ultrafilters effectivity is independent of
  ZFC.

## References

* Alderliefste, hexagon:2612.04455v2 (AI-produced, checked by no person), Propositions `cover`,
  `effect` and `main` (Column example); Theorem `fubini` of the working paper of Gemini 4 Neon
* M. Hua, hexagon:2612.00854, § 5 (Lemma 5.1, Proposition 5.3) and § 6
* Stacks Project, Tags 0EUE–0EUG
-/

@[expose] public section

namespace Literature.Alderliefste2612_04455

open Set

variable {ι : Type*} (col : ι → ℕ)

/-- The columns that the complement of `A` meets in an infinite set. -/
def badCols (A : Set ι) : Set ℕ :=
  {m | (Aᶜ ∩ col ⁻¹' {m}).Infinite}

theorem badCols_inter (A B : Set ι) :
    badCols col (A ∩ B) = badCols col A ∪ badCols col B := by
  ext m
  simp only [badCols, mem_ofPred_eq, mem_union, compl_inter, union_inter_distrib_right,
    infinite_union]

theorem badCols_anti {A B : Set ι} (h : A ⊆ B) : badCols col B ⊆ badCols col A :=
  fun _ hm => hm.mono (inter_subset_inter_left _ (compl_subset_compl.2 h))

/-- The Fubini filter `Fin × Fin`: the sets whose complement meets only finitely many columns in
an infinite set. -/
def fubini : Filter ι where
  sets := {A | (badCols col A).Finite}
  univ_sets := finite_empty.subset fun m hm => hm (by simp)
  sets_of_superset hA h := hA.subset (badCols_anti col h)
  inter_sets hA hB := by
    simp only [mem_ofPred_eq, badCols_inter]
    exact hA.union hB

theorem mem_fubini {A : Set ι} : A ∈ fubini col ↔ (badCols col A).Finite :=
  Iff.rfl

/-- The Fubini filter contains the cofinite filter. -/
theorem fubini_le_cofinite : fubini col ≤ Filter.cofinite := fun _ hA =>
  finite_empty.subset fun _ hm => hm ((Filter.mem_cofinite.1 hA).subset inter_subset_left)

/-- The complement of one column is in the Fubini filter. -/
theorem compl_fiber_mem (m : ℕ) : (col ⁻¹' {m})ᶜ ∈ fubini col := by
  refine (finite_singleton m).subset fun m' hm' => ?_
  by_contra hne
  apply hm'
  rw [compl_compl]
  convert finite_empty
  ext i
  simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false,
    not_and]
  rintro rfl rfl
  exact hne rfl

theorem mem_badCols_compl_fiber {m : ℕ} (hm : (col ⁻¹' {m}).Infinite) :
    m ∈ badCols col (col ⁻¹' {m})ᶜ := by
  simpa only [badCols, mem_ofPred_eq, compl_compl, inter_self] using hm

variable {col}

/-- The Fubini filter is proper. -/
theorem fubini_neBot (hcol : ∀ m, (col ⁻¹' {m}).Infinite) : (fubini col).NeBot := by
  refine ⟨fun h => ?_⟩
  have h0 : (∅ : Set ι) ∈ fubini col := h ▸ Filter.mem_bot
  exact infinite_univ (h0.subset fun m _ => by
    simpa only [badCols, mem_ofPred_eq, compl_empty, univ_inter] using hcol m)

/-- Condition (F2): a set meeting every complement of a member of the Fubini filter in a finite
set is finite. -/
theorem finite_of_forall_inter_compl {T : Set ι}
    (hT : ∀ A ∈ fubini col, (T ∩ Aᶜ).Finite) : T.Finite := by
  by_cases h : ∃ m, (T ∩ col ⁻¹' {m}).Infinite
  · obtain ⟨m, hm⟩ := h
    have := hT _ (compl_fiber_mem col m)
    rw [compl_compl] at this
    exact absurd this hm
  · simp only [not_exists, not_infinite] at h
    have hA : Tᶜ ∈ fubini col := finite_empty.subset fun m hm => by
      simp only [badCols, mem_ofPred_eq, compl_compl] at hm
      exact hm (h m)
    have := hT _ hA
    rwa [compl_compl, inter_self] at this

variable (col)

section Family

variable {T : ι → Type*} (z o : ∀ i, T i)

/-- A family `g = (g_A)_A` is coherent relative to `F` if `g_A` and `g_B` differ at finitely many
points of `Aᶜ ∩ Bᶜ`. -/
def Coherent (F : Filter ι) (g : Set ι → ∀ i, T i) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, {i | i ∈ Aᶜ ∩ Bᶜ ∧ g A i ≠ g B i}.Finite

/-- A family is trivial if a single `k` agrees with each `g_A` at all but finitely many points
of `Aᶜ`. -/
def IsTrivial (F : Filter ι) (g : Set ι → ∀ i, T i) : Prop :=
  ∃ k : ∀ i, T i, ∀ A ∈ F, {i | i ∈ Aᶜ ∧ g A i ≠ k i}.Finite

open Classical in
/-- The family of hexagon:2612.04455: `g_A` is `o` on the columns that `Aᶜ` meets in an infinite
set and `z` elsewhere. -/
noncomputable def fubiniFamily (A : Set ι) (i : ι) : T i :=
  if col i ∈ badCols col A then o i else z i

theorem fubiniFamily_coherent : Coherent (fubini col) (fubiniFamily col z o) := by
  intro A hA B hB
  refine (((hA.sdiff (t := badCols col B)).biUnion (t := fun m => Bᶜ ∩ col ⁻¹' {m})
    fun _ hm => not_infinite.1 hm.2).union ((hB.sdiff (t := badCols col A)).biUnion
    (t := fun m => Aᶜ ∩ col ⁻¹' {m}) fun _ hm => not_infinite.1 hm.2)).subset ?_
  rintro i ⟨⟨hiA, hiB⟩, hne⟩
  by_cases ha : col i ∈ badCols col A <;> by_cases hb : col i ∈ badCols col B <;>
    simp only [fubiniFamily, ha, hb, ↓reduceIte, ne_eq, not_true_eq_false] at hne
  · exact Or.inl (mem_biUnion (x := col i) ⟨ha, hb⟩ ⟨hiB, rfl⟩)
  · exact Or.inr (mem_biUnion (x := col i) ⟨hb, ha⟩ ⟨hiA, rfl⟩)

theorem fubiniFamily_not_isTrivial (hcol : ∀ m, (col ⁻¹' {m}).Infinite) (hz : ∀ i, z i ≠ o i) :
    ¬ IsTrivial (fubini col) (fubiniFamily col z o) := by
  rintro ⟨k, hk⟩
  have hex : ∀ m, ∃ i, col i = m ∧ k i = o i := by
    intro m
    by_contra hne
    simp only [not_exists, not_and] at hne
    apply hcol m
    refine (hk _ (compl_fiber_mem col m)).subset fun i hi => ?_
    have hi' : col i = m := hi
    have hb : col i ∈ badCols col (col ⁻¹' {m})ᶜ := by
      rw [hi']; exact mem_badCols_compl_fiber col (hcol m)
    refine ⟨by rwa [compl_compl], ?_⟩
    simp only [fubiniFamily, hb, ↓reduceIte]
    exact fun h => hne i hi' h.symm
  choose s hs using hex
  have hinj : Function.Injective s := fun a b h => by
    rw [← (hs a).1, ← (hs b).1, h]
  have hbad : badCols col (range s)ᶜ = ∅ := by
    refine eq_empty_of_forall_notMem fun m hm => hm ?_
    rw [compl_compl]
    refine (finite_singleton (s m)).subset ?_
    rintro _ ⟨⟨n, rfl⟩, hn⟩
    have hn' : col (s n) = m := hn
    rw [(hs n).1] at hn'
    rw [hn', mem_singleton_iff]
  have hD : (range s)ᶜ ∈ fubini col := by
    rw [mem_fubini, hbad]
    exact finite_empty
  apply infinite_range_of_injective hinj
  refine (hk _ hD).subset ?_
  rintro _ ⟨n, rfl⟩
  refine ⟨by rw [compl_compl]; exact mem_range_self n, ?_⟩
  simp only [fubiniFamily, hbad, mem_empty_iff_false, ↓reduceIte, (hs n).2]
  exact hz _

end Family

/-! ### The primes, with values in `ℤ/p` -/

/-- A partition of the primes into countably many infinite columns, through a bijection with
`ℕ × ℕ`. -/
noncomputable def primesCol : Nat.Primes → ℕ :=
  fun p => ((nonempty_equiv_of_countable : Nonempty (Nat.Primes ≃ ℕ × ℕ)).some p).1

theorem primesCol_fiber_infinite (m : ℕ) : (primesCol ⁻¹' {m}).Infinite := by
  set e := (nonempty_equiv_of_countable : Nonempty (Nat.Primes ≃ ℕ × ℕ)).some
  refine infinite_of_injective_forall_mem (f := fun n => e.symm (m, n)) (fun a b h => ?_)
    fun n => ?_
  · simpa using congrArg Prod.snd (e.symm.injective h)
  · change (e (e.symm (m, n))).1 = m
    simp

/-- The family of hexagon:2612.04455, Theorem `fubini`(2): `g_A(p) = 1 ∈ ℤ/p` on the columns that
`Aᶜ` meets in an infinite set, `0` elsewhere. -/
noncomputable def primesFamily : Set Nat.Primes → ∀ p : Nat.Primes, ZMod (p : ℕ) :=
  fubiniFamily primesCol (fun _ => 0) (fun _ => 1)

/-- hexagon:2612.04455, Theorem `fubini`: the Fubini filter on the primes is proper, contains the
cofinite filter and satisfies (F2), and the family `primesFamily` is coherent and not
trivial. -/
theorem primes_fubini :
    (fubini primesCol).NeBot ∧ fubini primesCol ≤ Filter.cofinite ∧
      (∀ T : Set Nat.Primes, (∀ A ∈ fubini primesCol, (T ∩ Aᶜ).Finite) → T.Finite) ∧
      Coherent (fubini primesCol) primesFamily ∧
      ¬ IsTrivial (fubini primesCol) primesFamily :=
  ⟨fubini_neBot primesCol_fiber_infinite, fubini_le_cofinite primesCol,
    fun _ => finite_of_forall_inter_compl, fubiniFamily_coherent _ _ _,
    fubiniFamily_not_isTrivial _ _ _ primesCol_fiber_infinite fun p => by
      have : Fact (p : ℕ).Prime := ⟨p.prop⟩
      exact zero_ne_one⟩

end Literature.Alderliefste2612_04455
