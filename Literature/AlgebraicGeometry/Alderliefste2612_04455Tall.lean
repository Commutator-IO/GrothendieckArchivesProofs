/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Literature.AlgebraicGeometry.Alderliefste2612_04455Equalizer

/-!
# Alderliefste, hexagon:2612.04455: condition (F2) is necessary

Alderliefste (AI-produced research programme; not checked by a human), hexagon:2612.04455,
version 2 (19 December 2026, https://hexagonmath.org/2612.04455v2), *Adding at least `ℵ₂` Cohen
reals makes every free ultrafilter cover of `Spec ℤ` effective for quasi-coherent descent*.
Lemma `claim-I` of the working paper of Gemini 4 Neon behind it, which this file follows, is
in version 2 the equivalence (1) ⇔ (2) of Proposition `cover`, (F2) being the tallness of the
dual ideal, see `Alderliefste2612_04455ColumnFilter`.

Let `F` be a filter on the primes satisfying (F1) (`{p}ᶜ ∈ F` for every prime `p`).
hexagon:2612.04455 (AI-produced, checked by no person), Lemma `claim-I`, states that every
`ℤ`-module `M` is the equalizer of `∏_{A ∈ F} M_A ⇉ ∏_{A, B ∈ F} M_{A ∪ B}` if and only if `F`
satisfies

* (F2) a set of primes meeting every `Aᶜ`, `A ∈ F`, in a finite set is finite.

`Alderliefste2612_04455Equalizer` proves sufficiency. This file proves necessity, with the
paper's test module `M = ⊕_p ℤ/p` (first paragraph of the proof), and assembles the equivalence.

## Main results

* `isLocalizedModule_kill`: the map `⊕_p ℤ/p → ⊕_{p ∉ A} ℤ/p` killing the coordinates in `A`
  is a localisation at `S_A`.
* `finite_of_exists_of_compatible`: if every compatible family of localisations of `⊕_p ℤ/p`
  comes from `⊕_p ℤ/p`, then (F2) holds.
* `f2_iff_existsOfCompatible`, `f2_iff_existsUniqueOfCompatible`: under (F1), (F2) holds if and
  only if every `ℤ`-module (in `Type`) is the equalizer of its localisations.
* `existsUniqueOfCompatible_fubini`: the Fubini filter of the primes has the equalizer property.

## The proof

For `T` with `T ∩ Aᶜ` finite for all `A ∈ F`, the indicators `x_A = 1_{T ∩ Aᶜ} ∈ ⊕_{p ∉ A} ℤ/p`
form a compatible family. If it comes from `m ∈ ⊕_p ℤ/p`, then `m_p = x_{{p}ᶜ}(p) = 1` for every
`p ∈ T` by (F1), so `T` lies in the finite support of `m`.

## Not formalised

Stacks 0EUA (from the equalizer condition to a universal effective epimorphism of affine
schemes) and the passage to schemes (the paper's Claim II, in ZF + BPI). The equalizer property
is stated for modules and localisations in `Type`.

## References

* Alderliefste, hexagon:2612.04455v2 (AI-produced, checked by no person), Proposition `cover`;
  Lemma `claim-I` of the working paper of Gemini 4 Neon (first paragraph of its proof)
* Stacks Project, Tag 0EUA
-/

@[expose] public section

namespace Literature.Alderliefste2612_04455

open Set

attribute [local instance] Classical.propDecidable

local instance (p : Nat.Primes) : Fact (p : ℕ).Prime := ⟨p.prop⟩

/-- The test module `⊕_p ℤ/p`. -/
abbrev SumZMod : Type := Π₀ p : Nat.Primes, ZMod (p : ℕ)

/-- `⊕_{p ∉ A} ℤ/p`, the elements of `⊕_p ℤ/p` vanishing on `A`. -/
def offSupp (A : Set Nat.Primes) : Submodule ℤ SumZMod where
  carrier := {v | ∀ p ∈ A, v p = 0}
  add_mem' ha hb p hp := by simp [ha p hp, hb p hp]
  zero_mem' _ _ := rfl
  smul_mem' c v hv p hp := by simp [hv p hp]

theorem intCast_ne_zero_of_mem_S {A : Set Nat.Primes} {q : Nat.Primes} (hq : q ∉ A) {s : ℤ}
    (hs : s ∈ S A) : (s : ZMod (q : ℕ)) ≠ 0 := fun h =>
  not_dvd_of_mem_S_of_notMem hq hs ((ZMod.intCast_zmod_eq_zero_iff_dvd s q).1 h)

theorem coe_smul_apply {A : Set Nat.Primes} (s : ℤ) (y : offSupp A) (q : Nat.Primes) :
    ((s • y : offSupp A) : SumZMod) q = (s : ZMod (q : ℕ)) * (y : SumZMod) q := by
  rw [Submodule.coe_smul, DFinsupp.smul_apply, zsmul_eq_mul]

/-- The map `⊕_p ℤ/p → ⊕_{p ∉ A} ℤ/p` killing the coordinates in `A`. -/
noncomputable def kill (A : Set Nat.Primes) : SumZMod →ₗ[ℤ] offSupp A :=
  LinearMap.codRestrict (offSupp A) (DFinsupp.filterLinearMap ℤ _ (· ∉ A)) fun v p hp => by
    simp [DFinsupp.filter_apply, hp]

theorem kill_apply (A : Set Nat.Primes) (v : SumZMod) (q : Nat.Primes) :
    ((kill A v : offSupp A) : SumZMod) q = if q ∈ A then 0 else v q := by
  change DFinsupp.filter (· ∉ A) v q = _
  rw [DFinsupp.filter_apply]
  by_cases hq : q ∈ A <;> simp [hq]

theorem kill_coe {A : Set Nat.Primes} (y : offSupp A) : kill A (y : SumZMod) = y := by
  refine Subtype.ext (DFinsupp.ext fun q => ?_)
  rw [kill_apply]
  split_ifs with hq
  · exact (y.prop q hq).symm
  · rfl

instance isLocalizedModule_kill (A : Set Nat.Primes) : IsLocalizedModule (S A) (kill A) where
  map_units s := by
    rw [Module.End.isUnit_iff]
    constructor
    · intro y z h
      simp only [Module.algebraMap_end_apply] at h
      refine Subtype.ext (DFinsupp.ext fun q => ?_)
      have hq := congrArg (fun w : offSupp A => (w : SumZMod) q) h
      simp only [coe_smul_apply] at hq
      by_cases hqA : q ∈ A
      · rw [y.prop q hqA, z.prop q hqA]
      · exact mul_left_cancel₀ (intCast_ne_zero_of_mem_S hqA s.prop) hq
    · intro y
      refine ⟨⟨DFinsupp.mapRange (β₁ := fun q : Nat.Primes => ZMod (q : ℕ))
        (β₂ := fun q : Nat.Primes => ZMod (q : ℕ)) (fun q a => ((s : ℤ) : ZMod (q : ℕ))⁻¹ * a)
        (fun _ => mul_zero _) (y : SumZMod), fun q hq => by simp [y.prop q hq]⟩, ?_⟩
      simp only [Module.algebraMap_end_apply]
      refine Subtype.ext (DFinsupp.ext fun q => ?_)
      rw [coe_smul_apply]
      dsimp only
      rw [DFinsupp.mapRange_apply]
      by_cases hqA : q ∈ A
      · rw [y.prop q hqA, mul_zero, mul_zero]
      · rw [← mul_assoc, mul_inv_cancel₀ (intCast_ne_zero_of_mem_S hqA s.prop), one_mul]
  surj y := ⟨((y : SumZMod), 1), by rw [one_smul, kill_coe]⟩
  exists_of_eq {x₁ x₂} h := by
    have hA : ∀ q ∈ (x₁ - x₂).support, q ∈ A := fun q hq => by
      by_contra hqA
      apply (DFinsupp.mem_support_iff.1 hq)
      have := congrArg (fun w : offSupp A => (w : SumZMod) q) h
      simp only [kill_apply, hqA, ↓reduceIte] at this
      rw [DFinsupp.sub_apply, this, sub_self]
    set c : ℤ := ∏ q ∈ (x₁ - x₂).support, ((q : ℕ) : ℤ)
    have hc0 : ∀ q ∈ (x₁ - x₂).support, (c : ZMod (q : ℕ)) = 0 := fun q hq =>
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2
        (Finset.dvd_prod_of_mem (fun q : Nat.Primes => ((q : ℕ) : ℤ)) hq)
    refine ⟨⟨c, prod_mem fun q hq => prime_mem_S (hA q hq)⟩, DFinsupp.ext fun q => ?_⟩
    rw [Submonoid.smul_def, Submonoid.smul_def, DFinsupp.smul_apply, DFinsupp.smul_apply,
      zsmul_eq_mul, zsmul_eq_mul]
    dsimp only
    by_cases hq : q ∈ (x₁ - x₂).support
    · rw [hc0 q hq, zero_mul, zero_mul]
    · rw [← sub_eq_zero, ← mul_sub, ← DFinsupp.sub_apply, DFinsupp.notMem_support_iff.1 hq,
        mul_zero]

theorem tr_kill {A C : Set Nat.Primes} (h : A ⊆ C) (y : offSupp A) :
    tr kill h y = kill C (y : SumZMod) := by
  conv_lhs => rw [← kill_coe y]
  exact tr_apply_f kill h _

/-- The indicator of `T ∩ Aᶜ` in `⊕_{p ∉ A} ℤ/p` (zero if `T ∩ Aᶜ` is infinite). -/
noncomputable def indic (T A : Set Nat.Primes) : offSupp A :=
  if h : (T ∩ Aᶜ).Finite then
    ⟨DFinsupp.mk h.toFinset fun _ => 1, fun p hp => by simp [DFinsupp.mk_apply, hp]⟩
  else 0

theorem indic_apply {T A : Set Nat.Primes} (h : (T ∩ Aᶜ).Finite) (q : Nat.Primes) :
    ((indic T A : offSupp A) : SumZMod) q = if q ∈ T ∧ q ∉ A then 1 else 0 := by
  simp only [indic, h, dite_true, DFinsupp.mk_apply, Finite.mem_toFinset, mem_inter_iff,
    mem_compl_iff]
  split_ifs <;> rfl

/-- Necessity of (F2), with the test module `⊕_p ℤ/p`: if every compatible family of its
localisations comes from `⊕_p ℤ/p`, then (F2) holds. -/
theorem finite_of_exists_of_compatible {F : Filter Nat.Primes}
    (hF1 : ∀ p : Nat.Primes, ({p}ᶜ : Set Nat.Primes) ∈ F)
    (h : ∀ x : ∀ A, offSupp A, Compatible kill F x → ∃ m, ∀ A ∈ F, kill A m = x A)
    (T : Set Nat.Primes) (hT : ∀ A ∈ F, (T ∩ Aᶜ).Finite) : T.Finite := by
  obtain ⟨m, hm⟩ := h (indic T) fun A hA B hB => by
    rw [tr_kill, tr_kill]
    refine Subtype.ext (DFinsupp.ext fun q => ?_)
    rw [kill_apply, kill_apply, indic_apply (hT A hA), indic_apply (hT B hB)]
    by_cases hq : q ∈ A ∪ B
    · simp only [hq, ↓reduceIte]
    · rw [mem_union, not_or] at hq
      simp only [hq.1, hq.2, not_false_eq_true, and_true]
  refine m.support.finite_toSet.subset fun p hp => ?_
  have h1 := congrArg (fun w : offSupp {p}ᶜ => (w : SumZMod) p) (hm _ (hF1 p))
  simp only [kill_apply, indic_apply (hT _ (hF1 p)), mem_compl_iff, mem_singleton_iff,
    not_true_eq_false, ↓reduceIte, not_false_eq_true, and_true, hp] at h1
  rw [Finset.mem_coe, DFinsupp.mem_support_iff, h1]
  exact one_ne_zero

/-- The equalizer property of Lemma I, surjectivity part: for every `ℤ`-module `M` and every
family of localisations `f A : M → M_A` at the `S_A`, every compatible family comes from `M`. -/
def ExistsOfCompatible (F : Filter Nat.Primes) : Prop :=
  ∀ (M : Type) [AddCommGroup M] (L : Set Nat.Primes → Type) [∀ A, AddCommGroup (L A)]
    (f : ∀ A, M →ₗ[ℤ] L A) [∀ A, IsLocalizedModule (S A) (f A)] (x : ∀ A, L A),
    Compatible f F x → ∃ m, ∀ A ∈ F, f A m = x A

/-- The equalizer property of Lemma I: every `ℤ`-module `M` is the equalizer of
`∏_{A ∈ F} M_A ⇉ ∏_{A, B ∈ F} M_{A ∪ B}`. -/
def ExistsUniqueOfCompatible (F : Filter Nat.Primes) : Prop :=
  ∀ (M : Type) [AddCommGroup M] (L : Set Nat.Primes → Type) [∀ A, AddCommGroup (L A)]
    (f : ∀ A, M →ₗ[ℤ] L A) [∀ A, IsLocalizedModule (S A) (f A)] (x : ∀ A, L A),
    Compatible f F x → ∃! m, ∀ A ∈ F, f A m = x A

/-- Lemma I of hexagon:2612.04455, surjectivity form: under (F1), (F2) holds if and only if
every compatible family of localisations of every `ℤ`-module comes from the module. -/
theorem f2_iff_existsOfCompatible {F : Filter Nat.Primes}
    (hF1 : ∀ p : Nat.Primes, ({p}ᶜ : Set Nat.Primes) ∈ F) :
    (∀ T : Set Nat.Primes, (∀ A ∈ F, (T ∩ Aᶜ).Finite) → T.Finite) ↔ ExistsOfCompatible F :=
  ⟨fun hF2 _ _ _ _ f _ _ hx => exists_of_compatible f hF1 hF2 hx,
    fun h => finite_of_exists_of_compatible hF1 fun x hx => h SumZMod _ kill x hx⟩

/-- Lemma I of hexagon:2612.04455: under (F1), (F2) holds if and only if every `ℤ`-module is
the equalizer of its localisations. -/
theorem f2_iff_existsUniqueOfCompatible {F : Filter Nat.Primes}
    (hF1 : ∀ p : Nat.Primes, ({p}ᶜ : Set Nat.Primes) ∈ F) :
    (∀ T : Set Nat.Primes, (∀ A ∈ F, (T ∩ Aᶜ).Finite) → T.Finite) ↔
      ExistsUniqueOfCompatible F :=
  ⟨fun hF2 _ _ _ _ f _ _ hx => existsUnique_of_compatible f hF1 hF2 hx,
    fun h => finite_of_exists_of_compatible hF1 fun x hx => (h SumZMod _ kill x hx).exists⟩

/-- The Fubini filter of the primes has the equalizer property. -/
theorem existsUniqueOfCompatible_fubini : ExistsUniqueOfCompatible (fubini primesCol) :=
  fun _ _ _ _ f _ _ hx => fubini_existsUnique_of_compatible f hx

end Literature.Alderliefste2612_04455
