/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.NumberTheory.Folder140_3ZHat
import Grothendieck.Attr

/-!
# The ring `Ẑ` is the product of the rings `ℤ_p`

For the ring `ZHat` of `Folder140_3ZHat`. Page 106 of folder 140-3 uses the decomposition for
`SL(2, Ẑ)/{±1}`; nothing here is a statement of a page.

## What is proved

* `ZHat.toPadic`: the projection `Ẑ → ℤ_p`; `ZHat.toZModPow_toPadic` compares the residues.
* `ZHat.ext_toPadic`, `ZHat.exists_toPadic`, `ZHat.equivPadic`: `Ẑ ≃ ∏_p ℤ_p`, as rings.

## References

* A. Grothendieck, cote 140-3, p. 106; `docs/review/folder-140-inventory.md`
-/

@[expose] public section

namespace Grothendieck.Folder140_3.ZHat

open Nat (Primes)

instance factPrimes (p : Primes) : Fact (p : ℕ).Prime := ⟨p.property⟩

variable (p : ℕ) [hp : Fact p.Prime]

/-- The power `p ^ k` as a positive integer. -/
def primePow (k : ℕ) : ℕ+ := ⟨p ^ k, pow_pos hp.out.pos k⟩

lemma toZMod_compat (k₁ k₂ : ℕ) (hk : k₁ ≤ k₂) :
    (ZMod.castHom (pow_dvd_pow p hk) (ZMod (p ^ k₁))).comp (toZMod (primePow p k₂)) =
      toZMod (primePow p k₁) :=
  RingHom.ext fun x => castHom_toZMod x (m := primePow p k₁) (n := primePow p k₂)
    (pow_dvd_pow p hk)

/-- The projection `Ẑ → ℤ_p`. -/
noncomputable def toPadic : ZHat →+* ℤ_[p] :=
  PadicInt.lift (f := fun k => toZMod (primePow p k)) (toZMod_compat p)

lemma toZModPow_toPadic (k : ℕ) (x : ZHat) :
    PadicInt.toZModPow k (toPadic p x) = toZMod (primePow p k) x :=
  congr($(PadicInt.lift_spec (toZMod_compat p) k) x)

variable {p}

/-- An element of `Ẑ` is determined by its projections to the `ℤ_p`. -/
lemma ext_toPadic {x y : ZHat} (h : ∀ p : Primes, toPadic p x = toPadic p y) : x = y := by
  refine ext_toZMod fun n => ?_
  obtain ⟨k, hk⟩ := ZMod.intCast_surjective (toZMod n x)
  obtain ⟨l, hl⟩ := ZMod.intCast_surjective (toZMod n y)
  rw [← hk, ← hl, ZMod.intCast_eq_intCast_iff_dvd_sub, Int.natCast_dvd,
    Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p i hp hi
  have : Fact p.Prime := ⟨hp⟩
  rw [← Int.natCast_dvd, ← ZMod.intCast_eq_intCast_iff_dvd_sub]
  have h1 := congr_arg (PadicInt.toZModPow i) (h ⟨p, hp⟩)
  change PadicInt.toZModPow i (toPadic p x) = PadicInt.toZModPow i (toPadic p y) at h1
  rw [toZModPow_toPadic, toZModPow_toPadic, ← castHom_toZMod x (m := primePow p i) (n := n) hi,
    ← castHom_toZMod y (m := primePow p i) (n := n) hi, ← hk, ← hl, map_intCast, map_intCast] at h1
  exact h1

/-- A family of elements of the `ℤ_p` comes from an element of `Ẑ`. -/
lemma exists_toPadic (z : ∀ p : Primes, ℤ_[p]) : ∃ x : ZHat, ∀ p : Primes, toPadic p x = z p := by
  have h1 (n : ℕ+) : ∃ k : ℕ, ∀ p : Primes, (p : ℕ) ∣ n →
      (k : ZMod ((p : ℕ) ^ (n : ℕ))) = PadicInt.toZModPow n (z p) := by
    let t : Finset Primes := (n : ℕ).primeFactors.subtype Nat.Prime
    obtain ⟨k, hk⟩ := Nat.chineseRemainderOfFinset
      (fun p : Primes => (PadicInt.toZModPow (n : ℕ) (z p)).val) (fun p => (p : ℕ) ^ (n : ℕ)) t
      (fun p _ => pow_ne_zero _ p.property.ne_zero) (fun p _ q _ hpq =>
        Nat.Coprime.pow _ _ ((Nat.coprime_primes p.property q.property).2
          fun h => hpq (Subtype.ext h)))
    refine ⟨k, fun p hp => ?_⟩
    have h2 := hk p (Finset.mem_subtype.2 (Nat.mem_primeFactors.2 ⟨p.property, hp, n.ne_zero⟩))
    have : NeZero ((p : ℕ) ^ (n : ℕ)) := ⟨pow_ne_zero _ p.property.ne_zero⟩
    rw [(ZMod.natCast_eq_natCast_iff _ _ _).2 h2, ZMod.natCast_zmod_val]
  choose k hk using h1
  have h2 (n : ℕ+) (p : Primes) (i : ℕ) (hi : (p : ℕ) ^ i ∣ n) (hi0 : i ≠ 0) :
      (k n : ZMod ((p : ℕ) ^ i)) = PadicInt.toZModPow i (z p) := by
    have h3 : i ≤ n := (Nat.lt_pow_self p.property.one_lt).le.trans (Nat.le_of_dvd n.pos hi)
    have h4 := congr_arg (ZMod.castHom (pow_dvd_pow (p : ℕ) h3) (ZMod ((p : ℕ) ^ i)))
      (hk n p ((dvd_pow_self _ hi0).trans hi))
    rw [map_natCast] at h4
    exact h4.trans congr($(PadicInt.zmod_cast_comp_toZModPow i n h3) (z p))
  refine ⟨⟨fun n => (k n : ZMod n), fun m n hmn => ?_⟩, fun p => ?_⟩
  · change ZMod.castHom hmn (ZMod m) (k n : ZMod n) = (k m : ZMod m)
    rw [map_natCast, ← Int.cast_natCast, ← Int.cast_natCast (k m),
      ZMod.intCast_eq_intCast_iff_dvd_sub, Int.natCast_dvd, Nat.dvd_iff_prime_pow_dvd_dvd]
    intro p i hp hi
    rcases eq_or_ne i 0 with rfl | hi0
    · rw [pow_zero]
      exact one_dvd _
    · rw [← Int.natCast_dvd, ← ZMod.intCast_eq_intCast_iff_dvd_sub, Int.cast_natCast,
        Int.cast_natCast]
      exact (h2 n ⟨p, hp⟩ i (hi.trans hmn) hi0).trans (h2 m ⟨p, hp⟩ i hi hi0).symm
  · refine PadicInt.ext_of_toZModPow.1 fun i => ?_
    rw [toZModPow_toPadic]
    rcases eq_or_ne i 0 with rfl | hi0
    · have : Subsingleton (ZMod ((p : ℕ) ^ 0)) := by
        rw [pow_zero]
        infer_instance
      exact Subsingleton.elim _ _
    · exact h2 (primePow p i) p i dvd_rfl hi0

/-- `Ẑ` is the product of the rings `ℤ_p`. -/
noncomputable def equivPadic : ZHat ≃+* ∀ p : Primes, ℤ_[p] :=
  RingEquiv.ofBijective (RingHom.pi fun p : Primes => toPadic p)
    ⟨fun _ _ h => ext_toPadic fun p => congr_fun h p, fun z => by
      obtain ⟨x, hx⟩ := exists_toPadic z
      exact ⟨x, funext hx⟩⟩

lemma equivPadic_apply (x : ZHat) (p : Primes) : equivPadic x p = toPadic p x := rfl

end Grothendieck.Folder140_3.ZHat
