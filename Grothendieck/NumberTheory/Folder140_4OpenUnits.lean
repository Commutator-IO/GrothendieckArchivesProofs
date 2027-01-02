/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.NumberTheory.Folder140_3ZHatPadic
import Grothendieck.Attr

/-!
# Open subgroups of `Ẑ^*`

An arithmetic lemma for pages 198 and 199 of folder 140-4, where the image of a cyclotomic character
is supposed to be an open subgroup `H` of `Ẑ^*`: for every `N ≥ 1` there is an `h` of `H` such that
`h^N - 1` divides a positive integer in `Ẑ`. The lemma is ours; it is used in
`Folder140_4QuasiUnipotent`.

## Main results

* `exists_residue`: an open subgroup of `Ẑ^*` contains the units congruent to `1` modulo some `q`;
* `exists_pow_sub_one_mul_eq`: the lemma above.

## References

* A. Grothendieck, cote 140-4, pp. 198, 199; `docs/review/folder-140-inventory.md`
-/

@[expose] public section

namespace Grothendieck.Folder140_3.ZHat

open Nat (Primes)

/-- An open subgroup of `Ẑ^*` contains the units congruent to `1` modulo some `q`. -/
lemma exists_residue (H : Subgroup ZHatˣ) (hH : IsOpen (H : Set ZHatˣ)) :
    ∃ q : ℕ+, ∀ a : ZHatˣ, toZMod q a = 1 → a ∈ H := by
  obtain ⟨O, hO, hOH⟩ := Units.isInducing_embedProduct.isOpen_iff.1 hH
  have h1 : Units.embedProduct ZHat 1 ∈ O := by
    change (1 : ZHatˣ) ∈ Units.embedProduct ZHat ⁻¹' O
    rw [hOH]
    exact H.one_mem
  obtain ⟨U, V, hU, hV, hU1, hV1, hUV⟩ := isOpen_prod_iff.1 hO 1 1 h1
  obtain ⟨m, hm⟩ := exists_toZMod_subset hU hU1
  obtain ⟨n, hn⟩ := exists_toZMod_subset (hV.preimage MulOpposite.continuous_op) hV1
  refine ⟨m * n, fun a ha => ?_⟩
  have key : ∀ (b : ZHat) (k : ℕ+), (k : ℕ) ∣ ((m * n : ℕ+) : ℕ) → toZMod (m * n) b = 1 →
      toZMod k b = toZMod k 1 := fun b k hk hb => by
    rw [← castHom_toZMod b hk, hb, map_one, map_one]
  have ha' : toZMod (m * n) (a⁻¹ : ZHatˣ) = 1 := by
    have h2 := congrArg (toZMod (m * n)) a.mul_inv
    rwa [map_mul, ha, one_mul, map_one] at h2
  change a ∈ (H : Set ZHatˣ)
  rw [← hOH]
  refine hUV ⟨hm _ (key _ m ?_ ha), hn _ (key _ n ?_ ha')⟩
  · exact ⟨n, by rw [PNat.mul_coe]⟩
  · exact ⟨m, by rw [PNat.mul_coe, mul_comm]⟩

/-- For a prime `p > N + 1` some integer prime to `p` has an `N`-th power not congruent to `1`. -/
lemma exists_unit_pow_ne_one {p N : ℕ} [Fact p.Prime] (hN : 0 < N) (hp : N + 1 < p) :
    ∃ a : ℤ_[p]ˣ, IsUnit ((a : ℤ_[p]) ^ N - 1) := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have ho : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient, Nat.totient_prime Fact.out]
  have hgN : g ^ N ≠ 1 := fun h => by
    have := Nat.le_of_dvd hN (orderOf_dvd_of_pow_eq_one h)
    omega
  obtain ⟨x, hx⟩ := ZMod.ringHom_surjective (PadicInt.toZMod (p := p)) (g : ZMod p)
  have hunit : ∀ y : ℤ_[p], PadicInt.toZMod y ≠ 0 → IsUnit y := fun y hy => by
    by_contra h
    rw [← mem_nonunits_iff, ← IsLocalRing.mem_maximalIdeal, ← PadicInt.ker_toZMod] at h
    exact hy h
  have hxu : IsUnit x := hunit x (by rw [hx]; exact g.ne_zero)
  refine ⟨hxu.unit, hunit _ ?_⟩
  rw [IsUnit.unit_spec, map_sub, map_pow, hx, map_one, sub_ne_zero]
  exact fun h => hgN (Units.ext (by rw [Units.val_pow_eq_pow_val, h, Units.val_one]))

/-- An open subgroup `H` of `Ẑ^*` contains, for every `N ≥ 1`, an `h` such that `h^N - 1` divides a
positive integer. -/
theorem exists_pow_sub_one_mul_eq (H : Subgroup ZHatˣ) (hH : IsOpen (H : Set ZHatˣ)) {N : ℕ}
    (hN : 0 < N) : ∃ h ∈ H, ∃ m : ℕ, 0 < m ∧ ∃ z : ZHat, ((h : ZHat) ^ N - 1) * z = m := by
  obtain ⟨q, hq⟩ := exists_residue H hH
  set Q : ℕ := q * (N + 1).factorial with hQ
  have hQ0 : 0 < Q := mul_pos q.pos (Nat.factorial_pos _)
  set m : ℕ := (1 + Q) ^ N - 1 with hm
  have hm1 : 1 ≤ (1 + Q) ^ N := Nat.one_le_pow _ _ (by omega)
  have hm0 : 0 < m := Nat.sub_pos_of_lt (Nat.one_lt_pow hN.ne' (by omega))
  have key : ∀ p : Primes, ∃ a : ℤ_[p]ˣ, (∃ t, (a : ℤ_[p]) - 1 = q * t) ∧
      ∃ w, ((a : ℤ_[p]) ^ N - 1) * w = m := by
    intro p
    have hunit : ∀ n : ℕ, ¬(p : ℕ) ∣ n → IsUnit (n : ℤ_[p]) := fun n hn => by
      rw [PadicInt.isUnit_iff, PadicInt.norm_natCast_eq_one_iff]
      exact (Nat.Prime.coprime_iff_not_dvd p.property).2 hn
    by_cases hpQ : (p : ℕ) ∣ Q
    · have hu := hunit (1 + Q) fun h =>
        p.property.one_lt.ne' (Nat.dvd_one.1 ((Nat.dvd_add_left hpQ).1 h))
      refine ⟨hu.unit, ⟨((N + 1).factorial : ℤ_[p]), ?_⟩, 1, ?_⟩
      · rw [IsUnit.unit_spec, hQ]
        push_cast
        ring
      · rw [IsUnit.unit_spec, mul_one, hm, Nat.cast_sub hm1, Nat.cast_pow, Nat.cast_one]
    · have hqu := hunit q fun h => hpQ (h.mul_right _)
      have hpN : N + 1 < p := by
        by_contra h
        exact hpQ (((Nat.Prime.dvd_factorial p.property).2 (not_lt.1 h)).mul_left _)
      obtain ⟨a, ha⟩ := exists_unit_pow_ne_one hN hpN
      refine ⟨a, ?_, ?_⟩
      · obtain ⟨t, ht⟩ := hqu.dvd (a := (a : ℤ_[p]) - 1)
        exact ⟨t, ht⟩
      · obtain ⟨t, ht⟩ := ha.dvd (a := (m : ℤ_[p]))
        exact ⟨t, ht.symm⟩
  choose a ht hw using key
  choose t ht using ht
  choose w hw using hw
  refine ⟨Units.mapEquiv (equivPadic.symm : _ ≃* ZHat) (MulEquiv.piUnits.symm a), hq _ ?_, m, hm0,
    equivPadic.symm w, ?_⟩
  · have h1 : equivPadic.symm (fun p => (a p : ℤ_[p])) = 1 + q * equivPadic.symm t := by
      apply equivPadic.injective
      rw [map_add, map_mul, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply, map_one,
        map_natCast]
      funext p
      exact (sub_eq_iff_eq_add'.1 (ht p))
    change toZMod q (equivPadic.symm fun p => (a p : ℤ_[p])) = 1
    rw [h1, map_add, map_mul, map_one, map_natCast, ZMod.natCast_self, zero_mul, add_zero]
  · apply equivPadic.injective
    change equivPadic (((equivPadic.symm fun p => (a p : ℤ_[p])) ^ N - 1) * _) = _
    rw [map_mul, map_sub, map_pow, map_one, RingEquiv.apply_symm_apply,
      RingEquiv.apply_symm_apply, map_natCast]
    exact funext hw

end Grothendieck.Folder140_3.ZHat
