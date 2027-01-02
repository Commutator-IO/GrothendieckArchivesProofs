/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
import Grothendieck.Attr

/-!
# Folder 154, pages 55, 57 and 85: the transport along a half-turn, the subgroups and their indices

`Σ` is a system of `n` pseudo-lines, `D_i` one of them, `D` a relative position close to `D_i`.
Page 57 frames the parallel transport of the polygon `Pol(D)` along a half-turn of `D` around
`D_i`, « `λ(t) = t − (n − 1)` ». Here `λ` is given by this formula (`lam`), in the dihedral group of
order `4n` which acts on the places `ℤ/2n` of the polygon (`polyAct`), and what the pages say of it
is proved.

Why a half-turn gives this formula, and why the polygons are ramified with index `n` around the
supersingular vertices of `𝒳₀`, was explained by J. Hessler: this is in
`Literature.Combinatorics.Hessler2612Workshop`, in the same namespace.

## Main results

* `orderOf_lam`, `orderOf_lam_sq`: the orders of the half-turn and of the full turn `λ²`;
* `gcd_half`, `gcd_full`, `zpowers_lam_of_even`, `zpowers_lam_of_odd`, `zpowers_lam_sq`,
  `index_of_lam_mem`, `index_of_lam_sq_mem`, `toKlein_surjective_ker`: the subgroups of page 57 in
  the dihedral group of order `4n` and their indices, for every `n ≥ 1`. As read the page writes
  « `𝔻⁺_{2n} ≃ ℤ/nℤ` », but this group has order `2n` (`rotations_equiv_fails`,
  `rotations_equiv`); its indices are right;
* `rho_eq`, `chi_eq`, `rho_eq_lam`: page 55, the same formula from the reflections
  `σ_i(t) = l_i - t` along a chain of faces, with `χ = ∑ (ν_s - 1) = n - 1`.

## What is not proved

The numbers `l_s`, `l_a` of page 55 are taken from the page. That page takes a chain of `2n` faces,
and page 58 corrects the number to `2 (n - 1)`; only its parity matters in `rho_eq`, and
`rho_eq_lam` has two faces for each vertex of `D_i`. The image of `π₁` is not computed here.

## References

* A. Grothendieck, Folder 154, pp. 6, 55, 57, 85 (reading `transcripts/154/154.modern.tex`)
-/

@[expose] public section

namespace Grothendieck.Folder154Transport

open DihedralGroup

/-! ## The transport in the dihedral group, order and ramification -/

section Transport

/-- Two banks: `n + n = 0`. -/
theorem bank (n : ℕ) : (n : ZMod (2 * n)) + n = 0 := by
  have := ZMod.natCast_self (2 * n)
  push_cast at this
  linear_combination this

/-- The dihedral group `𝔻_N` acting on the places `ℤ/N` of the polygon: `r i` is the translation
`t ↦ t + i`, `sr i` the reflection `t ↦ -i - t`. -/
def polyAct (N : ℕ) : DihedralGroup N →* Equiv.Perm (ZMod N) :=
  MonoidHom.mk' (fun g => match g with
    | r i => Equiv.addRight i
    | sr i => Equiv.subLeft (-i)) (by
    rintro (i | i) (j | j) <;> ext t <;> simp <;> ring)

@[simp] theorem polyAct_r (N : ℕ) (i t : ZMod N) : polyAct N (r i) t = t + i := rfl
@[simp] theorem polyAct_sr (N : ℕ) (i t : ZMod N) : polyAct N (sr i) t = -i - t := rfl

/-- The parallel transport `λ` along a half-turn, in the group `𝔻_{2n}` of the polygon `Pol(D)`:
the translation by `-(n - 1)`. That this is the transport is `turn_eq_lam`. -/
@[montpellier "154, 57"]
def lam (n : ℕ) : DihedralGroup (2 * n) := r (-((n : ZMod (2 * n)) - 1))

/-- Page 57: `λ(t) = t - (n - 1)`. -/
@[montpellier "154, 57"]
theorem polyAct_lam (n : ℕ) (t : ZMod (2 * n)) : polyAct (2 * n) (lam n) t = t - (n - 1) := by
  rw [lam, polyAct_r]; ring

/-- Page 57: the square of the half-turn is `λ'(t) = t - 2 (n - 1)`. -/
@[montpellier "154, 57"]
theorem polyAct_lam_sq (n : ℕ) (t : ZMod (2 * n)) :
    polyAct (2 * n) (lam n ^ 2) t = t - 2 * (n - 1) := by
  rw [lam, r_pow, polyAct_r]; push_cast; ring

variable {n : ℕ}

/-- The half-turn made in the other direction has the inverse effect, `t ↦ t + (n - 1)`; it is
the conjugate of `λ` by the reflections of the polygon. -/
@[montpellier "154, 57"]
theorem lam_inv (n : ℕ) (i : ZMod (2 * n)) :
    sr i * lam n * (sr i)⁻¹ = (lam n)⁻¹ ∧
      ∀ t, polyAct (2 * n) (lam n)⁻¹ t = t + (n - 1) := by
  constructor
  · simp only [lam, inv_sr, sr_mul_r, sr_mul_sr, inv_r]; congr 1; ring
  · intro t; rw [lam, inv_r, polyAct_r, neg_neg]

/-- The full turn is the rotation by two places. -/
theorem lam_sq (n : ℕ) : lam n ^ 2 = r 2 := by
  rw [lam, r_pow]; congr 1; push_cast; linear_combination -bank n

theorem lam_eq_pow (hn : 0 < n) : lam n = (r 1 ^ (n - 1))⁻¹ := by
  rw [r_one_pow, inv_r, lam, Nat.cast_sub hn, Nat.cast_one]

/-- **Page 57: the greatest common divisor of `n - 1` and `2n`** is `1` if `n` is even and `2` if
`n` is odd (`n = 1` included: `gcd (0, 2) = 2`). -/
@[montpellier "154, 57"]
theorem gcd_half (hn : 0 < n) : Nat.gcd (n - 1) (2 * n) = if Even n then 1 else 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have : 2 * (m + 1) = 2 + m * 2 := by ring
  rw [Nat.add_sub_cancel, this, Nat.gcd_add_mul_left_right]
  split_ifs with h
  · exact Nat.Coprime.symm (Nat.coprime_two_left.2 (by grind))
  · exact Nat.gcd_eq_right (by grind)

/-- **Page 57: the greatest common divisor of `2 (n - 1)` and `2n` is always `2`.** -/
@[montpellier "154, 57"]
theorem gcd_full (hn : 0 < n) : Nat.gcd (2 * (n - 1)) (2 * n) = 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.gcd_mul_left, Nat.add_sub_cancel]; simp

/-- The order of the half-turn: `2n` if `n` is even, `n` if `n` is odd. -/
@[montpellier "154, 57"]
theorem orderOf_lam (hn : 0 < n) : orderOf (lam n) = if Even n then 2 * n else n := by
  have : NeZero (2 * n) := ⟨by omega⟩
  rw [lam_eq_pow hn, orderOf_inv, orderOf_pow, orderOf_r_one, Nat.gcd_comm, gcd_half hn]
  split_ifs <;> simp

/-- **Page 6, « indice de ramification `n` »**: the full turn around a supersingular position has
order `n` in the group of the polygon. -/
@[montpellier "154, 6"]
theorem orderOf_lam_sq (hn : 0 < n) : orderOf (lam n ^ 2) = n := by
  have : NeZero (2 * n) := ⟨by omega⟩
  have h : lam n ^ 2 = r 1 ^ 2 := by rw [lam_sq, r_one_pow]; rfl
  rw [h, orderOf_pow, orderOf_r_one, Nat.gcd_eq_right (Dvd.intro n rfl)]; simp

/-- The half-turn is also the translation by `n + 1`, as page 85 writes it (as read). -/
@[montpellier "154, 85"]
theorem lam_eq_add (n : ℕ) : lam n = r ((n : ZMod (2 * n)) + 1) := by
  rw [lam]; congr 1; linear_combination -bank n

end Transport

/-! ## The subgroups generated and their indices -/

section Index

variable {n : ℕ}

/-- The rotations `𝔻⁺_{2n}` of the polygon. -/
@[montpellier "154, 57"]
def rotations (n : ℕ) : Subgroup (DihedralGroup (2 * n)) := Subgroup.zpowers (r 1)

/-- The rotations by an even number of places. -/
@[montpellier "154, 57"]
def evenRotations (n : ℕ) : Subgroup (DihedralGroup (2 * n)) := Subgroup.zpowers (r 2)

theorem card_mult (m : ℕ) : Nat.card (Multiplicative (ZMod m)) = m :=
  (Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod m)

theorem card_rotations (n : ℕ) : Nat.card (rotations n) = 2 * n := by
  rw [rotations, Nat.card_zpowers, orderOf_r_one]

theorem card_evenRotations (hn : 0 < n) : Nat.card (evenRotations n) = n := by
  rw [evenRotations, Nat.card_zpowers, ← lam_sq, orderOf_lam_sq hn]

theorem index_rotations (hn : 0 < n) : (rotations n).index = 2 := by
  have h := (rotations n).card_mul_index
  rw [card_rotations, nat_card] at h
  exact Nat.eq_of_mul_eq_mul_left (by omega) (h.trans (by ring))

/-- « d'indice `4` ». -/
@[montpellier "154, 57"]
theorem index_evenRotations (hn : 0 < n) : (evenRotations n).index = 4 := by
  have h := (evenRotations n).card_mul_index
  rw [card_evenRotations hn, nat_card] at h
  exact Nat.eq_of_mul_eq_mul_left hn (h.trans (by ring))

/-- « `ℤ/nℤ` »: the rotations by an even number of places form a cyclic group of order `n`. -/
@[montpellier "154, 57"]
theorem evenRotations_equiv (hn : 0 < n) :
    Nonempty (evenRotations n ≃* Multiplicative (ZMod n)) := by
  have h1 : IsCyclic (evenRotations n) := inferInstanceAs (IsCyclic (Subgroup.zpowers _))
  exact ⟨mulEquivOfCyclicCardEq (by rw [card_evenRotations hn, card_mult])⟩

/-- As read, the page writes « `𝔻⁺_{2n} ≃ ℤ/nℤ` »; the group of rotations has order `2n`. -/
@[montpellier "154, 57"]
theorem rotations_equiv_fails (hn : 0 < n) :
    ¬ Nonempty (rotations n ≃* Multiplicative (ZMod n)) := by
  rintro ⟨e⟩
  have := Nat.card_congr e.toEquiv
  rw [card_rotations, card_mult] at this
  omega

/-- The rotations form a cyclic group of order `2n`. -/
@[montpellier "154, 57"]
theorem rotations_equiv (n : ℕ) : Nonempty (rotations n ≃* Multiplicative (ZMod (2 * n))) := by
  have h1 : IsCyclic (rotations n) := inferInstanceAs (IsCyclic (Subgroup.zpowers _))
  exact ⟨mulEquivOfCyclicCardEq (by rw [card_rotations, card_mult])⟩

theorem lam_mem_rotations (hn : 0 < n) : lam n ∈ rotations n := by
  rw [lam_eq_pow hn]
  exact inv_mem (pow_mem (Subgroup.mem_zpowers _) _)

/-- **Page 57, `n` even**: the half-turn generates all the rotations. -/
@[montpellier "154, 57"]
theorem zpowers_lam_of_even (hn : 0 < n) (h : Even n) :
    Subgroup.zpowers (lam n) = rotations n := by
  have : NeZero (2 * n) := ⟨by omega⟩
  refine Subgroup.eq_of_le_of_card_ge ?_ ?_
  · rw [Subgroup.zpowers_le]; exact lam_mem_rotations hn
  · rw [card_rotations, Nat.card_zpowers, orderOf_lam hn, ite_eq_left h]

/-- The full turn generates the rotations by an even number of places, for every `n`. -/
@[montpellier "154, 57"]
theorem zpowers_lam_sq (n : ℕ) : Subgroup.zpowers (lam n ^ 2) = evenRotations n := by
  rw [lam_sq, evenRotations]

/-- **Page 57, `n` odd**: the half-turn generates only the rotations by an even number of
places. -/
@[montpellier "154, 57"]
theorem zpowers_lam_of_odd (h : Odd n) : Subgroup.zpowers (lam n) = evenRotations n := by
  have : NeZero (2 * n) := ⟨by have := h.pos; omega⟩
  symm
  refine Subgroup.eq_of_le_of_card_ge ?_ ?_
  · rw [← zpowers_lam_sq, Subgroup.zpowers_le]; exact pow_mem (Subgroup.mem_zpowers _) 2
  · rw [card_evenRotations h.pos, Nat.card_zpowers, orderOf_lam h.pos,
      ite_eq_right (Nat.not_even_iff_odd.2 h)]

/-- **Page 57, the image of `π₁(𝒳)`**: a subgroup of `𝔻_{2n}` which contains the half-turn has
index `1` or `2` if `n` is even, `1`, `2` or `4` if `n` is odd. -/
@[montpellier "154, 57"]
theorem index_of_lam_mem (hn : 0 < n) (G : Subgroup (DihedralGroup (2 * n))) (hG : lam n ∈ G) :
    (Even n → G.index = 1 ∨ G.index = 2) ∧
      (Odd n → G.index = 1 ∨ G.index = 2 ∨ G.index = 4) := by
  have h := Subgroup.index_dvd_of_le ((Subgroup.zpowers_le).2 hG)
  constructor <;> intro hp
  · rw [zpowers_lam_of_even hn hp, index_rotations hn] at h
    exact (Nat.dvd_prime Nat.prime_two).1 h
  · rw [zpowers_lam_of_odd hp, index_evenRotations hn] at h
    have := Nat.le_of_dvd (by omega) h
    interval_cases G.index <;> omega

/-- **Page 57, the image of `π₁(𝒳~)`**: a subgroup which contains the full turn contains the
rotations by an even number of places, and has index `1`, `2` or `4`. -/
@[montpellier "154, 57"]
theorem index_of_lam_sq_mem (hn : 0 < n) (G : Subgroup (DihedralGroup (2 * n)))
    (hG : lam n ^ 2 ∈ G) : evenRotations n ≤ G ∧ (G.index = 1 ∨ G.index = 2 ∨ G.index = 4) := by
  have h : evenRotations n ≤ G := by rw [← zpowers_lam_sq]; exact (Subgroup.zpowers_le).2 hG
  refine ⟨h, ?_⟩
  have h := Subgroup.index_dvd_of_le h
  rw [index_evenRotations hn] at h
  have := Nat.le_of_dvd (by omega) h
  interval_cases G.index <;> omega

/-- Reduction of the places modulo `2`, `𝔻_{2n} → 𝔻₂`. -/
@[montpellier "154, 57"]
def toKlein (n : ℕ) : DihedralGroup (2 * n) →* DihedralGroup 2 :=
  MonoidHom.mk' (fun g => match g with
    | r i => r (ZMod.castHom (Dvd.intro n rfl) (ZMod 2) i)
    | sr i => sr (ZMod.castHom (Dvd.intro n rfl) (ZMod 2) i)) (by
    rintro (i | i) (j | j) <;> simp)

/-- « le quotient étant `𝔻₂ ≃ 𝔽₂ × 𝔽₂` »: `𝔻_{2n} → 𝔻₂` is surjective and its kernel is the
group of rotations by an even number of places (`𝔻₂` is Mathlib's `IsKleinFour`). -/
@[montpellier "154, 57"]
theorem toKlein_surjective_ker (n : ℕ) :
    Function.Surjective (toKlein n) ∧ (toKlein n).ker = evenRotations n := by
  constructor
  · have hs := ZMod.castHom_surjective (Dvd.intro n rfl : 2 ∣ 2 * n)
    rintro (i | i) <;> obtain ⟨j, rfl⟩ := hs i
    · exact ⟨r j, rfl⟩
    · exact ⟨sr j, rfl⟩
  · ext g
    rw [MonoidHom.mem_ker, evenRotations, Subgroup.mem_zpowers_iff]
    rcases g with i | i
    · obtain ⟨z, rfl⟩ := ZMod.intCast_surjective i
      change r (ZMod.castHom (Dvd.intro n rfl) (ZMod 2) (z : ZMod (2 * n))) = r 0 ↔ _
      rw [r.injEq, map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]
      constructor
      · rintro ⟨k, rfl⟩; exact ⟨k, by rw [r_zpow]; push_cast; rfl⟩
      · rintro ⟨k, hk⟩
        rw [r_zpow, r.injEq] at hk
        have h2 : ((2 * k : ℤ) : ZMod (2 * n)) = z := by push_cast; exact hk
        rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h2
        obtain ⟨c, hc⟩ := h2
        exact ⟨k + n * c, by push_cast at hc ⊢; linear_combination hc⟩
    · constructor
      · intro h; exact absurd h (by change sr _ ≠ r 0; exact fun h => by injection h)
      · rintro ⟨k, hk⟩; rw [r_zpow] at hk; exact absurd hk (by simp)

end Index

/-! ## Page 55: a composite of reflections -/

section Reflections

variable {R : Type*} [CommRing R]

/-- The composite `ρ_p = σ_{p-1} ⋯ σ₀` of the reflections `σ_i(t) = l_i - t`. -/
@[montpellier "154, 55"]
def rho (l : ℕ → R) : ℕ → R → R
  | 0, t => t
  | p + 1, t => l p - rho l p t

/-- The alternating sum `χ_p = l₀ - l₁ + ⋯ + (-1)^{p-1} l_{p-1}`. -/
@[montpellier "154, 55"]
def chi (l : ℕ → R) (p : ℕ) : R := ∑ i ∈ Finset.range p, (-1) ^ i * l i

/-- **Page 55**: `ρ_p(t) = (-1)^p (t - χ_p)`. -/
@[montpellier "154, 55"]
theorem rho_eq (l : ℕ → R) (p : ℕ) (t : R) : rho l p t = (-1) ^ p * (t - chi l p) := by
  induction p with
  | zero => simp [rho, chi]
  | succ p ih =>
    have h : ((-1 : R) ^ p) * (-1) ^ p = 1 := by rw [← mul_pow]; simp
    have hc : chi l (p + 1) = chi l p + (-1) ^ p * l p := Finset.sum_range_succ _ _
    rw [rho, ih, hc, pow_succ]
    linear_combination -l p * h

/-- Page 55: with `l_s = n - ν_s` at the vertices and `l_a = n - (ν_s + ν_t - 1)` at the edges
`a = (s, t)` of `D_i`, taken alternately along `r` vertices `s₀, s₁, …, s_r = s₀`, the alternating
sum is `∑ (ν_s - 1)`. -/
@[montpellier "154, 55"]
theorem chi_eq (n : R) (ν l : ℕ → R) (r : ℕ) (hν : ν r = ν 0)
    (hs : ∀ j < r, l (2 * j) = n - ν j)
    (ha : ∀ j < r, l (2 * j + 1) = n - (ν j + ν (j + 1) - 1)) :
    chi l (2 * r) = ∑ j ∈ Finset.range r, (ν j - 1) := by
  have key : ∀ k ≤ r, chi l (2 * k) = ∑ j ∈ Finset.range k, (ν j - 1) + ν k - ν 0 := by
    intro k
    induction k with
    | zero => simp [chi]
    | succ k ih =>
      intro hk
      have := ih (by omega)
      rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, chi, Finset.sum_range_succ,
        Finset.sum_range_succ, ← chi, this, hs k hk, ha k hk, Finset.sum_range_succ, pow_succ,
        pow_mul]
      simp; ring
  rw [key r le_rfl, hν]; ring

/-- **Page 55, « `λ(t) = t − χ_{2n} = t − (n − 1)` »**, by the second road: the composite of the
reflections along the chain of faces, `2r` in number for `r` vertices on `D_i`, when
`∑ (ν_s - 1) = n - 1`. It is the transport of `turn_eq`. -/
@[montpellier "154, 55"]
theorem rho_eq_lam {n : ℕ} (ν : ℕ → ℕ) (l : ℕ → ZMod (2 * n)) (k : ℕ) (hν : ν k = ν 0)
    (h1 : ∀ j, 1 ≤ ν j) (hsum : ∑ j ∈ Finset.range k, (ν j - 1) + 1 = n)
    (hs : ∀ j < k, l (2 * j) = n - ν j)
    (ha : ∀ j < k, l (2 * j + 1) = n - (ν j + ν (j + 1) - 1)) (t : ZMod (2 * n)) :
    rho l (2 * k) t = polyAct (2 * n) (lam n) t := by
  rw [polyAct_lam, rho_eq, chi_eq (n : ZMod (2 * n)) (fun j => ν j) l k (by simp [hν]) hs ha,
    pow_mul]
  have : (n : ZMod (2 * n)) - 1 = ∑ j ∈ Finset.range k, ((ν j : ZMod (2 * n)) - 1) := by
    have := congrArg (Nat.cast : ℕ → ZMod (2 * n)) hsum
    push_cast [h1] at this
    linear_combination -this
  rw [this]; simp

end Reflections

end Grothendieck.Folder154Transport
