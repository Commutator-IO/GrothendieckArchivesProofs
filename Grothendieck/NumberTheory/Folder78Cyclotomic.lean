/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import Grothendieck.NumberTheory.Folder78
public import Grothendieck.Geometry.Folder85Factorisation
import Grothendieck.Attr

/-!
# Folder 78, pages 117–128: cyclotomic polynomials modulo `p`, `ℤ[T, T⁻¹]` over `ℤ[U]`

The pages « Polynômes cyclotomiques » of folder 78 (transcription `transcripts/78/batch-06.fr.tex`
and `batch-07.fr.tex`, reading `transcripts/78/78.modern.tex`, §§ V–VI) reduce the cyclotomic
polynomial `Φ_n` and the semi-cyclotomic polynomial `Ψ_n` (minimal polynomial of `ζ + ζ⁻¹`,
`Folder85Factorisation.Psi`) modulo `p`, and read from them the order of a regular polygon in
characteristic `p`. This file gives a verdict on the statements of pages 117–128 that are within
reach; the register `docs/registers/polygones-cyclotomie/` of the edition lists all of them.

Page numbers are those of the archive (our transcription).

## Main results

* p. 117, Proposition: `Phi_mod_p` (`Φ_{p^r n'} ≡ Φ_{n'}^{φ(p^r)} mod p`, `p ∤ n'`), from
  mathlib's `Polynomial.cyclotomic_mul_prime_pow_eq`.
* p. 118, Corollary: `page118_fails` (for `p = 2`, `n = 4`, `n' = 1`, the root `α = 0` of `Ψ₄`
  in `𝔽₂` gives a polygon of order `4`, not `p = 2`); `orderOf_u_map` (the order of `u_α` does
  not change under an injective ring map, so the corollary over any field of characteristic `p`
  follows from its form over an algebraic closure).
* p. 122: `C_eq_S_sub_S`, `F_odd_eq_one_add_sum` and `Psi_prime_eq_sum`
  (`Ψ_p = S₀ + S₁ + ⋯ + S_{p'}`, with `S₀ = 1` and `S_j(T + T⁻¹) = T^j + T^{−j}`, mathlib's
  rescaled Chebyshev polynomials `Polynomial.Chebyshev.C`).
* p. 122: `X_pow_eq_sum` (`Uⁿ = Σ_{0 ≤ i ≤ [n/2]} C(n, i) S_{n−2i}(U)`, with the page's `S`,
  `S₀ = 1`), from `two_mul_X_pow` (`2Uⁿ = Σ_k C(n, k) C_{n−2k}`).
* p. 123: `Phi_two_mul_prime` (`Φ_{2p} = 1 − T + ⋯ + T^{p−1}`), `Psi_two_mul`
  (`Ψ_{2p}(T) = (−1)^{p'} Ψ_p(−T)`) and `Psi_two_mul_eq_sum`
  (`Ψ_{2p} = (−1)^{p'}(S₀ − S₁ + ⋯ + (−1)^{p'} S_{p'})`), for `p = 2p' + 1` an odd prime.
* p. 124: `page124_fails` (the closing line « `F_p ≡ (T − 1)^{p'} mod p` » fails at `p = 3`);
  the correct `(U − 2)^{p'}` of the same page is `Literature`'s `Psi_mod_p`.
* p. 125: `zeta_sub_one_mul` (`(ζ − 1)(ζ⁻¹ − 1) = 2 − (ζ + ζ⁻¹)`).
* p. 127: `Psi_prime_eval_two` (`Ψ_p(2) = p`, answering the page's « `F_p(2) = p` ? »),
  `Psi_seven_eval_two` (the page's check `Ψ₇(2) = 7`).
* p. 128: with `ofU : ℤ[U] → ℤ[T, T⁻¹]`, `U ↦ T + T⁻¹`: `exists_eq_ofU_add_T_mul` and
  `eq_zero_of_ofU_add_T_mul` (`A = ℤ[T, T⁻¹]` is free over `B = ℤ[U]` with basis `1, T`, his
  proof: apply `σ : T ↦ T⁻¹`), `invert_eq_self_iff` (`A^σ = B`).
* p. 128, quotient form, with `A_n = ℤ[T]/Φ_n(T)` (`An`), `B_n = ℤ[U]/F_n(U)` (`Bn`, `F_n = Ψ_n`)
  and `iota : B_n → A_n`, `U ↦ ξ_n + ξ_n⁻¹`: `exists_eq_iota_add` (`A_n = B_n + B_n ξ_n`) and,
  for `n ≥ 3`, `eq_zero_of_iota_add` (the sum is direct), `iota_injective` (`B_n ⊂ A_n`); the
  uniqueness goes through `A_n ⊂ ℂ` (`toC`), not through `σ`.
* On the way: `T_one_mul_T_one` (`T² = UT − 1`), `ofU_injective`.

## References

* A. Grothendieck, folder 78 (Montpellier), pp. 117–128.
-/

@[expose] public section

namespace Grothendieck.Folder78Cyclotomic

open Polynomial Grothendieck.Folder78 Grothendieck.Folder85Factorisation

/-- **Page 117, Proposition.** For `p` prime, `p ∤ n'` and `r ≥ 0`,
`Φ_{p^r n'} ≡ Φ_{n'}^{φ(p^r)} mod p`. -/
@[montpellier "78, 117"]
theorem Phi_mod_p (p : ℕ) [hp : Fact p.Prime] {n' : ℕ} (hn' : ¬ p ∣ n') (r : ℕ) :
    (cyclotomic (p ^ r * n') ℤ).map (Int.castRingHom (ZMod p)) =
      cyclotomic n' (ZMod p) ^ (p ^ r).totient := by
  rw [map_cyclotomic_int]
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  · rw [cyclotomic_mul_prime_pow_eq (ZMod p) hn' hr]
    congr 1
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    rw [Nat.totient_prime_pow_succ hp.out, Nat.add_sub_cancel, pow_succ, Nat.mul_sub_one]

/-- The order of `u_α` is unchanged by an injective ring map: `u_α^n = id ⇔ F_n(α) = 0`. -/
theorem orderOf_u_map {k K : Type*} [CommRing k] [CommRing K] (f : k →+* K)
    (hf : Function.Injective f) (α : k) : orderOf (u (f α)) = orderOf (u α) := by
  apply orderOf_eq_orderOf_iff.2
  intro n
  rw [← zpow_natCast, ← zpow_natCast, zpow_eq_one_iff, zpow_eq_one_iff, ← map_F k f,
    eval_map, eval₂_at_apply, map_eq_zero_iff f hf]

/-- **Page 118, Corollary, refuted as written for `p = 2`.** The corollary gives order `p` when
`n' = 1`. In `𝔽₂` (characteristic `p = 2`), `α = 0` is a root of `Ψ₄` (`n = 4 = 2²`, `n' = 1`),
and `u_0` has order `4`, not `2`: it is the square of page 95. -/
@[montpellier "78, 118"]
theorem page118_fails : aeval (0 : ZMod 2) (Psi 4) = 0 ∧ orderOf (u (0 : ZMod 2)) = 4 := by
  refine ⟨by rw [Psi_four.1, aeval_X], ?_⟩
  have h : (0 : ZMod 2) = -2 := by decide
  rw [h, strip_orderOf 2]

/-- `C_n = S_n − S_{n−2}` for the rescaled Chebyshev polynomials. -/
theorem C_eq_S_sub_S (n : ℤ) :
    Chebyshev.C ℤ n = Chebyshev.S ℤ n - Chebyshev.S ℤ (n - 2) := by
  linear_combination Chebyshev.C_eq_S_sub_X_mul_S ℤ n + Chebyshev.S_eq ℤ n

/-- `F_{2m+1} = 1 + C_1 + ⋯ + C_m`. -/
theorem F_odd_eq_one_add_sum (m : ℕ) :
    F ℤ (2 * m + 1) = 1 + ∑ j ∈ Finset.Icc 1 m, Chebyshev.C ℤ (j : ℤ) := by
  induction m with
  | zero => simp [F_one]
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ← add_assoc, ← ih,
      F_odd ℤ (2 * ((m + 1 : ℕ) : ℤ) + 1) ((m : ℤ) + 1) (by push_cast; ring),
      F_odd ℤ (2 * (m : ℤ) + 1) m rfl, C_eq_S_sub_S]
    push_cast
    rw [show (m : ℤ) + 1 - 1 = m by ring, show (m : ℤ) + 1 - 2 = m - 1 by ring]
    ring

/-- **Page 122.** For `p = 2p' + 1` an odd prime, `Ψ_p = S₀ + S₁ + ⋯ + S_{p'}`, with `S₀ = 1`
and `S_j(T + T⁻¹) = T^j + T^{−j}` (`S_j = Chebyshev.C ℤ j` for `j ≥ 1`). -/
@[montpellier "78, 122"]
theorem Psi_prime_eq_sum {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) :
    Psi p = 1 + ∑ j ∈ Finset.Icc 1 ((p - 1) / 2), Chebyshev.C ℤ (j : ℤ) := by
  rw [Psi_prime_eq_F hp h2, ← F_odd_eq_one_add_sum]
  obtain ⟨c, rfl⟩ := hp.odd_of_ne_two h2
  rw [show (2 * c + 1 - 1) / 2 = c by omega]
  push_cast
  rfl

/-- **Page 124, refuted as written.** The page closes with `F_p ≡ (T − 1)^{p'} mod p`
(`p' = (p − 1)/2`; its `F_p` is our `Ψ_p`). For `p = 3`, `Ψ₃ = U + 1` and `(U − 1)^1` differ
modulo `3`. The general formula of the same page gives `(T − 2)^{p'}`, which holds
(`Literature`: `Alderliefste2612_00011.Psi_mod_p`). -/
@[montpellier "78, 124"]
theorem page124_fails :
    (Psi 3).map (Int.castRingHom (ZMod 3)) ≠ (X - 1) ^ ((3 - 1) / 2) := by
  rw [Psi_prime_eq_F Nat.prime_three (by norm_num), show (((3 : ℕ) : ℤ)) = 3 by norm_num,
    F_three, show (3 - 1) / 2 = 1 by norm_num, pow_one]
  intro h
  have h0 := congrArg (eval 0) h
  simp only [Polynomial.map_add, Polynomial.map_X, Polynomial.map_one, eval_add, eval_sub,
    eval_X, eval_one, zero_add, zero_sub] at h0
  exact absurd h0 (by decide)

/-- **Page 125.** `(ζ − 1)(ζ⁻¹ − 1) = 2 − α`, `α = ζ + ζ⁻¹`. -/
@[montpellier "78, 125"]
theorem zeta_sub_one_mul {K : Type*} [Field K] {ζ : K} (hζ : ζ ≠ 0) :
    (ζ - 1) * (ζ⁻¹ - 1) = 2 - (ζ + ζ⁻¹) := by
  linear_combination mul_inv_cancel₀ hζ

/-- **Page 127.** `Ψ_p(2) = p` for `p` an odd prime: the page's question « `F_p(2) = p` ? » has
the answer yes. -/
@[montpellier "78, 127"]
theorem Psi_prime_eval_two {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) : (Psi p).eval 2 = p := by
  rw [Psi_prime_eq_F hp h2]
  obtain ⟨c, rfl⟩ := hp.odd_of_ne_two h2
  rw [F_odd ℤ _ (c : ℤ) (by push_cast; ring), eval_add, Chebyshev.S_eval_two,
    Chebyshev.S_eval_two]
  push_cast
  ring

/-- **Page 127.** The page's check `Ψ₇(2) = 8 + 4 − 4 − 1 = 7`. -/
@[montpellier "78, 127"]
theorem Psi_seven_eval_two : (Psi 7).eval 2 = 7 :=
  Psi_prime_eval_two (by norm_num) (by norm_num)

/-! ### Page 122: `Uⁿ` in terms of the `S_j` -/

/-- The page's `S_j ∈ ℤ[U]`: `S₀ = 1` and `S_j(T + T⁻¹) = T^j + T^{−j}` for `j ≥ 1`
(`S_j = Chebyshev.C ℤ j`; note `Chebyshev.C ℤ 0 = 2`). -/
noncomputable def S (j : ℕ) : ℤ[X] := if j = 0 then 1 else Chebyshev.C ℤ j

/-- `2Uⁿ = Σ_{0 ≤ k ≤ n} C(n, k) C_{n − 2k}`, the binomial formula for `(T + T⁻¹)ⁿ`. -/
theorem two_mul_X_pow (n : ℕ) :
    2 * X ^ n = ∑ k ∈ Finset.range (n + 1),
      (n.choose k : ℤ[X]) * Chebyshev.C ℤ ((n : ℤ) - 2 * k) := by
  induction n with
  | zero => simp [Chebyshev.C_zero]
  | succ n ih =>
    have hX : ∀ m : ℤ, Chebyshev.C ℤ m * X = Chebyshev.C ℤ (m + 1) + Chebyshev.C ℤ (m - 1) :=
      fun m => by rw [Chebyshev.C_add_one]; ring
    have h2 := Finset.sum_range_succ'
      (fun k => (n.choose k : ℤ[X]) * Chebyshev.C ℤ ((n : ℤ) + 1 - 2 * k)) (n + 1)
    rw [Finset.sum_range_succ, Nat.choose_succ_self, Nat.cast_zero, zero_mul, add_zero] at h2
    have e1 : ∀ k ∈ Finset.range (n + 1),
        (n.choose k : ℤ[X]) * Chebyshev.C ℤ ((n : ℤ) - 2 * k) * X =
          (n.choose k : ℤ[X]) * Chebyshev.C ℤ ((n : ℤ) + 1 - 2 * ((k : ℤ) + 1)) +
            (n.choose k : ℤ[X]) * Chebyshev.C ℤ ((n : ℤ) + 1 - 2 * k) := by
      intro k _
      rw [mul_assoc, hX, mul_add, add_comm]
      congr 3 <;> ring
    rw [pow_succ, ← mul_assoc, ih, Finset.sum_mul, Finset.sum_congr rfl e1,
      Finset.sum_add_distrib, h2, Finset.sum_range_succ' _ (n + 1)]
    simp only [Nat.choose_succ_succ', Nat.cast_add, add_mul, Finset.sum_add_distrib,
      Nat.choose_zero_right]
    push_cast
    ring

theorem sum_range_symm_even {M : Type*} [AddCommMonoid M] (m : ℕ) (F : ℕ → M)
    (hF : ∀ k ≤ 2 * m, F (2 * m - k) = F k) :
    ∑ k ∈ Finset.range (2 * m + 1), F k = 2 • ∑ i ∈ Finset.range m, F i + F m := by
  rw [show 2 * m + 1 = m + (m + 1) by ring, Finset.sum_range_add, Finset.sum_range_succ',
    add_zero, two_nsmul, add_assoc]
  congr 2
  rw [← Finset.sum_range_reflect F m]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.mem_range] at hx
  rw [show m + (x + 1) = 2 * m - (m - 1 - x) by omega, hF _ (by omega)]

theorem sum_range_symm_odd {M : Type*} [AddCommMonoid M] (m : ℕ) (F : ℕ → M)
    (hF : ∀ k ≤ 2 * m + 1, F (2 * m + 1 - k) = F k) :
    ∑ k ∈ Finset.range (2 * m + 2), F k = 2 • ∑ i ∈ Finset.range (m + 1), F i := by
  rw [show 2 * m + 2 = (m + 1) + (m + 1) by ring, Finset.sum_range_add, two_nsmul]
  congr 1
  rw [← Finset.sum_range_reflect F (m + 1)]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.mem_range] at hx
  rw [show m + 1 + x = 2 * m + 1 - (m + 1 - 1 - x) by omega, hF _ (by omega)]

/-- **Page 122.** `Uⁿ = Σ_{0 ≤ i ≤ [n/2]} C(n, i) S_{n−2i}(U)`, the page's recursive computation
of the `S_n`. For `n` even the middle term is `C(n, n/2) S₀ = C(n, n/2)`, as written: no factor
`½` is needed since `S₀ = 1`. The page states it for `n ≥ 1`; it holds for `n = 0` too. -/
@[montpellier "78, 122"]
theorem X_pow_eq_sum (n : ℕ) :
    X ^ n = ∑ i ∈ Finset.range (n / 2 + 1), (n.choose i : ℤ[X]) * S (n - 2 * i) := by
  set F : ℕ → ℤ[X] := fun k => (n.choose k : ℤ[X]) * Chebyshev.C ℤ ((n : ℤ) - 2 * k) with hF
  have hsym : ∀ k ≤ n, F (n - k) = F k := by
    intro k hk
    simp only [hF]
    rw [Nat.choose_symm hk, Nat.cast_sub hk, ← Chebyshev.C_neg]
    congr 2
    ring
  have hS : ∀ i, 2 * i < n → 2 * ((n.choose i : ℤ[X]) * S (n - 2 * i)) = 2 * F i := by
    intro i hi
    rw [S, ite_eq_right_iff.2 (fun h => absurd h (by omega)), Nat.cast_sub hi.le]
    push_cast
    rfl
  apply mul_left_cancel₀ (two_ne_zero : (2 : ℤ[X]) ≠ 0)
  rw [two_mul_X_pow, Finset.mul_sum]
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [sum_range_symm_even m F hsym, show 2 * m / 2 = m by omega, Finset.sum_range_succ,
      Finset.sum_congr rfl fun i hi => hS i (by rw [Finset.mem_range] at hi; omega),
      ← Finset.mul_sum, S, ite_eq_left_iff.2 (fun h => absurd (by omega) h)]
    simp only [hF, Nat.cast_ofNat, nsmul_eq_mul]
    rw [show ((2 * m : ℕ) : ℤ) - 2 * m = 0 by push_cast; ring, Chebyshev.C_zero]
    ring
  · rw [sum_range_symm_odd m F hsym, show (2 * m + 1) / 2 = m by omega,
      Finset.sum_congr rfl fun i hi => hS i (by rw [Finset.mem_range] at hi; omega),
      ← Finset.mul_sum, nsmul_eq_mul, Nat.cast_ofNat]

/-! ### Page 123: `Φ_{2p}` and `Ψ_{2p}` -/

/-- `Φ_{2p}(T) = Φ_p(−T)` for `p` an odd prime, from `Φ_p(T²) = Φ_{2p}(T) Φ_p(T)`. -/
theorem cyclotomic_two_mul_prime {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) :
    cyclotomic (2 * p) ℤ = (cyclotomic p ℤ).comp (-X) := by
  have := Fact.mk hp
  have hodd : Odd p := hp.odd_of_ne_two h2
  have e := cyclotomic_expand_eq_cyclotomic_mul Nat.prime_two
    (fun h => (Nat.not_even_iff_odd.2 hodd) (even_iff_two_dvd.2 h)) ℤ
  rw [mul_comm 2 p]
  apply mul_right_cancel₀ (cyclotomic_ne_zero p ℤ)
  rw [← e, expand_eq_comp_X_pow]
  apply mul_right_cancel₀ (show (X ^ 2 - 1 : ℤ[X]) ≠ 0 by
    simpa using (monic_X_pow_sub_C (1 : ℤ) two_ne_zero).ne_zero)
  have hA := geom_sum_mul ((X : ℤ[X]) ^ 2) p
  have hB := geom_sum_mul (-X : ℤ[X]) p
  have hC := geom_sum_mul (X : ℤ[X]) p
  rw [cyclotomic_prime ℤ p, sum_comp, sum_comp]
  simp only [pow_comp, X_comp]
  have hneg : (-X : ℤ[X]) ^ p = -X ^ p := hodd.neg_pow X
  linear_combination hA + ((∑ i ∈ Finset.range p, (X : ℤ[X]) ^ i) * (X - 1)) * hB +
    ((-X : ℤ[X]) ^ p - 1) * hC + (X ^ p - 1) * hneg

/-- **Page 123.** `Φ_{2p}(T) = 1 − T + T² − ⋯ + (−1)^{p−1} T^{p−1}` for `p` an odd prime. -/
@[montpellier "78, 123"]
theorem Phi_two_mul_prime {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) :
    cyclotomic (2 * p) ℤ = ∑ i ∈ Finset.range p, (-X) ^ i := by
  have := Fact.mk hp
  rw [cyclotomic_two_mul_prime hp h2, cyclotomic_prime ℤ p, sum_comp]
  simp only [pow_comp, X_comp]

/-- `φ(2p)/2 = φ(p)/2 = p'` for `p` an odd prime. -/
theorem natDegree_Psi_two_mul {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) :
    (Psi (2 * p)).natDegree = (p - 1) / 2 ∧ (Psi p).natDegree = (p - 1) / 2 := by
  have h3 : 3 ≤ p := by have := hp.two_le; omega
  have hc : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).2 (Ne.symm h2)
  have e1 := two_mul_natDegree_Psi (d := 2 * p) (by omega)
  have e2 := two_mul_natDegree_Psi (d := p) h3
  rw [Nat.totient_mul hc, Nat.totient_two, Nat.totient_prime hp, one_mul] at e1
  rw [Nat.totient_prime hp] at e2
  omega

/-- **Page 123.** `Ψ_{2p}(T) = (−1)^{p'} Ψ_p(−T)` for `p = 2p' + 1` an odd prime (the page writes
`Φ_p(−T)`, the letter read `Φ`; the formula needs `Ψ_p`, as the next line shows). -/
@[montpellier "78, 123"]
theorem Psi_two_mul {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) :
    Psi (2 * p) = (-1) ^ ((p - 1) / 2) * (Psi p).comp (-X) := by
  have h3 : 3 ≤ p := by have := hp.two_le; omega
  obtain ⟨hd2, hd1⟩ := natDegree_Psi_two_mul hp h2
  apply map_injective (algebraMap ℤ ℂ) (RingHom.injective_int _)
  apply Polynomial.funext
  intro w
  obtain ⟨z, hz0, rfl⟩ := IsAlgClosed.exists_eq_add_inv w
  rw [eval_map_algebraMap, eval_map_algebraMap]
  have e1 : z ^ ((p - 1) / 2) * aeval (z + z⁻¹) (Psi (2 * p)) = eval z (cyclotomic (2 * p) ℂ) := by
    rw [← hd2, ← aeval_compAddInv _ hz0, compAddInv_Psi (by omega), aeval_def,
      eval₂_eq_eval_map, map_cyclotomic]
  have e2 : (-z) ^ ((p - 1) / 2) * aeval (-z + (-z)⁻¹) (Psi p) = eval (-z) (cyclotomic p ℂ) := by
    rw [← hd1, ← aeval_compAddInv _ (neg_ne_zero.2 hz0), compAddInv_Psi h3, aeval_def,
      eval₂_eq_eval_map, map_cyclotomic]
  have e3 : eval z (cyclotomic (2 * p) ℂ) = eval (-z) (cyclotomic p ℂ) := by
    rw [← map_cyclotomic_int (2 * p) ℂ, cyclotomic_two_mul_prime hp h2, Polynomial.map_comp,
      eval_comp, Polynomial.map_neg, Polynomial.map_X, eval_neg, eval_X, map_cyclotomic_int]
  apply mul_left_cancel₀ (pow_ne_zero ((p - 1) / 2) hz0)
  rw [e1, e3, ← e2, map_mul, map_pow, map_neg, map_one, aeval_comp, map_neg, aeval_X, ← neg_inv,
    show -z + -z⁻¹ = -(z + z⁻¹) by ring, neg_pow z]
  ring

/-- `S_n(−U) = (−1)ⁿ S_n(U)` for the rescaled Chebyshev polynomials. -/
theorem C_comp_neg_X (n : ℕ) :
    (Chebyshev.C ℤ (n : ℤ)).comp (-X) = (-1) ^ n * Chebyshev.C ℤ (n : ℤ) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [Chebyshev.C_zero]
  | one => simp [Chebyshev.C_one]
  | more n ih0 ih1 =>
    have h := Chebyshev.C_add_two ℤ (n : ℤ)
    push_cast at ih1 ⊢
    rw [h, sub_comp, mul_comp, X_comp, ih1, ih0]
    ring

/-- **Page 123.** `Ψ_{2p} = (−1)^{p'} (S₀ − S₁ + ⋯ + (−1)^{p'} S_{p'})` for `p = 2p' + 1` an odd
prime, `S₀ = 1`, `S_j = Chebyshev.C ℤ j` for `j ≥ 1`. -/
@[montpellier "78, 123"]
theorem Psi_two_mul_eq_sum {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) :
    Psi (2 * p) = (-1) ^ ((p - 1) / 2) *
      (1 + ∑ j ∈ Finset.Icc 1 ((p - 1) / 2), (-1) ^ j * Chebyshev.C ℤ (j : ℤ)) := by
  rw [Psi_two_mul hp h2, Psi_prime_eq_sum hp h2, add_comp, one_comp, sum_comp]
  simp only [C_comp_neg_X]

/-! ### Page 128: `A = ℤ[T, T⁻¹]` is free over `B = ℤ[U]` with basis `1, T` -/

/-- `B = ℤ[U] → A = ℤ[T, T⁻¹]`, `U ↦ T + T⁻¹`. -/
noncomputable def ofU : ℤ[X] →ₐ[ℤ] LaurentPolynomial ℤ :=
  aeval (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1))

theorem ofU_X : ofU X = LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) := aeval_X _

/-- `T² = UT − 1` in `A`. -/
theorem T_one_mul_T_one : (LaurentPolynomial.T 1 : LaurentPolynomial ℤ) * LaurentPolynomial.T 1 =
    ofU X * LaurentPolynomial.T 1 - 1 := by
  rw [ofU_X, add_mul, ← LaurentPolynomial.T_add, ← LaurentPolynomial.T_add]
  simp only [Int.reduceAdd, LaurentPolynomial.T_zero, add_sub_cancel_right]

/-- Evaluating `A` at `T = z ∈ ℂ*` sends the image of `f ∈ B` to `f(z + z⁻¹)`. -/
theorem eval₂_ofU (f : ℤ[X]) {z : ℂ} (hz : z ≠ 0) :
    LaurentPolynomial.eval₂ (Int.castRingHom ℂ) (Units.mk0 z hz) (ofU f) = aeval (z + z⁻¹) f := by
  have h : (LaurentPolynomial.eval₂ (Int.castRingHom ℂ) (Units.mk0 z hz)).comp
      (ofU : ℤ[X] →+* LaurentPolynomial ℤ) = (aeval (z + z⁻¹) : ℤ[X] →ₐ[ℤ] ℂ).toRingHom :=
    Polynomial.ringHom_ext (fun a => by simp) (by simp [ofU_X])
  exact RingHom.congr_fun h f

/-- If `(T − T⁻¹) g(T + T⁻¹) = 0` in `A`, then `g = 0`. -/
theorem eq_zero_of_mul_ofU {g : ℤ[X]}
    (h : (LaurentPolynomial.T 1 - LaurentPolynomial.T (-1)) * ofU g = 0) : g = 0 := by
  apply map_injective (algebraMap ℤ ℂ) (RingHom.injective_int _)
  rw [Polynomial.map_zero]
  apply Polynomial.eq_zero_of_infinite_isRoot
  refine Set.Infinite.mono (s := ({2, -2} : Set ℂ)ᶜ) ?_ (Set.toFinite _).infinite_compl
  intro w hw
  simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hw
  obtain ⟨z, hz0, rfl⟩ := IsAlgClosed.exists_eq_add_inv w
  have h1 : z ^ 2 ≠ 1 := by
    intro h1
    rcases mul_self_eq_one_iff.1 ((sq z).symm.trans h1) with rfl | rfl <;> norm_num at hw
  have hz : z - z⁻¹ ≠ 0 := by
    intro h0
    apply h1
    field_simp at h0
    linear_combination h0
  have e := congrArg (LaurentPolynomial.eval₂ (Int.castRingHom ℂ) (Units.mk0 z hz0)) h
  rw [map_mul, eval₂_ofU, map_sub, LaurentPolynomial.eval₂_T, LaurentPolynomial.eval₂_T,
    map_zero] at e
  simp only [zpow_one, Units.val_mk0, zpow_neg, Units.val_inv_eq_inv_val] at e
  rw [Set.mem_ofPred_eq, IsRoot.def, eval_map_algebraMap]
  exact (mul_eq_zero.1 e).resolve_left hz

theorem ofU_injective : Function.Injective ofU := by
  intro f g h
  rw [← sub_eq_zero]
  apply eq_zero_of_mul_ofU
  rw [map_sub, h, sub_self, mul_zero]

/-- `σ : T ↦ T⁻¹` fixes the image of `B`. -/
theorem invert_ofU (f : ℤ[X]) : LaurentPolynomial.invert (ofU f) = ofU f := by
  have h : (LaurentPolynomial.invert : LaurentPolynomial ℤ ≃ₐ[ℤ] _).toAlgHom.comp ofU = ofU :=
    Polynomial.algHom_ext (by simp [ofU_X, add_comm])
  exact AlgHom.congr_fun h f

/-- **Page 128.** Every element of `A = ℤ[T, T⁻¹]` is `F(U) + T G(U)` with `F, G ∈ B = ℤ[U]`,
`U = T + T⁻¹`. -/
@[montpellier "78, 128"]
theorem exists_eq_ofU_add_T_mul (a : LaurentPolynomial ℤ) :
    ∃ f g : ℤ[X], a = ofU f + LaurentPolynomial.T 1 * ofU g := by
  have hT : ∀ n : ℤ, ∃ f g : ℤ[X],
      (LaurentPolynomial.T n : LaurentPolynomial ℤ) = ofU f + LaurentPolynomial.T 1 * ofU g := by
    intro n
    induction n using Int.induction_on with
    | zero => exact ⟨1, 0, by rw [LaurentPolynomial.T_zero, map_one, map_zero, mul_zero,
        add_zero]⟩
    | succ i ih =>
      obtain ⟨f, g, h⟩ := ih
      refine ⟨-g, f + X * g, ?_⟩
      rw [LaurentPolynomial.T_add, h, map_neg, map_add, map_mul]
      linear_combination ofU g * T_one_mul_T_one
    | pred i ih =>
      obtain ⟨f, g, h⟩ := ih
      refine ⟨X * f + g, -f, ?_⟩
      have hm : (LaurentPolynomial.T (-1) : LaurentPolynomial ℤ) = ofU X - LaurentPolynomial.T 1 :=
        by rw [ofU_X]; ring
      rw [sub_eq_add_neg, LaurentPolynomial.T_add, h, hm, map_neg, map_add, map_mul]
      linear_combination (-ofU g) * T_one_mul_T_one
  induction a using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨f₁, g₁, rfl⟩ := hp
    obtain ⟨f₂, g₂, rfl⟩ := hq
    exact ⟨f₁ + f₂, g₁ + g₂, by rw [map_add, map_add]; ring⟩
  | C_mul_T n a =>
    obtain ⟨f, g, h⟩ := hT n
    refine ⟨Polynomial.C a * f, Polynomial.C a * g, ?_⟩
    rw [h, map_mul, map_mul, ofU, aeval_C, LaurentPolynomial.C_eq_algebraMap]
    ring

/-- **Page 128.** The decomposition is unique: `F(U) + T G(U) = 0` forces `F = G = 0` (his proof:
apply `σ`, `T ↦ T⁻¹`, and subtract). So `A` is free over `B` with basis `1, T`. -/
@[montpellier "78, 128"]
theorem eq_zero_of_ofU_add_T_mul {f g : ℤ[X]}
    (h : ofU f + LaurentPolynomial.T 1 * ofU g = 0) : f = 0 ∧ g = 0 := by
  have h' := congrArg LaurentPolynomial.invert h
  rw [map_add, map_mul, invert_ofU, invert_ofU, LaurentPolynomial.invert_T, map_zero] at h'
  have hg : g = 0 := eq_zero_of_mul_ofU (by linear_combination h - h')
  subst hg
  rw [map_zero, mul_zero, add_zero] at h
  exact ⟨ofU_injective (h.trans (map_zero ofU).symm), rfl⟩

/-- **Page 128.** `A^σ = B`: the elements of `ℤ[T, T⁻¹]` fixed by `T ↦ T⁻¹` are the `F(T + T⁻¹)`.
-/
@[montpellier "78, 128"]
theorem invert_eq_self_iff (a : LaurentPolynomial ℤ) :
    LaurentPolynomial.invert a = a ↔ ∃ f : ℤ[X], ofU f = a := by
  constructor
  · intro ha
    obtain ⟨f, g, rfl⟩ := exists_eq_ofU_add_T_mul a
    rw [map_add, map_mul, invert_ofU, invert_ofU, LaurentPolynomial.invert_T] at ha
    have hg : g = 0 := eq_zero_of_mul_ofU (by linear_combination -ha)
    exact ⟨f, by rw [hg, map_zero, mul_zero, add_zero]⟩
  · rintro ⟨f, rfl⟩
    exact invert_ofU f

/-! ### Page 128, quotient form: `A_n = B_n ⊕ B_n ξ_n` -/

/-- `A_n = ℤ[T]/Φ_n(T)`. -/
abbrev An (n : ℕ) : Type := AdjoinRoot (cyclotomic n ℤ)

/-- `B_n = ℤ[U]/F_n(U)`, the page's `F_n` being `Ψ_n` (`Psi`). -/
abbrev Bn (n : ℕ) : Type := AdjoinRoot (Psi n)

/-- `α_n = ξ_n + ξ_n⁻¹ ∈ A_n`, with `ξ_n⁻¹ = ξ_n^{n−1}`. -/
noncomputable def alphaA (n : ℕ) : An n :=
  AdjoinRoot.root (cyclotomic n ℤ) + AdjoinRoot.root (cyclotomic n ℤ) ^ (n - 1)

theorem root_pow_n (n : ℕ) : AdjoinRoot.root (cyclotomic n ℤ) ^ n = 1 := by
  have h := AdjoinRoot.mk_eq_zero.2 (cyclotomic.dvd_X_pow_sub_one n ℤ)
  rw [map_sub, map_pow, AdjoinRoot.mk_X, map_one, sub_eq_zero] at h
  exact h

/-- `ξ_n² = α_n ξ_n − 1`. -/
theorem root_sq {n : ℕ} (hn : 0 < n) :
    AdjoinRoot.root (cyclotomic n ℤ) ^ 2 =
      alphaA n * AdjoinRoot.root (cyclotomic n ℤ) - 1 := by
  have h : AdjoinRoot.root (cyclotomic n ℤ) ^ (n - 1) * AdjoinRoot.root (cyclotomic n ℤ) = 1 := by
    rw [← pow_succ, Nat.sub_add_cancel hn, root_pow_n]
  rw [alphaA]
  linear_combination -h

/-- `2 cos(2π/n)`, the image of `α_n` in `ℝ`. -/
noncomputable def cosA (n : ℕ) : ℝ := 2 * Real.cos (2 * Real.pi / n)

/-- `ζ = e^{2iπ/n}`. -/
noncomputable def zetaC (n : ℕ) : ℂ := Complex.exp ((2 * Real.pi / n : ℝ) * Complex.I)

theorem zetaC_prim {n : ℕ} (hn : 0 < n) : IsPrimitiveRoot (zetaC n) n := by
  convert Complex.isPrimitiveRoot_exp n hn.ne' using 2
  rw [zetaC]; push_cast; congr 1; ring

theorem cosA_eq (n : ℕ) : ((cosA n : ℝ) : ℂ) = zetaC n + (zetaC n)⁻¹ := by
  rw [show (zetaC n)⁻¹ = Complex.cos (2 * Real.pi / n : ℝ) - Complex.sin (2 * Real.pi / n : ℝ) *
      Complex.I by rw [Complex.cos_sub_sin_I, neg_mul, zetaC, Complex.exp_neg],
    show zetaC n = Complex.cos (2 * Real.pi / n : ℝ) + Complex.sin (2 * Real.pi / n : ℝ) *
      Complex.I from (Complex.cos_add_sin_I _).symm, cosA]
  push_cast; ring

/-- The embedding `A_n → ℂ`, `ξ_n ↦ e^{2iπ/n}`. -/
noncomputable def toC {n : ℕ} (hn : 0 < n) : An n →+* ℂ :=
  AdjoinRoot.lift (Int.castRingHom ℂ) (zetaC n) (by
    rw [eval₂_eq_eval_map, map_cyclotomic]
    exact (zetaC_prim hn).isRoot_cyclotomic hn)

theorem toC_injective {n : ℕ} (hn : 0 < n) : Function.Injective (toC hn) := by
  refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
  induction a using AdjoinRoot.induction_on with
  | ih f =>
    rw [toC, AdjoinRoot.lift_mk, ← algebraMap_int_eq, ← aeval_def] at ha
    rw [AdjoinRoot.mk_eq_zero, cyclotomic_eq_minpoly (zetaC_prim hn) hn]
    exact minpoly.isIntegrallyClosed_dvd ((zetaC_prim hn).isIntegral hn) ha

theorem toC_root {n : ℕ} (hn : 0 < n) : toC hn (AdjoinRoot.root _) = zetaC n :=
  AdjoinRoot.lift_root _

theorem toC_alphaA {n : ℕ} (hn : 0 < n) : toC hn (alphaA n) = ((cosA n : ℝ) : ℂ) := by
  have h : zetaC n ^ (n - 1) * zetaC n = 1 := by
    rw [← pow_succ, Nat.sub_add_cancel hn, (zetaC_prim hn).pow_eq_one]
  rw [cosA_eq, alphaA, map_add, map_pow, toC_root, eq_inv_of_mul_eq_one_left h]

/-- `f(α_n)` goes to `f(2 cos(2π/n))`. -/
theorem toC_aeval {n : ℕ} (hn : 0 < n) (f : ℤ[X]) :
    toC hn (aeval (alphaA n) f) = ((aeval (cosA n) f : ℝ) : ℂ) := by
  rw [← Complex.coe_algebraMap, ← aeval_algebraMap_apply, Complex.coe_algebraMap,
    ← toC_alphaA hn]
  exact (aeval_algHom_apply (toC hn).toIntAlgHom _ f).symm

theorem isIntegral_cosA {n : ℕ} (hn : 0 < n) : IsIntegral ℤ (cosA n) := by
  have h := ((zetaC_prim hn).isIntegral hn).add ((zetaC_prim hn).inv.isIntegral hn)
  rw [← cosA_eq] at h
  exact (isIntegral_algHom_iff ((Complex.ofRealAm).restrictScalars ℤ)
    Complex.ofReal_injective).1 h

theorem aeval_alphaA_Psi (n : ℕ) : aeval (alphaA n) (Psi n) = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h : (1 : An 0) = 0 := by
      rw [← map_one (AdjoinRoot.mk (cyclotomic 0 ℤ)), ← cyclotomic_zero ℤ, AdjoinRoot.mk_self]
    exact (subsingleton_of_zero_eq_one h.symm).elim _ _
  · apply toC_injective hn
    rw [toC_aeval, map_zero, Psi, cosA, minpoly.aeval, Complex.ofReal_zero]

/-- The map `B_n → A_n`, `α_n ↦ ξ_n + ξ_n⁻¹`. -/
noncomputable def iota (n : ℕ) : Bn n →+* An n :=
  AdjoinRoot.lift (Int.castRingHom _) (alphaA n) (by
    rw [← algebraMap_int_eq, ← aeval_def]; exact aeval_alphaA_Psi n)

theorem iota_mk (n : ℕ) (f : ℤ[X]) : iota n (AdjoinRoot.mk _ f) = aeval (alphaA n) f := by
  rw [iota, AdjoinRoot.lift_mk, aeval_def]
  congr 1

theorem iota_root (n : ℕ) : iota n (AdjoinRoot.root _) = alphaA n := AdjoinRoot.lift_root _

/-- **Page 128.** `B_n[T]/(T² − αT + 1) → A_n` is onto: every element of `A_n = ℤ[T]/Φ_n(T)` is
`F + G ξ_n` with `F, G ∈ B_n = ℤ[U]/F_n(U)`. -/
@[montpellier "78, 128"]
theorem exists_eq_iota_add {n : ℕ} (hn : 0 < n) (a : An n) :
    ∃ b c : Bn n, a = iota n b + AdjoinRoot.root _ * iota n c := by
  induction a using AdjoinRoot.induction_on with
  | ih p =>
    induction p using Polynomial.induction_on with
    | C a =>
      refine ⟨AdjoinRoot.of _ a, 0, ?_⟩
      rw [map_zero, mul_zero, add_zero, iota, AdjoinRoot.lift_of, AdjoinRoot.mk_C, eq_intCast,
        eq_intCast]
    | add p q hp hq =>
      obtain ⟨b, c, h⟩ := hp
      obtain ⟨b', c', h'⟩ := hq
      refine ⟨b + b', c + c', ?_⟩
      rw [map_add, h, h', map_add, map_add]
      ring
    | monomial k a h =>
      obtain ⟨b, c, h⟩ := h
      refine ⟨-c, b + AdjoinRoot.root _ * c, ?_⟩
      rw [pow_succ, ← mul_assoc, map_mul, h, AdjoinRoot.mk_X, map_neg, map_add, map_mul,
        iota_root]
      linear_combination (iota n c) * root_sq hn

/-- **Page 128.** `1, ξ_n` are free over `B_n` (`n ≠ 1, 2`): `F + G ξ_n = 0` in `A_n` forces
`F = G = 0` in `B_n`. His proof applies `σ : ξ ↦ ξ⁻¹`; here, `A_n ⊂ ℂ` and `F, G` take real values
at `2 cos(2π/n)` while `ξ_n ↦ e^{2iπ/n}` is not real. -/
@[montpellier "78, 128"]
theorem eq_zero_of_iota_add {n : ℕ} (hn : 3 ≤ n) {b c : Bn n}
    (h : iota n b + AdjoinRoot.root _ * iota n c = 0) : b = 0 ∧ c = 0 := by
  have hn0 : 0 < n := by omega
  induction b using AdjoinRoot.induction_on with
  | ih f =>
  induction c using AdjoinRoot.induction_on with
  | ih g =>
  have h' := congrArg (toC hn0) h
  rw [map_add, map_mul, iota_mk, iota_mk, toC_aeval, toC_aeval, toC_root, map_zero] at h'
  have hsin : 0 < Real.sin (2 * Real.pi / n) := by
    apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
    rw [div_lt_iff₀ (by positivity)]
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith [Real.pi_pos]
  have him := congrArg Complex.im h'
  have hre := congrArg Complex.re h'
  rw [zetaC, Complex.exp_mul_I] at him hre
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re,
    Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.cos_ofReal_re,
    Complex.sin_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_im, Complex.zero_im,
    Complex.zero_re] at him hre
  have hg : aeval (cosA n) g = 0 := by
    have : aeval (cosA n) g * Real.sin (2 * Real.pi / n) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right hsin.ne'
  have hf : aeval (cosA n) f = 0 := by
    rw [hg] at hre
    linarith
  refine ⟨AdjoinRoot.mk_eq_zero.2 ?_, AdjoinRoot.mk_eq_zero.2 ?_⟩
  · exact minpoly.isIntegrallyClosed_dvd (isIntegral_cosA hn0) hf
  · exact minpoly.isIntegrallyClosed_dvd (isIntegral_cosA hn0) hg

/-- **Page 128.** `B_n ⊂ A_n`: `B_n → A_n` is injective (`n ≠ 1, 2`). -/
@[montpellier "78, 128"]
theorem iota_injective {n : ℕ} (hn : 3 ≤ n) : Function.Injective (iota n) :=
  (injective_iff_map_eq_zero _).2 fun b hb =>
    (eq_zero_of_iota_add hn (c := 0) (by rw [hb, map_zero, mul_zero, add_zero])).1

end Grothendieck.Folder78Cyclotomic
