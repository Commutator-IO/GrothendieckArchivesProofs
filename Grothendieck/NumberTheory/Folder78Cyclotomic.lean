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
# Folder 78, pages 117–127: cyclotomic polynomials modulo `p`

The pages « Polynômes cyclotomiques » of folder 78 (transcription `transcripts/78/batch-06.fr.tex`
and `batch-07.fr.tex`, reading `transcripts/78/78.modern.tex`, §§ V–VI) reduce the cyclotomic
polynomial `Φ_n` and the semi-cyclotomic polynomial `Ψ_n` (minimal polynomial of `ζ + ζ⁻¹`,
`Folder85Factorisation.Psi`) modulo `p`, and read from them the order of a regular polygon in
characteristic `p`. This file gives a verdict on the statements of pages 117–127 that are within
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
* p. 124: `page124_fails` (the closing line « `F_p ≡ (T − 1)^{p'} mod p` » fails at `p = 3`);
  the correct `(U − 2)^{p'}` of the same page is `Literature`'s `Psi_mod_p`.
* p. 125: `zeta_sub_one_mul` (`(ζ − 1)(ζ⁻¹ − 1) = 2 − (ζ + ζ⁻¹)`).
* p. 127: `Psi_prime_eval_two` (`Ψ_p(2) = p`, answering the page's « `F_p(2) = p` ? »),
  `Psi_seven_eval_two` (the page's check `Ψ₇(2) = 7`).

## References

* A. Grothendieck, folder 78 (Montpellier), pp. 117–127.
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

end Grothendieck.Folder78Cyclotomic
