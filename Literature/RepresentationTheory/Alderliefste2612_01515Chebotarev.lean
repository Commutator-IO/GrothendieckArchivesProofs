/-
Copyright (c) 2026 GrothendieckArchivesProofs contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GrothendieckArchivesProofs contributors
-/
module

public import LeanPool.NumberTheoryToolkit.ChebotarevFourierMinors

/-!
# Chebotarev's theorem on the minors of the Fourier matrix of prime order

Let `p` be a prime and `ζ` a primitive `p`-th root of unity in a field of characteristic zero.
Every square minor of the Fourier matrix `(ζ^{ij})_{0 ≤ i, j < p}` is nonzero
(`det_pow_mul_ne_zero`): for injective `a, b : Fin n → Fin p`, the matrix `(ζ^{a_i b_j})` is
invertible. This is the input of the prime case of Proposition 2.2 of hexagon:2612.01515
(Alderliefste, AI-produced and checked by no human), the positive half of Theorem A in type `A`.

The proof, Frenkel's (P. E. Frenkel, « Simple proof of Chebotarev's theorem on roots of unity »,
arXiv:math/0312398), was formalised here first (merged 19 December 2026, c7f0f48) and is now in
lean-pool, as `IsPrimitiveRoot.det_pow_mul_ne_zero` in
`LeanPool.NumberTheoryToolkit.ChebotarevFourierMinors` (LeanPool/lean-pool#1433): there, in
`R = ℤ[X]/(Φ_p)`, a vector killed by the minor `(X^{a_i b_j})` reduces modulo `X − 1` to the
coefficients of a polynomial over `𝔽_p` divisible by `(T − 1)^n`, hence zero by a Vandermonde
system in the distinct `b_j`; so it is divisible by `X − 1`, and by every power of `(X − 1)`, and
Krull's intersection theorem makes it zero. This file keeps the name used by the edition.

## Main statements

* `det_pow_mul_ne_zero`: Chebotarev's theorem (lean-pool's `IsPrimitiveRoot.det_pow_mul_ne_zero`).
-/

@[expose] public section

namespace Literature.Alderliefste2612_01515.Chebotarev

/-- **Chebotarev's theorem.** For `p` prime and `ζ` a primitive `p`-th root of unity in a field of
characteristic zero, every square minor of the Fourier matrix `(ζ^{ij})_{0 ≤ i, j < p}` is
nonzero. This is lean-pool's `IsPrimitiveRoot.det_pow_mul_ne_zero`. -/
theorem det_pow_mul_ne_zero {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [CharZero K] {ζ : K}
    (hζ : IsPrimitiveRoot ζ p) {n : ℕ} {a b : Fin n → Fin p}
    (ha : Function.Injective a) (hb : Function.Injective b) :
    (Matrix.of fun i j => ζ ^ ((a i : ℕ) * (b j : ℕ))).det ≠ 0 :=
  hζ.det_pow_mul_ne_zero ha hb

end Literature.Alderliefste2612_01515.Chebotarev
