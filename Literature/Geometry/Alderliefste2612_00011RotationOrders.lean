/-
Copyright (c) 2026 GrothendieckArchivesProofs contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GrothendieckArchivesProofs contributors
-/
module

public import Mathlib
public import Grothendieck.Geometry.Folder70
public import Grothendieck.NumberTheory.Folder78
import Grothendieck.Attr

/-!
# Alderliefste, hexagon:2612.00011: the order of `u_α` in characteristic `p` (Prop. 7.2)

*Grothendieck's regular affine figures over rings: faces of the Farey polyhedra {3,N} are
recovered from their planes exactly for N = 3, 5, 7*, Alderliefste (AI-produced research
programme; not checked by a human), hexagon:2612.00011, version 3 (Hexagon, 7 December 2026;
contributor of record Floris Alderliefste), Proposition 7.2 and the exceptional fibres (1.6),
(1.7) of Theorem A, proved in § 8.

It bears on folders 70 and 78: the rotation `u_α (x, y) = (1 − y + α x, x)` of folder 78,
pp. 109–113, and the criterion « `ρ^p = id ⇔ Ψ_p(α) = 0` » of folder 70, p. 67, in positive
characteristic. Finding rows of Commutator-IO/grothendieck-project:
`70-universal-formulae-double-cosines` (whose Lean note lists the criterion in positive
characteristic as missing), `78-parabola-p-gon` (`α = 2`, order `p`, and
`Ψ_p ≡ (U − 2)^{(p−1)/2}`) and `78-strip-2p-gon` (`α = −2`, order `2p`).

`Ψ_n ∈ ℤ[U]` is the monic polynomial with `Φ_n(T) = T^{φ(n)/2} Ψ_n(T + T⁻¹)` (the paper's
(1.3)). Here it is `Psi n`, the minimal polynomial over `ℤ` of `2 cos(2π/n)`, which satisfies
(1.3) by `Folder70.recip_minpoly_cos` (`recip_Psi`); `natDegree_Psi` gives its degree
`φ(n)/2`.

> **Proposition 7.2.** Let `k` be algebraically closed and `Ψ_n(α) = 0`, `n ≥ 3`. In
> characteristic `0` or `p ∤ n`, `u_α` has exact order `n`. In characteristic `p ∣ n`, write
> `n = p^r m`, `p ∤ m`: the order is `m` if `m > 2`; `p` if `m = 1`, `p` odd (`α = 2`); `2p`
> if `m = 2`, `p` odd (`α = −2`); `4` if `m = 1`, `p = 2` (`α = 0`).
>
> **(1.6), (1.7).** For `p` an odd prime, `Ψ_p ≡ (U − 2)^{(p−1)/2}` and
> `Ψ_{2p} ≡ (U + 2)^{(p−1)/2}` modulo `p`.

## Main results

* `orderOf_u_of_two_lt` (`m > 2`, `r ≥ 0`, so also `p ∤ n` with `m = n`), `orderOf_u_of_one`
  (`m = 1`, `p` odd: `α = 2`, order `p`), `orderOf_u_of_two` (`m = 2`: `p` odd, `α = −2`,
  order `2p`), `orderOf_u_of_one_char_two` (`m = 1`, `p = 2`: `α = 0`, order `4`), and
  `orderOf_u_charZero` (characteristic `0`: order `n`).
* `Psi_mod_p` ((1.6)) and `Psi_two_mul_mod_p` ((1.7)).
* On the way: `pow_u_eq_one_iff` (for `ζ ≠ 0`, `ζ² ≠ 1`, over any field,
  `u_{ζ+ζ⁻¹}^N = id ⇔ ζ^N = 1`, through Folder 78's closure criterion) and `eval_two_F`
  (`F_{2j+1}(2) = 2j + 1`, `F_{2j+2}(2) = j + 1`).

## Not formalised

The representability of the functor `P_n` and the rings `B_n` of Theorem A (only the
reductions (1.6), (1.7) of `Ψ_p`, `Ψ_{2p}` are proved, as identities of polynomials over
`𝔽_p`), and the statement for `n = 4` in characteristic `2` beyond the order of `u_0`.

## References

* Alderliefste, hexagon:2612.00011v3, Proposition 7.2, Lemma 7.1, § 8.
* A. Grothendieck, folder 78, pp. 94–100, 109–113 and 116–124; folder 70, p. 67.
-/

@[expose] public section

namespace Grothendieck.Alderliefste2612_00011

open Polynomial Grothendieck.Folder78

/-! ## The trace-cyclotomic polynomials `Ψ_n` -/

/-- `Ψ_n`, the minimal polynomial over `ℤ` of `2 cos(2π/n)`. -/
noncomputable def Psi (n : ℕ) : ℤ[X] := minpoly ℤ (2 * Real.cos (2 * Real.pi / n))

/-- **(1.3)**: `X^d Ψ_n(X + X⁻¹) = Φ_n`, `d = deg Ψ_n`. -/
theorem recip_Psi {n : ℕ} (hn : 3 ≤ n) : Folder70.recip (Psi n) = cyclotomic n ℤ :=
  Folder70.recip_minpoly_cos hn

theorem coeff_recip_two_mul {S : Type*} [CommRing S] (P : S[X]) :
    (Folder70.recip P).coeff (2 * P.natDegree) = P.leadingCoeff := by
  have hq : ((X ^ 2 + 1 : S[X]) ^ P.natDegree).coeff (2 * P.natDegree) = 1 := by
    nontriviality S
    have hm : (X ^ 2 + 1 : S[X]).Monic := monic_X_pow_add_C 1 two_ne_zero
    have hd : ((X ^ 2 + 1 : S[X]) ^ P.natDegree).natDegree = 2 * P.natDegree := by
      rw [hm.natDegree_pow, show (X ^ 2 + 1 : S[X]) = X ^ 2 + C 1 by simp,
        natDegree_X_pow_add_C, mul_comm]
    rw [← hd]; exact (hm.pow _).coeff_natDegree
  rw [Folder70.recip, finsetSum_coeff, Finset.sum_range_succ, Finset.sum_eq_zero, zero_add]
  · rw [Nat.sub_self, pow_zero, mul_one, coeff_C_mul, hq, mul_one, leadingCoeff]
  · intro i hi
    have hi := Finset.mem_range.1 hi
    refine coeff_eq_zero_of_natDegree_lt (natDegree_mul_le.trans_lt ?_)
    have h1 := (natDegree_C_mul_le (P.coeff i) (X ^ (P.natDegree - i) : S[X])).trans
      (natDegree_X_pow_le _)
    have h2 : ((X ^ 2 + 1 : S[X]) ^ i).natDegree ≤ 2 * i :=
      (natDegree_pow_le_of_le i (by compute_degree)).trans_eq (mul_comm _ _)
    omega

theorem natDegree_recip {S : Type*} [CommRing S] [Nontrivial S] {P : S[X]} (hP : P.Monic) :
    (Folder70.recip P).natDegree = 2 * P.natDegree :=
  le_antisymm (Folder70.natDegree_recip_le P) (le_natDegree_of_ne_zero (by
    rw [coeff_recip_two_mul, hP.leadingCoeff]; exact one_ne_zero))

/-- `Ψ_n` is monic: its leading coefficient is `Φ_n(0) = 1`. -/
theorem Psi_monic {n : ℕ} (hn : 3 ≤ n) : (Psi n).Monic := by
  have h := Folder70.eval_zero_recip (Psi n)
  rw [recip_Psi hn, ← coeff_zero_eq_eval_zero, cyclotomic_coeff_zero ℤ (by omega)] at h
  exact h.symm

/-- `deg Ψ_n = φ(n)/2`. -/
theorem natDegree_Psi {n : ℕ} (hn : 3 ≤ n) : 2 * (Psi n).natDegree = n.totient := by
  rw [← natDegree_recip (Psi_monic hn), recip_Psi hn, natDegree_cyclotomic]

/-! ## Roots -/

section Roots

variable {k : Type*} [Field k]

theorem exists_eq_add_inv [IsAlgClosed k] (α : k) : ∃ ζ : k, ζ ≠ 0 ∧ α = ζ + ζ⁻¹ := by
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_root (X ^ 2 - C α * X + 1 : k[X])
    (by rw [show (X ^ 2 - C α * X + 1 : k[X]).degree = 2 by compute_degree!]; simp)
  simp only [IsRoot, eval_add, eval_sub, eval_pow, eval_mul, eval_X, eval_C, eval_one] at hζ
  have hζ0 : ζ ≠ 0 := by rintro rfl; simp at hζ
  exact ⟨ζ, hζ0, mul_left_cancel₀ hζ0 (by
    rw [mul_add, mul_inv_cancel₀ hζ0]; linear_combination -hζ)⟩

/-- If `Ψ_n(ζ + ζ⁻¹) = 0`, then `Φ_n(ζ) = 0`. -/
theorem isRoot_cyclotomic {n : ℕ} (hn : 3 ≤ n) {ζ : k} (hζ : ζ ≠ 0)
    (h : aeval (ζ + ζ⁻¹) (Psi n) = 0) : IsRoot (cyclotomic n k) ζ := by
  have := Folder70.aeval_recip (Psi n) hζ
  rw [h, mul_zero, recip_Psi hn, aeval_def, eval₂_eq_eval_map, map_cyclotomic] at this
  exact this

end Roots

/-! ## The order of `u_α` from a root of unity -/

section Order

variable {k : Type*} [Field k]

theorem F_eval_eq_zero_iff {ζ : k} (hζ : ζ ≠ 0) (h2 : ζ ^ 2 ≠ 1) (N : ℕ) :
    (F k N).eval (ζ + ζ⁻¹) = 0 ↔ ζ ^ N = 1 := by
  have ht : ζ * ζ⁻¹ = 1 := mul_inv_cancel₀ hζ
  have h1 : ζ - 1 ≠ 0 := sub_ne_zero.2 fun h => h2 (by rw [h, one_pow])
  have h2' : ζ ^ 2 - 1 ≠ 0 := sub_ne_zero.2 h2
  rcases Nat.even_or_odd' N with ⟨j, rfl | rfl⟩
  · rcases j with _ | j
    · simp [F_zero]
    · have hc := F_even_closed ζ ζ⁻¹ ht j
      rw [show (2 * (j + 1) : ℕ) = ((2 * (j : ℤ) + 2 : ℤ)) by push_cast; ring,
        show 2 * (j + 1) = 2 * j + 2 by ring]
      rw [← sub_eq_zero (b := (1 : k)), ← hc, mul_assoc, mul_eq_zero, mul_eq_zero, or_iff_left]
      · exact not_or.2 ⟨h2', pow_ne_zero _ hζ⟩
  · have hc := F_odd_closed ζ ζ⁻¹ ht j
    rw [show ((2 * j + 1 : ℕ) : ℤ) = 2 * (j : ℤ) + 1 by push_cast; ring]
    rw [← sub_eq_zero (b := (1 : k)), ← hc, mul_assoc, mul_eq_zero, mul_eq_zero, or_iff_left]
    exact not_or.2 ⟨h1, pow_ne_zero _ hζ⟩

/-- For `ζ ≠ 0`, `ζ² ≠ 1`: `u_{ζ+ζ⁻¹}^N = id ⇔ ζ^N = 1`. -/
theorem pow_u_eq_one_iff {ζ : k} (hζ : ζ ≠ 0) (h2 : ζ ^ 2 ≠ 1) (N : ℕ) :
    u (ζ + ζ⁻¹) ^ N = 1 ↔ ζ ^ N = 1 := by
  rw [← zpow_natCast, zpow_eq_one_iff, F_eval_eq_zero_iff hζ h2]

theorem orderOf_u_of_isPrimitiveRoot {ζ : k} {m : ℕ} (hζ : IsPrimitiveRoot ζ m) (hm : 2 < m) :
    orderOf (u (ζ + ζ⁻¹)) = m := by
  have h0 : ζ ≠ 0 := hζ.ne_zero (by omega)
  have h2 : ζ ^ 2 ≠ 1 := fun h => by
    have := Nat.le_of_dvd two_pos (hζ.dvd_of_pow_eq_one 2 h); omega
  rw [hζ.eq_orderOf]
  exact orderOf_eq_orderOf_iff.2 (pow_u_eq_one_iff h0 h2)

/-- `F_{2j+1}(2) = 2j + 1` and `F_{2j+2}(2) = j + 1`. -/
theorem eval_two_F (j : ℕ) :
    (F k (2 * j + 1)).eval 2 = 2 * j + 1 ∧ (F k (2 * j + 2)).eval 2 = j + 1 := by
  induction j using Nat.twoStepInduction with
  | zero => simp [F_one, F_two]
  | one =>
    rw [show 2 * ((1 : ℕ) : ℤ) + 1 = 3 by norm_num, show 2 * ((1 : ℕ) : ℤ) + 2 = 4 by norm_num,
      F_three, F_four]
    norm_num
  | more j ih0 ih1 =>
    have hr1 := F_add_four k (2 * (j : ℤ) + 1)
    have hr2 := F_add_four k (2 * (j : ℤ) + 2)
    rw [show 2 * (j : ℤ) + 1 + 4 = 2 * ((j + 2 : ℕ) : ℤ) + 1 by push_cast; ring,
      show 2 * (j : ℤ) + 1 + 2 = 2 * ((j + 1 : ℕ) : ℤ) + 1 by push_cast; ring] at hr1
    rw [show 2 * (j : ℤ) + 2 + 4 = 2 * ((j + 2 : ℕ) : ℤ) + 2 by push_cast; ring,
      show 2 * (j : ℤ) + 2 + 2 = 2 * ((j + 1 : ℕ) : ℤ) + 2 by push_cast; ring] at hr2
    rw [hr1, hr2, eval_sub, eval_mul, eval_X, eval_sub, eval_mul, eval_X, ih1.1, ih1.2, ih0.1,
      ih0.2]
    push_cast; constructor <;> ring

end Order

/-! ## Proposition 7.2 -/

section Prop72

variable {k : Type*} [Field k] [IsAlgClosed k] {p : ℕ} [hp : Fact p.Prime] [CharP k p]

/-- A root `α` of `Ψ_n`, `n = p^r m`, `p ∤ m`, is `ζ + ζ⁻¹` with `ζ` a primitive `m`-th root
of unity (the paper's Lemma 7.1). -/
theorem exists_isPrimitiveRoot {n r m : ℕ} (hn : 3 ≤ n) (hnm : n = p ^ r * m) (hpm : ¬p ∣ m)
    {α : k} (hα : aeval α (Psi n) = 0) :
    ∃ ζ : k, ζ ≠ 0 ∧ α = ζ + ζ⁻¹ ∧ IsPrimitiveRoot ζ m := by
  obtain ⟨ζ, hζ, rfl⟩ := exists_eq_add_inv α
  refine ⟨ζ, hζ, rfl, ?_⟩
  have hroot := isRoot_cyclotomic hn hζ hα
  have hm : IsRoot (cyclotomic m k) ζ := by
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · rwa [hnm, pow_zero, one_mul] at hroot
    · rw [hnm, cyclotomic_mul_prime_pow_eq k hpm hr, IsRoot, eval_pow] at hroot
      exact pow_eq_zero_iff'.1 hroot |>.1
  have : NeZero (m : k) := ⟨fun h => hpm ((CharP.cast_eq_zero_iff k p m).1 h)⟩
  exact (isRoot_cyclotomic_iff).1 hm

/-- **Proposition 7.2**, `m > 2`: `u_α` has order `m` (in particular order `n` when `p ∤ n`). -/
@[montpellier "70, 67"]
theorem orderOf_u_of_two_lt {n r m : ℕ} (hn : 3 ≤ n) (hnm : n = p ^ r * m) (hpm : ¬p ∣ m)
    (hm : 2 < m) {α : k} (hα : aeval α (Psi n) = 0) : orderOf (u α) = m := by
  obtain ⟨ζ, -, rfl, hζ⟩ := exists_isPrimitiveRoot hn hnm hpm hα
  exact orderOf_u_of_isPrimitiveRoot hζ hm

/-- **Proposition 7.2**, `m = 1`, `p` odd: `α = 2` and `u_α` has order `p`: the parabola
`p`-gon of folder 78. -/
@[montpellier "78, 95, 100, 118–119"]
theorem orderOf_u_of_one {n r : ℕ} (hn : 3 ≤ n) (hnm : n = p ^ r) (hp2 : p ≠ 2) {α : k}
    (hα : aeval α (Psi n) = 0) : α = 2 ∧ orderOf (u α) = p := by
  obtain ⟨ζ, -, rfl, hζ⟩ := exists_isPrimitiveRoot (m := 1) hn (by rw [hnm, mul_one])
    (Nat.Prime.not_dvd_one hp.out) hα
  rw [IsPrimitiveRoot.one_right_iff.1 hζ, inv_one, one_add_one_eq_two]
  refine ⟨rfl, orderOf_eq_prime ?_ ?_⟩
  · obtain ⟨j, hj⟩ := hp.out.odd_of_ne_two hp2
    rw [← zpow_natCast, zpow_eq_one_iff, hj, show ((2 * j + 1 : ℕ) : ℤ) = 2 * (j : ℤ) + 1 by
      push_cast; ring, (eval_two_F j).1]
    exact_mod_cast (CharP.cast_eq_zero_iff k p _).2 ⟨1, by rw [hj]; ring⟩
  · intro h
    have := congrArg (fun g => g ^ (1 : ℤ)) h
    simp only [one_zpow] at this
    rw [zpow_eq_one_iff, F_one, eval_one] at this
    exact one_ne_zero this

/-- **Proposition 7.2**, `m = 2`: then `p` is odd, `α = −2`, and `u_α` has order `2p`: the
strip `2p`-gon of folder 78. -/
@[montpellier "78, 84–85, 94–99"]
theorem orderOf_u_of_two {n r : ℕ} (hn : 3 ≤ n) (hnm : n = p ^ r * 2) (hp2 : ¬p ∣ 2) {α : k}
    (hα : aeval α (Psi n) = 0) : p ≠ 2 ∧ α = -2 ∧ orderOf (u α) = 2 * p := by
  obtain ⟨ζ, -, rfl, hζ⟩ := exists_isPrimitiveRoot hn hnm hp2 hα
  rw [hζ.eq_neg_one_of_two_right, inv_neg, inv_one, show (-1 : k) + -1 = -2 by ring]
  exact ⟨fun h => hp2 (h ▸ dvd_rfl), rfl, strip_orderOf p⟩

/-- **Proposition 7.2**, `m = 1`, `p = 2`: `α = 0` and `u_α` has order `4`. -/
@[montpellier "78, 118–119"]
theorem orderOf_u_of_one_char_two [CharP k 2] {n r : ℕ} (hn : 3 ≤ n) (hnm : n = 2 ^ r) {α : k}
    (hα : aeval α (Psi n) = 0) : α = 0 ∧ orderOf (u α) = 4 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨ζ, -, rfl, hζ⟩ := exists_isPrimitiveRoot (p := 2) (m := 1) hn (by rw [hnm, mul_one])
    (by norm_num) hα
  have h2 : (2 : k) = 0 := CharP.ofNat_eq_zero k 2
  rw [IsPrimitiveRoot.one_right_iff.1 hζ, inv_one, one_add_one_eq_two, h2]
  refine ⟨rfl, ?_⟩
  rw [← h2, show 4 = 2 ^ (1 + 1) by norm_num]
  refine orderOf_eq_prime_pow ?_ ?_
  · rw [← zpow_natCast, zpow_eq_one_iff, show (((2 ^ 1 : ℕ)) : ℤ) = 2 * ((0 : ℕ) : ℤ) + 2 by
      norm_num, (eval_two_F 0).2]
    simp
  · rw [← zpow_natCast, zpow_eq_one_iff, show (((2 ^ (1 + 1) : ℕ)) : ℤ) =
      2 * ((1 : ℕ) : ℤ) + 2 by norm_num, (eval_two_F 1).2]
    norm_num
    exact h2

end Prop72

/-- **Proposition 7.2** in characteristic `0`: `u_α` has order `n`. -/
@[montpellier "70, 67"]
theorem orderOf_u_charZero {k : Type*} [Field k] [IsAlgClosed k] [CharZero k] {n : ℕ}
    (hn : 3 ≤ n) {α : k} (hα : aeval α (Psi n) = 0) : orderOf (u α) = n := by
  obtain ⟨ζ, hζ, rfl⟩ := exists_eq_add_inv α
  have : NeZero (n : k) := ⟨Nat.cast_ne_zero.2 (by omega)⟩
  exact orderOf_u_of_isPrimitiveRoot
    ((isRoot_cyclotomic_iff).1 (isRoot_cyclotomic hn hζ hα)) (by omega)

/-! ## The exceptional fibres (1.6), (1.7) -/

section Fibres

variable {p : ℕ} [hp : Fact p.Prime]

/-- Two polynomials over `𝔽_p` agree if `z^e P(z + z⁻¹) = z^e Q(z + z⁻¹)` for every nonzero
`z` of an algebraic closure. -/
theorem eq_of_recip_eval {P Q : (ZMod p)[X]} (e : ℕ)
    (h : ∀ z : AlgebraicClosure (ZMod p), z ≠ 0 →
      z ^ e * aeval (z + z⁻¹) P = z ^ e * aeval (z + z⁻¹) Q) : P = Q := by
  set L := AlgebraicClosure (ZMod p)
  apply map_injective (algebraMap (ZMod p) L) (algebraMap (ZMod p) L).injective
  refine Polynomial.funext fun w => ?_
  obtain ⟨z, hz, rfl⟩ := exists_eq_add_inv w
  rw [eval_map_algebraMap, eval_map_algebraMap]
  exact mul_left_cancel₀ (pow_ne_zero e hz) (h z hz)

/-- The common step of (1.6) and (1.7): if `Φ_n ≡ (X − s)^{2e}`, `s² = 1`, and
`deg Ψ_n = e`, then `Ψ_n ≡ (U − 2s)^e`. -/
theorem map_Psi_of_cyclotomic {n e : ℕ} (hn : 3 ≤ n) (s : ZMod p) (hs : s * s = 1)
    (hd : (Psi n).natDegree = e) (hc : cyclotomic n (AlgebraicClosure (ZMod p)) =
      (X - C (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) s)) ^ (2 * e)) :
    (Psi n).map (Int.castRingHom (ZMod p)) = (X - C (2 * s)) ^ e := by
  refine eq_of_recip_eval e fun z hz => ?_
  have hr := Folder70.aeval_recip (Psi n) hz
  rw [recip_Psi hn, aeval_def, eval₂_eq_eval_map, map_cyclotomic, hc, hd] at hr
  rw [show (Psi n).map (Int.castRingHom (ZMod p)) = (Psi n).map (algebraMap ℤ (ZMod p)) from rfl,
    aeval_map_algebraMap, ← hr]
  have hσ := congrArg (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))) hs
  simp only [map_mul, map_one] at hσ
  simp only [eval_pow, eval_sub, eval_X, eval_C, map_pow, map_sub, aeval_X, aeval_C, map_mul,
    map_ofNat, pow_mul, ← mul_pow]
  congr 1
  field_simp
  linear_combination hσ

/-- **(1.6)**: `Ψ_p ≡ (U − 2)^{(p−1)/2} mod p`, `p` odd. -/
@[montpellier "78, 123–124"]
theorem Psi_mod_p (hp2 : p ≠ 2) :
    (Psi p).map (Int.castRingHom (ZMod p)) = (X - C 2) ^ ((p - 1) / 2) := by
  have h3 : 3 ≤ p := by have := hp.out.two_le; omega
  have he : p - 1 = 2 * ((p - 1) / 2) := by obtain ⟨j, hj⟩ := hp.out.odd_of_ne_two hp2; omega
  have hc := cyclotomic_mul_prime_pow_eq (AlgebraicClosure (ZMod p))
    (Nat.Prime.not_dvd_one hp.out) (k := 1) one_pos
  rw [pow_one, mul_one, pow_zero, cyclotomic_one] at hc
  have := map_Psi_of_cyclotomic (p := p) (e := (p - 1) / 2) h3 1 (one_mul _)
    (by have := natDegree_Psi h3; rw [Nat.totient_prime hp.out] at this; omega)
    (by rw [hc, map_one, C_1, ← he])
  rwa [mul_one] at this

/-- **(1.7)**: `Ψ_{2p} ≡ (U + 2)^{(p−1)/2} mod p`, `p` odd. -/
@[montpellier "78, 116"]
theorem Psi_two_mul_mod_p (hp2 : p ≠ 2) :
    (Psi (2 * p)).map (Int.castRingHom (ZMod p)) = (X + C 2) ^ ((p - 1) / 2) := by
  have h3 : 3 ≤ 2 * p := by have := hp.out.two_le; omega
  have he : p - 1 = 2 * ((p - 1) / 2) := by obtain ⟨j, hj⟩ := hp.out.odd_of_ne_two hp2; omega
  have hc := cyclotomic_mul_prime_pow_eq (AlgebraicClosure (ZMod p))
    (fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 h)) (k := 1) one_pos
  rw [pow_one, pow_zero, cyclotomic_two, mul_comm] at hc
  have := map_Psi_of_cyclotomic (p := p) (e := (p - 1) / 2) h3 (-1) (by rw [neg_mul_neg, one_mul])
    (by
      have := natDegree_Psi h3
      rw [Nat.totient_mul (Nat.coprime_comm.1 ((Nat.coprime_primes hp.out Nat.prime_two).2 hp2)),
        Nat.totient_two, Nat.totient_prime hp.out] at this
      omega)
    (by rw [hc, map_neg, map_one, C_neg, C_1, sub_neg_eq_add, ← he])
  rwa [mul_neg, mul_one, C_neg, sub_neg_eq_add] at this

end Fibres

end Grothendieck.Alderliefste2612_00011
