/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import Grothendieck.NumberTheory.Folder78Cyclotomic
import Grothendieck.Attr

/-!
# Folder 78, pages 120–125: the table of `Ψ_n`, `Ψ_n` modulo `p`, `A_p` and `B_p` outside `p`

Pages 120–125 of folder 78 (transcription `transcripts/78/batch-06.fr.tex`, reading
`transcripts/78/78.modern.tex`, « Tables et réductions modulo `p` » and « Les anneaux `ℤ[ζ]`,
`ℤ[α]` ») tabulate `Ψ_n` (`Folder85Factorisation.Psi`, the minimal polynomial over `ℤ` of
`2 cos(2π/n)`, which pages 122–124 call `F_n`), reduce it modulo `p`, and say that
`A_p = ℤ[T]/Φ_p` and `B_p = ℤ[U]/Ψ_p` are étale over `ℤ` outside `p`. Page numbers are those of
the archive (our transcription).

## Main results

* `page120_not_constructible` (p. 120): for `n = 7, 9` the invariant `α = 2 cos(2π/n)` lies in no
  subfield of `ℂ` of degree a power of `2` over `ℚ`; so it is not reached by a tower of quadratic
  extensions, which is the meaning of « non résolubles par radicaux carrés ».
* `table122` (p. 122): the table `Ψ₁ = U − 2`, …, `Ψ₁₀ = U² − U − 1`, all ten entries.
* `Psi_mod_prime_pow` (p. 123, 1)): `Ψ_n ≡ Ψ_{n'}^{φ(p^r)} mod p` for `n = p^r n'`, `p ∤ n'`,
  `n' ≥ 3`; `Psi_prime_pow_mod` and `Psi_two_mul_prime_pow_mod` (p. 124, 2)):
  `Ψ_{p^r} ≡ (U − 2)^{φ(p^r)/2}` (`p^r ≠ 2`) and `Ψ_{2p^r} ≡ (U + 2)^{φ(p^r)/2}` (`p` odd), for
  every `r ≥ 1` (`Literature` has `r = 1`).
* `Psi_separable`: `Ψ_n` has distinct roots over every field in which `n ≠ 0` (`n ≥ 3`); proof:
  a double root `α = ζ + ζ⁻¹` of `Ψ_n` would make `ζ` a double root of `Φ_n`, which is separable.
* `page125_etale` (p. 125): for `p` an odd prime, `Φ_p` and `Ψ_p` have distinct roots over every
  field of characteristic `≠ p` (`A_p`, `B_p` étale over `ℤ` outside `p`: they are free of finite
  rank, with separable fibres), and a single root in characteristic `p`, `1` and `2`
  (ramified at `p`).

## References

* A. Grothendieck, folder 78 (Montpellier), pp. 120–125.
-/

@[expose] public section

namespace Grothendieck.Folder78Reductions

open Polynomial Grothendieck.Folder78Cyclotomic Grothendieck.Folder85Factorisation

/-! ### Page 120: the cubics are not constructible -/

theorem isIntegral_cosA_complex {n : ℕ} (hn : 0 < n) : IsIntegral ℤ ((cosA n : ℝ) : ℂ) := by
  rw [← Complex.coe_algebraMap]
  exact (isIntegral_cosA hn).algebraMap

/-- **Page 120.** The cubics of the table (`n = 7`, `9`) are « non résolubles par radicaux
carrés »: `α = 2 cos(2π/n)` lies in no subfield `K` of `ℂ` with `[K : ℚ]` a power of `2`, so in
no tower of quadratic extensions of `ℚ`. -/
@[montpellier "78, 120"]
theorem page120_not_constructible {n : ℕ} (hn : n = 7 ∨ n = 9) (K : IntermediateField ℚ ℂ)
    (k : ℕ) (hK : Module.finrank ℚ K = 2 ^ k) : ((cosA n : ℝ) : ℂ) ∉ K := by
  intro hx
  have hn3 : 3 ≤ n := by omega
  have hint := isIntegral_cosA_complex (n := n) (by omega)
  have hdeg : (Psi n).natDegree = 3 := by
    have h := two_mul_natDegree_Psi hn3
    rcases hn with rfl | rfl
    · have : Nat.totient 7 = 6 := by decide
      omega
    · have : Nat.totient 9 = 6 := by decide
      omega
  have hmin : (minpoly ℚ ((cosA n : ℝ) : ℂ)).natDegree = 3 := by
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint,
      (minpoly.monic hint).natDegree_map, ← Complex.coe_algebraMap,
      minpoly.algebraMap_eq (algebraMap ℝ ℂ).injective]
    exact hdeg
  have hle : IntermediateField.adjoin ℚ {((cosA n : ℝ) : ℂ)} ≤ K :=
    IntermediateField.adjoin_simple_le_iff.2 hx
  have hdvd := IntermediateField.finrank_dvd_of_le_right hle
  rw [IntermediateField.adjoin.finrank hint.tower_top, hmin, hK] at hdvd
  have h32 := Nat.prime_three.dvd_of_dvd_pow hdvd
  omega

/-! ### Page 122: the table of `Ψ₁, …, Ψ₁₀` -/

/-- A monic `Q` of degree at most that of `Ψ_d`, vanishing at `2 cos(2π/d)`, is `Ψ_d`. -/
theorem Psi_eq_of_aeval {d : ℕ} (hd : 0 < d) {Q : ℤ[X]} (hQ : Q.Monic)
    (hdeg : Q.natDegree ≤ (Psi d).natDegree) (h : aeval (cosA d) Q = 0) : Psi d = Q :=
  (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic (isIntegral_cosA hd)) hQ
    (minpoly.isIntegrallyClosed_dvd (isIntegral_cosA hd) h) hdeg).symm

theorem one_le_natDegree_Psi {d : ℕ} (hd : 0 < d) : 1 ≤ (Psi d).natDegree :=
  minpoly.natDegree_pos (isIntegral_cosA hd)

theorem natDegree_Psi_of {d e : ℕ} (hd : 3 ≤ d) (h : d.totient = 2 * e) :
    (Psi d).natDegree = e := by
  have := two_mul_natDegree_Psi hd
  omega

theorem cosA_eq_two_mul_cos (d : ℕ) (x : ℝ) (h : 2 * Real.pi / d = x) :
    cosA d = 2 * Real.cos x := by
  rw [cosA, h]

theorem Psi_one : Psi 1 = X - 2 := by
  refine Psi_eq_of_aeval (d := 1) one_pos (by monicity!) ?_ ?_
  · exact (natDegree_X_sub_C_le (2 : ℤ)).trans (one_le_natDegree_Psi one_pos)
  · rw [cosA_eq_two_mul_cos 1 (2 * Real.pi) (by push_cast; ring), Real.cos_two_pi]
    simp only [map_sub, aeval_X, map_ofNat]
    norm_num

theorem Psi_two : Psi 2 = X + 2 := by
  refine Psi_eq_of_aeval (d := 2) two_pos (by monicity!) ?_ ?_
  · exact (natDegree_add_le_of_degree_le (by compute_degree!) (by compute_degree!)).trans
      (one_le_natDegree_Psi two_pos)
  · rw [cosA_eq_two_mul_cos 2 Real.pi (by push_cast; ring), Real.cos_pi]
    simp only [map_add, aeval_X, map_ofNat]
    norm_num

theorem cos_two_pi_div_three : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
    Real.cos_pi_div_three]
  ring

theorem Psi_three : Psi 3 = X + 1 := by
  refine Psi_eq_of_aeval (d := 3) (by norm_num) (by monicity!) ?_ ?_
  · exact (natDegree_add_le_of_degree_le (by compute_degree!) (by compute_degree!)).trans
      (one_le_natDegree_Psi (d := 3) (by norm_num))
  · rw [cosA_eq_two_mul_cos 3 (2 * Real.pi / 3) (by push_cast; ring), cos_two_pi_div_three]
    simp only [map_add, aeval_X, map_one]
    ring

theorem Psi_six : Psi 6 = X - 1 := by
  refine Psi_eq_of_aeval (d := 6) (by norm_num) (by monicity!) ?_ ?_
  · exact (natDegree_sub_le_of_le (by compute_degree!) (by compute_degree!)).trans
      (one_le_natDegree_Psi (d := 6) (by norm_num))
  · rw [cosA_eq_two_mul_cos 6 (Real.pi / 3) (by push_cast; ring), Real.cos_pi_div_three]
    simp only [map_sub, aeval_X, map_one]
    ring

theorem Psi_eight : Psi 8 = X ^ 2 - 2 := by
  refine Psi_eq_of_aeval (d := 8) (by norm_num) (by monicity!) ?_ ?_
  · rw [natDegree_Psi_of (by norm_num) (e := 2) (by decide)]
    compute_degree!
  · rw [cosA_eq_two_mul_cos 8 (Real.pi / 4) (by push_cast; ring), Real.cos_pi_div_four]
    simp only [map_sub, map_pow, aeval_X, map_ofNat]
    rw [show 2 * (√2 / 2) = √2 by ring, Real.sq_sqrt (by norm_num)]
    ring

theorem Psi_nine : Psi 9 = X ^ 3 - 3 * X + 1 := by
  refine Psi_eq_of_aeval (d := 9) (by norm_num) (by monicity!) ?_ ?_
  · rw [natDegree_Psi_of (by norm_num) (e := 3) (by decide)]
    compute_degree!
  · have h3 := Real.cos_three_mul (2 * Real.pi / 9)
    rw [show 3 * (2 * Real.pi / 9) = 2 * Real.pi / 3 by ring, cos_two_pi_div_three] at h3
    rw [cosA_eq_two_mul_cos 9 (2 * Real.pi / 9) (by push_cast; ring)]
    simp only [map_add, map_sub, map_mul, map_pow, aeval_X, map_ofNat, map_one]
    linear_combination (-2 : ℝ) * h3

theorem Psi_ten : Psi 10 = X ^ 2 - X - 1 := by
  refine Psi_eq_of_aeval (d := 10) (by norm_num) (by monicity!) ?_ ?_
  · rw [natDegree_Psi_of (by norm_num) (e := 2) (by decide)]
    compute_degree!
  · rw [cosA_eq_two_mul_cos 10 (Real.pi / 5) (by push_cast; ring), Real.cos_pi_div_five]
    simp only [map_sub, map_pow, aeval_X, map_one]
    have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    linear_combination (1 / 4 : ℝ) * h5

theorem Psi_seven : Psi 7 = X ^ 3 + X ^ 2 - 2 * X - 1 := by
  rw [Psi_prime_eq_F (by norm_num) (by norm_num)]
  have h := Folder85Factorisation.F_two_mul_add_three ℤ 2
  rw [show (2 : ℤ) * 2 + 3 = 7 by norm_num, show (2 : ℤ) * 2 + 2 = 6 by norm_num,
    show (2 : ℤ) * 2 + 1 = 5 by norm_num, Folder78.F_six, Folder78.F_five] at h
  rw [show ((7 : ℕ) : ℤ) = 7 by norm_num, h]
  ring

/-- **Page 122.** The table of `Ψ₁, …, Ψ₁₀` (the page's `F₁, …, F₁₀`). -/
@[montpellier "78, 122"]
theorem table122 :
    Psi 1 = X - 2 ∧ Psi 2 = X + 2 ∧ Psi 3 = X + 1 ∧ Psi 4 = X ∧ Psi 5 = X ^ 2 + X - 1 ∧
      Psi 6 = X - 1 ∧ Psi 7 = X ^ 3 + X ^ 2 - 2 * X - 1 ∧ Psi 8 = X ^ 2 - 2 ∧
      Psi 9 = X ^ 3 - 3 * X + 1 ∧ Psi 10 = X ^ 2 - X - 1 := by
  refine ⟨Psi_one, Psi_two, Psi_three, Psi_four.1, ?_, Psi_six, Psi_seven, Psi_eight, Psi_nine,
    Psi_ten⟩
  rw [Psi_prime_eq_F (by norm_num) (by norm_num), show ((5 : ℕ) : ℤ) = 5 by norm_num,
    Folder78.F_five]

/-! ### Pages 123–124: `Ψ_n` modulo `p` -/

/-- Over any field, `z^{deg Ψ_n} Ψ_n(z + z⁻¹) = Φ_n(z)` for `z ≠ 0`, `n ≥ 3`. -/
theorem aeval_Psi {L : Type*} [Field L] {n : ℕ} (hn : 3 ≤ n) {z : L} (hz : z ≠ 0) :
    z ^ (Psi n).natDegree * aeval (z + z⁻¹) (Psi n) = eval z (cyclotomic n L) := by
  rw [← aeval_compAddInv _ hz, compAddInv_Psi hn, aeval_def, eval₂_eq_eval_map, map_cyclotomic]

section Reduction

variable {p : ℕ} [hp : Fact p.Prime]

/-- Two polynomials over `ZMod p` agree if `z^e P(z + z⁻¹) = z^e Q(z + z⁻¹)` for every nonzero
`z` of an algebraic closure. -/
theorem eq_of_forall_aeval_add_inv {P Q : (ZMod p)[X]} (e : ℕ)
    (h : ∀ z : AlgebraicClosure (ZMod p), z ≠ 0 →
      z ^ e * aeval (z + z⁻¹) P = z ^ e * aeval (z + z⁻¹) Q) : P = Q := by
  apply map_injective (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)))
    (algebraMap (ZMod p) _).injective
  refine Polynomial.funext fun w => ?_
  obtain ⟨z, hz, rfl⟩ := IsAlgClosed.exists_eq_add_inv w
  rw [eval_map_algebraMap, eval_map_algebraMap]
  exact mul_left_cancel₀ (pow_ne_zero e hz) (h z hz)

theorem aeval_map_Psi {n : ℕ} (hn : 3 ≤ n) {z : AlgebraicClosure (ZMod p)} (hz : z ≠ 0) :
    z ^ (Psi n).natDegree * aeval (z + z⁻¹) ((Psi n).map (Int.castRingHom (ZMod p))) =
      eval z (cyclotomic n (AlgebraicClosure (ZMod p))) := by
  rw [show (Psi n).map (Int.castRingHom (ZMod p)) = (Psi n).map (algebraMap ℤ (ZMod p)) from rfl,
    aeval_map_algebraMap]
  exact aeval_Psi hn hz

theorem sub_pow_totient {r : ℕ} (hr : 0 < r) : p ^ r - p ^ (r - 1) = (p ^ r).totient := by
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  rw [Nat.totient_prime_pow_succ hp.out, Nat.add_sub_cancel, pow_succ, Nat.mul_sub_one]

theorem cyclotomic_mul_eq {n' r : ℕ} (hn' : ¬ p ∣ n') :
    cyclotomic (p ^ r * n') (AlgebraicClosure (ZMod p)) =
      cyclotomic n' (AlgebraicClosure (ZMod p)) ^ (p ^ r).totient := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  · rw [cyclotomic_mul_prime_pow_eq _ hn' hr, sub_pow_totient hr]

/-- **Page 123, 1).** For `n = p^r n'`, `p ∤ n'`, `n' ≥ 3`: `Ψ_n ≡ Ψ_{n'}^{φ(p^r)} mod p`. -/
@[montpellier "78, 123"]
theorem Psi_mod_prime_pow {n' : ℕ} (r : ℕ) (hn' : ¬ p ∣ n') (h3 : 3 ≤ n') :
    (Psi (p ^ r * n')).map (Int.castRingHom (ZMod p)) =
      (Psi n').map (Int.castRingHom (ZMod p)) ^ (p ^ r).totient := by
  have hn : 3 ≤ p ^ r * n' := h3.trans (Nat.le_mul_of_pos_left _ (pow_pos hp.out.pos r))
  have hc : (p ^ r).Coprime n' :=
    Nat.Coprime.pow_left r ((Nat.Prime.coprime_iff_not_dvd hp.out).2 hn')
  have he : (Psi (p ^ r * n')).natDegree = (Psi n').natDegree * (p ^ r).totient := by
    have h1 := two_mul_natDegree_Psi hn
    have h2 := two_mul_natDegree_Psi h3
    rw [Nat.totient_mul hc, ← h2] at h1
    exact Nat.eq_of_mul_eq_mul_left two_pos (by rw [h1]; ring)
  refine eq_of_forall_aeval_add_inv (Psi (p ^ r * n')).natDegree fun z hz => ?_
  rw [aeval_map_Psi hn hz, map_pow, he, pow_mul, ← mul_pow, aeval_map_Psi h3 hz,
    cyclotomic_mul_eq hn', eval_pow]

/-- If `Φ_n ≡ (X − s)^{2e}` with `s² = 1` and `deg Ψ_n = e`, then `Ψ_n ≡ (X − 2s)^e`. -/
theorem map_Psi_of_cyclotomic {n e : ℕ} (hn : 3 ≤ n) (s : ZMod p) (hs : s * s = 1)
    (hd : (Psi n).natDegree = e)
    (hc : cyclotomic n (AlgebraicClosure (ZMod p)) =
      (X - C (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) s)) ^ (2 * e)) :
    (Psi n).map (Int.castRingHom (ZMod p)) = (X - C (2 * s)) ^ e := by
  refine eq_of_forall_aeval_add_inv e fun z hz => ?_
  have hr := aeval_map_Psi (p := p) hn hz
  rw [hc, hd] at hr
  rw [hr]
  have hσ := congrArg (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))) hs
  simp only [map_mul, map_one] at hσ
  simp only [eval_pow, eval_sub, eval_X, eval_C, map_pow, map_sub, aeval_X, aeval_C, map_mul,
    map_ofNat, pow_mul, ← mul_pow]
  congr 1
  field_simp
  linear_combination hσ

theorem three_le_prime_pow {r : ℕ} (hr : 0 < r) (h2 : p ^ r ≠ 2) : 3 ≤ p ^ r := by
  have := Nat.one_lt_pow hr.ne' hp.out.one_lt
  omega

/-- **Page 124, 2), `n' = 1`.** `Ψ_{p^r} ≡ (U − 2)^{φ(p^r)/2} mod p` for `r ≥ 1`, `p^r ≠ 2`. -/
@[montpellier "78, 124"]
theorem Psi_prime_pow_mod {r : ℕ} (hr : 0 < r) (h2 : p ^ r ≠ 2) :
    (Psi (p ^ r)).map (Int.castRingHom (ZMod p)) = (X - C 2) ^ ((p ^ r).totient / 2) := by
  have h3 := three_le_prime_pow hr h2
  have hd := two_mul_natDegree_Psi h3
  have hc := cyclotomic_mul_eq (p := p) (r := r) (Nat.Prime.not_dvd_one hp.out)
  rw [mul_one, cyclotomic_one] at hc
  have := map_Psi_of_cyclotomic h3 1 (one_mul _) (e := (p ^ r).totient / 2) (by omega)
    (by rw [hc, map_one, C_1, show 2 * ((p ^ r).totient / 2) = (p ^ r).totient by omega])
  rwa [mul_one] at this

/-- **Page 124, 2), `n' = 2`.** `Ψ_{2p^r} ≡ (U + 2)^{φ(p^r)/2} mod p` for `p` odd, `r ≥ 1`. -/
@[montpellier "78, 124"]
theorem Psi_two_mul_prime_pow_mod (hp2 : p ≠ 2) {r : ℕ} (hr : 0 < r) :
    (Psi (2 * p ^ r)).map (Int.castRingHom (ZMod p)) = (X + C 2) ^ ((p ^ r).totient / 2) := by
  have hp3 : 3 ≤ p := by have := hp.out.two_le; omega
  have h3 : 3 ≤ 2 * p ^ r := by have := Nat.le_self_pow hr.ne' p; omega
  have hn2 : ¬ p ∣ 2 := fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 h)
  have hd := two_mul_natDegree_Psi h3
  rw [Nat.totient_mul (Nat.Coprime.pow_right r ((Nat.coprime_primes Nat.prime_two hp.out).2
    (Ne.symm hp2))), Nat.totient_two, one_mul] at hd
  have hc := cyclotomic_mul_eq (p := p) (r := r) hn2
  rw [cyclotomic_two, mul_comm] at hc
  have := map_Psi_of_cyclotomic h3 (-1 : ZMod p) (by rw [neg_mul_neg, one_mul])
    (e := (p ^ r).totient / 2) (by omega)
    (by rw [hc, map_neg, map_one, C_neg, C_1, sub_neg_eq_add,
      show 2 * ((p ^ r).totient / 2) = (p ^ r).totient by omega])
  rwa [mul_neg, mul_one, C_neg, sub_neg_eq_add] at this

end Reduction

/-! ### Page 125: `A_p` and `B_p` are étale outside `p` -/

/-- `Ψ_n` has distinct roots over every field in which `n ≠ 0`, for `n ≥ 3`. -/
theorem Psi_separable {K : Type*} [Field K] {n : ℕ} (hn : 3 ≤ n) (h : (n : K) ≠ 0) :
    ((Psi n).map (Int.castRingHom K)).Separable := by
  classical
  set L := AlgebraicClosure K
  rw [← separable_map (algebraMap K L), Polynomial.map_map,
    show (algebraMap K L).comp (Int.castRingHom K) = algebraMap ℤ L from RingHom.ext_int _ _]
  set P := (Psi n).map (algebraMap ℤ L) with hPdef
  have hPm : P.Monic := (minpoly.monic (isIntegral_cosA (by omega))).map _
  have hP0 : P ≠ 0 := hPm.ne_zero
  have hPdeg : P.natDegree = (Psi n).natDegree :=
    (minpoly.monic (isIntegral_cosA (by omega))).natDegree_map _
  have : NeZero (n : L) :=
    ⟨by rw [← map_natCast (algebraMap K L)]; exact (_root_.map_ne_zero _).2 h⟩
  have hsep := separable_cyclotomic n L
  rw [← nodup_roots_iff_of_splits hP0 (IsAlgClosed.splits P), Multiset.nodup_iff_count_le_one]
  intro α
  by_contra hα
  rw [not_le, count_roots] at hα
  obtain ⟨Q, hQ⟩ : (X - C α) ^ 2 ∣ P := (le_rootMultiplicity_iff hP0).1 hα
  obtain ⟨ζ, hζ, rfl⟩ := IsAlgClosed.exists_eq_add_inv α
  have hQ0 : Q ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hQ
    exact hP0 hQ
  have hdeg : (Psi n).natDegree = Q.natDegree + 2 := by
    rw [← hPdeg, hQ, natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero _)) hQ0, natDegree_pow,
      natDegree_X_sub_C]
    ring
  have key : cyclotomic n L = ((X - C ζ) * (X - C ζ⁻¹)) ^ 2 * compAddInv Q := by
    apply eq_of_infinite_eval_eq
    refine Set.Infinite.mono (s := {z : L | z ≠ 0}) (fun z hz => ?_)
      (Set.finite_singleton (0 : L)).infinite_compl
    have hz : z ≠ 0 := hz
    have h1 := aeval_Psi (L := L) hn hz
    have h2 := aeval_compAddInv Q hz
    rw [aeval_def, eval₂_eq_eval_map] at h1
    change z ^ _ * eval (z + z⁻¹) P = _ at h1
    rw [hQ, hdeg] at h1
    rw [coe_aeval_eq_eval, coe_aeval_eq_eval] at h2
    change eval z (cyclotomic n L) = eval z (((X - C ζ) * (X - C ζ⁻¹)) ^ 2 * compAddInv Q)
    rw [← h1]
    simp only [eval_mul, h2, eval_pow, eval_sub, eval_X, eval_C]
    field_simp
    ring
  have hdvd : (X - C ζ) * (X - C ζ) ∣ cyclotomic n L :=
    ⟨(X - C ζ⁻¹) ^ 2 * compAddInv Q, by rw [key]; ring⟩
  exact not_isUnit_X_sub_C ζ (hsep.squarefree _ hdvd)

/-- **Page 125.** For `p` an odd prime, `A_p = ℤ[T]/Φ_p` and `B_p = ℤ[U]/Ψ_p` are étale over `ℤ`
outside `p`: `Φ_p` and `Ψ_p` have distinct roots over every field of characteristic `≠ p`; and
they are ramified at `p`: modulo `p`, `Φ_p = (T − 1)^{p−1}` and `Ψ_p = (U − 2)^{(p−1)/2}` have a
single root. -/
@[montpellier "78, 125"]
theorem page125_etale {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) :
    (∀ (K : Type) [Field K], (p : K) ≠ 0 →
      (cyclotomic p K).Separable ∧ ((Psi p).map (Int.castRingHom K)).Separable) ∧
    cyclotomic p (ZMod p) = (X - 1) ^ (p - 1) ∧
    (Psi p).map (Int.castRingHom (ZMod p)) = (X - C 2) ^ ((p - 1) / 2) := by
  have hp3 : 3 ≤ p := by have := hp.out.two_le; omega
  refine ⟨fun K _ h => ⟨?_, Psi_separable hp3 h⟩, ?_, ?_⟩
  · have : NeZero (p : K) := ⟨h⟩
    exact separable_cyclotomic p K
  · have := Phi_mod_p p (Nat.Prime.not_dvd_one hp.out) 1
    rw [pow_one, mul_one, map_cyclotomic_int, cyclotomic_one, Nat.totient_prime hp.out] at this
    exact this
  · have := Psi_prime_pow_mod (p := p) one_pos (by rw [pow_one]; exact hp2)
    rwa [pow_one, Nat.totient_prime hp.out] at this

end Grothendieck.Folder78Reductions
