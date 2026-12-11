/-
Copyright (c) 2026 GrothendieckArchivesProofs contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GrothendieckArchivesProofs contributors
-/
module

public import Literature.Geometry.Alderliefste2612_00011RotationOrders
import Grothendieck.Attr

/-!
# Alderliefste, hexagon:2612.00011: the parameter rings `B_n` of Theorem A

*Grothendieck's regular affine figures over rings…*, Alderliefste (AI-produced research
programme; not checked by a human), hexagon:2612.00011, version 3, Theorem A, Definition 1.1,
Lemmas 6.1 and 6.2 and the proof of Theorem A in § 8. It bears on folder 78, pages 115–117 (the
rings of Grothendieck's universal `n`-gons) and folder 70, page 67.

`P_n(A)` (`Pn`) is the set of `α ∈ A` with `u_α^n = id` over `A` and with `u_{φ(α)}` of exact
order `n` for every map `φ : A → K` to an algebraically closed field (in the universe of `A`).
Theorem A says that `P_n` is represented by `B_n = ℤ[1/N_n, U]/(Ψ_n)` (`Bn`, written
`ℤ[U]/(Ψ_n)[1/N_n]`), with `N_n = 1` for `n` an odd prime or `n = 4`, `N_n = 2` for `n = 2p`,
`p` an odd prime, and `N_n = n` otherwise (`Nn`, `Nn_prime`, `Nn_two_mul`, `Nn_four`; `Ψ_4 = U`
is `Psi_four`, so `B_4 = ℤ[U]/(U)`).

## Main results

* `Psi_dvd_F`: `Ψ_n ∣ F_n` in `ℤ[U]`.
* `orderOf_u_eq_iff` (the step `D(g_n) = D(N_n)` of the proof of Theorem A, at geometric
  points): over an algebraically closed field `K`, `u_α` has exact order `n` iff `Ψ_n(α) = 0`
  and `N_n ≠ 0` in `K`. Both directions, in every characteristic, from Proposition 7.2
  (`RotationOrders`) and the evaluations `F_n(±2)` (`eval_neg_two_F`).
* `mem_Pn_of`: over every ring, `Ψ_n(α) = 0` and `N_n` a unit imply `α ∈ P_n(A)`.
* `mem_Pn_iff`, `homEquivPn` (**Theorem A on reduced rings**): for `A` reduced,
  `α ∈ P_n(A) ⇔ Ψ_n(α) = 0 ∧ N_n ∈ A^×`, and `P_n(A) ≃ Hom(B_n, A)` through the image of `U`.
* `homEquiv`: `Hom(B_n, A) ≃ {α | Ψ_n(α) = 0, N_n ∈ A^×}` for every ring `A`.

## Not formalised

Theorem A on non-reduced rings: that `α ∈ P_n(A)` forces `Ψ_n(α) = 0` (and not only that
`Ψ_n(α)` is nilpotent). The paper writes `F_n = Ψ_n H_n` with `H_n = ∏ Ψ_d` over the divisors
`3 ≤ d < n` of `n` (Proposition 5.3 and Lemma 6.2, from `Φ_n(T) = T^{φ(n)/2} Ψ_n(T + T⁻¹)`),
and shows that `H_n(α)` is a unit; here only `Ψ_n ∣ F_n` is proved, not the factorization of
the cofactor. The ring isomorphisms `B_p ≃ ℤ[U]/(Ψ_p)`, `B_4 ≃ ℤ` are not stated.
-/

@[expose] public section

namespace Grothendieck.Alderliefste2612_00011

open Polynomial Grothendieck.Folder78

universe v

/-! ## `F_n` over `ℤ` and the divisibility `Ψ_n ∣ F_n` -/

theorem map_F {R R' : Type*} [CommRing R] [CommRing R'] (f : R →+* R') (n : ℤ) :
    (F R n).map f = F R' n := by
  unfold F
  split_ifs <;> simp [Polynomial.map_add, Chebyshev.map_S]

theorem aeval_F {A : Type*} [CommRing A] (α : A) (n : ℤ) : aeval α (F ℤ n) = (F A n).eval α := by
  rw [aeval_def, eval₂_eq_eval_map, map_F]

/-- `Ψ_n ∣ F_n`: `u_α^n = id` as soon as `Ψ_n(α) = 0`. -/
theorem Psi_dvd_F {n : ℕ} (hn : 3 ≤ n) : Psi n ∣ F ℤ n := by
  have hpos : 0 < n := by omega
  set x : ℝ := 2 * Real.pi / n
  set ζ : ℂ := Complex.exp (x * Complex.I)
  have hζ : IsPrimitiveRoot ζ n := by
    convert Complex.isPrimitiveRoot_exp n hpos.ne' using 2; simp only [x]; push_cast; ring
  have hc : ((2 * Real.cos x : ℝ) : ℂ) = ζ + ζ⁻¹ := by
    rw [show ζ⁻¹ = Complex.cos x - Complex.sin x * Complex.I by
        rw [Complex.cos_sub_sin_I, neg_mul, Complex.exp_neg],
      show ζ = Complex.cos x + Complex.sin x * Complex.I from (Complex.cos_add_sin_I _).symm]
    push_cast; ring
  have h2 : ζ ^ 2 ≠ 1 := fun h => by
    have := Nat.le_of_dvd two_pos (hζ.dvd_of_pow_eq_one 2 h); omega
  have hF : aeval (2 * Real.cos x) (F ℤ n) = 0 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_zero, ← Complex.coe_algebraMap, ← aeval_algebraMap_apply,
      Complex.coe_algebraMap, hc, aeval_F]
    exact (F_eval_eq_zero_iff (Complex.exp_ne_zero _) h2 n).2 hζ.pow_eq_one
  have hint : IsIntegral ℤ (2 * Real.cos x) := by
    have h := (hζ.isIntegral hpos).add (hζ.inv.isIntegral hpos)
    rw [← hc] at h
    exact (isIntegral_algHom_iff ((Complex.ofRealAm).restrictScalars ℤ)
      Complex.ofReal_injective).1 h
  exact minpoly.isIntegrallyClosed_dvd hint hF

theorem Psi_four : Psi 4 = X := by
  rw [Psi, show 2 * Real.pi / ((4 : ℕ) : ℝ) = Real.pi / 2 by push_cast; ring, Real.cos_pi_div_two,
    mul_zero]
  simpa using minpoly.eq_X_sub_C_of_algebraMap_inj (B := ℝ) (0 : ℤ) (algebraMap ℤ ℝ).injective_int

/-- `F_{2j+1}(−2) = (−1)^j` and `F_{2j+2}(−2) = (−1)^j (j + 1)`. -/
theorem eval_neg_two_F {k : Type*} [CommRing k] (j : ℕ) :
    (F k (2 * j + 1)).eval (-2) = (-1) ^ j ∧
      (F k (2 * j + 2)).eval (-2) = (-1) ^ j * (j + 1) := by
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

/-- In characteristic `0`, `u_{±2}` has infinite order. -/
theorem u_pow_ne_one_charZero {K : Type*} [Field K] [CharZero K] {n : ℕ} (hn : 1 ≤ n) {α : K}
    (hα : α = 2 ∨ α = -2) : u α ^ n ≠ 1 := by
  rw [← zpow_natCast, Ne, zpow_eq_one_iff]
  obtain ⟨j, rfl | rfl⟩ : ∃ j, n = 2 * j + 1 ∨ n = 2 * j + 2 := ⟨(n - 1) / 2, by omega⟩
  · rw [show ((2 * j + 1 : ℕ) : ℤ) = 2 * (j : ℤ) + 1 by push_cast; ring]
    rcases hα with rfl | rfl
    · rw [(eval_two_F j).1]; exact_mod_cast Nat.succ_ne_zero (2 * j)
    · rw [(eval_neg_two_F j).1]; exact pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)
  · rw [show ((2 * j + 2 : ℕ) : ℤ) = 2 * (j : ℤ) + 2 by push_cast; ring]
    rcases hα with rfl | rfl
    · rw [(eval_two_F j).2]; exact_mod_cast Nat.succ_ne_zero j
    · rw [(eval_neg_two_F j).2]
      exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))
        (by exact_mod_cast Nat.succ_ne_zero j)

/-! ## The integer `N_n` -/

/-- The integer `N_n` of the proof of Theorem A: `1` for `n` an odd prime or `n = 4`, `2` for
`n = 2p` with `p` an odd prime, and `n` otherwise; `B_n = ℤ[1/N_n, U]/(Ψ_n)`. -/
def Nn (n : ℕ) : ℕ :=
  if (n.Prime ∧ n ≠ 2) ∨ n = 4 then 1 else if n % 2 = 0 ∧ (n / 2).Prime ∧ n / 2 ≠ 2 then 2 else n

theorem Nn_dvd (n : ℕ) : Nn n ∣ n := by
  unfold Nn
  split_ifs with h1 h2
  · exact one_dvd _
  · exact Nat.dvd_of_mod_eq_zero h2.1
  · exact dvd_rfl

theorem Nn_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : Nn p = 1 := by
  simp [Nn, hp, hp2]

theorem Nn_four : Nn 4 = 1 := by simp [Nn]

theorem Nn_two_mul {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : Nn (2 * p) = 2 := by
  have h1 : ¬(((2 * p).Prime ∧ 2 * p ≠ 2) ∨ 2 * p = 4) := by
    rintro (⟨h, -⟩ | h)
    · exact Nat.not_prime_mul (by norm_num) hp.one_lt.ne' h
    · exact hp2 (by omega)
  have h3 : 2 * p % 2 = 0 ∧ (2 * p / 2).Prime ∧ 2 * p / 2 ≠ 2 :=
    ⟨by omega, by rwa [Nat.mul_div_cancel_left _ two_pos], by
      rwa [Nat.mul_div_cancel_left _ two_pos]⟩
  unfold Nn
  simp only [h1, ite_false]
  exact ite_eq_left_of_eq_true _ _ (eq_true h3)

/-- A prime `p ∣ n` not dividing `N_n`: the three exceptional cases. -/
theorem Nn_cases {n p : ℕ} (hp : p.Prime) (hpn : p ∣ n) (hpN : ¬p ∣ Nn n) :
    (n = p ∧ p ≠ 2) ∨ (n = 4 ∧ p = 2) ∨ (n = 2 * p ∧ p ≠ 2) := by
  unfold Nn at hpN
  split_ifs at hpN with h1 h2
  · rcases h1 with ⟨hn, hn2⟩ | rfl
    · have := (Nat.prime_dvd_prime_iff_eq hp hn).1 hpn
      exact Or.inl ⟨this.symm, this ▸ hn2⟩
    · exact Or.inr (Or.inl ⟨rfl, (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1
        (hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 from hpn))⟩)
  · obtain ⟨h0, hq, hq2⟩ := h2
    have hn : n = 2 * (n / 2) := by omega
    rw [hn] at hpn
    rcases (Nat.Prime.dvd_mul hp).1 hpn with h | h
    · exact absurd h hpN
    · have := (Nat.prime_dvd_prime_iff_eq hp hq).1 h
      exact Or.inr (Or.inr ⟨by rw [hn, ← this], fun h' => hpN (h' ▸ dvd_rfl)⟩)
  · exact absurd hpn hpN

/-! ## The geometric points of `P_n` (Proposition 7.2 and the proof of Theorem A) -/

section Points

variable {K : Type*} [Field K]

/-- If `ζ² ≠ 1` and `u_{ζ+ζ⁻¹}` has order `n`, then `ζ` is a primitive `n`-th root of unity,
so `Ψ_n(ζ + ζ⁻¹) = 0` and `n ≠ 0` in `K`. -/
theorem aeval_Psi_of_orderOf {n : ℕ} (hn : 3 ≤ n) {ζ : K} (hζ : ζ ≠ 0) (h2 : ζ ^ 2 ≠ 1)
    (h : orderOf (u (ζ + ζ⁻¹)) = n) : aeval (ζ + ζ⁻¹) (Psi n) = 0 ∧ (n : K) ≠ 0 := by
  have ho : orderOf ζ = n :=
    (orderOf_eq_orderOf_iff.2 fun N => (pow_u_eq_one_iff hζ h2 N).symm).trans h
  have hp : IsPrimitiveRoot ζ n := ho ▸ IsPrimitiveRoot.orderOf ζ
  have : NeZero n := ⟨by omega⟩
  have hne := hp.neZero'
  refine ⟨?_, hne.out⟩
  have hr := Folder70.aeval_recip (Psi n) hζ
  rw [recip_Psi hn, aeval_def, eval₂_eq_eval_map, map_cyclotomic,
    (isRoot_cyclotomic_iff.2 hp).eq_zero] at hr
  exact (mul_eq_zero.1 hr.symm).resolve_left (pow_ne_zero _ hζ)

theorem Nn_cast_ne_zero {n : ℕ} (h : (n : K) ≠ 0) : (Nn n : K) ≠ 0 := fun h' => by
  obtain ⟨c, hc⟩ := Nn_dvd n
  exact h (by rw [hc, Nat.cast_mul, h', zero_mul])

/-- The value of `Ψ` at a point, computed from its reduction mod `p`. -/
theorem aeval_eq_of_map {p : ℕ} [Fact p.Prime] [CharP K p] {P : ℤ[X]} {e : ℕ} {c : ZMod p}
    (h : P.map (Int.castRingHom (ZMod p)) = (X - C c) ^ e) (x : K) :
    aeval x P = (x - ZMod.castHom dvd_rfl K c) ^ e := by
  have hc : (ZMod.castHom dvd_rfl K).comp (Int.castRingHom (ZMod p)) = Int.castRingHom K :=
    RingHom.ext_int _ _
  rw [aeval_def, show algebraMap ℤ K = Int.castRingHom K from rfl, ← hc, ← eval₂_map, h,
    eval₂_pow, eval₂_sub, eval₂_X, eval₂_C]

variable [IsAlgClosed K]

theorem orderOf_u_eq_iff_charZero [CharZero K] {n : ℕ} (hn : 3 ≤ n) (α : K) :
    orderOf (u α) = n ↔ aeval α (Psi n) = 0 ∧ (Nn n : K) ≠ 0 := by
  refine ⟨fun h => ?_, fun h => orderOf_u_charZero hn h.1⟩
  obtain ⟨ζ, hζ, rfl⟩ := exists_eq_add_inv α
  by_cases h2 : ζ ^ 2 = 1
  · have hpow : u (ζ + ζ⁻¹) ^ n = 1 := h ▸ pow_orderOf_eq_one _
    refine absurd hpow (u_pow_ne_one_charZero (by omega) ?_)
    have h3 : (ζ - 1) * (ζ + 1) = 0 := by linear_combination h2
    rcases mul_eq_zero.1 h3 with h | h
    · left; rw [sub_eq_zero.1 h]; norm_num
    · right; rw [eq_neg_of_add_eq_zero_left h]; norm_num
  · obtain ⟨hΨ, hn0⟩ := aeval_Psi_of_orderOf hn hζ h2 h
    exact ⟨hΨ, Nn_cast_ne_zero hn0⟩

theorem orderOf_u_eq_iff_charP {p : ℕ} [hp : Fact p.Prime] [CharP K p] {n : ℕ} (hn : 3 ≤ n)
    (α : K) : orderOf (u α) = n ↔ aeval α (Psi n) = 0 ∧ (Nn n : K) ≠ 0 := by
  have h3p : p ≠ 2 → 3 ≤ p := fun h => by have := hp.out.two_le; omega
  -- `Ψ_4(0) = 0`, so `u_0` has order `4` in characteristic `2`.
  have hu0 : p = 2 → orderOf (u (0 : K)) = 4 := fun h => by
    subst h
    exact (orderOf_u_of_one_char_two (n := 4) (r := 2) (by norm_num) (by norm_num)
      (by rw [Psi_four, aeval_X])).2
  -- `Ψ_p(2) = 0`, so `u_2` has order `p` for `p` odd.
  have hΨ2 : p ≠ 2 → aeval (2 : K) (Psi p) = 0 := fun h => by
    rw [aeval_eq_of_map (Psi_mod_p h), map_ofNat, sub_self,
      zero_pow (by have := h3p h; omega)]
  have hΨm2 : p ≠ 2 → aeval (-2 : K) (Psi (2 * p)) = 0 := fun h => by
    rw [aeval_eq_of_map (c := -2) (by rw [Psi_two_mul_mod_p h, C_neg, sub_neg_eq_add]),
      map_neg, map_ofNat, sub_neg_eq_add, neg_add_cancel, zero_pow (by have := h3p h; omega)]
  have h2ne : p ≠ 2 → (2 : K) ≠ 0 := fun h h' => by
    have := (CharP.cast_eq_zero_iff K p 2).1 (by exact_mod_cast h')
    exact h ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 this)
  constructor
  · intro h
    obtain ⟨ζ, hζ, rfl⟩ := exists_eq_add_inv α
    by_cases h2 : ζ ^ 2 = 1
    · have h3 : (ζ - 1) * (ζ + 1) = 0 := by linear_combination h2
      have hα : ζ + ζ⁻¹ = 2 ∨ ζ + ζ⁻¹ = -2 := by
        rcases mul_eq_zero.1 h3 with h | h
        · left; rw [sub_eq_zero.1 h]; norm_num
        · right; rw [eq_neg_of_add_eq_zero_left h]; norm_num
      by_cases hp2 : p = 2
      · have h20 : (2 : K) = 0 := by
          subst hp2; exact CharP.ofNat_eq_zero K 2
        have h0 : ζ + ζ⁻¹ = 0 := by
          rcases hα with h' | h' <;> rw [h'] <;> simp [h20]
        rw [h0, hu0 hp2] at h
        subst h
        exact ⟨by rw [h0, Psi_four, aeval_X], by rw [Nn_four, Nat.cast_one]; exact one_ne_zero⟩
      · rcases hα with h' | h'
        · rw [h', (orderOf_u_of_one (n := p) (r := 1) (h3p hp2) (pow_one p).symm hp2
            (hΨ2 hp2)).2] at h
          subst h
          exact ⟨by rw [h']; exact hΨ2 hp2, by
            rw [Nn_prime hp.out hp2, Nat.cast_one]; exact one_ne_zero⟩
        · rw [h', strip_orderOf p] at h
          subst h
          exact ⟨by rw [h']; exact hΨm2 hp2, by
            rw [Nn_two_mul hp.out hp2, Nat.cast_ofNat]; exact h2ne hp2⟩
    · obtain ⟨hΨ, hn0⟩ := aeval_Psi_of_orderOf hn hζ h2 h
      exact ⟨hΨ, Nn_cast_ne_zero hn0⟩
  · rintro ⟨hΨ, hN⟩
    by_cases hpn : p ∣ n
    · have hpN : ¬p ∣ Nn n := fun h' => hN ((CharP.cast_eq_zero_iff K p _).2 h')
      rcases Nn_cases hp.out hpn hpN with ⟨hnp, hp2⟩ | ⟨rfl, rfl⟩ | ⟨hnp, hp2⟩
      · exact (orderOf_u_of_one hn (r := 1) (by rw [hnp, pow_one]) hp2 hΨ).2.trans hnp.symm
      · rw [(orderOf_u_of_one_char_two hn (r := 2) (by norm_num) hΨ).1, hu0 rfl]
      · exact (orderOf_u_of_two hn (r := 1) (by rw [hnp, pow_one, mul_comm])
          (fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 h)) hΨ).2.2.trans
          hnp.symm
    · exact orderOf_u_of_two_lt hn (r := 0) (by rw [pow_zero, one_mul]) hpn (by omega) hΨ

/-- **The geometric points of `P_n`** (proof of Theorem A, `D(g_n) = D(N_n)`): over an
algebraically closed field, `u_α` has exact order `n` iff `Ψ_n(α) = 0` and `N_n ≠ 0`. -/
@[montpellier "78, 115–117"]
theorem orderOf_u_eq_iff {n : ℕ} (hn : 3 ≤ n) (α : K) :
    orderOf (u α) = n ↔ aeval α (Psi n) = 0 ∧ (Nn n : K) ≠ 0 := by
  obtain ⟨p, hchar⟩ := CharP.exists K
  rcases CharP.char_is_prime_or_zero K p with hp | rfl
  · have : Fact p.Prime := ⟨hp⟩
    exact orderOf_u_eq_iff_charP hn α
  · have := CharP.charP_to_charZero K
    exact orderOf_u_eq_iff_charZero hn α

end Points

/-! ## The functor `P_n` and its representing ring -/

theorem aeval_ringHom {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) (a : A) (P : ℤ[X]) :
    aeval (φ a) P = φ (aeval a P) := by
  rw [aeval_def, aeval_def, hom_eval₂, RingHom.ext_int (φ.comp (algebraMap ℤ A)) (algebraMap ℤ B)]

/-- The functor `P_n` of Definition 1.1 on a ring `A`: the parameters `α` with `u_α^n = id` over
`A` whose image in every algebraically closed field `K` (of the universe of `A`) gives an affine
map of exact order `n`. -/
def Pn (n : ℕ) (A : Type v) [CommRing A] : Set A :=
  {α | u α ^ n = 1 ∧ ∀ (K : Type v) [Field K] [IsAlgClosed K] (φ : A →+* K), orderOf (u (φ α)) = n}

/-- **Theorem A**, the `B_n`-points lie in `P_n`: over every ring `A`, if `Ψ_n(α) = 0` and `N_n`
is a unit, then `α ∈ P_n(A)`. -/
@[montpellier "78, 115–117"]
theorem mem_Pn_of {n : ℕ} (hn : 3 ≤ n) {A : Type v} [CommRing A] {α : A}
    (hΨ : aeval α (Psi n) = 0) (hN : IsUnit (Nn n : A)) : α ∈ Pn n A := by
  refine ⟨?_, fun K _ _ φ => (orderOf_u_eq_iff hn _).2 ⟨?_, ?_⟩⟩
  · obtain ⟨H, hH⟩ := Psi_dvd_F hn
    rw [← zpow_natCast, zpow_eq_one_iff, ← aeval_F, hH, map_mul, hΨ, zero_mul]
  · rw [aeval_ringHom, hΨ, map_zero]
  · rw [← map_natCast φ]
    exact (hN.map φ).ne_zero

/-- **Theorem A on reduced rings**: for `A` reduced, `α ∈ P_n(A)` iff `Ψ_n(α) = 0` and `N_n` is
a unit in `A`. -/
@[montpellier "78, 115–117"]
theorem mem_Pn_iff {n : ℕ} (hn : 3 ≤ n) {A : Type v} [CommRing A] [IsReduced A] (α : A) :
    α ∈ Pn n A ↔ aeval α (Psi n) = 0 ∧ IsUnit (Nn n : A) := by
  refine ⟨fun h => ?_, fun h => mem_Pn_of hn h.1 h.2⟩
  have hg := h.2
  refine ⟨?_, ?_⟩
  · -- `Ψ_n(α)` lies in every prime ideal, hence is nilpotent.
    have hnil : aeval α (Psi n) ∈ nilradical A := by
      rw [nilradical_eq_sInf, Submodule.mem_sInf]
      intro (P : Ideal A) hP
      have : P.IsPrime := hP
      let K := AlgebraicClosure (FractionRing (A ⧸ P))
      let φ : A →+* K := (algebraMap (FractionRing (A ⧸ P)) K).comp
        ((algebraMap (A ⧸ P) (FractionRing (A ⧸ P))).comp (Ideal.Quotient.mk P))
      have h := ((orderOf_u_eq_iff hn (φ α)).1 (hg K φ)).1
      rw [aeval_ringHom] at h
      have h' : (algebraMap (A ⧸ P) (FractionRing (A ⧸ P))) (Ideal.Quotient.mk P
          (aeval α (Psi n))) = 0 := (algebraMap (FractionRing (A ⧸ P)) K).injective (by
        rw [map_zero]; exact h)
      rw [← map_zero (algebraMap (A ⧸ P) (FractionRing (A ⧸ P)))] at h'
      exact Ideal.Quotient.eq_zero_iff_mem.1 (IsFractionRing.injective _ _ h')
    exact IsReduced.eq_zero _ (mem_nilradical.1 hnil)
  · by_contra hN
    obtain ⟨m, hm, hNm⟩ := Ideal.exists_le_maximal (Ideal.span {(Nn n : A)})
      (Ideal.span_singleton_ne_top hN)
    have : m.IsMaximal := hm
    let := Ideal.Quotient.field m
    let K := AlgebraicClosure (A ⧸ m)
    let φ : A →+* K := (algebraMap (A ⧸ m) K).comp (Ideal.Quotient.mk m)
    have h := ((orderOf_u_eq_iff hn (φ α)).1 (hg K φ)).2
    rw [← map_natCast φ] at h
    exact h (by
      simp only [φ, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.2
        (hNm (Ideal.subset_span rfl)), map_zero])

/-- The ring `B_n = ℤ[U]/(Ψ_n)[1/N_n]` of Theorem A. -/
abbrev Bn (n : ℕ) : Type := Localization.Away ((Nn n : ℤ) : AdjoinRoot (Psi n))

/-- The universal parameter of `B_n`, the image of `U`. -/
noncomputable def Bn.root (n : ℕ) : Bn n := algebraMap _ (Bn n) (AdjoinRoot.root (Psi n))

theorem aeval_root_Psi (n : ℕ) :
    @aeval ℤ (AdjoinRoot (Psi n)) _ _ (Ring.toIntAlgebra _) (AdjoinRoot.root (Psi n)) (Psi n) =
      0 := by
  rw [aeval_def, show @algebraMap ℤ _ _ _ (Ring.toIntAlgebra _) = AdjoinRoot.of (Psi n) from
    RingHom.ext_int _ _]
  exact AdjoinRoot.eval₂_root _

theorem isUnit_Nn_Bn (n : ℕ) : IsUnit (Nn n : Bn n) := by
  have := IsLocalization.Away.algebraMap_isUnit (S := Bn n) ((Nn n : ℤ) : AdjoinRoot (Psi n))
  simpa using this

theorem ringHom_ext_Bn {n : ℕ} {A : Type v} [CommRing A] {φ ψ : Bn n →+* A}
    (h : φ (Bn.root n) = ψ (Bn.root n)) : φ = ψ := by
  refine IsLocalization.ringHom_ext (Submonoid.powers ((Nn n : ℤ) : AdjoinRoot (Psi n))) ?_
  refine Ideal.Quotient.ringHom_ext (I := Ideal.span {Psi n}) (Polynomial.ringHom_ext
    (fun a => ?_) h)
  exact RingHom.congr_fun (RingHom.ext_int
    (((φ.comp (algebraMap (AdjoinRoot (Psi n)) (Bn n))).comp (Ideal.Quotient.mk _)).comp C)
    (((ψ.comp (algebraMap (AdjoinRoot (Psi n)) (Bn n))).comp (Ideal.Quotient.mk _)).comp C)) a

/-- The map out of `B_n` attached to a parameter. -/
noncomputable def Bn.lift {n : ℕ} {A : Type v} [CommRing A] (α : A)
    (hα : aeval α (Psi n) = 0) (hN : IsUnit (Nn n : A)) : Bn n →+* A :=
  IsLocalization.Away.lift ((Nn n : ℤ) : AdjoinRoot (Psi n))
    (g := AdjoinRoot.lift (Int.castRingHom A) α (by rwa [aeval_def] at hα))
    (by rw [map_intCast, Int.cast_natCast]; exact hN)

theorem Bn.lift_root {n : ℕ} {A : Type v} [CommRing A] (α : A) (hα : aeval α (Psi n) = 0)
    (hN : IsUnit (Nn n : A)) : Bn.lift α hα hN (Bn.root n) = α := by
  rw [Bn.lift, Bn.root, IsLocalization.Away.lift_eq, AdjoinRoot.lift_root]

/-- **Theorem A, representing ring**: ring maps `B_n → A` are the parameters `α ∈ A` with
`Ψ_n(α) = 0` and `N_n` a unit, through the image of `U`; natural in `A` (`homEquiv_apply`). -/
@[montpellier "78, 115–117"]
noncomputable def homEquiv (n : ℕ) (A : Type v) [CommRing A] :
    (Bn n →+* A) ≃ {α : A // aeval α (Psi n) = 0 ∧ IsUnit (Nn n : A)} where
  toFun φ := ⟨φ (Bn.root n), by
    rw [aeval_ringHom, Bn.root, aeval_ringHom, aeval_root_Psi, map_zero, map_zero], by
    rw [← map_natCast φ]; exact (isUnit_Nn_Bn n).map φ⟩
  invFun α := Bn.lift α.val α.property.1 α.property.2
  left_inv φ := ringHom_ext_Bn (Bn.lift_root _ _ _)
  right_inv α := Subtype.ext (Bn.lift_root _ _ _)

theorem homEquiv_apply (n : ℕ) {A : Type v} [CommRing A] (φ : Bn n →+* A) :
    (homEquiv n A φ : A) = φ (Bn.root n) := rfl

/-- **Theorem A on reduced rings**: `P_n(A) ≃ Hom(B_n, A)` for every reduced ring `A`, through
the universal parameter. -/
@[montpellier "78, 115–117"]
noncomputable def homEquivPn {n : ℕ} (hn : 3 ≤ n) (A : Type v) [CommRing A] [IsReduced A] :
    (Bn n →+* A) ≃ Pn n A :=
  (homEquiv n A).trans (Equiv.subtypeEquivRight fun α => (mem_Pn_iff hn α).symm)

theorem homEquivPn_apply {n : ℕ} (hn : 3 ≤ n) {A : Type v} [CommRing A] [IsReduced A]
    (φ : Bn n →+* A) : (homEquivPn hn A φ : A) = φ (Bn.root n) := rfl

end Grothendieck.Alderliefste2612_00011
