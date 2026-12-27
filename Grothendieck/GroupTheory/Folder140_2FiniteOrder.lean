/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.GroupTheory.Folder140_2DiscreteLac
import Grothendieck.Attr

/-!
# Folder 140-2, page 513: the elements of finite order of `SL(2, ℤ)`

Page 513 of folder 140-2 says that every element of finite order of `SL(2, ℤ)` is conjugate to a
power of `u₄` or of `u₆`, elements of orders 4 and 6 with `u₄² = u₆³`, and that these are the only
elements of orders 4 and 6 up to conjugacy and inversion. The page leaves `u₄` and `u₆` without a
formula; here they are `sigmaZ = S⁻¹` and `rhoZ = TS` of `Folder140_1Modular`, which generate
`SL(2, ℤ)`. The page gives no proof; the one here is by the trace and a reduction of the entries.

## Main results

* `sq_eq_cube`, `orderOf_u4_u6`: `u₄² = u₆³ = −1`, the orders are 4 and 6;
* `isConj_zpow_of_isOfFinOrder`: an element of finite order is conjugate to a power of `u₄` or `u₆`;
* `isConj_of_orderOf_eq_four`, `isConj_of_orderOf_eq_six`: the elements of order 4 are conjugate to
  `u₄^{±1}`, those of order 6 to `u₆^{±1}`.

## Not formalised

The two elliptic curves with these groups of automorphisms, and the finite subgroups of
`SL(2, ℤ)`, `PSL(2, ℤ)`, `GL(2, ℤ)` up to conjugacy, which the page does not classify.

The page was located through the transcription of KokunoYumeto/grothendieck-longue-marche
(edition 18, AI-produced, checked by no person) and read on the Montpellier facsimile; page numbers
are ours (the archivists').

## References

* A. Grothendieck, cote 140-2, pp. 512, 513; `docs/review/folder-140-inventory.md`
-/

@[expose] public section

namespace Grothendieck.Folder140_2FiniteOrder

open Folder140_1Modular Folder140_2DiscreteLac ModularGroup
open Matrix (SpecialLinearGroup)
open scoped MatrixGroups

/-- (16) of page 513: `u₄² = u₆³`, the element `−1`. -/
@[montpellier "140-2, 513"]
theorem sq_eq_cube : sigmaZ ^ 2 = -1 ∧ rhoZ ^ 3 = -1 := ⟨sigmaZ_sq, rhoZ_pow_three⟩

/-- (15) of page 512 and page 513: `u₄` is of order 4 and `u₆` of order 6. -/
@[montpellier "140-2, 512, 513"]
theorem orderOf_u4_u6 : orderOf sigmaZ = 4 ∧ orderOf rhoZ = 6 := by
  have h4 : sigmaZ ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sigmaZ_sq, neg_one_sq]
  have h6 : rhoZ ^ 6 = 1 := by
    rw [show (6 : ℕ) = 3 * 2 from rfl, pow_mul, rhoZ_pow_three, neg_one_sq]
  constructor
  · refine (orderOf_eq_iff (by norm_num)).2 ⟨h4, fun m hm h0 h => ?_⟩
    have key : ∀ m : Fin 4, sigmaZ ^ (m : ℕ) = 1 → m = 0 := by decide
    exact h0.ne' (congrArg Fin.val (key ⟨m, hm⟩ h))
  · refine (orderOf_eq_iff (by norm_num)).2 ⟨h6, fun m hm h0 h => ?_⟩
    have key : ∀ m : Fin 6, rhoZ ^ (m : ℕ) = 1 → m = 0 := by decide
    exact h0.ne' (congrArg Fin.val (key ⟨m, hm⟩ h))

/-! ## The trace of an element of finite order -/

/-- The coefficients of the powers: `A^k = u_k A − u_{k−1}`. -/
def coef (t : ℤ) : ℕ → ℤ × ℤ
  | 0 => (0, -1)
  | k + 1 => (t * (coef t k).1 - (coef t k).2, (coef t k).1)

lemma pow_entry (A : SL(2, ℤ)) (k : ℕ) :
    (A ^ k) 0 0 = (coef (tr A) k).1 * A 0 0 - (coef (tr A) k).2 ∧
    (A ^ k) 0 1 = (coef (tr A) k).1 * A 0 1 ∧ (A ^ k) 1 0 = (coef (tr A) k).1 * A 1 0 ∧
    (A ^ k) 1 1 = (coef (tr A) k).1 * A 1 1 - (coef (tr A) k).2 := by
  induction k with
  | zero =>
    change (1 : ℤ) = 0 * A 0 0 - -1 ∧ (0 : ℤ) = 0 * A 0 1 ∧ (0 : ℤ) = 0 * A 1 0 ∧
      (1 : ℤ) = 0 * A 1 1 - -1
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
  | succ k ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    have hd := det_entry A
    simp only [pow_succ, mul_entry, h1, h2, h3, h4, coef]
    generalize (coef (tr A) k).1 = u
    generalize (coef (tr A) k).2 = v
    rw [tr]
    refine ⟨?_, ?_, ?_, ?_⟩
    · linear_combination -u * hd
    · ring
    · ring
    · linear_combination -u * hd

lemma coef_lt {t : ℤ} (ht : 2 ≤ |t|) (k : ℕ) :
    |(coef t (k + 1)).2| < |(coef t (k + 1)).1| := by
  induction k with
  | zero =>
    change |(0 : ℤ)| < |t * 0 - -1|
    simp
  | succ k ih =>
    change |(coef t (k + 1)).1| < |t * (coef t (k + 1)).1 - (coef t (k + 1)).2|
    generalize (coef t (k + 1)).1 = u at ih ⊢
    generalize (coef t (k + 1)).2 = v at ih ⊢
    have h1 := abs_sub_abs_le_abs_sub (t * u) v
    rw [abs_mul] at h1
    nlinarith [abs_nonneg u]

/-- An element of finite order is `±1`, or its trace is `0` or `±1`. -/
lemma abs_tr_lt {A : SL(2, ℤ)} (h : IsOfFinOrder A) : |tr A| < 2 ∨ A = 1 ∨ A = -1 := by
  by_contra! hA
  obtain ⟨ht, h1, h2⟩ := hA
  obtain ⟨n, hn, hAn⟩ := isOfFinOrder_iff_pow_eq_one.1 h
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hu : (coef (tr A) (k + 1)).1 ≠ 0 := fun h => by
    have := coef_lt ht k
    rw [h, abs_zero] at this
    exact (abs_nonneg _).not_gt this
  obtain ⟨e1, e2, e3, e4⟩ := pow_entry A (k + 1)
  rw [hAn] at e1 e2 e3 e4
  change (1 : ℤ) = _ at e1
  change (0 : ℤ) = _ at e2 e3
  change (1 : ℤ) = _ at e4
  have hb := (mul_eq_zero.1 e2.symm).resolve_left hu
  have hc := (mul_eq_zero.1 e3.symm).resolve_left hu
  have had : A 0 0 = A 1 1 := mul_left_cancel₀ hu (by linarith)
  have hd := det_entry A
  rw [hb, zero_mul, sub_zero, had] at hd
  rcases mul_self_eq_one_iff.1 hd with h | h
  · refine h1 ?_
    ext i j
    fin_cases i <;> fin_cases j
    · exact had.trans h
    · exact hb
    · exact hc
    · exact h
  · refine h2 ?_
    ext i j
    fin_cases i <;> fin_cases j
    · exact had.trans h
    · exact hb
    · exact hc
    · exact h

/-! ## The reduction -/

lemma exists_round (x : ℤ) {c : ℤ} (hc : c ≠ 0) : ∃ m : ℤ, |x + 2 * m * c| ≤ |c| := by
  have h0 : 0 < 2 * |c| := by have := abs_pos.2 hc; linarith
  have h1 := Int.emod_nonneg (x + |c|) h0.ne'
  have h2 := Int.emod_lt_of_pos (x + |c|) h0
  have h3 := Int.emod_add_mul_ediv (x + |c|) (2 * |c|)
  generalize (x + |c|) / (2 * |c|) = q at h3
  generalize (x + |c|) % (2 * |c|) = r at h1 h2 h3
  rcases abs_choice c with h | h
  · refine ⟨-q, ?_⟩
    rw [h] at h2 h3 ⊢
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · refine ⟨q, ?_⟩
    rw [h] at h2 h3 ⊢
    exact abs_le.2 ⟨by linarith, by linarith⟩

lemma conj_upp (A : SL(2, ℤ)) (m : ℤ) :
    let B := upp (.ofAdd m) * A * (upp (.ofAdd m))⁻¹
    B 0 0 = A 0 0 + m * A 1 0 ∧ B 1 0 = A 1 0 ∧ B 1 1 = A 1 1 - m * A 1 0 := by
  obtain ⟨i1, i2, i3, i4⟩ := inv_entry (upp (.ofAdd m))
  have u1 : upp (.ofAdd m) 0 0 = 1 := rfl
  have u2 : upp (.ofAdd m) 0 1 = m := rfl
  have u3 : upp (.ofAdd m) 1 0 = 0 := rfl
  have u4 : upp (.ofAdd m) 1 1 = 1 := rfl
  simp only [mul_entry, i1, i2, i3, i4, u1, u2, u3, u4]
  refine ⟨?_, ?_, ?_⟩ <;> ring

/-- A matrix with `|tr| < 2` is conjugate to one with lower left entry `±1` and `|a − d| ≤ 1`. -/
lemma exists_reduced (n : ℕ) : ∀ A : SL(2, ℤ), (A 1 0).natAbs ≤ n → |tr A| < 2 →
    ∃ B, IsConj A B ∧ |B 1 0| = 1 ∧ |B 0 0 - B 1 1| ≤ 1 := by
  induction n with
  | zero =>
    intro A hA ht
    exfalso
    have h1 : A 1 0 = 0 := by omega
    have hd := det_entry A
    rw [h1, mul_zero, sub_zero] at hd
    rw [tr] at ht
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.1 hd with ⟨h2, h3⟩ | ⟨h2, h3⟩ <;>
      rw [h2, h3] at ht <;> exact absurd ht (by decide)
  | succ n ih =>
    intro A hA ht
    have hc : A 1 0 ≠ 0 := by
      intro h1
      obtain ⟨B, hB, h2, -⟩ := ih A (by rw [h1]; simp) ht
      have hd := det_entry A
      rw [h1, mul_zero, sub_zero] at hd
      rw [tr] at ht
      rcases Int.mul_eq_one_iff_eq_one_or_neg_one.1 hd with ⟨h2, h3⟩ | ⟨h2, h3⟩ <;>
        rw [h2, h3] at ht <;> exact absurd ht (by decide)
    obtain ⟨m, hm⟩ := exists_round (A 0 0 - A 1 1) hc
    obtain ⟨h1, h2, h3⟩ := conj_upp A m
    set B := upp (.ofAdd m) * A * (upp (.ofAdd m))⁻¹ with hB
    have hAB : IsConj A B := isConj_iff.2 ⟨_, rfl⟩
    have hBd : B 0 0 - B 1 1 = A 0 0 - A 1 1 + 2 * m * A 1 0 := by rw [h1, h3]; ring
    have htB : tr B = tr A := tr_conj _ _
    rw [← hBd, ← h2] at hm
    rcases Nat.lt_or_ge 1 (A 1 0).natAbs with h4 | h4
    · -- conjugation by `S` makes the entry smaller
      have hd := det_entry B
      have hc2 : 2 ≤ |B 1 0| := by rw [h2, Int.abs_eq_natAbs]; omega
      have ht2 : tr B * tr B ≤ 1 := by
        rw [htB]
        have := abs_lt.1 ht
        nlinarith
      have hm2 : (B 0 0 - B 1 1) * (B 0 0 - B 1 1) ≤ |B 1 0| * |B 1 0| := by
        rw [← abs_mul_abs_self (B 0 0 - B 1 1)]
        exact mul_self_le_mul_self (abs_nonneg _) hm
      have hbc : 4 * (|B 0 1| * |B 1 0|) ≤ 4 + |B 1 0| * |B 1 0| := by
        rw [← abs_mul]
        have h5 : 4 * (B 0 1 * B 1 0) =
            tr B * tr B - 4 - (B 0 0 - B 1 1) * (B 0 0 - B 1 1) := by
          rw [tr]
          linear_combination (-4) * hd
        have h6 : B 0 1 * B 1 0 ≤ 0 := by
          nlinarith [mul_self_nonneg (B 0 0 - B 1 1)]
        rw [abs_of_nonpos h6]
        nlinarith [mul_self_nonneg (tr B)]
      have hlt : |B 0 1| < |B 1 0| := by
        by_contra! h5
        nlinarith
      have e : (S * B * S⁻¹) 1 0 = -B 0 1 := by
        obtain ⟨i1, -, i3, -⟩ := inv_entry S
        have u3 : S 1 0 = 1 := rfl
        have u4 : S 1 1 = 0 := rfl
        simp only [mul_entry, i1, i3, u3, u4]
        ring
      obtain ⟨C, hC, h7⟩ := ih (S * B * S⁻¹) (by
        rw [h2, Int.abs_eq_natAbs, Int.abs_eq_natAbs] at hlt
        rw [e, Int.natAbs_neg]
        omega)
        (by rw [tr_conj, htB]; exact ht)
      exact ⟨C, hAB.trans ((isConj_iff.2 ⟨S, rfl⟩).trans hC), h7⟩
    · have h5 : |B 1 0| = 1 := by rw [h2, Int.abs_eq_natAbs]; omega
      exact ⟨B, hAB, h5, hm.trans h5.le⟩

lemma ext_entry {A B : SL(2, ℤ)} (h1 : A 0 0 = B 0 0) (h2 : A 0 1 = B 0 1) (h3 : A 1 0 = B 1 0)
    (h4 : A 1 1 = B 1 1) : A = B := by
  ext i j
  fin_cases i <;> fin_cases j
  · exact h1
  · exact h2
  · exact h3
  · exact h4

/-- Page 513: every element of finite order of `SL(2, ℤ)` is conjugate to a power of `u₄` or of
`u₆`. -/
@[montpellier "140-2, 513"]
theorem isConj_zpow_of_isOfFinOrder {A : SL(2, ℤ)} (h : IsOfFinOrder A) :
    ∃ k : ℤ, IsConj A (sigmaZ ^ k) ∨ IsConj A (rhoZ ^ k) := by
  rcases abs_tr_lt h with ht | rfl | rfl
  · obtain ⟨B, hAB, hc, hd⟩ := exists_reduced _ A le_rfl ht
    have htB : |B 0 0 + B 1 1| < 2 := by
      obtain ⟨g, rfl⟩ := isConj_iff.1 hAB
      change |tr (g * A * g⁻¹)| < 2
      rwa [tr_conj]
    have hdet := det_entry B
    have key : ∃ k : ℤ, IsConj B (sigmaZ ^ k) ∨ IsConj B (rhoZ ^ k) := by
      have c1 : B 1 0 = 1 ∨ B 1 0 = -1 := (abs_eq one_pos.le).1 hc
      have c2 : (B 0 0 = 0 ∧ B 1 1 = 0) ∨ (B 0 0 = 1 ∧ B 1 1 = 0) ∨ (B 0 0 = 0 ∧ B 1 1 = 1) ∨
          (B 0 0 = -1 ∧ B 1 1 = 0) ∨ (B 0 0 = 0 ∧ B 1 1 = -1) := by
        rw [abs_le] at hd
        rw [abs_lt] at htB
        omega
      have c3 : B 0 1 = -B 1 0 := by
        rcases c1 with c1 | c1 <;> rcases c2 with c | c | c | c | c <;>
          rw [c1, c.1, c.2] at hdet <;> rw [c1] <;> linarith
      have fin : ∀ (C g : SL(2, ℤ)), g * B = C * g → IsConj B C := fun C g h =>
        isConj_iff.2 ⟨g, by rw [h, mul_inv_cancel_right]⟩
      have hB : ∀ a c d : ℤ, B 0 0 = a → B 1 0 = c → B 1 1 = d → ∀ C : SL(2, ℤ),
          C 0 0 = a → C 0 1 = -c → C 1 0 = c → C 1 1 = d → B = C := by
        intro a c d h1 h2 h3 C g1 g2 g3 g4
        exact ext_entry (h1.trans g1.symm) (c3.trans (h2 ▸ g2.symm)) (h2.trans g3.symm)
          (h3.trans g4.symm)
      rcases c1 with c1 | c1 <;> rcases c2 with c | c | c | c | c
      · exact ⟨-1, .inl (hB _ _ _ c.1 c1 c.2 (sigmaZ ^ (-1 : ℤ)) (by decide) (by decide)
          (by decide) (by decide) ▸ IsConj.refl _)⟩
      · exact ⟨1, .inr (hB _ _ _ c.1 c1 c.2 (rhoZ ^ (1 : ℤ)) (by decide) (by decide)
          (by decide) (by decide) ▸ IsConj.refl _)⟩
      · refine ⟨1, .inr (fin _ T ?_)⟩
        rw [hB _ _ _ c.1 c1 c.2 (T⁻¹ * rhoZ * T) (by decide) (by decide) (by decide) (by decide)]
        group
      · refine ⟨2, .inr (fin _ T ?_)⟩
        rw [hB _ _ _ c.1 c1 c.2 (T⁻¹ * rhoZ ^ 2 * T) (by decide) (by decide) (by decide)
          (by decide)]
        group
      · exact ⟨2, .inr (hB _ _ _ c.1 c1 c.2 (rhoZ ^ (2 : ℤ)) (by decide) (by decide)
          (by decide) (by decide) ▸ IsConj.refl _)⟩
      · exact ⟨1, .inl (hB _ _ _ c.1 c1 c.2 (sigmaZ ^ (1 : ℤ)) (by decide) (by decide)
          (by decide) (by decide) ▸ IsConj.refl _)⟩
      · refine ⟨-1, .inr (fin _ T ?_)⟩
        rw [hB _ _ _ c.1 c1 c.2 (T⁻¹ * rhoZ⁻¹ * T) (by decide) (by decide) (by decide)
          (by decide)]
        group
      · exact ⟨-1, .inr (hB _ _ _ c.1 c1 c.2 (rhoZ ^ (-1 : ℤ)) (by decide) (by decide)
          (by decide) (by decide) ▸ IsConj.refl _)⟩
      · exact ⟨-2, .inr (hB _ _ _ c.1 c1 c.2 (rhoZ ^ (-2 : ℤ)) (by decide) (by decide)
          (by decide) (by decide) ▸ IsConj.refl _)⟩
      · refine ⟨-2, .inr (fin _ T ?_)⟩
        rw [hB _ _ _ c.1 c1 c.2 (T⁻¹ * (rhoZ ^ 2)⁻¹ * T) (by decide) (by decide) (by decide)
          (by decide)]
        group
    obtain ⟨k, hk⟩ := key
    exact ⟨k, hk.imp hAB.trans hAB.trans⟩
  · exact ⟨0, .inl (by rw [zpow_zero])⟩
  · exact ⟨2, .inl (by rw [show sigmaZ ^ (2 : ℤ) = sigmaZ ^ 2 from rfl, sigmaZ_sq])⟩

lemma orderOf_eq_of_isConj {G : Type*} [Group G] {x y : G} (h : IsConj x y) :
    orderOf x = orderOf y := by
  obtain ⟨g, rfl⟩ := isConj_iff.1 h
  exact (MulEquiv.orderOf_eq (MulAut.conj g) x).symm

lemma zpow_mod {G : Type*} [Group G] {x : G} {n : ℕ} (h : orderOf x = n) (k : ℤ) :
    x ^ k = x ^ (k % n) := by
  rw [← h, zpow_mod_orderOf]

/-- Page 513: the elements of order 4 of `SL(2, ℤ)` are conjugate to `u₄` or to its inverse. -/
@[montpellier "140-2, 513"]
theorem isConj_of_orderOf_eq_four {A : SL(2, ℤ)} (h : orderOf A = 4) :
    IsConj A sigmaZ ∨ IsConj A sigmaZ⁻¹ := by
  obtain ⟨h4, h6⟩ := orderOf_u4_u6
  obtain ⟨k, hk | hk⟩ := isConj_zpow_of_isOfFinOrder (A := A)
    (orderOf_pos_iff.1 (by rw [h]; norm_num))
  · have ho := orderOf_eq_of_isConj hk
    have h1 : (sigmaZ ^ k) ^ 2 ≠ 1 := fun h2 => by
      have := orderOf_dvd_of_pow_eq_one h2
      rw [← ho, h] at this
      exact absurd this (by decide)
    have h3 : k % (4 : ℕ) = 1 ∨ k % (4 : ℕ) = 3 := by
      by_contra! h5
      apply h1
      obtain ⟨m, hm⟩ : (2 : ℤ) ∣ k := by omega
      rw [← zpow_natCast, ← zpow_mul, hm,
        show 2 * m * ((2 : ℕ) : ℤ) = (4 : ℕ) * m by push_cast; ring,
        zpow_mul, zpow_natCast, ← h4, pow_orderOf_eq_one, one_zpow]
    rw [zpow_mod h4] at hk
    rcases h3 with h3 | h3 <;> rw [h3] at hk
    · exact .inl (by rwa [zpow_one] at hk)
    · exact .inr (by rwa [show sigmaZ ^ (3 : ℤ) = sigmaZ⁻¹ by decide] at hk)
  · exfalso
    have ho := orderOf_eq_of_isConj hk
    have h1 : orderOf (rhoZ ^ k) ∣ 6 := orderOf_dvd_of_pow_eq_one (by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ← h6, pow_orderOf_eq_one,
        one_zpow])
    rw [← ho, h] at h1
    exact absurd h1 (by decide)

/-- Page 513: the elements of order 6 of `SL(2, ℤ)` are conjugate to `u₆` or to its inverse. -/
@[montpellier "140-2, 513"]
theorem isConj_of_orderOf_eq_six {A : SL(2, ℤ)} (h : orderOf A = 6) :
    IsConj A rhoZ ∨ IsConj A rhoZ⁻¹ := by
  obtain ⟨h4, h6⟩ := orderOf_u4_u6
  obtain ⟨k, hk | hk⟩ := isConj_zpow_of_isOfFinOrder (A := A)
    (orderOf_pos_iff.1 (by rw [h]; norm_num))
  · exfalso
    have ho := orderOf_eq_of_isConj hk
    have h1 : orderOf (sigmaZ ^ k) ∣ 4 := orderOf_dvd_of_pow_eq_one (by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ← h4, pow_orderOf_eq_one,
        one_zpow])
    rw [← ho, h] at h1
    exact absurd h1 (by decide)
  · have ho := orderOf_eq_of_isConj hk
    rw [zpow_mod h6] at hk ho
    have key : ∀ m : Fin 6, (rhoZ ^ (m : ℕ)) ^ 2 = 1 ∨ (rhoZ ^ (m : ℕ)) ^ 3 = 1 ∨
        rhoZ ^ (m : ℕ) = rhoZ ∨ rhoZ ^ (m : ℕ) = rhoZ⁻¹ := by decide
    obtain ⟨m, hm⟩ : ∃ m : Fin 6, k % (6 : ℕ) = (m : ℕ) :=
      ⟨⟨(k % (6 : ℕ)).toNat, by omega⟩, by simp only; omega⟩
    rw [hm, zpow_natCast] at hk ho
    rw [h] at ho
    rcases key m with h1 | h1 | h1 | h1
    · have := orderOf_dvd_of_pow_eq_one h1
      rw [← ho] at this
      exact absurd this (by decide)
    · have := orderOf_dvd_of_pow_eq_one h1
      rw [← ho] at this
      exact absurd this (by decide)
    · exact .inl (h1 ▸ hk)
    · exact .inr (h1 ▸ hk)

end Grothendieck.Folder140_2FiniteOrder
