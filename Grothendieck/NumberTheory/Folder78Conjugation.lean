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
# Folder 78, page 128: `B_n = A_n^σ`

Page 128 of folder 78 (transcription `transcripts/78/batch-07.fr.tex`, reading
`transcripts/78/78.modern.tex`) writes `A_n = ℤ[T]/Φ_n(T) = B_n ⊕ B_n ξ_n` over
`B_n = ℤ[U]/Ψ_n(U)` (`n ≠ 1, 2`) and concludes `B_n = A_n^σ`, `σ` the involution `ξ_n ↦ ξ_n⁻¹`.
The decomposition is `Folder78Cyclotomic.exists_eq_iota_add`, `eq_zero_of_iota_add`; this file
defines `σ` on `A_n` and proves the last claim. Page numbers are those of the archive (our
transcription).

## Main results

* `sigmaA`: the ring endomorphism `ξ_n ↦ ξ_n^{n−1} = ξ_n⁻¹` of `A_n`; `toC_sigmaA`: it is complex
  conjugation under `A_n ⊂ ℂ`; `sigmaA_sigmaA`: it is an involution.
* `sigmaA_iota`: `σ` fixes `B_n` (`σ(α_n) = α_n`).
* `page128_fixed`: for `n ≥ 3`, the fixed points of `σ` in `A_n` are exactly the image of `B_n`.

## References

* A. Grothendieck, folder 78 (Montpellier), p. 128.
-/

@[expose] public section

namespace Grothendieck.Folder78Conjugation

open Polynomial Grothendieck.Folder78Cyclotomic Grothendieck.Folder85Factorisation

theorem zetaC_pow_pred {n : ℕ} (hn : 0 < n) : zetaC n ^ (n - 1) = (zetaC n)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← pow_succ, Nat.sub_add_cancel hn, (zetaC_prim hn).pow_eq_one]

theorem conj_zetaC (n : ℕ) : (starRingEnd ℂ) (zetaC n) = (zetaC n)⁻¹ := by
  rw [zetaC, ← Complex.exp_conj, ← Complex.exp_neg, map_mul, Complex.conj_ofReal,
    Complex.conj_I, mul_neg]

theorem ringHom_aeval {A B : Type*} [CommRing A] [CommRing B] (g : A →+* B) (x : A)
    (f : ℤ[X]) : g (aeval x f) = aeval (g x) f :=
  (aeval_algHom_apply g.toIntAlgHom x f).symm

theorem toC_mk {n : ℕ} (hn : 0 < n) (f : ℤ[X]) :
    toC hn (AdjoinRoot.mk _ f) = aeval (zetaC n) f := by
  rw [← AdjoinRoot.aeval_eq, ← toC_root hn]
  exact ringHom_aeval (toC hn) _ f

theorem aeval_root_pred_cyclotomic {n : ℕ} (hn : 0 < n) :
    aeval (AdjoinRoot.root (cyclotomic n ℤ) ^ (n - 1)) (cyclotomic n ℤ) = 0 := by
  apply toC_injective hn
  refine (ringHom_aeval (toC hn) _ _).trans ?_
  rw [map_zero, map_pow, toC_root, aeval_def, eval₂_eq_eval_map, map_cyclotomic]
  have hc : Nat.Coprime (n - 1) n := by
    have := Nat.coprime_self_add_right.2 (Nat.coprime_one_right (n - 1))
    rwa [Nat.sub_add_cancel hn] at this
  exact ((zetaC_prim hn).pow_of_coprime _ hc).isRoot_cyclotomic hn

/-- The involution `σ : ξ_n ↦ ξ_n⁻¹ = ξ_n^{n−1}` of `A_n = ℤ[T]/Φ_n(T)`. -/
noncomputable def sigmaA {n : ℕ} (hn : 0 < n) : An n →+* An n :=
  AdjoinRoot.lift (Int.castRingHom _) (AdjoinRoot.root _ ^ (n - 1)) (by
    rw [← algebraMap_int_eq, ← aeval_def]; exact aeval_root_pred_cyclotomic hn)

theorem sigmaA_mk {n : ℕ} (hn : 0 < n) (f : ℤ[X]) :
    sigmaA hn (AdjoinRoot.mk _ f) = aeval (AdjoinRoot.root (cyclotomic n ℤ) ^ (n - 1)) f := by
  rw [sigmaA, AdjoinRoot.lift_mk, aeval_def]
  congr 1

/-- Under `A_n ⊂ ℂ`, `ξ_n ↦ e^{2iπ/n}`, `σ` is complex conjugation. -/
theorem toC_sigmaA {n : ℕ} (hn : 0 < n) (a : An n) :
    toC hn (sigmaA hn a) = (starRingEnd ℂ) (toC hn a) := by
  induction a using AdjoinRoot.induction_on with
  | ih f =>
    rw [sigmaA_mk, toC_mk]
    refine (ringHom_aeval (toC hn) _ _).trans ?_
    rw [ringHom_aeval (starRingEnd ℂ), map_pow, toC_root, zetaC_pow_pred hn, conj_zetaC]

/-- `σ` is an involution. -/
theorem sigmaA_sigmaA {n : ℕ} (hn : 0 < n) (a : An n) : sigmaA hn (sigmaA hn a) = a := by
  apply toC_injective hn
  rw [toC_sigmaA, toC_sigmaA, Complex.conj_conj]

theorem toC_iota_real {n : ℕ} (hn : 0 < n) (b : Bn n) :
    (starRingEnd ℂ) (toC hn (iota n b)) = toC hn (iota n b) := by
  induction b using AdjoinRoot.induction_on with
  | ih f =>
    rw [iota_mk, toC_aeval, Complex.conj_ofReal]

/-- `σ` fixes `B_n`. -/
theorem sigmaA_iota {n : ℕ} (hn : 0 < n) (b : Bn n) : sigmaA hn (iota n b) = iota n b := by
  apply toC_injective hn
  rw [toC_sigmaA, toC_iota_real]

/-- **Page 128.** `B_n = A_n^σ` (`n ≠ 1, 2`): the elements of `A_n` fixed by `σ : ξ_n ↦ ξ_n⁻¹`
are exactly those of `B_n` (embedded by `iota`, injective by `iota_injective`). -/
@[montpellier "78, 128"]
theorem page128_fixed {n : ℕ} (hn : 3 ≤ n) (a : An n) :
    sigmaA (by omega) a = a ↔ ∃ b : Bn n, iota n b = a := by
  have hn0 : 0 < n := by omega
  constructor
  · intro ha
    obtain ⟨b, c, rfl⟩ := exists_eq_iota_add hn0 a
    refine ⟨b, ?_⟩
    have hz : toC hn0 (AdjoinRoot.root (cyclotomic n ℤ)) - (starRingEnd ℂ)
        (toC hn0 (AdjoinRoot.root (cyclotomic n ℤ))) ≠ 0 := by
      rw [toC_root, sub_ne_zero]
      intro h
      have him := congrArg Complex.im h
      rw [Complex.conj_im, eq_neg_iff_add_eq_zero, ← two_mul, mul_eq_zero] at him
      rcases him with h2 | h2
      · norm_num at h2
      rw [zetaC, Complex.exp_ofReal_mul_I_im] at h2
      have hsin : 0 < Real.sin (2 * Real.pi / n) := by
        apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
        rw [div_lt_iff₀ (by positivity)]
        have : (3 : ℝ) ≤ n := by exact_mod_cast hn
        nlinarith [Real.pi_pos]
      exact hsin.ne' h2
    have h := congrArg (toC hn0) ha
    rw [toC_sigmaA, map_add, map_mul, map_add, map_mul, toC_iota_real, toC_iota_real] at h
    have hc : toC hn0 (iota n c) = 0 := by
      have : (toC hn0 (AdjoinRoot.root (cyclotomic n ℤ)) - (starRingEnd ℂ)
          (toC hn0 (AdjoinRoot.root (cyclotomic n ℤ)))) * toC hn0 (iota n c) = 0 := by
        linear_combination -h
      exact (mul_eq_zero.1 this).resolve_left hz
    have hc0 : c = 0 := iota_injective hn (toC_injective hn0 (by rw [hc, map_zero, map_zero]))
    rw [hc0, map_zero, mul_zero, add_zero]
  · rintro ⟨b, rfl⟩
    exact sigmaA_iota hn0 b

end Grothendieck.Folder78Conjugation
