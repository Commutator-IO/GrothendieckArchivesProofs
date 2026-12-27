/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import Grothendieck.NumberTheory.Folder78Normality
public import Grothendieck.NumberTheory.Folder78Reductions
import Grothendieck.Attr

/-!
# Folder 78, pages 126–127: `(α − 2)^{φ'} = p ε'` in `B_{p^r}`

Pages 126–127 of folder 78 (transcription `transcripts/78/batch-07.fr.tex`, reading
`transcripts/78/78.modern.tex`): for `p^r ≠ 2` and `φ' = φ(p^r)/2`, in
`B_{p^r} = ℤ[U]/Ψ_{p^r}(U)`,
`(α − 2)^{φ'} = p ε'` with `ε'` a unit, and `N(α − 2) = ±Ψ_{p^r}(2) = ±Φ_{p^r}(1) = ±p`.
Page numbers are those of the archive (our transcription).

The proof goes through `A_n = ℤ[T]/Φ_n(T)`, `n = p^r`: there `Φ_n(1) = p = ∏ (1 − η)` over the
primitive `n`-th roots of unity `η`, each `1 − η` associated to `ξ − 1`, so `p` is associated to
`(ξ − 1)^{φ(n)}`; and `α − 2 = ξ⁻¹(ξ − 1)²`. The unit so obtained is fixed by `σ : ξ ↦ ξ⁻¹`,
hence lies in `B_n = A_n^σ` (`Folder78Conjugation.page128_fixed`).

## Main results

* `assoc_root_sub_one_pow`: in `A_{p^r}`, `(ξ − 1)^{φ(p^r)}` is associated to `p`.
* `alphaA_sub_two`: `α − 2 = ξ⁻¹(ξ − 1)²` in `A_n`.
* `page126`: in `B_{p^r}`, `(α − 2)^{φ'} = p ε'` with `ε'` a unit, and `|N(α − 2)| = p`.
* `page127`: `Ψ_{p^r}(2) = Φ_{p^r}(1) = p`.

## References

* A. Grothendieck, folder 78 (Montpellier), pp. 126–128.
-/

@[expose] public section

namespace Grothendieck.Folder78Ramification

open Polynomial Grothendieck.Folder78Cyclotomic Grothendieck.Folder78Conjugation
  Grothendieck.Folder85Factorisation

theorem isPrimitiveRoot_root {n : ℕ} (hn : 0 < n) :
    IsPrimitiveRoot (AdjoinRoot.root (cyclotomic n ℤ) : An n) n :=
  IsPrimitiveRoot.of_map_of_injective (f := toC hn) (by rw [toC_root]; exact zetaC_prim hn)
    (toC_injective hn)

/-- `α − 2 = ξ⁻¹(ξ − 1)²` in `A_n`, with `ξ⁻¹ = ξ^{n−1}`. -/
theorem alphaA_sub_two {n : ℕ} (hn : 0 < n) :
    alphaA n - 2 = AdjoinRoot.root (cyclotomic n ℤ) ^ (n - 1) *
      (AdjoinRoot.root (cyclotomic n ℤ) - 1) ^ 2 := by
  have h : AdjoinRoot.root (cyclotomic n ℤ) ^ (n - 1) * AdjoinRoot.root (cyclotomic n ℤ) = 1 := by
    rw [← pow_succ, Nat.sub_add_cancel hn, root_pow_n]
  rw [alphaA]
  linear_combination (2 - AdjoinRoot.root (cyclotomic n ℤ)) * h

variable {p : ℕ} [hp : Fact p.Prime]

/-- In `A_{p^r}`, `(ξ − 1)^{φ(p^r)}` is associated to `p` (`p = Φ_{p^r}(1) = ∏ (1 − η)`). -/
theorem assoc_root_sub_one_pow {n : ℕ} (r : ℕ) (hnr : n = p ^ (r + 1)) :
    Associated ((AdjoinRoot.root (cyclotomic n ℤ) - 1 : An n) ^ n.totient) (p : An n) := by
  subst hnr
  have hn : 0 < p ^ (r + 1) := pow_pos hp.out.pos _
  have : NeZero (p ^ (r + 1)) := ⟨hn.ne'⟩
  have := Folder78Normality.An_isDomain hn
  have hξ := isPrimitiveRoot_root hn
  have h1 : eval 1 (cyclotomic (p ^ (r + 1)) (An (p ^ (r + 1)))) = p :=
    eval_one_cyclotomic_prime_pow r
  rw [cyclotomic_eq_prod_X_sub_primitiveRoots hξ, eval_prod] at h1
  simp only [eval_sub, eval_X, eval_C] at h1
  rw [← h1, ← hξ.card_primitiveRoots, ← Finset.prod_const]
  refine Associated.prod _ _ _ fun η hη => ?_
  obtain ⟨i, -, hi, rfl⟩ := hξ.isPrimitiveRoot_iff.1 (isPrimitiveRoot_of_mem_primitiveRoots hη)
  simpa only [neg_sub] using (hξ.associated_sub_one_pow_sub_one_of_coprime hi).neg_right

/-- **Page 127.** `Ψ_{p^r}(2) = Φ_{p^r}(1) = p` (`p^r ≠ 2`). -/
@[montpellier "78, 127"]
theorem page127 (r : ℕ) (h3 : 3 ≤ p ^ (r + 1)) :
    (Psi (p ^ (r + 1))).eval 2 = p ∧ eval 1 (cyclotomic (p ^ (r + 1)) ℤ) = p := by
  refine ⟨?_, eval_one_cyclotomic_prime_pow r⟩
  have h := Folder78Reductions.aeval_Psi (L := ℚ) h3 one_ne_zero
  rw [one_pow, one_mul, inv_one, eval_one_cyclotomic_prime_pow r,
    show (1 : ℚ) + 1 = algebraMap ℤ ℚ 2 by norm_num, aeval_algebraMap_apply, coe_aeval_eq_eval]
    at h
  rw [eq_intCast] at h
  exact_mod_cast h

/-- **Pages 126–127.** For `p^r ≠ 2` and `φ' = φ(p^r)/2 = deg Ψ_{p^r}`, in
`B_{p^r} = ℤ[U]/Ψ_{p^r}(U)`: `(α − 2)^{φ'} = p ε'` with `ε'` a unit, and the norm of `α − 2`
is `±p`. -/
@[montpellier "78, 126"]
theorem page126 (r : ℕ) (h3 : 3 ≤ p ^ (r + 1)) :
    (∃ ε : Bn (p ^ (r + 1)), IsUnit ε ∧
      (AdjoinRoot.root (Psi (p ^ (r + 1))) - 2) ^ (Psi (p ^ (r + 1))).natDegree = p * ε) ∧
    (Algebra.norm ℤ (AdjoinRoot.root (Psi (p ^ (r + 1))) - 2 : Bn (p ^ (r + 1)))).natAbs =
      p := by
  generalize hnr : p ^ (r + 1) = n at h3 ⊢
  have hn : 0 < n := by omega
  obtain ⟨d, hd_def⟩ : ∃ d, (Psi n).natDegree = d := ⟨_, rfl⟩
  rw [hd_def]
  have hd : 2 * d = n.totient := hd_def ▸ two_mul_natDegree_Psi h3
  have := Folder78Normality.An_isDomain hn
  -- `(α − 2)^d = p u` in `A_n`
  obtain ⟨w, hw⟩ := assoc_root_sub_one_pow (p := p) r hnr.symm
  have hξu : IsUnit (AdjoinRoot.root (cyclotomic n ℤ) ^ (n - 1) : An n) :=
    IsUnit.of_mul_eq_one (AdjoinRoot.root (cyclotomic n ℤ)) (by
      rw [← pow_succ, Nat.sub_add_cancel hn, root_pow_n])
  obtain ⟨v, hv⟩ := hξu
  set u : (An n)ˣ := v ^ d * w⁻¹
  have hA : (alphaA n - 2) ^ d = p * u := by
    rw [alphaA_sub_two hn, mul_pow, ← pow_mul (AdjoinRoot.root (cyclotomic n ℤ) - 1) 2 d, hd,
      ← hv, ← hw]
    simp only [u, Units.val_mul, Units.val_pow_eq_pow_val]
    linear_combination (-((v : An n) ^ d * (AdjoinRoot.root (cyclotomic n ℤ) - 1) ^ n.totient))
      * Units.mul_inv w
  -- transfer to `B_n`
  have hσ0 : (0 : ℕ) < n := hn
  have hp0 : (p : An n) ≠ 0 := fun h => by
    have := congrArg (toC hn) h
    rw [map_natCast, map_zero, Nat.cast_eq_zero] at this
    exact hp.out.ne_zero this
  set x := (AdjoinRoot.root (Psi n) - 2 : Bn n)
  have hix : iota n x = alphaA n - 2 := by
    rw [map_sub, iota_root, map_ofNat]
  have hiy : iota n (x ^ d) = p * u := by rw [map_pow, hix, hA]
  have hσu : sigmaA hσ0 u = u := by
    have h1 := sigmaA_iota hσ0 (x ^ d)
    rw [hiy, map_mul, map_natCast] at h1
    exact mul_left_cancel₀ hp0 h1
  have hσu' : sigmaA hσ0 ↑u⁻¹ = ↑u⁻¹ := by
    have hmul : (u : An n) * sigmaA hσ0 ↑u⁻¹ = 1 := by
      rw [← hσu, ← map_mul, Units.mul_inv, map_one]
    rw [← Units.inv_mul_cancel_left u (sigmaA hσ0 ↑u⁻¹), hmul, mul_one]
  obtain ⟨e, he⟩ := (page128_fixed h3 _).1 hσu
  obtain ⟨e', he'⟩ := (page128_fixed h3 _).1 hσu'
  have hee : e * e' = 1 := iota_injective h3 (by rw [map_mul, he, he', Units.mul_inv, map_one])
  have hy : x ^ d = p * e := iota_injective h3 (by rw [hiy, map_mul, map_natCast, he])
  refine ⟨⟨e, IsUnit.of_mul_eq_one e' hee, hy⟩, ?_⟩
  -- the norm
  have hmon : (Psi n).Monic := minpoly.monic (isIntegral_cosA hn)
  have : Module.Free ℤ (Bn n) := hmon.free_adjoinRoot
  have : Module.Finite ℤ (Bn n) := hmon.finite_adjoinRoot
  have hfin : Module.finrank ℤ (Bn n) = d :=
    (AdjoinRoot.powerBasis' hmon).finrank.trans hd_def
  have hN := congrArg (Algebra.norm ℤ) hy
  rw [map_pow, map_mul, show (p : Bn n) = algebraMap ℤ (Bn n) p from (map_natCast _ p).symm,
    Algebra.norm_algebraMap, hfin] at hN
  have hNe : (Algebra.norm ℤ e).natAbs = 1 :=
    Int.isUnit_iff_natAbs_eq.1 ((IsUnit.of_mul_eq_one e' hee).map _)
  have h' := congrArg Int.natAbs hN
  rw [Int.natAbs_pow, Int.natAbs_mul, hNe, mul_one, Int.natAbs_pow, Int.natAbs_natCast] at h'
  have hd0 : d ≠ 0 := by
    intro h0
    have := Nat.totient_pos.2 hn
    omega
  exact Nat.pow_left_injective hd0 h'

end Grothendieck.Folder78Ramification
