/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import Grothendieck.NumberTheory.Folder78Reductions
public import Grothendieck.NumberTheory.Folder78Normal
public import Grothendieck.NumberTheory.Folder78Complex
import Grothendieck.Attr

/-!
# Folder 78, pages 64–65 and 114: the order of `u_α`, `Ψ_n`, and the pairs `{ζ, ζ⁻¹}`

Page 114 of folder 78 (transcription `transcripts/78/batch-06.fr.tex`, reading
`transcripts/78/78.modern.tex`): a realisation `α = ξ + ξ⁻¹` factors into a faithful realisation
of `Π_n` (`u_α` of exact order `n`) iff `Φ_n(ξ) = 0` iff `Ψ_n(α) = 0`, for `p ∤ n`, `n ≥ 3`.
Pages 64–65, Proposition b): the classes of regular `n`-gons over an algebraically closed field
of characteristic `p ∤ n` correspond to the pairs `{ζ, ζ⁻¹}` of primitive `n`-th roots of unity,
and to the `α` both of whose roots `ζ, ζ⁻¹` of `ζ² − αζ + 1` are primitive. The classes of
realisations correspond to the `α` by the Proposition of page 83
(`Folder78Realisations.iso_iff`); this file gives the rest. Page numbers are those of the archive
(our transcription).

The proofs stay in the Grothendieck tree: the order of `u_α` is read off its normal form
`diag(ζ, ζ⁻¹)` (`Folder78Normal.page62`), and the cases `α = ±2` are excluded by the vertices of
`u_{±2}` (`Folder78Polygons.parabola_vertex`, `Folder78.strip_vertex`), which force `n = 0` in
`k`.

## Main results

* `u_pow_eq_one_iff`, `orderOf_u_eq`: for `ζ ≠ 0`, `ζ² ≠ 1`, `u_{ζ+ζ⁻¹}^N = id ⟺ ζ^N = 1`, so
  `u_{ζ+ζ⁻¹}` and `ζ` have the same order.
* `page114`: for `ξ ≠ 0`, `n ≥ 3` invertible in `k`: `u_{ξ+ξ⁻¹}` has exact order `n` iff `ξ` is a
  primitive `n`-th root of unity iff `Φ_n(ξ) = 0` iff `Ψ_n(ξ + ξ⁻¹) = 0`.
* `page114_alpha`: over an algebraically closed field, `u_α` has order `n` iff `Ψ_n(α) = 0`.
* `page65_b`, `pairEquiv`: the `α` with `Ψ_n(α) = 0` are exactly the `ζ + ζ⁻¹`, `ζ` primitive (and
  then so is `ζ⁻¹`), and `ζ ↦ ζ + ζ⁻¹` is a bijection from the pairs `{ζ, ζ⁻¹}` onto them.

## References

* A. Grothendieck, folder 78 (Montpellier), pp. 64–65, 83, 114.
-/

@[expose] public section

namespace Grothendieck.Folder78Orders

open Polynomial Grothendieck.Folder78 Grothendieck.Folder85Factorisation

variable {K : Type*} [Field K]

/-- For `ζ ≠ 0` and `ζ² ≠ 1`: `u_{ζ+ζ⁻¹}^N = id` iff `ζ^N = 1` (from the normal form). -/
theorem u_pow_eq_one_iff {ζ : K} (hζ : ζ ≠ 0) (h2 : ζ ^ 2 ≠ 1) (N : ℕ) :
    u (ζ + ζ⁻¹) ^ N = 1 ↔ ζ ^ N = 1 := by
  obtain ⟨e, hu, -, -, -⟩ := Folder78Normal.page62 hζ h2
  have hN : ∀ q, e ((u (ζ + ζ⁻¹) ^ N) q) = (ζ ^ N * (e q).1, ζ⁻¹ ^ N * (e q).2) := by
    intro q
    induction N with
    | zero => simp only [pow_zero, Equiv.Perm.one_apply, one_mul]
    | succ N ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, hu, ih, pow_succ', pow_succ', mul_assoc, mul_assoc]
  constructor
  · intro h
    have := hN (e.symm (1, 1))
    rw [h, Equiv.Perm.one_apply, AffineEquiv.apply_symm_apply] at this
    have h1 := congrArg Prod.fst this
    simp only [mul_one] at h1
    exact h1.symm
  · intro h
    refine Equiv.ext fun q => e.injective ?_
    rw [hN, Equiv.Perm.one_apply, inv_pow, h, inv_one, one_mul, one_mul]

/-- For `ζ ≠ 0` and `ζ² ≠ 1`, `u_{ζ+ζ⁻¹}` and `ζ` have the same order. -/
theorem orderOf_u_eq {ζ : K} (hζ : ζ ≠ 0) (h2 : ζ ^ 2 ≠ 1) :
    orderOf (u (ζ + ζ⁻¹)) = orderOf ζ :=
  orderOf_eq_orderOf_iff.2 (u_pow_eq_one_iff hζ h2)

/-- If `n` is invertible in `k`, `u_{±2}^n ≠ id`: its vertices `s_n`, resp. `s_{2n}`, are not
`s_0`. -/
theorem u_pow_ne_one_of_sq {ζ : K} (h2 : ζ ^ 2 = 1) {n : ℕ} (hN : (n : K) ≠ 0) :
    u (ζ + ζ⁻¹) ^ n ≠ 1 := by
  intro h
  have hs : ∀ m : ℕ, s (ζ + ζ⁻¹) ((n * m : ℕ) : ℤ) = (0, 0) := fun m => by
    rw [s, zpow_natCast, pow_mul, h, one_pow, Equiv.Perm.one_apply]
  rcases mul_self_eq_one_iff.1 (by rwa [sq] at h2) with rfl | rfl
  · have := (Folder78Polygons.parabola_vertex (k := K) ((n * 1 : ℕ) : ℤ)).1
    rw [show (1 : K) + 1⁻¹ = 2 by norm_num] at hs
    rw [hs, sub_self, Int.cast_natCast, mul_one] at this
    exact hN this.symm
  · have := (strip_vertex (k := K) (n : ℤ)).1
    rw [show (-1 : K) + (-1)⁻¹ = -2 by norm_num] at hs
    rw [show (2 : ℤ) * n = ((n * 2 : ℕ) : ℤ) by push_cast; ring, hs, Int.cast_natCast] at this
    exact hN (congrArg Prod.snd this).symm

theorem isPrimitiveRoot_iff_aeval_Psi {n : ℕ} (hn : 3 ≤ n) (hN : (n : K) ≠ 0) {ξ : K}
    (hξ : ξ ≠ 0) : IsPrimitiveRoot ξ n ↔ aeval (ξ + ξ⁻¹) (Psi n) = 0 := by
  have : NeZero (n : K) := ⟨hN⟩
  rw [← isRoot_cyclotomic_iff, IsRoot.def, ← Folder78Reductions.aeval_Psi hn hξ,
    mul_eq_zero, or_iff_right (pow_ne_zero _ hξ)]

/-- **Page 114.** For `ξ ≠ 0` and `n ≥ 3` invertible in `k` (`p ∤ n`): the realisation
`α = ξ + ξ⁻¹` is a faithful realisation of `Π_n` (`u_α` of exact order `n`) iff `ξ` is a primitive
`n`-th root of unity, iff `Φ_n(ξ) = 0`, iff `Ψ_n(α) = 0`. -/
@[montpellier "78, 114"]
theorem page114 {n : ℕ} (hn : 3 ≤ n) (hN : (n : K) ≠ 0) {ξ : K} (hξ : ξ ≠ 0) :
    (orderOf (u (ξ + ξ⁻¹)) = n ↔ IsPrimitiveRoot ξ n) ∧
      (IsPrimitiveRoot ξ n ↔ (cyclotomic n K).IsRoot ξ) ∧
      (IsPrimitiveRoot ξ n ↔ aeval (ξ + ξ⁻¹) (Psi n) = 0) := by
  have : NeZero (n : K) := ⟨hN⟩
  refine ⟨?_, isRoot_cyclotomic_iff.symm, isPrimitiveRoot_iff_aeval_Psi hn hN hξ⟩
  by_cases h2 : ξ ^ 2 = 1
  · refine ⟨fun h => absurd (h ▸ pow_orderOf_eq_one _) (u_pow_ne_one_of_sq h2 hN),
      fun h => ?_⟩
    have := Nat.le_of_dvd two_pos (h.dvd_of_pow_eq_one 2 h2)
    omega
  · rw [orderOf_u_eq hξ h2, IsPrimitiveRoot.iff_orderOf]

/-- **Page 114**, over an algebraically closed field: `u_α` has exact order `n` iff
`Ψ_n(α) = 0` (`n ≥ 3` invertible in `k`). -/
@[montpellier "78, 114"]
theorem page114_alpha [IsAlgClosed K] {n : ℕ} (hn : 3 ≤ n) (hN : (n : K) ≠ 0) (α : K) :
    orderOf (u α) = n ↔ aeval α (Psi n) = 0 := by
  obtain ⟨ξ, hξ, rfl⟩ := IsAlgClosed.exists_eq_add_inv α
  obtain ⟨h1, -, h3⟩ := page114 hn hN hξ
  exact h1.trans h3

/-- **Pages 64–65, Proposition b).** Over an algebraically closed field, `n ≥ 3` invertible:
the `α` with `Ψ_n(α) = 0` (i.e. `u_α` of order `n`, `page114_alpha`) are the `ζ + ζ⁻¹` with `ζ`
a primitive `n`-th root of unity; both roots `ζ, ζ⁻¹` of `ζ² − αζ + 1` are then primitive; and
`ζ + ζ⁻¹ = ζ' + ζ'⁻¹` iff `ζ' = ζ^{±1}`. -/
@[montpellier "78, 64–65"]
theorem page65_b [IsAlgClosed K] {n : ℕ} (hn : 3 ≤ n) (hN : (n : K) ≠ 0) :
    (∀ α : K, aeval α (Psi n) = 0 ↔ ∃ ζ, IsPrimitiveRoot ζ n ∧ α = ζ + ζ⁻¹) ∧
      (∀ α ζ : K, ζ ≠ 0 → α = ζ + ζ⁻¹ → aeval α (Psi n) = 0 →
        IsPrimitiveRoot ζ n ∧ IsPrimitiveRoot ζ⁻¹ n) ∧
      ∀ ζ ζ' : K, IsPrimitiveRoot ζ n → IsPrimitiveRoot ζ' n →
        (ζ + ζ⁻¹ = ζ' + ζ'⁻¹ ↔ ζ' = ζ ∨ ζ' = ζ⁻¹) := by
  refine ⟨fun α => ⟨fun h => ?_, ?_⟩, fun α ζ hζ hα h => ?_, fun ζ ζ' hζ hζ' => ?_⟩
  · obtain ⟨ξ, hξ, rfl⟩ := IsAlgClosed.exists_eq_add_inv α
    exact ⟨ξ, (isPrimitiveRoot_iff_aeval_Psi hn hN hξ).2 h, rfl⟩
  · rintro ⟨ζ, hζ, rfl⟩
    exact (isPrimitiveRoot_iff_aeval_Psi hn hN (hζ.ne_zero (by omega))).1 hζ
  · subst hα
    have hp := (isPrimitiveRoot_iff_aeval_Psi hn hN hζ).2 h
    exact ⟨hp, hp.inv⟩
  · exact Folder78Complex.add_inv_eq_add_inv_iff (hζ.ne_zero (by omega))
      (hζ'.ne_zero (by omega))

/-- The relation `ζ' = ζ^{±1}` on the primitive `n`-th roots of unity. -/
def pairSetoid (K : Type*) [Field K] (n : ℕ) : Setoid {ζ : K // IsPrimitiveRoot ζ n} where
  r a b := b.val = a.val ∨ b.val = a.val⁻¹
  iseqv := by
    refine ⟨fun a => Or.inl rfl, fun {a b} h => ?_, fun {a b c} h h' => ?_⟩
    · rcases h with h | h
      · exact Or.inl h.symm
      · exact Or.inr (by rw [h, inv_inv])
    · rcases h with h | h <;> rcases h' with h' | h'
      · exact Or.inl (h'.trans h)
      · exact Or.inr (by rw [h', h])
      · exact Or.inr (h'.trans h)
      · exact Or.inl (by rw [h', h, inv_inv])

/-- **Pages 64–65, Proposition b)**, as a bijection: `ζ ↦ ζ + ζ⁻¹` identifies the pairs
`{ζ, ζ⁻¹}` of primitive `n`-th roots of unity with the roots of `Ψ_n` in `k` (over an
algebraically closed field, `n ≥ 3` invertible). With `Folder78Realisations.iso_iff` (classes of
realisations ↔ `α`) and `page114_alpha` (`u_α` of order `n` ↔ `Ψ_n(α) = 0`), the classes of
regular `n`-gons correspond to the pairs `{ζ, ζ⁻¹}`. -/
noncomputable def pairEquiv [IsAlgClosed K] {n : ℕ} (hn : 3 ≤ n) (hN : (n : K) ≠ 0) :
    Quotient (pairSetoid K n) ≃ {α : K // aeval α (Psi n) = 0} :=
  Equiv.ofBijective
    (Quotient.lift (fun ζ : {ζ : K // IsPrimitiveRoot ζ n} =>
      (⟨ζ.val + ζ.val⁻¹, ((page65_b hn hN).1 _).2 ⟨ζ.val, ζ.property, rfl⟩⟩ :
        {α : K // aeval α (Psi n) = 0}))
      (fun a b h => Subtype.ext
        (((page65_b hn hN).2.2 a.val b.val a.property b.property).2 h)))
    ⟨fun x y h => by
      induction x using Quotient.inductionOn with
      | h a =>
      induction y using Quotient.inductionOn with
      | h b =>
      exact Quotient.sound (((page65_b hn hN).2.2 a.val b.val a.property b.property).1
        (congrArg Subtype.val h)),
    fun α => by
      obtain ⟨ζ, hζ, h⟩ := ((page65_b hn hN).1 α.val).1 α.property
      exact ⟨Quotient.mk _ ⟨ζ, hζ⟩, Subtype.ext h.symm⟩⟩

theorem pairEquiv_mk [IsAlgClosed K] {n : ℕ} (hn : 3 ≤ n) (hN : (n : K) ≠ 0)
    (ζ : {ζ : K // IsPrimitiveRoot ζ n}) :
    (pairEquiv hn hN (Quotient.mk _ ζ)).val = ζ.val + ζ.val⁻¹ := rfl

end Grothendieck.Folder78Orders
