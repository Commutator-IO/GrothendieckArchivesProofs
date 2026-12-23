/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.RingTheory.Nilpotent.Exp
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.Algebra.DualNumber
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Ideal.Operations
import Grothendieck.Attr

/-!
# Folder 68: exponentials in characteristic zero (pages 35, 44, 45)

Four statements of « Exponentielles (en car. 0) », folder 68, pp. 35–45.

## Main results

* (p. 35, Th. 1, 2)) for commuting nilpotent `x, y` in a `ℚ`-algebra, `x + y` is nilpotent and
  `exp(x + y) = exp x · exp y` (`page35`), from mathlib.
* (p. 45, last Corollary, a)) with `L_K(A, I)` the `K`-derivations `Θ` with `Θ(A) ⊆ I` and
  `I^{N+1} = 0`, the page asserts `Θ^{N+1} = 0` (more generally `Θ^i A ⊆ I^i`). This fails
  as the page defines `L_K(A, I)`: on the dual numbers `ℚ[ε]`, `I = (ε)`, `N = 1`, the
  derivation `Θ(a + bε) = bε` has `Θ(A) ⊆ I` and `Θ²(ε) = ε ≠ 0` (`page45_fails`). b), the
  bijection `exp : L_K(A, I) ≃ G_K(A, I)`, presupposes a).
* (p. 44, Corollary; p. 45, first Corollary) the page gives (iv) `u = exp Θ`, `Θ` a nilpotent
  derivation, as equivalent to (ii) `J` nilpotent and, when `N(A)` is nilpotent, to (v) `u` the
  identity on `A_red`. On `ℚ[ε]` the automorphism `a + bε ↦ a + 2bε` has `J² = 0`, `N(A)² = 0`
  and (v), and is not `exp Θ` for any nilpotent derivation (`page44_cor_fails`,
  `page45_cor_fails`).

## Not formalised

The rest of pp. 35–45: the logarithm and the bijection `N(A) → 1 + N(A)`, the formal groups
`Ĝ_a`, `G_a` acting on modules and the bijections of Th. 2 (functors on `K`-algebras are not set
up), the tensor products, `K`-functors in modules, the globalisation to schemes, and the
correspondence between nilpotent derivations and unipotent automorphisms of p. 44 (its
Proposition, and the Corollaries in the form (i)–(iii)).

## References

* A. Grothendieck, folder 68, pp. 35, 44, 45; modernised reading `transcripts/68/68.modern.tex`,
  section V
-/

@[expose] public section

namespace Grothendieck.Folder68Exponentials

open TrivSqZeroExt

/-- **Page 35, Th. 1, 2).** If `x, y ∈ N(𝔸)` commute, then `x + y ∈ N(𝔸)` and
`exp(x + y) = exp x · exp y`. -/
@[montpellier "68, 35"]
theorem page35 {A : Type*} [Ring A] [Algebra ℚ A] {x y : A} (h : Commute x y)
    (hx : IsNilpotent x) (hy : IsNilpotent y) :
    IsNilpotent (x + y) ∧ IsNilpotent.exp (x + y) = IsNilpotent.exp x * IsNilpotent.exp y :=
  ⟨h.isNilpotent_add hx hy, IsNilpotent.exp_add_of_commute h hx hy⟩

/-- The derivation `a + bε ↦ bε` of the dual numbers `ℚ[ε]`. -/
noncomputable def theta : Derivation ℚ (DualNumber ℚ) (DualNumber ℚ) :=
  Derivation.mk' ((inrHom ℚ ℚ).comp (sndHom ℚ ℚ)) fun a b => by
    refine TrivSqZeroExt.ext ?_ ?_
    · simp only [LinearMap.comp_apply, inrHom_apply, sndHom_apply, fst_inr, smul_eq_mul,
        fst_add, fst_mul, mul_zero, add_zero]
    · simp only [LinearMap.comp_apply, inrHom_apply, sndHom_apply, snd_inr, smul_eq_mul,
        snd_add, snd_mul, fst_inr, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op,
        mul_zero, add_zero]
      ring

theorem theta_apply (a : DualNumber ℚ) : theta a = inr (snd a) := rfl

/-- **Page 45, last Corollary, a), as the page defines `L_K(A, I)`.** On `A = ℚ[ε]`
(`K = ℚ`), the ideal `I = (ε)` has `I² = 0` (`N = 1`), the `ℚ`-derivation `Θ(a + bε) = bε`
sends `A` into `I`, and `Θ² ≠ 0`. The condition the page strikes in the margin of p. 44,
that `u` induce the identity on `gr_I(A)`, is what is missing. -/
@[montpellier "68, 45"]
theorem page45_fails : ∃ Θ : Derivation ℚ (DualNumber ℚ) (DualNumber ℚ),
    (∀ a b : DualNumber ℚ, fst a = 0 → fst b = 0 → a * b = 0) ∧ (∀ a, fst (Θ a) = 0) ∧
      Θ (Θ DualNumber.eps) ≠ 0 := by
  refine ⟨theta, fun a b ha hb => ?_, fun a => by rw [theta_apply]; exact fst_inr _ _,
    fun h => ?_⟩
  · refine TrivSqZeroExt.ext ?_ ?_
    · rw [fst_mul, ha, zero_mul, fst_zero]
    · rw [snd_mul, ha, hb, zero_smul, MulOpposite.op_zero, zero_smul, add_zero, snd_zero]
  · have := congrArg snd h
    have h1 : theta DualNumber.eps = DualNumber.eps := by rw [theta_apply]; rfl
    rw [h1, h1, DualNumber.snd_eps, snd_zero] at this
    exact one_ne_zero this

/-- In `ℚ[ε]`, two elements with zero real part have zero product. -/
theorem mul_eq_zero_of_fst {a b : DualNumber ℚ} (ha : fst a = 0) (hb : fst b = 0) :
    a * b = 0 := by
  refine TrivSqZeroExt.ext ?_ ?_
  · rw [fst_mul, ha, zero_mul, fst_zero]
  · rw [snd_mul, ha, hb, zero_smul, MulOpposite.op_zero, zero_smul, add_zero, snd_zero]

/-- A nilpotent element of `ℚ[ε]` has zero real part. -/
theorem fst_eq_zero_of_isNilpotent {a : DualNumber ℚ} (ha : IsNilpotent a) : fst a = 0 := by
  obtain ⟨n, hn⟩ := ha
  have h := congrArg fst hn
  rw [fst_pow, fst_zero] at h
  exact IsNilpotent.eq_zero ⟨n, h⟩

/-- The automorphism `a + bε ↦ a + 2bε` of `ℚ[ε]`, that is `1 + Θ` with `Θ = theta`. -/
noncomputable def twice : Module.End ℚ (DualNumber ℚ) := 1 + (theta : Module.End ℚ (DualNumber ℚ))

theorem twice_apply (a : DualNumber ℚ) : twice a = a + inr (snd a) := rfl

theorem twice_mul (a b : DualNumber ℚ) : twice (a * b) = twice a * twice b := by
  refine TrivSqZeroExt.ext ?_ ?_
  · simp only [twice_apply, fst_add, fst_inr, add_zero, fst_mul]
  · simp only [twice_apply, snd_add, snd_inr, snd_mul, fst_add, fst_inr, smul_eq_mul,
      MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, add_zero]
    ring

theorem twice_bijective : Function.Bijective twice := by
  refine Function.bijective_iff_has_inverse.2
    ⟨fun a => a - inr (snd a / 2), fun a => ?_, fun a => ?_⟩ <;>
    refine TrivSqZeroExt.ext ?_ ?_
  · simp only [twice_apply, fst_sub, fst_add, fst_inr, add_zero, sub_zero]
  · simp only [twice_apply, snd_sub, snd_add, snd_inr]
    ring
  · simp only [twice_apply, fst_sub, fst_add, fst_inr, add_zero, sub_zero]
  · simp only [twice_apply, snd_sub, snd_add, snd_inr]
    ring

/-- No nilpotent derivation of `ℚ[ε]` has exponential `twice`: `twice - 1` would be nilpotent,
but it fixes `ε`. -/
theorem not_exists_exp_eq_twice : ¬ ∃ Θ : Derivation ℚ (DualNumber ℚ) (DualNumber ℚ),
    IsNilpotent (Θ : Module.End ℚ (DualNumber ℚ)) ∧
      IsNilpotent.exp (Θ : Module.End ℚ (DualNumber ℚ)) = twice := by
  rintro ⟨Θ, hΘ, he⟩
  obtain ⟨k, hk⟩ := he ▸ IsNilpotent.isNilpotent_exp_sub_one hΘ
  have h1 : (twice - 1) DualNumber.eps = DualNumber.eps := by
    rw [LinearMap.sub_apply, twice_apply, one_apply_eq_self, add_sub_cancel_left]; rfl
  have hpow : ∀ m : ℕ, ((twice - 1) ^ m) DualNumber.eps = DualNumber.eps := by
    intro m
    induction m with
    | zero => rw [pow_zero, one_apply_eq_self]
    | succ m ih => rw [pow_succ, mul_apply_eq_comp, h1, ih]
  have h := hpow k
  rw [hk, LinearMap.zero_apply] at h
  have h2 := congrArg snd h
  rw [snd_zero, DualNumber.snd_eps] at h2
  exact zero_ne_one h2

/-- **Page 44, Corollary, as written.** The page gives as equivalent, for an automorphism `u` of
a commutative `ℚ`-algebra `A`, (i) `u` is a differential operator, (ii) the ideal `J` generated
by the `u(x) − x` is nilpotent, (iii) `u` is the identity modulo a nilpotent ideal, (iv)
`u = exp Θ` for a nilpotent derivation `Θ`. (ii) does not imply (iv): on `A = ℚ[ε]` the
automorphism `u(a + bε) = a + 2bε` has `J² = 0`, so (iii) with `I = J`, and is not the
exponential of a nilpotent derivation. (i), not set up here, holds too: for a ring endomorphism
the iterated commutators with multiplications are `∏ (u(aᵢ) − aᵢ) · u` (the modern reading's
computation). Both transcriptions read the Corollary unstruck; on the Proposition above it, the
label (iv) is struck and its margin asks « est-il nécessaire ? ». -/
@[montpellier "68, 44"]
theorem page44_cor_fails : ∃ u : Module.End ℚ (DualNumber ℚ),
    (u 1 = 1 ∧ (∀ a b, u (a * b) = u a * u b) ∧ Function.Bijective u) ∧
      Ideal.span (Set.range fun a => u a - a) ^ 2 = ⊥ ∧
      ¬ ∃ Θ : Derivation ℚ (DualNumber ℚ) (DualNumber ℚ),
        IsNilpotent (Θ : Module.End ℚ (DualNumber ℚ)) ∧
          IsNilpotent.exp (Θ : Module.End ℚ (DualNumber ℚ)) = u := by
  refine ⟨twice, ⟨?_, twice_mul, twice_bijective⟩, ?_, not_exists_exp_eq_twice⟩
  · rw [twice_apply, snd_one, inr_zero, add_zero]
  have hJ : Ideal.span (Set.range fun a => twice a - a) ≤ RingHom.ker (fstHom ℚ ℚ ℚ) := by
    rw [Ideal.span_le]
    rintro _ ⟨a, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, fstHom_apply]
    change fst (twice a - a) = 0
    rw [twice_apply, add_sub_cancel_left, fst_inr]
  have hK : RingHom.ker (fstHom ℚ ℚ ℚ) ^ 2 ≤ ⊥ := by
    rw [pow_two, Ideal.mul_le]
    intro r hr s hs
    rw [RingHom.mem_ker, fstHom_apply] at hr hs
    rw [Ideal.mem_bot]
    exact mul_eq_zero_of_fst hr hs
  exact le_bot_iff.1 ((Ideal.pow_right_mono hJ 2).trans hK)

/-- **Page 45, first Corollary, as written.** « Supposons `N(A)` nilp. (p. ex. `A` noeth.) »:
then « les conditions précédentes », (i)–(iv) of the Corollary of p. 44, are equivalent to (v)
`u` induces the identity on `A_red`. On `ℚ[ε]`, where `N(A)² = 0`, the automorphism
`u(a + bε) = a + 2bε` satisfies (v) and not (iv) (`page44_cor_fails`). With (i)–(iii) only, as
the modern reading states it, the corollary stands. -/
@[montpellier "68, 45"]
theorem page45_cor_fails : ∃ u : Module.End ℚ (DualNumber ℚ),
    (u 1 = 1 ∧ (∀ a b, u (a * b) = u a * u b) ∧ Function.Bijective u) ∧
      (∀ a b : DualNumber ℚ, IsNilpotent a → IsNilpotent b → a * b = 0) ∧
      (∀ a, IsNilpotent (u a - a)) ∧
      ¬ ∃ Θ : Derivation ℚ (DualNumber ℚ) (DualNumber ℚ),
        IsNilpotent (Θ : Module.End ℚ (DualNumber ℚ)) ∧
          IsNilpotent.exp (Θ : Module.End ℚ (DualNumber ℚ)) = u := by
  refine ⟨twice, ⟨?_, twice_mul, twice_bijective⟩, fun a b ha hb =>
    mul_eq_zero_of_fst (fst_eq_zero_of_isNilpotent ha) (fst_eq_zero_of_isNilpotent hb),
    fun a => ⟨2, ?_⟩, not_exists_exp_eq_twice⟩
  · rw [twice_apply, snd_one, inr_zero, add_zero]
  · rw [pow_two, twice_apply, add_sub_cancel_left]
    exact mul_eq_zero_of_fst (fst_inr _ _) (fst_inr _ _)

end Grothendieck.Folder68Exponentials
