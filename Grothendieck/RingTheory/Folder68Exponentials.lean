/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.RingTheory.Nilpotent.Exp
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.Algebra.DualNumber
import Grothendieck.Attr

/-!
# Folder 68: exponentials in characteristic zero (pages 35, 45)

Two statements of « Exponentielles (en car. 0) », folder 68, pp. 35–45.

## Main results

* (p. 35, Th. 1, 2)) for commuting nilpotent `x, y` in a `ℚ`-algebra, `x + y` is nilpotent and
  `exp(x + y) = exp x · exp y` (`page35`), from mathlib.
* (p. 45, last Corollary, a)) with `L_K(A, I)` the `K`-derivations `Θ` with `Θ(A) ⊆ I` and
  `I^{N+1} = 0`, the page asserts `Θ^{N+1} = 0` (more generally `Θ^i A ⊆ I^i`). This fails
  as the page defines `L_K(A, I)`: on the dual numbers `ℚ[ε]`, `I = (ε)`, `N = 1`, the
  derivation `Θ(a + bε) = bε` has `Θ(A) ⊆ I` and `Θ²(ε) = ε ≠ 0` (`page45_fails`). b), the
  bijection `exp : L_K(A, I) ≃ G_K(A, I)`, presupposes a).

## Not formalised

The rest of pp. 35–45: the logarithm and the bijection `N(A) → 1 + N(A)`, the formal groups
`Ĝ_a`, `G_a` acting on modules and the bijections of Th. 2 (functors on `K`-algebras are not set
up), the tensor products, `K`-functors in modules, the globalisation to schemes, and the
correspondence between nilpotent derivations and unipotent automorphisms of p. 44.

## References

* A. Grothendieck, folder 68, pp. 35, 45; modernised reading `transcripts/68/68.modern.tex`,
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

end Grothendieck.Folder68Exponentials
