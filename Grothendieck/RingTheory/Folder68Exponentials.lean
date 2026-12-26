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
public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.RingTheory.Nilpotent.Lemmas
import Grothendieck.Attr

/-!
# Folder 68: exponentials in characteristic zero (pages 35, 39–41, 44, 45)

Statements of « Exponentielles (en car. 0) », folder 68, pp. 35–45.

## Main results

* (p. 35, Th. 1, 2)) for commuting nilpotent `x, y` in a `ℚ`-algebra, `x + y` is nilpotent and
  `exp(x + y) = exp x · exp y` (`page35`), from mathlib.
* (p. 35, Th. 1, 1)) `exp` is injective on `N(𝔸)` (`page35_injective`), through the
  Proposition of pp. 39–41 applied to left multiplications.
* (pp. 39–41, Proposition, (3) ⇔ (4)) for nilpotent `u`, `v`: `f ∘ exp u = exp v ∘ f` iff
  `vf = fu` (`page39`), by the page's argument on `Hom_K(M, N)`; hence `exp` is injective on
  nilpotent endomorphisms (`exp_injective_end`).
* (p. 44, Proposition, 1), (ii) ⇔ (iii); Corollary, (ii) ⇔ (iii)) (`page44_prop`, `page44_cor`);
  (p. 45, first Corollary, with (i)–(iii)) (iii) ⇔ (v) when `N(A)` is nilpotent, and
  `J^{N+1} = 0` when `N(A)^{N+1} = 0` (`page45_cor`).
* (p. 44, Proposition, 2), in part) for a derivation `Θ` with `Θ^{n+1} = 0`, `exp Θ` is an
  algebra automorphism with `(exp Θ − 1)^{n+1} = 0`, and `Θ ↦ exp Θ` is injective
  (`page44_prop2`).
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

The rest of pp. 35–45: the logarithm, hence the surjectivity of `exp : N(A) → 1 + N(A)` and of
`Θ ↦ exp Θ` in Prop. 2) of p. 44 (mathlib has `PowerSeries.subst_exp_log` for formal series, not
the evaluation of formal series at nilpotent elements); the formal groups `Ĝ_a`, `G_a` acting on
modules and the bijections of Th. 2, with (1), (2) of the Proposition of pp. 39–41 (functors on
`K`-algebras are not set up); the tensor products, `K`-functors in modules, the globalisation to
schemes; and the condition (i) « opérateur différentiel » of p. 44.

## References

* A. Grothendieck, folder 68, pp. 35, 39–41, 44, 45; modernised reading
  `transcripts/68/68.modern.tex`, section V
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

/-! ## Page 35, Th. 1, 1): the injectivity of `exp` -/

open IsNilpotent Finset in
/-- `exp a - 1 = w a` with `w = Σ aⁱ/(i+1)!` a unit commuting with `a` (`w - 1` is a multiple of
`a`). -/
theorem exp_sub_one_eq {A : Type*} [Ring A] [Module ℚ A] [IsScalarTower ℚ A A]
    [SMulCommClass ℚ A A] {a : A} (ha : IsNilpotent a) :
    ∃ w : A, IsUnit w ∧ Commute w a ∧ exp a - 1 = w * a := by
  obtain ⟨k, hk⟩ := ha
  have hk1 : a ^ (k + 1) = 0 := by rw [_root_.pow_succ, hk, zero_mul]
  have hk2 : a ^ (k + 1 + 1) = 0 := by rw [_root_.pow_succ, hk1, zero_mul]
  have hcomm : ∀ (c : ℕ → ℚ) (m : ℕ), Commute (∑ i ∈ range m, c i • a ^ i) a := fun c m =>
    Commute.sum_left _ _ _ fun i _ => ((Commute.refl a).pow_left i).smul_left _
  refine ⟨∑ i ∈ range (k + 1), ((i + 1).factorial : ℚ)⁻¹ • a ^ i, ?_, hcomm _ _, ?_⟩
  · have hw : ∑ i ∈ range (k + 1), ((i + 1).factorial : ℚ)⁻¹ • a ^ i =
        1 + a * ∑ i ∈ range k, ((i + 2).factorial : ℚ)⁻¹ • a ^ i := by
      rw [sum_range_succ', mul_sum, add_comm]
      congr 1
      · simp
      · refine sum_congr rfl fun i _ => ?_
        rw [mul_smul_comm, pow_succ']
    rw [hw]
    exact IsNilpotent.isUnit_one_add (Commute.isNilpotent_mul_right (hcomm _ _).symm ⟨k, hk⟩)
  · rw [exp_eq_sum hk2, sum_range_succ', sum_mul]
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul,
      add_sub_cancel_right]
    refine sum_congr rfl fun i _ => ?_
    rw [smul_mul_assoc, ← _root_.pow_succ]

section Modules

variable {K M N : Type*} [CommRing K] [AddCommGroup M] [Module K M] [AddCommGroup N]
  [Module K N]

omit [AddCommGroup M] [Module K M] in
/-- An automorphism kills only `0`. -/
theorem isUnit_apply_eq_zero {e : Module.End K N} (he : IsUnit e) (x : N) :
    e x = 0 ↔ x = 0 := by
  obtain ⟨e, rfl⟩ := he
  refine ⟨fun h => ?_, fun h => by rw [h, map_zero]⟩
  have := congrArg (↑e⁻¹ : Module.End K N) h
  rwa [← mul_apply_eq_comp, Units.inv_mul, map_zero, one_apply_eq_self] at this

/-- `Θ = v ∘ -` on `Hom_K(M, N)` (p. 40): `Θⁱ(x) = vⁱ ∘ x`. -/
theorem llcomp_pow (v : Module.End K N) (k : ℕ) (x : M →ₗ[K] N) :
    (LinearMap.llcomp K M N N v ^ k) x = (v ^ k) ∘ₗ x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => rw [_root_.pow_succ, mul_apply_eq_comp, ih, _root_.pow_succ]; rfl

/-- `Θ' = - ∘ u` on `Hom_K(M, N)` (p. 40): `Θ'ʲ(x) = x ∘ uʲ`. -/
theorem lcomp_pow (u : Module.End K M) (k : ℕ) (x : M →ₗ[K] N) :
    (LinearMap.lcomp K N u ^ k) x = x ∘ₗ (u ^ k) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => rw [pow_succ', mul_apply_eq_comp, ih, _root_.pow_succ]; rfl

variable [Module ℚ M] [Module ℚ N]

omit [Module ℚ M] in
open IsNilpotent in
theorem exp_llcomp {v : Module.End K N} (hv : IsNilpotent v) (x : M →ₗ[K] N) :
    exp (LinearMap.llcomp K M N N v) x = exp v ∘ₗ x := by
  obtain ⟨k, hk⟩ := hv
  have hk' : (LinearMap.llcomp K M N N v : Module.End K (M →ₗ[K] N)) ^ k = 0 := by
    ext x : 1; rw [llcomp_pow, hk, LinearMap.zero_comp]; rfl
  ext m
  rw [exp_eq_sum hk', exp_eq_sum hk]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, llcomp_pow, LinearMap.comp_apply]

open IsNilpotent in
theorem exp_lcomp {u : Module.End K M} (hu : IsNilpotent u) (x : M →ₗ[K] N) :
    exp (LinearMap.lcomp K N u) x = x ∘ₗ exp u := by
  obtain ⟨k, hk⟩ := hu
  have hk' : (LinearMap.lcomp K N u : Module.End K (M →ₗ[K] N)) ^ k = 0 := by
    ext x : 1; rw [lcomp_pow, hk, LinearMap.comp_zero]; rfl
  ext m
  rw [exp_eq_sum hk', exp_eq_sum hk]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, lcomp_pow, LinearMap.comp_apply,
    map_sum, map_rat_smul]

open IsNilpotent in
/-- **Pages 39–41, Proposition, (3) ⇔ (4).** For nilpotent `u ∈ End_K(M)`, `v ∈ End_K(N)` and
`f ∈ Hom_K(M, N)`: `f ∘ exp u = exp v ∘ f` iff `vf = fu`. The proof of (4) ⇒ (3) is the
page's: on `𝒰 = Hom_K(M, N)` (the page writes `End_K(M)`), `Θ(x) = vx` and `Θ'(x) = xu` are
commuting nilpotent endomorphisms, and (4) reads `δ = ρ δ` for `δ = vf − fu` and a nilpotent
`ρ`; here `exp Θ − exp Θ' = exp Θ' · w · (Θ − Θ')` with `w` invertible. (1) and (2), on the
formal groups `Ĝ_a`, `G_a`, are not set up (functors on `K`-algebras). The `K`-modules are taken
with their `ℚ`-module structure, which is that of `K` a `ℚ`-algebra. -/
@[montpellier "68, 39–41"]
theorem page39 {u : Module.End K M} {v : Module.End K N} (hu : IsNilpotent u)
    (hv : IsNilpotent v) (f : M →ₗ[K] N) : f ∘ₗ exp u = exp v ∘ₗ f ↔ v ∘ₗ f = f ∘ₗ u := by
  set Θ : Module.End K (M →ₗ[K] N) := LinearMap.llcomp K M N N v
  set Θ' : Module.End K (M →ₗ[K] N) := LinearMap.lcomp K N u
  have hc : Commute Θ' Θ := by ext x : 1; rfl
  have hΘ : IsNilpotent Θ := by
    obtain ⟨k, hk⟩ := hv
    exact ⟨k, by ext x : 1; rw [llcomp_pow, hk, LinearMap.zero_comp]; rfl⟩
  have hΘ' : IsNilpotent Θ' := by
    obtain ⟨k, hk⟩ := hu
    exact ⟨k, by ext x : 1; rw [lcomp_pow, hk, LinearMap.comp_zero]; rfl⟩
  have hD : IsNilpotent (Θ - Θ') := Commute.isNilpotent_sub hc.symm hΘ hΘ'
  have hsplit : exp Θ = exp Θ' * exp (Θ - Θ') := by
    rw [← exp_add_of_commute (hc.sub_right (Commute.refl _)) hΘ' hD, add_sub_cancel]
  obtain ⟨w, hw, -, hDw⟩ := exp_sub_one_eq hD
  have key : exp Θ f - exp Θ' f = (exp Θ' * w) ((Θ - Θ') f) := by
    change _ = (exp Θ' * w * (Θ - Θ')) f
    rw [mul_assoc, ← hDw, mul_sub, mul_one, LinearMap.sub_apply, hsplit]
  rw [← exp_lcomp hu, ← exp_llcomp hv, eq_comm, ← sub_eq_zero, key,
    isUnit_apply_eq_zero ((isUnit_exp hΘ').mul hw), LinearMap.sub_apply, sub_eq_zero]
  rfl

omit [AddCommGroup N] [Module K N] [Module ℚ N] in
open IsNilpotent in
/-- `exp` is injective on the nilpotent endomorphisms of a module: `page39` with `f = id`. -/
theorem exp_injective_end {u v : Module.End K M} (hu : IsNilpotent u) (hv : IsNilpotent v)
    (h : exp u = exp v) : u = v :=
  ((page39 hu hv LinearMap.id).1 (by rw [h]; rfl)).symm

end Modules

open IsNilpotent in
/-- **Page 35, Th. 1, 1), injectivity.** `exp : N(𝔸) → 1 + N(𝔸)` is injective. Through the left
multiplications, from `exp_injective_end`; the surjectivity, which the page obtains from the
logarithm `log(1 + y) = Σ (−1)ⁿ⁺¹ yⁿ/n`, is not formalised. -/
@[montpellier "68, 35"]
theorem page35_injective {A : Type*} [Ring A] [Algebra ℚ A] {x y : A} (hx : IsNilpotent x)
    (hy : IsNilpotent y) (h : exp x = exp y) : x = y := by
  have hL : ∀ z : A, IsNilpotent z → exp (Algebra.lmul ℚ A z) = Algebra.lmul ℚ A (exp z) :=
    fun z hz => (map_exp hz (Algebra.lmul ℚ A)).symm
  have := exp_injective_end (hx.map (Algebra.lmul ℚ A)) (hy.map (Algebra.lmul ℚ A))
    (by rw [hL x hx, hL y hy, h])
  exact Algebra.lmul_injective this

/-! ## Page 44: the Proposition and its Corollary, (ii) and (iii) -/

section Automorphisms

variable {A : Type*} [CommRing A] [Algebra ℚ A]

/-- **Page 44, Proposition, 1), (ii) ⇔ (iii).** For an automorphism `u` of `A` and `J` the ideal
generated by the `u(x) − x`: `J^{n+1} = 0` iff there is an ideal `I` with `I^{n+1} = 0` and
`u(x) − x ∈ I` for all `x`. (i), « `u` opérateur diff. d'ordre `≤ n` », is not set up; the
label (iv) is struck. -/
@[montpellier "68, 44"]
theorem page44_prop (u : A ≃ₐ[ℚ] A) (n : ℕ) :
    Ideal.span (Set.range fun x => u x - x) ^ (n + 1) = ⊥ ↔
      ∃ I : Ideal A, I ^ (n + 1) = ⊥ ∧ ∀ x, u x - x ∈ I := by
  refine ⟨fun h => ⟨_, h, fun x => Ideal.subset_span ⟨x, rfl⟩⟩, fun ⟨I, hI, hx⟩ => ?_⟩
  have hJ : Ideal.span (Set.range fun x => u x - x) ≤ I :=
    Ideal.span_le.2 fun _ ⟨x, hx'⟩ => hx' ▸ hx x
  exact le_bot_iff.1 (hI ▸ Ideal.pow_right_mono hJ (n + 1))

/-- **Page 44, Corollary, (ii) ⇔ (iii).** `J` is nilpotent iff `u` induces the identity modulo a
nilpotent ideal. (iv) does not follow (`page44_cor_fails`); (i) is not set up. -/
@[montpellier "68, 44"]
theorem page44_cor (u : A ≃ₐ[ℚ] A) :
    IsNilpotent (Ideal.span (Set.range fun x => u x - x)) ↔
      ∃ I : Ideal A, IsNilpotent I ∧ ∀ x, u x - x ∈ I := by
  refine ⟨fun h => ⟨_, h, fun x => Ideal.subset_span ⟨x, rfl⟩⟩, fun ⟨I, ⟨k, hk⟩, hx⟩ => ?_⟩
  have hJ : Ideal.span (Set.range fun x => u x - x) ≤ I :=
    Ideal.span_le.2 fun _ ⟨x, hx'⟩ => hx' ▸ hx x
  exact ⟨k, le_antisymm ((Ideal.pow_right_mono hJ k).trans hk.le) bot_le⟩

/-- **Page 45, first Corollary, with (i)–(iii).** If `N(A)` is nilpotent, (iii) is equivalent to
(v) `u` induces the identity on `A_red`; and if `N(A)^{N+1} = 0`, (v) gives `J^{N+1} = 0`, the
condition (ii) of the Proposition for `(u, N)`. With (iv) among « les conditions précédentes »
the Corollary fails (`page45_cor_fails`). -/
@[montpellier "68, 45"]
theorem page45_cor (u : A ≃ₐ[ℚ] A) (hN : IsNilpotent (nilradical A)) :
    ((∃ I : Ideal A, IsNilpotent I ∧ ∀ x, u x - x ∈ I) ↔ ∀ x, IsNilpotent (u x - x)) ∧
      ∀ N : ℕ, nilradical A ^ (N + 1) = ⊥ → (∀ x, IsNilpotent (u x - x)) →
        Ideal.span (Set.range fun x => u x - x) ^ (N + 1) = ⊥ := by
  refine ⟨⟨fun ⟨I, ⟨k, hk⟩, hx⟩ x => ⟨k, ?_⟩, fun h => ⟨_, hN, fun x => mem_nilradical.2 (h x)⟩⟩,
    fun N hN' h => (page44_prop u N).2 ⟨_, hN', fun x => mem_nilradical.2 (h x)⟩⟩
  have := Ideal.pow_mem_pow (hx x) k
  rwa [hk, Ideal.zero_eq_bot, Ideal.mem_bot] at this

open IsNilpotent in
/-- **Page 44, Proposition, 2), in part.** For a derivation `Θ` of `A` with `Θ^{n+1} = 0`,
`exp Θ` is an automorphism of the algebra `A` with `(exp Θ − id)^{n+1} = 0`; and `Θ ↦ exp Θ` is
injective on nilpotent derivations. The surjectivity onto the automorphisms `u` with
`(u − id)^{n+1} = 0` needs the logarithm, and is not formalised. -/
@[montpellier "68, 44"]
theorem page44_prop2 (n : ℕ) :
    (∀ Θ : Derivation ℚ A A, (Θ : Module.End ℚ A) ^ (n + 1) = 0 →
      exp (Θ : Module.End ℚ A) 1 = 1 ∧
      (∀ x y, exp (Θ : Module.End ℚ A) (x * y) =
        exp (Θ : Module.End ℚ A) x * exp (Θ : Module.End ℚ A) y) ∧
      Function.Bijective ⇑(exp (Θ : Module.End ℚ A) : Module.End ℚ A) ∧
      (exp (Θ : Module.End ℚ A) - 1) ^ (n + 1) = 0) ∧
    ∀ Θ Θ' : Derivation ℚ A A, IsNilpotent (Θ : Module.End ℚ A) →
      IsNilpotent (Θ' : Module.End ℚ A) →
      exp (Θ : Module.End ℚ A) = exp (Θ' : Module.End ℚ A) → Θ = Θ' := by
  refine ⟨fun Θ hΘ => ?_, fun Θ Θ' h h' he => ?_⟩
  · have hnil : IsNilpotent (Θ : Module.End ℚ A) := ⟨n + 1, hΘ⟩
    have hmul : ∀ x y, exp (Θ : Module.End ℚ A) (x * y) =
        exp (Θ : Module.End ℚ A) x * exp (Θ : Module.End ℚ A) y :=
      Module.End.exp_mul_of_derivation ℚ A (Θ : Module.End ℚ A)
        (fun x y => by
          change Θ (x * y) = x * Θ y + Θ x * y
          rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_comm y]) hnil
    obtain ⟨w, -, hc, hw⟩ := exp_sub_one_eq hnil
    refine ⟨?_, hmul, ?_, ?_⟩
    · have h1 : (exp (Θ : Module.End ℚ A) - 1) 1 = (w * (Θ : Module.End ℚ A)) 1 := by rw [hw]
      rw [LinearMap.sub_apply, one_apply_eq_self, mul_apply_eq_comp,
        show (Θ : Module.End ℚ A) 1 = 0 from Θ.map_one_eq_zero, map_zero, sub_eq_zero] at h1
      exact h1
    · obtain ⟨e, he⟩ := isUnit_exp hnil
      rw [← he]
      refine ⟨fun a b h => ?_, ?_⟩
      · have := congrArg (↑e⁻¹ : Module.End ℚ A) h
        rwa [← mul_apply_eq_comp, ← mul_apply_eq_comp, Units.inv_mul, one_apply_eq_self,
          one_apply_eq_self] at this
      exact fun b => ⟨(↑e⁻¹ : Module.End ℚ A) b, by
        rw [← mul_apply_eq_comp, Units.mul_inv, one_apply_eq_self]⟩
    · rw [hw, hc.mul_pow, hΘ, mul_zero]
  · have := exp_injective_end h h' he
    exact Derivation.ext fun x => LinearMap.congr_fun this x

end Automorphisms

end Grothendieck.Folder68Exponentials
