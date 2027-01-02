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
public import Mathlib.RingTheory.PowerSeries.Log
public import Mathlib.RingTheory.PowerSeries.Trunc
public import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Grothendieck.Attr

/-!
# Folder 68: exponentials in characteristic zero (pages 35, 39–41, 44, 45)

Statements of « Exponentielles (en car. 0) », folder 68, pp. 35–45.

## Main results

* (p. 35, Th. 1, 2)) for commuting nilpotent `x, y` in a `ℚ`-algebra, `x + y` is nilpotent and
  `exp(x + y) = exp x · exp y` (`page35`), from mathlib.
* (p. 35, Th. 1, 1)) `exp` is injective on `N(𝔸)` (`page35_injective`), through the
  Proposition of pp. 39–41 applied to left multiplications; with the logarithm
  `log(1 + y) = Σ (−1)ⁿ⁺¹ yⁿ/n` (`logOneAdd`), evaluated by truncation from Mathlib's
  `PowerSeries.log` and its identities with `PowerSeries.exp` (`exp_logOneAdd`,
  `logOneAdd_exp`), `exp : N(𝔸) → 1 + N(𝔸)` is bijective (`page35_bijective`).
* (p. 35, Th. 1, 2), 3)) `log(uv) = log u + log v` for commuting unipotent `u, v`
  (`page35_log_mul`); `exp : L ≃ 1 + L` for a subspace of nilpotents stable under powers
  (`page35_subspace`).
* (pp. 39–41, Proposition, (3) ⇔ (4)) for nilpotent `u`, `v`: `f ∘ exp u = exp v ∘ f` iff
  `vf = fu` (`page39`), by the page's argument on `Hom_K(M, N)`; hence `exp` is injective on
  nilpotent endomorphisms (`exp_injective_end`).
* (p. 44, Proposition, 1), (ii) ⇔ (iii); Corollary, (ii) ⇔ (iii)) (`page44_prop`, `page44_cor`);
  (p. 45, first Corollary, with (i)–(iii)) (iii) ⇔ (v) when `N(A)` is nilpotent, and
  `J^{N+1} = 0` when `N(A)^{N+1} = 0` (`page45_cor`).
* (p. 44, Proposition, 2)) for a derivation `Θ` with `Θ^{n+1} = 0`, `exp Θ` is an algebra
  automorphism with `(exp Θ − 1)^{n+1} = 0`, and `Θ ↦ exp Θ` is injective (`page44_prop2`);
  every automorphism `u` with `(u − 1)^{n+1} = 0` is `exp Θ` for the derivation `Θ = log u`
  (`page44_prop2_surj`; the Leibniz rule for `log u`, `logOneAdd_leibniz`, comes from
  `page39` on `A ⊗ A`).
* (p. 35, Remarques) for `L` a subspace of nilpotent elements stable under products, `1 + L`
  is a subgroup of `𝔸^*`, and the law `log(exp x exp y)` transported to `L` is commutative iff
  `L` is, and is then the addition (`page35_remarques`).
* (p. 35, Exemples 1, 2) `J𝔸`, `J` a nil ideal of `K`, satisfies the conditions of the
  Remarques and is the kernel of `𝔸 → 𝔸 / J𝔸` (`page35_ex1`); for `J` nilpotent and `M` a
  `K`-module, `exp` maps `{u ∣ u(M) ⊂ JM}` onto `{u ∣ (u − 1)(M) ⊂ JM}` (`page35_ex2`).
* (p. 35, Exemple 2) `u ⊗_K K/J = 0` iff `u(M) ⊂ JM`, and `u ⊗_K K/J = id` iff
  `(u − 1)(M) ⊂ JM` (`page35_ex2_tensor`).
* (p. 45, second Corollary) for a `K`-algebra `A` and a nilpotent derivation `Θ`, `exp Θ` is a
  `K`-automorphism iff `Θ` is a `K`-derivation (`page45_cor_K`): `Θ` and `exp Θ` commute with
  the same endomorphisms, `Θ` being `log(exp Θ)`.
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

The rest of pp. 35–45: the formal groups `Ĝ_a`, `G_a` acting on modules and the bijections of
Th. 2, with (1), (2) of the Proposition of pp. 39–41 (functors on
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
  have hJ : Ideal.span (Set.range fun a => twice a - a) ≤
      RingHom.ker (RingHomClass.toRingHom (fstHom ℚ ℚ ℚ)) := by
    rw [Ideal.span_le]
    rintro _ ⟨a, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, RingHom.coe_coe, fstHom_apply]
    change fst (twice a - a) = 0
    rw [twice_apply, add_sub_cancel_left, fst_inr]
  have hK : RingHom.ker (RingHomClass.toRingHom (fstHom ℚ ℚ ℚ)) ^ 2 ≤ ⊥ := by
    rw [pow_two, Ideal.mul_le]
    intro r hr s hs
    rw [RingHom.mem_ker, RingHom.coe_coe, fstHom_apply] at hr hs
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
logarithm `log(1 + y) = Σ (−1)ⁿ⁺¹ yⁿ/n`, is `page35_bijective` (through `logOneAdd`). -/
@[montpellier "68, 35"]
theorem page35_injective {A : Type*} [Ring A] [Algebra ℚ A] {x y : A} (hx : IsNilpotent x)
    (hy : IsNilpotent y) (h : exp x = exp y) : x = y := by
  have hL : ∀ z : A, IsNilpotent z → exp (Algebra.lmul ℚ A z) = Algebra.lmul ℚ A (exp z) :=
    fun z hz => (map_exp hz (Algebra.lmul ℚ A)).symm
  have := exp_injective_end (hx.map (Algebra.lmul ℚ A)) (hy.map (Algebra.lmul ℚ A))
    (by rw [hL x hx, hL y hy, h])
  exact Algebra.lmul_injective this

/-! ## Page 35, Th. 1: the logarithm

A formal series `f ∈ ℚ⟦X⟧` is evaluated at an element `y` with `yᵏ = 0` by truncation,
`evalTrunc k y f = Σ_{i<k} fᵢ yⁱ`; this is multiplicative (`evalTrunc_mul`) and compatible with
substitution (`evalTrunc_subst`), so Mathlib's identities `exp ∘ log(1 + X) = 1 + X` and
`log(1 + (exp X − 1)) = X` in `ℚ⟦X⟧` (`PowerSeries.subst_exp_log`,
`PowerSeries.subst_log_exp_sub_one`) give the page's inverse `log(1 + y) = Σ (−1)ⁿ⁺¹ yⁿ/n`. -/

section Logarithm

open PowerSeries Finset

variable {A : Type*} [Ring A] [Algebra ℚ A]

/-- `f(y) = Σ_{i<k} fᵢ yⁱ`: a formal series evaluated at `y`, truncated at `k`. -/
noncomputable def evalTrunc (k : ℕ) (y : A) (f : ℚ⟦X⟧) : A := Polynomial.aeval y (trunc k f)

theorem evalTrunc_eq_sum (k : ℕ) (y : A) (f : ℚ⟦X⟧) :
    evalTrunc k y f = ∑ i ∈ range k, coeff i f • y ^ i := by
  rw [evalTrunc, Polynomial.aeval_def, eval₂_trunc_eq_sum_range]
  exact sum_congr rfl fun i _ => (Algebra.smul_def _ _).symm

theorem aeval_trunc {k : ℕ} {y : A} (hy : y ^ k = 0) (P : Polynomial ℚ) :
    Polynomial.aeval y (trunc k (P : ℚ⟦X⟧)) = Polynomial.aeval y P := by
  rw [← evalTrunc, evalTrunc_eq_sum, Polynomial.aeval_eq_sum_range]
  have hz : ∀ i, k ≤ i → y ^ i = 0 := fun i hi => pow_eq_zero_of_le hi hy
  rw [sum_subset (range_subset_range.2 (Nat.le_add_right k (P.natDegree + 1)))
      (fun i _ hni => by rw [hz i (by simpa using hni), smul_zero]),
    sum_subset (range_subset_range.2 (Nat.le_add_left (P.natDegree + 1) k))
      (fun i _ hni => ?_)]
  · exact sum_congr rfl fun i _ => by rw [Polynomial.coeff_coe]
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by simp at hni; omega), zero_smul]

theorem evalTrunc_one {k : ℕ} {y : A} (hy : y ^ k = 0) : evalTrunc k y 1 = 1 := by
  cases k with
  | zero => exact (subsingleton_of_zero_eq_one (by rw [← hy, pow_zero])).elim _ _
  | succ k => rw [evalTrunc, trunc_one, map_one]

theorem evalTrunc_mul {k : ℕ} {y : A} (hy : y ^ k = 0) (f g : ℚ⟦X⟧) :
    evalTrunc k y (f * g) = evalTrunc k y f * evalTrunc k y g := by
  rw [evalTrunc, ← trunc_trunc_mul_trunc, ← Polynomial.coe_mul, aeval_trunc hy, map_mul]; rfl

theorem evalTrunc_pow {k : ℕ} {y : A} (hy : y ^ k = 0) (f : ℚ⟦X⟧) (n : ℕ) :
    evalTrunc k y (f ^ n) = evalTrunc k y f ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, evalTrunc_one hy]
  | succ n ih => rw [_root_.pow_succ, evalTrunc_mul hy, ih, _root_.pow_succ]

theorem evalTrunc_add (k : ℕ) (y : A) (f g : ℚ⟦X⟧) :
    evalTrunc k y (f + g) = evalTrunc k y f + evalTrunc k y g := by
  rw [evalTrunc, map_add, map_add]; rfl

theorem evalTrunc_sub (k : ℕ) (y : A) (f g : ℚ⟦X⟧) :
    evalTrunc k y (f - g) = evalTrunc k y f - evalTrunc k y g := by
  rw [evalTrunc, map_sub, map_sub]; rfl

theorem evalTrunc_X {k : ℕ} (y : A) : evalTrunc (k + 2) y X = y := by
  rw [evalTrunc, trunc_X, Polynomial.aeval_X]

/-- The coefficients of `gᵐ` below `m` vanish when `g(0) = 0`. -/
theorem coeff_pow_eq_zero {g : ℚ⟦X⟧} (hg : constantCoeff g = 0) {m i : ℕ} (hi : i < m) :
    coeff i (g ^ m) = 0 := by
  obtain ⟨h, rfl⟩ := X_dvd_iff.2 hg
  rw [mul_pow, coeff_X_pow_mul', ite_eq_right (by omega)]

theorem evalTrunc_pow_eq_zero (K : ℕ) {m : ℕ} {y : A} (hy : y ^ m = 0) {g : ℚ⟦X⟧}
    (hg : constantCoeff g = 0) : evalTrunc K y (g ^ m) = 0 := by
  rw [evalTrunc_eq_sum]
  refine sum_eq_zero fun i _ => ?_
  rcases lt_or_ge i m with h | h
  · rw [coeff_pow_eq_zero hg h, zero_smul]
  · rw [pow_eq_zero_of_le h hy, smul_zero]

theorem evalTrunc_eq_of_le {k m : ℕ} {y : A} (hy : y ^ k = 0) (hkm : k ≤ m) (f : ℚ⟦X⟧) :
    evalTrunc m y f = evalTrunc k y f := by
  rw [evalTrunc, ← aeval_trunc hy, trunc_trunc_of_le f hkm]; rfl

/-- Substitution: `(f ∘ g)(y) = f(g(y))` for `g(0) = 0`. -/
theorem evalTrunc_subst {k : ℕ} {y : A} (hy : y ^ k = 0) {g : ℚ⟦X⟧} (hg : constantCoeff g = 0)
    (f : ℚ⟦X⟧) : evalTrunc k y (f.subst g) = evalTrunc k (evalTrunc k y g) f := by
  have hs : HasSubst g := HasSubst.of_constantCoeff_zero' hg
  have hc : ∀ i < k, coeff i (f.subst g) = ∑ d ∈ range k, coeff d f * coeff i (g ^ d) := by
    intro i hi
    rw [coeff_subst' hs, finsum_eq_sum_of_support_subset _ (s := range k) fun d hd => ?_]
    · rfl
    · rw [Function.mem_support] at hd
      rw [coe_range, Set.mem_Iio]
      by_contra hdk
      exact hd (by rw [coeff_pow_eq_zero hg (by omega), smul_zero])
  rw [evalTrunc_eq_sum, evalTrunc_eq_sum,
    sum_congr rfl fun i hi => by rw [hc i (mem_range.1 hi), sum_smul]]
  rw [sum_comm]
  refine sum_congr rfl fun d _ => ?_
  rw [← evalTrunc_pow hy, evalTrunc_eq_sum, smul_sum]
  exact sum_congr rfl fun i _ => by rw [mul_smul]

/-- `log(1 + y) = Σ_{n ≥ 1} (−1)ⁿ⁺¹ yⁿ/n` for nilpotent `y` (p. 35), a finite sum. -/
noncomputable def logOneAdd (y : A) : A := evalTrunc (nilpotencyClass y) y (log ℚ)

theorem logOneAdd_eq {k : ℕ} {y : A} (hy : y ^ k = 0) : logOneAdd y = evalTrunc k y (log ℚ) :=
  (evalTrunc_eq_of_le (pow_nilpotencyClass ⟨k, hy⟩) (csInf_le' hy) _).symm

theorem evalTrunc_exp {k : ℕ} {y : A} (hy : y ^ k = 0) :
    evalTrunc k y (exp ℚ) = IsNilpotent.exp y := by
  rw [IsNilpotent.exp_eq_sum hy, evalTrunc_eq_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [coeff_exp, Algebra.algebraMap_self, RingHom.id_apply, one_div]

theorem logOneAdd_pow {k : ℕ} {y : A} (hy : y ^ k = 0) : logOneAdd y ^ k = 0 := by
  rw [logOneAdd_eq hy, ← evalTrunc_pow hy, evalTrunc_pow_eq_zero k hy constantCoeff_log]

/-- `exp(log(1 + y)) = 1 + y`. -/
theorem exp_logOneAdd {y : A} (hy : IsNilpotent y) : IsNilpotent.exp (logOneAdd y) = 1 + y := by
  obtain ⟨k, hk⟩ := hy
  have hK : y ^ (k + 2) = 0 := pow_eq_zero_of_le (by omega) hk
  rw [← evalTrunc_exp (logOneAdd_pow hK), logOneAdd_eq hK, ← evalTrunc_subst hK constantCoeff_log,
    subst_exp_log, evalTrunc_add, evalTrunc_one hK, evalTrunc_X]

/-- `log(exp x) = x`. -/
theorem logOneAdd_exp {x : A} (hx : IsNilpotent x) :
    logOneAdd (IsNilpotent.exp x - 1) = x := by
  obtain ⟨k, hk⟩ := hx
  have hK : x ^ (k + 2) = 0 := pow_eq_zero_of_le (by omega) hk
  have hc : constantCoeff (exp ℚ - 1) = 0 := by
    rw [map_sub, constantCoeff_exp, map_one, sub_self]
  have hw : IsNilpotent.exp x - 1 = evalTrunc (k + 2) x (exp ℚ - 1) := by
    rw [evalTrunc_sub, evalTrunc_exp hK, evalTrunc_one hK]
  have hw' : (IsNilpotent.exp x - 1) ^ (k + 2) = 0 := by
    rw [hw, ← evalTrunc_pow hK, evalTrunc_pow_eq_zero _ hK hc]
  rw [logOneAdd_eq hw', hw, ← evalTrunc_subst hK hc, subst_log_exp_sub_one, evalTrunc_X]

end Logarithm

open IsNilpotent in
/-- **Page 35, Th. 1, 1).** `exp : N(𝔸) → 1 + N(𝔸)` is bijective, with inverse
`log(1 + y) = Σ_{n ≥ 1} (−1)ⁿ⁺¹ yⁿ/n` (`logOneAdd y`). -/
@[montpellier "68, 35"]
theorem page35_bijective {A : Type*} [Ring A] [Algebra ℚ A] :
    Set.BijOn exp {x : A | IsNilpotent x} {u | IsNilpotent (u - 1)} ∧
      (∀ x : A, IsNilpotent x → logOneAdd (exp x - 1) = x) ∧
      ∀ u : A, IsNilpotent (u - 1) → exp (logOneAdd (u - 1)) = u := by
  have hlog : ∀ u : A, IsNilpotent (u - 1) → exp (logOneAdd (u - 1)) = u := fun u hu => by
    rw [exp_logOneAdd hu, add_sub_cancel]
  refine ⟨⟨fun x hx => isNilpotent_exp_sub_one hx, fun x hx y hy h => page35_injective hx hy h,
    fun u hu => ?_⟩, fun x hx => logOneAdd_exp hx, hlog⟩
  obtain ⟨k, hk⟩ := hu
  exact ⟨logOneAdd (u - 1), ⟨k, logOneAdd_pow hk⟩, hlog u ⟨k, hk⟩⟩

theorem commute_evalTrunc {A : Type*} [Ring A] [Algebra ℚ A] {a b : A} (h : Commute a b)
    (k m : ℕ) (f g : PowerSeries ℚ) : Commute (evalTrunc k a f) (evalTrunc m b g) := by
  rw [evalTrunc_eq_sum, evalTrunc_eq_sum]
  exact Commute.sum_left _ _ _ fun i _ => Commute.sum_right _ _ _ fun j _ =>
    ((h.pow_pow i j).smul_left _).smul_right _

open IsNilpotent in
/-- **Page 35, Th. 1, 2), the logarithm.** If `u, v ∈ 1 + N(𝔸)` commute, then
`uv ∈ 1 + N(𝔸)` and `log(uv) = log u + log v`. -/
@[montpellier "68, 35"]
theorem page35_log_mul {A : Type*} [Ring A] [Algebra ℚ A] {u v : A} (h : Commute u v)
    (hu : IsNilpotent (u - 1)) (hv : IsNilpotent (v - 1)) :
    IsNilpotent (u * v - 1) ∧ logOneAdd (u * v - 1) = logOneAdd (u - 1) + logOneAdd (v - 1) := by
  obtain ⟨k, hk⟩ := hu
  obtain ⟨m, hm⟩ := hv
  have hc : Commute (logOneAdd (u - 1)) (logOneAdd (v - 1)) := by
    rw [logOneAdd_eq hk, logOneAdd_eq hm]
    exact commute_evalTrunc (((h.sub_left (Commute.one_left v)).sub_right
      (Commute.one_right _))) _ _ _ _
  have hx : IsNilpotent (logOneAdd (u - 1)) := ⟨k, logOneAdd_pow hk⟩
  have hy : IsNilpotent (logOneAdd (v - 1)) := ⟨m, logOneAdd_pow hm⟩
  have he : exp (logOneAdd (u - 1) + logOneAdd (v - 1)) = u * v := by
    rw [exp_add_of_commute hc hx hy, exp_logOneAdd ⟨k, hk⟩, exp_logOneAdd ⟨m, hm⟩,
      add_sub_cancel, add_sub_cancel]
  have hs : IsNilpotent (logOneAdd (u - 1) + logOneAdd (v - 1)) := hc.isNilpotent_add hx hy
  exact ⟨he ▸ isNilpotent_exp_sub_one hs, by rw [← he, logOneAdd_exp hs]⟩

open IsNilpotent Finset in
/-- **Page 35, Th. 1, 3).** If `L ⊂ 𝔸` is a `ℚ`-subspace of nilpotent elements with
`xⁿ ∈ L` for `x ∈ L`, `n ≥ 1`, then `exp : L → 1 + L` is bijective. -/
@[montpellier "68, 35"]
theorem page35_subspace {A : Type*} [Ring A] [Algebra ℚ A] (L : Submodule ℚ A)
    (hN : ∀ x ∈ L, IsNilpotent x) (hp : ∀ x ∈ L, ∀ n, 1 ≤ n → x ^ n ∈ L) :
    Set.BijOn exp (L : Set A) {u | u - 1 ∈ L} := by
  refine ⟨fun x hx => ?_, fun x hx y hy h => page35_injective (hN x hx) (hN y hy) h,
    fun u hu => ⟨logOneAdd (u - 1), ?_, (page35_bijective.2.2 u (hN _ hu))⟩⟩
  · obtain ⟨k, hk⟩ := hN x hx
    have hk1 : x ^ (k + 1) = 0 := pow_eq_zero_of_le (by omega) hk
    change exp x - 1 ∈ L
    rw [exp_eq_sum hk1, sum_range_succ']
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul,
      add_sub_cancel_right]
    exact L.sum_mem fun i _ => L.smul_mem _ (hp x hx _ (by omega))
  · obtain ⟨k, hk⟩ := hN _ hu
    change logOneAdd (u - 1) ∈ L
    rw [logOneAdd_eq hk, evalTrunc_eq_sum]
    refine L.sum_mem fun i _ => ?_
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_log, zero_smul]
      exact L.zero_mem
    · exact L.smul_mem _ (hp _ hu i hi)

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
`(u − id)^{n+1} = 0`, through the logarithm, is `page44_prop2_surj`. -/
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

open IsNilpotent TensorProduct in
/-- The logarithm of a unipotent algebra endomorphism is a derivation: with `Θ = log u`,
`u ∘ m = m ∘ (u ⊗ u) = m ∘ exp(Θ ⊗ 1 + 1 ⊗ Θ)` on `A ⊗ A`, and the Proposition of pp. 39–41
(`page39`) turns it into `Θ ∘ m = m ∘ (Θ ⊗ 1 + 1 ⊗ Θ)`. -/
theorem logOneAdd_leibniz {u : Module.End ℚ A} (hmul : ∀ x y, u (x * y) = u x * u y)
    (hu : IsNilpotent (u - 1)) (x y : A) :
    logOneAdd (u - 1) (x * y) = x * logOneAdd (u - 1) y + logOneAdd (u - 1) x * y := by
  set Θ := logOneAdd (u - 1)
  have hΘ : IsNilpotent Θ := by obtain ⟨k, hk⟩ := hu; exact ⟨k, logOneAdd_pow hk⟩
  have heΘ : exp Θ = u := by rw [exp_logOneAdd hu, add_sub_cancel]
  let DL : Module.End ℚ (A ⊗[ℚ] A) := Θ.lTensor A
  let DR : Module.End ℚ (A ⊗[ℚ] A) := Θ.rTensor A
  have hL : IsNilpotent DL := hΘ.map (Module.End.lTensorAlgHom ℚ A A)
  have hR : IsNilpotent DR := hΘ.map (Module.End.rTensorAlgHom ℚ A A)
  have hc : Commute DL DR := by ext; simp [DL, DR]
  have hD : IsNilpotent (DL + DR) := hc.isNilpotent_add hL hR
  have h4 : LinearMap.mul' ℚ A ∘ₗ exp (DL + DR) = exp Θ ∘ₗ LinearMap.mul' ℚ A := by
    have h₂ : exp DL = (exp Θ).lTensor A := (hΘ.map_exp (Module.End.lTensorAlgHom ℚ A A)).symm
    have h₃ : exp DR = (exp Θ).rTensor A := (hΘ.map_exp (Module.End.rTensorAlgHom ℚ A A)).symm
    rw [exp_add_of_commute hc hL hR, h₂, h₃, heΘ]
    ext a b
    simp [hmul]
  have h3 := congrArg (fun F : A ⊗[ℚ] A →ₗ[ℚ] A => F (x ⊗ₜ y)) ((page39 hD hΘ _).1 h4)
  simpa [DL, DR, add_comm] using h3

open IsNilpotent in
/-- **Page 44, Proposition, 2), surjectivity.** An automorphism `u` of `A` with
`(u − id)^{n+1} = 0` is `exp Θ` for the derivation `Θ = log u`, which has `Θ^{n+1} = 0`.
With `page44_prop2`, `Θ ↦ exp Θ` is a bijection, as the page states. -/
@[montpellier "68, 44"]
theorem page44_prop2_surj (n : ℕ) (u : A ≃ₐ[ℚ] A)
    (hu : ((u : Module.End ℚ A) - 1) ^ (n + 1) = 0) :
    ∃ Θ : Derivation ℚ A A, (Θ : Module.End ℚ A) ^ (n + 1) = 0 ∧
      exp (Θ : Module.End ℚ A) = u := by
  refine ⟨Derivation.mk' (logOneAdd ((u : Module.End ℚ A) - 1)) fun x y => ?_, ?_, ?_⟩
  · rw [logOneAdd_leibniz (fun x y => map_mul u x y) ⟨n + 1, hu⟩, smul_eq_mul, smul_eq_mul,
      mul_comm y]
  · exact logOneAdd_pow hu
  · change exp (logOneAdd ((u : Module.End ℚ A) - 1)) = u
    rw [exp_logOneAdd ⟨n + 1, hu⟩, add_sub_cancel]

theorem commute_evalTrunc_left {B : Type*} [Ring B] [Algebra ℚ B] {a b : B} (h : Commute a b)
    (k : ℕ) (f : PowerSeries ℚ) : Commute (evalTrunc k a f) b := by
  rw [evalTrunc_eq_sum]
  exact Commute.sum_left _ _ _ fun i _ => (h.pow_left i).smul_left _

open IsNilpotent in
/-- A nilpotent `Θ` commutes with an endomorphism `L` iff `exp Θ` does. -/
theorem commute_exp_iff {B : Type*} [Ring B] [Algebra ℚ B] {Θ : B} (hΘ : IsNilpotent Θ)
    (L : B) : Commute Θ L ↔ Commute (exp Θ) L := by
  obtain ⟨k, hk⟩ := hΘ
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [← evalTrunc_exp hk]
    exact commute_evalTrunc_left h k _
  · rw [← logOneAdd_exp ⟨k, hk⟩, logOneAdd]
    exact commute_evalTrunc_left (h.sub_left (Commute.one_left L)) _ _

open IsNilpotent in
/-- **Page 35, Remarques.** Let `L ⊂ 𝔸` be a `ℚ`-subspace of nilpotent elements, stable under
products. Then `1 + L` is a subgroup of `𝔸^*` (closed under products, each `u ∈ 1 + L` has an
inverse in `1 + L`); transported by `exp : L ≃ 1 + L`, the law `x ⋆ y = log(exp x exp y)` is
a law on `L` with `exp (x ⋆ y) = exp x exp y`; it is commutative iff `L` is commutative, and
then it is the addition of `L`. The margin « réciproque ? » is not formalised. -/
@[montpellier "68, 35"]
theorem page35_remarques {B : Type*} [Ring B] [Algebra ℚ B] (L : Submodule ℚ B)
    (hN : ∀ x ∈ L, IsNilpotent x) (hmul : ∀ x ∈ L, ∀ y ∈ L, x * y ∈ L) :
    (∀ u v : B, u - 1 ∈ L → v - 1 ∈ L → u * v - 1 ∈ L) ∧
    (∀ u : B, u - 1 ∈ L → ∃ w : B, w - 1 ∈ L ∧ u * w = 1 ∧ w * u = 1) ∧
    (∀ x ∈ L, ∀ y ∈ L, logOneAdd (exp x * exp y - 1) ∈ L ∧
      exp (logOneAdd (exp x * exp y - 1)) = exp x * exp y) ∧
    ((∀ x ∈ L, ∀ y ∈ L, logOneAdd (exp x * exp y - 1) = logOneAdd (exp y * exp x - 1)) ↔
      ∀ x ∈ L, ∀ y ∈ L, x * y = y * x) ∧
    (∀ x ∈ L, ∀ y ∈ L, x * y = y * x → logOneAdd (exp x * exp y - 1) = x + y) := by
  have hp : ∀ x ∈ L, ∀ n, 1 ≤ n → x ^ n ∈ L := fun x hx n hn => by
    induction n with
    | zero => omega
    | succ n ih =>
      rcases Nat.eq_zero_or_pos n with rfl | h
      · rwa [zero_add, pow_one]
      · rw [_root_.pow_succ]
        exact hmul _ (ih h) _ hx
  have hB := page35_subspace L hN hp
  have hprod : ∀ u v : B, u - 1 ∈ L → v - 1 ∈ L → u * v - 1 ∈ L := fun u v hu hv => by
    have e : u * v - 1 = (u - 1) + (v - 1) + (u - 1) * (v - 1) := by
      simp only [sub_mul, mul_sub, one_mul, mul_one]
      abel
    rw [e]
    exact L.add_mem (L.add_mem hu hv) (hmul _ hu _ hv)
  have hexp : ∀ x ∈ L, exp x - 1 ∈ L := fun x hx => hB.1 hx
  have hlog : ∀ x ∈ L, ∀ y ∈ L, logOneAdd (exp x * exp y - 1) ∈ L ∧
      exp (logOneAdd (exp x * exp y - 1)) = exp x * exp y := fun x hx y hy => by
    have hu := hprod _ _ (hexp x hx) (hexp y hy)
    obtain ⟨z, hz, hez⟩ := hB.2.2 hu
    refine ⟨?_, page35_bijective.2.2 _ (hN _ hu)⟩
    rw [← hez, logOneAdd_exp (hN z hz)]
    exact hz
  have hadd : ∀ x ∈ L, ∀ y ∈ L, x * y = y * x → logOneAdd (exp x * exp y - 1) = x + y :=
    fun x hx y hy h => by
      have hc : Commute x y := h
      rw [← exp_add_of_commute hc (hN x hx) (hN y hy),
        logOneAdd_exp (hc.isNilpotent_add (hN x hx) (hN y hy))]
  refine ⟨hprod, fun u hu => ?_, hlog, ⟨fun h x hx y hy => ?_, fun h x hx y hy => ?_⟩, hadd⟩
  · obtain ⟨x, hx, rfl⟩ := hB.2.2 hu
    have hc : Commute x (-x) := (Commute.refl x).neg_right
    refine ⟨exp (-x), hexp _ (L.neg_mem hx), ?_, ?_⟩
    · rw [← exp_add_of_commute hc (hN x hx) (hN _ (L.neg_mem hx)), add_neg_cancel, exp_zero]
    · rw [← exp_add_of_commute hc.symm (hN _ (L.neg_mem hx)) (hN x hx), neg_add_cancel,
        exp_zero]
  · have he : exp x * exp y = exp y * exp x := by
      rw [← (hlog x hx y hy).2, ← (hlog y hy x hx).2, h x hx y hy]
    have h1 : Commute x (exp y) := (commute_exp_iff (hN x hx) (exp y)).2 he
    exact ((commute_exp_iff (hN y hy) x).2 h1.symm).eq.symm
  · rw [hadd x hx y hy (h x hx y hy), hadd y hy x hx (h y hy x hx), add_comm]

section Examples

open IsNilpotent

variable {K : Type*} [CommRing K]

/-- In a `K`-algebra, `(I • 𝔸)(I' • 𝔸) ⊆ (I I') • 𝔸`. -/
theorem mul_mem_smul_top {B : Type*} [Ring B] [Algebra K B] {I I' : Ideal K} {x y : B}
    (hx : x ∈ I • (⊤ : Submodule K B)) (hy : y ∈ I' • (⊤ : Submodule K B)) :
    x * y ∈ (I * I') • (⊤ : Submodule K B) := by
  refine Submodule.smul_induction_on hx (fun r hr a _ => ?_) fun x₁ x₂ h₁ h₂ => ?_
  · refine Submodule.smul_induction_on hy (fun s hs b _ => ?_) fun y₁ y₂ h₁ h₂ => ?_
    · rw [smul_mul_smul_comm]
      exact Submodule.smul_mem_smul (Ideal.mul_mem_mul hr hs) trivial
    · rw [mul_add]
      exact Submodule.add_mem _ h₁ h₂
  · rw [add_mul]
    exact Submodule.add_mem _ h₁ h₂

/-- In a `K`-algebra, an element of `I • 𝔸` with `I` a nilpotent ideal is nilpotent. -/
theorem isNilpotent_of_mem_smul_top {B : Type*} [Ring B] [Algebra K B] {I : Ideal K}
    (hI : IsNilpotent I) {x : B} (hx : x ∈ I • (⊤ : Submodule K B)) : IsNilpotent x := by
  obtain ⟨n, hn⟩ := hI
  have hp : ∀ k, x ^ (k + 1) ∈ I ^ (k + 1) • (⊤ : Submodule K B) := fun k => by
    induction k with
    | zero => rwa [zero_add, pow_one, pow_one]
    | succ k ih =>
      rw [_root_.pow_succ x, _root_.pow_succ I (k + 1)]
      exact mul_mem_smul_top ih hx
  refine ⟨n + 1, ?_⟩
  have h := hp n
  rw [_root_.pow_succ, hn, zero_mul, Ideal.zero_eq_bot, Submodule.bot_smul] at h
  exact (Submodule.mem_bot K).1 h

/-- An element of `J • 𝔸`, `J` a nil ideal, lies in `I • 𝔸` for a nilpotent ideal `I`. -/
theorem exists_nilpotent_of_mem_smul_top {B : Type*} [Ring B] [Algebra K B] {J : Ideal K}
    (hJ : ∀ j ∈ J, IsNilpotent j) {x : B} (hx : x ∈ J • (⊤ : Submodule K B)) :
    ∃ I : Ideal K, IsNilpotent I ∧ x ∈ I • (⊤ : Submodule K B) := by
  refine Submodule.smul_induction_on hx (fun r hr a _ => ?_) fun x₁ x₂ h₁ h₂ => ?_
  · obtain ⟨n, hn⟩ := hJ r hr
    refine ⟨Ideal.span {r}, ⟨n, ?_⟩, Submodule.smul_mem_smul (Ideal.mem_span_singleton_self r)
      trivial⟩
    simp [Ideal.span_singleton_pow, hn]
  · obtain ⟨I₁, ⟨n₁, hn₁⟩, hx₁⟩ := h₁
    obtain ⟨I₂, ⟨n₂, hn₂⟩, hx₂⟩ := h₂
    refine ⟨I₁ ⊔ I₂, ⟨n₁ + n₂, ?_⟩, Submodule.add_mem _
      (Submodule.smul_mono_left le_sup_left hx₁) (Submodule.smul_mono_left le_sup_right hx₂)⟩
    rw [Ideal.zero_eq_bot]
    refine le_bot_iff.1 (Ideal.sup_pow_add_le_pow_sup_pow.trans ?_)
    simp [hn₁, hn₂]

/-- **Page 35, Exemple 1.** `K` a commutative `ℚ`-algebra, `𝔸` a `K`-algebra, `J` a nil
ideal of `K`: `J𝔸` satisfies the conditions of the Remarques (nilpotent elements, stable under
products), whence `exp : J𝔸 ≃ 1 + J𝔸`; and (NB) with `α : 𝔸 → 𝔸 / J𝔸` the canonical map,
`J𝔸 = {x ∣ α x = 0}` and `1 + J𝔸 = {x ∣ α x = 1}`. The identification
`𝔸 / J𝔸 = 𝔸 ⊗_K K/J` is not formalised. -/
@[montpellier "68, 35"]
theorem page35_ex1 {B : Type*} [Algebra ℚ K] [Ring B] [Algebra K B] [Algebra ℚ B]
    [IsScalarTower ℚ K B] (J : Ideal K) (hJ : ∀ j ∈ J, IsNilpotent j) :
    (∀ x ∈ J • (⊤ : Submodule K B), IsNilpotent x) ∧
    (∀ x ∈ J • (⊤ : Submodule K B), ∀ y ∈ J • (⊤ : Submodule K B),
      x * y ∈ J • (⊤ : Submodule K B)) ∧
    Set.BijOn exp {x : B | x ∈ J • (⊤ : Submodule K B)}
      {u | u - 1 ∈ J • (⊤ : Submodule K B)} ∧
    (∀ x : B, x ∈ J • (⊤ : Submodule K B) ↔ (J • (⊤ : Submodule K B)).mkQ x = 0) ∧
    ∀ x : B, x - 1 ∈ J • (⊤ : Submodule K B) ↔
      (J • (⊤ : Submodule K B)).mkQ x = (J • (⊤ : Submodule K B)).mkQ 1 := by
  have hN : ∀ x ∈ J • (⊤ : Submodule K B), IsNilpotent x := fun x hx => by
    obtain ⟨I, hI, hxI⟩ := exists_nilpotent_of_mem_smul_top hJ hx
    exact isNilpotent_of_mem_smul_top hI hxI
  have hmul : ∀ x ∈ J • (⊤ : Submodule K B), ∀ y ∈ J • (⊤ : Submodule K B),
      x * y ∈ J • (⊤ : Submodule K B) := fun x hx y hy =>
    Submodule.smul_mono_left Ideal.mul_le_right (mul_mem_smul_top hx hy)
  let L := (J • (⊤ : Submodule K B)).restrictScalars ℚ
  have hp : ∀ x ∈ L, ∀ n, 1 ≤ n → x ^ n ∈ L := fun x hx n hn => by
    induction n with
    | zero => omega
    | succ n ih =>
      rcases Nat.eq_zero_or_pos n with rfl | h
      · rwa [zero_add, pow_one]
      · rw [_root_.pow_succ]
        exact hmul _ (ih h) _ hx
  refine ⟨hN, hmul, page35_subspace L hN hp, fun x => ?_, fun x => ?_⟩
  · rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  · rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]

/-- **Page 35, Exemple 2.** `K` a commutative `ℚ`-algebra, `J` a nilpotent ideal of `K`, `M`
a `K`-module, `L = {u ∈ End_K(M) ∣ u(M) ⊂ JM}`: the elements of `L` are nilpotent and
`exp : L ≃ 1 + L`, `1 + L = {u ∣ (u − 1)(M) ⊂ JM}`. The descriptions through
`u ⊗_K K/J` are not formalised. -/
@[montpellier "68, 35"]
theorem page35_ex2 {M : Type*} [Algebra ℚ K] [AddCommGroup M] [Module K M] [Module ℚ M]
    [IsScalarTower ℚ K M] (J : Ideal K) (hJ : IsNilpotent J) :
    (∀ u : Module.End K M, (∀ m, u m ∈ J • (⊤ : Submodule K M)) → IsNilpotent u) ∧
    Set.BijOn exp {u : Module.End K M | ∀ m, u m ∈ J • (⊤ : Submodule K M)}
      {u | ∀ m, (u - 1) m ∈ J • (⊤ : Submodule K M)} := by
  obtain ⟨n, hn⟩ := hJ
  have hN : ∀ u : Module.End K M, (∀ m, u m ∈ J • (⊤ : Submodule K M)) → IsNilpotent u :=
    fun u hu => by
      have hk : ∀ k m, (u ^ k) m ∈ J ^ k • (⊤ : Submodule K M) := fun k => by
        induction k with
        | zero => exact fun m => by simp
        | succ k ih =>
          intro m
          rw [_root_.pow_succ' u k, mul_apply_eq_comp, _root_.pow_succ J k, Submodule.mul_smul]
          refine Submodule.smul_induction_on (ih m) (fun r hr a _ => ?_) fun x₁ x₂ h₁ h₂ => ?_
          · rw [map_smul]
            exact Submodule.smul_mem_smul hr (hu a)
          · rw [map_add]
            exact Submodule.add_mem _ h₁ h₂
      refine ⟨n, LinearMap.ext fun m => ?_⟩
      have h := hk n m
      rw [hn, Ideal.zero_eq_bot, Submodule.bot_smul] at h
      exact (Submodule.mem_bot K).1 h
  let L : Submodule ℚ (Module.End K M) :=
    { carrier := {u | ∀ m, u m ∈ J • (⊤ : Submodule K M)}
      add_mem' := fun hu hv m => Submodule.add_mem _ (hu m) (hv m)
      zero_mem' := fun _ => Submodule.zero_mem _
      smul_mem' := fun q u hu m => by
        change q • u m ∈ _
        rw [← algebraMap_smul K q]
        exact Submodule.smul_mem _ _ (hu m) }
  have hp : ∀ u ∈ L, ∀ k, 1 ≤ k → u ^ k ∈ L := fun u hu k hk m => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [_root_.pow_succ', mul_apply_eq_comp]
    exact hu _
  exact ⟨hN, page35_subspace L hN hp⟩

open TensorProduct in
/-- **Page 35, Exemple 2, the descriptions through `K₀ = K/J`.** For `u ∈ End_K(M)`:
`u ⊗_K K₀ = 0` iff `u(M) ⊂ JM`, and `u ⊗_K K₀ = id_{M₀}` iff `(u − 1)(M) ⊂ JM`; so
`L = {u ∣ u ⊗_K K₀ = 0} = {u ∣ u(M) ⊂ JM}` and `1 + L = {u ∣ u ⊗_K K₀ = id}`. -/
@[montpellier "68, 35"]
theorem page35_ex2_tensor {M : Type*} [AddCommGroup M] [Module K M] (J : Ideal K)
    (u : Module.End K M) :
    (u.rTensor (K ⧸ J) = 0 ↔ ∀ m, u m ∈ J • (⊤ : Submodule K M)) ∧
    (u.rTensor (K ⧸ J) = LinearMap.id ↔ ∀ m, (u - 1) m ∈ J • (⊤ : Submodule K M)) := by
  have key : ∀ v : Module.End K M,
      v.rTensor (K ⧸ J) = 0 ↔ ∀ m, v m ∈ J • (⊤ : Submodule K M) := fun v => by
    let e := tensorQuotEquivQuotSMul M J
    constructor
    · intro h m
      have h1 := LinearMap.congr_fun h (m ⊗ₜ Ideal.Quotient.mk J 1)
      rw [LinearMap.rTensor_tmul, LinearMap.zero_apply] at h1
      have h2 := congrArg e h1
      rw [tensorQuotEquivQuotSMul_tmul_mk, map_zero, one_smul] at h2
      exact (Submodule.Quotient.mk_eq_zero _).1 h2
    · intro h
      refine TensorProduct.ext' fun m c => ?_
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
      rw [LinearMap.rTensor_tmul, LinearMap.zero_apply]
      refine e.injective ?_
      rw [tensorQuotEquivQuotSMul_tmul_mk, map_zero]
      exact (Submodule.Quotient.mk_eq_zero _).2 (Submodule.smul_mem _ r (h m))
  refine ⟨key u, ?_⟩
  rw [← key, LinearMap.rTensor_sub, sub_eq_zero]
  change _ ↔ _ = (LinearMap.id : Module.End K M).rTensor (K ⧸ J)
  rw [LinearMap.rTensor_id]

end Examples

open IsNilpotent in
/-- **Page 45, second Corollary.** Let `A` be a `K`-algebra and `u = exp Θ` for a nilpotent
derivation `Θ` of `A`. Then `u` is a `K`-automorphism iff `Θ` is a `K`-derivation. The page
takes `K` a `ℚ`-algebra; any commutative ring `K` will do. -/
@[montpellier "68, 45"]
theorem page45_cor_K {K : Type*} [CommRing K] [Algebra K A] (Θ : Derivation ℚ A A)
    (hΘ : IsNilpotent (Θ : Module.End ℚ A)) :
    (∃ σ : A ≃ₐ[K] A, ∀ x, σ x = exp (Θ : Module.End ℚ A) x) ↔
      ∃ D : Derivation K A A, ∀ x, D x = Θ x := by
  have key : ∀ a : A, (∀ x, Θ (a * x) = a * Θ x) ↔
      ∀ x, exp (Θ : Module.End ℚ A) (a * x) = a * exp (Θ : Module.End ℚ A) x := fun a => by
    have := commute_exp_iff hΘ (LinearMap.mulLeft ℚ a)
    simp only [Commute, SemiconjBy, LinearMap.ext_iff, mul_apply_eq_comp,
      LinearMap.mulLeft_apply] at this
    exact this
  obtain ⟨k, hk⟩ := hΘ
  have hk' : (Θ : Module.End ℚ A) ^ (k + 1) = 0 := by rw [_root_.pow_succ, hk, zero_mul]
  obtain ⟨h1, hmul, hbij, -⟩ := (page44_prop2 (A := A) k).1 Θ hk'
  refine ⟨fun ⟨σ, hσ⟩ => ?_, fun ⟨D, hD⟩ => ?_⟩
  · have hc : ∀ (c : K) (x : A), Θ (c • x) = c • Θ x := fun c x => by
      rw [Algebra.smul_def, Algebra.smul_def]
      refine (key (algebraMap K A c)).2 (fun y => ?_) x
      rw [← hσ, ← hσ, ← Algebra.smul_def, map_smul, Algebra.smul_def]
    refine ⟨Derivation.mk' { toFun := Θ, map_add' := Θ.map_add, map_smul' := hc }
      fun x y => ?_, fun x => rfl⟩
    exact Θ.leibniz x y
  · have hc : ∀ (c : K) (x : A), exp (Θ : Module.End ℚ A) (c • x) =
        c • exp (Θ : Module.End ℚ A) x := fun c x => by
      rw [Algebra.smul_def, Algebra.smul_def]
      refine (key (algebraMap K A c)).1 (fun y => ?_) x
      rw [← hD, ← hD, ← Algebra.smul_def, D.map_smul, Algebra.smul_def]
    let f : A →ₐ[K] A :=
      { toFun := ⇑(exp (Θ : Module.End ℚ A) : Module.End ℚ A)
        map_one' := h1
        map_mul' := hmul
        map_zero' := map_zero _
        map_add' := fun x y => map_add _ x y
        commutes' := fun c => by
          rw [Algebra.algebraMap_eq_smul_one, hc, h1] }
    exact ⟨AlgEquiv.ofBijective f hbij, fun x => rfl⟩

end Automorphisms

end Grothendieck.Folder68Exponentials
