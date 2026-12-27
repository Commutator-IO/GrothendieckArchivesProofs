/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
import Grothendieck.Attr

/-!
# Folder 10, pages 142–188: representation rings, and the representations of `𝔾_a`

Pages 142–149 set up, for finite groups, the categories `A^G` of representations, restriction
`A^u`, induction `I^u`, the induction product `M * M' = I^{u_{p,q}}(M ⊠ M')` and the rings
`A(G)`; pages 150–151 compute `A(T)` for a torus; pages 180–190 study the indecomposable classes
and the representations of `𝔾_a = k` and `𝔾_m = k^*`.

Several formulas of pp. 143–149 contradict Mackey's formula. Each is refuted here on the
smallest case, with induction modelled in the standard way: `Ind_H^G M` is the space of functions
`f : G → M` with `f (h y) = h · f y` (`h ∈ H`), on which `G` acts by right translation.

## Main results

* `res_ind_sgn_ne` (p. 143 (5), p. 147 (29)): for `H = ⟨(0 1)⟩ ⊂ 𝔖₃` and `M = sgn`,
  `Res_H Ind_H^{𝔖₃} sgn` has a non-zero `H`-fixed vector, so it is not `sgn³ = M^{[G:H]}`; the
  same module is `A(u_{2,1})(sgn * 1)`, so `(29)` fails too (it would be `3 sgn`), and so does
  its module form `A^{u_{p,q}}(M * M') = (M ⊠ M')^{(p+q)!/p!q!}`, a margin of p. 143 read only by
  the second transcription.
* `ind_res_one_ne` (p. 146 (26)): for `{e} ⊂ 𝔖₂`, `I(u) A(u)(1)` is the regular representation,
  on which the generator acts non-trivially, not `2 · 1`.
* `res_ind_diag_ne` (p. 149 (iii)): for `p = 2`, `α = β = 1`, the restriction of
  `Ind_{𝔖₂ × 𝔖₂}^{𝔖₄} 1` to the diagonal `𝔖₂` is not trivial, so it is not `6 · αβ`.
* `sigma_two_nonpos`, `lemme_151_false` (p. 151, Lemme): for real numbers with `σ¹ = 0`,
  `σ² ≤ 0`; hence no family of linear forms has `σ¹ = 0` and `σ²` a non-zero square.
  `lemme_151_false_of_three_le`: for `n ≥ 3`, `σ¹ = σ² = 0` forces every form to vanish, so
  `σⁿ = 0` is never `Cⁿ` with `C ≠ 0`: the Lemme fails for every `n ≥ 2`.
* `no_trivial_summand` (p. 181): in characteristic `2`, for `V = k[ℤ/2]`, `End V ≃ V ⊗ V*` has no
  direct summand isomorphic to the trivial representation: `i * ǐ` need not contain `e`.
* `poly_char_eq_one` (p. 184): a non-zero polynomial `P` over an infinite field with
  `P(x + y) = P(x) P(y)` is `1` (the page's degree argument, through leading coefficients).
* `frobRep_add`, `frobRep_inequiv`, `frobRep_not_exp` (p. 185 and the margin of p. 183): in
  characteristic `p`, `E_h(y) = (1, y^{p^h}; 0, 1)` is a representation of `(K, +)`, the `E_h` are
  pairwise inequivalent, and for `h ≥ 1` `E_h` is not of the form `y ↦ 1 + y N`: rational
  representations of `k` are not classified by nilpotent operators in characteristic `p`.
* `table_188` (p. 188): with `ξ E_k = E_{k+1} + E_{k-1}` (Clebsch–Gordan, `xi_tensor_string`
  of `Folder10` at `p = 0`), `ξ⁴ = 2E₁ + 3E₃ + E₅` and `E₅ = ξ⁴ - 3ξ² + 1`, not `+ 5`.
* `res_comp`, `tensor_eq_res_diag` (p. 142 (1)–(3)) and `res_inner_iso` (p. 147 (27), the `A`
  half): restriction is contravariant, `M ⊗ M' = A^Δ(M ⊠ M')`, and restriction along an inner
  automorphism is isomorphic to the identity.

## Not formalised

Transitivity of induction, the induction product and its associativity, the functors `T^n`,
the rings `A(G)` as Grothendieck groups (Krull–Schmidt), Chern rings, `A(T)` and its completion;
the passage from the module-level counterexamples above to classes in `A(G)` (it needs
Krull–Schmidt, or characters in characteristic `0`).

## References

* A. Grothendieck, cote 10, pp. 142–151, 180–188; modernised reading
  `transcripts/10/10.modern.tex`
* D. J. Benson, J. F. Carlson, *Nilpotent elements in the Green ring*, J. Algebra 104 (1986).
-/

@[expose] public section

namespace Grothendieck.Folder10.RepresentationRings

open Equiv

section Mackey

/-- The right regular action on functions: `(g · f)(y) = f (y g)`. -/
def rt {G : Type*} [Group G] (g : G) : (G → ℚ) →ₗ[ℚ] (G → ℚ) :=
  LinearMap.funLeft ℚ ℚ (fun y => y * g)

@[simp]
lemma rt_apply {G : Type*} [Group G] (g : G) (f : G → ℚ) (y : G) : rt g f y = f (y * g) := rfl

/-- The transposition `(0 1)` of `𝔖₃`. -/
def s3 : Perm (Fin 3) := swap 0 1

/-- `Ind_H^{𝔖₃} sgn` for `H = {1, (0 1)}`: functions with `f ((0 1) y) = - f y`. -/
def indSgn : Submodule ℚ (Perm (Fin 3) → ℚ) where
  carrier := {f | ∀ y, f (s3 * y) = - f y}
  add_mem' {f g} hf hg y := by simp [hf y, hg y]; ring
  zero_mem' y := by simp
  smul_mem' c f hf y := by simp [hf y]

/-- The action of `(0 1) ∈ H` on `Ind_H^{𝔖₃} sgn`. -/
def indSgnAct : indSgn →ₗ[ℚ] indSgn :=
  (rt s3).restrict fun f hf y => by
    simp only [rt_apply]
    rw [mul_assoc]
    exact hf (y * s3)

/-- An `H`-fixed vector of `Ind_H^{𝔖₃} sgn`, supported on the double coset of `(0 2)`. -/
def wSgn (y : Perm (Fin 3)) : ℚ :=
  if y = swap 0 2 ∨ y = swap 0 2 * s3 then 1
  else if y = s3 * swap 0 2 ∨ y = s3 * swap 0 2 * s3 then -1 else 0

lemma wSgn_mem : wSgn ∈ indSgn := by
  intro y; unfold wSgn s3; revert y; decide

lemma wSgn_fixed (y : Perm (Fin 3)) : wSgn (y * s3) = wSgn y := by
  unfold wSgn s3; revert y; decide

/-- Page 143, (5) (and p. 147, (29) with `p = 2`, `q = 1`, `α = sgn`, `β = 1`): the claim
`A^u I^u(M) ≃ M^{[G' : G]}` fails for `G = ⟨(0 1)⟩ ⊂ 𝔖₃`, `M = sgn`: there is no isomorphism of
`G`-modules from `Res Ind sgn` onto `sgn³` (on which `(0 1)` acts by `-1`), since the former has a
non-zero fixed vector. By Mackey, `Res Ind sgn = 1 + 2 sgn`. The same module is
`A^{u_{2,1}}(sgn * 1)`, so (29) of p. 147 fails, and with it the module form of (29) written in a
margin of p. 143 (second transcription only). -/
@[montpellier "10, 143, 147"]
theorem res_ind_sgn_ne :
    ¬ ∃ e : indSgn ≃ₗ[ℚ] (Fin 3 → ℚ), ∀ f, e (indSgnAct f) = - e f := by
  rintro ⟨e, he⟩
  set w : indSgn := ⟨wSgn, wSgn_mem⟩
  have hw : indSgnAct w = w := Subtype.ext (funext wSgn_fixed)
  have h0 : e w = 0 := by
    have := he w
    rw [hw] at this
    have h2 : (2 : ℚ) • e w = 0 := by rw [two_smul]; nth_rewrite 1 [this]; exact neg_add_cancel _
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  have : w = 0 := e.injective (h0.trans e.map_zero.symm)
  have h1 := congrArg (fun f : indSgn => (f : Perm (Fin 3) → ℚ) (swap 0 2)) this
  simp [w, wSgn] at h1

/-- Page 146, (26): for `u : {e} → 𝔖₂`, `I(u) A(u)(1)` is the regular representation
`Ind_{e}^{𝔖₂} 1 = ℚ^{𝔖₂}`; it is not `2 · 1`: no isomorphism onto `ℚ²` with trivial action. -/
@[montpellier "10, 146"]
theorem ind_res_one_ne :
    ¬ ∃ e : (Perm (Fin 2) → ℚ) ≃ₗ[ℚ] (Fin 2 → ℚ), ∀ f, e (rt (swap 0 1) f) = e f := by
  rintro ⟨e, he⟩
  set δ : Perm (Fin 2) → ℚ := fun y => if y = 1 then 1 else 0
  have := e.injective (he δ)
  have h1 := congrFun this 1
  simp [δ] at h1

/-- The subgroup `𝔖₂ × 𝔖₂ = {1, (0 1), (2 3), (0 1)(2 3)}` of `𝔖₄`. -/
def h22 : Finset (Perm (Fin 4)) := {1, swap 0 1, swap 2 3, swap 0 1 * swap 2 3}

/-- `Ind_{𝔖₂ × 𝔖₂}^{𝔖₄} 1`: functions invariant under left translation by `𝔖₂ × 𝔖₂`. -/
def indOne : Submodule ℚ (Perm (Fin 4) → ℚ) where
  carrier := {f | ∀ h ∈ h22, ∀ y, f (h * y) = f y}
  add_mem' {f g} hf hg h hh y := by simp [hf h hh y, hg h hh y]
  zero_mem' h _ y := by simp
  smul_mem' c f hf h hh y := by simp [hf h hh y]

/-- The diagonal element `u₂((0 1)) = (0 1)(2 3)`. -/
def dg : Perm (Fin 4) := swap 0 1 * swap 2 3

/-- The action of the diagonal `𝔖₂` on `Ind_{𝔖₂ × 𝔖₂}^{𝔖₄} 1`. -/
def indOneAct : indOne →ₗ[ℚ] indOne :=
  (rt dg).restrict fun f hf h hh y => by
    simp only [rt_apply]
    rw [mul_assoc]
    exact hf h hh (y * dg)

/-- The indicator of the coset `(𝔖₂ × 𝔖₂)·(1 2)`. -/
def wOne (y : Perm (Fin 4)) : ℚ := if y * swap 1 2 ∈ h22 then 1 else 0

lemma wOne_mem : wOne ∈ indOne := by
  intro h hh y
  unfold wOne
  revert h y
  unfold h22
  decide

lemma wOne_moved : wOne (swap 1 2 * dg) ≠ wOne (swap 1 2) := by
  unfold wOne dg h22; decide

/-- Page 149, (iii): `(2p)!/(p!)² αβ = A(u_p)(α * β)` fails for `p = 2`, `α = β = 1`: the
restriction of `Ind_{𝔖₂ × 𝔖₂}^{𝔖₄} 1` to the diagonal `𝔖₂` is not the trivial module `6 · 1`,
since `(0 1)(2 3)` moves a vector. (It is `4 + 2 sgn`.) -/
@[montpellier "10, 149"]
theorem res_ind_diag_ne :
    ¬ ∃ e : indOne ≃ₗ[ℚ] (Fin 6 → ℚ), ∀ f, e (indOneAct f) = e f := by
  rintro ⟨e, he⟩
  set w : indOne := ⟨wOne, wOne_mem⟩
  have := e.injective (he w)
  have h1 := congrArg (fun f : indOne => (f : Perm (Fin 4) → ℚ) (swap 1 2)) this
  exact wOne_moved h1

end Mackey

section Lemme151

/-- The second elementary symmetric function `σ² = ∑_{i < j} aᵢ aⱼ`. -/
def sigma2 {N : ℕ} (a : Fin N → ℝ) : ℝ := ∑ i, ∑ j, if i < j then a i * a j else 0

lemma sq_sum_eq {N : ℕ} (a : Fin N → ℝ) :
    (∑ i, a i) ^ 2 = 2 * sigma2 a + ∑ i, a i ^ 2 := by
  have hsplit : ∀ i j, a i * a j = (if i < j then a i * a j else 0) +
      (if j < i then a j * a i else 0) + (if i = j then a i ^ 2 else 0) := by
    intro i j
    rcases lt_trichotomy i j with h | rfl | h
    · simp only [h, h.not_gt, h.ne, ↓reduceIte, add_zero]
    · simp only [lt_irrefl, ↓reduceIte, zero_add]; ring
    · simp only [h, h.not_gt, h.ne', ↓reduceIte, zero_add, add_zero]; ring
  have hdiag : ∀ i, ∑ j, (if i = j then a i ^ 2 else 0) = a i ^ 2 := by
    intro i; exact Fintype.sum_ite_eq i (fun _ => a i ^ 2)
  rw [sq, Finset.sum_mul_sum]
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hsplit i j]
  simp_rw [Finset.sum_add_distrib, hdiag]
  rw [Finset.sum_comm (f := fun i j => if j < i then a j * a i else 0)]
  unfold sigma2
  ring

/-- If `σ¹ = ∑ aᵢ = 0` then `σ² = -½ ∑ aᵢ² ≤ 0`. -/
theorem sigma_two_nonpos {N : ℕ} (a : Fin N → ℝ) (h : ∑ i, a i = 0) : sigma2 a ≤ 0 := by
  have := sq_sum_eq a
  rw [h] at this
  have hpos : 0 ≤ ∑ i, a i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  linarith

/-- Page 151, Lemme, for `n = 2`: given linear forms `α¹, …, α^N` on a real vector space with
`σ¹ = 0`, `σ²` cannot be the square of a non-zero form `C`. So the Lemme is false for genuine
families of forms (it holds for virtual families, which is all the density of p. 150 needs). -/
@[montpellier "10, 151"]
theorem lemme_151_false {E : Type*} [AddCommGroup E] [Module ℝ E] (C : E →ₗ[ℝ] ℝ) (hC : C ≠ 0)
    {N : ℕ} (α : Fin N → E →ₗ[ℝ] ℝ) (h1 : ∑ i, α i = 0) :
    ¬ ∀ x, sigma2 (fun i => α i x) = C x ^ 2 := by
  intro h2
  obtain ⟨x, hx⟩ : ∃ x, C x ≠ 0 := by
    by_contra! hc
    exact hC (LinearMap.ext hc)
  have hs : ∑ i, α i x = 0 := by
    have := LinearMap.congr_fun h1 x
    simpa [LinearMap.sum_apply] using this
  have := sigma_two_nonpos (fun i => α i x) hs
  rw [h2 x] at this
  exact hx (pow_eq_zero_iff (n := 2) two_ne_zero |>.mp (le_antisymm this (sq_nonneg _)))

/-- Page 151, Lemme, for `n ≥ 3`: if `σ¹ = σ² = 0` (part of `σ¹ = ⋯ = σⁿ⁻¹ = 0`) then every
`αⁱ` vanishes (`∑ (αⁱ)² = (σ¹)² - 2σ² = 0`), so `σⁿ = 0`, never `Cⁿ` with `C ≠ 0`. With
`lemme_151_false` (`n = 2`) the Lemme fails for every `n ≥ 2` with genuine forms. -/
@[montpellier "10, 151"]
theorem lemme_151_false_of_three_le {E : Type*} [AddCommGroup E] [Module ℝ E]
    (C : E →ₗ[ℝ] ℝ) (hC : C ≠ 0) {n : ℕ} (hn : 3 ≤ n) {N : ℕ} (α : Fin N → E →ₗ[ℝ] ℝ)
    (h1 : ∑ i, α i = 0) (h2 : ∀ x, sigma2 (fun i => α i x) = 0) :
    ¬ ∀ x, (Finset.univ.val.map fun i => α i x).esymm n = C x ^ n := by
  intro hn'
  obtain ⟨x, hx⟩ : ∃ x, C x ≠ 0 := by
    by_contra! hc
    exact hC (LinearMap.ext hc)
  have hs : ∑ i, α i x = 0 := by
    have := LinearMap.congr_fun h1 x
    simpa [LinearMap.sum_apply] using this
  have hsq := sq_sum_eq (fun i => α i x)
  rw [hs, h2 x] at hsq
  have hz : ∀ i, α i x = 0 := fun i => by
    have hle : α i x ^ 2 ≤ ∑ j, α j x ^ 2 :=
      Finset.single_le_sum (f := fun j => α j x ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    exact pow_eq_zero_iff (n := 2) two_ne_zero |>.mp (by nlinarith [sq_nonneg (α i x)])
  have hmap : (Finset.univ.val.map fun i => α i x) =
      (Finset.univ.val.map fun i => α i x).map ((0 : ℝ) • ·) := by
    rw [Multiset.map_map]
    exact Multiset.map_congr rfl fun i _ => by simp [hz i]
  have h0 : (Finset.univ.val.map fun i => α i x).esymm n = 0 := by
    rw [hmap, ← Multiset.pow_smul_esymm, zero_pow (by omega), zero_smul]
  rw [hn' x] at h0
  exact hx (pow_eq_zero_iff (by omega) |>.mp h0)

end Lemme151

section TrivialSummand

/-- The swap matrix, the generator of `ℤ/2` acting on `k[ℤ/2] = k²`. -/
def swapM : Matrix (Fin 2) (Fin 2) (ZMod 2) := !![0, 1; 1, 0]

/-- Finite check: an invariant matrix and an invariant linear form given by coefficients `b` are
orthogonal. -/
lemma trivial_summand_check : ∀ A b : Matrix (Fin 2) (Fin 2) (ZMod 2),
    swapM * A * swapM = A →
    (∀ X : Matrix (Fin 2) (Fin 2) (ZMod 2),
      ∑ i, ∑ j, b i j * (swapM * X * swapM) i j = ∑ i, ∑ j, b i j * X i j) →
    ∑ i, ∑ j, b i j * A i j = 0 := by
  unfold swapM; decide

/-- Page 181: in characteristic `2`, for `V = k[ℤ/2]`, the representation `End V ≃ V ⊗ V*`
(conjugation by the generator) has no direct summand isomorphic to the trivial representation:
for every invariant `A` (a map `k → End V`) and every invariant linear form `φ` (a map
`End V → k`), `φ A = 0`. So `i * ǐ` need not have a component along `e` (Benson–Carlson: it does
iff `p ∤ dim V`). -/
@[montpellier "10, 181"]
theorem no_trivial_summand (A : Matrix (Fin 2) (Fin 2) (ZMod 2)) (hA : swapM * A * swapM = A)
    (φ : Matrix (Fin 2) (Fin 2) (ZMod 2) →ₗ[ZMod 2] ZMod 2)
    (hφ : ∀ X, φ (swapM * X * swapM) = φ X) : φ A = 0 := by
  have hrep : ∀ X : Matrix (Fin 2) (Fin 2) (ZMod 2),
      φ X = ∑ i, ∑ j, φ (Matrix.single i j 1) * X i j := by
    intro X
    conv_lhs => rw [Matrix.matrix_eq_sum_single X]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [show Matrix.single i j (X i j) = X i j • Matrix.single i j (1 : ZMod 2) by
      rw [Matrix.smul_single, smul_eq_mul, mul_one], map_smul, smul_eq_mul, mul_comm]
  rw [hrep]
  exact trivial_summand_check A _ hA fun X => by rw [← hrep, ← hrep, hφ]

end TrivialSummand

section Additive

open Polynomial

/-- Page 184: a non-zero polynomial `P` over an infinite field with `P(x + y) = P(x) P(y)` is the
constant `1`. On the page: if `deg P = n > 0`, `P(x + y)` has degree `n` and `P(x) P(y)` degree
`2n`; here, for each `y`, comparing leading coefficients of `P(X + y) = P(y) · P(X)`. -/
@[montpellier "10, 184"]
theorem poly_char_eq_one {K : Type*} [Field K] [Infinite K] (P : K[X]) (hP : P ≠ 0)
    (h : ∀ x y, P.eval (x + y) = P.eval x * P.eval y) : P = 1 := by
  have hy : ∀ y, P.eval y = 1 := by
    intro y
    have hcomp : P.comp (X + C y) = P * C (P.eval y) := by
      exact Polynomial.funext fun x => by simp [eval_comp, h]
    have hdeg : (X + C y).natDegree = 1 := natDegree_X_add_C y
    have hlc := congrArg leadingCoeff hcomp
    rw [leadingCoeff_comp (by rw [hdeg]; exact one_ne_zero), leadingCoeff_X_add_C, one_pow,
      mul_one, leadingCoeff_mul, leadingCoeff_C] at hlc
    have hne : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hP
    field_simp at hlc
    exact hlc.symm
  exact Polynomial.funext fun x => by simp [hy]

/-- The matrix unit `e₀₁`. -/
def e01 {K : Type*} [Field K] : Matrix (Fin 2) (Fin 2) K := Matrix.single 0 1 1

lemma e01_mul_e01 {K : Type*} [Field K] : (e01 : Matrix (Fin 2) (Fin 2) K) * e01 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [e01, Matrix.mul_apply, Fin.sum_univ_two]

lemma e01_ne_zero {K : Type*} [Field K] : (e01 : Matrix (Fin 2) (Fin 2) K) ≠ 0 := by
  intro h; have := congrFun (congrFun h 0) 1; simp [e01] at this

/-- Page 185: `E_h(y) = (1, y^{p^h}; 0, 1)`. -/
def frobRep {K : Type*} [Field K] (p h : ℕ) (y : K) : Matrix (Fin 2) (Fin 2) K :=
  1 + (y ^ p ^ h) • e01

/-- Page 185: `E_h` is a representation of `(K, +)` in characteristic `p`. -/
@[montpellier "10, 185"]
theorem frobRep_add {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] (h : ℕ)
    (x y : K) : frobRep p h (x + y) = frobRep p h x * frobRep p h y := by
  simp only [frobRep, add_pow_char_pow, add_mul, mul_add, one_mul, mul_one, smul_mul_smul,
    e01_mul_e01, smul_zero, add_zero, add_smul]
  abel

lemma pow_eq_pow_of_forall {K : Type*} [Field K] [Infinite K] {m n : ℕ}
    (h : ∀ y : K, y ^ m = y ^ n) : m = n := by
  have : (X ^ m : K[X]) = X ^ n := by
    exact Polynomial.funext fun y => by simp [h]
  simpa using congrArg natDegree this

lemma unit_conj_e01 {K : Type*} [Field K] (A N : Matrix (Fin 2) (Fin 2) K) (hA : IsUnit A)
    (a : K → K) (b : K → K) (ha1 : a 1 = 1) (hb1 : b 1 = 1)
    (hc : ∀ y, A * (1 + a y • e01) = (1 + b y • N) * A) : ∀ y, a y = b y := by
  have hAe : A * e01 = N * A := by
    have := hc 1
    rw [ha1, hb1, one_smul, one_smul, mul_add, add_mul, mul_one, one_mul] at this
    exact add_left_cancel this
  intro y
  have := hc y
  rw [mul_add, add_mul, mul_one, one_mul, Matrix.mul_smul, Matrix.smul_mul, ← hAe] at this
  have h2 : (a y - b y) • (A * e01) = 0 := by
    rw [sub_smul, add_left_cancel this, sub_self]
  have hne : A * e01 ≠ 0 := by
    intro h0
    apply e01_ne_zero (K := K)
    obtain ⟨u, rfl⟩ := hA
    have := congrArg (fun M => (↑u⁻¹ : Matrix (Fin 2) (Fin 2) K) * M) h0
    simpa [← mul_assoc] using this
  exact sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_right hne)

/-- Page 185: the `E_h` are pairwise inequivalent (over an infinite field of characteristic
`p`). -/
@[montpellier "10, 185"]
theorem frobRep_inequiv {K : Type*} [Field K] [Infinite K] (p : ℕ) [hp : Fact p.Prime]
    {h h' : ℕ} (A : Matrix (Fin 2) (Fin 2) K) (hA : IsUnit A)
    (hc : ∀ y, A * frobRep p h y = frobRep p h' y * A) : h = h' := by
  have := unit_conj_e01 A e01 hA (fun y => y ^ p ^ h) (fun y => y ^ p ^ h') (one_pow _)
    (one_pow _) hc
  exact Nat.pow_right_injective hp.out.two_le (pow_eq_pow_of_forall this)

/-- Margin « Caractéristique 0 ? » of p. 183 and p. 185: in characteristic `p`, for `h ≥ 1`,
`E_h` is isomorphic to no representation `y ↦ 1 + y N`, i.e. to no `exp(yN)` with `N` nilpotent;
so the classification of rational representations of `k` by nilpotent operators (p. 183) fails
in characteristic `p`. -/
@[montpellier "10, 183"]
theorem frobRep_not_exp {K : Type*} [Field K] [Infinite K] (p : ℕ) [hp : Fact p.Prime] {h : ℕ}
    (hh : 1 ≤ h) (A N : Matrix (Fin 2) (Fin 2) K) (hA : IsUnit A) :
    ¬ ∀ y, A * frobRep p h y = (1 + y • N) * A := by
  intro hc
  have := unit_conj_e01 A N hA (fun y => y ^ p ^ h) id (one_pow _) rfl hc
  have h1 : p ^ h = 1 := pow_eq_pow_of_forall (m := p ^ h) (n := 1) (by simpa using this)
  have h2 : p ^ 1 ≤ p ^ h := Nat.pow_le_pow_right hp.out.pos hh
  have h3 := hp.out.two_le
  rw [pow_one] at h2
  omega

end Additive

section Table

open Polynomial

/-- The classes `E_k` in `ℤ[ξ]` determined by `E₁ = 1`, `E₂ = ξ` and the Clebsch–Gordan rule
`ξ E_k = E_{k+1} + E_{k-1}`. -/
noncomputable def strE : ℕ → ℤ[X]
  | 0 => 0
  | 1 => 1
  | (k + 2) => X * strE (k + 1) - strE k

/-- Page 188, the table: `ξ² = E₁ + E₃`, `ξ³ = 2E₂ + E₄`, `ξ⁴ = 2E₁ + 3E₃ + E₅` (left column, as
on the page), `E₃ = ξ² - 1`, `E₄ = ξ³ - 2ξ`, and `E₅ = ξ⁴ - 3ξ² + 1` — not `+ 5` as written
(both transcriptions). -/
@[montpellier "10, 188"]
theorem table_188 :
    (X : ℤ[X]) ^ 2 = strE 1 + strE 3 ∧ (X : ℤ[X]) ^ 3 = 2 * strE 2 + strE 4 ∧
    (X : ℤ[X]) ^ 4 = 2 * strE 1 + 3 * strE 3 + strE 5 ∧ strE 3 = X ^ 2 - 1 ∧
    strE 4 = X ^ 3 - 2 * X ∧ strE 5 = X ^ 4 - 3 * X ^ 2 + 1 ∧
    strE 5 ≠ X ^ 4 - 3 * X ^ 2 + 5 := by
  have e0 : strE 0 = 0 := rfl
  have e1 : strE 1 = 1 := rfl
  have e2 : strE 2 = X := by
    change X * strE 1 - strE 0 = X
    rw [e1, e0, mul_one, sub_zero]
  have e3 : strE 3 = X ^ 2 - 1 := by
    change X * strE 2 - strE 1 = _
    rw [e2, e1]; ring
  have e4 : strE 4 = X ^ 3 - 2 * X := by
    change X * strE 3 - strE 2 = _
    rw [e3, e2]; ring
  have e5 : strE 5 = X ^ 4 - 3 * X ^ 2 + 1 := by
    change X * strE 4 - strE 3 = _
    rw [e4, e3]; ring
  refine ⟨?_, ?_, ?_, e3, e4, e5, ?_⟩
  · rw [e1, e3]; ring
  · rw [e2, e4]; ring
  · rw [e1, e3, e5]; ring
  · rw [e5]
    intro h
    have := congrArg (eval 0) h
    simp at this

end Table

section Restriction

variable {k : Type*} [CommRing k] {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W]
  [Module k W]

/-- Page 142, (2): restriction is contravariant, `A^{uv} = A^v A^u`. -/
@[montpellier "10, 142"]
theorem res_comp {G G' G'' : Type*} [Group G] [Group G'] [Group G'']
    (ρ : Representation k G'' V) (u : G' →* G'') (v : G →* G') :
    ρ.comp (u.comp v) = (ρ.comp u).comp v := rfl

/-- Page 142, (3): `M ⊗ M' = A^Δ(M ⊠ M')`, with `M ⊠ M'` the representation of `G × G` on
`M ⊗ M'`. -/
@[montpellier "10, 142"]
theorem tensor_eq_res_diag {G : Type*} [Group G] (ρ : Representation k G V)
    (σ : Representation k G W) :
    (Representation.tprod (ρ.comp (MonoidHom.fst G G)) (σ.comp (MonoidHom.snd G G))).comp
      ((MonoidHom.id G).prod (MonoidHom.id G)) = Representation.tprod ρ σ := rfl

/-- Page 147, (27), the `A` half: restriction along the inner automorphism `h ↦ g h g⁻¹` is
isomorphic to the identity, through `ρ(g⁻¹)`. -/
@[montpellier "10, 147"]
theorem res_inner_iso {G : Type*} [Group G] (ρ : Representation k G V) (g h : G) :
    ρ g⁻¹ ∘ₗ ρ (g * h * g⁻¹) = ρ h ∘ₗ ρ g⁻¹ := by
  rw [← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp, ← map_mul, ← map_mul]
  congr 1
  group

end Restriction

end Grothendieck.Folder10.RepresentationRings
