/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
import Grothendieck.Attr

/-!
# Folder 77: discriminants and dimensions of the orthogonal part (pp. 127–153)

« Formes quadratiques. Fibrés en drapeaux quad., groupes orthogonaux » (folder 77,
pp. 127–157) works with group schemes, isotropic flag schemes and their dimensions over an
arbitrary base, none of which Mathlib has. What is formalised here is the arithmetic the pages
carry out in coordinates.

## Main results

* Page 127, 1.: `δ'(λq) = λⁿ δ'(q)`, from `det(λM) = λⁿ det M` (`disc_smul`).
* Page 128, 2.: for `q = Σ xᵢyᵢ + z²` of rank `2ν + 1`, `δ(q) = 2(-1)^ν`, so `δ'(q) = (-1)^ν`
  (`det_std_odd`); page 131, 4.: for `q = Σ xᵢyᵢ`, `δ'(q) = δ(q) = (-1)^ν` (`det_std_even`).
  The latter is also the computation of p. 139, `δ(q) = (-1)ⁿ ω_F^{-2}` in a basis adapted to
  a Lagrangian `F` and a totally isotropic supplement.
* Page 128, (2.1)–(2.2), on points: `t · id ∈ O(q)` iff `t² = 1` when `q` takes a unit value
  (`page128_scalar`); in odd rank `t² = 1` and `det(t · id) = 1` give `t = 1` (`page128_odd`).
* Page 129, 3.: in odd rank `n = 2ν + 1`, `det(t g) = t (t²)^ν det g`, which inverts
  `(g, t) ↦ (tg, t²)` by `t = det u / λ^ν` (`det_smul_odd`).
* Pages 152–153: the dimension count, `Σ_{j<i} dᵢdⱼ = ½(d² - Σ dᵢ²)` and the formulas for
  `dim O_D(q)⁺`, `dim O_D(q)`, `dim Δ_H(q)`, `dim Δ_{d}(q)` and `n(n - 1)/2`
  (`sum_lt_mul`, `dim_formulas`). Only the arithmetic is checked: that these are the
  dimensions is the page's geometry, not formalised.
* Page 149, Corollary 2, as written (« loc. (ét) »), fails in odd rank and characteristic `2`:
  over `𝔽₂(t)`, `xy + z²` and `xy + tz²` have no isometry over any separable extension
  (`page149_fails`, through `sq_of_isometry` and `not_sq_of_isSeparable`). Page 127 e) has
  « fppf » in general, « étale » when `2` is invertible or the rank even. The corrected form for
  the standard forms: `Σ xᵢyᵢ + az²` and `Σ xᵢyᵢ + a'z²` become isometric, by an isometry fixing
  the hyperbolic part, over the fppf cover `R[s]/(s² - a/a')` (`page149_fppf`).

## Implementation notes

The standard forms are written in the basis `(x₁, y₁, …, x_ν, y_ν)` (and `z`), so that the
matrix of the polar form is block diagonal with blocks `!![0, 1; 1, 0]` (and `2` for `z`).

## References

* A. Grothendieck, folder 77 of the Montpellier archive; register `docs/registers/
  quadriques-affines/` of the edition.
-/

@[expose] public section

namespace Grothendieck.Folder77Orthogonal

open Matrix

variable {R : Type*} [CommRing R]

/-- **Page 127, 1.** Scaling a form by `λ` scales the determinant of its polar matrix by `λⁿ`,
`n` the rank: `δ'(λq) = λⁿ δ'(q)`. -/
@[montpellier "77, 127"]
theorem disc_smul {n : ℕ} (c : R) (M : Matrix (Fin n) (Fin n) R) : (c • M).det = c ^ n * M.det := by
  rw [det_smul, Fintype.card_fin]

/-- The polar matrix of `Σ xᵢyᵢ` in the basis `(x₁, y₁, …, x_ν, y_ν)`. -/
def hyp (ν : ℕ) : Matrix (Fin 2 × Fin ν) (Fin 2 × Fin ν) R := blockDiagonal fun _ => !![0, 1; 1, 0]

/-- **Page 131, 4. (and p. 139).** The standard form `q_{2ν} = Σ xᵢyᵢ` has
`δ'(q_{2ν}) = δ(q_{2ν}) = (-1)^ν`. -/
@[montpellier "77, 131"]
theorem det_std_even (ν : ℕ) :
    (hyp ν : Matrix (Fin 2 × Fin ν) (Fin 2 × Fin ν) R).det = (-1) ^ ν := by
  rw [hyp, det_blockDiagonal, det_fin_two_of, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  ring

/-- The polar matrix of `Σ xᵢyᵢ + z²`. -/
def stdOdd (ν : ℕ) : Matrix ((Fin 2 × Fin ν) ⊕ Unit) ((Fin 2 × Fin ν) ⊕ Unit) R :=
  fromBlocks (hyp ν) 0 0 (Matrix.of fun _ _ => 2)

/-- **Page 128, 2.** The standard form `q_{2ν+1} = Σ xᵢyᵢ + z²` has `δ(q) = 2(-1)^ν`, so its half
discriminant is `δ'(q_{2ν+1}) = (-1)^ν`. -/
@[montpellier "77, 128"]
theorem det_std_odd (ν : ℕ) :
    (stdOdd ν : Matrix ((Fin 2 × Fin ν) ⊕ Unit) ((Fin 2 × Fin ν) ⊕ Unit) R).det =
      2 * (-1) ^ ν := by
  rw [stdOdd, det_fromBlocks_zero₂₁, det_std_even, det_unique, Matrix.of_apply]
  ring

/-- **Page 129, 3.** In odd rank `2ν + 1`, `det(t g) = t (t²)^ν det g`: on `O'(q)`,
`(g, t) ↦ (tg, t²)` is inverted by `t = det u / λ^ν`. -/
@[montpellier "77, 129"]
theorem det_smul_odd {ν : ℕ} (t : R) (g : Matrix (Fin (2 * ν + 1)) (Fin (2 * ν + 1)) R) :
    (t • g).det = t * (t ^ 2) ^ ν * g.det := by
  rw [det_smul, Fintype.card_fin]
  ring

/-- **Page 152.** `Σ_{j<i} dᵢdⱼ = ½(d² - Σ dᵢ²)`, `d = Σ dᵢ` (the brace of the page). -/
@[montpellier "77, 152"]
theorem sum_lt_mul (dd : ℕ → ℚ) (k : ℕ) :
    ∑ i ∈ Finset.range k, ∑ j ∈ Finset.range i, dd i * dd j =
      ((∑ i ∈ Finset.range k, dd i) ^ 2 - ∑ i ∈ Finset.range k, dd i ^ 2) / 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, Finset.sum_range_succ (fun i => dd i ^ 2),
      ← Finset.mul_sum]
    ring

/-- **Pages 152–153, the dimension count.** With `dᵢ = rg Rᵢ`, `d = Σ dᵢ`, `ρ = rg Q`,
`N = 2d + ρ`: `dim Σ₀ = d(d + ρ) - d(d + 1)/2 = d(d - 1)/2 + dρ`;
`dim O_D(q)⁺ = Σ_{j<i} dᵢdⱼ + d(d - 1)/2 + dρ = d² + dρ - Σ dᵢ(dᵢ + 1)/2`;
`dim O_D(q) = dim O_D(q)⁺ + Σ dᵢ² + ρ(ρ - 1)/2 = d² + dρ + ρ(ρ - 1)/2 + Σ dᵢ(dᵢ - 1)/2`;
`N(N - 1)/2 = 2d² + d(2ρ - 1) + ρ(ρ - 1)/2`, and
`dim Δ_H(q) = N(N - 1)/2 - dim O_D(q) = d² + dρ - d - Σ dᵢ(dᵢ - 1)/2`. -/
@[montpellier "77, 152–153"]
theorem dim_formulas (dd : ℕ → ℚ) (k : ℕ) (ρ : ℚ) :
    let d := ∑ i ∈ Finset.range k, dd i
    let P := ∑ i ∈ Finset.range k, ∑ j ∈ Finset.range i, dd i * dd j
    let N := 2 * d + ρ
    let dimOplus := P + d * (d - 1) / 2 + d * ρ
    let dimO := dimOplus + ∑ i ∈ Finset.range k, dd i ^ 2 + ρ * (ρ - 1) / 2
    d * (d + ρ) - d * (d + 1) / 2 = d * (d - 1) / 2 + d * ρ ∧
      dimOplus = d ^ 2 + d * ρ - ∑ i ∈ Finset.range k, dd i * (dd i + 1) / 2 ∧
      dimO = d ^ 2 + d * ρ + ρ * (ρ - 1) / 2 + ∑ i ∈ Finset.range k, dd i * (dd i - 1) / 2 ∧
      N * (N - 1) / 2 = 2 * d ^ 2 + d * (2 * ρ - 1) + ρ * (ρ - 1) / 2 ∧
      N * (N - 1) / 2 - dimO = d ^ 2 + d * ρ - d - ∑ i ∈ Finset.range k, dd i * (dd i - 1) / 2 := by
  intro d P N dimOplus dimO
  have hP : P = (d ^ 2 - ∑ i ∈ Finset.range k, dd i ^ 2) / 2 := sum_lt_mul dd k
  have h1 : ∑ i ∈ Finset.range k, dd i * (dd i + 1) / 2 =
      (∑ i ∈ Finset.range k, dd i ^ 2 + d) / 2 := by
    rw [← Finset.sum_div, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  have h2 : ∑ i ∈ Finset.range k, dd i * (dd i - 1) / 2 =
      (∑ i ∈ Finset.range k, dd i ^ 2 - d) / 2 := by
    rw [← Finset.sum_div, ← Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  refine ⟨by ring, ?_, ?_, by ring, ?_⟩
  · simp only [dimOplus, hP, h1]
    ring
  · simp only [dimO, dimOplus, hP, h2]
    ring
  · simp only [dimO, dimOplus, N, hP, h2]
    ring

/-- **Page 153, examples.** For a single step `H = {d}`:
`d² + dρ - d - d(d - 1)/2 = d(d + 1)/2 + d(ρ - 1)`; for `N = 2n`, `d = n`, `ρ = 0`:
`n(n + 1)/2 - n = n(n - 1)/2`, the dimension of the orthogonal Grassmannian. -/
@[montpellier "77, 153"]
theorem dim_examples (d ρ n : ℚ) :
    d ^ 2 + d * ρ - d - d * (d - 1) / 2 = d * (d + 1) / 2 + d * (ρ - 1) ∧
      n * (n + 1) / 2 - n = n * (n - 1) / 2 := by
  constructor <;> ring

/-! ## Page 128: scalars in `O(q)` -/

section Scalars

variable {M : Type*} [AddCommGroup M] [Module R M]

/-- **Page 128, (2.1)**, on points. If `q` takes a unit value, `t · id` is an isometry iff
`t² = 1`: `𝔾_m ∩ O(q) = μ₂`. -/
@[montpellier "77, 128"]
theorem page128_scalar (Q : QuadraticForm R M) {x₀ : M} (hx₀ : IsUnit (Q x₀)) (t : R) :
    (∀ x, Q (t • x) = Q x) ↔ t ^ 2 = 1 := by
  constructor
  · intro h
    have := h x₀
    rw [QuadraticMap.map_smul, smul_eq_mul] at this
    have h' : (t * t - 1) * Q x₀ = 0 := by linear_combination this
    rw [pow_two]
    exact sub_eq_zero.mp ((hx₀.mul_left_eq_zero).mp h')
  · intro h x
    rw [QuadraticMap.map_smul, smul_eq_mul, ← pow_two, h, one_mul]

/-- **Page 128, (2.2)**, on points, odd rank `2ν + 1`. If `t² = 1` and `det(t · id) = 1`, then
`t = 1`: `μ₂ ∩ SO(q) = 1`. -/
@[montpellier "77, 128"]
theorem page128_odd [Module.Free R M] [Module.Finite R M] {ν : ℕ}
    (hrk : Module.finrank R M = 2 * ν + 1) {t : R} (ht : t ^ 2 = 1)
    (hdet : LinearMap.det (t • LinearMap.id : M →ₗ[R] M) = 1) : t = 1 := by
  rw [LinearMap.det_smul, LinearMap.det_id, mul_one, hrk, pow_succ, pow_mul, ht, one_pow,
    one_mul] at hdet
  exact hdet

end Scalars

/-! ## Page 149, Corollary 2: « localement (ét) » in odd rank and characteristic `2`

Corollary 2 of page 149 concludes from Corollary 1 that two regular forms of the same rank, with
flags `D`, `D'` of the same type, are isomorphic « loc. (ét) » by an isometry taking `D` to `D'`.
In odd rank and residue characteristic `2` this fails: over `K = 𝔽₂(t)`, `xy + z²` and `xy + tz²`
are regular of rank `3` (half-discriminants `1` and `t`) and `e₁` spans an isotropic line in
both, yet over no separable extension of `K` is there any isometry between them. The radical of
the polar form is the `z`-axis in both; an isometry maps it to itself, so `t` becomes a square,
which a separable extension of `𝔽₂(t)` does not allow. Page 127 e) has « fppf » for this case.
-/

section OddRankCharTwo

open Polynomial

/-- In characteristic `2`, an element of a separable extension whose square lies in the base
field already lies there: if `t` is not a square in `K`, it is not one in `L`. -/
theorem not_sq_of_isSeparable {K L : Type*} [Field K] [Field L] [Algebra K L] [CharP K 2]
    [Algebra.IsSeparable K L] {t : K} (ht : ∀ k : K, k ^ 2 ≠ t) (s : L) :
    s ^ 2 ≠ algebraMap K L t := by
  intro hs
  have hint : IsIntegral K s := Algebra.IsIntegral.isIntegral s
  have hsep : (minpoly K s).Separable := Algebra.IsSeparable.isSeparable K s
  have hmon : (X ^ 2 - C t : K[X]).Monic := monic_X_pow_sub_C _ two_ne_zero
  have hdvd : minpoly K s ∣ X ^ 2 - C t :=
    minpoly.dvd K s (by rw [map_sub, map_pow, aeval_X, aeval_C, hs, sub_self])
  have hdeg : (minpoly K s).natDegree ≤ 2 := by
    simpa only [natDegree_X_pow_sub_C] using natDegree_le_of_dvd hdvd hmon.ne_zero
  have hpos := minpoly.natDegree_pos hint
  interval_cases h : (minpoly K s).natDegree
  · obtain ⟨k, rfl⟩ := minpoly.natDegree_eq_one_iff.mp h
    exact ht k ((algebraMap K L).injective (by rw [map_pow, hs]))
  · have heq : X ^ 2 - C t = minpoly K s :=
      eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) hmon hdvd
        (by rw [natDegree_X_pow_sub_C, h])
    have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
    have hder : derivative (X ^ 2 - C t : K[X]) = 0 := by
      rw [derivative_sub, derivative_C, sub_zero, derivative_X_pow]
      simp only [Nat.cast_ofNat, h2, map_zero, zero_mul]
    rw [← heq, Polynomial.Separable, hder, isCoprime_zero_right] at hsep
    have := natDegree_eq_zero_of_isUnit hsep
    rw [natDegree_X_pow_sub_C] at this
    exact two_ne_zero this

/-- In characteristic `2`, an isometry from `xy + z²` to `xy + cz²` on `L³` makes `c` a square:
it maps the radical of the polar form, the `z`-axis, to itself. -/
theorem sq_of_isometry {L : Type*} [Field L] [CharP L 2] (c : L)
    (u : (Fin 3 → L) ≃ₗ[L] (Fin 3 → L))
    (hu : ∀ x, u x 0 * u x 1 + c * u x 2 ^ 2 = x 0 * x 1 + x 2 ^ 2) :
    ∃ s : L, s ^ 2 = c := by
  have h2 : (2 : L) = 0 := CharP.cast_eq_zero L 2
  set v := u (Pi.single 2 1) with hv
  -- the polar form of `xy + z²` vanishes against `e₃`
  have hpol : ∀ y : Fin 3 → L,
      (v + u y) 0 * (v + u y) 1 + c * (v + u y) 2 ^ 2 - (v 0 * v 1 + c * v 2 ^ 2)
        - (u y 0 * u y 1 + c * u y 2 ^ 2) = 0 := by
    intro y
    have e1 := hu (Pi.single 2 1 + y)
    have e2 := hu (Pi.single 2 1)
    rw [map_add, ← hv] at e1
    rw [← hv] at e2
    rw [e1, e2, hu y]
    simp only [Pi.add_apply, Pi.single_apply, Fin.reduceEq, ↓reduceIte]
    linear_combination (y 2) * h2
  have hv1 : v 1 = 0 := by
    have := hpol (u.symm (Pi.single 0 1))
    simp only [LinearEquiv.apply_symm_apply, Pi.add_apply, Pi.single_apply, Fin.reduceEq,
      ↓reduceIte] at this
    linear_combination this
  have hv0 : v 0 = 0 := by
    have := hpol (u.symm (Pi.single 1 1))
    simp only [LinearEquiv.apply_symm_apply, Pi.add_apply, Pi.single_apply, Fin.reduceEq,
      ↓reduceIte] at this
    linear_combination this
  have hc : c * v 2 ^ 2 = 1 := by
    have := hu (Pi.single 2 1)
    rw [← hv, hv0, hv1] at this
    simp only [Pi.single_apply, Fin.reduceEq, ↓reduceIte] at this
    linear_combination this
  have hne : v 2 ≠ 0 := by
    rintro h0
    rw [h0] at hc
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      zero_ne_one] at hc
  have hinv : v 2 * (v 2)⁻¹ = 1 := mul_inv_cancel₀ hne
  exact ⟨(v 2)⁻¹, by linear_combination (-(v 2)⁻¹ ^ 2) * hc + c * (v 2 * (v 2)⁻¹ + 1) * hinv⟩

/-- `t` is not a square in `𝔽₂(t)`: its degree is odd. -/
theorem ratFunc_X_not_sq (k : RatFunc (ZMod 2)) : k ^ 2 ≠ RatFunc.X := by
  intro h
  have hk : k ≠ 0 := by
    rintro rfl
    exact RatFunc.X_ne_zero (by rw [← h, zero_pow two_ne_zero])
  have := congrArg RatFunc.intDegree h
  rw [sq, RatFunc.intDegree_mul hk hk, RatFunc.intDegree_X] at this
  omega

instance : CharP (RatFunc (ZMod 2)) 2 :=
  charP_of_injective_algebraMap (algebraMap (ZMod 2) (RatFunc (ZMod 2))).injective 2

/-- **Page 149, Corollary 2, as written, in odd rank and characteristic `2`.** Over
`K = 𝔽₂(t)`, the regular forms `xy + z²` and `xy + tz²` of rank `3` (with the isotropic line
spanned by `e₁` in both) admit no isometry over any separable extension `L` of `K`, so none
« loc. (ét) », let alone one taking one flag to the other. -/
@[montpellier "77, 149"]
theorem page149_fails (L : Type*) [Field L] [Algebra (RatFunc (ZMod 2)) L]
    [Algebra.IsSeparable (RatFunc (ZMod 2)) L] :
    ¬ ∃ u : (Fin 3 → L) ≃ₗ[L] (Fin 3 → L), ∀ x,
      u x 0 * u x 1 + algebraMap (RatFunc (ZMod 2)) L RatFunc.X * u x 2 ^ 2 =
        x 0 * x 1 + x 2 ^ 2 := by
  rintro ⟨u, hu⟩
  have : CharP L 2 := charP_of_injective_algebraMap (algebraMap (RatFunc (ZMod 2)) L).injective 2
  obtain ⟨s, hs⟩ := sq_of_isometry _ u hu
  exact not_sq_of_isSeparable ratFunc_X_not_sq s hs

/-- The standard form `Σ xᵢyᵢ + a z²` of odd rank `2ν + 1`. -/
def stdOddForm {S : Type*} [CommRing S] {ν : ℕ} (a : S)
    (v : (Fin ν → S) × (Fin ν → S) × S) : S :=
  ∑ i, v.1 i * v.2.1 i + a * v.2.2 ^ 2

open QuadraticAlgebra in
/-- **Page 149, Corollary 2, corrected (« loc. fppf », as p. 127 e) has it), for the standard
forms of odd rank.** For units `a`, `a'`, the forms `Σ xᵢyᵢ + az²` and `Σ xᵢyᵢ + a'z²` of rank
`2ν + 1` become isometric over `S = R[s]/(s² - a/a')`, which is free of rank `2`, so faithfully
flat and of finite presentation: an fppf cover. The isometry `(x, y, z) ↦ (x, y, sz)` is the
identity on the hyperbolic part, so it carries a flag `D` there to itself. Over `𝔽₂(t)`, with
`a = 1` and `a' = t`, `S` is the inseparable cover that `page149_fails` shows cannot be étale. -/
@[montpellier "77, 149"]
theorem page149_fppf [Nontrivial R] (ν : ℕ) (a a' : Rˣ) :
    Module.Free R (QuadraticAlgebra R (a * a'⁻¹ : Rˣ) 0) ∧
      Module.finrank R (QuadraticAlgebra R (a * a'⁻¹ : Rˣ) 0) = 2 ∧
      Module.FaithfullyFlat R (QuadraticAlgebra R (a * a'⁻¹ : Rˣ) 0) ∧
      Algebra.FinitePresentation R (QuadraticAlgebra R (a * a'⁻¹ : Rˣ) 0) ∧
      ∃ u : ((Fin ν → QuadraticAlgebra R (a * a'⁻¹ : Rˣ) 0) ×
          (Fin ν → QuadraticAlgebra R (a * a'⁻¹ : Rˣ) 0) × QuadraticAlgebra R (a * a'⁻¹ : Rˣ) 0)
          ≃ₗ[QuadraticAlgebra R (a * a'⁻¹ : Rˣ) 0]
          ((Fin ν → QuadraticAlgebra R (a * a'⁻¹ : Rˣ) 0) ×
          (Fin ν → QuadraticAlgebra R (a * a'⁻¹ : Rˣ) 0) × QuadraticAlgebra R (a * a'⁻¹ : Rˣ) 0),
        (∀ v, stdOddForm (algebraMap R _ a') (u v) = stdOddForm (algebraMap R _ a) v) ∧
          ∀ v, (u v).1 = v.1 ∧ (u v).2.1 = v.2.1 := by
  set r : Rˣ := a * a'⁻¹ with hr
  have : Module.FinitePresentation R (QuadraticAlgebra R (r : R) 0) :=
    Module.finitePresentation_of_projective _ _
  refine ⟨inferInstance, finrank_eq_two _ _, inferInstance, inferInstance, ?_⟩
  let s : (QuadraticAlgebra R (r : R) 0)ˣ :=
    { val := ω
      inv := (↑r⁻¹ : R) • ω
      val_inv := by ext <;> simp
      inv_val := by ext <;> simp }
  refine ⟨(LinearEquiv.refl _ _).prodCongr ((LinearEquiv.refl _ _).prodCongr
    (LinearEquiv.smulOfUnit s)), fun v => ?_, fun v => ⟨rfl, rfl⟩⟩
  simp only [stdOddForm, LinearEquiv.prodCongr_apply, LinearEquiv.refl_apply]
  have hsv : LinearEquiv.smulOfUnit s v.2.2 = (s : QuadraticAlgebra R (r : R) 0) * v.2.2 := rfl
  rw [hsv]
  have hs : (s : QuadraticAlgebra R (r : R) 0) ^ 2 = algebraMap R _ (r : R) := by
    rw [sq]
    ext <;> simp [s]
  have ha : algebraMap R (QuadraticAlgebra R (r : R) 0) (a' : R) * algebraMap R _ (r : R) =
      algebraMap R _ (a : R) := by
    rw [← map_mul, hr, Units.val_mul, mul_comm (a : R), ← mul_assoc, Units.mul_inv, one_mul]
  linear_combination (algebraMap R _ (a' : R) * v.2.2 ^ 2) * hs + v.2.2 ^ 2 * ha

end OddRankCharTwo

end Grothendieck.Folder77Orthogonal
