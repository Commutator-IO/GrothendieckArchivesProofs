/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
import Grothendieck.Attr

/-!
# Folder 77: quadratic extensions (pp. 23–81)

« Extensions quadratiques » (folder 77, pp. 21–63) and the ring version of the discriminant
`b² - 4c` (pp. 73–81). The page works over a scheme `S` with an invertible module `L`; the
identities between sections are local, and the Lean statements are the local ones: a quadratic
algebra with a basis `(1, t)`, `t² = bt - c`, which is Mathlib's `QuadraticAlgebra R (-c) b`
(`ω² = a + bω` with `a = -c`). Equivalences of categories, torsors, cohomology classes and the
gluing over `S` are not formalised.

## Main results

* (14)–(15), p. 23: `tr(λ + μt) = 2λ + bμ`, `N(λ + μt) = λ² + λbμ + cμ²`
  (`trace_norm_splitting`); (24)–(25), p. 26: `t² - bt + c = 0`, `b = tr t`, `c = N t`
  (`basis_t`).
* (16)–(17), p. 24: changing the splitting by `τ` gives `b' = b + 2τ`, `c' = c + τb + τ²`
  (`change_splitting`), and (18) leaves `𝔇 = b² - 4c` unchanged (`disc_change`).
* (20)–(22), p. 25: `N(ξ + η) = N(ξ) + N(η) + tr ξ tr η - tr(ξη)` (`polar_norm`); (19): the
  matrix of the polar form of `N` on `(1, t)` has determinant `-𝔇` (`det_polar_norm`).
* (33), p. 28: `σᵢ(x₁ + τ, …, xₙ + τ) = Σ_{p+q=i} C(n - p, q) τ^q σ_p(x)` (`esymm_map_add`).
* Theorem of pp. 39–40, a) ⇔ d), with a basis: the norm of `t² = bt - c` is the form
  `λ² + bλμ + cμ²`, and it determines `(b, c)` (`norm_eq_form`, `norm_determines`).
* (74)–(75), p. 42: in `R[T]/(f)`, `f` monic of degree `n`, `N(u + vt) = (-v)ⁿ f(-u/v)` for `v`
  a unit (`norm_root_add`) and `N(t) = (-1)ⁿ f(0)` (`norm_root`), through the characteristic
  polynomial of the companion matrix (`charpoly_leftMulMatrix_root`).
* Pp. 45–46: `(id + a ⊗ e)² = id + (2 + a(e)) a ⊗ e` (`pseudo_refl_sq`); the canonical
  involution is the identity iff `b = 0` and `2 = 0` (`star_eq_self_iff`).
* Pp. 47–48, `2` invertible: `t - b/2` has trace `0` and square `𝔇/4` (`two_inv_splitting`);
  p. 49: (94) `σt = b - t` (`page49_star_omega`), and `σ(t - b/2) = -(t - b/2)`
  (`page49_star_half`).
* Pp. 50–51, `2 = 0`: `𝔇 = b²`, the trace does not depend on the splitting, the involution is a
  translation (`char_two_disc`, `char_two_star`); p. 55, a square root in a reduced ring of
  characteristic `2` is unique (`sq_inj_char_two`).
* Pp. 55–56, (107)–(114): `Θ(q + ϖ) = Θ(q) - 4ϖ` (`theta_translate`), the correction `ϖ` is
  unique when `4` is regular (`correction_unique`).
* Theorem of p. 58, a), affine: between two covers with the same `𝔇` and the same `b` mod `2`
  there is exactly one isomorphism when `2` is regular (`iso_unique`); b): `𝔇 = b² - 4c` for
  some `c` iff `4 ∣ b² - 𝔇` (`exists_c_iff`).
* Lemma of p. 73: `(b + 2x)² = b² + 4(x² + bx)`, so `γ(b₀)` is well defined (`gamma_well_defined`).
* Proposition of p. 77 (`prop77`): `2` regular in `A`, `A/2A` integrally closed in its total ring
  of fractions, `Δ` and `v` regular mod `2`, `b'² - 4c' = Δ^(2d+1) v²` give `Δ = b² - 4c`.
* P. 81: `U = (2T + b)/u` satisfies `U² = Δ` (`page81_U`); the page's `U = (T + b/2)/2u` gives
  `Δ/16` (`page81_U_fails`).
* Lemma of p. 81, as finally written (`Δu²`, `A_Δ` integrally closed in `(A_Δ)₂`, `B_Δ` with a
  basis `(1, T)`): an étale `B_Δ` restricting to `A_{2Δ}[U]/(U² - Δ)` exists iff `b² - 4c = Δu²`,
  `u ∈ A_Δ*` (`page81_lemma`, `page81_lemma_if`, `page81_lemma_only_if`); `A[T]/(T² + bT + c)` is
  étale when `b² - 4c` is a unit (`etale_of_isUnit`, a standard étale pair). The struck form
  `Δ^ν u²` fails for `ν` even (`page81_lemma_struck_fails`).

## References

* A. Grothendieck, folder 77 of the Montpellier archive; register `docs/registers/
  quadriques-affines/` of the edition.
-/

@[expose] public section

namespace Grothendieck.Folder77Extensions

open QuadraticAlgebra Polynomial

variable {R : Type*} [CommRing R]

/-! ## Pages 23–26: a splitting, `b`, `c`, trace and norm -/

/-- **Page 23, (14)–(15).** In the algebra `t² = bt - c` (`QuadraticAlgebra R (-c) b`),
`tr(λ + μt) = 2λ + bμ` and `N(λ + μt) = λ² + λbμ + cμ²`. -/
@[montpellier "77, 23"]
theorem trace_norm_splitting (b c lam mu : R) :
    trace (⟨lam, mu⟩ : QuadraticAlgebra R (-c) b) = 2 * lam + b * mu ∧
      norm (⟨lam, mu⟩ : QuadraticAlgebra R (-c) b) = lam ^ 2 + lam * b * mu + c * mu ^ 2 := by
  refine ⟨rfl, ?_⟩
  rw [norm_def]
  ring

/-- **Page 26, (24)–(25).** With the basis `(1, t)`: `t² - bt + c = 0`, `b = tr t`, `c = N(t)`. -/
@[montpellier "77, 26"]
theorem basis_t (b c : R) :
    (omega : QuadraticAlgebra R (-c) b) ^ 2 - b • omega + algebraMap R _ c = 0 ∧
      trace (omega : QuadraticAlgebra R (-c) b) = b ∧
      norm (omega : QuadraticAlgebra R (-c) b) = c := by
  refine ⟨?_, trace_omega, ?_⟩
  · ext <;> simp [pow_two, omega]
  · rw [norm_def]
    simp [omega]

/-- **Page 24, (16)–(17).** Changing the splitting by `τ` (`t' = t + τ`) gives
`t'² = b' t' - c'` with `b' = b + 2τ`, `c' = c + τb + τ²`. -/
@[montpellier "77, 24"]
theorem change_splitting (b c τ : R) :
    ((omega : QuadraticAlgebra R (-c) b) + algebraMap R _ τ) ^ 2 =
      (b + 2 * τ) • ((omega : QuadraticAlgebra R (-c) b) + algebraMap R _ τ) -
        algebraMap R _ (c + τ * b + τ ^ 2) := by
  ext <;> simp [pow_two, omega] <;> ring

/-- **Page 24, (18).** The discriminant `𝔇 = b² - 4c` does not depend on the splitting. -/
@[montpellier "77, 24"]
theorem disc_change (b c τ : R) : (b + 2 * τ) ^ 2 - 4 * (c + τ * b + τ ^ 2) = b ^ 2 - 4 * c := by
  ring

/-- **Page 25, (20)–(22).** `N(ξ + η) = N(ξ) + N(η) + (tr ξ tr η - tr(ξη))`. -/
@[montpellier "77, 25"]
theorem polar_norm {a b : R} (ξ η : QuadraticAlgebra R a b) :
    norm (ξ + η) = norm ξ + norm η + (trace ξ * trace η - trace (ξ * η)) := by
  simp only [norm_def, trace_def, re_add, im_add, re_mul, im_mul]
  ring

/-- The polar form `φ(ξ, η) = N(ξ + η) - N(ξ) - N(η)` of the norm. -/
def polar {a b : R} (ξ η : QuadraticAlgebra R a b) : R := norm (ξ + η) - norm ξ - norm η

/-- **Page 25, (19).** The matrix of the polar form of `N` on the basis `(1, t)` has
determinant `-𝔇 = -(b² - 4c)`: `δ(N_{Ω/S}) = -𝔇(Ω/S)` (the page strikes a first `-4𝔇`). -/
@[montpellier "77, 25"]
theorem det_polar_norm (b c : R) :
    (!![polar (1 : QuadraticAlgebra R (-c) b) 1, polar (1 : QuadraticAlgebra R (-c) b) omega;
        polar (omega : QuadraticAlgebra R (-c) b) 1,
        polar (omega : QuadraticAlgebra R (-c) b) omega] : Matrix (Fin 2) (Fin 2) R).det =
      -(b ^ 2 - 4 * c) := by
  rw [Matrix.det_fin_two_of]
  simp only [polar, norm_def, re_add, im_add, re_one, im_one, omega]
  ring

/-! ## Page 28: symmetric functions of translated points -/

/-- **Page 28, (33).** `σᵢ(x₁ + τ, …, xₙ + τ) = Σ_{p + q = i} C(n - p, q) τ^q σ_p(x)`, for
`i ≤ n`; the page writes the coefficient `(n - p)!/((n - i)! q!)`. For `n = 2` this is (35):
`(σ₁ + 2τ, σ₂ + τσ₁ + τ²)`. -/
@[montpellier "77, 28"]
theorem esymm_map_add (s : Multiset R) (τ : R) {i : ℕ} (hi : i ≤ Multiset.card s) :
    (s.map (· + τ)).esymm i = ∑ p ∈ Finset.range (i + 1),
      ((Multiset.card s - p).choose (i - p) : R) * τ ^ (i - p) * s.esymm p := by
  set n := Multiset.card s with hn
  have key : ((s.map (· + τ)).map fun r => X + C r).prod =
      ((s.map fun r => X + C r).prod).comp (X + C τ) := by
    rw [Polynomial.multiset_prod_comp, Multiset.map_map, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun r _ => ?_
    simp only [Function.comp_apply, add_comp, X_comp, C_comp, Polynomial.C_add]
    ring
  have h1 := Multiset.prod_X_add_C_coeff (s.map (· + τ)) (k := n - i) (by simp [n])
  rw [Multiset.card_map, ← hn, Nat.sub_sub_self hi, key, Multiset.prod_X_add_C_eq_sum_esymm,
    ← hn, Polynomial.sum_comp, Polynomial.finsetSum_coeff] at h1
  rw [← h1]
  have hsub : Finset.range (i + 1) ⊆ Finset.range (n + 1) :=
    Finset.range_subset_range.2 (by omega)
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [mul_comp, C_comp, X_pow_comp, coeff_C_mul, coeff_X_add_C_pow,
      show n - j - (n - i) = i - j by omega, show n - i = n - j - (i - j) by omega,
      Nat.choose_symm (by omega)]
    ring
  · intro j hjn hj
    have hjn' : j < n + 1 := Finset.mem_range.mp hjn
    have hj' : i < j := by simpa using hj
    rw [mul_comp, C_comp, X_pow_comp, coeff_C_mul, coeff_X_add_C_pow,
      Nat.choose_eq_zero_of_lt (by omega)]
    simp

/-! ## Pages 39–40: algebra structures and forms with `q(e) = 1` -/

/-- **Theorem of pp. 39–40, d) from a), with a basis `(e, t)`.** The norm of the algebra
`t² = bt - c` is the form `q(λe + μt) = λ² + bλμ + cμ²`: every form with `q(e) = 1` is the norm
of an algebra structure with unit `e`. -/
@[montpellier "77, 39–40"]
theorem norm_eq_form (b c lam mu : R) :
    norm (⟨lam, mu⟩ : QuadraticAlgebra R (-c) b) = lam ^ 2 + b * lam * mu + c * mu ^ 2 := by
  rw [norm_def]
  ring

/-- **Theorem of pp. 39–40, a) from d), with a basis.** The norm determines the algebra
structure: two structures `t² = bt - c`, `t² = b't - c'` with the same norm are equal. -/
@[montpellier "77, 39–40"]
theorem norm_determines {b c b' c' : R}
    (h : ∀ lam mu : R, norm (⟨lam, mu⟩ : QuadraticAlgebra R (-c) b) =
      norm (⟨lam, mu⟩ : QuadraticAlgebra R (-c') b')) :
    b = b' ∧ c = c' := by
  have h01 := h 0 1
  have h11 := h 1 1
  rw [norm_eq_form, norm_eq_form] at h01 h11
  refine ⟨by linear_combination h11 - h01, by linear_combination h01⟩

/-! ## Pages 41–42: the norm of `u + vt` in rank `n` -/

/-- The matrix of multiplication by `t` in the basis `1, t, …, tⁿ⁻¹` of `R[T]/(f)`, `f` monic,
has characteristic polynomial `f` (the companion matrix of page 42). -/
theorem charpoly_leftMulMatrix_root {f : R[X]} (hf : f.Monic) :
    (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hf).basis
      (AdjoinRoot.root f)).charpoly = f := by
  nontriviality R
  set M := Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hf).basis (AdjoinRoot.root f)
  have h1 : aeval (AdjoinRoot.root f) (M.charpoly - f) = 0 := by
    rw [map_sub, Algebra.aeval_charpoly_leftMulMatrix, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self,
      sub_zero]
  rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero] at h1
  have hM : M.charpoly.Monic := M.charpoly_monic
  have hn : M.charpoly.natDegree = f.natDegree := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin, AdjoinRoot.powerBasis'_dim]
  have hdeg : (M.charpoly - f).degree < f.degree := by
    refine degree_sub_lt_right ?_ hf.ne_zero (by rw [hM.leadingCoeff, hf.leadingCoeff])
    rw [degree_eq_natDegree hM.ne_zero, degree_eq_natDegree hf.ne_zero, hn]
  have := (modByMonic_eq_self_iff hf).2 hdeg
  rw [(modByMonic_eq_zero_iff_dvd hf).2 h1] at this
  exact (sub_eq_zero.mp this.symm)

/-- **Page 42, (74).** In `C = R[T]/(f)`, `f` monic of degree `n`, for `v` a unit,
`N_{C/R}(u + vt) = (-v)ⁿ f(-u/v)`, over any commutative ring. -/
@[montpellier "77, 42"]
theorem norm_root_add {f : R[X]} (hf : f.Monic) (u : R) (v : Rˣ) :
    Algebra.norm R (algebraMap R (AdjoinRoot f) u + (v : R) • AdjoinRoot.root f) =
      (-(v : R)) ^ f.natDegree * f.eval (-u * ((v⁻¹ : Rˣ) : R)) := by
  set b := (AdjoinRoot.powerBasis' hf).basis
  set M := Algebra.leftMulMatrix b (AdjoinRoot.root f)
  rw [Algebra.norm_eq_matrix_det b, map_add, map_smul, AlgHom.commutes]
  have he : ∀ t, f.eval t = (Matrix.scalar _ t - M).det := fun t => by
    rw [← Matrix.eval_charpoly, charpoly_leftMulMatrix_root hf]
  have hcard : f.natDegree = Fintype.card (Fin (AdjoinRoot.powerBasis' hf).dim) := by
    rw [Fintype.card_fin, AdjoinRoot.powerBasis'_dim]
  rw [he, hcard, ← Matrix.det_smul]
  congr 1
  ext i j
  rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.sub_apply,
    Matrix.algebraMap_matrix_apply, Matrix.scalar_apply, Matrix.diagonal_apply]
  split_ifs
  · simp only [smul_eq_mul]
    linear_combination (-u) * Units.mul_inv v
  · simp only [smul_eq_mul]
    ring

/-- **Page 42, (75).** `N_{C/R}(t) = (-1)ⁿ aₙ`, `aₙ = f(0)` the constant term. -/
@[montpellier "77, 42"]
theorem norm_root {f : R[X]} (hf : f.Monic) :
    Algebra.norm R (AdjoinRoot.root f) = (-1) ^ f.natDegree * f.coeff 0 := by
  have h := norm_root_add hf 0 1
  rw [map_zero, zero_add, Units.val_one, one_smul, neg_zero, zero_mul, ← coeff_zero_eq_eval_zero]
    at h
  exact h

/-! ## Pages 45–46: the canonical involution -/

/-- **Pages 45–46.** For a linear form `a` and a vector `e`, the pseudo-reflection
`id + a ⊗ e` satisfies `(id + a ⊗ e)² = id + (2 + a(e)) a ⊗ e`; it is involutive when
`a(e) = -2`, as for `-σ = id - tr ⊗ e`. -/
@[montpellier "77, 45–46"]
theorem pseudo_refl_sq {M : Type*} [AddCommGroup M] [Module R M] (a : M →ₗ[R] R) (e x : M) :
    (x + a x • e) + a (x + a x • e) • e = x + ((2 + a e) * a x) • e := by
  rw [map_add, map_smul, smul_eq_mul]
  module

/-- **Proposition of p. 46.** The canonical involution `σ` of `t² = bt - a'` is the identity iff
`2 = 0` and the trace `b` of `t` vanishes: on a fibre, `σ ≠ id` iff the residue characteristic is
not `2` or the trace is not zero. -/
@[montpellier "77, 46"]
theorem star_eq_self_iff {a b : R} :
    (∀ z : QuadraticAlgebra R a b, star z = z) ↔ b = 0 ∧ (2 : R) = 0 := by
  constructor
  · intro h
    have h1 := congrArg QuadraticAlgebra.re (h ⟨0, 1⟩)
    have h2 := congrArg QuadraticAlgebra.im (h ⟨0, 1⟩)
    simp only [star_mk] at h1 h2
    refine ⟨by linear_combination h1, by linear_combination -h2⟩
  · rintro ⟨hb, h2⟩ ⟨x, y⟩
    rw [star_mk, hb]
    ext
    · simp
    · linear_combination (-y) * h2

/-! ## Pages 47–51: `2` invertible, and characteristic `2` -/

/-- **Pages 47–48, (90)–(92).** If `2` is invertible, `t₀ = t - b/2` has trace `0` and
`t₀² = 𝔇/4`, `𝔇 = b² - 4c`: the canonical splitting, `Ω = ½ Ω(𝔇)`. -/
@[montpellier "77, 47–48"]
theorem two_inv_splitting [Invertible (2 : R)] (b c : R) :
    trace ((omega : QuadraticAlgebra R (-c) b) - algebraMap R _ (⅟2 * b)) = 0 ∧
      ((omega : QuadraticAlgebra R (-c) b) - algebraMap R _ (⅟2 * b)) ^ 2 =
        algebraMap R _ (⅟2 * ⅟2 * (b ^ 2 - 4 * c)) := by
  have h2 : (2 : R) * ⅟2 = 1 := mul_invOf_self 2
  constructor
  · rw [map_sub, trace_omega, trace_algebraMap]
    linear_combination (-b) * h2
  · ext
    · simp [pow_two, omega]
      linear_combination (c * (2 * ⅟2 + 1)) * h2
    · simp [pow_two, omega]
      linear_combination (-b) * h2

/-- **Page 49, (94).** The canonical involution sends the root `t` of `t² = bt - c` to `b - t`;
`σx = b - x`. -/
@[montpellier "77, 49"]
theorem page49_star_omega (b c : R) :
    star (omega : QuadraticAlgebra R (-c) b) = algebraMap R _ b - omega := by
  ext <;> simp [omega]

/-- **Page 49, Corollary.** With `2` invertible, in the canonical splitting `y = t - b/2` the
canonical involution is `y ↦ -y`, the action of `μ₂`. -/
@[montpellier "77, 49"]
theorem page49_star_half [Invertible (2 : R)] (b c : R) :
    star ((omega : QuadraticAlgebra R (-c) b) - algebraMap R _ (⅟2 * b)) =
      -((omega : QuadraticAlgebra R (-c) b) - algebraMap R _ (⅟2 * b)) := by
  have h2 : (2 : R) * ⅟2 = 1 := mul_invOf_self 2
  rw [← sub_eq_zero]
  ext
  · simp only [omega, map_mul, star_sub, star_mk, mul_one, zero_add, star_mul', neg_sub, re_sub,
      re_mul, re_star, algebraMap_re, algebraMap_im, mul_zero, add_zero, im_star, neg_zero,
      sub_zero, re_zero]
    linear_combination (-b) * h2
  · simp [omega]

/-- **Page 50, (97)–(99).** If `2 = 0`, then `𝔇 = b²` (98), and the trace `b` is the same for
every splitting (`b + 2τ = b`, (99)). -/
@[montpellier "77, 50"]
theorem char_two_disc (h2 : (2 : R) = 0) (b c τ : R) :
    b ^ 2 - 4 * c = b ^ 2 ∧ b + 2 * τ = b := by
  refine ⟨by linear_combination (-2 * c) * h2, by linear_combination τ * h2⟩

/-- **Page 51.** If `2 = 0`, the canonical involution is the translation by `b`:
`σ(λ + μt) = (λ + μt) + bμ`. -/
@[montpellier "77, 51"]
theorem char_two_star (h2 : (2 : R) = 0) {a b : R} (z : QuadraticAlgebra R a b) :
    star z = z + algebraMap R _ (b * z.im) := by
  ext
  · simp
  · simp only [im_star, im_add, algebraMap_im, add_zero]
    linear_combination (-z.im) * h2

/-- **Page 55, (106).** In a reduced ring of characteristic `2`, a square root is unique: `b₀` is
determined by `b₀² = 𝔇₀` when `S₀` is reduced. -/
@[montpellier "77, 55"]
theorem sq_inj_char_two [IsReduced R] (h2 : (2 : R) = 0) {x y : R} (h : x ^ 2 = y ^ 2) :
    x = y := by
  have : (x - y) ^ 2 = 0 := by linear_combination h + (y ^ 2 - x * y) * h2
  exact sub_eq_zero.mp (IsReduced.eq_zero _ ⟨2, this⟩)

/-! ## Pages 55–58: the mixed case, affine -/

/-- **Page 55, (107)–(108).** `Θ(q + ϖ) = Θ(q) - 4ϖ`, `Θ(q) = b² - 4c`. -/
@[montpellier "77, 55"]
theorem theta_translate (b c ϖ : R) : b ^ 2 - 4 * (c + ϖ) = (b ^ 2 - 4 * c) - 4 * ϖ := by
  ring

/-- **Pages 55–56, (111)–(114).** If `4` is regular, the correction `ϖ` with
`Θ(q₀ + ϖ) = 𝔇` is unique. -/
@[montpellier "77, 56"]
theorem correction_unique (h4 : ∀ x : R, 4 * x = 0 → x = 0) {b c 𝔇 ϖ ϖ' : R}
    (h : b ^ 2 - 4 * (c + ϖ) = 𝔇) (h' : b ^ 2 - 4 * (c + ϖ') = 𝔇) : ϖ = ϖ' :=
  sub_eq_zero.mp (h4 _ (by linear_combination h' - h))

/-- **Theorem of p. 58, a), for `S` affine and `L` trivial.** Let `2` be regular. If
`b' ≡ b (mod 2)` and `b'² - 4c' = b² - 4c`, there is exactly one `τ` with `b' = b + 2τ`,
`c' = c + τb + τ²`: the isomorphism between the two covers exists and is unique. -/
@[montpellier "77, 58"]
theorem iso_unique (h2 : ∀ x : R, 2 * x = 0 → x = 0) {b c b' c' : R}
    (hb : ∃ τ, b' = b + 2 * τ) (hD : b' ^ 2 - 4 * c' = b ^ 2 - 4 * c) :
    ∃! τ : R, b' = b + 2 * τ ∧ c' = c + τ * b + τ ^ 2 := by
  obtain ⟨τ, hτ⟩ := hb
  refine ⟨τ, ⟨hτ, ?_⟩, fun τ' ⟨hτ', _⟩ => ?_⟩
  · have h1 : 2 * (2 * (c' - (c + τ * b + τ ^ 2))) = 0 := by
      subst hτ
      linear_combination -hD
    exact sub_eq_zero.mp (h2 _ (h2 _ h1))
  · exact sub_eq_zero.mp (h2 _ (by linear_combination hτ - hτ'))

/-- **Theorem of p. 58, b), affine.** `𝔇 = b² - 4c` for some `c` iff `b² ≡ 𝔇 (mod 4)`. -/
@[montpellier "77, 58"]
theorem exists_c_iff (b 𝔇 : R) : (∃ c, 𝔇 = b ^ 2 - 4 * c) ↔ ∃ x, b ^ 2 - 𝔇 = 4 * x := by
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨c, by ring⟩
  · rintro ⟨x, hx⟩
    exact ⟨x, by linear_combination -hx⟩

/-! ## Pages 73–77: `Δ = b² - 4c` in a ring -/

/-- **Lemma of p. 73.** `(b + 2x)² = b² + 4(x² + bx)`: the square modulo `4` of a lift of
`b₀ ∈ A/2A` does not depend on the lift, which defines `γ(b₀) ∈ A/4A`. -/
@[montpellier "77, 73"]
theorem gamma_well_defined (b x : R) : (b + 2 * x) ^ 2 = b ^ 2 + 4 * (x ^ 2 + b * x) := by
  ring

/-- **Proposition of p. 77.** Let `2` be regular in `A`, `A₀ = A/2A` integrally closed (in its
total ring of fractions), `Δ` regular modulo `2`, `ν = 2d + 1`. If `b'² - 4c' = Δ^ν v²` with `v`
regular modulo `2` (the margin's weakening of `v ∈ A*`), then `Δ = b² - 4c` for some `b, c`.
The page also assumes `A₀` reduced; the proof does not use it. -/
@[montpellier "77, 77"]
theorem prop77 {A : Type*} [CommRing A] (h2 : ∀ x : A, 2 * x = 0 → x = 0)
    [IsIntegrallyClosed (A ⧸ Ideal.span {(2 : A)})] {Δ v b' c' : A} (d : ℕ)
    (hΔ : Ideal.Quotient.mk (Ideal.span {(2 : A)}) Δ ∈ nonZeroDivisors (A ⧸ Ideal.span {(2 : A)}))
    (hv : Ideal.Quotient.mk (Ideal.span {(2 : A)}) v ∈ nonZeroDivisors (A ⧸ Ideal.span {(2 : A)}))
    (h : b' ^ 2 - 4 * c' = Δ ^ (2 * d + 1) * v ^ 2) :
    ∃ b c : A, b ^ 2 - 4 * c = Δ := by
  set I := Ideal.span {(2 : A)} with hI
  set w := Δ ^ d * v with hw
  have hw0 : Ideal.Quotient.mk I w ∈ nonZeroDivisors (A ⧸ I) := by
    rw [hw, map_mul, map_pow]
    exact mul_mem (pow_mem hΔ d) hv
  have reg2 : ∀ y z : A, w * y = 2 * z → ∃ t, y = 2 * t := by
    intro y z hyz
    have hy : Ideal.Quotient.mk I y * Ideal.Quotient.mk I w = 0 := by
      rw [← map_mul, mul_comm, hyz, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_span_singleton'.2 ⟨z, mul_comm z 2⟩
    rw [mul_right_mem_nonZeroDivisors_eq_zero_iff hw0, Ideal.Quotient.eq_zero_iff_mem,
      Ideal.mem_span_singleton'] at hy
    obtain ⟨t, ht⟩ := hy
    exact ⟨t, by rw [← ht, mul_comm]⟩
  have reg4 : ∀ y z : A, w * y = 4 * z → ∃ t, y = 4 * t := by
    intro y z hyz
    obtain ⟨t, rfl⟩ := reg2 y (2 * z) (by rw [hyz]; ring)
    have ht : w * t = 2 * z := sub_eq_zero.mp (h2 _ (by linear_combination hyz))
    obtain ⟨t', rfl⟩ := reg2 t z ht
    exact ⟨t', by ring⟩
  have h4 : (4 : A ⧸ I) = 0 := by
    rw [← map_ofNat (Ideal.Quotient.mk I), Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton'.2 ⟨2, by norm_num⟩
  have hsq : b' ^ 2 = Δ * w ^ 2 + 4 * c' := by
    rw [hw]
    linear_combination h
  have hsq0 : Ideal.Quotient.mk I b' ^ 2 = Ideal.Quotient.mk I Δ * Ideal.Quotient.mk I w ^ 2 := by
    have := congrArg (Ideal.Quotient.mk I) hsq
    simp only [map_pow, map_add, map_mul, map_ofNat] at this
    rw [this, h4, zero_mul, add_zero]
  let K := FractionRing (A ⧸ I)
  let r : K := IsLocalization.mk' K (Ideal.Quotient.mk I b') ⟨_, hw0⟩
  have hr : r * algebraMap _ K (Ideal.Quotient.mk I w) = algebraMap _ K (Ideal.Quotient.mk I b') :=
    IsLocalization.mk'_spec K _ _
  have hunit : IsUnit (algebraMap _ K (Ideal.Quotient.mk I w)) :=
    IsLocalization.map_units K (⟨_, hw0⟩ : nonZeroDivisors (A ⧸ I))
  have hr2 : r ^ 2 = algebraMap _ K (Ideal.Quotient.mk I Δ) := by
    have : (r ^ 2 - algebraMap _ K (Ideal.Quotient.mk I Δ)) *
        algebraMap _ K (Ideal.Quotient.mk I w) ^ 2 = 0 := by
      have e := congrArg (algebraMap _ K) hsq0
      rw [map_pow, map_mul, map_pow, ← hr] at e
      linear_combination e
    exact sub_eq_zero.mp ((hunit.pow 2).mul_left_eq_zero.mp this)
  have hint : IsIntegral (A ⧸ I) r := by
    refine ⟨X ^ 2 - C (Ideal.Quotient.mk I Δ), monic_X_pow_sub_C _ two_ne_zero, ?_⟩
    rw [eval₂_sub, eval₂_X_pow, eval₂_C, hr2, sub_self]
  obtain ⟨b₀, hb₀⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  have hb₀w : b₀ * Ideal.Quotient.mk I w = Ideal.Quotient.mk I b' := by
    apply IsFractionRing.injective (A ⧸ I) K
    rw [map_mul, hb₀, hr]
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b₀
  have hmem : b * w - b' ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, hb₀w, sub_self]
  obtain ⟨x, hx⟩ := Ideal.mem_span_singleton'.mp hmem
  have key : w * (w * (b ^ 2 - Δ)) = 4 * (c' + x * b' + x ^ 2) := by
    linear_combination (-(b * w + b' + 2 * x)) * hx + hsq
  obtain ⟨t, ht⟩ := reg4 _ _ key
  obtain ⟨t', ht'⟩ := reg4 _ _ ht
  exact ⟨b, t', by linear_combination ht'⟩

/-! ## Page 81: the change of variable `U` -/

/-- **Page 81, corrected.** If `T² + bT + c = 0` and `b² - 4c = Δu²` with `u` invertible, then
`U = (2T + b)/u` satisfies `U² = Δ`. -/
@[montpellier "77, 81"]
theorem page81_U {T b c Δ u : R} [Invertible u] (hT : T ^ 2 + b * T + c = 0)
    (hD : b ^ 2 - 4 * c = Δ * u ^ 2) : ((2 * T + b) * ⅟u) ^ 2 = Δ := by
  have hu : u * ⅟u = 1 := mul_invOf_self u
  have : (2 * T + b) ^ 2 = Δ * u ^ 2 := by linear_combination 4 * hT + hD
  calc ((2 * T + b) * ⅟u) ^ 2 = Δ * (u * ⅟u) ^ 2 := by rw [mul_pow, this]; ring
    _ = Δ := by rw [hu, one_pow, mul_one]

/-- **Page 81, as written.** The page's `U = (T + b/2)/2u` squares to `Δ/16`, not `Δ`: over `ℚ`
with `Δ = u = 1`, `b = 0`, `c = -1/4`, `T = 1/2`, it gives `U² = 1/16`. -/
@[montpellier "77, 81"]
theorem page81_U_fails :
    ∃ T b c Δ u : ℚ, u ≠ 0 ∧ T ^ 2 + b * T + c = 0 ∧ b ^ 2 - 4 * c = Δ * u ^ 2 ∧
      ((T + b / 2) / (2 * u)) ^ 2 ≠ Δ := by
  refine ⟨1 / 2, 0, -1 / 4, 1, 1, ?_, ?_, ?_, ?_⟩ <;> norm_num

/-! ## Page 81: the Lemma -/

/-- The standard étale pair `(T² + bT + c, 1)`, for `b² - 4c` a unit. -/
noncomputable def etalePair {b c : R} (hD : IsUnit (b ^ 2 - 4 * c)) : StandardEtalePair R where
  f := X ^ 2 + C b * X + C c
  monic_f := by monicity!
  g := 1
  cond := by
    set u : R := ↑hD.unit⁻¹
    refine ⟨C u * (2 * X + C b), -(4 * C u), 0, ?_⟩
    have hu : C u * C (b ^ 2 - 4 * c) = 1 := by rw [← Polynomial.C_mul, IsUnit.val_inv_mul, C_1]
    have hC : C (b ^ 2 - 4 * c) = C b ^ 2 - 4 * C c := by
      rw [map_sub, map_pow, map_mul, map_ofNat]
    have h2 : (C 2 : R[X]) = 2 := map_ofNat C 2
    rw [derivative_add, derivative_add, derivative_X_sq, derivative_C_mul_X, derivative_C,
      add_zero, pow_zero]
    linear_combination (X * (C u * (2 * X + C b))) * h2 + hu - C u * hC

/-- `ω` is a root of `T² + bT + c` in `QuadraticAlgebra R (-c) (-b)`. -/
theorem hasMap_omega {b c : R} (hD : IsUnit (b ^ 2 - 4 * c)) :
    (etalePair hD).HasMap (ω : QuadraticAlgebra R (-c) (-b)) := by
  refine ⟨?_, ?_⟩
  · change aeval (ω : QuadraticAlgebra R (-c) (-b)) (X ^ 2 + C b * X + C c) = 0
    simp only [map_add, map_pow, map_mul, aeval_X, aeval_C]
    ext <;> simp [sq]
  · change IsUnit (aeval (ω : QuadraticAlgebra R (-c) (-b)) (1 : R[X]))
    rw [map_one]
    exact isUnit_one

/-- In the standard étale algebra, `X² = -c - bX`. -/
theorem etalePair_X_mul_X {b c : R} (hD : IsUnit (b ^ 2 - 4 * c)) :
    (etalePair hD).X * (etalePair hD).X = (-c) • 1 + (-b) • (etalePair hD).X := by
  have h := (etalePair hD).hasMap_X.1
  change aeval (etalePair hD).X (X ^ 2 + C b * X + C c) = 0 at h
  simp only [map_add, map_pow, map_mul, aeval_X, aeval_C] at h
  simp only [Algebra.smul_def, mul_one, map_neg]
  linear_combination h

/-- `R[T]/(T² + bT + c) ≃ QuadraticAlgebra R (-c) (-b)`, through the standard étale pair. -/
noncomputable def etalePairEquiv {b c : R} (hD : IsUnit (b ^ 2 - 4 * c)) :
    (etalePair hD).Ring ≃ₐ[R] QuadraticAlgebra R (-c) (-b) :=
  AlgEquiv.ofAlgHom ((etalePair hD).lift ω (hasMap_omega hD))
    (QuadraticAlgebra.lift ⟨(etalePair hD).X, etalePair_X_mul_X hD⟩)
    (QuadraticAlgebra.algHom_ext (by
      have hX : QuadraticAlgebra.lift ⟨(etalePair hD).X, etalePair_X_mul_X hD⟩ ω =
          (etalePair hD).X := by
        simp
      rw [AlgHom.comp_apply, hX, AlgHom.id_apply]
      exact (etalePair hD).lift_X ω (hasMap_omega hD)))
    ((etalePair hD).hom_ext (by
      have hX : QuadraticAlgebra.lift ⟨(etalePair hD).X, etalePair_X_mul_X hD⟩ ω =
          (etalePair hD).X := by
        simp
      have hω : (etalePair hD).lift ω (hasMap_omega hD) (etalePair hD).X = ω :=
        (etalePair hD).lift_X ω (hasMap_omega hD)
      rw [AlgHom.comp_apply, hω, hX, AlgHom.id_apply]))

/-- **Page 79.** `A[T]/(T² + bT + c)` is étale when its discriminant `b² - 4c` is a unit. -/
theorem etale_of_isUnit {b c : R} (hD : IsUnit (b ^ 2 - 4 * c)) :
    Algebra.Etale R (QuadraticAlgebra R (-c) (-b)) :=
  Algebra.Etale.of_equiv (etalePairEquiv hD)

/-- `2` is a unit in `A₂ = A[1/2]`. -/
theorem isUnit_two_away : IsUnit (2 : Localization.Away (2 : R)) := by
  simpa only [map_ofNat] using
    IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (2 : R)) (2 : R)

/-- **Lemma of p. 81, « if ».** Here `R` is `A_Δ` (`Δ` a unit) and `A_{2Δ} = (A_Δ)₂` is
`Localization.Away 2`. If `b² - 4c = Δu²` with `u` a unit, then `B_Δ = A_Δ[T]/(T² + bT + c)` is
étale and restricts on `A_{2Δ}` to `A_{2Δ}[U]/(U² - Δ)` (through `U = (2T + b)/u`, `page81_U`). -/
@[montpellier "77, 81"]
theorem page81_lemma_if {Δ b c u : R} (hΔ : IsUnit Δ) (hu : IsUnit u)
    (h : b ^ 2 - 4 * c = Δ * u ^ 2) :
    Algebra.Etale R (QuadraticAlgebra R (-c) (-b)) ∧
      Nonempty (QuadraticAlgebra (Localization.Away (2 : R)) (algebraMap R _ Δ) 0
        ≃ₐ[Localization.Away (2 : R)] QuadraticAlgebra (Localization.Away (2 : R))
          (algebraMap R _ (-c)) (algebraMap R _ (-b))) := by
  have hD : IsUnit (b ^ 2 - 4 * c) := h ▸ hΔ.mul (hu.pow 2)
  refine ⟨etale_of_isUnit hD, ?_⟩
  let _ : Invertible (2 : Localization.Away (2 : R)) := isUnit_two_away.invertible
  obtain ⟨U, hU⟩ := hu.map (algebraMap R (Localization.Away (2 : R)))
  rw [nonempty_algEquiv_iff_of_invertible_two]
  refine ⟨isUnit_two_away.unit * U⁻¹, ?_⟩
  have hb := congrArg (algebraMap R (Localization.Away (2 : R))) h
  simp only [map_sub, map_pow, map_mul, map_ofNat] at hb
  rw [← hU] at hb
  rw [discr_def, discr_def, Units.val_mul, IsUnit.unit_spec, map_neg, map_neg]
  have hUi : (U : Localization.Away (2 : R)) * ↑U⁻¹ = 1 := U.mul_inv
  linear_combination (-4 * (↑U⁻¹ : Localization.Away (2 : R)) ^ 2) * hb +
    (-4 * algebraMap R _ Δ * ((↑U⁻¹ : Localization.Away (2 : R)) * U + 1)) * hUi

/-- **Lemma of p. 81, « only if »,** under the inserted hypothesis « `A_Δ` int. clos dans
`(A_Δ)₂` ». If `B_Δ = A_Δ[T]/(T² + bT + c)` is étale (`b² - 4c` a unit, p. 79) and restricts on
`A_{2Δ}` to `A_{2Δ}[U]/(U² - Δ)`, then `b² - 4c = Δu²` with `u ∈ A_Δ*`: the comparison of
discriminants gives `u ∈ A_{2Δ}*` with `u² = (b² - 4c)/Δ ∈ A_Δ*`, so `u` is integral over `A_Δ`.
`B_Δ` is taken with a basis `(1, T)`, as on pp. 78–79 under (e), `Pic A_Δ = 0`. -/
@[montpellier "77, 81"]
theorem page81_lemma_only_if [IsIntegrallyClosedIn R (Localization.Away (2 : R))] {Δ b c : R}
    (hΔ : IsUnit Δ) (hD : IsUnit (b ^ 2 - 4 * c))
    (e : QuadraticAlgebra (Localization.Away (2 : R)) (algebraMap R _ Δ) 0
        ≃ₐ[Localization.Away (2 : R)] QuadraticAlgebra (Localization.Away (2 : R))
          (algebraMap R _ (-c)) (algebraMap R _ (-b))) :
    ∃ u : R, IsUnit u ∧ b ^ 2 - 4 * c = Δ * u ^ 2 := by
  let _ : Invertible (2 : Localization.Away (2 : R)) := isUnit_two_away.invertible
  obtain ⟨w, hw⟩ := nonempty_algEquiv_iff_of_invertible_two.mp ⟨e⟩
  rw [discr_def, discr_def, map_neg, map_neg] at hw
  set v : Localization.Away (2 : R) := 2 * ↑w⁻¹ with hv
  have hwi : (w : Localization.Away (2 : R)) * ↑w⁻¹ = 1 := w.mul_inv
  have hvΔ : v ^ 2 * algebraMap R _ Δ = algebraMap R _ (b ^ 2 - 4 * c) := by
    simp only [hv, map_sub, map_pow, map_mul, map_ofNat]
    linear_combination (↑w⁻¹ : Localization.Away (2 : R)) ^ 2 * hw +
      (algebraMap R _ b ^ 2 - 4 * algebraMap R _ c) *
        ((↑w⁻¹ : Localization.Away (2 : R)) * ↑w + 1) * hwi
  obtain ⟨Δi, hΔi⟩ := hΔ.exists_right_inv
  have hΔi' : algebraMap R (Localization.Away (2 : R)) Δ * algebraMap R _ Δi = 1 := by
    rw [← map_mul, hΔi, map_one]
  have hv2 : v ^ 2 = algebraMap R _ ((b ^ 2 - 4 * c) * Δi) := by
    rw [map_mul, ← hvΔ]
    linear_combination (-v ^ 2) * hΔi'
  have hint : IsIntegral R v :=
    ⟨X ^ 2 - C ((b ^ 2 - 4 * c) * Δi), monic_X_pow_sub_C _ two_ne_zero, by
      rw [eval₂_sub, eval₂_X_pow, eval₂_C, hv2, sub_self]⟩
  obtain ⟨y, hy⟩ := IsIntegrallyClosedIn.isIntegral_iff.mp hint
  have hD' : b ^ 2 - 4 * c = Δ * y ^ 2 :=
    IsIntegralClosure.algebraMap_injective R R (Localization.Away (2 : R))
      (by rw [map_mul, map_pow, hy, ← hvΔ, mul_comm])
  refine ⟨y, ?_, hD'⟩
  rw [hD', sq] at hD
  exact isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_right hD)

/-- **Lemma of p. 81**, as finally written: the exponent of `Δ` is `1` (« `Δu²` », the struck
exponent read as nothing), with the inserted hypothesis that `A_Δ` is integrally closed in
`(A_Δ)₂`. There is an étale quadratic `B_Δ = A_Δ[T]/(T² + bT + c)` (étale meaning `b² - 4c` a
unit, p. 79; it is then étale, `etale_of_isUnit`) restricting on `A_{2Δ}` to
`A_{2Δ}[U]/(U² - Δ)` iff `b² - 4c = Δu²` for some `b, c ∈ A_Δ`, `u ∈ A_Δ*`. -/
@[montpellier "77, 81"]
theorem page81_lemma [IsIntegrallyClosedIn R (Localization.Away (2 : R))] {Δ : R}
    (hΔ : IsUnit Δ) :
    (∃ b c : R, IsUnit (b ^ 2 - 4 * c) ∧
      Nonempty (QuadraticAlgebra (Localization.Away (2 : R)) (algebraMap R _ Δ) 0
        ≃ₐ[Localization.Away (2 : R)] QuadraticAlgebra (Localization.Away (2 : R))
          (algebraMap R _ (-c)) (algebraMap R _ (-b)))) ↔
      ∃ b c u : R, IsUnit u ∧ b ^ 2 - 4 * c = Δ * u ^ 2 := by
  constructor
  · rintro ⟨b, c, hD, ⟨e⟩⟩
    obtain ⟨u, hu, h⟩ := page81_lemma_only_if hΔ hD e
    exact ⟨b, c, u, hu, h⟩
  · rintro ⟨b, c, u, hu, h⟩
    exact ⟨b, c, h ▸ hΔ.mul (hu.pow 2), (page81_lemma_if hΔ hu h).2⟩

/-- **Lemma of p. 81, the struck form fails.** With the struck exponent read as a free
`ν ∈ ℕ` (« `b² - 4c = Δ^ν u²` »), « if » fails for `ν` even: `A = ℤ`, `Δ = 3`,
`A_{2Δ} = ℤ[1/6]`, `(b, c, u, ν) = (1, 0, 1, 0)` give `b² - 4c = 3⁰ · 1²`, yet
`A_{2Δ}[T]/(T² + T)` (split) is not `A_{2Δ}[U]/(U² - 3)`: `12` would be a square in `ℚ`. -/
@[montpellier "77, 81"]
theorem page81_lemma_struck_fails :
    (1 : ℤ) ^ 2 - 4 * 0 = 3 ^ 0 * 1 ^ 2 ∧
      IsEmpty (QuadraticAlgebra (Localization.Away (6 : ℤ)) 3 0 ≃ₐ[Localization.Away (6 : ℤ)]
        QuadraticAlgebra (Localization.Away (6 : ℤ)) 0 (-1)) := by
  refine ⟨by norm_num, ⟨fun e => ?_⟩⟩
  have h6 : IsUnit (6 : Localization.Away (6 : ℤ)) := by
    simpa only [map_ofNat] using
      IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (6 : ℤ)) (6 : ℤ)
  have h23 : (2 : Localization.Away (6 : ℤ)) * 3 = 6 := by norm_num
  have h2 : IsUnit (2 : Localization.Away (6 : ℤ)) :=
    isUnit_of_mul_isUnit_left (by rw [h23]; exact h6)
  let _ : Invertible (2 : Localization.Away (6 : ℤ)) := h2.invertible
  obtain ⟨w, hw⟩ := nonempty_algEquiv_iff_of_invertible_two.mp ⟨e⟩
  rw [discr_def, discr_def] at hw
  let g : Localization.Away (6 : ℤ) →+* ℚ :=
    IsLocalization.Away.lift (6 : ℤ) (g := Int.castRingHom ℚ) (by rw [map_ofNat]; norm_num)
  have hg := congrArg g hw
  simp only [map_add, map_pow, map_mul, map_ofNat, map_zero, map_neg, map_one] at hg
  have hsq : IsSquare ((12 : ℤ) : ℚ) := ⟨g w, by push_cast; linear_combination hg⟩
  rw [Rat.isSquare_intCast_iff] at hsq
  obtain ⟨r, hr⟩ := hsq
  have h1 : r ≤ 4 := by nlinarith
  have h2 : -4 ≤ r := by nlinarith
  interval_cases r <;> omega

end Grothendieck.Folder77Extensions
