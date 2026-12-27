/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.RingTheory.RootsOfUnity.Complex
import Grothendieck.Attr

/-!
# Folder 138, pages 18, 22, 43, 48, 50 and 54: explicit formulas for the Kummer and Fermat coverings

* Pp. 18, 22, for the covering `z ↦ zⁿ` of the line: the points over `-j`, `-j̄`, `-1`, `1/2`, `2`
  (`mem_E_iff`, `mem_E_union_R_iff`), the fields they generate (`adjoin_E_union_R`,
  `adjoin_R'_union_R''`), their exchange by `z ↦ 1/z` (`inv_mem_fibre`), their structure of torsor
  under `μ_n` (`fibre_torsor`) and the products `E⁺ ∧ E⁻ = 1`, `R' ∧ R'' = 1`, `R² = 1`, `(E⁺)⁶ = 1`
  (`fibre_mul`, `wedge`). The page has these torsors under `μ_∞`, that is, for all `n` at once.
* P. 18, the function `g(z) = 27z²(z-1)²/4(z²-z+1)³`: `gFun_eq_zero_iff`, `gFun_eq_one_iff`,
  `gFun_inv`.
* P. 43: the arithmetic of the genus `(n-1)(n-2)/2` of the Fermat curves; the genus is not defined.
* Pp. 48, 50, 54: the conic `x² + y² + z² = 0` and its maps of degree `2` and `3`.

The sketches of Kummer theory of pp. 19 to 22 and the diagrams of pp. 52, 53 are not treated.

## References

* A. Grothendieck, folder 138, transcriptions `transcripts/138/batch-01.fr.tex`, `batch-02.fr.tex`,
  `batch-03.fr.tex`. The facsimile was read for the pages of the tagged statements. On p. 54, at the
  end of the second line, the sign of `(y - ix)²` is a minus written over a plus.
-/

@[expose] public noncomputable section

namespace Grothendieck.Folder138

/-! ### Pages 18 and 22: the fibres of `z ↦ zⁿ` -/

section Fibres

variable {K : Type*} [Field K] (n : ℕ)

/-- The fibre of `z ↦ zⁿ` over `c`: `E⁺`, `E⁻`, `R'`, `R''`, `R`, `S₁` for `c = -j`, `-j̄`, `1/2`,
`2`, `-1`, `1`. -/
@[montpellier "138, 18"]
def fibre (c : K) : Set K := {z | z ^ n = c}

variable {n}

/-- P. 18: `z³ⁿ = -1` and `zⁿ ≠ -1` if and only if `zⁿ = -j` or `zⁿ = -j̄`, where `j² + j + 1 = 0`
and `j̄ = j²`: `E = E⁺ ∪ E⁻`. -/
@[montpellier "138, 18"]
theorem mem_E_iff {j : K} (hj : j ^ 2 + j + 1 = 0) (h3 : (3 : K) ≠ 0) (z : K) :
    (z ^ (3 * n) = -1 ∧ z ^ n ≠ -1) ↔ z ∈ fibre n (-j) ∪ fibre n (-j ^ 2) := by
  have key : z ^ (3 * n) + 1 = (z ^ n + 1) * ((z ^ n + j) * (z ^ n + j ^ 2)) := by
    rw [mul_comm 3 n, pow_mul]
    linear_combination (-(z ^ n + 1) * (z ^ n + j - 1)) * hj
  have hz : z ^ (3 * n) = -1 ↔ (z ^ n + 1) * ((z ^ n + j) * (z ^ n + j ^ 2)) = 0 := by
    rw [← key]
    exact ⟨fun h => by rw [h]; ring, fun h => by linear_combination h⟩
  rw [hz, mul_eq_zero, mul_eq_zero]
  change _ ↔ z ^ n = -j ∨ z ^ n = -j ^ 2
  rw [eq_neg_iff_add_eq_zero, eq_neg_iff_add_eq_zero, Ne, eq_neg_iff_add_eq_zero]
  constructor
  · rintro ⟨h | h, h'⟩
    · exact absurd h h'
    · exact h
  · intro h
    refine ⟨.inr h, fun h' => h3 ?_⟩
    rcases h with h | h
    · linear_combination hj - (j + 2) * (h - h')
    · linear_combination (2 - j) * (hj - (h - h')) + (h - h')

/-- P. 18: `E ∪ R` is the set of the `z` with `z³ⁿ = -1`. -/
@[montpellier "138, 18"]
theorem mem_E_union_R_iff (z : K) :
    z ∈ {z : K | z ^ (3 * n) = -1 ∧ z ^ n ≠ -1} ∪ fibre n (-1) ↔ z ^ (3 * n) = -1 := by
  constructor
  · rintro (h | h)
    · exact h.1
    · rw [mul_comm, pow_mul, show z ^ n = -1 from h]
      ring
  · intro h
    by_cases h' : z ^ n = -1
    · exact .inr h'
    · exact .inl ⟨h, h'⟩

/-- P. 22: `z ↦ 1/z` exchanges the fibres over `c` and `c⁻¹`; in particular `E⁺` and `E⁻`, `R'` and
`R''`, and it preserves `R` and `S₁`. -/
@[montpellier "138, 22"]
theorem inv_mem_fibre (c z : K) : z⁻¹ ∈ fibre n c⁻¹ ↔ z ∈ fibre n c := by
  change z⁻¹ ^ n = c⁻¹ ↔ z ^ n = c
  rw [inv_pow, inv_inj]

/-- P. 22: a fibre over `c ≠ 0` is a torsor under `μ_n`: the quotient of two of its points is an
`n`-th root of unity, and the product of one of its points by such a root is in the fibre. -/
@[montpellier "138, 22"]
theorem fibre_torsor {c : K} (hc : c ≠ 0) (hn : n ≠ 0) {z : K} (hz : z ∈ fibre n c) (w : K) :
    w ∈ fibre n c ↔ ∃! ζ : K, ζ ^ n = 1 ∧ w = ζ * z := by
  have hz' : z ^ n = c := hz
  constructor
  · intro hw
    have hw' : w ^ n = c := hw
    have h0 : z ≠ 0 := fun h0 => hc (by rw [← hz', h0, zero_pow hn])
    refine ⟨w / z, ⟨by rw [div_pow, hw', hz', div_self hc], (div_mul_cancel₀ w h0).symm⟩, ?_⟩
    rintro ζ ⟨-, rfl⟩
    exact (mul_div_cancel_right₀ ζ h0).symm
  · rintro ⟨ζ, ⟨h1, rfl⟩, -⟩
    change (ζ * z) ^ n = c
    rw [mul_pow, h1, one_mul, hz']

/-- P. 22: the contracted product of the fibres over `c` and `d` is the fibre over `cd`: the product
maps the first two to the third, and every point of the third is such a product. -/
@[montpellier "138, 22"]
theorem fibre_mul {c d : K} (hc : c ≠ 0) (hn : n ≠ 0) (h : (fibre n c).Nonempty) :
    Set.image2 (· * ·) (fibre n c) (fibre n d) = fibre n (c * d) := by
  ext w
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    change (x * y) ^ n = c * d
    rw [mul_pow, show x ^ n = c from hx, show y ^ n = d from hy]
  · intro hw
    obtain ⟨z, hz⟩ := h
    have hz' : z ^ n = c := hz
    have h0 : z ≠ 0 := by
      rintro rfl
      rw [zero_pow hn] at hz'
      exact hc hz'.symm
    refine ⟨z, hz, w / z, ?_, mul_div_cancel₀ w h0⟩
    change (w / z) ^ n = d
    rw [div_pow, show w ^ n = c * d from hw, hz', mul_div_cancel_left₀ d hc]

/-- P. 22: `E⁺ ∧ E⁻ = 1`, `R' ∧ R'' = 1`, `R² = 1`, `(E⁺)⁶ = 1`, in terms of the points of the line
over which these fibres lie; with `fibre_mul`, the products of the torsors are the trivial torsor
`S₁ = μ_n`. -/
@[montpellier "138, 22"]
theorem wedge {j : K} (hj : j ^ 2 + j + 1 = 0) (h2 : (2 : K) ≠ 0) :
    -j * -j ^ 2 = 1 ∧ (1 / 2 : K) * 2 = 1 ∧ (-1 : K) * -1 = 1 ∧ (-j) ^ 6 = 1 := by
  refine ⟨by linear_combination (j - 1) * hj, by field_simp, by ring, ?_⟩
  linear_combination (j - 1) * (j ^ 3 + 1) * hj

end Fibres

/-- P. 18: `ℚ[E ∪ R] = ℚ[μ_{6n}]`. -/
@[montpellier "138, 18"]
theorem adjoin_E_union_R {n : ℕ} (hn : n ≠ 0) :
    IntermediateField.adjoin ℚ {z : ℂ | z ^ (3 * n) = -1} =
      IntermediateField.adjoin ℚ {z : ℂ | z ^ (6 * n) = 1} := by
  apply le_antisymm
  · refine IntermediateField.adjoin.mono _ _ _ fun z hz => ?_
    change z ^ (6 * n) = 1
    rw [show 6 * n = 3 * n * 2 by ring, pow_mul, show z ^ (3 * n) = -1 from hz]
    norm_num
  · rw [IntermediateField.adjoin_le_iff]
    intro z hz
    have hz : z ^ (6 * n) = 1 := hz
    have h6 : 6 * n ≠ 0 := by positivity
    have : NeZero (6 * n) := ⟨h6⟩
    have hp := Complex.isPrimitiveRoot_exp (6 * n) h6
    obtain ⟨i, -, rfl⟩ := hp.eq_pow_of_pow_eq_one hz
    refine pow_mem (IntermediateField.subset_adjoin ℚ _ ?_) i
    have h1 : (Complex.exp (2 * Real.pi * Complex.I / (6 * n : ℕ)) ^ (3 * n)) ^ 2 = 1 := by
      rw [← pow_mul, show 3 * n * 2 = 6 * n by ring, hp.pow_eq_one]
    refine (sq_eq_one_iff.1 h1).resolve_left ?_
    exact hp.pow_ne_one_of_pos_of_lt (by positivity) (by omega)

/-- P. 18: `ℚ[R', R''] = ℚ[R']`. -/
@[montpellier "138, 18"]
theorem adjoin_R'_union_R'' (n : ℕ) :
    IntermediateField.adjoin ℚ (fibre n (1 / 2 : ℂ) ∪ fibre n 2) =
      IntermediateField.adjoin ℚ (fibre n (1 / 2 : ℂ)) := by
  refine le_antisymm (IntermediateField.adjoin_le_iff.2 ?_)
    (IntermediateField.adjoin.mono _ _ _ Set.subset_union_left)
  rintro z (hz | hz)
  · exact IntermediateField.subset_adjoin ℚ _ hz
  · rw [← inv_inv z]
    refine inv_mem (IntermediateField.subset_adjoin ℚ _ ?_)
    rw [one_div]
    exact (inv_mem_fibre 2 z).2 hz

/-! ### Page 18: the function `g` -/

section G

variable {K : Type*} [Field K]

/-- P. 18: `g(z) = 27z²(z-1)²/4(z²-z+1)³`. -/
@[montpellier "138, 18"]
def gFun (z : K) : K := 27 * z ^ 2 * (z - 1) ^ 2 / (4 * (z ^ 2 - z + 1) ^ 3)

/-- P. 18: `4(z²-z+1)³ - 27z²(z-1)² = 4((z+1)(z-1/2)(z-2))² = ((z+1)(2z²-5z+2))²`. -/
@[montpellier "138, 18"]
theorem g_identity (h2 : (2 : K) ≠ 0) (z : K) :
    4 * (z ^ 2 - z + 1) ^ 3 - 27 * z ^ 2 * (z - 1) ^ 2 =
        4 * ((z + 1) * (z - 1 / 2) * (z - 2)) ^ 2 ∧
      4 * (z ^ 2 - z + 1) ^ 3 - 27 * z ^ 2 * (z - 1) ^ 2 =
        ((z + 1) * (2 * z ^ 2 - 5 * z + 2)) ^ 2 := by
  refine ⟨?_, by ring⟩
  field_simp
  ring

/-- P. 18: the denominator of `g` vanishes exactly at `-j` and `-j̄`: these points go to `∞`, with
order `3`. -/
@[montpellier "138, 18"]
theorem g_denominator {j : K} (hj : j ^ 2 + j + 1 = 0) (z : K) :
    z ^ 2 - z + 1 = (z + j) * (z + j ^ 2) := by
  linear_combination (-z - j + 1) * hj

/-- P. 18: `g(z) = 1` if and only if `z` is `-1`, `1/2` or `2`; with `g_identity` the order
is `2`. -/
@[montpellier "138, 18"]
theorem gFun_eq_one_iff (h2 : (2 : K) ≠ 0) (z : K) (hz : z ^ 2 - z + 1 ≠ 0) :
    gFun z = 1 ↔ z = -1 ∨ z = 1 / 2 ∨ z = 2 := by
  have h4 : (4 : K) ≠ 0 := by
    rw [show (4 : K) = 2 * 2 by norm_num]
    exact mul_ne_zero h2 h2
  rw [gFun, div_eq_one_iff_eq (mul_ne_zero h4 (pow_ne_zero 3 hz)), eq_comm, ← sub_eq_zero,
    (g_identity h2 z).1, mul_eq_zero, or_iff_right h4, sq_eq_zero_iff, mul_eq_zero, mul_eq_zero,
    sub_eq_zero, sub_eq_zero, ← eq_neg_iff_add_eq_zero, or_assoc]

/-- P. 18: `g` vanishes exactly at `0` and `1`, with order `2` by its expression, and
`g(1/z) = g(z)`, so that it vanishes also at `∞`, with order `2`. -/
@[montpellier "138, 18"]
theorem gFun_eq_zero_iff (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (z : K) (hz : z ^ 2 - z + 1 ≠ 0) :
    gFun z = 0 ↔ z = 0 ∨ z = 1 := by
  have h4 : (4 : K) ≠ 0 := by
    rw [show (4 : K) = 2 * 2 by norm_num]
    exact mul_ne_zero h2 h2
  have h27 : (27 : K) ≠ 0 := by
    rw [show (27 : K) = 3 ^ 3 by norm_num]
    exact pow_ne_zero 3 h3
  rw [gFun, div_eq_zero_iff, or_iff_left (mul_ne_zero h4 (pow_ne_zero 3 hz)), mul_eq_zero,
    mul_eq_zero, or_iff_right h27, sq_eq_zero_iff, sq_eq_zero_iff, sub_eq_zero]

/-- `g(1/z) = g(z)`. -/
theorem gFun_inv {z : K} (hz : z ≠ 0) : gFun z⁻¹ = gFun z := by
  have h : z⁻¹ ^ 2 - z⁻¹ + 1 = (z ^ 2 - z + 1) / z ^ 2 := by
    field_simp
    ring
  rw [gFun, gFun, h, div_pow, mul_div_assoc', div_div_eq_mul_div]
  congr 1
  field_simp
  ring

end G

/-! ### Page 43: the genus of the Fermat curves -/

/-- P. 43: for `n ≥ 1` the number `(n-1)(n-2)/2`, the genus of the Fermat curve of degree `n`,
is `0` if and only if `n = 1, 2` and `1` if and only if `n = 3`; it is `3`, `10`, `55` for `n = 4`,
`6`, `12`. That this number is the genus is not proved. -/
@[montpellier "138, 43"]
theorem fermat_genus {n : ℕ} (hn : 1 ≤ n) :
    ((n - 1) * (n - 2) / 2 = 0 ↔ n = 1 ∨ n = 2) ∧ ((n - 1) * (n - 2) / 2 = 1 ↔ n = 3) ∧
      (4 - 1) * (4 - 2) / 2 = 3 ∧ (6 - 1) * (6 - 2) / 2 = 10 ∧ (12 - 1) * (12 - 2) / 2 = 55 := by
  have h : n ≤ 3 ∨ 3 ≤ (n - 1) * (n - 2) / 2 := by
    rcases Nat.lt_or_ge 3 n with h | h
    · right
      have := Nat.mul_le_mul (show 3 ≤ n - 1 by omega) (show 2 ≤ n - 2 by omega)
      omega
    · exact .inl h
  refine ⟨?_, ?_, rfl, rfl, rfl⟩ <;> rcases h with h | h
  · interval_cases n <;> simp
  · exact ⟨fun h' => by omega, fun h' => by rcases h' with rfl | rfl <;> simp at h⟩
  · interval_cases n <;> simp
  · exact ⟨fun h' => by omega, fun h' => by subst h'; simp at h⟩

/-! ### Pages 48, 50 and 54: the conic -/

section Conic

variable {K : Type*} [Field K]

/-- P. 48: with `x' = -x(x²-3y²)`, `y' = y(y²-3x²)`, `z' = z³`, the sum of the squares is
`x⁶ + y⁶ + z⁶ + 3x²y²(x²+y²)`. -/
@[montpellier "138, 48"]
theorem cubic_sum (x y z : K) :
    (-x * (x ^ 2 - 3 * y ^ 2)) ^ 2 + (y * (y ^ 2 - 3 * x ^ 2)) ^ 2 + (z ^ 3) ^ 2 =
      x ^ 6 + y ^ 6 + z ^ 6 + 3 * x ^ 2 * y ^ 2 * (x ^ 2 + y ^ 2) := by
  ring

/-- P. 48: on the conic `x² + y² + z² = 0` this sum is `x⁶ + y⁶ + z⁶ - 3x²y²z²`. The page stops
there; the sum is in fact zero, so that `(x, y, z) ↦ (x', y', z')` maps the conic to itself. -/
@[montpellier "138, 48"]
theorem cubic_conic {x y z : K} (h : x ^ 2 + y ^ 2 + z ^ 2 = 0) :
    x ^ 6 + y ^ 6 + z ^ 6 + 3 * x ^ 2 * y ^ 2 * (x ^ 2 + y ^ 2) =
        x ^ 6 + y ^ 6 + z ^ 6 - 3 * x ^ 2 * y ^ 2 * z ^ 2 ∧
      (-x * (x ^ 2 - 3 * y ^ 2)) ^ 2 + (y * (y ^ 2 - 3 * x ^ 2)) ^ 2 + (z ^ 3) ^ 2 = 0 := by
  constructor
  · linear_combination (3 * x ^ 2 * y ^ 2) * h
  · linear_combination ((x ^ 2 + y ^ 2) ^ 2 - (x ^ 2 + y ^ 2) * z ^ 2 + z ^ 4) * h

/-- P. 48: `λ` is a critical value of `p/q` at `x`, that is, `p(x) - λq(x) = 0` and
`p'(x) - λq'(x) = 0`, only if `p'q - q'p` vanishes at `x`; where `q(x) ≠ 0` the converse holds with
`λ = p(x)/q(x)`. -/
@[montpellier "138, 48"]
theorem critical_iff (p q : Polynomial K) {x : K} (hq : q.eval x ≠ 0) :
    (∃ c : K, p.eval x - c * q.eval x = 0 ∧ p.derivative.eval x - c * q.derivative.eval x = 0) ↔
      p.derivative.eval x * q.eval x - q.derivative.eval x * p.eval x = 0 := by
  constructor
  · rintro ⟨c, h1, h2⟩
    linear_combination q.eval x * h2 - q.derivative.eval x * h1
  · intro h
    refine ⟨p.eval x / q.eval x, by rw [div_mul_cancel₀ _ hq, sub_self], ?_⟩
    field_simp
    linear_combination h

/-- P. 50: `cos 2u = (1-tg²u)/(1+tg²u)`, `sin 2u = 2tg u/(1+tg²u)`. -/
@[montpellier "138, 50"]
theorem double_angle {u : ℝ} (hu : Real.cos u ≠ 0) :
    Real.cos (2 * u) = (1 - Real.tan u ^ 2) / (1 + Real.tan u ^ 2) ∧
      Real.sin (2 * u) = 2 * Real.tan u / (1 + Real.tan u ^ 2) := by
  have h1 : (1 : ℝ) + Real.tan u ^ 2 ≠ 0 := by positivity
  have h2 := Real.sin_sq_add_cos_sq u
  have ht : Real.tan u * Real.cos u = Real.sin u := Real.tan_mul_cos hu
  constructor
  · rw [eq_div_iff h1, Real.cos_two_mul', ← ht]
    rw [← ht] at h2
    linear_combination (1 - Real.tan u ^ 2) * h2
  · rw [eq_div_iff h1, Real.sin_two_mul, ← ht]
    rw [← ht] at h2
    linear_combination 2 * Real.tan u * h2

/-- P. 50: `(1-t², 2t, 1+t²)` parametrises the conic `x² + y² = z²`, with
`(x', y', z') = (x²-y², 2xy, x²+y²)` for `t = y/x`. -/
@[montpellier "138, 50"]
theorem conic_param (t x y : K) : (1 - t ^ 2) ^ 2 + (2 * t) ^ 2 = (1 + t ^ 2) ^ 2 ∧
    (x ^ 2 - y ^ 2) ^ 2 + (2 * x * y) ^ 2 - (x ^ 2 + y ^ 2) ^ 2 = 0 ∧
    (x ≠ 0 → x ^ 2 - y ^ 2 = x ^ 2 * (1 - (y / x) ^ 2) ∧ 2 * x * y = x ^ 2 * (2 * (y / x)) ∧
      x ^ 2 + y ^ 2 = x ^ 2 * (1 + (y / x) ^ 2)) := by
  refine ⟨by ring, by ring, fun hx => ⟨?_, ?_, ?_⟩⟩ <;> field_simp

variable {i : K} (hi : i ^ 2 = -1)

include hi

/-- P. 50: `z = 0`, that is, `t = ∓i`, gives `x = 2`, `y = ∓2i`, a point proportional to
`(±i, 1, 0)`. Here for `t = -i`; the other case is the same with `-i` for `i`. -/
@[montpellier "138, 50"]
theorem conic_at_infinity {t : K} (ht : t = -i) :
    1 + t ^ 2 = 0 ∧ 1 - t ^ 2 = 2 ∧ 2 * t = -2 * i ∧ i * 2 = 2 * i ∧ i * (-2 * i) = 2 * 1 := by
  subst ht
  refine ⟨?_, ?_, by ring, by ring, ?_⟩
  · linear_combination hi
  · linear_combination -hi
  · linear_combination -2 * hi

/-- P. 50: `s = -(t+i)/(t-i) = -(t+i)²/(t²+1) = -(t²-1)/(t²+1) - 2it/(t²+1)`. -/
@[montpellier "138, 50"]
theorem cayley (t : K) (h : t - i ≠ 0) (h' : t + i ≠ 0) :
    -((t + i) / (t - i)) = -((t + i) ^ 2 / (t ^ 2 + 1)) ∧
      -((t + i) ^ 2 / (t ^ 2 + 1)) = -((t ^ 2 - 1) / (t ^ 2 + 1)) - 2 * i * t / (t ^ 2 + 1) := by
  have h1 : t ^ 2 + 1 = (t - i) * (t + i) := by linear_combination hi
  have h2 : t ^ 2 + 1 ≠ 0 := h1 ▸ mul_ne_zero h h'
  constructor
  · rw [h1]
    field_simp
  · field_simp
    linear_combination -hi

/-- P. 54: with `X = (y²-x²)/z²` and `Y = -2xy/z²`, `X + iY = (y-ix)²/z²`; and
`(y-ix)³ = y(y²-3x²) + ix(x²-3y²)`. -/
@[montpellier "138, 54"]
theorem conic_square (x y z : K) :
    (y ^ 2 - x ^ 2) / z ^ 2 + i * (-(2 * x * y) / z ^ 2) = (y - i * x) ^ 2 / z ^ 2 ∧
      (y - i * x) ^ 3 = y * (y ^ 2 - 3 * x ^ 2) + i * (x * (x ^ 2 - 3 * y ^ 2)) := by
  constructor
  · rw [mul_div_assoc', ← add_div]
    congr 1
    linear_combination (-x ^ 2) * hi
  · linear_combination (3 * x ^ 2 * y - i * x ^ 3) * hi

/-- P. 54: if `(y-ix)ⁿ = B - iA`, then `(y-ix)²ⁿ = P + iQ` with `P = B² - A²` and `Q = -2AB`. -/
@[montpellier "138, 54"]
theorem conic_power {n : ℕ} {x y A B : K} (h : (y - i * x) ^ n = B - i * A) :
    (y - i * x) ^ (2 * n) = (B ^ 2 - A ^ 2) + i * (-2 * A * B) := by
  rw [mul_comm 2 n, pow_mul, h]
  linear_combination A ^ 2 * hi

/-- Polynomials `(Aₙ, Bₙ)` in `x`, `y` with integral coefficients, `A₀ = 0`, `B₀ = 1`,
`Aₙ₊₁ = yAₙ + xBₙ`, `Bₙ₊₁ = yBₙ - xAₙ`. -/
def conicPair {R : Type*} [CommRing R] (x y : R) : ℕ → R × R
  | 0 => (0, 1)
  | n + 1 => (y * (conicPair x y n).1 + x * (conicPair x y n).2,
      y * (conicPair x y n).2 - x * (conicPair x y n).1)

/-- `(y - ix)ⁿ = Bₙ - iAₙ`. -/
theorem conicPair_spec (x y : K) (n : ℕ) :
    (y - i * x) ^ n = (conicPair x y n).2 - i * (conicPair x y n).1 := by
  induction n with
  | zero => simp [conicPair]
  | succ n ih =>
    rw [pow_succ, ih, conicPair]
    linear_combination x * (conicPair x y n).1 * hi

/-- P. 54: the page asks for `x'`, `y'`, `z'`, rational functions of `x`, `y`, `z`, with
`(X + iY)ⁿ = (y'² - x'²)/z'² ∓ 2i x'y'/z'²`, for instance with `z' = zⁿ`, and leaves a question
mark. With the sign `-` one may take `z' = zⁿ`, `x' = Aₙ`, `y' = Bₙ`, polynomials with integral
coefficients. The answer is ours; the sign of the page is overwritten. -/
theorem conic_question (x y z : K) (n : ℕ) :
    ((y ^ 2 - x ^ 2) / z ^ 2 + i * (-(2 * x * y) / z ^ 2)) ^ n =
      ((conicPair x y n).2 ^ 2 - (conicPair x y n).1 ^ 2) / (z ^ n) ^ 2 -
        2 * i * ((conicPair x y n).1 * (conicPair x y n).2 / (z ^ n) ^ 2) := by
  rw [(conic_square hi x y z).1, div_pow, ← pow_mul, conic_power hi (conicPair_spec hi x y n),
    ← pow_mul, ← pow_mul, mul_comm n 2]
  ring

end Conic

end Grothendieck.Folder138
