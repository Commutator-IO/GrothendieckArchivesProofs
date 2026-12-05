/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
import Grothendieck.Attr

/-!
# Folder 6, page 48: the Weil polynomial `T⁴ + T³ + 5T + 25`, the arithmetic core

Page 48 claims that every surface isogenous to a product `E × F` of elliptic curves is itself a
product `E′ × F′`. This is false: the quotient of `E × F` by the graph of an isomorphism
`E[ℓ] ≅ F[ℓ]` is not a product. The modernised reading `transcripts/6/6.modern.tex` replaces
the argument: the non-simple locus of Manin's family is a countable union of curves over `F̄_p`,
and by Honda–Tate there is a simple abelian surface of `p`-rank 1 over `F_p`. For `p = 5` the
reading's footnote gives the witness, the Weil polynomial

  `P = T⁴ + T³ + 5T + 25`.

Honda–Tate needs `P` to be a `5`-Weil polynomial (every complex root of absolute value `√5`);
the slopes `0, ½, ½, 1` of its `5`-adic Newton polygon give `p`-rank 1; simplicity over `F_5`
needs `P` irreducible over `ℚ`; and absolute simplicity (simple over every `F_{5^n}`) needs no
power `πⁿ` of a root to generate a field of degree `< 4`, since the Frobenius of the surface over
`F_{5^n}` is `πⁿ`. This is finding `6-same-formal-group-not-isogenous` of
`src/content/findings.ts`. This file proves these four arithmetic facts, and nothing about
abelian varieties.

## Main results

* `irreducible_weilPoly`, `irreducible_map_weilPoly`: `P` is irreducible over `ℤ` and over `ℚ`.
  Rational roots are excluded because `P > 0` on any ordered ring (`weilPoly_pos`), quadratic
  factors by comparing coefficients over `ℤ` (Gauss's lemma passes to `ℚ`).
* `norm_eq_sqrt_five`: every complex root of `P` has absolute value `√5`. With `x = z + 5/z`,
  `P(z) / z² = x² + x − 10` (`sq_add_sub_ten_eq_zero`); both values of `x` are real with
  `x² < 20` (`im_eq_zero_and_sq_lt`), so `z² − x z + 5 = 0` has two complex conjugate roots of
  product `5`.
* The `5`-adic Newton polygon, through the roots:
  - `exists_root_norm_one`, `exists_root_norm_inv_five`: by Hensel's lemma, `P` has a root of
    norm `1` (near `−1`) and a root of norm `5⁻¹` (`5 s`, `s` near `−1`) in `ℤ_5`;
  - `exists_factorization`: over `ℤ_5`, `P = (T − α)(T − β)(T² + bT + c)` with `‖α‖ = 1`,
    `‖β‖ = 5⁻¹`, `‖b‖ ≤ 5⁻¹`, `‖c‖ = 5⁻¹` (an Eisenstein quadratic factor), stated through the
    four coefficient identities;
  - `norm_sq_eq_of_eisenstein`: in an ultrametric field, a root `r` of `T² + bT + c` with
    `‖b‖ ≤ 5⁻¹` and `‖c‖ = 5⁻¹` has `‖r‖² = 5⁻¹`;
  - `roots_weilPoly` (`roots_weilPoly_padicAlgCl` for `ℚ̄_5`): in an algebraically closed
    ultrametric normed field over `ℚ_5`, the roots of `P`, with multiplicity, are four elements
    of norms `1`, `5⁻¹`, `5^{-1/2}`, `5^{-1/2}`, i.e. `5`-adic valuations (slopes)
    `0, 1, ½, ½`.
* `natDegree_minpoly_pow`, `finrank_adjoin_pow`: for any root `π` of `P` in a field of
  characteristic zero and any `n ≥ 1`, `πⁿ` has degree `4` over `ℚ`. The degree `d` of `πⁿ`
  divides `4`; every root `ρ` of `P` in `ℚ̄_5` makes `ρⁿ` a root of the minimal polynomial of
  `πⁿ`; and the roots of norms `1`, `5⁻¹`, `5^{-1/2}` have `n`-th powers of three different
  norms, so `d ≥ 3`, hence `d = 4`. This is the issue's « conjugates of a power would pair roots
  of different slopes », for every `n`, not only up to the 12th power.

## Not formalised (hypotheses of the reading)

* Honda–Tate theory: that a `q`-Weil polynomial irreducible over `ℚ` with these slopes is the
  characteristic polynomial of the Frobenius of a simple abelian surface of `p`-rank 1 over
  `F_5`, and that absolute simplicity follows from the degree of the powers.
* Manin's family, its non-simple locus, and the quotient of `E × F` by the graph of
  `E[ℓ] ≅ F[ℓ]` (quotients of abelian varieties by finite subgroups are not in Mathlib).
* Newton polygons themselves: Mathlib has none, so the slopes are stated through the norms of
  the roots in `ℚ̄_5` (`PadicAlgCl 5`). Read on the coefficients, the polygon has vertices
  `(0, 2), (1, 1), (3, 0), (4, 0)` (`v₅(25) = 2`, `v₅(5) = 1`, `v₅(1) = 0`); this reading is not
  stated separately.

## References

* A. Grothendieck, folder 6, p. 48 (finding `6-same-formal-group-not-isogenous`); modernised
  reading `transcripts/6/6.modern.tex`, p. 48 and its Honda–Tate footnote
-/

@[expose] public section

namespace Grothendieck.Folder6

open Polynomial

/-- The Weil polynomial `T⁴ + T³ + 5T + 25` of the reading's footnote to p. 48 (`p = 5`). -/
noncomputable def weilPoly : ℤ[X] := X ^ 4 + X ^ 3 + C 5 * X + C 25

theorem monic_weilPoly : weilPoly.Monic := by unfold weilPoly; monicity!

theorem natDegree_weilPoly : weilPoly.natDegree = 4 := by unfold weilPoly; compute_degree!

theorem aeval_weilPoly {A : Type*} [CommRing A] (z : A) :
    aeval z weilPoly = z ^ 4 + z ^ 3 + 5 * z + 25 := by
  simp [weilPoly, map_ofNat]

/-! ## Irreducibility over `ℚ` -/

section Irreducible

/-- A monic polynomial of degree 2 is `X² + a₁ X + a₀`. -/
theorem eq_X_sq_add_of_monic {R : Type*} [CommRing R] {f : R[X]} (hf : f.Monic)
    (h : f.natDegree = 2) : f = X ^ 2 + C (f.coeff 1) * X + C (f.coeff 0) := by
  ext n
  rcases n with _ | _ | _ | n
  · simp
  · simp
  · have : f.coeff 2 = 1 := h ▸ hf.coeff_natDegree
    simp [this]
  · simp [coeff_X_pow, coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < n + 3)]

/-- `P` takes only positive values on an ordered ring: `4P = (2t² + t − 8)² + 31t² + 36t + 36`.
In particular `P` has no real root. -/
theorem weilPoly_pos {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] (t : R) :
    0 < t ^ 4 + t ^ 3 + 5 * t + 25 := by
  nlinarith [sq_nonneg (2 * t ^ 2 + t - 8), sq_nonneg (31 * t + 18)]

/-- `P` is irreducible over `ℤ`: it has no integer root (`weilPoly_pos`), and a factorisation
`(T² + aT + b)(T² + cT + d)` would give `a + c = 1`, `b + d + ac = 0`, `ad + bc = 5`, `bd = 25`,
which has no integer solution. -/
@[montpellier "6, 48"]
theorem irreducible_weilPoly : Irreducible weilPoly := by
  rw [monic_weilPoly.irreducible_iff_natDegree', natDegree_weilPoly]
  refine ⟨fun h ↦ by simpa [h] using natDegree_weilPoly, fun f g hf hg hfg hg' ↦ ?_⟩
  have hdeg : f.natDegree + g.natDegree = 4 := by
    rw [← hf.natDegree_mul hg, hfg, natDegree_weilPoly]
  simp only [Finset.mem_Ioc, show 4 / 2 = 2 from rfl] at hg'
  obtain h1 | h2 : g.natDegree = 1 ∨ g.natDegree = 2 := by omega
  · have hr : aeval (-g.coeff 0) weilPoly = 0 := by
      rw [← hfg, map_mul, hg.eq_X_add_C h1]; simp
    rw [aeval_weilPoly] at hr
    exact (weilPoly_pos (-g.coeff 0)).ne' hr
  · rw [eq_X_sq_add_of_monic hf (by omega), eq_X_sq_add_of_monic hg h2] at hfg
    set a := f.coeff 1; set b := f.coeff 0; set c := g.coeff 1; set d := g.coeff 0
    have e : (X ^ 2 + C a * X + C b) * (X ^ 2 + C c * X + C d) = X ^ 4 + C (a + c) * X ^ 3 +
        C (b + d + a * c) * X ^ 2 + C (a * d + b * c) * X + C (b * d) := by
      simp only [C_add, C_mul]; ring
    rw [e] at hfg
    have k0 := congrArg (fun p : ℤ[X] ↦ p.coeff 0) hfg
    have k1 := congrArg (fun p : ℤ[X] ↦ p.coeff 1) hfg
    have k2 := congrArg (fun p : ℤ[X] ↦ p.coeff 2) hfg
    have k3 := congrArg (fun p : ℤ[X] ↦ p.coeff 3) hfg
    simp only [weilPoly, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at k0 k1 k2 k3
    norm_num at k0 k1 k2 k3
    have hb : b.natAbs ≤ 25 :=
      Nat.le_of_dvd (by norm_num) (by simpa using Int.natAbs_dvd_natAbs.2 ⟨d, k0.symm⟩)
    have : -25 ≤ b ∧ b ≤ 25 := by omega
    obtain ⟨hb1, hb2⟩ := this
    interval_cases b <;> first | omega | (
      have : a ≤ 4 := by nlinarith
      have : -3 ≤ a := by nlinarith
      interval_cases a <;> omega)

/-- `P` is irreducible over `ℚ` (Gauss's lemma). -/
@[montpellier "6, 48"]
theorem irreducible_map_weilPoly : Irreducible (weilPoly.map (algebraMap ℤ ℚ)) :=
  monic_weilPoly.irreducible_iff_irreducible_map_fraction_map.1 irreducible_weilPoly

end Irreducible

/-! ## The complex roots have absolute value `√5` -/

section Complex

/-- A complex root `z` of `P` is nonzero, and `x = z + 5/z` satisfies `x² + x − 10 = 0`. -/
theorem sq_add_sub_ten_eq_zero {z : ℂ} (hz : aeval z weilPoly = 0) :
    z ≠ 0 ∧ (z + 5 / z) ^ 2 + (z + 5 / z) - 10 = 0 := by
  rw [aeval_weilPoly] at hz
  have hz0 : z ≠ 0 := by rintro rfl; norm_num at hz
  exact ⟨hz0, by field_simp; linear_combination hz⟩

/-- The roots of `x² + x − 10` are real (`(−1 ± √41)/2`) of square `< 20`, i.e. of absolute
value `< 2√5`. -/
theorem im_eq_zero_and_sq_lt {x : ℂ} (hx : x ^ 2 + x - 10 = 0) : x.im = 0 ∧ x.re ^ 2 < 20 := by
  have h1 : x.re * x.im + x.im * x.re + x.im = 0 := by
    simpa [pow_two] using congrArg Complex.im hx
  have h2 : x.re * x.re - x.im * x.im + x.re - 10 = 0 := by
    simpa [pow_two] using congrArg Complex.re hx
  have him : x.im = 0 := by
    by_contra h
    have : 2 * x.re + 1 = 0 := by
      apply mul_left_cancel₀ h; linear_combination h1
    nlinarith [sq_nonneg x.im]
  refine ⟨him, ?_⟩
  rw [him] at h2
  nlinarith

/-- Every complex root of `P` has absolute value `√5`: `P` is a `5`-Weil polynomial. -/
@[montpellier "6, 48"]
theorem norm_eq_sqrt_five {z : ℂ} (hz : aeval z weilPoly = 0) : ‖z‖ = √5 := by
  obtain ⟨hz0, hq⟩ := sq_add_sub_ten_eq_zero hz
  obtain ⟨him, hre⟩ := im_eq_zero_and_sq_lt hq
  set x := z + 5 / z with hx
  have hzx : z ^ 2 - x * z + 5 = 0 := by rw [hx]; field_simp; ring
  have h1 : z.re * z.im + z.im * z.re - x.re * z.im = 0 := by
    simpa [pow_two, him] using congrArg Complex.im hzx
  have h2 : z.re * z.re - z.im * z.im - x.re * z.re + 5 = 0 := by
    simpa [pow_two, him] using congrArg Complex.re hzx
  have hv : z.im ≠ 0 := by
    intro hv
    rw [hv] at h2
    nlinarith [sq_nonneg (2 * z.re - x.re)]
  have hu : 2 * z.re = x.re := by
    apply mul_left_cancel₀ hv; linear_combination h1
  rw [Complex.norm_def, Complex.normSq_apply]
  congr 1
  linear_combination -h2 + z.re * hu

end Complex

/-! ## The `5`-adic Newton polygon: slopes `0, ½, ½, 1` -/

section Padic

theorem fact_prime_five : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

attribute [local instance] fact_prime_five

theorem norm_five : ‖(5 : ℤ_[5])‖ = 5⁻¹ := by simpa using PadicInt.norm_p (p := 5)

theorem norm_four : ‖(4 : ℤ_[5])‖ = 1 := by
  simpa using PadicInt.norm_natCast_eq_one_iff (p := 5) (n := 4) |>.2 (by norm_num)

theorem norm_eighty_four : ‖(84 : ℤ_[5])‖ = 1 := by
  simpa using PadicInt.norm_natCast_eq_one_iff (p := 5) (n := 84) |>.2 (by norm_num)

theorem norm_eq_one_of_norm_add_one_lt {x : ℤ_[5]} (h : ‖x + 1‖ < 1) : ‖x‖ = 1 := by
  have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := x + 1) (y := -1)
    (by rw [norm_neg, norm_one]; exact h.ne)
  simpa [h.le] using this

theorem norm_le_inv_five_of_lt_one {x : ℤ_[5]} (h : ‖x‖ < 1) : ‖x‖ ≤ 5⁻¹ := by
  obtain ⟨y, rfl⟩ := (PadicInt.norm_lt_one_iff_dvd x).1 h
  rw [norm_mul, PadicInt.norm_p]
  have := PadicInt.norm_le_one y
  push_cast; nlinarith

/-- Slope `0`: by Hensel's lemma at `−1` (`P(−1) = 20`, `P′(−1) = 4`), `P` has a root `α` in
`ℤ_5` with `‖α + 1‖ < 1`, hence `‖α‖ = 1`. -/
@[montpellier "6, 48"]
theorem exists_root_norm_one : ∃ α : ℤ_[5], aeval α weilPoly = 0 ∧ ‖α + 1‖ < 1 := by
  have h1 : aeval (-1 : ℤ_[5]) weilPoly = 5 * 4 := by rw [aeval_weilPoly]; norm_num
  have h2 : aeval (-1 : ℤ_[5]) (derivative weilPoly) = 4 := by
    simp [weilPoly, map_ofNat]; norm_num
  obtain ⟨z, hz, hlt, -⟩ := hensels_lemma (F := weilPoly) (a := -1)
    (by rw [h1, h2, norm_mul, norm_five, norm_four]; norm_num)
  exact ⟨z, hz, by simpa [h2, norm_four] using hlt⟩

/-- `P(5S) / 25 = 25S⁴ + 5S³ + S + 1`. -/
noncomputable def weilPolyScaled : ℤ[X] := C 25 * X ^ 4 + C 5 * X ^ 3 + X + 1

/-- Slope `1`: by Hensel's lemma at `−1` for `P(5S)/25` (value `20`, derivative `−84`), `P` has
a root `β = 5s` in `ℤ_5` with `‖β‖ = 5⁻¹`. -/
@[montpellier "6, 48"]
theorem exists_root_norm_inv_five : ∃ β : ℤ_[5], aeval β weilPoly = 0 ∧ ‖β‖ = 5⁻¹ := by
  have h1 : aeval (-1 : ℤ_[5]) weilPolyScaled = 5 * 4 := by
    simp [weilPolyScaled, map_ofNat]; norm_num
  have h2 : aeval (-1 : ℤ_[5]) (derivative weilPolyScaled) = -84 := by
    simp [weilPolyScaled, map_ofNat]; norm_num
  obtain ⟨s, hs, hlt, -⟩ := hensels_lemma (F := weilPolyScaled) (a := -1)
    (by rw [h1, h2, norm_mul, norm_five, norm_four, norm_neg, norm_eighty_four]; norm_num)
  refine ⟨5 * s, ?_, ?_⟩
  · rw [aeval_weilPoly]; simp [weilPolyScaled, map_ofNat] at hs; linear_combination 25 * hs
  · rw [norm_mul, norm_five,
      norm_eq_one_of_norm_add_one_lt (by simpa [h2, norm_eighty_four] using hlt), mul_one]

/-- Over `ℤ_5`, `P = (T − α)(T − β)(T² + bT + c)` with `‖α‖ = 1`, `‖β‖ = 5⁻¹`, `‖b‖ ≤ 5⁻¹`,
`‖c‖ = 5⁻¹`: the last factor is Eisenstein. The factorisation is stated through its four
coefficient identities. -/
@[montpellier "6, 48"]
theorem exists_factorization : ∃ α β b c : ℤ_[5], ‖α‖ = 1 ∧ ‖β‖ = 5⁻¹ ∧ ‖b‖ ≤ 5⁻¹ ∧
    ‖c‖ = 5⁻¹ ∧ b - α - β = 1 ∧ c - (α + β) * b + α * β = 0 ∧
    α * β * b - (α + β) * c = 5 ∧ α * β * c = 25 := by
  obtain ⟨α, hα, hα1⟩ := exists_root_norm_one
  obtain ⟨β, hβ, hβn⟩ := exists_root_norm_inv_five
  rw [aeval_weilPoly] at hα hβ
  have hαn := norm_eq_one_of_norm_add_one_lt hα1
  have hne : α - β ≠ 0 := fun h ↦ by
    rw [sub_eq_zero] at h; rw [h, hβn] at hαn; norm_num at hαn
  have e3 : α * β * (1 + α + β) - (α + β) * (α ^ 2 + α * β + β ^ 2 + α + β) = 5 := by
    apply mul_left_cancel₀ hne; linear_combination -(hα - hβ)
  have e4 : α * β * (α ^ 2 + α * β + β ^ 2 + α + β) = 25 := by
    linear_combination -hα - α * e3
  refine ⟨α, β, 1 + α + β, α ^ 2 + α * β + β ^ 2 + α + β, hαn, hβn,
    norm_le_inv_five_of_lt_one ?_, ?_, by ring, by ring, e3, e4⟩
  · calc ‖1 + α + β‖ ≤ max ‖α + 1‖ ‖β‖ := by
          rw [show 1 + α + β = (α + 1) + β by ring]; exact IsUltrametricDist.norm_add_le_max _ _
      _ < 1 := max_lt hα1 (by rw [hβn]; norm_num)
  · have := congrArg norm e4
    rw [norm_mul, norm_mul, hαn, hβn, show (25 : ℤ_[5]) = 5 * 5 by norm_num, norm_mul,
      norm_five] at this
    field_simp at this; linarith

/-- Slopes `½, ½`: in an ultrametric normed field, a root `r` of `T² + bT + c` with
`‖b‖ ≤ 5⁻¹` and `‖c‖ = 5⁻¹` has `‖r‖² = 5⁻¹`. -/
theorem norm_sq_eq_of_eisenstein {F : Type*} [NormedField F] [IsUltrametricDist F] {b c r : F}
    (hb : ‖b‖ ≤ 5⁻¹) (hc : ‖c‖ = 5⁻¹) (hr : r ^ 2 + b * r + c = 0) : ‖r‖ ^ 2 = 5⁻¹ := by
  have hr2 : ‖r‖ ^ 2 = ‖b * r + c‖ := by
    rw [← norm_pow, show r ^ 2 = -(b * r + c) by linear_combination hr, norm_neg]
  have hbr : ‖b * r‖ ≤ ‖r‖ / 5 := by
    rw [norm_mul]; nlinarith [norm_nonneg r]
  have h0 := norm_nonneg r
  rcases lt_trichotomy (‖r‖ ^ 2) 5⁻¹ with h | h | h
  · have hlt : ‖b * r‖ < ‖c‖ := by rw [hc]; nlinarith
    have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne
    rw [max_eq_right hlt.le, hc] at this
    linarith
  · exact h
  · have := IsUltrametricDist.norm_add_le_max (b * r) c
    rw [← hr2] at this
    have h1 : 1 / 5 < ‖r‖ := by nlinarith
    rcases le_max_iff.1 this with h' | h' <;> nlinarith

section Extension

variable (L : Type*) [NormedField L] [IsUltrametricDist L] [NormedAlgebra ℚ_[5] L]

/-- `ℤ_5 → ℚ_5 → L`. -/
noncomputable def padicIntToExt : ℤ_[5] →+* L :=
  (algebraMap ℚ_[5] L).comp PadicInt.Coe.ringHom

omit [IsUltrametricDist L] in
theorem norm_padicIntToExt (x : ℤ_[5]) : ‖padicIntToExt L x‖ = ‖x‖ :=
  norm_algebraMap' L (x : ℚ_[5])

omit [IsUltrametricDist L] in
/-- The factorisation of `exists_factorization`, evaluated in `L`. -/
theorem exists_factorization_ext : ∃ a b bq cq : L, ‖a‖ = 1 ∧ ‖b‖ = 5⁻¹ ∧ ‖bq‖ ≤ 5⁻¹ ∧
    ‖cq‖ = 5⁻¹ ∧ ∀ x : L, aeval x weilPoly = (x - a) * (x - b) * (x ^ 2 + bq * x + cq) := by
  obtain ⟨α, β, b, c, hα, hβ, hb, hc, e1, e2, e3, e4⟩ := exists_factorization
  refine ⟨padicIntToExt L α, padicIntToExt L β, padicIntToExt L b, padicIntToExt L c,
    by rwa [norm_padicIntToExt], by rwa [norm_padicIntToExt], by rwa [norm_padicIntToExt],
    by rwa [norm_padicIntToExt], fun x ↦ ?_⟩
  have f1 := congrArg (padicIntToExt L) e1
  have f2 := congrArg (padicIntToExt L) e2
  have f3 := congrArg (padicIntToExt L) e3
  have f4 := congrArg (padicIntToExt L) e4
  simp only [map_sub, map_add, map_mul, map_one, map_zero, map_ofNat] at f1 f2 f3 f4
  rw [aeval_weilPoly]
  linear_combination (-x ^ 3) * f1 - x ^ 2 * f2 - x * f3 - f4

/-- The `5`-adic Newton polygon of `P` has slopes `0, 1, ½, ½`: in an algebraically closed
ultrametric normed field over `ℚ_5`, the roots of `P`, counted with multiplicity, are four
elements `a, b, r, r′` with `‖a‖ = 1`, `‖b‖ = 5⁻¹`, `‖r‖² = ‖r′‖² = 5⁻¹`. -/
@[montpellier "6, 48"]
theorem roots_weilPoly [IsAlgClosed L] : ∃ a b r r' : L,
    (weilPoly.map (algebraMap ℤ L)).roots = {a, b, r, r'} ∧
      ‖a‖ = 1 ∧ ‖b‖ = 5⁻¹ ∧ ‖r‖ ^ 2 = 5⁻¹ ∧ ‖r'‖ ^ 2 = 5⁻¹ := by
  obtain ⟨a, b, bq, cq, ha, hb, hbq, hcq, hfac⟩ := exists_factorization_ext L
  have hdeg : (X ^ 2 + C bq * X + C cq).degree = 2 := by compute_degree!
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root _ (by rw [hdeg]; norm_num)
  simp only [IsRoot, eval_add, eval_pow, eval_X, eval_mul, eval_C] at hr
  have hr' : (-bq - r) ^ 2 + bq * (-bq - r) + cq = 0 := by linear_combination hr
  have : CharZero L := (RingHom.charZero_iff (algebraMap ℚ_[5] L).injective).1 inferInstance
  have : Infinite L := Infinite.of_injective Nat.cast Nat.cast_injective
  refine ⟨a, b, r, -bq - r, ?_, ha, hb, norm_sq_eq_of_eisenstein hbq hcq hr,
    norm_sq_eq_of_eisenstein hbq hcq hr'⟩
  rw [← roots_multiset_prod_X_sub_C ({a, b, r, -bq - r} : Multiset L)]
  congr 1
  refine Polynomial.funext fun x ↦ ?_
  simp only [eval_map_algebraMap, hfac, Multiset.insert_eq_cons, Multiset.map_cons,
    Multiset.map_singleton, Multiset.prod_cons, Multiset.prod_singleton, eval_mul, eval_sub,
    eval_X, eval_C]
  linear_combination (x - a) * (x - b) * hr

end Extension

/-- `roots_weilPoly` in `ℚ̄_5 = PadicAlgCl 5`: the slopes are `0, 1, ½, ½`. -/
@[montpellier "6, 48"]
theorem roots_weilPoly_padicAlgCl : ∃ a b r r' : PadicAlgCl 5,
    (weilPoly.map (algebraMap ℤ (PadicAlgCl 5))).roots = {a, b, r, r'} ∧
      ‖a‖ = 1 ∧ ‖b‖ = 5⁻¹ ∧ ‖r‖ ^ 2 = 5⁻¹ ∧ ‖r'‖ ^ 2 = 5⁻¹ :=
  roots_weilPoly _

end Padic

/-! ## No power of a root generates a field of degree `< 4` -/

section Powers

attribute [local instance] fact_prime_five

open IntermediateField in
/-- For a root `π` of `P` in a field of characteristic zero and `n ≥ 1`, `πⁿ` has degree `4`
over `ℚ`. Its degree `d` divides `4 = [ℚ(π) : ℚ]`; and in `ℚ̄_5` the `n`-th powers of the roots
of norms `1`, `5⁻¹` and `5^{-1/2}` are three distinct roots of the minimal polynomial of `πⁿ`,
so `d ≥ 3`. -/
@[montpellier "6, 48"]
theorem natDegree_minpoly_pow {K : Type*} [Field K] [Algebra ℚ K] {z : K}
    (hz : aeval z weilPoly = 0) {n : ℕ} (hn : 0 < n) : (minpoly ℚ (z ^ n)).natDegree = 4 := by
  classical
  have hPq : aeval z (weilPoly.map (algebraMap ℤ ℚ)) = 0 := by rwa [aeval_map_algebraMap]
  have hmz : minpoly ℚ z = weilPoly.map (algebraMap ℤ ℚ) :=
    (minpoly.eq_of_irreducible_of_monic irreducible_map_weilPoly hPq (monic_weilPoly.map _)).symm
  have hint : IsIntegral ℚ z := ⟨_, monic_weilPoly.map _, by rwa [← aeval_def]⟩
  set m := minpoly ℚ (z ^ n)
  have hdvd : m.natDegree ∣ 4 := by
    have h4 : Module.finrank ℚ ℚ⟮z⟯ = 4 := by
      rw [adjoin.finrank hint, hmz, monic_weilPoly.natDegree_map, natDegree_weilPoly]
    have hy : z ^ n ∈ ℚ⟮z⟯ := pow_mem (mem_adjoin_simple_self ℚ z) n
    have := finrank_dvd_of_le_right (K := ℚ) (adjoin_simple_le_iff.2 hy)
    rwa [adjoin.finrank (hint.pow n), h4] at this
  let L := PadicAlgCl 5
  have key {ρ : L} (hρ : aeval ρ weilPoly = 0) : aeval (ρ ^ n) m = 0 := by
    obtain ⟨q, hq⟩ : weilPoly.map (algebraMap ℤ ℚ) ∣ m.comp (X ^ n) := by
      rw [← hmz]; apply minpoly.dvd; simp [aeval_comp, m]
    have := congrArg (aeval ρ) hq
    rwa [aeval_mul, aeval_map_algebraMap, hρ, zero_mul, aeval_comp, aeval_X_pow] at this
  obtain ⟨a, b, r, r', hroots, ha, hb, hr, -⟩ := roots_weilPoly L
  have hmem {x : L} (hx : x ∈ ({a, b, r, r'} : Multiset L)) : aeval x weilPoly = 0 := by
    rw [← hroots, mem_roots (monic_weilPoly.map _).ne_zero, IsRoot,
      eval_map_algebraMap] at hx
    exact hx
  have hm0 : m.map (algebraMap ℚ L) ≠ 0 := ((minpoly.monic (hint.pow n)).map _).ne_zero
  have hin {x : L} (hx : x ∈ ({a, b, r, r'} : Multiset L)) :
      x ^ n ∈ (m.map (algebraMap ℚ L)).roots := by
    rw [mem_roots hm0, IsRoot, eval_map_algebraMap]; exact key (hmem hx)
  have hlt : (5⁻¹ : ℝ) ^ n < 1 := pow_lt_one₀ (by norm_num) (by norm_num) hn.ne'
  have hlt' : ((5⁻¹ : ℝ) ^ n) ^ 2 < (5⁻¹ : ℝ) ^ n := by
    rw [← pow_mul]; exact pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (by omega)
  have hab : a ^ n ≠ b ^ n := fun h ↦ by
    have := congrArg norm h; rw [norm_pow, norm_pow, ha, hb, one_pow] at this; linarith
  have hrn : (‖r‖ ^ n) ^ 2 = 5⁻¹ ^ n := by rw [← pow_mul, mul_comm, pow_mul, hr]
  have har : a ^ n ≠ r ^ n := fun h ↦ by
    have := congrArg (‖·‖ ^ 2) h; simp only [norm_pow, ha, one_pow, hrn] at this; linarith
  have hbr : b ^ n ≠ r ^ n := fun h ↦ by
    have := congrArg (‖·‖ ^ 2) h; simp only [norm_pow, hb, hrn] at this; linarith
  have h3 : 3 ≤ m.natDegree := by
    calc 3 = ({a ^ n, b ^ n, r ^ n} : Finset L).card := by
          rw [Finset.card_insert_of_notMem (by simp [hab, har]), Finset.card_pair hbr]
      _ ≤ (m.map (algebraMap ℚ L)).roots.toFinset.card := by
          apply Finset.card_le_card
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rw [Multiset.mem_toFinset]
          rcases hx with rfl | rfl | rfl <;> exact hin (by simp)
      _ ≤ (m.map (algebraMap ℚ L)).roots.card := Multiset.toFinset_card_le _
      _ ≤ (m.map (algebraMap ℚ L)).natDegree := card_roots' _
      _ = m.natDegree := (minpoly.monic (hint.pow n)).natDegree_map _
  have h4 := Nat.le_of_dvd (by norm_num) hdvd
  interval_cases h : m.natDegree <;> simp_all

open IntermediateField in
/-- No power of a root of `P` generates a field of degree `< 4`: `[ℚ(πⁿ) : ℚ] = 4` for
`n ≥ 1`. -/
@[montpellier "6, 48"]
theorem finrank_adjoin_pow {K : Type*} [Field K] [Algebra ℚ K] {z : K}
    (hz : aeval z weilPoly = 0) {n : ℕ} (hn : 0 < n) : Module.finrank ℚ ℚ⟮z ^ n⟯ = 4 := by
  have hint : IsIntegral ℚ z :=
    ⟨_, monic_weilPoly.map (algebraMap ℤ ℚ), by rwa [← aeval_def, aeval_map_algebraMap]⟩
  rw [adjoin.finrank (hint.pow n), natDegree_minpoly_pow hz hn]

end Powers

end Grothendieck.Folder6
