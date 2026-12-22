/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
import Grothendieck.Attr

/-!
# Folder 63: his notes on the formulary and on the modular site

Folder 63, « Formulaire courbes elliptiques », is mostly other people's texts: J. Tate's letter
to Cassels (pp. 2–13), P. Deligne's typescript « Courbes elliptiques : formulaire » (pp. 15–33),
Tate's handwritten canonical forms (pp. 35–39), two typescripts of A. O. L. Atkin (pp. 40–63), a
list of CM curves (pp. 79–80), a translation of Tate's formulary (pp. 82–93). What is his:
pencil notes on Deligne's typescript (attribution not certain, as the transcription says), the
periods of pp. 65–76 (`Folder63Periods.lean`), and the notes on the modular site of pp. 95–99.
This file treats the pencil notes and pp. 95–99, with Mathlib's Weierstrass curves.

## Main results

* p. 20 (pencil, on Deligne's (1.8)): over a field, when `Δ = 0`, `c₄ ≠ 0 ↔ c₆ ≠ 0`
  (`margin20_multiplicative`), and the additive case `Δ = c₄ = 0` is `Δ = c₆ = 0`
  (`margin20_additive`).
* p. 26 (pencil): `j = 0 ↔ c₄ = 0` and `j = 12³ ↔ c₆ = 0` over a reduced ring
  (`margin26_j_eq_zero_iff`, `margin26_j_eq_twelve_cube_iff`), from `j − 1728 = Δ⁻¹ c₆²`
  (`j_sub_twelve_cube`).
* p. 29 (pencil, « faux si S non connexe », against Deligne's 6.9 (I)): over `ℚ × ℚ` the curve
  `y² = x³ + x + 1` has `c₄`, `c₆` invertible and an automorphism that is neither `1` nor the
  symmetry (`margin29_extra_automorphism`).
* p. 79 (pencil): the `d` of the class-number-one list are prime except `d = 1`
  (`p79_d_prime`).
* p. 95: the divisors of `j` and `j − 12³` (`j_mul_Δ`, `j_sub_mul_Δ`); the multiplicities 4, 2
  of `V(c₄)` and 6, 3 of `V(c₆)` over 2 and 3 come from `c₄ = a₁⁴`, `c₆ = a₁⁶` in
  characteristic 2 and `c₄ = b₂²`, `c₆ = −b₂³` in characteristic 3 (`p95_multiplicities`);
  regularity in the universal Weierstrass chart: at the supersingular point over `𝔽₂`,
  `c₄, c₆ ∈ P₂²` (`c₄_mem_P₂_sq`, `c₆_mem_P₂_sq`); at the one over `𝔽₃`, `c₆ ∈ P₃²`
  (`c₆_mem_P₃_sq`) and `c₄ ∉ P₃²` (`c₄_not_mem_P₃_sq`).
* p. 95: over a ring where 2 and 3 are units, `y² = x³ + c` and `y² = x³ + c'` are isomorphic
  iff `c' = u⁻⁶ c` for a unit `u` (`iso_c₄_zero_iff`), and `y² = x³ + cx`, `y² = x³ + c'x` iff
  `c' = u⁻⁴ c` (`iso_c₆_zero_iff`): his « torseurs sous μ₆ », « sous μ₄ ».
* p. 98 (margin): the orders 48, 12, 24, 6 of `GL(2, 𝔽₃)`, its Borel, `SL(2, 𝔽₃)` and its
  Borel (`p98_card_GL`, `p98_card_B`, `p98_card_SL`, `p98_card_B'`).
* p. 99: a 2-Sylow of `SL(2, 𝔽₃)` has order 8 and index 3 (`p99_sylow_two`), not « d'indice 8 »
  as the page reads (`p99_sylow_two_index_ne_eight`); the 3-Sylow is not central
  (`p99_three_not_central`).

## Not formalised

The modular site and its sub-sites `V(c₄)`, `V(c₆)` (Mathlib has no moduli stack), the
smoothness of the Weierstrass chart over it (so the regularity statements are proved in the
chart only), étale `H¹(ℤ[1/6], μ₆)` and the count 72 = 2·6·6 (resp. 32 = 2·4·4), which needs
`ℤ[1/6]ˣ = {±1} × 2^ℤ × 3^ℤ`.

## References

* A. Grothendieck, folder 63, pp. 20, 26, 29, 95, 98, 99; transcription
  `transcripts/63/batch-0{1,2,5}.fr.tex`, modernised reading `transcripts/63/63.modern.tex`
* P. Deligne, « Courbes elliptiques : formulaire d'après J. Tate », LNM 476 (1975), 53–73
  (the typescript annotated on pp. 15–33)
-/

@[expose] public section

namespace Grothendieck.Folder63Formulaire

open WeierstrassCurve

/-! ### Page 20: the three types of fibre over a field -/

section Field

variable {K : Type*} [Field K] (W : WeierstrassCurve K)

theorem c₄_cube_eq_c₆_sq (hΔ : W.Δ = 0) : W.c₄ ^ 3 = W.c₆ ^ 2 := by
  linear_combination -W.c_relation + 1728 * hΔ

/-- **Page 20, margin** (pencil, attribution not certain): over a field, in the multiplicative
case `Δ = 0`, `c₄ ≠ 0` is equivalent to `c₆ ≠ 0`. -/
@[montpellier "63, 20"]
theorem margin20_multiplicative (hΔ : W.Δ = 0) : W.c₄ ≠ 0 ↔ W.c₆ ≠ 0 := by
  have h := c₄_cube_eq_c₆_sq W hΔ
  refine not_congr ⟨fun h4 => ?_, fun h6 => ?_⟩
  · rw [h4] at h
    exact pow_eq_zero_iff two_ne_zero |>.1 (by simpa using h.symm)
  · rw [h6] at h
    exact pow_eq_zero_iff three_ne_zero |>.1 (by simpa using h)

/-- **Page 20, margin**: the additive case `Δ = 0, c₄ = 0` « i.e. » `Δ = 0, c₆ = 0`. -/
@[montpellier "63, 20"]
theorem margin20_additive : (W.Δ = 0 ∧ W.c₄ = 0) ↔ (W.Δ = 0 ∧ W.c₆ = 0) := by
  constructor
  · rintro ⟨hΔ, h4⟩
    exact ⟨hΔ, not_not.1 fun h6 => (margin20_multiplicative W hΔ).2 h6 h4⟩
  · rintro ⟨hΔ, h6⟩
    exact ⟨hΔ, not_not.1 fun h4 => (margin20_multiplicative W hΔ).1 h4 h6⟩

end Field

/-! ### Page 26: `j = 0` and `j = 12³` -/

section Ring

variable {R : Type*} [CommRing R] (W : WeierstrassCurve R) [W.IsElliptic]

theorem Δ'_inv_mul_Δ : ((W.Δ'⁻¹ : Rˣ) : R) * W.Δ = 1 := by
  rw [← W.coe_Δ', Units.inv_mul]

/-- `j − 12³ = Δ⁻¹ c₆²`, the second half of Deligne's (6.2). -/
theorem j_sub_twelve_cube : W.j - 1728 = W.Δ'⁻¹ * W.c₆ ^ 2 := by
  rw [WeierstrassCurve.j]
  linear_combination (-((W.Δ'⁻¹ : Rˣ) : R)) * W.c_relation + 1728 * Δ'_inv_mul_Δ W

/-- **Page 26, margin**: `j = 0 ⟺ c₄ = 0`, over a reduced base (over a base with nilpotents only
`c₄³ = 0` follows; the note does not name its base). -/
@[montpellier "63, 26"]
theorem margin26_j_eq_zero_iff [IsReduced R] : W.j = 0 ↔ W.c₄ = 0 :=
  W.j_eq_zero_iff

/-- **Page 26, margin**: `j = 12³ ⟺ c₆ = 0`, over a reduced base. -/
@[montpellier "63, 26"]
theorem margin26_j_eq_twelve_cube_iff [IsReduced R] : W.j = 12 ^ 3 ↔ W.c₆ = 0 := by
  rw [show (12 : R) ^ 3 = 1728 by norm_num, ← sub_eq_zero, j_sub_twelve_cube,
    Units.mul_right_eq_zero, pow_eq_zero_iff two_ne_zero]

/-- **Page 95**: `j Δ = c₄³`, so `div(j)⁺ = 3 div(c₄)` and `div(j)⁻ = div Δ = M^∞`. -/
@[montpellier "63, 95"]
theorem j_mul_Δ : W.j * W.Δ = W.c₄ ^ 3 := by
  rw [WeierstrassCurve.j]
  linear_combination W.c₄ ^ 3 * Δ'_inv_mul_Δ W

/-- **Page 95**: `(j − 12³) Δ = c₆²`, so `div(j − 12³)⁺ = 2 div(c₆)`. -/
@[montpellier "63, 95"]
theorem j_sub_mul_Δ : (W.j - 12 ^ 3) * W.Δ = W.c₆ ^ 2 := by
  rw [show (12 : R) ^ 3 = 1728 by norm_num, j_sub_twelve_cube]
  linear_combination W.c₆ ^ 2 * Δ'_inv_mul_Δ W

end Ring

/-! ### Page 29: « faux si S non connexe » -/

/-- `(1, −1)`, a unit of `ℚ × ℚ` that is neither `1` nor `−1`. -/
def εu : (ℚ × ℚ)ˣ := ⟨(1, -1), (1, -1), by ext <;> norm_num, by ext <;> norm_num⟩

/-- `y² = x³ + x + 1` over `ℚ × ℚ`. -/
def W29 : WeierstrassCurve (ℚ × ℚ) := ⟨0, 0, 0, 1, 1⟩

/-- **Page 29, margin** « faux si S non connexe », against (I) of Deligne's Proposition 6.9 (« if
`c₄` and `c₆` are invertible, the only automorphisms are the identity and the symmetry »): over
the disconnected base `Spec(ℚ × ℚ)`, `y² = x³ + x + 1` has `c₄`, `c₆` invertible, and the change
of variables `u = (1, −1)` (the symmetry on one component only) is an automorphism that is
neither the identity nor the symmetry `u = −1`. -/
@[montpellier "63, 29"]
theorem margin29_extra_automorphism :
    ∃ C : VariableChange (ℚ × ℚ), C • W29 = W29 ∧ C ≠ 1 ∧ C ≠ ⟨-1, 0, 0, 0⟩ ∧
      IsUnit W29.c₄ ∧ IsUnit W29.c₆ := by
  have hinv : ((εu⁻¹ : (ℚ × ℚ)ˣ) : ℚ × ℚ) = (1, -1) := rfl
  refine ⟨⟨εu, 0, 0, 0⟩, ?_, ?_, ?_, ?_, ?_⟩
  · ext <;> simp only [variableChange_a₁, variableChange_a₂, variableChange_a₃,
      variableChange_a₄, variableChange_a₆, W29, hinv] <;> norm_num
  · intro h
    rw [VariableChange.one_def] at h
    have := congrArg (fun C : VariableChange (ℚ × ℚ) => (C.u : ℚ × ℚ).2) h
    norm_num [εu] at this
  · intro h
    have := congrArg (fun C : VariableChange (ℚ × ℚ) => (C.u : ℚ × ℚ).1) h
    norm_num [εu] at this
  · refine isUnit_iff_exists_inv.2 ⟨(-1 / 48, -1 / 48), ?_⟩
    simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄, W29]
    norm_num [Prod.ext_iff]
  · refine isUnit_iff_exists_inv.2 ⟨(-1 / 864, -1 / 864), ?_⟩
    simp only [WeierstrassCurve.c₆, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, W29]
    norm_num [Prod.ext_iff]

/-! ### Page 79: the list of class-number-one discriminants -/

/-- **Page 79, pencil** « NB les `d` sont premiers ! », on `d = 1, 2, 3, 7, 11, 19, 43, 67, 163`:
true for every `d` but the first. -/
@[montpellier "63, 79"]
theorem p79_d_prime :
    (∀ d ∈ [2, 3, 7, 11, 19, 43, 67, 163], Nat.Prime d) ∧ ¬ Nat.Prime 1 := by
  refine ⟨?_, Nat.not_prime_one⟩
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

/-! ### Page 95: multiplicities over 2 and 3 -/

/-- **Page 95, b)**: the fibre of `M' = V(c₄)` over 2 has multiplicity 4 and over 3
multiplicity 2, the fibre of `M'' = V(c₆)` multiplicity 6 over 2 and 3 over 3; the algebraic
core, on any Weierstrass curve in characteristic 2 or 3. -/
@[montpellier "63, 95"]
theorem p95_multiplicities {R : Type*} [CommRing R] (W : WeierstrassCurve R) :
    (CharP R 2 → W.c₄ = W.a₁ ^ 4 ∧ W.c₆ = W.a₁ ^ 6) ∧
      (CharP R 3 → W.c₄ = W.b₂ ^ 2 ∧ W.c₆ = -W.b₂ ^ 3) :=
  ⟨fun _ => ⟨W.c₄_of_char_two, W.c₆_of_char_two⟩,
    fun _ => ⟨W.c₄_of_char_three, W.c₆_of_char_three⟩⟩

/-! ### Page 95: regularity in the universal Weierstrass chart

The universal Weierstrass curve lives over `A = ℤ[a₁, a₂, a₃, a₄, a₆]`. The point of `M` over
`𝔽₂` with `c₄ = c₆ = 0` is `y² + y = x³` (`a₃ = 1`, the others 0), with maximal ideal `P₂`;
over `𝔽₃` it is `y² = x³ − x` (`a₄ = −1`), with maximal ideal `P₃`. The chart is smooth over `M`,
so `V(c₄)` is regular at the point of `M` iff `c₄ ∉ P²` in the chart; that last step is not
formalised. -/

/-- The ring `ℤ[a₁, a₂, a₃, a₄, a₆]`. -/
abbrev A := MvPolynomial (Fin 5) ℤ

/-- The universal Weierstrass curve. -/
noncomputable def Wu : WeierstrassCurve A :=
  ⟨.X 0, .X 1, .X 2, .X 3, .X 4⟩

/-- The point `y² + y = x³` over `𝔽₂`. -/
noncomputable def P₂ : Ideal A :=
  Ideal.span {2, .X 0, .X 1, .X 2 - 1, .X 3, .X 4}

/-- The point `y² = x³ − x` over `𝔽₃`. -/
noncomputable def P₃ : Ideal A :=
  Ideal.span {3, .X 0, .X 1, .X 2, .X 3 + 1, .X 4}

theorem two_mem_P₂ : (2 : A) ∈ P₂ := Ideal.subset_span (by simp)
theorem X0_mem_P₂ : (.X 0 : A) ∈ P₂ := Ideal.subset_span (by simp)
theorem X1_mem_P₂ : (.X 1 : A) ∈ P₂ := Ideal.subset_span (by simp)
theorem three_mem_P₃ : (3 : A) ∈ P₃ := Ideal.subset_span (by simp)
theorem X0_mem_P₃ : (.X 0 : A) ∈ P₃ := Ideal.subset_span (by simp)
theorem X1_mem_P₃ : (.X 1 : A) ∈ P₃ := Ideal.subset_span (by simp)

theorem b₂_mem_P₂ : Wu.b₂ ∈ P₂ := by
  have : Wu.b₂ = .X 0 * .X 0 + 2 * (2 * .X 1) := by simp only [b₂, Wu]; ring
  rw [this]
  exact P₂.add_mem (P₂.mul_mem_right _ X0_mem_P₂) (P₂.mul_mem_right _ two_mem_P₂)

theorem b₂_mem_P₃ : Wu.b₂ ∈ P₃ := by
  have : Wu.b₂ = .X 0 * .X 0 + 4 * .X 1 := by simp only [b₂, Wu]; ring
  rw [this]
  exact P₃.add_mem (P₃.mul_mem_right _ X0_mem_P₃) (P₃.mul_mem_left _ X1_mem_P₃)

theorem sq_eq_mul (P : Ideal A) : P ^ 2 = P * P := sq P

/-- **Page 95, b)**: `M'` is not regular over 2: `c₄ ∈ P₂²`. -/
@[montpellier "63, 95"]
theorem c₄_mem_P₂_sq : Wu.c₄ ∈ P₂ ^ 2 := by
  have : Wu.c₄ = Wu.b₂ * Wu.b₂ - 2 * (2 * (6 * Wu.b₄)) := by simp only [c₄]; ring
  rw [this, sq_eq_mul]
  exact Ideal.sub_mem _ (Ideal.mul_mem_mul b₂_mem_P₂ b₂_mem_P₂)
    (Ideal.mul_mem_mul two_mem_P₂ (P₂.mul_mem_right _ two_mem_P₂))

/-- **Page 95, b)**: `M''` is not regular over 2: `c₆ ∈ P₂²`. -/
@[montpellier "63, 95"]
theorem c₆_mem_P₂_sq : Wu.c₆ ∈ P₂ ^ 2 := by
  have : Wu.c₆ = Wu.b₂ * (-Wu.b₂ ^ 2) + 2 * (Wu.b₂ * (18 * Wu.b₄)) -
      2 * (2 * (54 * Wu.b₆)) := by simp only [c₆]; ring
  rw [this, sq_eq_mul]
  refine Ideal.sub_mem _ (Ideal.add_mem _ ?_ ?_) ?_
  · exact Ideal.mul_mem_mul b₂_mem_P₂ (P₂.neg_mem_iff.2 (P₂.pow_mem_of_mem b₂_mem_P₂ 2 two_pos))
  · exact Ideal.mul_mem_mul two_mem_P₂ (P₂.mul_mem_right _ b₂_mem_P₂)
  · exact Ideal.mul_mem_mul two_mem_P₂ (P₂.mul_mem_right _ two_mem_P₂)

/-- **Page 95, b)**: `M''` is not regular over 3: `c₆ ∈ P₃²`. -/
@[montpellier "63, 95"]
theorem c₆_mem_P₃_sq : Wu.c₆ ∈ P₃ ^ 2 := by
  have : Wu.c₆ = Wu.b₂ * (-Wu.b₂ ^ 2) + 3 * (Wu.b₂ * (12 * Wu.b₄)) -
      3 * (3 * (24 * Wu.b₆)) := by simp only [c₆]; ring
  rw [this, sq_eq_mul]
  refine Ideal.sub_mem _ (Ideal.add_mem _ ?_ ?_) ?_
  · exact Ideal.mul_mem_mul b₂_mem_P₃ (P₃.neg_mem_iff.2 (P₃.pow_mem_of_mem b₂_mem_P₃ 2 two_pos))
  · exact Ideal.mul_mem_mul three_mem_P₃ (P₃.mul_mem_right _ b₂_mem_P₃)
  · exact Ideal.mul_mem_mul three_mem_P₃ (P₃.mul_mem_right _ three_mem_P₃)

/-- Evaluation at the point `y² = x³ − x`. -/
noncomputable def ev₃ : A →+* ℤ := MvPolynomial.eval ![0, 0, 0, -1, 0]

theorem P₃_le : P₃ ≤ (Ideal.span {(3 : ℤ)}).comap ev₃ := by
  rw [P₃, Ideal.span_le]
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  simp only [SetLike.mem_coe, Ideal.mem_comap, Ideal.mem_span_singleton]
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [ev₃]

theorem P₃_sq_le : P₃ ^ 2 ≤ (Ideal.span {(9 : ℤ)}).comap ev₃ := by
  rw [sq_eq_mul, Ideal.mul_le]
  intro x hx y hy
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 (P₃_le hx)
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.1 (P₃_le hy)
  simp only [Ideal.mem_comap, map_mul, ← ha, ← hb, Ideal.mem_span_singleton]
  exact ⟨a * b, by ring⟩

/-- **Page 95, b)**: `M'` is regular over 3: `c₄ ∉ P₃²` (`c₄` takes the value 48 at the point,
and `9 ∤ 48`). Since `P₃` is maximal, `P₃²` is `P₃`-primary, so this is also `c₄ ∉ P₃² A_{P₃}`. -/
@[montpellier "63, 95"]
theorem c₄_not_mem_P₃_sq : Wu.c₄ ∉ P₃ ^ 2 := by
  intro h
  have h9 := P₃_sq_le h
  simp only [Ideal.mem_comap, Ideal.mem_span_singleton] at h9
  have : ev₃ Wu.c₄ = 48 := by simp [ev₃, Wu, c₄, b₂, b₄]
  rw [this] at h9
  norm_num at h9

/-- The point lies on `V(c₄) ∩ V(c₆)`: `c₄, c₆ ∈ P₃` (and `∈ P₂`). -/
theorem c₄_c₆_mem : Wu.c₄ ∈ P₃ ∧ Wu.c₆ ∈ P₃ ∧ Wu.c₄ ∈ P₂ ∧ Wu.c₆ ∈ P₂ := by
  have h2 : ∀ P : Ideal A, P ^ 2 ≤ P := fun P => Ideal.pow_le_self two_ne_zero
  refine ⟨?_, h2 _ c₆_mem_P₃_sq, h2 _ c₄_mem_P₂_sq, h2 _ c₆_mem_P₂_sq⟩
  have : Wu.c₄ = Wu.b₂ * Wu.b₂ - 3 * (8 * Wu.b₄) := by simp only [c₄]; ring
  rw [this]
  exact P₃.sub_mem (P₃.mul_mem_right _ b₂_mem_P₃) (P₃.mul_mem_right _ three_mem_P₃)

/-! ### Page 95, a): the curves with `c₄ = 0`, resp. `c₆ = 0`, over a base where 6 is a unit -/

section Twists

variable {R : Type*} [CommRing R]

theorem shape_forces (h2 : IsUnit (2 : R)) (h3 : IsUnit (3 : R)) (C : VariableChange R)
    (W W' : WeierstrassCurve R) (hW : W.a₁ = 0 ∧ W.a₂ = 0 ∧ W.a₃ = 0)
    (hW' : W'.a₁ = 0 ∧ W'.a₂ = 0 ∧ W'.a₃ = 0) (h : C • W = W') :
    C.s = 0 ∧ C.r = 0 ∧ C.t = 0 := by
  obtain ⟨h1, h2', h3'⟩ := hW
  obtain ⟨k1, k2, k3⟩ := hW'
  have e1 := congrArg WeierstrassCurve.a₁ h
  have e2 := congrArg WeierstrassCurve.a₂ h
  have e3 := congrArg WeierstrassCurve.a₃ h
  rw [variableChange_a₁, h1, k1] at e1
  rw [variableChange_a₂, h1, h2', k2] at e2
  rw [variableChange_a₃, h1, h3', k3] at e3
  have hu := (C.u⁻¹).isUnit
  have hs : C.s = 0 := by
    have : 2 * C.s = 0 := by simpa [hu.mul_right_eq_zero] using e1
    exact (h2.mul_right_eq_zero).1 this
  have hr : C.r = 0 := by
    have : 3 * C.r = 0 := by
      simpa [hs, (hu.pow 2).mul_right_eq_zero] using e2
    exact (h3.mul_right_eq_zero).1 this
  have ht : C.t = 0 := by
    have : 2 * C.t = 0 := by simpa [hr, (hu.pow 3).mul_right_eq_zero] using e3
    exact (h2.mul_right_eq_zero).1 this
  exact ⟨hs, hr, ht⟩

/-- **Page 95, a)** (`c₄ = 0`): over a base where 2 and 3 are units, `y² = x³ + c` and
`y² = x³ + c'` are isomorphic iff `c' = u⁻⁶ c` for a unit `u`: the curves with `c₄ = 0` are
classified by the units modulo sixth powers, his « torseurs sous μ₆ ». -/
@[montpellier "63, 95"]
theorem iso_c₄_zero_iff (h2 : IsUnit (2 : R)) (h3 : IsUnit (3 : R)) (c c' : R) :
    (∃ C : VariableChange R, C • (⟨0, 0, 0, 0, c⟩ : WeierstrassCurve R) = ⟨0, 0, 0, 0, c'⟩) ↔
      ∃ u : Rˣ, c' = (u⁻¹ : Rˣ) ^ 6 * c := by
  constructor
  · rintro ⟨C, hC⟩
    obtain ⟨hs, hr, ht⟩ := shape_forces h2 h3 C _ _ ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ hC
    refine ⟨C.u, ?_⟩
    have e6 := congrArg WeierstrassCurve.a₆ hC
    rw [variableChange_a₆, hr, ht] at e6
    simpa using e6.symm
  · rintro ⟨u, rfl⟩
    refine ⟨⟨u, 0, 0, 0⟩, ?_⟩
    ext <;> simp [variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
      variableChange_a₆]

/-- **Page 95, a)** (`c₆ = 0`): `y² = x³ + cx` and `y² = x³ + c'x` are isomorphic iff
`c' = u⁻⁴ c`: units modulo fourth powers, his « torseurs sous μ₄ ». -/
@[montpellier "63, 95"]
theorem iso_c₆_zero_iff (h2 : IsUnit (2 : R)) (h3 : IsUnit (3 : R)) (c c' : R) :
    (∃ C : VariableChange R, C • (⟨0, 0, 0, c, 0⟩ : WeierstrassCurve R) = ⟨0, 0, 0, c', 0⟩) ↔
      ∃ u : Rˣ, c' = (u⁻¹ : Rˣ) ^ 4 * c := by
  constructor
  · rintro ⟨C, hC⟩
    obtain ⟨hs, hr, ht⟩ := shape_forces h2 h3 C _ _ ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ hC
    refine ⟨C.u, ?_⟩
    have e4 := congrArg WeierstrassCurve.a₄ hC
    rw [variableChange_a₄, hr, hs, ht] at e4
    simpa using e4.symm
  · rintro ⟨u, rfl⟩
    refine ⟨⟨u, 0, 0, 0⟩, ?_⟩
    ext <;> simp [variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
      variableChange_a₆]

/-- `y² = x³ + c` has `c₄ = 0`; `y² = x³ + cx` has `c₆ = 0`. -/
theorem c₄_c₆_of_shape (c : R) : (⟨0, 0, 0, 0, c⟩ : WeierstrassCurve R).c₄ = 0 ∧
    (⟨0, 0, 0, c, 0⟩ : WeierstrassCurve R).c₆ = 0 := by
  constructor <;> simp [c₄, c₆, b₂, b₄, b₆]

end Twists

/-! ### Pages 98–99: group orders -/

/-- **Page 98, margin**: `G = GL(2, 𝔽₃)` has order 48. -/
@[montpellier "63, 98"]
theorem p98_card_GL :
    (Finset.univ.filter fun M : Matrix (Fin 2) (Fin 2) (ZMod 3) => M.det ≠ 0).card = 48 := by
  decide +kernel

/-- **Page 98, margin**: the Borel `B` (upper triangular) has order 12, so `G/B` has order 4. -/
@[montpellier "63, 98"]
theorem p98_card_B :
    (Finset.univ.filter fun M : Matrix (Fin 2) (Fin 2) (ZMod 3) =>
      M.det ≠ 0 ∧ M 1 0 = 0).card = 12 := by
  decide +kernel

/-- **Page 98, margin**: `G' = SL(2, 𝔽₃)` has order 24. -/
@[montpellier "63, 98"]
theorem p98_card_SL :
    (Finset.univ.filter fun M : Matrix (Fin 2) (Fin 2) (ZMod 3) => M.det = 1).card = 24 := by
  decide +kernel

/-- **Page 98, margin**: `B' = G' ∩ B` has order 6, so `G'/B'` has order 4. -/
@[montpellier "63, 98"]
theorem p98_card_B' :
    (Finset.univ.filter fun M : Matrix (Fin 2) (Fin 2) (ZMod 3) =>
      M.det = 1 ∧ M 1 0 = 0).card = 6 := by
  decide +kernel

/-- **Page 98, margin**: inside `B`, the six matrices `±(1 b; 0 1)` (centre `μ₂` times the
unipotent radical `μ₃ = B_u`), a subgroup of order 6 and index 2. -/
@[montpellier "63, 98"]
theorem p98_mu6 :
    (Finset.univ.filter fun M : Matrix (Fin 2) (Fin 2) (ZMod 3) =>
      M 1 0 = 0 ∧ M 0 0 = M 1 1 ∧ M 0 0 ≠ 0).card = 6 := by
  decide +kernel

theorem card_SL3 : Nat.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)) = 24 := by
  rw [Matrix.card_SL_field (𝔽 := ZMod 3) 2]
  simp [ZMod.card, Fin.prod_univ_two]

/-- **Page 99**: a 2-Sylow `P'` of `G' = SL(2, 𝔽₃)` has order 8 and index `[G' : P'] = 3`. -/
@[montpellier "63, 99"]
theorem p99_sylow_two (P : Sylow 2 (Matrix.SpecialLinearGroup (Fin 2) (ZMod 3))) :
    Nat.card P = 8 ∧ P.toSubgroup.index = 3 := by
  have hP : Nat.card P = 8 := by
    have h24 : Nat.factorization 24 2 = 3 := by
      rw [show (24 : ℕ) = 2 ^ 3 * 3 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num),
        Finsupp.add_apply, Nat.Prime.factorization_pow Nat.prime_two,
        Nat.factorization_eq_zero_of_not_dvd (by norm_num)]
      simp
    rw [P.card_eq_multiplicity, card_SL3, h24]
    norm_num
  refine ⟨hP, ?_⟩
  have := P.toSubgroup.card_mul_index
  rw [card_SL3] at this
  change Nat.card P * _ = 24 at this
  rw [hP] at this
  omega

/-- **Page 99**: the page reads the 2-Sylow as « d'indice 8 »; its index is 3 (its order is 8),
as the page itself uses in the next line, `card[G' : P'] = 3`. -/
@[montpellier "63, 99"]
theorem p99_sylow_two_index_ne_eight (P : Sylow 2 (Matrix.SpecialLinearGroup (Fin 2) (ZMod 3))) :
    P.toSubgroup.index ≠ 8 := by
  rw [(p99_sylow_two P).2]
  decide

/-- **Page 99**: the 3-Sylow subgroup of `G'` is not central: `(1 1; 0 1)` has order 3 and does
not commute with `(0 −1; 1 0)`. -/
@[montpellier "63, 99"]
theorem p99_three_not_central :
    ∃ g h : Matrix (Fin 2) (Fin 2) (ZMod 3), g.det = 1 ∧ h.det = 1 ∧ g ^ 3 = 1 ∧ g ≠ 1 ∧
      g * h ≠ h * g :=
  ⟨!![1, 1; 0, 1], !![0, -1; 1, 0], by decide, by decide, by decide, by decide, by decide⟩

end Grothendieck.Folder63Formulaire
