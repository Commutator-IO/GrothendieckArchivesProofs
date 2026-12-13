/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Tactic.IntervalCases
public import Grothendieck.RepresentationTheory.Folder123Kostant
import Grothendieck.Attr

/-!
# Folder 123: the Coxeter plane is a plane in rank at least 2, and the pair of classes

Kostant article of the edition (M. Hua, hexagon:2611.01016, `docs/kostant/article.tex` in
grothendieck-project), Proposition 10.2 (`prop:pair`), as corrected: *suppose the rank is at
least 2*; the quadruples `(T, B, T', B')` with `B` adapted to `T'` and `B'` a Coxeter Borel
subgroup form exactly two conjugacy classes `D₊`, `D₋`. The hypothesis on the rank is used in one
place: the Coxeter plane of `c' = Ad P_B |_{𝔱'}` is a plane because `h ≥ 3`. Then the eigenvalue
`e^{2πi/h}` of the real operator `c'` is not real, the real and imaginary parts of an eigenvector
span a plane on which `c'` rotates through `2π/h`, the plane meets `2h` chambers on which
`⟨c'⟩`, of order `h`, acts freely, and there are `2h / h = 2` orbits. In rank 1 (type `A₁`),
`h = 2`, `c' = -1`, the Coxeter « plane » is a line meeting the two chambers, which `c'`
exchanges: one orbit, in agreement with `|W|² / (h z φ(h)) = 1`. Folder 123, p. 34, writes that
the cyclic element, through `e_{-ψ}`, is defined only up to sign; the pair `D₊, D₋` is the trace
of that sign.

## Main results

* `two_lt_coxeterNumber_A`, `_B`, `_C`, `_D`, `two_lt_coxeterNumber_exceptional`,
  `coxeterNumber_A_one`: in the tables of `Folder123Kostant`, `h ≥ 3` exactly when the rank is at
  least 2 (from rank 3 on for `D`, whose table starts at `D₄`), and `h = 2` for `A₁`.
* `im_exp_two_pi_I_div_ne_zero_iff`: `e^{2πi/h}` is not real exactly when `h ≥ 3`.
* `re_im_of_mulVec_eq_smul`: for a real matrix `M` and a complex eigenvector `v = x + i y` for
  `ζ = a + b i`, `M x = a x - b y` and `M y = b x + a y`.
* `linearIndependent_of_rotation`: if `c x = a x - b y`, `c y = b x + a y`, `b ≠ 0` and
  `(x, y) ≠ 0`, then `x, y` are linearly independent; `toMatrix_restrict_span` gives the matrix
  `!![a, b; -b, a]` of `c` on their span in the basis `(x, y)`.
* `rotation_pow`, `rotation_pow_eq_one_iff`: that matrix for `ζ = e^{2πi/h}` has order exactly
  `h`.
* `card_orbits_mul_card_of_free`, `card_orbits_of_free_two_mul`: a finite group acting freely on
  a finite set `X` has `|X| / |G|` orbits; two when `|X| = 2|G|`.
* `rank_one_single_orbit`, `rank_one_count`: in type `A₁`, `c' = -1` acts on the two chambers
  (the signs) with a single orbit, and `number (dataA 1) = 1`.

## Not formalised

The Lie theory: that `c'` is a Coxeter element and `E'` an eigenvector, the definition of the
Coxeter Borel subgroups, Steinberg's count of the `2h` chambers met by the Coxeter plane and the
freeness of `⟨c'⟩` on them (Humphreys, *Reflection groups and Coxeter groups*, §3.17–3.19), the
identification of the orbits with conjugacy classes of quadruples, which rests on the description
of `N(T) ∩ N(T')` of the article, and the statements on the sign of `e_{-θ}` and the exterior
automorphisms.

## References

* A. Grothendieck, folder 123, p. 34
* M. Hua, *Grothendieck's letter to Kostant*, hexagon:2611.01016, Proposition 10.2
* J. E. Humphreys, *Reflection groups and Coxeter groups*, §3.17–3.19
-/

@[expose] public section

namespace Grothendieck.Folder123KostantCoxeterPlane

open Grothendieck.Folder123Kostant Complex
open scoped Real

/-! ### The Coxeter number in the tables -/

theorem two_lt_coxeterNumber_A (n : ℕ) : 2 < (dataA n).2.1 ↔ 2 ≤ n := by
  simp only [dataA]; omega

theorem two_lt_coxeterNumber_B (n : ℕ) : 2 < (dataB n).2.1 ↔ 2 ≤ n := by
  simp only [dataB]; omega

theorem two_lt_coxeterNumber_C (n : ℕ) : 2 < (dataC n).2.1 ↔ 2 ≤ n := by
  simp only [dataC]; omega

theorem two_lt_coxeterNumber_D (n : ℕ) : 2 < (dataD n).2.1 ↔ 3 ≤ n := by
  simp only [dataD]; omega

theorem two_lt_coxeterNumber_exceptional :
    2 < dataE6.2.1 ∧ 2 < dataE7.2.1 ∧ 2 < dataE8.2.1 ∧ 2 < dataF4.2.1 ∧ 2 < dataG2.2.1 := by
  decide

/-- In type `A₁` the Coxeter number is `2`. -/
theorem coxeterNumber_A_one : (dataA 1).2.1 = 2 := rfl

/-! ### The eigenvalue `e^{2πi/h}` -/

/-- `e^{2πi/h}` is not real exactly when `h ≥ 3` (for `h = 0` the exponent is `0`). -/
theorem im_exp_two_pi_I_div_ne_zero_iff (h : ℕ) :
    (exp (2 * π * I / h)).im ≠ 0 ↔ 3 ≤ h := by
  have e : 2 * π * I / h = ((2 * π / h : ℝ) : ℂ) * I := by push_cast; ring
  rw [e, exp_ofReal_mul_I_im]
  constructor
  · intro hs
    by_contra hh
    interval_cases h
    · simp at hs
    · simp at hs
    · norm_num at hs
  · intro hh
    have hpos : (0 : ℝ) < h := by exact_mod_cast (by omega : 0 < h)
    refine (Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_).ne'
    rw [div_lt_iff₀ hpos]
    have : (3 : ℝ) ≤ h := by exact_mod_cast hh
    nlinarith [Real.pi_pos]

/-! ### Real and imaginary parts of an eigenvector -/

/-- For a real matrix `M` and a complex eigenvector `v` for `ζ`, the real and imaginary parts
`x`, `y` of `v` satisfy `M x = Re ζ • x - Im ζ • y` and `M y = Im ζ • x + Re ζ • y`. -/
theorem re_im_of_mulVec_eq_smul {n : Type*} [Fintype n] (M : Matrix n n ℝ) (v : n → ℂ) (ζ : ℂ)
    (hv : (M.map ((↑) : ℝ → ℂ)).mulVec v = ζ • v) :
    M.mulVec (fun i ↦ (v i).re) = ζ.re • (fun i ↦ (v i).re) - ζ.im • (fun i ↦ (v i).im) ∧
      M.mulVec (fun i ↦ (v i).im) = ζ.im • (fun i ↦ (v i).re) + ζ.re • (fun i ↦ (v i).im) := by
  constructor <;> ext i <;> have := congrFun hv i
  · have := congrArg re this
    simpa [Matrix.mulVec, dotProduct, re_sum] using this
  · have := congrArg im this
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, im_sum,
      Pi.smul_apply, smul_eq_mul, mul_im] at this
    simpa [Matrix.mulVec, dotProduct, add_comm] using this

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- If `c x = a x - b y` and `c y = b x + a y` with `b ≠ 0`, and `x`, `y` are not both zero, then
`x` and `y` are linearly independent: the real and imaginary parts of an eigenvector for a
non-real eigenvalue span a plane. -/
theorem linearIndependent_of_rotation (c : V →ₗ[ℝ] V) {x y : V} {a b : ℝ} (hb : b ≠ 0)
    (hx : c x = a • x - b • y) (hy : c y = b • x + a • y) (hxy : x ≠ 0 ∨ y ≠ 0) :
    LinearIndependent ℝ ![x, y] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have h1 : c (s • x + t • y) = 0 := by rw [hst, map_zero]
  rw [map_add, map_smul, map_smul, hx, hy] at h1
  -- `t x - s y = 0`
  have h2 : b • (t • x - s • y) = 0 := by
    have : b • (t • x - s • y) = (s • (a • x - b • y) + t • (b • x + a • y)) - a • (s • x + t • y)
      := by module
    rw [this, h1, hst, smul_zero, sub_zero]
  have h3 : t • x - s • y = 0 := (smul_eq_zero.mp h2).resolve_left hb
  have hx0 : (s ^ 2 + t ^ 2) • x = 0 := by
    have : (s ^ 2 + t ^ 2) • x = s • (s • x + t • y) + t • (t • x - s • y) := by module
    rw [this, hst, h3, smul_zero, smul_zero, add_zero]
  have hy0 : (s ^ 2 + t ^ 2) • y = 0 := by
    have : (s ^ 2 + t ^ 2) • y = t • (s • x + t • y) - s • (t • x - s • y) := by module
    rw [this, hst, h3, smul_zero, smul_zero, sub_zero]
  have hst0 : s ^ 2 + t ^ 2 = 0 := by
    rcases hxy with h | h
    · exact (smul_eq_zero.mp hx0).resolve_right h
    · exact (smul_eq_zero.mp hy0).resolve_right h
  constructor <;> nlinarith [sq_nonneg s, sq_nonneg t]

/-- In the situation of `linearIndependent_of_rotation`, `c` maps the span of `x`, `y` to
itself. -/
theorem mapsTo_span_of_rotation (c : V →ₗ[ℝ] V) {x y : V} {a b : ℝ}
    (hx : c x = a • x - b • y) (hy : c y = b • x + a • y) :
    ∀ v ∈ Submodule.span ℝ (Set.range ![x, y]),
      c v ∈ Submodule.span ℝ (Set.range ![x, y]) := by
  intro v hv
  have hxm : x ∈ Submodule.span ℝ (Set.range ![x, y]) :=
    Submodule.subset_span ⟨0, rfl⟩
  have hym : y ∈ Submodule.span ℝ (Set.range ![x, y]) :=
    Submodule.subset_span ⟨1, rfl⟩
  have : Submodule.span ℝ (Set.range ![x, y]) ≤
      (Submodule.span ℝ (Set.range ![x, y])).comap c := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · simp only [SetLike.mem_coe, Submodule.mem_comap]
      change c x ∈ Submodule.span ℝ (Set.range ![x, y])
      rw [hx]
      exact Submodule.sub_mem _ (Submodule.smul_mem _ _ hxm) (Submodule.smul_mem _ _ hym)
    · simp only [SetLike.mem_coe, Submodule.mem_comap]
      change c y ∈ Submodule.span ℝ (Set.range ![x, y])
      rw [hy]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ hxm) (Submodule.smul_mem _ _ hym)
  exact this hv

/-- The matrix of `c` on the plane spanned by `x`, `y`, in the basis `(x, y)`, is the
rotation-scaling matrix `!![a, b; -b, a]`: for `a = cos θ`, `b = sin θ`, a rotation through
`θ`. -/
theorem toMatrix_restrict_span (c : V →ₗ[ℝ] V) {x y : V} {a b : ℝ}
    (hx : c x = a • x - b • y) (hy : c y = b • x + a • y) (hli : LinearIndependent ℝ ![x, y]) :
    LinearMap.toMatrix (Module.Basis.span hli) (Module.Basis.span hli)
        (c.restrict (mapsTo_span_of_rotation c hx hy)) = !![a, b; -b, a] := by
  set B := Module.Basis.span hli
  have e0 : c.restrict (mapsTo_span_of_rotation c hx hy) (B 0) = a • B 0 - b • B 1 := by
    apply Subtype.ext
    simp [B, hx]
  have e1 : c.restrict (mapsTo_span_of_rotation c hx hy) (B 1) = b • B 0 + a • B 1 := by
    apply Subtype.ext
    simp [B, hy]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [LinearMap.toMatrix_apply, e0, e1]

/-! ### The rotation through `2π/h` has order `h` -/

/-- The rotation matrix in the convention of `toMatrix_restrict_span`. -/
noncomputable def rotation (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos θ, Real.sin θ; -Real.sin θ, Real.cos θ]

theorem rotation_add (θ φ : ℝ) : rotation θ * rotation φ = rotation (θ + φ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotation, Matrix.mul_apply, Fin.sum_univ_two, Real.cos_add, Real.sin_add] <;> ring

theorem rotation_pow (θ : ℝ) (k : ℕ) : rotation θ ^ k = rotation (k * θ) := by
  induction k with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rotation]
  | succ k ih => rw [pow_succ, ih, rotation_add]; push_cast; ring_nf

theorem rotation_eq_one_iff {θ : ℝ} (h₁ : -(2 * π) < θ) (h₂ : θ < 2 * π) :
    rotation θ = 1 ↔ θ = 0 := by
  constructor
  · intro h
    have := congrFun (congrFun h 0) 0
    simp only [rotation, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.one_apply_eq] at this
    exact (Real.cos_eq_one_iff_of_lt_of_lt h₁ h₂).mp this
  · rintro rfl
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rotation]

/-- The rotation through `2π/h` has order exactly `h`: its `k`-th power is `1`, for `k ≤ h`,
exactly when `k = 0` or `k = h`. -/
theorem rotation_pow_eq_one_iff {h k : ℕ} (hh : 0 < h) (hk : k ≤ h) :
    rotation (2 * π / h) ^ k = 1 ↔ k = 0 ∨ k = h := by
  have hpos : (0 : ℝ) < h := by exact_mod_cast hh
  rcases eq_or_lt_of_le hk with rfl | hlt
  · simp only [rotation_pow, or_true, iff_true]
    rw [mul_div_cancel₀ _ hpos.ne']
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rotation]
  · have hlt' : (k : ℝ) < h := by exact_mod_cast hlt
    rw [rotation_pow, rotation_eq_one_iff]
    · simp [Real.pi_ne_zero, hpos.ne', hlt.ne]
    · have : 0 ≤ (k : ℝ) * (2 * π / h) := by positivity
      linarith [Real.pi_pos]
    · rw [mul_div_assoc', div_lt_iff₀ hpos]
      nlinarith [Real.pi_pos]

/-! ### Free actions: the number of orbits -/

section Orbits

variable (G X : Type*) [Group G] [MulAction G X]

/-- A group acting freely (all stabilisers trivial) on a finite set `X` has `|X| / |G|`
orbits (`Nat.card` is `0` on infinite types, so no finiteness is needed). -/
theorem card_orbits_mul_card_of_free (hfree : ∀ x : X, MulAction.stabilizer G x = ⊥) :
    Nat.card (MulAction.orbitRel.Quotient G X) * Nat.card G = Nat.card X := by
  rw [Nat.card_congr (MulAction.selfEquivOrbitsQuotientProd hfree), Nat.card_prod]

/-- A group of order `h > 0` acting freely on a set of `2h` elements has exactly two orbits: the
`2h` chambers met by the Coxeter plane under `⟨c'⟩`. -/
@[montpellier "123, 34"]
theorem card_orbits_of_free_two_mul [Finite G] (hfree : ∀ x : X, MulAction.stabilizer G x = ⊥)
    (hX : Nat.card X = 2 * Nat.card G) :
    Nat.card (MulAction.orbitRel.Quotient G X) = 2 := by
  have h := card_orbits_mul_card_of_free G X hfree
  have hG : 0 < Nat.card G := Nat.card_pos
  rw [hX] at h
  exact Nat.eq_of_mul_eq_mul_right hG h

end Orbits

/-! ### Rank one -/

/-- In type `A₁` the Coxeter element `c' = -1` acts on the two chambers of the line `𝔱'`, labelled
by their signs `±1`, by exchange: a free action with a single orbit. -/
@[montpellier "123, 34"]
theorem rank_one_single_orbit :
    (∀ s : ℤˣ, MulAction.stabilizer ℤˣ s = ⊥) ∧ (-1 : ℤˣ) • (1 : ℤˣ) = -1 ∧
      Nat.card (MulAction.orbitRel.Quotient ℤˣ ℤˣ) = 1 := by
  refine ⟨fun s ↦ ?_, by decide, ?_⟩
  · exact IsCancelSMul.stabilizer_eq_bot s
  · have h := card_orbits_mul_card_of_free ℤˣ ℤˣ fun s ↦ IsCancelSMul.stabilizer_eq_bot s
    have hG : 0 < Nat.card ℤˣ := Nat.card_pos
    exact Nat.eq_of_mul_eq_mul_right hG (by rw [h, one_mul])

/-- The count of the letter agrees: one class of quadruples in type `A₁`. -/
@[montpellier "123, 34"]
theorem rank_one_count : number (dataA 1) = 1 := small_cases.1

end Grothendieck.Folder123KostantCoxeterPlane
