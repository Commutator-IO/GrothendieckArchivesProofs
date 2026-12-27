/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.AlgebraicGeometry.Folder62Modular
public import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine
import Grothendieck.Attr

/-!
# The six fractions and the function `j(λ)` (folder 140-2, pages 554–555 and 562–563)

The pages work over `ℤ[1/2]`, or over `ℚ`. This file and `Folder140_2LegendreModuli` treat the
**complex points** only.

* `act`, and the operation of `𝔖₃` on `U03 = ℂ ∖ {0, 1}`: the six fractions `x`, `1 - x`, `1/x`,
  `x/(x - 1)`, `1/(1 - x)`, `(x - 1)/x`. By `act_homography`, `x ↦ u.x` is the homography which
  permutes `0`, `1`, `∞` as `u` does, the standard operation of page 554.
* `param_perm`: the relation (40) of page 555 on three distinct numbers.
* `j_eq_iff`: page 562, (56), `j ∘ u = j`, and two points with the same `j` are in the same orbit.
* `j_values`: page 562, the points where `j` takes the values `0` and `2^a 3^b`.
* `j_eq_f`: page 563, the formulas (57), (58) and (59).

In `Fin 3`, the indices `0`, `1`, `2` stand for `0`, `1`, `∞`.

Over a ring where `2` is invertible, the invariant `j` of the curve `y² = x (x - 1) (x - t)` and
its invariance by the six substitutions are in `Folder64Legendre` and `Folder64LegendreQuotient`
(folder 64). The cross-ratio of four points and page 551 are in `Folder140_2Klein`.

## References

* A. Grothendieck, folder 140-2 (*La Longue Marche à travers la théorie de Galois*),
  pp. 554, 555, 562, 563, facsimile
-/

@[expose] public noncomputable section

namespace Grothendieck.Folder140_2Legendre

open Complex PeriodPair Folder62Classical Folder62Jacobi Folder62Inversion Folder62Modular
open Equiv (Perm)
open scoped OnePoint

/-! ### The six fractions -/

/-- The parameter of three distinct numbers `e₀`, `e₁`, `e_∞`: the image of `e₀` by the affine map
which sends `e₁` to `0` and `e_∞` to `1`. It is also the image of `e_∞` by the homography which
sends `∞`, `e₀`, `e₁` to `0`, `1`, `∞`. -/
def param (e : Fin 3 → ℂ) : ℂ := (e 0 - e 1) / (e 2 - e 1)

/-- The operation of `𝔖₃ = 𝔖_{0,1,∞}` on `U_{0,3} = ℂ ∖ {0, 1}` by the six fractions; the
indices `0`, `1`, `2` stand for `0`, `1`, `∞`. -/
def act (u : Perm (Fin 3)) (x : ℂ) : ℂ :=
  if u 0 = 0 then if u 1 = 1 then x else x / (x - 1)
  else if u 0 = 1 then if u 1 = 0 then 1 - x else 1 / (1 - x)
  else if u 1 = 1 then 1 / x else (x - 1) / x

/-- The points `0`, `1`, `∞` of the projective line. -/
def pt (i : Fin 3) : OnePoint ℂ := if i = 0 then (0 : ℂ) else if i = 1 then (1 : ℂ) else ∞

/-- `σ₁`, the transposition of `0` and `∞`. -/
def σ₁ : Perm (Fin 3) := Equiv.swap 0 2

/-- The six elements of `𝔖₃`. -/
theorem perm_cases (P : Perm (Fin 3) → Prop) (h1 : P 1) (h2 : P (Equiv.swap 0 1))
    (h3 : P (Equiv.swap 0 2)) (h4 : P (Equiv.swap 1 2)) (h5 : P (finRotate 3))
    (h6 : P (finRotate 3)⁻¹) (u : Perm (Fin 3)) : P u := by
  have h : ∀ u : Perm (Fin 3), u = 1 ∨ u = Equiv.swap 0 1 ∨ u = Equiv.swap 0 2 ∨
      u = Equiv.swap 1 2 ∨ u = finRotate 3 ∨ u = (finRotate 3)⁻¹ := by decide
  rcases h u with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem act_one (x : ℂ) : act 1 x = x := rfl
theorem act_swap01 (x : ℂ) : act (Equiv.swap 0 1) x = 1 - x := rfl
theorem act_swap02 (x : ℂ) : act (Equiv.swap 0 2) x = 1 / x := rfl
theorem act_swap12 (x : ℂ) : act (Equiv.swap 1 2) x = x / (x - 1) := rfl
theorem act_rot (x : ℂ) : act (finRotate 3) x = 1 / (1 - x) := rfl
theorem act_rot_inv (x : ℂ) : act (finRotate 3)⁻¹ x = (x - 1) / x := rfl

/-- The operation is the standard one: `x ↦ u.x` is the homography which permutes `0`, `1`, `∞`
as `u` does. -/
theorem act_homography (u : Perm (Fin 3)) : ∃ g : GL (Fin 2) ℂ, (∀ i, g • pt i = pt (u i)) ∧
    ∀ x : ℂ, x ≠ 0 → x ≠ 1 → g • (x : OnePoint ℂ) = (act u x : ℂ) := by
  have key : ∀ (u : Perm (Fin 3)) (a b c d : ℂ) (h : a * d - b * c ≠ 0),
      (∀ i, Matrix.GeneralLinearGroup.mkOfDetNeZero !![a, b; c, d]
        (by rwa [Matrix.det_fin_two_of]) • pt i = pt (u i)) →
      (∀ x : ℂ, x ≠ 0 → x ≠ 1 → c * x + d ≠ 0 ∧ (a * x + b) / (c * x + d) = act u x) →
      ∃ g : GL (Fin 2) ℂ, (∀ i, g • pt i = pt (u i)) ∧
        ∀ x : ℂ, x ≠ 0 → x ≠ 1 → g • (x : OnePoint ℂ) = (act u x : ℂ) := by
    intro u a b c d h h1 h2
    refine ⟨_, h1, fun x h0 h1 => ?_⟩
    rw [← (h2 x h0 h1).2]
    simp [OnePoint.smul_some_eq_ite, Matrix.GeneralLinearGroup.mkOfDetNeZero, (h2 x h0 h1).1]
  refine perm_cases (fun u => ∃ g : GL (Fin 2) ℂ, (∀ i, g • pt i = pt (u i)) ∧
    ∀ x : ℂ, x ≠ 0 → x ≠ 1 → g • (x : OnePoint ℂ) = (act u x : ℂ)) ?_ ?_ ?_ ?_ ?_ ?_ u
  · exact key _ 1 0 0 1 (by simp) (fun i => by
      fin_cases i <;> simp [pt, OnePoint.smul_some_eq_ite, OnePoint.smul_infty_eq_ite,
        Matrix.GeneralLinearGroup.mkOfDetNeZero]) fun x _ _ => by simp [act_one]
  · exact key _ (-1) 1 0 1 (by simp) (fun i => by
      fin_cases i <;> simp [pt, OnePoint.smul_some_eq_ite, OnePoint.smul_infty_eq_ite,
        Matrix.GeneralLinearGroup.mkOfDetNeZero, Equiv.swap_apply_of_ne_of_ne])
      fun x _ _ => ⟨by simp, by rw [act_swap01]; ring⟩
  · exact key _ 0 1 1 0 (by simp) (fun i => by
      fin_cases i <;> simp [pt, OnePoint.smul_some_eq_ite, OnePoint.smul_infty_eq_ite,
        Matrix.GeneralLinearGroup.mkOfDetNeZero, Equiv.swap_apply_of_ne_of_ne])
      fun x h0 _ => ⟨by simpa using h0, by rw [act_swap02]; simp⟩
  · exact key _ 1 0 1 (-1) (by simp) (fun i => by
      fin_cases i <;> simp [pt, OnePoint.smul_some_eq_ite, OnePoint.smul_infty_eq_ite,
        Matrix.GeneralLinearGroup.mkOfDetNeZero, Equiv.swap_apply_of_ne_of_ne])
      fun x _ h1 => ⟨by simpa [← sub_eq_add_neg, sub_eq_zero] using h1, by
        rw [act_swap12]; simp [← sub_eq_add_neg]⟩
  · have r0 : finRotate 3 0 = 1 := rfl
    have r1 : finRotate 3 1 = 2 := rfl
    have r2 : finRotate 3 2 = 0 := rfl
    exact key _ 0 1 (-1) 1 (by simp) (fun i => by
      fin_cases i <;> simp [pt, OnePoint.smul_some_eq_ite, OnePoint.smul_infty_eq_ite,
        Matrix.GeneralLinearGroup.mkOfDetNeZero, r0, r1, r2, -Perm.coe_inv])
      fun x _ h1 => ⟨fun h => h1 (by linear_combination -h), by
        rw [act_rot]; congr 1 <;> ring⟩
  · have r0 : (finRotate 3)⁻¹ 0 = 2 := rfl
    have r1 : (finRotate 3)⁻¹ 1 = 0 := rfl
    have r2 : (finRotate 3)⁻¹ 2 = 1 := rfl
    exact key _ 1 (-1) 1 0 (by simp) (fun i => by
      fin_cases i <;> simp [pt, OnePoint.smul_some_eq_ite, OnePoint.smul_infty_eq_ite,
        Matrix.GeneralLinearGroup.mkOfDetNeZero, r0, r1, r2, -Perm.coe_inv])
      fun x h0 _ => ⟨by simpa using h0, by rw [act_rot_inv]; congr 1 <;> ring⟩

theorem param_ne {e : Fin 3 → ℂ} (he : Function.Injective e) : param e ≠ 0 ∧ param e ≠ 1 := by
  have h1 : e 0 - e 1 ≠ 0 := sub_ne_zero.2 (he.ne (by decide))
  have h2 : e 2 - e 1 ≠ 0 := sub_ne_zero.2 (he.ne (by decide))
  refine ⟨div_ne_zero h1 h2, fun h => ?_⟩
  rw [param, div_eq_one_iff_eq h2] at h
  exact he.ne (a₁ := 0) (a₂ := 2) (by decide) (by linear_combination h)

/-- (40), page 555, on three distinct numbers: permuting them by `σ₁uσ₁⁻¹` changes the parameter
by `u`. -/
theorem param_perm {e : Fin 3 → ℂ} (he : Function.Injective e) (u : Perm (Fin 3)) :
    param (e ∘ ⇑(σ₁ * u * σ₁⁻¹)⁻¹) = act u (param e) := by
  have h1 : e 0 - e 1 ≠ 0 := sub_ne_zero.2 (he.ne (by decide))
  have h2 : e 2 - e 1 ≠ 0 := sub_ne_zero.2 (he.ne (by decide))
  have h3 : e 2 - e 0 ≠ 0 := sub_ne_zero.2 (he.ne (by decide))
  have h1' : e 1 - e 0 ≠ 0 := sub_ne_zero.2 (he.ne (by decide))
  have h2' : e 1 - e 2 ≠ 0 := sub_ne_zero.2 (he.ne (by decide))
  have h3' : e 0 - e 2 ≠ 0 := sub_ne_zero.2 (he.ne (by decide))
  have h4 : 1 - param e = (e 2 - e 0) / (e 2 - e 1) := by rw [param]; field_simp; ring
  have h5 : param e - 1 = (e 0 - e 2) / (e 2 - e 1) := by rw [param]; field_simp; ring
  refine perm_cases (fun u => param (e ∘ ⇑(σ₁ * u * σ₁⁻¹)⁻¹) = act u (param e))
    ?_ ?_ ?_ ?_ ?_ ?_ u
  · rfl
  · change (e 0 - e 2) / (e 1 - e 2) = _
    rw [act_swap01, h4, div_eq_div_iff h2' h2]; ring
  · change (e 2 - e 1) / (e 0 - e 1) = _
    rw [act_swap02, param, one_div_div]
  · change (e 1 - e 0) / (e 2 - e 0) = _
    rw [act_swap12, h5, param, div_div_div_cancel_right₀ h2, div_eq_div_iff h3 h3']; ring
  · change (e 1 - e 2) / (e 0 - e 2) = _
    rw [act_rot, h4, one_div_div, div_eq_div_iff h3' h3]; ring
  · change (e 2 - e 0) / (e 1 - e 0) = _
    rw [act_rot_inv, h5, param, div_div_div_cancel_right₀ h2, div_eq_div_iff h1' h1]; ring

theorem injective_three {e : Fin 3 → ℂ} (h1 : e 0 ≠ e 1) (h2 : e 0 ≠ e 2) (h3 : e 1 ≠ e 2) :
    Function.Injective e := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | exact absurd hij h1
    | exact absurd hij h2
    | exact absurd hij h3
    | exact absurd hij.symm h1
    | exact absurd hij.symm h2
    | exact absurd hij.symm h3

theorem exists_param {x : ℂ} (h0 : x ≠ 0) (h1 : x ≠ 1) :
    ∃ e : Fin 3 → ℂ, Function.Injective e ∧ param e = x ∧ e 0 + e 1 + e 2 = 0 := by
  refine ⟨![x - (x + 1) / 3, -(x + 1) / 3, 1 - (x + 1) / 3], ?_, ?_, ?_⟩
  · have a1 : x - (x + 1) / 3 ≠ -(x + 1) / 3 := fun h => h0 (by linear_combination h)
    have a2 : x - (x + 1) / 3 ≠ 1 - (x + 1) / 3 := fun h => h1 (by linear_combination h)
    have a3 : -(x + 1) / 3 ≠ 1 - (x + 1) / 3 := fun h => one_ne_zero (α := ℂ) (by
      linear_combination -h)
    exact injective_three a1 a2 a3
  · change (x - (x + 1) / 3 - -(x + 1) / 3) / (1 - (x + 1) / 3 - -(x + 1) / 3) = x
    rw [show x - (x + 1) / 3 - -(x + 1) / 3 = x by ring,
      show 1 - (x + 1) / 3 - -(x + 1) / 3 = 1 by ring, div_one]
  · change x - (x + 1) / 3 + -(x + 1) / 3 + (1 - (x + 1) / 3) = 0
    ring

/-- `U_{0,3}(ℂ) = ℂ ∖ {0, 1}`. -/
abbrev U03 : Type := {x : ℂ // x ≠ 0 ∧ x ≠ 1}

theorem act_ne (u : Perm (Fin 3)) (x : U03) : act u x ≠ 0 ∧ act u x ≠ 1 := by
  obtain ⟨e, he, hx, -⟩ := exists_param x.property.1 x.property.2
  rw [← hx, ← param_perm he]
  exact param_ne (he.comp (Equiv.injective _))

instance : SMul (Perm (Fin 3)) U03 := ⟨fun u x => ⟨act u x.val, act_ne u x⟩⟩

theorem coe_smul (u : Perm (Fin 3)) (x : U03) : ((u • x : U03) : ℂ) = act u x := rfl

/-- `𝔖₃` operates on `U_{0,3}` by the six fractions. -/
instance : MulAction (Perm (Fin 3)) U03 where
  one_smul _ := rfl
  mul_smul u v x := Subtype.ext (by
    obtain ⟨e, he, hx, -⟩ := exists_param x.property.1 x.property.2
    change act (u * v) x.val = act u (act v x.val)
    rw [← hx, ← param_perm he v, ← param_perm (he.comp (Equiv.injective _)), ← param_perm he]
    refine congrArg param (funext fun i => congrArg e ?_)
    simp [Perm.mul_apply, mul_inv_rev])

/-! ### The invariant `j` of the parameter -/

/-- `j(λ) = 256 (λ² - λ + 1)³/(λ² (λ - 1)²)`. -/
def jL (x : ℂ) : ℂ := 256 * (x ^ 2 - x + 1) ^ 3 / (x ^ 2 * (x - 1) ^ 2)

/-- The function `f` of page 563, (58): `f(z) = (3³/2²) z² (z - 1)²/(z² - z + 1)³`. -/
def f563 (z : ℂ) : ℂ := 3 ^ 3 / 2 ^ 2 * (z ^ 2 * (z - 1) ^ 2 / (z ^ 2 - z + 1) ^ 3)

/-- **Page 563**, (57), (58) and (59), with `a = 6` and `b = 3`: `j(λ) = 2^a 3^b f(λ)⁻¹`, and
`j(λ) = 2^(a+2) 3^(b-3) (λ² - λ + 1)³/(λ² (λ - 1)²)`. The page finds `b = 3`; it leaves `a`
undetermined (page 564), and `a = 6` is the value for the usual `j`. -/
@[montpellier "140-2, 563"]
theorem j_eq_f (x : ℂ) : jL x = 2 ^ 6 * 3 ^ 3 * (f563 x)⁻¹ ∧
    jL x = 2 ^ (6 + 2) * 3 ^ (3 - 3) * ((x ^ 2 - x + 1) ^ 3 / (x ^ 2 * (x - 1) ^ 2)) := by
  constructor
  · rw [jL, f563, mul_inv, inv_div, inv_div]; ring
  · rw [jL]; norm_num; ring

/-- The values which page 562 prescribes: `j(λ) = 0` exactly for the two roots of `λ² - λ + 1`,
and `j(λ) = 2⁶3³` exactly for `2`, `-1`, `1/2`. -/
@[montpellier "140-2, 562"]
theorem j_values (x : U03) : (jL x = 0 ↔ x.val ^ 2 - x.val + 1 = 0) ∧
    (jL x = 2 ^ 6 * 3 ^ 3 ↔ x.val = 2 ∨ x.val = -1 ∨ x.val = 1 / 2) := by
  obtain ⟨x, h0, h1⟩ := x
  have hd : x ^ 2 * (x - 1) ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 h0) (pow_ne_zero 2 (sub_ne_zero.2 h1))
  constructor
  · simp only [jL]
    rw [div_eq_zero_iff, or_iff_left hd, mul_eq_zero, or_iff_right (by norm_num),
      pow_eq_zero_iff three_ne_zero]
  · simp only [jL]
    rw [div_eq_iff hd]
    have h2 : 256 * (x ^ 2 - x + 1) ^ 3 - 2 ^ 6 * 3 ^ 3 * (x ^ 2 * (x - 1) ^ 2) =
        64 * ((x - 2) * (x + 1) * (2 * x - 1)) ^ 2 := by ring
    rw [← sub_eq_zero, h2, mul_eq_zero, or_iff_right (by norm_num), sq_eq_zero_iff, mul_eq_zero,
      mul_eq_zero, or_assoc]
    refine or_congr sub_eq_zero (or_congr (by rw [eq_neg_iff_add_eq_zero]) ?_)
    constructor
    · intro h; linear_combination h / 2
    · intro h; linear_combination 2 * h

/-- **Page 562**, (56) and what follows: `j ∘ u = j` for the six fractions `u`, and `j(x) = j(y)`
only if `y = u(x)` for one of them. -/
@[montpellier "140-2, 562"]
theorem j_eq_iff (x y : U03) : jL x = jL y ↔ ∃ u : Perm (Fin 3), u • x = y := by
  obtain ⟨x, h0, h1⟩ := x
  obtain ⟨y, k0, k1⟩ := y
  have h1' := sub_ne_zero.2 h1
  have h1'' : 1 - x ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
  have hd : x ^ 2 * (x - 1) ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 h0) (pow_ne_zero 2 h1')
  have kd : y ^ 2 * (y - 1) ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 k0) (pow_ne_zero 2 (sub_ne_zero.2 k1))
  have e : 256 * (x ^ 2 - x + 1) ^ 3 * (y ^ 2 * (y - 1) ^ 2) -
      256 * (y ^ 2 - y + 1) ^ 3 * (x ^ 2 * (x - 1) ^ 2) = 256 * ((x - y) * (1 - x - y) *
        (1 - y * x) * (x - y * (x - 1)) * (1 - y * (1 - x)) * (x - 1 - y * x)) := by ring
  have hex : (∃ u : Perm (Fin 3), u • (⟨x, h0, h1⟩ : U03) = ⟨y, k0, k1⟩) ↔
      ∃ u : Perm (Fin 3), act u x = y := exists_congr fun u => Subtype.ext_iff
  rw [hex]
  simp only [jL]
  rw [div_eq_div_iff hd kd, ← sub_eq_zero, e]
  constructor
  · intro h
    have h2 := (mul_eq_zero.1 h).resolve_left (by norm_num)
    simp only [mul_eq_zero, or_assoc] at h2
    rcases h2 with h2 | h2 | h2 | h2 | h2 | h2
    · exact ⟨1, sub_eq_zero.1 h2⟩
    · exact ⟨Equiv.swap 0 1, sub_eq_zero.1 h2⟩
    · exact ⟨Equiv.swap 0 2, (div_eq_iff h0).2 (sub_eq_zero.1 h2)⟩
    · exact ⟨Equiv.swap 1 2, (div_eq_iff h1').2 (sub_eq_zero.1 h2)⟩
    · exact ⟨finRotate 3, (div_eq_iff h1'').2 (sub_eq_zero.1 h2)⟩
    · exact ⟨(finRotate 3)⁻¹, (div_eq_iff h0).2 (sub_eq_zero.1 h2)⟩
  · rintro ⟨u, rfl⟩
    refine perm_cases (fun u => 256 * ((x - act u x) * (1 - x - act u x) *
      (1 - act u x * x) * (x - act u x * (x - 1)) * (1 - act u x * (1 - x)) *
        (x - 1 - act u x * x)) = 0) ?_ ?_ ?_ ?_ ?_ ?_ u
    · rw [act_one]; ring
    · rw [act_swap01]; ring
    · rw [act_swap02, div_mul_cancel₀ _ h0]; ring
    · rw [act_swap12, div_mul_cancel₀ _ h1']; ring
    · rw [act_rot, div_mul_cancel₀ _ h1'']; ring
    · rw [act_rot_inv, div_mul_cancel₀ _ h0]; ring

end Grothendieck.Folder140_2Legendre
