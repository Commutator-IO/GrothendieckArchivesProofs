/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import Grothendieck.GroupTheory.Folder145Presentation
import Grothendieck.Attr

/-!
# Folder 145, pages 21, 26 to 28: the fixed points of `Γ_{0,3}` on `ℙ¹ - {0, 1, ∞}`

The group `Γ = 𝔖₃ × {±1}` acts on `U = ℂ - {0, 1}`: `𝔖₃` by the homographies that permute `0, 1, ∞`,
and `-1` by the complex conjugation `τ`. These pages find the fixed points of its elements, to
get the subgroups of `Γ` that lift to the extension of `Γ` by the fundamental group.

## Main results

* `act`: the action, with `σ₀ z = z/(z - 1)`, `σ₁ z = 1/z`, `σ_∞ z = 1 - z`, `ρ z = 1/(1 - z)`;
* `rho_fixed_iff`, `sigma_fixed_iff`: page 26, the fixed points of `ρ` are `P = e^{iπ/3}` and `P̄`,
  and those of `σ₀`, `σ₁`, `σ_∞` are `2`, `-1`, `1/2`;
* `stab_P`: pages 21 and 26, the stabiliser of `P` is the group of the `(σ, sg σ)`, of order 6;
* `stab_two`, `stab_neg_one`, `stab_half`: pages 26 and 27, the stabiliser of `2` is
  `{1, σ₀, τ, σ₀τ}`, etc.;
* `connectedComponentIn_real`: page 27, the connected components of `U^τ` are the three arcs, and
  each has one of the points `2`, `-1`, `1/2`;
* `tau_sigma_one_fixed`, `isConnected_circle`: page 28, the fixed points of `τσ₁` are the unit
  circle without `1`, which is connected and contains `P` and `P̄`.

The lifts themselves are in `Folder145SemidirectProduct`, for the discrete fundamental group.
-/

@[expose] public section

namespace Grothendieck.Folder145.Fixed

open Complex Mixed

/-- P. 26: `U = ℂ - {0, 1}`. -/
@[montpellier "145, 26"]
abbrev U : Type := {z : ℂ // z ≠ 0 ∧ z ≠ 1}

theorem sub_ne (z : U) : (z : ℂ) - 1 ≠ 0 ∧ 1 - (z : ℂ) ≠ 0 :=
  ⟨sub_ne_zero.2 z.property.2, sub_ne_zero.2 z.property.2.symm⟩

/-- `σ₀ z = z/(z - 1)`. -/
noncomputable def f0 (z : U) : U := ⟨z / (z - 1), div_ne_zero z.property.1 (sub_ne z).1, fun h => by
  rw [div_eq_one_iff_eq (sub_ne z).1] at h
  exact one_ne_zero (by linear_combination h : (1 : ℂ) = 0)⟩

/-- `σ₁ z = 1/z`. -/
noncomputable def f1 (z : U) : U := ⟨1 / z, one_div_ne_zero z.property.1, fun h =>
  z.property.2 ((div_eq_one_iff_eq z.property.1).1 h).symm⟩

/-- `σ_∞ z = 1 - z`. -/
noncomputable def fInf (z : U) : U :=
  ⟨1 - z, (sub_ne z).2, fun h => z.property.1 (by linear_combination -h)⟩

/-- `τ z = z̄`. -/
noncomputable def fTau (z : U) : U :=
  ⟨star (z : ℂ), star_ne_zero.2 z.property.1, fun h => z.property.2 (by
    rw [← star_star (z : ℂ), h, star_one])⟩

theorem f0_f0 : Function.Involutive f0 := fun z => Subtype.ext (by
  change (z : ℂ) / (z - 1) / (z / (z - 1) - 1) = z
  have h := (sub_ne z).1
  field_simp
  ring)

theorem f1_f1 : Function.Involutive f1 := fun z => Subtype.ext (one_div_one_div (z : ℂ))

theorem fInf_fInf : Function.Involutive fInf := fun z => Subtype.ext (sub_sub_cancel 1 (z : ℂ))

theorem fTau_fTau : Function.Involutive fTau := fun z => Subtype.ext (star_star (z : ℂ))

theorem f0_f1 (z : U) : (f0 (f1 z) : ℂ) = 1 / (1 - z) := by
  change 1 / (z : ℂ) / (1 / z - 1) = _
  have h := (sub_ne z).2
  have h' := z.property.1
  field_simp

theorem f1_fInf (z : U) : (f1 (fInf z) : ℂ) = 1 / (1 - z) := rfl

theorem fInf_f0 (z : U) : (fInf (f0 z) : ℂ) = 1 / (1 - z) := by
  change 1 - (z : ℂ) / (z - 1) = _
  rw [← neg_sub (z : ℂ) 1]
  have h := (sub_ne z).1
  field_simp
  ring

theorem existsUnique_mob : ∃! f : Equiv.Perm (Fin 3) →* Equiv.Perm U,
    f (Equiv.swap 1 2) = f0_f0.toPerm ∧ f (Equiv.swap 0 2) = f1_f1.toPerm ∧
      f (Equiv.swap 0 1) = fInf_fInf.toPerm ∧ f (finRotate 3) = f0_f0.toPerm * f1_f1.toPerm := by
  have sq {f : U → U} (hf : Function.Involutive f) : hf.toPerm ^ 2 = 1 := by
    ext1 z
    rw [sq]
    exact hf z
  have h1 : f1_f1.toPerm * fInf_fInf.toPerm = f0_f0.toPerm * f1_f1.toPerm :=
    Equiv.ext fun z => Subtype.ext ((f1_fInf z).trans (f0_f1 z).symm)
  have h2 : fInf_fInf.toPerm * f0_f0.toPerm = f0_f0.toPerm * f1_f1.toPerm :=
    Equiv.ext fun z => Subtype.ext ((fInf_f0 z).trans (f0_f1 z).symm)
  refine existsUnique_hom_perm (sq _) rfl h1 h2 ?_
  have s0 := sq f0_f0
  have s1 := sq f1_f1
  have s2 := sq fInf_fInf
  rw [pow_two] at s0 s1 s2
  calc (f0_f0.toPerm * f1_f1.toPerm) ^ 3 = f0_f0.toPerm * f1_f1.toPerm *
        (f1_f1.toPerm * fInf_fInf.toPerm) * (fInf_fInf.toPerm * f0_f0.toPerm) := by
        rw [h1, h2, pow_succ, pow_two]
    _ = f0_f0.toPerm * (f1_f1.toPerm * f1_f1.toPerm) * (fInf_fInf.toPerm * fInf_fInf.toPerm) *
        f0_f0.toPerm := by simp only [mul_assoc]
    _ = 1 := by rw [s1, s2, mul_one, mul_one, s0]

/-- P. 26: the action of `𝔖₃` on `U`. We write `{0, 1, 2}` for `{0, 1, ∞}`. -/
@[montpellier "145, 26"]
noncomputable def mob : Equiv.Perm (Fin 3) →* Equiv.Perm U := existsUnique_mob.choose

theorem mob_values (z : U) : mob (Equiv.swap 1 2) z = f0 z ∧ mob (Equiv.swap 0 2) z = f1 z ∧
    mob (Equiv.swap 0 1) z = fInf z ∧ (mob (finRotate 3) z : ℂ) = 1 / (1 - z) := by
  obtain ⟨h0, h1, h2, h3⟩ := existsUnique_mob.choose_spec.1
  refine ⟨DFunLike.congr_fun h0 z, DFunLike.congr_fun h1 z, DFunLike.congr_fun h2 z, ?_⟩
  rw [← f0_f1]
  exact congrArg Subtype.val (DFunLike.congr_fun h3 z)

/-- The action of `{±1}` on `U`, `-1` by the complex conjugation. -/
noncomputable def conjAct : ℤˣ →* Equiv.Perm U where
  toFun e := if e = 1 then 1 else fTau_fTau.toPerm
  map_one' := ite_eq_left rfl
  map_mul' a b := by
    have h : fTau_fTau.toPerm * fTau_fTau.toPerm = 1 := Equiv.ext fun z => fTau_fTau z
    have h1 : (-1 : ℤˣ) ≠ 1 := by decide
    obtain rfl | rfl := Int.units_eq_one_or a <;> obtain rfl | rfl := Int.units_eq_one_or b
    · simp
    · simp [h1]
    · simp [h1]
    · rw [ite_eq_right h1, neg_mul_neg, one_mul, ite_eq_left rfl, h]

theorem conjAct_neg_one (z : U) : conjAct (-1) z = fTau z := by
  have h1 : (-1 : ℤˣ) ≠ 1 := by decide
  change (if (-1 : ℤˣ) = 1 then (1 : Equiv.Perm U) else fTau_fTau.toPerm) z = _
  rw [ite_eq_right h1]
  rfl

theorem perm_cases' (x : Equiv.Perm (Fin 3)) : x = 1 ∨ x = finRotate 3 ∨
    x = finRotate 3 * finRotate 3 ∨ x = Equiv.swap 1 2 ∨ x = Equiv.swap 0 2 ∨
      x = Equiv.swap 0 1 := by
  revert x
  decide

theorem fTau_comm (z : U) : fTau (f0 z) = f0 (fTau z) ∧ fTau (f1 z) = f1 (fTau z) ∧
    fTau (fInf z) = fInf (fTau z) :=
  ⟨Subtype.ext (by simp [fTau, f0]), Subtype.ext (by simp [fTau, f1]),
    Subtype.ext (by simp [fTau, fInf])⟩

theorem commute_mob (x : Equiv.Perm (Fin 3)) (e : ℤˣ) : Commute (mob x) (conjAct e) := by
  obtain rfl | rfl := Int.units_eq_one_or e
  · rw [map_one]
    exact Commute.one_right _
  have h0 : Commute (mob (Equiv.swap 1 2)) (conjAct (-1)) := Equiv.ext fun z => by
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, conjAct_neg_one, conjAct_neg_one,
      (mob_values _).1, (mob_values _).1, (fTau_comm z).1]
  have h1 : Commute (mob (Equiv.swap 0 2)) (conjAct (-1)) := Equiv.ext fun z => by
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, conjAct_neg_one, conjAct_neg_one,
      (mob_values _).2.1, (mob_values _).2.1, (fTau_comm z).2.1]
  have h2 : Commute (mob (Equiv.swap 0 1)) (conjAct (-1)) := Equiv.ext fun z => by
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, conjAct_neg_one, conjAct_neg_one,
      (mob_values _).2.2.1, (mob_values _).2.2.1, (fTau_comm z).2.2]
  have w : finRotate 3 = Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 2 := by decide
  have h3 : Commute (mob (finRotate 3)) (conjAct (-1)) := by
    rw [w, map_mul]
    exact h0.mul_left h1
  obtain rfl | rfl | rfl | rfl | rfl | rfl := perm_cases' x
  · rw [map_one]
    exact Commute.one_left _
  · exact h3
  · rw [map_mul]
    exact h3.mul_left h3
  · exact h0
  · exact h1
  · exact h2

/-- P. 26: the action of `Γ = 𝔖₃ × {±1}` on `U`, `-1` by the complex conjugation `τ`. -/
@[montpellier "145, 26"]
noncomputable def act : Equiv.Perm (Fin 3) × ℤˣ →* Equiv.Perm U :=
  mob.noncommCoprod conjAct commute_mob

theorem act_apply (x : Equiv.Perm (Fin 3)) (z : U) :
    act (x, 1) z = mob x z ∧ act (x, -1) z = mob x (fTau z) := by
  constructor
  · change mob x (conjAct 1 z) = _
    rw [map_one]
    rfl
  · change mob x (conjAct (-1) z) = _
    rw [conjAct_neg_one]

/-! ### The points -/

/-- P. 26: the fixed point `P = e^{iπ/3} = (1 + i√3)/2` of `ρ`. -/
@[montpellier "145, 26"]
noncomputable def pt : ℂ := ⟨1 / 2, √3 / 2⟩

theorem pt_sq : pt ^ 2 = pt - 1 := by
  have h : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  apply Complex.ext
  · simp only [pt, sq, mul_re, sub_re, one_re]
    linear_combination (-1 / 4) * h
  · simp only [pt, sq, mul_im, sub_im, one_im]
    ring

theorem star_pt : star pt = 1 - pt := by
  apply Complex.ext
  · change (1 / 2 : ℝ) = 1 - 1 / 2
    norm_num
  · change -(√3 / 2) = 0 - √3 / 2
    ring

theorem star_pt_ne : star pt ≠ pt := by
  intro h
  have h1 : -(√3 / 2) = √3 / 2 := congrArg Complex.im h
  have h2 : 0 < √3 := Real.sqrt_pos.2 (by norm_num)
  linarith

theorem pt_ne : pt ≠ 0 ∧ pt ≠ 1 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h1 := pt_sq
    rw [h] at h1
    norm_num at h1
  · have h1 := pt_sq
    rw [h] at h1
    norm_num at h1

/-- The point `P` of `U`. -/
noncomputable def P : U := ⟨pt, pt_ne⟩

/-- P. 26: the only fixed points of `ρ` are `P` and `P̄`. -/
@[montpellier "145, 26"]
theorem rho_fixed_iff (z : U) : mob (finRotate 3) z = z ↔ z = P ∨ z = fTau P := by
  rw [Subtype.ext_iff, (mob_values z).2.2.2, Subtype.ext_iff, Subtype.ext_iff,
    div_eq_iff (sub_ne z).2]
  change _ ↔ (z : ℂ) = pt ∨ (z : ℂ) = star pt
  rw [star_pt, ← sub_eq_zero (a := (z : ℂ)), ← sub_eq_zero (b := 1 - pt), ← mul_eq_zero]
  constructor <;> intro h
  · linear_combination h - pt_sq
  · linear_combination h + pt_sq

/-- P. 26: the only fixed point of `σ₀` is `2`; p. 27: that of `σ₁` is `-1`, and that of `σ_∞` is
`1/2`. -/
@[montpellier "145, 26-27"]
theorem sigma_fixed_iff (z : U) : (mob (Equiv.swap 1 2) z = z ↔ (z : ℂ) = 2) ∧
    (mob (Equiv.swap 0 2) z = z ↔ (z : ℂ) = -1) ∧
      (mob (Equiv.swap 0 1) z = z ↔ (z : ℂ) = 1 / 2) := by
  obtain ⟨h0, h1, h2, -⟩ := mob_values z
  rw [h0, h1, h2]
  refine ⟨Subtype.ext_iff.trans ?_, Subtype.ext_iff.trans ?_, Subtype.ext_iff.trans ?_⟩
  · change (z : ℂ) / (z - 1) = z ↔ _
    rw [div_eq_iff (sub_ne z).1]
    constructor <;> intro h
    · exact mul_left_cancel₀ z.property.1 (by linear_combination -h)
    · rw [h]
      norm_num
  · change 1 / (z : ℂ) = z ↔ _
    rw [div_eq_iff z.property.1]
    constructor <;> intro h
    · exact mul_left_cancel₀ (sub_ne z).1 (by linear_combination -h)
    · rw [h]
      norm_num
  · change 1 - (z : ℂ) = z ↔ _
    constructor <;> intro h
    · linear_combination (-1 / 2) * h
    · rw [h]
      norm_num

theorem sigma_P : f0 P = fTau P ∧ f1 P = fTau P ∧ fInf P = fTau P := by
  have h := pt_sq
  refine ⟨Subtype.ext ?_, Subtype.ext ?_, Subtype.ext ?_⟩
  · change pt / (pt - 1) = star pt
    rw [star_pt, div_eq_iff (sub_ne_zero.2 pt_ne.2)]
    linear_combination h
  · change 1 / pt = star pt
    rw [star_pt, div_eq_iff pt_ne.1]
    linear_combination h
  · exact star_pt.symm

/-- Pp. 21 and 26: the stabiliser of `P` in `Γ` is the group of the `(σ, sg σ)`, that is to say
`{1, ρ, ρ², σ₀τ, σ₁τ, σ_∞τ}`. -/
@[montpellier "145, 26"]
theorem stab_P (g : Equiv.Perm (Fin 3) × ℤˣ) : act g P = P ↔ g.2 = Equiv.Perm.sign g.1 := by
  have hP : fTau P ≠ P := fun h => star_pt_ne (congrArg Subtype.val h)
  have r1 : mob (finRotate 3) P = P := (rho_fixed_iff P).2 (.inl rfl)
  have r2 : mob (finRotate 3) (fTau P) = fTau P := (rho_fixed_iff _).2 (.inr rfl)
  obtain ⟨a0, a1, a2⟩ := sigma_P
  have b0 : f0 (fTau P) = P := by rw [← a0, f0_f0]
  have b1 : f1 (fTau P) = P := by rw [← a1, f1_f1]
  have b2 : fInf (fTau P) = P := by rw [← a2, fInf_fInf]
  have hs : Equiv.Perm.sign (finRotate 3) = 1 ∧ (-1 : ℤˣ) ≠ 1 ∧ (1 : ℤˣ) ≠ -1 ∧
    (1 : Fin 3) ≠ 2 ∧ (0 : Fin 3) ≠ 2 ∧ (0 : Fin 3) ≠ 1 := by decide
  obtain ⟨x, e⟩ := g
  obtain rfl | rfl := Int.units_eq_one_or e
  · rw [(act_apply x P).1]
    obtain rfl | rfl | rfl | rfl | rfl | rfl := perm_cases' x
    · simp
    · simp [r1, hs.1]
    · simp [r1, hs.1]
    · simp [(mob_values P).1, a0, hP, Equiv.Perm.sign_swap hs.2.2.2.1, hs.2.2.1]
    · simp [(mob_values P).2.1, a1, hP, Equiv.Perm.sign_swap hs.2.2.2.2.1, hs.2.2.1]
    · simp [(mob_values P).2.2.1, a2, hP, Equiv.Perm.sign_swap hs.2.2.2.2.2, hs.2.2.1]
  · rw [(act_apply x P).2]
    obtain rfl | rfl | rfl | rfl | rfl | rfl := perm_cases' x
    · simp [hP, hs.2.1]
    · simp [r2, hs.1, hP, hs.2.1]
    · simp [r2, hs.1, hP, hs.2.1]
    · simp [(mob_values _).1, b0, Equiv.Perm.sign_swap hs.2.2.2.1]
    · simp [(mob_values _).2.1, b1, Equiv.Perm.sign_swap hs.2.2.2.2.1]
    · simp [(mob_values _).2.2.1, b2, Equiv.Perm.sign_swap hs.2.2.2.2.2]

/-- P. 26: the stabiliser of `P` has order 6. -/
@[montpellier "145, 26"]
theorem card_stab_P : Nat.card {g // act g P = P} = 6 := by
  rw [Nat.card_congr (Equiv.subtypeEquivRight stab_P), Nat.card_eq_fintype_card]
  decide

/-- P. 27: the point `0' = 2`. -/
@[montpellier "145, 27"]
noncomputable def zero' : U := ⟨2, by norm_num, by norm_num⟩

/-- P. 27: the point `1' = -1`. -/
@[montpellier "145, 27"]
noncomputable def one' : U := ⟨-1, by norm_num, by norm_num⟩

/-- P. 27: the point `∞' = 1/2`. -/
@[montpellier "145, 27"]
noncomputable def inf' : U := ⟨1 / 2, by norm_num, by norm_num⟩

theorem point_values : (f0 zero' = zero' ∧ f1 zero' = inf' ∧ fInf zero' = one') ∧
    (f0 one' = inf' ∧ f1 one' = one' ∧ fInf one' = zero') ∧
      f0 inf' = one' ∧ f1 inf' = zero' ∧ fInf inf' = inf' := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> apply Subtype.ext <;>
    norm_num [f0, f1, fInf, zero', one', inf']

theorem rho_values' : mob (finRotate 3) zero' = one' ∧ mob (finRotate 3) one' = inf' ∧
    mob (finRotate 3) inf' = zero' := by
  refine ⟨?_, ?_, ?_⟩ <;> refine Subtype.ext ((mob_values _).2.2.2.trans ?_) <;>
    norm_num [zero', one', inf']

theorem point_ne : zero' ≠ one' ∧ one' ≠ inf' ∧ inf' ≠ zero' := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> have h1 := congrArg Subtype.val h <;>
    norm_num [zero', one', inf'] at h1

theorem act_point {z : U} (hz : fTau z = z) (g : Equiv.Perm (Fin 3) × ℤˣ) :
    act g z = mob g.1 z := by
  obtain ⟨x, e⟩ := g
  obtain rfl | rfl := Int.units_eq_one_or e
  · exact (act_apply x z).1
  · rw [(act_apply x z).2, hz]

theorem point_real : fTau zero' = zero' ∧ fTau one' = one' ∧ fTau inf' = inf' := by
  refine ⟨?_, ?_, ?_⟩ <;> apply Subtype.ext <;> simp [fTau, zero', one', inf']

/-- P. 26: the stabiliser of `2 = 0'` is the group generated by `σ₀` and `τ`, that is to say
`{1, σ₀, τ, σ₀τ}`. -/
@[montpellier "145, 26"]
theorem stab_two (g : Equiv.Perm (Fin 3) × ℤˣ) :
    act g zero' = zero' ↔ g.1 = 1 ∨ g.1 = Equiv.swap 1 2 := by
  rw [act_point point_real.1]
  obtain ⟨n1, n2, n3⟩ := point_ne
  obtain ⟨r0, r1, r2⟩ := rho_values'
  obtain ⟨⟨a, b, c⟩, -⟩ := point_values
  obtain ⟨m0, m1, m2, -⟩ := mob_values zero'
  obtain h | h | h | h | h | h := perm_cases' g.1 <;> rw [h]
  · simp
  · simpa [r0, n1.symm] using (by decide : finRotate 3 ≠ 1 ∧ finRotate 3 ≠ Equiv.swap 1 2)
  · simpa [r0, r1, n3] using (by decide :
      finRotate 3 * finRotate 3 ≠ 1 ∧ finRotate 3 * finRotate 3 ≠ Equiv.swap 1 2)
  · simp [m0, a]
  · simpa [m1, b, n3] using
      (by decide : Equiv.swap (0 : Fin 3) 2 ≠ 1 ∧ Equiv.swap (0 : Fin 3) 2 ≠ Equiv.swap 1 2)
  · simpa [m2, c, n1.symm] using
      (by decide : Equiv.swap (0 : Fin 3) 1 ≠ 1 ∧ Equiv.swap (0 : Fin 3) 1 ≠ Equiv.swap 1 2)

/-- P. 27: the stabiliser of `-1 = 1'` is `{1, σ₁, τ, σ₁τ}`. -/
@[montpellier "145, 27"]
theorem stab_neg_one (g : Equiv.Perm (Fin 3) × ℤˣ) :
    act g one' = one' ↔ g.1 = 1 ∨ g.1 = Equiv.swap 0 2 := by
  rw [act_point point_real.2.1]
  obtain ⟨n1, n2, n3⟩ := point_ne
  obtain ⟨r0, r1, r2⟩ := rho_values'
  obtain ⟨-, ⟨a, b, c⟩, -⟩ := point_values
  obtain ⟨m0, m1, m2, -⟩ := mob_values one'
  obtain h | h | h | h | h | h := perm_cases' g.1 <;> rw [h]
  · simp
  · simpa [r1, n2.symm] using (by decide : finRotate 3 ≠ 1 ∧ finRotate 3 ≠ Equiv.swap 0 2)
  · simpa [r1, r2, n1] using (by decide :
      finRotate 3 * finRotate 3 ≠ 1 ∧ finRotate 3 * finRotate 3 ≠ Equiv.swap 0 2)
  · simpa [m0, a, n2.symm] using
      (by decide : Equiv.swap (1 : Fin 3) 2 ≠ 1 ∧ Equiv.swap (1 : Fin 3) 2 ≠ Equiv.swap 0 2)
  · simp [m1, b]
  · simpa [m2, c, n1] using
      (by decide : Equiv.swap (0 : Fin 3) 1 ≠ 1 ∧ Equiv.swap (0 : Fin 3) 1 ≠ Equiv.swap 0 2)

/-- P. 27: the stabiliser of `1/2 = ∞'` is `{1, σ_∞, τ, σ_∞τ}`. -/
@[montpellier "145, 27"]
theorem stab_half (g : Equiv.Perm (Fin 3) × ℤˣ) :
    act g inf' = inf' ↔ g.1 = 1 ∨ g.1 = Equiv.swap 0 1 := by
  rw [act_point point_real.2.2]
  obtain ⟨n1, n2, n3⟩ := point_ne
  obtain ⟨r0, r1, r2⟩ := rho_values'
  obtain ⟨-, -, a, b, c⟩ := point_values
  obtain ⟨m0, m1, m2, -⟩ := mob_values inf'
  obtain h | h | h | h | h | h := perm_cases' g.1 <;> rw [h]
  · simp
  · simpa [r2, n3.symm] using (by decide : finRotate 3 ≠ 1 ∧ finRotate 3 ≠ Equiv.swap 0 1)
  · simpa [r2, r0, n2] using (by decide :
      finRotate 3 * finRotate 3 ≠ 1 ∧ finRotate 3 * finRotate 3 ≠ Equiv.swap 0 1)
  · simpa [m0, a, n2] using
      (by decide : Equiv.swap (1 : Fin 3) 2 ≠ 1 ∧ Equiv.swap (1 : Fin 3) 2 ≠ Equiv.swap 0 1)
  · simpa [m1, b, n3.symm] using
      (by decide : Equiv.swap (0 : Fin 3) 2 ≠ 1 ∧ Equiv.swap (0 : Fin 3) 2 ≠ Equiv.swap 0 1)
  · simp [m2, c]

/-! ### The fixed points of `τ` and of `τσ₁` -/

/-- The set `U^τ`, in `ℂ`. -/
def realLocus : Set ℂ := {z | (z ≠ 0 ∧ z ≠ 1) ∧ star z = z}

theorem mem_realLocus_iff (z : U) : (z : ℂ) ∈ realLocus ↔ act (1, -1) z = z := by
  rw [(act_apply 1 z).2, map_one, Subtype.ext_iff]
  exact and_iff_right z.property

theorem realLocus_eq : realLocus = (fun x : ℝ => (x : ℂ)) '' {x | x ≠ 0 ∧ x ≠ 1} := by
  ext z
  constructor
  · rintro ⟨h, hz⟩
    obtain ⟨x, rfl⟩ := Complex.conj_eq_iff_real.1 hz
    exact ⟨x, ⟨fun h0 => h.1 (by rw [h0, ofReal_zero]), fun h1 => h.2 (by rw [h1, ofReal_one])⟩,
      rfl⟩
  · rintro ⟨x, ⟨h0, h1⟩, rfl⟩
    exact ⟨⟨ofReal_ne_zero.2 h0, ofReal_ne_one.2 h1⟩, conj_ofReal x⟩

theorem component_eq {I : Set ℝ} (hI : I.OrdConnected) (h01 : I ⊆ {x | x ≠ 0 ∧ x ≠ 1}) {a : ℝ}
    (ha : a ∈ I) (hout : ∀ x, x ≠ 0 → x ≠ 1 → x ∉ I → (0 : ℝ) ∈ Set.uIcc a x ∨ 1 ∈ Set.uIcc a x) :
    connectedComponentIn realLocus (a : ℂ) = (fun x : ℝ => (x : ℂ)) '' I := by
  refine Set.Subset.antisymm (fun z hz => ?_) ?_
  · obtain ⟨x, ⟨h0, h1⟩, rfl⟩ := realLocus_eq ▸ connectedComponentIn_subset _ _ hz
    by_contra hx
    have hx : x ∉ I := fun h => hx ⟨x, h, rfl⟩
    have hF : (a : ℂ) ∈ realLocus := realLocus_eq ▸ ⟨a, h01 ha, rfl⟩
    have hc : (Complex.re '' connectedComponentIn realLocus (a : ℂ)).OrdConnected :=
      (isPreconnected_connectedComponentIn.image _ continuous_re.continuousOn).ordConnected
    have hs := hc.uIcc_subset ⟨_, mem_connectedComponentIn hF, ofReal_re a⟩ ⟨_, hz, ofReal_re x⟩
    have key (t : ℝ) (ht : t ∈ Complex.re '' connectedComponentIn realLocus (a : ℂ)) :
        t ≠ 0 ∧ t ≠ 1 := by
      obtain ⟨w, hw, rfl⟩ := ht
      obtain ⟨y, hy, rfl⟩ := realLocus_eq ▸ connectedComponentIn_subset _ _ hw
      exact hy
    obtain h | h := hout x h0 h1 hx
    · exact (key 0 (hs h)).1 rfl
    · exact (key 1 (hs h)).2 rfl
  · refine IsPreconnected.subset_connectedComponentIn
      (hI.isPreconnected.image _ continuous_ofReal.continuousOn) ⟨a, ha, rfl⟩ ?_
    rw [realLocus_eq]
    exact Set.image_mono h01

/-- P. 27: the connected components of `U^τ` are the three arcs with ends in `0, 1, ∞`; they are the
components of `2`, `-1` and `1/2`. -/
@[montpellier "145, 27"]
theorem connectedComponentIn_real :
    connectedComponentIn realLocus (zero' : ℂ) = (fun x : ℝ => (x : ℂ)) '' Set.Ioi 1 ∧
    connectedComponentIn realLocus (one' : ℂ) = (fun x : ℝ => (x : ℂ)) '' Set.Iio 0 ∧
    connectedComponentIn realLocus (inf' : ℂ) = (fun x : ℝ => (x : ℂ)) '' Set.Ioo 0 1 ∧
    realLocus = (fun x : ℝ => (x : ℂ)) '' Set.Ioi 1 ∪ (fun x : ℝ => (x : ℂ)) '' Set.Iio 0 ∪
      (fun x : ℝ => (x : ℂ)) '' Set.Ioo 0 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h : (zero' : ℂ) = ((2 : ℝ) : ℂ) := by simp [zero']
    rw [h]
    refine component_eq Set.ordConnected_Ioi (fun x hx => ?_) (by norm_num) fun x h0 h1 hx => ?_
    · exact ⟨(zero_lt_one.trans hx).ne', (Set.mem_Ioi.1 hx).ne'⟩
    · exact .inr (Set.mem_uIcc.2 (.inr ⟨not_lt.1 hx, by norm_num⟩))
  · have h : (one' : ℂ) = ((-1 : ℝ) : ℂ) := by simp [one']
    rw [h]
    refine component_eq Set.ordConnected_Iio (fun x hx => ?_) (by norm_num) fun x h0 h1 hx => ?_
    · exact ⟨(Set.mem_Iio.1 hx).ne, (Set.mem_Iio.1 hx |>.trans zero_lt_one).ne⟩
    · exact .inl (Set.mem_uIcc.2 (.inl ⟨by norm_num, not_lt.1 hx⟩))
  · have h : (inf' : ℂ) = ((1 / 2 : ℝ) : ℂ) := by simp [inf']
    rw [h]
    refine component_eq Set.ordConnected_Ioo (fun x hx => ⟨hx.1.ne', hx.2.ne⟩)
      ⟨by norm_num, by norm_num⟩ fun x h0 h1 hx => ?_
    obtain hl | hl := lt_or_ge x 0
    · exact .inl (Set.mem_uIcc.2 (.inr ⟨hl.le, by norm_num⟩))
    · refine .inr (Set.mem_uIcc.2 (.inl ⟨by norm_num, ?_⟩))
      by_contra h2
      exact hx ⟨lt_of_le_of_ne hl h0.symm, not_le.1 h2⟩
  · rw [realLocus_eq, ← Set.image_union, ← Set.image_union]
    congr 1
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Ioi, Set.mem_Iio, Set.mem_Ioo]
    constructor
    · rintro ⟨h0, h1⟩
      obtain h | h := lt_or_gt_of_ne h0
      · exact .inl (.inr h)
      · obtain h' | h' := lt_or_gt_of_ne h1
        · exact .inr ⟨h, h'⟩
        · exact .inl (.inl h')
    · rintro ((h | h) | h)
      · exact ⟨by linarith, h.ne'⟩
      · exact ⟨h.ne, by linarith⟩
      · exact ⟨h.1.ne', h.2.ne⟩

/-- P. 28: the fixed points of `τσ₁` are the `z ∈ U` with `|z| = 1`; `τσ₁` sends `2` to `1/2`. -/
@[montpellier "145, 28"]
theorem tau_sigma_one_fixed (z : U) :
    (act (Equiv.swap 0 2, -1) z = z ↔ ‖(z : ℂ)‖ = 1) ∧
      act (Equiv.swap 0 2, -1) zero' = inf' := by
  constructor
  · rw [(act_apply _ z).2, (mob_values _).2.1, Subtype.ext_iff]
    change 1 / star (z : ℂ) = z ↔ _
    rw [div_eq_iff (star_ne_zero.2 z.property.1), eq_comm]
    change (z : ℂ) * (starRingEnd ℂ) z = 1 ↔ _
    rw [mul_conj, normSq_eq_norm_sq, ofReal_eq_one]
    exact pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero
  · rw [(act_apply _ _).2, (mob_values _).2.1, point_real.1, point_values.1.2.1]

/-- P. 28: the fixed points of `τσ₁`, the unit circle without `1`, form a connected set which
contains `P` and `P̄`. -/
@[montpellier "145, 28"]
theorem isConnected_circle : IsConnected {z : ℂ | ‖z‖ = 1 ∧ z ≠ 1} ∧
    pt ∈ {z : ℂ | ‖z‖ = 1 ∧ z ≠ 1} ∧ star pt ∈ {z : ℂ | ‖z‖ = 1 ∧ z ≠ 1} := by
  have hn : ‖pt‖ = 1 := by
    have h := (tau_sigma_one_fixed P).1.1 ((stab_P _).2
      (Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 2)).symm)
    exact h
  refine ⟨?_, ⟨hn, pt_ne.2⟩, ⟨by rw [norm_star, hn], (fTau P).property.2⟩⟩
  have he : {z : ℂ | ‖z‖ = 1 ∧ z ≠ 1} =
      (fun t : ℝ => Complex.exp (t * I)) '' Set.Ioo 0 (2 * Real.pi) := by
    ext z
    constructor
    · rintro ⟨h, h1⟩
      have hz : Complex.exp (z.arg * I) = z := by
        have h2 := Complex.norm_mul_exp_arg_mul_I z
        rwa [h, ofReal_one, one_mul] at h2
      have ha : z.arg ≠ 0 := by
        intro h0
        rw [h0, ofReal_zero, zero_mul, Complex.exp_zero] at hz
        exact h1 hz.symm
      obtain hl | hl := lt_or_gt_of_ne ha
      · refine ⟨z.arg + 2 * Real.pi, ⟨?_, by linarith⟩, ?_⟩
        · have := Complex.neg_pi_lt_arg z
          have := Real.pi_pos
          linarith
        · change Complex.exp (((z.arg + 2 * Real.pi : ℝ) : ℂ) * I) = z
          rw [ofReal_add, add_mul, Complex.exp_add, hz]
          push_cast
          rw [Complex.exp_two_pi_mul_I, mul_one]
      · refine ⟨z.arg, ⟨hl, ?_⟩, hz⟩
        have := Complex.arg_le_pi z
        have := Real.pi_pos
        linarith
    · rintro ⟨t, ht, rfl⟩
      refine ⟨Complex.norm_exp_ofReal_mul_I t, fun h => ?_⟩
      obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h
      have h2 : (t : ℂ) = ((n * (2 * Real.pi) : ℝ) : ℂ) := by
        apply mul_right_cancel₀ I_ne_zero
        rw [hn]
        push_cast
        ring
      have h3 : t = n * (2 * Real.pi) := ofReal_injective h2
      have hp := Real.two_pi_pos
      have h4 : (0 : ℝ) < n := by
        by_contra hc
        have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hc) hp.le
        have := ht.1
        linarith
      have h5 : (n : ℝ) < 1 := by
        by_contra hc
        have := mul_le_mul_of_nonneg_right (not_lt.1 hc) hp.le
        have := ht.2
        linarith
      have h6 : 0 < n := by exact_mod_cast h4
      have h7 : n < 1 := by exact_mod_cast h5
      omega
  rw [he]
  refine (isConnected_Ioo (by linarith [Real.pi_pos])).image _ (Continuous.continuousOn ?_)
  exact Complex.continuous_exp.comp (continuous_ofReal.mul continuous_const)

end Grothendieck.Folder145.Fixed
