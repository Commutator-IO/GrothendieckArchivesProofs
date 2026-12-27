/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.LinearAlgebra.Folder140_3Borel
public import Grothendieck.LinearAlgebra.Folder140_3LoopParam
public import Grothendieck.NumberTheory.Folder140_3Norms
import Grothendieck.Attr

/-!
# Folder 140-3, pages 265–286: the equations `[α, ρ] = ξ` and `[α, ρ] = [β, σ] ε₁(μ − 1)`

Here `ρ = (0 1; −1 1)`, `σ = (0 −1; 1 0)`, `[α, ρ] = αρα⁻¹ρ⁻¹`, `ξ = (A B; C D)`, `η = (R S; T U)`.

* Page 265, Proposition. `solution_rho`, `solution_sigma`: over a commutative ring, if `det ξ = 1`,
  `C + D − B = 1`, (16), and `D` is invertible, the equation `[α, ρ] = ξ` has solutions, and it has
  one of determinant `e` if and only if `eD = c² + cd + d²` for some `c`, `d`; the same for `[β, σ]
  = η`, (29), with `eU = t² + u²`. Hence 2) and 3) of the page over `ℤ` (`rho_int`, `sigma_int`)
  and over `ℤ_ℓ` (`rho_padic`, `rho_three`, `sigma_padic`, `sigma_two`): there is a solution of
  determinant `±1`, and one of determinant `1` if and only if `D ≡ 1 (3)`, resp. `U ≡ 1 (4)`, a
  condition only for `ℓ = 3`, resp. `ℓ = 2`.
* Pages 269–272, Proposition. `proposition_p269`: for any `ρ`, `σ` with `ε₁ = −λ₀ρσ⁻¹`, (40 bis),
  and `c = λ₀ Tr ρ + Tr σ` invertible, (42), the solutions `(ξ, η, μ)` of (33)–(35) correspond to
  the `ξ` with (45), `P(ξ) = Tr ξ(λ₀ρ + σ)` invertible, (50), and `μ = c/P(ξ)`, which is
  invertible; `proposition_p271`: the same in terms of `η`.
* Pages 283–286. `solEquiv`: (79), the solutions are parametrised by `B'₀`, from
  `Folder140_3LoopParam`; `solGroup`, `sol_mul`: the group structure of the Scholie and its law
  (81); `trace_eq_inv`: (80); `T_inter_B0`: (90); `theoreme_p285`: (87), (89).

In the last group `ρ` and `σ` are in the normal form of `Folder140_3LoopParam`, that of the margin
of page 281. The second equation of (16) says `Tr ξρ = Tr ρ`. The page writes it `B + D − C = 1`;
with its own value of `ξρ`, whose diagonal is `−B`, `C + D`, it is `C + D − B = 1`, the form used
here.

Not formalised: part 1) of the page 265 beyond the case `D` invertible (over a field it is
`Folder140_3.corollaire2`); the case of `ℤ̂`, which is the product of the `ℤ_ℓ`; the schemes, that
of the solutions being smooth of relative dimension `2` (page 272), and the forms of `GL(2)`.

The pages were located through the transcription of KokunoYumeto/grothendieck-longue-marche
(edition 18, AI-produced, checked by no person) and read on the Montpellier facsimile; page numbers
are ours (the archivists').

## References

* A. Grothendieck, cote 140-3, pp. 265–286; `docs/review/folder-140-inventory.md`
-/

@[expose] public section

namespace Grothendieck.Folder140_3.LoopEquations

open Matrix
open scoped commutatorElement

variable {R : Type*} [CommRing R]

section Prop265

/-- An element of the commutant of `ρ`: `d + cρ = (d c; −c c+d)`. -/
noncomputable def tRho (c d : R) (h : IsUnit (c ^ 2 + c * d + d ^ 2)) : GL (Fin 2) R :=
  GeneralLinearGroup.mk'' !![d, c; -c, c + d] (by
    rw [Matrix.det_fin_two_of]
    convert h using 1
    ring)

/-- An element of the commutant of `σ`: `u + tσ = (u −t; t u)`. -/
noncomputable def tSig (t u : R) (h : IsUnit (t ^ 2 + u ^ 2)) : GL (Fin 2) R :=
  GeneralLinearGroup.mk'' !![u, -t; t, u] (by
    rw [Matrix.det_fin_two_of]
    convert h using 1
    ring)

lemma commute_rho_iff (a : GL (Fin 2) R) :
    a * rhoG = rhoG * a ↔ a.val = !![a.val 1 1 + a.val 1 0, -a.val 1 0; a.val 1 0, a.val 1 1] := by
  constructor
  · intro h
    have h' : a.val * rhoG.val = rhoG.val * a.val := congrArg Units.val h
    have h0 := congrFun (congrFun h' 0) 0
    have h1 := congrFun (congrFun h' 0) 1
    simp only [rhoG_val, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0 h1
    ext i j
    fin_cases i <;> fin_cases j <;> simp
    · linear_combination h1 + h0
    · linear_combination -h0
  · intro h
    refine Units.ext ?_
    rw [Units.val_mul, Units.val_mul, rhoG_val, h]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

lemma commute_sig_iff (a : GL (Fin 2) R) :
    a * sigG = sigG * a ↔ a.val = !![a.val 1 1, -a.val 1 0; a.val 1 0, a.val 1 1] := by
  constructor
  · intro h
    have h' : a.val * sigG.val = sigG.val * a.val := congrArg Units.val h
    have h0 := congrFun (congrFun h' 0) 0
    have h1 := congrFun (congrFun h' 0) 1
    simp only [sigG_val, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0 h1
    ext i j
    fin_cases i <;> fin_cases j <;> simp
    · linear_combination -h1
    · linear_combination h0
  · intro h
    refine Units.ext ?_
    rw [Units.val_mul, Units.val_mul, sigG_val, h]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- `ξ = [u, ρ]` for `u = (1/D B/D; 0 1)`. -/
lemma comm_borel_rho {x : GL (Fin 2) R} (hx : x.val.det = 1)
    (h16 : x.val 1 0 + x.val 1 1 - x.val 0 1 = 1) {D : Rˣ} (hD : x.val 1 1 = D) :
    ⁅borel D⁻¹ ((D⁻¹ : Rˣ) * x.val 0 1), rhoG⁆ = x := by
  rw [Matrix.det_fin_two, hD] at hx
  rw [hD] at h16
  have hi : (D : R) * ((D⁻¹ : Rˣ) : R) = 1 := D.mul_inv
  have hA : x.val 0 0 = ((D⁻¹ : Rˣ) : R) * (1 + x.val 0 1 * x.val 1 0) := by
    linear_combination ((D⁻¹ : Rˣ) : R) * hx - x.val 0 0 * hi
  rw [commutatorElement_def]
  refine Units.ext ?_
  rw [Units.val_mul, Units.val_mul, Units.val_mul, borel_val, borel_inv_val, rhoG_val,
    rhoG_inv_val, inv_inv]
  generalize ((D⁻¹ : Rˣ) : R) = E at *
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hA, hD]
  · linear_combination (-(E * x.val 0 1)) * h16 + (E * x.val 0 1 ^ 2) * hi
  · linear_combination x.val 0 1 * hi
  · linear_combination x.val 0 1 * hi - h16

/-- `η = [u, σ]` for `u = (1/U S/U; 0 1)`. -/
lemma comm_borel_sig {y : GL (Fin 2) R} (hy : y.val.det = 1) (h29 : y.val 0 1 = y.val 1 0) {U : Rˣ}
    (hU : y.val 1 1 = U) : ⁅borel U⁻¹ ((U⁻¹ : Rˣ) * y.val 0 1), sigG⁆ = y := by
  rw [Matrix.det_fin_two, hU] at hy
  have hi : (U : R) * ((U⁻¹ : Rˣ) : R) = 1 := U.mul_inv
  have hA : y.val 0 0 = ((U⁻¹ : Rˣ) : R) * (1 + y.val 0 1 * y.val 1 0) := by
    linear_combination ((U⁻¹ : Rˣ) : R) * hy - y.val 0 0 * hi
  rw [commutatorElement_def]
  refine Units.ext ?_
  rw [Units.val_mul, Units.val_mul, Units.val_mul, borel_val, borel_inv_val, sigG_val,
    sigG_inv_val, inv_inv]
  generalize ((U⁻¹ : Rˣ) : R) = E at *
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hA, hU, ← h29]
  · linear_combination (E * y.val 0 1 ^ 2) * hi
  · linear_combination y.val 0 1 * hi
  · linear_combination y.val 0 1 * hi

lemma comm_eq_iff {G : Type*} [Group G] (a u r : G) : ⁅a, r⁆ = ⁅u, r⁆ ↔ Commute (u⁻¹ * a) r := by
  rw [commutatorElement_def, commutatorElement_def, mul_left_inj, mul_inv_eq_iff_eq_mul,
    commute_iff_eq]
  constructor
  · intro h
    rw [mul_assoc, h]
    group
  · intro h
    have h1 := congrArg (fun z => u * z) h
    simp only [mul_assoc, mul_inv_cancel_left] at h1
    rw [h1]
    group

/-- **Page 265, Proposition**, for `ρ`: under (16), if `D` is invertible, `[α, ρ] = ξ` has a
solution of determinant `e` if and only if `eD` is of the form `c² + cd + d²`. With `e = D⁻¹` there
is always one. -/
@[montpellier "140-3, 265", montpellier "140-3, 266"]
theorem solution_rho {x : GL (Fin 2) R} (hx : x.val.det = 1)
    (h16 : x.val 1 0 + x.val 1 1 - x.val 0 1 = 1) (hD : IsUnit (x.val 1 1)) (e : Rˣ) :
    (∃ a : GL (Fin 2) R, ⁅a, rhoG⁆ = x ∧ a.val.det = e) ↔
      ∃ c d : R, c ^ 2 + c * d + d ^ 2 = e * x.val 1 1 := by
  obtain ⟨D, hD⟩ := hD
  have hu := comm_borel_rho hx h16 hD.symm
  set u := borel D⁻¹ ((D⁻¹ : Rˣ) * x.val 0 1) with hu0
  have hdet : u.val.det = ((D⁻¹ : Rˣ) : R) := borel_det _ _
  constructor
  · rintro ⟨a, ha, hda⟩
    rw [← hu, comm_eq_iff, commute_iff_eq, commute_rho_iff] at ha
    have h1 := congrArg Matrix.det ha
    rw [Matrix.det_fin_two_of] at h1
    have h2 : (u * (u⁻¹ * a)).val.det = e := by rw [mul_inv_cancel_left, hda]
    rw [Units.val_mul, Matrix.det_mul, hdet, h1] at h2
    refine ⟨(u⁻¹ * a).val 1 0, (u⁻¹ * a).val 1 1, ?_⟩
    rw [← hD]
    have hi : (D : R) * ((D⁻¹ : Rˣ) : R) = 1 := D.mul_inv
    linear_combination (D : R) * h2 -
      ((u⁻¹ * a).val 1 0 ^ 2 + (u⁻¹ * a).val 1 0 * (u⁻¹ * a).val 1 1 +
        (u⁻¹ * a).val 1 1 ^ 2) * hi
  · rintro ⟨c, d, h⟩
    have hun : IsUnit (c ^ 2 + c * d + d ^ 2) := by
      rw [h, ← hD]
      exact (e * D).isUnit
    refine ⟨u * tRho c d hun, ?_, ?_⟩
    · rw [← hu, comm_eq_iff, inv_mul_cancel_left, commute_iff_eq, commute_rho_iff]
      change !![d, c; -c, c + d] = !![c + d + -c, - -c; -c, c + d]
      rw [neg_neg, add_neg_cancel_comm]
    · rw [Units.val_mul, Matrix.det_mul, hdet]
      change _ * (!![d, c; -c, c + d]).det = _
      rw [Matrix.det_fin_two_of]
      have hi : (D : R) * ((D⁻¹ : Rˣ) : R) = 1 := D.mul_inv
      rw [← hD] at h
      linear_combination ((D⁻¹ : Rˣ) : R) * h + (e : R) * hi

/-- **Page 265, Proposition**, for `σ`: under (29), if `U` is invertible, `[β, σ] = η` has a
solution of determinant `e` if and only if `eU` is of the form `t² + u²`. -/
@[montpellier "140-3, 265", montpellier "140-3, 266"]
theorem solution_sigma {y : GL (Fin 2) R} (hy : y.val.det = 1) (h29 : y.val 0 1 = y.val 1 0)
    (hU : IsUnit (y.val 1 1)) (e : Rˣ) :
    (∃ b : GL (Fin 2) R, ⁅b, sigG⁆ = y ∧ b.val.det = e) ↔
      ∃ t u : R, t ^ 2 + u ^ 2 = e * y.val 1 1 := by
  obtain ⟨D, hD⟩ := hU
  have hu := comm_borel_sig hy h29 hD.symm
  set u := borel D⁻¹ ((D⁻¹ : Rˣ) * y.val 0 1) with hu0
  have hdet : u.val.det = ((D⁻¹ : Rˣ) : R) := borel_det _ _
  constructor
  · rintro ⟨a, ha, hda⟩
    rw [← hu, comm_eq_iff, commute_iff_eq, commute_sig_iff] at ha
    have h1 := congrArg Matrix.det ha
    rw [Matrix.det_fin_two_of] at h1
    have h2 : (u * (u⁻¹ * a)).val.det = e := by rw [mul_inv_cancel_left, hda]
    rw [Units.val_mul, Matrix.det_mul, hdet, h1] at h2
    refine ⟨(u⁻¹ * a).val 1 0, (u⁻¹ * a).val 1 1, ?_⟩
    rw [← hD]
    have hi : (D : R) * ((D⁻¹ : Rˣ) : R) = 1 := D.mul_inv
    linear_combination (D : R) * h2 -
      ((u⁻¹ * a).val 1 0 ^ 2 + (u⁻¹ * a).val 1 1 ^ 2) * hi
  · rintro ⟨t, v, h⟩
    have hun : IsUnit (t ^ 2 + v ^ 2) := by
      rw [h, ← hD]
      exact (e * D).isUnit
    refine ⟨u * tSig t v hun, ?_, ?_⟩
    · rw [← hu, comm_eq_iff, inv_mul_cancel_left, commute_iff_eq, commute_sig_iff]
      rfl
    · rw [Units.val_mul, Matrix.det_mul, hdet]
      change _ * (!![v, -t; t, v]).det = _
      rw [Matrix.det_fin_two_of]
      have hi : (D : R) * ((D⁻¹ : Rˣ) : R) = 1 := D.mul_inv
      rw [← hD] at h
      linear_combination ((D⁻¹ : Rˣ) : R) * h + (e : R) * hi

/-- Page 265, 2) and 3), over `ℤ`: `D = ±1`, there is a solution of determinant `D`, and one in
`SL(2, ℤ)` if and only if `D ≡ 1 (3)`. -/
@[montpellier "140-3, 266"]
theorem rho_int {x : GL (Fin 2) ℤ} (hx : x.val.det = 1)
    (h16 : x.val 1 0 + x.val 1 1 - x.val 0 1 = 1) (hD : IsUnit (x.val 1 1)) :
    (∃ a : GL (Fin 2) ℤ, ⁅a, rhoG⁆ = x ∧ a.val.det = x.val 1 1) ∧
      ((∃ a : GL (Fin 2) ℤ, ⁅a, rhoG⁆ = x ∧ a.val.det = 1) ↔ x.val 1 1 ≡ 1 [ZMOD 3]) := by
  have h1 := solution_rho hx h16 hD
  constructor
  · obtain ⟨D, hD⟩ := hD
    obtain ⟨a, ha, hd⟩ := (h1 D).2 ⟨1, 0, by
      rw [← hD, ← Units.val_mul, Int.units_mul_self]
      rfl⟩
    exact ⟨a, ha, hd.trans hD⟩
  · refine (h1 1).trans ⟨?_, fun h => ?_⟩
    · rintro ⟨c, d, h⟩
      rw [Units.val_one, one_mul] at h
      rcases Int.isUnit_iff.1 hD with h2 | h2
      · rw [h2]
      · exfalso
        nlinarith [sq_nonneg (c + d), sq_nonneg c, sq_nonneg d]
    · rcases Int.isUnit_iff.1 hD with h2 | h2
      · exact ⟨1, 0, by rw [h2]; rfl⟩
      · rw [h2] at h
        exact absurd h (by decide)

/-- Page 265, 2) and 3), over `ℤ`, for `σ`: the condition is `U ≡ 1 (4)`. -/
@[montpellier "140-3, 266"]
theorem sigma_int {y : GL (Fin 2) ℤ} (hy : y.val.det = 1) (h29 : y.val 0 1 = y.val 1 0)
    (hU : IsUnit (y.val 1 1)) :
    (∃ b : GL (Fin 2) ℤ, ⁅b, sigG⁆ = y ∧ b.val.det = y.val 1 1) ∧
      ((∃ b : GL (Fin 2) ℤ, ⁅b, sigG⁆ = y ∧ b.val.det = 1) ↔ y.val 1 1 ≡ 1 [ZMOD 4]) := by
  have h1 := solution_sigma hy h29 hU
  constructor
  · obtain ⟨D, hD⟩ := hU
    obtain ⟨a, ha, hd⟩ := (h1 D).2 ⟨1, 0, by
      rw [← hD, ← Units.val_mul, Int.units_mul_self]
      rfl⟩
    exact ⟨a, ha, hd.trans hD⟩
  · refine (h1 1).trans ⟨?_, fun h => ?_⟩
    · rintro ⟨c, d, h⟩
      rw [Units.val_one, one_mul] at h
      rcases Int.isUnit_iff.1 hU with h2 | h2
      · rw [h2]
      · exfalso
        nlinarith [sq_nonneg c, sq_nonneg d]
    · rcases Int.isUnit_iff.1 hU with h2 | h2
      · exact ⟨1, 0, by rw [h2]; rfl⟩
      · rw [h2] at h
        exact absurd h (by decide)

lemma sq_padic {ℓ : ℕ} [Fact ℓ.Prime] {b a : ℤ_[ℓ]} (h : ‖a ^ 2 - b‖ < ‖2 * a‖ ^ 2) :
    ∃ z : ℤ_[ℓ], z ^ 2 = b := by
  open Polynomial in
  obtain ⟨z, hz, -⟩ := hensels_lemma (F := (X ^ 2 - C b : ℤ_[ℓ][X])) (a := a) (by
    simpa [one_add_one_eq_two] using h)
  exact ⟨z, by simpa [sub_eq_zero] using hz⟩

/-- Every unit of `ℤ_ℓ` is a sum of two squares if `ℓ ≠ 2`. -/
lemma sum_sq_padic {ℓ : ℕ} [Fact ℓ.Prime] (h2 : ℓ ≠ 2) {b : ℤ_[ℓ]} (hb : IsUnit b) :
    ∃ t u : ℤ_[ℓ], t ^ 2 + u ^ 2 = b := by
  have h2' : (2 : ZMod ℓ) ≠ 0 := by
    intro h
    have h3 : ((2 : ℕ) : ZMod ℓ) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h3
    exact h2 ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 h3)
  have hb0 : PadicInt.toZMod b ≠ 0 := fun h => by
    rw [toZMod_eq_zero_iff, PadicInt.isUnit_iff.1 hb] at h
    exact lt_irrefl _ h
  have key : ∀ t u : ZMod ℓ, t ≠ 0 → t ^ 2 + u ^ 2 = PadicInt.toZMod b →
      ∃ t u : ℤ_[ℓ], t ^ 2 + u ^ 2 = b := by
    intro t u ht h
    have ha : PadicInt.toZMod (t.val : ℤ_[ℓ]) = t := by simp
    have hd : PadicInt.toZMod (u.val : ℤ_[ℓ]) = u := by simp
    obtain ⟨z, hz⟩ := sq_padic (b := b - (u.val : ℤ_[ℓ]) ^ 2) (a := (t.val : ℤ_[ℓ])) (by
      rw [norm_eq_one_of_toZMod_ne_zero (x := 2 * (t.val : ℤ_[ℓ])) (by
        rw [map_mul, ha, map_ofNat]
        exact mul_ne_zero h2' ht), one_pow, ← toZMod_eq_zero_iff, map_sub, map_sub, map_pow,
        map_pow, ha, hd, ← h]
      ring)
    exact ⟨z, (u.val : ℤ_[ℓ]), by rw [hz, sub_add_cancel]⟩
  obtain ⟨t, u, h⟩ := ZMod.sq_add_sq ℓ (PadicInt.toZMod b)
  by_cases ht : t = 0
  · obtain ⟨t', u', h'⟩ := key u t (fun hu => hb0 (by rw [← h, ht, hu]; ring))
      (by rw [add_comm, h])
    exact ⟨t', u', h'⟩
  · exact key t u ht h

/-- A `2`-adic integer is a sum of two squares if it is `1` modulo `4`. -/
lemma sum_sq_two {b : ℤ_[2]} (hb : PadicInt.toZModPow 2 b = 1) :
    ∃ t u : ℤ_[2], t ^ 2 + u ^ 2 = b := by
  have h1 : PadicInt.toZModPow 3 b = 1 ∨ PadicInt.toZModPow 3 b = 5 := by
    have h2 := PadicInt.cast_toZModPow 2 3 (by decide) b
    rw [hb] at h2
    revert h2
    generalize PadicInt.toZModPow 3 b = c
    revert c
    decide
  have key : ∀ c : ℤ_[2], PadicInt.toZModPow 3 c = 1 → ∃ z : ℤ_[2], z ^ 2 = c := by
    intro c hc
    refine sq_padic (a := 1) ?_
    have h3 : (1 : ℤ_[2]) ^ 2 - c ∈ RingHom.ker (PadicInt.toZModPow (p := 2) 3) := by
      rw [RingHom.mem_ker, map_sub, map_pow, map_one, hc, one_pow, sub_self]
    rw [PadicInt.ker_toZModPow, ← PadicInt.norm_le_pow_iff_mem_span_pow] at h3
    refine h3.trans_lt ?_
    have h4 : ‖(2 : ℤ_[2])‖ = 2⁻¹ := by
      have := PadicInt.norm_p (p := 2)
      exact_mod_cast this
    rw [mul_one, h4]
    norm_num
  rcases h1 with h1 | h1
  · obtain ⟨z, hz⟩ := key b h1
    exact ⟨z, 0, by rw [hz]; ring⟩
  · obtain ⟨z, hz⟩ := key (b - 2 ^ 2) (by
      rw [map_sub, h1, map_pow, map_ofNat]
      decide)
    exact ⟨z, 2, by rw [hz, sub_add_cancel]⟩

/-- Page 265, 3), over `ℤ_ℓ`, `ℓ ≠ 3`: there is always a solution in `SL(2, ℤ_ℓ)`. -/
@[montpellier "140-3, 266"]
theorem rho_padic {ℓ : ℕ} [Fact ℓ.Prime] (h3 : ℓ ≠ 3) {x : GL (Fin 2) ℤ_[ℓ]}
    (hx : x.val.det = 1) (h16 : x.val 1 0 + x.val 1 1 - x.val 0 1 = 1)
    (hD : IsUnit (x.val 1 1)) : ∃ a : GL (Fin 2) ℤ_[ℓ], ⁅a, rhoG⁆ = x ∧ a.val.det = 1 := by
  refine (solution_rho hx h16 hD 1).2 ?_
  obtain ⟨c, d, h⟩ := corollaire_p118 h3 _ hD
  exact ⟨c, d, by rw [h, Units.val_one, one_mul]⟩

/-- A `3`-adic integer is `c² + cd + d²` if it is `1` modulo `3`. -/
lemma norm_three {b : ℤ_[3]} (hb : PadicInt.toZMod b = 1) :
    ∃ c d : ℤ_[3], c ^ 2 + c * d + d ^ 2 = b := by
  open Polynomial in
  obtain ⟨z, hz, -⟩ := hensels_lemma (F := (X ^ 2 + X + C (1 - b) : ℤ_[3][X])) (a := 0) (by
    simp only [map_add, map_pow, aeval_X, aeval_C, derivative_X_pow, derivative_X,
      derivative_C, map_mul, map_one, map_zero]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, map_sub, map_one,
      zero_add, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_zero, norm_one, one_pow]
    rw [← toZMod_eq_zero_iff (ℓ := 3), map_sub, Algebra.algebraMap_self_apply, hb, map_one,
      sub_self])
  refine ⟨z, 1, ?_⟩
  have h : z ^ 2 + z + (1 - b) = 0 := by simpa using hz
  linear_combination h

/-- **Page 265, 2) and 3)**, over `ℤ₃`: there is a solution of determinant `1` or `−1`, and there
is one in `SL(2, ℤ₃)` if and only if `D ≡ 1 (3)`. -/
@[montpellier "140-3, 266"]
theorem rho_three {x : GL (Fin 2) ℤ_[3]} (hx : x.val.det = 1)
    (h16 : x.val 1 0 + x.val 1 1 - x.val 0 1 = 1) (hD : IsUnit (x.val 1 1)) :
    (∃ a : GL (Fin 2) ℤ_[3], ⁅a, rhoG⁆ = x ∧ (a.val.det = 1 ∨ a.val.det = -1)) ∧
      ((∃ a : GL (Fin 2) ℤ_[3], ⁅a, rhoG⁆ = x ∧ a.val.det = 1) ↔
        PadicInt.toZMod (x.val 1 1) = 1) := by
  have h1 := solution_rho hx h16 hD
  have h0 : PadicInt.toZMod (x.val 1 1) ≠ 0 := fun h => by
    rw [toZMod_eq_zero_iff, PadicInt.isUnit_iff.1 hD] at h
    exact lt_irrefl _ h
  constructor
  · have h3 : ∀ c : ZMod 3, c ≠ 0 → c = 1 ∨ -c = 1 := by decide
    rcases h3 _ h0 with h | h
    · obtain ⟨c, d, h4⟩ := norm_three h
      obtain ⟨a, ha, hd⟩ := (h1 1).2 ⟨c, d, by rw [h4, Units.val_one, one_mul]⟩
      exact ⟨a, ha, Or.inl hd⟩
    · obtain ⟨c, d, h4⟩ := norm_three (b := -(x.val 1 1)) (by rw [map_neg, h])
      obtain ⟨a, ha, hd⟩ := (h1 (-1)).2 ⟨c, d, by rw [h4, Units.val_neg, Units.val_one,
      neg_one_mul]⟩
      exact ⟨a, ha, Or.inr (hd.trans (by rw [Units.val_neg, Units.val_one]))⟩
  · refine (h1 1).trans ⟨?_, fun h => ?_⟩
    · rintro ⟨c, d, h⟩
      rw [Units.val_one, one_mul] at h
      rw [← h] at h0 ⊢
      rw [map_add, map_add, map_mul, map_pow, map_pow] at h0 ⊢
      revert h0
      generalize PadicInt.toZMod c = c'
      generalize PadicInt.toZMod d = d'
      revert c' d'
      decide
    · obtain ⟨c, d, h4⟩ := norm_three h
      exact ⟨c, d, by rw [h4, Units.val_one, one_mul]⟩

/-- Page 265, 3), over `ℤ_ℓ`, `ℓ ≠ 2`, for `σ`: there is always a solution in `SL(2, ℤ_ℓ)`. -/
@[montpellier "140-3, 266"]
theorem sigma_padic {ℓ : ℕ} [Fact ℓ.Prime] (h2 : ℓ ≠ 2) {y : GL (Fin 2) ℤ_[ℓ]}
    (hy : y.val.det = 1) (h29 : y.val 0 1 = y.val 1 0) (hU : IsUnit (y.val 1 1)) :
    ∃ b : GL (Fin 2) ℤ_[ℓ], ⁅b, sigG⁆ = y ∧ b.val.det = 1 := by
  refine (solution_sigma hy h29 hU 1).2 ?_
  obtain ⟨c, d, h⟩ := sum_sq_padic h2 hU
  exact ⟨c, d, by rw [h, Units.val_one, one_mul]⟩

/-- **Page 265, 2) and 3)**, over `ℤ₂`, for `σ`: there is a solution of determinant `1` or `−1`,
and there is one in `SL(2, ℤ₂)` if and only if `U ≡ 1 (4)`. -/
@[montpellier "140-3, 266"]
theorem sigma_two {y : GL (Fin 2) ℤ_[2]} (hy : y.val.det = 1) (h29 : y.val 0 1 = y.val 1 0)
    (hU : IsUnit (y.val 1 1)) :
    (∃ b : GL (Fin 2) ℤ_[2], ⁅b, sigG⁆ = y ∧ (b.val.det = 1 ∨ b.val.det = -1)) ∧
      ((∃ b : GL (Fin 2) ℤ_[2], ⁅b, sigG⁆ = y ∧ b.val.det = 1) ↔
        PadicInt.toZModPow 2 (y.val 1 1) = 1) := by
  have h1 := solution_sigma hy h29 hU
  have h0 := hU.map (PadicInt.toZModPow (p := 2) 2)
  constructor
  · have h3 : ∀ c : ZMod (2 ^ 2), IsUnit c → c = 1 ∨ -c = 1 := by decide
    rcases h3 _ h0 with h | h
    · obtain ⟨c, d, h4⟩ := sum_sq_two h
      obtain ⟨a, ha, hd⟩ := (h1 1).2 ⟨c, d, by rw [h4, Units.val_one, one_mul]⟩
      exact ⟨a, ha, Or.inl hd⟩
    · obtain ⟨c, d, h4⟩ := sum_sq_two (b := -(y.val 1 1)) (by rw [map_neg, h])
      obtain ⟨a, ha, hd⟩ := (h1 (-1)).2 ⟨c, d, by rw [h4, Units.val_neg, Units.val_one,
      neg_one_mul]⟩
      exact ⟨a, ha, Or.inr (hd.trans (by rw [Units.val_neg, Units.val_one]))⟩
  · refine (h1 1).trans ⟨?_, fun h => ?_⟩
    · rintro ⟨c, d, h⟩
      rw [Units.val_one, one_mul] at h
      rw [← h] at h0 ⊢
      rw [map_add, map_pow, map_pow] at h0 ⊢
      revert h0
      generalize PadicInt.toZModPow 2 c = c'
      generalize PadicInt.toZModPow 2 d = d'
      revert c' d'
      decide
    · obtain ⟨c, d, h4⟩ := sum_sq_two h
      exact ⟨c, d, by rw [h4, Units.val_one, one_mul]⟩

end Prop265

section Prop269

variable {r s n : Matrix (Fin 2) (Fin 2) R} {l c : R}

lemma det_one_add_smul (hd : n.det = 0) (ht : n.trace = 0) (x : R) : (1 + x • n).det = 1 := by
  rw [Matrix.det_fin_two] at hd ⊢
  rw [Matrix.trace_fin_two] at ht
  simp
  linear_combination x ^ 2 * hd + x * ht

lemma sq_zero (hd : n.det = 0) (ht : n.trace = 0) : n * n = 0 := by
  rw [Matrix.det_fin_two] at hd
  rw [Matrix.trace_fin_two] at ht
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination n 0 0 * ht - hd
  · linear_combination n 0 1 * ht
  · linear_combination n 1 0 * ht
  · linear_combination n 1 1 * ht - hd

lemma eps_mul (hd : n.det = 0) (ht : n.trace = 0) (x : R) :
    (1 + x • n) * (1 + (-x) • n) = 1 := by
  rw [mul_add, mul_one, add_mul, one_mul, smul_mul_smul_comm, sq_zero hd ht, smul_zero, add_zero,
    add_assoc, ← add_smul, add_neg_cancel, zero_smul, add_zero]

/-- **Pages 269–270, Proposition.** Let `ε₁(λ) = 1 + λN₁`, `Tr N₁ = det N₁ = 0`, with `N₁σ = −(λ₀ρ
+ σ)`, which is (40 bis), `ε₁ = −λ₀ρσ⁻¹`, and suppose `λ₀ Tr ρ + Tr σ = c` invertible, (42). Then
`(ξ, η, μ)` is a solution of `ξ = η ε₁(μ − 1)`, `det ξ = det η = 1`, `Tr ξρ = Tr ρ`, `Tr ησ = Tr σ`
if and only if `det ξ = 1`, `Tr ξρ = Tr ρ`, `η = ξ ε₁(1 − μ)` and `μ P(ξ) = c`, where `P(ξ) = Tr
ξ(λ₀ρ + σ)`, (50); then `μ` and `P(ξ)` are invertible. -/
@[montpellier "140-3, 269", montpellier "140-3, 270", montpellier "140-3, 272"]
theorem proposition_p269 (hd : n.det = 0) (ht : n.trace = 0) (hn : n * s = -(l • r + s))
    (hc : l * r.trace + s.trace = c) (x y : Matrix (Fin 2) (Fin 2) R) (m : R) :
    (x = y * (1 + (m - 1) • n) ∧ (x.det = 1 ∧ y.det = 1) ∧ (x * r).trace = r.trace ∧
      (y * s).trace = s.trace) ↔
    (x.det = 1 ∧ (x * r).trace = r.trace) ∧ y = x * (1 + (1 - m) • n) ∧
      m * (x * (l • r + s)).trace = c := by
  have key : (x = y * (1 + (m - 1) • n)) ↔ y = x * (1 + (1 - m) • n) := by
    constructor
    · rintro rfl
      rw [mul_assoc, ← neg_sub m, eps_mul hd ht, mul_one]
    · rintro rfl
      rw [mul_assoc, ← neg_sub 1 m, eps_mul hd ht, mul_one]
  have tr : ((x * (1 + (1 - m) • n)) * s).trace =
      m * (x * (l • r + s)).trace - l * (x * r).trace := by
    rw [mul_assoc, add_mul, one_mul, smul_mul_assoc, hn, mul_add, mul_smul_comm, mul_neg, mul_add,
      mul_smul_comm]
    simp only [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_neg, smul_eq_mul]
    ring
  constructor
  · rintro ⟨h1, ⟨h2, -⟩, h3, h4⟩
    have h5 := key.1 h1
    refine ⟨⟨h2, h3⟩, h5, ?_⟩
    rw [h5, tr, h3] at h4
    linear_combination h4 + hc
  · rintro ⟨⟨h2, h3⟩, h5, h6⟩
    refine ⟨key.2 h5, ⟨h2, ?_⟩, h3, ?_⟩
    · rw [h5, Matrix.det_mul, h2, det_one_add_smul hd ht, one_mul]
    · rw [h5, tr, h3]
      linear_combination h6 - hc

/-- The bijection of the Proposition of page 270: under (40 bis) and (42), for every `ξ` with (45)
there is one and only one `(η, μ)`. -/
@[montpellier "140-3, 270"]
theorem existsUnique_p270 (hd : n.det = 0) (ht : n.trace = 0) (hn : n * s = -(l • r + s))
    (hc : l * r.trace + s.trace = c) (x : Matrix (Fin 2) (Fin 2) R)
    (hx : x.det = 1 ∧ (x * r).trace = r.trace) (hP : IsUnit (x * (l • r + s)).trace) :
    ∃! p : Matrix (Fin 2) (Fin 2) R × R, x = p.1 * (1 + (p.2 - 1) • n) ∧
      (x.det = 1 ∧ p.1.det = 1) ∧ (x * r).trace = r.trace ∧ (p.1 * s).trace = s.trace := by
  obtain ⟨P, hP⟩ := hP
  have hi : ((P⁻¹ : Rˣ) : R) * P = 1 := P.inv_mul
  refine ⟨(x * (1 + (1 - c * (P⁻¹ : Rˣ)) • n), c * (P⁻¹ : Rˣ)), ?_, ?_⟩
  · refine (proposition_p269 hd ht hn hc _ _ _).2 ⟨hx, rfl, ?_⟩
    rw [← hP]
    linear_combination c * hi
  · rintro ⟨y, m⟩ h
    obtain ⟨-, h1, h2⟩ := (proposition_p269 hd ht hn hc _ _ _).1 h
    have h3 : m = c * (P⁻¹ : Rˣ) := by
      rw [← hP] at h2
      linear_combination ((P⁻¹ : Rˣ) : R) * h2 - m * hi
    dsimp only at h1 h3
    rw [h1, h3]

/-- (44), page 269: `μ` and `P(ξ)` are invertible when `c` is. -/
@[montpellier "140-3, 269"]
theorem isUnit_multiplier (hd : n.det = 0) (ht : n.trace = 0) (hn : n * s = -(l • r + s))
    (hc : l * r.trace + s.trace = c) (hcu : IsUnit c) {x y : Matrix (Fin 2) (Fin 2) R} {m : R}
    (h : x = y * (1 + (m - 1) • n) ∧ (x.det = 1 ∧ y.det = 1) ∧ (x * r).trace = r.trace ∧
      (y * s).trace = s.trace) : IsUnit m ∧ IsUnit (x * (l • r + s)).trace := by
  obtain ⟨-, -, h1⟩ := (proposition_p269 hd ht hn hc _ _ _).1 h
  rw [← h1] at hcu
  exact IsUnit.mul_iff.1 hcu

/-- **Pages 270–271**, the resolution in `η`: `μ Tr η(λ₀ρ + σ) = c` as well. So `Tr ξ(λ₀ρ + σ) = Tr
η(λ₀ρ + σ)`, which is (80) if `c = λ₀ = 1`. -/
@[montpellier "140-3, 270", montpellier "140-3, 271"]
theorem proposition_p271 (hd : n.det = 0) (ht : n.trace = 0) (hn : n * s = -(l • r + s))
    (hc : l * r.trace + s.trace = c) {x y : Matrix (Fin 2) (Fin 2) R} {m : R}
    (h : x = y * (1 + (m - 1) • n) ∧ (x.det = 1 ∧ y.det = 1) ∧ (x * r).trace = r.trace ∧
      (y * s).trace = s.trace) : m * (y * (l • r + s)).trace = c := by
  obtain ⟨h1, -, h3, h4⟩ := h
  have h5 : n * (l • r) = l • r + s := by
    have h6 : n * (n * s) = 0 := by rw [← mul_assoc, sq_zero hd ht, zero_mul]
    rw [hn, mul_neg, mul_add, hn] at h6
    have h7 := neg_eq_zero.1 h6
    rw [← sub_eq_add_neg, sub_eq_zero] at h7
    exact h7
  have h6 : l * (x * r).trace = l * (y * r).trace + (m - 1) * (y * (l • r + s)).trace := by
    rw [← smul_eq_mul, ← Matrix.trace_smul, ← mul_smul_comm, h1, mul_assoc, add_mul, one_mul,
      smul_mul_assoc, h5, mul_add, mul_smul_comm, mul_smul_comm, Matrix.trace_add,
      Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
  have h7 : (y * (l • r + s)).trace = l * (y * r).trace + (y * s).trace := by
    rw [mul_add, mul_smul_comm, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
  rw [h3] at h6
  linear_combination hc - h6 + h4 + h7

end Prop269

section Scholie

open LoopParam

variable (u v : Rˣ) (w : R)

/-- `𝒳_{ρ,σ}`: the solutions `(ξ, η, μ)` of the equations (33), (34), (35). -/
@[montpellier "140-3, 283"]
def Sol : Set (GL (Fin 2) R × GL (Fin 2) R × R) :=
  {p | (p.1.det = 1 ∧ p.2.1.det = 1) ∧ (p.1 * LoopParam.rho u v w).val.trace = (LoopParam.rho u v
  w).val.trace ∧
    (p.2.1 * sigma u v w).val.trace = (sigma u v w).val.trace ∧ p.1 = p.2.1 * eps1 (p.2.2 - 1)}

/-- `([g, ρ], [g, σ], det g)`, for `g` in `B'₀`, is a solution. -/
lemma mem_sol (g : (B0 : Subgroup (GL (Fin 2) R))) :
    ((⁅g.val, LoopParam.rho u v w⁆, ⁅g.val, sigma u v w⁆, ((g.val.det : Rˣ) : R)) :
      GL (Fin 2) R × GL (Fin 2) R × R) ∈ Sol u v w := by
  have h (r : GL (Fin 2) R) : (⁅g.val, r⁆ * r).val.trace = r.val.trace := by
    rw [commutatorElement_def, inv_mul_cancel_right, (coe_conj _ _).1]
  exact ⟨⟨det_comm _ _, det_comm _ _⟩, h _, h _, comm_bor u v w g.property⟩

/-- The map of (79), `u ↦ ([u, ρ], [u, σ], det u)`. -/
@[montpellier "140-3, 282"]
def solMap (g : (B0 : Subgroup (GL (Fin 2) R))) : Sol u v w := ⟨_, mem_sol u v w g⟩

lemma solMap_bijective : Function.Bijective (solMap u v w) := by
  constructor
  · intro g g' h
    have h0 := congrArg Subtype.val h
    have h1 : ⁅g.val, LoopParam.rho u v w⁆ = ⁅g'.val, LoopParam.rho u v w⁆ := congrArg Prod.fst h0
    have h2 : ⁅g.val, sigma u v w⁆ = ⁅g'.val, sigma u v w⁆ := congrArg (fun p => p.2.1) h0
    have h3 : ((g.val.det : Rˣ) : R) = (g'.val.det : Rˣ) := congrArg (fun p => p.2.2) h0
    have h4 := (solutions_X_iff u v w _ _ _).1 (mem_sol u v w g')
    exact Subtype.ext (h4.unique ⟨g.property, h1, h2, by rw [h3]⟩ ⟨g'.property, rfl, rfl, rfl⟩)
  · rintro ⟨⟨z, y, m⟩, h⟩
    obtain ⟨g, ⟨hg, h1, h2, h3⟩, -⟩ := (solutions_X_iff u v w (m - 1) z y).1 h
    exact ⟨⟨g, hg⟩, Subtype.ext (Prod.ext h1 (Prod.ext h2 (sub_left_inj.1 h3).symm))⟩

/-- **Page 283**, (79): `u ↦ ([u, ρ], [u, σ], det u)` is a bijection `B'₀ ≃ 𝒳_{ρ,σ}`. -/
@[montpellier "140-3, 283"]
noncomputable def solEquiv : (B0 : Subgroup (GL (Fin 2) R)) ≃ Sol u v w :=
  Equiv.ofBijective (solMap u v w) (solMap_bijective u v w)

/-- **Page 283, Scholie**: the structure of group on `𝒳_{ρ,σ}`, by transport. -/
@[montpellier "140-3, 283"]
noncomputable instance solGroup : Group (Sol u v w) := (solEquiv u v w).symm.group

/-- **Page 284**, (81): if `g'` corresponds to `(ξ', η', μ')` and `g` to `(ξ, η, μ)`, the product
`(ξ', η', μ')(ξ, η, μ)` is `(g'(ξ)ξ', g'(η)η', μμ')`, `g'(x) = g'xg'⁻¹`. -/
@[montpellier "140-3, 284"]
theorem sol_mul (g' g : (B0 : Subgroup (GL (Fin 2) R))) :
    (solEquiv u v w g' * solEquiv u v w g).val =
      (g'.val * (solEquiv u v w g).val.1 * g'.val⁻¹ * (solEquiv u v w g').val.1,
        g'.val * (solEquiv u v w g).val.2.1 * g'.val⁻¹ * (solEquiv u v w g').val.2.1,
        (solEquiv u v w g).val.2.2 * (solEquiv u v w g').val.2.2) := by
  have h : solEquiv u v w g' * solEquiv u v w g = solEquiv u v w (g' * g) := by
    rw [Equiv.mul_def, Equiv.symm_symm, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  have hc (a b r : GL (Fin 2) R) : ⁅a * b, r⁆ = a * ⁅b, r⁆ * a⁻¹ * ⁅a, r⁆ := by
    simp only [commutatorElement_def]
    group
  rw [h]
  change (solMap u v w (g' * g)).val = (_ * (solMap u v w g).val.1 * _ * (solMap u v w g').val.1,
    _ * (solMap u v w g).val.2.1 * _ * (solMap u v w g').val.2.1,
    (solMap u v w g).val.2.2 * (solMap u v w g').val.2.2)
  have hd : ((GeneralLinearGroup.det (g'.val * g.val) : Rˣ) : R) =
      (GeneralLinearGroup.det g.val : Rˣ) * (GeneralLinearGroup.det g'.val : Rˣ) := by
    rw [map_mul, Units.val_mul, mul_comm]
  exact Prod.ext (hc g'.val g.val (LoopParam.rho u v w))
    (Prod.ext (hc g'.val g.val (sigma u v w)) hd)

/-- **Page 283**, (80), for `u = 1`, that is `Tr(ρ + σ) = 1`: `Tr ξ(ρ + σ) = Tr η(ρ + σ) = 1/μ`. -/
@[montpellier "140-3, 283"]
theorem trace_eq_inv {z y : GL (Fin 2) R} {m : R} (h : (z, y, m) ∈ Sol 1 v w) :
    m * (z.val * ((LoopParam.rho 1 v w).val + (sigma 1 v w).val)).trace = 1 ∧
      m * (y.val * ((LoopParam.rho 1 v w).val + (sigma 1 v w).val)).trace = 1 := by
  obtain ⟨g, hg⟩ := (solEquiv 1 v w).surjective ⟨_, h⟩
  obtain ⟨⟨h1, h2⟩, h3, h4, h5⟩ := h
  have hd : (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) R).det = 0 := by simp
  have ht : (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) R).trace = 0 := by simp [Matrix.trace_fin_two]
  have hn : (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) R) * (sigma 1 v w).val =
      -((1 : R) • (LoopParam.rho 1 v w).val + (sigma 1 v w).val) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [sigma, LoopParam.rho, Matrix.mul_apply, Fin.sum_univ_two]
  have hc : 1 * (LoopParam.rho 1 v w).val.trace + (sigma 1 v w).val.trace = 1 := by
    rw [sigma, LoopParam.trace_rho, LoopParam.trace_rho]
    simp
  have he : (eps1 (m - 1) : GL (Fin 2) R).val = 1 + (m - 1) • !![0, 0; 1, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [eps1]
  have H : z.val = y.val * (1 + (m - 1) • !![0, 0; 1, 0]) ∧ (z.val.det = 1 ∧ y.val.det = 1) ∧
      (z.val * (LoopParam.rho 1 v w).val).trace = (LoopParam.rho 1 v w).val.trace ∧
      (y.val * (sigma 1 v w).val).trace = (sigma 1 v w).val.trace := by
    refine ⟨?_, ⟨congrArg Units.val h1, congrArg Units.val h2⟩, h3, h4⟩
    rw [← he, ← Units.val_mul]
    exact congrArg Units.val h5
  have e1 := ((proposition_p269 hd ht hn hc _ _ _).1 H).2.2
  have e2 := proposition_p271 hd ht hn hc H
  rw [one_smul] at e1 e2
  exact ⟨e1, e2⟩

/-- **Page 286**, (90): `T_ρ ∩ B'₀ = {1}`; for `T_σ`, replace `(u, v, w)` by `(−u, −v, u − w)`. -/
@[montpellier "140-3, 286"]
theorem T_inter_B0 {g : GL (Fin 2) R} (hg : g ∈ B0) (h : g ∈ T (LoopParam.rho u v w)) : g = 1 := by
  obtain ⟨m, l, rfl⟩ := hg
  rw [Subgroup.mem_centralizer_singleton_iff] at h
  have h' : (bor m l).val * (LoopParam.rho u v w).val = (LoopParam.rho u v w).val * (bor m l).val :=
    congrArg Units.val h
  have h0 := congrFun (congrFun h' 0) 0
  have h1 := congrFun (congrFun h' 1) 0
  simp only [bor, LoopParam.rho, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0 h1
  have hl : l = 0 := v.isUnit.mul_left_cancel (by linear_combination h0)
  have hm : (m : R) = 1 := v.isUnit.mul_left_cancel (by linear_combination -h1)
  refine Units.ext ?_
  change !![(m : R), l; 0, 1] = 1
  rw [hl, hm, Matrix.one_fin_two]

/-- **Pages 285–286**, the theorem, (87)–(89): `(α, β, μ)` satisfies `[α, ρ] = [β, σ] ε₁(μ − 1)`,
(82 bis), if and only if it is `(ga⁻¹, gb⁻¹, det g)` for one and only one `(g, a, b)` in `B'₀ × T_ρ
× T_σ`. -/
@[montpellier "140-3, 285", montpellier "140-3, 286"]
theorem theoreme_p285 (a b : GL (Fin 2) R) (m : R) :
    ⁅a, LoopParam.rho u v w⁆ = ⁅b, sigma u v w⁆ * eps1 (m - 1) ↔
    ∃! x : GL (Fin 2) R × GL (Fin 2) R × GL (Fin 2) R,
      (x.1 ∈ B0 ∧ x.2.1 ∈ T (LoopParam.rho u v w) ∧ x.2.2 ∈ T (sigma u v w)) ∧
        a = x.1 * x.2.1⁻¹ ∧ b = x.1 * x.2.2⁻¹ ∧ m = x.1.det := by
  rw [LoopParam.solutions_iff]
  simp only [sub_left_inj]

end Scholie

end Grothendieck.Folder140_3.LoopEquations
