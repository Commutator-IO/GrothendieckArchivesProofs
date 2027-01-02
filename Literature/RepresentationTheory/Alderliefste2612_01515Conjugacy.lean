/-
Copyright (c) 2026 GrothendieckArchivesProofs contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GrothendieckArchivesProofs contributors
-/
module

public import Literature.RepresentationTheory.Alderliefste2612_01515Prime
import Grothendieck.Attr

/-!
# Alderliefste, hexagon:2612.01515: the pairs in apposition in type `A` are the Fourier model

Alderliefste (AI-produced research programme; not checked by a human), hexagon:2612.01515,
version 1 (13 December 2026, https://hexagonmath.org/2612.01515v1): Proposition `prop-app-kostant`
(Kostant's cyclic-element theorem, cited from Kostant 1959 without proof) and the identification,
in § 2, of every ordered pair in apposition in `PGL_n` with the coordinate and Fourier diagonal
tori, read in the TeX source posted on Hexagon.

Folder 123, pp. 21–22, the letter to Kostant of 22 October 1969. In type `A_{n−1}` the cyclic
element is `E' = cyclicElement n c`, `(E' x)ᵢ = cᵢ x_{i+1}` (indices mod `n`, every `cᵢ ≠ 0`); `T`
is the diagonal torus and `T'` the centraliser of `E'`. This file proves the type-`A` content of
the paper's reduction to the Fourier model:

* `diagonal_mul_cyclicElement`: `E'` is conjugate, by an invertible diagonal matrix `D` (an element
  of `T`), to `λ` times the cyclic shift `X = cyclicElement n 1`, for `λⁿ = Π cᵢ`;
* `commute_cyclicElement_iff`: so conjugation by `D` carries the centraliser of `E'` onto the
  centraliser of `X`, and fixes `T`;
* `commute_shift_iff`: the centraliser of `X` is the Fourier torus, the matrices diagonal in the
  Fourier basis `v_a = (ζ^{ja})_j`.

Hence every pair `(T, Z(E'))`, for every choice of the coefficients `c`, is conjugate by an element
of `T` to the pair (diagonal torus, Fourier torus), which is the model of § 2 of the paper.

## Main results

* `diagonal_mul_cyclicElement`, `commute_cyclicElement_iff`, `commute_shift_iff`.
* `commute_cyclicElement_iff_fourier`: `M` commutes with `E'` iff `D M D⁻¹` is diagonal in the
  Fourier basis.

## Not formalised

Kostant's theorem itself: that a pair of maximal tori in apposition in the paper's sense (a
principal element of `T` normalising `T'` and acting on it by a Coxeter element) is the pair
(`T`, centraliser of a cyclic element), and the passage from `GL_n` to `PGL_n`. These need the
structure theory of reductive groups, which Mathlib lacks.

## References

* A. Grothendieck, letter to Kostant of 22 October 1969, folder 123, pp. 21–22
* Alderliefste, hexagon:2612.01515v1, Proposition 1.1 (after Kostant) and § 2
* B. Kostant, « The principal three-dimensional subgroup and the Betti numbers of a complex simple
  Lie group », Amer. J. Math. 81 (1959), 973–1032
-/

@[expose] public section

namespace Grothendieck.Alderliefste2612_01515

open Matrix OpenProblems.AbelianVarieties

variable {m : ℕ}

/-- The conjugating diagonal entries `d_j = (c₀ ⋯ c_{j−1}) / λ^j`. -/
noncomputable def conjDiag (c : Fin (m + 1) → ℂ) (lam : ℂ) (j : Fin (m + 1)) : ℂ :=
  partialProd c j / lam ^ (j : ℕ)

theorem conjDiag_ne_zero {c : Fin (m + 1) → ℂ} (hc : ∀ i, c i ≠ 0) {lam : ℂ} (hl : lam ≠ 0)
    (j : Fin (m + 1)) : conjDiag c lam j ≠ 0 :=
  div_ne_zero (partialProd_ne_zero c hc j) (pow_ne_zero _ hl)

/-- `d_i cᵢ = λ d_{i+1}`, indices mod `m + 1`. -/
theorem conjDiag_mul (c : Fin (m + 1) → ℂ) {lam : ℂ} (hl : lam ≠ 0)
    (hlam : lam ^ (m + 1) = ∏ i, c i) (i : Fin (m + 1)) :
    conjDiag c lam i * c i = lam * conjDiag c lam (i + 1) := by
  by_cases hi : (i : ℕ) < m
  · have hval : ((i + 1 : Fin (m + 1)) : ℕ) = i + 1 := Fin.val_add_one_of_lt (by
      rw [Fin.lt_def, Fin.val_last]; exact hi)
    rw [conjDiag, conjDiag, hval, partialProd_succ c hi, pow_succ]
    field_simp
  · have hlast : i = Fin.last m := Fin.ext (by have := i.isLt; simp; omega)
    subst hlast
    rw [conjDiag, conjDiag, Fin.last_add_one, Fin.val_zero, pow_zero, partialProd_zero, div_one,
      Fin.val_last, mul_one, div_mul_eq_mul_div, partialProd_last_mul, ← hlam, pow_succ]
    field_simp

/-- **`E'` is diagonally conjugate to `λ` times the cyclic shift**: `D E' = λ X D`. -/
@[montpellier "123, 21–22"]
theorem diagonal_mul_cyclicElement (c : Fin (m + 1) → ℂ) {lam : ℂ}
    (hl : lam ≠ 0) (hlam : lam ^ (m + 1) = ∏ i, c i) :
    diagonal (conjDiag c lam) * cyclicElement (m + 1) c =
      lam • (cyclicElement (m + 1) 1 * diagonal (conjDiag c lam)) := by
  ext i j
  rw [Matrix.smul_apply, diagonal_mul, mul_diagonal, smul_eq_mul]
  simp only [cyclicElement, Pi.one_apply]
  split_ifs with h
  · have hj : j = i + 1 := by
      apply Fin.ext
      rw [h, Fin.val_add, Fin.val_one', Nat.add_mod_mod]
    rw [one_mul, hj, conjDiag_mul c hl hlam i]
  · simp

/-- Conjugation preserves commutation. -/
theorem commute_conj_iff {n : Type*} [Fintype n] [DecidableEq n] (P Q A B : Matrix n n ℂ)
    (hQP : Q * P = 1) (hPQ : P * Q = 1) :
    Commute (P * A * Q) (P * B * Q) ↔ Commute A B := by
  have hQP' : ∀ Z, Q * (P * Z) = Z := fun Z => by rw [← Matrix.mul_assoc, hQP, Matrix.one_mul]
  have hPQ' : ∀ Z, P * (Q * Z) = Z := fun Z => by rw [← Matrix.mul_assoc, hPQ, Matrix.one_mul]
  have key : ∀ X Y : Matrix n n ℂ, P * X * Q = P * Y * Q ↔ X = Y := by
    intro X Y
    refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
    have := congrArg (fun Z => Q * Z * P) h
    simpa only [Matrix.mul_assoc, hQP', hQP, Matrix.mul_one] using this
  have e : ∀ X Y : Matrix n n ℂ, P * X * Q * (P * Y * Q) = P * (X * Y) * Q := by
    intro X Y
    simp only [Matrix.mul_assoc, hQP']
  simp only [Commute, SemiconjBy, e]
  exact key _ _

/-- Conjugation by the diagonal `D` carries the centraliser of `E'` onto the centraliser of the
shift. -/
@[montpellier "123, 21–22"]
theorem commute_cyclicElement_iff (c : Fin (m + 1) → ℂ) (hc : ∀ i, c i ≠ 0) {lam : ℂ}
    (hl : lam ≠ 0) (hlam : lam ^ (m + 1) = ∏ i, c i) (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) :
    Commute M (cyclicElement (m + 1) c) ↔
      Commute (diagonal (conjDiag c lam) * M * (diagonal (conjDiag c lam))⁻¹)
        (cyclicElement (m + 1) 1) := by
  set D := diagonal (conjDiag c lam)
  have hD : IsUnit D.det := by
    rw [det_diagonal]
    exact isUnit_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun j _ => conjDiag_ne_zero hc hl j)
  have hconj : D * cyclicElement (m + 1) c * D⁻¹ = lam • cyclicElement (m + 1) 1 := by
    rw [diagonal_mul_cyclicElement c hl hlam, Matrix.smul_mul, Matrix.mul_assoc,
      mul_nonsing_inv _ hD, Matrix.mul_one]
  rw [← commute_conj_iff D D⁻¹ M _ (nonsing_inv_mul _ hD) (mul_nonsing_inv _ hD), hconj]
  constructor
  · intro h
    have := h.smul_right lam⁻¹
    rwa [smul_smul, inv_mul_cancel₀ hl, one_smul] at this
  · intro h
    exact h.smul_right lam

/-! ### The centraliser of the shift is the Fourier torus -/

/-- The shift `X = cyclicElement n 1`: `(X x)ᵢ = x_{i+1}`. -/
theorem shift_mulVec_apply (x : Fin (m + 1) → ℂ) (i : Fin (m + 1)) :
    (cyclicElement (m + 1) 1 *ᵥ x) i = x (i + 1) := by
  rw [Folder123KostantOpposite.cyclicElement_mulVec_apply, Pi.one_apply, one_mul]

/-- `X v_a = ζ^a v_a`. -/
theorem shift_mulVec_fourierVec {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (m + 1)) (a : Fin (m + 1)) :
    cyclicElement (m + 1) 1 *ᵥ fourierVec ζ a = ζ ^ (a : ℕ) • fourierVec ζ a := by
  funext i
  rw [shift_mulVec_apply, Pi.smul_apply, smul_eq_mul]
  simp only [GeneralLinearGroup.fourierVector]
  by_cases hi : (i : ℕ) < m
  · have hval : ((i + 1 : Fin (m + 1)) : ℕ) = i + 1 := Fin.val_add_one_of_lt (by
      rw [Fin.lt_def, Fin.val_last]; exact hi)
    rw [hval, pow_succ, mul_comm]
  · have hlast : i = Fin.last m := Fin.ext (by have := i.isLt; simp; omega)
    subst hlast
    rw [Fin.last_add_one, Fin.val_zero, pow_zero, Fin.val_last, ← pow_succ',
      ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]

/-- The eigenvectors of the shift for `ζ^a` are the multiples of `v_a`. -/
theorem eq_smul_fourierVec {ζ : ℂ} (a : Fin (m + 1)) {w : Fin (m + 1) → ℂ}
    (hw : cyclicElement (m + 1) 1 *ᵥ w = ζ ^ (a : ℕ) • w) : w = w 0 • fourierVec ζ a := by
  have key : ∀ j : ℕ, (hj : j < m + 1) → w ⟨j, hj⟩ = (ζ ^ (a : ℕ)) ^ j * w 0 := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have h1 := congrFun hw ⟨j, by omega⟩
      rw [shift_mulVec_apply, Pi.smul_apply, smul_eq_mul] at h1
      have hval : ((⟨j, by omega⟩ : Fin (m + 1)) + 1 : Fin (m + 1)) = ⟨j + 1, hj⟩ := by
        apply Fin.ext
        rw [Fin.val_add_one_of_lt (by rw [Fin.lt_def, Fin.val_last]; simp; omega)]
      rw [hval] at h1
      rw [h1, ih (by omega), pow_succ]
      ring
  funext j
  rw [Pi.smul_apply, smul_eq_mul, fourierVec, GeneralLinearGroup.fourierVector, key j j.isLt,
    mul_comm]

/-- **The centraliser of the shift is the Fourier torus**: `M` commutes with `X` iff every Fourier
vector `v_a` is an eigenvector of `M`. -/
@[montpellier "123, 21–22"]
theorem commute_shift_iff {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (m + 1))
    (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) :
    Commute M (cyclicElement (m + 1) 1) ↔
      ∀ a, ∃ t : ℂ, M *ᵥ fourierVec ζ a = t • fourierVec ζ a := by
  constructor
  · intro h a
    refine ⟨(M *ᵥ fourierVec ζ a) 0, eq_smul_fourierVec a ?_⟩
    rw [mulVec_mulVec, ← h.eq, ← mulVec_mulVec, shift_mulVec_fourierVec hζ, mulVec_smul]
  · intro h
    choose t ht using h
    have hli := linearIndependent_fourierVec hζ
    set B := basisOfLinearIndependentOfCardEqFinrank hli (by simp)
    have hB : ∀ a, B a = fourierVec ζ a := fun a => by simp [B]
    change M * cyclicElement (m + 1) 1 = cyclicElement (m + 1) 1 * M
    apply (Matrix.toLin' (R := ℂ)).injective
    apply B.ext
    intro a
    simp only [Matrix.mulVecLin_mul, LinearMap.coe_comp, Function.comp_apply,
      Matrix.mulVecLin_apply,
      hB]
    rw [shift_mulVec_fourierVec hζ, mulVec_smul, ht, mulVec_smul, shift_mulVec_fourierVec hζ,
      smul_smul, smul_smul, mul_comm]

/-- **The pair `(T, Z(E'))` is the Fourier model**: `M` commutes with `E'` iff `D M D⁻¹` is diagonal
in the Fourier basis, `D` the invertible diagonal matrix `diagonal (conjDiag c λ)`. -/
@[montpellier "123, 21–22"]
theorem commute_cyclicElement_iff_fourier (c : Fin (m + 1) → ℂ) (hc : ∀ i, c i ≠ 0) {lam : ℂ}
    (hl : lam ≠ 0) (hlam : lam ^ (m + 1) = ∏ i, c i) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (m + 1))
    (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) :
    Commute M (cyclicElement (m + 1) c) ↔
      ∀ a, ∃ t : ℂ, (diagonal (conjDiag c lam) * M * (diagonal (conjDiag c lam))⁻¹) *ᵥ
        fourierVec ζ a = t • fourierVec ζ a := by
  rw [commute_cyclicElement_iff c hc hl hlam, commute_shift_iff hζ]

end Grothendieck.Alderliefste2612_01515
