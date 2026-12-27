/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.NumberTheory.Folder140_3Cocycles
public import Grothendieck.NumberTheory.Folder140_3ZHatPadic
import Grothendieck.Attr

/-!
# Folder 140-3, pp. 110–117: the cocycles of `ρ` in `GL(2, Ẑ)`

The question 3° of page 110 over `Ẑ`: is a `ξ` of determinant `1` with `ξ ρ(ξ) ρ²(ξ) = 1` of the
form `λ ρ(λ)⁻¹`, with `λ ∈ GL(2, Ẑ)` of determinant `± 1`? The page says that it does not know, and
that it does not know either for `ξ ≡ 1` modulo `2`. `Folder140_3Cocycles` has the case of `ℤ_ℓ`.

## What is proved

* `isCocycle_zHat_iff`: the solutions `ξ` of determinant `1` are those for which, at each `ℓ`,
  either `C + D - B = 1` or `ξ = -ρ⁻¹`. The page notes that the case may vary with `ℓ`.
* `exists_commutator_zHat`: `ξ` is of the form `λ ρ(λ)⁻¹`, `det λ = ± 1`, if and only if
  `C + D - B = 1` in `Ẑ`, so that the first case holds at each `ℓ`. The sign can be the same at all
  `ℓ`, since it matters at `3` only.
* `exists_commutator_zHat_two`: if moreover `ξ ≡ 1` modulo `2`, one can take `λ ≡ 1` modulo `2`.
* `exists_form_zHat`: `exists_commutator_zHat` with the two forms of the page,
  `λ ρ(λ)⁻¹` and `λ (-l_0⁻¹) ρ(λ)⁻¹`, for `λ` of determinant `1`.
* `exists_not_commutator`: there is a solution `ξ ≡ 1` modulo `2`, of determinant `1`, that has none
  of the two forms for any `λ ∈ GL(2, Ẑ)`, even after a change of sign at each `ℓ`. It is `-ρ⁻¹` at
  `ℓ = 3` and `1` elsewhere. So the answer to the question is negative without a condition, also for
  `ξ ≡ 1` modulo `2` and up to signs; it is positive if `C + D - B = 1`.
* `val_second`, `symm_iff_second`, `mod_three_second`: pages 115 and 116, (99), (100) and (102), for
  `ξ = λ l_0⁻¹ ρ(λ)⁻¹`. The pages put this passage between brackets.
* `val_shift`: page 117, (104). `existsUnique_multiplier`: page 117, (103).

The pages were located through the transcription of KokunoYumeto/grothendieck-longue-marche
(edition 18, AI-produced, checked by no person) and read on the Montpellier facsimile; page numbers
are ours (the archivists').

## References

* A. Grothendieck, cote 140-3, pp. 110–117; `docs/review/folder-140-inventory.md`
-/

@[expose] public section

namespace Grothendieck.Folder140_3

open Matrix
open Nat (Primes)
open ZHat (toPadic)

/-! ### Page 110: the question 3° -/

/-- For `ℓ ≠ 3` the determinant of `λ` can be any unit. -/
lemma exists_commutator_det {ℓ : ℕ} [Fact ℓ.Prime] (h3 : ℓ ≠ 3) {A B C D e : ℤ_[ℓ]}
    (h1 : A * D - B * C = 1) (h2 : C + D - B = 1) (he : IsUnit e) :
    ∃ l : GL (Fin 2) ℤ_[ℓ], l.val.det = e ∧
      (l * (rhoG * l * rhoG⁻¹)⁻¹).val = !![A, B; C, D] := by
  obtain ⟨x, y, v, hv⟩ := exists_unit_value h1 h2
  obtain ⟨m, n, hmn⟩ := corollaire_p118 h3 (e * (v⁻¹ : ℤ_[ℓ]ˣ).val) (he.mul (v⁻¹).isUnit)
  exact exists_commutator_aux h1 h2 x y m n he
    (by rw [hmn, ← hv, mul_assoc, Units.inv_mul, mul_one])

/-- `ξ = λ ρ(λ)⁻¹` in terms of matrices: `ξ ρ λ = λ ρ`. -/
lemma commutator_iff {R : Type*} [CommRing R] (l : GL (Fin 2) R) (X : Matrix (Fin 2) (Fin 2) R) :
    (l * (rhoG * l * rhoG⁻¹)⁻¹).val = X ↔
      X * !![0, 1; -1, 1] * l.val = l.val * !![0, 1; -1, 1] := by
  have h1 : l * (rhoG * l * rhoG⁻¹)⁻¹ * rhoG * l = l * rhoG := by group
  constructor
  · rintro rfl
    exact congr_arg Units.val h1
  · intro h
    have h2 : X * (rhoG * l).val = (l * rhoG).val := by
      rw [Units.val_mul, Units.val_mul, ← mul_assoc]
      exact h
    rw [show l * (rhoG * l * rhoG⁻¹)⁻¹ = l * rhoG * (rhoG * l)⁻¹ by group, Units.val_mul, ← h2,
      mul_assoc, Units.mul_inv, mul_one]

/-- Page 110, the question 3° over `Ẑ`: the `ξ = (A, B; C, D)` of determinant `1` with
`C + D - B = 1` are the `λ ρ(λ)⁻¹`, with `λ ∈ GL(2, Ẑ)` of determinant `± 1`. -/
@[montpellier "140-3, 110"]
theorem exists_commutator_zHat {A B C D : ZHat} (h1 : A * D - B * C = 1) :
    C + D - B = 1 ↔ ∃ l : GL (Fin 2) ZHat, (l.val.det = 1 ∨ l.val.det = -1) ∧
      (l * (rhoG * l * rhoG⁻¹)⁻¹).val = !![A, B; C, D] := by
  refine ⟨fun h2 => ?_, fun ⟨l, _, h⟩ => trace_commutator l h⟩
  have h1' (p : Primes) : toPadic p A * toPadic p D - toPadic p B * toPadic p C = 1 := by
    rw [← map_mul, ← map_mul, ← map_sub, h1, map_one]
  have h2' (p : Primes) : toPadic p C + toPadic p D - toPadic p B = 1 := by
    rw [← map_add, ← map_sub, h2, map_one]
  have h3 : ∃ e : ZHat, (e = 1 ∨ e = -1) ∧ ∀ p : Primes, ∃ l : GL (Fin 2) ℤ_[p],
      l.val.det = toPadic p e ∧ (l * (rhoG * l * rhoG⁻¹)⁻¹).val =
        !![toPadic p A, toPadic p B; toPadic p C, toPadic p D] := by
    let q : Primes := ⟨3, Nat.prime_three⟩
    obtain ⟨l₀, hl₀, -, h4⟩ := (exists_commutator (h1' q)).1 (h2' q)
    obtain ⟨e, he, h5⟩ : ∃ e : ZHat, (e = 1 ∨ e = -1) ∧ l₀.val.det = toPadic q e := by
      rcases hl₀ with h | h
      · exact ⟨1, .inl rfl, by rw [h, map_one]⟩
      · exact ⟨-1, .inr rfl, by rw [h, map_neg, map_one]⟩
    refine ⟨e, he, fun p => ?_⟩
    by_cases hp : p = q
    · subst hp
      exact ⟨l₀, h5, h4⟩
    · have he' : IsUnit e := by
        rcases he with rfl | rfl
        exacts [isUnit_one, isUnit_one.neg]
      exact exists_commutator_det (fun h => hp (Subtype.ext h)) (h1' p) (h2' p) (he'.map _)
  obtain ⟨e, he, h4⟩ := h3
  choose l hl hl' using h4
  choose L hL using fun i j => ZHat.exists_toPadic fun p => (l p).val i j
  have hmap (p : Primes) : (toPadic p).mapMatrix (Matrix.of L) = (l p).val :=
    Matrix.ext fun i j => hL i j p
  have hdet : (Matrix.of L).det = e := ZHat.ext_toPadic fun p => by
    rw [RingHom.map_det, hmap, hl]
  have he' : IsUnit e := by
    rcases he with rfl | rfl
    exacts [isUnit_one, isUnit_one.neg]
  obtain ⟨M, hM⟩ := (Matrix.isUnit_iff_isUnit_det (Matrix.of L)).2 (hdet ▸ he')
  refine ⟨M, by rwa [hM, hdet], (commutator_iff _ _).2 (Matrix.ext fun i j => ?_)⟩
  refine ZHat.ext_toPadic fun p => ?_
  have h5 := (commutator_iff _ _).1 (hl' p)
  have h6 : (toPadic p).mapMatrix !![A, B; C, D] =
      !![toPadic p A, toPadic p B; toPadic p C, toPadic p D] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have h7 : (toPadic p).mapMatrix !![0, 1; -1, 1] = !![0, 1; -1, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [← hmap, ← h6, ← h7, ← map_mul (toPadic p).mapMatrix, ← map_mul (toPadic p).mapMatrix,
    ← map_mul (toPadic p).mapMatrix] at h5
  rw [hM]
  exact congr_fun (congr_fun h5 i) j

/-- Page 110: the second form of (58) is contained in the first one, for a `λ` of determinant `-1`:
`λ (-l_0⁻¹) ρ(λ)⁻¹ = λ' ρ(λ')⁻¹`, with `λ' = λ (-2, 1; -1, 1)`. The factor is ours; the page writes
`λ₀ = λ₀' τ_∞`. -/
lemma exists_second_form {R : Type*} [CommRing R] : ∃ m : GL (Fin 2) R, m.val.det = -1 ∧
    ∀ l : GL (Fin 2) R, l * -(epsG (-2) : GL (Fin 2) R) * (rhoG * l * rhoG⁻¹)⁻¹ =
      l * m * (rhoG * (l * m) * rhoG⁻¹)⁻¹ := by
  have h1 : (!![-2, 1; -1, 1] : Matrix (Fin 2) (Fin 2) R).det = -1 := by
    rw [Matrix.det_fin_two_of]
    ring
  obtain ⟨m, hm⟩ := (Matrix.isUnit_iff_isUnit_det (!![-2, 1; -1, 1] : Matrix (Fin 2) (Fin 2) R)).2
    (by
      rw [h1]
      exact isUnit_one.neg)
  have h2 : m * (rhoG * m * rhoG⁻¹)⁻¹ = -(epsG (-2) : GL (Fin 2) R) := by
    refine Units.ext ((commutator_iff _ _).2 ?_)
    rw [Units.val_neg, epsG_val, hm]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  refine ⟨m, by rw [hm, h1], fun l => ?_⟩
  rw [← h2]
  group

/-- Page 110, the question 3° over `Ẑ`, with the two forms of the page: `ξ` of determinant `1` is
`λ ρ(λ)⁻¹` or `λ (-l_0⁻¹) ρ(λ)⁻¹`, with `λ ∈ SL(2, Ẑ)`, if and only if `C + D - B = 1`. On the page
the index of `l` is written over and may be `1`; since `ρ(l_0) = l_1`, the change of `λ` into
`λ l_0` passes from `-l_1⁻¹` to `-l_0⁻¹`, so that the statement is the same. -/
@[montpellier "140-3, 110"]
theorem exists_form_zHat {A B C D : ZHat} (h1 : A * D - B * C = 1) :
    C + D - B = 1 ↔ ∃ l : GL (Fin 2) ZHat, l.val.det = 1 ∧
      ((l * (rhoG * l * rhoG⁻¹)⁻¹).val = !![A, B; C, D] ∨
        (l * -(epsG (-2) : GL (Fin 2) ZHat) * (rhoG * l * rhoG⁻¹)⁻¹).val = !![A, B; C, D]) := by
  obtain ⟨m, hm, h2⟩ := exists_second_form (R := ZHat)
  rw [exists_commutator_zHat h1]
  constructor
  · rintro ⟨l, hl | hl, h3⟩
    · exact ⟨l, hl, .inl h3⟩
    · have h4 : (m⁻¹).val.det = -1 := by
        have h5 : m.val.det * (m⁻¹).val.det = 1 := by
          rw [← Matrix.det_mul, Units.mul_inv, Matrix.det_one]
        rw [hm] at h5
        linear_combination -h5
      exact ⟨l * m⁻¹, by rw [Units.val_mul, Matrix.det_mul, hl, h4, neg_mul_neg, mul_one],
        .inr (by rw [h2, inv_mul_cancel_right, h3])⟩
  · rintro ⟨l, hl, h3 | h3⟩
    · exact ⟨l, .inl hl, h3⟩
    · exact ⟨l * m, .inr (by rw [Units.val_mul, Matrix.det_mul, hl, hm, one_mul]),
        by rw [← h2, h3]⟩

/-- The elements of `GL(2, 𝔽₂)` that commute with `ρ` are the powers of `ρ`. -/
lemma exists_pow_rho : ∀ z : GL (Fin 2) (ZMod 2), z * (rhoG * z * rhoG⁻¹)⁻¹ = 1 →
    ∃ i : Fin 3, z * rhoG ^ (i : ℕ) = 1 := by decide +kernel

/-- Page 110, the question 3° over `Ẑ` for `ξ ≡ 1` modulo `2`: one can take `λ ≡ 1` modulo `2`. -/
@[montpellier "140-3, 110"]
theorem exists_commutator_zHat_two {A B C D : ZHat} (h1 : A * D - B * C = 1)
    (h2 : C + D - B = 1) (hA : ZHat.toZMod 2 A = 1) (hB : ZHat.toZMod 2 B = 0)
    (hC : ZHat.toZMod 2 C = 0) (hD : ZHat.toZMod 2 D = 1) :
    ∃ l : GL (Fin 2) ZHat, (l.val.det = 1 ∨ l.val.det = -1) ∧ l.val.map (ZHat.toZMod 2) = 1 ∧
      (l * (rhoG * l * rhoG⁻¹)⁻¹).val = !![A, B; C, D] := by
  obtain ⟨l, h4, h3⟩ := (exists_commutator_zHat h1).1 h2
  let f₀ : ZHat →+* ZMod 2 := ZHat.toZMod 2
  let f : GL (Fin 2) ZHat →* GL (Fin 2) (ZMod 2) := Matrix.GeneralLinearGroup.map f₀
  have hf (z : GL (Fin 2) ZHat) : (f z).val = z.val.map f₀ := rfl
  have hr : f rhoG = rhoG := by
    refine Units.ext (Matrix.ext fun i j => ?_)
    rw [hf, rhoG_val, rhoG_val]
    fin_cases i <;> fin_cases j <;> simp
  have h5 : f l * (rhoG * f l * rhoG⁻¹)⁻¹ = 1 := by
    rw [← hr, ← map_inv, ← map_mul, ← map_mul, ← map_inv, ← map_mul]
    refine Units.ext ?_
    rw [hf, h3]
    ext i j
    fin_cases i <;> fin_cases j
    exacts [hA, hB, hC, hD]
  obtain ⟨i, hi⟩ := exists_pow_rho _ h5
  refine ⟨l * rhoG ^ (i : ℕ), ?_, ?_, ?_⟩
  · have h7 : (rhoG : GL (Fin 2) ZHat).val.det = 1 := by
      rw [rhoG_val, Matrix.det_fin_two_of]
      ring
    rwa [Units.val_mul, Matrix.det_mul, Units.val_pow_eq_pow_val, Matrix.det_pow, h7, one_pow,
      mul_one]
  · change (l * rhoG ^ (i : ℕ)).val.map f₀ = 1
    rw [← hf, map_mul, map_pow, hr, hi]
    rfl
  · rw [← h3]
    refine congr_arg Units.val ?_
    have h7 : rhoG * (l * rhoG ^ (i : ℕ)) * rhoG⁻¹ = rhoG * l * rhoG⁻¹ * rhoG ^ (i : ℕ) := by
      have h8 := (Commute.refl (rhoG : GL (Fin 2) ZHat)).pow_right (i : ℕ) |>.inv_left
      rw [mul_assoc, mul_assoc l, ← h8.eq]
      simp only [mul_assoc]
    rw [h7]
    group

/-- Page 110, 2°: the solutions of determinant `1` in `GL(2, Ẑ)` are those for which, at each `ℓ`,
one of the two cases of page 109 holds, `C + D - B = 1` or `ξ = -ρ⁻¹`; the case may vary with
`ℓ`. -/
@[montpellier "140-3, 110"]
theorem isCocycle_zHat_iff (g : GL (Fin 2) ZHat) {A B C D : ZHat} (hg : g.val = !![A, B; C, D])
    (h1 : A * D - B * C = 1) :
    IsCocycle g ↔ ∀ p : Primes, toPadic p (C + D - B) = 1 ∨
      (toPadic p A = -1 ∧ toPadic p B = 1 ∧ toPadic p C = -1 ∧ toPadic p D = 0) := by
  have h2 (p : Primes) : (Matrix.GeneralLinearGroup.map (toPadic p) g).val =
      !![toPadic p A, toPadic p B; toPadic p C, toPadic p D] := by
    change g.val.map (toPadic p) = _
    rw [hg]
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have h1' (p : Primes) : toPadic p A * toPadic p D - toPadic p B * toPadic p C = 1 := by
    rw [← map_mul, ← map_mul, ← map_sub, h1, map_one]
  have h3 : IsCocycle g ↔ ∀ p : Primes,
      IsCocycle (Matrix.GeneralLinearGroup.map (toPadic p) g) := by
    constructor
    · intro h p
      have hr : Matrix.GeneralLinearGroup.map (toPadic p) (rhoG : GL (Fin 2) ZHat) = rhoG := by
        refine Units.ext (Matrix.ext fun i j => ?_)
        change toPadic p ((rhoG : GL (Fin 2) ZHat).val i j) = _
        rw [rhoG_val, rhoG_val]
        fin_cases i <;> fin_cases j <;> simp
      have h4 := congr_arg (Matrix.GeneralLinearGroup.map (toPadic p)) h
      rw [IsCocycle, ← hr]
      simpa only [map_mul, map_inv, map_one] using h4
    · intro h
      have h4 (p : Primes) := (isCocycle_iff_coeff _ (h2 p) (h1' p) rfl).1 (h p)
      refine (isCocycle_iff_coeff g hg h1 rfl).2 ⟨?_, ?_, ?_, ?_⟩ <;>
        refine ZHat.ext_toPadic fun p => ?_
      · simpa only [map_mul, map_sub, map_add, map_pow, map_one, map_zero] using (h4 p).1
      · simpa only [map_mul, map_sub, map_add, map_pow, map_one, map_zero] using (h4 p).2.1
      · simpa only [map_mul, map_sub, map_add, map_pow, map_one, map_zero] using (h4 p).2.2.1
      · simpa only [map_mul, map_sub, map_add, map_pow, map_one, map_neg] using (h4 p).2.2.2
  rw [h3]
  refine forall_congr' fun p => ?_
  rw [isCocycle_iff _ (h2 p) (h1' p), one_pow, one_pow, h2 p, rhoG_inv_val, map_sub, map_add]
  refine (and_iff_right rfl).trans (or_congr Iff.rfl ?_)
  constructor
  · intro h
    exact ⟨by simpa using congr_fun (congr_fun h 0) 0, by simpa using congr_fun (congr_fun h 0) 1,
      by simpa using congr_fun (congr_fun h 1) 0, by simpa using congr_fun (congr_fun h 1) 1⟩
  · rintro ⟨h4, h5, h6, h7⟩
    rw [h4, h5, h6, h7]
    ext i j
    fin_cases i <;> fin_cases j <;> simp

/-- Page 110, the question 3°: a solution `ξ ≡ 1` modulo `2`, of determinant `1`, such that no
`e ξ`, for `e ∈ Ẑ` with `e² = 1` (a sign at each `ℓ`), is of the form `λ ρ(λ)⁻¹` or
`λ (-l_0⁻¹) ρ(λ)⁻¹`, `λ ∈ GL(2, Ẑ)`. It is `-ρ⁻¹` at `ℓ = 3` and `1` at the other `ℓ`. -/
@[montpellier "140-3, 110"]
theorem exists_not_commutator : ∃ g : GL (Fin 2) ZHat, IsCocycle g ∧ g.val.det = 1 ∧
    g.val.map (ZHat.toZMod 2) = 1 ∧ ∀ (l : GL (Fin 2) ZHat) (e : ZHat), e * e = 1 →
      (l * (rhoG * l * rhoG⁻¹)⁻¹).val ≠ e • g.val ∧
        (l * -(epsG (-2) : GL (Fin 2) ZHat) * (rhoG * l * rhoG⁻¹)⁻¹).val ≠ e • g.val := by
  classical
  let q : Primes := ⟨3, Nat.prime_three⟩
  let r : Primes := ⟨2, Nat.prime_two⟩
  obtain ⟨s, hs⟩ := ZHat.exists_toPadic fun p => if p = q then 1 else 0
  have hsq : toPadic q s = 1 := by rw [hs, ite_eq_left rfl]
  have hrq : r ≠ q := fun h => absurd (congr_arg Subtype.val h) (by decide : ¬(2 : ℕ) = 3)
  have hsr : toPadic r s = 0 := by simp [hs, hrq]
  have h1 : s * s = s := ZHat.ext_toPadic fun p => by
    rw [map_mul, hs]
    split_ifs <;> simp
  have h2 : ZHat.toZMod 2 s = 0 := by
    have h3 := ZHat.toZModPow_toPadic 2 1 s
    rw [show toPadic 2 s = 0 from hsr, map_zero] at h3
    exact (ZHat.castHom_toZMod s (m := 2) (n := ZHat.primePow 2 1) (dvd_refl 2)).symm.trans
      ((congr_arg _ h3.symm).trans (map_zero _))
  have hdet : (!![1 - 2 * s, s; -s, 1 - s] : Matrix (Fin 2) (Fin 2) ZHat).det = 1 := by
    rw [Matrix.det_fin_two_of]
    linear_combination 3 * h1
  obtain ⟨g, hg⟩ := (Matrix.isUnit_iff_isUnit_det
    (!![1 - 2 * s, s; -s, 1 - s] : Matrix (Fin 2) (Fin 2) ZHat)).2 (by
    rw [hdet]
    exact isUnit_one)
  have key (l : GL (Fin 2) ZHat) (e : ZHat) (he : e * e = 1) :
      (l * (rhoG * l * rhoG⁻¹)⁻¹).val ≠ e • g.val := by
    intro h
    have h6 : e • g.val = !![e * (1 - 2 * s), e * s; e * -s, e * (1 - s)] := by
      rw [hg]
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    have h4 := congr_arg (toPadic q) (trace_commutator l (h.trans h6))
    have h5 := congr_arg (toPadic q) he
    simp only [map_sub, map_add, map_mul, map_neg, map_one, hsq] at h4 h5
    have h7 : (3 : ℤ_[3]) = 0 := by
      generalize toPadic q e = x at h4 h5
      linear_combination (1 - 2 * x) * h4 - 4 * h5
    norm_num at h7
  obtain ⟨m, -, h7⟩ := exists_second_form (R := ZHat)
  refine ⟨g, ?_, by rw [hg, hdet], ?_, fun l e he => ⟨key l e he, ?_⟩⟩
  · refine (isCocycle_iff_coeff g hg (δ := 1) (t := 1 - 3 * s) ?_ (by ring)).2 ⟨?_, ?_, ?_, ?_⟩
    · linear_combination 3 * h1
    · linear_combination (6 - 9 * s) * h1
    · linear_combination (6 - 9 * s) * h1
    · linear_combination (3 + 9 * s) * h1
    · linear_combination (3 - 18 * s) * h1
  · rw [hg]
    have h3 : ZHat.toZMod 2 (1 - 2 * s) = 1 := by
      rw [map_sub, map_mul, h2, mul_zero, sub_zero, map_one]
    have h4 : ZHat.toZMod 2 (-s) = 0 := by rw [map_neg, h2, neg_zero]
    have h5 : ZHat.toZMod 2 (1 - s) = 1 := by rw [map_sub, h2, sub_zero, map_one]
    ext i j
    fin_cases i <;> fin_cases j
    exacts [h3, h2, h4, h5]
  · rw [h7]
    exact key _ e he

/-! ### Pages 115–117: the multiplier -/

variable {R : Type*} [CommRing R]

/-- Page 115, (99): the coefficients of `ξ = λ l_0⁻¹ ρ(λ)⁻¹`, for `λ = (a, b; c, d)` of determinant
`1`. The last one is `D = 3c² + 3cd + d²`, in (99) and at the top of page 116. As read, the
parenthesis after (101), at the end of page 115, has `D = 3(c² + 3cd + d²`, with one parenthesis not
closed; the value used here is that of (99). -/
@[montpellier "140-3, 115"]
theorem val_second (l : GL (Fin 2) R) {a b c d : R} (hl : l.val = !![a, b; c, d])
    (h : a * d - b * c = 1) : (l * epsG (-2) * (rhoG * l * rhoG⁻¹)⁻¹).val =
      !![3 * a ^ 2 + b ^ 2 + 3 * a * b - 3 * a * c - 2 * a * d - b * c - b * d,
        3 * a * c + 2 * a * d + b * c + b * d;
        -(3 * c ^ 2 + 3 * c * d + d ^ 2) + 3 * a * c + a * d + 2 * b * c + b * d,
        3 * c ^ 2 + 3 * c * d + d ^ 2] := by
  have hi : l⁻¹.val = !![d, -b; -c, a] := by
    rw [Matrix.coe_units_inv, hl, Matrix.inv_def, Matrix.det_fin_two_of, h, Ring.inverse_one,
      one_smul, Matrix.adjugate_fin_two_of]
  rw [show l * epsG (-2) * (rhoG * l * rhoG⁻¹)⁻¹ = l * epsG (-2) * rhoG * l⁻¹ * rhoG⁻¹ by group]
  rw [Units.val_mul, Units.val_mul, Units.val_mul, Units.val_mul, hl, hi, epsG_val, rhoG_val,
    rhoG_inv_val]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Pages 115 and 116, (100): for `ξ = λ l_0⁻¹ ρ(λ)⁻¹`, `det λ = 1`, the matrix
`h_0 = l_0^{-γ} ξ` is symmetric if and only if `(2γ + 1) D = -1`, where `D = 3c² + 3cd + d²`. -/
@[montpellier "140-3, 115"]
theorem symm_iff_second (l : GL (Fin 2) R) {a b c d : R} (γ : R) (hl : l.val = !![a, b; c, d])
    (h : a * d - b * c = 1) :
    ((epsG (-(2 * γ)) * (l * epsG (-2) * (rhoG * l * rhoG⁻¹)⁻¹)).val).IsSymm ↔
      (2 * γ + 1) * (3 * c ^ 2 + 3 * c * d + d ^ 2) = -1 := by
  rw [Units.val_mul, val_second l hl h, epsG_val, Matrix.IsSymm, ← Matrix.ext_iff,
    Fin.forall_fin_two, Fin.forall_fin_two, Fin.forall_fin_two]
  simp only [neg_neg, cons_mul, Nat.succ_eq_add_one, Nat.reduceAdd, vecMul_cons, head_cons,
    one_smul, tail_cons, smul_cons, smul_eq_mul, smul_empty, empty_vecMul, add_zero, add_cons,
    empty_add_empty, Matrix.symm_of, zero_smul, zero_add, empty_mul, coe_rowEquiv, row_of,
    Fin.isValue, transpose_apply, of_apply, cons_val', cons_val_zero, cons_val_fin_one,
    cons_val_one, true_and, and_true]
  constructor
  · rintro ⟨h2, -⟩
    linear_combination -h2 - h
  · intro h2
    exact ⟨by linear_combination -h2 - h, by linear_combination h2 + h⟩

/-- Page 116, (102): if `p (3c² + 3cd + d²) = -1`, then `p ≡ -1` modulo `3`. The reduction modulo
`3` is a homomorphism `f` to `ℤ/3ℤ`. -/
@[montpellier "140-3, 116"]
theorem mod_three_second (f : R →+* ZMod 3) {c d p : R}
    (h : p * (3 * c ^ 2 + 3 * c * d + d ^ 2) = -1) : f p = -1 := by
  have h1 := congr_arg f h
  simp only [map_mul, map_add, map_pow, map_one, map_neg, map_ofNat] at h1
  generalize f p = P at *
  generalize f c = x at *
  generalize f d = y at *
  revert P x y
  decide +kernel

/-- Page 117, (104): `l_0^{-α} ξ l_1^α`, where `l_1^α = (1, 0; 2α, 1)`; the coefficient `D` does not
change. -/
@[montpellier "140-3, 117"]
theorem val_shift (α A B C D : R) :
    (epsG (-(2 * α))).val * !![A, B; C, D] * !![1, 0; 2 * α, 1] =
      !![A + 2 * α * (B + C) + 4 * α ^ 2 * D, B + 2 * α * D; C + 2 * α * D, D] := by
  rw [epsG_val]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Page 117, (103): for `ξ = λ ρ(λ)⁻¹` in `GL(2, Ẑ)`, `det λ = ± 1`, there is a `γ ∈ Ẑ` for which
`h_0 = l_0^{-γ} ξ` is symmetric if and only if `D` is a unit, and `γ` is then unique. -/
@[montpellier "140-3, 117"]
theorem existsUnique_multiplier (l : GL (Fin 2) ZHat) {A B C D : ZHat}
    (hl : l.val.det = 1 ∨ l.val.det = -1)
    (h : (l * (rhoG * l * rhoG⁻¹)⁻¹).val = !![A, B; C, D]) :
    (∃! γ : ZHat, ((epsG (-(2 * γ)) * (l * (rhoG * l * rhoG⁻¹)⁻¹)).val).IsSymm) ↔ IsUnit D := by
  have h1 (γ : ZHat) := (symm_iff l γ (Matrix.eta_fin_two _) rfl hl h).2
  simp only [h1]
  constructor
  · rintro ⟨γ, h2, -⟩
    exact IsUnit.of_mul_eq_one_right _ h2
  · rintro ⟨v, rfl⟩
    obtain ⟨γ, hγ⟩ := ZHat.exists_odd v⁻¹
    refine ⟨γ, show (2 * γ + 1) * (v : ZHat) = 1 by rw [← hγ, Units.inv_mul], fun γ' h2 => ?_⟩
    have h3 : 2 * γ' + 1 = 2 * γ + 1 := (Units.mul_eq_one_iff_eq_inv.1 h2).trans hγ
    exact sub_eq_zero.1 (ZHat.eq_zero_of_two_mul (by linear_combination h3))

end Grothendieck.Folder140_3
