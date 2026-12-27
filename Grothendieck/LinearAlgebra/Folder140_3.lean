/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
import Grothendieck.Attr

/-!
# Folder 140-3, pages 328, 329, 347, 348: `2 × 2` matrices in the « équation des lacets »

Folder 140-3 is the second part of *La Longue Marche à travers la théorie de Galois*,
« Variations sur l'équation des lacets » (his pages 293–650). In § 48 Grothendieck looks for
pairs `(ρ, σ)` of sections of a form of `GL(2)` over a base scheme that satisfy the loop
relation, and he needs a few identities between `2 × 2` matrices. They hold over any commutative
ring `R`, which is how they are stated here (a section over an affine base is a matrix over its
ring of functions); the statements « sur aucune fibre » are taken over a field.

The pages were located through the transcription of KokunoYumeto/grothendieck-longue-marche
(edition 18, AI-produced, checked by no person) and read on the Montpellier facsimile; page
numbers are ours (the archivists'), with Grothendieck's own in parentheses.

## Main results

### The element `ρ` of order 3 modulo the centre (pages 328, 329; his 465–466)

With `ρ = (0 1; v w)` (his normal form, `det ρ = −v`, `Tr ρ = w`):

* `rho_cube`: `ρ³ = (vw, v + w²; v(v + w²), w(2v + w²))`, formula (29);
* `rho_cube_scalar_iff`, `rho_cube_of_scalar`: the « Lemme » of page 328: `ρ³` is a scalar (his
  `ρ̃³ = 1`, in `PGL(2)`) iff `v = −w²`, and then `ρ³ = −w³`;
* `rho_cube_eq_neg_one_iff`: (32), `ρ³ = −1` iff `v = −w²` and `w³ = 1`;
* `corollaire1`: Corollaire 1 of page 329, (33)–(35): of `det ρ = 1`, `Tr ρ = 1`, `ρ³ = −1`, any
  two imply the third, and each pair says `ρ = (0 1; −1 1)`;
* `rho_cube_of_quadratic` and `rho_cube_iff_quadratic_fails`: the struck paragraph of page 329
  (marked « faux » in the margin) derives `ρ³ = −1 ⇔ ρ² − ρ + 1 = 0` from the invertibility of
  `ρ + 1`. One direction holds in any ring; the other fails over `𝔽₇` for `w = 2`, `v = −4`.

### Unipotent sections and elementary projectors (pages 347, 348; his 475)

* `det_one_add`, `trace_one_add`: the margin of page 347, `det(1 + N) = 1 + Tr N + det N` and
  `Tr(1 + N) = 2 + Tr N`;
* `unipotent_iff`: Proposition of page 347, a) ⇔ b): `det ε = 1`, `Tr ε = 2` for `ε = 1 + N` iff
  `det N = Tr N = 0`; `sq_eq_zero_of_unipotent`: then `N² = 0` (Hamilton–Cayley, as in the
  Définition that follows);
* `sq_eq_trace_smul_sub`: Hamilton–Cayley for `2 × 2` matrices, `M² = (Tr M) M − det M`;
* `not_scalar_of_det_trace`, `not_scalar_of_isUnit_discr`: the Remarque of page 348: `det P = 0`,
  `Tr P = 1` force `P` to be non-scalar, and so does an invertible discriminant
  `(Tr ρ)² − 4 det ρ`;
* `idempotent_of_det_trace` and `projector_iff`: Proposition of page 348, a) ⇔ b): over a field,
  `P` non-scalar with `P² = P` iff `det P = 0` and `Tr P = 1` (« projecteurs élémentaires »).

## Not formalised

The forms of `GL(2)` over a scheme (Azumaya algebras of rank 4), regularity on every fibre of a
non-affine base, the conditions c), d) of the two Propositions (lines and Borel subgroups), the
correspondence with Killing pairs, and the conditions on `σ` in (22), which depend on the
notations (7) of the section.

## References

* A. Grothendieck, cote 140-3, pp. 326–329 and 347–348 (his pp. 464–466, 475); located via
  KokunoYumeto/grothendieck-longue-marche, edition 18, `140-3_scan327`–`scan330`,
  `scan348`–`scan349`; `docs/review/folder-140-inventory.md`
-/

@[expose] public section

namespace Grothendieck.Folder140_3

open Matrix

variable {R : Type*} [CommRing R]

/-- Grothendieck's normal form `ρ = (0 1; v w)` of page 328. -/
def rho (v w : R) : Matrix (Fin 2) (Fin 2) R := !![0, 1; v, w]

lemma det_rho (v w : R) : (rho v w).det = -v := by
  simp [rho, det_fin_two]

lemma trace_rho (v w : R) : (rho v w).trace = w := by
  simp [rho, trace_fin_two]

/-- Formula (29) of page 328: the cube of `ρ`. -/
@[montpellier "140-3, 328"]
theorem rho_cube (v w : R) :
    rho v w ^ 3 = !![v * w, v + w ^ 2; v * (v + w ^ 2), w * (2 * v + w ^ 2)] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rho, pow_succ, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- The « Lemme » of page 328: `ρ³` is a scalar (his `ρ̃³ = 1`) iff `v = −w²`. -/
@[montpellier "140-3, 328"]
theorem rho_cube_scalar_iff (v w : R) :
    (∃ c : R, rho v w ^ 3 = c • (1 : Matrix (Fin 2) (Fin 2) R)) ↔ v = -w ^ 2 := by
  rw [rho_cube]
  constructor
  · rintro ⟨c, hc⟩
    have h := congrFun (congrFun hc 0) 1
    simp at h
    linear_combination h
  · intro hv
    refine ⟨-w ^ 3, ?_⟩
    subst hv
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring

/-- The « Lemme » of page 328, (31): when `v = −w²`, `ρ³ = −w³`. -/
@[montpellier "140-3, 328"]
theorem rho_cube_of_scalar (w : R) :
    rho (-w ^ 2) w ^ 3 = (-w ^ 3) • (1 : Matrix (Fin 2) (Fin 2) R) := by
  rw [rho_cube]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- (32) of page 328: `ρ³ = −1` iff `v = −w²` and `w³ = 1`. -/
@[montpellier "140-3, 328"]
theorem rho_cube_eq_neg_one_iff (v w : R) :
    rho v w ^ 3 = -1 ↔ v = -w ^ 2 ∧ w ^ 3 = 1 := by
  constructor
  · intro h
    have hv : v = -w ^ 2 := (rho_cube_scalar_iff v w).1 ⟨-1, by simp [h]⟩
    refine ⟨hv, ?_⟩
    subst hv
    have h00 := congrFun (congrFun (h.symm.trans (rho_cube_of_scalar w)) 0) 0
    simp at h00
    exact h00.symm
  · rintro ⟨rfl, hw⟩
    rw [rho_cube_of_scalar, hw]
    simp

/-- Corollaire 1 of page 329, (33)–(35): of `det ρ = 1`, `Tr ρ = 1`, `ρ³ = −1`, any two are
equivalent to any other two, and to `ρ = (0 1; −1 1)`, i.e. `v = −1`, `w = 1`. -/
@[montpellier "140-3, 329"]
theorem corollaire1 (v w : R) :
    ((rho v w).det = 1 ∧ rho v w ^ 3 = -1 ↔ v = -1 ∧ w = 1) ∧
    ((rho v w).trace = 1 ∧ rho v w ^ 3 = -1 ↔ v = -1 ∧ w = 1) ∧
    ((rho v w).det = 1 ∧ (rho v w).trace = 1 ↔ v = -1 ∧ w = 1) := by
  simp only [det_rho, trace_rho, rho_cube_eq_neg_one_iff]
  refine ⟨⟨fun ⟨hd, hv, hw⟩ => ?_, fun ⟨hv, hw⟩ => ?_⟩,
    ⟨fun ⟨ht, hv, _⟩ => ⟨by rw [hv, ht]; ring, ht⟩, fun ⟨hv, hw⟩ => ?_⟩,
    ⟨fun ⟨hd, ht⟩ => ⟨by linear_combination -hd, ht⟩,
      fun ⟨hv, hw⟩ => ⟨by rw [hv]; ring, hw⟩⟩⟩
  · have hv' : v = -1 := by linear_combination -hd
    refine ⟨hv', ?_⟩
    have hw2 : w ^ 2 = 1 := by linear_combination hv - hv'
    linear_combination hw - w * hw2
  · subst hv hw
    exact ⟨by ring, by ring, by ring⟩
  · subst hv hw
    exact ⟨rfl, by ring, by ring⟩

/-- The identity `ρ³ + 1 = (ρ + 1)(ρ² − ρ + 1)` of the struck paragraph of page 329: the relation
`ρ² − ρ + 1 = 0` implies `ρ³ = −1`, for any square matrix. -/
@[montpellier "140-3, 329"]
theorem rho_cube_of_quadratic {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : Matrix n n R) (h : ρ ^ 2 - ρ + 1 = 0) : ρ ^ 3 = -1 := by
  have : ρ ^ 3 + 1 = (ρ + 1) * (ρ ^ 2 - ρ + 1) := by noncomm_ring
  rw [h, mul_zero] at this
  exact eq_neg_of_add_eq_zero_left this

/-- The struck paragraph of page 329 (margin « faux ») claims `ρ³ = −1 ⇔ ρ² − ρ + 1 = 0`, from
the invertibility of `ρ + 1`. The converse direction fails: over `𝔽₇`, `w = 2` is a cube root of
unity, so `ρ = (0 1; −4 2)` has `ρ³ = −1` by (32), but `Tr ρ = 2 ≠ 1`. -/
@[montpellier "140-3, 329"]
theorem rho_cube_iff_quadratic_fails :
    rho (-4 : ZMod 7) 2 ^ 3 = -1 ∧ rho (-4 : ZMod 7) 2 ^ 2 - rho (-4) 2 + 1 ≠ 0 := by
  refine ⟨(rho_cube_eq_neg_one_iff _ _).2 ⟨by decide, by decide⟩, fun h => ?_⟩
  have key : (rho (-4 : ZMod 7) 2 ^ 2 - rho (-4) 2 + 1 :
      Matrix (Fin 2) (Fin 2) (ZMod 7)) 0 1 = 1 := by decide
  rw [h] at key
  exact absurd key (by decide)

/-! ## Unipotent sections and elementary projectors -/

/-- Hamilton–Cayley for `2 × 2` matrices: `M² = (Tr M) M − det M`. -/
theorem sq_eq_trace_smul_sub (M : Matrix (Fin 2) (Fin 2) R) :
    M * M = M.trace • M - M.det • (1 : Matrix (Fin 2) (Fin 2) R) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, trace_fin_two, det_fin_two] <;> ring

/-- The margin of page 347: `det(1 + N) = 1 + Tr N + det N`. -/
@[montpellier "140-3, 347"]
theorem det_one_add (N : Matrix (Fin 2) (Fin 2) R) :
    (1 + N).det = 1 + N.trace + N.det := by
  simp [det_fin_two, trace_fin_two]
  ring

/-- The margin of page 347: `Tr(1 + N) = 2 + Tr N`. -/
@[montpellier "140-3, 347"]
theorem trace_one_add (N : Matrix (Fin 2) (Fin 2) R) :
    (1 + N).trace = 2 + N.trace := by
  simp [trace_fin_two]

/-- Proposition of page 347, a) ⇔ b): `ε = 1 + N` has `det ε = 1` and `Tr ε = 2` iff
`det N = Tr N = 0`. -/
@[montpellier "140-3, 347"]
theorem unipotent_iff (N : Matrix (Fin 2) (Fin 2) R) :
    (1 + N).det = 1 ∧ (1 + N).trace = 2 ↔ N.det = 0 ∧ N.trace = 0 := by
  rw [det_one_add, trace_one_add]
  constructor
  · rintro ⟨h1, h2⟩
    have ht : N.trace = 0 := by linear_combination h2
    exact ⟨by linear_combination h1 - ht, ht⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by rw [h1, h2]; ring, by rw [h2]; ring⟩

/-- The Définition of page 347: a unipotent `ε = 1 + N` has `N² = 0`. -/
@[montpellier "140-3, 347"]
theorem sq_eq_zero_of_unipotent (N : Matrix (Fin 2) (Fin 2) R)
    (h : (1 + N).det = 1 ∧ (1 + N).trace = 2) : N * N = 0 := by
  obtain ⟨hd, ht⟩ := (unipotent_iff N).1 h
  rw [sq_eq_trace_smul_sub, hd, ht]
  simp

/-- The Remarque of page 348: over a nontrivial ring, `det P = 0` and `Tr P = 1` prevent `P` from
being a scalar `λ` (one would have `λ² = 0` and `2λ = 1`). -/
@[montpellier "140-3, 348"]
theorem not_scalar_of_det_trace [Nontrivial R] (P : Matrix (Fin 2) (Fin 2) R)
    (hd : P.det = 0) (ht : P.trace = 1) (c : R) :
    P ≠ c • (1 : Matrix (Fin 2) (Fin 2) R) := by
  rintro rfl
  have hc : c * c = 0 := by
    rw [← hd]
    simp only [det_smul_of_tower, Fintype.card_fin, det_one, smul_eq_mul, mul_one, sq]
  replace ht : c * 2 = 1 := by
    rw [← ht]
    simp only [trace_smul, trace_one, Fintype.card_fin, Nat.cast_ofNat, smul_eq_mul]
  have : (1 : R) = 0 := by linear_combination -(2 * c + 1) * ht + 4 * hc
  exact one_ne_zero this

/-- The Remarque of page 348, generalised there: if the discriminant `(Tr ρ)² − 4 det ρ` is
invertible, `ρ` is not a scalar. -/
@[montpellier "140-3, 348"]
theorem not_scalar_of_isUnit_discr [Nontrivial R] (ρ : Matrix (Fin 2) (Fin 2) R)
    (h : IsUnit (ρ.trace ^ 2 - 4 * ρ.det)) (c : R) :
    ρ ≠ c • (1 : Matrix (Fin 2) (Fin 2) R) := by
  rintro rfl
  have h0 : (c • (1 : Matrix (Fin 2) (Fin 2) R)).trace ^ 2 -
      4 * (c • (1 : Matrix (Fin 2) (Fin 2) R)).det = 0 := by
    simp
    ring
  rw [h0] at h
  exact not_isUnit_zero h

/-- Proposition of page 348, b) ⇒ `P² = P`, over any commutative ring. -/
@[montpellier "140-3, 348"]
theorem idempotent_of_det_trace (P : Matrix (Fin 2) (Fin 2) R)
    (hd : P.det = 0) (ht : P.trace = 1) : P * P = P := by
  rw [sq_eq_trace_smul_sub, hd, ht]
  simp

/-- Proposition of page 348, a) ⇔ b), over a field (« sur aucune fibre »): `P` is not a scalar
and `P² = P` iff `det P = 0` and `Tr P = 1`. -/
@[montpellier "140-3, 348"]
theorem projector_iff {K : Type*} [Field K] (P : Matrix (Fin 2) (Fin 2) K) :
    ((∀ c : K, P ≠ c • (1 : Matrix (Fin 2) (Fin 2) K)) ∧ P * P = P) ↔
      P.det = 0 ∧ P.trace = 1 := by
  constructor
  · rintro ⟨hns, hP⟩
    have key : (P.trace - 1) • P = P.det • (1 : Matrix (Fin 2) (Fin 2) K) := by
      have := sq_eq_trace_smul_sub P
      rw [hP] at this
      rw [sub_smul, one_smul]
      calc P.trace • P - P = P.trace • P - (P.trace • P - P.det • 1) := by rw [← this]
        _ = P.det • 1 := by abel
    have ht : P.trace = 1 := by
      by_contra ht
      have hne : P.trace - 1 ≠ 0 := sub_ne_zero.2 ht
      apply hns ((P.trace - 1)⁻¹ * P.det)
      rw [mul_smul, ← key, smul_smul, inv_mul_cancel₀ hne, one_smul]
    refine ⟨?_, ht⟩
    rw [ht, sub_self, zero_smul] at key
    have := congrFun (congrFun key 0) 0
    simpa using this.symm
  · rintro ⟨hd, ht⟩
    exact ⟨not_scalar_of_det_trace P hd ht, idempotent_of_det_trace P hd ht⟩

end Grothendieck.Folder140_3
