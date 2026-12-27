/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import Grothendieck.LinearAlgebra.Folder140_3
import Grothendieck.Attr

/-!
# Folder 140-3, pages 353–356: relative position of two sections `ρ`, `σ` of `GL(2)`

Section 2) of § 48, « Position relative de deux sections `ρ`, `σ` ». Grothendieck starts from the
images of `ρ` and `σ` in `PG` and asks when `ε₀ = −σ⁻¹ρ` and `ε₁ = −ρσ⁻¹` are unipotent, regular
and independent; the pair `(ε₀, ε₁)` then gives a pinning (« épinglage ») of `G`, in which `ρ` and
`σ` have the matrices `(0 u; v w)` and `(0 −u; −v u−w)`. The Proposition of pages 354 and 355 gives
six equivalent conditions, two of them numerical.

The pages were located through the transcription of KokunoYumeto/grothendieck-longue-marche
(edition 18, AI-produced, checked by no person) and read on the Montpellier facsimile; page
numbers are ours (the archivists').

## Main results

* `delta_eq_of_conj`, `conj_pg_iff` (page 351): `Δ(ρ̃) = (Tr ρ)²/det ρ` on `PG`, and the
  Proposition on the conjugate sections of `PG`;
* `eps_general_form`, `eps_general_form_iff` (page 353): (26), (27), the matrices of `−σ⁻¹ρ` and
  `−ρσ⁻¹` for `ρ = (0 u; v w)` and `σ = (0 u'; v' w')`, and (28), (29), the conditions on `u'`,
  `v'`, `w'` for them to be `(1 *; 0 1)` and `(1 0; 1 1)`;
* `eps_normal_form` (page 353): in the normal form, `−σ⁻¹ρ = (1 u/v; 0 1)` and
  `−ρσ⁻¹ = (1 0; 1 1)`, over any commutative ring, for `u`, `v` invertible;
* `eps1_eq_conj` (page 354): `ε₁ = σ(ε₀) = ρ(ε₀)`;
* `det_add`, `det_add_of_det_eq` (page 355): `det(σ + ρ) = det σ + det ρ + (det σ) Tr(σ⁻¹ρ)`;
* `tfae_pairs` (pages 354, 355): the Proposition, a) ⇔ b) ⇔ c) ⇔ d) ⇔ e) ⇔ f);
* `projector_unique`, `basis_unique`, `normal_form_unique`, `normal_form_invariants` (pages 354,
  355): the uniqueness statements of the margins, (37), (38) and (39);
* `smul_projector_iff` (page 356): (40), `det Q = 0` and `Tr Q` invertible iff `Q = uP`;
* `corollaire_p356` (page 356, margin): `1, N₀, N₁, P` is a basis of `M₂`, `ρ` and `σ` are the
  combinations `v(N₀ + N₁) + wP` and `−v(N₀ + N₁) + (u − w)P`, they span the same plane as
  `N₀ + N₁` and `P`, and `ρ, σ, N₀, 1` and `ρ, σ, N₁, 1` are bases;
* `corollaire_p356_replace` (page 356, margin): in these two bases one may replace `ρ` or `σ` by
  `P`.

* `eps_swap`, `eps_inv`, `trace_inv_add_inv`, `trace_inv_add_inv_eq_one_iff` (pages 363, 364):
  (59), (61), (62) and (63), the effect of `(ρ, σ) ↦ (σ, ρ)` and `(ρ, σ) ↦ (ρ⁻¹, σ⁻¹)`.

## Hypotheses added to the page

On the page `ρ`, `σ` are sections of a form `G` of `GL(2)` over a base scheme, and « régulier »,
« indépendants » are conditions on every fibre. Here, from `smul_projector_iff` on, the base is a
field `K` and `G` is `GL(2)`: `ρ`, `σ` are invertible matrices, « inversible » means nonzero, an
isomorphism `φ` is taken as one of algebras, that is the conjugation by an invertible matrix `Q`
(this leaves out the automorphism `g ↦ (det g)⁻¹ g` of the group `GL(2)`, which fixes the unipotent
matrices, so that the uniqueness in e) needs it), and its uniqueness is that of `Q` up to a scalar.

## Not formalised

The base scheme and the non-split forms; the pinning of `PG` as such (page 353).
-/

@[expose] public section

namespace Grothendieck.Folder140_3

open Matrix

variable {R : Type*} [CommRing R]

/-- `ε₀ = −σ⁻¹ρ`, page 354. -/
@[montpellier "140-3, 354"]
noncomputable def eps0 (ρ σ : Matrix (Fin 2) (Fin 2) R) : Matrix (Fin 2) (Fin 2) R := -(σ⁻¹ * ρ)

/-- `ε₁ = −ρσ⁻¹`, page 354. -/
@[montpellier "140-3, 354"]
noncomputable def eps1 (ρ σ : Matrix (Fin 2) (Fin 2) R) : Matrix (Fin 2) (Fin 2) R := -(ρ * σ⁻¹)

lemma mul_eps0 {ρ σ : Matrix (Fin 2) (Fin 2) R} (hσ : IsUnit σ.det) : σ * eps0 ρ σ = -ρ := by
  rw [eps0, Matrix.mul_neg, mul_nonsing_inv_cancel_left _ _ hσ]

lemma eps1_mul {ρ σ : Matrix (Fin 2) (Fin 2) R} (hσ : IsUnit σ.det) : eps1 ρ σ * σ = -ρ := by
  rw [eps1, Matrix.neg_mul, nonsing_inv_mul_cancel_right _ _ hσ]

/-- Page 354: `ε₁ = σ(ε₀) = ρ(ε₀)`, the conjugates of `ε₀` by `σ` and by `ρ`. -/
@[montpellier "140-3, 354"]
theorem eps1_eq_conj {ρ σ : Matrix (Fin 2) (Fin 2) R} (hρ : IsUnit ρ.det) (hσ : IsUnit σ.det) :
    eps1 ρ σ = σ * eps0 ρ σ * σ⁻¹ ∧ eps1 ρ σ = ρ * eps0 ρ σ * ρ⁻¹ := by
  constructor
  · rw [mul_eps0 hσ, eps1, Matrix.neg_mul]
  · rw [eps1, eps0, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, Matrix.mul_assoc,
      mul_nonsing_inv _ hρ, Matrix.mul_one]

/-- The computation of page 355: `det(σ + ρ) = det σ + det ρ + (det σ) Tr(σ⁻¹ρ)`. -/
@[montpellier "140-3, 355"]
theorem det_add (ρ σ : Matrix (Fin 2) (Fin 2) R) (hσ : IsUnit σ.det) :
    (σ + ρ).det = σ.det + ρ.det + σ.det * (σ⁻¹ * ρ).trace := by
  have h : σ + ρ = σ * (1 + σ⁻¹ * ρ) := by
    rw [Matrix.mul_add, Matrix.mul_one, mul_nonsing_inv_cancel_left _ _ hσ]
  have h2 : ρ.det = σ.det * (σ⁻¹ * ρ).det := by
    rw [← det_mul, mul_nonsing_inv_cancel_left _ _ hσ]
  rw [h, det_mul, det_one_add, h2]
  ring

/-- The last formula of page 355: if `det σ = det ρ`, then
`det(σ + ρ) = det σ (2 + Tr(σ⁻¹ρ))`. -/
@[montpellier "140-3, 355"]
theorem det_add_of_det_eq (ρ σ : Matrix (Fin 2) (Fin 2) R) (hσ : IsUnit σ.det)
    (h : σ.det = ρ.det) : (σ + ρ).det = σ.det * (2 + (σ⁻¹ * ρ).trace) := by
  rw [det_add ρ σ hσ, ← h]
  ring

/-! ## The normal form (26)–(31) of page 353 -/

/-- (26), (27) of page 353: for `ρ = (0 u; v w)`, `σ = (0 u'; v' w')`, with `u`, `v`, `u'`, `v'`
invertible (only `u'` and `v'` are used),
`−σ⁻¹ρ = (−v/v' (uw' − wu')/(u'v'); 0 −u/u')` and `−ρσ⁻¹ = (−u/u' 0; (vw' − wv')/(u'v') −v/v')`. -/
@[montpellier "140-3, 353"]
theorem eps_general_form (u v w w' : R) (u' v' : Rˣ) :
    eps0 !![0, u; v, w] !![0, (u' : R); (v' : R), w'] =
      !![-(v * ↑v'⁻¹), (u * w' - w * u') * (↑u'⁻¹ * ↑v'⁻¹); 0, -(u * ↑u'⁻¹)] ∧
    eps1 !![0, u; v, w] !![0, (u' : R); (v' : R), w'] =
      !![-(u * ↑u'⁻¹), 0; (v * w' - w * v') * (↑u'⁻¹ * ↑v'⁻¹), -(v * ↑v'⁻¹)] := by
  have hd : (!![0, (u' : R); (v' : R), w']).det = -(u' * v') := by
    rw [det_fin_two_of]
    ring
  have hσ : IsUnit (!![0, (u' : R); (v' : R), w']).det := hd ▸ (u' * v').isUnit.neg
  have hi := (Matrix.isUnit_iff_isUnit_det _).2 hσ
  have hu : (u' : R) * ↑u'⁻¹ = 1 := u'.mul_inv
  have hv : (v' : R) * ↑v'⁻¹ = 1 := v'.mul_inv
  constructor
  · apply hi.mul_left_cancel
    rw [mul_eps0 hσ]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination -u * hu
    · linear_combination -v * hv
    · linear_combination (w * u' - u * w') * ↑u'⁻¹ * hv + w * hu
  · apply hi.mul_right_cancel
    rw [eps1_mul hσ]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination (w * v' - v * w') * ↑v'⁻¹ * hu + w * hv

/-- (28), (29) of page 353: in the situation of (26), the matrix `−σ⁻¹ρ` has the form `(1 *; 0 1)`
and `−ρσ⁻¹` is `(1 0; 1 1)` if and only if `u' = −u`, `v' = −v` and `w + w' = u`. -/
@[montpellier "140-3, 353"]
theorem eps_general_form_iff (u v w w' : R) (u' v' : Rˣ) :
    ((∃ t, eps0 !![0, u; v, w] !![0, (u' : R); (v' : R), w'] = !![1, t; 0, 1]) ∧
      eps1 !![0, u; v, w] !![0, (u' : R); (v' : R), w'] = !![1, 0; 1, 1]) ↔
    (u' : R) = -u ∧ (v' : R) = -v ∧ w + w' = u := by
  obtain ⟨h0, h1⟩ := eps_general_form u v w w' u' v'
  have hu : (u' : R) * ↑u'⁻¹ = 1 := u'.mul_inv
  have hv : (v' : R) * ↑v'⁻¹ = 1 := v'.mul_inv
  rw [h0, h1]
  constructor
  · rintro ⟨-, h⟩
    have e1 : -(u * ↑u'⁻¹ : R) = 1 := by simpa using congrFun (congrFun h 0) 0
    have e2 : -(v * ↑v'⁻¹ : R) = 1 := by simpa using congrFun (congrFun h 1) 1
    have e3 : (v * w' - w * v') * (↑u'⁻¹ * ↑v'⁻¹ : R) = 1 := by
      simpa using congrFun (congrFun h 1) 0
    have f1 : (u' : R) = -u := by linear_combination -(u' : R) * e1 - u * hu
    have f2 : (v' : R) = -v := by linear_combination -(v' : R) * e2 - v * hv
    refine ⟨f1, f2, ?_⟩
    have f3 : v * w' - w * v' = u' * v' := by
      linear_combination (u' : R) * v' * e3 - (v * w' - w * v') * (v' * ↑v'⁻¹) * hu -
        (v * w' - w * v') * hv
    have f4 : (v' : R) * (w + w') = v' * u := by
      linear_combination -f3 + w' * f2 - v' * f1
    exact v'.isUnit.mul_left_cancel f4
  · rintro ⟨f1, f2, f3⟩
    have e1 : -(u * ↑u'⁻¹ : R) = 1 := by linear_combination hu - ↑u'⁻¹ * f1
    have e2 : -(v * ↑v'⁻¹ : R) = 1 := by linear_combination hv - ↑v'⁻¹ * f2
    have e3 : (v * w' - w * v') * (↑u'⁻¹ * ↑v'⁻¹ : R) = 1 := by
      have f5 : v * w' - w * v' = u' * v' := by
        linear_combination -w * f2 + v * f3 - v' * f1 + u * f2
      rw [f5]
      linear_combination v' * ↑v'⁻¹ * hu + hv
    rw [e1, e2, e3]
    exact ⟨⟨_, rfl⟩, rfl⟩

/-- (31) of page 353 and (35), (38) of page 355: for `ρ = (0 u; v w)`, `σ = (0 −u; −v u−w)`, `u`
and `v` invertible, `−σ⁻¹ρ = (1 u/v; 0 1)` and `−ρσ⁻¹ = (1 0; 1 1)`. -/
@[montpellier "140-3, 353"]
theorem eps_normal_form (u v : Rˣ) (w : R) :
    eps0 !![0, (u : R); v, w] !![0, -(u : R); -(v : R), u - w] = !![1, (u : R) * (↑v⁻¹ : R); 0, 1] ∧
    eps1 !![0, (u : R); v, w] !![0, -(u : R); -(v : R), u - w] = !![1, 0; 1, 1] := by
  have hd : (!![0, -(u : R); -(v : R), u - w]).det = -(u * v) := by
    rw [det_fin_two_of]
    ring
  have hσ : IsUnit (!![0, -(u : R); -(v : R), u - w]).det := hd ▸ (u * v).isUnit.neg
  have hu := (Matrix.isUnit_iff_isUnit_det _).2 hσ
  have hv : (v : R) * (u * ↑v⁻¹) = u := by rw [mul_left_comm, Units.mul_inv, mul_one]
  constructor
  · apply hu.mul_left_cancel
    rw [mul_eps0 hσ]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hv]
    ring
  · apply hu.mul_right_cancel
    rw [eps1_mul hσ]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    ring

section Field

variable {K : Type*} [Field K]

/-- (40) of page 356: `det Q = 0` and `Tr Q` invertible iff `Q = uP` with `P` an elementary
projector (`det P = 0`, `Tr P = 1`, see `projector_iff`) and `u` invertible. -/
@[montpellier "140-3, 356"]
theorem smul_projector_iff (Q : Matrix (Fin 2) (Fin 2) K) :
    Q.det = 0 ∧ Q.trace ≠ 0 ↔
      ∃ (P : Matrix (Fin 2) (Fin 2) K) (u : K), (P.det = 0 ∧ P.trace = 1) ∧ u ≠ 0 ∧ Q = u • P := by
  constructor
  · rintro ⟨hd, ht⟩
    refine ⟨Q.trace⁻¹ • Q, Q.trace, ⟨?_, ?_⟩, ht, ?_⟩
    · rw [det_smul, hd, mul_zero]
    · rw [trace_smul, smul_eq_mul, inv_mul_cancel₀ ht]
    · rw [smul_smul, mul_inv_cancel₀ ht, one_smul]
  · rintro ⟨P, u, ⟨hd, ht⟩, hu, rfl⟩
    rw [det_smul, hd, trace_smul, ht, mul_zero, smul_eq_mul, mul_one]
    exact ⟨rfl, hu⟩

/-- The margin of page 354: in (34) `P` and `u` are unique, `u = Tr(σ + ρ)`,
`P = u⁻¹(σ + ρ)`. -/
@[montpellier "140-3, 354"]
theorem projector_unique {Q P : Matrix (Fin 2) (Fin 2) K} {u : K} (ht : P.trace = 1) (hu : u ≠ 0)
    (h : Q = u • P) : u = Q.trace ∧ P = Q.trace⁻¹ • Q := by
  have : Q.trace = u := by rw [h, trace_smul, ht, smul_eq_mul, mul_one]
  rw [this, h, smul_smul, inv_mul_cancel₀ hu, one_smul]
  exact ⟨rfl, rfl⟩

lemma isUnit_of_det {Q : Matrix (Fin 2) (Fin 2) K} (hQ : Q.det ≠ 0) : IsUnit Q :=
  (Matrix.isUnit_iff_isUnit_det Q).2 (isUnit_iff_ne_zero.2 hQ)

/-- `Q⁻¹MQ`, the matrix of `M` in the basis of the columns of `Q`. -/
lemma mul_conj {Q : Matrix (Fin 2) (Fin 2) K} (hQ : Q.det ≠ 0) (M : Matrix (Fin 2) (Fin 2) K) :
    Q * (Q⁻¹ * M * Q) = M * Q := by
  rw [Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.2 hQ)]

lemma det_of_conj {Q M C : Matrix (Fin 2) (Fin 2) K} (hQ : Q.det ≠ 0) (h : M * Q = Q * C) :
    M.det = C.det := by
  have := congrArg Matrix.det h
  rw [det_mul, det_mul, mul_comm] at this
  exact mul_left_cancel₀ hQ this

lemma trace_of_conj {Q M C : Matrix (Fin 2) (Fin 2) K} (hQ : Q.det ≠ 0) (h : M * Q = Q * C) :
    M.trace = C.trace := by
  rw [eq_conj_of_mul_eq hQ h, trace_mul_comm, ← Matrix.mul_assoc,
    nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hQ), Matrix.one_mul]

/-- a) ⇒ b), (32 c): if `N₀` is nilpotent `≠ 0` and `N₀`, `N₁` are not proportional, then
`Tr(σ + ρ) ≠ 0`. -/
lemma trace_add_ne_zero {ρ σ : Matrix (Fin 2) (Fin 2) K} (hσ : σ.det ≠ 0)
    (hN : (eps0 ρ σ - 1).det = 0 ∧ (eps0 ρ σ - 1).trace = 0)
    (hi : LinearIndependent K ![eps0 ρ σ - 1, eps1 ρ σ - 1]) : (σ + ρ).trace ≠ 0 := by
  have hσ' := isUnit_iff_ne_zero.2 hσ
  set N₀ := eps0 ρ σ - 1 with hN₀
  set N₁ := eps1 ρ σ - 1 with hN₁
  have h1 : N₁ * σ = σ * N₀ := by
    rw [hN₀, hN₁, Matrix.sub_mul, Matrix.mul_sub, eps1_mul hσ', mul_eps0 hσ', Matrix.one_mul,
      Matrix.mul_one]
  have h2 : σ + ρ = -(σ * N₀) := by
    rw [hN₀, Matrix.mul_sub, mul_eps0 hσ', Matrix.mul_one]
    abel
  have hns : ∀ c : K, N₀ ≠ c • (1 : Matrix (Fin 2) (Fin 2) K) := by
    intro c hc
    have h0 := hi.ne_zero 0
    have hd := hN.1
    rw [hc, det_smul, det_one, mul_one, Fintype.card_fin, sq_eq_zero_iff] at hd
    rw [hd, zero_smul] at hc
    exact h0 hc
  have hE : ∀ c : K, !![0, 1; 0, 0] ≠ c • (1 : Matrix (Fin 2) (Fin 2) K) := by
    intro c hc
    have := congrFun (congrFun hc 0) 1
    simp at this
  obtain ⟨Q, hQ, hQN⟩ := (conj_iff !![0, 1; 0, 0] N₀ hE).2
    ⟨hns, by rw [hN.1]; simp, by rw [hN.2]; simp [trace_fin_two]⟩
  obtain ⟨s, hsQ⟩ : ∃ s, σ * Q = Q * s := ⟨_, (mul_conj hQ σ).symm⟩
  have ht : (σ * N₀).trace = s 1 0 := by
    have : σ * N₀ * Q = Q * (s * !![0, 1; 0, 0]) := by
      rw [Matrix.mul_assoc, hQN, ← Matrix.mul_assoc, hsQ, Matrix.mul_assoc]
    rw [trace_of_conj hQ this]
    simp [trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  rw [h2, trace_neg, ht, neg_ne_zero]
  intro h0
  have hds : s 0 0 * s 1 1 ≠ 0 := by
    have := det_of_conj hQ hsQ
    rw [det_fin_two s, h0, mul_zero, sub_zero] at this
    rwa [← this]
  have key : s 1 1 • N₁ = s 0 0 • N₀ := by
    apply (isUnit_of_det (Q := σ * Q) (by rw [det_mul]; exact mul_ne_zero hσ hQ)).mul_right_cancel
    have e1 : N₁ * (σ * Q) = Q * (s * !![0, 1; 0, 0]) := by
      rw [← Matrix.mul_assoc, h1, Matrix.mul_assoc, hQN, ← Matrix.mul_assoc, hsQ,
        Matrix.mul_assoc]
    have e2 : N₀ * (σ * Q) = Q * (!![0, 1; 0, 0] * s) := by
      rw [hsQ, ← Matrix.mul_assoc, hQN, Matrix.mul_assoc]
    have e3 : s * !![0, 1; 0, 0] = s 0 0 • !![0, 1; 0, 0] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, h0]
    have e4 : !![0, 1; 0, 0] * s = s 1 1 • !![0, 1; 0, 0] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, h0]
    rw [Matrix.smul_mul, Matrix.smul_mul, e1, e2, e3, e4, Matrix.mul_smul, Matrix.mul_smul,
      smul_comm]
  have := (LinearIndependent.pair_iff.1 hi) (s 0 0) (-s 1 1) (by
    rw [neg_smul, key, add_neg_cancel])
  exact left_ne_zero_of_mul hds this.1

/-- d) ⇒ f): if `det σ = det ρ` and `σ + ρ = uP`, there is a basis in which `ρ = (0 u; v w)` and
`σ = (0 −u; −v u−w)`. -/
lemma exists_normal_form {ρ σ P : Matrix (Fin 2) (Fin 2) K} {u : K} (hρ : ρ.det ≠ 0)
    (hd : σ.det = ρ.det) (hP : P.det = 0 ∧ P.trace = 1) (hu : u ≠ 0) (h : σ + ρ = u • P) :
    ∃ (Q : Matrix (Fin 2) (Fin 2) K) (v w : K), Q.det ≠ 0 ∧ v ≠ 0 ∧
      ρ * Q = Q * !![0, u; v, w] ∧ σ * Q = Q * !![0, -u; -v, u - w] := by
  have hD : ∀ c : K, !![0, 0; 0, 1] ≠ c • (1 : Matrix (Fin 2) (Fin 2) K) := by
    intro c hc
    have h1 : (0 : K) = c := by simpa using congrFun (congrFun hc 0) 0
    have h2 : (1 : K) = c := by simpa using congrFun (congrFun hc 1) 1
    exact one_ne_zero (h2.trans h1.symm)
  obtain ⟨Q, hQ, hPQ⟩ := (conj_iff !![0, 0; 0, 1] P hD).2
    ⟨not_scalar_of_det_trace P hP.1 hP.2, by rw [hP.1]; simp, by rw [hP.2]; simp [trace_fin_two]⟩
  obtain ⟨r, hrQ⟩ : ∃ r, ρ * Q = Q * r := ⟨_, (mul_conj hQ ρ).symm⟩
  have hsQ : σ * Q = Q * (u • !![0, 0; 0, 1] - r) := by
    rw [eq_sub_of_add_eq h, Matrix.sub_mul, Matrix.mul_sub, hrQ, Matrix.smul_mul, hPQ,
      Matrix.mul_smul]
  have hdr := det_of_conj hQ hrQ
  have hds := det_of_conj hQ hsQ
  rw [det_fin_two r] at hdr
  have h00 : r 0 0 = 0 := by
    have hu' : (u • !![0, 0; 0, 1] - r).det = r 0 0 * r 1 1 - r 0 1 * r 1 0 - r 0 0 * u := by
      simp [det_fin_two]
      ring
    rw [hu'] at hds
    have : r 0 0 * u = 0 := by linear_combination hds - hdr - hd
    exact (mul_eq_zero.1 this).resolve_right hu
  rw [h00, zero_mul, zero_sub] at hdr
  have h01 : r 0 1 ≠ 0 := by
    intro h0
    rw [h0, zero_mul, neg_zero] at hdr
    exact hρ hdr
  have h10 : r 1 0 ≠ 0 := by
    intro h0
    rw [h0, mul_zero, neg_zero] at hdr
    exact hρ hdr
  refine ⟨Q * !![1, 0; 0, u * (r 0 1)⁻¹], r 1 0 * r 0 1 * u⁻¹, r 1 1, ?_, ?_, ?_, ?_⟩
  · rw [det_mul, det_fin_two_of]
    simp [hQ, hu, h01]
  · simp [h10, h01, hu]
  · rw [← Matrix.mul_assoc, hrQ, Matrix.mul_assoc, Matrix.mul_assoc]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, h00] <;> field_simp
  · rw [← Matrix.mul_assoc, hsQ, Matrix.mul_assoc, Matrix.mul_assoc]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, h00] <;> field_simp

/-- `ε₀` and `ε₁` in a basis `Q` where `ρ`, `σ` have matrices `r`, `s`. -/
lemma eps_conj {Q ρ σ r s : Matrix (Fin 2) (Fin 2) K} (hQ : Q.det ≠ 0) (hσ : σ.det ≠ 0)
    (hr : ρ * Q = Q * r) (hs : σ * Q = Q * s) :
    eps0 ρ σ * Q = Q * eps0 r s ∧ eps1 ρ σ * Q = Q * eps1 r s := by
  have hs' : s.det ≠ 0 := det_of_conj hQ hs ▸ hσ
  have uσ := isUnit_iff_ne_zero.2 hσ
  have us := isUnit_iff_ne_zero.2 hs'
  constructor
  · apply (isUnit_of_det hσ).mul_left_cancel
    rw [← Matrix.mul_assoc, mul_eps0 uσ, ← Matrix.mul_assoc, hs, Matrix.mul_assoc, mul_eps0 us,
      Matrix.neg_mul, Matrix.mul_neg, hr]
  · apply (isUnit_of_det hs').mul_right_cancel
    rw [Matrix.mul_assoc, ← hs, ← Matrix.mul_assoc, eps1_mul uσ, Matrix.mul_assoc, eps1_mul us,
      Matrix.neg_mul, Matrix.mul_neg, hr]

/-- f) ⇒ e), with (38) of page 355: in the basis of (36), `ε₀ = (1 u/v; 0 1)` and
`ε₁ = (1 0; 1 1)`. -/
@[montpellier "140-3, 355"]
theorem eps_of_normal_form {Q ρ σ : Matrix (Fin 2) (Fin 2) K} {u v w : K} (hQ : Q.det ≠ 0)
    (hσ : σ.det ≠ 0) (hr : ρ * Q = Q * !![0, u; v, w])
    (hs : σ * Q = Q * !![0, -u; -v, u - w]) :
    eps0 ρ σ * Q = Q * !![1, u / v; 0, 1] ∧ eps1 ρ σ * Q = Q * !![1, 0; 1, 1] := by
  have hd := det_of_conj hQ hs
  rw [det_fin_two_of] at hd
  have hu : u ≠ 0 := by
    rintro rfl
    exact hσ (by rw [hd]; ring)
  have hv : v ≠ 0 := by
    rintro rfl
    exact hσ (by rw [hd]; ring)
  have h := eps_normal_form (Units.mk0 u hu) (Units.mk0 v hv) w
  rw [Units.val_mk0, Units.val_mk0, Units.val_inv_eq_inv_val, Units.val_mk0, ← div_eq_mul_inv] at h
  have h' := eps_conj hQ hσ hr hs
  rw [h.1, h.2] at h'
  exact h'

/-- Two matrices are linearly independent if their products by `Q` are `Q` times two linearly
independent matrices. -/
lemma linearIndependent_of_conj {n : ℕ} {Q : Matrix (Fin 2) (Fin 2) K} (hQ : Q.det ≠ 0)
    {X Y : Fin n → Matrix (Fin 2) (Fin 2) K} (h : ∀ i, X i * Q = Q * Y i)
    (hY : LinearIndependent K Y) : LinearIndependent K X := by
  rw [Fintype.linearIndependent_iff] at hY ⊢
  intro g hg
  apply hY g
  apply (isUnit_of_det hQ).mul_left_cancel
  rw [Matrix.mul_zero, Finset.mul_sum, ← Matrix.zero_mul Q, ← hg, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by rw [Matrix.mul_smul, Matrix.smul_mul, h i]

/-- e) ⇒ a): if `ε₁ = (1 0; 1 1)` and `ε₀ = (1 t; 0 1)` in some basis, then `ε₀` is unipotent and
regular, and `N₀`, `N₁` are not proportional. The page leaves `t` undetermined; `t ≠ 0` because
`ε₀` is conjugate to `ε₁`. -/
lemma unipotent_of_basis {Q ρ σ : Matrix (Fin 2) (Fin 2) K} {t : K} (hρ : ρ.det ≠ 0)
    (hσ : σ.det ≠ 0) (hQ : Q.det ≠ 0) (h1 : eps1 ρ σ * Q = Q * !![1, 0; 1, 1])
    (h0 : eps0 ρ σ * Q = Q * !![1, t; 0, 1]) :
    t ≠ 0 ∧ (eps0 ρ σ - 1) * Q = Q * !![0, t; 0, 0] ∧ (eps1 ρ σ - 1) * Q = Q * !![0, 0; 1, 0] := by
  have e0 : (!![1, t; 0, 1] : Matrix (Fin 2) (Fin 2) K) = !![0, t; 0, 0] + 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have e1 : (!![1, 0; 1, 1] : Matrix (Fin 2) (Fin 2) K) = !![0, 0; 1, 0] + 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl
    have hone : (!![1, 0; 0, 1] : Matrix (Fin 2) (Fin 2) K) = 1 := one_fin_two.symm
    have h0' : eps0 ρ σ = 1 := by
      apply (isUnit_of_det hQ).mul_right_cancel
      rw [h0, hone, Matrix.mul_one, Matrix.one_mul]
    have h1' : eps1 ρ σ = 1 := by
      rw [(eps1_eq_conj (isUnit_iff_ne_zero.2 hρ) (isUnit_iff_ne_zero.2 hσ)).1, h0',
        Matrix.mul_one, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hσ)]
    rw [h1', Matrix.one_mul] at h1
    have := (isUnit_of_det hQ).mul_left_cancel ((Matrix.mul_one Q).trans h1)
    simpa using congrFun (congrFun this 1) 0
  · rw [Matrix.sub_mul, h0, e0, Matrix.mul_add, Matrix.mul_one, Matrix.one_mul,
      add_sub_cancel_right]
  · rw [Matrix.sub_mul, h1, e1, Matrix.mul_add, Matrix.mul_one, Matrix.one_mul,
      add_sub_cancel_right]

/-- **Proposition of pages 354 and 355**, over a field and for the split group `GL(2)`. For `ρ`,
`σ` invertible, `ε₀ = −σ⁻¹ρ = 1 + N₀`, `ε₁ = −ρσ⁻¹ = 1 + N₁`, the following are equivalent:

* a) `ε₀` is unipotent and regular (`N₀` nilpotent and nonzero), and `N₀`, `N₁` are not
  proportional;
* b) (32) `det σ = det ρ`, `Tr σ⁻¹ρ = −2`, `Tr(σ + ρ)` is invertible;
* c) (33) `det σ = det ρ`, `det(σ + ρ) = 0`, `Tr(σ + ρ)` is invertible;
* d) `det σ = det ρ` and (34) `σ + ρ = uP`, `P` an elementary projector and `u` invertible;
* e) (35) in some basis `ε₁ = (1 0; 1 1)` and `ε₀ = (1 t; 0 1)`, `t` not specified;
* f) (36) in some basis `ρ = (0 u; v w)`, `σ = (0 u'; v' w')` with `u + u' = v + v' = 0` and
  `w + w' = u`.

An isomorphism `φ : GL(2) ≃ G` is here the conjugation by an invertible matrix `Q`, whose columns
are the basis. -/
@[montpellier "140-3, 354"]
theorem tfae_pairs {ρ σ : Matrix (Fin 2) (Fin 2) K} (hρ : ρ.det ≠ 0) (hσ : σ.det ≠ 0) :
    List.TFAE [
      (IsNilpotent (eps0 ρ σ - 1) ∧ eps0 ρ σ - 1 ≠ 0) ∧
        LinearIndependent K ![eps0 ρ σ - 1, eps1 ρ σ - 1],
      σ.det = ρ.det ∧ (σ⁻¹ * ρ).trace = -2 ∧ (σ + ρ).trace ≠ 0,
      σ.det = ρ.det ∧ (σ + ρ).det = 0 ∧ (σ + ρ).trace ≠ 0,
      σ.det = ρ.det ∧ ∃ (P : Matrix (Fin 2) (Fin 2) K) (u : K),
        (P.det = 0 ∧ P.trace = 1) ∧ u ≠ 0 ∧ σ + ρ = u • P,
      ∃ (Q : Matrix (Fin 2) (Fin 2) K) (t : K), Q.det ≠ 0 ∧
        eps1 ρ σ * Q = Q * !![1, 0; 1, 1] ∧ eps0 ρ σ * Q = Q * !![1, t; 0, 1],
      ∃ (Q : Matrix (Fin 2) (Fin 2) K) (u v w u' v' w' : K), Q.det ≠ 0 ∧
        (ρ * Q = Q * !![0, u; v, w] ∧ σ * Q = Q * !![0, u'; v', w']) ∧
        u + u' = 0 ∧ v + v' = 0 ∧ w + w' = u] := by
  have hσ' := isUnit_iff_ne_zero.2 hσ
  tfae_have 1 → 2 := by
    rintro ⟨⟨hn, -⟩, hi⟩
    have hN : (eps0 ρ σ - 1).det = 0 ∧ (eps0 ρ σ - 1).trace = 0 := by
      refine ⟨?_, ?_⟩
      · obtain ⟨k, hk⟩ := hn
        apply eq_zero_of_pow_eq_zero (n := k)
        rw [← det_pow, hk, det_zero]
      · exact isNilpotent_iff_eq_zero.1 (Matrix.isNilpotent_trace_of_isNilpotent hn)
    have h := (unipotent_iff (eps0 ρ σ - 1)).2 hN
    rw [add_sub_cancel] at h
    refine ⟨?_, ?_, trace_add_ne_zero hσ hN hi⟩
    · have h2 := congrArg Matrix.det (mul_eps0 (ρ := ρ) hσ')
      rw [det_mul, h.1, mul_one, det_neg] at h2
      simpa using h2
    · rw [← h.2, eps0, trace_neg, neg_neg]
  tfae_have 2 ↔ 3 := by
    refine and_congr_right fun hd => and_congr_left fun _ => ?_
    rw [det_add_of_det_eq ρ σ hσ' hd, mul_eq_zero, or_iff_right hσ, add_comm,
      eq_neg_iff_add_eq_zero]
  tfae_have 3 ↔ 4 := and_congr_right fun _ => smul_projector_iff _
  tfae_have 4 → 6 := by
    rintro ⟨hd, P, u, hP, hu, h⟩
    obtain ⟨Q, v, w, hQ, -, h1, h2⟩ := exists_normal_form hρ hd hP hu h
    exact ⟨Q, u, v, w, -u, -v, u - w, hQ, ⟨h1, h2⟩, add_neg_cancel _, add_neg_cancel _,
      add_sub_cancel _ _⟩
  tfae_have 6 → 5 := by
    rintro ⟨Q, u, v, w, u', v', w', hQ, ⟨h1, h2⟩, hu, hv, hw⟩
    obtain rfl : u' = -u := (neg_eq_of_add_eq_zero_right hu).symm
    obtain rfl : v' = -v := (neg_eq_of_add_eq_zero_right hv).symm
    obtain rfl : w' = u - w := eq_sub_of_add_eq' hw
    have h := eps_of_normal_form hQ hσ h1 h2
    exact ⟨Q, u / v, hQ, h.2, h.1⟩
  tfae_have 5 → 1 := by
    rintro ⟨Q, t, hQ, h1, h0⟩
    obtain ⟨ht, e0, e1⟩ := unipotent_of_basis hρ hσ hQ h1 h0
    have hi : LinearIndependent K ![eps0 ρ σ - 1, eps1 ρ σ - 1] := by
      apply linearIndependent_of_conj hQ (Y := ![!![0, t; 0, 0], !![0, 0; 1, 0]])
      · intro i
        fin_cases i
        · exact e0
        · exact e1
      · rw [LinearIndependent.pair_iff]
        intro a b hab
        have h01 : a * t = 0 := by simpa using congrFun (congrFun hab 0) 1
        have h10 : b = 0 := by simpa using congrFun (congrFun hab 1) 0
        exact ⟨(mul_eq_zero.1 h01).resolve_right ht, h10⟩
    refine ⟨⟨⟨2, ?_⟩, hi.ne_zero 0⟩, hi⟩
    apply (isUnit_of_det hQ).mul_right_cancel
    rw [sq, Matrix.mul_assoc, e0, ← Matrix.mul_assoc, e0, Matrix.mul_assoc, Matrix.zero_mul]
    have : (!![0, t; 0, 0] * !![0, t; 0, 0] : Matrix (Fin 2) (Fin 2) K) = 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    rw [this, Matrix.mul_zero]
  tfae_finish

/-- The margin of page 355: the isomorphism `φ` of e) is unique, that is `Q` is unique up to a
scalar; and `t` is unique. The hypothesis `t ≠ 0` always holds in the situation of e)
(`unipotent_of_basis`). -/
@[montpellier "140-3, 355"]
theorem basis_unique {E₀ E₁ Q Q' : Matrix (Fin 2) (Fin 2) K} {t t' : K} (hQ : Q.det ≠ 0)
    (hQ' : Q'.det ≠ 0) (ht : t ≠ 0) (h1 : E₁ * Q = Q * !![1, 0; 1, 1])
    (h0 : E₀ * Q = Q * !![1, t; 0, 1]) (h1' : E₁ * Q' = Q' * !![1, 0; 1, 1])
    (h0' : E₀ * Q' = Q' * !![1, t'; 0, 1]) : t' = t ∧ ∃ c : K, c ≠ 0 ∧ Q' = c • Q := by
  obtain ⟨A, hA⟩ : ∃ A, Q' = Q * A :=
    ⟨Q⁻¹ * Q', by rw [mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.2 hQ)]⟩
  subst hA
  have k1 : !![1, 0; 1, 1] * A = A * !![1, 0; 1, 1] := by
    apply (isUnit_of_det hQ).mul_left_cancel
    rw [← Matrix.mul_assoc, ← h1, Matrix.mul_assoc, h1', Matrix.mul_assoc]
  have k0 : !![1, t; 0, 1] * A = A * !![1, t'; 0, 1] := by
    apply (isUnit_of_det hQ).mul_left_cancel
    rw [← Matrix.mul_assoc, ← h0, Matrix.mul_assoc, h0', Matrix.mul_assoc]
  have a01 : A 0 1 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun k1 0) 0
  have a11 : A 0 0 = A 1 1 := by
    have : A 0 0 + A 1 0 = A 1 0 + A 1 1 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun k1 1) 0
    linear_combination this
  have a10 : A 1 0 = 0 := by
    have : t = 0 ∨ A 1 0 = 0 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun k0 0) 0
    exact this.resolve_left ht
  have hA : A = A 1 1 • (1 : Matrix (Fin 2) (Fin 2) K) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [a01, a11, a10]
  have hc : A 1 1 ≠ 0 := by
    intro h
    rw [h, zero_smul] at hA
    rw [hA, Matrix.mul_zero] at hQ'
    exact hQ' (by simp)
  refine ⟨?_, A 1 1, hc, ?_⟩
  · have : t * A 1 1 = A 1 1 * t' := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two, a01, a11] using congrFun (congrFun k0 0) 1
    rw [mul_comm] at this
    exact (mul_left_cancel₀ hc this).symm
  · conv_lhs => rw [hA]
    rw [Matrix.mul_smul, Matrix.mul_one]

/-- The margin of page 355: `φ` is unique in f) too, and (37) `u = Tr(σ + ρ)`, `w = Tr ρ`,
`u − w = Tr σ`, `−uv = det ρ = det σ`, which determines `u`, `v`, `w`; and (39)
`σ + ρ = uP` with `P = (0 0; 0 1)`. -/
@[montpellier "140-3, 355"]
theorem normal_form_invariants {Q ρ σ : Matrix (Fin 2) (Fin 2) K} {u v w : K} (hQ : Q.det ≠ 0)
    (hr : ρ * Q = Q * !![0, u; v, w]) (hs : σ * Q = Q * !![0, -u; -v, u - w]) :
    (u = (σ + ρ).trace ∧ w = ρ.trace ∧ u - w = σ.trace) ∧ (-(u * v) = ρ.det ∧ -(u * v) = σ.det) ∧
      (σ + ρ) * Q = Q * (u • !![0, 0; 0, 1]) := by
  have t1 := trace_of_conj hQ hr
  have t2 := trace_of_conj hQ hs
  rw [trace_fin_two_of, zero_add] at t1 t2
  refine ⟨⟨by rw [trace_add, t1, t2, sub_add_cancel], t1.symm, t2.symm⟩, ⟨?_, ?_⟩, ?_⟩
  · rw [det_of_conj hQ hr, det_fin_two_of]
    ring
  · rw [det_of_conj hQ hs, det_fin_two_of]
    ring
  · rw [Matrix.add_mul, hr, hs, ← Matrix.mul_add]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp

/-- The uniqueness of `φ` in f), page 355. -/
@[montpellier "140-3, 355"]
theorem normal_form_unique {Q Q' ρ σ : Matrix (Fin 2) (Fin 2) K} {u v w u' v' w' : K}
    (hσ : σ.det ≠ 0) (hQ : Q.det ≠ 0) (hQ' : Q'.det ≠ 0)
    (hr : ρ * Q = Q * !![0, u; v, w]) (hs : σ * Q = Q * !![0, -u; -v, u - w])
    (hr' : ρ * Q' = Q' * !![0, u'; v', w']) (hs' : σ * Q' = Q' * !![0, -u'; -v', u' - w']) :
    (u' = u ∧ v' = v ∧ w' = w) ∧ ∃ c : K, c ≠ 0 ∧ Q' = c • Q := by
  obtain ⟨⟨hu, hw, -⟩, ⟨-, hd⟩, -⟩ := normal_form_invariants hQ hr hs
  obtain ⟨⟨hu', hw', -⟩, ⟨-, hd'⟩, -⟩ := normal_form_invariants hQ' hr' hs'
  have h0 : u ≠ 0 := by
    intro h
    rw [h, zero_mul, neg_zero] at hd
    exact hσ hd.symm
  have hv : v ≠ 0 := by
    intro h
    rw [h, mul_zero, neg_zero] at hd
    exact hσ hd.symm
  have e := eps_of_normal_form hQ hσ hr hs
  have e' := eps_of_normal_form hQ' hσ hr' hs'
  have huu : u' = u := hu'.trans hu.symm
  refine ⟨⟨huu, ?_, hw'.trans hw.symm⟩,
    (basis_unique hQ hQ' (div_ne_zero h0 hv) e.2 e.1 e'.2 e'.1).2⟩
  have := hd'.trans hd.symm
  rw [huu, neg_inj] at this
  exact mul_left_cancel₀ h0 this

/-- **Corollaire of page 356** (in the margin). Under the conditions of the Proposition, with
`P = u⁻¹(σ + ρ)`, `u = Tr(σ + ρ)`, `w = Tr ρ` and `v = −(det ρ)/u`:

* `ρ = v(N₀ + N₁) + wP` and `σ = −v(N₀ + N₁) + (u − w)P`;
* `1, N₀, N₁, P` are independent, hence a basis of `M₂(K)`;
* `ρ, σ` are independent and span the same subspace as `N₀ + N₁`, `P`;
* `ρ, σ, N₀, 1` and `ρ, σ, N₁, 1` are independent, hence bases.

Stated from f), to which the other conditions are equivalent by `tfae_pairs`. -/
@[montpellier "140-3, 356"]
theorem corollaire_p356 {Q ρ σ : Matrix (Fin 2) (Fin 2) K} {u v w : K} (hσ : σ.det ≠ 0)
    (hQ : Q.det ≠ 0) (hr : ρ * Q = Q * !![0, u; v, w])
    (hs : σ * Q = Q * !![0, -u; -v, u - w]) :
    let N₀ := eps0 ρ σ - 1
    let N₁ := eps1 ρ σ - 1
    let P := u⁻¹ • (σ + ρ)
    (ρ = v • (N₀ + N₁) + w • P ∧ σ = -v • (N₀ + N₁) + (u - w) • P) ∧
      LinearIndependent K ![1, N₀, N₁, P] ∧
      (LinearIndependent K ![ρ, σ] ∧
        Submodule.span K {ρ, σ} = Submodule.span K {N₀ + N₁, P}) ∧
      LinearIndependent K ![ρ, σ, N₀, 1] ∧ LinearIndependent K ![ρ, σ, N₁, 1] := by
  intro N₀ N₁ P
  obtain ⟨-, ⟨hdρ, hd⟩, hP⟩ := normal_form_invariants hQ hr hs
  have hu : u ≠ 0 := by
    intro h
    rw [h, zero_mul, neg_zero] at hd
    exact hσ hd.symm
  have hv : v ≠ 0 := by
    intro h
    rw [h, mul_zero, neg_zero] at hd
    exact hσ hd.symm
  have hρ : ρ.det ≠ 0 := by rw [← hdρ, hd]; exact hσ
  have e := eps_of_normal_form hQ hσ hr hs
  obtain ⟨-, n0, n1⟩ := unipotent_of_basis hρ hσ hQ e.2 e.1
  have p : P * Q = Q * !![0, 0; 0, 1] := by
    rw [Matrix.smul_mul, hP, ← Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hu, one_smul]
  have h1 : (1 : Matrix (Fin 2) (Fin 2) K) * Q = Q * !![1, 0; 0, 1] := by
    rw [← one_fin_two, Matrix.one_mul, Matrix.mul_one]
  have c1 : ρ = v • (N₀ + N₁) + w • P := by
    apply (isUnit_of_det hQ).mul_right_cancel
    rw [hr, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.add_mul, n0, n1, p,
      ← Matrix.mul_add, ← Matrix.mul_smul, ← Matrix.mul_smul, ← Matrix.mul_add]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mul_div_cancel₀ _ hv]
  have c2 : σ = -v • (N₀ + N₁) + (u - w) • P := by
    have : σ + ρ = u • P := by rw [smul_smul, mul_inv_cancel₀ hu, one_smul]
    rw [eq_sub_of_add_eq this, c1]
    module
  have li : LinearIndependent K ![ρ, σ, N₀, 1] := by
    apply linearIndependent_of_conj hQ
      (Y := ![!![0, u; v, w], !![0, -u; -v, u - w], !![0, u / v; 0, 0], !![1, 0; 0, 1]])
    · intro i
      fin_cases i
      exacts [hr, hs, n0, h1]
    · rw [Fintype.linearIndependent_iff]
      intro g hg
      rw [Fin.sum_univ_four] at hg
      have g00 : g 3 = 0 := by simpa using congrFun (congrFun hg 0) 0
      have g01 : g 0 * u + -(g 1 * u) + g 2 * (u / v) = 0 := by
        simpa using congrFun (congrFun hg 0) 1
      have g10 : g 0 * v + -(g 1 * v) = 0 := by simpa using congrFun (congrFun hg 1) 0
      have g11 : g 0 * w + g 1 * (u - w) + g 3 = 0 := by simpa using congrFun (congrFun hg 1) 1
      have e1 : g 0 = g 1 := mul_right_cancel₀ hv (by linear_combination g10)
      have e2 : g 1 = 0 := by
        have : g 1 * u = 0 := by linear_combination g11 - g00 - w * e1
        exact (mul_eq_zero.1 this).resolve_right hu
      have e3 : g 2 = 0 := by
        rw [e1, e2] at g01
        have : g 2 * (u / v) = 0 := by linear_combination g01
        exact (mul_eq_zero.1 this).resolve_right (div_ne_zero hu hv)
      intro i
      fin_cases i
      exacts [e1.trans e2, e2, e3, g00]
  have li' : LinearIndependent K ![ρ, σ, N₁, 1] := by
    apply linearIndependent_of_conj hQ
      (Y := ![!![0, u; v, w], !![0, -u; -v, u - w], !![0, 0; 1, 0], !![1, 0; 0, 1]])
    · intro i
      fin_cases i
      exacts [hr, hs, n1, h1]
    · rw [Fintype.linearIndependent_iff]
      intro g hg
      rw [Fin.sum_univ_four] at hg
      have g00 : g 3 = 0 := by simpa using congrFun (congrFun hg 0) 0
      have g01 : g 0 * u + -(g 1 * u) = 0 := by simpa using congrFun (congrFun hg 0) 1
      have g10 : g 0 * v + -(g 1 * v) + g 2 = 0 := by simpa using congrFun (congrFun hg 1) 0
      have g11 : g 0 * w + g 1 * (u - w) + g 3 = 0 := by simpa using congrFun (congrFun hg 1) 1
      have e1 : g 0 = g 1 := mul_right_cancel₀ hu (by linear_combination g01)
      have e2 : g 1 = 0 := by
        have : g 1 * u = 0 := by linear_combination g11 - g00 - w * e1
        exact (mul_eq_zero.1 this).resolve_right hu
      have e3 : g 2 = 0 := by linear_combination g10 - v * e1
      intro i
      fin_cases i
      exacts [e1.trans e2, e2, e3, g00]
  refine ⟨⟨c1, c2⟩, ?_, ⟨?_, ?_⟩, li, li'⟩
  · apply linearIndependent_of_conj hQ
      (Y := ![!![1, 0; 0, 1], !![0, u / v; 0, 0], !![0, 0; 1, 0], !![0, 0; 0, 1]])
    · intro i
      fin_cases i
      exacts [h1, n0, n1, p]
    · rw [Fintype.linearIndependent_iff]
      intro g hg
      rw [Fin.sum_univ_four] at hg
      have g00 : g 0 = 0 := by simpa using congrFun (congrFun hg 0) 0
      have g01 : g 1 * (u / v) = 0 := by simpa using congrFun (congrFun hg 0) 1
      have g10 : g 2 = 0 := by simpa using congrFun (congrFun hg 1) 0
      have g11 : g 0 + g 3 = 0 := by simpa using congrFun (congrFun hg 1) 1
      have g3 : g 3 = 0 := by linear_combination g11 - g00
      intro i
      fin_cases i
      exacts [g00, (mul_eq_zero.1 g01).resolve_right (div_ne_zero hu hv), g10, g3]
  · have := li.comp ![0, 1] (by decide)
    convert this using 1
    ext i : 1
    fin_cases i <;> rfl
  · have hP' : P = u⁻¹ • ρ + u⁻¹ • σ := by rw [← smul_add, add_comm ρ σ]
    have hN : N₀ + N₁ = (v⁻¹ * (1 - w * u⁻¹)) • ρ + (-(v⁻¹ * w * u⁻¹)) • σ := by
      have h : v⁻¹ • (ρ - w • P) = N₀ + N₁ := by
        rw [sub_eq_of_eq_add c1, smul_smul, inv_mul_cancel₀ hv, one_smul]
      rw [← h, hP']
      module
    apply le_antisymm <;> rw [Submodule.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    · exact ⟨Submodule.mem_span_pair.2 ⟨v, w, c1.symm⟩,
        Submodule.mem_span_pair.2 ⟨-v, u - w, c2.symm⟩⟩
    · exact ⟨Submodule.mem_span_pair.2 ⟨_, _, hN.symm⟩, Submodule.mem_span_pair.2 ⟨_, _, hP'.symm⟩⟩

/-- If `a, b, c, p` are independent and `v ≠ 0`, one may replace `c` by `v(b + c) + tp`. -/
lemma linearIndependent_replace {E : Type*} [AddCommGroup E] [Module K E] {a b c p : E}
    (h : LinearIndependent K ![a, b, c, p]) {v : K} (hv : v ≠ 0) (t : K) :
    LinearIndependent K ![v • (b + c) + t • p, p, b, a] ∧
      LinearIndependent K ![p, v • (b + c) + t • p, b, a] := by
  rw [Fintype.linearIndependent_iff] at h
  have key (x y z s : K) (hg : x • (v • (b + c) + t • p) + y • p + z • b + s • a = 0) :
      x = 0 ∧ y = 0 ∧ z = 0 ∧ s = 0 := by
    have h' := h ![s, x * v + z, x * v, x * t + y] (by
      rw [Fin.sum_univ_four, ← hg]
      change s • a + (x * v + z) • b + (x * v) • c + (x * t + y) • p = _
      module)
    have h0 : s = 0 := h' 0
    have h1 : x * v + z = 0 := h' 1
    have h2 : x * v = 0 := h' 2
    have h3 : x * t + y = 0 := h' 3
    have hx : x = 0 := (mul_eq_zero.1 h2).resolve_right hv
    rw [hx, zero_mul, zero_add] at h1 h3
    exact ⟨hx, h3, h1, h0⟩
  constructor <;> rw [Fintype.linearIndependent_iff] <;> intro g hg <;>
    rw [Fin.sum_univ_four] at hg
  · obtain ⟨h0, h1, h2, h3⟩ := key _ _ _ _ hg
    intro i
    fin_cases i
    exacts [h0, h1, h2, h3]
  · obtain ⟨h0, h1, h2, h3⟩ := key (g 1) (g 0) (g 2) (g 3) (by
      rw [add_comm (g 1 • _)]
      exact hg)
    intro i
    fin_cases i
    exacts [h1, h0, h2, h3]

/-- The end of the margin of page 356: in the bases `ρ, σ, N₀, 1` and `ρ, σ, N₁, 1` one may replace
`ρ` or `σ` by `P`. In other words, in `N₀, N₁, P, 1` one may replace `N₀` or `N₁` by `ρ` or
`σ`. Notations and hypotheses of `corollaire_p356`. -/
@[montpellier "140-3, 356"]
theorem corollaire_p356_replace {Q ρ σ : Matrix (Fin 2) (Fin 2) K} {u v w : K} (hσ : σ.det ≠ 0)
    (hQ : Q.det ≠ 0) (hr : ρ * Q = Q * !![0, u; v, w])
    (hs : σ * Q = Q * !![0, -u; -v, u - w]) :
    let N₀ := eps0 ρ σ - 1
    let N₁ := eps1 ρ σ - 1
    let P := u⁻¹ • (σ + ρ)
    (LinearIndependent K ![P, σ, N₀, 1] ∧ LinearIndependent K ![ρ, P, N₀, 1]) ∧
      LinearIndependent K ![P, σ, N₁, 1] ∧ LinearIndependent K ![ρ, P, N₁, 1] := by
  intro N₀ N₁ P
  obtain ⟨⟨c1, c2⟩, h, -, -⟩ := corollaire_p356 hσ hQ hr hs
  have hv : v ≠ 0 := by
    intro hv
    obtain ⟨-, ⟨-, hd⟩, -⟩ := normal_form_invariants hQ hr hs
    rw [hv, mul_zero, neg_zero] at hd
    exact hσ hd.symm
  have h' : LinearIndependent K ![1, N₁, N₀, P] := by
    have := h.comp ![0, 2, 1, 3] (by decide)
    convert this using 1
    ext i : 1
    fin_cases i <;> rfl
  have c1' : ρ = v • (N₁ + N₀) + w • P := by rw [add_comm N₁]; exact c1
  have c2' : σ = -v • (N₁ + N₀) + (u - w) • P := by rw [add_comm N₁]; exact c2
  have k1 := (linearIndependent_replace h (neg_ne_zero.2 hv) (u - w)).2
  have k2 := (linearIndependent_replace h hv w).1
  have k3 := (linearIndependent_replace h' (neg_ne_zero.2 hv) (u - w)).2
  have k4 := (linearIndependent_replace h' hv w).1
  rw [← c2'] at k3
  rw [← c1'] at k4
  exact ⟨⟨by rwa [← c2] at k1, by rwa [← c1] at k2⟩, k3, k4⟩

end Field

/-! ## Conjugate sections of `PG` (page 351) -/

section PG

variable {K : Type*} [Field K]

/-- Page 351, (20): `Δ = (Tr ρ)²/det ρ` is a function on `PG`, invariant under conjugation. It is
stated without the quotient, `ρ'Q = Q(cρ)` meaning that `ρ` and `ρ'` have conjugate images. -/
@[montpellier "140-3, 351"]
theorem delta_eq_of_conj {ρ ρ' Q : Matrix (Fin 2) (Fin 2) K} {c : K} (hc : c ≠ 0)
    (hQ : Q.det ≠ 0) (h : ρ' * Q = Q * (c • ρ)) :
    ρ'.trace ^ 2 / ρ'.det = ρ.trace ^ 2 / ρ.det := by
  rw [det_of_conj hQ h, trace_of_conj hQ h, trace_smul, det_smul, Fintype.card_fin, smul_eq_mul,
    mul_pow, mul_div_mul_left _ _ (pow_ne_zero 2 hc)]

/-- **Proposition of page 351**, over a field: for `ρ` regular, that is not scalar, and with
`Tr ρ ≠ 0`, the images of `ρ` and `ρ'` in `PG` are conjugate if and only if `ρ'` is regular and
`Δ(ρ') = Δ(ρ)`, (21). The page works over a base scheme, and locally for the topology fppf to
extract the square root of `det ρ'/det ρ`; over a field `Tr ρ'/Tr ρ` is this square root, and no
extension is needed. -/
@[montpellier "140-3, 351"]
theorem conj_pg_iff {ρ ρ' : Matrix (Fin 2) (Fin 2) K} (hρ : ρ.det ≠ 0) (hρ' : ρ'.det ≠ 0)
    (hr : ∀ c : K, ρ ≠ c • (1 : Matrix (Fin 2) (Fin 2) K)) (ht : ρ.trace ≠ 0) :
    (∃ (c : K) (Q : Matrix (Fin 2) (Fin 2) K), c ≠ 0 ∧ Q.det ≠ 0 ∧ ρ' * Q = Q * (c • ρ)) ↔
      (∀ c : K, ρ' ≠ c • (1 : Matrix (Fin 2) (Fin 2) K)) ∧
        ρ'.trace ^ 2 / ρ'.det = ρ.trace ^ 2 / ρ.det := by
  have hreg {c : K} (hc : c ≠ 0) (d : K) : c • ρ ≠ d • (1 : Matrix (Fin 2) (Fin 2) K) := by
    intro h
    apply hr (c⁻¹ * d)
    rw [mul_smul, ← h, inv_smul_smul₀ hc]
  constructor
  · rintro ⟨c, Q, hc, hQ, h⟩
    exact ⟨((conj_iff (c • ρ) ρ' (hreg hc)).1 ⟨Q, hQ, h⟩).1, delta_eq_of_conj hc hQ h⟩
  · rintro ⟨h1, h2⟩
    have h3 : ρ'.trace ^ 2 * ρ.det = ρ.trace ^ 2 * ρ'.det := (div_eq_div_iff hρ' hρ).1 h2
    have ht' : ρ'.trace ≠ 0 := by
      intro h
      rw [h, zero_pow two_ne_zero, zero_mul] at h3
      exact mul_ne_zero (pow_ne_zero 2 ht) hρ' h3.symm
    have hc : ρ'.trace / ρ.trace ≠ 0 := div_ne_zero ht' ht
    obtain ⟨Q, hQ, h⟩ := (conj_iff ((ρ'.trace / ρ.trace) • ρ) ρ' (hreg hc)).2 ⟨h1, by
      rw [det_smul, Fintype.card_fin, div_pow, div_mul_eq_mul_div, h3,
        mul_div_cancel_left₀ _ (pow_ne_zero 2 ht)], by
      rw [trace_smul, smul_eq_mul, div_mul_cancel₀ _ ht]⟩
    exact ⟨_, Q, hc, hQ, h⟩

end PG

/-! ## Exchange and inversion of `ρ`, `σ` (pages 363, 364) -/

lemma inv_neg_mul {a b : Matrix (Fin 2) (Fin 2) R} : (-(a * b))⁻¹ = -(b⁻¹ * a⁻¹) := by
  have h (A : Matrix (Fin 2) (Fin 2) R) : (-A)⁻¹ = -A⁻¹ := by
    rw [inv_def, inv_def, det_neg, Fintype.card_fin, neg_one_sq, one_mul, adjugate_fin_two,
      adjugate_fin_two, ← smul_neg]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [h, Matrix.mul_inv_rev]

/-- Page 363, (59): on exchanging `ρ` and `σ`, `ε₀` and `ε₁` become their inverses. -/
@[montpellier "140-3, 363"]
theorem eps_swap {ρ σ : Matrix (Fin 2) (Fin 2) R} (hσ : IsUnit σ.det) :
    eps0 σ ρ = (eps0 ρ σ)⁻¹ ∧ eps1 σ ρ = (eps1 ρ σ)⁻¹ := by
  rw [eps0, eps0, eps1, eps1, inv_neg_mul, inv_neg_mul, nonsing_inv_nonsing_inv σ hσ]
  exact ⟨rfl, rfl⟩

/-- Page 364, (61): for `ρ″ = ρ⁻¹`, `σ″ = σ⁻¹`, one has `ε″₀ = ε₁⁻¹` and `ε″₁ = ε₀⁻¹`. -/
@[montpellier "140-3, 364"]
theorem eps_inv {ρ σ : Matrix (Fin 2) (Fin 2) R} (hσ : IsUnit σ.det) :
    eps0 ρ⁻¹ σ⁻¹ = (eps1 ρ σ)⁻¹ ∧ eps1 ρ⁻¹ σ⁻¹ = (eps0 ρ σ)⁻¹ := by
  rw [eps0, eps0, eps1, eps1, inv_neg_mul, inv_neg_mul, nonsing_inv_nonsing_inv σ hσ]
  exact ⟨rfl, rfl⟩

/-- Page 364, (62): if `det ρ = det σ = d` is invertible and `Tr(ρ + σ) = 1`, then
`Tr(ρ⁻¹ + σ⁻¹) = d⁻¹`. -/
@[montpellier "140-3, 364"]
theorem trace_inv_add_inv {ρ σ : Matrix (Fin 2) (Fin 2) R} {d : Rˣ} (hρ : ρ.det = d)
    (hσ : σ.det = d) (ht : (ρ + σ).trace = 1) : (ρ⁻¹ + σ⁻¹).trace = ((d⁻¹ : Rˣ) : R) := by
  have h (A : Matrix (Fin 2) (Fin 2) R) (hA : A.det = d) :
      A⁻¹.trace = ((d⁻¹ : Rˣ) : R) * A.trace := by
    rw [inv_def, hA, Ring.inverse_unit, trace_smul, smul_eq_mul, adjugate_fin_two, trace_fin_two,
      trace_fin_two]
    simp [add_comm]
  rw [trace_add, h ρ hρ, h σ hσ, ← mul_add, ← trace_add, ht, mul_one]

/-- Page 364, (63): in the same situation, the normalisation `Tr(ρ + σ) = 1` is stable by
`(ρ, σ) ↦ (ρ⁻¹, σ⁻¹)` if and only if `det ρ = det σ = 1`. -/
@[montpellier "140-3, 364"]
theorem trace_inv_add_inv_eq_one_iff {ρ σ : Matrix (Fin 2) (Fin 2) R} {d : Rˣ} (hρ : ρ.det = d)
    (hσ : σ.det = d) (ht : (ρ + σ).trace = 1) : (ρ⁻¹ + σ⁻¹).trace = 1 ↔ ρ.det = 1 := by
  rw [trace_inv_add_inv hρ hσ ht, hρ, Units.val_eq_one, Units.val_eq_one, inv_eq_one]

end Grothendieck.Folder140_3
