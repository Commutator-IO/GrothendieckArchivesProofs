/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
import Grothendieck.Attr

/-!
# Folder 140-3, pages 367–372: the solutions of `[α, ρ] = ε [β, σ] ε₁(ν)`

Section VIII, « Récapitulation sur l'équation (1) », describes the solutions `(α, β, ν)` in
`G × G × 𝔾_a`, with `G = GL(2)`, of the equation `[α, ρ] = [β, σ] ε₁(ν)`, by the group
`B'₀ × T_ρ × T_σ`, where `B'₀` is the group of the matrices `(μ λ; 0 1)` and `T_ρ`, `T_σ` are the
centralisers of `ρ` and `σ`: to `(u, a, b)` corresponds `(u a⁻¹, u b⁻¹, det u − 1)`.

## Setting

Conditions (8) of page 369 say that `σ⁻¹ρ` is in the unipotent part of a Borel subgroup `B₀` in
general position with `ρ(B₀)`; page 370 writes `ε₀ = −σ⁻¹ρ`, with the sign overwritten, and it is
`−σ⁻¹ρ` that is unipotent in the normal form used here. In the pinning of page 353
(`Folder140_3Pairs`, `eps_normal_form`) the conditions give `ρ = (0 u; v w)`, `σ = (0 −u; −v u−w)`, with `u`, `v` invertible, and
`ε₁(ν) = (1 0; ν 1)`. This normal form is the hypothesis of the file. The base is a commutative ring
`R`; the page has schemes, not formalised here. The commutator is `[α, ρ] = αρα⁻¹ρ⁻¹` (page 367).

## Results

* `comm_bor` (pages 367, 368): `[g, ρ] = [g, σ] ε₁(det g − 1)` for `g` in `B'₀`, equivalent to (3);
* `solutions_X_iff` (page 369): (6), the solutions `(ζ, η, ν)` of (7);
* `solutions_iff` (pages 367–369): (2), the solutions of (1); the representation is unique, as under
  the condition (5) of the page;
* `solutionsStar_iff` (page 370): (10), the solutions of `[α, ρ] = ε [β, σ] ε₁(ν)`, `ε² = 1`, with
  the group `N'_σ` of the `b` such that `bσb⁻¹ = εσ`, if `Tr σ = 0`;
* `two_mul_trace` (page 371): `ε = −1` requires `Tr σ = 0`; `neg_one_mem`: the converse (ours);
* `sq_eq_one_of_eq` (page 372): the margin of (19).

The group structures and the exact sequences of pages 371–377, (16)–(29), are in
`Folder140_3LoopGroup`.

The pages were located through the transcription of KokunoYumeto/grothendieck-longue-marche
(edition 18, AI-produced, checked by no person) and read on the Montpellier facsimile; page
numbers are ours (the archivists').
-/

@[expose] public section

namespace Grothendieck.Folder140_3.LoopParam

open Matrix
open scoped commutatorElement

variable {R : Type*} [CommRing R]

/-- `ρ = (0 u; v w)`, with `u`, `v` invertible. -/
@[montpellier "140-3, 353"]
def rho (u v : Rˣ) (w : R) : GL (Fin 2) R where
  val := !![0, (u : R); v, w]
  inv := !![-(w * (↑u⁻¹ * ↑v⁻¹)), (↑v⁻¹ : R); ↑u⁻¹, 0]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
    linear_combination (-(w * ↑u⁻¹) : R) * v.mul_inv
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
    linear_combination (-(w * ↑v⁻¹) : R) * u.mul_inv

/-- `σ = (0 −u; −v u−w)`. -/
@[montpellier "140-3, 353"]
def sigma (u v : Rˣ) (w : R) : GL (Fin 2) R := rho (-u) (-v) (u - w)

/-- `ε₁(ν) = (1 0; ν 1)`. -/
@[montpellier "140-3, 367"]
def eps1 (n : R) : GL (Fin 2) R where
  val := !![1, 0; n, 1]
  inv := !![1, 0; -n, 1]
  val_inv := by simp [one_fin_two]
  inv_val := by simp [one_fin_two]

/-- The matrix `(m l; 0 1)`. -/
def bor (m : Rˣ) (l : R) : GL (Fin 2) R where
  val := !![(m : R), l; 0, 1]
  inv := !![(↑m⁻¹ : R), -(↑m⁻¹ * l); 0, 1]
  val_inv := by simp [one_fin_two]
  inv_val := by simp [one_fin_two]

/-- `B'₀`, the group of the matrices `(μ λ; 0 1)`. -/
@[montpellier "140-3, 367"]
def B0 : Subgroup (GL (Fin 2) R) where
  carrier := {g | ∃ m l, g = bor m l}
  one_mem' := ⟨1, 0, Units.ext (by simp [bor, one_fin_two])⟩
  mul_mem' := by
    rintro _ _ ⟨m, l, rfl⟩ ⟨m', l', rfl⟩
    exact ⟨m * m', m * l' + l, Units.ext (by simp [bor])⟩
  inv_mem' := by rintro _ ⟨m, l, rfl⟩; exact ⟨m⁻¹, -(↑m⁻¹ * l), Units.ext rfl⟩

/-- `T_g`, the centraliser of `g`. -/
@[montpellier "140-3, 367"]
abbrev T (g : GL (Fin 2) R) : Subgroup (GL (Fin 2) R) := Subgroup.centralizer {g}

lemma det_bor (m : Rˣ) (l : R) : (bor m l).det = m := Units.ext (by simp [bor])

lemma coe_conj (g h : GL (Fin 2) R) : (g * h * g⁻¹ : GL (Fin 2) R).val.trace = h.val.trace ∧
    (g * h * g⁻¹ : GL (Fin 2) R).val.det = h.val.det :=
  ⟨Matrix.trace_units_conj g h.val, Matrix.det_units_conj g h.val⟩

/-- `uρu⁻¹` for `u = (m l; 0 1)`. -/
lemma conj_rho (u v : Rˣ) (w : R) (m : Rˣ) (l : R) :
    (bor m l * rho u v w * (bor m l)⁻¹ : GL (Fin 2) R).val =
      !![l * v * ↑m⁻¹, m * u + l * w - l * v * ↑m⁻¹ * l; v * ↑m⁻¹, w - v * ↑m⁻¹ * l] := by
  change !![(m : R), l; 0, 1] * !![0, (u : R); v, w] * !![(↑m⁻¹ : R), -(↑m⁻¹ * l); 0, 1] = _
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply] <;> ring

/-- The equation between `A = αρα⁻¹` and `B = ε βσβ⁻¹`, written without inverses. -/
lemma eq_iff (u v : Rˣ) (w n : R) (A B : GL (Fin 2) R) :
    A * (rho u v w)⁻¹ = B * (sigma u v w)⁻¹ * eps1 n ↔
      A.val = -(B.val * !![1, (1 + n) * u * ↑v⁻¹; 0, 1]) := by
  have key : (eps1 n * rho u v w : GL (Fin 2) R).val =
      -((sigma u v w).val * !![1, (1 + n) * u * ↑v⁻¹; 0, 1]) := by
    change !![1, 0; n, 1] * !![0, (u : R); v, w] =
      -(!![0, ((-u : Rˣ) : R); ((-v : Rˣ) : R), u - w] * _)
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
    linear_combination (-(1 + n) * (u : R)) * v.mul_inv
  have h2 : (B * (sigma u v w)⁻¹ * eps1 n * rho u v w : GL (Fin 2) R).val =
      -(B.val * !![1, (1 + n) * u * ↑v⁻¹; 0, 1]) := by
    rw [mul_assoc, Units.val_mul, key, Units.val_mul, Matrix.mul_neg, Matrix.mul_assoc,
      ← Matrix.mul_assoc (↑(sigma u v w)⁻¹ : Matrix (Fin 2) (Fin 2) R), Units.inv_mul,
      Matrix.one_mul]
  rw [mul_inv_eq_iff_eq_mul, ← h2]
  exact Units.ext_iff

/-- Pages 367 and 368: `[g, ρ] = [g, σ] ε₁(det g − 1)` for `g` in `B'₀`. The page writes it, after
simplification, `ρ(g) = ε₁(−ν(g)) σ(g)`, (3). -/
@[montpellier "140-3, 367", montpellier "140-3, 368"]
theorem comm_bor (u v : Rˣ) (w : R) {g : GL (Fin 2) R} (hg : g ∈ B0) :
    ⁅g, rho u v w⁆ = ⁅g, sigma u v w⁆ * eps1 ((g.det : R) - 1) := by
  obtain ⟨m, l, rfl⟩ := hg
  rw [commutatorElement_def, commutatorElement_def, eq_iff, conj_rho, sigma, conj_rho, det_bor]
  ext i j
  fin_cases i <;> fin_cases j <;> simp
  · linear_combination (-(l * u * v * ↑v⁻¹) : R) * m.mul_inv - (l * u : R) * v.mul_inv
  · linear_combination (-(u * v * ↑v⁻¹) : R) * m.mul_inv - (u : R) * v.mul_inv

/-- The computation behind (6): if `A` and `B` have the traces and determinants of `ρ` and `σ` and
`Aρ⁻¹ = Bσ⁻¹ε₁(ν)`, there is one and only one `g` in `B'₀` with `gρg⁻¹ = A` and `gσg⁻¹ = B`, and
`ν = det g − 1`. -/
theorem existsUnique_bor (u v : Rˣ) (w n : R) (A B : GL (Fin 2) R)
    (tA : A.val.trace = w) (dA : A.val.det = -(u * v)) (tB : B.val.trace = u - w)
    (h : A * (rho u v w)⁻¹ = B * (sigma u v w)⁻¹ * eps1 n) :
    ∃! g : GL (Fin 2) R, g ∈ B0 ∧ g * rho u v w * g⁻¹ = A ∧ g * sigma u v w * g⁻¹ = B ∧
      n = (g.det : R) - 1 := by
  have h0 := (eq_iff u v w n A B).1 h
  have e (i j : Fin 2) := congrFun (congrFun h0 i) j
  obtain ⟨e00, e10, e11⟩ := And.intro (e 0 0) (And.intro (e 1 0) (e 1 1))
  rw [Matrix.trace_fin_two] at tA tB
  rw [Matrix.det_fin_two] at dA
  simp only [Matrix.neg_apply, Matrix.mul_apply, Fin.sum_univ_two, of_apply, cons_val',
    cons_val_zero, cons_val_one, cons_val_fin_one, mul_one, mul_zero, add_zero] at e00 e10 e11
  -- the entry `(1, 0)` of `A` is `v/μ`, with `μ = 1 + ν`
  have hr : A.val 1 0 * (1 + n) = v := by
    have : A.val 1 0 * (1 + n) * u * ↑v⁻¹ = u := by
      linear_combination tA + tB - e00 - e11 + ((1 + n) * u * ↑v⁻¹) * e10
    have h' : (u : R) * (A.val 1 0 * (1 + n)) = u * v := by
      linear_combination (v : R) * this - (A.val 1 0 * (1 + n) * u) * v.mul_inv
    exact u.isUnit.mul_left_cancel h'
  obtain ⟨m, hm⟩ : IsUnit (1 + n) := isUnit_of_mul_isUnit_right (hr ▸ v.isUnit)
  rw [← hm] at hr
  have hr' : A.val 1 0 = v * ↑m⁻¹ := by
    linear_combination (↑m⁻¹ : R) * hr - A.val 1 0 * m.mul_inv
  set l : R := A.val 0 0 * m * ↑v⁻¹ with hl
  have hl' : A.val 0 0 = l * v * ↑m⁻¹ := by
    rw [hl]
    linear_combination -(A.val 0 0) * m.mul_inv - (A.val 0 0 * m * ↑m⁻¹) * v.mul_inv
  have hA : bor m l * rho u v w * (bor m l)⁻¹ = A := by
    refine Units.ext ?_
    rw [conj_rho]
    have h11 : A.val 1 1 = w - v * ↑m⁻¹ * l := by linear_combination tA - hl'
    have h01 : A.val 0 1 = m * u + l * w - l * v * ↑m⁻¹ * l := by
      have h1 : (v * ↑m⁻¹ : R) * A.val 0 1 =
          (v * ↑m⁻¹) * (m * u + l * w - l * v * ↑m⁻¹ * l) := by
        rw [← hr']
        rw [hl', h11] at dA
        linear_combination -dA + (m * u + l * w - l * v * ↑m⁻¹ * l) * (-hr') -
          (u * v : R) * m.mul_inv
      exact (v * m⁻¹).isUnit.mul_left_cancel (by simpa using h1)
    ext i j
    fin_cases i <;> fin_cases j
    exacts [hl'.symm, h01.symm, hr'.symm, h11.symm]
  -- `[g, ρ] = [g, σ] ε₁(det g − 1)`, hence `gσg⁻¹ = B`
  have comm := comm_bor u v w (g := bor m l) ⟨m, l, rfl⟩
  rw [commutatorElement_def, commutatorElement_def, det_bor, hm, add_sub_cancel_left] at comm
  have hB : bor m l * sigma u v w * (bor m l)⁻¹ = B := by
    rw [hA, h] at comm
    exact (mul_right_cancel (mul_right_cancel comm)).symm
  refine ⟨bor m l, ⟨⟨m, l, rfl⟩, hA, hB, ?_⟩, ?_⟩
  · linear_combination -hm - congrArg Units.val (det_bor m l)
  · rintro _ ⟨⟨m', l', rfl⟩, h1, -, h3⟩
    rw [det_bor] at h3
    have hmm : m' = m := Units.ext (by rw [hm, h3]; ring)
    subst hmm
    have h4 := congrArg (fun g : GL (Fin 2) R => g.val 0 0) h1
    simp only [conj_rho, of_apply, cons_val', cons_val_zero, cons_val_fin_one] at h4
    congr 1
    refine (v * m'⁻¹).isUnit.mul_right_cancel ?_
    push_cast
    linear_combination h4 + hl'

lemma trace_rho (u v : Rˣ) (w : R) : (rho u v w).val.trace = w := by simp [rho, trace_fin_two]

lemma det_rho (u v : Rˣ) (w : R) : (rho u v w).val.det = -(u * v) := by simp [rho]

lemma det_comm (x y : GL (Fin 2) R) : GeneralLinearGroup.det ⁅x, y⁆ = 1 := by
  rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm, mul_comm]

/-- (6) and (7): `(ζ, η, ν)` satisfies `det ζ = det η = 1`, `Tr ζρ = Tr ρ`, `Tr ησ = Tr σ` and
`ζ = η ε₁(ν)` if and only if it is `([g, ρ], [g, σ], det g − 1)` for one and only one `g` in
`B'₀`. -/
@[montpellier "140-3, 369"]
theorem solutions_X_iff (u v : Rˣ) (w n : R) (z y : GL (Fin 2) R) :
    ((z.det = 1 ∧ y.det = 1) ∧ (z * rho u v w).val.trace = (rho u v w).val.trace ∧
      (y * sigma u v w).val.trace = (sigma u v w).val.trace ∧ z = y * eps1 n) ↔
    ∃! g : GL (Fin 2) R, g ∈ B0 ∧ ⁅g, rho u v w⁆ = z ∧ ⁅g, sigma u v w⁆ = y ∧
      n = (g.det : R) - 1 := by
  constructor
  · rintro ⟨⟨dz, -⟩, tz, ty, h⟩
    have := existsUnique_bor u v w n (z * rho u v w) (y * sigma u v w)
      (tz.trans (trace_rho u v w))
      (by rw [Units.val_mul, det_mul, det_rho, show z.val.det = 1 from congrArg Units.val dz,
        one_mul])
      (ty.trans (trace_rho _ _ _))
      (by rw [mul_inv_cancel_right, mul_inv_cancel_right]; exact h)
    simpa only [commutatorElement_def, mul_inv_eq_iff_eq_mul] using this
  · rintro ⟨g, ⟨hg, rfl, rfl, rfl⟩, -⟩
    refine ⟨⟨det_comm _ _, det_comm _ _⟩, ?_, ?_, comm_bor u v w hg⟩
    · rw [commutatorElement_def, inv_mul_cancel_right, (coe_conj _ _).1]
    · rw [commutatorElement_def, inv_mul_cancel_right, (coe_conj _ _).1]

/-! ## The equation with the sign `ε`, (9), (10) -/

/-- The scalar matrix of `e`. -/
def scal : Rˣ →* GL (Fin 2) R := Units.map (algebraMap R (Matrix (Fin 2) (Fin 2) R)).toMonoidHom

lemma scal_comm (e : Rˣ) (g : GL (Fin 2) R) : scal e * g = g * scal e :=
  Units.ext (Algebra.commutes _ _)

lemma scal_val (e : Rˣ) (g : GL (Fin 2) R) : (scal e * g).val = (e : R) • g.val :=
  (Algebra.smul_def _ _).symm

/-- `N'_σ`, the group of the `b` such that `bσb⁻¹ = ε(b)σ` with `ε(b)² = 1`, (11). It is given as
the group of the pairs `(b, ε(b))`; `b` determines `ε(b)`, a unit of `R`. -/
@[montpellier "140-3, 370"]
def N (s : GL (Fin 2) R) : Subgroup (GL (Fin 2) R × Rˣ) where
  carrier := {x | x.2 ^ 2 = 1 ∧ x.1 * s * x.1⁻¹ = scal x.2 * s}
  one_mem' := ⟨one_pow 2, by simp⟩
  mul_mem' := by
    rintro ⟨b, e⟩ ⟨b', e'⟩ ⟨h1, h2⟩ ⟨h1', h2'⟩
    refine ⟨by rw [Prod.snd_mul, mul_pow, h1, h1', one_mul], ?_⟩
    change b * b' * s * (b * b')⁻¹ = scal (e * e') * s
    change b * s * b⁻¹ = scal e * s at h2
    change b' * s * b'⁻¹ = scal e' * s at h2'
    calc _ = b * (b' * s * b'⁻¹) * b⁻¹ := by group
      _ = b * scal e' * s * b⁻¹ := by rw [h2', ← mul_assoc b]
      _ = scal e' * (b * s * b⁻¹) := by rw [← scal_comm e' b]; simp only [mul_assoc]
      _ = _ := by rw [h2, ← mul_assoc, ← map_mul, mul_comm e']
  inv_mem' := by
    rintro ⟨b, e⟩ ⟨h1, h2⟩
    change b * s * b⁻¹ = _ at h2
    refine ⟨by rw [Prod.snd_inv, inv_pow, h1, inv_one], ?_⟩
    change b⁻¹ * s * b⁻¹⁻¹ = scal e⁻¹ * s
    have : s = scal e⁻¹ * (b * s * b⁻¹) := by
      rw [h2, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
    calc _ = b⁻¹ * (scal e⁻¹ * (b * s * b⁻¹)) * b := by rw [← this, inv_inv]
      _ = scal e⁻¹ * b⁻¹ * (b * s * b⁻¹) * b := by rw [scal_comm _ b⁻¹]; simp only [mul_assoc]
      _ = _ := by group

lemma mem_N_one {s b : GL (Fin 2) R} : (b, 1) ∈ N s ↔ b ∈ T s := by
  rw [Subgroup.mem_centralizer_singleton_iff]
  change (1 : Rˣ) ^ 2 = 1 ∧ b * s * b⁻¹ = scal 1 * s ↔ b * s = s * b
  rw [map_one, one_mul, and_iff_right (one_pow 2), mul_inv_eq_iff_eq_mul]

/-- Margin of page 372: `ε² = 1` follows from `[α, ρ] = ε [β, σ] ε₁(ν)`. -/
@[montpellier "140-3, 372"]
theorem sq_eq_one_of_eq {r s a b : GL (Fin 2) R} {n : R} {e : Rˣ}
    (h : ⁅a, r⁆ = scal e * ⁅b, s⁆ * eps1 n) : e ^ 2 = 1 := by
  have h1 := congrArg GeneralLinearGroup.det h
  have h2 : GeneralLinearGroup.det (eps1 n) = 1 := Units.ext (by simp [eps1])
  have h3 : GeneralLinearGroup.det (scal e) = e ^ 2 :=
    Units.ext (by simp [scal, Matrix.algebraMap_eq_diagonal, sq])
  rw [map_mul, map_mul, det_comm, det_comm, h2, h3, mul_one, mul_one] at h1
  exact h1.symm

/-- Page 371: `(ga⁻¹, gb⁻¹, det g − 1, ε(b))` is a solution of (9) for `(g, a, b)` in
`B'₀ × T_ρ × N'_σ`, without any hypothesis on `Tr σ`. -/
@[montpellier "140-3, 371"]
theorem comm_param (u v : Rˣ) (w : R) {g a b : GL (Fin 2) R} {e : Rˣ} (hg : g ∈ B0)
    (ha : a ∈ T (rho u v w)) (hb : (b, e) ∈ N (sigma u v w)) :
    ⁅g * a⁻¹, rho u v w⁆ = scal e * ⁅g * b⁻¹, sigma u v w⁆ * eps1 ((g.det : R) - 1) := by
  have key {r x : GL (Fin 2) R} {d : Rˣ} (h : (x, d) ∈ N r) :
      ⁅g, r⁆ = scal d * ⁅g * x⁻¹, r⁆ := by
    have h' : x * r * x⁻¹ = scal d * r := h.2
    have h2 : r = scal d * (x⁻¹ * r * x) := by
      rw [← mul_assoc, ← mul_assoc, scal_comm, mul_assoc x⁻¹, ← h']
      group
    calc _ = g * (scal d * (x⁻¹ * r * x)) * g⁻¹ * r⁻¹ := by rw [← h2, commutatorElement_def]
      _ = scal d * g * (x⁻¹ * r * x) * g⁻¹ * r⁻¹ := by rw [scal_comm d g]; simp only [mul_assoc]
      _ = _ := by rw [commutatorElement_def]; group
  rw [← key hb, ← comm_bor u v w hg, key (mem_N_one.2 ha), map_one, one_mul]

/-- The common form of (2) and (10), under a hypothesis that holds if `ε = 1` or if `Tr σ = 0`. -/
theorem solutions_iff_aux (u v : Rˣ) (w n : R) (α β : GL (Fin 2) R) {e : Rˣ} (he : e ^ 2 = 1)
    (ht : (e : R) * (u - w) = u - w) :
    ⁅α, rho u v w⁆ = scal e * ⁅β, sigma u v w⁆ * eps1 n ↔
    ∃! x : GL (Fin 2) R × GL (Fin 2) R × GL (Fin 2) R,
      (x.1 ∈ B0 ∧ x.2.1 ∈ T (rho u v w) ∧ (x.2.2, e) ∈ N (sigma u v w)) ∧
        α = x.1 * x.2.1⁻¹ ∧ β = x.1 * x.2.2⁻¹ ∧ n = (x.1.det : R) - 1 := by
  constructor
  · intro h
    obtain ⟨g, ⟨hg, h1, h2, h3⟩, hu⟩ := existsUnique_bor u v w n (α * rho u v w * α⁻¹)
      (scal e * (β * sigma u v w * β⁻¹))
      ((coe_conj _ _).1.trans (trace_rho _ _ _)) ((coe_conj _ _).2.trans (det_rho _ _ _))
      (by rw [scal_val, trace_smul, (coe_conj _ _).1, sigma, trace_rho, smul_eq_mul, ht])
      (by simpa only [commutatorElement_def, mul_assoc] using h)
    refine ⟨(g, α⁻¹ * g, β⁻¹ * g), ⟨⟨hg, ?_, he, ?_⟩, by group, by group, h3⟩, ?_⟩
    · refine mem_N_one.1 ⟨one_pow 2, ?_⟩
      change α⁻¹ * g * _ * (α⁻¹ * g)⁻¹ = _
      rw [map_one, one_mul]
      calc _ = α⁻¹ * (g * rho u v w * g⁻¹) * α := by group
        _ = _ := by rw [h1]; group
    · change β⁻¹ * g * _ * (β⁻¹ * g)⁻¹ = _
      calc _ = β⁻¹ * (g * sigma u v w * g⁻¹) * β := by group
        _ = scal e * β⁻¹ * (β * sigma u v w * β⁻¹) * β := by
          rw [h2, scal_comm e β⁻¹]
          simp only [mul_assoc]
        _ = _ := by group
    · rintro ⟨g', a, b⟩ ⟨⟨hg', ha, -, hb⟩, rfl, rfl, h4⟩
      change b * _ * b⁻¹ = _ at hb
      have ha' : a * rho u v w * a⁻¹ = rho u v w :=
        mul_inv_eq_iff_eq_mul.2 (Subgroup.mem_centralizer_singleton_iff.1 ha)
      obtain rfl : g' = g := by
        refine hu g' ⟨hg', ?_, ?_, h4⟩
        · calc _ = g' * (a⁻¹ * (a * rho u v w * a⁻¹) * a) * g'⁻¹ := by group
            _ = _ := by rw [ha']; group
        · calc _ = g' * (b⁻¹ * (b * sigma u v w * b⁻¹) * b) * g'⁻¹ := by group
            _ = g' * b⁻¹ * scal e * sigma u v w * b * g'⁻¹ := by
              rw [hb]
              simp only [mul_assoc]
            _ = _ := by
              rw [← scal_comm]
              group
      exact Prod.ext rfl (Prod.ext (by group) (by group))
  · rintro ⟨⟨g, a, b⟩, ⟨⟨hg, ha, hb⟩, rfl, rfl, rfl⟩, -⟩
    exact comm_param u v w hg ha hb

/-- (2): `(α, β, ν)` is a solution of (1), `[α, ρ] = [β, σ] ε₁(ν)`, if and only if it is
`(ga⁻¹, gb⁻¹, det g − 1)` for one and only one `(g, a, b)` in `B'₀ × T_ρ × T_σ`. -/
@[montpellier "140-3, 367", montpellier "140-3, 368", montpellier "140-3, 369"]
theorem solutions_iff (u v : Rˣ) (w n : R) (α β : GL (Fin 2) R) :
    ⁅α, rho u v w⁆ = ⁅β, sigma u v w⁆ * eps1 n ↔
    ∃! x : GL (Fin 2) R × GL (Fin 2) R × GL (Fin 2) R,
      (x.1 ∈ B0 ∧ x.2.1 ∈ T (rho u v w) ∧ x.2.2 ∈ T (sigma u v w)) ∧
        α = x.1 * x.2.1⁻¹ ∧ β = x.1 * x.2.2⁻¹ ∧ n = (x.1.det : R) - 1 := by
  simpa only [map_one, one_mul, mem_N_one] using
    solutions_iff_aux u v w n α β (e := 1) (one_pow 2) (one_mul _)

/-- (10): if `Tr σ = 0`, then `(α, β, ν, ε)` is a solution of (9), `[α, ρ] = ε [β, σ] ε₁(ν)`, if
and only if it is `(ga⁻¹, gb⁻¹, det g − 1, ε(b))` for one and only one `(g, a, b)` in
`B'₀ × T_ρ × N'_σ`. The page takes `μ = 1 + ν` as the third variable. -/
@[montpellier "140-3, 370"]
theorem solutionsStar_iff (u v : Rˣ) (w n : R) (hs : (sigma u v w).val.trace = 0)
    (α β : GL (Fin 2) R) {e : Rˣ} (he : e ^ 2 = 1) :
    ⁅α, rho u v w⁆ = scal e * ⁅β, sigma u v w⁆ * eps1 n ↔
    ∃! x : GL (Fin 2) R × GL (Fin 2) R × GL (Fin 2) R,
      (x.1 ∈ B0 ∧ x.2.1 ∈ T (rho u v w) ∧ (x.2.2, e) ∈ N (sigma u v w)) ∧
        α = x.1 * x.2.1⁻¹ ∧ β = x.1 * x.2.2⁻¹ ∧ n = (x.1.det : R) - 1 := by
  rw [sigma, trace_rho] at hs
  exact solutions_iff_aux u v w n α β he (by rw [hs, mul_zero])

/-- Page 371: `ε = −1` is a value of `ε(b)` only if `2 Tr σ = 0`, that is `Tr σ = 0` when 2 is
invertible, as the page supposes. -/
@[montpellier "140-3, 371"]
theorem two_mul_trace {s b : GL (Fin 2) R} (h : (b, -1) ∈ N s) : 2 * s.val.trace = 0 := by
  have h1 := congrArg (fun g : GL (Fin 2) R => g.val.trace) h.2
  simp only [scal_val, trace_smul, (coe_conj _ _).1] at h1
  push_cast at h1
  linear_combination h1

/-- Ours: conversely, if `Tr σ = 0`, then `ε = −1` is the value of `ε(b)` for `b = diag(−1, 1)`.
Page 371 states the necessity, `two_mul_trace`. -/
theorem neg_one_mem (u v : Rˣ) (w : R) (hs : (sigma u v w).val.trace = 0) :
    (bor (-1) 0, -1) ∈ N (sigma u v w) := by
  rw [sigma, trace_rho] at hs
  refine ⟨by simp, Units.ext ?_⟩
  change (bor (-1) 0 * sigma u v w * (bor (-1) 0)⁻¹).val = _
  rw [scal_val, sigma, conj_rho, hs]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rho]

end Grothendieck.Folder140_3.LoopParam
