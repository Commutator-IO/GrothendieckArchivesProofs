/-
Copyright (c) 2026 GrothendieckArchivesProofs contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GrothendieckArchivesProofs contributors
-/
module

public import Grothendieck.RingTheory.Folder136
import Grothendieck.Attr

/-!
# Alderliefste, hexagon:2612.06340: an automorphism over `𝔽₂` that moves the degree of forms

*Grothendieck's integral divided-power de Rham algebra determines the homotopy type of a nilpotent
space of finite type, by Mandell's theorem*, Alderliefste (AI-produced research programme; not
checked by a human), hexagon:2612.06340, version 1 (23 December 2026,
https://hexagonmath.org/2612.06340v1). It bears on folder 136 (the divided-power de Rham complex,
the 1976 IHÉS lecture): the questions of pages 10–13, the endomorphisms of the simplicial algebra
of forms of pages 161–179 and 193–199 (the paper counts scans, one more than the edition's pages:
its « scans 174–180 » and « scans 196–198 » are pages 173–179 and 195–197), and the edition's open
finding `136-automorphism-group-scheme`.

The paper's algebra on the `n`-simplex is `A_n = Γ_k(Φ_n) ⊗ Λ_k(Ψ_n)`, `Φ_n = k^{n+1}`,
`Ψ_n = Φ_n / k T`, and `Â` its completion (all weights). In the basis `T, U_0, …, U_{n−1}`,
`U_r = X_0 + ⋯ + X_r` (Grothendieck's coordinates, page 195), it is
`k{T} ⊗ ⨂_r (Γ(k U_r) ⊗ Λ(k dU_r))`. Here it is the coefficient model of
`Grothendieck/RingTheory/Folder136.lean`: a (completed) form is its coefficient function
`f a β J`, the coefficient of `T^{[a]} U^{[β]} dU_J`, over a finite linearly ordered set `σ` of
variables (`σ = Fin n`), with the differential `pdD`.

## Example `ex:parity` (§ 6.2), checked

Over `k = 𝔽₂`, `φ(U_r^{[a]}) = U_r^{[a]} + a U_r^{[a−1]} dU_r`, `φ(dU_r) = dU_r`,
`φ(T^{[a]}) = T^{[a]}`. Everything below holds over any commutative ring `k` with `2 = 0`, and
`2 = 0` is necessary.

* `parity_identity`: the displayed identity
  `(a+b) C(a+b,a) − a C(a+b−1,b) − b C(a+b−1,a) = 2 (a+b−1)!/((a−1)!(b−1)!)`, for `a, b ≥ 1`
  (written `a + 1`, `b + 1`), in `ℕ`; and `factorial_div_eq`: the quotient is
  `(a+b+1) C(a+b,a)`.
* Compatibility with products, in one variable (`Forms1`: the completed `Γ(k U) ⊗ Λ(k dU)`,
  pairs of coefficient sequences, product `mul1` by binomial convolution):
  `phi1_mul` (`φ(xy) = φ(x) φ(y)` when `2 = 0`) and `phi1_mul_iff` (`φ` is multiplicative iff
  `2 = 0`: on `U · U` the defect is `2 U dU`), `phi1_one`, `phi1_dp` (the formula of the paper),
  `phi1_d` (`φ d = d φ`, in any ring), `phi1_phi1_iff` (`φ² = id` iff `2 = 0`). The proof is not
  the paper's coefficient comparison: with `E` the weight derivation and `s = d` the shift,
  `φ − 1 = s ∘ E`, and the defect of the Leibniz rule is `E x · s y + s x · E y`, twice the
  same term (`conv_E_s`), which is the paper's `2 (a+b−1)!/((a−1)!(b−1)!)` coefficientwise.
* In all variables, on the coefficient model, for `2 = 0`: `parity` (the formula
  `(φ f)(a, β, J) = ∑_{K ⊆ J} ∏_{r ∈ K} (β_r + 1) · f(a, β + 1_K, J ∖ K)`, which is
  `T^{[a]} U^{[γ]} dU_I ↦ T^{[a]} ∏_r (U_r^{[γ_r]} + γ_r U_r^{[γ_r − 1]} dU_r) dU_I` expanded);
  `parity_parity` (`φ² = id`: the term of `L ⊆ J` comes `2^{|L|}` times), `pdD_parity`
  (`φ` commutes with `d`), `pdP_parity` (`φ` is the identity on the constants `T^{[a]}`, the
  `u = id` of the paper), `parity_cohomology`: on each simplex `φ` acts as the identity on
  cohomology, `φ f − f = d (H (φ f − f))` for every cocycle `f`, with Grothendieck's contracting
  homotopy `pdH` of `Folder136` (`pdH_pdD_add`, which gives `pd_row_cohomology`). This is
  Theorem C(2) for this `φ` and `X` a simplex, proved directly.
* `parity_example` (the end of the example): on `Δ²` over `ℤ/2`,
  `z = d(U_0 U_1^{[2]}) = U_1^{[2]} dU_0 + U_0 U_1 dU_1` (`pdD_example`) and
  `φ(z) = z + U_1 dU_0 dU_1` (through `parity_mono_example`, `φ(U_0 U_1^{[2]}) = U_0 U_1^{[2]} +
  U_1^{[2]} dU_0`, and `pdD_example'`), and `parity_example_ne`: `φ(z) ≠ z`, so `φ` does not
  respect the degree of forms (it respects the weight).
* `initial_segment` (the sentence « a monotone map takes `U_r` to one of the `U_s`, to `T`, or to
  `0` »): for `θ` monotone, `U_r ∘ θ` is the indicator of an initial segment `{j < s}`, that is
  `0` (`s = 0`), `T` (`s = m + 1`) or `U_{s−1}`.

Nothing in the example is found wrong. Two remarks. The paper's check of the compatibility with
products is in one variable; in several variables `A_n` is the tensor product of the
one-variable factors and `k{T}`, which in characteristic `2` is the ordinary tensor product of
commutative algebras, and `φ` is the tensor product of the one-variable `φ`'s — this reduction
is not formalised (the coefficient model has no product). Nor is the commutation with the
simplicial operators beyond `initial_segment`: the operators of the model in the coordinates
`U_r` are not built (`Folder136` notes the same for the coordinates `(T, Y)`); with
`initial_segment` it reduces to the three substitutions `U ↦ U_s`, `U ↦ T` (`dT = 0`), `U ↦ 0`.
In Grothendieck's analysis the condition `2B_i = 0` (`B_i = i U^{[i−1]}` here, so it is
`2 = 0`, the case « vrai si `2·1_k = 0` » of the margin of page 193) comes from the commutation
of the images of the `U_r^{(i)}` and `dU_s` in several variables (page 199); in the paper's
example it shows up already in the product `U · U` of one variable (`phi1_mul_iff`).

## Not formalised (out of reach)

Theorems A, B, C(1) and C(3) (commutative algebras in derived categories of graded modules,
`E_∞`-algebras, Mandell's theorem); Theorem C(2) in general and Lemma 6.1 (Eilenberg–MacLane
objects, homotopy classes of maps from a simplicial set); Proposition 2.1 beyond one simplex
(`pd_row_cohomology` is the simplex case); Proposition 3.1 and Remarks 3.2–3.5 (the functor
`L`; its binomial step is `not_dvd_choose_pow_sub_one`, and Théorème 1 of page 22 is
`binomial_shadow_existsUnique`, both in `Folder136`, used by the paper through
hexagon:2611.00125); the assertion attributed to page 179 that, when `2` is not a zero divisor,
every automorphism respects the degree (page 179 reads « Si 2 est inversible »).

The paper is not evidence for any statement of the manuscript.

## References

* hexagon:2612.06340v1, § 6.2, Example `ex:parity` and Theorem C(2)
* A. Grothendieck, folder 136, pp. 161–179, 193–199; `Grothendieck/RingTheory/Folder136.lean`
-/

@[expose] public section

namespace Grothendieck.Alderliefste2612_06340

open Finset Grothendieck.Folder136

/-! ### The identity of the example -/

/-- `(a+b+1)!/(a! b!) = (a+b+1) C(a+b, a)`: the quotient of the example is an integer. -/
theorem factorial_div_eq (a b : ℕ) :
    (a + b + 1).factorial / (a.factorial * b.factorial) = (a + b + 1) * (a + b).choose a := by
  have h := Nat.add_choose_mul_factorial_mul_factorial a b
  rw [← Nat.choose_symm_add] at h
  rw [Nat.factorial_succ, ← h]
  have hp : 0 < a.factorial * b.factorial := Nat.mul_pos a.factorial_pos b.factorial_pos
  rw [show (a + b + 1) * ((a + b).choose a * a.factorial * b.factorial) =
    (a + b + 1) * (a + b).choose a * (a.factorial * b.factorial) by ring,
    Nat.mul_div_cancel _ hp]

/-- **The identity of Example `ex:parity`**, for `a + 1, b + 1 ≥ 1`:
`(a+b+2) C(a+b+2, a+1) = (a+1) C(a+b+1, b+1) + (b+1) C(a+b+1, a+1) + 2 (a+b+1)!/(a! b!)`, the
difference of the coefficients of `U^{[a+b+1]} dU` in `φ(U^{[a+1]} U^{[b+1]})` and in
`φ(U^{[a+1]}) φ(U^{[b+1]})`. -/
theorem parity_identity (a b : ℕ) :
    (a + b + 2) * (a + b + 2).choose (a + 1) =
      (a + 1) * (a + b + 1).choose (b + 1) + (b + 1) * (a + b + 1).choose (a + 1) +
        2 * ((a + b + 1).factorial / (a.factorial * b.factorial)) := by
  rw [factorial_div_eq]
  have e1 : (a + b + 2).choose (a + 1) * (a + 1) = (a + b + 2) * (a + b + 1).choose a := by
    have := Nat.add_one_mul_choose_eq (a + b + 1) a
    rw [show a + b + 1 + 1 = a + b + 2 by ring] at this
    exact this.symm
  have e2 : (a + b + 1).choose a * (b + 1) = (a + b + 1) * (a + b).choose a := by
    have := Nat.choose_mul_succ_eq (a + b) a
    rw [show a + b + 1 - a = b + 1 by omega] at this
    rw [← this, mul_comm]
  have e3 : (a + b + 1).choose (a + 1) * (a + 1) = (a + b + 1) * (a + b).choose a :=
    (Nat.add_one_mul_choose_eq (a + b) a).symm
  have e4 : (a + b + 1).choose (b + 1) = (a + b + 1).choose a :=
    (Nat.choose_symm_of_eq_add (by ring)).symm
  rw [e4]
  apply Nat.eq_of_mul_eq_mul_right (show 0 < (a + 1) * (b + 1) by positivity)
  zify at e1 e2 e3 ⊢
  linear_combination ((a + b + 2 : ℤ) * (b + 1)) * e1 +
    ((a + b + 2 : ℤ) ^ 2 - (a + 1) ^ 2) * e2 - ((b : ℤ) + 1) ^ 2 * e3

/-! ### One variable: compatibility with products -/

variable {k : Type*} [CommRing k]

/-- The completed forms in one variable, `Γ(k U) ⊗ Λ(k dU)` with all weights: `x.1 n` is the
coefficient of `U^{[n]}`, `x.2 n` that of `U^{[n]} dU`. -/
abbrev Forms1 (k : Type*) := (ℕ → k) × (ℕ → k)

/-- The product of divided powers on coefficients: `U^{[i]} U^{[j]} = C(i+j, i) U^{[i+j]}`. -/
def conv (p p' : ℕ → k) : ℕ → k :=
  fun n => ∑ x ∈ antidiagonal n, (n.choose x.1 : k) * (p x.1 * p' x.2)

/-- The product of `Γ(k U) ⊗ Λ(k dU)` (`dU² = 0`). -/
def mul1 (x y : Forms1 k) : Forms1 k := (conv x.1 y.1, conv x.1 y.2 + conv x.2 y.1)

/-- The unit `U^{[0]} = 1`. -/
def one1 : Forms1 k := (Pi.single 0 1, 0)

/-- `U^{[a]}`. -/
def dpU (a : ℕ) : Forms1 k := (Pi.single a 1, 0)

/-- `U^{[a]} dU`. -/
def dpUdU (a : ℕ) : Forms1 k := (0, Pi.single a 1)

/-- The differential, `d U^{[n+1]} = U^{[n]} dU`, `d(U^{[n]} dU) = 0`. -/
def d1 (x : Forms1 k) : Forms1 k := (0, fun n => x.1 (n + 1))

/-- **The automorphism of the example** in one variable:
`U^{[a]} ↦ U^{[a]} + a U^{[a−1]} dU`, `U^{[a]} dU ↦ U^{[a]} dU`. -/
def phi1 (x : Forms1 k) : Forms1 k := (x.1, fun n => x.2 n + ((n : k) + 1) * x.1 (n + 1))

/-- The formula of the example: `φ(U^{[a+1]}) = U^{[a+1]} + (a+1) U^{[a]} dU`. -/
theorem phi1_dp (a : ℕ) :
    phi1 (dpU (a + 1) : Forms1 k) = dpU (a + 1) + ((a : k) + 1) • dpUdU a := by
  ext n
  · simp [phi1, dpU, dpUdU]
  · by_cases h : n = a
    · subst h; simp [phi1, dpU, dpUdU]
    · simp [phi1, dpU, dpUdU, Pi.single_apply, h]

/-- `φ` commutes with `d` (in every ring). -/
theorem phi1_d (x : Forms1 k) : phi1 (d1 x) = d1 (phi1 x) := by
  ext n <;> simp [phi1, d1]

/-- `φ(1) = 1`. -/
theorem phi1_one : phi1 (one1 : Forms1 k) = one1 := by
  ext n
  · rfl
  · simp [phi1, one1]

theorem conv_add_right (p q q' : ℕ → k) : conv p (q + q') = conv p q + conv p q' := by
  funext n
  simp [conv, mul_add, Finset.sum_add_distrib]

theorem conv_add_left (p p' q : ℕ → k) : conv (p + p') q = conv p q + conv p' q := by
  funext n
  simp [conv, add_mul, mul_add, Finset.sum_add_distrib]

/-- The Leibniz rule for the shift `d`: `C(n+1, i) = C(n, i−1) + C(n, i)`. -/
theorem conv_succ (p p' : ℕ → k) (n : ℕ) :
    conv p p' (n + 1) = conv p (fun m => p' (m + 1)) n + conv (fun m => p (m + 1)) p' n := by
  simp only [conv]
  rw [Finset.sum_antidiagonal_choose_succ_mul (fun i j => p i * p' j)]
  congr 1
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [HasAntidiagonal.mem_antidiagonal] at hx
  rw [Nat.choose_symm_of_eq_add hx.symm]

/-- The weight is additive: `n C(n, i) = i C(n, i) + j C(n, i)` for `i + j = n`. -/
theorem conv_weight (p p' : ℕ → k) (n : ℕ) :
    (n : k) * conv p p' n =
      conv (fun m => (m : k) * p m) p' n + conv p (fun m => (m : k) * p' m) n := by
  simp only [conv, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [HasAntidiagonal.mem_antidiagonal] at hx
  rw [← hx]
  push_cast
  ring

/-- `E x · s y = s x · E y`, with `E` the weight and `s` the shift: both are
`∑ (a+b−1)!/((a−1)!(b−1)!) x_a y_b`. -/
theorem conv_E_s (p p' : ℕ → k) (n : ℕ) :
    conv (fun m => (m : k) * p m) (fun m => p' (m + 1)) n =
      conv (fun m => p (m + 1)) (fun m => (m : k) * p' m) n := by
  cases n with
  | zero => simp [conv]
  | succ m =>
    simp only [conv]
    rw [Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ']
    simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [HasAntidiagonal.mem_antidiagonal] at hx
    have h := Nat.choose_succ_right_eq (m + 1) x.1
    rw [show m + 1 - x.1 = x.2 + 1 by omega] at h
    have h' := congrArg (Nat.cast : ℕ → k) h
    push_cast at h'
    push_cast
    linear_combination (p (x.1 + 1) * p' (x.2 + 1)) * h'

/-- The defect of multiplicativity: `(n+1) (xy)_{n+1} = (x · Dy)_n + (Dx · y)_n + 2 (E x · s y)_n`
with `D x = s (E x)` the term added by `φ`. -/
theorem conv_defect (p p' : ℕ → k) (n : ℕ) :
    ((n : k) + 1) * conv p p' (n + 1) =
      conv p (fun m => ((m : k) + 1) * p' (m + 1)) n +
        conv (fun m => ((m : k) + 1) * p (m + 1)) p' n +
          2 * conv (fun m => (m : k) * p m) (fun m => p' (m + 1)) n := by
  have h := conv_weight p p' (n + 1)
  rw [conv_succ (fun m => (m : k) * p m) p', conv_succ p (fun m => (m : k) * p' m)] at h
  push_cast at h
  rw [h, two_mul]
  nth_rewrite 2 [conv_E_s]
  ring

/-- **Compatibility with products** (the paper's check): over a ring with `2 = 0`,
`φ(xy) = φ(x) φ(y)`. -/
theorem phi1_mul (h2 : (2 : k) = 0) (x y : Forms1 k) :
    phi1 (mul1 x y) = mul1 (phi1 x) (phi1 y) := by
  ext n
  · rfl
  · simp only [phi1, mul1, Pi.add_apply]
    have e1 : (fun m : ℕ => y.2 m + ((m : k) + 1) * y.1 (m + 1)) =
        y.2 + fun m : ℕ => ((m : k) + 1) * y.1 (m + 1) := rfl
    have e2 : (fun m : ℕ => x.2 m + ((m : k) + 1) * x.1 (m + 1)) =
        x.2 + fun m : ℕ => ((m : k) + 1) * x.1 (m + 1) := rfl
    rw [e1, e2, conv_add_right, conv_add_left, Pi.add_apply, Pi.add_apply, conv_defect, h2]
    ring

/-- **`2 = 0` is necessary**: `φ` is multiplicative iff `2 = 0` in `k` (on `U · U` the defect
is `2 U dU`). -/
@[montpellier "136, 193"]
theorem phi1_mul_iff : (∀ x y : Forms1 k, phi1 (mul1 x y) = mul1 (phi1 x) (phi1 y)) ↔
    (2 : k) = 0 := by
  refine ⟨fun h => ?_, fun h2 => phi1_mul h2⟩
  have := congrArg (fun z => z.2 1) (h (dpU 1) (dpU 1))
  simp [phi1, mul1, dpU, conv, Finset.Nat.sum_antidiagonal_succ, Pi.single_apply] at this
  linear_combination this

/-- **`φ² = id` iff `2 = 0`**: `φ(φ(U)) = U + 2 dU`. -/
theorem phi1_phi1_iff : (∀ x : Forms1 k, phi1 (phi1 x) = x) ↔ (2 : k) = 0 := by
  constructor
  · intro h
    have := congrArg (fun z => z.2 0) (h (dpU 1))
    simp [phi1, dpU] at this
    linear_combination this
  · intro h2 x
    ext n
    · rfl
    · simp only [phi1]
      linear_combination ((n : k) + 1) * x.1 (n + 1) * h2

/-! ### All variables: the coefficient model of `Folder136` -/

section Model

variable {σ : Type*} [LinearOrder σ]

/-- The indicator `1_K` of a set of variables, as an exponent. -/
def ind (K : Finset σ) : σ → ℕ := fun r => if r ∈ K then 1 else 0

/-- **The automorphism of the example on coefficients**:
`(φ f)(a, β, J) = ∑_{K ⊆ J} ∏_{r ∈ K} (β_r + 1) · f(a, β + 1_K, J ∖ K)`, the coefficient of
`T^{[a]} U^{[β]} dU_J` in `φ` of the form with coefficients `f` (signs are dropped: `2 = 0`). -/
def parity (f : ℕ → (σ → ℕ) → Finset σ → k) : ℕ → (σ → ℕ) → Finset σ → k :=
  fun a β J => ∑ K ∈ J.powerset, (∏ r ∈ K, ((β r + 1 : ℕ) : k)) * f a (β + ind K) (J \ K)

theorem ind_empty : ind (∅ : Finset σ) = 0 := by
  funext r; simp [ind]

theorem ind_union {K K' : Finset σ} (h : Disjoint K K') :
    ind K + ind K' = ind (K ∪ K') := by
  funext r
  by_cases h1 : r ∈ K
  · have h2 : r ∉ K' := Finset.disjoint_left.1 h h1
    simp [ind, h1, h2]
  · by_cases h2 : r ∈ K' <;> simp [ind, h1, h2]

theorem ind_insert {K : Finset σ} {j : σ} (h : j ∉ K) :
    ind K + Pi.single j 1 = ind (insert j K) := by
  funext r
  by_cases h1 : r = j
  · subst h1; simp [ind, h]
  · simp [ind, h1]

theorem kSign_eq_one (h2 : (2 : k) = 0) (J : Finset σ) (j : σ) : (kSign J j : k) = 1 := by
  have h : (-1 : k) = 1 := by linear_combination -h2
  simp [kSign, h]

theorem pdD_sub (f g : ℕ → (σ → ℕ) → Finset σ → k) : pdD (f - g) = pdD f - pdD g := by
  funext a β J
  simp [pdD, mul_sub, Finset.sum_sub_distrib]

theorem pdD_add (f g : ℕ → (σ → ℕ) → Finset σ → k) : pdD (f + g) = pdD f + pdD g := by
  funext a β J
  simp [pdD, mul_add, Finset.sum_add_distrib]

/-- **`φ` commutes with `d`.** -/
theorem pdD_parity (h2 : (2 : k) = 0) (f : ℕ → (σ → ℕ) → Finset σ → k) :
    pdD (parity f) = parity (pdD f) := by
  funext a β J
  simp only [pdD, parity, kSign_eq_one h2, one_mul, Finset.mul_sum]
  rw [Finset.sum_comm' (t' := J.powerset) (s' := fun K => J \ K)]
  · refine Finset.sum_congr rfl fun K hK => Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_sdiff] at hj
    congr 1
    · refine Finset.prod_congr rfl fun r hr => ?_
      have : r ≠ j := fun h => hj.2 (h ▸ hr)
      simp [this]
    · rw [add_right_comm, Finset.erase_sdiff_comm]
  · intro j K
    simp only [Finset.mem_powerset, Finset.mem_sdiff]
    constructor
    · rintro ⟨hj, hK⟩
      refine ⟨⟨hj, fun h => ?_⟩, hK.trans (Finset.erase_subset _ _)⟩
      have := hK h
      simp at this
    · rintro ⟨⟨hj, hjK⟩, hK⟩
      exact ⟨hj, fun x hx => Finset.mem_erase.2 ⟨fun h => hjK (h ▸ hx), hK hx⟩⟩

/-- **`φ² = id`**: the term of `L ⊆ J` in `φ(φ f)` comes `2^{|L|}` times. -/
theorem parity_parity (h2 : (2 : k) = 0) (f : ℕ → (σ → ℕ) → Finset σ → k) :
    parity (parity f) = f := by
  funext a β J
  set G : Finset σ → k := fun L => (∏ r ∈ L, ((β r + 1 : ℕ) : k)) * f a (β + ind L) (J \ L)
  have inner : ∀ K ∈ J.powerset,
      (∏ r ∈ K, ((β r + 1 : ℕ) : k)) * parity f a (β + ind K) (J \ K) =
        ∑ L ∈ J.powerset with K ⊆ L, G L := by
    intro K hK
    rw [Finset.mem_powerset] at hK
    simp only [parity, Finset.mul_sum]
    refine Finset.sum_nbij' (fun K' => K ∪ K') (fun L => L \ K) ?_ ?_ ?_ ?_ ?_
    · intro K' hK'
      simp only [Finset.mem_powerset, Finset.mem_filter] at hK' ⊢
      exact ⟨Finset.union_subset hK (hK'.trans Finset.sdiff_subset), Finset.subset_union_left⟩
    · intro L hL
      simp only [Finset.mem_powerset, Finset.mem_filter] at hL ⊢
      exact Finset.sdiff_subset_sdiff hL.1 le_rfl
    · intro K' hK'
      simp only [Finset.mem_powerset] at hK'
      exact Finset.union_sdiff_cancel_left (Finset.disjoint_of_subset_right hK'
        Finset.disjoint_sdiff)
    · intro L hL
      simp only [Finset.mem_filter] at hL
      exact Finset.union_sdiff_of_subset hL.2
    · intro K' hK'
      simp only [Finset.mem_powerset] at hK'
      have hd : Disjoint K K' := Finset.disjoint_of_subset_right hK' Finset.disjoint_sdiff
      simp only [G]
      rw [← mul_assoc, Finset.prod_union hd, add_assoc, ind_union hd, sdiff_sdiff_left]
      congr 2
      refine Finset.prod_congr rfl fun r hr => ?_
      have : r ∉ K := fun h => Finset.disjoint_left.1 hd h hr
      simp [ind, this]
  change ∑ K ∈ J.powerset, _ = _
  rw [Finset.sum_congr rfl inner,
    Finset.sum_comm' (t' := J.powerset) (s' := fun L => L.powerset)]
  · simp only [Finset.sum_const, Finset.card_powerset]
    rw [Finset.sum_eq_single (∅ : Finset σ)]
    · simp [G, ind_empty]
    · intro L _ hL
      obtain ⟨n, hn⟩ : ∃ n, L.card = n + 1 :=
        Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.2 (Finset.ne_empty_iff_nonempty.1 hL))
      rw [hn, nsmul_eq_mul]
      push_cast
      rw [pow_succ, h2, mul_zero, zero_mul]
    · intro h; exact absurd (Finset.empty_mem_powerset J) h
  · intro K L
    simp only [Finset.mem_powerset, Finset.mem_filter]
    constructor
    · rintro ⟨_, hL, hKL⟩; exact ⟨hKL, hL⟩
    · rintro ⟨hKL, hL⟩; exact ⟨hKL.trans hL, hL, hKL⟩

variable [Fintype σ]

/-- **`φ` is the identity on the constants `T^{[a]}`** (`u = id`): `P φ = P`. -/
theorem pdP_parity (f : ℕ → (σ → ℕ) → Finset σ → k) : pdP (parity f) = pdP f := by
  funext a β I
  simp only [pdP]
  split_ifs with h
  · have hI : I = ∅ := by
      rw [← Finset.subset_empty, ← h]; exact Finset.subset_union_left
    subst hI
    simp [parity, ind_empty]
  · rfl

/-- **`φ` acts as the identity on the cohomology of a simplex** (Theorem C(2) for this `φ`, on
`Δ^m`): for every cocycle `f`, `φ f − f` is the coboundary of `H(φ f − f)`, `H` the contracting
homotopy of `Folder136`. -/
theorem parity_cohomology (h2 : (2 : k) = 0) {f : ℕ → (σ → ℕ) → Finset σ → k}
    (hf : pdD f = 0) : parity f - f = pdD (pdH (parity f - f)) := by
  have hd : pdD (parity f - f) = 0 := by
    rw [pdD_sub, pdD_parity h2, hf, sub_zero]
    funext a β J
    simp [parity]
  funext a β J
  have h := pdH_pdD_add (parity f - f) a β J
  rw [hd, pdH_zero] at h
  have hP : pdP (parity f - f) a β J = 0 := by
    have := congrFun (congrFun (congrFun (pdP_parity f) a) β) J
    simp only [pdP, Pi.sub_apply] at this ⊢
    split_ifs <;> simp_all
  rw [hP, sub_zero] at h
  simpa using h.symm

end Model

/-! ### The cocycle on `Δ²` -/

section Example

variable {σ : Type*} [LinearOrder σ] [Fintype σ]

/-- The monomial `T^{[a]} U^{[γ]} dU_I`, as a coefficient function over `ℤ/2`. -/
def mono (a : ℕ) (γ : σ → ℕ) (I : Finset σ) : ℕ → (σ → ℕ) → Finset σ → ZMod 2 :=
  fun a' β J => if a' = a ∧ β = γ ∧ J = I then 1 else 0

/-- `φ` on a monomial: the coefficient of `T^{[a']} U^{[β]} dU_J` in `φ(T^{[a]} U^{[γ]} dU_I)`. -/
theorem parity_mono (a : ℕ) (γ : σ → ℕ) (I : Finset σ) (a' : ℕ) (β : σ → ℕ) (J : Finset σ) :
    parity (mono a γ I) a' β J =
      if I ⊆ J ∧ a' = a ∧ β + ind (J \ I) = γ then ∏ r ∈ J \ I, ((β r + 1 : ℕ) : ZMod 2)
      else 0 := by
  simp only [parity, mono]
  rw [Finset.sum_eq_single (J \ I)]
  · by_cases hI : I ⊆ J
    · simp [Finset.sdiff_sdiff_eq_self hI, hI]
    · have : J \ (J \ I) ≠ I := fun h => hI (h ▸ Finset.sdiff_subset)
      simp [hI]
  · intro K hK hKI
    rw [Finset.mem_powerset] at hK
    have : J \ K ≠ I := by
      rintro rfl
      exact hKI (Finset.sdiff_sdiff_eq_self hK).symm
    simp [this]
  · intro h; exact absurd (Finset.mem_powerset.2 Finset.sdiff_subset) h

/-- `d` on a monomial, over `ℤ/2`. -/
theorem pdD_mono (a : ℕ) (γ : σ → ℕ) (I : Finset σ) (a' : ℕ) (β : σ → ℕ) (J : Finset σ) :
    pdD (mono a γ I) a' β J =
      ∑ j ∈ J, if a' = a ∧ β + Pi.single j 1 = γ ∧ J.erase j = I then 1 else 0 := by
  simp only [pdD, mono, kSign_eq_one (k := ZMod 2) rfl, one_mul]

/-- `φ(U_0 U_1^{[2]}) = U_0 U_1^{[2]} + U_1^{[2]} dU_0` on `Δ²`. -/
theorem parity_mono_example :
    parity (mono 0 ![1, 2] ∅ : ℕ → (Fin 2 → ℕ) → Finset (Fin 2) → ZMod 2) =
      mono 0 ![1, 2] ∅ + mono 0 ![0, 2] {0} := by
  funext a β J
  rw [parity_mono, Pi.add_apply, Pi.add_apply]
  simp only [Finset.empty_subset, true_and, Finset.sdiff_empty]
  have hJ : J = ∅ ∨ J = {0} ∨ J = {1} ∨ J = {0, 1} := by revert J; decide
  rcases hJ with rfl | rfl | rfl | rfl <;>
    simp only [mono, funext_iff, Fin.forall_fin_two, ind, Pi.add_apply] <;>
    split_ifs <;> simp_all (decide := true)

/-- `z = d(U_0 U_1^{[2]}) = U_1^{[2]} dU_0 + U_0 U_1 dU_1` on `Δ²`. -/
theorem pdD_example :
    pdD (mono 0 ![1, 2] ∅ : ℕ → (Fin 2 → ℕ) → Finset (Fin 2) → ZMod 2) =
      mono 0 ![0, 2] {0} + mono 0 ![1, 1] {1} := by
  funext a β J
  rw [pdD_mono, Pi.add_apply, Pi.add_apply]
  have hJ : J = ∅ ∨ J = {0} ∨ J = {1} ∨ J = {0, 1} := by revert J; decide
  rcases hJ with rfl | rfl | rfl | rfl <;>
    simp only [Finset.sum_empty, Finset.sum_singleton,
      Finset.sum_insert (show (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) by decide), mono, funext_iff,
      Fin.forall_fin_two, Pi.add_apply, Pi.single_apply] <;>
    split_ifs <;> simp_all (decide := true)

/-- `d(U_1^{[2]} dU_0) = U_1 dU_0 dU_1` (signs are irrelevant over `ℤ/2`). -/
theorem pdD_example' :
    pdD (mono 0 ![0, 2] {0} : ℕ → (Fin 2 → ℕ) → Finset (Fin 2) → ZMod 2) =
      mono 0 ![0, 1] {0, 1} := by
  funext a β J
  rw [pdD_mono]
  have hJ : J = ∅ ∨ J = {0} ∨ J = {1} ∨ J = {0, 1} := by revert J; decide
  rcases hJ with rfl | rfl | rfl | rfl <;>
    simp only [Finset.sum_empty, Finset.sum_singleton,
      Finset.sum_insert (show (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) by decide), mono, funext_iff,
      Fin.forall_fin_two, Pi.add_apply, Pi.single_apply] <;>
    split_ifs <;> simp_all (decide := true)

/-- **The cocycle of the example** on `Δ²` over `ℤ/2`: `φ(z) = z + U_1 dU_0 dU_1` for
`z = d(U_0 U_1^{[2]})`; `φ` does not respect the degree of forms. -/
theorem parity_example :
    parity (pdD (mono 0 ![1, 2] ∅ : ℕ → (Fin 2 → ℕ) → Finset (Fin 2) → ZMod 2)) =
      pdD (mono 0 ![1, 2] ∅) + mono 0 ![0, 1] {0, 1} := by
  rw [← pdD_parity (by decide), parity_mono_example, pdD_add, pdD_example']

/-- The added term `U_1 dU_0 dU_1` is not zero: `φ(z) ≠ z`. -/
theorem parity_example_ne :
    parity (pdD (mono 0 ![1, 2] ∅ : ℕ → (Fin 2 → ℕ) → Finset (Fin 2) → ZMod 2)) ≠
      pdD (mono 0 ![1, 2] ∅) := by
  rw [parity_example]
  intro h
  have := congrFun (congrFun (congrFun h 0) ![0, 1]) {0, 1}
  simp [mono] at this

end Example

/-! ### Monotone maps and the coordinates `U_r` -/

/-- **A monotone map takes `U_r` to `0`, `T` or some `U_s`**: for `θ : [m] → [n]` monotone,
`U_r ∘ θ`, the indicator of `{j | θ j ≤ r}`, is the indicator of an initial segment
`{j | j < s}`, `0 ≤ s ≤ m + 1` (`s = 0`: `0`; `s = m + 1`: `T`; otherwise `U_{s−1}`). -/
theorem initial_segment {m n : ℕ} (θ : Fin (m + 1) → Fin (n + 1)) (hθ : Monotone θ) (r : ℕ) :
    ∃ s ≤ m + 1, ∀ j : Fin (m + 1), ((θ j : ℕ) ≤ r ↔ (j : ℕ) < s) := by
  classical
  set S := (Finset.univ : Finset (Fin (m + 1))).filter fun j => (θ j : ℕ) ≤ r
  refine ⟨S.card, ?_, fun j => ⟨fun hj => ?_, fun hj => ?_⟩⟩
  · simpa using Finset.card_le_univ S
  · have : Finset.Iic j ⊆ S := fun i hi => by
      rw [Finset.mem_Iic] at hi
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact le_trans (Fin.le_iff_val_le_val.1 (hθ hi)) hj
    have := Finset.card_le_card this
    rw [Fin.card_Iic] at this
    omega
  · by_contra hr
    have : S ⊆ Finset.Iio j := fun i hi => by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rw [Finset.mem_Iio]
      by_contra hij
      exact hr (le_trans (Fin.le_iff_val_le_val.1 (hθ (not_lt.1 hij))) hi)
    have := Finset.card_le_card this
    rw [Fin.card_Iio] at this
    omega

end Grothendieck.Alderliefste2612_06340
