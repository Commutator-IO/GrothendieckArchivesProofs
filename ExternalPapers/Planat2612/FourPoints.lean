/-
Copyright (c) 2026 GrothendieckArchivesProofs contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GrothendieckArchivesProofs contributors
-/
module

public import Mathlib
public import Grothendieck.AlgebraicGeometry.Folder140_1
import Grothendieck.Attr

/-!
# Planat, arXiv:2612.15142: the four-point computation (§ 5.1) and the hexagonal torus (§ 7)

M. Planat, *Picard groups of marked and unordered configurations on the projective line in
arbitrary characteristic, after a table of Grothendieck*, arXiv:2612.15142v1 (9 December 2026).

Section 5.1 reproves the assertion of folder 140-1, p. 22 (`H¹(U_{0,3}, 𝔖₃; 𝔾_m) ≃ ℤ/6`, and
`ℤ/3` in characteristic two) with the tangent cocycle `J_σ(λ) = 1/(σ⁻¹)′(λ)`. Most of it is
already in `Folder140_1` (and `Folder146` for the anharmonic group); this file adds the
statements of the paper that are not there, in the conventions of the paper, and links them:

* `Folder140_1.card_H1_VJ` is `H¹(Σ, Q) ≅ ℤ/3` (`Q = V(J)`, the degree-zero lattice);
  `Folder140_1.card_H1_dvd` is the bound `3 |μ₂(R)|` from the long exact sequence of (6);
  `Folder140_1.H1_units`, `Folder140_1.H1_units_char_two` are the orders `6` and `3`.
* `Folder140_1.tan` is the cocycle `σ ↦ (σ⁻¹)′(λ)`; the paper's `J_σ = 1/(σ⁻¹)′(λ)` is its
  inverse, `−tan` additively: its class is the opposite one and has the same order.

## Main results

* `J_sigma`, `J_beta`, `hasDerivAt_anh5`, `hasDerivAt_anh2` (§ 5.1): for the three-cycle
  `σ(λ) = 1/(1 − λ)` (`Folder146.anh 4`, inverse `Folder146.anh 5`), `J_σ = σ′(σ⁻¹λ) =
  1/(σ⁻¹)′(λ) = λ²`; for the transposition `β(λ) = 1 − λ`, `J_β = −1`; the `Folder146.der` are
  the derivatives.
* `ev_divJ`, `divJ_sigma`, `not_coboundary_divJ`, `coboundary_divJ_Z3` (§ 5.1): `div(J_σ) =
  (2, 0, −2)` in the coordinates `0, 1, ∞`; it is not `σv − v` for any `v ∈ Q` (`3v₀ = −2`), but
  it is `σv − v` for `v = (0, 0, 2) ∈ ℤ³`.
* `divJ`, `addOrderOf_divJ` (§ 5.1): `σ ↦ div(J_σ)` is a cocycle with values in `Q` whose class
  has order `3` in `H¹(Σ, Q) ≅ ℤ/3`.
* `cob_Z3`, `card_H1_Z3`, `invariants_Z3`, `invariants_VJ` (§ 5.1): `H¹(Σ, ℤ³) = 0` for the
  permutation module (Mathlib's `groupCohomology.H1`), `(ℤ³)^Σ = ℤ (1, 1, 1)`, whose degree is
  `3`, and `Q^Σ = 0`.
* `coboundary_beta`, `not_coboundary_beta` (§ 5.1): a coboundary `u(β⁻¹λ)/u(λ)` of
  `u = c λ^a (1 − λ)^b` is `(λ/(1 − λ))^{b−a}`; none is `J_β = −1` when `2 ≠ 0`.
* `A2rot`, `A2rot_alpha`, `A2rot_beta`, `smul_alpha`, `smul_beta`, `det_one_sub_A2rot`,
  `card_quotient_A2rot`, `fixed_classes` (§ 7, Proposition 10): the three-cycle acts on
  `Q = A₂` by `α ↦ β`, `β ↦ −α − β`; `det(I − A) = 3`; `Λ/(A − I)Λ` has order `3`; the classes
  `x ∈ Λ ⊗ ℝ` with `Ax − x ∈ Λ` are those of `0`, `(α + 2β)/3`, `(2α + β)/3`.
* `sl2_counts` (§ 7): `−I`, `[[0, −1], [1, −1]]`, `[[0, −1], [1, 0]]`, `[[1, −1], [1, 0]]` lie
  in `SL₂(ℤ)`, have orders `2, 3, 4, 6` and `|det(I − A)| = 4, 3, 2, 1`; `det(I − A) = 2 − tr A`
  for `det A = 1` (`det_one_sub`).

## Not formalised

`Pic([U/Σ]) ≅ Pic(S) ⊕ H¹(Σ, Γ(U, O^×))` (descent of linearisations), the exact sequence (6)
over a regular base, Shapiro's lemma as such (`H¹(Σ, ℤ³) = 0` is proved directly), the
identification `T^{⟨A⟩} ≃ H¹(⟨A⟩, Λ)` of (7) and the restriction isomorphism
`H¹(Σ, Q) → H¹(C₃, Q)` of Proposition 10, and the deep-hole description.
-/

@[expose] public section

namespace Grothendieck.Planat2612

open Folder140_1 groupCohomology

/-! ## The cocycle `J` (§ 5.1) -/

section J

variable {K : Type*} [Field K]

/-- § 5.1: for `σ(λ) = 1/(1 − λ)` (`anh 4`, inverse `anh 5 : λ ↦ (λ − 1)/λ`),
`J_σ(λ) = σ′(σ⁻¹λ) = 1/(σ⁻¹)′(λ) = λ²`. -/
@[montpellier "140-1, 22"]
theorem J_sigma {x : K} (hx : Folder146.U x) :
    Folder146.anh 4 (Folder146.anh 5 x) = x ∧
    Folder146.der 4 (Folder146.anh 5 x) = x ^ 2 ∧ 1 / Folder146.der 5 x = x ^ 2 := by
  obtain ⟨h0, -⟩ := hx
  refine ⟨?_, ?_, ?_⟩ <;> simp only [Folder146.anh, Folder146.der] <;> field_simp <;> ring

/-- § 5.1: for `β(λ) = 1 − λ` (`anh 2`, an involution), `J_β = 1/(β⁻¹)′(λ) = −1`. -/
@[montpellier "140-1, 22"]
theorem J_beta (x : K) :
    Folder146.anh 2 (Folder146.anh 2 x) = x ∧ 1 / Folder146.der 2 x = -1 := by
  simp [Folder146.anh, Folder146.der]

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- `Folder146.der 5` is the derivative of `anh 5 : λ ↦ (λ − 1)/λ`. -/
theorem hasDerivAt_anh5 {x : 𝕜} (hx : x ≠ 0) :
    HasDerivAt (Folder146.anh 5) (Folder146.der 5 x) x := by
  rw [show (Folder146.anh 5 : 𝕜 → 𝕜) = fun y => (y - 1) / y from rfl,
    show Folder146.der 5 x = (1 * x - (x - 1) * 1) / x ^ 2 by
      change 1 / x ^ 2 = _; field_simp; ring]
  exact ((hasDerivAt_id' x).sub_const 1).div (hasDerivAt_id' x) hx

/-- `Folder146.der 2 = −1` is the derivative of `anh 2 : λ ↦ 1 − λ`. -/
theorem hasDerivAt_anh2 (x : 𝕜) : HasDerivAt (Folder146.anh 2) (Folder146.der 2 x) x := by
  rw [show (Folder146.anh 2 : 𝕜 → 𝕜) = fun y => 1 - y from rfl]
  exact (hasDerivAt_id' x).const_sub 1

end J

/-! ## The divisor of `J_σ` and `H¹(Σ, Q)` (§ 5.1) -/

/-- The three-cycle `0 ↦ 1 ↦ ∞ ↦ 0` induced by `σ(λ) = 1/(1 − λ)` (`∞` is `2`). -/
abbrev sig : G3 := finRotate 3

/-- `(2, 0, −2) ∈ Q`, the divisor of `λ²` at `0, 1, ∞`. -/
def v220 : VJ := ⟨![2, 0, -2], by
  change ∑ j, (![2, 0, -2] : Fin 3 → ℤ) j = 0; simp [Fin.sum_univ_three]⟩

/-- `(2, 0, −2)` is the divisor of `λ²`: in the model `Folder140_1.Units3` of the units of `U`,
the unit with divisor `v220` and constant `1` is `λ²`. -/
theorem ev_divJ {K : Type} [Field K] (x : K) : ev x (Units3.mk 0 v220) = x ^ 2 := by
  simp [ev, v220]

/-- The divisor cocycle of `J`, `σ ↦ div(J_σ) = 2[σ(∞)] − 2[∞] = −tanV σ`. -/
def divJ : Z1 G3 VJ :=
  ⟨fun σ => -tanV σ, fun σ τ => by ext j; simp [tanV, mul_inv_rev]; ring⟩

/-- § 5.1: `div(J_σ) = (2, 0, −2)`. -/
@[montpellier "140-1, 22"]
theorem divJ_sigma : (divJ : G3 → VJ) sig = v220 := by
  ext j; fin_cases j <;> rfl

/-- § 5.1: `σ(v₀, v₁, v_∞) = (v_∞, v₀, v₁)`, and `(2, 0, −2)` is not `σv − v` with `v ∈ Q`:
that would force `v₀ = v₁`, `v_∞ − v₀ = 2` and `3v₀ = −2`. -/
@[montpellier "140-1, 22"]
theorem not_coboundary_divJ :
    (∀ v : VJ, ((sig • v : VJ) : Fin 3 → ℤ) = ![(v : Fin 3 → ℤ) 2, (v : Fin 3 → ℤ) 0,
      (v : Fin 3 → ℤ) 1]) ∧ ¬ ∃ v : VJ, sig • v - v = v220 := by
  refine ⟨fun v => by ext j; fin_cases j <;> rfl, ?_⟩
  rintro ⟨v, hv⟩
  have h0 := congrArg (fun w : VJ => (w : Fin 3 → ℤ) 0) hv
  have h1 := congrArg (fun w : VJ => (w : Fin 3 → ℤ) 1) hv
  have hs : ∑ j, (v : Fin 3 → ℤ) j = 0 := v.property
  simp only [Fin.sum_univ_three] at hs
  change (v : Fin 3 → ℤ) 2 - (v : Fin 3 → ℤ) 0 = 2 at h0
  change (v : Fin 3 → ℤ) 0 - (v : Fin 3 → ℤ) 1 = 0 at h1
  omega

/-- In `ℤ³`, without the degree condition, `(2, 0, −2) = σv − v` for `v = (0, 0, 2)`. -/
theorem coboundary_divJ_Z3 :
    ∀ j, (![0, 0, 2] : Fin 3 → ℤ) (sig⁻¹ j) - (![0, 0, 2] : Fin 3 → ℤ) j =
      (v220 : Fin 3 → ℤ) j := by decide

/-- § 5.1: the class of `div(J)` in `H¹(Σ, Q) ≅ ℤ/3` has order three. -/
@[montpellier "140-1, 22"]
theorem addOrderOf_divJ : addOrderOf (QuotientAddGroup.mk divJ : Q G3 VJ) = 3 := by
  have hc : Nat.card (Q G3 VJ) = 3 := by rw [Nat.card_congr H1_VJ.toEquiv, Nat.card_zmod]
  have : Finite (Q G3 VJ) := Nat.finite_of_card_ne_zero (by omega)
  have hd := hc ▸ addOrderOf_dvd_natCard (QuotientAddGroup.mk divJ : Q G3 VJ)
  rcases (Nat.dvd_prime Nat.prime_three).1 hd with h | h
  · rw [AddMonoid.addOrderOf_eq_one_iff, QuotientAddGroup.eq_zero_iff] at h
    obtain ⟨v, hv⟩ := h
    exact absurd ⟨v, (hv sig).trans divJ_sigma⟩ not_coboundary_divJ.2
  · exact h

/-! ## `H¹(Σ, ℤ³) = 0` (§ 5.1) -/

/-- The permutation module `ℤ³ = ℤ^{{0, 1, ∞}}`. -/
def Z3 : Type := Fin 3 → ℤ

instance : AddCommGroup Z3 := inferInstanceAs (AddCommGroup (Fin 3 → ℤ))

/-- `Σ = 𝔖₃` permutes the coordinates: `(σ x)_j = x_{σ⁻¹ j}`. -/
instance : DistribMulAction G3 Z3 where
  smul σ x := fun j => (x : Fin 3 → ℤ) (σ⁻¹ j)
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero _ := rfl
  smul_add _ _ _ := rfl

lemma smul_Z3 (σ : G3) (x : Z3) (j : Fin 3) :
    ((σ • x : Z3) : Fin 3 → ℤ) j = (x : Fin 3 → ℤ) (σ⁻¹ j) := rfl

/-- Every cocycle `Σ → ℤ³` is the coboundary of its potential `m_j = −f(τ_j)_j`, `τ_j` the
transposition of `0` and `j` (Shapiro's lemma, made explicit). -/
theorem cob_Z3 {f : G3 → Z3} (hf : IsCocycle₁ f) : IsCoboundary₁ f := by
  have hf' : ∀ g h, f (g * h) = g • f h + f g := hf
  have h1 : f 1 = 0 := by simpa using hf' 1 1
  have hs : ∀ s : G3, s 0 = 0 → (f s : Fin 3 → ℤ) 0 = 0 := fun s hs0 => by
    have := congrArg (fun x : Z3 => (x : Fin 3 → ℤ) 0) (hf' s s)
    have hinv : s⁻¹ 0 = 0 := by rw [Equiv.Perm.inv_eq_iff_eq, hs0]
    simp only [stab_sq s hs0, h1] at this
    change (0 : ℤ) = (f s : Fin 3 → ℤ) (s⁻¹ 0) + (f s : Fin 3 → ℤ) 0 at this
    rw [hinv] at this
    omega
  refine ⟨fun j => -(f (Equiv.swap 0 j) : Fin 3 → ℤ) j, fun g => funext fun j => ?_⟩
  change -(f (Equiv.swap 0 (g⁻¹ j)) : Fin 3 → ℤ) (g⁻¹ j) - -(f (Equiv.swap 0 j) : Fin 3 → ℤ) j =
    (f g : Fin 3 → ℤ) j
  set k := g⁻¹ j
  set s : G3 := (Equiv.swap 0 j)⁻¹ * g * Equiv.swap 0 k with hsdef
  have hs0 : s 0 = 0 := by simp [hsdef, k, Equiv.swap_inv]
  have hgs : g * Equiv.swap 0 k = Equiv.swap 0 j * s := by simp [hsdef, ← mul_assoc]
  have e := congrArg (fun x : Z3 => (x : Fin 3 → ℤ) j) (congrArg f hgs)
  simp only [hf'] at e
  change (f (Equiv.swap 0 k) : Fin 3 → ℤ) k + (f g : Fin 3 → ℤ) j =
    (f s : Fin 3 → ℤ) ((Equiv.swap 0 j)⁻¹ j) + (f (Equiv.swap 0 j) : Fin 3 → ℤ) j at e
  rw [Equiv.swap_inv, Equiv.swap_apply_right, hs s hs0] at e
  omega

/-- § 5.1: `H¹(Σ, ℤ³) = 0`, for Mathlib's group cohomology. -/
@[montpellier "140-1, 22"]
theorem card_H1_Z3 : Nat.card (H1 (R G3 Z3)) = 1 := by
  rw [card_H1, Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun x y => ?_⟩, ⟨0⟩⟩
  induction x using QuotientAddGroup.induction_on with | H f =>
  induction y using QuotientAddGroup.induction_on with | H f' =>
  rw [(QuotientAddGroup.eq_zero_iff f).2 (cob_Z3 f.property),
    (QuotientAddGroup.eq_zero_iff f').2 (cob_Z3 f'.property)]

/-- § 5.1: `(ℤ³)^Σ` is the constants, on which the degree is multiplication by `3`. -/
theorem invariants_Z3 (v : Fin 3 → ℤ) (hv : ∀ σ : G3, σ • (show Z3 from v) = show Z3 from v) :
    (∀ j, v j = v 0) ∧ ∑ j, v j = 3 * v 0 := by
  have e1 := congrFun (hv sig) 1
  have e2 := congrFun (hv sig) 2
  change v 0 = v 1 at e1
  change v 1 = v 2 at e2
  refine ⟨fun j => ?_, ?_⟩
  · fin_cases j
    exacts [rfl, e1.symm, e2.symm.trans e1.symm]
  · rw [Fin.sum_univ_three]; omega

/-- § 5.1: `Q^Σ = 0`. -/
theorem invariants_VJ (v : VJ) (hv : ∀ σ : G3, σ • v = v) : v = 0 := by
  have e1 := congrArg (fun w : VJ => (w : Fin 3 → ℤ) 1) (hv sig)
  have e2 := congrArg (fun w : VJ => (w : Fin 3 → ℤ) 2) (hv sig)
  change (v : Fin 3 → ℤ) 0 = (v : Fin 3 → ℤ) 1 at e1
  change (v : Fin 3 → ℤ) 1 = (v : Fin 3 → ℤ) 2 at e2
  have hs : ∑ j, (v : Fin 3 → ℤ) j = 0 := v.property
  simp only [Fin.sum_univ_three] at hs
  have h0 : (v : Fin 3 → ℤ) 0 = 0 := by omega
  have h1 : (v : Fin 3 → ℤ) 1 = 0 := by omega
  have h2 : (v : Fin 3 → ℤ) 2 = 0 := by omega
  ext j; fin_cases j; exacts [h0, h1, h2]

/-! ## The transposition `β` (§ 5.1) -/

section Beta

variable {K : Type*} [Field K]

/-- § 5.1: the coboundary of `u = c λ^a (1 − λ)^b` at `β(λ) = 1 − λ` is
`u(β⁻¹λ)/u(λ) = (λ/(1 − λ))^{b−a}`. -/
theorem coboundary_beta {x : K} (hx : Folder146.U x) {c : K} (hc : c ≠ 0) (a b : ℤ) :
    c * (1 - x) ^ a * x ^ b / (c * x ^ a * (1 - x) ^ b) = (x / (1 - x)) ^ (b - a) := by
  obtain ⟨h0, h1⟩ := hx
  have h1' : 1 - x ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
  rw [div_zpow, zpow_sub₀ h0, zpow_sub₀ h1']
  field_simp

/-- § 5.1: if `2 ≠ 0`, no coboundary on `⟨β⟩` is `J_β = −1`: at `λ = 1/2` it is `1`. So the
restriction of the class of `J` to `⟨β⟩` is not trivial when `e = 1`. -/
@[montpellier "140-1, 22"]
theorem not_coboundary_beta (h2 : (2 : K) ≠ 0) :
    ¬ ∃ (c : K) (a b : ℤ), c ≠ 0 ∧ ∀ x : K, Folder146.U x →
      c * (1 - x) ^ a * x ^ b / (c * x ^ a * (1 - x) ^ b) = 1 / Folder146.der 2 x := by
  rintro ⟨c, a, b, hc, h⟩
  have hU : Folder146.U (1 / 2 : K) := ⟨one_div_ne_zero h2, fun h => by
    rw [div_eq_one_iff_eq h2] at h
    exact one_ne_zero (by linear_combination (-1 : K) * h : (1 : K) = 0)⟩
  have e := h _ hU
  have h12 : (1 : K) - 1 / 2 = 1 / 2 := by field_simp; ring
  rw [coboundary_beta hU hc, (J_beta (1 / 2 : K)).2, h12, div_self (one_div_ne_zero h2),
    one_zpow] at e
  exact h2 (by linear_combination e)

end Beta

/-! ## The hexagonal torus (§ 7, Proposition 10) -/

/-- The three-cycle on `Q = A₂` in the basis `α = (1, −1, 0)`, `β = (0, 1, −1)`. -/
def A2rot : Matrix (Fin 2) (Fin 2) ℤ := !![0, -1; 1, -1]

theorem A2rot_alpha : A2rot.mulVec ![1, 0] = ![0, 1] := by decide

theorem A2rot_beta : A2rot.mulVec ![0, 1] = ![-1, -1] := by decide

/-- `α = (1, −1, 0) ∈ Q`. -/
def alpha : VJ := ⟨![1, -1, 0], by
  change ∑ j, (![1, -1, 0] : Fin 3 → ℤ) j = 0; simp [Fin.sum_univ_three]⟩

/-- `β = (0, 1, −1) ∈ Q`. -/
def beta : VJ := ⟨![0, 1, -1], by
  change ∑ j, (![0, 1, -1] : Fin 3 → ℤ) j = 0; simp [Fin.sum_univ_three]⟩

/-- § 7: the three-cycle sends `α` to `β`, … -/
theorem smul_alpha : sig • alpha = beta := by ext j; fin_cases j <;> rfl

/-- … and `β` to `−α − β`: its matrix in the basis `α, β` is `A2rot`. -/
theorem smul_beta : sig • beta = -alpha - beta := by ext j; fin_cases j <;> rfl

/-- § 7, (7): `det(I − A) = 3`. -/
theorem det_one_sub_A2rot : (1 - A2rot).det = 3 := by
  simp [A2rot, Matrix.det_fin_two, Matrix.one_fin_two]

/-- The sublattice `(A − I)Λ`. -/
def imA2rot : AddSubgroup (Fin 2 → ℤ) := (Matrix.mulVecLin (A2rot - 1)).range.toAddSubgroup

/-- `v ↦ v₀ + v₁ mod 3`, whose kernel is `(A − I)Λ`. -/
def sumMod3 : (Fin 2 → ℤ) →+ ZMod 3 where
  toFun v := ((v 0 + v 1 : ℤ) : ZMod 3)
  map_zero' := by simp
  map_add' v w := by push_cast [Pi.add_apply]; ring

lemma ker_sumMod3 : sumMod3.ker = imA2rot := by
  ext v
  rw [AddMonoidHom.mem_ker, imA2rot, Submodule.mem_toAddSubgroup, LinearMap.mem_range]
  change ((v 0 + v 1 : ℤ) : ZMod 3) = 0 ↔ _
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · rintro ⟨t, ht⟩
    push_cast at ht
    refine ⟨![-v 0 + t, -t], ?_⟩
    ext i; fin_cases i
    · simp [A2rot, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.one_fin_two]
    · simp [A2rot, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.one_fin_two]; linarith
  · rintro ⟨w, rfl⟩
    refine ⟨-w 1, ?_⟩
    simp [A2rot, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.one_fin_two]; ring

/-- § 7, (7) and Proposition 10: `Λ/(A − I)Λ ≃ ℤ/3`, of order `|det(I − A)| = 3`. -/
noncomputable def quotientA2rot : (Fin 2 → ℤ) ⧸ imA2rot ≃+ ZMod 3 :=
  (QuotientAddGroup.quotientAddEquivOfEq ker_sumMod3.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective sumMod3 fun z =>
      ⟨![(z.val : ℤ), 0], by simp [sumMod3]⟩)

theorem card_quotient_A2rot : Nat.card ((Fin 2 → ℤ) ⧸ imA2rot) = 3 := by
  rw [Nat.card_congr quotientA2rot.toEquiv, Nat.card_zmod]

/-- § 7, Proposition 10: in the coordinates of `α, β`, `Ax − x = (−x₀ − x₁, x₀ − 2x₁)`, and the
points `x ∈ Λ ⊗ ℝ` with `Ax − x ∈ Λ` are, modulo `Λ`, `0`, `(α + 2β)/3 = (1/3, 2/3)` and
`(2α + β)/3 = (2/3, 1/3)`. -/
theorem fixed_classes (x₀ x₁ : ℝ) :
    (∃ p q : ℤ, -x₀ - x₁ = p ∧ x₀ - 2 * x₁ = q) ↔
      ∃ a b : ℤ, (x₀ = a ∧ x₁ = b) ∨ (x₀ = a + 1 / 3 ∧ x₁ = b + 2 / 3) ∨
        (x₀ = a + 2 / 3 ∧ x₁ = b + 1 / 3) := by
  constructor
  · rintro ⟨p, q, hp, hq⟩
    have hx₁ : x₁ = -((p + q : ℤ) : ℝ) / 3 := by push_cast; linarith
    have hx₀ : x₀ = -p + ((p + q : ℤ) : ℝ) / 3 := by push_cast; linarith
    obtain ⟨t, r, hr0, hr3, hs⟩ : ∃ t r : ℤ, 0 ≤ r ∧ r < 3 ∧ p + q = 3 * t + r :=
      ⟨(p + q) / 3, (p + q) % 3, Int.emod_nonneg _ (by norm_num),
        Int.emod_lt_of_pos _ (by norm_num), (Int.mul_ediv_add_emod _ _).symm⟩
    rw [hs] at hx₁ hx₀
    push_cast at hx₁ hx₀
    interval_cases r
    · exact ⟨-p + t, -t, .inl ⟨by rw [hx₀]; push_cast; ring, by rw [hx₁]; push_cast; ring⟩⟩
    · exact ⟨-p + t, -t - 1, .inr (.inl ⟨by rw [hx₀]; push_cast; ring,
        by rw [hx₁]; push_cast; ring⟩)⟩
    · exact ⟨-p + t, -t - 1, .inr (.inr ⟨by rw [hx₀]; push_cast; ring,
        by rw [hx₁]; push_cast; ring⟩)⟩
  · rintro ⟨a, b, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨-a - b, a - 2 * b, by push_cast; ring, by push_cast; ring⟩
    · exact ⟨-a - b - 1, a - 2 * b - 1, by push_cast; ring, by push_cast; ring⟩
    · exact ⟨-a - b - 1, a - 2 * b, by push_cast; ring, by push_cast; ring⟩

/-- The three classes are distinct modulo `Λ`. -/
theorem fixed_classes_ne :
    ¬ (∃ a b : ℤ, (1 / 3 : ℝ) = a ∧ (2 / 3 : ℝ) = b) ∧
    ¬ (∃ a b : ℤ, (2 / 3 : ℝ) = a ∧ (1 / 3 : ℝ) = b) ∧
    ¬ (∃ a b : ℤ, (1 / 3 : ℝ) - 2 / 3 = a ∧ (2 / 3 : ℝ) - 1 / 3 = b) := by
  have h : ∀ (a : ℤ) (c : ℕ), c % 3 ≠ 0 → (a : ℝ) ≠ c / 3 := fun a c hc ha => by
    have : ((3 * a : ℤ) : ℝ) = (c : ℤ) := by push_cast; rw [ha]; ring
    have := Int.cast_injective this
    omega
  have h' := fun a => h a 2 (by norm_num)
  replace h := fun a => h a 1 (by norm_num)
  push_cast at h h'
  refine ⟨fun ⟨a, _, ha, _⟩ => h a ha.symm, fun ⟨a, _, ha, _⟩ => h' a ha.symm,
    fun ⟨_, b, _, hb⟩ => h b (by rw [← hb]; norm_num)⟩

/-! ## Finite-order elements of `SL₂(ℤ)` (§ 7) -/

/-- `det(I − A) = 2 − tr A` when `det A = 1`. -/
theorem det_one_sub (A : Matrix (Fin 2) (Fin 2) ℤ) (h : A.det = 1) :
    (1 - A).det = 2 - A.trace := by
  rw [Matrix.det_fin_two] at h ⊢
  simp [Matrix.trace_fin_two, Matrix.one_fin_two]
  linarith

/-- § 7: representatives of orders `2, 3, 4, 6` in `SL₂(ℤ)`, with `|det(I − A)| = 4, 3, 2, 1`,
the orders of the fixed subgroups of the torus. -/
theorem sl2_counts :
    let A₂ : Matrix (Fin 2) (Fin 2) ℤ := -1
    let A₃ : Matrix (Fin 2) (Fin 2) ℤ := !![0, -1; 1, -1]
    let A₄ : Matrix (Fin 2) (Fin 2) ℤ := !![0, -1; 1, 0]
    let A₆ : Matrix (Fin 2) (Fin 2) ℤ := !![1, -1; 1, 0]
    (A₂.det = 1 ∧ A₃.det = 1 ∧ A₄.det = 1 ∧ A₆.det = 1) ∧
    (orderOf A₂ = 2 ∧ orderOf A₃ = 3 ∧ orderOf A₄ = 4 ∧ orderOf A₆ = 6) ∧
    ((1 - A₂).det.natAbs = 4 ∧ (1 - A₃).det.natAbs = 3 ∧ (1 - A₄).det.natAbs = 2 ∧
      (1 - A₆).det.natAbs = 1) := by
  intro A₂ A₃ A₄ A₆
  have p3 : A₃ ^ 3 = 1 := by decide
  have p4 : A₄ ^ 2 = -1 := by decide
  have p6 : A₆ ^ 3 = -1 := by decide
  have p62 : A₆ ^ 2 ≠ 1 := by decide
  have n1 : (-1 : Matrix (Fin 2) (Fin 2) ℤ) ≠ 1 := by decide
  refine ⟨⟨by decide, by decide, by decide, by decide⟩, ⟨?_, ?_, ?_, ?_⟩, by decide⟩
  · exact orderOf_eq_prime (by simp [A₂]) n1
  · exact orderOf_eq_prime p3 (by decide)
  · exact orderOf_eq_prime_pow (p := 2) (n := 1) (by simpa [pow_one] using p4 ▸ n1)
      (by rw [show 2 ^ (1 + 1) = 2 * 2 by rfl, pow_mul, p4]; simp)
  · rw [orderOf_eq_iff (by norm_num)]
    refine ⟨by rw [show 6 = 3 * 2 by rfl, pow_mul, p6]; simp, fun k hk hk0 => ?_⟩
    interval_cases k
    · decide
    · exact p62
    · rw [p6]; exact n1
    · decide
    · decide

end Grothendieck.Planat2612
