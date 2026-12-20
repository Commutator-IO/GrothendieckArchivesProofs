/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.AlgebraicGeometry.Folder93Hochschild
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.RingTheory.Derivation.Lie

/-!
# Folder 93: Jacobson's formula and the additivity of the `p`-curvature

`Folder93Hochschild.lean` proves `ψ(f D) = fᵖ ψ(D)` for the `p`-curvature
`ψ(D) = (∇_D)ᵖ - ∇_{Dᵖ}` of a connection, and its additivity only for commuting derivations or in
one variable; it lists as not formalised the additivity `ψ(D + D') = ψ(D) + ψ(D')` in general,
which needs Jacobson's formula. This file proves Jacobson's formula in any associative ring of
characteristic `p` and deduces the additivity, hence the `p`-linearity of `ψ`, for an integrable
connection.

Page 208 only asks whether a `p`-curvature tensor can be defined (see the docstring of
`Folder93Hochschild.lean`); none of the statements below is on the page. Everything here is the
edition's complement, and no result is attributed to the page.

## Main results

* `lieCoef`: in any Lie ring `L`, for `a b : L`, the coefficients of `ad(t a + b)ⁿ (a)` in the
  variable `t`, by their recursion; `lieCoef_map`: a bracket-preserving additive map sends them
  to the same coefficients of the images; `lieCoef_mem`: they lie in every additive subgroup
  closed under brackets that contains `a` and `b`;
* `jacS`: Jacobson's Lie polynomials `sᵢ(a, b) = i⁻¹ · [t^{i-1}] ad(t a + b)^{p-1}(a)`, with
  `i⁻¹` the inverse of `i` modulo `p`; `jacS_map`, `jacS_mem`: they are Lie polynomials in
  `a, b`, natural for bracket-preserving additive maps;
* `jacS_eq_coeff`: in an associative ring with `p = 0`, `sᵢ(a, b)` is the coefficient of `tⁱ`
  in `(t a + b)ᵖ` (`1 ≤ i ≤ p - 1`), and `natCast_mul_jacS`: `i sᵢ(a, b)` is the coefficient of
  `t^{i-1}` in `ad(t a + b)^{p-1}(a)`;
* `jacobson`: **Jacobson's formula** `(a + b)ᵖ = aᵖ + bᵖ + ∑_{i=1}^{p-1} sᵢ(a, b)` in any ring
  with `p = 0`, `p` prime;
* `pDerivation_add`: for derivations `D, D'` of a commutative ring of characteristic `p`,
  `(D + D')^[p] = D^[p] + D'^[p] + ∑ sᵢ(D, D')` as derivations, the `sᵢ` computed with the
  bracket of derivations;
* `psi_add`: for an integrable connection (`∇_{[D, D']} = [∇_D, ∇_{D'}]`),
  **`ψ(D + D') = ψ(D) + ψ(D')`**; `psi_pLinear`: with `psi_smul`, `ψ` is `p`-linear in `D`
  (Katz, 5.2).

## Not formalised

The sheaf version on a smooth scheme, and the identification of `ψ` with a section of
`End(E) ⊗ F^*Ω¹_{X'/S}`: one would still need that a `p`-linear map on the module of derivations
of an algebra with a `p`-basis is determined by its values on a basis. Restricted Lie algebras
(the `p`-map axioms) are not set up as a structure: only the identities are proved.

## References

* A. Grothendieck, Folder 93, pages 207–208
* N. Jacobson, *Lie algebras*, Interscience (1962), chapter V, § 7
* N. Katz, « Nilpotent connections and the monodromy theorem », Publ. IHÉS 39 (1970), 5.2–5.3
-/

@[expose] public section

namespace Grothendieck.Folder93.Jacobson

open Finset Polynomial Grothendieck.Folder93.Connection Grothendieck.Folder93.Hochschild

open Grothendieck.Folder93.PCurvature (pDerivation pDerivation_apply sum_pow_mul_pow)

attribute [local instance 100] LieRing.ofAssociativeRing

section Lie

variable {L : Type*} [LieRing L] {L' : Type*} [LieRing L']

/-- The coefficient of `tᵏ` in `ad(t a + b)ⁿ (a)`, by the recursion
`cₙ₊₁,ₖ = [b, cₙₖ] + [a, cₙ,ₖ₋₁]`. -/
def lieCoef (a b : L) : ℕ → ℕ → L
  | 0, 0 => a
  | 0, _ + 1 => 0
  | n + 1, 0 => ⁅b, lieCoef a b n 0⁆
  | n + 1, k + 1 => ⁅b, lieCoef a b n (k + 1)⁆ + ⁅a, lieCoef a b n k⁆

/-- **Jacobson's Lie polynomials**: `sᵢ(a, b) = i⁻¹ · [t^{i-1}] ad(t a + b)^{p-1}(a)`, the
inverse of `i` taken modulo `p`. -/
def jacS (p : ℕ) (a b : L) (i : ℕ) : L :=
  ((i : ZMod p)⁻¹).val • lieCoef a b (p - 1) (i - 1)

/-- A bracket-preserving additive map commutes with `lieCoef`. -/
theorem lieCoef_map (f : L →+ L') (hf : ∀ x y, f ⁅x, y⁆ = ⁅f x, f y⁆) (a b : L) :
    ∀ n k, f (lieCoef a b n k) = lieCoef (f a) (f b) n k
  | 0, 0 => rfl
  | 0, _ + 1 => map_zero f
  | n + 1, 0 => by rw [lieCoef, lieCoef, hf, lieCoef_map f hf a b n 0]
  | n + 1, k + 1 => by
    rw [lieCoef, lieCoef, map_add, hf, hf, lieCoef_map f hf a b n (k + 1),
      lieCoef_map f hf a b n k]

/-- **Naturality of the `sᵢ`**: `f (sᵢ(a, b)) = sᵢ(f a, f b)` for `f` additive and
bracket-preserving. -/
theorem jacS_map (f : L →+ L') (hf : ∀ x y, f ⁅x, y⁆ = ⁅f x, f y⁆) (p : ℕ) (a b : L) (i : ℕ) :
    f (jacS p a b i) = jacS p (f a) (f b) i := by
  rw [jacS, jacS, map_nsmul, lieCoef_map f hf]

/-- The `lieCoef a b n k` lie in any additive subgroup closed under brackets containing `a, b`. -/
theorem lieCoef_mem (H : AddSubgroup L) (hH : ∀ x ∈ H, ∀ y ∈ H, ⁅x, y⁆ ∈ H) {a b : L}
    (ha : a ∈ H) (hb : b ∈ H) : ∀ n k, lieCoef a b n k ∈ H
  | 0, 0 => ha
  | 0, _ + 1 => H.zero_mem
  | n + 1, 0 => hH _ hb _ (lieCoef_mem H hH ha hb n 0)
  | n + 1, k + 1 =>
    H.add_mem (hH _ hb _ (lieCoef_mem H hH ha hb n (k + 1)))
      (hH _ ha _ (lieCoef_mem H hH ha hb n k))

/-- **The `sᵢ` are Lie polynomials**: `sᵢ(a, b)` lies in every additive subgroup closed under
brackets that contains `a` and `b` (the Lie subring generated by `a, b`). -/
theorem jacS_mem (H : AddSubgroup L) (hH : ∀ x ∈ H, ∀ y ∈ H, ⁅x, y⁆ ∈ H) {a b : L}
    (ha : a ∈ H) (hb : b ∈ H) (p i : ℕ) : jacS p a b i ∈ H :=
  H.nsmul_mem (lieCoef_mem H hH ha hb _ _) _

end Lie

section Ring

variable {R : Type*} [Ring R]

/-- `ad q = [q, ·]` as a function. -/
def ad (q : R) (c : R) : R := q * c - c * q

/-- `lieCoef a b n k` is the coefficient of `tᵏ` in `ad(t a + b)ⁿ (a)`, computed in `R[t]`. -/
theorem coeff_ad_iterate (a b : R) :
    ∀ n k, ((ad (C b + X * C a))^[n] (C a)).coeff k = lieCoef a b n k
  | 0, 0 => by simp [lieCoef]
  | 0, k + 1 => by simp [lieCoef]
  | n + 1, k => by
    set P := (ad (C b + X * C a))^[n] (C a) with hP
    have hX : P * (X * C a) = X * (P * C a) := by
      rw [← mul_assoc, ← mul_assoc, (commute_X P).eq]
    rw [Function.iterate_succ_apply', ← hP, ad, add_mul, mul_add, hX, mul_assoc]
    rcases k with _ | k
    · rw [lieCoef, ← coeff_ad_iterate a b n 0, ← hP, Ring.lie_def]
      simp only [coeff_sub, coeff_add, coeff_C_mul, coeff_mul_C, coeff_X_mul_zero, add_zero]
    · rw [lieCoef, ← coeff_ad_iterate a b n (k + 1), ← coeff_ad_iterate a b n k, ← hP,
        Ring.lie_def, Ring.lie_def]
      simp only [coeff_sub, coeff_add, coeff_C_mul, coeff_mul_C, coeff_X_mul]
      abel

variable (p : ℕ) [hp : Fact p.Prime] (hR : (p : R) = 0)
include hR

/-- The derivative in `t` of `(t a + b)ᵖ` is `ad(t a + b)^{p-1}(a)`. -/
theorem derivative_pow (a b : R) :
    derivative ((C b + X * C a) ^ p) = (ad (C b + X * C a))^[p - 1] (C a) := by
  set q : R[X] := C b + X * C a
  have hdpow : ∀ n, derivative (q ^ n) = ∑ i ∈ range n, q ^ i * C a * q ^ (n - 1 - i) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have dq : derivative q = C a := by simp [q]
      rw [pow_succ, derivative_mul, ih, dq, sum_range_succ, sum_mul]
      refine congrArg₂ (· + ·) (sum_congr rfl fun i hi => ?_) ?_
      · rw [mem_range] at hi
        rw [mul_assoc, ← pow_succ, show n - 1 - i + 1 = n + 1 - 1 - i by omega]
      · simp
  have hP : ((p : ℕ) : R[X]) = 0 := by rw [← map_natCast C, hR, C_0]
  rw [hdpow]
  exact sum_pow_mul_pow id (ad q) q (fun c => by simp [ad]) p hP (C a)

theorem natCast_mul_inv_val (i : ℕ) (hi0 : 0 < i) (hip : i < p) :
    ((i * ((i : ZMod p)⁻¹).val : ℕ) : R) = 1 := by
  have hz : ((i : ZMod p)) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => absurd (Nat.le_of_dvd hi0 h) (by omega)
  have h1 : ((i * ((i : ZMod p)⁻¹).val : ℕ) : ZMod p) = 1 := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, mul_inv_cancel₀ hz]
  have hmod : (i * ((i : ZMod p)⁻¹).val) % p = 1 := by
    rw [← ZMod.val_natCast, h1, ZMod.val_one]
  rw [← Nat.div_add_mod (i * ((i : ZMod p)⁻¹).val) p, hmod, Nat.cast_add, Nat.cast_mul, hR,
    zero_mul, zero_add, Nat.cast_one]

/-- `i sᵢ(a, b)` is the coefficient of `t^{i-1}` in `ad(t a + b)^{p-1}(a)`. -/
theorem natCast_mul_jacS (a b : R) (i : ℕ) (hi0 : 0 < i) (hip : i < p) :
    (i : R) * jacS p a b i = lieCoef a b (p - 1) (i - 1) := by
  rw [jacS, nsmul_eq_mul, ← mul_assoc, ← Nat.cast_mul, natCast_mul_inv_val p hR i hi0 hip,
    one_mul]

/-- **`sᵢ(a, b)` is the coefficient of `tⁱ` in `(t a + b)ᵖ`**, for `1 ≤ i ≤ p - 1`. -/
theorem jacS_eq_coeff (a b : R) (i : ℕ) (hi0 : 0 < i) (hip : i < p) :
    jacS p a b i = ((C b + X * C a) ^ p).coeff i := by
  have hd := congrArg (·.coeff (i - 1)) (derivative_pow p hR a b)
  simp only [coeff_derivative, coeff_ad_iterate, Nat.sub_add_cancel hi0] at hd
  rw [jacS, ← hd, nsmul_eq_mul, ← Nat.cast_add_one, Nat.sub_add_cancel hi0, ← mul_assoc,
    (Nat.cast_commute _ _).eq, mul_assoc, ← Nat.cast_mul, mul_comm,
    natCast_mul_inv_val p hR i hi0 hip, mul_one]

/-- **Jacobson's formula**: in a ring with `p = 0`,
`(a + b)ᵖ = aᵖ + bᵖ + ∑_{i=1}^{p-1} sᵢ(a, b)`, the `sᵢ` Lie polynomials (`jacS`). -/
theorem jacobson (a b : R) :
    (a + b) ^ p = a ^ p + b ^ p + ∑ i ∈ Ico 1 p, jacS p a b i := by
  set q : R[X] := C b + X * C a with hq
  have hp1 := hp.out.one_lt
  have hdeg : q.natDegree ≤ 1 := by
    rw [hq, X_mul, add_comm]; exact natDegree_linear_le (a := a) (b := b)
  have hdegp : (q ^ p).natDegree < p + 1 :=
    Nat.lt_succ_of_le (natDegree_pow_le.trans (by nlinarith))
  have ev : ∀ x : R, (∀ r, Commute r x) → eval x (q ^ p) = (b + a * x) ^ p := by
    intro x hx
    change eval₂RingHom' (RingHom.id _) x hx (q ^ p) = _
    rw [map_pow]
    change (eval₂ (RingHom.id _) x (C b + X * C a)) ^ p = _
    rw [eval₂_add, eval₂_C, eval₂_X_mul, eval₂_C, RingHom.id_apply, RingHom.id_apply]
  have h1 := ev 1 fun r => Commute.one_right r
  rw [eval_eq_sum_range' hdegp, mul_one] at h1
  simp only [one_pow, mul_one] at h1
  have h0 : (q ^ p).coeff 0 = b ^ p := by
    rw [coeff_zero_eq_eval_zero, ev 0 fun r => Commute.zero_right r, mul_zero, add_zero]
  have hpp : (q ^ p).coeff p = a ^ p := by
    have hc := coeff_pow_of_natDegree_le (m := p) hdeg
    rw [mul_one] at hc
    rw [hc, hq]
    simp
  rw [add_comm a b, ← h1, sum_range_succ, hpp, sum_range_eq_add_Ico _ hp.out.pos, h0,
    sum_congr rfl fun i hi => (jacS_eq_coeff p hR a b i (mem_Ico.mp hi).1
      (mem_Ico.mp hi).2).symm]
  abel

end Ring

section Derivations

variable {A : Type*} [CommRing A] (p : ℕ) [hp : Fact p.Prime] [CharP A p]

/-- Derivations as additive endomorphisms. -/
def toEnd : Derivation ℤ A A →+ Module.End ℤ A :=
  AddMonoidHom.mk' (fun D => (D : Module.End ℤ A)) fun _ _ => rfl

theorem toEnd_lie (D D' : Derivation ℤ A A) :
    toEnd ⁅D, D'⁆ = ⁅toEnd D, toEnd D'⁆ :=
  Derivation.commutator_coe_linear_map

/-- **Jacobson's formula for derivations**: `(D + D')ᵖ = Dᵖ + D'ᵖ + ∑ sᵢ(D, D')` as derivations,
each `sᵢ(D, D')` an iterated bracket of derivations. -/
theorem pDerivation_add (D D' : Derivation ℤ A A) :
    pDerivation (D + D') p =
      pDerivation D p + pDerivation D' p + ∑ i ∈ Ico 1 p, jacS p D D' i := by
  have hR : ((p : ℕ) : Module.End ℤ A) = 0 := PCurvature.natCast_end p
  have h := jacobson p hR (toEnd D) (toEnd D')
  simp only [← jacS_map toEnd toEnd_lie, ← map_sum, ← map_add] at h
  ext c
  have hc := LinearMap.congr_fun h c
  simp only [pow_apply_eq_iterate, LinearMap.add_apply] at hc
  rw [pDerivation_apply, add_apply, add_apply, pDerivation_apply,
    pDerivation_apply]
  exact hc

end Derivations

section Connections

variable {A : Type*} [CommRing A] {M : Type*} [AddCommGroup M] [Module A M]
  (p : ℕ) [hp : Fact p.Prime] [CharP A p] (nabla : Conn A M)

/-- `D ↦ ∇_D` as an additive map. -/
def connHom : Derivation ℤ A A →+ Module.End ℤ M :=
  AddMonoidHom.mk' nabla.toFun nabla.map_add

/-- **Additivity of the `p`-curvature**: for an integrable connection,
`ψ(D + D') = ψ(D) + ψ(D')`. -/
theorem psi_add (hint : ∀ D D', nabla.toFun ⁅D, D'⁆ = ⁅nabla.toFun D, nabla.toFun D'⁆)
    (D D' : Derivation ℤ A A) :
    psi p nabla (D + D') = psi p nabla D + psi p nabla D' := by
  have hR : ((p : ℕ) : Module.End ℤ M) = 0 := natCast_endM A p
  have hmap : ∀ i, nabla.toFun (jacS p D D' i) = jacS p (nabla.toFun D) (nabla.toFun D') i :=
    fun i => jacS_map (connHom nabla) hint p D D' i
  have hsum : nabla.toFun (∑ i ∈ Ico 1 p, jacS p D D' i) =
      ∑ i ∈ Ico 1 p, jacS p (nabla.toFun D) (nabla.toFun D') i := by
    rw [← sum_congr rfl fun i _ => hmap i]
    exact map_sum (connHom nabla) _ _
  simp only [psi, pCurv, nabla.map_add, pDerivation_add, hsum,
    jacobson p hR (nabla.toFun D) (nabla.toFun D')]
  abel

/-- **`p`-linearity of the `p`-curvature** (Katz, 5.2): for an integrable connection, `ψ` is
additive and `ψ(f D) = fᵖ ψ(D)`. -/
theorem psi_pLinear (hint : ∀ D D', nabla.toFun ⁅D, D'⁆ = ⁅nabla.toFun D, nabla.toFun D'⁆) :
    (∀ D D' : Derivation ℤ A A, psi p nabla (D + D') = psi p nabla D + psi p nabla D') ∧
      ∀ (f : A) (D : Derivation ℤ A A),
        psi p nabla (f • D) = smulHom (f ^ p) * psi p nabla D :=
  ⟨psi_add p nabla hint, psi_smul p nabla⟩

end Connections

end Grothendieck.Folder93.Jacobson
