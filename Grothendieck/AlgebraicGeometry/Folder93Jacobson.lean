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

The proofs are lean-pool's (`LeanPool.CommutativeAlgebraToolkit.JacobsonFormula` and
`PCurvature`, LeanPool/lean-pool#1457, adapted from this file): `lieCoef` is
`JacobsonFormula.adCoeff`, `jacS` is `JacobsonFormula.lieTerm`, and each theorem below restates a
lean-pool one under the name the edition cites.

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

open Grothendieck.Folder93.PCurvature (pDerivation)

attribute [local instance 100] LieRing.ofAssociativeRing

section Lie

variable {L : Type*} [LieRing L] {L' : Type*} [LieRing L']

/-- The coefficient of `tᵏ` in `ad(t a + b)ⁿ (a)`, by the recursion
`cₙ₊₁,ₖ = [b, cₙₖ] + [a, cₙ,ₖ₋₁]` (lean-pool's `JacobsonFormula.adCoeff`). -/
abbrev lieCoef (a b : L) : ℕ → ℕ → L := JacobsonFormula.adCoeff a b

/-- **Jacobson's Lie polynomials**: `sᵢ(a, b) = i⁻¹ · [t^{i-1}] ad(t a + b)^{p-1}(a)`, the
inverse of `i` taken modulo `p` (lean-pool's `JacobsonFormula.lieTerm`). -/
abbrev jacS (p : ℕ) (a b : L) (i : ℕ) : L := JacobsonFormula.lieTerm p a b i

/-- A bracket-preserving additive map commutes with `lieCoef` (lean-pool's
`JacobsonFormula.adCoeff_map`). -/
theorem lieCoef_map (f : L →+ L') (hf : ∀ x y, f ⁅x, y⁆ = ⁅f x, f y⁆) (a b : L) :
    ∀ n k, f (lieCoef a b n k) = lieCoef (f a) (f b) n k :=
  JacobsonFormula.adCoeff_map f hf a b

/-- **Naturality of the `sᵢ`**: `f (sᵢ(a, b)) = sᵢ(f a, f b)` for `f` additive and
bracket-preserving (lean-pool's `JacobsonFormula.lieTerm_map`). -/
theorem jacS_map (f : L →+ L') (hf : ∀ x y, f ⁅x, y⁆ = ⁅f x, f y⁆) (p : ℕ) (a b : L) (i : ℕ) :
    f (jacS p a b i) = jacS p (f a) (f b) i :=
  JacobsonFormula.lieTerm_map f hf p a b i

/-- The `lieCoef a b n k` lie in any additive subgroup closed under brackets containing `a, b`
(lean-pool's `JacobsonFormula.adCoeff_mem`). -/
theorem lieCoef_mem (H : AddSubgroup L) (hH : ∀ x ∈ H, ∀ y ∈ H, ⁅x, y⁆ ∈ H) {a b : L}
    (ha : a ∈ H) (hb : b ∈ H) : ∀ n k, lieCoef a b n k ∈ H :=
  JacobsonFormula.adCoeff_mem H.toAddSubmonoid hH ha hb

/-- **The `sᵢ` are Lie polynomials**: `sᵢ(a, b)` lies in every additive subgroup closed under
brackets that contains `a` and `b` (the Lie subring generated by `a, b`; lean-pool's
`JacobsonFormula.lieTerm_mem`). -/
theorem jacS_mem (H : AddSubgroup L) (hH : ∀ x ∈ H, ∀ y ∈ H, ⁅x, y⁆ ∈ H) {a b : L}
    (ha : a ∈ H) (hb : b ∈ H) (p i : ℕ) : jacS p a b i ∈ H :=
  JacobsonFormula.lieTerm_mem H.toAddSubmonoid hH ha hb p i

end Lie

section Ring

variable {R : Type*} [Ring R] (p : ℕ) [hp : Fact p.Prime] (hR : (p : R) = 0)
include hR

/-- `i sᵢ(a, b)` is the coefficient of `t^{i-1}` in `ad(t a + b)^{p-1}(a)` (lean-pool's
`JacobsonFormula.natCast_mul_lieTerm`). -/
theorem natCast_mul_jacS (a b : R) (i : ℕ) (hi0 : 0 < i) (hip : i < p) :
    (i : R) * jacS p a b i = lieCoef a b (p - 1) (i - 1) :=
  JacobsonFormula.natCast_mul_lieTerm p hR a b i hi0 hip

/-- **`sᵢ(a, b)` is the coefficient of `tⁱ` in `(t a + b)ᵖ`**, for `1 ≤ i ≤ p - 1` (lean-pool's
`JacobsonFormula.lieTerm_eq_coeff`). -/
theorem jacS_eq_coeff (a b : R) (i : ℕ) (hi0 : 0 < i) (hip : i < p) :
    jacS p a b i = ((C b + X * C a) ^ p).coeff i :=
  JacobsonFormula.lieTerm_eq_coeff p hR a b i hi0 hip

/-- **Jacobson's formula**: in a ring with `p = 0`,
`(a + b)ᵖ = aᵖ + bᵖ + ∑_{i=1}^{p-1} sᵢ(a, b)`, the `sᵢ` Lie polynomials (`jacS`; lean-pool's
`JacobsonFormula.add_pow_eq_add_sum_lieTerm`). -/
theorem jacobson (a b : R) :
    (a + b) ^ p = a ^ p + b ^ p + ∑ i ∈ Ico 1 p, jacS p a b i :=
  JacobsonFormula.add_pow_eq_add_sum_lieTerm p hR a b

end Ring

section Derivations

variable {A : Type*} [CommRing A] (p : ℕ) [hp : Fact p.Prime] [CharP A p]

/-- **Jacobson's formula for derivations**: `(D + D')ᵖ = Dᵖ + D'ᵖ + ∑ sᵢ(D, D')` as derivations,
each `sᵢ(D, D')` an iterated bracket of derivations (lean-pool's `Derivation.powChar_add`). -/
theorem pDerivation_add (D D' : Derivation ℤ A A) :
    pDerivation (D + D') p =
      pDerivation D p + pDerivation D' p + ∑ i ∈ Ico 1 p, jacS p D D' i :=
  Derivation.powChar_add p D D'

end Derivations

section Connections

variable {A : Type*} [CommRing A] {M : Type*} [AddCommGroup M] [Module A M]
  (p : ℕ) [hp : Fact p.Prime] [CharP A p] (nabla : Conn A M)

/-- **Additivity of the `p`-curvature**: for an integrable connection,
`ψ(D + D') = ψ(D) + ψ(D')` (lean-pool's `Connection.pCurvature_add`). -/
theorem psi_add (hint : ∀ D D', nabla.toFun ⁅D, D'⁆ = ⁅nabla.toFun D, nabla.toFun D'⁆)
    (D D' : Derivation ℤ A A) :
    psi p nabla (D + D') = psi p nabla D + psi p nabla D' :=
  nabla.pCurvature_add p hint D D'

/-- **`p`-linearity of the `p`-curvature** (Katz, 5.2): for an integrable connection, `ψ` is
additive and `ψ(f D) = fᵖ ψ(D)`. -/
theorem psi_pLinear (hint : ∀ D D', nabla.toFun ⁅D, D'⁆ = ⁅nabla.toFun D, nabla.toFun D'⁆) :
    (∀ D D' : Derivation ℤ A A, psi p nabla (D + D') = psi p nabla D + psi p nabla D') ∧
      ∀ (f : A) (D : Derivation ℤ A A),
        psi p nabla (f • D) = smulHom (f ^ p) * psi p nabla D :=
  ⟨psi_add p nabla hint, psi_smul p nabla⟩

end Connections

end Grothendieck.Folder93.Jacobson
