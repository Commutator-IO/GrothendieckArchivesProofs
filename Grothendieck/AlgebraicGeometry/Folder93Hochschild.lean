/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.AlgebraicGeometry.Folder93Connections

/-!
# Folder 93: Hochschild's formula and the `p`-linearity of the `p`-curvature in `D`

## What page 208 says (read on the transcription, 20 December 2026)

Page 207 introduces, when `p · 1_S = 0` and `X/S` has locally a `p`-basis, the subsheaf
`P^{cip}_{X/S} ⊂ P^{ci}_{X/S}` of modules with connection compatible with `p`-th powers, cut out by
an arrow `K` to `f_*(Ω^{1 ⊗ p}_{X/S})`, named in the margin « tenseur de `p`-courbure = défaut de
comp. aux puissances `p`-ièmes ». Page 208 opens with a **question**: for a module `E` with a
connection of zero curvature on `X/S` in characteristic `p > 0`, can one define a `p`-curvature
tensor `K ∈ Γ(X, End(E) ⊗ (Ω¹_{X/S})^{⊗ p})`? The page then gives the exact sequence (3.2) and the
rank-one map `K₀(ω) = ω^{⊗ p} - F^*(C̃ω)` on closed forms, « additive but not linear ».

The answer (Katz, *Nilpotent connections*, 5.2) is yes: `ψ(D) = (∇_D)ᵖ - ∇_{Dᵖ}` is additive and
`p`-linear in `D` (`ψ(f D) = fᵖ ψ(D)`), and `A`-linear in the section, so it is a section of
`End(E) ⊗ F^*Ω¹_{X'/S}` (which is `(Ω¹)^{⊗ p}` only in relative dimension `1`). The key input for
`p`-linearity is Hochschild's formula `(f D)ᵖ = fᵖ Dᵖ + (f D)^{p-1}(f) D`. None of this is stated on
the page, which only asks the question: everything below is the edition's complement, and no
result is attributed to the page.

## Main results

The general algebra below is lean-pool's (`LeanPool.CommutativeAlgebraToolkit.PCurvature`,
LeanPool/lean-pool#1457, adapted from this file): `coef` is `HochschildFormula.coeff`, `Conn` is
`Connection`, `psi` is `Connection.pCurvature` (`psi_eq_pCurvature`, by `rfl`), and the theorems
are restated here under the names the edition cites.

Over a commutative ring `A` of characteristic `p`, with `f ∈ A` and a derivation `D` of `A`:

* `pow_eq_sum`, `coef`: in any ring `R` with a ring map `S : A → R` and `N` with
  `[N, S c] = S (D c)`, `(S f · N)ⁿ = ∑ₖ S(aₙₖ) Nᵏ`, the `aₙₖ ∈ A` given by a recursion
  depending only on `f` and `D`;
* `coef_mid`: `a_{p,k} = 0` for `2 ≤ k < p`. The proof runs in a model, the coefficient
  sequences `ℕ → A` of `A[X]` with `N = D + d/dX` and `μ = X ·`: there `[N, μ] = 1` makes the
  powers of `N` independent over `A` (lean-pool's `HochschildFormula.model_indep`), and
  `[(f N)ᵖ, μ] = S((f D)^{p-1} f)` (`sum_pow_mul_pow`) forces the middle coefficients to vanish;
* `hochschild`: **Hochschild's formula** `(S f · N)ᵖ = S(fᵖ) Nᵖ + S((f D)^{p-1} f) N` in any such
  ring; `iterate_smul_derivation`, `pDerivation_smul`: the case of derivations,
  `(f D)ᵖ = fᵖ Dᵖ + ((f D)^{p-1} f) D`, as functions and as derivations.

For a connection `∇ : D ↦ ∇_D` on an `A`-module `M` (`Conn`: additive and `A`-linear in `D`, each
`∇_D` a connection along `D`; no integrability assumed), with `ψ(D) = (∇_D)ᵖ - ∇_{Dᵖ}` (`psi`):

* `psi_smul_apply`: `ψ(D)` is `A`-linear (from `pCurv_smul`);
* `psi_smul`: **`ψ(f D) = fᵖ ψ(D)`** (Katz, 5.2), in general;
* `psi_add_of_commute`: `ψ(D + D') = ψ(D) + ψ(D')` when `[D, D'] = 0` and `[∇_D, ∇_{D'}] = 0`;
* `psi_add_smul`, `psi_add_of_rank_one`: `ψ(f D + g D) = ψ(f D) + ψ(g D)`; hence `ψ` is additive,
  so `p`-linear, when every derivation of `A` is a multiple of one `∂` (one variable).

## Not formalised

Additivity `ψ(D + D') = ψ(D) + ψ(D')` for non-commuting derivations in several variables is not
in this file. It needs Jacobson's formula `(x + y)ᵖ = xᵖ + yᵖ + ∑ sᵢ(x, y)`, the `sᵢ` Lie
polynomials, applied both in `End(A)` and in `End(M)`, and an integrable connection (`∇` a Lie
morphism), so that `∇` carries `∑ sᵢ(D, D')` to `∑ sᵢ(∇_D, ∇_{D'})`; this is done in
`Folder93Jacobson.lean` (`jacobson` in any ring with `p = 0`, `psi_add`, and `psi_pLinear`: `ψ` is
`p`-linear in `D` for an integrable connection). Not formalised: the sheaf version, the
identification of the tensor with a section of `End(E) ⊗ F^*Ω¹_{X'/S}`, and the rank-one map `K₀`
of page 208 (Cartier operator).

## References

* A. Grothendieck, Folder 93, pages 207–208
* N. Katz, « Nilpotent connections and the monodromy theorem », Publ. IHÉS 39 (1970), 5.2–5.3
* G. Hochschild, « Simple algebras with purely inseparable splitting fields of exponent 1 »,
  Trans. AMS 79 (1955)
-/

@[expose] public section

namespace Grothendieck.Folder93.Hochschild

open Finset Grothendieck.Folder93.Connection

open Grothendieck.Folder93.PCurvature (pDerivation pDerivation_apply natCast_end)

variable {A : Type*} [CommRing A] (f : A) (D : Derivation ℤ A A)

/-- The coefficients of `(f D)ⁿ = ∑ₖ aₙₖ Dᵏ`: `a₀₀ = 1` and
`aₙ₊₁,ₖ = f D(aₙₖ) + f aₙ,ₖ₋₁` (lean-pool's `HochschildFormula.coeff`). -/
abbrev coef : ℕ → ℕ → A := HochschildFormula.coeff f D

section Expansion

variable {R : Type*} [Ring R] (S : A →+* R) (N : R)
  (hN : ∀ c, N * S c = S c * N + S (D c))
include hN

/-- **Expansion of `(f ∇)ⁿ`.** If `[N, S c] = S (D c)`, then `(S f · N)ⁿ = ∑ₖ S(aₙₖ) Nᵏ`
(lean-pool's `HochschildFormula.pow_eq_sum`). -/
theorem pow_eq_sum (n : ℕ) :
    (S f * N) ^ n = ∑ k ∈ range (n + 1), S (coef f D n k) * N ^ k :=
  HochschildFormula.pow_eq_sum f D S N hN n

end Expansion

variable (p : ℕ) [hp : Fact p.Prime] [CharP A p]

/-- **The middle coefficients of `(f D)ᵖ` vanish** in characteristic `p`: `a_{p,k} = 0` for
`2 ≤ k < p` (lean-pool's `HochschildFormula.coeff_char_eq_zero`). -/
theorem coef_mid {k : ℕ} (hk : 2 ≤ k) (hkp : k < p) : coef f D p k = 0 :=
  HochschildFormula.coeff_char_eq_zero f D p hk hkp

section Formula

/-- **Hochschild's formula.** In characteristic `p`, for `N` with `[N, S c] = S (D c)` in any
ring, `(S f · N)ᵖ = S(fᵖ) Nᵖ + S((f D)^{p-1} f) N` (lean-pool's
`HochschildFormula.mul_pow_char`). -/
theorem hochschild {R : Type*} [Ring R] (S : A →+* R) (N : R)
    (hN : ∀ c, N * S c = S c * N + S (D c)) :
    (S f * N) ^ p = S (f ^ p) * N ^ p + S ((fun c => f * D c)^[p - 1] f) * N :=
  HochschildFormula.mul_pow_char f D p S N hN

/-- **Hochschild's formula for derivations**: `(f D)ᵖ = fᵖ Dᵖ + ((f D)^{p-1} f) D`. -/
theorem iterate_smul_derivation (c : A) :
    (fun x => f * D x)^[p] c =
      f ^ p * D^[p] c + (fun x => f * D x)^[p - 1] f * D c := by
  have hN : ∀ c, (D : Module.End ℤ A) * smulHom c =
      smulHom c * (D : Module.End ℤ A) + smulHom (D c) :=
    IsConnection.comm (δ := D) fun c m => by
      change D (c * m) = c * D m + D c * m
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      ring
  have h := LinearMap.congr_fun (hochschild f D p smulHom (D : Module.End ℤ A) hN) c
  simp only [pow_apply_eq_iterate, LinearMap.add_apply, mul_apply_eq_comp] at h
  exact h

/-- **Hochschild's formula as an identity of derivations**:
`(f D)^[p] = fᵖ • D^[p] + ((f D)^{p-1} f) • D` (lean-pool's `Derivation.powChar_smul`). -/
theorem pDerivation_smul :
    pDerivation (f • D) p =
      f ^ p • pDerivation D p + ((fun x => f * D x)^[p - 1] f) • D :=
  Derivation.powChar_smul p f D

end Formula

section Connections

variable (A) (M : Type*) [AddCommGroup M] [Module A M]

/-- A connection on `M`: an additive, `A`-linear map `D ↦ ∇_D` from derivations of `A` to additive
endomorphisms of `M`, each `∇_D` a connection along `D`. This is lean-pool's `Connection`. -/
abbrev Conn : Type _ := _root_.Connection A M

variable {A M} (p : ℕ) [hp : Fact p.Prime] [CharP A p] (nabla : Conn A M)

/-- Each `∇_D` is a connection along `D` (the field `Connection.isAlong`). -/
theorem Conn.isConnection (D : Derivation ℤ A A) : IsConnection D (nabla.toFun D) :=
  nabla.isAlong D

/-- The `p`-curvature `ψ(D) = (∇_D)ᵖ - ∇_{Dᵖ}`. -/
def psi (D : Derivation ℤ A A) : Module.End ℤ M :=
  pCurv p (nabla.toFun D) (nabla.toFun (pDerivation D p))

/-- `ψ` is lean-pool's `Connection.pCurvature`. -/
theorem psi_eq_pCurvature (D : Derivation ℤ A A) : psi p nabla D = nabla.pCurvature p D := rfl

/-- `ψ(D)` is `A`-linear (lean-pool's `Connection.pCurvature_apply_smul`). -/
theorem psi_smul_apply (D : Derivation ℤ A A) (c : A) (m : M) :
    psi p nabla D (c • m) = c • psi p nabla D m :=
  nabla.pCurvature_apply_smul p D c m

/-- **`ψ(f D) = fᵖ ψ(D)`**: the `p`-curvature is `p`-linear in the derivation (lean-pool's
`Connection.pCurvature_smul`). -/
theorem psi_smul (f : A) (D : Derivation ℤ A A) :
    psi p nabla (f • D) = smulHom (f ^ p) * psi p nabla D :=
  nabla.pCurvature_smul p f D

/-- **Additivity for commuting derivations** with commuting `∇`: if `[D, D'] = 0` and
`[∇_D, ∇_{D'}] = 0`, then `ψ(D + D') = ψ(D) + ψ(D')`. -/
theorem psi_add_of_commute (D D' : Derivation ℤ A A)
    (hD : Commute (D : Module.End ℤ A) (D' : Module.End ℤ A))
    (hN : Commute (nabla.toFun D) (nabla.toFun D')) :
    psi p nabla (D + D') = psi p nabla D + psi p nabla D' := by
  have hpD : pDerivation (D + D') p = pDerivation D p + pDerivation D' p := by
    ext c
    obtain ⟨r, hr⟩ := hD.exists_add_pow_prime_eq hp.out
    rw [natCast_end p, zero_mul, zero_mul, zero_mul, add_zero] at hr
    have hc := congrArg (· c) hr
    simp only [pow_apply_eq_iterate, LinearMap.add_apply, Derivation.coeFn_coe] at hc
    simp only [pDerivation_apply, add_apply, ← hc]
    rfl
  obtain ⟨r, hr⟩ := hN.exists_add_pow_prime_eq hp.out
  rw [natCast_endM A p, zero_mul, zero_mul, zero_mul, add_zero] at hr
  simp only [psi, pCurv, nabla.map_add, hpD, hr]
  abel

/-- **Additivity along one direction**: `ψ(f D + g D) = ψ(f D) + ψ(g D)`. -/
theorem psi_add_smul (f g : A) (D : Derivation ℤ A A) :
    psi p nabla (f • D + g • D) = psi p nabla (f • D) + psi p nabla (g • D) := by
  rw [← add_smul, psi_smul, psi_smul, psi_smul, add_pow_char, map_add, add_mul]

/-- **Additivity in one variable**: if every derivation of `A` is a multiple of `∂`,
`ψ(D + D') = ψ(D) + ψ(D')`; with `psi_smul`, `ψ` is `p`-linear in `D`. -/
theorem psi_add_of_rank_one (d : Derivation ℤ A A) (hd : ∀ D : Derivation ℤ A A, ∃ f : A,
    D = f • d) (D D' : Derivation ℤ A A) :
    psi p nabla (D + D') = psi p nabla D + psi p nabla D' := by
  obtain ⟨f, rfl⟩ := hd D
  obtain ⟨g, rfl⟩ := hd D'
  exact psi_add_smul p nabla f g d

end Connections

end Grothendieck.Folder93.Hochschild
