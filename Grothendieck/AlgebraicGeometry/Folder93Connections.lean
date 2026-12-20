/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.AlgebraicGeometry.Folder93Stacks
import Grothendieck.Attr

/-!
# Folder 93: connections on modules, `p`-curvature and Cartier descent in several variables

`Grothendieck/AlgebraicGeometry/Folder93.lean` has the `p`-curvature on the trivial bundle `Aⁿ`
(`∇ = D + Γ`) and Cartier's converse there; `Folder93Stacks.lean` transports the rank-one case
to an algebra with Frobenius coordinates and lists as not formalised « Cartier descent for a
connection in several variables at once (integrable, all `p`-curvatures zero), for a nontrivial
line bundle, and in higher rank on such an algebra ». This file does those three cases at once,
for an arbitrary module `M` (a vector bundle need not be trivial, nor even projective here).

A connection along a derivation `δ` of `A` is an additive endomorphism `∇` of `M` with
`∇(c • m) = c • ∇ m + δ c • m` (`IsConnection`).

The general results below are lean-pool's (`LeanPool.CommutativeAlgebraToolkit.PCurvature` and
`CartierDescent`, LeanPool/lean-pool#1457, adapted from this file): `IsConnection` is
`Connection.IsAlong`, `smulHom` is `Module.toModuleEnd`, and each theorem is restated under the
name the edition cites, with its page attribute.

## Main results

* `pCurv`, `pCurv_smul`, `pCurvLinear`: in characteristic `p`, for `∇` along `D` and `∇'` along
  `Dᵖ`, the `p`-curvature `ψ = ∇ᵖ - ∇'` is `A`-linear (pages 193–194, on any module);
* `horizontal_decomp`, `span_horizontal`: if `Dᵖ = 0`, `D x = 1` and `∇ᵖ = 0` (that is `ψ = 0`),
  every `m` is `∑_{j<p} xʲ/j! wⱼ` with `wⱼ` horizontal, so the horizontal sections span `M`
  over `A` (Cartier descent along one derivation, any module);
* `span_horizontal_iff`: for derivations `D i` with `(D i)ᵖ = 0` and coordinates `x j` with
  `D i (x j) = δᵢⱼ`, and pairwise commuting connections `∇ i` along `D i` (an integrable
  connection), all `p`-curvatures vanish iff the common horizontal sections span `M`;
* `span_horizontal_iff_frobeniusCoordinates`: the same on an algebra `B` with Frobenius
  coordinates `t₁, …, tₙ` and `∂/∂tⱼ`: Cartier descent in several variables, for any
  `B`-module.

## Not formalised

The sheaf version on a smooth scheme, and the injectivity of `B ⊗_{Bᵖ} M^∇ → M` (only
surjectivity is proved: the horizontal sections span). The `p`-linearity of `ψ` in the derivation
(page 208) is not here but in `Folder93Hochschild.lean` (`psi_smul`: `ψ(f D) = fᵖ ψ(D)`, through
Hochschild's formula `(fD)ᵖ = fᵖ Dᵖ + (fD)^{p-1}(f) D`) and `Folder93Jacobson.lean` (`psi_add`,
`psi_pLinear`: additivity, hence `p`-linearity, for an integrable connection, through Jacobson's
formula).

## References

* A. Grothendieck, Folder 93
* N. Katz, « Nilpotent connections and the monodromy theorem », Publ. IHÉS 39 (1970), § 5
-/

@[expose] public section

namespace Grothendieck.Folder93.Connection

open Finset PCurvature

variable {A : Type*} [CommRing A] {M : Type*} [AddCommGroup M] [Module A M]

/-- Scalar multiplication `A → End_ℤ(M)` as a ring morphism: `Module.toModuleEnd`. -/
abbrev smulHom : A →+* Module.End ℤ M := Module.toModuleEnd ℤ (S := A) M

@[simp] theorem smulHom_apply (c : A) (m : M) : smulHom c m = c • m := rfl

/-- `∇` is a connection along `δ`: `∇(c • m) = c • ∇ m + δ c • m`. This is lean-pool's
`Connection.IsAlong`. -/
abbrev IsConnection (δ : A → A) (N : Module.End ℤ M) : Prop := _root_.Connection.IsAlong δ N

variable {δ : A → A} {N : Module.End ℤ M}

/-- Leibniz's rule as an identity of operators: `∇ ∘ c = c ∘ ∇ + δ c`
(lean-pool's `Connection.IsAlong.comm`). -/
theorem IsConnection.comm (h : IsConnection δ N) (c : A) :
    N * smulHom c = smulHom c * N + smulHom (δ c) :=
  _root_.Connection.IsAlong.comm h c

/-- A connection along `δ` commutes with the scalars killed by `δ`
(lean-pool's `Connection.IsAlong.commute`). -/
theorem IsConnection.commute (h : IsConnection δ N) {c : A} (hc : δ c = 0) :
    Commute N (smulHom c) :=
  _root_.Connection.IsAlong.commute h hc

variable (p : ℕ) [hp : Fact p.Prime] [CharP A p]

variable (A) in
include A in
omit hp in
theorem natCast_endM : ((p : ℕ) : Module.End ℤ M) = 0 :=
  _root_.Connection.natCast_end_eq_zero A p

/-- The `p`-curvature `ψ = ∇ᵖ - ∇'`, `∇'` a connection along `Dᵖ`. -/
def pCurv (N N' : Module.End ℤ M) : Module.End ℤ M := N ^ p - N'

/-- **The `p`-curvature is `A`-linear**, on any module: for `∇` along `D` and `∇'` along `Dᵖ`,
`ψ(c • m) = c • ψ m` (lean-pool's `Connection.IsAlong.pow_sub_apply_smul`). -/
@[montpellier "93, 193–194"]
theorem pCurv_smul (D : Derivation ℤ A A) {N N' : Module.End ℤ M} (hN : IsConnection D N)
    (hN' : IsConnection (D^[p]) N') (c : A) (m : M) :
    pCurv p N N' (c • m) = c • pCurv p N N' m :=
  _root_.Connection.IsAlong.pow_sub_apply_smul p D hN hN' c m

/-- The `p`-curvature as an `A`-linear endomorphism. -/
def pCurvLinear (D : Derivation ℤ A A) {N N' : Module.End ℤ M} (hN : IsConnection D N)
    (hN' : IsConnection (D^[p]) N') : M →ₗ[A] M where
  toFun := pCurv p N N'
  map_add' := map_add _
  map_smul' := pCurv_smul p D hN hN'

/-- **Cartier descent along one derivation, on any module.** If `Dᵖ = 0` (so that `ψ = ∇ᵖ`),
`D x = 1` and `∇ᵖ = 0`, then `m = ∑_{j<p} xʲ/j! wⱼ` with `wⱼ = P ∇ʲ m` horizontal, `P` Cartier's
projector (lean-pool's `Connection.IsAlong.horizontal_decomposition`). -/
@[montpellier "93, 188"]
theorem horizontal_decomp (D : Derivation ℤ A A) (x : A) (hx : D x = 1) (hN : IsConnection D N)
    (hNp : N ^ p = 0) (m : M) :
    ∑ j ∈ range p, (x ^ j * u j) • (proj p smulHom N x * N ^ j) m = m ∧
      ∀ j, N ((proj p smulHom N x * N ^ j) m) = 0 :=
  _root_.Connection.IsAlong.horizontal_decomposition p D x hx hN hNp m

/-- The horizontal sections of `∇` span `M` over `A` when `D x = 1` and `∇ᵖ = 0` (lean-pool's
`Connection.IsAlong.span_horizontal_eq_top`). -/
theorem span_horizontal (D : Derivation ℤ A A) (x : A) (hx : D x = 1) (hN : IsConnection D N)
    (hNp : N ^ p = 0) : Submodule.span A {m : M | N m = 0} = ⊤ :=
  _root_.Connection.IsAlong.span_horizontal_eq_top p D x hx hN hNp

section Several

variable {ι : Type*} [DecidableEq ι] (D : ι → Derivation ℤ A A) (x : ι → A)
  (hx : ∀ i j, D i (x j) = if j = i then 1 else 0) (N : ι → Module.End ℤ M)
  (hN : ∀ i, IsConnection (D i) (N i)) (hcomm : ∀ i j, Commute (N i) (N j))

include hx hN hcomm in
/-- `∇ᵢ` commutes with Cartier's projector along `j ≠ i` (lean-pool's
`Connection.commute_projector`). -/
theorem commute_proj {i j : ι} (hij : j ≠ i) : Commute (N i) (proj p smulHom (N j) (x j)) :=
  _root_.Connection.commute_projector p D x hx N hN hcomm hij

include hx hN hcomm in
/-- The sections horizontal for `∇ᵢ`, `i ∈ s`, span `M`, if every `∇ᵢᵖ = 0` (lean-pool's
`Connection.span_horizontal_finset_eq_top`). -/
theorem span_horizontal_finset (hNp : ∀ i, N i ^ p = 0) (s : Finset ι) :
    Submodule.span A {m : M | ∀ i ∈ s, N i m = 0} = ⊤ :=
  _root_.Connection.span_horizontal_finset_eq_top p D x hx N hN hcomm hNp s

omit [DecidableEq ι] in
include hN in
/-- The easy direction: if the common horizontal sections span `M` and `(D i)ᵖ = 0`, then
`∇ᵢᵖ = 0` (lean-pool's `Connection.pow_eq_zero_of_span_horizontal_eq_top`). -/
theorem pow_eq_zero_of_span (i : ι) (hD : ∀ y, (D i)^[p] y = 0)
    (hspan : Submodule.span A {m : M | ∀ i, N i m = 0} = ⊤) : N i ^ p = 0 :=
  _root_.Connection.pow_eq_zero_of_span_horizontal_eq_top p D N hN i hD hspan

include hx hN hcomm in
/-- **Cartier descent in several variables, on any module.** For an integrable connection
(`∇ᵢ` pairwise commuting) along derivations with `(D i)ᵖ = 0` and `D i (x j) = δᵢⱼ`, all
`p`-curvatures `ψᵢ = ∇ᵢᵖ` vanish iff the common horizontal sections span `M` (lean-pool's
`Connection.span_horizontal_eq_top_iff`). -/
@[montpellier "93, 188"]
theorem span_horizontal_iff [Finite ι] (hD : ∀ i y, (D i)^[p] y = 0) :
    (∀ i, N i ^ p = 0) ↔ Submodule.span A {m : M | ∀ i, N i m = 0} = ⊤ :=
  _root_.Connection.span_horizontal_eq_top_iff p D x hx N hN hcomm hD

end Several

section Frobenius

open KaehlerDifferential KaehlerDifferential.Cartier Folder93.Frobenius

universe w

variable {p} {R B : Type w} [CommRing R] [CommRing B] [Algebra R B] [CharP B p] {n : ℕ}
  {t : Fin n → B} (b : Module.Basis (Fin n) B (Ω[B⁄R]))
  (hb : ∀ j, b j = KaehlerDifferential.D R B (t j))
  {M : Type*} [AddCommGroup M] [Module B M]

include hb in
/-- **Cartier descent in several variables on an algebra with Frobenius coordinates**, for any
`B`-module `M` (a nontrivial bundle, any rank): an integrable connection `∇ⱼ` along `∂/∂tⱼ` has all
its `p`-curvatures zero iff its horizontal sections span `M`. -/
@[montpellier "93, 188"]
theorem span_horizontal_iff_frobeniusCoordinates (hF : IsFrobeniusCoordinates p B t)
    (N : Fin n → Module.End ℤ M) (hN : ∀ j, IsConnection (partialD b j) (N j))
    (hcomm : ∀ i j, Commute (N i) (N j)) :
    (∀ j, N j ^ p = 0) ↔ Submodule.span B {m : M | ∀ j, N j m = 0} = ⊤ :=
  span_horizontal_iff p (fun j => (partialD b j).restrictScalars ℤ) t
    (fun i j => partialD_t b hb i j) N hN hcomm
    (fun j => partialD_iterate_p_eq_zero b hb hF j)

end Frobenius

end Grothendieck.Folder93.Connection
