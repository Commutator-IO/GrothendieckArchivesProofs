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

/-- Scalar multiplication `A → End_ℤ(M)` as a ring morphism. -/
def smulHom : A →+* Module.End ℤ M where
  toFun c := (LinearMap.lsmul A M c).restrictScalars ℤ
  map_one' := by ext; simp
  map_mul' a b := by ext m; exact mul_smul a b m
  map_zero' := by ext; simp
  map_add' a b := by ext m; exact add_smul a b m

@[simp] theorem smulHom_apply (c : A) (m : M) : smulHom c m = c • m := rfl

/-- `∇` is a connection along `δ`: `∇(c • m) = c • ∇ m + δ c • m`. -/
def IsConnection (δ : A → A) (N : Module.End ℤ M) : Prop :=
  ∀ (c : A) (m : M), N (c • m) = c • N m + δ c • m

variable {δ : A → A} {N : Module.End ℤ M}

/-- Leibniz's rule as an identity of operators: `∇ ∘ c = c ∘ ∇ + δ c`. -/
theorem IsConnection.comm (h : IsConnection δ N) (c : A) :
    N * smulHom c = smulHom c * N + smulHom (δ c) := by
  ext m; simp [h c m]

/-- A connection along `δ` commutes with the scalars killed by `δ`. -/
theorem IsConnection.commute (h : IsConnection δ N) {c : A} (hc : δ c = 0) :
    Commute N (smulHom c) := by
  have := h.comm c
  rw [hc, map_zero, add_zero] at this
  exact this

variable (p : ℕ) [hp : Fact p.Prime] [CharP A p]

variable (A) in
include A in
omit hp in
theorem natCast_endM : ((p : ℕ) : Module.End ℤ M) = 0 := by
  ext m
  rw [natCast_apply_eq_smul, ← Nat.cast_smul_eq_nsmul A, CharP.cast_eq_zero, zero_smul]
  rfl

/-- The `p`-curvature `ψ = ∇ᵖ - ∇'`, `∇'` a connection along `Dᵖ`. -/
def pCurv (N N' : Module.End ℤ M) : Module.End ℤ M := N ^ p - N'

/-- **The `p`-curvature is `A`-linear**, on any module: for `∇` along `D` and `∇'` along `Dᵖ`,
`ψ(c • m) = c • ψ m`. -/
@[montpellier "93, 193–194"]
theorem pCurv_smul (D : Derivation ℤ A A) {N N' : Module.End ℤ M} (hN : IsConnection D N)
    (hN' : IsConnection (D^[p]) N') (c : A) (m : M) :
    pCurv p N N' (c • m) = c • pCurv p N N' m := by
  have h := congrArg (· m) (pow_char_mul smulHom D N hN.comm p (natCast_endM A p) c)
  simp only [mul_apply_eq_comp, LinearMap.add_apply, smulHom_apply] at h
  simp only [pCurv, LinearMap.sub_apply, h, hN' c m, smul_sub]
  abel

/-- The `p`-curvature as an `A`-linear endomorphism. -/
def pCurvLinear (D : Derivation ℤ A A) {N N' : Module.End ℤ M} (hN : IsConnection D N)
    (hN' : IsConnection (D^[p]) N') : M →ₗ[A] M where
  toFun := pCurv p N N'
  map_add' := map_add _
  map_smul' := pCurv_smul p D hN hN'

/-- **Cartier descent along one derivation, on any module.** If `Dᵖ = 0` (so that `ψ = ∇ᵖ`),
`D x = 1` and `∇ᵖ = 0`, then `m = ∑_{j<p} xʲ/j! wⱼ` with `wⱼ = P ∇ʲ m` horizontal, `P` Cartier's
projector. -/
@[montpellier "93, 188"]
theorem horizontal_decomp (D : Derivation ℤ A A) (x : A) (hx : D x = 1) (hN : IsConnection D N)
    (hNp : N ^ p = 0) (m : M) :
    ∑ j ∈ range p, (x ^ j * u j) • (proj p smulHom N x * N ^ j) m = m ∧
      ∀ j, N ((proj p smulHom N x * N ^ j) m) = 0 := by
  refine ⟨?_, fun j => ?_⟩
  · have h := congrArg (· m) (taylor p (S := smulHom) (x := x) hNp)
    simp only [LinearMap.sum_apply, mul_apply_eq_comp, one_apply_eq_self] at h
    exact h
  · have h := congrArg (· ((N ^ j) m)) (mul_proj p (D := D) hN.comm hx hNp)
    simpa [mul_assoc] using h

/-- The horizontal sections of `∇` span `M` over `A` when `D x = 1` and `∇ᵖ = 0`. -/
theorem span_horizontal (D : Derivation ℤ A A) (x : A) (hx : D x = 1) (hN : IsConnection D N)
    (hNp : N ^ p = 0) : Submodule.span A {m : M | N m = 0} = ⊤ := by
  refine Submodule.eq_top_iff'.2 fun m => ?_
  rw [← (horizontal_decomp p D x hx hN hNp m).1]
  exact Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ((horizontal_decomp p D x hx hN hNp m).2 j))

section Several

variable {ι : Type*} [DecidableEq ι] (D : ι → Derivation ℤ A A) (x : ι → A)
  (hx : ∀ i j, D i (x j) = if j = i then 1 else 0) (N : ι → Module.End ℤ M)
  (hN : ∀ i, IsConnection (D i) (N i)) (hcomm : ∀ i j, Commute (N i) (N j))

include hx hN hcomm in
/-- `∇ᵢ` commutes with Cartier's projector along `j ≠ i`. -/
theorem commute_proj {i j : ι} (hij : j ≠ i) : Commute (N i) (proj p smulHom (N j) (x j)) := by
  refine Commute.sum_right _ _ _ fun k hk => ?_
  refine Commute.mul_right ((hN i).commute ?_) ((hcomm i j).pow_right k)
  rw [Derivation.leibniz, D_u p (D i) (by simpa using hk), Derivation.leibniz_pow, map_neg,
    hx i j]
  simp [hij]

include hx hN hcomm in
/-- The sections horizontal for `∇ᵢ`, `i ∈ s`, span `M`, if every `∇ᵢᵖ = 0`. -/
theorem span_horizontal_finset (hNp : ∀ i, N i ^ p = 0) (s : Finset ι) :
    Submodule.span A {m : M | ∀ i ∈ s, N i m = 0} = ⊤ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    refine eq_top_iff.2 (ih ▸ Submodule.span_le.2 fun h hh => ?_)
    have hjj : D j (x j) = 1 := by simp [hx]
    rw [← (horizontal_decomp p (D j) (x j) hjj (hN j) (hNp j) h).1]
    refine Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    intro i hi
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact (horizontal_decomp p (D i) (x i) hjj (hN i) (hNp i) h).2 k
    · have hne : j ≠ i := fun h' => hj (h' ▸ hi)
      have hc : Commute (N i) (proj p smulHom (N j) (x j) * N j ^ k) :=
        (commute_proj p D x hx N hN hcomm hne).mul_right ((hcomm i j).pow_right k)
      rw [← mul_apply_eq_comp, hc.eq, mul_apply_eq_comp, hh i hi, map_zero]

omit [DecidableEq ι] in
include hN in
/-- The easy direction: if the common horizontal sections span `M` and `(D i)ᵖ = 0`, then
`∇ᵢᵖ = 0`. -/
theorem pow_eq_zero_of_span (i : ι) (hD : ∀ y, (D i)^[p] y = 0)
    (hspan : Submodule.span A {m : M | ∀ i, N i m = 0} = ⊤) : N i ^ p = 0 := by
  have hcomm' := fun c => pow_char_mul smulHom (D i) (N i) (hN i).comm p (natCast_endM A p) c
  ext m
  have hm : m ∈ Submodule.span A {m : M | ∀ i, N i m = 0} := hspan ▸ Submodule.mem_top
  induction hm using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, (Nat.sub_add_cancel hp.out.one_le).symm⟩
    simp [hq, pow_succ, mul_apply_eq_comp, hy i]
  | zero => simp
  | add y z _ _ hy hz => simp_all
  | smul c y _ hy =>
    have h := congrArg (· y) (hcomm' c)
    simp only [mul_apply_eq_comp, LinearMap.add_apply, smulHom_apply, hD, zero_smul,
      add_zero] at h
    simp only [LinearMap.zero_apply] at hy ⊢
    rw [h, hy, smul_zero]

include hx hN hcomm in
/-- **Cartier descent in several variables, on any module.** For an integrable connection
(`∇ᵢ` pairwise commuting) along derivations with `(D i)ᵖ = 0` and `D i (x j) = δᵢⱼ`, all
`p`-curvatures `ψᵢ = ∇ᵢᵖ` vanish iff the common horizontal sections span `M`. -/
@[montpellier "93, 188"]
theorem span_horizontal_iff [Finite ι] (hD : ∀ i y, (D i)^[p] y = 0) :
    (∀ i, N i ^ p = 0) ↔ Submodule.span A {m : M | ∀ i, N i m = 0} = ⊤ := by
  classical
  have := Fintype.ofFinite ι
  refine ⟨fun hNp => ?_, fun hspan i => pow_eq_zero_of_span p D N hN i (hD i) hspan⟩
  simpa using span_horizontal_finset p D x hx N hN hcomm hNp univ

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
