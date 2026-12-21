/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Grothendieck.Attr

/-!
# Folder 14, pages 79–84: the degree of a homomorphism of abelian varieties on exterior powers

Pages 79–84 of folder 14 (transcriptions `transcripts/14/batch-04.fr.tex`, `batch-05.fr.tex`,
second transcription Book II) read a homomorphism `u` of abelian varieties on
`H^* = ⋀^* H^1` and on the Tate modules. The abelian varieties are not in Mathlib; what is
formalised is the linear algebra: a linear map `u₁` between free modules of the same rank and
its exterior powers.

## Main results

* `alternatingMap_comp_basis` (p. 79): on the line of top-degree alternating forms (`H^{2n}`,
  identified with `⋀^{2n}` of the dual of `T`), pulling back along `u₁` is multiplication by
  `det u₁` in the chosen bases; `det_eq_zero_iff_not_injective` (p. 79): this vanishes iff
  `u₁` is not injective (`u` not an isogeny).
* `card_quotient_range_eq_natAbs_det` (p. 82, N.B.): for an injective map of lattices of the
  same rank, the index of the image is `|det|` (the « contenu » of `T(A)` in `T(A')`, here
  over `ℤ`, not over `ℤ_ℓ`).
* `ιMulti_ne_zero`, `ι_mul_ιMulti_eq_zero_iff` (p. 84): a linearly independent family has
  non-zero exterior product `v₁ ∧ ⋯ ∧ v_k`, and `x ∧ v₁ ∧ ⋯ ∧ v_k = 0` iff `x` lies in their
  span.
* `range_eq_of_ιMulti_eq` (p. 84): « la connaissance de `u_*(1)` détermine l'image de `u₁` dans
  le cas où cet hom. est injectif »: two injective maps `u₁, u₁'` from a space with basis `e`
  whose images of the fundamental class `⋀ e` are proportional, by a non-zero scalar, have the
  same image.

## Not formalised

Abelian varieties, `ℓ`-adic cohomology, the trace isomorphisms `η_A` and their signs (p. 77),
the identification `H^i(A) ≃ ⋀^{2n-i} T(A)(-n)` and `u_*` for `n ≠ n'` (p. 82).

## References

* A. Grothendieck, folder 14, pp. 79–84.
-/

@[expose] public section

namespace Grothendieck.Folder14

open Module

section TopDegree

variable {K V W ι : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [Fintype ι] [DecidableEq ι]

/-- (p. 79) A top-degree alternating form `ω` on `V` (a class of `H^{2n}`), pulled back along
`u₁ : W → V`, is `det(u₁) · ω` once both top-degree lines are trivialised by bases `e'`, `e`:
`ω(u₁ e') = det(u₁) · ω(e)`. -/
@[montpellier "14, 79"]
theorem alternatingMap_comp_basis (e : Basis ι K V) (e' : Basis ι K W) (u₁ : W →ₗ[K] V)
    (ω : V [⋀^ι]→ₗ[K] K) :
    ω (u₁ ∘ e') = (LinearMap.toMatrix e' e u₁).det * ω e := by
  conv_lhs => rw [ω.eq_smul_basis_det e]
  change ω e • e.det (u₁ ∘ e') = _
  rw [smul_eq_mul, Basis.det_apply, mul_comm]
  congr 2
  ext i j
  simp [Basis.toMatrix_apply, LinearMap.toMatrix_apply]

/-- (p. 79) `det u₁ = 0` iff `u₁` is not injective: the map on `H^{2n}` is zero iff `u` is not
an isogeny. -/
@[montpellier "14, 79"]
theorem det_eq_zero_iff_not_injective [FiniteDimensional K V] (u₁ : V →ₗ[K] V) :
    LinearMap.det u₁ = 0 ↔ ¬ Function.Injective u₁ := by
  rw [LinearMap.det_eq_zero_iff_ker_ne_bot, Ne, LinearMap.ker_eq_bot]

end TopDegree

/-- (p. 82, N.B.) For an injective map `u₁` of a free `ℤ`-module of finite rank to itself, the
index of its image is `|det u₁|`: the degree of an isogeny is the index of the lattices. -/
theorem card_quotient_range_eq_natAbs_det {L : Type*} [AddCommGroup L] [Module.Free ℤ L]
    [Module.Finite ℤ L] (u₁ : L →ₗ[ℤ] L) (hu : Function.Injective u₁) :
    Nat.card (L ⧸ LinearMap.range u₁) = (LinearMap.det u₁).natAbs := by
  rw [← Submodule.natAbs_det_equiv (LinearMap.range u₁) (LinearEquiv.ofInjective u₁ hu)]
  congr 2

section Plucker

variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E]

/-- The exterior product of a linearly independent family is non-zero. -/
theorem ιMulti_ne_zero {n : ℕ} {w : Fin n → E} (hw : LinearIndependent K w) :
    ExteriorAlgebra.ιMulti K n w ≠ 0 := by
  have hli := exteriorPower.ιMulti_family_linearIndependent_field (n := n) hw
  let s : Set.powersetCard (Fin n) n := ⟨Finset.univ, by simp [Set.powersetCard]⟩
  have hs := hli.ne_zero s
  intro h
  apply hs
  set σ := Set.powersetCard.ofFinEmbEquiv.symm s
  have hbij : Function.Bijective σ := Finite.injective_iff_bijective.mp σ.injective
  have key : ExteriorAlgebra.ιMulti K n (w ∘ (Equiv.ofBijective σ hbij)) = 0 := by
    rw [AlternatingMap.map_perm, h, smul_zero]
  apply Subtype.ext
  simp only [exteriorPower.ιMulti_family, exteriorPower.ιMulti_apply_coe,
    ZeroMemClass.coe_zero]
  exact key

/-- (p. 84) For a linearly independent family `v₁, …, v_k`, `x ∧ v₁ ∧ ⋯ ∧ v_k = 0` iff `x` lies
in the span of the `vᵢ`. -/
theorem ι_mul_ιMulti_eq_zero_iff {k : ℕ} {v : Fin k → E} (hv : LinearIndependent K v) (x : E) :
    ExteriorAlgebra.ι K x * ExteriorAlgebra.ιMulti K k v = 0 ↔
      x ∈ Submodule.span K (Set.range v) := by
  have hcons : ∀ y : E, ExteriorAlgebra.ι K y * ExteriorAlgebra.ιMulti K k v =
      ExteriorAlgebra.ιMulti K (k + 1) (Fin.cons y v) := by
    intro y
    rw [ExteriorAlgebra.ιMulti_succ_apply]
    rfl
  constructor
  · intro h
    by_contra hx
    have hli : LinearIndependent K (Fin.cons x v : Fin (k + 1) → E) :=
      hv.finCons hx
    exact ιMulti_ne_zero hli (by rw [← hcons]; exact h)
  · intro hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨j, rfl⟩ := hy
      rw [hcons]
      exact AlternatingMap.map_eq_zero_of_eq _ _ (i := 0) (j := j.succ)
        (by simp) (Fin.succ_ne_zero j).symm
    | zero => simp
    | add y z _ _ hy hz => rw [map_add, add_mul, hy, hz, add_zero]
    | smul c y _ hy => rw [map_smul, smul_mul_assoc, hy, smul_zero]

/-- (p. 84) « La connaissance de `u_*(1)` détermine l'image de `u₁` dans le cas où cet hom. est
injectif »: if `u₁, u₁' : V → E` are injective, `e` is a basis of `V`, and the images
`⋀ u₁(e)`, `⋀ u₁'(e)` of the fundamental class are proportional by a non-zero scalar, then
`u₁` and `u₁'` have the same image. -/
@[montpellier "14, 84"]
theorem range_eq_of_ιMulti_eq {V : Type*} [AddCommGroup V] [Module K V] {k : ℕ}
    (e : Basis (Fin k) K V) (u₁ u₁' : V →ₗ[K] E) (hu : Function.Injective u₁)
    (hu' : Function.Injective u₁') {c : K} (hc : c ≠ 0)
    (h : ExteriorAlgebra.ιMulti K k (u₁ ∘ e) = c • ExteriorAlgebra.ιMulti K k (u₁' ∘ e)) :
    LinearMap.range u₁ = LinearMap.range u₁' := by
  have hv : LinearIndependent K (u₁ ∘ e) :=
    e.linearIndependent.map' u₁ (LinearMap.ker_eq_bot.mpr hu)
  have hv' : LinearIndependent K (u₁' ∘ e) :=
    e.linearIndependent.map' u₁' (LinearMap.ker_eq_bot.mpr hu')
  have hr : ∀ f : V →ₗ[K] E, LinearMap.range f = Submodule.span K (Set.range (f ∘ e)) := by
    intro f
    rw [Set.range_comp, ← Submodule.map_span, e.span_eq, Submodule.map_top]
  ext x
  rw [hr u₁, hr u₁', ← ι_mul_ιMulti_eq_zero_iff hv, ← ι_mul_ιMulti_eq_zero_iff hv', h,
    mul_smul_comm, smul_eq_zero, or_iff_right hc]

end Plucker

end Grothendieck.Folder14
