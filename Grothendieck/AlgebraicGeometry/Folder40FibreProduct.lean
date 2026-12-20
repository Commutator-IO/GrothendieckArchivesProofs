/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
import Grothendieck.Attr

/-!
# Folder 40, page 27: the fibre product `C₁ ⊗_A C₂ ≃ C₁[T]/(T^p)` over any `𝔽_p`-algebra

Page 27 of folder 40 (transcription `transcripts/40/batch-02.fr.tex`) says, over `A = k[[X]]`,
that the fibre product over `A` of `C₁ = A[T]/(T^p - X)` and `C₂ = A[T]/(T^p + X - X²)` « est
déjà un anneau non régulier [car isomorphe à `C₁[T]/(T^p)`, qui a des éléments nilpotents] ».
The page gives no proof. `Folder40.lean` (`fibreEquiv`) proves this isomorphism over `k[[X]]`,
`k` a field of characteristic `p`. This file proves it over any commutative ring `A` with
`p = 0` in `A` and any element `x` of `A`, as an instance of a base-change statement. This is
finding `40-alpha-p-regular-sum` of `src/content/findings.ts`.

## Main results

* `baseChangeEquiv` (the edition's complement): let `p` be prime, `A` a commutative ring with
  `p = 0`, `a ∈ A`, and `B` a commutative `A`-algebra containing `b` with `b^p = a`. Then
  `B ⊗_A A[T]/(T^p - a) ≃ B[T]/(T^p)` as `B`-algebras, with `1 ⊗ t ↦ T + b`
  (`baseChangeEquiv_tmul_root`), so `1 ⊗ t - b ⊗ 1 ↦ T` (`baseChangeEquiv_sub`).
* `neg_add_sq_eq_pow`: in `C₁ = A[T]/(T^p - x)`, with `s` the class of `T`,
  `-x + x² = (-s + s²)^p`.
* `fibreEquiv` (page 27, with `k[[X]]` replaced by any `𝔽_p`-algebra `A` and `X` by any
  `x ∈ A`): `C₁ ⊗_A C₂ ≃ C₁[T]/(T^p)` as `C₁`-algebras, where `C₂ = A[T]/(T^p + x - x²)`,
  given by the shift `1 ⊗ t ↦ T + s - s²` (`fibreEquiv_tmul_root`).

## Implementation notes

The forward map is `y ⊗ c ↦ y · φ(c)`, with `φ : A[T]/(T^p - a) → B[T]/(T^p)`, `t ↦ T + b`,
well defined as `(T + b)^p = T^p + b^p = a`. The backward map sends `T` to
`1 ⊗ t - b ⊗ 1`, whose `p`-th power is `1 ⊗ a - a ⊗ 1 = 0`. No nontriviality is assumed:
`add_pow_of_natCast_eq_zero` gets `(u + v)^p = u^p + v^p` from `p = 0` alone.

## Not formalised

Nothing of page 27's isomorphism is left out. The identification of the group law of
`H¹(A, α_p)` with addition in `A/A^p`, and of the sum of the two torsors with the quotient of
the fibre product by the antidiagonal of `α_p × α_p`, are not formalised.

## References

* A. Grothendieck, folder 40, pp. 26–27 (transcription `transcripts/40/batch-02.fr.tex`,
  reading `transcripts/40/40.modern.tex`; finding `40-alpha-p-regular-sum`)
-/

@[expose] public section

namespace Grothendieck.Folder40FibreProduct

open Polynomial TensorProduct

variable {p : ℕ}

/-- If `p` is prime and `p = 0` in `R`, then `(u + v)^p = u^p + v^p`. -/
theorem add_pow_of_natCast_eq_zero {R : Type*} [CommRing R] (hp : p.Prime) (h : (p : R) = 0)
    (u v : R) : (u + v) ^ p = u ^ p + v ^ p := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact Subsingleton.elim _ _
  · have := Fact.mk hp
    have := (CharP.charP_iff_prime_eq_zero hp).mpr h
    exact add_pow_char u v p

/-- If `p` is prime and `p = 0` in `R`, then `(u - v)^p = u^p - v^p`. -/
theorem sub_pow_of_natCast_eq_zero {R : Type*} [CommRing R] (hp : p.Prime) (h : (p : R) = 0)
    (u v : R) : (u - v) ^ p = u ^ p - v ^ p := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact Subsingleton.elim _ _
  · have := Fact.mk hp
    have := (CharP.charP_iff_prime_eq_zero hp).mpr h
    exact sub_pow_char u v

theorem natCast_eq_zero_of_algebra {A R : Type*} [CommRing A] [CommRing R] [Algebra A R]
    (hpA : (p : A) = 0) : (p : R) = 0 := by
  rw [← map_natCast (algebraMap A R), hpA, map_zero]

section BaseChange

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]

/-- `B[T]/(T^p)`. -/
abbrev Trunc (p : ℕ) (B : Type*) [CommRing B] := AdjoinRoot (X ^ p : B[X])

omit [Algebra A B] in
theorem root_trunc_pow : (AdjoinRoot.root _ : Trunc p B) ^ p = 0 := by
  have hr := AdjoinRoot.eval₂_root (X ^ p : B[X])
  rwa [eval₂_X_pow] at hr

theorem root_pow (a : A) : (AdjoinRoot.root (X ^ p - C a)) ^ p =
    algebraMap A (AdjoinRoot (X ^ p - C a)) a := by
  have hr := AdjoinRoot.eval₂_root (X ^ p - C a)
  rw [eval₂_sub, eval₂_X_pow, eval₂_C] at hr
  rw [sub_eq_zero.mp hr, AdjoinRoot.algebraMap_eq]

/-- `1 ⊗ t - b ⊗ 1`. -/
noncomputable def w (p : ℕ) (a : A) (b : B) : B ⊗[A] AdjoinRoot (X ^ p - C a) :=
  (1 : B) ⊗ₜ AdjoinRoot.root _ - b ⊗ₜ 1

variable (hp : p.Prime) (hpA : (p : A) = 0) {a : A} {b : B} (hab : b ^ p = algebraMap A B a)
include hp hpA hab

/-- `A[T]/(T^p - a) → B[T]/(T^p)`, `t ↦ T + b`. -/
noncomputable def shift : AdjoinRoot (X ^ p - C a) →ₐ[A] Trunc p B :=
  AdjoinRoot.liftAlgHom _ (Algebra.ofId _ _) (AdjoinRoot.root _ + algebraMap B _ b) (by
    rw [eval₂_sub, eval₂_X_pow, eval₂_C,
      add_pow_of_natCast_eq_zero hp (natCast_eq_zero_of_algebra hpA), root_trunc_pow,
      zero_add, ← map_pow, hab, ← IsScalarTower.algebraMap_apply]
    exact sub_self _)

/-- `B ⊗_A A[T]/(T^p - a) → B[T]/(T^p)`, `y ⊗ c ↦ y · shift(c)`. -/
noncomputable def toTrunc : B ⊗[A] AdjoinRoot (X ^ p - C a) →ₐ[B] Trunc p B :=
  Algebra.TensorProduct.lift (Algebra.ofId _ _) (shift hp hpA hab) (fun _ _ => Commute.all _ _)

theorem w_pow : w p a b ^ p = 0 := by
  rw [w, sub_pow_of_natCast_eq_zero hp (natCast_eq_zero_of_algebra hpA),
    Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow, one_pow, one_pow,
    root_pow, hab, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
    TensorProduct.smul_tmul, sub_self]

/-- `B[T]/(T^p) → B ⊗_A A[T]/(T^p - a)`, `T ↦ 1 ⊗ t - b ⊗ 1`. -/
noncomputable def ofTrunc : Trunc p B →ₐ[B] B ⊗[A] AdjoinRoot (X ^ p - C a) :=
  AdjoinRoot.liftAlgHom _ (Algebra.ofId _ _) (w p a b) (by
    rw [eval₂_X_pow]; exact w_pow hp hpA hab)

theorem ofTrunc_root : ofTrunc hp hpA hab (AdjoinRoot.root _) = w p a b :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

theorem toTrunc_w : toTrunc hp hpA hab (w p a b) = AdjoinRoot.root _ := by
  simp [w, toTrunc, shift]

/-- **Base change of `A[T]/(T^p - a)` to an algebra where `a` is a `p`-th power** (the
edition's complement). If `p` is prime, `p = 0` in `A` and `b^p = a` in the `A`-algebra `B`,
then `B ⊗_A A[T]/(T^p - a) ≃ B[T]/(T^p)` as `B`-algebras. -/
noncomputable def baseChangeEquiv : B ⊗[A] AdjoinRoot (X ^ p - C a) ≃ₐ[B] Trunc p B :=
  AlgEquiv.ofAlgHom (toTrunc hp hpA hab) (ofTrunc hp hpA hab)
    (AdjoinRoot.algHom_ext (by
      rw [AlgHom.comp_apply, ofTrunc_root, toTrunc_w, AlgHom.id_apply]))
    (Algebra.TensorProduct.ext (Algebra.ext_id _ _ _) (AdjoinRoot.algHom_ext (by
      have h : (1 : B) ⊗ₜ[A] (AdjoinRoot.root (X ^ p - C a)) = w p a b + algebraMap B _ b := by
        simp [w]
      simp only [AlgHom.comp_apply, AlgHom.coe_restrictScalars',
        Algebra.TensorProduct.includeRight_apply, AlgHom.id_apply, h, map_add,
        AlgHom.commutes, toTrunc_w, ofTrunc_root])))

theorem baseChangeEquiv_tmul_root :
    baseChangeEquiv hp hpA hab ((1 : B) ⊗ₜ AdjoinRoot.root (X ^ p - C a)) =
      AdjoinRoot.root _ + algebraMap B _ b := by
  simp [baseChangeEquiv, toTrunc, shift]

theorem baseChangeEquiv_sub :
    baseChangeEquiv hp hpA hab ((1 : B) ⊗ₜ AdjoinRoot.root (X ^ p - C a) - b ⊗ₜ 1) =
      AdjoinRoot.root _ :=
  toTrunc_w hp hpA hab

end BaseChange

section Page27

variable {A : Type*} [CommRing A]

/-- `C₁ = A[T]/(T^p - x)`. -/
abbrev C₁ (p : ℕ) (x : A) := AdjoinRoot (X ^ p - C x)

/-- `C₂ = A[T]/(T^p + x - x²)`. -/
abbrev C₂ (p : ℕ) (x : A) := AdjoinRoot (X ^ p - C (-x + x ^ 2))

/-- `-s + s²`, a `p`-th root of `-x + x²` in `C₁`. -/
noncomputable abbrev b (p : ℕ) (x : A) : C₁ p x := -AdjoinRoot.root _ + AdjoinRoot.root _ ^ 2

variable (hp : p.Prime) (hpA : (p : A) = 0) (x : A)
include hp hpA

/-- In `C₁ = A[T]/(T^p - x)`: `-x + x² = (-s + s²)^p`. -/
theorem neg_add_sq_eq_pow : b p x ^ p = algebraMap A (C₁ p x) (-x + x ^ 2) := by
  have e : ∀ r : C₁ p x, -r + r ^ 2 = r ^ 2 - r := fun r => by ring
  rw [b, e, sub_pow_of_natCast_eq_zero hp (natCast_eq_zero_of_algebra hpA), ← pow_mul,
    mul_comm, pow_mul, root_pow, map_add, map_neg, map_pow]
  ring

/-- **Page 27: the fibre product of the two regular torsors is `C₁[T]/(T^p)`.** Over any
commutative ring `A` with `p = 0` and any `x ∈ A`,
`A[T]/(T^p - x) ⊗_A A[T]/(T^p + x - x²) ≃ C₁[T]/(T^p)` as `C₁`-algebras. The page states
it for `A = k[[X]]` and `x = X`. -/
@[montpellier "40, 27"]
noncomputable def fibreEquiv : C₁ p x ⊗[A] C₂ p x ≃ₐ[C₁ p x] Trunc p (C₁ p x) :=
  baseChangeEquiv hp hpA (neg_add_sq_eq_pow hp hpA x)

/-- The isomorphism is the shift `t ↦ T + s - s²`. -/
theorem fibreEquiv_tmul_root :
    fibreEquiv hp hpA x ((1 : C₁ p x) ⊗ₜ AdjoinRoot.root _) =
      AdjoinRoot.root _ + algebraMap (C₁ p x) _ (b p x) :=
  baseChangeEquiv_tmul_root hp hpA _

end Page27

end Grothendieck.Folder40FibreProduct
