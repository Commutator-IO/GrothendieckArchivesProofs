/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import Grothendieck.NumberTheory.Folder78Conjugation
import Grothendieck.Attr

/-!
# Folder 78, pages 125–127: `A_n` and `B_n` are normal

Page 125 of folder 78 (transcription `transcripts/78/batch-07.fr.tex`, reading
`transcripts/78/78.modern.tex`) states that `A_p = ℤ[T]/Φ_p` and `B_p = ℤ[U]/Ψ_p` are normal, and
pages 126–127 say the same of `A_{p^r}`, `B_{p^r}`. Page numbers are those of the archive (our
transcription). Here it is proved for every `n ≥ 3`.

`A_n` is the ring of integers of the cyclotomic field `ℚ(ζ_n)` (Mathlib,
`IsPrimitiveRoot.integralPowerBasis`), hence integrally closed. `B_n` is the ring of invariants
`A_n^σ` of the involution `σ : ξ ↦ ξ⁻¹` (`Folder78Conjugation.page128_fixed`), and the invariants
of an involution of an integrally closed domain form an integrally closed domain
(`isIntegrallyClosed_of_fixed`).

## Main results

* `isIntegrallyClosed_of_fixed`: if `ι : B → A` is injective with image the fixed points of an
  involution `σ` of an integrally closed domain `A`, then `B` is integrally closed.
* `An_equiv_ringOfIntegers`, `An_isIntegrallyClosed`: `A_n ≃ 𝓞(ℚ(ζ_n))`, so `A_n` is normal.
* `page125`: `A_n` and `B_n` are integrally closed domains, `n ≥ 3`.

## References

* A. Grothendieck, folder 78 (Montpellier), pp. 125–128.
-/

@[expose] public section

namespace Grothendieck.Folder78Normality

open Polynomial Grothendieck.Folder78Cyclotomic Grothendieck.Folder78Conjugation NumberField

/-- The fixed points of an involution of an integrally closed domain form an integrally closed
ring: if `ι : B → A` is injective with image `A^σ`, `B` is integrally closed. -/
theorem isIntegrallyClosed_of_fixed {B A : Type*} [CommRing B] [CommRing A] [IsDomain A]
    [IsIntegrallyClosed A] (ι : B →+* A) (hι : Function.Injective ι) (σ : A →+* A)
    (hσ : ∀ a, σ (σ a) = a) (hfix : ∀ a, σ a = a ↔ ∃ b, ι b = a) : IsIntegrallyClosed B := by
  let _ : Algebra B A := ι.toAlgebra
  have : IsDomain B := hι.isDomain ι
  let L := FractionRing A
  have hinj : Function.Injective (algebraMap B L) := by
    rw [IsScalarTower.algebraMap_eq B A L]
    exact (IsFractionRing.injective A L).comp hι
  let σe : A ≃+* A :=
    { toFun := σ, invFun := σ, left_inv := hσ, right_inv := hσ, map_mul' := map_mul σ,
      map_add' := map_add σ }
  let σL : L ≃+* L := IsFractionRing.ringEquivOfRingEquiv (K := L) (L := L) σe
  have hσL : ∀ a, σL (algebraMap A L a) = algebraMap A L (σ a) := fun a =>
    IsFractionRing.ringEquivOfRingEquiv_algebraMap (K := L) (L := L) σe a
  rw [isIntegrallyClosed_iff (FractionRing B)]
  intro x hx
  let f : FractionRing B →ₐ[B] L := IsFractionRing.liftAlgHom (g := Algebra.ofId B L) hinj
  have hfb : ∀ b, f (algebraMap B (FractionRing B) b) = algebraMap A L (ι b) := fun b => by
    rw [AlgHom.commutes]
    exact IsScalarTower.algebraMap_apply B A L b
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.1 ((hx.map f).tower_top (A := A))
  have hfix' : σL.toRingHom.comp f.toRingHom = f.toRingHom := by
    refine IsLocalization.ringHom_ext (nonZeroDivisors B) (RingHom.ext fun b => ?_)
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe]
    rw [hfb, hσL, (hfix _).2 ⟨b, rfl⟩]
  have hσa : σ a = a := by
    apply IsFractionRing.injective A L
    rw [← hσL, ha]
    exact congrArg (fun g : FractionRing B →+* L => g x) hfix'
  obtain ⟨b, rfl⟩ := (hfix a).1 hσa
  refine ⟨b, f.toRingHom.injective ?_⟩
  change f _ = f x
  rw [hfb, ← ha]

/-- `A_n = ℤ[T]/Φ_n(T)` is the ring of integers of the `n`-th cyclotomic field. -/
noncomputable def An_equiv_ringOfIntegers (n : ℕ) [NeZero n] :
    An n ≃ₐ[ℤ] 𝓞 (CyclotomicField n ℚ) := by
  haveI : NeZero ((n : ℕ) : ℚ) := ⟨by exact_mod_cast NeZero.ne n⟩
  haveI : IsCyclotomicExtension {n} ℚ (CyclotomicField n ℚ) :=
    CyclotomicField.isCyclotomicExtension n ℚ
  have hζ := IsCyclotomicExtension.zeta_spec n ℚ (CyclotomicField n ℚ)
  have hm : minpoly ℤ hζ.integralPowerBasis.gen = cyclotomic n ℤ := by
    rw [hζ.integralPowerBasis_gen, ← RingOfIntegers.minpoly_coe, hζ.coe_toInteger]
    exact (cyclotomic_eq_minpoly hζ (NeZero.pos n)).symm
  exact AdjoinRoot.equiv' (cyclotomic n ℤ) hζ.integralPowerBasis
    (by rw [hm, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self])
    (by rw [← hm]; exact minpoly.aeval _ _)

theorem An_isIntegrallyClosed (n : ℕ) [NeZero n] : IsIntegrallyClosed (An n) :=
  IsIntegrallyClosed.of_equiv (An_equiv_ringOfIntegers n).symm.toRingEquiv

theorem An_isDomain {n : ℕ} (hn : 0 < n) : IsDomain (An n) :=
  (toC_injective hn).isDomain (toC hn)

/-- **Pages 125–127.** For `n ≥ 3`, `A_n = ℤ[T]/Φ_n(T)` and `B_n = ℤ[U]/Ψ_n(U)` are normal
(integrally closed domains); in particular for `n = p` and `n = p^r` (`p^r ≠ 2`). -/
@[montpellier "78, 125"]
theorem page125 {n : ℕ} (hn : 3 ≤ n) :
    (IsDomain (An n) ∧ IsIntegrallyClosed (An n)) ∧
      (IsDomain (Bn n) ∧ IsIntegrallyClosed (Bn n)) := by
  have : NeZero n := ⟨by omega⟩
  have hdA := An_isDomain (n := n) (by omega)
  have hA := An_isIntegrallyClosed n
  refine ⟨⟨hdA, hA⟩, (iota_injective hn).isDomain (iota n), ?_⟩
  exact isIntegrallyClosed_of_fixed (iota n) (iota_injective hn) (sigmaA (by omega))
    (sigmaA_sigmaA (by omega)) fun a => page128_fixed hn a

end Grothendieck.Folder78Normality
