/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.AlgebraicGeometry.AGPart05b
public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.NumberTheory.Padics.ProperSpace
public import Mathlib.Topology.Algebra.Module.Cardinality
public import Mathlib.SetTheory.Cardinal.Subfield
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.RingTheory.Localization.AtPrime.Basic
import Grothendieck.Attr

/-!
# Buffalo, algebraic geometry, part 05: the tensor square of a completion

For `A = ℤ_(p)`, the ring `Â ⊗_A Â` is not noetherian.

## References

* the Buffalo lectures on algebraic geometry (1973), 14 June 1973, video `Oqhr-Gt66es`, 0:42:05
  (`docs/buffalo-ag/index.tex`)
-/

@[expose] public section

open TensorProduct IsLocalRing

namespace Buffalo.AG.Part05

noncomputable section

/-- If `x ⊗ 1 = 1 ⊗ x` in `E ⊗_F E` for a subfield `F` of `E`, then `x ∈ F`. -/
theorem mem_of_tmul_one_eq {E : Type*} [Field E] (F : Subfield E) (x : E)
    (h : x ⊗ₜ[F] (1 : E) = (1 : E) ⊗ₜ[F] x) : x ∈ F := by
  by_contra hx
  have h1 : x ∉ Submodule.span F {(1 : E)} := by
    rw [Submodule.mem_span_singleton]
    rintro ⟨a, ha⟩
    apply hx
    rw [← ha, Subfield.smul_def, smul_eq_mul, mul_one]
    exact a.property
  obtain ⟨l, hl, hl1⟩ := Submodule.exists_le_ker_of_notMem h1
  have h2 : l 1 = 0 := hl1 (Submodule.mem_span_singleton_self 1)
  have h3 := congrArg (fun z => TensorProduct.lid F E (l.rTensor E z)) h
  simp only [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, h2, zero_smul] at h3
  exact (smul_ne_zero hl one_ne_zero) h3

/-- If `A` is a countable ring and `B` an `A`-algebra such that `B ⊗_A B` is noetherian, every
homomorphism of `A`-algebras from `B` to a field has a countable image. -/
theorem countable_range_of_isNoetherianRing {A B E : Type*} [CommRing A] [CommRing B] [Field E]
    [Algebra A B] [Algebra A E] [Countable A] [IsNoetherianRing (B ⊗[A] B)] (g : B →ₐ[A] E) :
    (Set.range g).Countable := by
  let s : Set (B ⊗[A] B) := Set.range fun b : B => b ⊗ₜ[A] (1 : B) - (1 : B) ⊗ₜ[A] b
  obtain ⟨t, hts, ht⟩ := (Submodule.fg_span_iff_fg_span_finset_subset s).1
    (IsNoetherian.noetherian (Submodule.span (B ⊗[A] B) s))
  have hex : ∀ z : t, ∃ b : B, b ⊗ₜ[A] (1 : B) - (1 : B) ⊗ₜ[A] b = z.val :=
    fun z => hts z.property
  choose β hβ using hex
  let c : Set E := Set.range (algebraMap A E) ∪ Set.range fun z : t => g (β z)
  let F := Subfield.closure c
  have hc : c.Countable := (Set.countable_range _).union (Set.countable_range _)
  have hF : (F : Set E).Countable := by
    refine Cardinal.mk_le_aleph0_iff.1 ((Subfield.cardinalMk_closure_le_max c).trans ?_)
    exact max_le (Cardinal.mk_le_aleph0_iff.2 hc) le_rfl
  refine hF.mono ?_
  let : Algebra A F := ((algebraMap A E).codRestrict F
    fun a => Subfield.subset_closure (Or.inl ⟨a, rfl⟩)).toAlgebra
  have : IsScalarTower A F E := .of_algebraMap_eq fun _ => rfl
  let ρ : B ⊗[A] B →ₐ[A] E ⊗[F] E :=
    (Algebra.TensorProduct.mapOfCompatibleSMul F A A E E).comp (Algebra.TensorProduct.map g g)
  have hρ : ∀ b, ρ (b ⊗ₜ[A] (1 : B) - (1 : B) ⊗ₜ[A] b) =
      g b ⊗ₜ[F] (1 : E) - (1 : E) ⊗ₜ[F] g b := fun b => by
    rw [map_sub]
    change g b ⊗ₜ[F] g 1 - g 1 ⊗ₜ[F] g b = _
    rw [map_one]
  have h0 : Submodule.span (B ⊗[A] B) s ≤ RingHom.ker ρ.toRingHom := by
    rw [ht, Submodule.span_le]
    intro z hz
    change ρ z = 0
    refine (congrArg ρ (hβ ⟨z, hz⟩).symm).trans ((hρ _).trans (sub_eq_zero.2 ?_))
    let y : F := ⟨g (β ⟨z, hz⟩), Subfield.subset_closure (Or.inr ⟨_, rfl⟩)⟩
    have h1 : g (β ⟨z, hz⟩) = y • (1 : E) := by
      rw [Subfield.smul_def, smul_eq_mul, mul_one]
    rw [h1]
    exact TensorProduct.smul_tmul _ _ _
  rintro _ ⟨b, rfl⟩
  refine mem_of_tmul_one_eq F _ (sub_eq_zero.1 ?_)
  rw [← hρ]
  exact h0 (Submodule.subset_span ⟨b, rfl⟩)

variable (p : ℕ) [hp : Fact p.Prime]

/-- The prime ideal `pℤ`. -/
abbrev pIdeal : Ideal ℤ := Ideal.span {(p : ℤ)}

instance : (pIdeal p).IsPrime :=
  (Ideal.span_singleton_prime (Int.natCast_ne_zero.2 hp.out.ne_zero)).2
    (Nat.prime_iff_prime_int.1 hp.out)

/-- The local ring `ℤ_(p)`. -/
abbrev Zloc : Type := Localization.AtPrime (pIdeal p)

instance : Countable (Zloc p) := by
  have h : Function.Surjective fun x : ℤ × (pIdeal p).primeCompl =>
      IsLocalization.mk' (Zloc p) x.1 x.2 := fun z => by
    obtain ⟨a, s, h⟩ := IsLocalization.exists_mk'_eq (pIdeal p).primeCompl z
    exact ⟨(a, s), h⟩
  exact h.countable

/-- The inclusion `ℤ_(p) → ℤ_p`. -/
def locToPadic : Zloc p →+* ℤ_[p] :=
  IsLocalization.lift (M := (pIdeal p).primeCompl) (g := Int.castRingHom ℤ_[p]) fun s => by
    have h1 : ¬ (p : ℤ) ∣ s.val := fun h => s.property (Ideal.mem_span_singleton.2 h)
    rw [PadicInt.isUnit_iff]
    refine le_antisymm (PadicInt.norm_le_one _) (not_lt.1 fun h => h1 ?_)
    exact (PadicInt.norm_int_lt_one_iff_dvd _).1 h

theorem locToPadic_mem_span {n : ℕ} {a : Zloc p} (ha : a ∈ maximalIdeal (Zloc p) ^ n) :
    locToPadic p a ∈ Ideal.span {(p : ℤ_[p]) ^ n} := by
  have h1 : (maximalIdeal (Zloc p)).map (locToPadic p) ≤ Ideal.span {(p : ℤ_[p])} := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_map, Ideal.map_span,
      Set.image_singleton, Ideal.span_singleton_le_iff_mem]
    have h2 : (locToPadic p).comp (algebraMap ℤ (Zloc p)) = Int.castRingHom ℤ_[p] :=
      Subsingleton.elim _ _
    rw [h2]
    exact Ideal.mem_span_singleton.2 (by simp)
  rw [← Ideal.span_singleton_pow]
  refine Ideal.pow_right_mono h1 n ?_
  rw [← Ideal.map_pow]
  exact Ideal.mem_map_of_mem _ ha

/-- The completion of `ℤ_(p)`. -/
abbrev Zhat : Type := AdicCompletion (maximalIdeal (Zloc p)) (Zloc p)

theorem toZModPow_locToPadic {n : ℕ} {a : Zloc p} (ha : a ∈ maximalIdeal (Zloc p) ^ n) :
    PadicInt.toZModPow n (locToPadic p a) = 0 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZModPow]
  exact locToPadic_mem_span p ha

/-- The homomorphism from the completion of `ℤ_(p)` to `ℤ/p^n`. -/
def hatToZMod (n : ℕ) : Zhat p →+* ZMod (p ^ n) :=
  (Ideal.Quotient.lift (maximalIdeal (Zloc p) ^ n) ((PadicInt.toZModPow n).comp (locToPadic p))
    fun _ ha => toZModPow_locToPadic p ha).comp
      (AdicCompletion.evalₐ (maximalIdeal (Zloc p)) n).toRingHom

theorem hatToZMod_mk (n : ℕ) (a : AdicCompletion.AdicCauchySequence (maximalIdeal (Zloc p))
    (Zloc p)) : hatToZMod p n (AdicCompletion.mk _ _ a) =
      PadicInt.toZModPow n (locToPadic p (a.val n)) :=
  congrArg (Ideal.Quotient.lift (maximalIdeal (Zloc p) ^ n)
    ((PadicInt.toZModPow n).comp (locToPadic p)) fun _ ha => toZModPow_locToPadic p ha)
      (AdicCompletion.evalₐ_mk _ n a)

theorem hatToZMod_compat (k₁ k₂ : ℕ) (hk : k₁ ≤ k₂) :
    (ZMod.castHom (pow_dvd_pow p hk) (ZMod (p ^ k₁))).comp (hatToZMod p k₂) = hatToZMod p k₁ := by
  refine RingHom.ext fun b => ?_
  obtain ⟨a, rfl⟩ := AdicCompletion.mk_surjective _ _ b
  rw [RingHom.comp_apply, hatToZMod_mk, hatToZMod_mk]
  refine (RingHom.congr_fun (PadicInt.zmod_cast_comp_toZModPow k₁ k₂ hk) _).trans ?_
  rw [← sub_eq_zero, ← map_sub, ← map_sub]
  refine toZModPow_locToPadic p ?_
  have h := SModEq.sub_mem.1 (a.property hk).symm
  rwa [smul_eq_mul, Ideal.mul_top] at h

/-- The homomorphism from the completion of `ℤ_(p)` to `ℤ_p`. -/
def hatToPadic : Zhat p →+* ℤ_[p] := PadicInt.lift (hatToZMod_compat p)

theorem toZModPow_hatToPadic (n : ℕ) (b : Zhat p) :
    PadicInt.toZModPow n (hatToPadic p b) = hatToZMod p n b :=
  RingHom.congr_fun (PadicInt.lift_spec (hatToZMod_compat p) n) b

theorem hatToPadic_algebraMap (a : Zloc p) :
    hatToPadic p (algebraMap (Zloc p) (Zhat p) a) = locToPadic p a := by
  refine PadicInt.ext_of_toZModPow.1 fun n => (toZModPow_hatToPadic p n _).trans ?_
  exact congrArg (Ideal.Quotient.lift (maximalIdeal (Zloc p) ^ n)
    ((PadicInt.toZModPow n).comp (locToPadic p)) fun _ ha => toZModPow_locToPadic p ha)
      (AdicCompletion.evalₐ_of _ n a)

theorem hatToPadic_surjective : Function.Surjective (hatToPadic p) := by
  intro x
  let a : AdicCompletion.AdicCauchySequence (maximalIdeal (Zloc p)) (Zloc p) :=
    AdicCompletion.AdicCauchySequence.mk _ _ (fun n => (x.appr n : Zloc p)) fun n => by
      refine SModEq.symm (SModEq.sub_mem.2 ?_)
      rw [smul_eq_mul, Ideal.mul_top, ← Nat.cast_sub (x.appr_mono n.le_succ)]
      obtain ⟨c, hc⟩ := x.dvd_appr_sub_appr n (n + 1) n.le_succ
      rw [hc, Nat.cast_mul, Nat.cast_pow]
      refine Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow ?_ n)
      rw [← Localization.AtPrime.map_eq_maximalIdeal]
      have h1 := Ideal.mem_map_of_mem (algebraMap ℤ (Zloc p))
        (Ideal.mem_span_singleton_self (p : ℤ))
      rwa [map_natCast] at h1
  refine ⟨AdicCompletion.mk _ _ a, PadicInt.ext_of_toZModPow.1 fun n => ?_⟩
  rw [toZModPow_hatToPadic, hatToZMod_mk]
  change PadicInt.toZModPow n (locToPadic p (x.appr n : Zloc p)) = _
  rw [map_natCast, eq_comm, ← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZModPow]
  exact PadicInt.appr_spec n x

/-- Oqhr-Gt66es-2525 (0:42:05) [prop] (`Â ⊗_A Â` is not noetherian in general) For the noetherian
local ring `A = ℤ_(p)` and its completion `Â`, the ring `Â ⊗_A Â` is not noetherian. (If it were,
the image of `Â` in `ℚ_p` would be countable, but it is `ℤ_p`.) -/
@[buffalo "Oqhr-Gt66es-2525"]
theorem prop_2525_not_noetherian :
    IsNoetherianRing (Zloc p) ∧ IsLocalRing (Zloc p) ∧
      ¬ IsNoetherianRing (Zhat p ⊗[Zloc p] Zhat p) := by
  refine ⟨IsLocalization.isNoetherianRing (pIdeal p).primeCompl _ inferInstance, inferInstance,
    fun hN => ?_⟩
  let : Algebra (Zloc p) ℚ_[p] := (PadicInt.Coe.ringHom.comp (locToPadic p)).toAlgebra
  let g : Zhat p →ₐ[Zloc p] ℚ_[p] :=
    { PadicInt.Coe.ringHom.comp (hatToPadic p) with
      commutes' := fun a => congrArg PadicInt.Coe.ringHom (hatToPadic_algebraMap p a) }
  have h1 := countable_range_of_isNoetherianRing g
  have h2 : (Set.range (algebraMap ℤ_[p] ℚ_[p])).Countable := by
    refine h1.mono ?_
    rintro _ ⟨x, rfl⟩
    obtain ⟨b, rfl⟩ := hatToPadic_surjective p x
    exact ⟨b, rfl⟩
  have h4 : Function.Surjective fun x : Set.range (algebraMap ℤ_[p] ℚ_[p]) ×
      Set.range (algebraMap ℤ_[p] ℚ_[p]) => x.1.val / x.2.val := fun z => by
    obtain ⟨a, b, -, h⟩ := IsFractionRing.div_surjective (A := ℤ_[p]) z
    exact ⟨(⟨_, a, rfl⟩, ⟨_, b, rfl⟩), h⟩
  have : Countable (Set.range (algebraMap ℤ_[p] ℚ_[p])) := h2.to_subtype
  have h5 : Countable ℚ_[p] := h4.countable
  have h6 := continuum_le_cardinal_of_nontriviallyNormedField ℚ_[p]
  exact absurd (h6.trans (Cardinal.mk_le_aleph0_iff.2 h5)) (not_le.2 Cardinal.aleph0_lt_continuum)

end

end Buffalo.AG.Part05
