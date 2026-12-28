/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.RingTheory.Finiteness.Descent
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import Mathlib.RingTheory.RootsOfUnity.Basic
import Grothendieck.Attr

/-!
# Buffalo, algebraic geometry, parts 08 and 09: integral algebras, the power map of `𝔾_m`

## Main results

* `Buffalo.AG.Part08.prop_14946_integral`: if `A → A'` is faithfully flat, an `A`-algebra `B` is
  integral over `A` if and only if `A' ⊗ B` is integral over `A'`.
* `Buffalo.AG.Part09.cex_21857_flat`: the morphism `λ ↦ λ ^ n` of `𝔾_m = Spec R[T, T⁻¹]` to itself
  is faithfully flat (free with basis `1, T, …, T ^ (n - 1)`), and affine, hence quasi-compact.
* `Buffalo.AG.Part09.cex_21857_relation`: two units have the same `n`-th power if and only if they
  differ by a unique `n`-th root of unity: the equivalence relation defined by `λ ↦ λ ^ n` is that
  of the action of `μ_n`.

## References

* the Buffalo lectures on algebraic geometry (1973)
-/

@[expose] public section

open scoped TensorProduct

namespace Buffalo.AG.Part08

/-- vuys5SNs2eQ-14946 (4:09:06) [prop] (integral case) If `A → A'` is faithfully flat, an
`A`-algebra `B` is integral over `A` if and only if `A' ⊗_A B` is integral over `A'`. -/
@[buffalo "vuys5SNs2eQ-14946"]
theorem prop_14946_integral (A A' B : Type*) [CommRing A] [CommRing A'] [CommRing B] [Algebra A A']
    [Algebra A B] [Module.FaithfullyFlat A A'] :
    Algebra.IsIntegral A' (A' ⊗[A] B) ↔ Algebra.IsIntegral A B := by
  refine ⟨fun h => ⟨fun b => ?_⟩, fun _ => inferInstance⟩
  let C := Algebra.adjoin A {b}
  let c : C := ⟨b, Algebra.self_mem_adjoin_singleton A b⟩
  have hinj : Function.Injective (Algebra.TensorProduct.map (AlgHom.id A' A') C.val) :=
    Module.Flat.lTensor_preserves_injective_linearMap (M := A') C.val.toLinearMap
      Subtype.val_injective
  have hc : IsIntegral A' ((1 : A') ⊗ₜ[A] c) := by
    rw [← isIntegral_algHom_iff _ hinj]
    exact h.isIntegral _
  have htop : Algebra.adjoin A {c} = ⊤ := by
    apply Subalgebra.map_injective (f := C.val) Subtype.val_injective
    rw [AlgHom.map_adjoin_singleton, Algebra.map_top, Subalgebra.range_val]
    rfl
  have htop' := Algebra.TensorProduct.adjoin_one_tmul_image_eq_top (A := A') _ htop
  rw [Set.image_singleton] at htop'
  have hfin : Module.Finite A' (A' ⊗[A] C) := by
    refine ⟨?_⟩
    rw [← Algebra.top_toSubmodule, ← htop']
    exact hc.fg_adjoin_singleton
  have : Module.Finite A C := .of_finite_tensorProduct_of_faithfullyFlat A'
  exact (isIntegral_algHom_iff C.val Subtype.val_injective).2 (IsIntegral.of_finite A c)

end Buffalo.AG.Part08

namespace Buffalo.AG.Part09

open LaurentPolynomial AddMonoidAlgebra

/-- The homomorphism `T ↦ T ^ n` of `R[T, T⁻¹]`, which defines the morphism `λ ↦ λ ^ n` of `𝔾_m`. -/
noncomputable def powerMap (R : Type*) [CommRing R] (n : ℕ) : R[T;T⁻¹] →+* R[T;T⁻¹] :=
  AddMonoidAlgebra.mapDomainRingHom R (AddMonoidHom.mulLeft (n : ℤ))

theorem powerMap_single (R : Type*) [CommRing R] (n : ℕ) (m : ℤ) (r : R) :
    powerMap R n (single m r) = single (n * m) r :=
  mapDomain_single

/-- The coefficients of `a(T ^ n) T ^ j`. -/
theorem coeff_powerMap_mul_single (R : Type*) [CommRing R] (n : ℕ) (a : R[T;T⁻¹]) (i j : Fin n)
    (q : ℤ) : (powerMap R n a * single ((j : ℕ) : ℤ) 1).coeff (n * q + (i : ℕ)) =
      if i = j then a.coeff q else 0 := by
  have hn : (n : ℤ) ≠ 0 := by
    have := i.pos
    omega
  have hf : Function.Injective (AddMonoidHom.mulLeft (n : ℤ)) := mul_right_injective₀ hn
  rw [coeff_mul_single_eq_coeff_mul (m₂ := n * q + (i : ℕ) - (j : ℕ))
    (H := fun m' _ => (eq_sub_iff_add_eq).symm), mul_one]
  change Finsupp.mapDomain (AddMonoidHom.mulLeft (n : ℤ)) a.coeff _ = _
  split_ifs with hij
  · rw [hij, add_sub_cancel_right]
    exact Finsupp.mapDomain_apply_of_injective hf _ q
  · refine Finsupp.mapDomain_of_notMem_range _ _ ?_
    rintro ⟨r, hr⟩
    have hr : (n : ℤ) * r = n * q + (i : ℕ) - (j : ℕ) := hr
    have h₁ : ((i : ℕ) : ℤ) = ((j : ℕ) : ℤ) := by
      have e : ((i : ℕ) : ℤ) + n * (q - r) = (j : ℕ) := by linarith
      have hi : ((i : ℕ) : ℤ) % n = i := Int.emod_eq_of_lt (by omega) (by omega)
      have hj : ((j : ℕ) : ℤ) % n = j := Int.emod_eq_of_lt (by omega) (by omega)
      rw [← hi, ← hj, ← e, Int.add_mul_emod_self_left]
    exact hij (Fin.ext (by exact_mod_cast h₁))

/-- A ring homomorphism `φ : A → B` for which `B` has a finite non empty basis over `A` is finite
and faithfully flat. -/
theorem finite_faithfullyFlat_of_basis {A B ι : Type*} [CommRing A] [CommRing B] [Fintype ι]
    [Nonempty ι] (φ : A →+* B) (v : ι → B)
    (hli : ∀ a : ι → A, ∑ i, φ (a i) * v i = 0 → ∀ i, a i = 0)
    (hsp : ∀ b : B, ∃ a : ι → A, ∑ i, φ (a i) * v i = b) : φ.Finite ∧ φ.FaithfullyFlat := by
  algebraize [φ]
  have hsmul (a : ι → A) : ∑ i, a i • v i = ∑ i, φ (a i) * v i :=
    Finset.sum_congr rfl fun i _ => Algebra.smul_def _ _
  let b : Module.Basis ι A B := Module.Basis.mk
    (Fintype.linearIndependent_iff.2 fun a ha => hli a ((hsmul a).symm.trans ha))
    (fun x _ => by
      obtain ⟨a, ha⟩ := hsp x
      rw [← ha, ← hsmul]
      exact Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
  have hfree : Module.Free A B := .of_basis b
  have hfin : Module.Finite A B := .of_basis b
  have hff : Module.FaithfullyFlat A B := by
    rcases subsingleton_or_nontrivial A with h | h
    · have : Subsingleton B := Module.subsingleton A B
      exact ⟨fun m hm => (hm.ne_top (Subsingleton.elim _ _)).elim⟩
    · have : Nontrivial B := b.repr.toEquiv.nontrivial
      infer_instance
  exact ⟨hfin, hff⟩

/-- 3ULFIl_2Wis-21857 (6:04:17) [cex] (faithful flatness) For `n ≥ 1` the morphism `λ ↦ λ ^ n` of
`𝔾_m = Spec R[T, T⁻¹]` to itself is finite, free (with basis `1, T, …, T ^ (n - 1)`) and faithfully
flat. -/
@[buffalo "3ULFIl_2Wis-21857"]
theorem cex_21857_flat (R : Type*) [CommRing R] [Nontrivial R] (n : ℕ) (hn : 0 < n) :
    (powerMap R n).Finite ∧ (powerMap R n).FaithfullyFlat := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let v (j : Fin n) : R[T;T⁻¹] := single ((j : ℕ) : ℤ) 1
  refine finite_faithfullyFlat_of_basis (powerMap R n) v ?_ ?_
  · intro a ha i
    ext q
    have h := congrArg (fun x : R[T;T⁻¹] => x.coeff (n * q + (i : ℕ))) ha
    simp only [v, coeff_sum, Finsupp.finsetSum_apply, coeff_powerMap_mul_single,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true] at h
    exact h
  · intro x
    induction x using AddMonoidAlgebra.induction_linear with
    | zero => exact ⟨0, by simp⟩
    | add x y hx hy =>
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hy
      exact ⟨a + b, by simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]⟩
    | single m r =>
      have hn' : (n : ℤ) ≠ 0 := by omega
      have h0 := Int.emod_nonneg m hn'
      have h1 := Int.emod_lt_of_pos m (by omega : (0 : ℤ) < n)
      refine ⟨Pi.single ⟨(m % n).toNat, by omega⟩ (single (m / n) r), ?_⟩
      rw [Finset.sum_eq_single ⟨(m % n).toNat, by omega⟩, Pi.single_eq_same, powerMap_single]
      · change single _ _ * single _ _ = _
        rw [single_mul_single, mul_one, Int.toNat_of_nonneg h0, Int.mul_ediv_add_emod]
      · intro j _ hj
        rw [Pi.single_eq_of_ne hj, map_zero, zero_mul]
      · exact fun h => absurd (Finset.mem_univ _) h

/-- 3ULFIl_2Wis-21857 (6:04:17) [cex] (the relation) For every commutative ring `R`, the pairs of
units of `R` with the same `n`-th power are the pairs `(a, a ζ)` with `ζ` an `n`-th root of unity:
the equivalence relation on `𝔾_m` defined by `λ ↦ λ ^ n` is that of the action of `μ_n`. -/
@[buffalo "3ULFIl_2Wis-21857"]
def cex_21857_relation (R : Type*) [CommRing R] (n : ℕ) :
    Rˣ × rootsOfUnity n R ≃ {x : Rˣ × Rˣ // x.1 ^ n = x.2 ^ n} where
  toFun x := ⟨(x.1, x.1 * x.2.val), by
    rw [mul_pow, (mem_rootsOfUnity n _).1 x.2.property, mul_one]⟩
  invFun x := (x.val.1, ⟨x.val.1⁻¹ * x.val.2, by
    rw [mem_rootsOfUnity, mul_pow, ← x.property, inv_pow, inv_mul_cancel]⟩)
  left_inv x := Prod.ext rfl (Subtype.ext (inv_mul_cancel_left _ _))
  right_inv x := Subtype.ext (Prod.ext rfl (mul_inv_cancel_left _ _))

end Buffalo.AG.Part09
