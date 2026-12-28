/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.AlgebraicGeometry.GroupesPart02zu
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
public import Mathlib.RingTheory.Ideal.Quotient.Nilpotent
import Grothendieck.Attr

/-!
# Buffalo, algebraic groups, Part 02 (s): radicial groups

Entry `3ULFIl_2Wis-18222` of `docs/buffalo-groupes/index.tex`, structure of radicial groups. The
triviality of radicial groups in characteristic `0` is in Part 02 (zv).

A radicial group `G` (its reduced subscheme is the neutral element) has a single point, so it is
affine (Mathlib), `G = Spec A`, and the augmentation ideal `ker ε` of `A` consists of nilpotent
elements: this is the hypothesis below, equivalent to the triviality of `G(k')` for `k'` reduced
(`radicial_iff`).

## Main results

* `radicial_limit`, `radicial_finite`: a radicial group is a filtered limit of finite radicial
  groups; it is finite if it is of finite type.
* `radicial_not_finite`: it is not finite in general.

## References

* the Buffalo lectures on algebraic groups (1973), video `3ULFIl_2Wis`
-/

@[expose] public section

namespace Buffalo.Groupes.Part02

open TensorProduct WithConv

universe u

variable {k : Type u} [Field k]

section Radicial

variable {A : Type u} [CommRing A] [HopfAlgebra k A]

/-- A nilpotent element is integral. -/
theorem isIntegral_of_isNilpotent {B : Type*} [CommRing B] [Algebra k B] {b : B}
    (hb : IsNilpotent b) : IsIntegral k b := by
  obtain ⟨n, hn⟩ := hb
  exact ⟨Polynomial.X ^ n, Polynomial.monic_X_pow n, by simp [hn]⟩

/-- `Spec A` is radicial iff the augmentation ideal of `A` is nil: two points of `G(k')` agree for
every reduced `k'` iff `G(k')` is trivial iff every `a` with `ε(a) = 0` is nilpotent. -/
theorem radicial_iff : (∀ (R : Type u) [CommRing R] [Algebra k R] [IsReduced R]
      (f : WithConv (A →ₐ[k] R)), f = 1) ↔
    ∀ a : A, Coalgebra.counit (R := k) a = 0 → IsNilpotent a := by
  constructor
  · intro h a ha
    have : IsReduced (A ⧸ nilradical A) :=
      (Ideal.isRadical_iff_quotient_reduced _).mp (Ideal.radical_isRadical _)
    have h1 := h (A ⧸ nilradical A) (toConv (Ideal.Quotient.mkₐ k (nilradical A)))
    have h2 : Ideal.Quotient.mk (nilradical A) a = algebraMap k _ (Coalgebra.counit (R := k) a) :=
      congrArg (fun f ↦ f.ofConv a) h1
    rw [ha, map_zero] at h2
    exact mem_nilradical.mp (Ideal.Quotient.eq_zero_iff_mem.mp h2)
  · intro h R _ _ _ f
    refine WithConv.ext (AlgHom.ext fun a ↦ ?_)
    have h1 : IsNilpotent (a - algebraMap k A (Coalgebra.counit (R := k) a)) :=
      h _ (by simp)
    have h2 := (h1.map f.ofConv).eq_zero
    rw [map_sub, AlgHom.commutes, sub_eq_zero] at h2
    exact h2

/-- 3ULFIl_2Wis-18222 (5:03:42) [prop] (corrected) **A radicial group is a filtered projective
limit of finite radicial groups**: every finite subset of `A` lies in a sub-Hopf algebra `B`,
finite dimensional over `k` and with nil augmentation ideal. A radicial group scheme has one point
and is affine by Mathlib (`IsAffine` of a scheme with at most one point). -/
@[buffalo "3ULFIl_2Wis-18222"]
theorem radicial_limit (h : ∀ a : A, Coalgebra.counit (R := k) a = 0 → IsNilpotent a)
    (F : Finset A) :
    ∃ B : Subalgebra k A, Module.Finite k B ∧ (F : Set A) ⊆ B ∧
      B.IsHopfSubalgebra ∧
      ∀ b : B, Coalgebra.counit (R := k) (b : A) = 0 → IsNilpotent b := by
  obtain ⟨B, hfg, hF, h1⟩ := exists_fg_hopfSubalgebra (k := k) F
  have h3 : ∀ b : B, Coalgebra.counit (R := k) (b : A) = 0 → IsNilpotent b := by
    intro b hb
    obtain ⟨n, hn⟩ := h b hb
    exact ⟨n, Subtype.ext hn⟩
  have : Algebra.FiniteType k B := B.fg_iff_finiteType.mp hfg
  have : Algebra.IsIntegral k B := ⟨fun b ↦ by
    have h4 : IsNilpotent (b - algebraMap k B (Coalgebra.counit (R := k) (b : A))) :=
      h3 _ (by simp)
    have h5 := (isIntegral_of_isNilpotent h4).add (isIntegral_algebraMap (R := k) (A := B)
      (x := Coalgebra.counit (R := k) (b : A)))
    rwa [sub_add_cancel] at h5⟩
  exact ⟨B, Algebra.IsIntegral.finite, hF, h1, h3⟩

/-- 3ULFIl_2Wis-18222 (5:03:42) [prop] (corrected) A radicial group of finite type is finite; the
hypothesis of finite type is necessary, see `radicial_not_finite`. -/
@[buffalo "3ULFIl_2Wis-18222"]
theorem radicial_finite [Algebra.FiniteType k A]
    (h : ∀ a : A, Coalgebra.counit (R := k) a = 0 → IsNilpotent a) : Module.Finite k A := by
  have : Algebra.IsIntegral k A := ⟨fun a ↦ by
    have h4 : IsNilpotent (a - algebraMap k A (Coalgebra.counit (R := k) a)) := h _ (by simp)
    have h5 := (isIntegral_of_isNilpotent h4).add (isIntegral_algebraMap (R := k) (A := A)
      (x := Coalgebra.counit (R := k) a))
    rwa [sub_add_cancel] at h5⟩
  exact Algebra.IsIntegral.finite

end Radicial

/-- 3ULFIl_2Wis-18222 (5:03:42) [cex] A radicial group is not finite in general: in characteristic
`p`, the group `D(M) = μ_p^ℕ`, `M` the direct sum of copies of `ℤ/p` indexed by `ℕ`, is radicial,
and its algebra `k[M]` is infinite dimensional. -/
@[buffalo "3ULFIl_2Wis-18222"]
theorem radicial_not_finite (p : ℕ) [Fact p.Prime] [CharP k p] :
    (∀ a : MonoidAlgebra k (Multiplicative (ℕ →₀ ZMod p)),
      Coalgebra.counit (R := k) a = 0 → IsNilpotent a) ∧
    ¬ Module.Finite k (MonoidAlgebra k (Multiplicative (ℕ →₀ ZMod p))) := by
  constructor
  · have : CharP (MonoidAlgebra k (Multiplicative (ℕ →₀ ZMod p))) p :=
      charP_of_injective_algebraMap (algebraMap k _).injective p
    have key : ∀ a : MonoidAlgebra k (Multiplicative (ℕ →₀ ZMod p)),
        a ^ p = algebraMap k _ (Coalgebra.counit (R := k) a ^ p) := by
      intro a
      induction a using MonoidAlgebra.induction_linear with
      | zero => simp [(Fact.out : p.Prime).ne_zero]
      | add x y hx hy => rw [add_pow_char, hx, hy, map_add, add_pow_char, map_add]
      | single m r =>
        have hm : m ^ p = 1 := by
          refine Multiplicative.toAdd.injective (Finsupp.ext fun i ↦ ?_)
          simp
        rw [MonoidAlgebra.single_pow, hm]
        simp
    intro a ha
    exact ⟨p, by rw [key, ha, zero_pow (Fact.out : p.Prime).ne_zero, map_zero]⟩
  · intro h
    have h1 : Finite (Multiplicative (ℕ →₀ ZMod p)) :=
      Module.Finite.finite_basis (MonoidAlgebra.basis (Multiplicative (ℕ →₀ ZMod p)) k)
    have h2 : Function.Injective fun n : ℕ ↦
        Multiplicative.ofAdd (Finsupp.single n (1 : ZMod p)) := by
      intro m n hmn
      exact Finsupp.single_left_injective one_ne_zero (Multiplicative.ofAdd.injective hmn)
    exact not_injective_infinite_finite _ h2

end Buffalo.Groupes.Part02
