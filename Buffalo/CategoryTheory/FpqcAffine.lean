/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Pi
import Grothendieck.Attr

/-!
# Buffalo, topos theory: the faithfully flat families of algebras

A family `(B i)` of algebras over a commutative ring `A` is *faithfully flat covering* if, for some
finite set `s` of indices, `A → ∏_{i ∈ s} B i` is faithfully flat.

## Main results

* `isFpqcCover_iff`: the condition in terms of the `B i`: they are flat for `i ∈ s`, and an
  `A`-module whose tensor products with the `B i`, `i ∈ s`, vanish is zero;
* `IsFpqcCover.of_bijective`, `IsFpqcCover.baseChange`, `IsFpqcCover.trans`: the axioms of a
  topology (isomorphisms, base change, composition).

## References

* Alexander Grothendieck, *Topos theory*, course at SUNY Buffalo, 1973.
-/

@[expose] public section

universe u

open TensorProduct

namespace Buffalo.Topos.Fpqc

variable (A : Type u) [CommRing A]

/-- A finite subfamily of `(B i)` gives a faithfully flat algebra `∏ B i`. -/
def IsFpqcCover {ι : Type u} (B : ι → Type u) [∀ i, CommRing (B i)] [∀ i, Algebra A (B i)] : Prop :=
  ∃ s : Finset ι, Module.FaithfullyFlat A (∀ i : s, B i)

variable {A}

lemma faithfullyFlat_pi_iff {κ : Type u} [Finite κ] (B : κ → Type u) [∀ i, CommRing (B i)]
    [∀ i, Algebra A (B i)] : Module.FaithfullyFlat A (∀ i, B i) ↔
      (∀ i, Module.Flat A (B i)) ∧ ∀ (N : Type u) [AddCommGroup N] [Module A N],
        (∀ i, Subsingleton (N ⊗[A] B i)) → Subsingleton N := by
  classical
  have := Fintype.ofFinite κ
  rw [Module.FaithfullyFlat.iff_flat_and_rTensor_reflects_triviality]
  have e (N : Type u) [AddCommGroup N] [Module A N] :
      Subsingleton (N ⊗[A] ∀ i, B i) ↔ ∀ i, Subsingleton (N ⊗[A] B i) := by
    rw [(TensorProduct.piRight A A N B).toEquiv.subsingleton_congr]
    refine ⟨fun h i => ?_, fun h => inferInstance⟩
    exact (Function.surjective_eval (β := fun i => N ⊗[A] B i) i).subsingleton
  have hf : Module.Flat A (∀ i, B i) ↔ ∀ i, Module.Flat A (B i) := by
    rw [← Module.Flat.directSum_iff]
    exact Module.Flat.equiv_iff (DirectSum.linearEquivFunOnFintype A κ B).symm
  rw [hf]
  exact and_congr_right fun _ => forall_congr' fun N => forall_congr' fun _ =>
    forall_congr' fun _ => by rw [e N]

/-- The condition in terms of the algebras `B i`. -/
theorem isFpqcCover_iff {ι : Type u} (B : ι → Type u) [∀ i, CommRing (B i)]
    [∀ i, Algebra A (B i)] : IsFpqcCover A B ↔ ∃ s : Finset ι,
      (∀ i ∈ s, Module.Flat A (B i)) ∧ ∀ (N : Type u) [AddCommGroup N] [Module A N],
        (∀ i ∈ s, Subsingleton (N ⊗[A] B i)) → Subsingleton N := by
  refine exists_congr fun s => ?_
  rw [faithfullyFlat_pi_iff (κ := s) fun i => B i]
  simp only [Subtype.forall]

/-- PqCQM3Pcl6Q-15774 (4:22:54) [ex], first axiom: an isomorphism is a covering family. -/
@[buffalo "PqCQM3Pcl6Q-15774"]
theorem IsFpqcCover.of_bijective (B : Type u) [CommRing B] [Algebra A B]
    (h : Function.Bijective (algebraMap A B)) : IsFpqcCover A fun _ : PUnit.{u + 1} => B := by
  have := Module.FaithfullyFlat.of_linearEquiv (R := A) (M := A) (N := B)
    (LinearEquiv.ofBijective (Algebra.linearMap A B) h).symm
  refine (isFpqcCover_iff _).2 ⟨{PUnit.unit}, fun _ _ => inferInstance, fun N _ _ hN => ?_⟩
  have := hN PUnit.unit (Finset.mem_singleton_self _)
  exact Module.FaithfullyFlat.rTensor_reflects_triviality A B N

/-- PqCQM3Pcl6Q-15774 (4:22:54) [ex], second axiom: the covering families are stable under base
change. -/
@[buffalo "PqCQM3Pcl6Q-15774"]
theorem IsFpqcCover.baseChange {ι : Type u} {B : ι → Type u} [∀ i, CommRing (B i)]
    [∀ i, Algebra A (B i)] (h : IsFpqcCover A B) (A' : Type u) [CommRing A'] [Algebra A A'] :
    IsFpqcCover A' fun i => A' ⊗[A] B i := by
  obtain ⟨s, hs, hs'⟩ := (isFpqcCover_iff _).1 h
  refine (isFpqcCover_iff _).2 ⟨s, fun i hi => have := hs i hi; inferInstance,
    fun N _ _ hN => ?_⟩
  let _ : Module A N := Module.compHom N (algebraMap A A')
  have : IsScalarTower A A' N := IsScalarTower.of_algebraMap_smul fun r ↦ congrFun rfl
  exact hs' N fun i hi => have := hN i hi
    (AlgebraTensorModule.cancelBaseChange A A' A' N (B i)).symm.subsingleton

/-- PqCQM3Pcl6Q-15774 (4:22:54) [ex], third axiom: the covering families are stable under
composition. -/
@[buffalo "PqCQM3Pcl6Q-15774"]
theorem IsFpqcCover.trans {ι : Type u} {B : ι → Type u} [∀ i, CommRing (B i)]
    [∀ i, Algebra A (B i)] (h : IsFpqcCover A B) {κ : ι → Type u} (D : ∀ i, κ i → Type u)
    [∀ i k, CommRing (D i k)] [∀ i k, Algebra (B i) (D i k)] [∀ i k, Algebra A (D i k)]
    [∀ i k, IsScalarTower A (B i) (D i k)] (hD : ∀ i, IsFpqcCover (B i) (D i)) :
    IsFpqcCover A fun j : Σ i, κ i => D j.1 j.2 := by
  classical
  obtain ⟨s, hs, hs'⟩ := (isFpqcCover_iff _).1 h
  choose t ht ht' using fun i => (isFpqcCover_iff _).1 (hD i)
  refine (isFpqcCover_iff _).2 ⟨s.sigma t, fun j hj => ?_, fun N _ _ hN => ?_⟩
  · obtain ⟨h1, h2⟩ := Finset.mem_sigma.1 hj
    have := hs _ h1
    have := ht _ _ h2
    exact Module.Flat.trans A (B j.1) (D j.1 j.2)
  · refine hs' N fun i hi => ?_
    have h1 : Subsingleton (B i ⊗[A] N) := ht' i _ fun k hk => by
      have := hN ⟨i, k⟩ (Finset.mem_sigma.2 ⟨hi, hk⟩)
      have h2 : Subsingleton (D i k ⊗[A] N) := (TensorProduct.comm A _ _).subsingleton
      have h3 : Subsingleton (D i k ⊗[B i] (B i ⊗[A] N)) :=
        (AlgebraTensorModule.cancelBaseChange A (B i) (B i) (D i k) N).subsingleton
      exact (TensorProduct.comm (B i) _ _).subsingleton
    exact (TensorProduct.comm A _ _).subsingleton

end Buffalo.Topos.Fpqc
