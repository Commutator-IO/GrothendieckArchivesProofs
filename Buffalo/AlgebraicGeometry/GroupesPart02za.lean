/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import StacksFrontier.RingTheory.Jacobson.Examples
import Grothendieck.Attr

/-!
# Buffalo lectures, algebraic groups, part 2: monomorphic endomorphisms, the arithmetic case

This file prepares entry `_lTf_L0yvrU-24998` of `docs/buffalo-groupes/index.tex`, concluded in
`GroupesPart02zb`: a monomorphism of an affine scheme of finite presentation over a ring into itself
is an isomorphism. Here the ring is finitely generated over `ℤ`.

Let `φ : A → A` be an epimorphism of a finitely generated commutative ring. For every finite ring
`T`, the finite set `Hom(A, T)` is mapped injectively into itself by `φ`, hence bijectively. So `φ`
induces isomorphisms on the quotients by the powers of the maximal ideals. It is then faithfully
flat, and a faithfully flat epimorphism is an isomorphism.

## Main definitions

* `IsRingEpi φ`: `φ` is an epimorphism of commutative rings.

## Main results

* `flat_of_quotient_pow`: a flatness criterion on the infinitesimal neighbourhoods.
* `bijective_of_finite_points`: an epimorphism between finitely generated rings which is surjective
  on the points in the finite rings is an isomorphism.
* `bijective_of_isRingEpi_int`: an epimorphism of a finitely generated ring into itself is an
  isomorphism.

## References

* the Buffalo lectures on algebraic groups (1973), video `_lTf_L0yvrU`
-/

@[expose] public section

namespace Buffalo.Groupes.Part02

open TensorProduct

universe u

/-- A ring homomorphism is an epimorphism of commutative rings. -/
def IsRingEpi {A B : Type u} [CommRing A] [CommRing B] (φ : A →+* B) : Prop :=
  ∀ (T : Type u) [CommRing T] (u v : B →+* T), u.comp φ = v.comp φ → u = v

section Flat

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]

/-- **A flatness criterion.** Let `A → B` be a homomorphism of noetherian rings. Suppose that every
maximal ideal of `B` is above an ideal `m` of `A` such that `A / mⁿ → B / mⁿB` is bijective for
every `n`. Then `B` is flat over `A`. -/
theorem flat_of_quotient_pow [IsNoetherianRing A] [IsNoetherianRing B]
    (h : ∀ q : Ideal B, q.IsMaximal → ∃ m : Ideal A, m.map (algebraMap A B) ≤ q ∧
      (∀ n a, algebraMap A B a ∈ (m ^ n).map (algebraMap A B) → a ∈ m ^ n) ∧
      ∀ n b, ∃ a, b - algebraMap A B a ∈ (m ^ n).map (algebraMap A B)) :
    Module.Flat A B := by
  rw [Module.Flat.iff_lift_lsmul_comp_subtype_injective]
  intro I _
  let N := B ⊗[A] I
  let μ : B ⊗[A] I →ₗ[B] B := AlgebraTensorModule.lift
    ((LinearMap.toSpanSingleton B (I →ₗ[A] B) ((Algebra.linearMap A B).comp I.subtype)))
  have hμ : ∀ b (i : I), μ (b ⊗ₜ i) = b * algebraMap A B i := fun b i ↦ rfl
  have key : Function.Injective μ := by
    refine (injective_iff_map_eq_zero μ).2 fun x hx ↦ ?_
    -- otherwise the annihilator of `x` is contained in a maximal ideal
    by_contra hx0
    have h1 : LinearMap.ker (LinearMap.toSpanSingleton B N x) ≠ ⊤ := fun h1 ↦ hx0 <| by
      have h2 : (1 : B) ∈ LinearMap.ker (LinearMap.toSpanSingleton B N x) := h1 ▸ trivial
      rwa [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, one_smul] at h2
    obtain ⟨q, hq, hxq⟩ := Ideal.exists_le_maximal _ h1
    obtain ⟨m, hmq, hinj, hsurj⟩ := h q hq
    have h2 : ∀ n (z : N), ∃ i : I,
        z - 1 ⊗ₜ i ∈ ((m ^ n).map (algebraMap A B) • ⊤ : Submodule B N) := fun n z ↦ by
      induction z using TensorProduct.inductionOn with
      | tmul b i =>
        obtain ⟨a, ha⟩ := hsurj n b
        refine ⟨a • i, ?_⟩
        have h3 : b ⊗ₜ i - 1 ⊗ₜ (a • i) = (b - algebraMap A B a) • ((1 : B) ⊗ₜ[A] i) := by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, sub_tmul, ← TensorProduct.smul_tmul,
            Algebra.smul_def, mul_one]
        rw [h3]
        exact Submodule.smul_mem_smul ha trivial
      | add x y hx hy =>
        obtain ⟨i, hi⟩ := hx
        obtain ⟨j, hj⟩ := hy
        refine ⟨i + j, ?_⟩
        rw [tmul_add, add_sub_add_comm]
        exact add_mem hi hj
    have h4 : ∀ (K : Ideal B) (y : N), y ∈ (K • ⊤ : Submodule B N) → μ y ∈ K := fun K y hy ↦ by
      refine Submodule.smul_induction_on (p := fun y ↦ μ y ∈ K) hy (fun r hr n _ ↦ ?_)
        fun x y hx hy ↦ ?_
      · rw [map_smul]
        exact K.mul_mem_right _ hr
      · rw [map_add]
        exact add_mem hx hy
    obtain ⟨k, hk⟩ := m.exists_pow_inf_eq_pow_smul (M := A) I
    have h5 : ∀ n, x ∈ ((m.map (algebraMap A B)) ^ n • ⊤ : Submodule B N) := fun n ↦ by
      obtain ⟨i, hi⟩ := h2 (n + k) x
      have h6 : (i : A) ∈ m ^ (n + k) := by
        apply hinj
        have h7 := h4 _ _ hi
        rw [map_sub, hx, zero_sub, neg_mem_iff, hμ, one_mul] at h7
        exact h7
      have h8 : (i : A) ∈ (m ^ n • I : Submodule A A) := by
        have h9 : (i : A) ∈ (m ^ (n + k) • ⊤ ⊓ I : Submodule A A) :=
          ⟨by rwa [smul_eq_mul, Ideal.mul_top], i.property⟩
        rw [hk _ (Nat.le_add_left k n), Nat.add_sub_cancel] at h9
        exact Submodule.smul_mono le_rfl inf_le_right h9
      have h10 : i ∈ (m ^ n • ⊤ : Submodule A I) := Submodule.mem_smul_top_iff _ _ _ |>.2 h8
      have h11 : (1 : B) ⊗ₜ[A] i ∈ ((m ^ n).map (algebraMap A B) • ⊤ : Submodule B N) := by
        refine Submodule.smul_induction_on (p := fun i ↦ (1 : B) ⊗ₜ[A] i ∈
          ((m ^ n).map (algebraMap A B) • ⊤ : Submodule B N)) h10 (fun r hr j _ ↦ ?_)
          fun x y hx hy ↦ ?_
        · have h12 : (1 : B) ⊗ₜ[A] (r • j) = algebraMap A B r • ((1 : B) ⊗ₜ[A] j) := by
            rw [TensorProduct.tmul_smul, algebraMap_smul]
          rw [h12]
          exact Submodule.smul_mem_smul (Ideal.mem_map_of_mem _ hr) trivial
        · rw [tmul_add]
          exact add_mem hx hy
      have h13 : (m ^ (n + k)).map (algebraMap A B) ≤ (m ^ n).map (algebraMap A B) :=
        Ideal.map_mono (Ideal.pow_le_pow_right (Nat.le_add_right n k))
      rw [← Ideal.map_pow, ← sub_add_cancel x (1 ⊗ₜ i)]
      exact add_mem (Submodule.smul_mono_left h13 hi) h11
    obtain ⟨⟨r, hr⟩, hrx⟩ := (Ideal.mem_iInf_smul_pow_eq_bot_iff _ x).1
      ((Submodule.mem_iInf _).2 h5)
    refine hq.ne_top ((Ideal.eq_top_iff_one q).2 ?_)
    have h14 : 1 - r ∈ q := hxq <| by
      rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, sub_smul, one_smul]
      exact sub_eq_zero.2 hrx.symm
    rw [← sub_add_cancel 1 r]
    exact add_mem h14 (hmq hr)
  -- the multiplication `I ⊗ B → B` is `μ` up to the symmetry
  have h15 : ∀ z : I ⊗[A] B, TensorProduct.lift ((LinearMap.lsmul A B).comp I.subtype) z =
      μ (TensorProduct.comm A I B z) := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul i b =>
      rw [TensorProduct.comm_tmul, hμ, mul_comm]
      exact Algebra.smul_def _ _
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  exact fun y z hyz ↦ (TensorProduct.comm A I B).injective (key (by rw [← h15, ← h15, hyz]))

end Flat

/-- A faithfully flat epimorphism is an isomorphism. -/
theorem bijective_of_faithfullyFlat {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    [Module.FaithfullyFlat A B] (h : IsRingEpi (algebraMap A B)) :
    Function.Bijective (algebraMap A B) := by
  have h1 : (Algebra.TensorProduct.includeLeftRingHom : B →+* B ⊗[A] B) =
      (Algebra.TensorProduct.includeRight : B →ₐ[A] B ⊗[A] B).toRingHom := h _ _ _ (RingHom.ext
        fun a ↦ (Algebra.TensorProduct.includeLeft.commutes (R := A) a).trans
          (Algebra.TensorProduct.includeRight.commutes a).symm)
  refine Module.FaithfullyFlat.bijective_of_tensorProduct (R := A) (S := B) (T := B) ⟨?_, ?_⟩
  · refine Function.LeftInverse.injective (g := Algebra.TensorProduct.lmul' A (S := B)) fun b ↦ ?_
    exact (Algebra.TensorProduct.lmul'_apply_tmul b 1).trans (mul_one b)
  · intro z
    induction z using TensorProduct.inductionOn with
    | tmul b c =>
      refine ⟨b * c, ?_⟩
      have h2 : c ⊗ₜ[A] (1 : B) = 1 ⊗ₜ c := DFunLike.congr_fun h1 c
      change (b * c) ⊗ₜ[A] (1 : B) = _
      calc (b * c) ⊗ₜ[A] (1 : B) = b ⊗ₜ 1 * c ⊗ₜ 1 := by simp
        _ = b ⊗ₜ c := by rw [h2]; simp
    | add x y hx hy =>
      obtain ⟨x, rfl⟩ := hx
      obtain ⟨y, rfl⟩ := hy
      exact ⟨x + y, map_add _ _ _⟩

section Finite

/-- A finitely generated ring has finitely many homomorphisms to a finite ring. -/
theorem finite_ringHom (A T : Type u) [CommRing A] [Algebra.FiniteType ℤ A] [CommRing T]
    [Finite T] : Finite (A →+* T) := by
  obtain ⟨s, hs⟩ := (inferInstance : Algebra.FiniteType ℤ A).out
  refine Finite.of_injective (fun (f : A →+* T) (x : s) ↦ f x) fun f g h ↦ ?_
  have h1 : f.toIntAlgHom = g.toIntAlgHom :=
    AlgHom.ext_of_adjoin_eq_top hs fun x hx ↦ congrFun h ⟨x, hx⟩
  exact RingHom.ext fun x ↦ DFunLike.congr_fun h1 x

/-- The residue fields of a finitely generated ring are finite. -/
theorem finite_quotient_of_isMaximal {A : Type u} [CommRing A] [Algebra.FiniteType ℤ A]
    (q : Ideal A) [hq : q.IsMaximal] : Finite (A ⧸ q) := by
  let _ : Field (A ⧸ q) := Ideal.Quotient.field q
  have h0 : IsJacobsonRing ℤ := int_isJacobsonRing
  have h1 : Module.Finite ℤ (A ⧸ q) := finite_of_finite_type_of_isJacobsonRing ℤ (A ⧸ q)
  obtain ⟨p, hp⟩ := CharP.exists (A ⧸ q)
  have hp0 : p ≠ 0 := by
    rintro rfl
    have : CharZero (A ⧸ q) := CharP.charP_to_charZero _
    exact Int.not_isField (isField_of_isIntegral_of_isField (R := ℤ) (S := A ⧸ q)
      (algebraMap ℤ (A ⧸ q)).injective_int (Field.toIsField _))
  have : NeZero p := ⟨hp0⟩
  let _ : Algebra (ZMod p) (A ⧸ q) := ZMod.algebra _ p
  have : Module.Finite (ZMod p) (A ⧸ q) := Module.Finite.of_restrictScalars_finite ℤ _ _
  exact Module.finite_of_finite (ZMod p)

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra.FiniteType ℤ A] [Algebra.FiniteType ℤ B]

/-- An epimorphism between finitely generated rings which is surjective on the points in the finite
rings is an isomorphism. -/
theorem bijective_of_finite_points {φ : A →+* B} (hφ : IsRingEpi φ)
    (h : ∀ (T : Type u) [CommRing T] [Finite T] (p : A →+* T), ∃ q : B →+* T, q.comp φ = p) :
    Function.Bijective φ := by
  algebraize [φ]
  have hA : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing ℤ A
  have hB : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing ℤ B
  have hfin : ∀ q : Ideal B, q.IsMaximal → Finite (B ⧸ q) := fun q _ ↦
    finite_quotient_of_isMaximal q
  have hfin' : ∀ q : Ideal A, q.IsMaximal → Finite (A ⧸ q) := fun q _ ↦
    finite_quotient_of_isMaximal q
  have hm : ∀ m : Ideal A, m.IsMaximal →
      (∀ n a, algebraMap A B a ∈ (m ^ n).map (algebraMap A B) → a ∈ m ^ n) ∧
      ∀ n b, ∃ a, b - algebraMap A B a ∈ (m ^ n).map (algebraMap A B) := by
    intro m hm
    have h1 : ∀ n, ∃ q : B →+* A ⧸ m ^ n, q.comp φ = Ideal.Quotient.mk (m ^ n) := fun n ↦ by
      have := hfin' m hm
      have : Finite (A ⧸ m ^ n) := Ideal.finite_quotient_pow (IsNoetherian.noetherian _) n
      exact h _ _
    have h2 : ∀ n (q : B →+* A ⧸ m ^ n), q.comp φ = Ideal.Quotient.mk (m ^ n) →
        (m ^ n).map (algebraMap A B) ≤ RingHom.ker q := fun n q hq ↦ Ideal.map_le_iff_le_comap.2
      fun a ha ↦ (DFunLike.congr_fun hq a).trans (Ideal.Quotient.eq_zero_iff_mem.2 ha)
    refine ⟨fun n a ha ↦ ?_, fun n b ↦ ?_⟩
    · obtain ⟨q, hq⟩ := h1 n
      exact Ideal.Quotient.eq_zero_iff_mem.1 ((DFunLike.congr_fun hq a).symm.trans (h2 n q hq ha))
    · obtain ⟨q, hq⟩ := h1 n
      let v : A ⧸ m ^ n →+* B ⧸ (m ^ n).map (algebraMap A B) :=
        Ideal.quotientMap _ (algebraMap A B) Ideal.le_comap_map
      have h3 : Ideal.Quotient.mk ((m ^ n).map (algebraMap A B)) = v.comp q :=
        hφ _ _ _ (RingHom.ext fun a ↦ by
          have h4 : q (φ a) = Ideal.Quotient.mk (m ^ n) a := DFunLike.congr_fun hq a
          change _ = v (q (φ a))
          rw [h4]
          rfl)
      obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (q b)
      refine ⟨a, Ideal.Quotient.eq.1 ((DFunLike.congr_fun h3 b).trans ?_)⟩
      change v (q b) = _
      rw [← ha]
      rfl
  have hflat : Module.Flat A B := flat_of_quotient_pow fun q hq ↦ by
    have := hfin q hq
    have h5 : (q.comap (algebraMap A B)).IsMaximal := by
      have h6 : Finite (A ⧸ q.comap (algebraMap A B)) := Finite.of_injective
        (Ideal.quotientMap q (algebraMap A B) le_rfl) Ideal.quotientMap_injective
      exact Ideal.Quotient.maximal_of_isField _ (Finite.isField_of_domain _)
    exact ⟨_, Ideal.map_comap_le, hm _ h5⟩
  have hff : Module.FaithfullyFlat A B := ⟨fun {m} hm' h6 ↦ by
    have h7 : (1 : B) ∈ (m ^ 1).map (algebraMap A B) := by
      have h7 : (1 : B) ∈ (m • ⊤ : Submodule A B) := by
        rw [h6]
        trivial
      rw [Ideal.smul_top_eq_map] at h7
      rwa [pow_one]
    have h8 := (hm m hm').1 1 1 (by rwa [map_one])
    rw [pow_one] at h8
    exact hm'.ne_top ((Ideal.eq_top_iff_one m).2 h8)⟩
  exact bijective_of_faithfullyFlat hφ

/-- **An epimorphism of a finitely generated commutative ring into itself is an isomorphism.** -/
theorem bijective_of_isRingEpi_int {φ : A →+* A} (hφ : IsRingEpi φ) : Function.Bijective φ :=
  bijective_of_finite_points hφ fun T _ _ p ↦ by
    have := finite_ringHom A T
    have h1 : Function.Injective fun q : A →+* T ↦ q.comp φ := fun u v h ↦ hφ T u v h
    exact Finite.surjective_of_injective h1 p

end Finite

end Buffalo.Groupes.Part02
