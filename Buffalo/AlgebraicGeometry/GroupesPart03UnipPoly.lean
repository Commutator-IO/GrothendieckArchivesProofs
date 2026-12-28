/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.AlgebraicGeometry.GroupesPart03UnipRel
public import TauCeti.Algebra.HopfAlgebra.Basic

/-!
# Buffalo, algebraic groups, Part 03: unipotent groups, the Hopf algebras `B[a]`

Let `j : B → A` be an injective morphism of commutative Hopf algebras over a field, and let `a` in
`A` be transcendental over `B`, with `Δa - a ⊗ 1 - 1 ⊗ a` in `B ⊗ B`. Then `B[a]`, which is a ring
of polynomials over `B`, is a Hopf subalgebra of `A`.

* `hopfOfInjective`: the structure of Hopf algebra on an algebra `R` with an injective morphism to
  `A`, whose image is stable under the comultiplication and the antipode.
* `polyHopf`, `polyHom`: the case of `B[X]`, with `X` sent to `a`.
-/

@[expose] public section

namespace Buffalo.Groupes.Part03.UnipCore

open TensorProduct Coalgebra Polynomial

universe u

section Transfer

variable {k : Type u} [Field k] {A R : Type u} [CommRing A] [HopfAlgebra k A] [CommRing R]
  [Algebra k R] (j : R →ₐ[k] A) (hj : Function.Injective j)

include hj in
theorem map_injective : Function.Injective (Algebra.TensorProduct.map j j) := by
  have h : Algebra.TensorProduct.map j j = (Algebra.TensorProduct.map j (AlgHom.id k A)).comp
      (Algebra.TensorProduct.map (AlgHom.id k R) j) := by
    rw [← Algebra.TensorProduct.map_comp, AlgHom.id_comp, AlgHom.comp_id]
  rw [h]
  exact (Module.Flat.rTensor_preserves_injective_linearMap (M := A) j.toLinearMap hj).comp
    (Module.Flat.lTensor_preserves_injective_linearMap (M := R) j.toLinearMap hj)

include hj in
theorem map_map_injective :
    Function.Injective (Algebra.TensorProduct.map j (Algebra.TensorProduct.map j j)) := by
  have h : Algebra.TensorProduct.map j (Algebra.TensorProduct.map j j) =
      (Algebra.TensorProduct.map j (AlgHom.id k (A ⊗[k] A))).comp
        (Algebra.TensorProduct.map (AlgHom.id k R) (Algebra.TensorProduct.map j j)) := by
    rw [← Algebra.TensorProduct.map_comp, AlgHom.id_comp, AlgHom.comp_id]
  rw [h]
  exact (Module.Flat.rTensor_preserves_injective_linearMap (M := A ⊗[k] A) j.toLinearMap hj).comp
    (Module.Flat.lTensor_preserves_injective_linearMap (M := R)
      (Algebra.TensorProduct.map j j).toLinearMap (map_injective j hj))

/-- The factorization of a morphism of algebras through an injective one. -/
noncomputable def factor {S T : Type u} [CommRing S] [Algebra k S] [CommRing T] [Algebra k T]
    (i : R →ₐ[k] S) (hi : Function.Injective i) (f : T →ₐ[k] S) (hf : ∀ x, f x ∈ i.range) :
    T →ₐ[k] R :=
  (AlgEquiv.ofInjective i hi).symm.toAlgHom.comp (f.codRestrict i.range hf)

theorem apply_factor {S T : Type u} [CommRing S] [Algebra k S] [CommRing T] [Algebra k T]
    (i : R →ₐ[k] S) (hi : Function.Injective i) (f : T →ₐ[k] S) (hf : ∀ x, f x ∈ i.range) (x : T) :
    i (factor i hi f hf x) = f x :=
  congrArg Subtype.val ((AlgEquiv.ofInjective i hi).apply_symm_apply ⟨f x, hf x⟩)

/-- Two morphisms from a tensor product agree if they agree on the pure tensors. -/
theorem tensor_ext {S T U : Type*} [CommRing S] [Algebra k S] [CommRing T] [Algebra k T]
    [CommRing U] [Algebra k U] {f g : S ⊗[k] T →ₐ[k] U}
    (h : ∀ x y, f (x ⊗ₜ y) = g (x ⊗ₜ y)) (t : S ⊗[k] T) : f t = g t := by
  induction t with
  | tmul x y => exact h x y
  | add x y hx hy => rw [map_add, map_add, hx, hy]

variable (hΔ : ∀ r, Bialgebra.comulAlgHom k A (j r) ∈ (Algebra.TensorProduct.map j j).range)
  (hS : ∀ r, HopfAlgebra.antipodeAlgHom k A (j r) ∈ j.range)

/-- The comultiplication of `R`. -/
noncomputable def comulOfInjective : R →ₐ[k] R ⊗[k] R :=
  factor (Algebra.TensorProduct.map j j) (map_injective j hj)
    ((Bialgebra.comulAlgHom k A).comp j) hΔ

theorem map_comulOfInjective (r : R) :
    Algebra.TensorProduct.map j j (comulOfInjective j hj hΔ r) = Bialgebra.comulAlgHom k A (j r) :=
  apply_factor _ _ _ _ r

/-- The structure of bialgebra on `R`. -/
noncomputable abbrev bialgebraOfInjective : Bialgebra k R :=
  Bialgebra.ofAlgHom (comulOfInjective j hj hΔ) ((Bialgebra.counitAlgHom k A).comp j)
    (AlgHom.ext fun r ↦ by
      apply map_map_injective j hj
      have h1 : ∀ t : (R ⊗[k] R) ⊗[k] R,
          Algebra.TensorProduct.map j (Algebra.TensorProduct.map j j)
            ((Algebra.TensorProduct.assoc k k k R R R).toAlgHom t) =
          (Algebra.TensorProduct.assoc k k k A A A).toAlgHom
            (Algebra.TensorProduct.map (Algebra.TensorProduct.map j j) j t) := fun t ↦ by
        induction t with
        | tmul x y =>
          induction x with
          | tmul x z => rfl
          | add x z hx hz => simp only [add_tmul, map_add, hx, hz]
        | add x y hx hy => simp only [map_add, hx, hy]
      have h2 : ∀ t : R ⊗[k] R, Algebra.TensorProduct.map (Algebra.TensorProduct.map j j) j
          (Algebra.TensorProduct.map (comulOfInjective j hj hΔ) (AlgHom.id k R) t) =
          Algebra.TensorProduct.map (Bialgebra.comulAlgHom k A) (AlgHom.id k A)
            (Algebra.TensorProduct.map j j t) := fun t ↦ by
        induction t with
        | tmul x y =>
          change Algebra.TensorProduct.map j j (comulOfInjective j hj hΔ x) ⊗ₜ j y = _
          rw [map_comulOfInjective]
          rfl
        | add x y hx hy => simp only [map_add, hx, hy]
      have h3 : ∀ t : R ⊗[k] R, Algebra.TensorProduct.map j (Algebra.TensorProduct.map j j)
          (Algebra.TensorProduct.map (AlgHom.id k R) (comulOfInjective j hj hΔ) t) =
          Algebra.TensorProduct.map (AlgHom.id k A) (Bialgebra.comulAlgHom k A)
            (Algebra.TensorProduct.map j j t) := fun t ↦ by
        induction t with
        | tmul x y =>
          change j x ⊗ₜ Algebra.TensorProduct.map j j (comulOfInjective j hj hΔ y) = _
          rw [map_comulOfInjective]
          rfl
        | add x y hx hy => simp only [map_add, hx, hy]
      refine (h1 _).trans ?_
      refine Eq.trans ?_ (h3 _).symm
      have h4 := map_comulOfInjective j hj hΔ r
      refine (congrArg (Algebra.TensorProduct.assoc k k k A A A) ((h2 _).trans
        (congrArg (Algebra.TensorProduct.map (Bialgebra.comulAlgHom k A) (AlgHom.id k A))
          h4))).trans ?_
      refine Eq.trans ?_ (congrArg (Algebra.TensorProduct.map (AlgHom.id k A)
        (Bialgebra.comulAlgHom k A)) h4).symm
      exact Coalgebra.coassoc_apply (R := k) (j r))
    (AlgHom.ext fun r ↦ by
      apply (Algebra.TensorProduct.lid k R).injective
      apply hj
      have h1 : ∀ t : R ⊗[k] R, j (Algebra.TensorProduct.lid k R (Algebra.TensorProduct.map
          ((Bialgebra.counitAlgHom k A).comp j) (AlgHom.id k R) t)) =
          Algebra.TensorProduct.lid k A (Algebra.TensorProduct.map (Bialgebra.counitAlgHom k A)
            (AlgHom.id k A) (Algebra.TensorProduct.map j j t)) := fun t ↦ by
        induction t with
        | tmul x y => exact map_smul j _ _
        | add x y hx hy => simp only [map_add, hx, hy]
      refine (h1 _).trans ?_
      refine (congrArg (fun t ↦ Algebra.TensorProduct.lid k A (Algebra.TensorProduct.map
        (Bialgebra.counitAlgHom k A) (AlgHom.id k A) t)) (map_comulOfInjective j hj hΔ r)).trans ?_
      refine (congrArg (Algebra.TensorProduct.lid k A)
        (Coalgebra.rTensor_counit_comul (R := k) (j r))).trans ?_
      simp)
    (AlgHom.ext fun r ↦ by
      apply (Algebra.TensorProduct.rid k k R).injective
      apply hj
      have h1 : ∀ t : R ⊗[k] R, j (Algebra.TensorProduct.rid k k R (Algebra.TensorProduct.map
          (AlgHom.id k R) ((Bialgebra.counitAlgHom k A).comp j) t)) =
          Algebra.TensorProduct.rid k k A (Algebra.TensorProduct.map (AlgHom.id k A)
            (Bialgebra.counitAlgHom k A) (Algebra.TensorProduct.map j j t)) := fun t ↦ by
        induction t with
        | tmul x y => exact map_smul j _ _
        | add x y hx hy => simp only [map_add, hx, hy]
      refine (h1 _).trans ?_
      refine (congrArg (fun t ↦ Algebra.TensorProduct.rid k k A (Algebra.TensorProduct.map
        (AlgHom.id k A) (Bialgebra.counitAlgHom k A) t)) (map_comulOfInjective j hj hΔ r)).trans ?_
      refine (congrArg (Algebra.TensorProduct.rid k k A)
        (Coalgebra.lTensor_counit_comul (R := k) (j r))).trans ?_
      simp)

theorem lift_antipode_left (x : A) :
    Algebra.TensorProduct.lift (HopfAlgebra.antipodeAlgHom k A) (.id k A)
      (fun _ _ ↦ Commute.all _ _) (Bialgebra.comulAlgHom k A x) =
        algebraMap k A (Bialgebra.counitAlgHom k A x) := by
  refine Eq.trans ?_ (HopfAlgebra.mul_antipode_rTensor_comul_apply (R := k) x)
  change _ = LinearMap.mul' k A ((HopfAlgebra.antipode k).rTensor A (Bialgebra.comulAlgHom k A x))
  induction Bialgebra.comulAlgHom k A x with
  | tmul x y => rfl
  | add x y hx hy => simp only [map_add, hx, hy]

theorem lift_antipode_right (x : A) :
    Algebra.TensorProduct.lift (.id k A) (HopfAlgebra.antipodeAlgHom k A)
      (fun _ _ ↦ Commute.all _ _) (Bialgebra.comulAlgHom k A x) =
        algebraMap k A (Bialgebra.counitAlgHom k A x) := by
  refine Eq.trans ?_ (HopfAlgebra.mul_antipode_lTensor_comul_apply (R := k) x)
  change _ = LinearMap.mul' k A ((HopfAlgebra.antipode k).lTensor A (Bialgebra.comulAlgHom k A x))
  induction Bialgebra.comulAlgHom k A x with
  | tmul x y => rfl
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The antipode of `R`. -/
noncomputable def antipodeOfInjective : R →ₐ[k] R :=
  factor j hj ((HopfAlgebra.antipodeAlgHom k A).comp j) hS

theorem apply_antipodeOfInjective (r : R) :
    j (antipodeOfInjective j hj hS r) = HopfAlgebra.antipodeAlgHom k A (j r) :=
  apply_factor _ _ _ _ r

/-- The structure of Hopf algebra on `R`. -/
noncomputable abbrev hopfOfInjective : HopfAlgebra k R :=
  letI := bialgebraOfInjective j hj hΔ
  HopfAlgebra.ofAlgHom (antipodeOfInjective j hj hS)
    (AlgHom.ext fun r ↦ by
      apply hj
      have h2 : ∀ t : R ⊗[k] R, j (Algebra.TensorProduct.lift
          (antipodeOfInjective j hj hS) (.id k R)
            (fun _ _ ↦ Commute.all _ _) t) =
          Algebra.TensorProduct.lift (HopfAlgebra.antipodeAlgHom k A) (.id k A)
            (fun _ _ ↦ Commute.all _ _) (Algebra.TensorProduct.map j j t) := fun t ↦ by
        induction t with
        | tmul x y =>
          change j (antipodeOfInjective j hj hS x * y) = _
          rw [map_mul, apply_antipodeOfInjective]
          rfl
        | add x y hx hy => simp only [map_add, hx, hy]
      refine (h2 _).trans (Eq.trans ?_ (j.commutes _).symm)
      exact (congrArg _ (map_comulOfInjective j hj hΔ r)).trans (lift_antipode_left (j r)))
    (AlgHom.ext fun r ↦ by
      apply hj
      have h2 : ∀ t : R ⊗[k] R, j (Algebra.TensorProduct.lift (.id k R)
          (antipodeOfInjective j hj hS)
            (fun _ _ ↦ Commute.all _ _) t) =
          Algebra.TensorProduct.lift (.id k A) (HopfAlgebra.antipodeAlgHom k A)
            (fun _ _ ↦ Commute.all _ _) (Algebra.TensorProduct.map j j t) := fun t ↦ by
        induction t with
        | tmul x y =>
          change j (x * antipodeOfInjective j hj hS y) = _
          rw [map_mul, apply_antipodeOfInjective]
          rfl
        | add x y hx hy => simp only [map_add, hx, hy]
      refine (h2 _).trans (Eq.trans ?_ (j.commutes _).symm)
      exact (congrArg _ (map_comulOfInjective j hj hΔ r)).trans (lift_antipode_right (j r)))

end Transfer

section Poly

variable {k : Type u} [Field k] {A B : Type u} [CommRing A] [HopfAlgebra k A] [CommRing B]
  [HopfAlgebra k B] (j : B →ₐc[k] A) (a : A)

/-- The morphism `B[X] → A` which sends `X` to `a`. -/
noncomputable def evX : B[X] →ₐ[k] A := aevalTower (j : B →ₐ[k] A) a

theorem evX_C (b : B) : evX j a (C b) = j b := aevalTower_C _ _ _

theorem evX_X : evX j a X = a := aevalTower_X _ _

theorem evX_eq_eval₂ (P : B[X]) : evX j a P = P.eval₂ (j : B →+* A) a := rfl

theorem map_evX_incl (t : B ⊗[k] B) :
    Algebra.TensorProduct.map (evX j a) (evX j a) (incl k B t) = sq j t := by
  induction t with
  | tmul x y => rw [incl_tmul, Algebra.TensorProduct.map_tmul, evX_C, evX_C, sq_tmul]
  | add x y hx hy => simp only [map_add, hx, hy]

variable {j a} {s : B ⊗[k] B} (hs : defect (Bialgebra.comulAlgHom k A) a = sq j s)

include hs

theorem comul_evX_mem (P : B[X]) : Bialgebra.comulAlgHom k A (evX j a P) ∈
    (Algebra.TensorProduct.map (evX j a) (evX j a)).range := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add]; exact add_mem hp hq
  | monomial n b =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_mul, map_pow, map_pow, evX_C, evX_X, ← sq_comul]
    refine mul_mem ⟨incl k B (Bialgebra.comulAlgHom k B b), map_evX_incl j a _⟩ (pow_mem ?_ _)
    refine ⟨X ⊗ₜ 1 + 1 ⊗ₜ X + incl k B s, ?_⟩
    change Algebra.TensorProduct.map (evX j a) (evX j a) _ = _
    rw [map_add, map_evX_incl, map_add, Algebra.TensorProduct.map_tmul,
      Algebra.TensorProduct.map_tmul, evX_X, map_one, ← hs, defect_apply]
    ring

theorem antipode_evX_mem (P : B[X]) :
    HopfAlgebra.antipodeAlgHom k A (evX j a P) ∈ (evX j a).range := by
  have hB (b : B) : HopfAlgebra.antipodeAlgHom k A (j b) ∈ (evX j a).range :=
    ⟨C (HopfAlgebra.antipode k b), (evX_C j a _).trans (BialgHomClass.map_antipode j b)⟩
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add]; exact add_mem hp hq
  | monomial n b =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_mul, map_pow, map_pow, evX_C, evX_X]
    refine mul_mem (hB b) (pow_mem ?_ _)
    have h1 := lift_antipode_left (k := k) a
    rw [show Bialgebra.comulAlgHom k A a = a ⊗ₜ 1 + 1 ⊗ₜ a + sq j s by
      rw [← hs, defect_apply]; ring, map_add, map_add, Algebra.TensorProduct.lift_tmul,
      Algebra.TensorProduct.lift_tmul, map_one, map_one, mul_one, one_mul] at h1
    rw [← eq_sub_iff_add_eq, ← eq_sub_iff_add_eq] at h1
    rw [h1]
    refine sub_mem (sub_mem (algebraMap_mem _ _) ?_) ⟨X, evX_X j a⟩
    clear h1 hs
    induction s with
    | tmul x y => exact mul_mem (hB x) ⟨C y, evX_C j a y⟩
    | add x y hx hy => rw [map_add, map_add]; exact add_mem hx hy

variable (hinj : Function.Injective (evX j a))

/-- The structure of Hopf algebra on `B[X]`, seen as the subalgebra `B[a]` of `A`. -/
noncomputable abbrev polyHopf : HopfAlgebra k B[X] :=
  hopfOfInjective (evX j a) hinj (comul_evX_mem hs) (antipode_evX_mem hs)

/-- The morphism of Hopf algebras `B[X] → A`. -/
noncomputable def polyHom : letI := polyHopf hs hinj; B[X] →ₐc[k] A :=
  letI := polyHopf hs hinj
  BialgHom.ofAlgHom (evX j a) (AlgHom.ext fun _ ↦ rfl)
    (AlgHom.ext fun r ↦ map_comulOfInjective _ hinj _ r)

theorem polyHom_apply (P : B[X]) : letI := polyHopf hs hinj; polyHom hs hinj P = evX j a P := rfl

theorem comul_poly_C (b : B) : letI := polyHopf hs hinj;
    Bialgebra.comulAlgHom k B[X] (C b) = incl k B (Bialgebra.comulAlgHom k B b) := by
  let := polyHopf hs hinj
  apply map_injective _ hinj
  refine (map_comulOfInjective _ hinj (comul_evX_mem hs) _).trans ?_
  rw [map_evX_incl, evX_C, sq_comul]

theorem comul_poly_X : letI := polyHopf hs hinj;
    Bialgebra.comulAlgHom k B[X] X = X ⊗ₜ 1 + 1 ⊗ₜ X + incl k B s := by
  let := polyHopf hs hinj
  apply map_injective _ hinj
  refine (map_comulOfInjective _ hinj (comul_evX_mem hs) _).trans ?_
  rw [map_add, map_evX_incl, map_add, Algebra.TensorProduct.map_tmul,
    Algebra.TensorProduct.map_tmul, evX_X, map_one, ← hs, defect_apply]
  ring

/-- The morphism of Hopf algebras `B → B[X]`. -/
noncomputable def polyIncl : letI := polyHopf hs hinj; B →ₐc[k] B[X] :=
  letI := polyHopf hs hinj
  BialgHom.ofAlgHom CAlgHom
    (AlgHom.ext fun b ↦ by
      change Bialgebra.counitAlgHom k A (evX j a (C b)) = _
      rw [evX_C]
      exact CoalgHomClass.counit_comp_apply j b)
    (AlgHom.ext fun b ↦ (comul_poly_C hs hinj b).symm)

theorem polyIncl_apply (b : B) : letI := polyHopf hs hinj; polyIncl hs hinj b = C b := rfl

end Poly

end Buffalo.Groupes.Part03.UnipCore
