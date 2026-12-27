/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
import Grothendieck.Attr

/-!
# Folder 140-4, pages 13 to 15: extension of a morphism `𝔾_a → G` defined where `n` is invertible

Let `S` be a scheme, `n` an integer, `S₀ = V(n)`, `U = S − S₀`, schematically dense in `S`. The
Proposition of page 13 says that for a group scheme `G` affine of finite type over `S` and a
homomorphism `φ_U : 𝔾_a|U → G|U`, there is a power `m` of `n` such that `λ ↦ φ_U(mλ)` extends to a
homomorphism `𝔾_a → G`. The Corollaire of page 15 says that for a scheme `G` affine of finite type
and a morphism `φ_U : 𝔼¹_U → G_U`, there is `m` such that `λ ↦ φ_U(mλ)` extends if and only if the
section `φ_U(0)` extends.

## What is proved

The case where `S` is affine, to which page 14 reduces, in terms of the rings: `A` is the ring of
`S`, `D = A[1/n]`, `A → D` injective, `B` the ring of `G`, and `φ_U` is given by a homomorphism `φ
: B → D[T]`.

* `scale`, `coeff_scale`, page 14, (24).
* `exists_scale_mem_iff`, page 14, (25).
* `corollaire_p15`, `proposition_p13`.

In the Proposition `B` is a bialgebra: only the multiplication and the unit of `G` are used. The
integer `n` is replaced by any element of `A`. The reduction to the affine case, for `S`
quasi-compact, is not treated.

The pages were located through the transcription of KokunoYumeto/grothendieck-longue-marche
(edition 18, AI-produced, checked by no person) and read on the Montpellier facsimile; page numbers
are ours (the archivists').

## References

* A. Grothendieck, cote 140-4, pp. 13–15; `docs/review/folder-140-inventory.md`
-/

@[expose] public section

namespace Grothendieck.Folder140_4.AdditiveExtension

open Polynomial TensorProduct

variable {A D B : Type*} [CommRing A] [CommRing D] [Algebra A D] [CommRing B] [Algebra A B]

/-- Page 14, (24): the homomorphism `T ↦ mT` of `D[T]`, which corresponds to `λ ↦ mλ`. -/
@[montpellier "140-4, 14"]
noncomputable def scale (D : Type*) [CommRing D] [Algebra A D] (m : A) : D[X] →ₐ[D] D[X] :=
  aeval (C (algebraMap A D m) * X)

/-- **Page 14**, (24): `T^i ↦ m^i T^i`. -/
@[montpellier "140-4, 14"]
theorem coeff_scale (m : A) (p : D[X]) (i : ℕ) :
    (scale D m p).coeff i = algebraMap A D m ^ i * p.coeff i := by
  have : scale D m p = p.comp (C (algebraMap A D m) * X) := rfl
  rw [this, comp_C_mul_X_coeff, mul_comm]

/-- The homomorphism `A[T] → D[T]`. -/
noncomputable def incl (A D : Type*) [CommRing A] [CommRing D] [Algebra A D] : A[X] →ₐ[A] D[X] :=
  mapAlgHom (Algebra.ofId A D)

lemma mem_range_incl {p : D[X]} :
    p ∈ (incl A D).range ↔ ∀ i, p.coeff i ∈ Set.range (algebraMap A D) := by
  rw [← lifts_iff_coeff_lifts, mem_lifts]
  rfl

lemma incl_injective (h : Function.Injective (algebraMap A D)) : Function.Injective (incl A D) :=
  map_injective _ h

variable (n : A) [IsLocalization.Away n D]

include n in
lemma exists_pow_mul_mem (d : D) :
    ∃ k : ℕ, ∀ ν ≥ k, algebraMap A D n ^ ν * d ∈ Set.range (algebraMap A D) := by
  obtain ⟨k, a, h⟩ := IsLocalization.Away.surj n d
  refine ⟨k, fun ν hν => ⟨n ^ (ν - k) * a, ?_⟩⟩
  rw [map_mul, map_pow, ← h, mul_comm d, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hν]

include n in
/-- For `p` in `D[T]` with constant term in `A`, `p(n^ν T)` is in `A[T]` for `ν` large. -/
lemma exists_scale_mem {p : D[X]} (h : p.coeff 0 ∈ Set.range (algebraMap A D)) :
    ∃ k : ℕ, ∀ ν ≥ k, scale D (n ^ ν) p ∈ (incl A D).range := by
  choose k hk using fun i => exists_pow_mul_mem n (p.coeff i)
  refine ⟨p.support.sup k, fun ν hν => mem_range_incl.2 fun i => ?_⟩
  rw [coeff_scale, map_pow, ← pow_mul]
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [mul_zero, pow_zero, one_mul]
    exact h
  · by_cases hs : i ∈ p.support
    · exact hk i _ (((Finset.le_sup hs).trans hν).trans (Nat.le_mul_of_pos_right ν hi))
    · rw [notMem_support_iff.1 hs, mul_zero]
      exact ⟨0, map_zero _⟩

include n in
/-- **Page 14**, (25): `p(n^ν T)` is in `A[T]` for some `ν`, or for all large `ν`, if and only if
the constant term of `p` is in `A`. -/
@[montpellier "140-4, 14"]
theorem exists_scale_mem_iff (p : D[X]) :
    (∃ ν : ℕ, scale D (n ^ ν) p ∈ (incl A D).range) ↔
      p.coeff 0 ∈ Set.range (algebraMap A D) := by
  constructor
  · rintro ⟨ν, h⟩
    have := mem_range_incl.1 h 0
    rwa [coeff_scale, pow_zero, one_mul] at this
  · intro h
    obtain ⟨k, hk⟩ := exists_scale_mem n h
    exact ⟨k, hk k le_rfl⟩

omit [IsLocalization.Away n D] in
/-- A homomorphism `B → D[T]` with values in `A[T]` comes from a homomorphism `B → A[T]`. -/
lemma exists_lift (hinj : Function.Injective (algebraMap A D)) (f : B →ₐ[A] D[X])
    (h : ∀ b, f b ∈ (incl A D).range) : ∃ ψ : B →ₐ[A] A[X], ∀ b, incl A D (ψ b) = f b := by
  let e := AlgEquiv.ofInjective (incl A D) (incl_injective hinj)
  refine ⟨(e.symm : (incl A D).range →ₐ[A] A[X]).comp (f.codRestrict _ h), fun b => ?_⟩
  exact congrArg Subtype.val (e.apply_symm_apply (f.codRestrict _ h b))

include n in
lemma exists_extension [Algebra.FiniteType A B] (hinj : Function.Injective (algebraMap A D))
    (φ : B →ₐ[A] D[X]) (h : ∀ b, (φ b).coeff 0 ∈ Set.range (algebraMap A D)) :
    ∃ ν : ℕ, ∃ ψ : B →ₐ[A] A[X], ∀ b, incl A D (ψ b) = scale D (n ^ ν) (φ b) := by
  obtain ⟨s, hs⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra A B).FG)
  choose k hk using fun b => exists_scale_mem n (h b)
  let f : B →ₐ[A] D[X] := ((scale D (n ^ s.sup k)).restrictScalars A).comp φ
  have key : (⊤ : Subalgebra A B) ≤ (incl A D).range.comap f := by
    rw [← hs, Algebra.adjoin_le_iff]
    exact fun b hb => hk b _ (Finset.le_sup hb)
  exact ⟨s.sup k, exists_lift hinj f fun b => key trivial⟩

include n in
/-- **Corollaire, page 15**, `S` affine: there is a power `m = n^ν` such that `λ ↦ φ_U(mλ)` extends
to `S` if and only if the section `φ_U(0)` extends to a section of `G` over `S`. -/
@[montpellier "140-4, 15"]
theorem corollaire_p15 [Algebra.FiniteType A B] (hinj : Function.Injective (algebraMap A D))
    (φ : B →ₐ[A] D[X]) :
    (∃ ν : ℕ, ∃ ψ : B →ₐ[A] A[X], ∀ b, incl A D (ψ b) = scale D (n ^ ν) (φ b)) ↔
      ∃ g : B →ₐ[A] A, ∀ b, algebraMap A D (g b) = (φ b).coeff 0 := by
  constructor
  · rintro ⟨ν, ψ, h⟩
    refine ⟨(aeval (0 : A)).comp ψ, fun b => ?_⟩
    have h1 : (incl A D (ψ b)).coeff 0 = algebraMap A D ((ψ b).coeff 0) := coeff_map _ _
    rw [AlgHom.comp_apply, ← coeff_zero_eq_aeval_zero, ← h1, h, coeff_scale, pow_zero, one_mul]
  · rintro ⟨g, hg⟩
    exact exists_extension n hinj φ fun b => ⟨g b, hg b⟩

omit [IsLocalization.Away n D] in
/-- The extension, if it exists, is unique: `U` is schematically dense in `S`. -/
lemma extension_unique (hinj : Function.Injective (algebraMap A D)) {f : B → D[X]}
    {ψ ψ' : B →ₐ[A] A[X]} (h : ∀ b, incl A D (ψ b) = f b) (h' : ∀ b, incl A D (ψ' b) = f b) :
    ψ = ψ' :=
  AlgHom.ext fun b => incl_injective hinj ((h b).trans (h' b).symm)

/-! ### Homomorphisms of groups -/

/-- The value at the point `x` of `𝔾_a` with values in `E[X][Y]` of the morphism `𝔾_a → G` given by
`φ : B → E[T]`. -/
noncomputable def pt {E : Type*} [CommRing E] [Algebra A E] (φ : B →ₐ[A] E[X]) (x : E[X][X]) :
    B →ₐ[A] E[X][X] :=
  ((aeval x : E[X] →ₐ[E] E[X][X]).restrictScalars A).comp φ

/-- The morphism `𝔾_a → G` over `E` given by `φ : B → E[T]` is a homomorphism of groups: it sends
`0` to the unit, given by the counit of `B`, and `x + y` to the product of the images of `x` and
`y`, for all `x`, `y` in `E[X][Y]`, in particular for the two variables. -/
structure IsGroupHom {E B : Type*} [CommRing E] [Algebra A E] [CommRing B] [Bialgebra A B]
    (φ : B →ₐ[A] E[X]) : Prop where
  /-- the unit -/
  unit : ∀ b, (φ b).coeff 0 = algebraMap A E (Coalgebra.counit (R := A) b)
  /-- the product -/
  add : ∀ (x y : E[X][X]) (b : B), pt φ (x + y) b =
    Algebra.TensorProduct.lift (pt φ x) (pt φ y) (fun _ _ => Commute.all _ _)
      (Bialgebra.comulAlgHom A B b)

/-- The homomorphism `A[X][Y] → D[X][Y]`. -/
noncomputable def incl2 (A D : Type*) [CommRing A] [CommRing D] [Algebra A D] :
    A[X][X] →ₐ[A] D[X][X] := mapAlgHom (incl A D)

omit [IsLocalization.Away n D] in
lemma incl2_injective (h : Function.Injective (algebraMap A D)) :
    Function.Injective (incl2 A D) := map_injective _ (incl_injective h)

omit [IsLocalization.Away n D] in
lemma incl2_pt {ψ : B →ₐ[A] A[X]} {φ : B →ₐ[A] D[X]} {m : A}
    (h : ∀ b, incl A D (ψ b) = scale D m (φ b)) (x : A[X][X]) (b : B) :
    incl2 A D (pt ψ x b) = pt φ (algebraMap A D[X][X] m * incl2 A D x) b := by
  have h1 (p : A[X]) : incl2 A D (aeval x p) = aeval (incl2 A D x) (incl A D p) := by
    have : ((incl2 A D).comp (aeval x) : A[X] →ₐ[A] D[X][X]) =
        ((aeval (incl2 A D x) : D[X] →ₐ[D] D[X][X]).restrictScalars A).comp (incl A D) := by
      refine Polynomial.algHom_ext ?_
      change incl2 A D (aeval x X) = aeval (incl2 A D x) (map _ X)
      rw [aeval_X, map_X, aeval_X]
    exact DFunLike.congr_fun this p
  have h2 (q : D[X]) : aeval (incl2 A D x) (scale D m q) =
      aeval (algebraMap A D[X][X] m * incl2 A D x) q := by
    have : ((aeval (incl2 A D x) : D[X] →ₐ[D] D[X][X]).comp (scale D m)) =
        aeval (algebraMap A D[X][X] m * incl2 A D x) := by
      refine Polynomial.algHom_ext ?_
      change aeval (incl2 A D x) (aeval (C (algebraMap A D m) * X) X) = _
      rw [aeval_X, map_mul, aeval_X, aeval_C, aeval_X, ← IsScalarTower.algebraMap_apply]
    exact DFunLike.congr_fun this q
  change incl2 A D (aeval x (ψ b)) = aeval _ (φ b)
  rw [h1, h, h2]

include n in
/-- **Proposition, page 13**, `S` affine: if `φ_U : 𝔾_a|U → G|U` is a homomorphism of groups, there
is a power `m = n^ν` of `n` and a homomorphism of groups `ψ_m : 𝔾_a → G` over `S` whose restriction
to `U` is `λ ↦ φ_U(mλ)`. -/
@[montpellier "140-4, 13"]
theorem proposition_p13 {B : Type*} [CommRing B] [Bialgebra A B] [Algebra.FiniteType A B]
    (hinj : Function.Injective (algebraMap A D)) (φ : B →ₐ[A] D[X]) (hφ : IsGroupHom φ) :
    ∃ ν : ℕ, ∃ ψ : B →ₐ[A] A[X], IsGroupHom ψ ∧
      ∀ b, incl A D (ψ b) = scale D (n ^ ν) (φ b) := by
  obtain ⟨ν, ψ, h⟩ := exists_extension n hinj φ fun b => ⟨_, (hφ.unit b).symm⟩
  refine ⟨ν, ψ, ⟨fun b => hinj ?_, fun x y b => incl2_injective hinj ?_⟩, h⟩
  · have h1 : (incl A D (ψ b)).coeff 0 = algebraMap A D ((ψ b).coeff 0) := coeff_map _ _
    rw [← h1, h, coeff_scale, pow_zero, one_mul, hφ.unit]
    rfl
  · rw [incl2_pt h, map_add, mul_add, hφ.add]
    have : (Algebra.TensorProduct.lift (pt φ (algebraMap A D[X][X] (n ^ ν) * incl2 A D x))
        (pt φ (algebraMap A D[X][X] (n ^ ν) * incl2 A D y)) (fun _ _ => Commute.all _ _)) =
        (incl2 A D).comp (Algebra.TensorProduct.lift (pt ψ x) (pt ψ y)
          (fun _ _ => Commute.all _ _)) := by
      refine Algebra.TensorProduct.ext' fun a c => ?_
      rw [Algebra.TensorProduct.lift_tmul, AlgHom.comp_apply, Algebra.TensorProduct.lift_tmul,
        map_mul, incl2_pt h, incl2_pt h]
    rw [this]
    rfl

end Grothendieck.Folder140_4.AdditiveExtension
