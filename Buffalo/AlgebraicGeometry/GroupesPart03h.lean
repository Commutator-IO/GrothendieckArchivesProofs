/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
public import Mathlib.RingTheory.Flat.EquationalCriterion
public import Mathlib.RingTheory.Ideal.GoingDown
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Mathlib.RingTheory.LocalRing.Length
public import Mathlib.RingTheory.RegularLocalRing.Defs
import Grothendieck.Attr

/-!
# Buffalo, algebraic groups, Parts 02 and 03: regularity along flat maps, radicial points,
finite locally free morphisms

Three independent statements of commutative algebra used in the lectures: entries
`3ULFIl_2Wis-9797`, `3ULFIl_2Wis-4156` and `_lTf_L0yvrU-30944` of `docs/buffalo-groupes/index.tex`.

## Main results

* `isRegularLocalRing_of_flat`: a flat local extension of a regular local ring with regular closed
  fibre is regular.
* `length_tensor_of_purelyInseparable`: after extension to an algebraically closed field, a
  purely inseparable extension of degree `n` becomes a local ring of length `n`.
* `finite_locally_free_iff`: finite locally free means finite, flat, of finite presentation.

## References

* the Buffalo lectures on algebraic groups (1973), videos `3ULFIl_2Wis` and `_lTf_L0yvrU`
-/

@[expose] public section

namespace Buffalo.Groupes.Part03

open TensorProduct IsLocalRing

/-! ## Regularity along a flat local homomorphism -/

/-- The minimal number of generators of the maximal ideal of `S` is at most the sum of those of
the maximal ideals of `R` and of the closed fibre `S/𝔪_R S`. -/
theorem spanFinrank_maximalIdeal_le (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]
    [IsLocalRing R] [IsNoetherianRing R] [IsLocalRing S] [IsNoetherianRing S]
    [IsLocalHom (algebraMap R S)] [IsLocalRing (S ⧸ (maximalIdeal R).map (algebraMap R S))] :
    (maximalIdeal S).spanFinrank ≤ (maximalIdeal R).spanFinrank +
      (maximalIdeal (S ⧸ (maximalIdeal R).map (algebraMap R S))).spanFinrank := by
  classical
  set I := (maximalIdeal R).map (algebraMap R S) with hI
  obtain ⟨s, hs, hsR⟩ := Submodule.FG.exists_span_finset_card_eq_spanFinrank
    (IsNoetherian.noetherian (maximalIdeal R))
  obtain ⟨t, ht, htS⟩ := Submodule.FG.exists_span_finset_card_eq_spanFinrank
    (IsNoetherian.noetherian (maximalIdeal (S ⧸ I)))
  let t' : Finset S := t.image Quotient.out
  have ht' : (Ideal.span (t' : Set S)).map (Ideal.Quotient.mk I) = maximalIdeal (S ⧸ I) := by
    rw [Ideal.map_span, ← htS, ← Finset.coe_image, Finset.image_image]
    have h : t.image (Ideal.Quotient.mk I ∘ Quotient.out) = t := by
      conv_rhs => rw [← Finset.image_id (s := t)]
      exact Finset.image_congr fun x _ ↦ Quotient.out_eq x
    rw [h]
  have hsI : Ideal.span ((s.image (algebraMap R S) : Finset S) : Set S) = I := by
    rw [Finset.coe_image, ← Ideal.map_span]
    exact congrArg (Ideal.map (algebraMap R S)) hsR
  have hle : IsLocalRing.maximalIdeal S ≤
      Ideal.span ((s.image (algebraMap R S) ∪ t' : Finset S) : Set S) := by
    intro x hx
    have h1 : Ideal.Quotient.mk I x ∈ (Ideal.span (t' : Set S)).map (Ideal.Quotient.mk I) := by
      rw [ht', ← map_maximalIdeal_of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective]
      exact Ideal.mem_map_of_mem _ hx
    obtain ⟨y, hy, hyx⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp h1
    have h2 : x - y ∈ I := Ideal.Quotient.eq.mp hyx.symm
    rw [Finset.coe_union, Ideal.span_union, hsI, ← sub_add_cancel x y]
    exact Ideal.add_mem _ (Ideal.mem_sup_left h2) (Ideal.mem_sup_right hy)
  have hge : Ideal.span ((s.image (algebraMap R S) ∪ t' : Finset S) : Set S) ≤ maximalIdeal S := by
    rw [Finset.coe_union, Ideal.span_union, hsI]
    refine sup_le ?_ ?_
    · rw [hI, Ideal.map_le_iff_le_comap, maximalIdeal_comap]
    · have := IsLocalHom.of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
      rw [← maximalIdeal_comap (Ideal.Quotient.mk I), ← Ideal.map_le_iff_le_comap, ht']
  rw [le_antisymm hle hge, ← hs, ← ht]
  refine (Submodule.spanFinrank_span_le_ncard_of_finite (Finset.finite_toSet _)).trans ?_
  rw [Set.ncard_coe_finset]
  exact (Finset.card_union_le _ _).trans (add_le_add Finset.card_image_le Finset.card_image_le)

/-- 3ULFIl_2Wis-9797 (2:43:17) [prop] **If `R → S` is a flat local homomorphism of noetherian local
rings with `R` and `S/𝔪_R S` regular, then `S` is regular**: `dim S = dim R + dim S/𝔪_R S` by
flatness, and `𝔪_S` has at most `dim R + dim S/𝔪_R S` generators. -/
@[buffalo "3ULFIl_2Wis-9797"]
theorem isRegularLocalRing_of_flat (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]
    [IsRegularLocalRing R] [IsLocalRing S] [IsNoetherianRing S] [IsLocalHom (algebraMap R S)]
    [Module.Flat R S] [IsRegularLocalRing (S ⧸ (maximalIdeal R).map (algebraMap R S))] :
    IsRegularLocalRing S := by
  refine IsRegularLocalRing.of_spanFinrank_maximalIdeal_le S ?_
  have : (maximalIdeal S).LiesOver (maximalIdeal R) := ⟨(maximalIdeal_comap (algebraMap R S)).symm⟩
  have h1 := Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown (maximalIdeal R)
    (maximalIdeal S)
  rw [map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective] at h1
  have h2 := (isRegularLocalRing_iff R).mp inferInstance
  have h3 := (isRegularLocalRing_iff (S ⧸ (maximalIdeal R).map (algebraMap R S))).mp inferInstance
  rw [← maximalIdeal_height_eq_ringKrullDim] at h2 h3
  have h2' : ((maximalIdeal R).spanFinrank : ℕ∞) = (maximalIdeal R).height := by exact_mod_cast h2
  have h3' : ((maximalIdeal (S ⧸ (maximalIdeal R).map (algebraMap R S))).spanFinrank : ℕ∞) =
      (maximalIdeal (S ⧸ (maximalIdeal R).map (algebraMap R S))).height := by exact_mod_cast h3
  rw [← maximalIdeal_height_eq_ringKrullDim, h1, ← h2', ← h3']
  exact_mod_cast spanFinrank_maximalIdeal_le R S

/-! ## The multiplicity of a radicial point -/

section Radicial

variable {k : Type*} [Field k] {K : Type*} [Field K] [Algebra k K] {k' : Type*} [Field k']
  [Algebra k k'] [IsPurelyInseparable k k']

/-- In `K ⊗ k'`, `k'/k` purely inseparable, some power `x^{q^n}` of every `x` lies in `K`. -/
theorem exists_pow_eq_algebraMap (q : ℕ) [ExpChar k q] (x : K ⊗[k] k') :
    ∃ (n : ℕ) (c : K), x ^ q ^ n = algebraMap K (K ⊗[k] k') c := by
  have : Nontrivial (K ⊗[k] k') := inferInstance
  have : ExpChar (K ⊗[k] k') q := expChar_of_injective_algebraMap
    (algebraMap k (K ⊗[k] k')).injective q
  induction x using TensorProduct.inductionOn with
  | tmul a b =>
    obtain ⟨n, r, hr⟩ := IsPurelyInseparable.pow_mem k q b
    refine ⟨n, r • a ^ q ^ n, ?_⟩
    rw [Algebra.TensorProduct.tmul_pow, ← hr, Algebra.algebraMap_eq_smul_one, ← smul_tmul]
    rfl
  | add x y hx hy =>
    obtain ⟨n, c, hc⟩ := hx
    obtain ⟨m, d, hd⟩ := hy
    refine ⟨n + m, c ^ q ^ m + d ^ q ^ n, ?_⟩
    rw [add_pow_expChar_pow, map_add, map_pow, map_pow, ← hc, ← hd, ← pow_mul, ← pow_mul,
      ← pow_add, ← pow_add, add_comm m n]

variable [IsAlgClosed K]

/-- If `K` is algebraically closed, every element of `K ⊗ k'` is a scalar plus a nilpotent. -/
theorem exists_isNilpotent_sub (x : K ⊗[k] k') :
    ∃ d : K, IsNilpotent (x - algebraMap K (K ⊗[k] k') d) := by
  obtain ⟨q, _⟩ := ExpChar.exists k
  have : ExpChar (K ⊗[k] k') q := expChar_of_injective_algebraMap
    (algebraMap k (K ⊗[k] k')).injective q
  obtain ⟨n, c, hc⟩ := exists_pow_eq_algebraMap q x
  have hq : 0 < q ^ n := pow_pos (expChar_pos k q) n
  obtain ⟨d, rfl⟩ := IsAlgClosed.exists_pow_nat_eq c hq
  refine ⟨d, q ^ n, ?_⟩
  rw [sub_pow_expChar_pow, hc, map_pow, sub_self]

/-- 3ULFIl_2Wis-4156 (1:09:16) [ex] For `k'/k` purely inseparable and `K` algebraically closed,
`Spec (K ⊗ k')` is a single point: `K ⊗ k'` is a local ring. -/
@[buffalo "3ULFIl_2Wis-4156"]
theorem isLocalRing_tensor : IsLocalRing (K ⊗[k] k') := by
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun x ↦ ?_
  obtain ⟨d, hd⟩ := exists_isNilpotent_sub x
  by_cases h : d = 0
  · right
    rw [h, map_zero, sub_zero] at hd
    exact hd.isUnit_one_sub
  · left
    have h1 : IsUnit (algebraMap K (K ⊗[k] k') d) := (IsUnit.mk0 d h).map _
    have h2 := hd.isUnit_add_left_of_commute h1 (Commute.all _ _)
    rwa [add_sub_cancel] at h2

/-- 3ULFIl_2Wis-4156 (1:09:16) [ex] The maximal ideal of `K ⊗ k'` consists of nilpotents, and it is
the only prime ideal. -/
@[buffalo "3ULFIl_2Wis-4156"]
theorem isNilpotent_of_not_isUnit {x : K ⊗[k] k'} (hx : ¬ IsUnit x) : IsNilpotent x := by
  obtain ⟨d, hd⟩ := exists_isNilpotent_sub x
  by_cases h : d = 0
  · rwa [h, map_zero, sub_zero] at hd
  · have h1 : IsUnit (algebraMap K (K ⊗[k] k') d) := (IsUnit.mk0 d h).map _
    have h2 := hd.isUnit_add_left_of_commute h1 (Commute.all _ _)
    rw [add_sub_cancel] at h2
    exact (hx h2).elim

theorem eq_maximalIdeal_of_isPrime (P : Ideal (K ⊗[k] k')) [hP : P.IsPrime] :
    letI := isLocalRing_tensor (k := k) (K := K) (k' := k')
    P = maximalIdeal (K ⊗[k] k') := by
  let _ := isLocalRing_tensor (k := k) (K := K) (k' := k')
  refine le_antisymm (le_maximalIdeal hP.ne_top) fun x hx ↦ ?_
  obtain ⟨n, hn⟩ := isNilpotent_of_not_isUnit ((mem_maximalIdeal x).mp hx)
  exact hP.mem_of_pow_mem n (hn ▸ P.zero_mem)

/-- 3ULFIl_2Wis-4156 (1:09:16) [ex] **If `k'/k` is purely inseparable of degree `n` and `K` is
algebraically closed, the artinian local ring `K ⊗ k'` has length `n`**, the multiplicity of the
point. -/
@[buffalo "3ULFIl_2Wis-4156"]
theorem length_tensor_of_purelyInseparable [FiniteDimensional k k'] :
    IsArtinianRing (K ⊗[k] k') ∧
      Module.length (K ⊗[k] k') (K ⊗[k] k') = Module.finrank k k' := by
  let _ := isLocalRing_tensor (k := k) (K := K) (k' := k')
  refine ⟨IsArtinianRing.of_finite K _, ?_⟩
  have : Nontrivial (K ⊗[k] k') := inferInstance
  have hloc : IsLocalHom (algebraMap K (K ⊗[k] k')) := inferInstance
  have h1 := IsLocalRing.length_restrictScalars K (K ⊗[k] k') (K ⊗[k] k')
  have hsurj : Function.Surjective
      (algebraMap (ResidueField K) (ResidueField (K ⊗[k] k'))) := fun y ↦ by
    obtain ⟨x, rfl⟩ := residue_surjective y
    obtain ⟨d, hd⟩ := exists_isNilpotent_sub x
    refine ⟨residue K d, ?_⟩
    have h2 : residue (K ⊗[k] k') (x - algebraMap K _ d) = 0 :=
      (hd.map (residue (K ⊗[k] k'))).eq_zero
    rw [map_sub, sub_eq_zero] at h2
    rw [h2]
    rfl
  have h3 : Module.length (ResidueField K) (ResidueField (K ⊗[k] k')) = 1 := by
    rw [Module.length_eq_of_surjective hsurj, Module.length_eq_one]
  rw [h3, mul_one, Module.length_eq_finrank, Module.finrank_baseChange] at h1
  exact h1.symm

/-- 3ULFIl_2Wis-4156 (1:09:16) [ex] If `n > 1`, the point carries non-zero nilpotents. -/
@[buffalo "3ULFIl_2Wis-4156"]
theorem exists_isNilpotent_ne_zero (h : 1 < Module.finrank k k') :
    ∃ x : K ⊗[k] k', x ≠ 0 ∧ IsNilpotent x := by
  by_contra hno
  push Not at hno
  have h1 : Module.finrank K (K ⊗[k] k') ≤ 1 := by
    refine finrank_le_one (1 : K ⊗[k] k') fun x ↦ ?_
    obtain ⟨d, hd⟩ := exists_isNilpotent_sub x
    refine ⟨d, ?_⟩
    have h2 : x - algebraMap K (K ⊗[k] k') d = 0 := by
      by_contra h3
      exact hno _ h3 hd
    rw [← Algebra.algebraMap_eq_smul_one, sub_eq_zero.mp h2]
  rw [Module.finrank_baseChange] at h1
  omega

end Radicial

/-! ## Finite locally free morphisms -/

section LocallyFree

open CategoryTheory AlgebraicGeometry

universe u

/-- _lTf_L0yvrU-30944 (8:35:44) [prop] **A morphism of schemes `f : X → S` is finite locally free
iff it is finite, flat and of finite presentation.** Finite locally free: `f` is affine and
`Γ(f⁻¹ U)` is a finite projective module over `Γ(U)` for every affine open `U` of `S`. -/
@[buffalo "_lTf_L0yvrU-30944"]
theorem finite_locally_free_iff {X S : Scheme.{u}} (f : X ⟶ S) :
    (IsFinite f ∧ Flat f ∧ LocallyOfFinitePresentation f) ↔
      IsAffineHom f ∧ ∀ U : S.Opens, IsAffineOpen U →
        letI := (f.app U).hom.toAlgebra
        Module.Finite Γ(S, U) Γ(X, f ⁻¹ᵁ U) ∧ Module.Projective Γ(S, U) Γ(X, f ⁻¹ᵁ U) := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨inferInstance, fun U hU ↦ ?_⟩
    have h4 := f.flat_appLE hU (hU.preimage f) le_rfl
    have h5 := f.finitePresentation_appLE hU (hU.preimage f) le_rfl
    rw [Scheme.Hom.appLE_eq_app] at h4 h5
    let _ := (f.app U).hom.toAlgebra
    have h6 : Module.Finite Γ(S, U) Γ(X, f ⁻¹ᵁ U) := f.finite_app U hU
    have h7 : Module.Flat Γ(S, U) Γ(X, f ⁻¹ᵁ U) := h4
    have h8 : Algebra.FinitePresentation Γ(S, U) Γ(X, f ⁻¹ᵁ U) := h5
    have h9 := Module.FinitePresentation.of_finite_of_finitePresentation Γ(S, U) Γ(X, f ⁻¹ᵁ U)
    exact ⟨h6, Module.Flat.projective_of_finitePresentation⟩
  · rintro ⟨h1, h2⟩
    have key : ∀ {U : S.Opens} {V : X.Opens} (e : V ≤ f ⁻¹ᵁ U),
        f.appLE U V e = f.app U ≫ (𝟙 X : X ⟶ X).appLE (f ⁻¹ᵁ U) V e := fun e ↦ by
      rw [Scheme.Hom.app_eq_appLE]
      refine Eq.trans ?_ (Scheme.Hom.appLE_comp_appLE (𝟙 X) f _ _ _ le_rfl e).symm
      simp only [Category.id_comp]
    refine ⟨⟨fun U hU ↦ (h2 U hU).1⟩, ⟨fun {U} hU {V} hV e ↦ ?_⟩, ⟨fun {U} hU {V} hV e ↦ ?_⟩⟩
    · let _ := (f.app U).hom.toAlgebra
      obtain ⟨h3, h4⟩ := h2 U hU
      have h5 : (f.app U).hom.Flat := (inferInstance : Module.Flat Γ(S, U) Γ(X, f ⁻¹ᵁ U))
      rw [key e, CommRingCat.hom_comp]
      exact RingHom.Flat.comp h5 ((𝟙 X : X ⟶ X).flat_appLE (hU.preimage f) hV e)
    · let _ := (f.app U).hom.toAlgebra
      obtain ⟨h3, h4⟩ := h2 U hU
      have h6 := Module.finitePresentation_of_projective Γ(S, U) Γ(X, f ⁻¹ᵁ U)
      have h5 : (f.app U).hom.FinitePresentation :=
        (inferInstance : Algebra.FinitePresentation Γ(S, U) Γ(X, f ⁻¹ᵁ U))
      rw [key e, CommRingCat.hom_comp]
      exact RingHom.FinitePresentation.comp
        ((𝟙 X : X ⟶ X).finitePresentation_appLE (hU.preimage f) hV e) h5

end LocallyFree

end Buffalo.Groupes.Part03
