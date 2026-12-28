/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.AlgebraicGeometry.AGPart03a
public import Buffalo.AlgebraicGeometry.AGPart03c
public import Mathlib.CategoryTheory.Limits.FintypeCat
public import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.RingTheory.PolynomialAlgebra
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Grothendieck.Attr

/-!
# Buffalo, algebraic geometry, part 03: fibres over generic points, constant groups

* `Spec (L ⊗_k M)` is infinite for two transcendental extensions `L`, `M` of `k`;
* the points of `Spec (K(U) ⊗_K K(V))`: the plane and the irreducible curves other than the lines
  `U = λ`, `V = λ`;
* `I ↦ I_K` preserves finite limits.

## References

* the Buffalo lectures on algebraic geometry (1973), 12 June 1973, video `51wmmpHand0`,
  9:19:22 and 9:35:42, and 13 June 1973, video `thSz9ZHDK9o`, 0:22:49
  (`docs/buffalo-ag/index.tex`)
-/

@[expose] public section

open Polynomial TensorProduct CategoryTheory Limits Opposite

universe u v

namespace Buffalo.AG.Part03

noncomputable section

/-! ### Two transcendental extensions -/

section Transcendental

variable {k L M : Type*} [Field k] [Field L] [Field M] [Algebra k L] [Algebra k M]

/-- If `t ∈ L` and `u ∈ M` are transcendental over `k`, then `t ⊗ 1 - 1 ⊗ u` is not a unit of
`L ⊗_k M`: its image in the nonzero ring `L ⊗_{k(X)} M` is zero. -/
theorem not_isUnit_sub {t : L} {u : M} (ht : Transcendental k t) (hu : Transcendental k u) :
    ¬ IsUnit (t ⊗ₜ[k] (1 : M) - (1 : L) ⊗ₜ[k] u) := by
  let F := FractionRing k[X]
  let gt : F →+* L := IsFractionRing.lift (g := (aeval t : k[X] →ₐ[k] L).toRingHom)
    (transcendental_iff_injective.1 ht)
  let gu : F →+* M := IsFractionRing.lift (g := (aeval u : k[X] →ₐ[k] M).toRingHom)
    (transcendental_iff_injective.1 hu)
  have ht' : ∀ p : k[X], gt (algebraMap k[X] F p) = aeval t p := fun p =>
    IsFractionRing.lift_algebraMap _ p
  have hu' : ∀ p : k[X], gu (algebraMap k[X] F p) = aeval u p := fun p =>
    IsFractionRing.lift_algebraMap _ p
  let : Algebra F L := gt.toAlgebra
  let : Algebra F M := gu.toAlgebra
  have : IsScalarTower k F L := .of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply k k[X] F]
    exact ((ht' _).trans (aeval_C t x)).symm
  have : IsScalarTower k F M := .of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply k k[X] F]
    exact ((hu' _).trans (aeval_C u x)).symm
  let f := Algebra.TensorProduct.mapOfCompatibleSMul F k k L M
  intro h
  have h1 := h.map f
  have h2 : f (t ⊗ₜ[k] (1 : M) - (1 : L) ⊗ₜ[k] u) = 0 := by
    rw [map_sub, sub_eq_zero]
    change t ⊗ₜ[F] (1 : M) = (1 : L) ⊗ₜ[F] u
    have e1 : t = algebraMap k[X] F X • (1 : L) := by
      rw [Algebra.smul_def, mul_one]
      exact ((ht' X).trans (aeval_X t)).symm
    have e2 : u = algebraMap k[X] F X • (1 : M) := by
      rw [Algebra.smul_def, mul_one]
      exact ((hu' X).trans (aeval_X u)).symm
    conv_lhs => rw [e1]
    conv_rhs => rw [e2]
    exact TensorProduct.smul_tmul _ _ _
  rw [h2] at h1
  exact not_isUnit_zero h1

/-- 51wmmpHand0-33562 (9:19:22) [ex] If `κ(x) = L` and `κ(y) = M` are transcendental over
`κ(s) = k` (they contain a transcendental element), the fibre `Spec (L ⊗_k M)` of
`X ×_S Y → X × Y` is infinite: for `t`, `u` transcendental, it contains a point on each of the
curves `u = t^n`, and these points are distinct. (`ex_33562` is the case where one of the two
extensions is trivial.) -/
@[buffalo "51wmmpHand0-33562"]
theorem ex_33562_transcendental (hL : Algebra.Transcendental k L)
    (hM : Algebra.Transcendental k M) : Infinite (PrimeSpectrum (L ⊗[k] M)) := by
  obtain ⟨t, ht⟩ := hL
  obtain ⟨u, hu⟩ := hM
  have hpow : ∀ n : ℕ, Transcendental k (t ^ (n + 1)) := fun n => ht.pow n.succ_pos
  have hex : ∀ n : ℕ, ∃ P : PrimeSpectrum (L ⊗[k] M),
      (t ^ (n + 1)) ⊗ₜ[k] (1 : M) - (1 : L) ⊗ₜ[k] u ∈ P.asIdeal := fun n => by
    obtain ⟨m, hm, h⟩ := exists_max_ideal_of_mem_nonunits (not_isUnit_sub (hpow n) hu)
    exact ⟨⟨m, hm.isPrime⟩, h⟩
  choose P hP using hex
  refine Infinite.of_injective P fun n m hnm => ?_
  by_contra hne
  have h1 := hP m
  rw [← hnm] at h1
  have h2 := (P n).asIdeal.sub_mem (hP n) h1
  rw [sub_sub_sub_cancel_right, ← TensorProduct.sub_tmul] at h2
  have h3 : t ^ (n + 1) - t ^ (m + 1) ≠ 0 := by
    intro h
    refine ht ⟨X ^ (n + 1) - X ^ (m + 1), ?_, ?_⟩
    · intro h4
      have h5 := congrArg (fun q : k[X] => q.coeff (n + 1)) h4
      simp only [coeff_sub, coeff_X_pow, coeff_zero] at h5
      rw [ite_eq_left trivial, ite_eq_right (by omega), sub_zero] at h5
      exact one_ne_zero h5
    · rw [map_sub, map_pow, map_pow, aeval_X, h]
  refine (P n).isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h2 ?_)
  exact (isUnit_iff_ne_zero.2 h3).map
    (Algebra.TensorProduct.includeLeft : L →ₐ[k] L ⊗[k] M)

end Transcendental

/-! ### The fibre of the plane over the pair of generic points -/

section TensorLocalization

variable (k A B L M : Type*) [Field k] [CommRing A] [IsDomain A] [CommRing B] [IsDomain B]
  [Algebra k A] [Algebra k B] [Field L] [Field M] [Algebra k L] [Algebra k M] [Algebra A L]
  [Algebra B M] [IsScalarTower k A L] [IsScalarTower k B M] [IsFractionRing A L]
  [IsFractionRing B M]

/-- The homomorphism `A ⊗_k B → Frac A ⊗_k Frac B`. -/
def tensorFrac : A ⊗[k] B →ₐ[k] L ⊗[k] M :=
  Algebra.TensorProduct.map (IsScalarTower.toAlgHom k A L) (IsScalarTower.toAlgHom k B M)

/-- The multiplicative subset of the `a ⊗ b`, `a, b ≠ 0`. -/
def tensorNonzero : Submonoid (A ⊗[k] B) where
  carrier := {t | ∃ a b, a ≠ 0 ∧ b ≠ 0 ∧ t = a ⊗ₜ b}
  one_mem' := ⟨1, 1, one_ne_zero, one_ne_zero, rfl⟩
  mul_mem' := by
    rintro _ _ ⟨a, b, ha, hb, rfl⟩ ⟨a', b', ha', hb', rfl⟩
    exact ⟨a * a', b * b', mul_ne_zero ha ha', mul_ne_zero hb hb',
      Algebra.TensorProduct.tmul_mul_tmul _ _ _ _⟩

/-- `Frac A ⊗_k Frac B` is the localization of `A ⊗_k B` with respect to the `a ⊗ b`, `a, b ≠ 0`. -/
theorem isLocalization_tensorFrac :
    @IsLocalization _ _ (tensorNonzero k A B) (L ⊗[k] M) _ (tensorFrac k A B L M).toAlgebra := by
  let := (tensorFrac k A B L M).toAlgebra
  have hL := IsFractionRing.injective A L
  have hM := IsFractionRing.injective B M
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, a, b, ha, hb, rfl⟩
    have h1 : IsUnit (algebraMap A L a) := isUnit_iff_ne_zero.2 fun h =>
      ha (hL (h.trans (map_zero _).symm))
    have h2 : IsUnit (algebraMap B M b) := isUnit_iff_ne_zero.2 fun h =>
      hb (hM (h.trans (map_zero _).symm))
    have h3 := (h1.map (Algebra.TensorProduct.includeLeft : L →ₐ[k] L ⊗[k] M)).mul
      (h2.map (Algebra.TensorProduct.includeRight : M →ₐ[k] L ⊗[k] M))
    rw [Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul] at h3
    exact h3
  · intro z
    induction z with
    | tmul x y =>
      obtain ⟨a, s, hs, rfl⟩ := IsFractionRing.div_surjective (A := A) x
      obtain ⟨b, t, ht, rfl⟩ := IsFractionRing.div_surjective (A := B) y
      have hs0 := nonZeroDivisors.ne_zero hs
      have ht0 := nonZeroDivisors.ne_zero ht
      refine ⟨(a ⊗ₜ b, ⟨s ⊗ₜ t, s, t, hs0, ht0, rfl⟩), ?_⟩
      change ((algebraMap A L a / algebraMap A L s) ⊗ₜ[k] (algebraMap B M b / algebraMap B M t)) *
        (algebraMap A L s ⊗ₜ[k] algebraMap B M t) = algebraMap A L a ⊗ₜ[k] algebraMap B M b
      rw [Algebra.TensorProduct.tmul_mul_tmul,
        div_mul_cancel₀ _ fun h => hs0 (hL (h.trans (map_zero _).symm)),
        div_mul_cancel₀ _ fun h => ht0 (hM (h.trans (map_zero _).symm))]
    | add z w hz hw =>
      obtain ⟨⟨a, s⟩, hz⟩ := hz
      obtain ⟨⟨b, t⟩, hw⟩ := hw
      refine ⟨(a * t.val + b * s.val, s * t), ?_⟩
      change z * algebraMap _ _ s.val = algebraMap _ _ a at hz
      change w * algebraMap _ _ t.val = algebraMap _ _ b at hw
      change (z + w) * algebraMap _ _ (s.val * t.val) = algebraMap _ _ (a * t.val + b * s.val)
      rw [map_add, map_mul, map_mul, map_mul, ← hz, ← hw]
      ring
  · intro x y h
    have h1 : Function.Injective (tensorFrac k A B L M) :=
      TensorProduct.map_injective_of_flat_flat (IsScalarTower.toAlgHom k A L).toLinearMap
        (IsScalarTower.toAlgHom k B M).toLinearMap hL hM
    exact ⟨1, by rw [h1 h]⟩

/-- The points of `Spec (Frac A ⊗_k Frac B)` are the prime ideals of `A ⊗_k B` that contain no
`a ⊗ b` with `a, b ≠ 0`. -/
theorem comap_tensorFrac :
    Function.Injective (PrimeSpectrum.comap (tensorFrac k A B L M).toRingHom) ∧
      ∀ P : PrimeSpectrum (A ⊗[k] B),
        P ∈ Set.range (PrimeSpectrum.comap (tensorFrac k A B L M).toRingHom) ↔
          ∀ a b, a ≠ 0 → b ≠ 0 → a ⊗ₜ b ∉ P.asIdeal := by
  let := (tensorFrac k A B L M).toAlgebra
  have := isLocalization_tensorFrac k A B L M
  refine ⟨PrimeSpectrum.localization_comap_injective (L ⊗[k] M) (tensorNonzero k A B),
    fun P => ?_⟩
  have h1 := PrimeSpectrum.localization_comap_range (L ⊗[k] M) (tensorNonzero k A B)
  refine (Set.ext_iff.1 h1 P).trans ?_
  refine Set.disjoint_left.trans ⟨fun h a b ha hb => h ⟨a, b, ha, hb, rfl⟩, ?_⟩
  rintro h _ ⟨a, b, ha, hb, rfl⟩
  exact h a b ha hb

end TensorLocalization

section Plane

variable {A : Type*} [CommRing A] [IsDomain A] [IsPrincipalIdealRing A]

/-- A nonzero prime ideal of `A[X]`, `A` principal, that contains no nonzero constant is generated
by an irreducible polynomial. -/
theorem exists_irreducible_of_isPrime (P : Ideal A[X]) [hP : P.IsPrime] (h0 : P ≠ ⊥)
    (hc : ∀ a : A, a ≠ 0 → C a ∉ P) : ∃ f, Irreducible f ∧ P = Ideal.span {f} := by
  let L := FractionRing A
  obtain ⟨f, hfP, hf⟩ := hP.exists_mem_prime_of_ne_bot h0
  have hd : f.natDegree ≠ 0 := by
    intro h
    obtain ⟨a, rfl⟩ := natDegree_eq_zero.1 h
    exact hc a (fun ha => hf.ne_zero (by rw [ha, map_zero])) hfP
  have hprim : f.IsPrimitive := hf.irreducible.isPrimitive hd
  have hfL : Irreducible (f.map (algebraMap A L)) :=
    (hprim.irreducible_iff_irreducible_map_fraction_map (K := L)).1 hf.irreducible
  refine ⟨f, hf.irreducible, le_antisymm (fun g hg => ?_) ?_⟩
  · rw [Ideal.mem_span_singleton]
    by_contra hfg
    have h1 : ¬ f.map (algebraMap A L) ∣ g.map (algebraMap A L) := fun h =>
      hfg (hprim.dvd_of_fraction_map_dvd_fraction_map h)
    obtain ⟨a, b, hab⟩ := (hfL.coprime_iff_not_dvd).2 h1
    obtain ⟨s, hs, ha⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors A) a
    obtain ⟨t, ht, hb⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors A) b
    set a' := IsLocalization.integerNormalization (nonZeroDivisors A) a
    set b' := IsLocalization.integerNormalization (nonZeroDivisors A) b
    have h2 : C t * a' * f + C s * b' * g = C (s * t) := by
      apply map_injective _ (IsFractionRing.injective A L)
      rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_mul,
        Polynomial.map_mul, map_C, map_C, map_C, ha, hb, Algebra.smul_def, Algebra.smul_def,
        Polynomial.algebraMap_apply, Polynomial.algebraMap_apply, map_mul, map_mul]
      linear_combination C (algebraMap A L s) * C (algebraMap A L t) * hab
    refine hc (s * t) (mul_ne_zero (nonZeroDivisors.ne_zero hs) (nonZeroDivisors.ne_zero ht)) ?_
    rw [← h2]
    exact P.add_mem (P.mul_mem_left _ hfP) (P.mul_mem_left _ hg)
  · exact (Ideal.span_singleton_le_iff_mem _).2 hfP

/-- An irreducible divisor in a domain of a product of linear factors is one of the factors, up to
a unit. -/
theorem exists_associated_of_dvd {K R : Type*} [Field K] [IsAlgClosed K] [CommRing R] [IsDomain R]
    (φ : K[X] →+* R) (hφ : ∀ c, Irreducible (φ (X - C c))) {f : R} (hf : Prime f) {p : K[X]}
    (hp : p ≠ 0) (h : f ∣ φ p) : ∃ c, Associated f (φ (X - C c)) := by
  rw [(IsAlgClosed.splits p).eq_prod_roots, map_mul, map_multiset_prod, Multiset.map_map] at h
  rcases hf.dvd_or_dvd h with h | h
  · refine absurd (isUnit_of_dvd_unit h ?_) hf.not_isUnit
    exact (isUnit_C.2 (isUnit_iff_ne_zero.2 (leadingCoeff_ne_zero.2 hp))).map φ
  · obtain ⟨c, -, hc⟩ := hf.exists_mem_multiset_map_dvd h
    exact ⟨c, hf.irreducible.associated_of_dvd (hφ c) hc⟩

variable (K : Type*) [Field K]

/-- The homomorphism `K[U][V] → K(U) ⊗_K K(V)`, `U ↦ U ⊗ 1`, `V ↦ 1 ⊗ V`. -/
def planeToGenericFibre : K[X][X] →+* FractionRing K[X] ⊗[K] FractionRing K[X] :=
  (tensorFrac K K[X] K[X] (FractionRing K[X]) (FractionRing K[X])).toRingHom.comp
    (polyEquivTensor K K[X]).toRingEquiv.toRingHom

theorem planeToGenericFibre_C_mul_map (p q : K[X]) :
    planeToGenericFibre K (C p * q.map C) =
      algebraMap _ (FractionRing K[X]) p ⊗ₜ algebraMap _ (FractionRing K[X]) q := by
  have h : polyEquivTensor K K[X] (C p * q.map C) = p ⊗ₜ q := by
    rw [← AlgEquiv.eq_symm_apply, polyEquivTensor_symm_apply_tmul_eq_smul, smul_eq_C_mul]
    rfl
  exact congrArg (tensorFrac K K[X] K[X] (FractionRing K[X]) (FractionRing K[X])) h

/-- 51wmmpHand0-34542 (9:35:42) [ex] The points of the fibre `Spec (K(U) ⊗_K K(V))` of
`Spec K[U, V]` over the pair `(η, η)` of generic points, for `K` algebraically closed: as points
of the plane, they are the generic point `(0)` and the generic points `(f)` of the irreducible
curves `f = 0` which are neither of the form `U = c` nor `V = c`. -/
@[buffalo "51wmmpHand0-34542"]
theorem ex_34542_points [IsAlgClosed K] :
    Function.Injective (PrimeSpectrum.comap (planeToGenericFibre K)) ∧
      ∀ P : PrimeSpectrum K[X][X], P ∈ Set.range (PrimeSpectrum.comap (planeToGenericFibre K)) ↔
        P.asIdeal = ⊥ ∨ ∃ f : K[X][X], Irreducible f ∧ P.asIdeal = Ideal.span {f} ∧
          ∀ c : K, ¬ Associated f (C (X - C c)) ∧ ¬ Associated f (X - C (C c)) := by
  let e := (polyEquivTensor K K[X]).toRingEquiv
  let ρ := (tensorFrac K K[X] K[X] (FractionRing K[X]) (FractionRing K[X])).toRingHom
  obtain ⟨h1, h2⟩ := comap_tensorFrac K K[X] K[X] (FractionRing K[X]) (FractionRing K[X])
  have hcomp : ∀ Q, PrimeSpectrum.comap (planeToGenericFibre K) Q =
      PrimeSpectrum.comapEquiv e.symm (PrimeSpectrum.comap ρ Q) := fun _ => rfl
  refine ⟨fun Q Q' h => h1 ((PrimeSpectrum.comapEquiv e.symm).injective ?_), fun P => ?_⟩
  · rw [← hcomp, ← hcomp, h]
  have hrange : P ∈ Set.range (PrimeSpectrum.comap (planeToGenericFibre K)) ↔
      ∀ p q : K[X], p ≠ 0 → q ≠ 0 → C p * q.map C ∉ P.asIdeal := by
    have h3 := h2 ((PrimeSpectrum.comapEquiv e.symm).symm P)
    have h4 : P ∈ Set.range (PrimeSpectrum.comap (planeToGenericFibre K)) ↔
        (PrimeSpectrum.comapEquiv e.symm).symm P ∈ Set.range (PrimeSpectrum.comap ρ) := by
      constructor
      · rintro ⟨Q, rfl⟩
        exact ⟨Q, ((PrimeSpectrum.comapEquiv e.symm).symm_apply_eq.2 (hcomp Q)).symm⟩
      · rintro ⟨Q, hQ⟩
        exact ⟨Q, (hcomp Q).trans ((PrimeSpectrum.comapEquiv e.symm).eq_symm_apply.1 hQ)⟩
    refine h4.trans (h3.trans (forall₂_congr fun p q => imp_congr_right fun _ =>
      imp_congr_right fun _ => not_congr ?_))
    have h5 : e.symm (p ⊗ₜ q) = C p * q.map C := by
      refine (polyEquivTensor_symm_apply_tmul_eq_smul K K[X] p q).trans ?_
      rw [smul_eq_C_mul]
      rfl
    rw [← h5]
    rfl
  rw [hrange]
  constructor
  · intro h
    refine or_iff_not_imp_left.2 fun h0 => ?_
    have := P.isPrime
    obtain ⟨f, hf, hPf⟩ := exists_irreducible_of_isPrime P.asIdeal h0 fun p hp hpP => by
      refine h p 1 hp one_ne_zero ?_
      rwa [Polynomial.map_one, mul_one]
    refine ⟨f, hf, hPf, fun c => ⟨fun ha => ?_, fun ha => ?_⟩⟩
    · refine h (X - C c) 1 (X_sub_C_ne_zero c) one_ne_zero ?_
      rw [Polynomial.map_one, mul_one, hPf]
      exact Ideal.mem_span_singleton.2 ha.dvd
    · refine h 1 (X - C c) one_ne_zero (X_sub_C_ne_zero c) ?_
      rw [map_one, one_mul, hPf, Polynomial.map_sub, map_X, map_C]
      exact Ideal.mem_span_singleton.2 ha.dvd
  · rintro (h0 | ⟨f, hf, hPf, hc⟩) p q hp hq hpq
    · rw [h0, Ideal.mem_bot, mul_eq_zero, C_eq_zero,
        Polynomial.map_eq_zero_iff (C_injective)] at hpq
      exact hpq.elim hp hq
    · rw [hPf, Ideal.mem_span_singleton] at hpq
      have hf' : Prime f := hf.prime
      rcases hf'.dvd_or_dvd hpq with h | h
      · obtain ⟨c, h1⟩ := exists_associated_of_dvd (C : K[X] →+* K[X][X])
          (fun c => (prime_C_iff.2 (prime_X_sub_C c)).irreducible) hf' hp h
        exact (hc c).1 h1
      · have hφ : ∀ c : K, mapRingHom (C : K →+* K[X]) (X - C c) = X - C (C c) := fun c => by
          rw [coe_mapRingHom, Polynomial.map_sub, map_X, map_C]
        obtain ⟨c, h1⟩ := exists_associated_of_dvd (mapRingHom (C : K →+* K[X]))
          (fun c => by rw [hφ]; exact irreducible_X_sub_C _) hf' hq h
        rw [hφ] at h1
        exact (hc c).2 h1

end Plane

/-! ### Constant schemes and finite limits -/

section Constant

variable (K : Type u) [Field K] {R : Type v} [CommRing R] [Algebra K R]

/-- A finite family of orthogonal idempotents of sum `1` in a `K`-algebra `R` defines a
homomorphism `K^P → R`. -/
def piLift {P : Type*} [Fintype P] (E : P → R) (h1 : ∑ p, E p = 1)
    (h2 : ∀ p q, p ≠ q → E p * E q = 0) : (P → K) →ₐ[K] R :=
  have hid : ∀ p, E p * E p = E p := fun p => by
    conv_rhs => rw [← mul_one (E p), ← h1, Finset.mul_sum]
    exact (Finset.sum_eq_single p (fun q _ hq => h2 p q hq.symm) (by simp)).symm
  AlgHom.ofLinearMap
    { toFun := fun x => ∑ p, x p • E p
      map_add' := fun x y => by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c x => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply] }
    (by simpa using h1)
    (fun x y => by
      change ∑ p, (x p * y p) • E p = (∑ p, x p • E p) * ∑ p, y p • E p
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum, Finset.sum_eq_single p (fun q _ hq => ?_) (by simp),
        smul_mul_smul_comm, hid]
      rw [smul_mul_smul_comm, h2 p q hq.symm, smul_zero])

theorem piLift_apply {P : Type*} [Fintype P] (E : P → R) (h1 : ∑ p, E p = 1)
    (h2 : ∀ p q, p ≠ q → E p * E q = 0) (x : P → K) :
    piLift K E h1 h2 x = ∑ p, x p • E p := rfl

/-- The homomorphism `K^J → K^I`, `x ↦ x ∘ f`, defined by a map `f : I → J`. -/
def piComap {I J : Type*} (f : I → J) : (J → K) →ₐ[K] (I → K) :=
  AlgHom.pi fun i => Pi.evalAlgHom K _ (f i)

variable {K} in
theorem algHom_pi_ext {I : Type*} [Finite I] [DecidableEq I] {φ ψ : (I → K) →ₐ[K] R}
    (h : ∀ i, φ (Pi.single i 1) = ψ (Pi.single i 1)) : φ = ψ := by
  have := Fintype.ofFinite I
  refine AlgHom.ext fun x => ?_
  have hx : x = ∑ i, x i • (Pi.single i 1 : I → K) := by
    conv_lhs => rw [← Finset.univ_sum_single x]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  rw [hx, map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, map_smul, h]

theorem single_mul_single_of_ne {T : Type*} [DecidableEq T] {i i' : T} (hi : i ≠ i') :
    (Pi.single i 1 * Pi.single i' 1 : T → K) = 0 := by
  ext t
  by_cases ht : t = i
  · subst ht
    rw [Pi.mul_apply, Pi.single_eq_of_ne hi, mul_zero, Pi.zero_apply]
  · rw [Pi.mul_apply, Pi.single_eq_of_ne ht, zero_mul, Pi.zero_apply]

theorem single_mul_piComap {T L : Type*} [DecidableEq T] [DecidableEq L] (m : T → L) (t : T) :
    (Pi.single t 1 * piComap K m (Pi.single (m t) 1) : T → K) = Pi.single t 1 := by
  ext s
  change (Pi.single t 1 : T → K) s * (Pi.single (m t) 1 : L → K) (m s) = _
  by_cases hs : s = t
  · subst hs
    rw [Pi.single_eq_same, Pi.single_eq_same, mul_one]
  · rw [Pi.single_eq_of_ne hs, zero_mul]

/-- If `P` is the fibre product of the finite sets `I`, `J` over `L`, then `K^P` is the amalgamated
sum of the `K`-algebras `K^I` and `K^J` over `K^L`. -/
theorem existsUnique_piComap {I J L P : Type*} [Finite I] [Finite J] [Finite L] [Finite P]
    {f : I → L} {g : J → L} {a : P → I} {b : P → J}
    (hP : ∀ i j, f i = g j → ∃! p, a p = i ∧ b p = j) (hab : ∀ p, f (a p) = g (b p))
    (φ : (I → K) →ₐ[K] R) (ψ : (J → K) →ₐ[K] R)
    (h : φ.comp (piComap K f) = ψ.comp (piComap K g)) :
    ∃! χ : (P → K) →ₐ[K] R, χ.comp (piComap K a) = φ ∧ χ.comp (piComap K b) = ψ := by
  classical
  have := Fintype.ofFinite I
  have := Fintype.ofFinite J
  have := Fintype.ofFinite L
  have := Fintype.ofFinite P
  let e : I → R := fun i => φ (Pi.single i 1)
  let e' : J → R := fun j => ψ (Pi.single j 1)
  let ε : L → R := fun l => φ (piComap K f (Pi.single l 1))
  have hε : ∀ l, ε l = ψ (piComap K g (Pi.single l 1)) := fun l =>
    DFunLike.congr_fun h (Pi.single l 1)
  have he : ∀ i i', i ≠ i' → e i * e i' = 0 := fun i i' hi => by
    rw [← map_mul, single_mul_single_of_ne K hi, map_zero]
  have he' : ∀ j j', j ≠ j' → e' j * e' j' = 0 := fun j j' hj => by
    rw [← map_mul, single_mul_single_of_ne K hj, map_zero]
  have hεε : ∀ l l', l ≠ l' → ε l * ε l' = 0 := fun l l' hl => by
    rw [← map_mul, ← map_mul, single_mul_single_of_ne K hl, map_zero, map_zero]
  have h1 : ∑ i, e i = 1 := by
    rw [← map_sum, Finset.univ_sum_single (fun _ : I => (1 : K))]
    exact map_one φ
  have h1' : ∑ j, e' j = 1 := by
    rw [← map_sum, Finset.univ_sum_single (fun _ : J => (1 : K))]
    exact map_one ψ
  have heε : ∀ i, e i * ε (f i) = e i := fun i => by rw [← map_mul, single_mul_piComap K f i]
  have heε' : ∀ j, e' j * ε (g j) = e' j := fun j => by rw [hε, ← map_mul, single_mul_piComap K g j]
  have hzero : ∀ i j, f i ≠ g j → e i * e' j = 0 := fun i j hij => by
    rw [← heε i, ← heε' j, mul_mul_mul_comm, hεε _ _ hij, mul_zero]
  let E : P → R := fun p => e (a p) * e' (b p)
  have hpt : ∀ i j, ∑ p, (if a p = i ∧ b p = j then E p else 0) = e i * e' j := fun i j => by
    by_cases hij : f i = g j
    · obtain ⟨p, ⟨rfl, rfl⟩, hp⟩ := hP i j hij
      rw [Finset.sum_eq_single p (fun q _ hq => ite_eq_right fun h2 => hq (hp q h2)) (by simp)]
      exact ite_eq_left ⟨rfl, rfl⟩
    · rw [hzero i j hij]
      refine Finset.sum_eq_zero fun p _ => ite_eq_right ?_
      rintro ⟨rfl, rfl⟩
      exact hij (hab p)
  have hsum : ∀ i, ∑ p, (if a p = i then E p else 0) = e i := fun i => by
    have h2 : e i = ∑ j, e i * e' j := by rw [← Finset.mul_sum, h1', mul_one]
    rw [h2, ← Finset.sum_congr rfl fun j _ => hpt i j, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_eq_single (b p) (fun j _ hj => ite_eq_right fun h3 => hj h3.2.symm) (by simp)]
    simp only [and_true]
  have hsum' : ∀ j, ∑ p, (if b p = j then E p else 0) = e' j := fun j => by
    have h2 : e' j = ∑ i, e i * e' j := by rw [← Finset.sum_mul, h1, one_mul]
    rw [h2, ← Finset.sum_congr rfl fun i _ => hpt i j, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_eq_single (a p) (fun i _ hi => ite_eq_right fun h3 => hi h3.1.symm) (by simp)]
    simp only [true_and]
  have hE1 : ∑ p, E p = 1 := by
    rw [← h1, ← Finset.sum_congr rfl fun i _ => hsum i, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]
  have hE2 : ∀ p q, p ≠ q → E p * E q = 0 := fun p q hpq => by
    change e (a p) * e' (b p) * (e (a q) * e' (b q)) = 0
    rw [mul_mul_mul_comm]
    by_cases h2 : a p = a q
    · have h3 : b p ≠ b q := fun h3 => hpq
        ((hP (a q) (b q) (hab q)).unique ⟨h2, h3⟩ ⟨rfl, rfl⟩)
      rw [he' _ _ h3, mul_zero]
    · rw [he _ _ h2, zero_mul]
  have hsingle : ∀ p, (Pi.single p 1 : P → K) =
      piComap K a (Pi.single (a p) 1) * piComap K b (Pi.single (b p) 1) := fun p => by
    ext q
    change (Pi.single p 1 : P → K) q =
      (Pi.single (a p) 1 : I → K) (a q) * (Pi.single (b p) 1 : J → K) (b q)
    by_cases hq : q = p
    · subst hq
      rw [Pi.single_eq_same, Pi.single_eq_same, Pi.single_eq_same, mul_one]
    · rw [Pi.single_eq_of_ne hq]
      by_cases h2 : a q = a p
      · have h3 : b q ≠ b p := fun h3 => hq
          ((hP (a p) (b p) (hab p)).unique ⟨h2, h3⟩ ⟨rfl, rfl⟩)
        rw [Pi.single_eq_of_ne h3, mul_zero]
      · rw [Pi.single_eq_of_ne h2, zero_mul]
  have hval : ∀ χ : (P → K) →ₐ[K] R, χ.comp (piComap K a) = φ → χ.comp (piComap K b) = ψ →
      ∀ p, χ (Pi.single p 1) = E p := fun χ h2 h3 p => by
    rw [hsingle p, map_mul]
    exact congrArg₂ (· * ·) (DFunLike.congr_fun h2 _) (DFunLike.congr_fun h3 _)
  refine ⟨piLift K E hE1 hE2, ⟨algHom_pi_ext fun i => ?_, algHom_pi_ext fun j => ?_⟩, ?_⟩
  · refine Eq.trans (Finset.sum_congr rfl fun p _ => ?_) (hsum i)
    change (Pi.single i 1 : I → K) (a p) • E p = _
    by_cases h2 : a p = i
    · subst h2
      rw [Pi.single_eq_same, one_smul, ite_eq_left rfl]
    · rw [Pi.single_eq_of_ne h2, zero_smul, ite_eq_right h2]
  · refine Eq.trans (Finset.sum_congr rfl fun p _ => ?_) (hsum' j)
    change (Pi.single j 1 : J → K) (b p) • E p = _
    by_cases h2 : b p = j
    · subst h2
      rw [Pi.single_eq_same, one_smul, ite_eq_left rfl]
    · rw [Pi.single_eq_of_ne h2, zero_smul, ite_eq_right h2]
  · rintro χ ⟨h2, h3⟩
    refine algHom_pi_ext fun p => (hval χ h2 h3 p).trans ?_
    rw [piLift_apply, Finset.sum_eq_single p (fun q _ hq => ?_) (by simp), Pi.single_eq_same,
      one_smul]
    rw [Pi.single_eq_of_ne hq, zero_smul]

/-- The functor `I ↦ I_K = Spec K^I` from finite sets to affine schemes over `K`, i.e. to the
opposite of the category of commutative `K`-algebras. -/
def constantScheme : FintypeCat.{u} ⥤ (CommAlgCat.{u} K)ᵒᵖ where
  obj I := op (CommAlgCat.of K (I → K))
  map f := (CommAlgCat.ofHom (piComap K fun i => f i)).op
  map_id _ := rfl
  map_comp _ _ := rfl

theorem isPullback_constantScheme {P I J L : FintypeCat.{u}} {a : P ⟶ I} {b : P ⟶ J} {f : I ⟶ L}
    {g : J ⟶ L} (h : IsPullback a b f g) :
    IsPullback ((constantScheme K).map a) ((constantScheme K).map b) ((constantScheme K).map f)
      ((constantScheme K).map g) := by
  have h1 := (Types.isPullback_iff _ _ _ _).1 (h.map FintypeCat.incl)
  have hP : ∀ i j, f i = g j → ∃! p, a p = i ∧ b p = j := fun i j hij => by
    obtain ⟨p, hp⟩ := h1.2.2 i j hij
    exact ⟨p, hp, fun q hq => h1.2.1 q p ⟨hq.1.trans hp.1.symm, hq.2.trans hp.2.symm⟩⟩
  have hab : ∀ p, f (a p) = g (b p) := fun p => ConcreteCategory.congr_hom h1.1 p
  have w : CommAlgCat.ofHom (piComap K fun l => g l) ≫ CommAlgCat.ofHom (piComap K fun p => b p) =
      CommAlgCat.ofHom (piComap K fun l => f l) ≫ CommAlgCat.ofHom (piComap K fun p => a p) := by
    refine CommAlgCat.hom_ext (AlgHom.ext fun x => funext fun p => ?_)
    exact congrArg x (hab p).symm
  have key : ∀ s : PushoutCocone (CommAlgCat.ofHom (piComap K fun l => g l))
      (CommAlgCat.ofHom (piComap K fun l => f l)), ∃! χ : (P → K) →ₐ[K] s.pt,
        χ.comp (piComap K fun p => a p) = s.inr.hom ∧
          χ.comp (piComap K fun p => b p) = s.inl.hom := fun s =>
    existsUnique_piComap K hP hab s.inr.hom s.inl.hom
      (congrArg CommAlgCat.Hom.hom s.condition).symm
  have h2 : IsPushout (CommAlgCat.ofHom (piComap K fun l => g l))
      (CommAlgCat.ofHom (piComap K fun l => f l)) (CommAlgCat.ofHom (piComap K fun p => b p))
      (CommAlgCat.ofHom (piComap K fun p => a p)) :=
    ⟨⟨w⟩, ⟨PushoutCocone.IsColimit.mk w (fun s => CommAlgCat.ofHom (key s).choose)
      (fun s => CommAlgCat.hom_ext (key s).choose_spec.1.2)
      (fun s => CommAlgCat.hom_ext (key s).choose_spec.1.1)
      fun s m h3 h4 => CommAlgCat.hom_ext ((key s).choose_spec.2 m.hom
        ⟨congrArg CommAlgCat.Hom.hom h4, congrArg CommAlgCat.Hom.hom h3⟩)⟩⟩
  exact h2.op

/-- thSz9ZHDK9o-1369 (0:22:49) [prop] The functor `I ↦ I_K` from finite sets to affine schemes
over `K` commutes with finite limits. So it carries any structure on `I` defined by finite limits
to a structure of the same kind on `I_K`; in particular `I_K` is an (affine algebraic) group over
`K` if `I` is a finite group. (The points of `I_K` in a field: `prop_1369`.) -/
@[buffalo "thSz9ZHDK9o-1369"]
theorem prop_1369_preservesFiniteLimits : PreservesFiniteLimits (constantScheme K) := by
  have h1 : PreservesLimitsOfShape WalkingCospan (constantScheme K) := ⟨fun {D} => by
    have h2 : PreservesLimit (cospan (D.map WalkingCospan.Hom.inl) (D.map WalkingCospan.Hom.inr))
        (constantScheme K) :=
      preservesLimit_of_preserves_limit_cone (pullbackIsPullback _ _)
        ((isLimitMapConePullbackConeEquiv (constantScheme K) pullback.condition).symm
          (isPullback_constantScheme K (IsPullback.of_hasPullback _ _)).isLimit)
    exact preservesLimit_of_iso_diagram (constantScheme K) (diagramIsoCospan D).symm⟩
  have hT : IsTerminal (FintypeCat.of PUnit.{u + 1}) :=
    IsTerminal.ofUniqueHom (fun X => FintypeCat.homMk fun _ => PUnit.unit) fun _ _ => rfl
  have hI : IsInitial (CommAlgCat.of K (PUnit.{u + 1} → K)) := by
    refine IsInitial.ofUniqueHom (fun R => CommAlgCat.ofHom ((Algebra.ofId K R).comp
      (Pi.evalAlgHom K _ PUnit.unit))) fun R m => CommAlgCat.hom_ext ?_
    refine algHom_pi_ext fun i => ?_
    have h3 : (Pi.single i 1 : PUnit.{u + 1} → K) = 1 := by
      ext j
      rw [Subsingleton.elim j i, Pi.single_eq_same, Pi.one_apply]
    rw [h3, map_one, map_one]
  have h4 : PreservesLimit (Functor.empty.{0} FintypeCat.{u}) (constantScheme K) :=
    preservesLimit_of_preserves_limit_cone hT ((isLimitMapConeEmptyConeEquiv _ _).symm
      (terminalOpOfInitial hI))
  have := preservesLimitsOfShape_pempty_of_preservesTerminal (constantScheme K)
  exact preservesFiniteLimits_of_preservesTerminal_and_pullbacks _

end Constant

end

end Buffalo.AG.Part03
