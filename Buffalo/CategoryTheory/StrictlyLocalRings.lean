/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.Etale.StandardEtale
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.Spectrum.Prime.Chevalley
public import Mathlib.RingTheory.Unramified.LocalStructure
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal

/-!
# Buffalo, topos theory: strictly local rings and étale coverings

A strictly local ring is a henselian local ring whose residue field is separably closed.

## Main results

* `strictlyLocal_iff`: a local ring `R` is strictly local if and only if, for every étale
  `R`-algebra `B` such that `Spec B → Spec R` is surjective, there is a morphism of `R`-algebras
  `B → R`.

## References

* Alexander Grothendieck, *Topos theory*, course at SUNY Buffalo, 1973.
-/

@[expose] public section

universe u

open Polynomial IsLocalRing

namespace Buffalo.Topos.StrictlyLocal

/-- In an extension `L` of a separably closed field `K`, a simple root of a polynomial with
coefficients in `K` is in `K`. -/
lemma exists_of_simple_root {K L : Type*} [Field K] [Field L] [Algebra K L] [IsSepClosed K]
    {p : K[X]} {z : L} (h : aeval z p = 0) (h' : aeval z (derivative p) ≠ 0) :
    ∃ y : K, algebraMap K L y = z := by
  have hp : p ≠ 0 := by
    rintro rfl
    simp at h'
  have hz : IsIntegral K z := IsAlgebraic.isIntegral ⟨p, hp, h⟩
  obtain ⟨q, hq⟩ := minpoly.dvd K z h
  have h1 : aeval z (derivative (minpoly K z)) ≠ 0 := by
    intro h2
    refine h' ?_
    rw [hq, derivative_mul, map_add, map_mul, map_mul, h2, minpoly.aeval, zero_mul, zero_mul,
      add_zero]
  have h3 : (minpoly K z).Separable :=
    (separable_iff_derivative_ne_zero (minpoly.irreducible hz)).2 fun h2 => h1 (by
      rw [h2, map_zero])
  exact minpoly.mem_range_of_degree_eq_one K z
    (IsSepClosed.degree_eq_one_of_irreducible K (minpoly.irreducible hz) h3)

variable {R : Type u} [CommRing R]

/-- An étale algebra over a local ring `R` with a point over the closed point of `Spec R` has a
surjective spectrum. -/
lemma comap_surjective [IsLocalRing R] {B : Type*} [CommRing B] [Algebra R B]
    [Algebra.Etale R B] {L : Type*} [Field L] (φ : B →+* L)
    (h : ∀ r ∈ maximalIdeal R, φ (algebraMap R B r) = 0) :
    Function.Surjective (PrimeSpectrum.comap (algebraMap R B)) := by
  have hflat : Module.Flat R B := inferInstance
  have hopen : IsOpenMap (PrimeSpectrum.comap (algebraMap R B)) :=
    PrimeSpectrum.isOpenMap_comap_of_hasGoingDown_of_finitePresentation
  let q : PrimeSpectrum B := ⟨RingHom.ker φ, RingHom.ker_isPrime φ⟩
  have hq : PrimeSpectrum.comap (algebraMap R B) q = closedPoint R := by
    refine PrimeSpectrum.ext ?_
    exact (Ideal.IsMaximal.eq_of_le (maximalIdeal.isMaximal R)
      (PrimeSpectrum.comap (algebraMap R B) q).isPrime.ne_top fun r hr => h r hr).symm
  have h1 := (closedPoint_mem_iff ⟨_, hopen.isOpen_range⟩).1 ⟨q, hq⟩
  refine fun x => ?_
  have h2 : x ∈ (⟨_, hopen.isOpen_range⟩ : TopologicalSpace.Opens (PrimeSpectrum R)) := by
    rw [h1]
    trivial
  exact h2

/-- The value of a polynomial at an element of a local ring is invertible if and only if its value
at the residue is not zero. -/
lemma isUnit_aeval_iff [IsLocalRing R] (p : R[X]) (a : R) :
    IsUnit (aeval a p) ↔ aeval (residue R a) p ≠ 0 := by
  rw [show aeval (residue R a) p = residue R (aeval a p) from
    aeval_algebraMap_apply (ResidueField R) a p, Ne, residue_eq_zero_iff, mem_maximalIdeal,
    mem_nonunits_iff, not_not]

/-- Over a strictly local ring, an étale algebra with a surjective spectrum has a section. -/
lemma exists_section [HenselianLocalRing R] [IsSepClosed (ResidueField R)] {B : Type u}
    [CommRing B] [Algebra R B] [Algebra.Etale R B]
    (h : Function.Surjective (PrimeSpectrum.comap (algebraMap R B))) : Nonempty (B →ₐ[R] R) := by
  obtain ⟨q, hq⟩ := h (closedPoint R)
  have hq' := q.isPrime
  obtain ⟨f, hf, hst⟩ := Algebra.IsEtaleAt.exists_isStandardEtale (R := R) q.asIdeal
  obtain ⟨P⟩ := hst.nonempty_standardEtalePresentation
  let L := q.asIdeal.ResidueField
  let φ : B →+* L := algebraMap B L
  have hφ : IsUnit (φ f) := by
    refine isUnit_iff_ne_zero.2 fun h0 => hf ?_
    exact (Ideal.algebraMap_residueField_eq_zero (I := q.asIdeal)).1 h0
  let ψ : Localization.Away f →+* L := IsLocalization.Away.lift f hφ
  let ρ : R →+* L := φ.comp (algebraMap R B)
  have hρ : IsLocalHom ρ := ⟨fun r hr => by
    by_contra h1
    have h2 : r ∈ (PrimeSpectrum.comap (algebraMap R B) q).asIdeal := by
      rw [hq]
      exact h1
    have h3 : ρ r = 0 := (Ideal.algebraMap_residueField_eq_zero (I := q.asIdeal)).2 h2
    exact not_isUnit_zero (h3 ▸ hr)⟩
  let _ : Algebra (ResidueField R) L := (ResidueField.lift ρ).toAlgebra
  let _ : Algebra R L := ρ.toAlgebra
  have : IsScalarTower R (ResidueField R) L := IsScalarTower.of_algebraMap_eq fun r => rfl
  let ψ' : Localization.Away f →ₐ[R] L :=
    { ψ with
      commutes' := fun r => by
        change ψ (algebraMap R (Localization.Away f) r) = ρ r
        rw [IsScalarTower.algebraMap_apply R B]
        exact IsLocalization.Away.lift_eq f hφ _ }
  have hz := P.hasMap.map ψ'
  obtain ⟨y, hy⟩ := exists_of_simple_root (K := ResidueField R) (p := P.f.map (residue R))
    (z := ψ' P.x) (by
      have := hz.1
      rwa [← aeval_map_algebraMap (ResidueField R)] at this) (by
      have := hz.isUnit_derivative_f.ne_zero
      rwa [← aeval_map_algebraMap (ResidueField R), ← derivative_map] at this)
  have h4 (p : R[X]) : algebraMap (ResidueField R) L (aeval y p) = aeval (ψ' P.x) p := by
    rw [← aeval_algebraMap_apply, hy]
  have h5 : aeval y P.f = 0 := (algebraMap (ResidueField R) L).injective (by
    rw [h4, hz.1, map_zero])
  have h6 : aeval y (derivative P.f) ≠ 0 := fun h0 => hz.isUnit_derivative_f.ne_zero (by
    rw [← h4, h0, map_zero])
  have h7 : aeval y P.g ≠ 0 := fun h0 => hz.2.ne_zero (by rw [← h4, h0, map_zero])
  have h9 := ((HenselianLocalRing.TFAE R).out 1 2).1 ‹HenselianLocalRing R›
  obtain ⟨a, ha, hay⟩ := h9 P.f P.monic_f y h5 h6
  have h8 : P.HasMap a := ⟨by rw [← ha.eq_zero, coe_aeval_eq_eval],
    (isUnit_aeval_iff _ _).2 (by rwa [hay])⟩
  exact ⟨((P.lift a h8).comp P.equivRing.toAlgHom).comp
    (IsScalarTower.toAlgHom R B (Localization.Away f))⟩

variable [IsLocalRing R]

variable (R) in
/-- The lifting property: every étale `R`-algebra with a surjective spectrum has a section. -/
def HasEtaleSections : Prop := ∀ (B : Type u) [CommRing B] [Algebra R B] [Algebra.Etale R B],
  Function.Surjective (PrimeSpectrum.comap (algebraMap R B)) → Nonempty (B →ₐ[R] R)

/-- If the étale coverings of `R` have sections, a standard étale algebra with a point in a field
over the residue field of `R` has a point in `R`. -/
lemma HasEtaleSections.exists_hasMap (h : HasEtaleSections R) (P : StandardEtalePair R) {L : Type*}
    [Field L] [Algebra (ResidueField R) L] [Algebra R L] [IsScalarTower R (ResidueField R) L]
    {z : L} (hz : P.HasMap z) : ∃ a : R, P.HasMap a := by
  obtain ⟨s⟩ := h P.Ring (comap_surjective (P.lift z hz).toRingHom fun r hr => by
    refine ((P.lift z hz).commutes r).trans ?_
    rw [IsScalarTower.algebraMap_apply R (ResidueField R) L]
    refine (congrArg _ ((residue_eq_zero_iff r).2 hr)).trans (map_zero _))
  exact ⟨s P.X, P.hasMap_X.map s⟩

/-- A local ring whose étale coverings have sections is henselian. -/
lemma HasEtaleSections.henselianLocalRing (h : HasEtaleSections R) : HenselianLocalRing R := by
  refine ⟨fun f hf a₀ h0 h1 => ?_⟩
  let q := f /ₘ (X - C a₀)
  have hq : f = C (f.eval a₀) + (X - C a₀) * q := by
    rw [← modByMonic_X_sub_C_eq_C_eval]
    exact (modByMonic_add_div f (X - C a₀)).symm
  have hq' : (derivative f).eval a₀ = q.eval a₀ := by
    conv_lhs => rw [hq]
    simp
  let P : StandardEtalePair R :=
    { f := f
      monic_f := hf
      g := derivative f * q
      cond := ⟨q, 0, 1, by simp⟩ }
  have hz : P.HasMap (residue R a₀) := by
    refine ⟨?_, ?_⟩
    · refine (aeval_algebraMap_apply (ResidueField R) a₀ f).trans ?_
      rw [coe_aeval_eq_eval]
      exact (residue_eq_zero_iff _).2 h0
    · refine isUnit_iff_ne_zero.2 ((isUnit_aeval_iff _ _).1 ?_)
      rw [coe_aeval_eq_eval, eval_mul, ← hq']
      exact h1.mul h1
  obtain ⟨a, ha1, ha2⟩ := h.exists_hasMap P hz
  have ha1 : f.eval a = 0 := by rwa [coe_aeval_eq_eval] at ha1
  have ha2 : IsUnit (q.eval a) := by
    rw [coe_aeval_eq_eval, eval_mul] at ha2
    exact isUnit_of_mul_isUnit_right ha2
  refine ⟨a, ha1, ?_⟩
  have h3 := congrArg (eval a) hq
  rw [ha1, eval_add, eval_C, eval_mul, eval_sub, eval_X, eval_C] at h3
  have h4 : (a - a₀) * q.eval a ∈ maximalIdeal R := by
    rw [show (a - a₀) * q.eval a = - f.eval a₀ by linear_combination -h3]
    exact neg_mem h0
  exact (Ideal.mul_unit_mem_iff_mem _ ha2).1 h4

/-- The residue field of a local ring whose étale coverings have sections is separably closed. -/
lemma HasEtaleSections.isSepClosed (h : HasEtaleSections R) : IsSepClosed (ResidueField R) := by
  refine IsSepClosed.of_exists_root _ fun p hp hi hs => ?_
  obtain ⟨f, hf, -, hm⟩ := lifts_and_natDegree_eq_and_monic
    (f := residue R) ((mem_lifts _).2 (map_surjective _ residue_surjective p)) hp
  let P : StandardEtalePair R :=
    { f := f
      monic_f := hm
      g := derivative f
      cond := ⟨1, 0, 1, by simp⟩ }
  have := Fact.mk hi
  have h1 (r : R[X]) : aeval (AdjoinRoot.root p) r = AdjoinRoot.mk p (r.map (residue R)) := by
    rw [← aeval_map_algebraMap (ResidueField R)]
    exact AdjoinRoot.aeval_eq _
  have hz : P.HasMap (AdjoinRoot.root p) := by
    refine ⟨(h1 f).trans (by rw [hf, AdjoinRoot.mk_self]), isUnit_iff_ne_zero.2 ?_⟩
    rw [h1, ← derivative_map, hf, Ne, AdjoinRoot.mk_eq_zero]
    exact fun hd => (separable_iff_derivative_ne_zero hi).1 hs
      (eq_zero_of_dvd_of_degree_lt hd (degree_derivative_lt hp.ne_zero))
  obtain ⟨a, ha, -⟩ := h.exists_hasMap P hz
  refine ⟨residue R a, ?_⟩
  rw [← hf, eval_map]
  exact (hom_eval₂ f (RingHom.id R) (residue R) a).symm.trans
    ((congrArg (residue R) (by rwa [coe_aeval_eq_eval] at ha)).trans (map_zero _))

/-- A local ring `R` is strictly local (henselian, with a separably closed residue field) if and
only if every étale `R`-algebra `B` such that `Spec B → Spec R` is surjective has a morphism of
`R`-algebras to `R`. -/
theorem strictlyLocal_iff :
    (HenselianLocalRing R ∧ IsSepClosed (ResidueField R)) ↔ HasEtaleSections R :=
  ⟨fun ⟨_, _⟩ _ _ _ _ h => exists_section h, fun h => ⟨h.henselianLocalRing, h.isSepClosed⟩⟩

end Buffalo.Topos.StrictlyLocal
