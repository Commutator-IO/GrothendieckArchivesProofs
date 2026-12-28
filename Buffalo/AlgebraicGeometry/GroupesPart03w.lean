/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import StacksFrontier.RingTheory.Flat.OpenFlatLocus
import Grothendieck.Attr

/-!
# Buffalo, algebraic groups, Part 03 (w): the flat locus and the étale locus are open

Entry `3ULFIl_2Wis-12229` of `docs/buffalo-groupes/index.tex`: for a morphism locally of finite
presentation, the set of points where it is flat, and the set of points where it is étale, are open.

## Main results

* `isOpen_flatLocus`, `isOpen_etaleLocus_scheme`.

## References

* the Buffalo lectures on algebraic groups (1973), video `3ULFIl_2Wis`
-/

@[expose] public section

namespace Buffalo.Groupes.Part03

open AlgebraicGeometry CategoryTheory

universe u

/-- For an algebra of finite presentation, the primes `q` with `A_q` flat over `R` form an open
set. -/
theorem isOpen_flatLocus_algebra (R A : Type u) [CommRing R] [CommRing A] [Algebra R A]
    [Algebra.FinitePresentation R A] :
    IsOpen {q : PrimeSpectrum A | Module.Flat R (Localization.AtPrime q.asIdeal)} := by
  have h := Module.isOpen_setOf_flat_localizedModule_atPrime (R := R) (S := A) (M := A)
  refine (congrArg IsOpen (Set.ext fun q ↦ ?_)).mp h
  let e : LocalizedModule.AtPrime q.asIdeal A ≃ₗ[A] Localization.AtPrime q.asIdeal :=
    IsLocalizedModule.linearEquiv q.asIdeal.primeCompl
      (LocalizedModule.mkLinearMap q.asIdeal.primeCompl A)
      (Algebra.linearMap A (Localization.AtPrime q.asIdeal))
  exact Module.Flat.equiv_iff (e.restrictScalars R)

theorem formallyEtale_respectsIso : RingHom.RespectsIso @RingHom.FormallyEtale.{u, u} :=
  RingHom.StableUnderComposition.respectsIso
    (fun _ _ _ _ _ _ _ _ hf hg ↦ RingHom.FormallyEtale.comp hf hg)
    fun {R S} _ _ e ↦ by
      let := e.toRingHom.toAlgebra
      have : Algebra.FormallyEtale R S := Algebra.FormallyEtale.of_equiv (A := R)
        (AlgEquiv.ofRingEquiv (f := e) fun _ ↦ rfl)
      exact this

variable {X Y : Scheme.{u}}

/-- A stalk map and the localization of a map of sections: flatness and formal étaleness. -/
theorem stalkMap_iff {f : X ⟶ Y} {x : X} (U : Y.Opens) (hU : IsAffineOpen U) (V : X.Opens)
    (hV : IsAffineOpen V) (hVU : V ≤ f ⁻¹ᵁ U) (hx : x ∈ V) :
    letI := (f.appLE U V hVU).hom.toAlgebra
    ((f.stalkMap x).hom.Flat ↔
      Module.Flat Γ(Y, U) (Localization.AtPrime (hV.primeIdealOf ⟨x, hx⟩).asIdeal)) ∧
    ((f.stalkMap x).hom.FormallyEtale ↔
      hV.primeIdealOf ⟨x, hx⟩ ∈ Algebra.etaleLocus Γ(Y, U) Γ(X, V)) := by
  let := (f.appLE U V hVU).hom.toAlgebra
  let p := (hU.primeIdealOf ⟨f x, hVU hx⟩).asIdeal
  let q := (hV.primeIdealOf ⟨x, hx⟩).asIdeal
  have : q.LiesOver p :=
    ⟨congr($(IsAffineOpen.comap_primeIdealOf_appLE U hU V hV hVU hx).asIdeal).symm⟩
  let := Localization.AtPrime.algebraOfLiesOver p q
  constructor
  · trans Module.Flat (Localization.AtPrime p) (Localization.AtPrime q)
    · rw [← RingHom.flat_algebraMap_iff]
      exact RingHom.Flat.respectsIso.arrow_mk_iso_iff
        (IsAffineOpen.arrowStalkMapIso f U hU V hV hVU hx)
    · exact Module.flat_iff_of_isLocalization (Localization.AtPrime p) p.primeCompl _
  · trans Algebra.FormallyEtale (Localization.AtPrime p) (Localization.AtPrime q)
    · rw [← RingHom.formallyEtale_algebraMap]
      exact formallyEtale_respectsIso.arrow_mk_iso_iff
        (IsAffineOpen.arrowStalkMapIso f U hU V hV hVU hx)
    · exact Algebra.FormallyEtale.iff_restrictScalars.symm

/-- Openness of a set of points of the source, checked on affine opens. -/
theorem isOpen_of_affine (f : X ⟶ Y) (s : Set X)
    (h : ∀ (U : Y.Opens) (_ : IsAffineOpen U) (V : X.Opens) (hV : IsAffineOpen V)
      (_ : V ≤ f ⁻¹ᵁ U), ∃ t : Set (PrimeSpectrum Γ(X, V)), IsOpen t ∧
        ∀ (x : X) (hx : x ∈ V), x ∈ s ↔ hV.primeIdealOf ⟨x, hx⟩ ∈ t) : IsOpen s := by
  refine isOpen_iff_forall_mem_open.2 fun x hx ↦ ?_
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (f x)) isOpen_univ
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hxU (U.is_open'.preimage f.continuous)
  obtain ⟨t, ht, hst⟩ := h U hU V hV hVU
  have hc : Continuous fun y : V ↦ hV.primeIdealOf y := hV.isoSpec.hom.continuous
  refine ⟨Subtype.val '' ((fun y : V ↦ hV.primeIdealOf y) ⁻¹' t), ?_,
    V.isOpen.isOpenMap_subtypeVal _ (ht.preimage hc), ⟨x, hxV⟩, (hst x hxV).1 hx, rfl⟩
  rintro _ ⟨y, hy, rfl⟩
  exact (hst y y.property).2 hy

/-- 3ULFIl_2Wis-12229 (3:23:49) [prop] **The set of points where a morphism locally of finite
presentation is flat is open.** -/
@[buffalo "3ULFIl_2Wis-12229"]
theorem isOpen_flatLocus (f : X ⟶ Y) [LocallyOfFinitePresentation f] :
    IsOpen {x : X | (f.stalkMap x).hom.Flat} :=
  isOpen_of_affine f _ fun U hU V hV hVU ↦ by
    have := f.finitePresentation_appLE hU hV hVU
    algebraize [(f.appLE U V hVU).hom]
    exact ⟨_, isOpen_flatLocus_algebra Γ(Y, U) Γ(X, V),
      fun x hx ↦ (stalkMap_iff U hU V hV hVU hx).1⟩

/-- 3ULFIl_2Wis-12229 (3:23:49) [prop] **The set of points where a morphism locally of finite
presentation is étale is open.** -/
@[buffalo "3ULFIl_2Wis-12229"]
theorem isOpen_etaleLocus_scheme (f : X ⟶ Y) [LocallyOfFinitePresentation f] :
    IsOpen {x : X | (f.stalkMap x).hom.FormallyEtale} :=
  isOpen_of_affine f _ fun U hU V hV hVU ↦ by
    have := f.finitePresentation_appLE hU hV hVU
    algebraize [(f.appLE U V hVU).hom]
    exact ⟨_, Algebra.isOpen_etaleLocus, fun x hx ↦ (stalkMap_iff U hU V hV hVU hx).2⟩

end Buffalo.Groupes.Part03
