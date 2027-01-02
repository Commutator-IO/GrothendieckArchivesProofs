/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.AlgebraicGeometry.AGPart07Doubled
public import Buffalo.AlgebraicGeometry.AGPart07NotQuasiCompactStacks
import Grothendieck.Attr

/-!
# Buffalo, algebraic groups, part 03: connected components and open and closed subsets

Entry `3ULFIl_2Wis-8898` of `docs/buffalo-groupes/index.tex`. In a quasi-compact and
quasi-separated scheme the connected component of a point is the intersection of the open and closed
subsets containing it (`Buffalo.Groupes.Part03.connectedComponent_eq_iInter`). If the scheme is only
quasi-compact, this is false.

Let `S` be the spectrum of the ring `k^ℕ`, `k` a field, and `U` the open subset which is the union
of the spectra of the factors. It is dense and it is not `S`. Let `X` be the scheme obtained by
gluing two copies of `S` along `U`, and `x` a point of `S` which is not in `U`. An open and closed
subset of `X` which contains one of the two copies of `x` contains the other one, and the two copies
of `x` are not in the same connected component.

## Main results

* `Buffalo.Groupes.Part03.cex_8898`: the counterexample.

## References

* the Buffalo lectures on algebraic groups (1973), video `3ULFIl_2Wis` (2:28:18)
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry TopologicalSpace Buffalo.AG.Part07

universe u

namespace Buffalo.Groupes.Part03

namespace DoubledCex

variable (k : Type u) [Field k]

theorem dense_opensProd : Dense (opensProd k : Set (specProd k)) := by
  refine PrimeSpectrum.isTopologicalBasis_basic_opens.dense_iff.2 ?_
  rintro _ ⟨a, rfl⟩ ⟨p, hp⟩
  have ha : a ≠ 0 := fun h ↦ hp (h ▸ zero_mem _)
  obtain ⟨n, hn⟩ := Function.ne_iff.1 ha
  refine ⟨PrimeSpectrum.comap (Pi.evalRingHom (fun _ ↦ k) n) ⊥, hn, ?_⟩
  refine Opens.mem_iSup.2 ⟨n, ?_⟩
  change ¬ ((Pi.single n 1 : ℕ → k) n = 0)
  simp

/-- Two points of the spectrum of `k^ℕ` are separated by an open and closed subset. -/
theorem exists_isClopen {x y : PrimeSpectrum (ℕ → k)} (h : x ≠ y) :
    ∃ V : Set (PrimeSpectrum (ℕ → k)), IsClopen V ∧ x ∈ V ∧ y ∉ V := by
  have key (a : ℕ → k) : a * (1 - a * a⁻¹) = 0 := by
    ext n
    by_cases h : a n = 0 <;> simp [h]
  have key' (p : PrimeSpectrum (ℕ → k)) (a : ℕ → k) : a * a⁻¹ ∈ p.asIdeal ↔ a ∈ p.asIdeal := by
    refine ⟨fun h ↦ ?_, fun h ↦ Ideal.mul_mem_right _ _ h⟩
    have h1 : a = a * (a * a⁻¹) := by linear_combination key a
    rw [h1]
    exact Ideal.mul_mem_left _ _ h
  have hV (a : ℕ → k) :
      IsClopen (PrimeSpectrum.basicOpen (a * a⁻¹) : Set (PrimeSpectrum (ℕ → k))) :=
    PrimeSpectrum.isClopen_basicOpen_of_mul_add (a * a⁻¹) (1 - a * a⁻¹)
      (by linear_combination a⁻¹ * key a) (by ring)
  have hxy : x.asIdeal ≠ y.asIdeal := fun h' ↦ h (PrimeSpectrum.ext h')
  by_cases h1 : x.asIdeal ≤ y.asIdeal
  · obtain ⟨a, ha, ha'⟩ := SetLike.exists_mem_notMem_of_lt (lt_of_le_of_ne h1 hxy)
    exact ⟨_, hV a, fun h2 ↦ ha' ((key' _ a).1 h2), fun h2 ↦ h2 ((key' _ a).2 ha)⟩
  · obtain ⟨a, ha, ha'⟩ := IsConcreteLE.not_le_iff_exists.1 h1
    exact ⟨_, (hV a).compl, fun h2 ↦ h2 ((key' _ a).2 ha),
      fun h2 ↦ h2 fun h3 ↦ ha' ((key' _ a).1 h3)⟩

theorem exists_notMem : ∃ x, x ∉ opensProd k := by
  by_contra! h
  refine not_isCompact_opensProd k ?_
  rw [show (opensProd k : Set (specProd k)) = Set.univ from Set.eq_univ_of_forall h]
  exact isCompact_univ

/-- An open and closed subset containing one copy of a point contains the other one. -/
theorem inr_mem {W : Set (doubled (opensProd k))} (hW : IsClopen W) {x : specProd k}
    (hx : inl (opensProd k) x ∈ W) : inr (opensProd k) x ∈ W := by
  have h1 := hW.preimage (inl (opensProd k)).continuous
  have h2 := hW.preimage (inr (opensProd k)).continuous
  have h3 : IsOpen (inl (opensProd k) ⁻¹' W \ inr (opensProd k) ⁻¹' W) :=
    h1.isOpen.sdiff h2.isClosed
  by_contra h
  obtain ⟨y, ⟨hy, hy'⟩, hyU⟩ := (dense_opensProd k).inter_open_nonempty _ h3 ⟨x, hx, h⟩
  refine hy' ?_
  rw [Set.mem_preimage, ← inl_eq_inr _ hyU]
  exact hy

theorem fold_eq {x : specProd k} {z : doubled (opensProd k)}
    (hz : z ∈ connectedComponent (inl (opensProd k) x)) : fold (opensProd k) z = x := by
  by_contra h
  obtain ⟨V, hV, hx, hz'⟩ := exists_isClopen k (Ne.symm h)
  exact hz' ((hV.preimage (fold (opensProd k)).continuous).connectedComponent_subset
    (show fold (opensProd k) (inl (opensProd k) x) ∈ V by rwa [fold_inl]) hz)

end DoubledCex

open DoubledCex in
/-- 3ULFIl_2Wis-8898 (2:28:18) [cex] **In a quasi-compact scheme the intersection of the open and
closed subsets which contain a point is not always its connected component.** -/
@[buffalo "3ULFIl_2Wis-8898"]
theorem cex_8898 : ∃ (X : Scheme.{u}) (x : X), CompactSpace X ∧
    connectedComponent x ≠ ⋂ U : {U : Set X // IsClopen U ∧ x ∈ U}, U.val := by
  let k := ULift.{u} ℚ
  obtain ⟨x, hx⟩ := exists_notMem k
  refine ⟨doubled (opensProd k), inl _ x, inferInstance, fun h ↦ ?_⟩
  refine not_isPreconnected _ hx (fun z ↦ fold_eq k) mem_connectedComponent ?_
    isPreconnected_connectedComponent
  rw [h]
  exact Set.mem_iInter.2 fun U ↦ inr_mem k U.property.1 U.property.2

end Buffalo.Groupes.Part03
