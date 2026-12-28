/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.Topology.SoberSheaves
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import Mathlib.RingTheory.Spectrum.Maximal.Topology
public import Mathlib.RingTheory.Spectrum.Prime.Jacobson
public import Mathlib.Topology.Spectral.ConstructibleTopology
import Grothendieck.Attr

/-!
# Buffalo, topos theory: maximal spectra, topological groups, constructible topology

## Main results

* `maxSpec_not_quasiSober`: the space of maximal ideals of a finitely generated algebra over a
  field is not sober as soon as some prime ideal is not maximal;
* `sobGroupEquiv`: the sober space attached to a topological group `G` is the separated quotient
  of `G`;
* `constructible_isCompact_t2`: for a quasi-compact and quasi-separated scheme, the
  constructible topology is compact Hausdorff.

## References

* Alexander Grothendieck, *Topos theory*, course at SUNY Buffalo, 1973.
-/

@[expose] public section

open TopologicalSpace Topology

universe u

namespace Buffalo.Topos.Sober

open Buffalo.Topos.Part02

/-! ### Spaces of maximal ideals -/

section MaxSpec

/-- In a `T₁` space, an irreducible closed subset which has a generic point is a point. -/
lemma eq_singleton_of_isGenericPoint {X : Type*} [TopologicalSpace X] [T1Space X] {x : X}
    {Z : Set X} (h : IsGenericPoint x Z) : Z = {x} := by
  rw [← h.def, closure_singleton]

variable {K : Type*} [Field K] {A : Type*} [CommRing A] [Algebra K A] [Algebra.FiniteType K A]

variable (K) in
include K in
/-- PqCQM3Pcl6Q-7063 (1:57:43) [ex] Let `A` be a finitely generated algebra over a field `K` and
`P` a prime ideal of `A` which is not maximal. The set of the maximal ideals containing `P` is
closed and irreducible in the space of maximal ideals (Zariski topology), and it has no generic
point. (`K` need not be algebraically closed.) -/
@[buffalo "PqCQM3Pcl6Q-7063"]
theorem maxSpec_no_genericPoint (P : Ideal A) [hP : P.IsPrime] (hP' : ¬ P.IsMaximal) :
    IsClosed {m : MaximalSpectrum A | P ≤ m.asIdeal} ∧
      IsIrreducible {m : MaximalSpectrum A | P ≤ m.asIdeal} ∧
      ∀ m : MaximalSpectrum A, ¬ IsGenericPoint m {m : MaximalSpectrum A | P ≤ m.asIdeal} := by
  have hJ : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := K)
  have hJ' : JacobsonSpace (PrimeSpectrum A) := PrimeSpectrum.isJacobsonRing_iff_jacobsonSpace.1 hJ
  have hcl : IsClosed (PrimeSpectrum.zeroLocus (P : Set A)) := PrimeSpectrum.isClosed_zeroLocus _
  have himage : MaximalSpectrum.toPrimeSpectrum '' {m : MaximalSpectrum A | P ≤ m.asIdeal} =
      PrimeSpectrum.zeroLocus (P : Set A) ∩ closedPoints (PrimeSpectrum A) := by
    ext x
    constructor
    · rintro ⟨m, hm, rfl⟩
      exact ⟨hm, (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).2 m.isMaximal⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨x.asIdeal, (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).1 h2⟩, h1, rfl⟩
  have hirr : IsIrreducible (MaximalSpectrum.toPrimeSpectrum ''
      {m : MaximalSpectrum A | P ≤ m.asIdeal}) := by
    rw [himage, ← isIrreducible_iff_closure, JacobsonSpace.closure_inter_closedPoints hcl]
    exact (PrimeSpectrum.isIrreducible_zeroLocus_iff_of_radical _ hP.isRadical).2 hP
  refine ⟨hcl.preimage MaximalSpectrum.toPrimeSpectrum_continuous, ⟨?_, ?_⟩, fun m hm => hP' ?_⟩
  · exact hirr.nonempty.of_image
  · rintro U V hU hV ⟨x, hx, hxU⟩ ⟨y, hy, hyV⟩
    obtain ⟨U', hU', rfl⟩ := isOpen_induced_iff.1 hU
    obtain ⟨V', hV', rfl⟩ := isOpen_induced_iff.1 hV
    obtain ⟨_, ⟨z, hz, rfl⟩, hzU, hzV⟩ := hirr.isPreirreducible U' V' hU' hV'
      ⟨_, ⟨x, hx, rfl⟩, hxU⟩ ⟨_, ⟨y, hy, rfl⟩, hyV⟩
    exact ⟨z, hz, hzU, hzV⟩
  · have h1 := eq_singleton_of_isGenericPoint hm
    have h2 : P = m.asIdeal := by
      refine le_antisymm (h1 ▸ Set.mem_singleton m : m ∈ {m : MaximalSpectrum A | P ≤ m.asIdeal})
        fun a ha => ?_
      have h3 : P.jacobson = P := isJacobsonRing_iff_prime_eq.1 hJ P hP
      rw [← h3]
      refine Submodule.mem_sInf.2 fun J hJ => ?_
      have h4 : (⟨J, hJ.2⟩ : MaximalSpectrum A) ∈ {m : MaximalSpectrum A | P ≤ m.asIdeal} := hJ.1
      rw [h1] at h4
      have h5 : J = m.asIdeal := congrArg MaximalSpectrum.asIdeal (Set.mem_singleton_iff.1 h4)
      rw [h5]
      exact ha
    exact h2 ▸ m.isMaximal

variable (K) in
include K in
/-- PqCQM3Pcl6Q-7063 (1:57:43) [ex] The space of maximal ideals of a finitely generated algebra over
a field is not sober if some prime ideal is not maximal. -/
@[buffalo "PqCQM3Pcl6Q-7063"]
theorem maxSpec_not_quasiSober (P : Ideal A) [P.IsPrime] (hP' : ¬ P.IsMaximal) :
    ¬ QuasiSober (MaximalSpectrum A) := fun h => by
  obtain ⟨h1, h2, h3⟩ := maxSpec_no_genericPoint K P hP'
  obtain ⟨m, hm⟩ := h.sober h2 h1
  exact h3 m hm

end MaxSpec

/-! ### Topological groups -/

section Groups

variable (G : Type u) [TopologicalSpace G]

/-- An irreducible closed subset of a space with Hausdorff separated quotient (for instance a
topological group) is the closure of a point. -/
lemma sobMap_surjective [T2Space (SeparationQuotient G)] :
    Function.Surjective (sobMap : G → Sob G) := by
  intro Y
  obtain ⟨x, hx⟩ := Y.isIrreducible.nonempty
  refine ⟨x, Sob.ext ((closure_minimal (Set.singleton_subset_iff.2 hx) Y.isClosed).antisymm ?_)⟩
  intro y hy
  have h := (Y.isIrreducible.isPreirreducible.image SeparationQuotient.mk
    SeparationQuotient.continuous_mk.continuousOn).subsingleton
    ⟨y, hy, rfl⟩ ⟨x, hx, rfl⟩
  exact ((SeparationQuotient.mk_eq_mk.1 h).symm.mem_closed_iff isClosed_closure).1
    (subset_closure rfl)

variable [Group G] [IsTopologicalGroup G]

/-- PqCQM3Pcl6Q-7248 (2:00:48) [ex] A topological group, separated or not, is quasi-sober: every
irreducible closed subset is the closure of a point. -/
@[buffalo "PqCQM3Pcl6Q-7248"]
theorem group_quasiSober : QuasiSober G where
  sober {S} h₁ h₂ := by
    obtain ⟨x, hx⟩ := sobMap_surjective G (Sob.mk S h₁ h₂)
    exact ⟨x, congrArg (fun Y : Sob G => (Y : Set G)) hx⟩

/-- PqCQM3Pcl6Q-7248 (2:00:48) [ex] The sober space attached to a topological group `G` is the
separated quotient of `G`, the quotient by the closure of the unit: the passage to it identifies
points but adds none. -/
@[buffalo "PqCQM3Pcl6Q-7248"]
noncomputable def sobGroupEquiv : SeparationQuotient G ≃ₜ Sob G := by
  have hins (x y : G) : Inseparable x y ↔ (sobMap x : Sob G) = sobMap y :=
    inseparable_iff_closure_eq.trans
      ⟨fun h => Sob.ext h, fun h => congrArg (fun Y : Sob G => (Y : Set G)) h⟩
  refine (Equiv.ofBijective (SeparationQuotient.lift sobMap fun x y h => (hins x y).1 h)
    ⟨?_, ?_⟩).toHomeomorphOfIsInducing ⟨?_⟩
  · intro a b
    refine Quotient.inductionOn₂ a b fun x y h => SeparationQuotient.mk_eq_mk.2 ((hins x y).2 h)
  · intro Y
    obtain ⟨x, hx⟩ := sobMap_surjective G Y
    exact ⟨SeparationQuotient.mk x, hx⟩
  · refine le_antisymm ?_ ?_
    · exact continuous_iff_le_induced.1 (SeparationQuotient.continuous_lift continuous_sobMap)
    · intro U hU
      have hU' : IsOpen (SeparationQuotient.mk ⁻¹' U) :=
        hU.preimage SeparationQuotient.continuous_mk
      refine isOpen_induced_iff.2 ⟨tilde (SeparationQuotient.mk ⁻¹' U), isOpen_tilde hU', ?_⟩
      ext a
      obtain ⟨x, rfl⟩ := SeparationQuotient.surjective_mk a
      exact Set.ext_iff.1 (sobMap_preimage_tilde hU') x

end Groups

/-! ### The constructible topology -/

section Constructible

variable (X : Type u) [TopologicalSpace X] [CompactSpace X] [QuasiSeparatedSpace X]

/-- The open sets of the constructible topology are the unions of constructible sets, for `X`
quasi-compact and quasi-separated. -/
theorem constructible_basis :
    @IsTopologicalBasis X (constructibleTopology X) {s | IsConstructible s} := by
  have h := @isTopologicalBasis_of_subbasis_of_inter X (constructibleTopology X) _
    (constructibleTopology_eq_generateFrom_isConstructible X) fun s hs t ht => hs.inter ht
  have hu : (Set.univ : Set X) ∈ {s : Set X | IsConstructible s} := IsConstructible.univ
  rwa [Set.insert_eq_of_mem hu] at h

variable [T0Space X] [PrespectralSpace X]

omit [CompactSpace X] [QuasiSeparatedSpace X] in
/-- The constructible topology is Hausdorff. -/
theorem constructible_t2 : @T2Space X (constructibleTopology X) := by
  have key {x y : X} {U : Set X} (hU : IsOpen U) (hx : x ∈ U) (hy : y ∉ U) :
      ∃ V : Set X, IsOpen[constructibleTopology X] V ∧ IsOpen[constructibleTopology X] Vᶜ ∧
        x ∈ V ∧ y ∈ Vᶜ := by
    obtain ⟨V, ⟨hV, hVc⟩, hxV, hVU⟩ :=
      PrespectralSpace.isTopologicalBasis.exists_subset_of_mem_open hx hU
    have h := IsCompact.isClopen_constructibleTopology_of_isOpen hVc hV
    exact ⟨V, h.2, (@isOpen_compl_iff _ _ (constructibleTopology X)).2 h.1, hxV,
      fun h => hy (hVU h)⟩
  refine @T2Space.mk X (constructibleTopology X) fun x y hxy => ?_
  obtain ⟨U, hU, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := exists_isOpen_xor_mem hxy
  · obtain ⟨V, hV, hV', hx, hy⟩ := key hU h1 h2
    exact ⟨V, Vᶜ, hV, hV', hx, hy, disjoint_compl_right⟩
  · obtain ⟨V, hV, hV', hx, hy⟩ := key hU h1 h2
    exact ⟨Vᶜ, V, hV', hV, hy, hx, disjoint_compl_left⟩

/-- ORG14LNb5gE-16919 (4:41:59) [prop] For a quasi-compact and quasi-separated scheme `X`, the
topology on the set `X` whose open sets are the unions of constructible subsets is compact
Hausdorff. (The points are the same by construction.) -/
@[buffalo "ORG14LNb5gE-16919"]
theorem constructible_isCompact_t2 (X : AlgebraicGeometry.Scheme.{u}) [CompactSpace X]
    [QuasiSeparatedSpace X] :
    @IsTopologicalBasis X (constructibleTopology X) {s | IsConstructible s} ∧
      @CompactSpace X (constructibleTopology X) ∧ @T2Space X (constructibleTopology X) :=
  ⟨constructible_basis X, @Function.Surjective.compactSpace _ _ _ (constructibleTopology X)
    _ (WithTopology.continuous_ofTopology _) (compactSpace_withConstructibleTopology (X := X))
    (WithTopology.ofTopology_surjective _), constructible_t2 X⟩

end Constructible

end Buffalo.Topos.Sober
