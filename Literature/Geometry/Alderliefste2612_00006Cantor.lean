/-
Copyright (c) 2026 GrothendieckArchivesProofs contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GrothendieckArchivesProofs contributors
-/
module

public import Mathlib
import Grothendieck.Attr

/-!
# Alderliefste, hexagon:2612.00006: infinite coset spaces have the cardinality of the continuum

Alderliefste (AI-produced research programme; not checked by a human), *Grothendieck's
elementary operations: continuum index and the tetrahedral action*, hexagon:2612.00006,
version 3 (https://hexagonmath.org/2612.00006v3), Section 3, Lemma `lem-cantor`: « An
infinite coset space `K/L`, where `K` is a countably based profinite group and `L` is closed,
has cardinality `2^{ℵ₀}` », the last step of the index `[Aut(F̂₂) : E] = 2^{ℵ₀}` of
Theorem `thm-index`. Montpellier folder 85, page 87 (« a-t-on `Ω⁺ = Ω` ? »).

## Main results

* `mk_quotient_eq_continuum` (`lem-cantor`): for a compact Hausdorff second countable
  topological group `K` (a countably based profinite group, for instance) and a closed
  subgroup `L` with `K/L` infinite, `#(K/L) = 𝔠`. As in the paper: `K/L` is compact and
  metrizable, has no isolated point (it is homogeneous and infinite), so it contains a Cantor
  set; a countable basis bounds it by `2^{ℵ₀}`. Total disconnectedness is not needed.
-/

@[expose] public section

namespace Grothendieck.Alderliefste2612_00006

open Cardinal Topology

/-- A second countable `T₀` space has at most continuum many points. -/
theorem mk_le_continuum_of_secondCountable (X : Type*) [TopologicalSpace X]
    [SecondCountableTopology X] [T0Space X] : #X ≤ 𝔠 := by
  obtain ⟨B, hBc, -, hB⟩ := TopologicalSpace.exists_countable_basis X
  let f : X → Set B := fun x => {s | x ∈ (s : Set X)}
  have hf : Function.Injective f := by
    intro x y hxy
    by_contra hne
    obtain ⟨U, hU, hxy'⟩ := exists_isOpen_xor_mem hne
    rcases hxy' with ⟨hx, hy⟩ | ⟨hy, hx⟩
    · obtain ⟨s, hs, hxs, hsU⟩ := hB.exists_subset_of_mem_open hx hU
      have : (⟨s, hs⟩ : B) ∈ f y := hxy ▸ hxs
      exact hy (hsU this)
    · obtain ⟨s, hs, hys, hsU⟩ := hB.exists_subset_of_mem_open hy hU
      have : (⟨s, hs⟩ : B) ∈ f x := hxy.symm ▸ hys
      exact hx (hsU this)
  calc #X ≤ #(Set B) := mk_le_of_injective hf
    _ = 2 ^ #B := mk_set
    _ ≤ 2 ^ ℵ₀ := power_le_power_left two_ne_zero (mk_le_aleph0_iff.2 hBc.to_subtype)
    _ = 𝔠 := two_power_aleph0

variable {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]

/-- In an infinite homogeneous compact space no point is isolated. -/
theorem neBot_nhdsNE_quotient [CompactSpace K] (L : Subgroup K) [Infinite (K ⧸ L)]
    (x : K ⧸ L) : (𝓝[≠] x).NeBot := by
  rw [Filter.neBot_iff]
  intro hx
  have hopen : IsOpen ({x} : Set (K ⧸ L)) := (isOpen_singleton_iff_punctured_nhds x).2 hx
  have : DiscreteTopology (K ⧸ L) := by
    refine discreteTopology_iff_isOpen_singleton.2 fun y => ?_
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
    have h := (Homeomorph.smul (b * a⁻¹) : K ⧸ L ≃ₜ K ⧸ L).isOpenMap _ hopen
    rwa [Set.image_singleton, Homeomorph.smul_apply, MulAction.Quotient.smul_mk, smul_eq_mul,
      inv_mul_cancel_right] at h
  have : Finite (K ⧸ L) := finite_of_compact_of_discrete
  exact not_finite (K ⧸ L)

/-- `lem-cantor`: an infinite coset space `K/L` of a compact Hausdorff second countable group
(a countably based profinite group, for instance) by a closed subgroup has the cardinality of
the continuum. -/
@[montpellier "85, 87"]
theorem mk_quotient_eq_continuum [CompactSpace K] [T2Space K] [SecondCountableTopology K]
    (L : Subgroup K) (hL : IsClosed (L : Set K)) [Infinite (K ⧸ L)] : #(K ⧸ L) = 𝔠 := by
  have : IsClosed (L : Set K) := hL
  refine le_antisymm (mk_le_continuum_of_secondCountable _) ?_
  let : MetricSpace (K ⧸ L) := TopologicalSpace.metrizableSpaceMetric _
  have hperf : Perfect (Set.univ : Set (K ⧸ L)) := by
    refine ⟨isClosed_univ, fun x _ => ?_⟩
    rw [AccPt, Filter.principal_univ, inf_top_eq]
    exact neBot_nhdsNE_quotient L x
  obtain ⟨f, -, -, hf⟩ := hperf.exists_nat_bool_injection Set.univ_nonempty
  simpa using lift_mk_le_lift_mk_of_injective hf

end Grothendieck.Alderliefste2612_00006
