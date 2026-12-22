/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import LeanPool.ClassificationOfSurfaces.Moise.PolygonalJordan
import Grothendieck.Attr

/-!
# Folder 71 (« Théorème de Jordan »): polygons in the plane

The polygonal statements of folder 71 that can be reached from the Jordan curve theorem for
polygons. That theorem is not in Mathlib; it is proved in lean-pool
(`LeanEval.Topology.ClassificationOfSurfaces.Moise.PolygonalCircle.polygonal_jordan`, following
Moise, *Geometric Topology in Dimensions 2 and 3*, ch. 2), with the interior and exterior regions
`interiorRegion`, `exteriorRegion`. A `PolygonalCircle` is a closed polygon with `n ≥ 3`
cyclically indexed vertices whose edges meet only as consecutive edges do: what folder 71 calls a
polygon, and, by that theorem, a J-polygon in the sense of the mémoire's Définition 1 (minus its
local condition b), not used here).

## Main results

* Page 18, Proposition. For two polygons `Γ, Γ'` such that `Γ \ Γ'` and `Γ' \ Γ` are nonempty and
  connected (which holds when `Γ ∩ Γ' = I` is a polygonal arc not reduced to a point: `Γ \ I` is
  then an open arc), one is in exactly one of the cases a) `Γ - I ⊆ Ext Γ'`, `Γ' - I ⊆ Ext Γ`;
  b) `Γ - I ⊆ Ext Γ'`, `Γ' - I ⊆ Int Γ`, or the inverse (`eighteen_dichotomy`,
  `eighteen_exclusive`); a) ⟺ `Int Γ' ⊆ Ext Γ` and `Int Γ ⊆ Ext Γ'` (`eighteen_a_iff`);
  b) ⟺ `Int Γ' ⊆ Int Γ` and `Ext Γ ⊆ Ext Γ'` (`eighteen_b_iff`). The page states the
  dichotomy without proof; the proof here is ours (the fourth case is excluded because `Ext Γ`
  is connected, unbounded and would miss `Γ'`). Not formalised: that `Γ'' = (Γ ∪ Γ') - (I - ∂I)`
  is a J-polygon with the interiors and exteriors the page gives (that needs `Γ''` as a
  `PolygonalCircle`, i.e. cutting and regluing vertex lists).
* Page 35, pencil margin « faux pour n = 3 ! » on the mémoire's Lemme XI (a J-polygon has two
  vertices `s, s'` with `]s, s'[ ⊆ int Γ`): for a triangle no two vertices are joined through the
  interior (`lemmeXI_false_three`). The hand of the pencil marks of pp. 35–36 is not
  distinguished with certainty from his.
* Page 16, b) for polygons: there is an open `U` with `U̇ = Γ` and `∁ Ū ≠ ∅`
  (`sixteen_b_polygon`).

## References

* A. Grothendieck, folder 71, pp. 16, 18, 35 (transcriptions `transcripts/71/batch-01.fr.tex`,
  `batch-02.fr.tex`, reading `transcripts/71/71.modern.tex` of the edition)
* E. E. Moise, *Geometric Topology in Dimensions 2 and 3*, Springer, 1977, ch. 2 (as cited by
  lean-pool; not checked here)
-/

@[expose] public section

namespace Grothendieck.Folder71

open Set LeanEval.Topology.ClassificationOfSurfaces.Moise

/-- The conclusions of the Jordan theorem used on page 18, for a set `Γ` of a space with a
bornology and two parts `I`, `O` (interior, exterior) of its complement. -/
structure JordanSplit {E : Type*} [TopologicalSpace E] [Bornology E] (Γ I O : Set E) : Prop where
  isOpen_I : IsOpen I
  isOpen_O : IsOpen O
  disjoint : Disjoint I O
  union : I ∪ O = Γᶜ
  isPreconnected_I : IsPreconnected I
  isPreconnected_O : IsPreconnected O
  isBounded_I : Bornology.IsBounded I
  not_isBounded_O : ¬ Bornology.IsBounded O
  closure_I : closure I ⊆ I ∪ Γ
  closure_O : closure O ⊆ O ∪ Γ
  subset_closure_I : Γ ⊆ closure I
  subset_closure_O : Γ ⊆ closure O

/-- The polygonal Jordan theorem of lean-pool, in the form used here. -/
theorem jordanSplit_polygon (J : PolygonalCircle) :
    JordanSplit J.carrier J.interiorRegion J.exteriorRegion := by
  refine ⟨J.isOpen_interiorRegion, J.isOpen_exteriorRegion, J.disjoint_interior_exterior,
    J.interior_union_exterior, J.isConnected_interiorRegion.isPreconnected,
    J.isConnected_exteriorRegion.isPreconnected, J.isBounded_interiorRegion,
    J.not_isBounded_exteriorRegion, ?_, ?_, ?_, ?_⟩
  · rw [closure_eq_self_union_frontier, J.frontier_interiorRegion]
  · rw [closure_eq_self_union_frontier, J.frontier_exteriorRegion]
  · exact J.frontier_interiorRegion ▸ frontier_subset_closure
  · exact J.frontier_exteriorRegion ▸ frontier_subset_closure

section Abstract

variable {E : Type*} [TopologicalSpace E] [Bornology E]
  {Γ I O Γ' I' O' : Set E}

/-- A preconnected set missing `Γ` lies inside or outside. -/
theorem JordanSplit.subset_or_subset (h : JordanSplit Γ I O) {S : Set E} (hS : IsPreconnected S)
    (hSΓ : Disjoint S Γ) : S ⊆ I ∨ S ⊆ O := by
  refine hS.subset_or_subset h.isOpen_I h.isOpen_O h.disjoint ?_
  rw [h.union]
  exact fun x hx hxΓ => Set.disjoint_left.mp hSΓ hx hxΓ

/-- A set adherent to `I` (resp. `O`) and missing `Γ` lies in `I` (resp. `O`). -/
theorem JordanSplit.subset_I_of_closure (h : JordanSplit Γ I O) {S : Set E}
    (hS : S ⊆ closure I) (hSΓ : Disjoint S Γ) : S ⊆ I := fun _ hx =>
  (h.closure_I (hS hx)).resolve_right fun hxΓ => Set.disjoint_left.mp hSΓ hx hxΓ

theorem JordanSplit.subset_O_of_closure (h : JordanSplit Γ I O) {S : Set E}
    (hS : S ⊆ closure O) (hSΓ : Disjoint S Γ) : S ⊆ O := fun _ hx =>
  (h.closure_O (hS hx)).resolve_right fun hxΓ => Set.disjoint_left.mp hSΓ hx hxΓ

theorem JordanSplit.disjoint_I (h : JordanSplit Γ I O) : Disjoint I Γ := by
  refine Set.disjoint_left.mpr fun x hx hxΓ => ?_
  have : x ∈ I ∪ O := Or.inl hx
  rw [h.union] at this
  exact this hxΓ

theorem JordanSplit.disjoint_O (h : JordanSplit Γ I O) : Disjoint O Γ := by
  refine Set.disjoint_left.mpr fun x hx hxΓ => ?_
  have : x ∈ I ∪ O := Or.inr hx
  rw [h.union] at this
  exact this hxΓ

/-- The fourth case is impossible: `Γ \ Γ' ⊆ Int Γ'` and `Γ' \ Γ ⊆ Int Γ` cannot both hold. -/
theorem JordanSplit.not_both_inside (h : JordanSplit Γ I O) (h' : JordanSplit Γ' I' O')
    (hA : (Γ \ Γ').Nonempty) (hAI : Γ \ Γ' ⊆ I') (hA'I : Γ' \ Γ ⊆ I) : False := by
  -- `O` misses `Γ'`, so it lies in `I'` or `O'`; being unbounded, in `O'`.
  have hOΓ' : Disjoint O Γ' := by
    refine Set.disjoint_left.mpr fun x hxO hxΓ' => ?_
    by_cases hxΓ : x ∈ Γ
    · exact Set.disjoint_left.mp h.disjoint_O hxO hxΓ
    · exact Set.disjoint_left.mp h.disjoint (hA'I ⟨hxΓ', hxΓ⟩) hxO
  have hOO' : O ⊆ O' := by
    rcases h'.subset_or_subset h.isPreconnected_O hOΓ' with hI | hO
    · exact absurd (h'.isBounded_I.subset hI) h.not_isBounded_O
    · exact hO
  -- `Γ \ Γ'` is adherent to `O`, hence to `O'`, and misses `Γ'`: it lies in `O'`.
  have hAO' : Γ \ Γ' ⊆ O' := h'.subset_O_of_closure
    (fun x hx => closure_mono hOO' (h.subset_closure_O hx.1))
    (Set.disjoint_left.mpr fun x hx hxΓ' => hx.2 hxΓ')
  obtain ⟨x, hx⟩ := hA
  exact Set.disjoint_left.mp h'.disjoint (hAI hx) (hAO' hx)

end Abstract

variable (J J' : PolygonalCircle)

/-- Page 18, Proposition: one is in case a) or in case b) (or its inverse). -/
@[montpellier "71, 18"]
theorem eighteen_dichotomy (hA : (J.carrier \ J'.carrier).Nonempty)
    (hAc : IsPreconnected (J.carrier \ J'.carrier))
    (hA'c : IsPreconnected (J'.carrier \ J.carrier)) :
    (J.carrier \ J'.carrier ⊆ J'.exteriorRegion ∧ J'.carrier \ J.carrier ⊆ J.exteriorRegion) ∨
    (J.carrier \ J'.carrier ⊆ J'.exteriorRegion ∧ J'.carrier \ J.carrier ⊆ J.interiorRegion) ∨
    (J.carrier \ J'.carrier ⊆ J'.interiorRegion ∧ J'.carrier \ J.carrier ⊆ J.exteriorRegion) := by
  have h := jordanSplit_polygon J
  have h' := jordanSplit_polygon J'
  have d1 : Disjoint (J.carrier \ J'.carrier) J'.carrier :=
    Set.disjoint_left.mpr fun x hx hx' => hx.2 hx'
  have d2 : Disjoint (J'.carrier \ J.carrier) J.carrier :=
    Set.disjoint_left.mpr fun x hx hx' => hx.2 hx'
  rcases h'.subset_or_subset hAc d1 with hAI | hAO <;>
    rcases h.subset_or_subset hA'c d2 with hA'I | hA'O
  · exact (h.not_both_inside h' hA hAI hA'I).elim
  · exact Or.inr (Or.inr ⟨hAI, hA'O⟩)
  · exact Or.inr (Or.inl ⟨hAO, hA'I⟩)
  · exact Or.inl ⟨hAO, hA'O⟩

/-- Page 18, Proposition: « s'excluant mutuellement » — the three cases exclude each other. -/
@[montpellier "71, 18"]
theorem eighteen_exclusive (hA : (J.carrier \ J'.carrier).Nonempty)
    (hA' : (J'.carrier \ J.carrier).Nonempty) :
    ¬ (J'.carrier \ J.carrier ⊆ J.exteriorRegion ∧ J'.carrier \ J.carrier ⊆ J.interiorRegion) ∧
    ¬ (J.carrier \ J'.carrier ⊆ J'.exteriorRegion ∧
      J.carrier \ J'.carrier ⊆ J'.interiorRegion) := by
  refine ⟨fun ⟨h1, h2⟩ => ?_, fun ⟨h1, h2⟩ => ?_⟩
  · obtain ⟨x, hx⟩ := hA'
    exact Set.disjoint_left.mp J.disjoint_interior_exterior (h2 hx) (h1 hx)
  · obtain ⟨x, hx⟩ := hA
    exact Set.disjoint_left.mp J'.disjoint_interior_exterior (h2 hx) (h1 hx)

/-- Page 18, case a): `Γ - I ⊆ Ext Γ'`, `Γ' - I ⊆ Ext Γ` ⟺ `Int Γ' ⊆ Ext Γ`, `Int Γ ⊆ Ext Γ'`. -/
@[montpellier "71, 18"]
theorem eighteen_a_iff (hA : (J.carrier \ J'.carrier).Nonempty)
    (hA' : (J'.carrier \ J.carrier).Nonempty) :
    (J.carrier \ J'.carrier ⊆ J'.exteriorRegion ∧ J'.carrier \ J.carrier ⊆ J.exteriorRegion) ↔
    (J'.interiorRegion ⊆ J.exteriorRegion ∧ J.interiorRegion ⊆ J'.exteriorRegion) := by
  have h := jordanSplit_polygon J
  have h' := jordanSplit_polygon J'
  -- If `Γ \ Γ' ⊆ Ext Γ'`, then `Int Γ'` misses `Γ`.
  have miss : ∀ {Γ Γ' I O I' O' : Set Plane}, JordanSplit Γ I O → JordanSplit Γ' I' O' →
      Γ \ Γ' ⊆ O' → (Γ' \ Γ).Nonempty → Γ' \ Γ ⊆ O → I' ⊆ O := by
    intro Γ Γ' I O I' O' h h' hAO' hA' hA'O
    have hdisj : Disjoint I' Γ := by
      refine Set.disjoint_left.mpr fun x hxI' hxΓ => ?_
      by_cases hxΓ' : x ∈ Γ'
      · exact Set.disjoint_left.mp h'.disjoint_I hxI' hxΓ'
      · exact Set.disjoint_left.mp h'.disjoint hxI' (hAO' ⟨hxΓ, hxΓ'⟩)
    rcases h.subset_or_subset h'.isPreconnected_I hdisj with hII | hIO
    · obtain ⟨y, hy⟩ := hA'
      have hyI : Γ' \ Γ ⊆ I := h.subset_I_of_closure
        (fun z hz => closure_mono hII (h'.subset_closure_I hz.1))
        (Set.disjoint_left.mpr fun z hz hzΓ => hz.2 hzΓ)
      exact (Set.disjoint_left.mp h.disjoint (hyI hy) (hA'O hy)).elim
    · exact hIO
  have back : ∀ {Γ Γ' I O I' O' : Set Plane}, JordanSplit Γ I O → JordanSplit Γ' I' O' →
      I' ⊆ O → Γ' \ Γ ⊆ O := by
    intro Γ Γ' I O I' O' h h' hIO
    exact h.subset_O_of_closure (fun z hz => closure_mono hIO (h'.subset_closure_I hz.1))
      (Set.disjoint_left.mpr fun z hz hzΓ => hz.2 hzΓ)
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨miss h h' h1 hA' h2, miss h' h h2 hA h1⟩
  · rintro ⟨h1, h2⟩
    exact ⟨back h' h h2, back h h' h1⟩

/-- Page 18, case b): `Γ - I ⊆ Ext Γ'`, `Γ' - I ⊆ Int Γ` ⟺ `Int Γ' ⊆ Int Γ`, `Ext Γ ⊆ Ext Γ'`. -/
@[montpellier "71, 18"]
theorem eighteen_b_iff (hA' : (J'.carrier \ J.carrier).Nonempty) :
    (J.carrier \ J'.carrier ⊆ J'.exteriorRegion ∧ J'.carrier \ J.carrier ⊆ J.interiorRegion) ↔
    (J'.interiorRegion ⊆ J.interiorRegion ∧ J.exteriorRegion ⊆ J'.exteriorRegion) := by
  have h := jordanSplit_polygon J
  have h' := jordanSplit_polygon J'
  have dA : Disjoint (J.carrier \ J'.carrier) J'.carrier :=
    Set.disjoint_left.mpr fun x hx hx' => hx.2 hx'
  have dA' : Disjoint (J'.carrier \ J.carrier) J.carrier :=
    Set.disjoint_left.mpr fun x hx hx' => hx.2 hx'
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · have hdisj : Disjoint J'.interiorRegion J.carrier := by
        refine Set.disjoint_left.mpr fun x hxI' hxΓ => ?_
        by_cases hxΓ' : x ∈ J'.carrier
        · exact Set.disjoint_left.mp h'.disjoint_I hxI' hxΓ'
        · exact Set.disjoint_left.mp h'.disjoint hxI' (h1 ⟨hxΓ, hxΓ'⟩)
      rcases h.subset_or_subset h'.isPreconnected_I hdisj with hII | hIO
      · exact hII
      · obtain ⟨y, hy⟩ := hA'
        have hyO := h.subset_O_of_closure
          (fun z (hz : z ∈ J'.carrier \ J.carrier) => closure_mono hIO (h'.subset_closure_I hz.1))
          dA' hy
        exact (Set.disjoint_left.mp h.disjoint (h2 hy) hyO).elim
    · have hdisj : Disjoint J.exteriorRegion J'.carrier := by
        refine Set.disjoint_left.mpr fun x hxO hxΓ' => ?_
        by_cases hxΓ : x ∈ J.carrier
        · exact Set.disjoint_left.mp h.disjoint_O hxO hxΓ
        · exact Set.disjoint_left.mp h.disjoint (h2 ⟨hxΓ', hxΓ⟩) hxO
      rcases h'.subset_or_subset h.isPreconnected_O hdisj with hI | hO
      · exact absurd (h'.isBounded_I.subset hI) h.not_isBounded_O
      · exact hO
  · rintro ⟨h1, h2⟩
    exact ⟨h'.subset_O_of_closure
        (fun z (hz : z ∈ J.carrier \ J'.carrier) => closure_mono h2 (h.subset_closure_O hz.1)) dA,
      h.subset_I_of_closure
        (fun z (hz : z ∈ J'.carrier \ J.carrier) => closure_mono h1 (h'.subset_closure_I hz.1))
        dA'⟩

/-- Two distinct vertices of a triangle are consecutive. -/
theorem zmod_three_adjacent {n : ℕ} (hn : n = 3) (a b : ZMod n) (hab : a ≠ b) :
    b = a + 1 ∨ a = b + 1 := by
  subst hn
  revert a b
  decide

/-- Page 35, pencil margin « faux pour n = 3 ! »: the mémoire's Lemme XI (a J-polygon has two
vertices `s, s'` with `s'` visible from `s` through the interior, `]s, s'[ ⊆ int Γ`) fails for
every triangle: two distinct vertices of a triangle are joined by an edge. -/
@[montpellier "71, 35"]
theorem lemmeXI_false_three (h3 : J.n = 3) :
    ¬ ∃ i j : ZMod J.n, J.vertex i ≠ J.vertex j ∧
      openSegment ℝ (J.vertex i) (J.vertex j) ⊆ J.interiorRegion := by
  rintro ⟨i, j, hne, hsub⟩
  have hij : i ≠ j := fun h => hne (h ▸ rfl)
  have hcar : openSegment ℝ (J.vertex i) (J.vertex j) ⊆ J.carrier := by
    rcases zmod_three_adjacent h3 i j hij with h | h
    · subst h
      exact (openSegment_subset_segment _ _ _).trans
        (subset_iUnion (fun k => J.edgeSegment k) i)
    · subst h
      rw [openSegment_symm]
      exact (openSegment_subset_segment _ _ _).trans
        (subset_iUnion (fun k => J.edgeSegment k) j)
  have hmem : (1 / 2 : ℝ) • J.vertex i + (1 / 2 : ℝ) • J.vertex j ∈
      openSegment ℝ (J.vertex i) (J.vertex j) :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
  have hI := hsub hmem
  have hC := hcar hmem
  have hIE : (1 / 2 : ℝ) • J.vertex i + (1 / 2 : ℝ) • J.vertex j ∈
      J.interiorRegion ∪ J.exteriorRegion := Or.inl hI
  rw [J.interior_union_exterior] at hIE
  exact hIE hC

/-- Page 16, b) for a polygon: there is an open `U` with `U̇ = Γ` and `∁ Ū ≠ ∅` (`U` the
interior). -/
@[montpellier "71, 16"]
theorem sixteen_b_polygon :
    ∃ U : Set Plane, IsOpen U ∧ closure U \ U = J.carrier ∧ (closure U)ᶜ.Nonempty := by
  refine ⟨J.interiorRegion, J.isOpen_interiorRegion, ?_, ?_⟩
  · rw [← J.isOpen_interiorRegion.frontier_eq, J.frontier_interiorRegion]
  · obtain ⟨x, hx⟩ := J.isConnected_exteriorRegion.nonempty
    refine ⟨x, fun hcl => ?_⟩
    have hcl' : x ∈ J.interiorRegion ∪ J.carrier := by
      rw [← PolygonalCircle.closedRegion_eq_union]
      exact hcl
    rcases hcl' with h | h
    · exact Set.disjoint_left.mp J.disjoint_interior_exterior h hx
    · exact Set.disjoint_left.mp (jordanSplit_polygon J).disjoint_O hx h

end Grothendieck.Folder71
