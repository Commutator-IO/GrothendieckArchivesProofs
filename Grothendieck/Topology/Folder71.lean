/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
import Grothendieck.Attr

/-!
# Folder 71 (« Théorème de Jordan »): open pairs, a closed set in two pieces, pseudo-partitions

Folder 71 is about the Jordan *curve* theorem (a simple closed curve, or a polygon, separates the
plane), not about Jordan's theorem on finite linear groups. This file takes the general-topology
sequence of his own leaves, numbered 1), 3), 4), 5), 6) by him and spread over pages 9, 11, 7
and 5 (2) is not in the folder), and the « a fortiori » steps of pages 13 and 16. The polygonal
statements are in `Grothendieck.Topology.Folder71Polygons`, the algebra of page 10 in
`Grothendieck.GroupTheory.Folder71Hurwitz`.

Notation as on the pages: for an open `U`, `U̇ = closure U \ U`; for a closed `K`,
`K̇ = K \ interior K`; `∁` is the complement.

## Main results

* Page 9, 1). For two open sets `U, V`, the conditions a) `U = ∁ V̄`, `V = ∁ Ū`;
  b) `U ∩ V = ∅`, `∁(U ∪ V) ⊆ Ū ∩ V̄`; c) `U ∩ V = ∅`, `X = closure (U ∪ V)`, `U̇ = V̇`
  are equivalent (`pair_a_iff_b`, `pair_a_iff_c`), with equality in b) (`pair_b_eq`), and imply
  d) `Ū ∩ V̄ = U̇ = V̇` (`pair_a_imp_d`). d) alone does not imply a) (`pair_d_not_imp_a`,
  `U = V = ∅` in a point); d) with `U ∪ V` dense does (`pair_d_dense_imp_a`). After d) the
  facsimile has a small added mark in another ink (read « ⇐ » or « ? » by the second
  transcription, absent from ours): the page may already restrict d) to one direction, so the
  converse is not called false on the page. A partner `V` exists iff `∁ Ū` is dense in `∁ U`
  (`exists_pair_iff`).
* Page 9, 3). `K` closed, `U_K, U'_K` relatively open in `K` with `Ū_K = K \ U'_K`,
  `Ū'_K = K \ U_K`; `C = Ū_K ∩ Ū'_K`, `B = U_K ∩ K̇`, `U = U_K \ B`, `V = ∁ Ū_K`.
  Always: `U = Int U_K` (`three_U_eq`), `V = Int (∁ U_K) = ∁ U_K \ C` (`three_V_eq`),
  `U = ∁ V̄` (`three_U_eq_compl_closure`), `V ⊆ ∁ U_K ⊆ V̄` (`three_V_subset`). The page also
  asserts `V = ∁ Ū` and `U̇ = V̇ = B ∪ C`; these fail when a point of `B` is not adherent to `U`
  (`three_false`: `K = {0}` in `ℝ`), and hold once `B ⊆ Ū` (`three_corrected`), e.g. when `K` is
  the closure of its interior.
* Page 9, Cor. `∁ U_K` is locally closed iff `B` is closed iff `B̄ ∩ C = ∅`, and `K̇ ∩ C = ∅`
  suffices (`three_cor`, `three_cor_closed_iff`, `three_cor_of_disjoint`).
* Page 11, 3) continued. Under `K̇ ∩ C = ∅` and `B ⊆ Ū`, `B' ⊆ Ū'`, the six sets
  `U, U', W = ∁K, B, B', C` form a pseudo-partition (`three_pseudoPartition`); without
  `B ⊆ Ū` the relation `Ū ∩ W̄ = B` fails (`three_false`).
* Page 11, 4). With the definition `IsPseudoPartition` (ours: the page uses the word without
  defining it), a) ⟺ b) for three open sets (`four_iff`).
* Page 11, « Il revient au même de se donner »: the two data are not equivalent under the
  correspondence of 3) without the same missing hypothesis (`eleven_same_data_false`).
* Page 7, 5). For a closed `K` and pairwise disjoint relatively open `U_i` with
  `K̇ ⊆ ⋃ U_i`, `B_i = K̇ ∩ U_i`: with `X_i = X \ U'_i` and `U'_i = ⋃_{j ≠ i} U_j` (the
  facsimile and the second transcription read `X \ U'_i`; our transcription drops the prime),
  `X_i` is locally closed, `closure X_i = X_i ∪ (K̇ \ B_i)` (`five_closure`,
  `five_isLocallyClosed`), and `closure W ∩ K = K̇`, `K̇ ∩ X_i = B_i`,
  `closure W ∩ X_i = W ∪ B_i` (`five_W`).
* Page 5. His question « exiger `⋃ C_i ⊆ int K`, i.e. `C_i ∩ K̇ = ∅` ? »: the condition
  follows from `K̇ ⊆ ⋃ U_i` (`five_check`), and the « i.e. » is right (`five_check_iff`).
* Page 13, c) ⟹ a), and page 16, b): the steps that are pure topology (`theta_a_fortiori`,
  `sixteen_b_not_preconnected`, `sixteen_b_isClopen`).

Not formalised here: the gluing space `𝒳` of page 5 and its local properties, the struck
computation of pages 6 and 12, the theta equivalence of page 13 beyond the « a fortiori » step.

## References

* A. Grothendieck, folder 71, pp. 5, 7, 9, 11, 13, 16 (transcription
  `transcripts/71/batch-01.fr.tex`, reading `transcripts/71/71.modern.tex` of the edition)
* The second transcription (Book V of an independent edition), scans 6–17.
-/

@[expose] public section

namespace Grothendieck.Folder71

open Set Topology Function

variable {X : Type*} [TopologicalSpace X]

/-! ### Page 9, 1): two open sets each the exterior of the other -/

section Pairs

variable {U V : Set X}

/-- Two disjoint open sets: each is disjoint from the closure of the other. -/
theorem notMem_closure_of_disjoint (hU : IsOpen U) (hd : Disjoint U V) {x : X} (hx : x ∈ U) :
    x ∉ closure V :=
  fun h => Set.disjoint_left.mp (hd.closure_right hU) hx h

/-- Page 9, 1): a) ⟺ b). -/
@[montpellier "71, 9"]
theorem pair_a_iff_b (hU : IsOpen U) (hV : IsOpen V) :
    (U = (closure V)ᶜ ∧ V = (closure U)ᶜ) ↔
      (Disjoint U V ∧ (U ∪ V)ᶜ ⊆ closure U ∩ closure V) := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, fun x hx => ?_⟩
    · rw [h1]
      exact disjoint_compl_left.mono_right subset_closure
    · simp only [compl_union, mem_inter_iff, mem_compl_iff] at hx
      refine ⟨?_, ?_⟩
      · by_contra h
        exact hx.2 (h2 ▸ h)
      · by_contra h
        exact hx.1 (h1 ▸ h)
  · rintro ⟨hd, hc⟩
    refine ⟨Set.ext fun x => ⟨fun hx => notMem_closure_of_disjoint hU hd hx, fun hx => ?_⟩,
      Set.ext fun x => ⟨fun hx => notMem_closure_of_disjoint hV hd.symm hx, fun hx => ?_⟩⟩
    · by_contra hxU
      have hxV : x ∉ V := fun h => hx (subset_closure h)
      exact hx (hc (by simp [hxU, hxV])).2
    · by_contra hxV
      have hxU : x ∉ U := fun h => hx (subset_closure h)
      exact hx (hc (by simp [hxU, hxV])).1

/-- Page 9, 1) b): « d'où égalité »: under b), `∁(U ∪ V) = Ū ∩ V̄`. -/
@[montpellier "71, 9"]
theorem pair_b_eq (hU : IsOpen U) (hV : IsOpen V) (hd : Disjoint U V)
    (hc : (U ∪ V)ᶜ ⊆ closure U ∩ closure V) : (U ∪ V)ᶜ = closure U ∩ closure V := by
  refine hc.antisymm fun x ⟨hxU, hxV⟩ => ?_
  simp only [compl_union, mem_inter_iff, mem_compl_iff]
  exact ⟨fun h => notMem_closure_of_disjoint hU hd h hxV,
    fun h => notMem_closure_of_disjoint hV hd.symm h hxU⟩

/-- Page 9, 1): a) ⟺ c). -/
@[montpellier "71, 9"]
theorem pair_a_iff_c (hU : IsOpen U) (hV : IsOpen V) :
    (U = (closure V)ᶜ ∧ V = (closure U)ᶜ) ↔
      (Disjoint U V ∧ closure (U ∪ V) = univ ∧ closure U \ U = closure V \ V) := by
  rw [pair_a_iff_b hU hV]
  constructor
  · rintro ⟨hd, hc⟩
    have he := pair_b_eq hU hV hd hc
    refine ⟨hd, eq_univ_of_forall fun x => ?_, Set.ext fun x => ?_⟩
    · rw [closure_union]
      by_cases hx : x ∈ U ∪ V
      · rcases hx with h | h
        · exact Or.inl (subset_closure h)
        · exact Or.inr (subset_closure h)
      · exact Or.inl (hc hx).1
    · have hxe := Set.ext_iff.mp he x
      simp only [compl_union, mem_inter_iff, mem_compl_iff] at hxe
      simp only [mem_sdiff]
      constructor
      · rintro ⟨h1, h2⟩
        by_cases hxV : x ∈ V
        · exact absurd h1 (notMem_closure_of_disjoint hV hd.symm hxV)
        · exact ⟨(hxe.mp ⟨h2, hxV⟩).2, hxV⟩
      · rintro ⟨h1, h2⟩
        by_cases hxU : x ∈ U
        · exact absurd h1 (notMem_closure_of_disjoint hU hd hxU)
        · exact ⟨(hxe.mp ⟨hxU, h2⟩).1, hxU⟩
  · rintro ⟨hd, hcl, hfr⟩
    refine ⟨hd, fun x hx => ?_⟩
    simp only [compl_union, mem_inter_iff, mem_compl_iff] at hx
    have hx' : x ∈ closure (U ∪ V) := hcl ▸ mem_univ x
    rw [closure_union] at hx'
    rcases hx' with h | h
    · exact ⟨h, ((Set.ext_iff.mp hfr x).mp ⟨h, hx.1⟩).1⟩
    · exact ⟨((Set.ext_iff.mp hfr x).mpr ⟨h, hx.2⟩).1, h⟩

/-- Page 9, 1): a) ⟹ d). -/
@[montpellier "71, 9"]
theorem pair_a_imp_d (hU : IsOpen U) (hV : IsOpen V) (h : U = (closure V)ᶜ ∧ V = (closure U)ᶜ) :
    closure U ∩ closure V = closure U \ U ∧ closure U \ U = closure V \ V := by
  have hc := (pair_a_iff_c hU hV).mp h
  refine ⟨Set.ext fun x => ?_, hc.2.2⟩
  simp only [mem_inter_iff, mem_sdiff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun hx => notMem_closure_of_disjoint hU hc.1 hx h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    by_contra h3
    exact h2 (h.1 ▸ h3)

/-- Page 9, 1): d) does not imply a) — in a point, `U = V = ∅` satisfy d) and not a). (After d)
the facsimile has a small added mark that may restrict it to one direction; see the module
docstring.) -/
@[montpellier "71, 9"]
theorem pair_d_not_imp_a :
    ∃ (U V : Set Unit), IsOpen U ∧ IsOpen V ∧
      (closure U ∩ closure V = closure U \ U ∧ closure U \ U = closure V \ V) ∧
      ¬ (U = (closure V)ᶜ ∧ V = (closure U)ᶜ) := by
  refine ⟨∅, ∅, isOpen_empty, isOpen_empty, by simp, ?_⟩
  simp

/-- Page 9, 1), corrected: d) together with `U ∪ V` dense gives a). -/
theorem pair_d_dense_imp_a (hU : IsOpen U) (hV : IsOpen V)
    (hd : closure U ∩ closure V = closure U \ U ∧ closure U \ U = closure V \ V)
    (hdense : closure (U ∪ V) = univ) : U = (closure V)ᶜ ∧ V = (closure U)ᶜ := by
  refine (pair_a_iff_c hU hV).mpr ⟨Set.disjoint_left.mpr fun x hxU hxV => ?_, hdense, hd.2⟩
  have : x ∈ closure U ∩ closure V := ⟨subset_closure hxU, subset_closure hxV⟩
  rw [hd.1] at this
  exact this.2 hxU

/-- Page 9, 1): « Pour `U` fixé, il existe `V` … ssi `V = ∁ Ū` est dense dans `∁ U` »: a
partner exists iff `∁ U ⊆ closure (∁ Ū)`, and it is then `∁ Ū`. -/
@[montpellier "71, 9"]
theorem exists_pair_iff (hU : IsOpen U) :
    (∃ V, IsOpen V ∧ U = (closure V)ᶜ ∧ V = (closure U)ᶜ) ↔ Uᶜ ⊆ closure (closure U)ᶜ := by
  constructor
  · rintro ⟨V, -, h1, h2⟩
    rw [← h2, h1, compl_compl]
  · intro h
    refine ⟨(closure U)ᶜ, isClosed_closure.isOpen_compl, ?_, rfl⟩
    have hd : Disjoint U (closure U)ᶜ := disjoint_compl_right.mono_left subset_closure
    refine Set.ext fun x => ⟨fun hx => notMem_closure_of_disjoint hU hd hx, fun hx => ?_⟩
    by_contra hxU
    exact hx (h hxU)

end Pairs

/-! ### Page 9, 3): a closed set cut into two relatively open pieces -/

section Three

variable {K UK UK' : Set X}

/-- A relatively open subset `A = K ∩ O` of `K`: the points of `A` adherent to `∁ A` are exactly
those on `K̇ = K \ int K`. -/
theorem closure_compl_diff (O : Set X) (hO : IsOpen O) {A : Set X} (hA : A = K ∩ O) :
    closure Aᶜ \ Aᶜ = A ∩ (K \ interior K) := by
  ext x
  simp only [mem_sdiff, mem_compl_iff, not_not, mem_inter_iff]
  constructor
  · rintro ⟨hcl, hxA⟩
    have hxK : x ∈ K := (hA ▸ hxA).1
    refine ⟨hxA, hxK, fun hint => ?_⟩
    have hN : O ∩ interior K ∈ 𝓝 x :=
      Filter.inter_mem (hO.mem_nhds (hA ▸ hxA).2) (isOpen_interior.mem_nhds hint)
    obtain ⟨y, ⟨hyO, hyK⟩, hyA⟩ := mem_closure_iff_nhds.mp hcl _ hN
    exact hyA (hA ▸ ⟨interior_subset hyK, hyO⟩)
  · rintro ⟨hxA, -, hnot⟩
    refine ⟨?_, hxA⟩
    have hsub : Kᶜ ⊆ Aᶜ := compl_subset_compl.mpr (hA ▸ inter_subset_left)
    apply closure_mono hsub
    rw [closure_compl]
    exact hnot

/-- A set is locally closed iff `closure s \ s` is closed. -/
theorem isLocallyClosed_iff_isClosed_closure_diff {s : Set X} :
    IsLocallyClosed s ↔ IsClosed (closure s \ s) := by
  rw [isLocallyClosed_iff_isOpen_coborder, coborder, isOpen_compl_iff]

/-- `K̇ = K \ int K` is closed when `K` is. -/
theorem isClosed_bd (hK : IsClosed K) : IsClosed (K \ interior K) :=
  hK.inter isOpen_interior.isClosed_compl

/-- The three pieces: `K = U_K ⊔ U'_K ⊔ C` and the closures, as membership facts. -/
theorem three_mem (hUK : ∃ O, IsOpen O ∧ UK = K ∩ O) (hUK' : ∃ O, IsOpen O ∧ UK' = K ∩ O)
    (h1 : closure UK = K \ UK') (h2 : closure UK' = K \ UK) (x : X) :
    (x ∈ UK → x ∈ K) ∧ (x ∈ UK' → x ∈ K) ∧ ¬ (x ∈ UK ∧ x ∈ UK') ∧
      (x ∈ closure UK ↔ x ∈ K ∧ x ∉ UK') ∧ (x ∈ closure UK' ↔ x ∈ K ∧ x ∉ UK) := by
  obtain ⟨O, -, hO⟩ := hUK
  obtain ⟨O', -, hO'⟩ := hUK'
  have a : x ∈ UK → x ∈ K := fun h => (hO ▸ h).1
  have b : x ∈ UK' → x ∈ K := fun h => (hO' ▸ h).1
  refine ⟨a, b, fun ⟨hx, hx'⟩ => ?_, by rw [h1]; rfl, by rw [h2]; rfl⟩
  have : x ∈ closure UK := subset_closure hx
  rw [h1] at this
  exact this.2 hx'

/-- Page 9, 3): `U = U_K \ B = Int (U_K)`. -/
@[montpellier "71, 9"]
theorem three_U_eq (hUK : ∃ O, IsOpen O ∧ UK = K ∩ O) :
    UK \ (UK ∩ (K \ interior K)) = interior UK := by
  obtain ⟨O, hO, hUKO⟩ := hUK
  ext x
  simp only [mem_sdiff, mem_inter_iff, not_and, not_not]
  constructor
  · rintro ⟨hx, hxi⟩
    have hint := hxi hx (hUKO ▸ hx).1
    have hN : O ∩ interior K ∈ 𝓝 x :=
      Filter.inter_mem (hO.mem_nhds (hUKO ▸ hx).2) (isOpen_interior.mem_nhds hint)
    exact mem_interior_iff_mem_nhds.mpr
      (Filter.mem_of_superset hN fun y ⟨hyO, hyK⟩ => hUKO ▸ ⟨interior_subset hyK, hyO⟩)
  · intro hx
    have hsub : UK ⊆ K := hUKO ▸ inter_subset_left
    exact ⟨interior_subset hx, fun _ _ => interior_mono hsub hx⟩

/-- Page 9, 3): `V = X \ Ū_K = (X \ U_K) \ C = Int (X_1)`, `X_1 = X \ U_K`. -/
@[montpellier "71, 9"]
theorem three_V_eq (hUK : ∃ O, IsOpen O ∧ UK = K ∩ O) (hUK' : ∃ O, IsOpen O ∧ UK' = K ∩ O)
    (h1 : closure UK = K \ UK') (h2 : closure UK' = K \ UK) :
    (closure UK)ᶜ = UKᶜ \ (closure UK ∩ closure UK') ∧ (closure UK)ᶜ = interior UKᶜ := by
  refine ⟨Set.ext fun x => ?_, interior_compl.symm⟩
  obtain ⟨a, b, c, d, e⟩ := three_mem hUK hUK' h1 h2 x
  have f : x ∈ UK → x ∈ closure UK := fun h => subset_closure h
  simp only [mem_compl_iff, mem_sdiff, mem_inter_iff]
  tauto

/-- `int Ū_K = int U_K`: the points of `C` and of `B` are adherent to the outside of `Ū_K`. -/
theorem three_interior_closure (hK : IsClosed K) (hUK : ∃ O, IsOpen O ∧ UK = K ∩ O)
    (hUK' : ∃ O, IsOpen O ∧ UK' = K ∩ O) (h1 : closure UK = K \ UK')
    (h2 : closure UK' = K \ UK) : interior (closure UK) = interior UK := by
  refine Subset.antisymm (fun x hx => ?_) (interior_mono subset_closure)
  rw [← three_U_eq hUK]
  have hxcl := interior_subset hx
  obtain ⟨-, -, -, d, e⟩ := three_mem hUK hUK' h1 h2 x
  have hN := mem_interior_iff_mem_nhds.mp hx
  -- `x ∈ U_K`: otherwise `x ∈ C ⊆ Ū'_K`, and `U'_K` misses `Ū_K`.
  have hxUK : x ∈ UK := by
    by_contra hn
    have hxC : x ∈ closure UK' := e.mpr ⟨(d.mp hxcl).1, hn⟩
    obtain ⟨y, hy1, hy2⟩ := mem_closure_iff_nhds.mp hxC _ hN
    obtain ⟨-, -, -, d', -⟩ := three_mem hUK hUK' h1 h2 y
    exact (d'.mp hy1).2 hy2
  refine ⟨hxUK, fun h => h.2.2 ?_⟩
  -- `x ∈ int K`, since `Ū_K ⊆ K` is a neighbourhood of `x`.
  have hsub : closure UK ⊆ K :=
    hK.closure_subset_iff.mpr fun y hy => (three_mem hUK hUK' h1 h2 y).1 hy
  exact interior_mono hsub hx

/-- Page 9, 3): `U = ∁ V̄`, which holds without further hypothesis. -/
@[montpellier "71, 9"]
theorem three_U_eq_compl_closure (hK : IsClosed K) (hUK : ∃ O, IsOpen O ∧ UK = K ∩ O)
    (hUK' : ∃ O, IsOpen O ∧ UK' = K ∩ O) (h1 : closure UK = K \ UK')
    (h2 : closure UK' = K \ UK) :
    UK \ (UK ∩ (K \ interior K)) = (closure (closure UK)ᶜ)ᶜ := by
  rw [closure_compl, compl_compl, three_interior_closure hK hUK hUK' h1 h2, three_U_eq hUK]

/-- Page 9, 3): `V ⊆ X_1 ⊆ V̄`. -/
@[montpellier "71, 9"]
theorem three_V_subset (hUK : ∃ O, IsOpen O ∧ UK = K ∩ O) (hUK' : ∃ O, IsOpen O ∧ UK' = K ∩ O)
    (h1 : closure UK = K \ UK') (h2 : closure UK' = K \ UK) :
    (closure UK)ᶜ ⊆ UKᶜ ∧ UKᶜ ⊆ closure (closure UK)ᶜ := by
  refine ⟨compl_subset_compl.mpr subset_closure, fun x hx => ?_⟩
  by_cases hxcl : x ∈ closure UK
  · -- `x ∈ C ⊆ Ū'_K`, and `U'_K ⊆ ∁ Ū_K`.
    have hxC : x ∈ closure UK' :=
      (three_mem hUK hUK' h1 h2 x).2.2.2.2.mpr
        ⟨((three_mem hUK hUK' h1 h2 x).2.2.2.1.mp hxcl).1, hx⟩
    refine closure_mono (show UK' ⊆ (closure UK)ᶜ from fun y hy hy' => ?_) hxC
    exact ((three_mem hUK hUK' h1 h2 y).2.2.2.1.mp hy').2 hy
  · exact subset_closure hxcl

/-- Under `B ⊆ Ū`, `Ū = Ū_K`. -/
theorem three_closure_eq (hUK : ∃ O, IsOpen O ∧ UK = K ∩ O)
    (hB : UK ∩ (K \ interior K) ⊆ closure (interior UK)) :
    closure (interior UK) = closure UK := by
  refine Subset.antisymm (closure_mono interior_subset) ?_
  rw [← three_U_eq hUK, isClosed_closure.closure_subset_iff]
  intro x hx
  by_cases hxB : x ∈ UK ∩ (K \ interior K)
  · rw [three_U_eq hUK]
    exact hB hxB
  · exact subset_closure ⟨hx, hxB⟩

/-- The membership facts of page 9, 3), in the four atoms `x ∈ K`, `x ∈ U_K`, `x ∈ U'_K`,
`x ∈ int K`. -/
theorem three_atoms (hUK : ∃ O, IsOpen O ∧ UK = K ∩ O) (hUK' : ∃ O, IsOpen O ∧ UK' = K ∩ O)
    (h1 : closure UK = K \ UK') (h2 : closure UK' = K \ UK) :
    (∀ x, x ∈ closure UK ↔ x ∈ K ∧ x ∉ UK') ∧ (∀ x, x ∈ closure UK' ↔ x ∈ K ∧ x ∉ UK) ∧
      (∀ x, x ∈ interior UK ↔ x ∈ UK ∧ x ∈ interior K) ∧
      (∀ x, x ∈ interior UK' ↔ x ∈ UK' ∧ x ∈ interior K) ∧
      (∀ x, x ∈ closure Kᶜ ↔ x ∉ interior K) ∧
      (∀ x, (x ∈ UK → x ∈ K) ∧ (x ∈ UK' → x ∈ K) ∧ ¬ (x ∈ UK ∧ x ∈ UK') ∧
        (x ∈ interior K → x ∈ K)) := by
  refine ⟨fun x => by rw [h1]; rfl, fun x => by rw [h2]; rfl, fun x => ?_, fun x => ?_,
    fun x => by rw [closure_compl]; rfl, fun x => ?_⟩
  · obtain ⟨a, -⟩ := three_mem hUK hUK' h1 h2 x
    rw [← three_U_eq hUK]
    simp only [mem_sdiff, mem_inter_iff]
    tauto
  · obtain ⟨-, b, -⟩ := three_mem hUK hUK' h1 h2 x
    rw [← three_U_eq hUK']
    simp only [mem_sdiff, mem_inter_iff]
    tauto
  · obtain ⟨a, b, c, -⟩ := three_mem hUK hUK' h1 h2 x
    exact ⟨a, b, c, fun h => interior_subset h⟩

/-- Page 9, 3), corrected: when every point of `B` is adherent to `U` (for instance when `K` is
the closure of its interior), `V = ∁ Ū` and `U̇ = V̇ = Ū ∩ V̄ = ∁(U ∪ V) = B ∪ C`. -/
theorem three_corrected (hK : IsClosed K) (hUK : ∃ O, IsOpen O ∧ UK = K ∩ O)
    (hUK' : ∃ O, IsOpen O ∧ UK' = K ∩ O) (h1 : closure UK = K \ UK')
    (h2 : closure UK' = K \ UK) (hB : UK ∩ (K \ interior K) ⊆ closure (interior UK)) :
    (closure UK)ᶜ = (closure (interior UK))ᶜ ∧
      closure (interior UK) \ interior UK =
        UK ∩ (K \ interior K) ∪ closure UK ∩ closure UK' ∧
      closure (closure UK)ᶜ \ (closure UK)ᶜ =
        UK ∩ (K \ interior K) ∪ closure UK ∩ closure UK' ∧
      closure (interior UK) ∩ closure (closure UK)ᶜ =
        UK ∩ (K \ interior K) ∪ closure UK ∩ closure UK' ∧
      (interior UK ∪ (closure UK)ᶜ)ᶜ = UK ∩ (K \ interior K) ∪ closure UK ∩ closure UK' := by
  have hcl := three_closure_eq hUK hB
  have hint := three_interior_closure hK hUK hUK' h1 h2
  have hclV : closure (closure UK)ᶜ = (interior UK)ᶜ := by
    rw [closure_compl, hint]
  rw [hcl, hclV]
  obtain ⟨c1, c2, i1, -, -, f⟩ := three_atoms hUK hUK' h1 h2
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩ <;>
  · ext x
    have := f x
    simp only [mem_sdiff, mem_inter_iff, mem_union, mem_compl_iff, c1, c2, i1]
    tauto

/-- Page 9, 3), as written, fails: `K = {0}` in `ℝ`, `U_K = K`, `U'_K = ∅` satisfy the hypotheses
of the page (and `B ∩ C = ∅`, `K̇ ∩ C = ∅`), but `V ≠ ∁ Ū` (the point `0` of `B` is not adherent
to `U = ∅`). The same example contradicts the relation `Ū ∩ W̄ = B` of page 11. -/
@[montpellier "71, 9"]
theorem three_false :
    ∃ K UK UK' : Set ℝ, IsClosed K ∧ (∃ O, IsOpen O ∧ UK = K ∩ O) ∧
      (∃ O, IsOpen O ∧ UK' = K ∩ O) ∧ closure UK = K \ UK' ∧ closure UK' = K \ UK ∧
      Disjoint (K \ interior K) (closure UK ∩ closure UK') ∧
      (closure UK)ᶜ ≠ (closure (interior UK))ᶜ ∧
      closure (interior UK) ∩ closure Kᶜ ≠ UK ∩ (K \ interior K) := by
  refine ⟨{0}, {0}, ∅, isClosed_singleton, ⟨univ, isOpen_univ, by simp⟩,
    ⟨∅, isOpen_empty, by simp⟩, by simp, by simp, by simp, ?_, ?_⟩
  · rw [interior_singleton, closure_empty, compl_empty, closure_singleton]
    intro h
    have h0 : (0 : ℝ) ∈ ({0} : Set ℝ)ᶜ := h ▸ mem_univ _
    exact h0 rfl
  · simp [interior_singleton]

/-- Page 9, Cor.: `X_1 = ∁ U_K` is locally closed iff `B = U_K ∩ K̇` is closed. -/
@[montpellier "71, 9"]
theorem three_cor (hUK : ∃ O, IsOpen O ∧ UK = K ∩ O) :
    IsLocallyClosed UKᶜ ↔ IsClosed (UK ∩ (K \ interior K)) := by
  obtain ⟨O, hO, hUKO⟩ := hUK
  rw [isLocallyClosed_iff_isClosed_closure_diff, closure_compl_diff O hO hUKO]

/-- Page 9, Cor.: `B` is closed iff `B̄ ∩ C = ∅`. -/
@[montpellier "71, 9"]
theorem three_cor_closed_iff (hK : IsClosed K) (hUK : ∃ O, IsOpen O ∧ UK = K ∩ O)
    (hUK' : ∃ O, IsOpen O ∧ UK' = K ∩ O) (h1 : closure UK = K \ UK')
    (h2 : closure UK' = K \ UK) :
    IsClosed (UK ∩ (K \ interior K)) ↔
      Disjoint (closure (UK ∩ (K \ interior K))) (closure UK ∩ closure UK') := by
  constructor
  · intro hc
    rw [hc.closure_eq]
    refine Set.disjoint_left.mpr fun x hx hxC => ?_
    exact ((three_mem hUK hUK' h1 h2 x).2.2.2.2.mp hxC.2).2 hx.1
  · intro hd
    refine closure_subset_iff_isClosed.mp fun x hx => ?_
    have hx1 : x ∈ closure UK := closure_mono inter_subset_left hx
    have hx2 : x ∈ K \ interior K :=
      (isClosed_bd hK).closure_subset_iff.mpr inter_subset_right hx
    refine ⟨?_, hx2⟩
    by_contra hn
    obtain ⟨a, b, c, d, e⟩ := three_mem hUK hUK' h1 h2 x
    exact Set.disjoint_left.mp hd hx ⟨hx1, e.mpr ⟨(d.mp hx1).1, hn⟩⟩

/-- Page 9, Cor.: « Il suffit pour ceci que `K̇ ∩ C = ∅` ». -/
@[montpellier "71, 9"]
theorem three_cor_of_disjoint (hK : IsClosed K) (hUK : ∃ O, IsOpen O ∧ UK = K ∩ O)
    (hUK' : ∃ O, IsOpen O ∧ UK' = K ∩ O) (h1 : closure UK = K \ UK')
    (h2 : closure UK' = K \ UK) (hd : Disjoint (K \ interior K) (closure UK ∩ closure UK')) :
    IsLocallyClosed UKᶜ := by
  rw [three_cor hUK, three_cor_closed_iff hK hUK hUK' h1 h2]
  exact hd.mono_left ((isClosed_bd hK).closure_subset_iff.mpr inter_subset_right)

end Three

/-! ### Page 11, 4): pseudo-partitions -/

/-- Six parts `U, U', W, B, B', C` of `X` form a *pseudo-partition* (the page uses the word
without defining it; the definition is ours, read off the relations the page lists): they
partition `X`, `U, U', W` are open, and `Ū = U ∪ B ∪ C`, `Ū' = U' ∪ B' ∪ C`,
`W̄ = W ∪ B ∪ B'`. -/
structure IsPseudoPartition (U U' W B B' C : Set X) : Prop where
  isOpen_U : IsOpen U
  isOpen_U' : IsOpen U'
  isOpen_W : IsOpen W
  disj_UU' : Disjoint U U'
  disj_UW : Disjoint U W
  disj_U'W : Disjoint U' W
  disj_BB' : Disjoint B B'
  disj_BC : Disjoint B C
  disj_B'C : Disjoint B' C
  disj_B : Disjoint (U ∪ U' ∪ W) B
  disj_B' : Disjoint (U ∪ U' ∪ W) B'
  disj_C : Disjoint (U ∪ U' ∪ W) C
  cover : U ∪ U' ∪ W ∪ B ∪ B' ∪ C = univ
  closure_U : closure U = U ∪ B ∪ C
  closure_U' : closure U' = U' ∪ B' ∪ C
  closure_W : closure W = W ∪ B ∪ B'

/-- Page 11, 4): for three open sets `U, U', W`, a) (pairwise disjoint, dense union, each frontier
in the closure of the other two, no triple point) ⟺ b) (with `C = Ū ∩ Ū'`, `B = Ū ∩ W̄`,
`B' = W̄ ∩ Ū'`, the six sets form a pseudo-partition). -/
@[montpellier "71, 11"]
theorem four_iff {U U' W : Set X} (hU : IsOpen U) (hU' : IsOpen U') (hW : IsOpen W) :
    (Disjoint U U' ∧ Disjoint U W ∧ Disjoint U' W ∧ closure (U ∪ U' ∪ W) = univ ∧
      closure U \ U ⊆ closure (U' ∪ W) ∧ closure U' \ U' ⊆ closure (U ∪ W) ∧
      closure W \ W ⊆ closure (U ∪ U') ∧ closure U ∩ closure U' ∩ closure W = ∅) ↔
    IsPseudoPartition U U' W (closure U ∩ closure W) (closure W ∩ closure U')
      (closure U ∩ closure U') := by
  constructor
  · rintro ⟨d1, d2, d3, hdense, f1, f2, f3, ht⟩
    have key : ∀ x, (x ∈ U → x ∈ closure U) ∧ (x ∈ U' → x ∈ closure U') ∧
        (x ∈ W → x ∈ closure W) ∧ (x ∈ U → x ∉ closure U') ∧ (x ∈ U → x ∉ closure W) ∧
        (x ∈ U' → x ∉ closure U) ∧ (x ∈ U' → x ∉ closure W) ∧ (x ∈ W → x ∉ closure U) ∧
        (x ∈ W → x ∉ closure U') ∧
        (x ∈ closure U → x ∉ U → x ∈ closure U' ∨ x ∈ closure W) ∧
        (x ∈ closure U' → x ∉ U' → x ∈ closure U ∨ x ∈ closure W) ∧
        (x ∈ closure W → x ∉ W → x ∈ closure U ∨ x ∈ closure U') ∧
        ¬ (x ∈ closure U ∧ x ∈ closure U' ∧ x ∈ closure W) ∧
        (x ∈ closure U ∨ x ∈ closure U' ∨ x ∈ closure W) := by
      intro x
      refine ⟨fun h => subset_closure h, fun h => subset_closure h, fun h => subset_closure h,
        notMem_closure_of_disjoint hU d1, notMem_closure_of_disjoint hU d2,
        notMem_closure_of_disjoint hU' d1.symm, notMem_closure_of_disjoint hU' d3,
        notMem_closure_of_disjoint hW d2.symm, notMem_closure_of_disjoint hW d3.symm,
        fun h h' => ?_, fun h h' => ?_, fun h h' => ?_, fun h => ?_, ?_⟩
      · simpa [closure_union] using f1 ⟨h, h'⟩
      · simpa [closure_union] using f2 ⟨h, h'⟩
      · simpa [closure_union] using f3 ⟨h, h'⟩
      · have : x ∈ closure U ∩ closure U' ∩ closure W := ⟨⟨h.1, h.2.1⟩, h.2.2⟩
        rw [ht] at this
        exact this
      · have : x ∈ closure (U ∪ U' ∪ W) := hdense ▸ mem_univ x
        simpa [closure_union, or_assoc] using this
    refine ⟨hU, hU', hW, d1, d2, d3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first
    | (refine Set.disjoint_left.mpr fun x => ?_
       have := key x
       simp only [mem_inter_iff, mem_union]
       grind)
    | (ext x
       have := key x
       simp only [mem_inter_iff, mem_union, mem_univ, iff_true]
       grind)
  · intro h
    have key : ∀ x, (x ∈ U → x ∈ closure U) ∧ (x ∈ U' → x ∈ closure U') ∧
        (x ∈ W → x ∈ closure W) ∧
        (x ∈ closure U → x ∈ U ∨ (x ∈ closure U ∧ x ∈ closure W) ∨
          (x ∈ closure U ∧ x ∈ closure U')) ∧
        (x ∈ closure U' → x ∈ U' ∨ (x ∈ closure W ∧ x ∈ closure U') ∨
          (x ∈ closure U ∧ x ∈ closure U')) ∧
        (x ∈ closure W → x ∈ W ∨ (x ∈ closure U ∧ x ∈ closure W) ∨
          (x ∈ closure W ∧ x ∈ closure U')) ∧
        ¬ ((x ∈ closure U ∧ x ∈ closure W) ∧ (x ∈ closure U ∧ x ∈ closure U')) ∧
        ¬ (x ∈ U ∧ x ∈ U') ∧ ¬ (x ∈ U ∧ x ∈ W) ∧ ¬ (x ∈ U' ∧ x ∈ W) ∧
        (x ∈ U ∨ x ∈ U' ∨ x ∈ W ∨ (x ∈ closure U ∧ x ∈ closure W) ∨
          (x ∈ closure W ∧ x ∈ closure U') ∨ (x ∈ closure U ∧ x ∈ closure U')) := by
      intro x
      refine ⟨fun h => subset_closure h, fun h => subset_closure h, fun h => subset_closure h,
        fun hx => ?_, fun hx => ?_, fun hx => ?_,
        fun hx => Set.disjoint_left.mp h.disj_BC hx.1 hx.2,
        fun hx => Set.disjoint_left.mp h.disj_UU' hx.1 hx.2,
        fun hx => Set.disjoint_left.mp h.disj_UW hx.1 hx.2,
        fun hx => Set.disjoint_left.mp h.disj_U'W hx.1 hx.2, ?_⟩
      · have := h.closure_U ▸ hx
        simpa [or_assoc] using this
      · have := h.closure_U' ▸ hx
        simpa [or_assoc] using this
      · have := h.closure_W ▸ hx
        simpa [or_assoc] using this
      · have := h.cover ▸ mem_univ x
        simpa [or_assoc] using this
    refine ⟨h.disj_UU', h.disj_UW, h.disj_U'W, ?_, ?_, ?_, ?_, ?_⟩
    · ext x
      have := key x
      simp only [closure_union, mem_union, mem_univ, iff_true]
      grind
    all_goals first
    | (intro x hx
       have := key x
       simp only [closure_union, mem_union, mem_sdiff] at hx ⊢
       grind)
    | (ext x
       have := key x
       simp only [mem_inter_iff, mem_empty_iff_false, iff_false]
       grind)

/-! ### Page 11, 3) continued: the six pieces of page 9 form a pseudo-partition -/

section ThreeContinued

variable {K UK UK' : Set X}

set_option linter.unusedSimpArgs false in
/-- Page 11, 3) continued, corrected: under `K̇ ∩ C = ∅` and `B ⊆ Ū`, `B' ⊆ Ū'` (the hypothesis
missing on page 9), `U = Int U_K`, `U' = Int U'_K`, `W = ∁ K`, `B = U_K ∩ K̇`, `B' = U'_K ∩ K̇`,
`C = Ū_K ∩ Ū'_K` form a pseudo-partition of `X`. Without `B ⊆ Ū` the relation `Ū ∩ W̄ = B`
already fails (`three_false`). -/
theorem three_pseudoPartition (hK : IsClosed K) (hUK : ∃ O, IsOpen O ∧ UK = K ∩ O)
    (hUK' : ∃ O, IsOpen O ∧ UK' = K ∩ O) (h1 : closure UK = K \ UK')
    (h2 : closure UK' = K \ UK) (hd : Disjoint (K \ interior K) (closure UK ∩ closure UK'))
    (hB : UK ∩ (K \ interior K) ⊆ closure (interior UK))
    (hB' : UK' ∩ (K \ interior K) ⊆ closure (interior UK')) :
    IsPseudoPartition (interior UK) (interior UK') Kᶜ (UK ∩ (K \ interior K))
      (UK' ∩ (K \ interior K)) (closure UK ∩ closure UK') := by
  have hcl := three_closure_eq hUK hB
  have hcl' := three_closure_eq hUK' hB'
  obtain ⟨c1, c2, i1, i2, cK, f⟩ := three_atoms hUK hUK' h1 h2
  have hd' : ∀ x, ¬ ((x ∈ K ∧ x ∉ interior K) ∧ ((x ∈ K ∧ x ∉ UK') ∧ (x ∈ K ∧ x ∉ UK))) :=
    fun x h => Set.disjoint_left.mp hd h.1 ⟨(c1 x).mpr h.2.1, (c2 x).mpr h.2.2⟩
  refine ⟨isOpen_interior, isOpen_interior, hK.isOpen_compl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
  | (refine Set.disjoint_left.mpr fun x => ?_
     have := f x
     have := hd' x
     simp only [mem_sdiff, mem_inter_iff, mem_union, mem_compl_iff, c1, c2, i1, i2]
     grind)
  | (rw [hcl]
     ext x
     have := f x
     have := hd' x
     simp only [mem_sdiff, mem_inter_iff, mem_union, mem_compl_iff, c1, c2, i1, i2]
     grind)
  | (rw [hcl']
     ext x
     have := f x
     have := hd' x
     simp only [mem_sdiff, mem_inter_iff, mem_union, mem_compl_iff, c1, c2, i1, i2]
     grind)
  | (ext x
     have := f x
     have := hd' x
     simp only [mem_sdiff, mem_inter_iff, mem_union, mem_compl_iff, c1, c2, i1, i2, cK,
       mem_univ, iff_true]
     grind)

end ThreeContinued

/-- Page 11, « Il revient au même de se donner » `U, U', W` satisfying a), b), or `K` closed
with `U_K, U'_K` relatively open satisfying `Ū_K = K \ U'_K`, `Ū'_K = K \ U_K`, `C ∩ K̇ = ∅`.
Read with the correspondence of 3) (`U = Int U_K`, `U' = Int U'_K`, `W = ∁ K`), the second datum
does not always give the first: `K = {0}` in `ℝ`, `U_K = K`, `U'_K = ∅` satisfy the system, and
`Ẇ = {0}` is not in the closure of `U ∪ U' = ∅`, so a) fails. It is the gap of 3)
(`three_false`), not a second one; with `B ⊆ Ū`, `B' ⊆ Ū'` the six sets form a
pseudo-partition (`three_pseudoPartition`). -/
@[montpellier "71, 11"]
theorem eleven_same_data_false :
    ∃ K UK UK' : Set ℝ, IsClosed K ∧ (∃ O, IsOpen O ∧ UK = K ∩ O) ∧
      (∃ O, IsOpen O ∧ UK' = K ∩ O) ∧ closure UK = K \ UK' ∧ closure UK' = K \ UK ∧
      Disjoint (closure UK ∩ closure UK') (K \ interior K) ∧
      ¬ closure Kᶜ \ Kᶜ ⊆ closure (interior UK ∪ interior UK') := by
  refine ⟨{0}, {0}, ∅, isClosed_singleton, ⟨univ, isOpen_univ, by simp⟩,
    ⟨∅, isOpen_empty, by simp⟩, by simp, by simp, by simp, ?_⟩
  intro h
  have h0 : (0 : ℝ) ∈ closure ({0} : Set ℝ)ᶜ \ ({0} : Set ℝ)ᶜ := by
    rw [closure_compl_singleton]
    exact ⟨mem_univ _, by simp⟩
  have h1 := h h0
  rw [interior_singleton, interior_empty, union_empty, closure_empty] at h1
  exact h1

/-! ### Page 7, 5) and page 5: cutting along interior walls -/

section Five

variable {ι : Type*} {K : Set X} {U : ι → Set X}

/-- Page 7, 5): with `U'_i = ⋃_{j ≠ i} U_j` and `X_i = X \ U'_i`,
`closure X_i = X_i ∪ (K̇ \ B_i)`, `B_i = K̇ ∩ U_i`. -/
@[montpellier "71, 7"]
theorem five_closure (hU : ∀ i, ∃ O, IsOpen O ∧ U i = K ∩ O) (hdisj : Pairwise (Disjoint on U))
    (hcov : K \ interior K ⊆ ⋃ i, U i) (i : ι) :
    closure (⋃ j ∈ ({i}ᶜ : Set ι), U j)ᶜ =
      (⋃ j ∈ ({i}ᶜ : Set ι), U j)ᶜ ∪ ((K \ interior K) \ U i) := by
  choose O hO hUO using hU
  have hA : (⋃ j ∈ ({i}ᶜ : Set ι), U j) = K ∩ ⋃ j ∈ ({i}ᶜ : Set ι), O j := by
    simp only [hUO, inter_iUnion₂]
  have h := closure_compl_diff (⋃ j ∈ ({i}ᶜ : Set ι), O j)
    (isOpen_biUnion fun j _ => hO j) hA
  rw [← union_sdiff_cancel (subset_closure : (⋃ j ∈ ({i}ᶜ : Set ι), U j)ᶜ ⊆ _), h]
  congr 1
  ext x
  simp only [mem_inter_iff, mem_iUnion, mem_compl_iff, mem_singleton_iff, exists_prop,
    mem_sdiff]
  constructor
  · rintro ⟨⟨j, hji, hxj⟩, hbd⟩
    exact ⟨hbd, fun hxi => Set.disjoint_left.mp (hdisj hji) hxj hxi⟩
  · rintro ⟨hbd, hxi⟩
    obtain ⟨j, hxj⟩ := mem_iUnion.mp (hcov hbd)
    exact ⟨⟨j, fun h => hxi (h ▸ hxj), hxj⟩, hbd⟩

/-- Page 7, 5): « `X_i` est loc. fermé ». -/
@[montpellier "71, 7"]
theorem five_isLocallyClosed (hK : IsClosed K) (hU : ∀ i, ∃ O, IsOpen O ∧ U i = K ∩ O)
    (hdisj : Pairwise (Disjoint on U)) (hcov : K \ interior K ⊆ ⋃ i, U i) (i : ι) :
    IsLocallyClosed (⋃ j ∈ ({i}ᶜ : Set ι), U j)ᶜ := by
  rw [isLocallyClosed_iff_isClosed_closure_diff, five_closure hU hdisj hcov i,
    union_sdiff_left]
  obtain ⟨O, hO, hUO⟩ := hU i
  have hEq : ((K \ interior K) \ U i) \ (⋃ j ∈ ({i}ᶜ : Set ι), U j)ᶜ =
      (K \ interior K) ∩ Oᶜ := by
    ext x
    simp only [mem_sdiff, mem_compl_iff, not_not, mem_iUnion, mem_singleton_iff, exists_prop,
      mem_inter_iff, hUO]
    constructor
    · rintro ⟨⟨⟨hxK, hxi⟩, hxn⟩, -⟩
      exact ⟨⟨hxK, hxi⟩, fun hxO => hxn ⟨hxK, hxO⟩⟩
    · rintro ⟨⟨hxK, hxi⟩, hxO⟩
      refine ⟨⟨⟨hxK, hxi⟩, fun h => hxO h.2⟩, ?_⟩
      obtain ⟨j, hxj⟩ := mem_iUnion.mp (hcov ⟨hxK, hxi⟩)
      refine ⟨j, fun h => hxO ?_, hxj⟩
      subst h
      exact (hUO ▸ hxj).2
  rw [hEq]
  exact (isClosed_bd hK).inter hO.isClosed_compl

/-- Page 7, 5): for `W = X \ K`: `Ẇ = W̄ ∩ K = K̇`; `W ⊆ X_i`, `K̇ ∩ X_i = B_i`, and the closure
of `W` in `X_i` is `W ∪ B_i`. -/
@[montpellier "71, 7"]
theorem five_W (hU : ∀ i, ∃ O, IsOpen O ∧ U i = K ∩ O) (hdisj : Pairwise (Disjoint on U))
    (hcov : K \ interior K ⊆ ⋃ i, U i) (i : ι) :
    closure Kᶜ ∩ K = K \ interior K ∧ Kᶜ ⊆ (⋃ j ∈ ({i}ᶜ : Set ι), U j)ᶜ ∧
      (K \ interior K) ∩ (⋃ j ∈ ({i}ᶜ : Set ι), U j)ᶜ = U i ∩ (K \ interior K) ∧
      closure Kᶜ ∩ (⋃ j ∈ ({i}ᶜ : Set ι), U j)ᶜ = Kᶜ ∪ U i ∩ (K \ interior K) := by
  choose O hO hUO using hU
  have hsub : ∀ j, U j ⊆ K := fun j => (hUO j) ▸ inter_subset_left
  have hB : (K \ interior K) ∩ (⋃ j ∈ ({i}ᶜ : Set ι), U j)ᶜ = U i ∩ (K \ interior K) := by
    ext x
    simp only [mem_inter_iff, mem_compl_iff, mem_iUnion, mem_singleton_iff, exists_prop,
      not_exists, not_and, mem_sdiff]
    constructor
    · rintro ⟨hbd, hn⟩
      obtain ⟨j, hxj⟩ := mem_iUnion.mp (hcov hbd)
      by_cases hji : j = i
      · exact ⟨hji ▸ hxj, hbd⟩
      · exact absurd hxj (hn j hji)
    · rintro ⟨hxi, hbd⟩
      exact ⟨hbd, fun j hji hxj => Set.disjoint_left.mp (hdisj hji) hxj hxi⟩
  have hW : Kᶜ ⊆ (⋃ j ∈ ({i}ᶜ : Set ι), U j)ᶜ :=
    compl_subset_compl.mpr (iUnion₂_subset fun j _ => hsub j)
  have hclW : closure Kᶜ ∩ K = K \ interior K := by
    rw [closure_compl, inter_comm]
    rfl
  refine ⟨hclW, hW, hB, ?_⟩
  rw [← hB, ← hclW]
  ext x
  constructor
  · rintro ⟨hcl, hx⟩
    by_cases hxK : x ∈ K
    · exact Or.inr ⟨⟨hcl, hxK⟩, hx⟩
    · exact Or.inl hxK
  · rintro (h | ⟨⟨hcl, -⟩, hx⟩)
    · exact ⟨subset_closure h, hW h⟩
    · exact ⟨hcl, hx⟩

/-- Page 5: « vérifier si … il n'y avait pas lieu d'exiger `⋃ C_i ⊆ int K` i.e.
`C_i ∩ K̇ = ∅` »: it is not an extra hypothesis, it follows from `K̇ ⊆ ⋃ U_i` and the
disjointness of the relatively open `U_i` (`C_i = Ū_i \ U_i`). -/
@[montpellier "71, 5"]
theorem five_check (hU : ∀ i, ∃ O, IsOpen O ∧ U i = K ∩ O) (hdisj : Pairwise (Disjoint on U))
    (hcov : K \ interior K ⊆ ⋃ i, U i) (i : ι) :
    Disjoint (closure (U i) \ U i) (K \ interior K) := by
  refine Set.disjoint_left.mpr fun x ⟨hcl, hxi⟩ hbd => ?_
  obtain ⟨j, hxj⟩ := mem_iUnion.mp (hcov hbd)
  by_cases hji : j = i
  · exact hxi (hji ▸ hxj)
  · obtain ⟨O, hO, hUO⟩ := hU j
    obtain ⟨y, hyO, hyi⟩ := mem_closure_iff_nhds.mp hcl O (hO.mem_nhds (hUO ▸ hxj).2)
    obtain ⟨O', -, hUO'⟩ := hU i
    have hyj : y ∈ U j := hUO ▸ ⟨(hUO' ▸ hyi).1, hyO⟩
    exact Set.disjoint_left.mp (hdisj hji) hyj hyi

/-- Page 5: the « i.e. » — for `K` closed and `U_i ⊆ K`, `C_i ⊆ int K` iff `C_i ∩ K̇ = ∅`. -/
@[montpellier "71, 5"]
theorem five_check_iff (hK : IsClosed K) {A : Set X} (hA : A ⊆ K) :
    closure A \ A ⊆ interior K ↔ Disjoint (closure A \ A) (K \ interior K) := by
  have hclK : closure A ⊆ K := hK.closure_subset_iff.mpr hA
  constructor
  · intro h
    exact Set.disjoint_left.mpr fun x hx hbd => hbd.2 (h hx)
  · intro h x hx
    by_contra hn
    exact Set.disjoint_left.mp h hx ⟨hclK hx.1, hn⟩

end Five

/-! ### Pages 13 and 16: the steps that are pure topology -/

/-- Page 13, c) ⟹ a), the « a fortiori » step: two points in distinct components of
`E \ Γ₁` are in distinct components of `E \ Γ` for every `Γ ⊇ Γ₁` (the components of `E \ Γ`
are finer). -/
@[montpellier "71, 13"]
theorem theta_a_fortiori {Γ₁ Γ : Set X} (h : Γ₁ ⊆ Γ) {x y : X}
    (hxy : y ∉ connectedComponentIn Γ₁ᶜ x) : y ∉ connectedComponentIn Γᶜ x :=
  fun hy => hxy (connectedComponentIn_mono x (compl_subset_compl.mpr h) hy)

/-- Page 16, b) ⟹ a) in part: if `C` is nonempty and an open `U` has `U̇ = C` and
`V = ∁ Ū ≠ ∅`, then `∁ C` is not connected (it is `U ⊔ V`). -/
@[montpellier "71, 16"]
theorem sixteen_b_not_preconnected {C U : Set X} (hC : C.Nonempty) (hU : IsOpen U)
    (hfr : closure U \ U = C) (hV : (closure U)ᶜ.Nonempty) : ¬ IsPreconnected Cᶜ := by
  intro hpre
  have hUne : U.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    subst h
    simp only [closure_empty, sdiff_self] at hfr
    exact hC.ne_empty hfr.symm
  have hcov : Cᶜ ⊆ U ∪ (closure U)ᶜ := by
    intro x hx
    by_cases hxU : x ∈ U
    · exact Or.inl hxU
    · exact Or.inr fun hcl => hx (hfr ▸ ⟨hcl, hxU⟩)
  obtain ⟨u, hu⟩ := hUne
  obtain ⟨v, hv⟩ := hV
  have huC : u ∈ Cᶜ := fun h => (hfr ▸ h).2 hu
  have hvC : v ∈ Cᶜ := fun h => hv (hfr ▸ h).1
  obtain ⟨z, -, hz1, hz2⟩ := hpre U (closure U)ᶜ hU isClosed_closure.isOpen_compl hcov
    ⟨u, huC, hu⟩ ⟨v, hvC, hv⟩
  exact hz2 (subset_closure hz1)

/-- Page 16, margin: under b), `U` is open and closed in `∁ C` (so a union of components of
`∁ C`, and one component when `∁ C` has two). -/
@[montpellier "71, 16"]
theorem sixteen_b_isClopen {C U : Set X} (hfr : closure U \ U = C) :
    U ⊆ Cᶜ ∧ closure U ∩ Cᶜ = U := by
  refine ⟨fun x hx h => (hfr ▸ h).2 hx, Set.ext fun x => ⟨fun ⟨hcl, hxC⟩ => ?_,
    fun hx => ⟨subset_closure hx, fun h => (hfr ▸ h).2 hx⟩⟩⟩
  by_contra hxU
  exact hxC (hfr ▸ ⟨hcl, hxU⟩)

end Grothendieck.Folder71
