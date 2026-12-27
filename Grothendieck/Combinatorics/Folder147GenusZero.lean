/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.Combinatorics.Folder147BoundaryM05
import Grothendieck.Attr

/-!
# Folder 147, pages 60–61 and 73–74: the boundary in genus zero, four labels and chains

As in `Folder147BoundaryConnected`, the strata of `M̂_{0,I}` are replaced by their combinatorial
types, the MD-graphes of genus `0` with marked points labelled by `I`.

* Pp. 60–61, for four labels: every stratum has at most one edge (`card_edges_le_one`), there are
  three strata at infinity, one for each partition of `I` into two pairs (`existsUnique_pair`,
  `exists_three_divisors`), (76); the permutations of `I` act transitively on them
  (`exists_relabel_isomorphic`), (78).
* Pp. 73–74, for `n + 3` labels: `labelledChain e` is the chain (93) of `n + 1` vertices defined by
  a total order `e` on the labels, with two labels at each end and one at each other vertex. It
  depends on the order up to the exchange of the first two and of the last two
  (`labelledChain_isomorphic`). Every segment b) specialises to a chain
  (`exists_chain_specialises`), and two orders which differ by the transposition of two consecutive
  elements give chains with a common generisation which has an edge, when there are at least five
  labels (`exists_common_generisation`).

The page gets the common generisation of the last statement by contracting the edge which joins the
vertices of the two elements. The one given here is a divisor (one edge), obtained by contracting
all the edges but one; it is the page's graph with more edges contracted. The conclusion that the
page draws, the connectedness of the boundary, is `BoundaryStratum.joined`.

What is not proved: that these types are those of the strata of the multiplicity `M̂_{0,I}`.

## References

* A. Grothendieck, folder 147, pp. 60–61, 73–74, transcriptions `transcripts/147/batch-03.fr.tex`
  and `batch-04.fr.tex` (the facsimile was not read).
-/

@[expose] public noncomputable section

open Finset

namespace Grothendieck.Folder147

open WeightedGraph

universe u

variable {I : Type u}

/-! ### Four labels -/

/-- P. 60, (76): for four labels a stratum of `M̂_{0,I}` has codimension at most `1`: the graph has
at most one edge. -/
@[montpellier "147, 60"]
theorem MarkedGraph.card_edges_le_one [Fintype I] (hI : Fintype.card I = 4) (E : MarkedGraph 0 I) :
    E.graph.edges.card ≤ 1 := by
  have h1 := E.isMD.edges_card_le
  have h2 : E.graph.nu = Fintype.card I := by
    rw [nu, ← card_univ, ← card_image_of_injective univ E.mark_injective]
    congr 1
    ext h
    rw [mem_legs, E.inv_eq_iff]
    simp
  rw [ambientDim, E.totalGenus_eq, h2, hI] at h1
  norm_num at h1
  exact_mod_cast h1

/-- The marked graph with the labels changed by a permutation. -/
def MarkedGraph.relabel {g : ℕ} (D : MarkedGraph g I) (σ : Equiv.Perm I) : MarkedGraph g I where
  S := D.S
  H := D.H
  graph := D.graph
  isMD := D.isMD
  totalGenus_eq := D.totalGenus_eq
  mark := D.mark ∘ σ
  mark_injective := D.mark_injective.comp σ.injective
  inv_eq_iff h := (D.inv_eq_iff h).trans
    ⟨fun ⟨i, hi⟩ => ⟨σ.symm i, by simpa using hi⟩, fun ⟨i, hi⟩ => ⟨σ i, hi⟩⟩

namespace BoundaryDivisor

variable [Fintype I] [DecidableEq I]

/-- In genus `0`, a divisor which cuts `T` cuts no other set than `T` and its complement. -/
theorem Cuts.eq_or_eq_compl {D : BoundaryDivisor 0 I} {T T' : Finset I} (hD : D.Cuts T)
    (hD' : D.Cuts T') : T' = T ∨ T' = Tᶜ := by
  obtain ⟨b, hb, -, hT⟩ := hD.exists_half
  obtain ⟨β, hβ⟩ := hD'
  obtain ⟨hne, hall⟩ := D.normalForm.2 b hb
  rcases hall β with rfl | rfl
  · left
    ext i
    rw [← hβ, ← hT]
  · right
    ext i
    rw [mem_compl, ← hβ, ← hT]
    exact ⟨fun h h' => hne (h'.symm.trans h), fun h => (hall _).resolve_left h⟩

section Four

variable (hI : Fintype.card I = 4)

include hI

/-- P. 60, (76): for four labels, a divisor at infinity cuts `I` into two pairs, so it is given by
the label `j` which is on the same side as a given label `i₀`. -/
@[montpellier "147, 60"]
theorem existsUnique_pair (i₀ : I) (D : BoundaryDivisor 0 I) :
    ∃! j, j ≠ i₀ ∧ D.Cuts {i₀, j} := by
  obtain ⟨a, -⟩ := BoundaryDivisor.exists_half D
  have hT : D.Cuts (univ.filter fun i => D.val.graph.origin (D.val.mark i) =
    D.val.graph.origin (D.val.mark i₀)) := ⟨D.val.graph.origin (D.val.mark i₀), fun i => by simp⟩
  have hi : i₀ ∈ univ.filter fun i => D.val.graph.origin (D.val.mark i) =
    D.val.graph.origin (D.val.mark i₀) := by simp
  generalize (univ.filter fun i => D.val.graph.origin (D.val.mark i) =
    D.val.graph.origin (D.val.mark i₀)) = T at hT hi
  have h1 := hT.two_le
  have h2 := hT.compl.two_le
  have h3 := card_add_card_compl T
  obtain ⟨j, hj⟩ := card_eq_one.1 (by
    have := card_erase_add_one hi
    lia : (T.erase i₀).card = 1)
  have h4 : T = {i₀, j} := by rw [← insert_erase hi, hj]
  have h5 : j ≠ i₀ := (mem_erase.1 (hj ▸ mem_singleton_self j)).1
  refine ⟨j, ⟨h5, h4 ▸ hT⟩, fun k ⟨hk, hk'⟩ => ?_⟩
  rcases hT.eq_or_eq_compl hk' with h6 | h6
  · have h7 : k ∈ ({i₀, j} : Finset I) := by
      rw [← h4, ← h6]
      simp
    simpa [hk] using h7
  · exact absurd hi (mem_compl.1 (h6 ▸ mem_insert_self i₀ {k}))

omit [DecidableEq I] in
/-- P. 60, (76): for four labels there are exactly three strata at infinity, up to isomorphism. By
`MarkedGraph.card_edges_le_one` the divisors are all the strata at infinity. -/
@[montpellier "147, 60"]
theorem exists_three_divisors : ∃ D : Fin 3 → BoundaryDivisor 0 I,
    ∀ D' : BoundaryDivisor 0 I, ∃! i, D'.val.Isomorphic (D i).val := by
  classical
  obtain ⟨i₀⟩ : Nonempty I := Fintype.card_pos_iff.1 (by lia)
  let u : Fin 3 ≃ {j // j ≠ i₀} := (Fintype.equivFinOfCardEq (by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hI])).symm
  have h1 : ∀ i, ({i₀, (u i).val} : Finset I).card = 2 := fun i => card_pair (u i).property.symm
  choose D hD using fun i => exists_cuts (T := {i₀, (u i).val}) (h1 i).ge
    (by have := card_add_card_compl ({i₀, (u i).val} : Finset I); rw [h1, hI] at this; lia)
  refine ⟨D, fun D' => ?_⟩
  obtain ⟨j, ⟨hj, hj'⟩, h2⟩ := existsUnique_pair hI i₀ D'
  refine ⟨u.symm ⟨j, hj⟩, ?_, fun i ⟨φ, hφ⟩ => ?_⟩
  · refine hj'.isomorphic ?_
    have := hD (u.symm ⟨j, hj⟩)
    rwa [Equiv.apply_symm_apply] at this
  · rw [← Equiv.symm_apply_apply u i]
    congr 1
    refine Subtype.ext (h2 _ ⟨(u i).property, ?_⟩)
    obtain ⟨α, hα⟩ := hD i
    refine ⟨φ.vert.symm α, fun k => ?_⟩
    rw [Equiv.eq_symm_apply, ← φ.origin_half, hφ]
    exact hα k

omit [DecidableEq I] in
/-- P. 61, (78): the permutations of the four labels act transitively on the strata at infinity. -/
@[montpellier "147, 61"]
theorem exists_relabel_isomorphic (D D' : BoundaryDivisor 0 I) :
    ∃ σ : Equiv.Perm I, (D.val.relabel σ).Isomorphic D'.val := by
  classical
  obtain ⟨i₀⟩ : Nonempty I := Fintype.card_pos_iff.1 (by lia)
  obtain ⟨j, ⟨hj, α, hα⟩, -⟩ := existsUnique_pair hI i₀ D
  obtain ⟨k, ⟨hk, hk'⟩, -⟩ := existsUnique_pair hI i₀ D'
  refine ⟨Equiv.swap j k, Cuts.isomorphic (D := ⟨D.val.relabel (Equiv.swap j k), D.property⟩)
    ⟨α, fun i => (hα _).trans ?_⟩ hk'⟩
  rw [mem_insert, mem_insert, mem_singleton, mem_singleton, Equiv.swap_apply_eq_iff,
    Equiv.swap_apply_of_ne_of_ne hj.symm hk.symm, Equiv.swap_apply_eq_iff, Equiv.swap_apply_left]

end Four

end BoundaryDivisor

/-! ### Chains -/

section Chain

variable {n : ℕ}

/-- The vertex of the `k`-th label in the chain (93): two labels at each end, one at the others. -/
def place (k : Fin (n + 3)) : Fin (n + 1) := ⟨min (k.val - 1) n, by lia⟩

/-- The weighted graph of the chain (93). -/
def chainGraph (e : Fin (n + 3) ≃ I) : WeightedGraph (Fin (n + 1)) (I ⊕ Fin n × Bool) where
  origin := Sum.elim (fun i => place (e.symm i)) fun x => if x.2 then x.1.succ else x.1.castSucc
  inv := Sum.map id fun x => (x.1, !x.2)
  inv_inv := by rintro (i | x) <;> simp
  genus _ := 0

theorem chainGraph_connected (e : Fin (n + 3) ≃ I) : (chainGraph e).Connected := by
  refine connected_of_reachable 0 fun α => ?_
  induction α using Fin.induction with
  | zero => exact .rfl
  | succ j ih => exact ih.trans ((chainGraph e).reachable_origin_inv (.inr (j, false)))

variable [Fintype I] [DecidableEq I]

theorem chainGraph_card_edges (e : Fin (n + 3) ≃ I) : (chainGraph e).edges.card = n := by
  have h1 := (chainGraph e).card_arcs
  have h2 : (chainGraph e).arcs = univ.map ⟨Sum.inr, Sum.inr_injective⟩ := by
    ext x
    rw [mem_arcs]
    rcases x with i | x
    · simp [chainGraph]
    · simp [chainGraph, Prod.ext_iff]
  rw [h2, card_map, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at h1
  lia

omit [DecidableEq I] in
theorem chainGraph_stable (e : Fin (n + 3) ≃ I) : (chainGraph e).Stable := by
  classical
  intro α
  let x : I ⊕ Fin n × Bool := .inl (e ⟨α.val + 1, by lia⟩)
  let y : I ⊕ Fin n × Bool := if h : α.val = 0 then .inl (e ⟨0, by lia⟩) else
    .inr (⟨α.val - 1, by lia⟩, true)
  let z : I ⊕ Fin n × Bool := if h : α.val = n then .inl (e ⟨n + 2, by lia⟩) else
    .inr (⟨α.val, by lia⟩, false)
  have hx : (chainGraph e).origin x = α := by
    change place (e.symm (e _)) = α
    rw [Equiv.symm_apply_apply]
    exact Fin.ext (by simp only [place]; lia)
  have hy : (chainGraph e).origin y = α := by
    by_cases h : α.val = 0
    · simp only [y, h, dite_true]
      change place (e.symm (e _)) = α
      rw [Equiv.symm_apply_apply]
      exact Fin.ext (by simp only [place]; lia)
    · simp only [y, h, dite_false]
      exact Fin.ext (by simp [chainGraph]; lia)
  have hz : (chainGraph e).origin z = α := by
    by_cases h : α.val = n
    · simp only [z, h, dite_true]
      change place (e.symm (e _)) = α
      rw [Equiv.symm_apply_apply]
      exact Fin.ext (by simp only [place]; lia)
    · simp only [z, h, dite_false]
      exact Fin.ext (by simp [chainGraph])
  have hxy : x ≠ y := by
    by_cases h : α.val = 0 <;> simp [x, y, h]
  have hxz : x ≠ z := by
    by_cases h : α.val = n <;> simp [x, z, h]
  have hyz : y ≠ z := by
    by_cases h : α.val = 0
    · rw [show y = _ from dite_eq_left h]
      by_cases h' : α.val = n
      · rw [show z = _ from dite_eq_left h']
        simp
      · rw [show z = _ from dite_eq_right h']
        exact Sum.inl_ne_inr
    · rw [show y = _ from dite_eq_right h]
      by_cases h' : α.val = n
      · rw [show z = _ from dite_eq_left h']
        exact Sum.inr_ne_inl
      · rw [show z = _ from dite_eq_right h']
        simp
  refine le_add_left ((card_eq_three.2 ⟨x, y, z, hxy, hxz, hyz, rfl⟩).symm.trans_le
    (card_le_card fun h hh => mem_filter.2 ⟨mem_univ _, ?_⟩))
  simp only [mem_insert, mem_singleton] at hh
  rcases hh with rfl | rfl | rfl
  · exact hx
  · exact hy
  · exact hz

/-- Pp. 73–74, (93): the chain defined by a total order on the labels, which is an MD-graph of
genus `0`. -/
@[montpellier "147, 73–74"]
def labelledChain {I : Type u} [Fintype I] [DecidableEq I] (e : Fin (n + 3) ≃ I) :
    MarkedGraph 0 I where
  S := Fin (n + 1)
  H := I ⊕ Fin n × Bool
  graph := chainGraph e
  isMD := ⟨chainGraph_connected e, chainGraph_stable e⟩
  totalGenus_eq := by
    have h := (chainGraph_connected e).totalGenus_add_card
    have h0 : ∑ α, (chainGraph e).genus α = 0 := sum_const_zero
    rw [chainGraph_card_edges, h0, Fintype.card_fin] at h
    lia
  mark := Sum.inl
  mark_injective := Sum.inl_injective
  inv_eq_iff := by
    rintro (i | x)
    · simp [chainGraph]
    · simp [chainGraph, Prod.ext_iff]

/-- P. 74: the chain depends on the order up to the exchange of the first two labels and
to that of the last two. -/
@[montpellier "147, 74"]
theorem labelledChain_isomorphic (e : Fin (n + 3) ≃ I) {k : Fin (n + 2)}
    (hk : k = 0 ∨ k = Fin.last _) :
    (labelledChain e).Isomorphic
      (labelledChain ((Equiv.swap k.castSucc k.succ).trans e)) := by
  have h1 : place (n := n) k.castSucc = place k.succ := by
    rcases hk with rfl | rfl <;> exact Fin.ext (by simp [place])
  refine ⟨⟨.refl _, .refl _, ?_, fun _ => rfl, fun _ => rfl⟩, fun _ => rfl⟩
  rintro (i | x)
  · change place (Equiv.swap k.castSucc k.succ (e.symm i)) = place (e.symm i)
    generalize e.symm i = l
    by_cases h2 : l = k.castSucc
    · rw [h2, Equiv.swap_apply_left, h1]
    by_cases h3 : l = k.succ
    · rw [h3, Equiv.swap_apply_right, h1]
    · rw [Equiv.swap_apply_of_ne_of_ne h2 h3]
  · rfl

/-- If `D` separates the first `j + 2` labels from the others, the chain is a specialisation of
`D`: contract all the edges but the `j`-th. -/
theorem chain_specialises (e : Fin (n + 3) ≃ I) (j : Fin n) {D : BoundaryDivisor 0 I}
    {T : Finset I} (hD : D.Cuts T) (hT : ∀ k, e k ∈ T ↔ k.val ≤ j.val + 1) :
    (labelledChain e).Specialises D.val := by
  let E := labelledChain e
  have h0 : E.graph.inv (.inr (j, false)) ≠ .inr (j, false) := by
    simp [E, labelledChain, chainGraph]
  have he := E.graph.mk_mem_edges h0
  let C := E.graph.edges.erase s(.inr (j, false), E.graph.inv (.inr (j, false)))
  have hC : C ⊆ E.graph.edges := erase_subset _ _
  have hcard : E.graph.edges.card = n := chainGraph_card_edges e
  let D₁ : BoundaryDivisor 0 I := ⟨E.contract C hC, by
    have h1 := E.card_edges_contract C hC
    have h2 := card_erase_add_one he
    change (E.contract C hC).graph.edges.card + C.card = _ at h1
    change C.card + 1 = _ at h2
    lia⟩
  have h1 : ¬E.graph.IsIn C (.inr (j, false)) := fun h => notMem_erase _ _ h.2
  have hf : ∀ α β, (E.graph.keep C).toSimple.Reachable α β →
      (α.val ≤ j.val ↔ β.val ≤ j.val) := fun α β h => by
    have := (E.graph.keep C).eq_of_reachable (f := fun v : Fin (n + 1) => v.val ≤ j.val)
      (fun h => ?_) h
    · exact this.to_iff
    · by_cases hh : E.graph.IsIn C h
      · rw [E.graph.keep_inv_of_isIn hh]
        rcases h with i | ⟨j', b⟩
        · exact absurd rfl hh.1
        · have h2 : j' ≠ j := by
            rintro rfl
            refine notMem_erase _ _ (?_ : s(.inr (j', false), E.graph.inv (.inr (j', false))) ∈ C)
            cases b
            · exact hh.2
            · have := hh.2
              change s((show E.H from .inr (j', true)),
                (show E.H from .inr (j', false))) ∈ C at this
              rwa [Sym2.eq_swap] at this
          have h3 : j'.val ≠ j.val := fun h => h2 (Fin.ext h)
          have h4 : (j'.val ≤ j.val) = (j'.val + 1 ≤ j.val) := by
            rw [eq_iff_iff]
            lia
          cases b
          · exact h4
          · exact h4.symm
      · rw [E.graph.keep_inv_of_not_isIn hh]
  have h2 : D₁.val.graph.inv ⟨.inr (j, false), h1⟩ ≠ ⟨.inr (j, false), h1⟩ :=
    fun h => h0 (congrArg Subtype.val h)
  have h3 : D₁.Cuts T := by
    refine ⟨(E.graph.keep C).toSimple.connectedComponentMk j.castSucc, fun i => ?_⟩
    obtain ⟨k, rfl⟩ := e.surjective i
    rw [hT]
    have h4 : D₁.val.graph.origin (D₁.val.mark (e k)) =
        (E.graph.keep C).toSimple.connectedComponentMk (place k) := by
      change (E.graph.keep C).toSimple.connectedComponentMk (place (e.symm (e k))) = _
      rw [Equiv.symm_apply_apply]
    have h5 : (place k).val ≤ j.val ↔ k.val ≤ j.val + 1 := by
      simp only [place]
      lia
    rw [h4, ← h5]
    constructor
    · intro h
      exact (hf _ _ (SimpleGraph.ConnectedComponent.exact h)).2 le_rfl
    · intro h
      refine ((D₁.normalForm.2 _ h2).2 ((E.graph.keep C).toSimple.connectedComponentMk
        (place k))).resolve_right fun h6 => ?_
      have h7 := (hf _ _ (SimpleGraph.ConnectedComponent.exact h6)).1 h
      exact absurd h7 (Nat.not_succ_le_self j.val)
  exact (E.specialises_contract C hC).of_isomorphic (h3.isomorphic hD)

/-- P. 73: in genus `0` every divisor at infinity, a segment b) of (90), specialises to a chain
(93). The labels are `n + 3` in number. -/
@[montpellier "147, 73"]
theorem exists_chain_specialises (hI : Fintype.card I = n + 3) (D : BoundaryDivisor 0 I) :
    ∃ e : Fin (n + 3) ≃ I, (labelledChain e).Specialises D.val := by
  obtain ⟨T, hT⟩ : ∃ T, D.Cuts T := by
    obtain ⟨a, -⟩ := BoundaryDivisor.exists_half D
    exact ⟨univ.filter fun i => D.val.graph.origin (D.val.mark i) = D.val.graph.origin a,
      D.val.graph.origin a, fun i => by simp⟩
  have h1 := hT.two_le
  have h2 := hT.compl.two_le
  have h3 := card_add_card_compl T
  have h4 : Fintype.card {k : Fin (n + 3) // k.val < T.card} = Fintype.card {i // i ∈ T} := by
    rw [Fintype.card_coe, Fintype.card_subtype]
    have : (univ.filter fun k : Fin (n + 3) => k.val < T.card) =
        univ.map (Fin.castLEEmb (by lia : T.card ≤ n + 3)) := by
      ext k
      simp only [mem_filter, mem_univ, true_and, mem_map, Fin.castLEEmb_apply]
      exact ⟨fun h => ⟨⟨k, h⟩, rfl⟩, fun ⟨l, hl⟩ => hl ▸ l.isLt⟩
    rw [this, card_map, card_univ, Fintype.card_fin]
  have h5 : Fintype.card {k : Fin (n + 3) // ¬k.val < T.card} = Fintype.card {i // i ∉ T} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, h4, hI, Fintype.card_fin]
  let u := Fintype.equivOfCardEq h4
  let v := Fintype.equivOfCardEq h5
  let e : Fin (n + 3) ≃ I := (Equiv.sumCompl _).symm.trans ((Equiv.sumCongr u v).trans
    (Equiv.sumCompl _))
  refine ⟨e, chain_specialises e ⟨T.card - 2, by lia⟩ hT fun k => ?_⟩
  have h6 : e k ∈ T ↔ k.val < T.card := by
    by_cases hk : k.val < T.card
    · refine iff_of_true ?_ hk
      have h7 : (Equiv.sumCompl fun k : Fin (n + 3) => k.val < T.card).symm k = .inl ⟨k, hk⟩ :=
        Equiv.sumCompl_symm_apply_of_pos (p := fun k : Fin (n + 3) => k.val < T.card) hk
      have : e k = u ⟨k, hk⟩ := by
        change Equiv.sumCompl _ (Sum.map u v ((Equiv.sumCompl _).symm k)) = _
        rw [h7]
        rfl
      rw [this]
      exact (u _).property
    · refine iff_of_false ?_ hk
      have h7 : (Equiv.sumCompl fun k : Fin (n + 3) => k.val < T.card).symm k = .inr ⟨k, hk⟩ :=
        Equiv.sumCompl_symm_apply_of_neg (p := fun k : Fin (n + 3) => k.val < T.card) hk
      have : e k = v ⟨k, hk⟩ := by
        change Equiv.sumCompl _ (Sum.map u v ((Equiv.sumCompl _).symm k)) = _
        rw [h7]
        rfl
      rw [this]
      exact (v _).property
  rw [h6]
  change _ ↔ k.val ≤ T.card - 2 + 1
  lia

/-- P. 74: two total orders on at least five labels which differ by the transposition of two
consecutive elements define chains with a common generisation in the boundary: there is a graph with
one edge of which both are specialisations. -/
@[montpellier "147, 74"]
theorem exists_common_generisation (hn : 2 ≤ n) (e : Fin (n + 3) ≃ I) (k : Fin (n + 2)) :
    ∃ D : BoundaryDivisor 0 I, (labelledChain e).Specialises D.val ∧
      (labelledChain ((Equiv.swap k.castSucc k.succ).trans e)).Specialises D.val := by
  obtain ⟨j, hj, hj2⟩ : ∃ j : Fin n, k.val ≠ j.val + 1 ∧ j.val ≤ 1 := by
    by_cases hk : k.val = 1
    · exact ⟨⟨1, by lia⟩, by simp [hk], le_rfl⟩
    · exact ⟨⟨0, by lia⟩, by simpa using hk, Nat.zero_le _⟩
  let T : Finset I := (univ.filter fun l : Fin (n + 3) => l.val ≤ j.val + 1).map e.toEmbedding
  have hT : ∀ l, e l ∈ T ↔ l.val ≤ j.val + 1 := fun l => by simp [T]
  have h1 : T.card = j.val + 2 := by
    rw [card_map]
    have : (univ.filter fun l : Fin (n + 3) => l.val ≤ j.val + 1) =
        univ.map (Fin.castLEEmb (by lia : j.val + 2 ≤ n + 3)) := by
      ext l
      simp only [mem_filter, mem_univ, true_and, mem_map, Fin.castLEEmb_apply]
      exact ⟨fun h => ⟨⟨l, by lia⟩, rfl⟩, fun ⟨m, hm⟩ => hm ▸ Nat.lt_succ_iff.1 m.isLt⟩
    rw [this, card_map, card_univ, Fintype.card_fin]
  have h2 := card_add_card_compl T
  rw [← Fintype.card_congr e, Fintype.card_fin] at h2
  obtain ⟨D, hD⟩ := BoundaryDivisor.exists_cuts (T := T) (by lia) (by lia)
  refine ⟨D, chain_specialises e j hD hT, chain_specialises _ j hD fun l => ?_⟩
  rw [Equiv.trans_apply, hT]
  by_cases h3 : l = k.castSucc
  · rw [h3, Equiv.swap_apply_left, Fin.val_succ, Fin.val_castSucc]
    lia
  by_cases h4 : l = k.succ
  · rw [h4, Equiv.swap_apply_right, Fin.val_succ, Fin.val_castSucc]
    lia
  · rw [Equiv.swap_apply_of_ne_of_ne h3 h4]

end Chain

end Grothendieck.Folder147
