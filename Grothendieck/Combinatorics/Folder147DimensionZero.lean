/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.Combinatorics.Folder147StableGraphs
import Grothendieck.Attr

/-!
# Folder 147, pages 51–53: the stable graphs of modular dimension 0

## Main definitions

* `WeightedGraph.Iso`: an isomorphism of weighted graphs, on vertices and half-edges.
* `tripod`, `segment`, `chain`: the three trees of formula (64), p. 52, of types `(0, 3)`, `(0, 4)`,
  `(0, 5)`.
* `loop`, `doubleEdge`, `loopTail`: the three graphs with one cycle of formula (65), p. 53, of types
  `(1, 1)`, `(1, 2)`, `(1, 2)`.

## Main results

* `IsMD.edges_card_le`: an MD-graph has at most `3 (g - 1) + ν` edges.
* `IsMD.modularDim_eq_zero_iff`, `IsMD.modularDim_eq_zero_iff_edges`: the conditions a), b), d) of
  p. 51 are equivalent: dimension `0`, the greatest number of edges, vertices all of genus `0` and
  total weight `3`. Condition c), on the specialisations, is not in this file.
* `IsMD.classification`: an MD-graph of modular dimension `0` and ambient dimension at most `2` is
  isomorphic to one of the six graphs (pp. 52–53).
* `isMD_tripod` and its analogues, `type_eq`, `not_iso_doubleEdge_loopTail`: the six graphs are
  MD-graphs, of the types stated on the page, and no two are isomorphic.

## Proof of the classification

The page argues on the shape of the topological graph (a tree with few ends, a circle, a circle with
a tail). Here the number of vertices and edges is first read off the type, then the incidence of the
at most two edges is a finite check; a graph is recovered from its edges, their ends, the genera
and the total weights of its vertices (`exists_iso_of_ends`).

## References

* A. Grothendieck, folder 147, pp. 51–53, transcription `transcripts/147/batch-03.fr.tex` (the
  facsimile was not consulted).
-/

@[expose] public section

open Finset

namespace Grothendieck.Folder147

namespace WeightedGraph

variable {S H S' H' : Type*}

/-! ### Dimension zero -/

section DimZero

variable [Fintype S] [Fintype H] [DecidableEq S] {G : WeightedGraph S H}

omit [Fintype S] in
/-- In a stable graph the factor of each vertex has non-negative dimension. -/
theorem Stable.vertexDim_nonneg (hG : G.Stable) (α : S) :
    0 ≤ 3 * ((G.genus α : ℤ) - 1) + G.valence α := by
  have := hG α
  lia

omit [Fintype S] in
/-- In a stable graph the factor of a vertex has dimension `0` exactly for genus `0` and total
weight `3`. -/
theorem Stable.vertexDim_eq_zero_iff (hG : G.Stable) (α : S) :
    3 * ((G.genus α : ℤ) - 1) + G.valence α = 0 ↔ G.genus α = 0 ∧ G.valence α = 3 := by
  have := hG α
  constructor
  · intro h
    constructor <;> lia
  · rintro ⟨h1, h2⟩
    rw [h1, h2]
    norm_num

/-- The modular dimension of a stable graph is non-negative. -/
theorem Stable.modularDim_nonneg (hG : G.Stable) : 0 ≤ G.modularDim :=
  sum_nonneg fun α _ => hG.vertexDim_nonneg α

/-- P. 51, a) and d): a stable graph has modular dimension `0` exactly when all its vertices have
genus `0` and total weight `3`. (The page writes: order `ω_α ≤ 3` and marked weight `3 - ω_α`.) -/
@[montpellier "147, 51"]
theorem Stable.modularDim_eq_zero_iff (hG : G.Stable) :
    G.modularDim = 0 ↔ ∀ α, G.genus α = 0 ∧ G.valence α = 3 := by
  rw [modularDim, sum_eq_zero_iff_of_nonneg fun α _ => hG.vertexDim_nonneg α]
  simp only [mem_univ, forall_const, hG.vertexDim_eq_zero_iff]

variable [DecidableEq H]

/-- The number of edges of an MD-graph is at most `3 (g - 1) + ν` (p. 51, b): « son maximum »). -/
@[montpellier "147, 51"]
theorem IsMD.edges_card_le (hG : G.IsMD) : (G.edges.card : ℤ) ≤ G.ambientDim := by
  have h1 := hG.stable.modularDim_nonneg
  rw [modularDim_eq hG.connected] at h1
  lia

/-- P. 51, a) and b): an MD-graph has modular dimension `0` exactly when its number of edges is
`3 (g - 1) + ν`. -/
@[montpellier "147, 51"]
theorem IsMD.modularDim_eq_zero_iff_edges (hG : G.IsMD) :
    G.modularDim = 0 ↔ (G.edges.card : ℤ) = G.ambientDim := by
  rw [modularDim_eq hG.connected, sub_eq_zero, eq_comm]

end DimZero

/-! ### Isomorphisms -/

/-- An isomorphism of weighted graphs: bijections on vertices and on half-edges, compatible with the
origins, the reversals and the genera. -/
@[ext]
structure Iso (G : WeightedGraph S H) (K : WeightedGraph S' H') where
  /-- The bijection on vertices. -/
  vert : S ≃ S'
  /-- The bijection on half-edges. -/
  half : H ≃ H'
  origin_half : ∀ h, K.origin (half h) = vert (G.origin h)
  inv_half : ∀ h, K.inv (half h) = half (G.inv h)
  genus_vert : ∀ α, K.genus (vert α) = G.genus α

/-- An isomorphism induces one of the simple graphs of adjacent vertices. -/
def Iso.toSimple {G : WeightedGraph S H} {K : WeightedGraph S' H'} (f : Iso G K) :
    G.toSimple ≃g K.toSimple where
  toEquiv := f.vert
  map_rel_iff' {α β} := by
    rw [toSimple_adj, toSimple_adj, f.vert.injective.ne_iff]
    refine and_congr_right fun _ => ⟨?_, ?_⟩
    · rintro ⟨h, h1, h2⟩
      obtain ⟨k, rfl⟩ := f.half.surjective h
      rw [f.origin_half, f.vert.apply_eq_iff_eq] at h1
      rw [f.inv_half, f.origin_half, f.vert.apply_eq_iff_eq] at h2
      exact ⟨k, h1, h2⟩
    · rintro ⟨h, rfl, rfl⟩
      exact ⟨f.half h, f.origin_half h, by rw [f.inv_half, f.origin_half]⟩

section Invariance

variable [Fintype H] [Fintype H'] {G : WeightedGraph S H} {K : WeightedGraph S' H'}

theorem Iso.nu_eq [DecidableEq H] [DecidableEq H'] (f : Iso G K) : G.nu = K.nu := by
  refine card_equiv f.half fun h => ?_
  rw [mem_legs, mem_legs, f.inv_half, f.half.apply_eq_iff_eq]

theorem Iso.card_edges_eq [DecidableEq H] [DecidableEq H'] (f : Iso G K) :
    G.edges.card = K.edges.card := by
  have h1 := G.card_halfEdges
  have h2 := K.card_halfEdges
  have h3 := Fintype.card_congr f.half
  have h4 := f.nu_eq
  lia

variable [Fintype S] [Fintype S'] [DecidableEq S] [DecidableEq S']

/-- Isomorphic graphs have the same genus; with `Iso.nu_eq`, the same type `(g, ν)`. -/
theorem Iso.totalGenus_eq (f : Iso G K) : G.totalGenus = K.totalGenus := by
  classical
  have h1 := G.h1_add_card
  have h2 := K.h1_add_card
  have h3 := Fintype.card_congr f.vert
  have h4 := Fintype.card_congr f.toSimple.connectedComponentEquiv
  have h5 := f.card_edges_eq
  have h6 : ∑ α, G.genus α = ∑ α, K.genus α :=
    Fintype.sum_equiv f.vert _ _ fun α => (f.genus_vert α).symm
  rw [totalGenus, totalGenus, h6]
  lia

end Invariance

section EndsData

variable [Fintype H] [DecidableEq H] [DecidableEq S] [Fintype H'] [DecidableEq H'] [DecidableEq S']
  {G : WeightedGraph S H} {K : WeightedGraph S' H'}

/-- The two halves of the edges of a numbered family. -/
def ends {n : ℕ} (G : WeightedGraph S H) (e : Fin n → H) (x : Fin n × Bool) : H :=
  if x.2 then e x.1 else G.inv (e x.1)

omit [Fintype H] [DecidableEq H] [DecidableEq S] in
theorem inv_ends {n : ℕ} (e : Fin n → H) (x : Fin n × Bool) :
    G.inv (G.ends e x) = G.ends e (x.1, !x.2) := by
  rcases x with ⟨i, _ | _⟩ <;> simp [ends]

/-- `e` numbers the edges of `G`, with a chosen half of each. -/
def IsNumbering {n : ℕ} (G : WeightedGraph S H) (e : Fin n → H) : Prop :=
  Function.Injective (G.ends e) ∧ ∀ h, G.inv h ≠ h → ∃ x, G.ends e x = h

omit [DecidableEq S] in
/-- The edges can be numbered. -/
theorem exists_isNumbering {n : ℕ} (hn : G.edges.card = n) :
    ∃ e : Fin n → H, G.IsNumbering e := by
  let f : Fin n ≃ G.edges := (Finset.equivFinOfCardEq hn).symm
  have hrep : ∀ i, ∃ h, G.inv h ≠ h ∧ (Quot.out (f i : Sym2 H)).1 = h ∧
      (f i : Sym2 H) = s(h, G.inv h) := by
    intro i
    obtain ⟨h, hh, e0⟩ := mem_image.1 (f i).property
    rw [mem_arcs] at hh
    rw [← e0]
    rcases G.out_fst h with e1 | e1
    · exact ⟨h, hh, e1, rfl⟩
    · exact ⟨G.inv h, by rw [inv_inv]; exact fun e => hh e.symm, e1, (G.mk_inv h).symm⟩
  choose r hr1 _ hr3 using hrep
  have hmk : ∀ x : Fin n × Bool, s(G.ends r x, G.inv (G.ends r x)) = f x.1 := by
    rintro ⟨i, _ | _⟩
    · simp [ends, hr3 i]
    · simp [ends, hr3 i]
  refine ⟨r, ?_, fun h hh => ?_⟩
  · intro x y hxy
    have h1 : x.1 = y.1 := f.injective (Subtype.ext (by rw [← hmk x, ← hmk y, hxy]))
    rcases x with ⟨i, a⟩
    rcases y with ⟨j, b⟩
    obtain rfl : i = j := h1
    have := hr1 i
    rcases a with _ | _ <;> rcases b with _ | _
    · rfl
    · exact absurd hxy this
    · exact absurd hxy.symm this
    · rfl
  · obtain ⟨i, hi⟩ := f.surjective ⟨_, G.mk_mem_edges hh⟩
    have h1 : s(h, G.inv h) = s(r i, G.inv (r i)) := by rw [← hr3 i, hi]
    rcases G.mk_eq_mk_iff.1 h1 with h2 | h2
    · exact ⟨(i, true), by simp [ends, h2]⟩
    · exact ⟨(i, false), by simp [ends, h2]⟩

omit [Fintype H] [DecidableEq H] [DecidableEq S] in
theorem IsNumbering.inv_ne {n : ℕ} {e : Fin n → H} (he : G.IsNumbering e) (x : Fin n × Bool) :
    G.inv (G.ends e x) ≠ G.ends e x := by
  rw [inv_ends]
  intro h
  have := congrArg Prod.snd (he.1 h)
  simp at this

/-- A numbering of the edges as a bijection with the half-edges which are not marked points. -/
noncomputable def IsNumbering.equiv {n : ℕ} {e : Fin n → H} (he : G.IsNumbering e) :
    Fin n × Bool ≃ {h // ¬G.inv h = h} :=
  Equiv.ofBijective (fun x => ⟨G.ends e x, he.inv_ne x⟩)
    ⟨fun _ _ h => he.1 (congrArg Subtype.val h), fun h => by
      obtain ⟨x, hx⟩ := he.2 h h.property
      exact ⟨x, Subtype.ext hx⟩⟩

omit [DecidableEq H] in
/-- The marked points and the other half-edges at a vertex. -/
theorem valence_eq_add [DecidableEq H] (α : S) : G.valence α =
    Fintype.card {h : {h // G.inv h = h} // G.origin h = α} +
      Fintype.card {h : {h // ¬G.inv h = h} // G.origin h = α} := by
  rw [Fintype.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter (fun h => G.inv h = h)
      fun h => G.origin h = α),
    Fintype.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter (fun h => ¬G.inv h = h)
      fun h => G.origin h = α), Fintype.card_subtype, Fintype.card_subtype, valence,
    ← card_filter_add_card_filter_not (s := univ.filter fun h => G.origin h = α)
      fun h => G.inv h = h, filter_filter, filter_filter]
  simp only [and_comm]

omit [DecidableEq H] [DecidableEq H'] in
/-- A weighted graph is determined up to isomorphism by the genera and the total weights of its
vertices and by the ends of its edges. -/
theorem exists_iso_of_ends {n : ℕ} {e : Fin n → H} (he : G.IsNumbering e) {k : Fin n → H'}
    (hk : K.IsNumbering k) (v : S ≃ S') (σ : Equiv.Perm (Fin n × Bool))
    (hσ : ∀ x, σ (x.1, !x.2) = ((σ x).1, !(σ x).2))
    (hv : ∀ x, v (G.origin (G.ends e x)) = K.origin (K.ends k (σ x)))
    (hval : ∀ α, K.valence (v α) = G.valence α) (hg : ∀ α, K.genus (v α) = G.genus α) :
    Nonempty (Iso G K) := by
  classical
  let φ : {h // ¬G.inv h = h} ≃ {h // ¬K.inv h = h} := he.equiv.symm.trans (σ.trans hk.equiv)
  have hφ : ∀ x, (φ (he.equiv x) : H') = K.ends k (σ x) := fun x => by
    simp only [φ, Equiv.trans_apply, Equiv.symm_apply_apply]
    rfl
  have hφo : ∀ h, K.origin (φ h) = v (G.origin h) := fun h => by
    obtain ⟨x, rfl⟩ := he.equiv.surjective h
    rw [hφ, ← hv]
    rfl
  have hcard : ∀ α, Fintype.card {h : {h // G.inv h = h} // v (G.origin h) = α} =
      Fintype.card {h : {h // K.inv h = h} // K.origin h = α} := fun α => by
    obtain ⟨β, rfl⟩ := v.surjective α
    have h1 := hval β
    rw [valence_eq_add, valence_eq_add] at h1
    have h2 : Fintype.card {h : {h // ¬K.inv h = h} // K.origin h = v β} =
        Fintype.card {h : {h // ¬G.inv h = h} // G.origin h = β} :=
      (Fintype.card_congr (φ.subtypeEquiv fun h => by rw [hφo, v.apply_eq_iff_eq])).symm
    simp only [v.apply_eq_iff_eq]
    lia
  let ψ : {h // G.inv h = h} ≃ {h // K.inv h = h} :=
    Equiv.ofFiberEquiv (f := fun h => v (G.origin h)) (g := fun h => K.origin h)
      fun α => Classical.choice (Fintype.card_eq.1 (hcard α))
  have hψo : ∀ h, K.origin (ψ h) = v (G.origin h) := fun h => Equiv.ofFiberEquiv_map
    (f := fun h : {h // G.inv h = h} => v (G.origin h))
    (g := fun h : {h // K.inv h = h} => K.origin h) _ h
  let f : H ≃ H' := (Equiv.sumCompl fun h => G.inv h = h).symm.trans
    ((Equiv.sumCongr ψ φ).trans (Equiv.sumCompl fun h => K.inv h = h))
  have f1 : ∀ h : {h // G.inv h = h}, f h = ψ h := fun h => by simp [f]
  have f2 : ∀ h : {h // ¬G.inv h = h}, f h = φ h := fun h => by simp [f]
  refine ⟨⟨v, f, fun h => ?_, fun h => ?_, hg⟩⟩
  · by_cases hh : G.inv h = h
    · exact (congrArg K.origin (f1 ⟨h, hh⟩)).trans (hψo ⟨h, hh⟩)
    · exact (congrArg K.origin (f2 ⟨h, hh⟩)).trans (hφo ⟨h, hh⟩)
  · by_cases hh : G.inv h = h
    · rw [hh, f1 ⟨h, hh⟩]
      exact (ψ ⟨h, hh⟩).property
    · obtain ⟨x, hx⟩ := he.equiv.surjective ⟨h, hh⟩
      have h1 : G.ends e x = h := congrArg Subtype.val hx
      have h2 : f h = K.ends k (σ x) := by rw [f2 ⟨h, hh⟩, ← hx, hφ]
      have h3 : f (G.inv h) = K.ends k (σ (x.1, !x.2)) := by
        rw [← hφ, ← f2]
        congr 1
        rw [← h1, inv_ends]
        rfl
      rw [h2, h3, inv_ends, hσ]

omit [DecidableEq S] [Fintype H] [DecidableEq H] in
/-- In a connected graph with another vertex than `α`, some edge joins `α` to another vertex. -/
theorem Connected.exists_ends (hG : G.Connected) {n : ℕ} {e : Fin n → H} (he : G.IsNumbering e)
    {α β : S} (hβ : β ≠ α) :
    ∃ x, G.origin (G.ends e x) = α ∧ G.origin (G.ends e (x.1, !x.2)) ≠ α := by
  obtain ⟨p⟩ := hG.preconnected α β
  cases p with
  | nil => exact absurd rfl hβ
  | cons hadj _ =>
    obtain ⟨hne, h, rfl, rfl⟩ := G.toSimple_adj.1 hadj
    obtain ⟨x, rfl⟩ := he.2 h fun e => hne (by rw [e])
    exact ⟨x, rfl, by rw [← inv_ends]; exact hne.symm⟩

end EndsData

end WeightedGraph

open WeightedGraph

/-! ### The six graphs -/

/-- P. 52, (64): one vertex with three marked points; type `(0, 3)`. -/
def tripod : WeightedGraph (Fin 1) (Fin 3) where
  origin := ![0, 0, 0]
  inv := ![0, 1, 2]
  inv_inv := by decide
  genus := ![0]

/-- P. 52, (64): two vertices joined by an edge, with two marked points each; type `(0, 4)`. The
edge is `{2, 3}`. -/
def segment : WeightedGraph (Fin 2) (Fin 6) where
  origin := ![0, 0, 0, 1, 1, 1]
  inv := ![0, 1, 3, 2, 4, 5]
  inv_inv := by decide
  genus := ![0, 0]

/-- P. 52, (64): three vertices in a chain, with two, one and two marked points; type `(0, 5)`. The
edges are `{2, 3}` and `{5, 6}`. -/
def chain : WeightedGraph (Fin 3) (Fin 9) where
  origin := ![0, 0, 0, 1, 1, 1, 2, 2, 2]
  inv := ![0, 1, 3, 2, 4, 6, 5, 7, 8]
  inv_inv := by decide
  genus := ![0, 0, 0]

/-- P. 53, (65): a loop on a vertex with one marked point; type `(1, 1)`. The loop is `{1, 2}`. -/
def loop : WeightedGraph (Fin 1) (Fin 3) where
  origin := ![0, 0, 0]
  inv := ![0, 2, 1]
  inv_inv := by decide
  genus := ![0]

/-- P. 53, (65): two vertices joined by two edges, with one marked point each; type `(1, 2)`. The
edges are `{1, 4}` and `{2, 5}`. -/
def doubleEdge : WeightedGraph (Fin 2) (Fin 6) where
  origin := ![0, 0, 0, 1, 1, 1]
  inv := ![0, 4, 5, 3, 1, 2]
  inv_inv := by decide
  genus := ![0, 0]

/-- P. 53, (65): a loop with a tail, whose end has two marked points; type `(1, 2)`. The tail is
`{2, 3}`, the loop `{4, 5}`. -/
def loopTail : WeightedGraph (Fin 2) (Fin 6) where
  origin := ![0, 0, 0, 1, 1, 1]
  inv := ![0, 1, 3, 2, 5, 4]
  inv_inv := by decide
  genus := ![0, 0]

section Models

/-- A graph is connected when every vertex is reached from `α₀`. -/
theorem connected_of_reachable {S H : Type*} {G : WeightedGraph S H} (α₀ : S)
    (h : ∀ α, G.toSimple.Reachable α₀ α) : G.Connected :=
  { preconnected := fun α β => (h α).symm.trans (h β), nonempty := ⟨α₀⟩ }

theorem isMD_tripod : tripod.IsMD :=
  ⟨connected_of_reachable 0 fun α => by rw [Subsingleton.elim α 0], by decide⟩

theorem isMD_loop : loop.IsMD :=
  ⟨connected_of_reachable 0 fun α => by rw [Subsingleton.elim α 0], by decide⟩

theorem isMD_segment : segment.IsMD :=
  ⟨connected_of_reachable 0 fun α => by
    fin_cases α
    · exact .rfl
    · exact segment.reachable_origin_inv 2, by decide⟩

theorem isMD_doubleEdge : doubleEdge.IsMD :=
  ⟨connected_of_reachable 0 fun α => by
    fin_cases α
    · exact .rfl
    · exact doubleEdge.reachable_origin_inv 1, by decide⟩

theorem isMD_loopTail : loopTail.IsMD :=
  ⟨connected_of_reachable 0 fun α => by
    fin_cases α
    · exact .rfl
    · exact loopTail.reachable_origin_inv 2, by decide⟩

theorem isMD_chain : chain.IsMD :=
  ⟨connected_of_reachable 0 fun α => by
    fin_cases α
    · exact .rfl
    · exact chain.reachable_origin_inv 2
    · exact (chain.reachable_origin_inv 2).trans (chain.reachable_origin_inv 5), by decide⟩

/-- The types `(g, ν)` of the six graphs, as stated in (64) and (65). -/
@[montpellier "147, 52–53"]
theorem type_eq :
    (tripod.totalGenus = 0 ∧ tripod.nu = 3) ∧ (segment.totalGenus = 0 ∧ segment.nu = 4) ∧
    (chain.totalGenus = 0 ∧ chain.nu = 5) ∧ (loop.totalGenus = 1 ∧ loop.nu = 1) ∧
    (doubleEdge.totalGenus = 1 ∧ doubleEdge.nu = 2) ∧
    (loopTail.totalGenus = 1 ∧ loopTail.nu = 2) := by
  have h1 := isMD_tripod.connected.totalGenus_add_card
  have h2 := isMD_segment.connected.totalGenus_add_card
  have h3 := isMD_chain.connected.totalGenus_add_card
  have h4 := isMD_loop.connected.totalGenus_add_card
  have h5 := isMD_doubleEdge.connected.totalGenus_add_card
  have h6 := isMD_loopTail.connected.totalGenus_add_card
  have e1 : tripod.edges.card = 0 := by decide
  have e2 : segment.edges.card = 1 := by decide
  have e3 : chain.edges.card = 2 := by decide
  have e4 : loop.edges.card = 1 := by decide
  have e5 : doubleEdge.edges.card = 2 := by decide
  have e6 : loopTail.edges.card = 2 := by decide
  have g1 : ∑ α, tripod.genus α = 0 := by decide
  have g2 : ∑ α, segment.genus α = 0 := by decide
  have g3 : ∑ α, chain.genus α = 0 := by decide
  have g4 : ∑ α, loop.genus α = 0 := by decide
  have g5 : ∑ α, doubleEdge.genus α = 0 := by decide
  have g6 : ∑ α, loopTail.genus α = 0 := by decide
  simp only [e1, e2, e3, e4, e5, e6, g1, g2, g3, g4, g5, g6, Fintype.card_fin] at *
  refine ⟨⟨by lia, by decide⟩, ⟨by lia, by decide⟩, ⟨by lia, by decide⟩, ⟨by lia, by decide⟩,
    ⟨by lia, by decide⟩, ⟨by lia, by decide⟩⟩

/-- The six graphs have modular dimension `0`. -/
theorem modularDim_eq_zero :
    tripod.modularDim = 0 ∧ segment.modularDim = 0 ∧ chain.modularDim = 0 ∧
    loop.modularDim = 0 ∧ doubleEdge.modularDim = 0 ∧ loopTail.modularDim = 0 := by
  decide

end Models

/-! ### These are all -/

section Classification

variable {S H : Type*} [Fintype S] [Fintype H] [DecidableEq S] [DecidableEq H]
  {G : WeightedGraph S H}

/-- The finite check which gives an isomorphism with a model: `o` are the ends of the edges. -/
def Matches {n s : ℕ} (o m : Fin n × Bool → Fin s) : Prop :=
  ∃ w : Equiv.Perm (Fin s), ∃ σ : Equiv.Perm (Fin n × Bool),
    (∀ x, σ (x.1, !x.2) = ((σ x).1, !(σ x).2)) ∧ ∀ x, w (o x) = m (σ x)

omit [Fintype S] [DecidableEq H] in
/-- An isomorphism with a model whose vertices have genus `0` and total weight `3`. -/
theorem exists_iso_of_matches {n s t : ℕ} {K : WeightedGraph (Fin s) (Fin t)}
    (hG : ∀ α, G.genus α = 0 ∧ G.valence α = 3) (hK : ∀ α, K.genus α = 0 ∧ K.valence α = 3)
    {e : Fin n → H} (he : G.IsNumbering e) {k : Fin n → Fin t} (hk : K.IsNumbering k)
    (u : S ≃ Fin s)
    (h : Matches (fun x => u (G.origin (G.ends e x))) fun x => K.origin (K.ends k x)) :
    Nonempty (Iso G K) := by
  obtain ⟨w, σ, hσ, hw⟩ := h
  exact exists_iso_of_ends he hk (u.trans w) σ hσ hw (fun α => by rw [(hK _).2, (hG α).2])
    fun α => by rw [(hK _).1, (hG α).1]

/-- Two vertices, one edge. -/
theorem matches_segment : ∀ a b : Fin 2, a ≠ b →
    Matches (n := 1) (fun x => if x.2 then a else b) fun x => if x.2 then 0 else 1 := by
  unfold Matches
  decide

/-- Two vertices, two edges: a double edge or a loop with a tail. -/
theorem matches_two : ∀ a b c d : Fin 2,
    (∀ α, ∃ x : Fin 2 × Bool, (if x.2 then ![a, c] x.1 else ![b, d] x.1) = α ∧
      (if x.2 then ![b, d] x.1 else ![a, c] x.1) ≠ α) →
    Matches (n := 2) (fun x => if x.2 then ![a, c] x.1 else ![b, d] x.1)
      (fun x => if x.2 then ![0, 0] x.1 else ![1, 1] x.1) ∨
    Matches (n := 2) (fun x => if x.2 then ![a, c] x.1 else ![b, d] x.1)
      (fun x => if x.2 then ![0, 1] x.1 else ![1, 1] x.1) := by
  unfold Matches
  decide

/-- Three vertices, two edges: a chain. -/
theorem matches_chain : ∀ a b c d : Fin 3,
    (∀ α, ∃ x : Fin 2 × Bool, (if x.2 then ![a, c] x.1 else ![b, d] x.1) = α ∧
      (if x.2 then ![b, d] x.1 else ![a, c] x.1) ≠ α) →
    Matches (n := 2) (fun x => if x.2 then ![a, c] x.1 else ![b, d] x.1)
      (fun x => if x.2 then ![0, 1] x.1 else ![1, 2] x.1) := by
  unfold Matches
  decide

/-- Pp. 52–53: an MD-graph of modular dimension `0` whose ambient dimension `3 (g - 1) + ν` is at
most `2` is isomorphic to one of the six graphs of (64) and (65). -/
@[montpellier "147, 52–53"]
theorem IsMD.classification (hG : G.IsMD) (h0 : G.modularDim = 0) (h2 : G.ambientDim ≤ 2) :
    Nonempty (Iso G tripod) ∨ Nonempty (Iso G segment) ∨ Nonempty (Iso G chain) ∨
    Nonempty (Iso G loop) ∨ Nonempty (Iso G doubleEdge) ∨ Nonempty (Iso G loopTail) := by
  have hv := hG.stable.modularDim_eq_zero_iff.1 h0
  have hs1 : G.edges.card ≤ 2 := by
    have := hG.modularDim_eq_zero_iff_edges.1 h0
    lia
  have hg := hG.connected.totalGenus_add_card
  have hs0 : 0 < Fintype.card S := Fintype.card_pos_iff.2 hG.connected.nonempty
  have hsum := G.sum_valence
  simp only [(hv _).1, (hv _).2, sum_const_zero, sum_const, card_univ, smul_eq_mul] at hg hsum
  obtain ⟨n, hn⟩ : ∃ n, G.edges.card = n := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, Fintype.card S = s := ⟨_, rfl⟩
  obtain ⟨e, he⟩ := G.exists_isNumbering hn
  let u : S ≃ Fin s := Fintype.equivFinOfCardEq hs
  rw [hn] at hs1 hg hsum
  rw [hs] at hs0 hg hsum
  -- the ends of the edges
  have hends : ∀ x : Fin n × Bool, u (G.origin (G.ends e x)) =
      if x.2 then u (G.origin (e x.1)) else u (G.origin (G.inv (e x.1))) := by
    rintro ⟨i, _ | _⟩ <;> rfl
  have hiso : ∀ α : Fin s, (∃ β, β ≠ α) →
      ∃ x, u (G.origin (G.ends e x)) = α ∧ u (G.origin (G.ends e (x.1, !x.2))) ≠ α := by
    rintro α ⟨β, hβ⟩
    obtain ⟨x, h1, h3⟩ := hG.connected.exists_ends he (α := u.symm α) (β := u.symm β)
      (by simpa using hβ)
    exact ⟨x, by rw [h1, u.apply_symm_apply], fun h => h3 (by rw [← h, u.symm_apply_apply])⟩
  interval_cases n
  · obtain rfl : s = 1 := by lia
    exact .inl (exists_iso_of_matches hv (by decide) he (k := ![])
      (by unfold IsNumbering; decide) u ⟨1, 1, fun x => rfl, fun x => x.1.elim0⟩)
  · obtain rfl | rfl : s = 1 ∨ s = 2 := by lia
    · exact .inr (.inr (.inr (.inl (exists_iso_of_matches hv (by decide) he (k := ![1])
        (by unfold IsNumbering; decide) u ⟨1, 1, fun x => rfl, fun x => Subsingleton.elim _ _⟩))))
    · have hne : u (G.origin (e 0)) ≠ u (G.origin (G.inv (e 0))) := by
        obtain ⟨⟨i, b⟩, h1, h3⟩ := hiso 0 ⟨1, by decide⟩
        obtain rfl := Subsingleton.elim i 0
        rcases b with _ | _
        · exact fun h => h3 (h.trans h1)
        · exact fun h => h3 (h.symm.trans h1)
      refine .inr (.inl (exists_iso_of_matches hv (by decide) he (k := ![2])
        (by unfold IsNumbering; decide) u ?_))
      convert matches_segment _ _ hne using 2 with x x
      · rw [hends, Subsingleton.elim x.1 0]
      · rcases x with ⟨i, b⟩
        obtain rfl := Subsingleton.elim i 0
        revert b
        decide
  · let a := u (G.origin (e 0))
    let b := u (G.origin (G.inv (e 0)))
    let c := u (G.origin (e 1))
    let d := u (G.origin (G.inv (e 1)))
    have h3 : (fun x : Fin 2 × Bool => u (G.origin (G.ends e x))) =
        fun x => if x.2 then ![a, c] x.1 else ![b, d] x.1 := by
      funext ⟨i, z⟩
      fin_cases i <;> cases z <;> rfl
    have h4 : ∀ x : Fin 2 × Bool, u (G.origin (G.ends e (x.1, !x.2))) =
        if x.2 then ![b, d] x.1 else ![a, c] x.1 := by
      rintro ⟨i, z⟩
      fin_cases i <;> cases z <;> rfl
    have h5 : ∀ α : Fin s, (∃ β, β ≠ α) → ∃ x : Fin 2 × Bool,
        (if x.2 then ![a, c] x.1 else ![b, d] x.1) = α ∧
        (if x.2 then ![b, d] x.1 else ![a, c] x.1) ≠ α := by
      intro α hα
      obtain ⟨x, h6, h7⟩ := hiso α hα
      rw [h4] at h7
      exact ⟨x, (congrFun h3 x).symm.trans h6, h7⟩
    obtain rfl | rfl : s = 2 ∨ s = 3 := by lia
    · rcases matches_two a b c d fun α => h5 α (exists_ne α) with h | h
      · refine .inr (.inr (.inr (.inr (.inl (exists_iso_of_matches hv (by decide) he
          (k := ![1, 2]) (by unfold IsNumbering; decide) u ?_)))))
        rw [h3]
        convert h using 2 with x
        revert x
        decide
      · refine .inr (.inr (.inr (.inr (.inr (exists_iso_of_matches hv (by decide) he
          (k := ![2, 4]) (by unfold IsNumbering; decide) u ?_)))))
        rw [h3]
        convert h using 2 with x
        revert x
        decide
    · refine .inr (.inr (.inl (exists_iso_of_matches hv (by decide) he (k := ![2, 5])
        (by unfold IsNumbering; decide) u ?_)))
      rw [h3]
      convert matches_chain a b c d fun α => h5 α (exists_ne α) using 2 with x
      revert x
      decide

/-- The two graphs of type `(1, 2)` are not isomorphic, since `doubleEdge` has no loop. The other
pairs among the six graphs are separated by their types (`type_eq`, `Iso.nu_eq`,
`Iso.totalGenus_eq`). -/
theorem not_iso_doubleEdge_loopTail : IsEmpty (Iso doubleEdge loopTail) := by
  refine ⟨fun f => ?_⟩
  have h : ∀ h, doubleEdge.inv h ≠ h → doubleEdge.origin (doubleEdge.inv h) ≠
      doubleEdge.origin h := by decide
  obtain ⟨k, hk⟩ := f.half.surjective 4
  refine h k (fun h1 => ?_) (f.vert.injective ?_)
  · have := f.inv_half k
    rw [h1, hk] at this
    exact absurd this (by decide)
  · rw [← f.origin_half, ← f.origin_half, ← f.inv_half, hk]
    decide

end Classification

end Grothendieck.Folder147
