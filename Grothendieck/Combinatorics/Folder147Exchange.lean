/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.Combinatorics.Folder147AutomorphismGroups
public import Grothendieck.Combinatorics.Folder147Contraction

/-!
# Folder 147, pages 49 and 59: two graphs with an exchange

Two examples, which are ours, on sentences of the manuscript read on the facsimile.

* P. 59, last line of (74): for the modular multiplicity with two factors of type `(1, 1)`, the page
  says that `Γ` acts trivially. `genusOnePair` is the graph of this case, and
  `genusOnePair_exchange` gives an automorphism which exchanges its two vertices, hence the two
  factors. The five products of (74) are not in question.
* P. 49: the `2^μ` generisations of `G` are said to correspond one to one to the submultiplicities
  of the form `M̂_{[G']}` which contain `M̂_{[G]}`. Such a submultiplicity depends only on the
  isomorphism class of `G'`. `doubleEdge_generisations_fails`: the graph with two vertices joined by
  two edges, one marked point at each vertex, has two different generisations with the same `G'`, a
  loop with two marked points. The statement on the graphs, that the generisations of `G`
  correspond to the sets of edges, is proved in `Folder147Contraction`.

The multiplicities themselves are not formalised.

## References

* A. Grothendieck, folder 147, pp. 49, 59, transcription `transcripts/147/batch-03.fr.tex`.
-/

@[expose] public section

open Finset

namespace Grothendieck.Folder147

open WeightedGraph

/-- The graph with two vertices of genus `1` joined by one edge, without marked points. -/
def genusOnePair : WeightedGraph (Fin 2) (Fin 2) where
  origin := ![0, 1]
  inv := ![1, 0]
  inv_inv := by decide
  genus := ![1, 1]

theorem isMD_genusOnePair : genusOnePair.IsMD :=
  ⟨connected_of_reachable 0 fun α => by
    fin_cases α
    · exact .rfl
    · exact genusOnePair.reachable_origin_inv 0, by decide⟩

/-- The graph `genusOnePair` is of type `(2, 0)`, with one edge, so that its modular dimension is
`3 (g - 1) + ν - 1 = 2`; one of its automorphisms exchanges the two vertices. -/
theorem genusOnePair_exchange :
    (genusOnePair.totalGenus = 2 ∧ genusOnePair.nu = 0) ∧ genusOnePair.modularDim = 2 ∧
    ∃ p ∈ genusOnePair.autGroup, p.1 0 = 1 ∧ p.1 1 = 0 := by
  have h := isMD_genusOnePair.connected.totalGenus_add_card
  have he : genusOnePair.edges.card = 1 := by decide
  have hg : ∑ α, genusOnePair.genus α = 2 := by decide
  rw [he, hg, Fintype.card_fin] at h
  refine ⟨⟨by lia, by decide⟩, by decide,
    (Equiv.swap 0 1, Equiv.swap 0 1), ?_, by decide, by decide⟩
  rw [mem_autGroup]
  decide

/-- The contraction of the edge `{1, 4}` of `doubleEdge`. -/
noncomputable def contractFirst : Generisation doubleEdge loopTwo :=
  Generisation.ofOneEdge 1 (by decide) (fun _ => 0) (by decide) (by decide) ![0, 3, 2, 5]
    (by decide) (by decide) (by decide) (by decide)
    fun β => ⟨univ, fun _ => by simp [Subsingleton.elim β 0], by fin_cases β; decide⟩

/-- The contraction of the edge `{2, 5}` of `doubleEdge`. -/
noncomputable def contractSecond : Generisation doubleEdge loopTwo :=
  Generisation.ofOneEdge 2 (by decide) (fun _ => 0) (by decide) (by decide) ![0, 3, 1, 4]
    (by decide) (by decide) (by decide) (by decide)
    fun β => ⟨univ, fun _ => by simp [Subsingleton.elim β 0], by fin_cases β; decide⟩

/-- Two different generisations of `doubleEdge` have the same target `loopTwo`: the sets of edges
which they contract are different, and both send the marked points `0`, `3` of `doubleEdge` to the
marked points `0`, `1` of `loopTwo`. So a generisation is not determined by the isomorphism class of
its target, even with the marked points fixed. -/
theorem doubleEdge_generisations_fails :
    contractFirst.contracted ≠ contractSecond.contracted ∧
      ((contractFirst.half.symm 0).val = 0 ∧ (contractFirst.half.symm 1).val = 3) ∧
        (contractSecond.half.symm 0).val = 0 ∧ (contractSecond.half.symm 1).val = 3 := by
  refine ⟨?_, ⟨rfl, rfl⟩, rfl, rfl⟩
  change ({s(1, doubleEdge.inv 1)} : Finset (Sym2 (Fin 6))) ≠ {s(2, doubleEdge.inv 2)}
  decide

end Grothendieck.Folder147
