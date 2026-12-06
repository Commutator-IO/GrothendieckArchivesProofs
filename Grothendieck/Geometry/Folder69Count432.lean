/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.Geometry.Folder69SkewPairs
import Grothendieck.Attr

/-!
# Folder 69, pages 61, 77 and 81: the number 432

Page 77 counts « dodécaèdre gauche 2⁴·3³ = 36·12 = 36·6·2 », that is `432`, and the table of
page 61 has `432` « 2 bases ordonnées ». Finding `69-petersen-hemidodecahedra-432` identifies the
« dodécaèdres gauches » with the hemi-dodecahedral face systems on the induced Petersen subgraphs
of the graph `C` of the 27 lines (two lines joined when they meet). This file puts the two counts
of `432` in one statement.

## Main results

* `card_orderedSkewPairs`: there are `432 = 2 · 216` ordered pairs of skew lines.
* `card_hemiSystems_petersen`: the Petersen graph `K(5, 2)` has exactly two hemi-dodecahedral face
  systems (sets of six pentagons covering every edge exactly twice), in the sense of
  `hemiSystems` below; this is `Folder69Petersen.hemi_systems_card`, transported from bit masks
  to finsets.
* `card_hemiSystems_of_isPetersenSet`: every induced Petersen subgraph of `C` carries exactly two.
* `count_432`: **the number 432**, twice: `432` ordered skew pairs, and `432` pairs
  `(S, F)` with `S` the vertex set of an induced Petersen subgraph of `C` and `F` a
  hemi-dodecahedral face system on it (`216 · 2`, by `Folder69Skew.card_petersenSets`).

## Implementation notes

A pentagon of a graph is a five-element vertex set on which every vertex has exactly two
neighbours (in a graph of girth 5, such as the Petersen graph, it spans a 5-cycle whose sides are
its edges); this is `Folder69Petersen.isPent`. A face system on an induced subgraph `C[S]` is
taken on the induced graph `C.induce S`, so it is a set of pentagons of `C` contained in `S`.

## Not formalised

Whether the 432 ordered skew pairs correspond canonically to the 432 face systems (the finding
leaves it unchecked); here the two sets only have the same cardinality. That the hemi-dodecahedra
are what the page means by « dodécaèdre gauche » is the edition's identification from the
figure of page 81, not something the page defines.

## References

* A. Grothendieck, folder 69, pp. 61, 77, 81 (finding `69-petersen-hemidodecahedra-432`)
-/

@[expose] public section

namespace Grothendieck.Folder69Count

open Grothendieck.Folder69 Grothendieck.Folder69Skew Finset

section Faces

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The pentagons of `G`: five-element vertex sets on which every vertex has exactly two
neighbours. -/
def pentagons : Finset (Finset V) :=
  univ.powerset.filter fun P => P.card = 5 ∧ ∀ v ∈ P, (P.filter (G.Adj v)).card = 2

/-- The hemi-dodecahedral face systems of `G`: sets of six pentagons such that every edge lies in
exactly two of them. -/
def hemiSystems : Finset (Finset (Finset V)) :=
  (pentagons G).powerset.filter fun F =>
    F.card = 6 ∧ ∀ u v, G.Adj u v → (F.filter fun P => u ∈ P ∧ v ∈ P).card = 2

variable {G} {W : Type*} [Fintype W] [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj]

theorem map_mem_pentagons (e : G ≃g H) {P : Finset V} (hP : P ∈ pentagons G) :
    P.map e.toEquiv.toEmbedding ∈ pentagons H := by
  simp only [pentagons, mem_filter, mem_powerset, subset_univ, true_and, card_map,
    forall_mem_map] at hP ⊢
  refine ⟨hP.1, fun v hv => ?_⟩
  rw [filter_map, card_map, ← hP.2 v hv]
  congr 1
  ext w
  simpa using fun _ => e.map_adj_iff

theorem map_mem_hemiSystems (e : G ≃g H) {F : Finset (Finset V)} (hF : F ∈ hemiSystems G) :
    F.map ⟨fun P => P.map e.toEquiv.toEmbedding, map_injective _⟩ ∈ hemiSystems H := by
  simp only [hemiSystems, mem_filter, mem_powerset, card_map] at hF ⊢
  refine ⟨fun P hP => ?_, hF.2.1, fun u v huv => ?_⟩
  · obtain ⟨Q, hQ, rfl⟩ := mem_map.1 hP
    exact map_mem_pentagons e (hF.1 hQ)
  · rw [filter_map, card_map, ← hF.2.2 (e.symm u) (e.symm v) (e.symm.map_adj_iff.2 huv)]
    congr 1
    ext P
    simp only [mem_filter, Function.comp_apply, Function.Embedding.coeFn_mk, mem_map]
    constructor <;> rintro ⟨hP, h1, h2⟩ <;> refine ⟨hP, ?_, ?_⟩
    · obtain ⟨a, ha, rfl⟩ := h1; simpa using ha
    · obtain ⟨a, ha, rfl⟩ := h2; simpa using ha
    · exact ⟨_, h1, by simp⟩
    · exact ⟨_, h2, by simp⟩

/-- Isomorphic graphs have as many hemi-dodecahedral face systems. -/
theorem card_hemiSystems_congr (e : G ≃g H) : (hemiSystems G).card = (hemiSystems H).card := by
  refine le_antisymm (card_le_card_of_injOn _ (fun F hF => map_mem_hemiSystems e hF)
    (map_injective _).injOn) (card_le_card_of_injOn _ (fun F hF => map_mem_hemiSystems e.symm hF)
    (map_injective _).injOn)

end Faces

/-- **The Petersen graph has exactly two hemi-dodecahedral face systems.** The finset count
agrees with the bit-mask count of `Folder69Petersen.hemi_systems_card`, which gives `2`. -/
@[montpellier "69, 81"]
theorem card_hemiSystems_petersen :
    (hemiSystems Folder69Petersen.petersen).card = 2 := by
  rw [← Folder69Petersen.hemi_systems_card]
  decide +kernel

/-- An induced embedding of the Petersen graph is an isomorphism onto the graph induced on its
image. -/
noncomputable def isoImg (φ : Folder69Petersen.petersen ↪g C) :
    Folder69Petersen.petersen ≃g C.induce ((img φ : Finset (Fin 27)) : Set (Fin 27)) where
  toEquiv := (Equiv.ofInjective φ φ.injective).trans
    (Equiv.subtypeEquivRight fun x => by simp [img])
  map_rel_iff' := by simp

/-- **Every induced Petersen subgraph of the 27-line graph carries exactly two
hemi-dodecahedral face systems.** -/
@[montpellier "69, 77, 81"]
theorem card_hemiSystems_of_isPetersenSet {S : Finset (Fin 27)} (hS : IsPetersenSet S) :
    (hemiSystems (C.induce (S : Set (Fin 27)))).card = 2 := by
  classical
  obtain ⟨φ, rfl⟩ := hS
  rw [← card_hemiSystems_congr (isoImg φ)]
  convert card_hemiSystems_petersen

/-- **432 ordered pairs of skew lines**, twice the 216 skew pairs. -/
@[montpellier "69, 61"]
theorem card_orderedSkewPairs : Nat.card {p : Fin 27 × Fin 27 // Cᶜ.Adj p.1 p.2} = 432 := by
  classical
  rw [Nat.card_congr (⟨fun p => ⟨p.val, p.property⟩, fun d => ⟨d.toProd, d.adj⟩, fun _ => rfl,
    fun _ => rfl⟩ : {p : Fin 27 × Fin 27 // Cᶜ.Adj p.1 p.2} ≃ Cᶜ.Dart), Nat.card_eq_fintype_card,
    SimpleGraph.dart_card_eq_twice_card_edges, card_skewPairs]

/-- **The number 432 of pages 61 and 77.** There are `432` ordered pairs of skew lines among the
27 lines, and `432` pairs `(S, F)` where `S` is the vertex set of an induced Petersen subgraph of
the 27-line graph and `F` a hemi-dodecahedral face system (six pentagons covering every edge
exactly twice) on the induced graph: `216` Petersen subgraphs (`card_petersenSets`, in bijection
with the skew pairs), two face systems on each. The geometry (the 27 lines as the graph `C`) is
the combinatorial model of `Folder69`; no canonical bijection between the two sets of `432` is
claimed. -/
@[montpellier "69, 61, 77, 81"]
theorem count_432 :
    Nat.card {p : Fin 27 × Fin 27 // Cᶜ.Adj p.1 p.2} = 432 ∧
      Nat.card (Σ S : {S : Finset (Fin 27) // IsPetersenSet S},
        hemiSystems (C.induce ((S : Finset (Fin 27)) : Set (Fin 27)))) = 432 := by
  classical
  refine ⟨card_orderedSkewPairs, ?_⟩
  have := Fintype.ofFinite {S : Finset (Fin 27) // IsPetersenSet S}
  rw [Nat.card_sigma]
  simp only [Nat.card_eq_fintype_card, Fintype.card_coe]
  rw [Finset.sum_congr rfl fun S _ => card_hemiSystems_of_isPetersenSet S.property, sum_const,
    card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card, card_petersenSets]

end Grothendieck.Folder69Count
