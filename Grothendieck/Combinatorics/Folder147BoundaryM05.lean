/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.Combinatorics.Folder147BoundaryConnected
public import Grothendieck.Geometry.Folder69Petersen
import Grothendieck.Attr

/-!
# Folder 147, pages 65–68: the ten divisors at infinity of `M̂_{0,5}`

P. 65 describes the boundary of `M̂_{0,I}` for a set `I` with five elements: ten divisors, which
correspond to the subsets of `I` with two elements; two of them meet if and only if the subsets are
disjoint; three points on each, `30 / 2 = 15` in all. This file proves the combinatorial version,
in which the divisors are the labelled MD-graphes with one edge (`BoundaryDivisor 0 I`) and « meet »
is « have a common specialisation » (`MarkedGraph.Meets`).

* `BoundaryDivisor.Cuts.of_meets`: in genus `0`, for any `I`, if two divisors meet, the partitions
  of `I` which they define are nested.
* `BoundaryDivisor.existsUnique_cuts`, `BoundaryDivisor.exists_cuts_pair`: for five labels,
  the divisors are given by the pairs of labels.
* `BoundaryDivisor.Cuts.meets_iff_eq_or_disjoint`: two divisors meet if and only if the pairs
  are equal or disjoint.
* `pairGraph_iso_petersen`: the graph of the pairs, two being joined when they are disjoint, is the
  Petersen graph `Folder69Petersen.petersen`; it has ten vertices, fifteen edges, three at each
  vertex (`card_pairs`, `card_edgeFinset_pairGraph`, `pairGraph_isRegular`).
* `exists_perm_pair`, `exists_perm_disjoint`: the permutations of `I` act transitively on the
  vertices and on the edges of this graph (p. 68).

The name « Petersen » is not on these pages. P. 67 has a proposition which says that the graph of
the curve at infinity is isomorphic to the 1-skeleton of the « dodécaèdre gauche » defined by `I`
with a suitable orientation, the quotient of the ordinary dodecahedron by the antipody; pp. 65–66
deduce it from the « icosaèdre gauche », whose ten faces and fifteen edges correspond to the pairs
and to the partitions of type `(2, 2, 1)`. The « dodécaèdre gauche » is not formalised here, and
nothing here is tagged with p. 67. The relation of the Petersen graph with a dodecahedron whose
opposite points are identified appears, for another folder, in `Folder69Petersen.hemi`.

## References

* A. Grothendieck, folder 147, pp. 65–68, transcription `transcripts/147/batch-04.fr.tex` (the
  facsimile was read for the revision of the transcription, not for this file).
-/

@[expose] public section

open Finset

namespace Grothendieck.Folder147

open WeightedGraph

universe u

namespace BoundaryDivisor

variable {g : ℕ} {I : Type u}

/-! ### Divisors which meet -/

/-- If a function `y` takes two different values on a fibre of a generisation morphism `f`, then its
values differ at the ends of a contracted edge of this fibre. -/
theorem exists_crossing {S H S' H' T : Type*} [Fintype S] [Fintype H] [DecidableEq H]
    {E : WeightedGraph S H} {G : WeightedGraph S' H'} (f : Generisation E G) (y : S → T) {x x' : S}
    (hx : f.vert x = f.vert x') (hy : y x ≠ y x') :
    ∃ h, E.IsIn f.contracted h ∧ f.vert (E.origin h) = f.vert x ∧
      y (E.origin h) ≠ y (E.origin (E.inv h)) := by
  classical
  by_contra! hh
  let F : S → T := fun z => if f.vert z = f.vert x then y z else y x
  have h1 := (E.keep f.contracted).eq_of_reachable (f := F) (fun h => ?_) ((f.vert_eq_iff _ _).1 hx)
  · have h2 : F x = y x := ite_eq_left rfl
    have h3 : F x' = y x' := ite_eq_left hx.symm
    exact hy (h2.symm.trans (h1.trans h3))
  · by_cases h2 : E.IsIn f.contracted h
    · rw [E.keep_inv_of_isIn h2]
      have h3 : f.vert (E.origin h) = f.vert (E.origin (E.inv h)) := by
        refine (f.vert_eq_iff _ _).2 ?_
        have := (E.keep f.contracted).reachable_origin_inv h
        rwa [E.keep_inv_of_isIn h2] at this
      change (if f.vert (E.origin h) = f.vert x then y (E.origin h) else y x) =
        if f.vert (E.origin (E.inv h)) = f.vert x then y (E.origin (E.inv h)) else y x
      rw [← h3]
      split_ifs with h4
      · exact hh h h2 h4
      · rfl
    · rw [E.keep_inv_of_not_isIn h2]

/-- If a divisor which cuts `T` meets one which cuts `T'`, then one of `T`, `Tᶜ` is disjoint from
one of `T'`, `T'ᶜ`: there are no four labels in the four intersections. The last hypothesis, that
the labels outside of `T` are at one vertex, is automatic in genus `0` by `Cuts.origin_eq`. -/
theorem Cuts.of_meets {D D' : BoundaryDivisor g I} {T T' : Finset I} (hD : D.Cuts T)
    (hD' : D'.Cuts T') (h : D.val.Meets D'.val) {i j k l : I} (hi : i ∈ T ∧ i ∈ T')
    (hj : j ∈ T ∧ j ∉ T') (hk : k ∉ T ∧ k ∈ T') (hl : l ∉ T ∧ l ∉ T')
    (hTc : ∀ i j, i ∉ T → j ∉ T → D.val.graph.origin (D.val.mark i) =
      D.val.graph.origin (D.val.mark j)) : False := by
  obtain ⟨E, ⟨f, hf⟩, ⟨f', hf'⟩⟩ := h
  obtain ⟨α, hα⟩ := hD
  obtain ⟨β, hβ⟩ := hD'
  obtain ⟨b, -, hb⟩ := D'.exists_half
  have h1 : ∀ i, f.vert (E.graph.origin (E.mark i)) = D.val.graph.origin (D.val.mark i) :=
    fun i => by rw [← hf i, f.origin_half]
  have h2 : ∀ i, f'.vert (E.graph.origin (E.mark i)) = D'.val.graph.origin (D'.val.mark i) :=
    fun i => by rw [← hf' i, f'.origin_half]
  have key : ∀ i j, D.val.graph.origin (D.val.mark i) = D.val.graph.origin (D.val.mark j) →
      i ∈ T' → j ∉ T' → ∃ h, E.graph.IsIn f.contracted h ∧ f.vert (E.graph.origin h) =
        D.val.graph.origin (D.val.mark i) ∧
        ∃ h' : ¬E.graph.IsIn f'.contracted h, D'.val.graph.inv (f'.half ⟨h, h'⟩) ≠
          f'.half ⟨h, h'⟩ := by
    intro i j hij hi hj
    obtain ⟨h, h3, h4, h5⟩ := exists_crossing f f'.vert
      (x := E.graph.origin (E.mark i)) (x' := E.graph.origin (E.mark j))
      (by rw [h1, h1, hij])
      (by rw [h2, h2, (hβ i).2 hi]; exact fun h => hj ((hβ j).1 h.symm))
    have h6 : ¬E.graph.IsIn f'.contracted h := fun h7 => h5 (by
      refine (f'.vert_eq_iff _ _).2 ?_
      have := (E.graph.keep f'.contracted).reachable_origin_inv h
      rwa [E.graph.keep_inv_of_isIn h7] at this)
    refine ⟨h, h3, h4.trans (h1 i), h6, fun h7 => h5 ?_⟩
    have h8 := f'.inv_half ⟨h, h6⟩
    rw [h7] at h8
    have h9 := congrArg D'.val.graph.origin h8
    rwa [f'.origin_half, f'.origin_half] at h9
  obtain ⟨h, h3, h4, h5, h6⟩ := key i j (((hα i).2 hi.1).trans ((hα j).2 hj.1).symm) hi.2 hj.2
  obtain ⟨h', h3', h4', h5', h6'⟩ := key k l (hTc k l hk.1 hl.1) hk.2 hl.2
  have h7 : f'.half ⟨h, h5⟩ = f'.half ⟨h', h5'⟩ ∨
      f'.half ⟨h, h5⟩ = D'.val.graph.inv (f'.half ⟨h', h5'⟩) := by
    rcases hb _ h6 with h7 | h7 <;> rcases hb _ h6' with h8 | h8
    · exact .inl (h7.trans h8.symm)
    · right
      rw [h7, h8, WeightedGraph.inv_inv]
    · right
      rw [h7, h8]
    · exact .inl (h7.trans h8.symm)
  have h8 : f.vert (E.graph.origin h) = f.vert (E.graph.origin h') := by
    rcases h7 with h7 | h7
    · have h8 : h = h' := congrArg Subtype.val (f'.half.injective h7)
      rw [h8]
    · rw [f'.inv_half] at h7
      have h8 : h = E.graph.inv h' := congrArg Subtype.val (f'.half.injective h7)
      rw [h8]
      refine ((f.vert_eq_iff _ _).2 ?_).symm
      have := (E.graph.keep f.contracted).reachable_origin_inv h'
      rwa [E.graph.keep_inv_of_isIn h3'] at this
  rw [h4, h4', (hα i).2 hi.1] at h8
  exact hk.1 ((hα k).1 h8.symm)

/-- In genus `0` the labels outside of `T` are at the same vertex. -/
theorem Cuts.origin_eq {D : BoundaryDivisor 0 I} {T : Finset I} (hD : D.Cuts T) {i j : I}
    (hi : i ∉ T) (hj : j ∉ T) : D.val.graph.origin (D.val.mark i) =
      D.val.graph.origin (D.val.mark j) := by
  obtain ⟨a, ha, -, hT⟩ := hD.exists_half
  have h := (D.normalForm.2 a ha).2
  rw [(h _).resolve_left fun h => hi ((hT i).1 h), (h _).resolve_left fun h => hj ((hT j).1 h)]

/-- In genus `0` a set cut by a divisor has at least two elements (« `card I' ≥ 2` », p. 72). -/
theorem Cuts.two_le {D : BoundaryDivisor 0 I} {T : Finset I} (hD : D.Cuts T) : 2 ≤ T.card := by
  classical
  obtain ⟨a, ha, ha', hT⟩ := hD.exists_half
  have h1 := D.val.isMD.stable (D.val.graph.origin a)
  rw [D.normalForm.1] at h1
  have h2 : D.val.graph.valence (D.val.graph.origin a) ≤ (insert a (T.image D.val.mark)).card := by
    refine card_le_card fun h hh => ?_
    have hh := (mem_filter.1 hh).2
    by_cases h3 : D.val.graph.inv h = h
    · obtain ⟨i, rfl⟩ := (D.val.inv_eq_iff h).1 h3
      exact mem_insert_of_mem (mem_image_of_mem _ ((hT i).1 hh))
    · rcases ha' h h3 with rfl | rfl
      · exact mem_insert_self _ _
      · exact absurd hh.symm (D.normalForm.2 a ha).1
  have h3 := card_insert_le a (T.image D.val.mark)
  rw [card_image_of_injective T D.val.mark_injective] at h3
  lia

/-! ### Existence -/

/-- The graph with one vertex of genus `0`, no edge, and at least three labels. -/
def _root_.Grothendieck.Folder147.MarkedGraph.oneVertex [Fintype I] [DecidableEq I]
    (hI : 3 ≤ Fintype.card I) : MarkedGraph 0 I where
  S := Unit
  H := I
  graph := ⟨fun _ => (), id, fun _ => rfl, fun _ => 0⟩
  isMD := ⟨SimpleGraph.connected_iff_exists_forall_reachable _ |>.2 ⟨(), fun _ => .rfl⟩,
    fun _ => by simpa [valence] using hI⟩
  totalGenus_eq := by
    have h := Connected.totalGenus_add_card (G := ⟨fun _ : I => (), id, fun _ => rfl, fun _ => 0⟩)
      (SimpleGraph.connected_iff_exists_forall_reachable _ |>.2 ⟨(), fun _ => .rfl⟩)
    simpa [edges, arcs] using h
  mark := id
  mark_injective := Function.injective_id
  inv_eq_iff h := ⟨fun _ => ⟨h, rfl⟩, fun _ => rfl⟩

/-- In genus `0`, every set of labels such that it and its complement have at least two elements is
cut by a divisor. -/
theorem exists_cuts [Fintype I] [DecidableEq I] {T : Finset I} (h1 : 2 ≤ T.card)
    (h2 : 2 ≤ Tᶜ.card) : ∃ D : BoundaryDivisor 0 I, D.Cuts T := by
  have hI := card_add_card_compl T
  obtain ⟨D₀, hD₀, hS⟩ : ∃ D₀ : MarkedGraph 0 I, D₀.graph.edges = ∅ ∧ ∀ α β : D₀.S, α = β :=
    ⟨.oneVertex (by lia), image_eq_empty.2 (filter_eq_empty_iff.2 fun i _ h => h rfl),
      fun _ _ => rfl⟩
  obtain ⟨α⟩ := D₀.isMD.connected.nonempty
  have hmem : ∀ i, D₀.mark i ∈ T.image D₀.mark ↔ i ∈ T := fun i =>
    D₀.mark_injective.mem_finset_image
  have hMD : (D₀.graph.splitVertex α (T.image D₀.mark)).IsMD := by
    refine D₀.isMD.splitVertex ?_ (le_add_left ?_)
    · refine (h1.trans_eq (card_image_of_injective T D₀.mark_injective).symm).trans
        (card_le_card fun h hh => mem_filter.2 ⟨mem_univ _, hS _ _, hh⟩)
    · refine (h2.trans_eq (card_image_of_injective _ D₀.mark_injective).symm).trans
        (card_le_card fun h hh => mem_filter.2 ⟨mem_univ _, hS _ _, ?_⟩)
      obtain ⟨i, hi, rfl⟩ := mem_image.1 hh
      rw [hmem]
      exact mem_compl.1 hi
  refine ⟨⟨D₀.splitVertex α (T.image D₀.mark) hMD, ?_⟩, none, fun i => ?_⟩
  · have h3 := (splitVertexGenerisation (G := D₀.graph) α (T.image D₀.mark)).card_edges_add
    have h4 : (splitVertexGenerisation (G := D₀.graph) α (T.image D₀.mark)).contracted.card = 1 :=
      card_singleton _
    rw [h4, hD₀, card_empty] at h3
    exact h3.symm
  · change (if D₀.graph.origin (D₀.mark i) = α ∧ D₀.mark i ∈ T.image D₀.mark then none
      else some _) = none ↔ _
    rw [ite_eq_left_iff, hmem]
    refine ⟨fun h => ?_, fun h h3 => absurd ⟨hS _ _, h⟩ h3⟩
    by_contra h3
    exact absurd (h fun h => h3 h.2) (Option.some_ne_none _)

/-! ### Five labels -/

section Five

variable [Fintype I] (hI : Fintype.card I = 5)

include hI

/-- P. 65: for five labels, a divisor at infinity gives a subset of `I` with two elements. -/
@[montpellier "147, 65"]
theorem existsUnique_cuts (D : BoundaryDivisor 0 I) : ∃! P : Finset I, P.card = 2 ∧ D.Cuts P := by
  classical
  obtain ⟨a, ha, -⟩ := BoundaryDivisor.exists_half D
  have hT : ∃ T, D.Cuts T := ⟨univ.filter fun i => D.val.graph.origin (D.val.mark i) =
    D.val.graph.origin a, D.val.graph.origin a, fun i => by simp⟩
  obtain ⟨P, hP, hP2⟩ : ∃ P, D.Cuts P ∧ P.card = 2 := by
    obtain ⟨T, hT⟩ := hT
    have h1 := hT.two_le
    have h2 := hT.compl.two_le
    have h3 := card_add_card_compl T
    by_cases h4 : T.card = 2
    · exact ⟨T, hT, h4⟩
    · exact ⟨Tᶜ, hT.compl, by lia⟩
  refine ⟨P, ⟨hP2, hP⟩, fun Q ⟨hQ2, hQ⟩ => ?_⟩
  obtain ⟨b, hb, -, hPb⟩ := hP.exists_half
  obtain ⟨β, hβ⟩ := hQ
  obtain ⟨hne, hall⟩ := D.normalForm.2 b hb
  rcases hall β with rfl | rfl
  · ext i
    rw [← hβ, ← hPb]
  · have h1 : Q = Pᶜ := by
      ext i
      rw [mem_compl, ← hβ, ← hPb]
      exact ⟨fun h h' => hne (h'.symm.trans h), fun h => (hall _).resolve_left h⟩
    have h2 := card_add_card_compl P
    rw [← h1] at h2
    lia

/-- P. 65: conversely every subset with two elements comes from a divisor, which is unique up to
isomorphism by `Cuts.isomorphic`. -/
@[montpellier "147, 65"]
theorem exists_cuts_pair {P : Finset I} (hP : P.card = 2) :
    ∃ D : BoundaryDivisor 0 I, D.Cuts P := by
  classical
  exact exists_cuts hP.ge (by have := card_add_card_compl P; lia)

/-- P. 65: two divisors at infinity, given by the pairs `P` and `Q`, meet if and only if they are
equal or `P` and `Q` are disjoint. -/
@[montpellier "147, 65"]
theorem Cuts.meets_iff_eq_or_disjoint {D D' : BoundaryDivisor 0 I} {P Q : Finset I}
    (hP : P.card = 2) (hQ : Q.card = 2) (hD : D.Cuts P) (hD' : D'.Cuts Q) :
    D.val.Meets D'.val ↔ P = Q ∨ Disjoint P Q := by
  classical
  constructor
  · intro h
    by_contra! hPQ
    obtain ⟨i, hi, hi'⟩ := not_disjoint_iff.1 hPQ.2
    obtain ⟨j, hj, hj'⟩ : ∃ j ∈ P, j ∉ Q := by
      by_contra! h1
      exact hPQ.1 (eq_of_subset_of_card_le h1 (by lia))
    obtain ⟨k, hk, hk'⟩ : ∃ j ∈ Q, j ∉ P := by
      by_contra! h1
      exact hPQ.1 (eq_of_subset_of_card_le h1 (by lia)).symm
    obtain ⟨l, hl⟩ : ∃ l, l ∉ P ∪ Q := by
      by_contra! h1
      have h2 := card_eq_iff_eq_univ (P ∪ Q) |>.2 (eq_univ_iff_forall.2 h1)
      have h3 := card_union_le P Q
      lia
    rw [mem_union, not_or] at hl
    exact hD.of_meets hD' h ⟨hi, hi'⟩ ⟨hj, hj'⟩ ⟨hk', hk⟩ hl fun _ _ => hD.origin_eq
  · rintro (rfl | h)
    · exact (hD.isomorphic hD').meets
    · obtain ⟨i, hi⟩ : ∃ l, l ∉ P ∪ Q := by
        by_contra! h1
        have h2 := card_eq_iff_eq_univ (P ∪ Q) |>.2 (eq_univ_iff_forall.2 h1)
        have h3 := card_union_le P Q
        lia
      rw [mem_union, not_or] at hi
      obtain ⟨D₁, ⟨E, h1, h2⟩, h3⟩ := hD.exists_meets h hQ.ge hi.1 hi.2
      exact ⟨E, h1, h2.of_isomorphic (h3.isomorphic hD')⟩

end Five

end BoundaryDivisor

/-! ### The graph of the pairs -/

/-- The graph whose vertices are the pairs of elements of `I`, two being joined when they are
disjoint: for five labels, by `BoundaryDivisor.Cuts.meets_iff_eq_or_disjoint`, it is the graph of
the intersections of the divisors at infinity. -/
def pairGraph (I : Type u) : SimpleGraph {P : Finset I // P.card = 2} where
  Adj P Q := Disjoint P.val Q.val
  symm := ⟨fun _ _ h => Disjoint.symm h⟩
  loopless := ⟨fun P h => by
    have h1 : P.val = ∅ := disjoint_self.1 h
    have h2 := P.property
    rw [h1, card_empty] at h2
    exact absurd h2 (by decide)⟩

instance {I : Type u} [DecidableEq I] : DecidableRel (pairGraph I).Adj :=
  fun P Q => inferInstanceAs (Decidable (Disjoint P.val Q.val))

/-- P. 65: ten divisors. -/
@[montpellier "147, 65"]
theorem card_pairs : Fintype.card {P : Finset (Fin 5) // P.card = 2} = 10 := by decide

/-- P. 65: fifteen points, `30 / 2`. They are the pairs of disjoint pairs, that is, the partitions
of type `(2, 2, 1)`. -/
@[montpellier "147, 65"]
theorem card_edgeFinset_pairGraph : (pairGraph (Fin 5)).edgeFinset.card = 15 := by decide +kernel

/-- P. 65: three points on each divisor. -/
@[montpellier "147, 65"]
theorem pairGraph_isRegular : (pairGraph (Fin 5)).IsRegularOfDegree 3 := by
  intro P
  revert P
  decide +kernel

/-- The pair numbered `i` in `Folder69Petersen.prs`, with the indices `1, …, 5` shifted by one. -/
def petersenPair (i : Fin 10) : Finset (Fin 5) :=
  univ.filter fun k => k.val + 1 = (Folder69Petersen.prs.getD i (0, 0)).1 ∨
    k.val + 1 = (Folder69Petersen.prs.getD i (0, 0)).2

/-- The graph of the pairs is the Petersen graph. -/
theorem pairGraph_iso_petersen : Nonempty (Folder69Petersen.petersen ≃g pairGraph (Fin 5)) := by
  have h1 : ∀ i, (petersenPair i).card = 2 := by decide +kernel
  have h2 : ∀ i j, petersenPair i = petersenPair j → i = j := by decide +kernel
  have h3 : ∀ i j, Disjoint (petersenPair i) (petersenPair j) ↔
      Folder69Petersen.petersen.Adj i j := by decide +kernel
  let f : Fin 10 → {P : Finset (Fin 5) // P.card = 2} := fun i => ⟨petersenPair i, h1 i⟩
  have hf : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).2
    ⟨fun i j h => h2 i j (congrArg Subtype.val h), by rw [card_pairs, Fintype.card_fin]⟩
  exact ⟨⟨Equiv.ofBijective f hf, h3 _ _⟩⟩

/-- The disjoint pairs are the images of `{0, 1}` and `{2, 3}` by the permutations. -/
theorem exists_perm_standard : ∀ P Q : Finset (Fin 5), P.card = 2 → Q.card = 2 → Disjoint P Q →
    ∃ σ : Equiv.Perm (Fin 5), ({0, 1} : Finset (Fin 5)).map σ.toEmbedding = P ∧
      ({2, 3} : Finset (Fin 5)).map σ.toEmbedding = Q := by
  decide +kernel

/-- P. 68: the permutations of the labels act transitively on the points where two divisors at
infinity meet, that is, on the pairs of disjoint pairs, even ordered. -/
@[montpellier "147, 68"]
theorem exists_perm_disjoint {P Q P' Q' : Finset (Fin 5)} (hP : P.card = 2) (hQ : Q.card = 2)
    (hPQ : Disjoint P Q) (hP' : P'.card = 2) (hQ' : Q'.card = 2) (hPQ' : Disjoint P' Q') :
    ∃ σ : Equiv.Perm (Fin 5), P.map σ.toEmbedding = P' ∧ Q.map σ.toEmbedding = Q' := by
  obtain ⟨σ, rfl, rfl⟩ := exists_perm_standard P Q hP hQ hPQ
  obtain ⟨τ, rfl, rfl⟩ := exists_perm_standard P' Q' hP' hQ' hPQ'
  refine ⟨σ.symm.trans τ, ?_, ?_⟩ <;> simp [Finset.map_insert]

/-- P. 68: the permutations of the labels act transitively on the divisors at infinity. -/
@[montpellier "147, 68"]
theorem exists_perm_pair {P Q : Finset (Fin 5)} (hP : P.card = 2) (hQ : Q.card = 2) :
    ∃ σ : Equiv.Perm (Fin 5), P.map σ.toEmbedding = Q := by
  have key : ∀ P : Finset (Fin 5), P.card = 2 → ∃ R : Finset (Fin 5), R.card = 2 ∧
      Disjoint P R := fun P hP => by
    obtain ⟨R, hR, hR2⟩ := exists_subset_card_eq (n := 2) (s := Pᶜ)
      (by have := card_add_card_compl P; rw [Fintype.card_fin] at this; lia)
    exact ⟨R, hR2, disjoint_right.2 fun i hi => mem_compl.1 (hR hi)⟩
  obtain ⟨R, hR, hPR⟩ := key P hP
  obtain ⟨R', hR', hQR'⟩ := key Q hQ
  obtain ⟨σ, h, -⟩ := exists_perm_disjoint hP hR hPR hQ hR' hQR'
  exact ⟨σ, h⟩

end Grothendieck.Folder147
