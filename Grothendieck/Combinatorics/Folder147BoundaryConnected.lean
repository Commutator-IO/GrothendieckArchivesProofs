/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.Combinatorics.Folder147Contraction
import Grothendieck.Attr

/-!
# Folder 147, pages 71–74: the boundary is connected in dimension at least two

P. 71 states that `M^∞_G = M̂_G ∖ M_G` is connected when `dim M_G ≥ 2`. This file proves the
combinatorial version, for a graph `G` with one vertex, that is, for `M̂_{g,I}`: the strata at
infinity are replaced by their combinatorial types, the MD-graphes of genus `g` with marked points
labelled by `I` and at least one edge, and the closure relation by the generisation morphisms
compatible with the labels.

* `BoundaryDivisor.joined`: if `3 (g - 1) + card I ≥ 2`, any two graphs with one edge (90) can be
  joined by a chain, two consecutive ones having a common specialisation.
* `BoundaryStratum.joined`: the same for all graphs with at least one edge.

The argument for `g ≥ 1` is that of p. 73: a graph with two vertices, one of them of genus `≥ 1`,
and the graph with a loop have the common specialisation b') of (92). For `g = 0` the page goes
through chains with `card I - 2` vertices and total orders on `I`. The proof given here is ours: it
only uses chains with three vertices, and pairs of labels. For `g = 0` and `card I = 5` the page
refers to the case of dimension two, treated before; here all the cases are treated together.

What is not proved: that these combinatorial types are those of the strata of the multiplicity
`M̂_{g,I}` over `Spec ℤ`, and that the strata are themselves connected, which are the facts by which
the page passes from graphs to `M^∞`; and the case of a graph `G` with several vertices, which the
page reduces to products (p. 72).

In (90) b) the transcription reads `g' + g'' = 0`, with a note that `g` is probably meant; here the
sum of the genera of a graph with two vertices and one edge is `g`, by the genus formula.

## References

* A. Grothendieck, folder 147, pp. 71–74, transcription `transcripts/147/batch-04.fr.tex` (the
  facsimile was not read).
-/

@[expose] public section

open Finset

namespace Grothendieck.Folder147

open WeightedGraph

universe u

/-- An MD-graph of genus `g` whose marked points are labelled by `I`: these are the combinatorial
types of the strata of `M̂_{g,I}`. The labels are part of the data, as for the variety `M̂_{g,I}`
(« épinglée ») as opposed to its quotient by the symmetric group of `I`. -/
structure MarkedGraph (g : ℕ) (I : Type u) where
  /-- The vertices. -/
  S : Type
  /-- The half-edges. -/
  H : Type u
  [fintypeS : Fintype S]
  [fintypeH : Fintype H]
  [decEqS : DecidableEq S]
  [decEqH : DecidableEq H]
  /-- The graph. -/
  graph : WeightedGraph S H
  isMD : graph.IsMD
  totalGenus_eq : graph.totalGenus = g
  /-- The marked point with a given label. -/
  mark : I → H
  mark_injective : Function.Injective mark
  inv_eq_iff : ∀ h, graph.inv h = h ↔ ∃ i, mark i = h

namespace MarkedGraph

attribute [instance] fintypeS fintypeH decEqS decEqH

variable {g : ℕ} {I : Type u}

theorem inv_mark (D : MarkedGraph g I) (i : I) : D.graph.inv (D.mark i) = D.mark i :=
  (D.inv_eq_iff _).2 ⟨i, rfl⟩

theorem not_isIn_mark (D : MarkedGraph g I) (C : Finset (Sym2 D.H)) (i : I) :
    ¬D.graph.IsIn C (D.mark i) := fun h => h.1 (D.inv_mark i)

/-- `E` is a specialisation of `D`: there is a generisation morphism `E → D` compatible with the
labels, that is, the stratum of `E` lies in the closure of that of `D`. -/
def Specialises (E D : MarkedGraph g I) : Prop :=
  ∃ f : Generisation E.graph D.graph, ∀ i, f.half ⟨E.mark i, E.not_isIn_mark _ i⟩ = D.mark i

/-- `D` and `D'` have a common specialisation: for one-edge graphs, the corresponding divisors at
infinity have a non-empty intersection. -/
def Meets (D D' : MarkedGraph g I) : Prop :=
  ∃ E : MarkedGraph g I, E.Specialises D ∧ E.Specialises D'

theorem Meets.symm {D D' : MarkedGraph g I} (h : D.Meets D') : D'.Meets D := by
  obtain ⟨E, h1, h2⟩ := h
  exact ⟨E, h2, h1⟩

/-- `D` and `D'` are isomorphic, compatibly with the labels. -/
def Isomorphic (D D' : MarkedGraph g I) : Prop :=
  ∃ φ : Iso D.graph D'.graph, ∀ i, φ.half (D.mark i) = D'.mark i

theorem specialises_refl (D : MarkedGraph g I) : D.Specialises D :=
  ⟨.ofIso ⟨.refl _, .refl _, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩, fun _ => rfl⟩

theorem Specialises.of_isomorphic {E D D' : MarkedGraph g I} (h : E.Specialises D)
    (hD : D.Isomorphic D') : E.Specialises D' := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨φ, hφ⟩ := hD
  exact ⟨{  contracted := f.contracted
            contracted_subset := f.contracted_subset
            vert := φ.vert ∘ f.vert
            vert_surjective := φ.vert.surjective.comp f.vert_surjective
            vert_eq_iff := fun α β => φ.vert.injective.eq_iff.trans (f.vert_eq_iff α β)
            half := f.half.trans φ.half
            origin_half := fun h => (φ.origin_half _).trans (congrArg φ.vert (f.origin_half h))
            inv_half := fun h => (φ.inv_half _).trans (congrArg φ.half (f.inv_half h))
            genus_vert := fun α => (φ.genus_vert _).trans (f.genus_vert α) },
    fun i => (congrArg φ.half (hf i)).trans (hφ i)⟩

theorem Isomorphic.meets {D D' : MarkedGraph g I} (h : D.Isomorphic D') : D.Meets D' :=
  ⟨D, D.specialises_refl, D.specialises_refl.of_isomorphic h⟩

/-- The contraction of a labelled MD-graph. -/
noncomputable def contract (E : MarkedGraph g I) (C : Finset (Sym2 E.H)) (hC : C ⊆ E.graph.edges) :
    MarkedGraph g I := by
  classical
  exact
  { S := (E.graph.keep C).Pi0
    H := {h // ¬E.graph.IsIn C h}
    graph := E.graph.contract C
    isMD := by
      convert E.isMD.contract C
    totalGenus_eq := by
      convert (E.graph.contract_totalGenus C hC).trans E.totalGenus_eq
    mark := fun i => ⟨E.mark i, E.not_isIn_mark _ i⟩
    mark_injective := fun i j h => E.mark_injective (congrArg Subtype.val h)
    inv_eq_iff := fun h => by
      rw [Subtype.ext_iff]
      refine (E.inv_eq_iff h).trans (exists_congr fun i => ?_)
      rw [Subtype.ext_iff] }

theorem specialises_contract (E : MarkedGraph g I) (C : Finset (Sym2 E.H))
    (hC : C ⊆ E.graph.edges) : E.Specialises (E.contract C hC) :=
  ⟨.ofContract E.graph C hC, fun _ => rfl⟩

theorem card_edges_contract (E : MarkedGraph g I) (C : Finset (Sym2 E.H))
    (hC : C ⊆ E.graph.edges) :
    (E.contract C hC).graph.edges.card + C.card = E.graph.edges.card := by
  change (E.graph.contract C).edges.card + C.card = _
  convert E.graph.contract_card_edges C hC

/-- A specialisation of `D` which replaces one unit of the genus of `α` by a loop. -/
def addLoop (D : MarkedGraph g I) (α : D.S) (hα : 1 ≤ D.graph.genus α) : MarkedGraph g I where
  S := D.S
  H := D.H ⊕ Bool
  graph := D.graph.addLoop α
  isMD := D.isMD.addLoop hα
  totalGenus_eq := (addLoopGenerisation α hα).totalGenus_eq.symm.trans D.totalGenus_eq
  mark := Sum.inl ∘ D.mark
  mark_injective := Sum.inl_injective.comp D.mark_injective
  inv_eq_iff := by
    rintro (h | b)
    · simpa [WeightedGraph.addLoop] using D.inv_eq_iff h
    · simp [WeightedGraph.addLoop]

theorem addLoop_specialises (D : MarkedGraph g I) (α : D.S) (hα : 1 ≤ D.graph.genus α) :
    (D.addLoop α hα).Specialises D := by
  refine ⟨addLoopGenerisation α hα, fun i => ?_⟩
  exact (Equiv.symm_apply_eq _).2 rfl

/-- A specialisation of `D` which separates from `α` a vertex of genus `0`, to which the half-edges
of `T` at `α` are attached. -/
def splitVertex (D : MarkedGraph g I) (α : D.S) (T : Finset D.H)
    (h : (D.graph.splitVertex α T).IsMD) : MarkedGraph g I where
  S := Option D.S
  H := D.H ⊕ Bool
  graph := D.graph.splitVertex α T
  isMD := h
  totalGenus_eq := (splitVertexGenerisation α T).totalGenus_eq.symm.trans D.totalGenus_eq
  mark := Sum.inl ∘ D.mark
  mark_injective := Sum.inl_injective.comp D.mark_injective
  inv_eq_iff := by
    rintro (h | b)
    · simpa [WeightedGraph.splitVertex] using D.inv_eq_iff h
    · simp [WeightedGraph.splitVertex]

theorem splitVertex_specialises (D : MarkedGraph g I) (α : D.S) (T : Finset D.H)
    (h : (D.graph.splitVertex α T).IsMD) : (D.splitVertex α T h).Specialises D := by
  refine ⟨splitVertexGenerisation α T, fun i => ?_⟩
  exact (Equiv.symm_apply_eq _).2 rfl

end MarkedGraph

/-- The combinatorial types of the divisors at infinity of `M̂_{g,I}` (p. 72, formula (90)): the
labelled MD-graphes with one edge. -/
def BoundaryDivisor (g : ℕ) (I : Type u) : Type (max 1 (u + 1)) :=
  {D : MarkedGraph g I // D.graph.edges.card = 1}

namespace BoundaryDivisor

variable {g : ℕ} {I : Type u}

/-- Two divisors which can be joined by a chain of divisors, two consecutive ones having a common
specialisation. -/
def Joined (D D' : BoundaryDivisor g I) : Prop :=
  Relation.ReflTransGen (fun D D' : BoundaryDivisor g I => D.val.Meets D'.val) D D'

theorem joined_of_meets {D D' : BoundaryDivisor g I} (h : D.val.Meets D'.val) : D.Joined D' :=
  Relation.ReflTransGen.single h

theorem Joined.trans {D D' D'' : BoundaryDivisor g I} (h : D.Joined D') (h' : D'.Joined D'') :
    D.Joined D'' :=
  Relation.ReflTransGen.trans h h'

theorem Joined.symm {D D' : BoundaryDivisor g I} (h : D.Joined D') : D'.Joined D := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact (joined_of_meets h.symm).trans ih

/-- A half of the edge. -/
theorem exists_half (D : BoundaryDivisor g I) : ∃ a, D.val.graph.inv a ≠ a ∧
    ∀ h, D.val.graph.inv h ≠ h → h = a ∨ h = D.val.graph.inv a := by
  obtain ⟨e, he⟩ := card_eq_one.1 D.property
  obtain ⟨a, ha, rfl⟩ := mem_image.1 (he ▸ mem_singleton_self e)
  refine ⟨a, D.val.graph.mem_arcs.1 ha, fun h hh => ?_⟩
  have := D.val.graph.mk_mem_edges hh
  rwa [he, mem_singleton, mk_eq_mk_iff] at this

/-- The half-edges of a divisor: the marked points and the two halves of the edge. -/
noncomputable def halfEquiv (D : BoundaryDivisor g I) (a : D.val.H) (ha : D.val.graph.inv a ≠ a)
    (ha' : ∀ h, D.val.graph.inv h ≠ h → h = a ∨ h = D.val.graph.inv a) : I ⊕ Bool ≃ D.val.H :=
  Equiv.ofBijective (Sum.elim D.val.mark fun b => if b then a else D.val.graph.inv a) (by
    have h1 : ∀ i, D.val.mark i ≠ a := fun i h => ha (h ▸ D.val.inv_mark i)
    have h2 : ∀ i, D.val.mark i ≠ D.val.graph.inv a := fun i h => ha (by
      have h3 := D.val.inv_mark i
      rw [h, WeightedGraph.inv_inv] at h3
      exact h3.symm)
    constructor
    · rintro (i | _ | _) (j | _ | _) h
      · exact congrArg _ (D.val.mark_injective h)
      · exact absurd h (h2 i)
      · exact absurd h (h1 i)
      · exact absurd h.symm (h2 j)
      · rfl
      · exact absurd h ha
      · exact absurd h.symm (h1 j)
      · exact absurd h.symm ha
      · rfl
    · intro h
      by_cases hh : D.val.graph.inv h = h
      · obtain ⟨i, rfl⟩ := (D.val.inv_eq_iff h).1 hh
        exact ⟨.inl i, rfl⟩
      · rcases ha' h hh with rfl | rfl
        · exact ⟨.inr true, rfl⟩
        · exact ⟨.inr false, rfl⟩)

/-- Two divisors are isomorphic, with their labels, as soon as there is a bijection of the vertices
compatible with the genera, the marked points and the ends of the edge. -/
theorem isomorphic_of_vert (D D' : BoundaryDivisor g I) (v : D.val.S ≃ D'.val.S)
    (hg : ∀ α, D'.val.graph.genus (v α) = D.val.graph.genus α)
    (hm : ∀ i, D'.val.graph.origin (D'.val.mark i) = v (D.val.graph.origin (D.val.mark i)))
    {a : D.val.H} (ha : D.val.graph.inv a ≠ a)
    (ha' : ∀ h, D.val.graph.inv h ≠ h → h = a ∨ h = D.val.graph.inv a)
    {b : D'.val.H} (hb : D'.val.graph.inv b ≠ b)
    (hb' : ∀ h, D'.val.graph.inv h ≠ h → h = b ∨ h = D'.val.graph.inv b)
    (h1 : D'.val.graph.origin b = v (D.val.graph.origin a))
    (h2 : D'.val.graph.origin (D'.val.graph.inv b) =
      v (D.val.graph.origin (D.val.graph.inv a))) : D.val.Isomorphic D'.val := by
  let e := D.halfEquiv a ha ha'
  let e' := D'.halfEquiv b hb hb'
  refine ⟨⟨v, e.symm.trans e', fun h => ?_, fun h => ?_, hg⟩, fun i => ?_⟩
  · obtain ⟨x, rfl⟩ := e.surjective h
    rw [Equiv.trans_apply, Equiv.symm_apply_apply]
    rcases x with i | _ | _
    · exact hm i
    · exact h2
    · exact h1
  · obtain ⟨x, rfl⟩ := e.surjective h
    rw [Equiv.trans_apply, Equiv.symm_apply_apply]
    have h3 : ∀ x, D.val.graph.inv (e x) = e (Sum.map id not x) := by
      rintro (i | _ | _)
      · exact D.val.inv_mark i
      · exact D.val.graph.inv_inv a
      · rfl
    have h4 : ∀ x, D'.val.graph.inv (e' x) = e' (Sum.map id not x) := by
      rintro (i | _ | _)
      · exact D'.val.inv_mark i
      · exact D'.val.graph.inv_inv b
      · rfl
    rw [h3, h4, Equiv.trans_apply, Equiv.symm_apply_apply]
  · exact congrArg e' (e.symm_apply_apply (.inl i))

/-- The number of vertices and the genera of a divisor. -/
theorem card_formula (D : BoundaryDivisor g I) :
    g + Fintype.card D.val.S = ∑ α, D.val.graph.genus α + 2 := by
  have h := D.val.isMD.connected.totalGenus_add_card
  rw [D.val.totalGenus_eq, D.property] at h
  exact h

/-! ### Specialising and contracting the old edge -/

/-- The contraction of the edge `{k, σ k}` of an MD-graph with two edges. -/
noncomputable def ofTwoEdges (E : MarkedGraph g I) (hE : E.graph.edges.card = 2) {k : E.H}
    (hk : E.graph.inv k ≠ k) : BoundaryDivisor g I :=
  ⟨E.contract {s(k, E.graph.inv k)} (singleton_subset_iff.2 (E.graph.mk_mem_edges hk)), by
    have h := E.card_edges_contract {s(k, E.graph.inv k)}
      (singleton_subset_iff.2 (E.graph.mk_mem_edges hk))
    rw [card_singleton, hE] at h
    exact Nat.succ.inj h⟩

theorem meets_ofTwoEdges {D : BoundaryDivisor g I} {E : MarkedGraph g I}
    (hE : E.graph.edges.card = 2) (hD : E.Specialises D.val) {k : E.H}
    (hk : E.graph.inv k ≠ k) : D.val.Meets (ofTwoEdges E hE hk).val :=
  ⟨E, hD, E.specialises_contract _ (singleton_subset_iff.2 (E.graph.mk_mem_edges hk))⟩

/-! ### Genus at least one -/

/-- The edge of `D` is a loop: case a) of (90), p. 72. -/
def HasLoop (D : BoundaryDivisor g I) : Prop :=
  ∃ a, D.val.graph.inv a ≠ a ∧ D.val.graph.origin a = D.val.graph.origin (D.val.graph.inv a)

theorem HasLoop.subsingleton {D : BoundaryDivisor g I} (hD : D.HasLoop) :
    Subsingleton D.val.S := by
  obtain ⟨a, ha, ha'⟩ := hD
  obtain ⟨b, -, hb⟩ := D.exists_half
  have h1 : D.val.graph.origin b = D.val.graph.origin (D.val.graph.inv b) := by
    rcases hb a ha with rfl | rfl
    · exact ha'
    · rw [WeightedGraph.inv_inv] at ha'
      exact ha'.symm
  refine ⟨fun α β => D.val.graph.eq_of_reachable (f := id) (fun h => ?_)
    (D.val.isMD.connected.preconnected α β)⟩
  by_cases hh : D.val.graph.inv h = h
  · rw [hh]
  · rcases hb h hh with rfl | rfl
    · exact h1
    · rw [WeightedGraph.inv_inv]
      exact h1.symm

/-- All the divisors whose edge is a loop are isomorphic. -/
theorem HasLoop.isomorphic {D D' : BoundaryDivisor g I} (hD : D.HasLoop) (hD' : D'.HasLoop) :
    D.val.Isomorphic D'.val := by
  have := hD.subsingleton
  have := hD'.subsingleton
  obtain ⟨α⟩ := D.val.isMD.connected.nonempty
  obtain ⟨β⟩ := D'.val.isMD.connected.nonempty
  have h1 := D.card_formula
  have h2 := D'.card_formula
  rw [Fintype.card_eq_one_iff.2 ⟨α, fun _ => Subsingleton.elim _ _⟩,
    Fintype.sum_subsingleton _ α] at h1
  rw [Fintype.card_eq_one_iff.2 ⟨β, fun _ => Subsingleton.elim _ _⟩,
    Fintype.sum_subsingleton _ β] at h2
  obtain ⟨a, ha, ha'⟩ := D.exists_half
  obtain ⟨b, hb, hb'⟩ := D'.exists_half
  refine isomorphic_of_vert D D' ⟨fun _ => β, fun _ => α, fun _ => Subsingleton.elim _ _,
    fun _ => Subsingleton.elim _ _⟩ (fun γ => ?_) (fun _ => Subsingleton.elim _ _) ha ha' hb hb'
    (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  obtain rfl := Subsingleton.elim γ α
  change D'.val.graph.genus β = _
  lia

/-- P. 73: in genus `≥ 1` a divisor meets one whose edge is a loop. The common specialisation is a
loop on one end of an edge, b') of (92). -/
theorem exists_hasLoop (hg : 1 ≤ g) (D : BoundaryDivisor g I) :
    ∃ D' : BoundaryDivisor g I, D.val.Meets D'.val ∧ D'.HasLoop := by
  by_cases hD : D.HasLoop
  · exact ⟨D, (hD.isomorphic hD).meets, hD⟩
  obtain ⟨a, ha, -⟩ := D.exists_half
  have h1 : 1 < Fintype.card D.val.S :=
    Fintype.one_lt_card_iff.2 ⟨_, _, fun h => hD ⟨a, ha, h⟩⟩
  obtain ⟨α, hα⟩ : ∃ α, 1 ≤ D.val.graph.genus α := by
    by_contra! h
    have h2 := D.card_formula
    rw [sum_eq_zero fun α _ => Nat.lt_one_iff.1 (h α)] at h2
    lia
  have hE : (D.val.addLoop α hα).graph.edges.card = 2 := by
    have h2 := (addLoopGenerisation α hα).card_edges_add
    have h3 : (addLoopGenerisation α hα).contracted.card = 1 := card_singleton _
    rw [D.property, h3] at h2
    exact h2.symm
  have hk : (D.val.addLoop α hα).graph.inv (.inl a) ≠ .inl a :=
    fun h => ha (Sum.inl_injective h)
  refine ⟨_, meets_ofTwoEdges hE (D.val.addLoop_specialises α hα) hk,
    ⟨⟨.inr true, fun h => ?_⟩, fun h => ?_, rfl⟩⟩
  · rcases (Generisation.isIn_singleton_iff _ hk).1 h with h | h
    · exact Sum.inr_ne_inl h
    · exact Sum.inr_ne_inl h
  · have h4 : (Sum.inr false : D.val.H ⊕ Bool) = .inr true := congrArg Subtype.val h
    simp at h4

/-! ### Genus zero -/

/-- The edge of `D` cuts the labels into `T` and its complement. -/
def Cuts (D : BoundaryDivisor g I) (T : Finset I) : Prop :=
  ∃ α, ∀ i, D.val.graph.origin (D.val.mark i) = α ↔ i ∈ T

/-- In genus `0`, `D` is a segment (case b) of (90), p. 72), with vertices of genus `0`, and one
can choose the half `a` of the edge which starts on the side of `T`. -/
theorem normalForm (D : BoundaryDivisor 0 I) : (∀ α, D.val.graph.genus α = 0) ∧
    ∀ a, D.val.graph.inv a ≠ a →
      D.val.graph.origin a ≠ D.val.graph.origin (D.val.graph.inv a) ∧
      ∀ β, β = D.val.graph.origin a ∨ β = D.val.graph.origin (D.val.graph.inv a) := by
  have h1 := D.card_formula
  have h2 := D.val.isMD.connected.card_le
  rw [D.property] at h2
  have h3 : ∑ α, D.val.graph.genus α = 0 := by lia
  refine ⟨fun α => (sum_eq_zero_iff.1 h3) α (mem_univ α), fun a ha => ?_⟩
  have h4 : D.val.graph.origin a ≠ D.val.graph.origin (D.val.graph.inv a) := fun h => by
    have := HasLoop.subsingleton (D := D) ⟨a, ha, h⟩
    have := Fintype.card_le_one_iff_subsingleton.2 this
    lia
  refine ⟨h4, fun β => ?_⟩
  by_contra! h
  have h5 := card_le_univ {D.val.graph.origin a, D.val.graph.origin (D.val.graph.inv a), β}
  rw [card_eq_three.2 ⟨_, _, _, h4, h.1.symm, h.2.symm, rfl⟩] at h5
  lia

theorem Cuts.exists_half {D : BoundaryDivisor 0 I} {T : Finset I} (hD : D.Cuts T) :
    ∃ a, D.val.graph.inv a ≠ a ∧ (∀ h, D.val.graph.inv h ≠ h → h = a ∨ h = D.val.graph.inv a) ∧
      ∀ i, D.val.graph.origin (D.val.mark i) = D.val.graph.origin a ↔ i ∈ T := by
  obtain ⟨α, hα⟩ := hD
  obtain ⟨a, ha, ha'⟩ := BoundaryDivisor.exists_half D
  rcases (D.normalForm.2 a ha).2 α with rfl | rfl
  · exact ⟨a, ha, ha', hα⟩
  · refine ⟨D.val.graph.inv a, fun h => ha (D.val.graph.inv_injective h), fun h hh => ?_, hα⟩
    rw [WeightedGraph.inv_inv]
    exact (ha' h hh).symm

/-- In genus `0` a divisor which cuts `T` cuts its complement. -/
theorem Cuts.compl [Fintype I] [DecidableEq I] {D : BoundaryDivisor 0 I} {T : Finset I}
    (hD : D.Cuts T) : D.Cuts Tᶜ := by
  obtain ⟨a, ha, -, hT⟩ := hD.exists_half
  obtain ⟨h1, h2⟩ := D.normalForm.2 a ha
  refine ⟨D.val.graph.origin (D.val.graph.inv a), fun i => ?_⟩
  rw [mem_compl, ← hT]
  refine ⟨fun h => ?_, fun h => (h2 _).resolve_left h⟩
  rw [h]
  exact h1.symm

/-- In genus `0` a divisor is determined up to isomorphism by the partition of the labels. -/
theorem Cuts.isomorphic {D D' : BoundaryDivisor 0 I} {T : Finset I} (hD : D.Cuts T)
    (hD' : D'.Cuts T) : D.val.Isomorphic D'.val := by
  obtain ⟨a, ha, ha', hT⟩ := hD.exists_half
  obtain ⟨b, hb, hb', hT'⟩ := hD'.exists_half
  have key : ∀ (K : BoundaryDivisor 0 I) (c) (hc : K.val.graph.inv c ≠ c), Function.Bijective
      fun x : Bool => if x then K.val.graph.origin c else
        K.val.graph.origin (K.val.graph.inv c) := by
    intro K c hc
    obtain ⟨h1, h2⟩ := K.normalForm.2 c hc
    constructor
    · rintro (_ | _) (_ | _) h
      · rfl
      · exact absurd h.symm h1
      · exact absurd h h1
      · rfl
    · intro β
      rcases h2 β with rfl | rfl
      · exact ⟨true, rfl⟩
      · exact ⟨false, rfl⟩
  let e := Equiv.ofBijective _ (key D a ha)
  let e' := Equiv.ofBijective _ (key D' b hb)
  have h3 : e.symm (D.val.graph.origin a) = true := e.symm_apply_eq.2 rfl
  have h4 : e.symm (D.val.graph.origin (D.val.graph.inv a)) = false := e.symm_apply_eq.2 rfl
  refine isomorphic_of_vert D D' (e.symm.trans e') (fun α => ?_) (fun i => ?_) ha ha' hb hb' ?_ ?_
  · rw [D.normalForm.1, D'.normalForm.1]
  · by_cases hi : i ∈ T
    · rw [(hT i).2 hi, (hT' i).2 hi, Equiv.trans_apply, h3]
      rfl
    · rw [((D.normalForm.2 a ha).2 _).resolve_left fun h => hi ((hT i).1 h),
        ((D'.normalForm.2 b hb).2 _).resolve_left fun h => hi ((hT' i).1 h),
        Equiv.trans_apply, h4]
      rfl
  · rw [Equiv.trans_apply, h3]
    rfl
  · rw [Equiv.trans_apply, h4]
    rfl

/-- If `T` and `T'` are disjoint, `T'` has at least two elements and there is a label outside of
both, a divisor which cuts `T` meets one which cuts `T'`: the common specialisation is a chain of
three vertices. -/
theorem Cuts.exists_meets {D : BoundaryDivisor 0 I} {T T' : Finset I} (hD : D.Cuts T)
    (hTT' : Disjoint T T') (h2 : 2 ≤ T'.card) {i₀ : I} (hi : i₀ ∉ T) (hi' : i₀ ∉ T') :
    ∃ D' : BoundaryDivisor 0 I, D.val.Meets D'.val ∧ D'.Cuts T' := by
  classical
  obtain ⟨a, ha, -, hT⟩ := hD.exists_half
  obtain ⟨hne, hall⟩ := D.normalForm.2 a ha
  have hout : ∀ i, i ∉ T → D.val.graph.origin (D.val.mark i) =
      D.val.graph.origin (D.val.graph.inv a) :=
    fun i hi => (hall _).resolve_left fun h => hi ((hT i).1 h)
  have hT'T : ∀ i ∈ T', i ∉ T := fun i h h' => disjoint_left.1 hTT' h' h
  let β := D.val.graph.origin (D.val.graph.inv a)
  let U : Finset D.val.H := T'.image D.val.mark
  have hinv : ∀ i, D.val.mark i ≠ D.val.graph.inv a := fun i h => ha (by
    have h3 := D.val.inv_mark i
    rw [h, WeightedGraph.inv_inv] at h3
    exact h3.symm)
  have hinvU : D.val.graph.inv a ∉ U := fun h => by
    obtain ⟨i, -, h3⟩ := mem_image.1 h
    exact hinv i h3
  have hmem : ∀ i, D.val.mark i ∈ U ↔ i ∈ T' := fun i => by
    refine ⟨fun h => ?_, fun h => mem_image_of_mem _ h⟩
    obtain ⟨j, hj, h3⟩ := mem_image.1 h
    rwa [← D.val.mark_injective h3]
  have hMD : (D.val.graph.splitVertex β U).IsMD := by
    refine D.val.isMD.splitVertex ?_ ?_
    · refine h2.trans (le_of_eq_of_le (card_image_of_injective T' D.val.mark_injective).symm
        (card_le_card fun h hh => ?_))
      refine mem_filter.2 ⟨mem_univ _, ?_, hh⟩
      obtain ⟨i, hi, rfl⟩ := mem_image.1 hh
      exact hout i (hT'T i hi)
    · refine le_add_left (le_of_eq_of_le (card_pair (hinv i₀)).symm (card_le_card fun h hh => ?_))
      rcases mem_insert.1 hh with rfl | hh
      · exact mem_filter.2 ⟨mem_univ _, hout i₀ hi, fun h => hi' ((hmem i₀).1 h)⟩
      · obtain rfl := mem_singleton.1 hh
        exact mem_filter.2 ⟨mem_univ _, rfl, hinvU⟩
  let E := D.val.splitVertex β U hMD
  have hE : E.graph.edges.card = 2 := by
    have h2 := (splitVertexGenerisation (G := D.val.graph) β U).card_edges_add
    have h3 : (splitVertexGenerisation (G := D.val.graph) β U).contracted.card = 1 :=
      card_singleton _
    rw [D.property, h3] at h2
    exact h2.symm
  have hk : E.graph.inv (.inl a) ≠ .inl a := fun h => ha (Sum.inl_injective h)
  refine ⟨_, meets_ofTwoEdges hE (D.val.splitVertex_specialises β U hMD) hk, ?_⟩
  let C : Finset (Sym2 E.H) := {s(.inl a, E.graph.inv (.inl a))}
  have hclass : ∀ x : E.S, (E.graph.keep C).toSimple.connectedComponentMk x =
      (E.graph.keep C).toSimple.connectedComponentMk none ↔ x = none := by
    refine fun x => ⟨fun h => ?_, fun h => h ▸ rfl⟩
    have h3 := (E.graph.keep C).eq_of_reachable (f := Option.isNone) (fun h => ?_)
      (SimpleGraph.ConnectedComponent.exact h)
    · exact Option.isNone_iff_eq_none.1 h3
    · by_cases h5 : E.graph.IsIn C h
      · have h6 : Option.isNone (E.graph.origin (.inl a)) = false := by
          have : ¬(D.val.graph.origin a = β ∧ a ∈ U) := fun h => hne h.1
          change Option.isNone (if D.val.graph.origin a = β ∧ a ∈ U then none else some _) = _
          rw [ite_eq_right this]
          rfl
        have h7 : Option.isNone (E.graph.origin (.inl (D.val.graph.inv a))) = false := by
          have : ¬(D.val.graph.origin (D.val.graph.inv a) = β ∧ D.val.graph.inv a ∈ U) :=
            fun h => hinvU h.2
          change Option.isNone (if D.val.graph.origin (D.val.graph.inv a) = β ∧
            D.val.graph.inv a ∈ U then none else some _) = _
          rw [ite_eq_right this]
          rfl
        rw [E.graph.keep_inv_of_isIn h5]
        rcases (Generisation.isIn_singleton_iff _ hk).1 h5 with rfl | rfl
        · exact h6.trans h7.symm
        · exact h7.trans (h6.symm.trans
            (congrArg (fun x => Option.isNone (E.graph.origin x)) (E.graph.inv_inv _).symm))
      · rw [E.graph.keep_inv_of_not_isIn h5]
  refine ⟨(E.graph.keep C).toSimple.connectedComponentMk none, fun i => ?_⟩
  refine (hclass (E.graph.origin (E.mark i))).trans ?_
  change (if D.val.graph.origin (D.val.mark i) = β ∧ D.val.mark i ∈ U then none else some _) =
    none ↔ _
  rw [ite_eq_left_iff, hmem]
  constructor
  · intro h
    by_contra h3
    exact absurd (h fun h => h3 h.2) (Option.some_ne_none _)
  · exact fun h h3 => absurd ⟨hout i (hT'T i h), h⟩ h3

/-- Divisors of genus `0` with the same total set of labels, of cardinal at least `5`: from any
divisor one can reach one which cuts a given pair. -/
theorem exists_joined_cuts [Fintype I] (hI : 5 ≤ Fintype.card I) (D : BoundaryDivisor 0 I)
    {Q : Finset I} (hQ : Q.card = 2) :
    ∃ D' : BoundaryDivisor 0 I, D.Joined D' ∧ D'.Cuts Q := by
  classical
  -- a label outside of a set with fewer than five elements
  have hout : ∀ T : Finset I, T.card < 5 → ∃ i, i ∉ T := fun T hT => by
    by_contra! h
    have := card_eq_iff_eq_univ T |>.2 (eq_univ_iff_forall.2 h)
    lia
  have hstep : ∀ (D : BoundaryDivisor 0 I) (P R : Finset I), D.Cuts P → Disjoint P R →
      P.card = 2 → R.card = 2 → ∃ D' : BoundaryDivisor 0 I, D.val.Meets D'.val ∧ D'.Cuts R := by
    intro D P R hD hPR hP hR
    obtain ⟨i, hi⟩ := hout (P ∪ R) (by rw [card_union_of_disjoint hPR]; lia)
    rw [mem_union, not_or] at hi
    exact hD.exists_meets hPR hR.ge hi.1 hi.2
  -- a divisor which cuts a pair
  obtain ⟨D₁, P, hD₁, hP, hD₁P⟩ : ∃ (D₁ : BoundaryDivisor 0 I) (P : Finset I),
      D.val.Meets D₁.val ∧ P.card = 2 ∧ D₁.Cuts P := by
    obtain ⟨T, hT, hT3⟩ : ∃ T, D.Cuts T ∧ 3 ≤ Tᶜ.card := by
      obtain ⟨a, -⟩ := D.exists_half
      have hT : D.Cuts (univ.filter fun i => D.val.graph.origin (D.val.mark i) =
          D.val.graph.origin a) := ⟨D.val.graph.origin a, fun i => by simp⟩
      generalize (univ.filter fun i => D.val.graph.origin (D.val.mark i) =
        D.val.graph.origin a) = T at hT
      have h1 := card_add_card_compl T
      by_cases h2 : 3 ≤ Tᶜ.card
      · exact ⟨T, hT, h2⟩
      · refine ⟨Tᶜ, hT.compl, ?_⟩
        rw [compl_compl]
        lia
    obtain ⟨P, hP, hP2⟩ := exists_subset_card_eq (n := 2) (s := Tᶜ) (by lia)
    obtain ⟨i, hi, hi'⟩ := exists_mem_notMem_of_card_lt_card (s := P) (t := Tᶜ) (by lia)
    obtain ⟨D₁, h1, h2⟩ := hT.exists_meets
      (disjoint_right.2 fun i h => mem_compl.1 (hP h)) hP2.ge (mem_compl.1 hi) hi'
    exact ⟨D₁, P, h1, hP2, h2⟩
  by_cases hPQ : Disjoint P Q
  · obtain ⟨D₂, h1, h2⟩ := hstep D₁ P Q hD₁P hPQ hP hQ
    exact ⟨D₂, (joined_of_meets hD₁).trans (joined_of_meets h1), h2⟩
  · have h1 : (P ∪ Q).card ≤ 3 := by
      have h2 := card_union_add_card_inter P Q
      have h3 : 0 < (P ∩ Q).card := card_pos.2 (not_disjoint_iff_nonempty_inter.1 hPQ)
      lia
    have h2 := card_add_card_compl (P ∪ Q)
    obtain ⟨R, hR, hR2⟩ := exists_subset_card_eq (n := 2) (s := (P ∪ Q)ᶜ) (by lia)
    have h3 : ∀ i ∈ R, i ∉ P ∧ i ∉ Q := fun i hi => by
      have := mem_compl.1 (hR hi)
      rwa [mem_union, not_or] at this
    obtain ⟨D₂, h4, h5⟩ := hstep D₁ P R hD₁P (disjoint_right.2 fun i hi => (h3 i hi).1) hP hR2
    obtain ⟨D₃, h6, h7⟩ := hstep D₂ R Q h5 (disjoint_left.2 fun i hi => (h3 i hi).2) hR2 hQ
    exact ⟨D₃, ((joined_of_meets hD₁).trans (joined_of_meets h4)).trans (joined_of_meets h6), h7⟩

/-! ### The theorem -/

/-- P. 71, combinatorial version, for a graph with one vertex: if `3 (g - 1) + card I ≥ 2`, any two
divisors at infinity of `M̂_{g,I}` can be joined by a chain of divisors, two consecutive ones having
a common specialisation. -/
@[montpellier "147, 71–74"]
theorem joined [Fintype I] (hdim : 2 ≤ 3 * ((g : ℤ) - 1) + Fintype.card I)
    (D D' : BoundaryDivisor g I) : D.Joined D' := by
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · have hI : 5 ≤ Fintype.card I := by lia
    obtain ⟨Q, -, hQ⟩ := exists_subset_card_eq (n := 2) (s := (univ : Finset I))
      (by rw [card_univ]; lia)
    obtain ⟨D₁, h1, h2⟩ := exists_joined_cuts hI D hQ
    obtain ⟨D₂, h3, h4⟩ := exists_joined_cuts hI D' hQ
    exact (h1.trans (joined_of_meets (h2.isomorphic h4).meets)).trans h3.symm
  · obtain ⟨D₁, h1, h2⟩ := exists_hasLoop hg D
    obtain ⟨D₂, h3, h4⟩ := exists_hasLoop hg D'
    exact ((joined_of_meets h1).trans (joined_of_meets (h2.isomorphic h4).meets)).trans
      (joined_of_meets h3.symm)

end BoundaryDivisor

/-! ### All the strata at infinity -/

/-- The combinatorial types of the strata at infinity of `M̂_{g,I}`: the labelled MD-graphes with at
least one edge. -/
def BoundaryStratum (g : ℕ) (I : Type u) : Type (max 1 (u + 1)) :=
  {E : MarkedGraph g I // 1 ≤ E.graph.edges.card}

namespace BoundaryStratum

variable {g : ℕ} {I : Type u}

/-- Two strata which can be joined by a chain in which, of two consecutive strata, one is in the
closure of the other. -/
def Joined (E E' : BoundaryStratum g I) : Prop :=
  Relation.EqvGen (fun E E' : BoundaryStratum g I => E.val.Specialises E'.val) E E'

/-- A specialisation has at least as many edges. -/
theorem _root_.Grothendieck.Folder147.MarkedGraph.Specialises.card_le {E D : MarkedGraph g I}
    (h : E.Specialises D) : D.graph.edges.card ≤ E.graph.edges.card := by
  obtain ⟨f, -⟩ := h
  have := f.card_edges_add
  lia

/-- Every stratum at infinity is in the closure of a divisor at infinity. -/
theorem exists_divisor (E : BoundaryStratum g I) :
    ∃ D : BoundaryDivisor g I, E.val.Specialises D.val := by
  obtain ⟨e, he⟩ := card_pos.1 E.property
  have h1 := E.val.card_edges_contract (E.val.graph.edges.erase e) (erase_subset _ _)
  have h2 := card_erase_add_one he
  exact ⟨⟨E.val.contract _ (erase_subset e _), by lia⟩,
    E.val.specialises_contract _ (erase_subset e _)⟩

/-- P. 71, combinatorial version, for a graph with one vertex: if `3 (g - 1) + card I ≥ 2`, the
ordered set of the strata at infinity of `M̂_{g,I}` is connected. -/
@[montpellier "147, 71–74"]
theorem joined [Fintype I] (hdim : 2 ≤ 3 * ((g : ℤ) - 1) + Fintype.card I)
    (E E' : BoundaryStratum g I) : E.Joined E' := by
  obtain ⟨D, hD⟩ := E.exists_divisor
  obtain ⟨D', hD'⟩ := E'.exists_divisor
  let j : BoundaryDivisor g I → BoundaryStratum g I := fun D => ⟨D.val, D.property.ge⟩
  have key : ∀ D₁ D₂ : BoundaryDivisor g I, D₁.Joined D₂ → (j D₁).Joined (j D₂) := by
    intro D₁ D₂ h
    induction h with
    | refl => exact .refl _
    | @tail D₂ D₃ _ h ih =>
      obtain ⟨F, h1, h2⟩ := h
      let F' : BoundaryStratum g I := ⟨F, D₂.property.ge.trans h1.card_le⟩
      have h3 : F'.Joined (j D₂) := .rel _ _ h1
      have h4 : F'.Joined (j D₃) := .rel _ _ h2
      exact (Relation.EqvGen.trans _ _ _ ih h3.symm).trans _ _ _ h4
  have h1 : E.Joined (j D) := .rel _ _ hD
  have h2 : E'.Joined (j D') := .rel _ _ hD'
  exact (h1.trans _ _ _ (key D D' (BoundaryDivisor.joined hdim D D'))).trans _ _ _ (h2.symm)

end BoundaryStratum

end Grothendieck.Folder147
