/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.Combinatorics.Folder147DimensionZero
import Grothendieck.Attr

/-!
# Folder 147, pages 45–51: contraction of edges and generisation morphisms

A set `C` of edges of a weighted graph `G` is contracted: the vertices of `G/C` are the components
of the graph formed by the edges of `C`, and the genus of such a vertex is the genus of the
component, in the sense of `Folder147StableGraphs` (sum of the genera and first Betti number).

* `component c`, `keep C`: the fibres of p. 47, with the half-edges of the other edges as marked
  points.
* `contract C`: the contraction. It keeps the components (`pi0Equiv`), connectedness
  (`contract_connected_iff`), the genus (`contract_totalGenus`), the marked points, and stability
  (`Stable.contract`, `IsMD.contract`); `G` is stable if and only if the fibres are
  (`stable_iff_component_stable`).
* `Generisation G' G`: the generisation morphisms (pp. 38–40). `Generisation.ofContract` and
  `Generisation.existsUnique_iso` are the existence and the uniqueness of the proposition of
  pp. 46–47; `Generisation.equivalent_iff` and `Generisation.exists_list` are the `2 ^ s₁`
  generisations of p. 48.
* `addLoop`, `splitVertex`: two specialisations which add one edge; with them,
  `IsMD.modularDim_eq_zero_iff_maximal` is the equivalence of a) and c) on p. 51.

What is ours: the definition of the fibres as components of `keep C` with an involution having more
fixed points, and the criterion `Generisation.ofOneEdge`. What the pages also have and is not done
here: the order between generisations (p. 48) and the factorisations of a morphism into morphisms
of « écart » 1 (p. 49).

## References

* A. Grothendieck, folder 147, pp. 38–51, transcriptions `transcripts/147/batch-02.fr.tex` and
  `batch-03.fr.tex` (the facsimile was not read).
-/

@[expose] public section

open Finset

namespace Grothendieck.Folder147

namespace WeightedGraph

universe u v

variable {S H : Type*} (G : WeightedGraph S H)

/-! ### Components -/

/-- A function which takes the same value at the two ends of each edge is constant on the
components. -/
theorem eq_of_reachable {T : Type*} {f : S → T} (hf : ∀ h, f (G.origin h) = f (G.origin (G.inv h)))
    {α β : S} (hαβ : G.toSimple.Reachable α β) : f α = f β := by
  obtain ⟨p⟩ := hαβ
  induction p with
  | nil => rfl
  | cons hadj _ ih =>
    obtain ⟨-, h, rfl, rfl⟩ := G.toSimple_adj.1 hadj
    exact (hf h).trans ih

theorem mk_origin_inv (h : H) : G.toSimple.connectedComponentMk (G.origin (G.inv h)) =
    G.toSimple.connectedComponentMk (G.origin h) :=
  SimpleGraph.ConnectedComponent.sound (G.reachable_origin_inv h).symm

/-- The component `c` of `G`, as a weighted graph. -/
def component (c : G.Pi0) : WeightedGraph {α // G.toSimple.connectedComponentMk α = c}
    {h // G.toSimple.connectedComponentMk (G.origin h) = c} where
  origin h := ⟨G.origin h, h.property⟩
  inv h := ⟨G.inv h, (G.mk_origin_inv h).trans h.property⟩
  inv_inv h := Subtype.ext (G.inv_inv h)
  genus α := G.genus α

/-- A component is connected. -/
theorem component_connected (c : G.Pi0) : (G.component c).Connected := by
  have key : ∀ α β (_ : G.toSimple.Walk α β) (hα : G.toSimple.connectedComponentMk α = c)
      (hβ : G.toSimple.connectedComponentMk β = c),
      (G.component c).toSimple.Reachable ⟨α, hα⟩ ⟨β, hβ⟩ := by
    intro α β p
    induction p with
    | nil => exact fun _ _ => .rfl
    | cons hadj _ ih =>
      intro hα hβ
      obtain ⟨-, h, rfl, rfl⟩ := G.toSimple_adj.1 hadj
      have h1 : (G.component c).toSimple.Reachable ⟨G.origin h, hα⟩
          ⟨G.origin (G.inv h), (G.mk_origin_inv h).trans hα⟩ :=
        (G.component c).reachable_origin_inv ⟨h, hα⟩
      exact h1.trans (ih _ hβ)
  obtain ⟨α, hα⟩ := c.exists_rep
  refine SimpleGraph.connected_iff_exists_forall_reachable _ |>.2 ⟨⟨α, hα⟩, ?_⟩
  rintro ⟨β, hβ⟩
  obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact (hα.trans hβ.symm)
  exact key α β p hα hβ

/-- The total weight of a vertex is the same in its component. -/
theorem component_valence [Fintype H] [DecidableEq S] (c : G.Pi0)
    [Fintype {h // G.toSimple.connectedComponentMk (G.origin h) = c}]
    [DecidableEq {α // G.toSimple.connectedComponentMk α = c}]
    (α : {α // G.toSimple.connectedComponentMk α = c}) :
    (G.component c).valence α = G.valence α := by
  refine card_bij (fun h _ => h.val) (fun h hh => ?_) (fun h _ k _ e => Subtype.ext e)
    fun h hh => ?_
  · simpa [component, Subtype.ext_iff] using hh
  · have h1 : G.origin h = α := by simpa using hh
    exact ⟨⟨h, h1 ▸ α.property⟩, by simp [component, Subtype.ext_iff, h1], rfl⟩

open scoped Classical in
/-- The genus of a component. -/
noncomputable def componentGenus [Fintype S] [Fintype H] (c : G.Pi0) : ℕ :=
  (G.component c).totalGenus

open scoped Classical in
/-- The Euler–Poincaré formula for a component, with half-edges instead of edges. -/
theorem componentGenus_formula [Fintype S] [Fintype H] [DecidableEq H] (c : G.Pi0) :
    2 * G.componentGenus c + 2 * (univ.filter fun α => G.toSimple.connectedComponentMk α = c).card =
    2 * (∑ α with G.toSimple.connectedComponentMk α = c, G.genus α) +
      (G.arcs.filter fun h => G.toSimple.connectedComponentMk (G.origin h) = c).card + 2 := by
  have h1 := (G.component_connected c).totalGenus_add_card
  have h2 := (G.component c).card_arcs
  have h3 : (G.component c).arcs.card =
      (G.arcs.filter fun h => G.toSimple.connectedComponentMk (G.origin h) = c).card := by
    refine card_bij (fun h _ => h.val) (fun h hh => ?_) (fun h _ k _ e => Subtype.ext e)
      fun h hh => ?_
    · rw [mem_arcs] at hh
      exact mem_filter.2 ⟨G.mem_arcs.2 fun e => hh (Subtype.ext e), h.property⟩
    · rw [mem_filter, mem_arcs] at hh
      exact ⟨⟨h, hh.2⟩, mem_arcs _ |>.2 fun e => hh.1 (congrArg Subtype.val e), rfl⟩
  have h4 : ∑ α, (G.component c).genus α =
      ∑ α with G.toSimple.connectedComponentMk α = c, G.genus α :=
    (sum_subtype (univ.filter fun α => G.toSimple.connectedComponentMk α = c) (by simp)
      G.genus).symm
  rw [Fintype.card_subtype, h4] at h1
  rw [componentGenus]
  lia

/-! ### Cutting edges -/

section Cut

variable (C : Finset (Sym2 H))

/-- The half-edge `h` belongs to an edge of the set `C`. -/
def IsIn (h : H) : Prop := G.inv h ≠ h ∧ s(h, G.inv h) ∈ C

@[simp] theorem isIn_inv {h : H} : G.IsIn C (G.inv h) ↔ G.IsIn C h := by
  rw [IsIn, IsIn, mk_inv, inv_inv, ne_comm]

instance [DecidableEq H] (h : H) : Decidable (G.IsIn C h) :=
  inferInstanceAs (Decidable (G.inv h ≠ h ∧ s(h, G.inv h) ∈ C))

variable [DecidableEq H]

/-- The graph `G` in which only the edges of `C` are kept, the two halves of every other edge being
turned into marked points. Its components are the graphs `G'(α)` of p. 47, with the marked points
`I'_α ⊔ B̃'_α`. -/
def keep : WeightedGraph S H where
  origin := G.origin
  inv h := if G.IsIn C h then G.inv h else h
  inv_inv h := by
    by_cases hh : G.IsIn C h <;> simp [hh]
  genus := G.genus

variable {C} in
theorem keep_inv_of_isIn {h : H} (hh : G.IsIn C h) : (G.keep C).inv h = G.inv h :=
  ite_eq_left hh

variable {C} in
theorem keep_inv_of_not_isIn {h : H} (hh : ¬G.IsIn C h) : (G.keep C).inv h = h :=
  ite_eq_right hh

theorem keep_inv_ne_iff {h : H} : (G.keep C).inv h ≠ h ↔ G.IsIn C h := by
  by_cases hh : G.IsIn C h
  · rw [G.keep_inv_of_isIn hh]
    exact iff_of_true hh.1 hh
  · rw [G.keep_inv_of_not_isIn hh]
    simp [hh]

/-- The vertices joined by edges of `C` are joined in `G`. -/
theorem reachable_of_keep {α β : S} (h : (G.keep C).toSimple.Reachable α β) :
    G.toSimple.Reachable α β := by
  refine SimpleGraph.ConnectedComponent.exact
    ((G.keep C).eq_of_reachable (f := G.toSimple.connectedComponentMk) (fun h => ?_) h)
  by_cases hh : G.IsIn C h
  · rw [G.keep_inv_of_isIn hh]
    exact (G.mk_origin_inv h).symm
  · rw [G.keep_inv_of_not_isIn hh]

variable [Fintype H]

/-- The edges which are kept are those of `C`. -/
theorem edges_keep (hC : C ⊆ G.edges) : (G.keep C).edges = C := by
  ext e
  constructor
  · intro he
    obtain ⟨h, hh, rfl⟩ := mem_image.1 he
    have h1 := (G.keep_inv_ne_iff C).1 (mem_arcs _ |>.1 hh)
    rw [G.keep_inv_of_isIn h1]
    exact h1.2
  · intro he
    obtain ⟨h, hh, rfl⟩ := mem_image.1 (hC he)
    have h1 : G.IsIn C h := ⟨G.mem_arcs.1 hh, he⟩
    have h2 := (G.keep C).mk_mem_edges ((G.keep_inv_ne_iff C).2 h1)
    rwa [G.keep_inv_of_isIn h1] at h2

/-- An edge of `C` has two halves. -/
theorem card_isIn (hC : C ⊆ G.edges) : (univ.filter fun h => G.IsIn C h).card = 2 * C.card := by
  conv_rhs => rw [← G.edges_keep C hC, ← card_arcs]
  congr 1
  ext h
  rw [mem_filter, mem_arcs, keep_inv_ne_iff]
  simp

/-- P. 47: `G` is stable if and only if the graphs `G(α)` obtained by keeping the edges of `C`
are. -/
@[montpellier "147, 45–47"]
theorem stable_iff_component_stable [DecidableEq S]
    [∀ c, Fintype {h // (G.keep C).toSimple.connectedComponentMk ((G.keep C).origin h) = c}]
    [∀ c, DecidableEq {α // (G.keep C).toSimple.connectedComponentMk α = c}] :
    G.Stable ↔ ∀ c, ((G.keep C).component c).Stable := by
  constructor
  · intro hG c α
    rw [component_valence]
    exact hG α
  · intro h α
    have := h _ ⟨α, rfl⟩
    rwa [component_valence] at this

end Cut

/-! ### The contraction -/

section Contract

variable [Fintype S] [Fintype H] [DecidableEq H] (C : Finset (Sym2 H))

/-- The contraction `G/C` of a set `C` of edges (pp. 41–47): the vertices are the components of the
graph in which only the edges of `C` are kept, the half-edges are those which are not in `C`, and
the genus of a vertex is the genus of the corresponding component. -/
noncomputable def contract : WeightedGraph (G.keep C).Pi0 {h // ¬G.IsIn C h} where
  origin h := (G.keep C).toSimple.connectedComponentMk (G.origin h)
  inv h := ⟨G.inv h, fun hh => h.property ((G.isIn_inv C).1 hh)⟩
  inv_inv h := Subtype.ext (G.inv_inv h)
  genus := (G.keep C).componentGenus

/-- Two vertices of `G` are joined in `G` if and only if their images are joined in `G/C`. -/
theorem contract_reachable_iff {α β : S} : (G.contract C).toSimple.Reachable
    ((G.keep C).toSimple.connectedComponentMk α) ((G.keep C).toSimple.connectedComponentMk β) ↔
    G.toSimple.Reachable α β := by
  constructor
  · intro h
    let f : (G.keep C).Pi0 → G.Pi0 := Quot.lift G.toSimple.connectedComponentMk
      fun α β hαβ => SimpleGraph.ConnectedComponent.sound (G.reachable_of_keep C hαβ)
    have h1 : f ((G.keep C).toSimple.connectedComponentMk α) =
        f ((G.keep C).toSimple.connectedComponentMk β) :=
      (G.contract C).eq_of_reachable (f := f) (fun h => (G.mk_origin_inv h).symm) h
    exact SimpleGraph.ConnectedComponent.exact h1
  · intro h
    refine SimpleGraph.ConnectedComponent.exact (G.eq_of_reachable
      (f := fun α => (G.contract C).toSimple.connectedComponentMk
        ((G.keep C).toSimple.connectedComponentMk α)) (fun h => ?_) h)
    by_cases hh : G.IsIn C h
    · have := (G.keep C).mk_origin_inv h
      rw [G.keep_inv_of_isIn hh] at this
      exact congrArg _ this.symm
    · exact ((G.contract C).mk_origin_inv ⟨h, hh⟩).symm

/-- P. 47: `π₀(G) → π₀(G/C)` is bijective. -/
@[montpellier "147, 47"]
noncomputable def pi0Equiv : G.Pi0 ≃ (G.contract C).Pi0 :=
  Equiv.ofBijective
    (Quot.lift (fun α => (G.contract C).toSimple.connectedComponentMk
        ((G.keep C).toSimple.connectedComponentMk α))
      fun _ _ h => SimpleGraph.ConnectedComponent.sound ((G.contract_reachable_iff C).2 h))
    (by
      constructor
      · rintro ⟨α⟩ ⟨β⟩ h
        exact SimpleGraph.ConnectedComponent.sound
          ((G.contract_reachable_iff C).1 (SimpleGraph.ConnectedComponent.exact h))
      · rintro ⟨⟨α⟩⟩
        exact ⟨G.toSimple.connectedComponentMk α, rfl⟩)

/-- P. 47: `G/C` is connected if and only if `G` is. -/
@[montpellier "147, 47"]
theorem contract_connected_iff : (G.contract C).Connected ↔ G.Connected := by
  constructor
  · intro h
    obtain ⟨⟨α⟩⟩ := h.nonempty
    exact SimpleGraph.connected_iff_exists_forall_reachable _ |>.2
      ⟨α, fun β => (G.contract_reachable_iff C).1 (h.preconnected _ _)⟩
  · intro h
    obtain ⟨α⟩ := h.nonempty
    refine SimpleGraph.connected_iff_exists_forall_reachable _ |>.2
      ⟨(G.keep C).toSimple.connectedComponentMk α, ?_⟩
    rintro ⟨β⟩
    exact (G.contract_reachable_iff C).2 (h.preconnected _ _)

/-- The contraction keeps the marked points. -/
theorem contract_nu : (G.contract C).nu = G.nu := by
  refine card_bij (fun h _ => h.val) (fun h hh => ?_) (fun h _ k _ e => Subtype.ext e)
    fun h hh => ?_
  · rw [mem_legs] at hh ⊢
    exact congrArg Subtype.val hh
  · rw [mem_legs] at hh
    exact ⟨⟨h, fun h1 => h1.1 hh⟩, mem_legs _ |>.2 (Subtype.ext hh), rfl⟩

/-- The contraction of `C` removes `card C` edges: this is the « écart » of p. 48. -/
@[montpellier "147, 48"]
theorem contract_card_edges (hC : C ⊆ G.edges) :
    (G.contract C).edges.card + C.card = G.edges.card := by
  have h1 := G.card_halfEdges
  have h2 := (G.contract C).card_halfEdges
  have h3 := G.card_isIn C hC
  have h4 := card_filter_add_card_filter_not (s := univ) fun h => G.IsIn C h
  rw [card_univ] at h4
  rw [contract_nu, Fintype.card_subtype] at h2
  lia

open scoped Classical in
/-- Pp. 45–47: the contraction preserves the genus. Connectedness is not needed. -/
@[montpellier "147, 47"]
theorem contract_totalGenus [DecidableEq S] (hC : C ⊆ G.edges) :
    (G.contract C).totalGenus = G.totalGenus := by
  have h1 := G.h1_add_card
  have h2 := (G.contract C).h1_add_card
  have h3 := G.contract_card_edges C hC
  have h4 := Fintype.card_congr (G.pi0Equiv C)
  have h5 := G.card_isIn C hC
  have h6 : ∑ c, (2 * (G.contract C).genus c + 2 * (univ.filter fun α =>
        (G.keep C).toSimple.connectedComponentMk α = c).card) =
      ∑ c, (2 * (∑ α with (G.keep C).toSimple.connectedComponentMk α = c, G.genus α) +
        ((G.keep C).arcs.filter fun h =>
          (G.keep C).toSimple.connectedComponentMk ((G.keep C).origin h) = c).card + 2) :=
    sum_congr rfl fun c _ => (G.keep C).componentGenus_formula c
  have h7 : ∑ c, ∑ α with (G.keep C).toSimple.connectedComponentMk α = c, G.genus α =
      ∑ α, G.genus α := by
    convert sum_fiberwise univ (G.keep C).toSimple.connectedComponentMk G.genus
  simp only [sum_add_distrib, ← mul_sum] at h6
  rw [← card_eq_sum_card_fiberwise (s := univ) (t := univ)
      (f := (G.keep C).toSimple.connectedComponentMk) fun _ _ => mem_univ _,
    ← card_eq_sum_card_fiberwise (s := (G.keep C).arcs) (t := univ)
      (f := fun h => (G.keep C).toSimple.connectedComponentMk ((G.keep C).origin h))
      fun _ _ => mem_univ _, h7, card_arcs,
    G.edges_keep C hC, sum_const, card_univ, card_univ, smul_eq_mul] at h6
  rw [totalGenus, totalGenus]
  lia

open scoped Classical in
/-- The total weight of a vertex of `G/C` is the number of marked points of its fibre. -/
theorem contract_valence (c : (G.keep C).Pi0) :
    (G.contract C).valence c = ((G.keep C).component c).nu := by
  symm
  refine card_bij (fun h hh => ⟨h.val, fun h1 => ?_⟩) (fun h hh => ?_) (fun h _ k _ e => ?_)
    fun h hh => ?_
  · exact (G.keep_inv_ne_iff C).2 h1 (congrArg Subtype.val (mem_legs _ |>.1 hh))
  · exact mem_filter.2 ⟨mem_univ _, h.property⟩
  · exact Subtype.ext (congrArg (fun x : {h // ¬G.IsIn C h} => x.val) e)
  · exact ⟨⟨h.val, (mem_filter.1 hh).2⟩,
      mem_legs _ |>.2 (Subtype.ext (G.keep_inv_of_not_isIn h.property)), rfl⟩

open scoped Classical in
/-- Pp. 45–47: a contraction of a stable graph is stable. -/
@[montpellier "147, 45–47"]
theorem Stable.contract [DecidableEq S] {G : WeightedGraph S H} (hG : G.Stable) :
    (G.contract C).Stable := by
  intro c
  have h1 : ((G.keep C).component c).IsMD :=
    ⟨(G.keep C).component_connected c, (G.stable_iff_component_stable C).1 hG c⟩
  have h2 : (G.contract C).genus c = ((G.keep C).component c).totalGenus := by
    change (G.keep C).componentGenus c = _
    unfold componentGenus
    congr
  rw [contract_valence, h2]
  exact h1.three_le

open scoped Classical in
/-- Pp. 46–47: a contraction of an MD-graph is an MD-graph. -/
@[montpellier "147, 46–47"]
theorem IsMD.contract [DecidableEq S] {G : WeightedGraph S H} (hG : G.IsMD) : (G.contract C).IsMD :=
  ⟨(G.contract_connected_iff C).2 hG.connected, hG.stable.contract C⟩

open scoped Classical in
/-- Contracting `δ` edges of a connected graph increases the modular dimension by `δ`. -/
theorem modularDim_contract [DecidableEq S] {G : WeightedGraph S H} (hG : G.Connected)
    (hC : C ⊆ G.edges) :
    (G.contract C).modularDim = G.modularDim + C.card := by
  have h := G.contract_card_edges C hC
  rw [modularDim_eq hG, modularDim_eq ((G.contract_connected_iff C).2 hG), ambientDim, ambientDim,
    G.contract_totalGenus C hC, G.contract_nu]
  lia

end Contract

/-! ### Generisation morphisms -/

/-- An isomorphism preserves the total weights. -/
theorem Iso.valence_eq {S' H' : Type*} [Fintype H] [Fintype H'] [DecidableEq S] [DecidableEq S']
    {G : WeightedGraph S H} {K : WeightedGraph S' H'} (φ : Iso G K) (α : S) :
    K.valence (φ.vert α) = G.valence α := by
  refine (card_equiv φ.half fun h => ?_).symm
  simp [φ.origin_half]

section Generisation

variable {S' H' : Type*} [Fintype S'] [Fintype H'] [DecidableEq H']

/-- A generisation morphism `G' → G` (pp. 38–40): a set of edges of `G'` is contracted; the vertices
of `G` are the components of what these edges form; the other half-edges, marked points included,
correspond bijectively to those of `G`, with their origins and reversals; the genus of a vertex of
`G` is the genus of the corresponding component. (The page also asks that the fibres be stable,
which holds when `G'` is, by `stable_iff_component_stable`.) -/
structure Generisation (G' : WeightedGraph S' H') (G : WeightedGraph S H) where
  /-- The set of contracted edges. -/
  contracted : Finset (Sym2 H')
  contracted_subset : contracted ⊆ G'.edges
  /-- The map on vertices. -/
  vert : S' → S
  vert_surjective : Function.Surjective vert
  vert_eq_iff : ∀ α β, vert α = vert β ↔ (G'.keep contracted).toSimple.Reachable α β
  /-- The bijection on the half-edges which are not contracted. -/
  half : {h // ¬G'.IsIn contracted h} ≃ H
  origin_half : ∀ h, G.origin (half h) = vert (G'.origin h)
  inv_half : ∀ h, G.inv (half h) = half ⟨G'.inv h, fun hh => h.property ((G'.isIn_inv _).1 hh)⟩
  genus_vert : ∀ α, G.genus (vert α) = (G'.keep contracted).componentGenus
    ((G'.keep contracted).toSimple.connectedComponentMk α)

namespace Generisation

variable {G' : WeightedGraph S' H'} {G : WeightedGraph S H}

/-- The generisation morphism `G' → G'/C` (p. 46, existence). -/
@[montpellier "147, 46–47"]
noncomputable def ofContract (G' : WeightedGraph S' H') (C : Finset (Sym2 H')) (hC : C ⊆ G'.edges) :
    Generisation G' (G'.contract C) where
  contracted := C
  contracted_subset := hC
  vert := (G'.keep C).toSimple.connectedComponentMk
  vert_surjective := Quot.mk_surjective
  vert_eq_iff _ _ := SimpleGraph.ConnectedComponent.eq
  half := Equiv.refl _
  origin_half _ := rfl
  inv_half _ := rfl
  genus_vert _ := rfl

variable (f : Generisation G' G)

/-- The bijection between the vertices of `G'/C` and those of `G`. -/
noncomputable def vertEquiv : (G'.keep f.contracted).Pi0 ≃ S :=
  Equiv.ofBijective (Quot.lift f.vert fun α β h => (f.vert_eq_iff α β).2 h) (by
    constructor
    · rintro ⟨α⟩ ⟨β⟩ h
      exact SimpleGraph.ConnectedComponent.sound ((f.vert_eq_iff α β).1 h)
    · intro β
      obtain ⟨α, rfl⟩ := f.vert_surjective β
      exact ⟨Quot.mk _ α, rfl⟩)

/-- The target of a generisation morphism is the contraction of the contracted edges. -/
noncomputable def iso : Iso (G'.contract f.contracted) G where
  vert := f.vertEquiv
  half := f.half
  origin_half := f.origin_half
  inv_half := f.inv_half
  genus_vert := by
    rintro ⟨α⟩
    exact f.genus_vert α

/-- P. 46: the generisation morphism which contracts a given set of edges is unique up to a unique
isomorphism. -/
@[montpellier "147, 46–47"]
theorem existsUnique_iso : ∃! φ : Iso (G'.contract f.contracted) G,
    (∀ α, φ.vert ((G'.keep f.contracted).toSimple.connectedComponentMk α) = f.vert α) ∧
    ∀ h, φ.half h = f.half h := by
  refine ⟨f.iso, ⟨fun _ => rfl, fun _ => rfl⟩, ?_⟩
  rintro φ ⟨h1, h2⟩
  refine Iso.ext (Equiv.ext ?_) (Equiv.ext h2)
  rintro ⟨α⟩
  exact h1 α

/-- Two generisation morphisms with the same source are isomorphic: there is an isomorphism of the
targets which commutes with them. -/
def Equivalent {S₁ H₁ S₂ H₂ : Type*} {G₁ : WeightedGraph S₁ H₁} {G₂ : WeightedGraph S₂ H₂}
    (f : Generisation G' G₁) (g : Generisation G' G₂) : Prop :=
  ∃ φ : Iso G₁ G₂, (∀ α, φ.vert (f.vert α) = g.vert α) ∧
    ∀ h : {h // ¬G'.IsIn f.contracted h}, ∃ h' : ¬G'.IsIn g.contracted h,
      φ.half (f.half h) = g.half ⟨h, h'⟩

omit [Fintype S'] in
theorem subset_of_isIn_imp {C D : Finset (Sym2 H')} (hC : C ⊆ G'.edges)
    (h : ∀ h, G'.IsIn C h → G'.IsIn D h) : C ⊆ D := by
  intro e he
  obtain ⟨k, hk, rfl⟩ := mem_image.1 (hC he)
  exact (h k ⟨G'.mem_arcs.1 hk, he⟩).2

/-- P. 48: a generisation of `G'` is given, up to isomorphism, by the set of contracted edges. -/
@[montpellier "147, 48"]
theorem equivalent_iff {S₁ H₁ S₂ H₂ : Type*} {G₁ : WeightedGraph S₁ H₁} {G₂ : WeightedGraph S₂ H₂}
    (f : Generisation G' G₁) (g : Generisation G' G₂) :
    f.Equivalent g ↔ f.contracted = g.contracted := by
  constructor
  · rintro ⟨φ, -, h2⟩
    apply Subset.antisymm
    · refine subset_of_isIn_imp f.contracted_subset fun h hh => ?_
      by_contra hg
      obtain ⟨k, hk⟩ := (f.half.trans φ.half).surjective (g.half ⟨h, hg⟩)
      obtain ⟨h3, h4⟩ := h2 k
      have h5 := g.half.injective (h4.symm.trans hk)
      have h6 : (k : H') = h := congrArg (fun x : {h // ¬G'.IsIn g.contracted h} => x.val) h5
      exact k.property (h6 ▸ hh)
    · refine subset_of_isIn_imp g.contracted_subset fun h hh => ?_
      by_contra hf
      exact (h2 ⟨h, hf⟩).choose hh
  · intro h
    rcases f with ⟨C, hC, fv, hf1, hf2, fh, hf3, hf4, hf5⟩
    rcases g with ⟨D, hD, gv, hg1, hg2, gh, hg3, hg4, hg5⟩
    obtain rfl : C = D := h
    let f : Generisation G' G₁ := ⟨C, hC, fv, hf1, hf2, fh, hf3, hf4, hf5⟩
    let g : Generisation G' G₂ := ⟨C, hC, gv, hg1, hg2, gh, hg3, hg4, hg5⟩
    have h1 : ∀ α, f.iso.vert.symm (fv α) = Quot.mk _ α := fun α =>
      f.iso.vert.symm_apply_eq.2 rfl
    refine ⟨⟨f.iso.vert.symm.trans g.iso.vert, fh.symm.trans gh, fun k => ?_, fun k => ?_,
      fun β => ?_⟩, fun α => ?_, fun k => ⟨k.property, ?_⟩⟩
    · obtain ⟨h, rfl⟩ := fh.surjective k
      simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
      rw [hg3, hf3, h1]
      rfl
    · obtain ⟨h, rfl⟩ := fh.surjective k
      simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
      rw [hg4, hf4, Equiv.symm_apply_apply]
    · obtain ⟨α, rfl⟩ := hf1 β
      rw [Equiv.trans_apply, h1, hf5]
      exact hg5 α
    · change g.iso.vert (f.iso.vert.symm (fv α)) = gv α
      rw [h1]
      rfl
    · simp only [Equiv.trans_apply]
      exact congrArg gh (fh.symm_apply_apply k)

/-- P. 48: `G'` has `2 ^ s₁` generisations up to isomorphism, where `s₁` is its number of edges:
there is a list of `2 ^ s₁` of them such that each generisation morphism with source `G'` is
isomorphic to exactly one of the list. -/
@[montpellier "147, 48"]
theorem exists_list (G' : WeightedGraph S' H') :
    ∃ C : Fin (2 ^ G'.edges.card) → {C // C ⊆ G'.edges},
      ∀ {S : Type*} {H : Type*} {G : WeightedGraph S H} (f : Generisation G' G),
        ∃! i, f.Equivalent (ofContract G' (C i) (C i).property) := by
  have hcard : Fintype.card {C // C ∈ G'.edges.powerset} = 2 ^ G'.edges.card := by
    rw [Fintype.card_coe, card_powerset]
  let u := Fintype.equivFinOfCardEq hcard
  refine ⟨fun i => ⟨u.symm i, mem_powerset.1 (u.symm i).property⟩, fun f => ?_⟩
  refine ⟨u ⟨f.contracted, mem_powerset.2 f.contracted_subset⟩, ?_, fun i hi => ?_⟩
  · refine (f.equivalent_iff _).2 ?_
    change f.contracted = u.symm (u _)
    rw [Equiv.symm_apply_apply]
  · have h1 : f.contracted = u.symm i := (f.equivalent_iff _).1 hi
    rw [← u.symm_apply_eq]
    exact Subtype.ext h1.symm

/-- The « écart » of a generisation morphism, the number of contracted edges, is the difference of
the numbers of edges (p. 48). -/
theorem card_edges_add [DecidableEq H] [Fintype H] :
    G.edges.card + f.contracted.card = G'.edges.card := by
  rw [← f.iso.card_edges_eq]
  exact G'.contract_card_edges _ f.contracted_subset

/-- If nothing is kept, the components are the vertices and their genera are those of `G'`. -/
theorem componentGenus_keep_of_forall (C : Finset (Sym2 H')) (h1 : ∀ k, ¬G'.IsIn C k) (α : S') :
    (G'.keep C).componentGenus ((G'.keep C).toSimple.connectedComponentMk α) = G'.genus α := by
  classical
  have h3 := (G'.keep C).componentGenus_formula ((G'.keep C).toSimple.connectedComponentMk α)
  have h4 : (univ.filter fun β => (G'.keep C).toSimple.connectedComponentMk β =
      (G'.keep C).toSimple.connectedComponentMk α) = {α} := by
    ext β
    rw [mem_filter, mem_singleton, SimpleGraph.ConnectedComponent.eq]
    refine ⟨fun h => ?_, fun h => h ▸ ⟨mem_univ _, .rfl⟩⟩
    exact (G'.keep C).eq_of_reachable (f := id)
      (fun k => by rw [G'.keep_inv_of_not_isIn (h1 k)]) h.2
  have h5 : (G'.keep C).arcs = ∅ :=
    filter_eq_empty_iff.2 fun k _ => not_not.2 (G'.keep_inv_of_not_isIn (h1 k))
  rw [h4, h5, filter_empty, card_empty, card_singleton, sum_singleton] at h3
  change _ = 2 * G'.genus α + _ + _ at h3
  lia

/-- P. 48: a generisation morphism of « écart » `0` is an isomorphism. -/
@[montpellier "147, 48"]
theorem exists_iso_of_contracted_eq_empty (h : f.contracted = ∅) :
    ∃ φ : Iso G' G, (∀ α, φ.vert α = f.vert α) ∧
      ∀ h : {h // ¬G'.IsIn f.contracted h}, φ.half h = f.half h := by
  have h1 : ∀ k, ¬G'.IsIn f.contracted k := fun k hk => by
    rw [h] at hk
    exact notMem_empty _ hk.2
  have h2 : Function.Injective f.vert := fun α β hαβ =>
    (G'.keep f.contracted).eq_of_reachable (f := id)
      (fun k => by rw [G'.keep_inv_of_not_isIn (h1 k)]) ((f.vert_eq_iff α β).1 hαβ)
  let v : S' ≃ S := Equiv.ofBijective f.vert ⟨h2, f.vert_surjective⟩
  refine ⟨⟨v, (Equiv.subtypeUnivEquiv h1).symm.trans f.half, fun k => f.origin_half _,
    fun k => f.inv_half _, fun α => ?_⟩, fun _ => rfl, fun _ => rfl⟩
  change G.genus (f.vert α) = G'.genus α
  rw [f.genus_vert, componentGenus_keep_of_forall _ h1]

/-- An isomorphism is a generisation morphism, which contracts nothing. -/
def ofIso (φ : Iso G' G) : Generisation G' G where
  contracted := ∅
  contracted_subset := empty_subset _
  vert := φ.vert
  vert_surjective := φ.vert.surjective
  vert_eq_iff α β := by
    refine φ.vert.injective.eq_iff.trans ⟨fun h => h ▸ .rfl, fun h => ?_⟩
    exact (G'.keep ∅).eq_of_reachable (f := id)
      (fun k => by rw [G'.keep_inv_of_not_isIn fun hk => notMem_empty _ hk.2]) h
  half := (Equiv.subtypeUnivEquiv fun _ hk => notMem_empty _ hk.2).trans φ.half
  origin_half h := φ.origin_half h
  inv_half h := φ.inv_half h
  genus_vert α := by
    rw [φ.genus_vert, componentGenus_keep_of_forall _ fun k hk => notMem_empty _ hk.2]

section Invariance

variable [Fintype S] [Fintype H] [DecidableEq S] [DecidableEq S']

include f

/-- Source and target of a generisation morphism have the same genus. -/
theorem totalGenus_eq : G.totalGenus = G'.totalGenus := by
  classical
  rw [← f.iso.totalGenus_eq, G'.contract_totalGenus _ f.contracted_subset]

omit [Fintype S] [DecidableEq S] [DecidableEq S'] in
/-- Source and target of a generisation morphism have the same number of marked points. -/
theorem nu_eq [DecidableEq H] : G.nu = G'.nu := by
  rw [← f.iso.nu_eq, G'.contract_nu]

omit [Fintype S] [Fintype H] [DecidableEq S] [DecidableEq S'] in
/-- The target of a generisation morphism is connected exactly when its source is. -/
theorem connected_iff : G.Connected ↔ G'.Connected := by
  rw [← G'.contract_connected_iff f.contracted]
  exact f.iso.toSimple.connected_iff.symm

omit [Fintype S] in
/-- The target of a generisation morphism is stable when its source is. -/
theorem stable (h : G'.Stable) : G.Stable := by
  classical
  intro α
  obtain ⟨β, rfl⟩ := f.iso.vert.surjective α
  rw [f.iso.genus_vert, f.iso.valence_eq]
  exact h.contract f.contracted β

omit [Fintype S] in
/-- The target of a generisation morphism of source an MD-graph is an MD-graph. -/
theorem isMD (h : G'.IsMD) : G.IsMD :=
  ⟨f.connected_iff.2 h.connected, f.stable h.stable⟩

/-- A generisation morphism of « écart » `δ` increases the modular dimension by `δ`. -/
theorem modularDim_eq_add (h : G'.Connected) :
    G.modularDim = G'.modularDim + f.contracted.card := by
  classical
  have h1 := f.card_edges_add
  rw [modularDim_eq h, modularDim_eq (f.connected_iff.2 h), ambientDim, ambientDim,
    f.totalGenus_eq, f.nu_eq]
  lia

end Invariance

/-! ### Contracting one edge -/

section OneEdge

variable (h₀ : H')

omit [Fintype S'] [Fintype H'] [DecidableEq H'] in
/-- The two half-edges of the edge `{h₀, σ h₀}`. -/
theorem isIn_singleton_iff (hh : G'.inv h₀ ≠ h₀) {h : H'} :
    G'.IsIn {s(h₀, G'.inv h₀)} h ↔ h = h₀ ∨ h = G'.inv h₀ := by
  rw [IsIn, mem_singleton, mk_eq_mk_iff]
  refine ⟨And.right, fun h1 => ⟨?_, h1⟩⟩
  rcases h1 with rfl | rfl
  · exact hh
  · rw [inv_inv]
    exact fun e => hh e.symm

omit [Fintype S'] [Fintype H'] in
/-- The components formed by one edge. -/
theorem vert_eq_iff_aux (hh : G'.inv h₀ ≠ h₀) (vert : S' → S)
    (hvert : ∀ α β, vert α = vert β ↔ α = β ∨
      (α = G'.origin h₀ ∧ β = G'.origin (G'.inv h₀)) ∨
      (α = G'.origin (G'.inv h₀) ∧ β = G'.origin h₀)) (α β : S') :
    vert α = vert β ↔ (G'.keep {s(h₀, G'.inv h₀)}).toSimple.Reachable α β := by
  constructor
  · intro h
    have h1 := (G'.keep {s(h₀, G'.inv h₀)}).reachable_origin_inv h₀
    rw [G'.keep_inv_of_isIn ((isIn_singleton_iff h₀ hh).2 (.inl rfl))] at h1
    rcases (hvert α β).1 h with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .rfl
    · exact h1
    · exact h1.symm
  · refine (G'.keep _).eq_of_reachable fun h => ?_
    by_cases h1 : G'.IsIn {s(h₀, G'.inv h₀)} h
    · rw [G'.keep_inv_of_isIn h1]
      refine (hvert _ _).2 (.inr ?_)
      rcases (isIn_singleton_iff h₀ hh).1 h1 with rfl | rfl
      · exact .inl ⟨rfl, rfl⟩
      · exact .inr ⟨rfl, congrArg G'.origin (G'.inv_inv h₀)⟩
    · rw [G'.keep_inv_of_not_isIn h1]

/-- The half-edges other than those of one edge. -/
noncomputable def oneEdgeHalf (hh : G'.inv h₀ ≠ h₀) (emb : H → H') (hinj : Function.Injective emb)
    (hrange : ∀ h, (∃ k, emb k = h) ↔ h ≠ h₀ ∧ h ≠ G'.inv h₀) :
    H ≃ {h // ¬G'.IsIn {s(h₀, G'.inv h₀)} h} :=
  Equiv.ofBijective
    (fun k => ⟨emb k, by
      rw [isIn_singleton_iff h₀ hh, not_or]
      exact (hrange (emb k)).1 ⟨k, rfl⟩⟩)
    ⟨fun k l h => hinj (congrArg Subtype.val h), fun h => by
      have h1 := h.property
      rw [isIn_singleton_iff h₀ hh, not_or] at h1
      obtain ⟨k, hk⟩ := (hrange h).2 h1
      exact ⟨k, Subtype.ext hk⟩⟩

/-- A criterion for the generisation morphisms which contract one edge `{h₀, σ h₀}`: the vertex map
identifies the two ends of the edge and nothing else, `emb` identifies the half-edges of `G` with
the other half-edges of `G'`, and the genus is right at each vertex, whose fibre is `F`. -/
noncomputable def ofOneEdge [DecidableEq S] (hh : G'.inv h₀ ≠ h₀) (vert : S' → S)
    (hsurj : Function.Surjective vert)
    (hvert : ∀ α β, vert α = vert β ↔ α = β ∨
      (α = G'.origin h₀ ∧ β = G'.origin (G'.inv h₀)) ∨
      (α = G'.origin (G'.inv h₀) ∧ β = G'.origin h₀))
    (emb : H → H') (hinj : Function.Injective emb)
    (hrange : ∀ h, (∃ k, emb k = h) ↔ h ≠ h₀ ∧ h ≠ G'.inv h₀)
    (horigin : ∀ k, vert (G'.origin (emb k)) = G.origin k)
    (hinv : ∀ k, G'.inv (emb k) = emb (G.inv k))
    (hgenus : ∀ β, ∃ F : Finset S', (∀ α, α ∈ F ↔ vert α = β) ∧ G.genus β + F.card =
      ∑ α ∈ F, G'.genus α + (if vert (G'.origin h₀) = β then 1 else 0) + 1) :
    Generisation G' G where
  contracted := {s(h₀, G'.inv h₀)}
  contracted_subset := singleton_subset_iff.2 (G'.mk_mem_edges hh)
  vert := vert
  vert_surjective := hsurj
  vert_eq_iff := vert_eq_iff_aux h₀ hh vert hvert
  half := (oneEdgeHalf h₀ hh emb hinj hrange).symm
  origin_half h := by
    obtain ⟨k, rfl⟩ := (oneEdgeHalf h₀ hh emb hinj hrange).surjective h
    rw [Equiv.symm_apply_apply]
    exact (horigin k).symm
  inv_half h := by
    obtain ⟨k, rfl⟩ := (oneEdgeHalf h₀ hh emb hinj hrange).surjective h
    rw [Equiv.symm_apply_apply, Equiv.eq_symm_apply]
    exact Subtype.ext (hinv k).symm
  genus_vert α := by
    classical
    have h1 := (G'.keep {s(h₀, G'.inv h₀)}).componentGenus_formula
      ((G'.keep {s(h₀, G'.inv h₀)}).toSimple.connectedComponentMk α)
    obtain ⟨F, hF, h2⟩ := hgenus (vert α)
    simp only [SimpleGraph.ConnectedComponent.eq, ← vert_eq_iff_aux h₀ hh vert hvert] at h1
    have hF' : (univ.filter fun β => vert β = vert α) = F := by
      ext β
      rw [mem_filter, hF]
      simp
    rw [hF'] at h1
    have h3 : ((G'.keep {s(h₀, G'.inv h₀)}).arcs.filter fun h =>
        vert ((G'.keep {s(h₀, G'.inv h₀)}).origin h) = vert α).card =
        2 * if vert (G'.origin h₀) = vert α then 1 else 0 := by
      have h4 : vert (G'.origin (G'.inv h₀)) = vert (G'.origin h₀) :=
        (hvert _ _).2 (.inr (.inr ⟨rfl, rfl⟩))
      have h5 : ((G'.keep {s(h₀, G'.inv h₀)}).arcs.filter fun h =>
          vert ((G'.keep {s(h₀, G'.inv h₀)}).origin h) = vert α) =
          if vert (G'.origin h₀) = vert α then {h₀, G'.inv h₀} else ∅ := by
        ext h
        rw [mem_filter, mem_arcs, keep_inv_ne_iff, isIn_singleton_iff h₀ hh]
        change _ ∧ vert (G'.origin h) = vert α ↔ _
        split_ifs with h6
        · rw [mem_insert, mem_singleton]
          refine ⟨And.left, fun h7 => ⟨h7, ?_⟩⟩
          rcases h7 with rfl | rfl
          · exact h6
          · exact h4.trans h6
        · refine iff_of_false ?_ (notMem_empty h)
          rintro ⟨rfl | rfl, h7⟩
          · exact h6 h7
          · exact h6 (h4.symm.trans h7)
      rw [h5]
      split_ifs
      · exact card_pair hh.symm
      · rfl
    rw [h3] at h1
    change _ = 2 * (∑ β ∈ F, G'.genus β) + _ + _ at h1
    lia

end OneEdge

end Generisation

end Generisation

/-! ### Two elementary specialisations, and maximal graphs -/

section Specialisation

variable [DecidableEq S] {G : WeightedGraph S H}

/-- The specialisation of `G` which replaces one unit of the genus of `α` by a loop at `α`. -/
def addLoop (G : WeightedGraph S H) (α : S) : WeightedGraph S (H ⊕ Bool) where
  origin := Sum.elim G.origin fun _ => α
  inv := Sum.map G.inv not
  inv_inv := by rintro (h | b) <;> simp
  genus β := if β = α then G.genus α - 1 else G.genus β

/-- The specialisation of `G` which separates from the vertex `α` a new vertex `none` of genus `0`,
joined to `α` by an edge, to which the half-edges of `T` at `α` are attached. -/
def splitVertex (G : WeightedGraph S H) (α : S) (T : Finset H) [DecidableEq H] :
    WeightedGraph (Option S) (H ⊕ Bool) where
  origin := Sum.elim (fun h => if G.origin h = α ∧ h ∈ T then none else some (G.origin h))
    fun b => if b then some α else none
  inv := Sum.map G.inv not
  inv_inv := by rintro (h | b) <;> simp
  genus β := β.elim 0 G.genus

variable [Fintype S] [Fintype H] [DecidableEq H]

/-- `addLoop` is a specialisation: contracting the loop gives `G` back. -/
noncomputable def addLoopGenerisation (α : S) (hα : 1 ≤ G.genus α) :
    Generisation (G.addLoop α) G :=
  Generisation.ofOneEdge (.inr true) (by simp [addLoop]) id Function.surjective_id
    (fun β γ => by simp only [addLoop, id, Sum.map_inr, Sum.elim_inr]; grind) Sum.inl
    Sum.inl_injective (by rintro (h | _ | _) <;> simp [addLoop])
    (fun _ => rfl) (fun _ => rfl) fun β => by
      refine ⟨{β}, fun _ => mem_singleton, ?_⟩
      rw [card_singleton, sum_singleton]
      by_cases h2 : β = α
      · subst h2
        simp only [addLoop, id, Sum.elim_inr, ite_true]
        lia
      · have h3 : ¬α = β := fun e => h2 e.symm
        simp [addLoop, h2, h3]

/-- `splitVertex` is a specialisation: contracting the new edge gives `G` back. -/
noncomputable def splitVertexGenerisation (α : S) (T : Finset H) :
    Generisation (G.splitVertex α T) G :=
  Generisation.ofOneEdge (.inr true) (by simp [splitVertex]) (fun β => β.getD α)
    (fun β => ⟨some β, rfl⟩)
    (by rintro (_ | β) (_ | γ) <;> simp [splitVertex, eq_comm]) Sum.inl
    Sum.inl_injective (by rintro (h | _ | _) <;> simp [splitVertex])
    (fun h => by
      by_cases h1 : G.origin h = α ∧ h ∈ T
      · simp [splitVertex, h1]
      · simp [splitVertex, h1]) (fun _ => rfl) fun β => by
      by_cases h2 : β = α
      · subst h2
        refine ⟨{none, some β}, by rintro (_ | γ) <;> simp, ?_⟩
        rw [card_pair (by simp), sum_pair (by simp)]
        simp [splitVertex]
      · have h3 : ¬α = β := fun e => h2 e.symm
        refine ⟨{some β}, by rintro (_ | γ) <;> simp [h3], ?_⟩
        rw [card_singleton, sum_singleton]
        simp [splitVertex, h3]

omit [Fintype S] [DecidableEq H] in
/-- The total weights of `addLoop`: the loop adds `2` at its vertex. -/
theorem addLoop_valence (α β : S) :
    (G.addLoop α).valence β = G.valence β + if β = α then 2 else 0 := by
  rw [valence, valence, card_filter, card_filter, Fintype.sum_sum_type]
  congr 1
  by_cases h : β = α
  · subst h
    simp [addLoop]
  · have h3 : ¬α = β := fun e => h e.symm
    simp [addLoop, h, h3]

omit [Fintype S] in
/-- The total weight of the new vertex of `splitVertex`. -/
theorem splitVertex_valence_none (α : S) (T : Finset H) : (G.splitVertex α T).valence none =
    (univ.filter fun h => G.origin h = α ∧ h ∈ T).card + 1 := by
  rw [valence, card_filter, card_filter, Fintype.sum_sum_type]
  congr 1
  · refine sum_congr rfl fun h _ => ?_
    by_cases h1 : G.origin h = α ∧ h ∈ T <;> simp [splitVertex, h1]

omit [Fintype S] in
/-- The total weights of the other vertices of `splitVertex`. -/
theorem splitVertex_valence_some (α β : S) (T : Finset H) :
    (G.splitVertex α T).valence (some β) =
      (univ.filter fun h => G.origin h = β ∧ ¬(G.origin h = α ∧ h ∈ T)).card +
        if β = α then 1 else 0 := by
  rw [valence, card_filter, card_filter, Fintype.sum_sum_type]
  congr 1
  · refine sum_congr rfl fun h _ => ?_
    by_cases h1 : G.origin h = α ∧ h ∈ T <;> simp [splitVertex, h1]
  · by_cases h : β = α
    · subst h
      simp [splitVertex]
    · have h3 : ¬α = β := fun e => h e.symm
      simp [splitVertex, h, h3]

omit [Fintype S] [DecidableEq H] in
/-- Replacing one unit of genus by a loop keeps an MD-graph an MD-graph. -/
theorem IsMD.addLoop [Finite S] (hG : G.IsMD) {α : S} (hα : 1 ≤ G.genus α) :
    (G.addLoop α).IsMD := by
  classical
  have := Fintype.ofFinite S
  refine ⟨(addLoopGenerisation α hα).connected_iff.1 hG.connected, fun β => ?_⟩
  have h1 := hG.stable β
  rw [addLoop_valence]
  change _ ≤ 2 * (if β = α then G.genus α - 1 else G.genus β) + _
  split_ifs with h2
  · subst h2
    lia
  · lia

omit [Fintype S] in
/-- Separating a vertex keeps an MD-graph an MD-graph, when enough half-edges go to the new vertex
and enough remain. -/
theorem IsMD.splitVertex [Finite S] (hG : G.IsMD) {α : S} {T : Finset H}
    (h1 : 2 ≤ (univ.filter fun h => G.origin h = α ∧ h ∈ T).card)
    (h2 : 2 ≤ 2 * G.genus α + (univ.filter fun h => G.origin h = α ∧ h ∉ T).card) :
    (G.splitVertex α T).IsMD := by
  have := Fintype.ofFinite S
  refine ⟨(splitVertexGenerisation α T).connected_iff.1 hG.connected, ?_⟩
  rintro (_ | β)
  · rw [splitVertex_valence_none]
    lia
  · rw [splitVertex_valence_some]
    change _ ≤ 2 * G.genus β + _
    by_cases h3 : β = α
    · subst h3
      have h4 : (univ.filter fun h => G.origin h = β ∧ ¬(G.origin h = β ∧ h ∈ T)) =
          univ.filter fun h => G.origin h = β ∧ h ∉ T := by
        ext h
        simp only [mem_filter, mem_univ, true_and, not_and]
        exact and_congr_right fun h5 => ⟨fun h6 => h6 h5, fun h6 _ => h6⟩
      rw [h4, ite_eq_left rfl]
      lia
    · have h4 : (univ.filter fun h => G.origin h = β ∧ ¬(G.origin h = α ∧ h ∈ T)) =
          univ.filter fun h => G.origin h = β := by
        ext h
        simp only [mem_filter, mem_univ, true_and, and_iff_left_iff_imp]
        rintro rfl ⟨h5, -⟩
        exact h3 h5
      rw [h4, ite_eq_right h3]
      exact hG.stable β

end Specialisation

/-- P. 51, a) and c): an MD-graph `G` has modular dimension `0` exactly when it is maximal: every
generisation morphism `G' → G` of MD-graphes contracts no edge, that is, by
`exists_iso_of_contracted_eq_empty`, is an isomorphism. -/
@[montpellier "147, 51"]
theorem IsMD.modularDim_eq_zero_iff_maximal {S : Type u} {H : Type v} [Fintype S] [Fintype H]
    [DecidableEq S] {G : WeightedGraph S H} (hG : G.IsMD) :
    G.modularDim = 0 ↔ ∀ (S' : Type u) (H' : Type v) [Fintype S'] [Fintype H'] [DecidableEq S']
      [DecidableEq H'] (G' : WeightedGraph S' H'), G'.IsMD →
        ∀ f : Generisation G' G, f.contracted = ∅ := by
  classical
  constructor
  · intro h S' H' _ _ _ _ G' hG' f
    have h1 := f.modularDim_eq_add hG'.connected
    have h2 := hG'.stable.modularDim_nonneg
    rw [← card_eq_zero]
    lia
  · intro h
    rw [hG.stable.modularDim_eq_zero_iff]
    intro α
    by_contra hα
    rcases Nat.eq_zero_or_pos (G.genus α) with h0 | h0
    · have h1 := hG.stable α
      have h2 : 4 ≤ G.valence α := by
        have : G.valence α ≠ 3 := fun e => hα ⟨h0, e⟩
        lia
      obtain ⟨T, hT, hT2⟩ := exists_subset_card_eq (n := 2) (s := univ.filter fun h =>
        G.origin h = α) (by rw [valence] at h2; lia)
      have h3 : (univ.filter fun h => G.origin h = α ∧ h ∈ T) = T := by
        ext h
        simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
        exact fun hh => (mem_filter.1 (hT hh)).2
      have h4 : (univ.filter fun h => G.origin h = α ∧ h ∉ T) =
          (univ.filter fun h => G.origin h = α) \ T := by
        ext h
        simp
      have h5 := h _ _ (G.splitVertex α T) (hG.splitVertex (by rw [h3, hT2])
        (by rw [h4, card_sdiff_of_subset hT, hT2]; rw [valence] at h2; lia))
        (splitVertexGenerisation α T)
      exact (singleton_nonempty _).ne_empty h5
    · exact (singleton_nonempty _).ne_empty
        (h _ _ (G.addLoop α) (hG.addLoop h0) (addLoopGenerisation α h0))

end WeightedGraph

end Grothendieck.Folder147
