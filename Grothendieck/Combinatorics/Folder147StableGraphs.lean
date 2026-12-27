/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
import Grothendieck.Attr

/-!
# Folder 147, pages 10–28: stable graphs, their type and their modular dimension

The first pages of folder 147 (« Structure à l'infini des `M_{g,ν}` ») attach to a standard curve
its « maquette »: a finite graph with loops and multiple edges, a finite set of marked points lying
over the vertices, and a genus for each vertex. A maquette which is connected and stable is an
« MD-graphe » (Mumford–Deligne). This file has the definitions and the two numerical statements of
pages 15 and 26–28.

## Main definitions

* `WeightedGraph S H`: the « graphe pondéré » of folder 146, p. 127, formula (1): the vertices `S`,
  the half-edges `H`, the origin `H → S`, an involution of `H`, the genus `S → ℕ`.
* `WeightedGraph.legs`, `edges`, `valence`: the fixed points of the involution (marked points), its
  orbits with two elements (edges), the number of half-edges at a vertex (« poids total », `ν̂_α`).
* `WeightedGraph.Connected`, `Stable`, `IsMD`: connected (and non-empty), stable
  (`2 g_α + ν̂_α ≥ 3` at every vertex), both.
* `WeightedGraph.h1`: the rank of `H₁(G, ℤ)`, defined as the kernel of the boundary map.
* `WeightedGraph.totalGenus`, `nu`: the type `(g, ν)`, with `g = ∑ g_α + h₁`.
* `WeightedGraph.modularDim`: `∑ (3 (g_α - 1) + ν̂_α)`, page 27, formula (30), in `ℤ`.

## Main results

* `h1_add_card`: the Euler–Poincaré formula of p. 12, `h₁ + s₀ = s₁ + h₀`.
* `modularDim_eq`: `∑ (3 (g_α - 1) + ν̂_α) = 3 (g - 1) + ν - s₁` for a connected graph (pp. 26–27).
* `modularDim_eq_ambientDim_iff`, `modularDim_eq_ambientDim_iff_unique`: the codimension `s₁` is
  zero exactly when there is no edge, and then there is one vertex (pp. 27–28).
* `IsMD.three_le`: the type of an MD-graph is anabelian, `2 g + ν ≥ 3` (p. 15).

## Choice of the definition

Folder 147 writes a graph as `(S, Ã, σ)` with a separate set `I → S` of marked points, and then
uses the sum `Î = Ã ⊔ I` everywhere. Folder 146, p. 127, takes this sum as the datum, with one
involution whose fixed points are the marked points. We take that form: it makes « turning an edge
into two marked points », on which the fibres of a contraction rest (p. 47), a change of the
involution alone. `WeightedGraph.ofLegs` passes from the first form to the second.

What exists elsewhere does not fit as it is. Mathlib's `SimpleGraph` has neither loops nor multiple
edges; its `Graph` has both, but an edge is a term of a type and not a pair of half-edges, so that a
loop has no automorphism exchanging its ends (on p. 54 the loop with one marked point has the group
`ℤ/2`). `Quiver` with an involution of the arrows can express loops with two directions, but its
arrows are families of types indexed by the ends, on which counting is awkward.
Tau Ceti's `SerreGraph` is exactly the graph `(S, Ã, σ)` without the marked points and the genera;
its reversal has no fixed point, so the marked points need a second type, and it bundles its
types. Tau Ceti also has the Euler–Poincaré formula for a Serre graph with a chosen orientation
(`SerreGraph.finrank_ker_incidenceBoundary_add_card`); to use it for a graph with marked points one
would have to restrict to the arcs, orient them, and import Tau Ceti, for a proof which is short.
Our chains are the odd functions on the half-edges, without orientation.

Here `S` and `H` are parameters, so that finite sums over them and `decide` on `Fin n` are direct.
Connectedness, which sees neither loops, nor multiplicities, nor marked points, is Mathlib's, for
the simple graph `WeightedGraph.toSimple` of adjacent vertices.

## References

* A. Grothendieck, folder 147, pp. 10–15, 26–28, and folder 146, pp. 127–128; transcriptions
  `transcripts/147/batch-01.fr.tex`, `batch-02.fr.tex` and `transcripts/146/batch-07.fr.tex` (the
  pages were read there and not on the facsimile).
-/

@[expose] public section

open Finset

namespace Grothendieck.Folder147

/-- A weighted graph (« graphe pondéré », folder 146, p. 127, (1)): the half-edges `H` with their
origin in the set `S` of vertices, an involution of `H`, and a genus for each vertex. The fixed
points of the involution are the marked points, or free edges; its other orbits are the edges.
Finiteness of `S` and `H`, which the page asks, is assumed where it is used. -/
@[ext]
structure WeightedGraph (S H : Type*) where
  /-- The origin of a half-edge. -/
  origin : H → S
  /-- The reversal, which fixes the marked points. -/
  inv : H → H
  /-- The reversal is an involution. -/
  inv_inv : ∀ h, inv (inv h) = h
  /-- The genus of a vertex. -/
  genus : S → ℕ

namespace WeightedGraph

variable {S H : Type*} (G : WeightedGraph S H)

attribute [simp] inv_inv

/-- The reversal is injective. -/
theorem inv_injective : Function.Injective G.inv :=
  Function.LeftInverse.injective (g := G.inv) G.inv_inv

@[simp] theorem inv_inj {h k : H} : G.inv h = G.inv k ↔ h = k := G.inv_injective.eq_iff

/-- The weighted graph attached to the « maquette » of folder 147, p. 10: a graph `(S, A, σ)`, a
set `I` over its vertices, a genus. The half-edges are `A ⊕ I`. -/
def ofLegs {A I : Type*} (o : A → S) (σ : A → A) (hσ : ∀ a, σ (σ a) = a) (p : I → S) (g : S → ℕ) :
    WeightedGraph S (A ⊕ I) where
  origin := Sum.elim o p
  inv := Sum.map σ id
  inv_inv := by rintro (a | i) <;> simp [hσ]
  genus := g

/-! ### Connectedness -/

/-- The simple graph of adjacent vertices: it forgets the loops, the multiplicities, the marked
points and the genera, and has the connected components of `G`. -/
def toSimple : SimpleGraph S :=
  SimpleGraph.fromRel fun α β => ∃ h, G.origin h = α ∧ G.origin (G.inv h) = β

theorem toSimple_adj {α β : S} :
    G.toSimple.Adj α β ↔ α ≠ β ∧ ∃ h, G.origin h = α ∧ G.origin (G.inv h) = β := by
  simp only [toSimple, SimpleGraph.fromRel_adj, and_congr_right_iff]
  refine fun _ => ⟨?_, Or.inl⟩
  rintro (h | ⟨h, rfl, rfl⟩)
  · exact h
  · exact ⟨G.inv h, rfl, by simp⟩

/-- The two ends of an edge are in the same connected component. -/
theorem reachable_origin_inv (h : H) :
    G.toSimple.Reachable (G.origin h) (G.origin (G.inv h)) := by
  by_cases e : G.origin h = G.origin (G.inv h)
  · rw [← e]
  · exact SimpleGraph.Adj.reachable (G.toSimple_adj.2 ⟨e, h, rfl, rfl⟩)

/-- The set `π₀(G)` of connected components. -/
abbrev Pi0 : Type _ := G.toSimple.ConnectedComponent

/-- `G` is connected, and not empty (p. 14, « connexe non vide »). -/
def Connected : Prop := G.toSimple.Connected

/-! ### Marked points, edges, valence -/

theorem mk_inv (h : H) : s(G.inv h, G.inv (G.inv h)) = s(h, G.inv h) := by
  rw [inv_inv, Sym2.eq_swap]

theorem mk_eq_mk_iff {h k : H} : s(h, G.inv h) = s(k, G.inv k) ↔ h = k ∨ h = G.inv k := by
  rw [Sym2.eq_iff]
  constructor
  · rintro (⟨e, -⟩ | ⟨e, -⟩)
    · exact Or.inl e
    · exact Or.inr e
  · rintro (rfl | rfl)
    · simp
    · simp

/-- The half chosen by `Quot.out` in the edge of `h` is `h` or its reverse. -/
theorem out_fst (h : H) : (Quot.out s(h, G.inv h)).1 = h ∨
    (Quot.out s(h, G.inv h)).1 = G.inv h := by
  have := Sym2.out_fst_mem s(h, G.inv h)
  simpa [Sym2.mem_iff] using this

section Finite

variable [Fintype H] [DecidableEq H]

/-- The marked points: the half-edges which are their own reverse. -/
def legs : Finset H := univ.filter fun h => G.inv h = h

/-- The half-edges which belong to an edge (« arcs », the set `Ã` of folder 147). -/
def arcs : Finset H := univ.filter fun h => G.inv h ≠ h

/-- The edges: the pairs `{h, σ h}` with `σ h ≠ h`. -/
def edges : Finset (Sym2 H) := G.arcs.image fun h => s(h, G.inv h)

/-- The number `ν` of marked points (« poids marqué »). -/
def nu : ℕ := G.legs.card

/-- The total weight `ν̂_α` of a vertex: the number of half-edges at `α`, marked points included
(p. 13, formula (17)). -/
def valence [DecidableEq S] (α : S) : ℕ := (univ.filter fun h => G.origin h = α).card

@[simp] theorem mem_legs {h : H} : h ∈ G.legs ↔ G.inv h = h := by simp [legs]

@[simp] theorem mem_arcs {h : H} : h ∈ G.arcs ↔ G.inv h ≠ h := by simp [arcs]

theorem mk_mem_edges {h : H} (hh : G.inv h ≠ h) : s(h, G.inv h) ∈ G.edges :=
  mem_image_of_mem _ (G.mem_arcs.2 hh)

/-- Each edge has two half-edges: `card Ã = 2 s₁` (p. 27). -/
theorem card_arcs : G.arcs.card = 2 * G.edges.card := by
  rw [edges, card_eq_sum_card_image (fun h => s(h, G.inv h)) G.arcs, mul_comm, ← smul_eq_mul,
    ← sum_const]
  refine sum_congr rfl fun e he => ?_
  obtain ⟨h, hh, rfl⟩ := mem_image.1 he
  have : (G.arcs.filter fun k => s(k, G.inv k) = s(h, G.inv h)) = {h, G.inv h} := by
    ext k
    simp only [mem_filter, mem_arcs, mem_insert, mem_singleton, mk_eq_mk_iff]
    refine ⟨fun hk => hk.2, fun hk => ⟨?_, hk⟩⟩
    rw [mem_arcs] at hh
    rcases hk with rfl | rfl
    · exact hh
    · rw [inv_inv]
      exact fun e => hh e.symm
  rw [this, card_pair fun e => G.mem_arcs.1 hh e.symm]

/-- The half-edges are the marked points and the two halves of each edge. -/
theorem card_halfEdges : Fintype.card H = G.nu + 2 * G.edges.card := by
  rw [← card_arcs, nu, legs, arcs, ← card_univ]
  exact (card_filter_add_card_filter_not _).symm

/-- The sum of the total weights is `ν + 2 s₁` (p. 26, last line of (27)). -/
theorem sum_valence [Fintype S] [DecidableEq S] :
    ∑ α, G.valence α = G.nu + 2 * G.edges.card := by
  rw [← card_halfEdges, ← card_univ]
  exact (card_eq_sum_card_fiberwise fun h _ => mem_univ (G.origin h)).symm

end Finite

/-! ### The first homology group and the Euler–Poincaré formula -/

/-- The `1`-chains of the graph: the functions `c` on the half-edges with `c (σ h) = - c h`. A
marked point is its own reverse and contributes `0`. -/
def chains : Submodule ℤ (H → ℤ) where
  carrier := {c | ∀ h, c (G.inv h) = -c h}
  add_mem' {c d} hc hd h := by simp only [Pi.add_apply, hc h, hd h]; ring
  zero_mem' h := by simp
  smul_mem' a c hc h := by simp [hc h]

theorem mem_chains {c : H → ℤ} : c ∈ G.chains ↔ ∀ h, c (G.inv h) = -c h := Iff.rfl

theorem chains_eq_zero {c : H → ℤ} (hc : c ∈ G.chains) {h : H} (hh : G.inv h = h) : c h = 0 := by
  have := hc h
  rw [hh] at this
  lia

section Chains

variable [DecidableEq H]

/-- The chain `h - σ h`. -/
def arcChain (h : H) : G.chains :=
  ⟨Pi.single h 1 - Pi.single (G.inv h) 1, fun k => by
    have e1 : (G.inv k = h) = (k = G.inv h) := by
      rw [← G.inv_inj, inv_inv]
    simp only [Pi.sub_apply, Pi.single_apply, inv_inj, e1]
    ring⟩

variable [Fintype H]

/-- The values of a `1`-chain on a chosen half of each edge. -/
noncomputable def chainsToEdges : G.chains →ₗ[ℤ] G.edges → ℤ where
  toFun c e := (c : H → ℤ) (Quot.out (e : Sym2 H)).1
  map_add' c d := by ext e; simp
  map_smul' a c := by ext e; simp

/-- The group of `1`-chains is free on the edges. -/
theorem chainsToEdges_bijective : Function.Bijective G.chainsToEdges := by
  constructor
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc
    ext h
    by_cases hh : G.inv h = h
    · simp [G.chains_eq_zero c.property hh]
    have h0 : (c : H → ℤ) (Quot.out s(h, G.inv h)).1 = 0 :=
      congrFun hc ⟨_, G.mk_mem_edges hh⟩
    rcases G.out_fst h with e | e
    · simpa [e] using h0
    · rw [e, c.property h] at h0
      simpa using h0
  · intro a
    refine ⟨∑ e, a e • G.arcChain (Quot.out (e : Sym2 H)).1, ?_⟩
    ext e
    have hrep : ∀ e : G.edges, ∃ h, G.inv h ≠ h ∧ (Quot.out (e : Sym2 H)).1 = h ∧
        (e : Sym2 H) = s(h, G.inv h) := by
      rintro ⟨e, he⟩
      obtain ⟨h, hh, rfl⟩ := mem_image.mp he
      rw [mem_arcs] at hh
      rcases G.out_fst h with e1 | e1
      · exact ⟨h, hh, e1, rfl⟩
      · exact ⟨G.inv h, by rw [inv_inv]; exact fun e => hh e.symm, e1, (G.mk_inv h).symm⟩
    obtain ⟨h, hh, e1, e2⟩ := hrep e
    simp only [chainsToEdges, LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_sum,
      Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [sum_eq_single e]
    · have hh' : h ≠ G.inv h := fun e => hh e.symm
      simp [arcChain, e1, hh']
    · intro d _ hd
      obtain ⟨k, hk, e3, e4⟩ := hrep d
      have hne : ¬(h = k ∨ h = G.inv k) := fun hc =>
        hd (Subtype.ext (by rw [e2, e4]; exact ((G.mk_eq_mk_iff).2 hc).symm))
      rw [not_or] at hne
      simp [arcChain, e1, e3, hne.1, hne.2]
    · simp

/-- The rank of the group of `1`-chains is the number of edges. -/
theorem finrank_chains : Module.finrank ℤ G.chains = G.edges.card := by
  rw [(LinearEquiv.ofBijective _ G.chainsToEdges_bijective).finrank_eq, Module.finrank_pi,
    Fintype.card_coe]

end Chains

section Augmentation

variable [Fintype S]

/-- The augmentation `ℤ^S → ℤ^{π₀(G)}`, sum over each component. -/
noncomputable def augmentation : (S → ℤ) →ₗ[ℤ] G.Pi0 → ℤ := by
  classical
  exact
  { toFun := fun f c => ∑ α with G.toSimple.connectedComponentMk α = c, f α
    map_add' := fun f g => by ext c; simp [sum_add_distrib]
    map_smul' := fun a f => by ext c; simp [mul_sum] }

open Classical in
theorem augmentation_apply (f : S → ℤ) (c : G.Pi0) :
    G.augmentation f c = ∑ α with G.toSimple.connectedComponentMk α = c, f α := by
  rw [augmentation]
  rfl

theorem augmentation_surjective : Function.Surjective G.augmentation := by
  classical
  intro g
  refine ⟨∑ c, g c • Pi.single c.out 1, ?_⟩
  ext c
  rw [map_sum, Finset.sum_apply]
  simp only [Pi.smul_apply, augmentation_apply, Pi.single_apply, smul_eq_mul]
  rw [sum_eq_single c]
  · have hc : G.toSimple.connectedComponentMk c.out = c := Quot.out_eq c
    simp [sum_ite_eq', hc]
  · intro d _ hd
    have hc : G.toSimple.connectedComponentMk d.out = d := Quot.out_eq d
    simp [sum_ite_eq', hc, hd]
  · simp

end Augmentation

section Homology

variable [Fintype H] [DecidableEq S]

/-- The boundary map from `1`-chains to `0`-chains: at a vertex, the sum over the half-edges which
start there. -/
def boundary : G.chains →ₗ[ℤ] S → ℤ where
  toFun c α := ∑ h with G.origin h = α, (c : H → ℤ) h
  map_add' c d := by ext α; simp [sum_add_distrib]
  map_smul' a c := by ext α; simp [mul_sum]

theorem boundary_apply (c : G.chains) (α : S) :
    G.boundary c α = ∑ h with G.origin h = α, (c : H → ℤ) h := rfl

/-- The first Betti number `h₁ = rg_ℤ H₁(G, ℤ)` (p. 12, formula (15)), where `H₁(G, ℤ)` is the group
of `1`-cycles. -/
noncomputable def h1 : ℕ := Module.finrank ℤ (LinearMap.ker G.boundary)

/-- The boundary of `h - σ h` is the difference of the ends of `h`. -/
theorem boundary_arcChain [DecidableEq H] (h : H) : G.boundary (G.arcChain h) =
    Pi.single (G.origin h) 1 - Pi.single (G.origin (G.inv h)) 1 := by
  ext α
  simp [boundary_apply, arcChain, Pi.single_apply, sum_ite_eq', eq_comm]

/-- Two vertices of the same component differ by a boundary. -/
theorem single_sub_single_mem_range {α β : S} (hαβ : G.toSimple.Reachable α β) :
    (Pi.single α 1 - Pi.single β 1 : S → ℤ) ∈ LinearMap.range G.boundary := by
  classical
  obtain ⟨p⟩ := hαβ
  induction p with
  | nil => simp
  | cons hadj _ ih =>
    obtain ⟨-, h, rfl, rfl⟩ := G.toSimple_adj.1 hadj
    have := add_mem (LinearMap.mem_range_self G.boundary (G.arcChain h)) ih
    rwa [boundary_arcChain, sub_add_sub_cancel] at this

variable [Fintype S]

/-- `H₀(G, ℤ) = ℤ^{π₀(G)}`: the boundaries are the `0`-chains of sum zero on each component. -/
theorem range_boundary : LinearMap.range G.boundary = LinearMap.ker G.augmentation := by
  classical
  apply le_antisymm
  · rintro _ ⟨c, rfl⟩
    rw [LinearMap.mem_ker]
    ext C
    rw [augmentation_apply, Pi.zero_apply]
    simp only [boundary_apply]
    have e1 : ∑ α with G.toSimple.connectedComponentMk α = C,
        ∑ h with G.origin h = α, (c : H → ℤ) h =
        ∑ h with G.toSimple.connectedComponentMk (G.origin h) = C, (c : H → ℤ) h := by
      rw [sum_comm' (t' := univ.filter fun h => G.toSimple.connectedComponentMk (G.origin h) = C)
        (s' := fun h => {G.origin h})]
      · simp
      · intro α h
        simp only [mem_filter, mem_univ, true_and, mem_singleton]
        constructor
        · rintro ⟨h1, rfl⟩
          exact ⟨rfl, h1⟩
        · rintro ⟨rfl, h1⟩
          exact ⟨h1, rfl⟩
    rw [e1]
    refine sum_involution (fun h _ => G.inv h) (fun h _ => ?_) (fun h _ h0 e => ?_) (fun h hh => ?_)
      (fun h _ => G.inv_inv h)
    · rw [c.property h, add_neg_cancel]
    · exact h0 (G.chains_eq_zero c.property e)
    · simp only [mem_filter, mem_univ, true_and] at hh ⊢
      rw [← hh]
      exact SimpleGraph.ConnectedComponent.sound (G.reachable_origin_inv h).symm
  · intro f hf
    have h0 : f = ∑ α, f α • (Pi.single α 1 -
        Pi.single (G.toSimple.connectedComponentMk α).out 1 : S → ℤ) := by
      ext β
      have h1 : ∑ α, f α * (if β = (G.toSimple.connectedComponentMk α).out then 1 else 0) = 0 := by
        by_cases hβ : β = (G.toSimple.connectedComponentMk β).out
        · have h2 := congrFun (LinearMap.mem_ker.1 hf) (G.toSimple.connectedComponentMk β)
          rw [augmentation_apply, sum_filter] at h2
          refine Eq.trans (sum_congr rfl fun α _ => ?_) h2
          by_cases h3 : G.toSimple.connectedComponentMk α = G.toSimple.connectedComponentMk β
          · simp [h3, ← hβ]
          · have h4 : β ≠ (G.toSimple.connectedComponentMk α).out := fun e =>
              h3 (by rw [e]; exact (Quot.out_eq _).symm)
            simp [h3, h4]
        · refine sum_eq_zero fun α _ => ?_
          have h4 : β ≠ (G.toSimple.connectedComponentMk α).out := fun e =>
            hβ (by
              have : G.toSimple.connectedComponentMk β = G.toSimple.connectedComponentMk α := by
                conv_lhs => rw [e]
                exact Quot.out_eq _
              rw [this]; exact e)
          simp [h4]
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, Pi.single_apply, smul_eq_mul,
        mul_sub, sum_sub_distrib, h1, sub_zero]
      simp
    rw [h0]
    refine Submodule.sum_mem _ fun α _ => Submodule.smul_mem _ _ ?_
    exact G.single_sub_single_mem_range
      (SimpleGraph.ConnectedComponent.exact (Quot.out_eq _).symm)

/-- The Euler–Poincaré formula of the graph (p. 12): `s₀ - s₁ = h₀ - h₁`. -/
@[montpellier "147, 12"]
theorem h1_add_card [DecidableEq H] [Fintype G.Pi0] :
    G.h1 + Fintype.card S = G.edges.card + Fintype.card G.Pi0 := by
  have e1 := G.boundary.finrank_range_add_finrank_ker
  have e2 := G.augmentation.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.2 G.augmentation_surjective, finrank_top, Module.finrank_pi,
    Module.finrank_pi, ← G.range_boundary] at e2
  rw [finrank_chains] at e1
  change _ + G.h1 = _ at e1
  lia

end Homology

/-! ### Type, stability, modular dimension -/

section Numerical

variable [Fintype H] [DecidableEq S]

/-- The genus of `G`: `g = ∑ g_α + h₁` (p. 12, corollary, formula (14)). With the number `ν` of
marked points it is the type of `G`. -/
noncomputable def totalGenus [Fintype S] : ℕ := ∑ α, G.genus α + G.h1

/-- The stability condition of Mumford–Deligne (p. 13, b); folder 146, p. 127, (4)): at every vertex
`2 g_α + ν̂_α ≥ 3`. -/
def Stable : Prop := ∀ α, 3 ≤ 2 * G.genus α + G.valence α

instance [Fintype S] : Decidable G.Stable :=
  inferInstanceAs (Decidable (∀ α, 3 ≤ 2 * G.genus α + G.valence α))

/-- An « MD-graphe » (p. 14): a weighted graph which is connected, not empty, and stable. -/
structure IsMD : Prop where
  /-- `G` is connected and not empty. -/
  connected : G.Connected
  /-- `G` is stable. -/
  stable : G.Stable

/-- The modular dimension `μ(G) = ∑ (3 (g_α - 1) + ν̂_α)` (p. 27, formula (30)). It is the dimension
of the product of the `M_{g_α, ν̂_α}` over the vertices of a stable graph; here it is a number. -/
def modularDim [Fintype S] : ℤ := ∑ α, (3 * ((G.genus α : ℤ) - 1) + G.valence α)

/-- The ambient modular dimension `3 (g - 1) + ν` (p. 27, (28), and p. 52, (63)). -/
noncomputable def ambientDim [Fintype S] [DecidableEq H] : ℤ := 3 * ((G.totalGenus : ℤ) - 1) + G.nu

/-- Stability, spelled out (p. 14, 1°) and 2°)): only the vertices of genus `0` and `1` have a
condition, `ν̂_α ≥ 3` and `ν̂_α ≥ 1`. -/
@[montpellier "147, 13–14"]
theorem stable_iff : G.Stable ↔ ∀ α, (G.genus α = 1 → 1 ≤ G.valence α) ∧
    (G.genus α = 0 → 3 ≤ G.valence α) := by
  refine forall_congr' fun α => ?_
  constructor
  · intro h
    constructor <;> intro e <;> lia
  · rintro ⟨h1, h0⟩
    rcases Nat.lt_or_ge (G.genus α) 2 with h | h
    · interval_cases hg : G.genus α
      · simpa using h0 rfl
      · have := h1 rfl
        lia
    · lia

/-- In a connected graph a vertex of total weight `0` is the only vertex. -/
theorem Connected.eq_of_valence_eq_zero {G : WeightedGraph S H} (hG : G.Connected) {α : S}
    (hα : G.valence α = 0) (β : S) : β = α := by
  by_contra hne
  obtain ⟨p⟩ := hG.preconnected α β
  cases p with
  | nil => exact hne rfl
  | cons hadj _ =>
    obtain ⟨-, h, hh, -⟩ := G.toSimple_adj.1 hadj
    rw [valence, card_eq_zero] at hα
    exact absurd (mem_filter.2 ⟨mem_univ h, hh⟩) (by rw [hα]; exact notMem_empty h)

/-- The « NB » of p. 14: a maquette is an MD-graph exactly when it is connected, is not a single
vertex of genus `1` and total weight `0`, and its vertices of genus `0` have total weight at least
`3`. -/
@[montpellier "147, 14"]
theorem isMD_iff : G.IsMD ↔ G.Connected ∧
    (¬∃ α, (∀ β, β = α) ∧ G.genus α = 1 ∧ G.valence α = 0) ∧
    ∀ α, G.genus α = 0 → 3 ≤ G.valence α := by
  constructor
  · rintro ⟨hc, hs⟩
    rw [stable_iff] at hs
    refine ⟨hc, ?_, fun α => (hs α).2⟩
    rintro ⟨α, -, h1, h0⟩
    have := (hs α).1 h1
    lia
  · rintro ⟨hc, h1, h0⟩
    refine ⟨hc, G.stable_iff.2 fun α => ⟨fun hg => ?_, h0 α⟩⟩
    by_contra hv
    have hv : G.valence α = 0 := by lia
    exact h1 ⟨α, hc.eq_of_valence_eq_zero hv, hg, hv⟩

variable [Fintype S]

/-- The genus of a connected graph through the numbers of vertices and edges (p. 11, formula
(14)): `g + s₀ = ∑ g_α + s₁ + 1`. -/
@[montpellier "147, 11–12"]
theorem Connected.totalGenus_add_card {G : WeightedGraph S H} [DecidableEq H] (hG : G.Connected) :
    G.totalGenus + Fintype.card S = ∑ α, G.genus α + G.edges.card + 1 := by
  have := G.h1_add_card
  have h1 : Fintype.card G.Pi0 = 1 := by
    have := hG.preconnected.subsingleton_connectedComponent
    exact Fintype.card_eq_one_iff_nonempty_unique.2
      ⟨uniqueOfSubsingleton (G.toSimple.connectedComponentMk hG.nonempty.some)⟩
  rw [h1] at this
  rw [totalGenus]
  lia

/-- The first three lines of formula (27), without connectedness:
`∑ (3 (g_α - 1) + ν̂_α) = 3 ∑ g_α - 3 s₀ + ν + 2 s₁`. -/
@[montpellier "147, 26–27"]
theorem modularDim_eq_sum [DecidableEq H] : G.modularDim =
    3 * ∑ α, (G.genus α : ℤ) - 3 * Fintype.card S + G.nu + 2 * G.edges.card := by
  have h : (∑ α, (G.valence α : ℤ)) = G.nu + 2 * G.edges.card := mod_cast G.sum_valence
  simp only [modularDim, sum_add_distrib, h, ← mul_sum, sum_sub_distrib, sum_const, card_univ,
    nsmul_eq_mul, mul_one]
  ring

/-- The dimension formula of pp. 26–27, (28) and (30), and of folder 146, p. 128, (10): for a
connected graph of type `(g, ν)` with `s₁` edges,
`∑ (3 (g_α - 1) + ν̂_α) = (3 (g - 1) + ν) - s₁`. Stability is not used. (In (10) of folder 146,
`d(G) + c(G) = δ(G)`, `δ` is the « dimension modulaire ambiante » `3g − 3 + ν` of (9); `d(G)`, the
modular dimension of the graph, is not defined there.) -/
@[montpellier "147, 26–27", montpellier "146, 128"]
theorem modularDim_eq {G : WeightedGraph S H} [DecidableEq H] (hG : G.Connected) :
    G.modularDim = G.ambientDim - G.edges.card := by
  have h := hG.totalGenus_add_card
  have h' : (G.totalGenus : ℤ) + Fintype.card S =
      ∑ α, (G.genus α : ℤ) + G.edges.card + 1 := mod_cast h
  rw [modularDim_eq_sum, ambientDim]
  linear_combination -3 * h'

/-- The modular codimension `s₁` is `0` exactly when `G` has no edge (p. 27). -/
theorem modularDim_eq_ambientDim_iff {G : WeightedGraph S H} [DecidableEq H] (hG : G.Connected) :
    G.modularDim = G.ambientDim ↔ G.edges = ∅ := by
  rw [modularDim_eq hG, sub_eq_self, Nat.cast_eq_zero, card_eq_zero]

omit [DecidableEq S] in
/-- A connected graph has at most one vertex more than edges. -/
theorem Connected.card_le {G : WeightedGraph S H} [DecidableEq H] (hG : G.Connected) :
    Fintype.card S ≤ G.edges.card + 1 := by
  classical
  have := hG.totalGenus_add_card
  rw [totalGenus] at this
  lia

/-- The modular codimension of a connected graph is zero exactly when the graph is a single vertex
without edge (pp. 27–28). -/
@[montpellier "147, 27–28"]
theorem modularDim_eq_ambientDim_iff_unique {G : WeightedGraph S H} [DecidableEq H]
    (hG : G.Connected) :
    G.modularDim = G.ambientDim ↔ Fintype.card S = 1 ∧ ∀ h, G.inv h = h := by
  rw [modularDim_eq_ambientDim_iff hG, edges, image_eq_empty]
  constructor
  · intro h
    have h1 := hG.card_le
    rw [edges, h, image_empty, card_empty] at h1
    have h2 : 0 < Fintype.card S := Fintype.card_pos_iff.2 hG.nonempty
    refine ⟨by lia, fun k => ?_⟩
    by_contra hk
    exact notMem_empty k (h ▸ G.mem_arcs.2 hk)
  · rintro ⟨-, h⟩
    exact filter_eq_empty_iff.2 fun k _ => not_not.2 (h k)

/-- For a connected graph, `2 g - 2 + ν = ∑ (2 g_α - 2 + ν̂_α)`: the Euler characteristics of the
open curves add up. The page does not write it. -/
theorem two_mul_totalGenus_sub_two_add_nu {G : WeightedGraph S H} [DecidableEq H]
    (hG : G.Connected) : 2 * (G.totalGenus : ℤ) - 2 + G.nu =
      ∑ α, (2 * (G.genus α : ℤ) - 2 + G.valence α) := by
  have h := hG.totalGenus_add_card
  have h' : (G.totalGenus : ℤ) + Fintype.card S =
      ∑ α, (G.genus α : ℤ) + G.edges.card + 1 := mod_cast h
  have hv : (∑ α, (G.valence α : ℤ)) = G.nu + 2 * G.edges.card := mod_cast G.sum_valence
  simp only [sum_add_distrib, hv, ← mul_sum, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
  linear_combination 2 * h'

/-- An MD-graph has at most `2 g - 2 + ν` vertices. -/
theorem IsMD.card_le {G : WeightedGraph S H} [DecidableEq H] (hG : G.IsMD) :
    (Fintype.card S : ℤ) ≤ 2 * (G.totalGenus : ℤ) - 2 + G.nu := by
  rw [two_mul_totalGenus_sub_two_add_nu hG.connected, ← card_univ, card_eq_sum_ones,
    Nat.cast_sum]
  refine sum_le_sum fun α _ => ?_
  have := hG.stable α
  lia

/-- Proposition, p. 15: the type of an MD-graph is anabelian, `2 g + ν ≥ 3`. The page excludes the
type `(1, 0)` by looking at the ends of a tree and at a circle; the proof here adds up the
stability conditions. -/
@[montpellier "147, 15"]
theorem IsMD.three_le {G : WeightedGraph S H} [DecidableEq H] (hG : G.IsMD) :
    3 ≤ 2 * G.totalGenus + G.nu := by
  have h1 := hG.card_le
  have h2 : 0 < Fintype.card S := Fintype.card_pos_iff.2 hG.connected.nonempty
  lia

end Numerical

end WeightedGraph

end Grothendieck.Folder147
