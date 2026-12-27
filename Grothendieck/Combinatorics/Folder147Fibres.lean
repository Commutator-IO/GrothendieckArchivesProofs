/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.Combinatorics.Folder147Contraction
import Grothendieck.Attr

/-!
# Folder 147, pages 31–33, 37–40, 48, 52: the fibres of a generisation

* `fibre`: the graph `G'(α)` over a vertex `α`, for a map on the vertices which contracts all the
  edges.
* `GraphMor`: a generalised morphism of graphs (p. 37), given by the map on the vertices, the arcs
  which are contracted and the map on the others. `GraphMor.IsGenerisation` is the definition of
  p. 39, conditions a) to d); `GraphMor.Criterion` is the list (48) of p. 40, which replaces the
  bijection of the marked points by an equality of numbers and does not ask for the stability of
  the fibres.
  `GraphMor.isGenerisation_iff_criterion`: they are equivalent, `G'` being stable (p. 40, NB);
  `GraphMor.isGenerisation_iff_exists`: they are the morphisms which come from the structure
  `Generisation` of `Folder147Contraction`.
* `substitute`: the graph (40) of p. 32, where each vertex `α` of `G` is replaced by a graph `G(α)`
  whose marked points are the half-edges at `α`; `substituteGenerisation` is the morphism to `G`,
  whose fibres are the `G(α)` (`substituteFibre`), and `IsMD.substitute` says that `G'` is an
  MD-graph of the same type as `G`.
* `Generisation.exists_card_contracted_iff`: the « écart » takes all the values from `0` to `s₁`
  (p. 48). `Stable.ambientDim_eq_of_modularDim_eq_zero`: formula (63) of p. 52.

On p. 33, 5°), the condition at a vertex `β` of genus `0` of `G(α)` counts the elements of `I_α` and
of `Ã_α` at `β` and does not mention the arcs of `G(α)` itself; here `G(α)` is asked to be an
MD-graph, as the same sentence says, and these arcs are counted.

## References

* A. Grothendieck, folder 147, pp. 31–33, 37–40, 48, 52, transcriptions
  `transcripts/147/batch-02.fr.tex` and `batch-03.fr.tex` (the facsimile was not read).
-/

@[expose] public noncomputable section

open Finset

namespace Grothendieck.Folder147

namespace WeightedGraph

universe u v

/-! ### The fibres of a map which contracts all the edges -/

section Fibre

variable {S H T : Type*} (K : WeightedGraph S H) (v : S → T)
  (hv : ∀ h, v (K.origin (K.inv h)) = v (K.origin h))

/-- The part of the graph `K` over `α`, for a map `v` on the vertices which takes the same value at
the two ends of each edge. -/
def fibre (α : T) : WeightedGraph {β // v β = α} {h // v (K.origin h) = α} where
  origin h := ⟨K.origin h, h.property⟩
  inv h := ⟨K.inv h, (hv h).trans h.property⟩
  inv_inv h := Subtype.ext (K.inv_inv h)
  genus β := K.genus β

variable {K v}

/-- When the fibres of `v` are the components of `K`, they are isomorphic to them as graphs. -/
def fibreIso (h : ∀ α β, v α = v β ↔ K.toSimple.Reachable α β) (β : S) :
    Iso (K.component (K.toSimple.connectedComponentMk β)) (K.fibre v hv (v β)) where
  vert := Equiv.subtypeEquivRight fun γ => by rw [h, SimpleGraph.ConnectedComponent.eq]
  half := Equiv.subtypeEquivRight fun k => by rw [h, SimpleGraph.ConnectedComponent.eq]
  origin_half _ := rfl
  inv_half _ := rfl
  genus_vert _ := rfl

/-- The fibres are connected if and only if they are the components of `K` and are not empty. -/
theorem forall_fibre_connected_iff : (∀ α, (K.fibre v hv α).Connected) ↔
    Function.Surjective v ∧ ∀ α β, v α = v β ↔ K.toSimple.Reachable α β := by
  constructor
  · intro h
    refine ⟨fun α => ?_, fun α β => ⟨fun e => ?_, K.eq_of_reachable fun k => (hv k).symm⟩⟩
    · obtain ⟨β⟩ := (h α).nonempty
      exact ⟨β, β.property⟩
    · refine SimpleGraph.ConnectedComponent.exact ((K.fibre v hv (v β)).eq_of_reachable
        (f := fun γ => K.toSimple.connectedComponentMk γ.val)
        (fun k => (K.mk_origin_inv k.val).symm) ((h (v β)).preconnected ⟨α, e⟩ ⟨β, rfl⟩))
  · rintro ⟨h1, h2⟩ α
    obtain ⟨β, rfl⟩ := h1 α
    exact (fibreIso hv h2 β).toSimple.connected_iff.1 (K.component_connected _)

/-- The total weight of a vertex is the same in its fibre. -/
theorem fibre_valence [Fintype H] [DecidableEq S] [DecidableEq T] (α : T) (β : {β // v β = α}) :
    (K.fibre v hv α).valence β = K.valence β := by
  refine card_bij (fun h _ => h.val) (fun h hh => ?_) (fun h _ k _ e => Subtype.ext e)
    fun h hh => ?_
  · simpa [fibre, Subtype.ext_iff] using hh
  · have h1 : K.origin h = β := by simpa using hh
    exact ⟨⟨h, h1 ▸ β.property⟩, by simp [fibre, Subtype.ext_iff, h1], rfl⟩

/-- The genus of a component is the genus of the fibre. -/
theorem componentGenus_eq_fibre [Fintype S] [Fintype H] [DecidableEq S] [DecidableEq T]
    (h : ∀ α β, v α = v β ↔ K.toSimple.Reachable α β) (β : S) :
    K.componentGenus (K.toSimple.connectedComponentMk β) = (K.fibre v hv (v β)).totalGenus := by
  classical
  rw [componentGenus]
  convert (fibreIso hv h β).totalGenus_eq

end Fibre

/-! ### Pages 37–40: the definition of the generisations and the criterion (48) -/

section Morphisms

variable {S' H' S H : Type*} [DecidableEq H']

/-- P. 37, (44): a generalised morphism of graphs `G' → G`: a map on the vertices, a set of edges of
`G'` which are contracted (the two ends of such an edge having the same image), and a map from the
other arcs of `G'` to the arcs of `G`, compatible with the origins and the reversals. The marked
points and the genera do not enter. -/
structure GraphMor (G' : WeightedGraph S' H') (G : WeightedGraph S H) [Fintype H'] where
  /-- The contracted edges, `C'` on the page. -/
  contracted : Finset (Sym2 H')
  contracted_subset : contracted ⊆ G'.edges
  /-- The map on the vertices. -/
  vert : S' → S
  vert_inv : ∀ h, G'.IsIn contracted h → vert (G'.origin (G'.inv h)) = vert (G'.origin h)
  /-- The map `B̃' → Ã` on the arcs which are not contracted. -/
  arc : {h // G'.inv h ≠ h ∧ ¬G'.IsIn contracted h} → {h // G.inv h ≠ h}
  origin_arc : ∀ h, G.origin (arc h) = vert (G'.origin h)
  inv_arc : ∀ h, G.inv (arc h) = arc ⟨G'.inv h, fun e => h.property.1 (G'.inv_injective e),
    fun e => h.property.2 ((G'.isIn_inv _).1 e)⟩

variable [Fintype H'] {G' : WeightedGraph S' H'} {G : WeightedGraph S H}

/-- The generalised morphism of graphs under a generisation. -/
def Generisation.toGraphMor [Fintype S'] (f : Generisation G' G) : GraphMor G' G where
  contracted := f.contracted
  contracted_subset := f.contracted_subset
  vert := f.vert
  vert_inv h hh := by
    rw [f.vert_eq_iff, ← keep_inv_of_isIn G' hh]
    exact ((G'.keep f.contracted).reachable_origin_inv h).symm
  arc h := ⟨f.half ⟨h, h.property.2⟩, by
    rw [f.inv_half]
    exact fun e => h.property.1 (congrArg Subtype.val (f.half.injective e))⟩
  origin_arc h := f.origin_half _
  inv_arc h := f.inv_half _

namespace GraphMor

variable (m : GraphMor G' G)

theorem vert_keep (h : H') : m.vert ((G'.keep m.contracted).origin ((G'.keep m.contracted).inv h)) =
    m.vert ((G'.keep m.contracted).origin h) := by
  by_cases hh : G'.IsIn m.contracted h
  · rw [G'.keep_inv_of_isIn hh]
    exact m.vert_inv h hh
  · rw [G'.keep_inv_of_not_isIn hh]

/-- The graph `G'(α)` of p. 39, c): the vertices of `G'` over `α`, with the contracted arcs between
them; its marked points are the elements of `I'` and of `B̃'` over `α`. -/
def fib (α : S) : WeightedGraph {β // m.vert β = α} {h // m.vert (G'.origin h) = α} :=
  (G'.keep m.contracted).fibre m.vert m.vert_keep α

variable [Fintype S'] [DecidableEq S'] [DecidableEq S]

/-- P. 39: the definition of a generisation morphism `G' → G`, `m` being the underlying generalised
morphism of graphs: a) `S' → S` is onto and `B̃' → Ã` bijective; b) there is a bijection `I' ≃ I`
over `S' → S`; c) the graphs `G'(α)` are MD-graphs; d) the genus of `G'(α)` is `g_α`. (On the page
the bijection b) is part of the data.) -/
@[montpellier "147, 39"]
structure IsGenerisation : Prop where
  surjective : Function.Surjective m.vert
  bijective_arc : Function.Bijective m.arc
  legs : ∃ e : {h // G'.inv h = h} ≃ {h // G.inv h = h},
    ∀ h, G.origin (e h) = m.vert (G'.origin h)
  isMD : ∀ α, (m.fib α).IsMD
  genus : ∀ α, (m.fib α).totalGenus = G.genus α

variable [Fintype H] [DecidableEq H]

/-- P. 40, (48): the list of conditions 1°) to 3°). -/
@[montpellier "147, 40"]
structure Criterion : Prop where
  surjective : Function.Surjective m.vert
  bijective_arc : Function.Bijective m.arc
  connected : ∀ α, (m.fib α).Connected
  legs : ∀ α, (univ.filter fun h => G.inv h = h ∧ G.origin h = α).card =
    ∑ β with m.vert β = α, (univ.filter fun h => G'.inv h = h ∧ G'.origin h = β).card
  genus : ∀ α, G.genus α = ∑ β with m.vert β = α, G'.genus β + (m.fib α).h1

omit [Fintype S'] [Fintype H] [DecidableEq H] in
theorem fib_stable (hG' : G'.Stable) (α : S) : (m.fib α).Stable := fun β =>
  (hG' β).trans_eq (congrArg _ ((G'.keep m.contracted).fibre_valence m.vert_keep α β).symm)

omit [Fintype H] [DecidableEq H] in
theorem fib_totalGenus (α : S) :
    (m.fib α).totalGenus = ∑ β with m.vert β = α, G'.genus β + (m.fib α).h1 := by
  rw [totalGenus]
  congr 1
  exact (sum_subtype (univ.filter fun β => m.vert β = α) (by simp) G'.genus).symm

/-- The condition 2°) of (48) is the existence of a bijection `I' ≃ I` over `S' → S`. -/
theorem legs_iff : (∃ e : {h // G'.inv h = h} ≃ {h // G.inv h = h},
      ∀ h, G.origin (e h) = m.vert (G'.origin h)) ↔
    ∀ α, (univ.filter fun h => G.inv h = h ∧ G.origin h = α).card =
      ∑ β with m.vert β = α, (univ.filter fun h => G'.inv h = h ∧ G'.origin h = β).card := by
  have h1 : ∀ α, ∑ β with m.vert β = α, (univ.filter fun h => G'.inv h = h ∧ G'.origin h = β).card =
      Fintype.card {x : {h // G'.inv h = h} // m.vert (G'.origin x) = α} := fun α => by
    rw [Fintype.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter (fun h => G'.inv h = h)
      fun h => m.vert (G'.origin h) = α), Fintype.card_subtype]
    rw [card_eq_sum_card_fiberwise (f := G'.origin) (t := univ.filter fun β => m.vert β = α)
      fun h hh => by simpa using (mem_filter.1 hh).2.2]
    refine sum_congr rfl fun β hβ => congrArg card ?_
    ext h
    simp only [mem_filter, mem_univ, true_and] at hβ ⊢
    exact ⟨fun h2 => ⟨⟨h2.1, h2.2 ▸ hβ⟩, h2.2⟩, fun h2 => ⟨h2.1.1, h2.2⟩⟩
  have h2 : ∀ α, (univ.filter fun h => G.inv h = h ∧ G.origin h = α).card =
      Fintype.card {x : {h // G.inv h = h} // G.origin x = α} := fun α => by
    rw [Fintype.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter (fun h => G.inv h = h)
      fun h => G.origin h = α), Fintype.card_subtype]
  simp only [h1, h2]
  constructor
  · rintro ⟨e, he⟩ α
    exact Fintype.card_congr (e.subtypeEquiv fun h => by rw [he]).symm
  · intro h
    let e : ∀ α, {x : {h // G'.inv h = h} // m.vert (G'.origin x) = α} ≃
      {x : {h // G.inv h = h} // G.origin x = α} := fun α => (Fintype.equivOfCardEq (h α)).symm
    exact ⟨Equiv.ofFiberEquiv e, fun x => Equiv.ofFiberEquiv_map e x⟩

/-- P. 40, NB: for `G'` an MD-graph, or only stable, the conditions (48) are those of the definition
of p. 39. -/
@[montpellier "147, 40"]
theorem isGenerisation_iff_criterion (hG' : G'.Stable) : m.IsGenerisation ↔ m.Criterion := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h1, h2, fun α => (h4 α).connected, m.legs_iff.1 h3, fun α => by
      rw [← h5, fib_totalGenus]⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h1, h2, m.legs_iff.2 h4, fun α => ⟨h3 α, m.fib_stable hG' α⟩, fun α => by
      rw [h5, fib_totalGenus]⟩

omit [Fintype H] [DecidableEq H] in
/-- P. 39: for `G'` stable, the generisations in the sense of the definition of p. 39 are the
generalised morphisms of graphs which underlie a `Generisation`. -/
@[montpellier "147, 39–40"]
theorem isGenerisation_iff_exists (hG' : G'.Stable) :
    m.IsGenerisation ↔ ∃ f : Generisation G' G, f.toGraphMor = m := by
  constructor
  · rintro ⟨h1, h2, ⟨e, he⟩, h4, h5⟩
    have h6 := (forall_fibre_connected_iff m.vert_keep).1 fun α => (h4 α).connected
    let φ : {h // ¬G'.IsIn m.contracted h} → H := fun h =>
      if hh : G'.inv h = h then e ⟨h, hh⟩ else m.arc ⟨h, hh, h.property⟩
    have φ1 : ∀ (h) (hh : G'.inv h.val = h.val), φ h = e ⟨h, hh⟩ := fun h hh => dite_eq_left hh
    have φ2 : ∀ (h) (hh : G'.inv h.val ≠ h.val), φ h = m.arc ⟨h, hh, h.property⟩ := fun h hh =>
      dite_eq_right hh
    have φ3 : Function.Bijective φ := by
      constructor
      · intro h k hk
        by_cases hh : G'.inv h.val = h.val <;> by_cases kk : G'.inv k.val = k.val
        · rw [φ1 h hh, φ1 k kk] at hk
          exact Subtype.ext (congrArg (fun x : {h // G'.inv h = h} => x.val)
            (e.injective (Subtype.ext hk)))
        · rw [φ1 h hh, φ2 k kk] at hk
          exact absurd (hk ▸ (e ⟨h, hh⟩).property) (m.arc _).property
        · rw [φ2 h hh, φ1 k kk] at hk
          exact absurd (hk ▸ (e ⟨k, kk⟩).property) (m.arc _).property
        · rw [φ2 h hh, φ2 k kk] at hk
          exact Subtype.ext (congrArg
            (fun x : {h // G'.inv h ≠ h ∧ ¬G'.IsIn m.contracted h} => x.val)
            (h2.1 (Subtype.ext hk)))
      · intro k
        by_cases kk : G.inv k = k
        · obtain ⟨h, hh⟩ := e.surjective ⟨k, kk⟩
          exact ⟨⟨h, fun c => c.1 h.property⟩, by rw [φ1 _ h.property, hh]⟩
        · obtain ⟨h, hh⟩ := h2.2 ⟨k, kk⟩
          exact ⟨⟨h, h.property.2⟩, by rw [φ2 _ h.property.1, hh]⟩
    refine ⟨⟨m.contracted, m.contracted_subset, m.vert, h1, h6.2, Equiv.ofBijective φ φ3,
      fun h => ?_, fun h => ?_, fun β => ?_⟩, ?_⟩
    · by_cases hh : G'.inv h.val = h.val
      · exact (congrArg G.origin (φ1 h hh)).trans (he _)
      · exact (congrArg G.origin (φ2 h hh)).trans (m.origin_arc _)
    · by_cases hh : G'.inv h.val = h.val
      · refine (congrArg G.inv (φ1 h hh)).trans ((e ⟨h, hh⟩).property.trans ?_)
        rw [← φ1 h hh]
        exact congrArg φ (Subtype.ext hh.symm)
      · have hh' : G'.inv (G'.inv h.val) ≠ G'.inv h.val := fun e => hh (G'.inv_injective e)
        exact (congrArg G.inv (φ2 h hh)).trans ((m.inv_arc _).trans
          (φ2 ⟨G'.inv h, fun c => h.property ((G'.isIn_inv _).1 c)⟩ hh').symm)
    · rw [componentGenus_eq_fibre m.vert_keep h6.2]
      exact (h5 _).symm
    · have : ∀ h, φ ⟨h.val, h.property.2⟩ = m.arc h := fun h => φ2 _ h.property.1
      cases m
      simp only [Generisation.toGraphMor, mk.injEq, heq_eq_eq, true_and]
      exact funext fun h => Subtype.ext (this h)
  · rintro ⟨f, rfl⟩
    have h1 : ∀ α β, f.vert α = f.vert β ↔ (G'.keep f.contracted).toSimple.Reachable α β :=
      f.vert_eq_iff
    have h2 := (forall_fibre_connected_iff f.toGraphMor.vert_keep).2 ⟨f.vert_surjective, h1⟩
    refine ⟨f.vert_surjective, ⟨fun h k hk => ?_, fun k => ?_⟩, ⟨Equiv.ofBijective
      (fun h => ⟨f.half ⟨h, fun c => c.1 h.property⟩, by
        rw [f.inv_half]
        exact congrArg f.half (Subtype.ext h.property)⟩) ⟨fun h k hk => ?_, fun k => ?_⟩,
      fun h => f.origin_half _⟩, fun α => ⟨h2 α, f.toGraphMor.fib_stable hG' α⟩, fun α => ?_⟩
    · exact Subtype.ext (congrArg (fun x : {h // ¬G'.IsIn f.contracted h} => x.val)
        (f.half.injective (congrArg Subtype.val hk)))
    · obtain ⟨h, hh⟩ := f.half.surjective k
      refine ⟨⟨h, fun e => k.property ?_, h.property⟩, Subtype.ext hh⟩
      rw [← hh, f.inv_half]
      exact congrArg f.half (Subtype.ext e)
    · exact Subtype.ext (congrArg (fun x : {h // ¬G'.IsIn f.contracted h} => x.val)
        (f.half.injective (congrArg Subtype.val hk)))
    · obtain ⟨h, hh⟩ := f.half.surjective k
      refine ⟨⟨h, ?_⟩, Subtype.ext hh⟩
      have := k.property
      rw [← hh, f.inv_half] at this
      exact congrArg Subtype.val (f.half.injective this)
    · obtain ⟨β, rfl⟩ := f.vert_surjective α
      exact ((f.genus_vert β).trans (componentGenus_eq_fibre f.toGraphMor.vert_keep h1 β)).symm

end GraphMor

end Morphisms

/-! ### Page 48: the values of the « écart » -/

/-- P. 48: the « écart » of the generisations of source `G'` takes all the values between `0` and
the number `s₁` of edges of `G'`, and no other. -/
@[montpellier "147, 48"]
theorem Generisation.exists_card_contracted_iff {S' : Type u} {H' : Type v}
    [Fintype S'] [Fintype H'] [DecidableEq H'] (G' : WeightedGraph S' H') (δ : ℕ) :
    (∃ (S : Type u) (H : Type v) (G : WeightedGraph S H) (f : Generisation G' G),
      f.contracted.card = δ) ↔ δ ≤ G'.edges.card := by
  constructor
  · rintro ⟨S, H, G, f, rfl⟩
    exact card_le_card f.contracted_subset
  · intro h
    obtain ⟨C, hC, rfl⟩ := exists_subset_card_eq h
    refine ⟨_, _, G'.contract C, ofContract G' C hC, ?_⟩
    rfl

/-! ### Page 52: formula (63) -/

/-- P. 52, (63): for a graph of modular dimension `0` the ambient dimension `3 (g - 1) + ν` is
`3 (h₁(G) - 1) + ν`, since the genera of the vertices are `0`. -/
@[montpellier "147, 52"]
theorem Stable.ambientDim_eq_of_modularDim_eq_zero {S H : Type*} [Fintype S] [Fintype H]
    [DecidableEq S] [DecidableEq H] {G : WeightedGraph S H} (hG : G.Stable)
    (h0 : G.modularDim = 0) : G.ambientDim = 3 * ((G.h1 : ℤ) - 1) + G.nu := by
  rw [ambientDim, totalGenus, sum_eq_zero fun α _ => (hG.modularDim_eq_zero_iff.1 h0 α).1, zero_add]

/-! ### Pages 31–33: the specialisations of a graph -/

section Substitute

variable {S H : Type*} (G : WeightedGraph S H) {T K : S → Type*}
  (L : ∀ α, WeightedGraph (T α) (K α))
  (ι : ∀ α, {h // G.origin h = α} ≃ {k // (L α).inv k = k})

/-- Pp. 31–33, (40): the graph obtained from `G` by replacing each vertex `α` by a graph `G(α)`,
whose marked points are identified by `ι α` with the elements of `Î_α`, the half-edges of `G` at
`α`. The vertices are those of the `G(α)`; the half-edges are those of `G`, with the new origins
given by the `ι α`, and the arcs of the `G(α)`. -/
@[montpellier "147, 31–33"]
def substitute : WeightedGraph (Σ α, T α) (H ⊕ Σ α, {k : K α // (L α).inv k ≠ k}) where
  origin := Sum.elim (fun h => ⟨G.origin h, (L _).origin (ι _ ⟨h, rfl⟩)⟩)
    fun k => ⟨k.1, (L k.1).origin k.2⟩
  inv := Sum.map G.inv fun k =>
    ⟨k.1, (L k.1).inv k.2, fun e => k.2.property ((L k.1).inv_injective e)⟩
  inv_inv := by
    rintro (h | ⟨α, k⟩) <;> simp
  genus x := (L x.1).genus x.2

variable [DecidableEq H] [Fintype S] [∀ α, Fintype (K α)] [∀ α, DecidableEq (K α)] [DecidableEq S]

/-- The edges of `G'` which come from the `G(α)`. -/
def substituteEdges : Finset (Sym2 (H ⊕ Σ α, {k : K α // (L α).inv k ≠ k})) :=
  univ.image fun k => s(.inr k, (G.substitute L ι).inv (.inr k))

theorem isIn_substituteEdges (x) : (G.substitute L ι).IsIn (G.substituteEdges L ι) x ↔
    x.isRight := by
  constructor
  · rintro ⟨-, hx⟩
    obtain ⟨k, -, hk⟩ := mem_image.1 hx
    rcases (G.substitute L ι).mk_eq_mk_iff.1 hk with h | h
    · rw [← h]
      rfl
    · rcases x with x | x
      · cases h
      · rfl
  · intro hx
    rcases x with x | ⟨α, k⟩
    · cases hx
    · refine ⟨fun e => k.property ?_, mem_image.2 ⟨_, mem_univ _, rfl⟩⟩
      simpa [substitute, Subtype.ext_iff] using e

theorem substituteEdges_subset [Fintype H] : G.substituteEdges L ι ⊆ (G.substitute L ι).edges := by
  intro e he
  obtain ⟨k, -, rfl⟩ := mem_image.1 he
  exact mk_mem_edges _ ((G.isIn_substituteEdges L ι (.inr k)).2 rfl).1

theorem substitute_fst (x) :
    (((G.substitute L ι).keep (G.substituteEdges L ι)).origin
      (((G.substitute L ι).keep (G.substituteEdges L ι)).inv x)).1 =
    (((G.substitute L ι).keep (G.substituteEdges L ι)).origin x).1 := by
  rcases x with x | x
  · rw [keep_inv_of_not_isIn _ (by simp [isIn_substituteEdges])]
  · rw [keep_inv_of_isIn _ (by simp [isIn_substituteEdges])]
    rfl

/-- The half-edges of `G'` whose origin is over `α` are those of `G(α)`. -/
def substituteHalf (α : S) :
    {x : H ⊕ Σ α, {k : K α // (L α).inv k ≠ k} // Sum.elim G.origin Sigma.fst x = α} ≃ K α where
  toFun x := match x with
    | ⟨.inl h, e⟩ => ι α ⟨h, e⟩
    | ⟨.inr ⟨_, k⟩, e⟩ => e ▸ k.val
  invFun k := if hk : (L α).inv k = k then
      ⟨.inl ((ι α).symm ⟨k, hk⟩).val, ((ι α).symm ⟨k, hk⟩).property⟩
    else ⟨.inr ⟨α, k, hk⟩, rfl⟩
  left_inv := by
    rintro ⟨h | ⟨β, k⟩, e⟩
    · simp [(ι α ⟨h, e⟩).property]
    · cases e
      exact dite_eq_right k.property
  right_inv k := by
    by_cases hk : (L α).inv k = k <;> simp [hk]

/-- P. 33: the fibre over `α` of the graph `G'` is `G(α)`. -/
def substituteFibre (α : S) : Iso (((G.substitute L ι).keep (G.substituteEdges L ι)).fibre
    Sigma.fst (G.substitute_fst L ι) α) (L α) where
  vert := Equiv.sigmaSubtype α
  half := (Equiv.subtypeEquivRight fun x => by rcases x with x | x <;> rfl).trans
    (G.substituteHalf L ι α)
  origin_half := by
    rintro ⟨h | ⟨β, k⟩, e⟩ <;> cases e <;> rfl
  inv_half := by
    have h1 : ∀ x y (hx : Sum.elim G.origin Sigma.fst x = α)
        (hy : Sum.elim G.origin Sigma.fst y = α),
        ((G.substitute L ι).keep (G.substituteEdges L ι)).inv x = y →
        (L α).inv (G.substituteHalf L ι α ⟨x, hx⟩) = G.substituteHalf L ι α ⟨y, hy⟩ := by
      rintro x y hx hy rfl
      rcases x with h | ⟨β, k⟩
      · refine (ι _ ⟨h, hx⟩).property.trans ((rfl : _ = G.substituteHalf L ι α ⟨.inl h, hx⟩).trans
          (congrArg (G.substituteHalf L ι α) (Subtype.ext ?_)))
        exact (keep_inv_of_not_isIn _ (by simp [isIn_substituteEdges])).symm
      · cases hx
        have h2 := keep_inv_of_isIn _ ((G.isIn_substituteEdges L ι (.inr ⟨β, k⟩)).2 rfl)
        exact congrArg (G.substituteHalf L ι β) (Subtype.ext h2.symm :
          (⟨(G.substitute L ι).inv (.inr ⟨β, k⟩), rfl⟩ :
            {x // Sum.elim G.origin Sigma.fst x = β}) = _)
    rintro ⟨x, e⟩
    exact h1 _ _ _ _ rfl
  genus_vert := by
    rintro ⟨⟨β, t⟩, e⟩
    cases e
    rfl

variable [Fintype H] [∀ α, Fintype (T α)] [∀ α, DecidableEq (T α)]

/-- P. 33: the graph `G'` is a specialisation of `G`: the morphism which contracts the edges of the
`G(α)`, when these are connected and of genus `g_α`. -/
@[montpellier "147, 31–33"]
def substituteGenerisation (hL : ∀ α, (L α).Connected)
    (hg : ∀ α, (L α).totalGenus = G.genus α) : Generisation (G.substitute L ι) G :=
  have h := (forall_fibre_connected_iff (G.substitute_fst L ι)).1 fun α =>
    (G.substituteFibre L ι α).toSimple.connected_iff.2 (hL α)
  { contracted := G.substituteEdges L ι
    contracted_subset := G.substituteEdges_subset L ι
    vert := Sigma.fst
    vert_surjective := h.1
    vert_eq_iff := h.2
    half :=
      { toFun := fun x => match x with
          | ⟨.inl h, _⟩ => h
          | ⟨.inr k, hk⟩ => absurd ((G.isIn_substituteEdges L ι (.inr k)).2 rfl) hk
        invFun := fun h => ⟨.inl h, by simp [isIn_substituteEdges]⟩
        left_inv := by
          rintro ⟨h | k, hk⟩
          · rfl
          · exact absurd ((G.isIn_substituteEdges L ι (.inr k)).2 rfl) hk
        right_inv := fun _ => rfl }
    origin_half := by
      rintro ⟨h | k, hk⟩
      · rfl
      · exact absurd ((G.isIn_substituteEdges L ι (.inr k)).2 rfl) hk
    inv_half := by
      rintro ⟨h | k, hk⟩
      · rfl
      · exact absurd ((G.isIn_substituteEdges L ι (.inr k)).2 rfl) hk
    genus_vert := fun x => by
      rw [componentGenus_eq_fibre (G.substitute_fst L ι) h.2,
        (G.substituteFibre L ι x.1).totalGenus_eq, hg] }

/-- P. 33: if the `G(α)` are MD-graphs of type `(g_α, Î_α)` and `G` is an MD-graph, then `G'` is an
MD-graph, of the same genus and with as many marked points as `G`. -/
@[montpellier "147, 31–33"]
theorem IsMD.substitute {G : WeightedGraph S H} (hG : G.IsMD) (L : ∀ α, WeightedGraph (T α) (K α))
    (ι : ∀ α, {h // G.origin h = α} ≃ {k // (L α).inv k = k}) (hL : ∀ α, (L α).IsMD)
    (hg : ∀ α, (L α).totalGenus = G.genus α) :
    (G.substitute L ι).IsMD ∧ (G.substitute L ι).totalGenus = G.totalGenus ∧
      (G.substitute L ι).nu = G.nu := by
  let f := G.substituteGenerisation L ι (fun α => (hL α).connected) hg
  refine ⟨⟨f.connected_iff.1 hG.connected, ?_⟩, f.totalGenus_eq.symm, f.nu_eq.symm⟩
  rintro ⟨α, t⟩
  have h1 := (hL α).stable t
  have h2 := (G.substituteFibre L ι α).valence_eq ⟨⟨α, t⟩, rfl⟩
  rw [fibre_valence] at h2
  have h3 : (G.substituteFibre L ι α).vert ⟨⟨α, t⟩, rfl⟩ = t := rfl
  rw [h3] at h2
  change (L α).valence t = (G.substitute L ι).valence ⟨α, t⟩ at h2
  rwa [h2] at h1

end Substitute

end WeightedGraph

end Grothendieck.Folder147
