/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib

/-!
# Alderliefste, hexagon:2612.06486: finite graphs on an ordinal, the parity of a cut

*Uncountable chains of pointed connected spaces need not have weak colimits that preserve homotopy
groups, as conjectured by Arlin and Christensen*, Alderliefste (AI-produced research programme;
not checked by a human), hexagon:2612.06486, version 1 (23 December 2026,
https://hexagonmath.org/2612.06486v1). It bears on folder 107, page 18 (the paper's « scan 19 »).
That page asks whether filtering direct limits exist in the homotopy category `(Hot)`, and would
like the canonical functors from `(Cat)` and from the presheaves on a test category to `(Hot)` to
commute with them; it then takes up the case of a countable direct system. The paper is about
uncountable chains, and about a weaker property than being a direct limit.

**What is checked here is only the combinatorics of the paper**, its Lemmas 2.1 and 3.1. No space
and no homotopy category occurs in this file, and nothing here answers the question of the page.

## Main results

* `even_ncard_oddVerts`: a finite graph, on any set of vertices, has an even number of vertices
  of odd degree (from Mathlib's `SimpleGraph.even_card_odd_degree_vertices`).
* `no_even_graphs` (Lemma 2.1): for an ordinal `κ` of uncountable cofinality there are no finite
  sets `c_β ⊆ κ` and finite graphs `y_α` on `κ` with even degrees such that
  `y_α(0) = c_0 + {α}` and `y_α(β) = c_β` for `0 < β < α`, where `y(β)` is the set of the
  neighbours of `β` and `+` the symmetric difference. `no_even_graphs_of_linearOrder` is the same
  for a linearly ordered set with a least element in which countable subsets are strictly
  bounded.
* `no_directed_graphs` (Lemma 3.1): the version for a directed set without a countable cofinal
  subset. It is proved for a preorder.

A graph is a `SimpleGraph` with finitely many edges. Where the paper counts the edges of a cut of
the graph `y_α`, the proof here applies `even_ncard_oddVerts` to the part of `y_α` on the vertices
smaller than `α`, in which `0` would be the only vertex of odd degree.

## Not formalised

Theorems A, B, C and D are not checked: that the chains of the wedges `⋁ S^p × S^q` have no weak
colimit that preserves the homotopy groups (A), that no set of spaces that jointly reflects
isomorphisms is bounded (B), the case of spectra (C), the size of the test spaces (D). Nor is
Proposition 2.3, which deduces from Lemma 2.1 that a map to an inverse limit is not surjective.
-/

@[expose] public section

namespace Literature.Alderliefste2612_06486

open scoped symmDiff

/-! ### The vertices of odd degree of a finite graph -/

section Parity

variable {V : Type*} {G G' : SimpleGraph V}

/-- `∂G`, the set of the vertices of odd degree (`Set.ncard` of the set of neighbours). -/
def oddVerts (G : SimpleGraph V) : Set V := {v | Odd (G.neighborSet v).ncard}

theorem finite_support (h : G.edgeSet.Finite) : G.support.Finite := by
  refine (h.biUnion (t := fun e => {v | v ∈ e}) fun e _ => ?_).subset ?_
  · induction e with
    | mk a b => exact ((Set.finite_singleton b).insert a).subset fun v hv => by simpa using hv
  · rintro v ⟨w, hw⟩
    exact Set.mem_biUnion (x := s(v, w)) hw (Sym2.mem_mk_left v w)

theorem finite_neighborSet (h : G.edgeSet.Finite) (v : V) : (G.neighborSet v).Finite :=
  (finite_support h).subset fun _ hw => ⟨v, SimpleGraph.Adj.symm hw⟩

theorem oddVerts_subset_support : oddVerts G ⊆ G.support := fun v hv => by
  obtain ⟨w, hw⟩ := Set.nonempty_of_ncard_ne_zero (Nat.ne_of_odd_add (n := 0) hv)
  exact ⟨w, hw⟩

/-- A finite graph, on any set of vertices, has an even number of vertices of odd degree. -/
theorem even_ncard_oddVerts (h : G.edgeSet.Finite) : Even (oddVerts G).ncard := by
  classical
  have hs := finite_support h
  have : Fintype G.support := hs.fintype
  have hdeg : ∀ v : G.support,
      (G.induce G.support).degree v = (G.neighborSet (v : V)).ncard := by
    intro v
    rw [← SimpleGraph.card_neighborSet_eq_degree, ← Nat.card_coe_set_eq,
      ← Nat.card_eq_fintype_card]
    refine Nat.card_congr ⟨fun w => ⟨w.val.val, w.property⟩,
      fun w => ⟨⟨w.val, ⟨v, SimpleGraph.Adj.symm w.property⟩⟩, w.property⟩,
      fun _ => rfl, fun _ => rfl⟩
  have key := (G.induce G.support).even_card_odd_degree_vertices
  convert key using 1
  rw [← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ Subtype.val_injective]
  congr 1
  ext v
  simp only [oddVerts, Set.mem_ofPred_eq, Finset.coe_filter, Finset.mem_univ, true_and,
    Set.mem_image, hdeg]
  exact ⟨fun hv => ⟨⟨v, oddVerts_subset_support hv⟩, hv, rfl⟩, by rintro ⟨w, hw, rfl⟩; exact hw⟩

theorem neighborSet_symmDiff (v : V) :
    (G ∆ G').neighborSet v = G.neighborSet v ∆ G'.neighborSet v := by
  ext w
  simp [symmDiff, Set.mem_union]

theorem odd_ncard_symmDiff {A B : Set V} (hA : A.Finite) (hB : B.Finite) :
    Odd (A ∆ B).ncard ↔ ¬ (Odd A.ncard ↔ Odd B.ncard) := by
  have h1 := Set.ncard_inter_add_ncard_sdiff_eq_ncard A B hA
  have h2 := Set.ncard_inter_add_ncard_sdiff_eq_ncard B A hB
  have h3 : (A ∆ B).ncard = (A \ B).ncard + (B \ A).ncard :=
    Set.ncard_union_eq disjoint_sdiff_sdiff hA.sdiff hB.sdiff
  rw [Set.inter_comm] at h2
  simp only [Nat.odd_iff]
  omega

/-- `∂(G + G') = ∂G + ∂G'`. -/
theorem oddVerts_symmDiff (h : G.edgeSet.Finite) (h' : G'.edgeSet.Finite) :
    oddVerts (G ∆ G') = oddVerts G ∆ oddVerts G' := by
  ext v
  rw [oddVerts, Set.mem_ofPred_eq, neighborSet_symmDiff,
    odd_ncard_symmDiff (finite_neighborSet h v) (finite_neighborSet h' v), Set.mem_symmDiff]
  simp only [oddVerts, Set.mem_ofPred_eq]
  tauto

end Parity

/-! ### Lemma 2.1 -/

/-- Lemma 2.1 for a linearly ordered set with a least element `o` in which every countable subset
has a strict upper bound. -/
theorem no_even_graphs_of_linearOrder {ι : Type*} [LinearOrder ι] (o : ι) (ho : ∀ a, o ≤ a)
    (hι : ∀ s : Set ι, s.Countable → ∃ a, ∀ b ∈ s, b < a) (c : ι → Finset ι)
    (y : ι → SimpleGraph ι) (hfin : ∀ α, o < α → (y α).edgeSet.Finite)
    (heven : ∀ α, o < α → ∀ β, Even ((y α).neighborSet β).ncard)
    (h0 : ∀ α, o < α → (y α).neighborSet o = (c o : Set ι) ∆ {α})
    (hc : ∀ α β, o < β → β < α → (y α).neighborSet β = (c β : Set ι)) : False := by
  let B : Set ι := {β | o < β ∧ (c β).Nonempty}
  have hB : B.Finite := by
    by_contra hinf
    let f := Set.Infinite.natEmbedding B hinf
    obtain ⟨α, hα⟩ := hι (Set.range fun n => (f n : ι)) (Set.countable_range _)
    have hlt : ∀ n, (f n : ι) < α := fun n => hα _ ⟨n, rfl⟩
    have hsub : (Set.range fun n => (f n : ι)) ⊆ (y α).support := by
      rintro _ ⟨n, rfl⟩
      obtain ⟨h1, γ, hγ⟩ := (f n).property
      exact ⟨γ, (hc α _ h1 (hlt n)).ge hγ⟩
    exact Set.infinite_range_of_injective (Subtype.val_injective.comp f.injective)
      ((finite_support (hfin α ((f 0).property.1.trans (hlt 0)))).subset hsub)
  obtain ⟨α, hα⟩ := hι ({o} ∪ (c o : Set ι) ∪ B ∪ ⋃ β ∈ B, (c β : Set ι))
    ((((Set.countable_singleton o).union (c o).countable_toSet).union hB.countable).union
      (hB.countable.biUnion fun β _ => (c β).countable_toSet))
  have hoα : o < α := hα o (by simp)
  have hco : ∀ γ ∈ c o, γ < α := fun γ hγ => hα γ (by simp [hγ])
  have hcβ : ∀ β, o < β → ∀ γ ∈ c β, γ < α := fun β hβ γ hγ =>
    hα γ (Or.inr (Set.mem_biUnion (x := β) ⟨hβ, γ, hγ⟩ hγ))
  -- the part of the graph `y α` inside `[o, α)` has exactly one vertex of odd degree, `o`
  let G : SimpleGraph ι :=
    { Adj := fun a b => (y α).Adj a b ∧ a < α ∧ b < α
      symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
      loopless := ⟨fun _ h => (y α).loopless.irrefl _ h.1⟩ }
  have hG : G.edgeSet.Finite := (hfin α hoα).subset
    (SimpleGraph.edgeSet_mono fun _ _ h => h.1)
  have hodd : oddVerts G = {o} := by
    ext β
    rw [Set.mem_singleton_iff]
    rcases (ho β).eq_or_lt with rfl | hβ
    · refine iff_of_true ?_ rfl
      have h1 : G.neighborSet o = (c o : Set ι) := by
        ext γ
        have : (y α).Adj o γ ↔ γ ∈ (c o : Set ι) ∆ {α} := by rw [← h0 α hoα]; rfl
        change (y α).Adj o γ ∧ o < α ∧ γ < α ↔ γ ∈ (c o : Set ι)
        rw [this, Set.mem_symmDiff]
        constructor
        · rintro ⟨h | h, _, h3⟩
          · exact h.1
          · exact absurd h.1 h3.ne
        · exact fun h => ⟨Or.inl ⟨h, (hco γ h).ne⟩, hoα, hco γ h⟩
      have h2 := heven α hoα o
      rw [h0 α hoα, ← Nat.not_odd_iff_even,
        odd_ncard_symmDiff (c o).finite_toSet (Set.finite_singleton α)] at h2
      rw [oddVerts, Set.mem_ofPred_eq, h1]
      simpa using h2
    · refine iff_of_false ?_ hβ.ne'
      rw [oddVerts, Set.mem_ofPred_eq, Nat.not_odd_iff_even]
      by_cases hβα : β < α
      · convert heven α hoα β using 2
        ext γ
        refine ⟨fun h => h.1, fun h => ⟨h, hβα, hcβ β hβ γ ?_⟩⟩
        rw [hc α β hβ hβα] at h
        exact h
      · have : G.neighborSet β = ∅ := Set.eq_empty_of_forall_notMem fun γ h => hβα h.2.1
        simp [this]
  have := even_ncard_oddVerts hG
  rw [hodd, Set.ncard_singleton] at this
  exact absurd this (by decide)

/-- **Lemma 2.1.** Let `κ` be an ordinal of uncountable cofinality. There are no finite subsets
`c β` of `κ` (`β < κ`) and finite graphs `y α` on `κ` (`1 ≤ α < κ`) with all degrees even such
that the set of the neighbours of `0` in `y α` is `c 0 + {α}` and that of `β` is `c β` for
`0 < β < α`. An ordinal is the set `Set.Iio κ` of the smaller ones; the hypothesis `0 < κ`
follows from the first and only names the vertex `0`. -/
theorem no_even_graphs {κ : Ordinal} (hκ : Cardinal.aleph0 < κ.cof) (hpos : 0 < κ)
    (c : Set.Iio κ → Finset (Set.Iio κ)) (y : Set.Iio κ → SimpleGraph (Set.Iio κ))
    (hfin : ∀ α : Set.Iio κ, 1 ≤ α.val → (y α).edgeSet.Finite)
    (heven : ∀ α : Set.Iio κ, 1 ≤ α.val → ∀ β, Even ((y α).neighborSet β).ncard)
    (h0 : ∀ α : Set.Iio κ, 1 ≤ α.val →
      (y α).neighborSet ⟨0, hpos⟩ = (c ⟨0, hpos⟩ : Set (Set.Iio κ)) ∆ {α})
    (hc : ∀ α β : Set.Iio κ, 0 < β.val → β < α →
      (y α).neighborSet β = (c β : Set (Set.Iio κ))) : False := by
  have h1 : ∀ α : Set.Iio κ, ⟨0, hpos⟩ < α → 1 ≤ α.val := fun α h => by
    rw [Order.one_le_iff_pos]; exact h
  refine no_even_graphs_of_linearOrder (⟨0, hpos⟩ : Set.Iio κ) (fun a => zero_le (a := a.val)) ?_
    c y (fun α h => hfin α (h1 α h)) (fun α h => heven α (h1 α h)) (fun α h => h0 α (h1 α h))
    (fun α β h h' => hc α β h h')
  intro s hs
  have hlt : sSup ((fun a => a + 1) '' (Subtype.val '' s)) < κ :=
    Ordinal.sSup_add_one_lt_of_lt_cof
      ((Cardinal.mk_le_aleph0_iff.2 (hs.image _)).trans_lt (by
        rw [← Ordinal.lift_cof]; exact Cardinal.aleph0_lt_lift.2 hκ))
      (by rintro _ ⟨a, _, rfl⟩; exact a.property)
  refine ⟨⟨_, hlt⟩, fun b hb => ?_⟩
  change b.val < _
  refine (Order.lt_add_one_iff.2 le_rfl).trans_le (le_csSup ⟨κ, ?_⟩ ⟨b.val, ⟨b, hb, rfl⟩, rfl⟩)
  rintro _ ⟨_, ⟨a, _, rfl⟩, rfl⟩
  exact Order.add_one_le_iff.2 a.property

/-! ### Lemma 3.1 -/

/-- **Lemma 3.1.** Let `D` be a directed set without a countable cofinal subset and `o ∈ D`.
There is no family of finite graphs `z d` on `D` such that the vertices of odd degree of `z d`
are `{o} + {d}`, and all edges of `z d + z d'` are contained in `D_{≥ d}` if `d ≤ d'`. -/
theorem no_directed_graphs {D : Type*} [Preorder D] [IsDirectedOrder D]
    (hD : ∀ s : Set D, s.Countable → ¬ IsCofinal s) (o : D) (z : D → SimpleGraph D)
    (hfin : ∀ d, (z d).edgeSet.Finite) (h1 : ∀ d, oddVerts (z d) = {o} ∆ {d})
    (h2 : ∀ d d', d ≤ d' → ∀ a b, (z d ∆ z d').Adj a b → d ≤ a ∧ d ≤ b) : False := by
  have hD' : ∀ s : Set D, s.Countable → ∃ g, ∀ a ∈ s, ¬ g ≤ a := by
    intro s hs
    simpa [IsCofinal] using hD s hs
  choose e he using fun a => hD' {a} (Set.countable_singleton a)
  let step : Set D → Set D := fun s => s ∪ ⋃ a ∈ s, insert (e a) (z a).support
  let T : ℕ → Set D := fun n => step^[n] {o}
  have hT : ∀ n, (T n).Countable := by
    intro n
    induction n with
    | zero => exact Set.countable_singleton o
    | succ n ih =>
      simp only [T, Function.iterate_succ_apply']
      exact ih.union (ih.biUnion fun a _ => ((finite_support (hfin a)).insert _).countable)
  let A : Set D := ⋃ n, T n
  have hA : A.Countable := Set.countable_iUnion hT
  have hoA : o ∈ A := Set.mem_iUnion.2 ⟨0, rfl⟩
  have hstep : ∀ a ∈ A, insert (e a) (z a).support ⊆ A := by
    intro a ha x hx
    obtain ⟨n, hn⟩ := Set.mem_iUnion.1 ha
    refine Set.mem_iUnion.2 ⟨n + 1, ?_⟩
    simp only [T, Function.iterate_succ_apply']
    exact Or.inr (Set.mem_biUnion (x := a) hn hx)
  obtain ⟨g, hg⟩ := hD' A hA
  let w : SimpleGraph D :=
    { Adj := fun a b => (z g).Adj a b ∧ a ∈ A ∧ b ∈ A
      symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
      loopless := ⟨fun _ h => (z g).loopless.irrefl _ h.1⟩ }
  have hw : w.edgeSet.Finite := (hfin g).subset (SimpleGraph.edgeSet_mono fun _ _ h => h.1)
  have key : ∀ a ∈ A, ∀ x x', (z a ∆ w).Adj x x' → a ≤ x := by
    intro a ha x x' hx
    obtain ⟨b, hab, hgb⟩ := exists_ge_ge a g
    have hxA : x ∈ A ∧ x' ∈ A := by
      rcases hx with ⟨h, _⟩ | ⟨h, _⟩
      · exact ⟨hstep a ha (Or.inr ⟨x', h⟩), hstep a ha (Or.inr ⟨x, h.symm⟩)⟩
      · exact h.2
    by_contra hax
    have e1 : (z a).Adj x x' ↔ (z b).Adj x x' := by
      by_contra h
      apply hax
      refine (h2 a b hab x x' ?_).1
      simp only [symmDiff, SimpleGraph.sup_adj, SimpleGraph.sdiff_adj]
      tauto
    have e2 : (z g).Adj x x' ↔ (z b).Adj x x' := by
      by_contra h
      refine hg x hxA.1 (h2 g b hgb x x' ?_).1
      simp only [symmDiff, SimpleGraph.sup_adj, SimpleGraph.sdiff_adj]
      tauto
    have e3 : w.Adj x x' ↔ (z g).Adj x x' := ⟨fun h => h.1, fun h => ⟨h, hxA⟩⟩
    simp only [symmDiff, SimpleGraph.sup_adj, SimpleGraph.sdiff_adj] at hx
    tauto
  -- `S = {o} + ∂w` is not empty
  obtain ⟨s, hs⟩ : (({o} : Set D) ∆ oddVerts w).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have h' : ({o} : Set D) = oddVerts w := symmDiff_eq_bot.1 h
    have := even_ncard_oddVerts hw
    rw [← h', Set.ncard_singleton] at this
    exact absurd this (by decide)
  have hsA : s ∈ A := by
    rcases hs with ⟨h, _⟩ | ⟨h, _⟩
    · exact h ▸ hoA
    · obtain ⟨_, h⟩ := oddVerts_subset_support h
      exact h.2.1
  -- every element of `A` is at most `s`
  have hle : ∀ a ∈ A, a ≤ s := by
    intro a ha
    by_cases has : s = a
    · exact has.ge
    · have : s ∈ oddVerts (z a ∆ w) := by
        rw [oddVerts_symmDiff (hfin a) hw, h1, symmDiff_right_comm, Set.mem_symmDiff]
        exact Or.inl ⟨hs, has⟩
      obtain ⟨x, hx⟩ := oddVerts_subset_support this
      exact key a ha s x hx
  exact he s s rfl (hle _ (hstep s hsA (Set.mem_insert _ _)))

end Literature.Alderliefste2612_06486
