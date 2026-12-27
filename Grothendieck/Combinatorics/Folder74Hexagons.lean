/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.Combinatorics.Folder74Counts
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Grothendieck.Attr

/-!
# Folder 74: double-sixes, hexagons of triads, trihexagons (pages 25, 28–29, 46–49, 65, 69)

The cubic graph is the graph of the twenty-seven lines, `Folder69.C` on `Fin 27`. Page 46 fixes
three relations between two discrete parts (triads, in particular): *liées* (`Linked`: disjoint,
with discrete union), *biliées* (`Bidisc`: disjoint, with bidiscrete union, that is, « not
linked » is a bijection between them) and, in the margin, *opposées* (`Opp`: every element of one
linked to every element of the other). The readings « opposées » and « biliées » were checked on
the facsimile of pp. 46–47.

## Main results

* (p. 46) the decomposition of a bidiscrete graph is unique, except on four points
  (`page46_decomposition`, for any graph);
* (pp. 28, 29) there are `36` bibases, the double-sixes (`card_bibases`): every base lies in
  exactly one of them, with its opposite base (`bibases_above`);
* (p. 46, Prop. (1)) the graph of the linked triads is a disjoint sum of hexagons (`page46_1`),
  `120` in number (`card_hexagons`);
* (pp. 46–47, (2)–(7)) opposite triads are opposite vertices of a hexagon (`page46_2`), biliées
  triads are the vertices at distance two (`page46_3`), the construction of the hexagon from `L(τ)`
  (`page47_6`), the `240` triangles of biliées triads (`page47_7`);
* (pp. 48–49, (8), (9), (11), (12) a)) the pavé formed by a triangle of biliées triads
  (`page48_8`, `page48_9`, `page49_11`), and the bijection from the hexagons to the pavés, a
  hexagon going to the nine lines in none of its triads (`page49_12`); (p. 65) the six triads of a
  hexagon have the same `bit(τ)` (`page65`);
* (p. 69, 5)) the complement of a pavé contains exactly two pavés, which partition it
  (`page69_5`); hence (pp. 25, 28, 29) `40` trihexagons (`card_trihexagons`).

## Implementation notes

The automorphisms are transitive on the triads (`Folder74Counts.triad_transitive`), hence on the
bases (`base_transitive`) and on the pavés (`pave_transitive`). The kernel only computes on one
triad, one base, one hexagon `hexT` (that of p. 29) and one pavé `X₀`; the general statements are
moved by automorphisms, and the numbers come by double counting.

## Not formalised

The equivalence of (10), p. 48, as one of categories (the triangles of biliées triads against the
pavés with a coorientation); p. 50, except the groups of (12) b) and c), in `Folder74Groups`.

## References

* A. Grothendieck, folder 74, pp. 25, 28–29, 46–49, 65, 69; modernised reading
  `transcripts/74/74.modern.tex`
-/

@[expose] public section

namespace Grothendieck.Folder74Hexagons

open Folder69 Folder69Skew Folder74Lines Folder74Counts

/-! ## Page 46: bidiscrete graphs -/

section Bidiscrete

variable {V : Type*} (G : SimpleGraph V)

/-- **Page 46.** `A ⊔ A'` is a bidiscrete graph with its decomposition `A, A'` (« biliées »): `A`
and `A'` are disjoint and discrete, and the relation « not linked » between them is a
bijection. -/
structure Bidisc (A A' : Finset V) : Prop where
  disj : Disjoint A A'
  left : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y
  right : ∀ x ∈ A', ∀ y ∈ A', ¬ G.Adj x y
  lr : ∀ x ∈ A, ∃! y, y ∈ A' ∧ ¬ G.Adj x y
  rl : ∀ y ∈ A', ∃! x, x ∈ A ∧ ¬ G.Adj x y

namespace Bidisc

variable {G} {A A' B B' : Finset V}

theorem symm (h : Bidisc G A A') : Bidisc G A' A where
  disj := h.disj.symm
  left := h.right
  right := h.left
  lr x hx := by simpa only [G.adj_comm x] using h.rl x hx
  rl y hy := by simpa only [G.adj_comm _ y] using h.lr y hy

theorem card_eq (h : Bidisc G A A') : A.card = A'.card := by
  refine Finset.card_bij (fun x hx => (h.lr x hx).choose)
    (fun x hx => (h.lr x hx).choose_spec.1.1) (fun x hx y hy e => ?_) (fun y hy => ?_)
  · have h1 := (h.lr x hx).choose_spec.1
    have h2 := (h.lr y hy).choose_spec.1
    rw [← e] at h2
    exact (h.rl _ h1.1).unique ⟨hx, h1.2⟩ ⟨hy, h2.2⟩
  · obtain ⟨x, ⟨hx, hxy⟩, -⟩ := h.rl y hy
    exact ⟨x, hx, (h.lr x hx).unique (h.lr x hx).choose_spec.1 ⟨hy, hxy⟩⟩

variable [DecidableEq V]

/-- A discrete part of a bidiscrete graph lies in one of the two halves, or is a doublet. -/
theorem discrete_sub (h : Bidisc G A A') {D : Finset V} (hD : D ⊆ A ∪ A')
    (hd : ∀ x ∈ D, ∀ y ∈ D, ¬ G.Adj x y) : D ⊆ A ∨ D ⊆ A' ∨ D.card = 2 := by
  by_cases h1 : ∃ b ∈ D, b ∈ A'
  · by_cases h2 : ∃ a ∈ D, a ∈ A
    · obtain ⟨b, hb, hbA⟩ := h1
      obtain ⟨a, ha, haA⟩ := h2
      refine Or.inr (Or.inr ?_)
      have hab : a ≠ b := fun e => Finset.disjoint_left.1 h.disj haA (e ▸ hbA)
      rw [show D = {a, b} from ?_, Finset.card_pair hab]
      ext x
      rw [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hx
        rcases Finset.mem_union.1 (hD hx) with hxA | hxA
        · exact Or.inl ((h.rl b hbA).unique ⟨hxA, hd x hx b hb⟩ ⟨haA, hd a ha b hb⟩)
        · exact Or.inr ((h.lr a haA).unique ⟨hxA, hd a ha x hx⟩ ⟨hbA, hd a ha b hb⟩)
      · rintro (rfl | rfl)
        exacts [ha, hb]
    · refine Or.inr (Or.inl fun x hx => ?_)
      exact (Finset.mem_union.1 (hD hx)).resolve_left fun hxA => h2 ⟨x, hx, hxA⟩
  · refine Or.inl fun x hx => ?_
    exact (Finset.mem_union.1 (hD hx)).resolve_right fun hxA => h1 ⟨x, hx, hxA⟩

theorem card_union (h : Bidisc G A A') : (A ∪ A').card = 2 * A.card := by
  rw [Finset.card_union_of_disjoint h.disj, ← h.card_eq, two_mul]

theorem half_eq (h : Bidisc G A A') (h' : Bidisc G B B') (e : A ∪ A' = B ∪ B') (hB : B ⊆ A) :
    B = A ∧ B' = A' := by
  have hc : A.card = B.card := by
    have := h.card_union
    rw [e, h'.card_union] at this
    omega
  obtain rfl := Finset.eq_of_subset_of_card_le hB hc.le
  refine ⟨rfl, ?_⟩
  rw [← Finset.union_sdiff_cancel_left h'.disj, ← e, Finset.union_sdiff_cancel_left h.disj]

/-- The decomposition is unique unless `card A = 2`. -/
theorem unique (h : Bidisc G A A') (h' : Bidisc G B B') (e : A ∪ A' = B ∪ B')
    (h2 : A.card ≠ 2) : B = A ∧ B' = A' ∨ B = A' ∧ B' = A := by
  rcases h.discrete_sub (e ▸ Finset.subset_union_left) h'.left with hB | hB | hB
  · exact Or.inl (h.half_eq h' e hB)
  · exact Or.inr (h.symm.half_eq h' ((Finset.union_comm _ _).trans e) hB)
  · refine (h2 ?_).elim
    have := h.card_union
    rw [e, h'.card_union] at this
    omega

/-- When `card A = 2` there is another decomposition. -/
theorem exists_other (h : Bidisc G A A') (h2 : A.card = 2) :
    ∃ B B', Bidisc G B B' ∧ B ∪ B' = A ∪ A' ∧ B ≠ A ∧ B ≠ A' := by
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 h2
  have ha : a ∈ ({a, b} : Finset V) := by simp
  have hb : b ∈ ({a, b} : Finset V) := by simp
  obtain ⟨a', ⟨ha', haa⟩, hau⟩ := h.lr a ha
  obtain ⟨b', ⟨hb', hbb⟩, hbu⟩ := h.lr b hb
  have hab' : a' ≠ b' := fun e => hab ((h.rl a' ha').unique ⟨ha, haa⟩ ⟨hb, e ▸ hbb⟩)
  have hA' : A' = {a', b'} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro x hx
      rw [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    · rw [← h.card_eq, h2, Finset.card_pair hab']
  subst hA'
  have dis := Finset.disjoint_left.1 h.disj
  have n1 : a ≠ a' := fun e => dis ha (e ▸ ha')
  have n2 : a ≠ b' := fun e => dis ha (e ▸ hb')
  have n3 : b ≠ a' := fun e => dis hb (e ▸ ha')
  have n4 : b ≠ b' := fun e => dis hb (e ▸ hb')
  have l1 : G.Adj a b' := by
    by_contra hn
    exact hab' (hau b' ⟨hb', hn⟩).symm
  have l2 : G.Adj b a' := by
    by_contra hn
    exact hab' (hbu a' ⟨ha', hn⟩)
  have m1 : ¬ G.Adj a b := h.left a ha b hb
  have m2 : ¬ G.Adj a' b' := h.right a' ha' b' hb'
  refine ⟨{a, a'}, {b, b'}, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro x hx hx'
    rw [Finset.mem_insert, Finset.mem_singleton] at hx hx'
    rcases hx with rfl | rfl <;> rcases hx' with e | e
    exacts [hab e, n2 e, n3 e.symm, hab' e]
  · intro x hx y hy
    rw [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    exacts [G.irrefl, haa, fun k => haa k.symm, G.irrefl]
  · intro x hx y hy
    rw [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    exacts [G.irrefl, hbb, fun k => hbb k.symm, G.irrefl]
  · intro x hx
    rw [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · refine ⟨b, ⟨by simp, m1⟩, fun y hy => ?_⟩
      have := hy.1
      rw [Finset.mem_insert, Finset.mem_singleton] at this
      exact this.resolve_right fun e => hy.2 (e ▸ l1)
    · refine ⟨b', ⟨by simp, m2⟩, fun y hy => ?_⟩
      have := hy.1
      rw [Finset.mem_insert, Finset.mem_singleton] at this
      exact this.resolve_left fun e => hy.2 (e ▸ l2.symm)
  · intro y hy
    rw [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl
    · refine ⟨a, ⟨by simp, m1⟩, fun x hx => ?_⟩
      have := hx.1
      rw [Finset.mem_insert, Finset.mem_singleton] at this
      exact this.resolve_right fun e => hx.2 (e ▸ l2.symm)
    · refine ⟨a', ⟨by simp, m2⟩, fun x hx => ?_⟩
      have := hx.1
      rw [Finset.mem_insert, Finset.mem_singleton] at this
      exact this.resolve_left fun e => hx.2 (e ▸ l1)
  · ext x
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    tauto
  · intro e
    have : a' ∈ ({a, b} : Finset V) := e ▸ by simp
    exact dis this ha'
  · intro e
    have : a ∈ ({a', b'} : Finset V) := e ▸ by simp
    exact dis ha this

/-- An isomorphism carries a bidiscrete decomposition to one. -/
theorem image (h : Bidisc G A A') (f : G ≃g G) : Bidisc G (A.image f) (A'.image f) where
  disj := (Finset.disjoint_image f.injective).2 h.disj
  left := by
    simp only [Finset.forall_mem_image, f.map_adj_iff]
    exact h.left
  right := by
    simp only [Finset.forall_mem_image, f.map_adj_iff]
    exact h.right
  lr := by
    rw [Finset.forall_mem_image]
    intro x hx
    obtain ⟨y, hy, hu⟩ := h.lr x hx
    refine ⟨f y, ⟨Finset.mem_image_of_mem f hy.1, by rw [f.map_adj_iff]; exact hy.2⟩, ?_⟩
    rintro w ⟨hw, hw'⟩
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hw
    rw [f.map_adj_iff] at hw'
    rw [hu z ⟨hz, hw'⟩]
  rl := by
    rw [Finset.forall_mem_image]
    intro x hx
    obtain ⟨y, hy, hu⟩ := h.rl x hx
    refine ⟨f y, ⟨Finset.mem_image_of_mem f hy.1, by rw [f.map_adj_iff]; exact hy.2⟩, ?_⟩
    rintro w ⟨hw, hw'⟩
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hw
    rw [f.map_adj_iff] at hw'
    rw [hu z ⟨hz, hw'⟩]

end Bidisc

/-- **Page 46.** The decomposition of a bidiscrete graph `A ⊔ A'` is unique (up to the order of
`A` and `A'`), except when `card A = 2`, where there is another one. -/
@[montpellier "74, 46"]
theorem page46_decomposition [DecidableEq V] {A A' : Finset V} (h : Bidisc G A A') :
    (A.card ≠ 2 → ∀ B B', Bidisc G B B' → B ∪ B' = A ∪ A' →
      B = A ∧ B' = A' ∨ B = A' ∧ B' = A) ∧
    (A.card = 2 → ∃ B B', Bidisc G B B' ∧ B ∪ B' = A ∪ A' ∧ B ≠ A ∧ B ≠ A') :=
  ⟨fun h2 _ _ h' e => h.unique h' e.symm h2, h.exists_other⟩

end Bidiscrete

/-! ## Moving finite sets by automorphisms -/

theorem image_image' (f g : C ≃g C) (X : Finset (Fin 27)) :
    (X.image f).image g = X.image (f.trans g) := by
  rw [Finset.image_image]
  rfl

theorem image_symm (f : C ≃g C) (X : Finset (Fin 27)) : (X.image f).image f.symm = X := by
  rw [Finset.image_image]
  exact (Finset.image_congr fun x _ => f.symm_apply_apply x).trans Finset.image_id

theorem symm_image (f : C ≃g C) (X : Finset (Fin 27)) : (X.image f.symm).image f = X :=
  image_symm f.symm X

theorem image_mem_triads (f : C ≃g C) {τ : Finset (Fin 27)} (h : τ ∈ triads) :
    τ.image f ∈ triads := by
  rw [mem_triads] at h ⊢
  refine ⟨by rw [Finset.card_image_of_injective _ f.injective, h.1], ?_⟩
  simp only [Finset.forall_mem_image, f.map_adj_iff]
  exact h.2

/-- The lines outside `τ` linked to exactly `k` lines of `τ`. -/
def levF (k : ℕ) (τ : Finset (Fin 27)) : Finset (Fin 27) :=
  Finset.univ.filter fun x => x ∉ τ ∧ (τ.filter (C.Adj x)).card = k

theorem mem_levF {k : ℕ} {τ : Finset (Fin 27)} {x : Fin 27} :
    x ∈ levF k τ ↔ x ∉ τ ∧ (τ.filter (C.Adj x)).card = k := by
  rw [levF, Finset.mem_filter, and_iff_right (Finset.mem_univ x)]

theorem levF_image (h : C ≃g C) (k : ℕ) (τ : Finset (Fin 27)) :
    levF k (τ.image h) = (levF k τ).image h := by
  ext x
  obtain ⟨y, rfl⟩ := h.surjective x
  have hf : (τ.image h).filter (C.Adj (h y)) = (τ.filter (C.Adj y)).image h := by
    rw [Finset.filter_image]
    exact congrArg (Finset.image h) (Finset.filter_congr fun z _ => h.map_adj_iff)
  rw [mem_levF, h.injective.mem_finset_image, h.injective.mem_finset_image, mem_levF, hf,
    Finset.card_image_of_injective _ h.injective]

/-- A finite form of `Bidisc` on the lines. -/
def BidB (A A' : Finset (Fin 27)) : Prop :=
  Disjoint A A' ∧ (∀ x ∈ A, ∀ y ∈ A, ¬ C.Adj x y) ∧ (∀ x ∈ A', ∀ y ∈ A', ¬ C.Adj x y) ∧
    (∀ x ∈ A, (A'.filter fun y => ¬ C.Adj x y).card = 1) ∧
      ∀ y ∈ A', (A.filter fun x => ¬ C.Adj x y).card = 1

instance : DecidableRel BidB := fun A A' => by unfold BidB; infer_instance

theorem bidisc_iff (A A' : Finset (Fin 27)) : Bidisc C A A' ↔ BidB A A' := by
  have key : ∀ (T : Finset (Fin 27)) (p : Fin 27 → Prop) [DecidablePred p],
      (T.filter p).card = 1 ↔ ∃! y, y ∈ T ∧ p y := by
    intro T p _
    rw [Finset.card_eq_one]
    constructor
    · rintro ⟨a, ha⟩
      have : ∀ y, y ∈ T ∧ p y ↔ y = a := fun y => by
        rw [← Finset.mem_filter, ha, Finset.mem_singleton]
      exact ⟨a, (this a).2 rfl, fun y hy => (this y).1 hy⟩
    · rintro ⟨a, ha, hu⟩
      refine ⟨a, Finset.ext fun y => ?_⟩
      rw [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun h => hu y h, fun h => h ▸ ha⟩
  unfold BidB
  simp only [key]
  exact ⟨fun h => ⟨h.disj, h.left, h.right, h.lr, h.rl⟩, fun h => ⟨h.1, h.2.1, h.2.2.1,
    h.2.2.2.1, h.2.2.2.2⟩⟩

/-! ## The 36 double-sixes -/

/-- The base `{a₀, …, a₅}`. -/
def B₀ : Finset (Fin 27) := {0, 1, 2, 3, 4, 5}

theorem B₀_mem : B₀ ∈ bases := mem_bases.2 ⟨by decide, by decide +kernel⟩

/-- An automorphism fixing `a₀, a₁, a₂` and sending `a₃, a₄, a₅` to `c₄₅, c₃₅, c₃₄` (found by a
program). -/
def gq (x : Fin 27) : Fin 27 :=
  ([0, 1, 2, 26, 25, 24, 17, 13, 12, 9, 10, 11, 8, 7, 14, 15, 16, 6, 18, 19, 20, 21, 22, 23, 5, 4,
    3] : List (Fin 27)).getD x.val 0

theorem gq_facts : Function.Injective gq ∧ ∀ u v, mt (gq u) (gq v) = mt u v := by
  decide +kernel

theorem linkedF_τ₀_eq : linkedF τ₀ = {{3, 4, 5}, {24, 25, 26}} := by
  decide +kernel

theorem sdiff_mem_linkedF {τ B : Finset (Fin 27)} (hτ : τ.card = 3) (hB : B ∈ bases)
    (h : τ ⊆ B) : B \ τ ∈ linkedF τ := by
  obtain ⟨h6, hd⟩ := mem_bases.1 hB
  rw [linkedF, Finset.mem_filter, Finset.mem_powersetCard]
  refine ⟨⟨fun x hx => ?_, ?_⟩, fun x hx y hy =>
    hd x (Finset.mem_sdiff.1 hx).1 y (Finset.mem_sdiff.1 hy).1⟩
  · rw [Finset.mem_sdiff] at hx
    rw [Lset, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hx.2, fun y hy => hd x hx.1 y (h hy)⟩
  · rw [Finset.card_sdiff_of_subset h, h6, hτ]

/-- **The automorphisms are transitive on the bases.** -/
theorem base_transitive {B : Finset (Fin 27)} (hB : B ∈ bases) :
    ∃ h : C ≃g C, B = B₀.image h := by
  obtain ⟨τ, hτB, hτ⟩ := Finset.exists_subset_card_eq (show 3 ≤ B.card by
    rw [(mem_bases.1 hB).1]; decide)
  have ht : τ ∈ triads := mem_triads.2
    ⟨hτ, fun x hx y hy => (mem_bases.1 hB).2 x (hτB hx) y (hτB hy)⟩
  obtain ⟨h, rfl⟩ := triad_transitive ht
  have hB' := image_mem_bases h.symm hB
  have hs : τ₀ ⊆ B.image h.symm := by
    rw [← image_symm h τ₀]
    exact Finset.image_subset_image hτB
  have hm := sdiff_mem_linkedF rfl hB' hs
  have e : B.image h.symm = τ₀ ∪ (B.image h.symm \ τ₀) := (Finset.union_sdiff_of_subset hs).symm
  rw [linkedF_τ₀_eq, Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with hm | hm
  · refine ⟨h, ?_⟩
    rw [← symm_image h B, e, hm]
    rfl
  · refine ⟨(isoOf gq gq_facts.1 gq_facts.2).trans h, ?_⟩
    rw [← symm_image h B, e, hm, ← image_image']
    refine congrArg (Finset.image h) ?_
    change _ = B₀.image gq
    decide +kernel

/-- The opposite base: the lines linked to exactly five of the lines of `B`. -/
def oppB (B : Finset (Fin 27)) : Finset (Fin 27) := levF 5 B

theorem bidisc_oppB {B : Finset (Fin 27)} (hB : B ∈ bases) : Bidisc C B (oppB B) := by
  obtain ⟨h, rfl⟩ := base_transitive hB
  rw [oppB, levF_image]
  refine Bidisc.image ((bidisc_iff _ _).2 ?_) h
  decide +kernel

theorem eq_oppB {B A : Finset (Fin 27)} (hB : B ∈ bases) (h : Bidisc C B A) : A = oppB B := by
  refine Finset.eq_of_subset_of_card_le (fun y hy => mem_levF.2 ⟨fun hyB =>
    Finset.disjoint_left.1 h.disj hyB hy, ?_⟩) ?_
  · have h1 := ((bidisc_iff _ _).1 h).2.2.2.2 y hy
    have h2 := Finset.card_filter_add_card_filter_not (s := B) (fun x => ¬ C.Adj x y)
    rw [h1, (mem_bases.1 hB).1] at h2
    simp only [not_not] at h2
    simp only [C.adj_comm y]
    omega
  · rw [← h.card_eq, ← (bidisc_oppB hB).card_eq]

/-- **Page 46.** A bibase (« bihexaplet », p. 28 « bitriade », a double-six): twelve lines on
which the graph is bidiscrete, its two halves having six elements. -/
def IsBibase (X : Finset (Fin 27)) : Prop :=
  ∃ A A', Bidisc C A A' ∧ A.card = 6 ∧ A ∪ A' = X

/-- The bibases of the cubic graph. -/
noncomputable def bibases : Finset (Finset (Fin 27)) := by
  classical exact Finset.univ.filter IsBibase

theorem mem_bibases {X : Finset (Fin 27)} : X ∈ bibases ↔ IsBibase X := by
  classical
  rw [bibases, Finset.mem_filter, and_iff_right (Finset.mem_univ X)]

/-- Every base `B` lies in exactly one bibase, `B ∪ oppB B`. -/
theorem bibases_above {B : Finset (Fin 27)} (hB : B ∈ bases) (X : Finset (Fin 27)) :
    X ∈ bibases ∧ B ⊆ X ↔ X = B ∪ oppB B := by
  constructor
  · rintro ⟨hX, hBX⟩
    obtain ⟨A, A', h, h6, rfl⟩ := mem_bibases.1 hX
    rcases h.discrete_sub hBX (mem_bases.1 hB).2 with hs | hs | hs
    · obtain rfl := Finset.eq_of_subset_of_card_le hs (by rw [h6, (mem_bases.1 hB).1])
      rw [eq_oppB hB h]
    · obtain rfl := Finset.eq_of_subset_of_card_le hs
        (by rw [← h.card_eq, h6, (mem_bases.1 hB).1])
      rw [eq_oppB hB h.symm, Finset.union_comm]
    · rw [(mem_bases.1 hB).1] at hs
      omega
  · rintro rfl
    exact ⟨mem_bibases.2 ⟨B, oppB B, bidisc_oppB hB, (mem_bases.1 hB).1, rfl⟩,
      Finset.subset_union_left⟩

/-- **Pages 28 and 29.** There are `36` bibases (« bitriades » on p. 28, « bibases » on p. 29): the
double-sixes. -/
@[montpellier "74, 28, 29"]
theorem card_bibases : bibases.card = 36 := by
  have h := Finset.card_mul_eq_card_mul (s := bases) (t := bibases) (r := fun B X => B ⊆ X)
    (m := 1) (n := 2) (fun B hB => ?_) (fun X hX => ?_)
  · rw [card_bases] at h
    omega
  · change (bibases.filter (B ⊆ ·)).card = 1
    refine Finset.card_eq_one.2 ⟨B ∪ oppB B, Finset.ext fun X => ?_⟩
    rw [Finset.mem_filter, Finset.mem_singleton]
    exact bibases_above hB X
  · change (bases.filter (· ⊆ X)).card = 2
    obtain ⟨A, A', h, h6, rfl⟩ := mem_bibases.1 hX
    have h6' : A'.card = 6 := h.card_eq ▸ h6
    have hne : A ≠ A' := fun e => by
      have hd := h.disj
      rw [← e, Finset.disjoint_self_iff_empty] at hd
      rw [hd] at h6
      exact absurd h6 (by decide)
    refine Finset.card_eq_two.2 ⟨A, A', hne, Finset.ext fun B => ?_⟩
    rw [Finset.mem_filter, mem_bases, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hB, hd⟩, hs⟩
      rcases h.discrete_sub hs hd with hs | hs | hs
      · exact Or.inl (Finset.eq_of_subset_of_card_le hs (by rw [h6, hB]))
      · exact Or.inr (Finset.eq_of_subset_of_card_le hs (by rw [h6', hB]))
      · omega
    · rintro (rfl | rfl)
      · exact ⟨⟨h6, h.left⟩, Finset.subset_union_left⟩
      · exact ⟨⟨h6', h.right⟩, Finset.subset_union_right⟩

/-! ## Pages 46–47: the hexagons of triads -/

/-- **Page 46.** Two triads are linked when they are disjoint and their union is discrete. -/
def Linked (τ σ : Finset (Fin 27)) : Prop :=
  Disjoint τ σ ∧ ∀ x ∈ τ ∪ σ, ∀ y ∈ τ ∪ σ, ¬ C.Adj x y

/-- **Page 46, margin.** Two triads are opposite when every element of one is linked to every
element of the other. -/
def Opp (τ σ : Finset (Fin 27)) : Prop := ∀ x ∈ τ, ∀ y ∈ σ, C.Adj x y

theorem Linked.symm {τ σ : Finset (Fin 27)} (h : Linked τ σ) : Linked σ τ :=
  ⟨h.1.symm, by rw [Finset.union_comm]; exact h.2⟩

theorem Linked.image {τ σ : Finset (Fin 27)} (h : Linked τ σ) (f : C ≃g C) :
    Linked (τ.image f) (σ.image f) := by
  refine ⟨(Finset.disjoint_image f.injective).2 h.1, ?_⟩
  rw [← Finset.image_union]
  simp only [Finset.forall_mem_image, f.map_adj_iff]
  exact h.2

theorem Opp.image {τ σ : Finset (Fin 27)} (h : Opp τ σ) (f : C ≃g C) :
    Opp (τ.image f) (σ.image f) := by
  unfold Opp
  simp only [Finset.forall_mem_image, f.map_adj_iff]
  exact h

/-- **Page 46.** Two triads are linked if and only if they are disjoint and their union is a
base. -/
@[montpellier "74, 46"]
theorem linked_iff_base {τ σ : Finset (Fin 27)} (hτ : τ ∈ triads) (hσ : σ ∈ triads) :
    Linked τ σ ↔ Disjoint τ σ ∧ τ ∪ σ ∈ bases := by
  rw [mem_triads] at hτ hσ
  rw [mem_bases]
  exact ⟨fun h => ⟨h.1, by rw [Finset.card_union_of_disjoint h.1, hτ.1, hσ.1], h.2⟩,
    fun h => ⟨h.1, h.2.2⟩⟩

/-- Six triads: `a₀a₁a₂`, `c₃₄c₃₅c₄₅`, `b₀b₁b₂`, `b₃b₄b₅`, `c₀₁c₀₂c₁₂`, `a₃a₄a₅`, in the order of
the hexagon of p. 29. -/
def hexT : Fin 6 → Finset (Fin 27) :=
  ![{0, 1, 2}, {24, 25, 26}, {6, 7, 8}, {9, 10, 11}, {12, 13, 17}, {3, 4, 5}]

theorem hexT_mem : ∀ i, hexT i ∈ triads := by
  simp only [mem_triads]
  decide +kernel

theorem hexT_inj : Function.Injective hexT := by
  decide +kernel

theorem hexT_linked : ∀ i, linkedF (hexT i) = {hexT (i + 1), hexT (i + 5)} := by
  decide +kernel

theorem hexT_opp : ∀ i, levF 3 (hexT i) = hexT (i + 3) := by
  decide +kernel

theorem hexT_bid : ∀ i, (((levF 2 (hexT i)).powersetCard 3).filter fun σ => BidB (hexT i) σ) =
    {hexT (i + 2), hexT (i + 4)} := by
  decide +kernel

/-- The hexagon of triads moved by an automorphism. -/
def hex (h : C ≃g C) (i : Fin 6) : Finset (Fin 27) := (hexT i).image h

theorem hex_mem (h : C ≃g C) (i : Fin 6) : hex h i ∈ triads := image_mem_triads h (hexT_mem i)

theorem hex_inj (h : C ≃g C) : Function.Injective (hex h) := fun _ _ e =>
  hexT_inj (Finset.image_injective h.injective e)

theorem exists_hex {τ : Finset (Fin 27)} (hτ : τ ∈ triads) : ∃ h, τ = hex h 0 :=
  triad_transitive hτ

theorem hexT_linked_iff (i : Fin 6) {σ : Finset (Fin 27)} (hσ : σ ∈ triads) :
    Linked (hexT i) σ ↔ σ = hexT (i + 1) ∨ σ = hexT (i + 5) := by
  have e : σ ∈ linkedF (hexT i) ↔ σ = hexT (i + 1) ∨ σ = hexT (i + 5) := by
    rw [hexT_linked, Finset.mem_insert, Finset.mem_singleton]
  rw [← e]
  constructor
  · intro h
    rw [linkedF, Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨fun x hx => ?_, (mem_triads.1 hσ).1⟩, (mem_triads.1 hσ).2⟩
    rw [Lset, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, fun hx' => Finset.disjoint_left.1 h.1 hx' hx, fun y hy =>
      h.2 x (Finset.mem_union_right _ hx) y (Finset.mem_union_left _ hy)⟩
  · intro h
    obtain ⟨-, hdis, hst, hss⟩ := mem_linkedF h
    refine ⟨hdis, fun x hx y hy => ?_⟩
    rcases Finset.mem_union.1 hx with hx | hx <;> rcases Finset.mem_union.1 hy with hy | hy
    · exact (mem_triads.1 (hexT_mem i)).2 x hx y hy
    · exact fun h => hst y hy x hx h.symm
    · exact hst x hx y hy
    · exact hss x hx y hy

theorem opp_iff {τ σ : Finset (Fin 27)} (hτ : τ ∈ triads) (hσ : σ ∈ triads) (h3 :
    (levF 3 τ).card = 3) : Opp τ σ ↔ σ = levF 3 τ := by
  constructor
  · intro h
    refine Finset.eq_of_subset_of_card_le (fun y hy => mem_levF.2 ⟨fun hy' =>
      C.irrefl (h y hy' y hy), ?_⟩) (by rw [h3, (mem_triads.1 hσ).1])
    rw [Finset.filter_true_of_mem fun x hx => (h x hx y hy).symm, (mem_triads.1 hτ).1]
  · rintro rfl x hx y hy
    have h := (mem_levF.1 hy).2
    rw [← (mem_triads.1 hτ).1, Finset.card_filter_eq_iff] at h
    exact (h x hx).symm

theorem hexT_opp_iff (i : Fin 6) {σ : Finset (Fin 27)} (hσ : σ ∈ triads) :
    Opp (hexT i) σ ↔ σ = hexT (i + 3) := by
  rw [opp_iff (hexT_mem i) hσ (by rw [hexT_opp]; exact (mem_triads.1 (hexT_mem _)).1), hexT_opp]

theorem hexT_bid_iff (i : Fin 6) {σ : Finset (Fin 27)} (hσ : σ ∈ triads) :
    Bidisc C (hexT i) σ ↔ σ = hexT (i + 2) ∨ σ = hexT (i + 4) := by
  rw [← Finset.mem_singleton (a := hexT (i + 4)), ← Finset.mem_insert, ← hexT_bid,
    Finset.mem_filter, Finset.mem_powersetCard, bidisc_iff]
  refine ⟨fun h => ⟨⟨fun y hy => mem_levF.2 ⟨fun hy' => Finset.disjoint_left.1 h.1 hy' hy, ?_⟩,
    (mem_triads.1 hσ).1⟩, h⟩, fun h => h.2⟩
  have h1 := h.2.2.2.2 y hy
  have h2 := Finset.card_filter_add_card_filter_not (s := hexT i) (fun x => ¬ C.Adj x y)
  rw [h1, (mem_triads.1 (hexT_mem i)).1] at h2
  simp only [not_not] at h2
  simp only [C.adj_comm y]
  omega

theorem hex_rel {R : Finset (Fin 27) → Finset (Fin 27) → Prop}
    (hR : ∀ (f : C ≃g C) τ σ, R τ σ → R (τ.image f) (σ.image f)) {i j k : Fin 6}
    (h0 : ∀ {σ}, σ ∈ triads → (R (hexT i) σ ↔ σ = hexT j ∨ σ = hexT k)) (h : C ≃g C)
    {σ : Finset (Fin 27)} (hσ : σ ∈ triads) :
    R (hex h i) σ ↔ σ = hex h j ∨ σ = hex h k := by
  have e : ∀ l, σ = hex h l ↔ σ.image h.symm = hexT l := fun l =>
    ⟨fun e => by rw [e, hex, image_symm], fun e => by rw [hex, ← e, symm_image]⟩
  rw [e, e, ← h0 (image_mem_triads h.symm hσ)]
  constructor
  · intro hr
    have := hR h.symm _ _ hr
    rwa [hex, image_symm] at this
  · intro hr
    have := hR h _ _ hr
    rwa [symm_image] at this

theorem linked_hex (h : C ≃g C) (i : Fin 6) {σ : Finset (Fin 27)} (hσ : σ ∈ triads) :
    Linked (hex h i) σ ↔ σ = hex h (i + 1) ∨ σ = hex h (i + 5) :=
  hex_rel (fun f _ _ hl => hl.image f) (hexT_linked_iff i) h hσ

theorem opp_hex (h : C ≃g C) (i : Fin 6) {σ : Finset (Fin 27)} (hσ : σ ∈ triads) :
    Opp (hex h i) σ ↔ σ = hex h (i + 3) :=
  (hex_rel (fun f _ _ hl => hl.image f)
    (fun {_} hs => (hexT_opp_iff i hs).trans (or_self_iff).symm) h hσ).trans or_self_iff

theorem bid_hex (h : C ≃g C) (i : Fin 6) {σ : Finset (Fin 27)} (hσ : σ ∈ triads) :
    Bidisc C (hex h i) σ ↔ σ = hex h (i + 2) ∨ σ = hex h (i + 4) :=
  hex_rel (fun f _ _ hl => hl.image f) (hexT_bid_iff i) h hσ

/-- **Page 46.** The set `Tri` of the triads, with the graph structure of the « linked » triads. -/
def triGraph : SimpleGraph {τ // τ ∈ triads} where
  Adj τ σ := Linked τ.val σ.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun ⟨τ, hτ⟩ h => by
    have h0 : τ = ∅ := (Finset.disjoint_self_iff_empty _).1 h.1
    have := (mem_triads.1 hτ).1
    rw [h0] at this
    exact absurd this (by decide)⟩

theorem cycle6_adj : ∀ i j : Fin 6, (SimpleGraph.cycleGraph 6).Adj i j ↔ j = i + 1 ∨ j = i + 5 := by
  decide

/-- The hexagon `hex h` as an embedding of the `6`-cycle in the graph of triads. -/
def hexE (h : C ≃g C) : SimpleGraph.cycleGraph 6 ↪g triGraph where
  toFun i := ⟨hex h i, hex_mem h i⟩
  inj' _ _ e := hex_inj h (Subtype.ext_iff.1 e)
  map_rel_iff' {i j} := by
    change Linked (hex h i) (hex h j) ↔ _
    rw [linked_hex h i (hex_mem h j), cycle6_adj, (hex_inj h).eq_iff, (hex_inj h).eq_iff]

theorem exists_hexE (τ : {τ // τ ∈ triads}) : ∃ h, τ = hexE h 0 := by
  obtain ⟨τ, hτ⟩ := τ
  obtain ⟨h, hh⟩ := exists_hex hτ
  exact ⟨h, Subtype.ext hh⟩

theorem reachable_hex (h : C ≃g C) (i : Fin 6) (σ : {τ // τ ∈ triads}) :
    triGraph.Reachable (hexE h i) σ ↔ ∃ j, σ = hexE h j := by
  constructor
  · rintro ⟨w⟩
    suffices H : ∀ {τ σ : {τ // τ ∈ triads}}, triGraph.Walk τ σ → (∃ i, τ = hexE h i) →
        ∃ j, σ = hexE h j from H w ⟨i, rfl⟩
    intro τ σ w
    induction w with
    | nil => exact fun h => h
    | cons ha _ ih =>
      rintro ⟨k, rfl⟩
      refine ih ?_
      rcases (linked_hex h k (Subtype.property _)).1 ha with e | e
      exacts [⟨_, Subtype.ext e⟩, ⟨_, Subtype.ext e⟩]
  · rintro ⟨j, rfl⟩
    exact (SimpleGraph.preconnected_cycleGraph i j).map (hexE h).toHom

/-- **Page 46, Proposition (1).** The connected components of the graph of triads are hexagons:
the graph of « linked » triads is a disjoint sum of hexagons. -/
@[montpellier "74, 46"]
theorem page46_1 (c : triGraph.ConnectedComponent) :
    Nonempty (SimpleGraph.cycleGraph 6 ≃g triGraph.induce c.supp) := by
  induction c using SimpleGraph.ConnectedComponent.ind with | _ τ
  obtain ⟨h, rfl⟩ := exists_hexE τ
  have hr : Set.range (hexE h) = (triGraph.connectedComponentMk (hexE h 0)).supp := by
    ext σ
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq,
      SimpleGraph.reachable_comm, reachable_hex]
    exact ⟨fun ⟨j, e⟩ => ⟨j, e.symm⟩, fun ⟨j, e⟩ => ⟨j, e.symm⟩⟩
  rw [← hr]
  exact ⟨⟨Equiv.ofInjective _ (hexE h).injective, (hexE h).map_adj_iff⟩⟩

/-- **Page 46, margin; pages 25, 66.** There are `120` hexagons of triads. -/
@[montpellier "74, 25, 46"]
theorem card_hexagons : Nat.card triGraph.ConnectedComponent = 120 := by
  have h : Nat.card {τ // τ ∈ triads} = 720 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe, card_triads]
  have : Fintype triGraph.ConnectedComponent := Fintype.ofFinite _
  rw [Nat.card_congr triGraph.verticesEquivSigmaConnectedComponent, Nat.card_sigma,
    Finset.sum_congr rfl fun c _ => (show Nat.card c.supp = 6 from by
      obtain ⟨e⟩ := page46_1 c
      rw [← Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, Fintype.card_fin]),
    Finset.sum_const, Finset.card_univ, smul_eq_mul] at h
  rw [Nat.card_eq_fintype_card]
  omega

theorem bidisc_comm {τ σ : Finset (Fin 27)} : Bidisc C τ σ ↔ Bidisc C σ τ :=
  ⟨Bidisc.symm, Bidisc.symm⟩

/-- **Page 46, Proposition (2).** Two triads are opposite (every element of one linked to every
element of the other) if and only if they are opposite vertices of one hexagon of triads; and
every triad has exactly one opposite triad. -/
@[montpellier "74, 46"]
theorem page46_2 : (∀ τ σ : {τ // τ ∈ triads}, Opp τ.val σ.val ↔
      ∃ f : SimpleGraph.cycleGraph 6 ↪g triGraph, f 0 = τ ∧ f 3 = σ) ∧
    ∀ τ ∈ triads, ∃! σ, σ ∈ triads ∧ Opp τ σ := by
  constructor
  · intro τ σ
    constructor
    · obtain ⟨h, rfl⟩ := exists_hexE τ
      exact fun ho => ⟨hexE h, rfl, Subtype.ext ((opp_hex h 0 (Subtype.property _)).1 ho).symm⟩
    · rintro ⟨f, rfl, rfl⟩
      obtain ⟨h, hh⟩ := exists_hexE (f 0)
      have step : ∀ i k, f i = hexE h k → f (i + 1) = hexE h (k + 1) ∨ f (i + 1) = hexE h (k + 5) :=
        fun i k e => by
          have ha : triGraph.Adj (f i) (f (i + 1)) :=
            f.map_adj_iff.2 ((cycle6_adj _ _).2 (Or.inl rfl))
          rw [e] at ha
          exact ((linked_hex h k (Subtype.property _)).1 ha).imp Subtype.ext Subtype.ext
      have ne : ∀ i j, i ≠ j → f i ≠ f j := fun i j h e => h (f.injective e)
      have goal : f 3 = hexE h 3 := by
        rcases step 0 0 hh with h1 | h1
        · have h2 := (step 1 1 h1).resolve_right fun e => ne 2 0 (by decide) (e.trans hh.symm)
          exact (step 2 2 h2).resolve_right fun e => ne 3 1 (by decide) (e.trans h1.symm)
        · have h2 := (step 1 5 h1).resolve_left fun e => ne 2 0 (by decide) (e.trans hh.symm)
          exact (step 2 4 h2).resolve_left fun e => ne 3 1 (by decide) (e.trans h1.symm)
      rw [hh, goal]
      exact (opp_hex h 0 (hex_mem h 3)).2 rfl
  · intro τ hτ
    obtain ⟨h, rfl⟩ := exists_hex hτ
    exact ⟨hex h 3, ⟨hex_mem h 3, (opp_hex h 0 (hex_mem h 3)).2 rfl⟩,
      fun σ hσ => (opp_hex h 0 hσ.1).1 hσ.2⟩

theorem fin6_a : ∀ j : Fin 6, j = 2 ∨ j = 4 →
    ¬ 0 = j ∧ ¬ (j = 0 + 1 ∨ j = 0 + 5) ∧ ¬ j = 0 + 3 := by
  decide

theorem fin6_b : ∀ j : Fin 6, ¬ 0 = j ∧ ¬ (j = 0 + 1 ∨ j = 0 + 5) ∧ ¬ j = 0 + 3 →
    j = 0 + 2 ∨ j = 0 + 4 := by
  decide

/-- **Pages 46–47, Proposition (3).** Two triads are « biliées » (disjoint, with bidiscrete
union) if and only if they belong to one hexagon and are neither equal, nor linked, nor
opposite; that is, if and only if they are distinct and some triad is linked to both. -/
@[montpellier "74, 46, 47"]
theorem page46_3 (τ σ : {τ // τ ∈ triads}) :
    (Bidisc C τ.val σ.val ↔ triGraph.Reachable τ σ ∧ τ ≠ σ ∧ ¬ Linked τ.val σ.val ∧
      ¬ Opp τ.val σ.val) ∧
    (Bidisc C τ.val σ.val ↔ τ ≠ σ ∧ ∃ ρ, triGraph.Adj ρ τ ∧ triGraph.Adj ρ σ) := by
  obtain ⟨h, rfl⟩ := exists_hexE τ
  have hb := bid_hex h 0 σ.property
  have hl := linked_hex h 0 σ.property
  have ho := opp_hex h 0 σ.property
  change (Bidisc C (hex h 0) σ.val ↔ _ ∧ _ ∧ ¬ Linked (hex h 0) σ.val ∧ ¬ Opp (hex h 0) σ.val) ∧
    (Bidisc C (hex h 0) σ.val ↔ _)
  have hE : ∀ {i j}, hexE h i = hexE h j ↔ i = j := (hexE h).injective.eq_iff
  constructor
  · rw [reachable_hex, hb, hl, ho]
    constructor
    · intro e
      have : ∃ j, σ = hexE h j ∧ (j = 2 ∨ j = 4) :=
        e.elim (fun e => ⟨_, Subtype.ext e, Or.inl rfl⟩) fun e => ⟨_, Subtype.ext e, Or.inr rfl⟩
      obtain ⟨j, rfl, hj⟩ := this
      refine ⟨⟨j, rfl⟩, ?_⟩
      change _ ≠ _ ∧ ¬ (hex h j = _ ∨ hex h j = _) ∧ ¬ hex h j = _
      rw [ne_eq, hE, (hex_inj h).eq_iff, (hex_inj h).eq_iff, (hex_inj h).eq_iff]
      exact fin6_a j hj
    · rintro ⟨⟨j, rfl⟩, hn⟩
      change _ ≠ _ ∧ ¬ (hex h j = _ ∨ hex h j = _) ∧ ¬ hex h j = _ at hn
      change hex h j = _ ∨ hex h j = _
      rw [ne_eq, hE, (hex_inj h).eq_iff, (hex_inj h).eq_iff, (hex_inj h).eq_iff] at hn
      rw [(hex_inj h).eq_iff, (hex_inj h).eq_iff]
      exact fin6_b j hn
  · rw [hb]
    constructor
    · rintro (e | e)
      · obtain rfl : σ = hexE h 2 := Subtype.ext e
        exact ⟨fun e => absurd (hE.1 e) (by decide), hexE h 1, (hexE h).map_adj_iff.2 (by decide),
          (hexE h).map_adj_iff.2 (by decide)⟩
      · obtain rfl : σ = hexE h 4 := Subtype.ext e
        exact ⟨fun e => absurd (hE.1 e) (by decide), hexE h 5, (hexE h).map_adj_iff.2 (by decide),
          (hexE h).map_adj_iff.2 (by decide)⟩
    · rintro ⟨hne, ρ, h1, h2⟩
      have key : ∀ j : Fin 6, triGraph.Adj (hexE h j) σ → j = 1 ∨ j = 5 →
          σ.val = hex h (0 + 2) ∨ σ.val = hex h (0 + 4) := by
        intro j hj hj'
        rcases (linked_hex h j σ.property).1 hj with e | e
        · rcases hj' with rfl | rfl
          exacts [Or.inl e, (hne (Subtype.ext e).symm).elim]
        · rcases hj' with rfl | rfl
          exacts [(hne (Subtype.ext e).symm).elim, Or.inr e]
      rcases (linked_hex h 0 ρ.property).1 h1.symm with e | e
      · obtain rfl : ρ = hexE h 1 := Subtype.ext e
        exact key 1 h2 (Or.inl rfl)
      · obtain rfl : ρ = hexE h 5 := Subtype.ext e
        exact key 5 h2 (Or.inr rfl)

theorem Lset_eq (τ : Finset (Fin 27)) : Lset τ = levF 0 τ := by
  refine Finset.filter_congr fun x _ => ?_
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]

theorem Lset_hex (h : C ≃g C) (i : Fin 6) : Lset (hex h i) = hex h (i + 1) ∪ hex h (i + 5) := by
  have e : ∀ i, levF 0 (hexT i) = hexT (i + 1) ∪ hexT (i + 5) := by
    decide +kernel
  rw [Lset_eq, hex, levF_image, e, Finset.image_union]
  rfl

theorem hex_disj (h : C ≃g C) {i j : Fin 6} (hij : i ≠ j) : Disjoint (hex h i) (hex h j) := by
  have e : ∀ i j : Fin 6, i ≠ j → Disjoint (hexT i) (hexT j) := by
    decide +kernel
  exact (Finset.disjoint_image h.injective).2 (e i j hij)

/-- **Page 47, (4)–(6).** Let `τ', τ''` be the two triads linked to a triad `τ`. Then
`τ' ⊔ τ'' = L(τ)`, and this is a bitriad with canonical decomposition `τ', τ''`; the two triads
« biliées » to `τ` are `L(τ'') ∖ τ`, the opposite of `τ'`, and `L(τ') ∖ τ`, the opposite
of `τ''`. -/
@[montpellier "74, 47"]
theorem page47_6 {τ τ' τ'' : Finset (Fin 27)} (hτ : τ ∈ triads) (hτ' : τ' ∈ triads)
    (hτ'' : τ'' ∈ triads) (h1 : Linked τ τ') (h2 : Linked τ τ'') (hne : τ' ≠ τ'') :
    Lset τ = τ' ∪ τ'' ∧ Bidisc C τ' τ'' ∧ Opp τ' (Lset τ'' \ τ) ∧ Opp τ'' (Lset τ' \ τ) ∧
      ∀ σ ∈ triads, Bidisc C τ σ ↔ σ = Lset τ'' \ τ ∨ σ = Lset τ' \ τ := by
  obtain ⟨h, rfl⟩ := exists_hex hτ
  have e1 : Lset (hex h 1) \ hex h 0 = hex h 2 := by
    rw [Lset_hex, Finset.union_comm]
    exact Finset.union_sdiff_cancel_left (hex_disj h (by decide))
  have e5 : Lset (hex h 5) \ hex h 0 = hex h 4 := by
    rw [Lset_hex]
    exact Finset.union_sdiff_cancel_left (hex_disj h (by decide))
  have b15 : Bidisc C (hex h 1) (hex h 5) := (bid_hex h 1 (hex_mem h 5)).2 (Or.inr rfl)
  have o1 : Opp (hex h 1) (hex h 4) := (opp_hex h 1 (hex_mem h 4)).2 rfl
  have o5 : Opp (hex h 5) (hex h 2) := (opp_hex h 5 (hex_mem h 2)).2 rfl
  rcases (linked_hex h 0 hτ').1 h1 with rfl | rfl <;>
    rcases (linked_hex h 0 hτ'').1 h2 with rfl | rfl
  · exact (hne rfl).elim
  · change _ ∧ _ ∧ Opp (hex h 1) (Lset (hex h 5) \ hex h 0) ∧
      Opp (hex h 5) (Lset (hex h 1) \ hex h 0) ∧ ∀ σ ∈ triads, _ ↔
        σ = Lset (hex h 5) \ hex h 0 ∨ σ = Lset (hex h 1) \ hex h 0
    rw [e1, e5]
    exact ⟨Lset_hex h 0, b15, o1, o5, fun σ hσ => (bid_hex h 0 hσ).trans or_comm⟩
  · change _ ∧ _ ∧ Opp (hex h 5) (Lset (hex h 1) \ hex h 0) ∧
      Opp (hex h 1) (Lset (hex h 5) \ hex h 0) ∧ ∀ σ ∈ triads, _ ↔
        σ = Lset (hex h 1) \ hex h 0 ∨ σ = Lset (hex h 5) \ hex h 0
    rw [e1, e5]
    exact ⟨(Lset_hex h 0).trans (Finset.union_comm _ _), b15.symm, o5, o1,
      fun σ hσ => bid_hex h 0 hσ⟩
  · exact (hne rfl).elim

/-- « Equal or biliées », on the triads. -/
def biRel (τ σ : {τ // τ ∈ triads}) : Prop := τ = σ ∨ Bidisc C τ.val σ.val

theorem biRel_hex (h : C ≃g C) (i : Fin 6) (σ : {τ // τ ∈ triads}) :
    biRel (hexE h i) σ ↔ ∃ j : Fin 6, σ = hexE h j ∧ j.val % 2 = i.val % 2 := by
  have fa : ∀ i j : Fin 6, j.val % 2 = i.val % 2 → i = j ∨ j = i + 2 ∨ j = i + 4 := by decide
  have fb : ∀ i : Fin 6, (i + 2).val % 2 = i.val % 2 ∧ (i + 4).val % 2 = i.val % 2 := by decide
  constructor
  · rintro (rfl | hb)
    · exact ⟨i, rfl, rfl⟩
    · rcases (bid_hex h i σ.property).1 hb with e | e
      exacts [⟨_, Subtype.ext e, (fb i).1⟩, ⟨_, Subtype.ext e, (fb i).2⟩]
  · rintro ⟨j, rfl, hj⟩
    rcases fa i j hj with rfl | hj
    · exact Or.inl rfl
    · exact Or.inr ((bid_hex h i (hex_mem h j)).2 (hj.imp (congrArg _) (congrArg _)))

theorem biRel_equivalence : Equivalence biRel where
  refl _ := Or.inl rfl
  symm h := h.imp Eq.symm Bidisc.symm
  trans {τ σ ρ} h1 h2 := by
    obtain ⟨h, rfl⟩ := exists_hexE τ
    obtain ⟨j, rfl, hj⟩ := (biRel_hex h 0 σ).1 h1
    obtain ⟨k, rfl, hk⟩ := (biRel_hex h j ρ).1 h2
    exact (biRel_hex h 0 _).2 ⟨k, rfl, hk.trans hj⟩

/-- The triads, two « biliées » triads being identified: the triangles of biliées triads. -/
def biSetoid : Setoid {τ // τ ∈ triads} := ⟨biRel, biRel_equivalence⟩

theorem card_biRel (τ : {τ // τ ∈ triads}) : Nat.card {σ // biRel τ σ} = 3 := by
  obtain ⟨h, rfl⟩ := exists_hexE τ
  have e : {j : Fin 6 // j.val % 2 = (0 : Fin 6).val % 2} ≃ {σ // biRel (hexE h 0) σ} :=
    Equiv.ofBijective (fun j => ⟨hexE h j.val, (biRel_hex h 0 _).2 ⟨j.val, rfl, j.property⟩⟩)
      ⟨fun j k e => Subtype.ext ((hexE h).injective (Subtype.ext_iff.1 e)), fun ⟨σ, hσ⟩ => by
        obtain ⟨j, rfl, hj⟩ := (biRel_hex h 0 σ).1 hσ
        exact ⟨⟨j, hj⟩, rfl⟩⟩
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card]
  decide

/-- **Page 47, (7).** For the relation « biliées » the triads form a disjoint sum of triangles:
« equal or biliées » is an equivalence with classes of three elements. There are `240` classes
(the margin's `2 · 120`). The passage to the opposite triads carries biliées triads to biliées
triads, and no triangle to itself; and a hexagon is the union of a triangle and of the opposite
triangle. -/
@[montpellier "74, 47"]
theorem page47_7 : Equivalence biRel ∧ (∀ τ, Nat.card {σ // biRel τ σ} = 3) ∧
    Nat.card (Quotient biSetoid) = 240 ∧
    ∀ τ τ' : {τ // τ ∈ triads}, Opp τ.val τ'.val → ¬ biRel τ τ' ∧
      (∀ σ σ' : {τ // τ ∈ triads}, Opp σ.val σ'.val → biRel τ σ → biRel τ' σ') ∧
      ∀ σ, triGraph.Reachable τ σ ↔ biRel τ σ ∨ biRel τ' σ := by
  refine ⟨biRel_equivalence, card_biRel, ?_, ?_⟩
  · have h : Nat.card {τ // τ ∈ triads} = 720 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_coe, card_triads]
    have : Fintype (Quotient biSetoid) := Fintype.ofFinite _
    rw [← Nat.card_congr (Equiv.sigmaFiberEquiv (Quotient.mk biSetoid)), Nat.card_sigma,
      Finset.sum_congr rfl fun q _ => (show Nat.card {τ // Quotient.mk biSetoid τ = q} = 3 from by
        induction q using Quotient.ind with | _ τ
        rw [← card_biRel τ]
        refine Nat.card_congr (Equiv.subtypeEquivRight fun σ => ?_)
        exact Quotient.eq.trans ⟨biRel_equivalence.symm, biRel_equivalence.symm⟩),
      Finset.sum_const, Finset.card_univ, smul_eq_mul] at h
    rw [Nat.card_eq_fintype_card]
    omega
  · intro τ τ' ho
    obtain ⟨h, rfl⟩ := exists_hexE τ
    obtain rfl : τ' = hexE h 3 := Subtype.ext ((opp_hex h 0 τ'.property).1 ho)
    have inj : ∀ {i j}, hexE h i = hexE h j → i = j := fun e => (hexE h).injective e
    refine ⟨fun hb => ?_, fun σ σ' ho' hb => ?_, fun σ => ?_⟩
    · obtain ⟨j, hj, hj'⟩ := (biRel_hex h 0 _).1 hb
      rw [← inj hj] at hj'
      exact absurd hj' (by decide)
    · obtain ⟨j, rfl, hj⟩ := (biRel_hex h 0 σ).1 hb
      obtain rfl : σ' = hexE h (j + 3) := Subtype.ext ((opp_hex h j σ'.property).1 ho')
      refine (biRel_hex h 3 _).2 ⟨j + 3, rfl, ?_⟩
      have : ∀ j : Fin 6, j.val % 2 = (0 : Fin 6).val % 2 →
          (j + 3).val % 2 = (3 : Fin 6).val % 2 := by decide
      exact this j hj
    · rw [reachable_hex, biRel_hex, biRel_hex]
      constructor
      · rintro ⟨j, rfl⟩
        have : ∀ j : Fin 6, j.val % 2 = (0 : Fin 6).val % 2 ∨ j.val % 2 = (3 : Fin 6).val % 2 := by
          decide
        exact (this j).imp (fun h => ⟨j, rfl, h⟩) fun h => ⟨j, rfl, h⟩
      · rintro (⟨j, rfl, -⟩ | ⟨j, rfl, -⟩) <;> exact ⟨j, rfl⟩

/-! ## Pages 48–49: the pavé of a triangle of triads, the pavé of a hexagon -/

/-- A triangle of biliées triads is `hex h 0, hex h 2, hex h 4`, for some `h`, in one of the two
orders. -/
theorem exists_hex_triangle {τ₁ τ₂ τ₃ : Finset (Fin 27)} (h1 : τ₁ ∈ triads) (h2 : τ₂ ∈ triads)
    (h3 : τ₃ ∈ triads) (h12 : Bidisc C τ₁ τ₂) (h13 : Bidisc C τ₁ τ₃) (h23 : Bidisc C τ₂ τ₃) :
    ∃ h, τ₁ = hex h 0 ∧ (τ₂ = hex h 2 ∧ τ₃ = hex h 4 ∨ τ₂ = hex h 4 ∧ τ₃ = hex h 2) := by
  obtain ⟨h, rfl⟩ := exists_hex h1
  have nb : ∀ i, ¬ Bidisc C (hex h i) (hex h i) := fun i hb => by
    have ht := (bid_hex h i (hex_mem h i)).1 hb
    rw [(hex_inj h).eq_iff, (hex_inj h).eq_iff] at ht
    clear hb
    revert i
    decide
  refine ⟨h, rfl, ?_⟩
  rcases (bid_hex h 0 h2).1 h12 with rfl | rfl <;> rcases (bid_hex h 0 h3).1 h13 with rfl | rfl
  exacts [(nb _ h23).elim, Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩, (nb _ h23).elim]

theorem hexT_page48 : ∀ x ∈ hexT 0, ∀ y ∈ hexT 2, ∀ z ∈ hexT 4, ¬ C.Adj x y → ¬ C.Adj x z →
    ¬ C.Adj y z := by
  decide +kernel

/-- **Page 48, (8).** Let `τ₁, τ₂, τ₃` be a triangle of biliées triads. If `y ∈ τ₂` and `z ∈ τ₃` are
the elements not linked to `x ∈ τ₁`, then `y` and `z` are not linked. -/
@[montpellier "74, 48"]
theorem page48_8 {τ₁ τ₂ τ₃ : Finset (Fin 27)} (h1 : τ₁ ∈ triads) (h2 : τ₂ ∈ triads)
    (h3 : τ₃ ∈ triads) (h12 : Bidisc C τ₁ τ₂) (h13 : Bidisc C τ₁ τ₃) (h23 : Bidisc C τ₂ τ₃) :
    ∀ x ∈ τ₁, ∀ y ∈ τ₂, ∀ z ∈ τ₃, ¬ C.Adj x y → ¬ C.Adj x z → ¬ C.Adj y z := by
  obtain ⟨h, rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := exists_hex_triangle h1 h2 h3 h12 h13 h23
  · simp only [hex, Finset.forall_mem_image, h.map_adj_iff]
    exact fun x hx y hy z hz => hexT_page48 x hx y hy z hz
  · simp only [hex, Finset.forall_mem_image, h.map_adj_iff]
    exact fun x hx y hy z hz hxy hxz hyz => hexT_page48 x hx z hz y hy hxz hxy hyz.symm

theorem paveOf_hex (h : C ≃g C) (i : Fin 6) :
    paveOf (hex h i) = hex h i ∪ hex h (i + 2) ∪ hex h (i + 4) := by
  have e : ∀ i, paveOf (hexT i) = hexT i ∪ hexT (i + 2) ∪ hexT (i + 4) := by
    decide +kernel
  rw [hex, paveOf_image, e, Finset.image_union, Finset.image_union]
  rfl

/-- **Pages 48 (9) and 49 (11).** The union `X` of the three triads of a triangle of biliées triads
is a pavé (« bitriangle »), and it is the only pavé containing one of them. -/
@[montpellier "74, 48, 49"]
theorem page48_9 {τ₁ τ₂ τ₃ : Finset (Fin 27)} (h1 : τ₁ ∈ triads) (h2 : τ₂ ∈ triads)
    (h3 : τ₃ ∈ triads) (h12 : Bidisc C τ₁ τ₂) (h13 : Bidisc C τ₁ τ₃) (h23 : Bidisc C τ₂ τ₃) :
    ∀ X, X ∈ paves ∧ τ₁ ⊆ X ↔ X = τ₁ ∪ τ₂ ∪ τ₃ := by
  have e : paveOf τ₁ = τ₁ ∪ τ₂ ∪ τ₃ := by
    obtain ⟨h, rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := exists_hex_triangle h1 h2 h3 h12 h13 h23
    · exact paveOf_hex h 0
    · exact (paveOf_hex h 0).trans (Finset.union_right_comm _ _ _)
  rw [← e]
  exact page63 τ₁ h1

/-- **Page 49, (11).** Two triads are biliées if and only if they are disjoint and contained in
one pavé. -/
@[montpellier "74, 49"]
theorem page49_11 {τ σ : Finset (Fin 27)} (hτ : τ ∈ triads) (hσ : σ ∈ triads) :
    Bidisc C τ σ ↔ Disjoint τ σ ∧ ∃ X ∈ paves, τ ⊆ X ∧ σ ⊆ X := by
  constructor
  · intro hb
    refine ⟨hb.disj, paveOf τ, ((page63 τ hτ _).2 rfl).1, ((page63 τ hτ _).2 rfl).2, ?_⟩
    obtain ⟨h, rfl⟩ := exists_hex hτ
    rw [paveOf_hex]
    rcases (bid_hex h 0 hσ).1 hb with rfl | rfl
    exacts [Finset.subset_union_right.trans Finset.subset_union_left, Finset.subset_union_right]
  · rintro ⟨hd, X, hX, hτX, hσX⟩
    obtain rfl := (page63 τ hτ X).1 ⟨hX, hτX⟩
    obtain ⟨h, rfl⟩ := exists_hex hτ
    have hs : σ ⊆ levF 2 (hex h 0) := fun x hx =>
      (Finset.mem_union.1 (hσX hx)).resolve_left fun hx' => Finset.disjoint_left.1 hd hx' hx
    have ht : σ.image h.symm ∈ (levF 2 τ₀).powersetCard 3 := by
      refine Finset.mem_powersetCard.2 ⟨?_, (mem_triads.1 (image_mem_triads h.symm hσ)).1⟩
      rw [← image_symm h (levF 2 τ₀), ← levF_image]
      exact Finset.image_subset_image hs
    have key : ((levF 2 τ₀).powersetCard 3).filter (fun s => ∀ x ∈ s, ∀ y ∈ s, ¬ C.Adj x y) =
        {hexT 2, hexT 4} := by
      decide +kernel
    have hm : σ.image h.symm ∈ ((levF 2 τ₀).powersetCard 3).filter
        (fun s => ∀ x ∈ s, ∀ y ∈ s, ¬ C.Adj x y) :=
      Finset.mem_filter.2 ⟨ht, (mem_triads.1 (image_mem_triads h.symm hσ)).2⟩
    rw [key, Finset.mem_insert, Finset.mem_singleton] at hm
    refine (bid_hex h 0 hσ).2 (hm.imp (fun e => ?_) fun e => ?_)
    · rw [← symm_image h σ, e]
      rfl
    · rw [← symm_image h σ, e]
      rfl

/-- `X̃` (p. 49): the lines in none of the triads of a hexagon of triads. -/
noncomputable def rest (c : triGraph.ConnectedComponent) : Finset (Fin 27) := by
  classical exact Finset.univ.filter fun x => ∀ τ ∈ c.supp, x ∉ τ.val

theorem rest_eq (τ : {τ // τ ∈ triads}) :
    rest (triGraph.connectedComponentMk τ) = levF 1 τ.val := by
  classical
  obtain ⟨h, rfl⟩ := exists_hexE τ
  have e : ∀ x, x ∈ levF 1 (hexT 0) ↔ ∀ j, x ∉ hexT j := by
    decide +kernel
  ext x
  obtain ⟨y, rfl⟩ := h.surjective x
  rw [rest, Finset.mem_filter, and_iff_right (Finset.mem_univ _)]
  change _ ↔ h y ∈ levF 1 ((hexT 0).image h)
  rw [levF_image, h.injective.mem_finset_image, e]
  constructor
  · intro H j hj
    refine H (hexE h j) ?_ (Finset.mem_image_of_mem h hj)
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq,
      SimpleGraph.reachable_comm, reachable_hex]
    exact ⟨j, rfl⟩
  · intro H τ hτ hx
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq,
      SimpleGraph.reachable_comm, reachable_hex] at hτ
    obtain ⟨j, rfl⟩ := hτ
    exact H j (h.injective.mem_finset_image.1 hx)

/-- The nine lines `cᵢⱼ`, `i ≤ 2 < j`: the pavé `bit(τ₀)`. -/
def X₀ : Finset (Fin 27) := {14, 15, 16, 18, 19, 20, 21, 22, 23}

theorem X₀_eq : levF 1 τ₀ = X₀ := by
  decide +kernel

theorem X₀_mem : X₀ ∈ paves := by
  refine mem_paves.2 (isPave_of_check ?_)
  decide +kernel

/-- Every pavé contains a triad. -/
theorem exists_triad_sub {X : Finset (Fin 27)} (hX : X ∈ paves) : ∃ τ ∈ triads, τ ⊆ X := by
  obtain ⟨e, hadj, rfl⟩ := mem_paves.1 hX
  have h0 : ({0, 4, 8} : Finset (Fin 9)) ∈ rookTriads := by
    decide +kernel
  have := Finset.mem_image_of_mem (Finset.map e) h0
  rw [← triads_in_pave e hadj, Finset.mem_filter] at this
  exact ⟨_, this⟩

/-- **The automorphisms are transitive on the pavés.** -/
theorem pave_transitive {X : Finset (Fin 27)} (hX : X ∈ paves) : ∃ h : C ≃g C, X = X₀.image h := by
  have key : ∀ X ∈ paves, ∃ h : C ≃g C, X = (paveOf τ₀).image h := fun X hX => by
    obtain ⟨τ, hτ, hs⟩ := exists_triad_sub hX
    obtain ⟨h, rfl⟩ := triad_transitive hτ
    exact ⟨h, by rw [← paveOf_image]; exact (page63 _ hτ X).1 ⟨hX, hs⟩⟩
  obtain ⟨f, hf⟩ := key X₀ X₀_mem
  obtain ⟨g, hg⟩ := key X hX
  refine ⟨f.symm.trans g, ?_⟩
  rw [hf, ← image_image', image_symm, hg]

/-- `bit(τ)` (p. 64) is a pavé. -/
theorem bit_mem {τ : Finset (Fin 27)} (hτ : τ ∈ triads) : levF 1 τ ∈ paves := by
  obtain ⟨h, rfl⟩ := triad_transitive hτ
  rw [levF_image, X₀_eq]
  exact mem_paves.2 (image_isPave h (mem_paves.1 X₀_mem))

/-- **Page 49, (12) a).** The nine lines `X̃` in none of the triads of a hexagon of triads form a
pavé, and the map from the hexagons of triads to the pavés is bijective. -/
@[montpellier "74, 49"]
theorem page49_12 : (∀ c, rest c ∈ paves) ∧ ∀ X ∈ paves, ∃! c, rest c = X := by
  have h1 : ∀ c, rest c ∈ paves := fun c => by
    induction c using SimpleGraph.ConnectedComponent.ind with | _ τ
    rw [rest_eq]
    exact bit_mem τ.property
  have hs : Function.Surjective fun c => (⟨rest c, h1 c⟩ : {X // X ∈ paves}) := by
    rintro ⟨X, hX⟩
    obtain ⟨h, rfl⟩ := pave_transitive hX
    refine ⟨triGraph.connectedComponentMk (hexE h 0), Subtype.ext ?_⟩
    change rest _ = X₀.image h
    rw [rest_eq]
    change levF 1 ((hexT 0).image h) = _
    rw [levF_image]
    exact congrArg _ X₀_eq
  have hb := hs.bijective_of_nat_card_le (by
    rw [card_hexagons, Nat.card_eq_fintype_card, Fintype.card_coe, card_paves])
  refine ⟨h1, fun X hX => ?_⟩
  obtain ⟨c, hc⟩ := hs ⟨X, hX⟩
  exact ⟨c, Subtype.ext_iff.1 hc, fun d hd => hb.1 (Subtype.ext (hd.trans (Subtype.ext_iff.1
    hc).symm))⟩

/-- **Page 65.** The six triads of a hexagon, `τ, τ̄` and `τ', τ'', τ̄', τ̄''`, have the same pavé
`bit`; and only they do. -/
@[montpellier "74, 65"]
theorem page65 (τ σ : {τ // τ ∈ triads}) :
    triGraph.Reachable τ σ ↔ levF 1 τ.val = levF 1 σ.val := by
  rw [← rest_eq, ← rest_eq, ← SimpleGraph.ConnectedComponent.eq]
  refine ⟨congrArg rest, fun h => ?_⟩
  exact (page49_12.2 _ (page49_12.1 _)).unique h rfl

/-! ## Pages 25, 28–29, 69: three disjoint pavés -/

/-- `X₁ = {aᵢ, bᵢ, cᵢⱼ}`, `i, j ≤ 2`. -/
def X₁ : Finset (Fin 27) := {0, 1, 2, 6, 7, 8, 12, 13, 17}

/-- `X₂ = {aᵢ, bᵢ, cᵢⱼ}`, `i, j ≥ 3`. -/
def X₂ : Finset (Fin 27) := {3, 4, 5, 9, 10, 11, 24, 25, 26}

theorem nu_eq {a b c : Fin 27} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (x : Fin 27) :
    (({a, b, c} : Finset (Fin 27)).filter (C.Adj x)).card = nu a b c x := by
  have e : ∀ y, (if C.Adj x y then 1 else 0) = (mt x y).toNat := fun y => by
    by_cases h : mt x y = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true ((adj_iff _ _).2 h)), h]
      rfl
    · rw [ite_eq_right_of_eq_false _ _ (eq_false fun h' => h ((adj_iff _ _).1 h')),
        Bool.eq_false_iff.2 h]
      rfl
  rw [Finset.card_filter, Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert
    (by simp [hbc]), Finset.sum_singleton, e, e, e, nu, add_assoc]

theorem X₀_check : ∀ a ∈ X₁ ∪ X₂, ∀ b ∈ X₁ ∪ X₂, mt a b = false → a ≠ b → ∀ c ∈ X₁ ∪ X₂,
    mt a c = false → mt b c = false → a ≠ c → b ≠ c →
      (∃ x ∈ X₀, nu a b c x = 2) ∨ (a ∈ X₁ ∧ b ∈ X₁ ∧ c ∈ X₁) ∨ (a ∈ X₂ ∧ b ∈ X₂ ∧ c ∈ X₂) := by
  decide +kernel

theorem X₁₂_mem : X₁ ∈ paves ∧ X₂ ∈ paves := by
  refine ⟨mem_paves.2 (isPave_of_check ?_), mem_paves.2 (isPave_of_check ?_)⟩ <;>
    decide +kernel

theorem X_part : Disjoint X₁ X₂ ∧ Disjoint X₀ X₁ ∧ Disjoint X₀ X₂ ∧ X₀ ∪ (X₁ ∪ X₂) =
    Finset.univ ∧ X₁ ≠ X₂ := by
  decide +kernel

/-- The pavés disjoint from `X₀` are `X₁` and `X₂`. -/
theorem disj_X₀ {Y : Finset (Fin 27)} (hY : Y ∈ paves) (hd : Disjoint X₀ Y) :
    Y = X₁ ∨ Y = X₂ := by
  obtain ⟨τ, hτ, hs⟩ := exists_triad_sub hY
  have hY' := (page63 τ hτ Y).1 ⟨hY, hs⟩
  obtain ⟨h3, hdis⟩ := mem_triads.1 hτ
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 h3
  have hm : ∀ y ∈ Y, y ∈ X₁ ∪ X₂ := fun y hy => by
    have := X_part.2.2.2.1.symm ▸ Finset.mem_univ y
    exact (Finset.mem_union.1 this).resolve_left fun h => Finset.disjoint_left.1 hd h hy
  have ha : a ∈ ({a, b, c} : Finset (Fin 27)) := by simp
  have hb : b ∈ ({a, b, c} : Finset (Fin 27)) := by simp
  have hc : c ∈ ({a, b, c} : Finset (Fin 27)) := by simp
  have mf : ∀ {u v}, ¬ C.Adj u v → mt u v = false := fun h =>
    Bool.eq_false_iff.2 fun h' => h ((adj_iff _ _).2 h')
  rcases X₀_check a (hm a (hs ha)) b (hm b (hs hb)) (mf (hdis a ha b hb)) hab c (hm c (hs hc))
    (mf (hdis a ha c hc)) (mf (hdis b hb c hc)) hac hbc with ⟨x, hx, hn⟩ | h | h
  · have hxY : x ∉ Y := fun h => Finset.disjoint_left.1 hd hx h
    refine (hxY ?_).elim
    rw [hY']
    refine Finset.mem_union_right _ (mem_levF.2 ⟨fun h => hxY (hs h), ?_⟩)
    rw [nu_eq hab hac hbc, hn]
  · refine Or.inl (hY'.trans ((page63 _ hτ X₁).1 ⟨X₁₂_mem.1, ?_⟩).symm)
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact h
  · refine Or.inr (hY'.trans ((page63 _ hτ X₂).1 ⟨X₁₂_mem.2, ?_⟩).symm)
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact h

/-- **Page 69, 5).** Let `X` be a pavé. The complement `S ∖ X` contains exactly two pavés
`Y₁, Y₂`, and they form a partition of it. -/
@[montpellier "74, 69"]
theorem page69_5 {X : Finset (Fin 27)} (hX : X ∈ paves) : ∃ Y₁ ∈ paves, ∃ Y₂ ∈ paves,
    Y₁ ≠ Y₂ ∧ Disjoint Y₁ Y₂ ∧ Y₁ ∪ Y₂ = Finset.univ \ X ∧
      ∀ Y ∈ paves, Y ⊆ Finset.univ \ X ↔ Y = Y₁ ∨ Y = Y₂ := by
  obtain ⟨h, rfl⟩ := pave_transitive hX
  have im : ∀ {Y}, Y ∈ paves → Y.image h ∈ paves := fun hY =>
    mem_paves.2 (image_isPave h (mem_paves.1 hY))
  obtain ⟨h12, h01, h02, hu, hne⟩ := X_part
  have hc : X₁.image h ∪ X₂.image h = Finset.univ \ X₀.image h := by
    rw [← Finset.image_univ_of_surjective h.surjective, ← hu, Finset.image_union,
      Finset.union_sdiff_cancel_left, Finset.image_union]
    exact (Finset.disjoint_image h.injective).2 (Finset.disjoint_union_right.2 ⟨h01, h02⟩)
  refine ⟨X₁.image h, im X₁₂_mem.1, X₂.image h, im X₁₂_mem.2,
    fun e => hne (Finset.image_injective h.injective e),
    (Finset.disjoint_image h.injective).2 h12, hc, fun Y hY => ⟨fun hs => ?_, ?_⟩⟩
  · have hd : Disjoint X₀ (Y.image h.symm) := by
      rw [← image_symm h X₀]
      exact (Finset.disjoint_image h.symm.injective).2
        (Finset.disjoint_of_subset_right hs Finset.disjoint_sdiff)
    refine (disj_X₀ (mem_paves.2 (image_isPave h.symm (mem_paves.1 hY))) hd).imp ?_ ?_ <;>
    · intro e
      rw [← e, symm_image]
  · rw [← hc]
    rintro (rfl | rfl)
    exacts [Finset.subset_union_left, Finset.subset_union_right]

/-- The sets of three mutually disjoint pavés (« trois-neufs », p. 29). By `page49_12` they
correspond to the sets of three hexagons of triads whose pavés `X̃` are mutually disjoint (the
« trihexagones » of pp. 25 and 28; the dictionary of p. 29 has « trihexatriades ↔ triples de
bitriangles »). -/
noncomputable def trihexagons : Finset (Finset (Finset (Fin 27))) :=
  (paves.powersetCard 3).filter fun T => ∀ X ∈ T, ∀ Y ∈ T, X ≠ Y → Disjoint X Y

/-- **Pages 25, 28, 29.** There are `40` trihexagons (« trois-neufs »): every pavé lies in exactly
one. -/
@[montpellier "74, 25, 28, 29"]
theorem card_trihexagons : trihexagons.card = 40 ∧
    ∀ X ∈ paves, (trihexagons.filter (X ∈ ·)).card = 1 := by
  have h1 : ∀ X ∈ paves, (trihexagons.filter (X ∈ ·)).card = 1 := by
    intro X hX
    obtain ⟨Y₁, h1, Y₂, h2, hne, hd, hu, hY⟩ := page69_5 hX
    have d1 : Disjoint X Y₁ := (Finset.disjoint_of_subset_right
      ((hY Y₁ h1).2 (Or.inl rfl)) Finset.disjoint_sdiff)
    have d2 : Disjoint X Y₂ := (Finset.disjoint_of_subset_right
      ((hY Y₂ h2).2 (Or.inr rfl)) Finset.disjoint_sdiff)
    have ne : ∀ {Y Z}, Y ∈ paves → Disjoint Y Z → Y ≠ Z := fun hY hd e => by
      rw [← e, Finset.disjoint_self_iff_empty] at hd
      have := card_of_isPave (mem_paves.1 hY)
      rw [hd] at this
      exact absurd this (by decide)
    refine Finset.card_eq_one.2 ⟨{X, Y₁, Y₂}, Finset.ext fun T => ?_⟩
    have c3 : ({X, Y₁, Y₂} : Finset (Finset (Fin 27))).card = 3 :=
      Finset.card_eq_three.2 ⟨X, Y₁, Y₂, ne hX d1, ne hX d2, hne, rfl⟩
    rw [Finset.mem_filter, trihexagons, Finset.mem_filter, Finset.mem_powersetCard,
      Finset.mem_singleton]
    constructor
    · rintro ⟨⟨⟨hs, h3⟩, hT⟩, hXT⟩
      refine Finset.eq_of_subset_of_card_le (fun Y hYT => ?_) (by rw [c3, h3])
      rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
      by_cases e : Y = X
      · exact Or.inl e
      · refine Or.inr ((hY Y (hs hYT)).1 fun y hy => Finset.mem_sdiff.2 ⟨Finset.mem_univ _, ?_⟩)
        exact fun hy' => Finset.disjoint_left.1 (hT Y hYT X hXT e) hy hy'
    · rintro rfl
      refine ⟨⟨⟨?_, c3⟩, ?_⟩, Finset.mem_insert_self _ _⟩
      · simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
        exact ⟨hX, h1, h2⟩
      · intro Y hY Z hZ hYZ
        simp only [Finset.mem_insert, Finset.mem_singleton] at hY hZ
        rcases hY with rfl | rfl | rfl <;> rcases hZ with rfl | rfl | rfl
        exacts [(hYZ rfl).elim, d1, d2, d1.symm, (hYZ rfl).elim, hd, d2.symm, hd.symm,
          (hYZ rfl).elim]
  refine ⟨?_, h1⟩
  have h := Finset.card_mul_eq_card_mul (s := paves) (t := trihexagons) (r := fun X T => X ∈ T)
    (m := 1) (n := 3) h1 (fun T hT => ?_)
  · rw [card_paves] at h
    omega
  · rw [trihexagons, Finset.mem_filter, Finset.mem_powersetCard] at hT
    change (paves.filter (· ∈ T)).card = 3
    rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hT.1.1, hT.1.2]

end Grothendieck.Folder74Hexagons
