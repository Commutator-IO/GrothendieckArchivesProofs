/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.Combinatorics.Folder74Counts
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import LeanPool.TwentySevenLines.Hexagons
import Grothendieck.Attr
import LeanPool.TwentySevenLines.TrihedralTriples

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
* lean-pool, `LeanPool.TwentySevenLines` (the proofs taken from there)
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

/-- `Bidisc` is lean-pool's `SkewMatched`. -/
theorem iff_skewMatched : Bidisc G A A' ↔ LeanPool.TwentySevenLines.SkewMatched G A A' :=
  ⟨fun h => ⟨h.disj, h.left, h.right, h.lr, h.rl⟩,
    fun h => ⟨h.disj, h.left, h.right, h.lr, h.rl⟩⟩

theorem symm (h : Bidisc G A A') : Bidisc G A' A where
  disj := h.disj.symm
  left := h.right
  right := h.left
  lr x hx := by simpa only [G.adj_comm x] using h.rl x hx
  rl y hy := by simpa only [G.adj_comm _ y] using h.lr y hy

theorem card_eq (h : Bidisc G A A') : A.card = A'.card :=
  (iff_skewMatched.1 h).card_eq

variable [DecidableEq V]

/-- A discrete part of a bidiscrete graph lies in one of the two halves, or is a doublet. -/
theorem discrete_sub (h : Bidisc G A A') {D : Finset V} (hD : D ⊆ A ∪ A')
    (hd : ∀ x ∈ D, ∀ y ∈ D, ¬ G.Adj x y) : D ⊆ A ∨ D ⊆ A' ∨ D.card = 2 :=
  (iff_skewMatched.1 h).independent_subset hD hd

theorem card_union (h : Bidisc G A A') : (A ∪ A').card = 2 * A.card := by
  rw [Finset.card_union_of_disjoint h.disj, ← h.card_eq, two_mul]

theorem half_eq (h : Bidisc G A A') (h' : Bidisc G B B') (e : A ∪ A' = B ∪ B') (hB : B ⊆ A) :
    B = A ∧ B' = A' :=
  (iff_skewMatched.1 h).half_eq (iff_skewMatched.1 h') e hB

/-- The decomposition is unique unless `card A = 2`. -/
theorem unique (h : Bidisc G A A') (h' : Bidisc G B B') (e : A ∪ A' = B ∪ B')
    (h2 : A.card ≠ 2) : B = A ∧ B' = A' ∨ B = A' ∧ B' = A :=
  (iff_skewMatched.1 h).unique (iff_skewMatched.1 h') e h2

/-- When `card A = 2` there is another decomposition. -/
theorem exists_other (h : Bidisc G A A') (h2 : A.card = 2) :
    ∃ B B', Bidisc G B B' ∧ B ∪ B' = A ∪ A' ∧ B ≠ A ∧ B ≠ A' := by
  simp only [iff_skewMatched]
  exact (iff_skewMatched.1 h).exists_other h2

/-- An isomorphism carries a bidiscrete decomposition to one. -/
theorem image (h : Bidisc G A A') (f : G ≃g G) : Bidisc G (A.image f) (A'.image f) :=
  iff_skewMatched.2 ((iff_skewMatched.1 h).image f)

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
    (X.image f).image g = X.image (f.trans g) :=
  LeanPool.TwentySevenLines.image_image' f g X

theorem image_symm (f : C ≃g C) (X : Finset (Fin 27)) : (X.image f).image f.symm = X :=
  LeanPool.TwentySevenLines.image_symm f X

theorem symm_image (f : C ≃g C) (X : Finset (Fin 27)) : (X.image f.symm).image f = X :=
  image_symm f.symm X

theorem image_mem_triads (f : C ≃g C) {τ : Finset (Fin 27)} (h : τ ∈ triads) :
    τ.image f ∈ triads :=
  LeanPool.TwentySevenLines.image_mem_skewTriples f h

/-- The lines outside `τ` linked to exactly `k` lines of `τ`. -/
def levF (k : ℕ) (τ : Finset (Fin 27)) : Finset (Fin 27) :=
  Finset.univ.filter fun x => x ∉ τ ∧ (τ.filter (C.Adj x)).card = k

theorem mem_levF {k : ℕ} {τ : Finset (Fin 27)} {x : Fin 27} :
    x ∈ levF k τ ↔ x ∉ τ ∧ (τ.filter (C.Adj x)).card = k := by
  rw [levF, Finset.mem_filter, and_iff_right (Finset.mem_univ x)]

theorem levF_image (h : C ≃g C) (k : ℕ) (τ : Finset (Fin 27)) :
    levF k (τ.image h) = (levF k τ).image h :=
  LeanPool.TwentySevenLines.levelSet_image h k τ

/-- A finite form of `Bidisc` on the lines. -/
def BidB (A A' : Finset (Fin 27)) : Prop :=
  Disjoint A A' ∧ (∀ x ∈ A, ∀ y ∈ A, ¬ C.Adj x y) ∧ (∀ x ∈ A', ∀ y ∈ A', ¬ C.Adj x y) ∧
    (∀ x ∈ A, (A'.filter fun y => ¬ C.Adj x y).card = 1) ∧
      ∀ y ∈ A', (A.filter fun x => ¬ C.Adj x y).card = 1

instance : DecidableRel BidB := fun A A' => by unfold BidB; infer_instance

theorem bidisc_iff (A A' : Finset (Fin 27)) : Bidisc C A A' ↔ BidB A A' :=
  Bidisc.iff_skewMatched.trans (LeanPool.TwentySevenLines.skewMatched_iff A A')

/-! ## The 36 double-sixes -/

/-- The base `{a₀, …, a₅}`. -/
def B₀ : Finset (Fin 27) := {0, 1, 2, 3, 4, 5}

theorem B₀_mem : B₀ ∈ bases :=
  LeanPool.TwentySevenLines.baseSix_mem

/-- An automorphism fixing `a₀, a₁, a₂` and sending `a₃, a₄, a₅` to `c₄₅, c₃₅, c₃₄` (found by a
program). -/
def gq (x : Fin 27) : Fin 27 :=
  ([0, 1, 2, 26, 25, 24, 17, 13, 12, 9, 10, 11, 8, 7, 14, 15, 16, 6, 18, 19, 20, 21, 22, 23, 5, 4,
    3] : List (Fin 27)).getD x.val 0

theorem gq_facts : Function.Injective gq ∧ ∀ u v, mt (gq u) (gq v) = mt u v :=
  LeanPool.TwentySevenLines.sixSwap_facts

theorem linkedF_τ₀_eq : linkedF τ₀ = {{3, 4, 5}, {24, 25, 26}} :=
  LeanPool.TwentySevenLines.skewExtensions_baseTriple_eq

theorem sdiff_mem_linkedF {τ B : Finset (Fin 27)} (hτ : τ.card = 3) (hB : B ∈ bases)
    (h : τ ⊆ B) : B \ τ ∈ linkedF τ :=
  LeanPool.TwentySevenLines.sdiff_mem_skewExtensions hτ hB h

/-- **The automorphisms are transitive on the bases.** -/
theorem base_transitive {B : Finset (Fin 27)} (hB : B ∈ bases) :
    ∃ h : C ≃g C, B = B₀.image h :=
  LeanPool.TwentySevenLines.exists_iso_six hB

/-- The opposite base: the lines linked to exactly five of the lines of `B`. -/
def oppB (B : Finset (Fin 27)) : Finset (Fin 27) := levF 5 B

theorem bidisc_oppB {B : Finset (Fin 27)} (hB : B ∈ bases) : Bidisc C B (oppB B) :=
  Bidisc.iff_skewMatched.2 (LeanPool.TwentySevenLines.skewMatched_oppositeSix hB)

theorem eq_oppB {B A : Finset (Fin 27)} (hB : B ∈ bases) (h : Bidisc C B A) : A = oppB B :=
  LeanPool.TwentySevenLines.eq_oppositeSix hB (Bidisc.iff_skewMatched.1 h)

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

private theorem bibases_eq : bibases = LeanPool.TwentySevenLines.doubleSixes := by
  ext X
  rw [mem_bibases, LeanPool.TwentySevenLines.mem_doubleSixes, IsBibase]
  simp only [Bidisc.iff_skewMatched]
  rfl

/-- Every base `B` lies in exactly one bibase, `B ∪ oppB B`. -/
theorem bibases_above {B : Finset (Fin 27)} (hB : B ∈ bases) (X : Finset (Fin 27)) :
    X ∈ bibases ∧ B ⊆ X ↔ X = B ∪ oppB B := by
  rw [bibases_eq]
  exact LeanPool.TwentySevenLines.doubleSix_containing_iff hB X

/-- **Pages 28 and 29.** There are `36` bibases (« bitriades » on p. 28, « bibases » on p. 29): the
double-sixes. -/
@[montpellier "74, 28, 29"]
theorem card_bibases : bibases.card = 36 := by
  rw [bibases_eq]
  exact LeanPool.TwentySevenLines.card_doubleSixes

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
    Linked τ σ ↔ Disjoint τ σ ∧ τ ∪ σ ∈ bases :=
  LeanPool.TwentySevenLines.skewJoined_iff_six hτ hσ

/-- Six triads: `a₀a₁a₂`, `c₃₄c₃₅c₄₅`, `b₀b₁b₂`, `b₃b₄b₅`, `c₀₁c₀₂c₁₂`, `a₃a₄a₅`, in the order of
the hexagon of p. 29. -/
def hexT : Fin 6 → Finset (Fin 27) :=
  ![{0, 1, 2}, {24, 25, 26}, {6, 7, 8}, {9, 10, 11}, {12, 13, 17}, {3, 4, 5}]

theorem hexT_mem : ∀ i, hexT i ∈ triads :=
  LeanPool.TwentySevenLines.hexT_mem

theorem hexT_inj : Function.Injective hexT :=
  LeanPool.TwentySevenLines.hexT_inj

theorem hexT_linked : ∀ i, linkedF (hexT i) = {hexT (i + 1), hexT (i + 5)} :=
  LeanPool.TwentySevenLines.hexT_skewJoined

theorem hexT_opp : ∀ i, levF 3 (hexT i) = hexT (i + 3) :=
  LeanPool.TwentySevenLines.hexT_opposite

theorem hexT_bid : ∀ i, (((levF 2 (hexT i)).powersetCard 3).filter fun σ => BidB (hexT i) σ) =
    {hexT (i + 2), hexT (i + 4)} :=
  LeanPool.TwentySevenLines.hexT_matched

/-- The hexagon of triads moved by an automorphism. -/
def hex (h : C ≃g C) (i : Fin 6) : Finset (Fin 27) := (hexT i).image h

theorem hex_mem (h : C ≃g C) (i : Fin 6) : hex h i ∈ triads := image_mem_triads h (hexT_mem i)

theorem hex_inj (h : C ≃g C) : Function.Injective (hex h) := fun _ _ e =>
  hexT_inj (Finset.image_injective h.injective e)

theorem exists_hex {τ : Finset (Fin 27)} (hτ : τ ∈ triads) : ∃ h, τ = hex h 0 :=
  triad_transitive hτ

theorem hexT_linked_iff (i : Fin 6) {σ : Finset (Fin 27)} (hσ : σ ∈ triads) :
    Linked (hexT i) σ ↔ σ = hexT (i + 1) ∨ σ = hexT (i + 5) :=
  LeanPool.TwentySevenLines.hexT_skewJoined_iff i hσ

theorem opp_iff {τ σ : Finset (Fin 27)} (hτ : τ ∈ triads) (hσ : σ ∈ triads) (h3 :
    (levF 3 τ).card = 3) : Opp τ σ ↔ σ = levF 3 τ :=
  LeanPool.TwentySevenLines.opposite_iff hτ hσ h3

theorem hexT_opp_iff (i : Fin 6) {σ : Finset (Fin 27)} (hσ : σ ∈ triads) :
    Opp (hexT i) σ ↔ σ = hexT (i + 3) := by
  rw [opp_iff (hexT_mem i) hσ (by rw [hexT_opp]; exact (mem_triads.1 (hexT_mem _)).1), hexT_opp]

theorem hexT_bid_iff (i : Fin 6) {σ : Finset (Fin 27)} (hσ : σ ∈ triads) :
    Bidisc C (hexT i) σ ↔ σ = hexT (i + 2) ∨ σ = hexT (i + 4) :=
  Bidisc.iff_skewMatched.trans (LeanPool.TwentySevenLines.hexT_matched_iff i hσ)

theorem hex_rel {R : Finset (Fin 27) → Finset (Fin 27) → Prop}
    (hR : ∀ (f : C ≃g C) τ σ, R τ σ → R (τ.image f) (σ.image f)) {i j k : Fin 6}
    (h0 : ∀ {σ}, σ ∈ triads → (R (hexT i) σ ↔ σ = hexT j ∨ σ = hexT k)) (h : C ≃g C)
    {σ : Finset (Fin 27)} (hσ : σ ∈ triads) :
    R (hex h i) σ ↔ σ = hex h j ∨ σ = hex h k :=
  LeanPool.TwentySevenLines.hex_rel hR h0 h hσ

theorem linked_hex (h : C ≃g C) (i : Fin 6) {σ : Finset (Fin 27)} (hσ : σ ∈ triads) :
    Linked (hex h i) σ ↔ σ = hex h (i + 1) ∨ σ = hex h (i + 5) :=
  hex_rel (fun f _ _ hl => hl.image f) (hexT_linked_iff i) h hσ

theorem opp_hex (h : C ≃g C) (i : Fin 6) {σ : Finset (Fin 27)} (hσ : σ ∈ triads) :
    Opp (hex h i) σ ↔ σ = hex h (i + 3) :=
  LeanPool.TwentySevenLines.opposite_hex h i hσ

theorem bid_hex (h : C ≃g C) (i : Fin 6) {σ : Finset (Fin 27)} (hσ : σ ∈ triads) :
    Bidisc C (hex h i) σ ↔ σ = hex h (i + 2) ∨ σ = hex h (i + 4) :=
  hex_rel (fun f _ _ hl => hl.image f) (hexT_bid_iff i) h hσ

/-- **Page 46.** The set `Tri` of the triads, with the graph structure of the « linked » triads. -/
def triGraph : SimpleGraph {τ // τ ∈ triads} := LeanPool.TwentySevenLines.tripleGraph

theorem cycle6_adj : ∀ i j : Fin 6, (SimpleGraph.cycleGraph 6).Adj i j ↔ j = i + 1 ∨ j = i + 5 :=
  LeanPool.TwentySevenLines.cycle6_adj

/-- The hexagon `hex h` as an embedding of the `6`-cycle in the graph of triads. -/
def hexE (h : C ≃g C) : SimpleGraph.cycleGraph 6 ↪g triGraph := LeanPool.TwentySevenLines.hexE h

theorem exists_hexE (τ : {τ // τ ∈ triads}) : ∃ h, τ = hexE h 0 :=
  LeanPool.TwentySevenLines.exists_hexE τ

theorem reachable_hex (h : C ≃g C) (i : Fin 6) (σ : {τ // τ ∈ triads}) :
    triGraph.Reachable (hexE h i) σ ↔ ∃ j, σ = hexE h j :=
  LeanPool.TwentySevenLines.reachable_hex h i σ

/-- **Page 46, Proposition (1).** The connected components of the graph of triads are hexagons:
the graph of « linked » triads is a disjoint sum of hexagons. -/
@[montpellier "74, 46"]
theorem page46_1 (c : triGraph.ConnectedComponent) :
    Nonempty (SimpleGraph.cycleGraph 6 ≃g triGraph.induce c.supp) :=
  LeanPool.TwentySevenLines.component_iso_hexagon c

/-- **Page 46, margin; pages 25, 66.** There are `120` hexagons of triads. -/
@[montpellier "74, 25, 46"]
theorem card_hexagons : Nat.card triGraph.ConnectedComponent = 120 :=
  LeanPool.TwentySevenLines.card_hexagons

theorem bidisc_comm {τ σ : Finset (Fin 27)} : Bidisc C τ σ ↔ Bidisc C σ τ :=
  ⟨Bidisc.symm, Bidisc.symm⟩

/-- **Page 46, Proposition (2).** Two triads are opposite (every element of one linked to every
element of the other) if and only if they are opposite vertices of one hexagon of triads; and
every triad has exactly one opposite triad. -/
@[montpellier "74, 46"]
theorem page46_2 : (∀ τ σ : {τ // τ ∈ triads}, Opp τ.val σ.val ↔
      ∃ f : SimpleGraph.cycleGraph 6 ↪g triGraph, f 0 = τ ∧ f 3 = σ) ∧
    ∀ τ ∈ triads, ∃! σ, σ ∈ triads ∧ Opp τ σ :=
  LeanPool.TwentySevenLines.opposite_iff_antipodal

theorem fin6_a : ∀ j : Fin 6, j = 2 ∨ j = 4 →
    ¬ 0 = j ∧ ¬ (j = 0 + 1 ∨ j = 0 + 5) ∧ ¬ j = 0 + 3 :=
  LeanPool.TwentySevenLines.fin6_a

theorem fin6_b : ∀ j : Fin 6, ¬ 0 = j ∧ ¬ (j = 0 + 1 ∨ j = 0 + 5) ∧ ¬ j = 0 + 3 →
    j = 0 + 2 ∨ j = 0 + 4 :=
  LeanPool.TwentySevenLines.fin6_b

/-- **Pages 46–47, Proposition (3).** Two triads are « biliées » (disjoint, with bidiscrete
union) if and only if they belong to one hexagon and are neither equal, nor linked, nor
opposite; that is, if and only if they are distinct and some triad is linked to both. -/
@[montpellier "74, 46, 47"]
theorem page46_3 (τ σ : {τ // τ ∈ triads}) :
    (Bidisc C τ.val σ.val ↔ triGraph.Reachable τ σ ∧ τ ≠ σ ∧ ¬ Linked τ.val σ.val ∧
      ¬ Opp τ.val σ.val) ∧
    (Bidisc C τ.val σ.val ↔ τ ≠ σ ∧ ∃ ρ, triGraph.Adj ρ τ ∧ triGraph.Adj ρ σ) := by
  simp only [Bidisc.iff_skewMatched]
  exact LeanPool.TwentySevenLines.skewMatched_iff_distance_two τ σ

theorem Lset_eq (τ : Finset (Fin 27)) : Lset τ = levF 0 τ :=
  LeanPool.TwentySevenLines.skewTo_eq τ

theorem Lset_hex (h : C ≃g C) (i : Fin 6) : Lset (hex h i) = hex h (i + 1) ∪ hex h (i + 5) :=
  LeanPool.TwentySevenLines.skewTo_hex h i

theorem hex_disj (h : C ≃g C) {i j : Fin 6} (hij : i ≠ j) : Disjoint (hex h i) (hex h j) :=
  LeanPool.TwentySevenLines.hex_disj h hij

/-- **Page 47, (4)–(6).** Let `τ', τ''` be the two triads linked to a triad `τ`. Then
`τ' ⊔ τ'' = L(τ)`, and this is a bitriad with canonical decomposition `τ', τ''`; the two triads
« biliées » to `τ` are `L(τ'') ∖ τ`, the opposite of `τ'`, and `L(τ') ∖ τ`, the opposite
of `τ''`. -/
@[montpellier "74, 47"]
theorem page47_6 {τ τ' τ'' : Finset (Fin 27)} (hτ : τ ∈ triads) (hτ' : τ' ∈ triads)
    (hτ'' : τ'' ∈ triads) (h1 : Linked τ τ') (h2 : Linked τ τ'') (hne : τ' ≠ τ'') :
    Lset τ = τ' ∪ τ'' ∧ Bidisc C τ' τ'' ∧ Opp τ' (Lset τ'' \ τ) ∧ Opp τ'' (Lset τ' \ τ) ∧
      ∀ σ ∈ triads, Bidisc C τ σ ↔ σ = Lset τ'' \ τ ∨ σ = Lset τ' \ τ := by
  simp only [Bidisc.iff_skewMatched]
  exact LeanPool.TwentySevenLines.skewTo_eq_union_skewJoined hτ hτ' hτ'' h1 h2 hne

/-- « Equal or biliées », on the triads. -/
def biRel (τ σ : {τ // τ ∈ triads}) : Prop := τ = σ ∨ Bidisc C τ.val σ.val

private theorem biRel_eq : biRel = LeanPool.TwentySevenLines.matchedOrEq :=
  funext₂ fun _ _ => propext (or_congr_right Bidisc.iff_skewMatched)

theorem biRel_hex (h : C ≃g C) (i : Fin 6) (σ : {τ // τ ∈ triads}) :
    biRel (hexE h i) σ ↔ ∃ j : Fin 6, σ = hexE h j ∧ j.val % 2 = i.val % 2 := by
  rw [biRel_eq]
  exact LeanPool.TwentySevenLines.matchedOrEq_hex h i σ

theorem biRel_equivalence : Equivalence biRel := by
  rw [biRel_eq]
  exact LeanPool.TwentySevenLines.matchedOrEq_equivalence

/-- The triads, two « biliées » triads being identified: the triangles of biliées triads. -/
def biSetoid : Setoid {τ // τ ∈ triads} := ⟨biRel, biRel_equivalence⟩

theorem card_biRel (τ : {τ // τ ∈ triads}) : Nat.card {σ // biRel τ σ} = 3 := by
  rw [biRel_eq]
  exact LeanPool.TwentySevenLines.card_matchedOrEq τ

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
  rw [show biSetoid = LeanPool.TwentySevenLines.matchedSetoid from
    Setoid.ext fun τ σ => iff_of_eq (congrFun₂ biRel_eq τ σ), biRel_eq]
  exact LeanPool.TwentySevenLines.matchedOrEq_triangles

/-! ## Pages 48–49: the pavé of a triangle of triads, the pavé of a hexagon -/

/-- A triangle of biliées triads is `hex h 0, hex h 2, hex h 4`, for some `h`, in one of the two
orders. -/
theorem exists_hex_triangle {τ₁ τ₂ τ₃ : Finset (Fin 27)} (h1 : τ₁ ∈ triads) (h2 : τ₂ ∈ triads)
    (h3 : τ₃ ∈ triads) (h12 : Bidisc C τ₁ τ₂) (h13 : Bidisc C τ₁ τ₃) (h23 : Bidisc C τ₂ τ₃) :
    ∃ h, τ₁ = hex h 0 ∧ (τ₂ = hex h 2 ∧ τ₃ = hex h 4 ∨ τ₂ = hex h 4 ∧ τ₃ = hex h 2) :=
  LeanPool.TwentySevenLines.exists_hex_triangle h1 h2 h3 (Bidisc.iff_skewMatched.1 h12)
    (Bidisc.iff_skewMatched.1 h13) (Bidisc.iff_skewMatched.1 h23)

theorem hexT_page48 : ∀ x ∈ hexT 0, ∀ y ∈ hexT 2, ∀ z ∈ hexT 4, ¬ C.Adj x y → ¬ C.Adj x z →
    ¬ C.Adj y z :=
  LeanPool.TwentySevenLines.hexT_triangle_check

/-- **Page 48, (8).** Let `τ₁, τ₂, τ₃` be a triangle of biliées triads. If `y ∈ τ₂` and `z ∈ τ₃` are
the elements not linked to `x ∈ τ₁`, then `y` and `z` are not linked. -/
@[montpellier "74, 48"]
theorem page48_8 {τ₁ τ₂ τ₃ : Finset (Fin 27)} (h1 : τ₁ ∈ triads) (h2 : τ₂ ∈ triads)
    (h3 : τ₃ ∈ triads) (h12 : Bidisc C τ₁ τ₂) (h13 : Bidisc C τ₁ τ₃) (h23 : Bidisc C τ₂ τ₃) :
    ∀ x ∈ τ₁, ∀ y ∈ τ₂, ∀ z ∈ τ₃, ¬ C.Adj x y → ¬ C.Adj x z → ¬ C.Adj y z :=
  LeanPool.TwentySevenLines.not_adj_of_matched_triangle h1 h2 h3 (Bidisc.iff_skewMatched.1 h12)
    (Bidisc.iff_skewMatched.1 h13) (Bidisc.iff_skewMatched.1 h23)

theorem paveOf_hex (h : C ≃g C) (i : Fin 6) :
    paveOf (hex h i) = hex h i ∪ hex h (i + 2) ∪ hex h (i + 4) :=
  LeanPool.TwentySevenLines.trihedralPairOf_hex h i

/-- **Pages 48 (9) and 49 (11).** The union `X` of the three triads of a triangle of biliées triads
is a pavé (« bitriangle »), and it is the only pavé containing one of them. -/
@[montpellier "74, 48, 49"]
theorem page48_9 {τ₁ τ₂ τ₃ : Finset (Fin 27)} (h1 : τ₁ ∈ triads) (h2 : τ₂ ∈ triads)
    (h3 : τ₃ ∈ triads) (h12 : Bidisc C τ₁ τ₂) (h13 : Bidisc C τ₁ τ₃) (h23 : Bidisc C τ₂ τ₃) :
    ∀ X, X ∈ paves ∧ τ₁ ⊆ X ↔ X = τ₁ ∪ τ₂ ∪ τ₃ :=
  LeanPool.TwentySevenLines.trihedralPair_of_matched_triangle h1 h2 h3
    (Bidisc.iff_skewMatched.1 h12) (Bidisc.iff_skewMatched.1 h13)
    (Bidisc.iff_skewMatched.1 h23)

/-- **Page 49, (11).** Two triads are biliées if and only if they are disjoint and contained in
one pavé. -/
@[montpellier "74, 49"]
theorem page49_11 {τ σ : Finset (Fin 27)} (hτ : τ ∈ triads) (hσ : σ ∈ triads) :
    Bidisc C τ σ ↔ Disjoint τ σ ∧ ∃ X ∈ paves, τ ⊆ X ∧ σ ⊆ X :=
  Bidisc.iff_skewMatched.trans
    (LeanPool.TwentySevenLines.skewMatched_iff_subset_trihedralPair hτ hσ)

/-- `X̃` (p. 49): the lines in none of the triads of a hexagon of triads. -/
noncomputable def rest (c : triGraph.ConnectedComponent) : Finset (Fin 27) := by
  classical exact Finset.univ.filter fun x => ∀ τ ∈ c.supp, x ∉ τ.val

theorem rest_eq (τ : {τ // τ ∈ triads}) :
    rest (triGraph.connectedComponentMk τ) = levF 1 τ.val :=
  LeanPool.TwentySevenLines.linesOutside_eq τ

/-- The nine lines `cᵢⱼ`, `i ≤ 2 < j`: the pavé `bit(τ₀)`. -/
def X₀ : Finset (Fin 27) := {14, 15, 16, 18, 19, 20, 21, 22, 23}

theorem X₀_eq : levF 1 τ₀ = X₀ :=
  LeanPool.TwentySevenLines.pair₀_eq

theorem X₀_mem : X₀ ∈ paves :=
  LeanPool.TwentySevenLines.pair₀_mem

/-- Every pavé contains a triad. -/
theorem exists_triad_sub {X : Finset (Fin 27)} (hX : X ∈ paves) : ∃ τ ∈ triads, τ ⊆ X :=
  LeanPool.TwentySevenLines.exists_skewTriple_subset hX

/-- **The automorphisms are transitive on the pavés.** -/
theorem pave_transitive {X : Finset (Fin 27)} (hX : X ∈ paves) : ∃ h : C ≃g C, X = X₀.image h :=
  LeanPool.TwentySevenLines.exists_iso_trihedralPair hX

/-- `bit(τ)` (p. 64) is a pavé. -/
theorem bit_mem {τ : Finset (Fin 27)} (hτ : τ ∈ triads) : levF 1 τ ∈ paves :=
  LeanPool.TwentySevenLines.levelSet_one_mem hτ

/-- **Page 49, (12) a).** The nine lines `X̃` in none of the triads of a hexagon of triads form a
pavé, and the map from the hexagons of triads to the pavés is bijective. -/
@[montpellier "74, 49"]
theorem page49_12 : (∀ c, rest c ∈ paves) ∧ ∀ X ∈ paves, ∃! c, rest c = X :=
  LeanPool.TwentySevenLines.hexagon_trihedralPair_correspondence

/-- **Page 65.** The six triads of a hexagon, `τ, τ̄` and `τ', τ'', τ̄', τ̄''`, have the same pavé
`bit`; and only they do. -/
@[montpellier "74, 65"]
theorem page65 (τ σ : {τ // τ ∈ triads}) :
    triGraph.Reachable τ σ ↔ levF 1 τ.val = levF 1 σ.val :=
  LeanPool.TwentySevenLines.reachable_iff_levelSet_one_eq τ σ

/-! ## Pages 25, 28–29, 69: three disjoint pavés -/

/-- `X₁ = {aᵢ, bᵢ, cᵢⱼ}`, `i, j ≤ 2`. -/
def X₁ : Finset (Fin 27) := {0, 1, 2, 6, 7, 8, 12, 13, 17}

/-- `X₂ = {aᵢ, bᵢ, cᵢⱼ}`, `i, j ≥ 3`. -/
def X₂ : Finset (Fin 27) := {3, 4, 5, 9, 10, 11, 24, 25, 26}

theorem nu_eq {a b c : Fin 27} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (x : Fin 27) :
    (({a, b, c} : Finset (Fin 27)).filter (C.Adj x)).card = nu a b c x :=
  LeanPool.TwentySevenLines.meetCount_eq hab hac hbc x

theorem X₀_check : ∀ a ∈ X₁ ∪ X₂, ∀ b ∈ X₁ ∪ X₂, mt a b = false → a ≠ b → ∀ c ∈ X₁ ∪ X₂,
    mt a c = false → mt b c = false → a ≠ c → b ≠ c →
      (∃ x ∈ X₀, nu a b c x = 2) ∨ (a ∈ X₁ ∧ b ∈ X₁ ∧ c ∈ X₁) ∨ (a ∈ X₂ ∧ b ∈ X₂ ∧ c ∈ X₂) :=
  LeanPool.TwentySevenLines.partition_check

theorem X₁₂_mem : X₁ ∈ paves ∧ X₂ ∈ paves :=
  LeanPool.TwentySevenLines.pair₁₂_mem

theorem X_part : Disjoint X₁ X₂ ∧ Disjoint X₀ X₁ ∧ Disjoint X₀ X₂ ∧ X₀ ∪ (X₁ ∪ X₂) =
    Finset.univ ∧ X₁ ≠ X₂ :=
  LeanPool.TwentySevenLines.trihedralPair_partition

/-- The pavés disjoint from `X₀` are `X₁` and `X₂`. -/
theorem disj_X₀ {Y : Finset (Fin 27)} (hY : Y ∈ paves) (hd : Disjoint X₀ Y) :
    Y = X₁ ∨ Y = X₂ :=
  LeanPool.TwentySevenLines.eq_of_disjoint_pair₀ hY hd

/-- **Page 69, 5).** Let `X` be a pavé. The complement `S ∖ X` contains exactly two pavés
`Y₁, Y₂`, and they form a partition of it. -/
@[montpellier "74, 69"]
theorem page69_5 {X : Finset (Fin 27)} (hX : X ∈ paves) : ∃ Y₁ ∈ paves, ∃ Y₂ ∈ paves,
    Y₁ ≠ Y₂ ∧ Disjoint Y₁ Y₂ ∧ Y₁ ∪ Y₂ = Finset.univ \ X ∧
      ∀ Y ∈ paves, Y ⊆ Finset.univ \ X ↔ Y = Y₁ ∨ Y = Y₂ :=
  LeanPool.TwentySevenLines.complement_trihedralPair hX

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
    ∀ X ∈ paves, (trihexagons.filter (X ∈ ·)).card = 1 :=
  LeanPool.TwentySevenLines.card_trihedralTriples

end Grothendieck.Folder74Hexagons
