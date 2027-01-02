/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import Grothendieck.Combinatorics.Folder83Icosahedron
import Grothendieck.Attr

/-!
# Folder 74: the twelve polygonal structures on a set with five elements (page 41)

The lower half of page 41, written upside down, announces that a combinatorial dodecahedron, hence
an icosahedron, will be associated « canoniquement » to a set `E` with five elements, the set of
its faces being the set of the twelve « structures polygonales » (pentagon structures) on `E`.

`page41_canonical_fails`: this cannot be done. A canonical construction is invariant under the
group `𝔖_E`, and no graph on the set of the twelve pentagon structures that is invariant under
`𝔖_E` is isomorphic to the graph of the icosahedron, which is that of the adjacency of the faces of
a dodecahedron.

The reason: `𝔖_E` has three orbits on the pairs of distinct structures (`cls_orbit`), where each
structure has respectively `5`, `1` and `5` partners: the structures in the same orbit of the
alternating group, the complementary pentagon, and the five others. The two invariant graphs of
valency `5` have `4`, respectively `0`, triangles on each edge, against `2` in the icosahedron.

## Sources

The remark is also in Book IV, Proposition 19.1, of the text aiXiv 261217.000002, produced by an AI
and checked by no person; the proof here is ours, by a kernel computation on tables.

## References

* A. Grothendieck, folder 74, p. 41
-/

@[expose] public section

namespace Grothendieck.Folder74Polygons

open Function

/-- The pentagon with the vertices `0, …, 4` in this order. -/
def cyB (a b : Fin 5) : Bool := a + 1 == b || b + 1 == a

/-- The standard pentagon, as a graph. -/
def cyG : SimpleGraph (Fin 5) where
  Adj a b := cyB a b = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

/-- The set of the polygonal structures on `Fin 5`: the graphs isomorphic to a pentagon. -/
abbrev Poly : Type := {G : SimpleGraph (Fin 5) // Nonempty (G ≃g cyG)}

/-- The action of the permutations of `Fin 5` on the polygonal structures. -/
def move (σ : Equiv.Perm (Fin 5)) (G : Poly) : Poly :=
  ⟨G.val.comap σ.symm, G.property.map fun e =>
    (⟨σ.symm, Iff.rfl⟩ : G.val.comap σ.symm ≃g G.val).trans e⟩

/-- Twelve bijections of `Fin 5` with the vertices of the standard pentagon. -/
def pos : Fin 12 → Fin 5 → Fin 5 :=
  ![![0, 1, 2, 3, 4], ![0, 1, 2, 4, 3], ![0, 1, 3, 2, 4], ![0, 1, 3, 4, 2], ![0, 1, 4, 2, 3],
    ![0, 1, 4, 3, 2], ![0, 2, 1, 3, 4], ![0, 2, 1, 4, 3], ![0, 2, 3, 1, 4], ![0, 2, 3, 4, 1],
    ![0, 2, 4, 1, 3], ![0, 2, 4, 3, 1]]

theorem pos_inj : ∀ i, Injective (pos i) := by
  unfold Injective
  decide

/-- The adjacency of the twelve structures. -/
def tab (i : Fin 12) (a b : Fin 5) : Bool := cyB (pos i a) (pos i b)

/-- The twelve structures. -/
noncomputable def poly (i : Fin 12) : Poly :=
  ⟨cyG.comap (pos i), ⟨⟨Equiv.ofBijective _
    (Finite.injective_iff_bijective.mp (pos_inj i)), Iff.rfl⟩⟩⟩

theorem poly_adj (i : Fin 12) (a b : Fin 5) : (poly i).val.Adj a b ↔ tab i a b = true := Iff.rfl

theorem tab_inj : ∀ i j, (∀ a b, tab i a b = tab j a b) → i = j := by
  decide +kernel

theorem poly_inj : Injective poly := fun i j h => tab_inj i j fun a b =>
  Bool.eq_iff_iff.2 (by rw [← poly_adj, ← poly_adj, h])

theorem tab_surj : ∀ φ : Equiv.Perm (Fin 5), ∃ i, ∀ a b, tab i a b = cyB (φ a) (φ b) := by
  decide +kernel

/-- There are no other polygonal structures. -/
theorem poly_surj : Surjective poly := by
  rintro ⟨G, ⟨e⟩⟩
  obtain ⟨i, hi⟩ := tab_surj e.toEquiv
  refine ⟨i, Subtype.ext (SimpleGraph.ext (funext fun a => funext fun b => propext ?_))⟩
  rw [poly_adj, hi, ← e.map_adj_iff]
  rfl

/-- There are twelve polygonal structures on a set with five elements. -/
theorem card_poly : Nat.card Poly = 12 := by
  rw [← Nat.card_congr (Equiv.ofBijective poly ⟨poly_inj, poly_surj⟩),
    Nat.card_eq_fintype_card, Fintype.card_fin]

/-! ## The three classes of pairs -/

/-- The classes of the pairs of distinct structures (`3` on the diagonal). -/
def clsL : List ℕ :=
  [3, 2, 2, 0, 0, 2, 2, 0, 0, 2, 1, 0, 2, 3, 0, 2, 2, 0, 0, 2, 2, 0, 0, 1, 2, 0, 3, 2, 2, 0, 0,
    1, 2, 0, 0, 2, 0, 2, 2, 3, 0, 2, 1, 0, 0, 2, 2, 0, 0, 2, 2, 0, 3, 2, 2, 0, 0, 1, 2, 0, 2, 0,
    0, 2, 2, 3, 0, 2, 1, 0, 0, 2, 2, 0, 0, 1, 2, 0, 3, 2, 2, 0, 0, 2, 0, 2, 1, 0, 0, 2, 2, 3, 0,
    2, 2, 0, 0, 2, 2, 0, 0, 1, 2, 0, 3, 2, 2, 0, 2, 0, 0, 2, 1, 0, 0, 2, 2, 3, 0, 2, 1, 0, 0, 2,
    2, 0, 0, 2, 2, 0, 3, 2, 0, 1, 2, 0, 0, 2, 2, 0, 0, 2, 2, 3]

/-- The class of a pair: `0` for two structures in the same orbit of the alternating group, `1` for
two complementary pentagons, `2` for the other pairs. -/
def cls (i j : Fin 12) : Fin 4 := Fin.ofNat 4 (clsL.getD (12 * i.val + j.val) 0)

/-- For each pair a permutation, written by its digits, that sends the chosen pair of the same class
to it. -/
def witL : List ℕ :=
  [43210, 43210, 23401, 43210, 23401, 10432, 12340, 4321, 34012, 4321, 43210, 12340, 34210,
    43210, 34210, 24301, 10342, 24301, 3421, 12430, 3421, 43012, 12430, 34210, 32401, 32401,
    43210, 10423, 42310, 42310, 24013, 42310, 13240, 13240, 4231, 4231, 42301, 42301, 1423,
    43210, 32410, 32410, 32410, 24103, 14230, 14230, 3241, 3241, 24310, 1342, 24310, 34201,
    43210, 34201, 2431, 13420, 2431, 24310, 13420, 43102, 1432, 23410, 43201, 23410, 43201,
    43210, 14320, 2341, 23410, 2341, 34102, 14320, 21340, 4312, 21340, 43120, 20431, 13402,
    43210, 43120, 4312, 34021, 43120, 13402, 3412, 21430, 34120, 21430, 14302, 20341, 34120,
    43210, 43021, 3412, 14302, 34120, 31240, 30421, 31240, 13042, 4213, 42130, 40312, 42130,
    43210, 12403, 42130, 24031, 40321, 41230, 14032, 41230, 41230, 4123, 32140, 30412, 21403,
    43210, 23041, 32140, 31420, 14203, 3142, 30241, 31420, 31420, 42031, 41302, 24130, 24130,
    43210, 2413, 14023, 41320, 40231, 4132, 41320, 41320, 31402, 32041, 23140, 23140, 20413,
    43210]

/-- The permutation of `witL`, as a map. -/
def wit (i j : Fin 12) (a : Fin 5) : Fin 5 :=
  Fin.ofNat 5 (witL.getD (12 * i.val + j.val) 0 / 10 ^ a.val % 10)

/-- The second member of the chosen pair of each class, the first one being `0`. -/
def rep : Fin 4 → Fin 12 := ![3, 10, 1, 0]

theorem wit_spec : ∀ i j, (∀ a b, wit i j a = wit i j b → a = b) ∧
    (∀ a b, i ≠ j → tab i (wit i j a) (wit i j b) = tab 0 a b) ∧
    ∀ a b, i ≠ j → tab j (wit i j a) (wit i j b) = tab (rep (cls i j)) a b := by
  decide +kernel

/-- The permutation group sends the pair `(0, rep (cls i j))` to `(i, j)`. -/
theorem cls_orbit {i j : Fin 12} (h : i ≠ j) :
    ∃ σ, move σ (poly 0) = poly i ∧ move σ (poly (rep (cls i j))) = poly j := by
  obtain ⟨h1, h2, h3⟩ := wit_spec i j
  let σ : Equiv.Perm (Fin 5) :=
    Equiv.ofBijective (wit i j) (Finite.injective_iff_bijective.mp fun a b => h1 a b)
  have key : ∀ k l, (∀ a b, tab k (wit i j a) (wit i j b) = tab l a b) →
      move σ (poly l) = poly k := by
    intro k l H
    refine Subtype.ext (SimpleGraph.ext (funext fun a => funext fun b => propext ?_))
    change (poly l).val.Adj (σ.symm a) (σ.symm b) ↔ (poly k).val.Adj a b
    have e := H (σ.symm a) (σ.symm b)
    have ea : wit i j (σ.symm a) = a := σ.apply_symm_apply a
    have eb : wit i j (σ.symm b) = b := σ.apply_symm_apply b
    rw [ea, eb] at e
    rw [poly_adj, poly_adj, e]
  exact ⟨σ, key _ _ fun a b => h2 a b h, key _ _ fun a b => h3 a b h⟩

/-! ## The icosahedron -/

/-- The valency of a vertex. -/
def deg (B : Fin 12 → Fin 12 → Bool) (i : Fin 12) : ℕ :=
  (Finset.univ.filter fun k => B i k = true).card

/-- The number of the common neighbours. -/
def com (B : Fin 12 → Fin 12 → Bool) (i j : Fin 12) : ℕ :=
  (Finset.univ.filter fun k => B i k = true ∧ B j k = true).card

theorem no_class_graph : ∀ r : Fin 4 → Bool, r 3 = false →
    ¬ ((∀ i, deg (fun i j => r (cls i j)) i = 5) ∧
      ∀ i j, r (cls i j) = true → com (fun i j => r (cls i j)) i j = 2) := by
  decide +kernel

/-- The adjacency of the icosahedron of folder 83. -/
def icB (i j : Fin 12) : Bool :=
  decide (i ≠ j ∧ ((i, j) ∈ Folder83Icosahedron.icoEdges ∨
    (j, i) ∈ Folder83Icosahedron.icoEdges))

theorem icB_iff (i j : Fin 12) : Folder83Icosahedron.icosahedron.Adj i j ↔ icB i j = true := by
  rw [Folder83Icosahedron.icosahedron, SimpleGraph.fromRel_adj, icB, decide_eq_true_iff]

theorem ico_spec : (∀ i, deg icB i = 5) ∧ ∀ i j, icB i j = true → com icB i j = 2 := by
  decide +kernel

theorem cls_diag : ∀ i, cls i i = 3 := by
  decide

/-- **Page 41.** The page announces a dodecahedron canonically associated to a set with five
elements, whose faces are the twelve pentagon structures on it. A canonical graph on these twelve
structures (the adjacency of the faces) would be invariant under the permutations of the set: such
a graph is never that of the icosahedron. -/
@[montpellier "74, 41"]
theorem page41_canonical_fails (I : SimpleGraph Poly)
    (hI : ∀ σ G H, I.Adj G H → I.Adj (move σ G) (move σ H)) :
    ¬ Nonempty (Folder83Icosahedron.icosahedron ≃g I) := by
  classical
  rintro ⟨e⟩
  -- the graph is a union of classes
  let r : Fin 4 → Bool := fun c => decide (c ≠ 3 ∧ I.Adj (poly 0) (poly (rep c)))
  have back : ∀ σ G H, I.Adj (move σ G) (move σ H) → I.Adj G H := by
    intro σ G H h
    have inv : ∀ K, move σ⁻¹ (move σ K) = K := fun K =>
      Subtype.ext (SimpleGraph.ext (funext fun a => funext fun b => by
        change K.val.Adj (σ.symm (σ a)) (σ.symm (σ b)) = _
        rw [σ.symm_apply_apply, σ.symm_apply_apply]))
    have h' := hI σ⁻¹ _ _ h
    rwa [inv, inv] at h'
  have hr : ∀ i j, r (cls i j) = true ↔ I.Adj (poly i) (poly j) := by
    intro i j
    by_cases hij : i = j
    · subst hij
      rw [cls_diag]
      exact ⟨fun h => absurd rfl (decide_eq_true_iff.1 h).1, fun h => (I.irrefl h).elim⟩
    · obtain ⟨σ, h1, h2⟩ := cls_orbit hij
      have h3 : cls i j ≠ 3 := by
        revert hij
        clear h1 h2 σ
        revert i j
        decide
      rw [decide_eq_true_iff, ← h1, ← h2]
      exact ⟨fun h => hI σ _ _ h.2, fun h => ⟨h3, back σ _ _ h⟩⟩
  let p : Fin 12 ≃ Poly := Equiv.ofBijective poly ⟨poly_inj, poly_surj⟩
  let f : Fin 12 ≃ Fin 12 := p.trans e.symm.toEquiv
  have hf : ∀ i j, r (cls i j) = icB (f i) (f j) := fun i j => by
    refine Bool.eq_iff_iff.2 ((hr i j).trans (Iff.trans ?_ (icB_iff _ _)))
    exact (e.symm.map_adj_iff (v := poly i) (w := poly j)).symm
  refine no_class_graph r (decide_eq_false_iff_not.2 fun h => h.1 rfl) ⟨fun i => ?_, ?_⟩
  · rw [← ico_spec.1 (f i)]
    exact Finset.card_equiv f fun k => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hf]
  · intro i j hij
    rw [hf] at hij
    rw [← ico_spec.2 _ _ hij]
    exact Finset.card_equiv f fun k => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hf]

end Grothendieck.Folder74Polygons
