/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.Combinatorics.Enumerative.Catalan.Tree
public import EnumerativeCombinatorics.Tree.Dissection.Bijection
public import Grothendieck.Combinatorics.Folder152Criterion
import Grothendieck.Attr

/-!
# Folder 152: plane trees, non-crossing chords and the Catalan numbers

The reading of folder 152 (`transcripts/152/152.modern.tex`, « le cas des arbres » and the
« Énoncé final » of pages 10 and 12) glues the `2n` sides of one polygon in pairs by an
involution `σ_C`; the glued graph is a tree exactly when the chords joining the midpoints of
paired sides do not cross (page 9's *Critère*, `Folder152Criterion`), and the tree is then the
dual of the cut disc: one vertex per region, one edge per chord. Statement (ii) identifies plane
trees with discs cut by non-crossing chords. This file proves the bijection behind it, in the
plane trees of the vendored *Enumerative Combinatorics* (`EnumerativeCombinatorics.PlaneTree`),
and the count by the Catalan numbers, which is a remark of the edition, not Grothendieck's.

## Main results

* `card_planeTree`: the plane trees with `n + 1` vertices are counted by `C_n`.
* `forestEquivMatching`, `dualTree`: plane trees with `n + 1` vertices are the non-crossing
  fixed-point-free involutions of `Fin (2n)` (`NonCrossingMatching n`).
* `card_nonCrossingMatching`: these involutions are counted by `C_n`.
* `card_numCycles_eq_succ`: with page 9's criterion, the involutions of the `2n` sides of one
  polygon that glue to a tree (`n + 1` orbits of `ρ_C σ_C`) are counted by `C_n`.
* `nonempty_sDissections_equiv`: through the dual tree, Stanley's Proposition 6.2.1 (vi)↔(i)
  (`EnumerativeCombinatorics.exists_bijOn_sDissections_sTrees`) puts these involutions, graded
  by the number of endpoints of the tree, in bijection with dissections of a convex polygon by
  diagonals.

## Implementation notes

The involution of a plane forest is built on `ℕ` (`mt`, the identity beyond `2N`) by the first
chord, from `0` to `2|cs| + 1`: the first tree's children `cs` give the chords inside it, the
remaining trees `ts` those after it. The converse (`exists_mt`) cuts any non-crossing
fixed-point-free involution at the partner of `0`. Plane forests are counted through the rotation
correspondence with Mathlib's binary trees (`forestEquiv`). That `mt` is the dual tree of the
cut disc is the reading's picture; the file proves the bijection, not the topology. The
dissections of Stanley's statement join vertices of the polygon, not midpoints of sides; the
link to them goes through the trees.
-/

@[expose] public section

namespace Grothendieck.Folder152

open EnumerativeCombinatorics BinaryTree

/-! ## Plane forests and binary trees -/

/-- The rotation correspondence: a plane forest `node cs :: ts` goes to the binary tree whose
left subtree comes from the children `cs` of its first tree and whose right subtree comes from
the remaining trees `ts`. -/
def forestToBinary : PlaneForest → BinaryTree Unit
  | [] => .nil
  | .node cs :: ts => .node () (forestToBinary cs) (forestToBinary ts)

/-- The inverse of `forestToBinary`. -/
def binaryToForest : BinaryTree Unit → PlaneForest
  | .nil => []
  | .node _ l r => .node (binaryToForest l) :: binaryToForest r

theorem binaryToForest_forestToBinary (f : PlaneForest) :
    binaryToForest (forestToBinary f) = f := by
  induction f using forestToBinary.induct with
  | case1 => simp [forestToBinary, binaryToForest]
  | case2 cs ts ih1 ih2 => simp [forestToBinary, binaryToForest, ih1, ih2]

theorem forestToBinary_binaryToForest (t : BinaryTree Unit) :
    forestToBinary (binaryToForest t) = t := by
  induction t with
  | nil => simp [forestToBinary, binaryToForest]
  | node a l r ih1 ih2 => simp [forestToBinary, binaryToForest, ih1, ih2]

@[simp] theorem forestNumVertices_nil : PlaneTree.forestNumVertices [] = 0 := by
  simp [PlaneTree.forestNumVertices]

@[simp] theorem forestNumVertices_cons (cs ts : PlaneForest) :
    PlaneTree.forestNumVertices (.node cs :: ts) =
      PlaneTree.forestNumVertices cs + PlaneTree.forestNumVertices ts + 1 := by
  simp only [PlaneTree.forestNumVertices, PlaneTree.numVertices]; omega

theorem numNodes_forestToBinary (f : PlaneForest) :
    (forestToBinary f).numNodes = PlaneTree.forestNumVertices f := by
  induction f using forestToBinary.induct with
  | case1 => simp [forestToBinary, BinaryTree.numNodes]
  | case2 cs ts ih1 ih2 => simp [forestToBinary, BinaryTree.numNodes, ih1, ih2]

/-- Plane forests with `n` vertices are binary trees with `n` nodes. -/
def forestEquiv (n : ℕ) :
    {f : PlaneForest // PlaneTree.forestNumVertices f = n} ≃ treesOfNumNodesEq n where
  toFun f := ⟨forestToBinary f.val,
    mem_treesOfNumNodesEq.mpr (by rw [numNodes_forestToBinary, f.property])⟩
  invFun t := ⟨binaryToForest t.val, by
    rw [← numNodes_forestToBinary, forestToBinary_binaryToForest]
    exact mem_treesOfNumNodesEq.mp t.property⟩
  left_inv f := Subtype.ext (binaryToForest_forestToBinary f.val)
  right_inv t := Subtype.ext (forestToBinary_binaryToForest t.val)

theorem card_forest (n : ℕ) :
    Nat.card {f : PlaneForest // PlaneTree.forestNumVertices f = n} = catalan n := by
  rw [Nat.card_congr (forestEquiv n), Nat.card_eq_fintype_card, Fintype.card_coe,
    treesOfNumNodesEq_card_eq_catalan]

theorem numVertices_node (ts : PlaneForest) :
    (PlaneTree.node ts).numVertices = PlaneTree.forestNumVertices ts + 1 := by
  simp only [PlaneTree.numVertices]; omega

/-- A plane tree with `n + 1` vertices is the list of the subtrees at its root. -/
def treeEquivForest (n : ℕ) :
    {τ : PlaneTree // τ.numVertices = n + 1} ≃
      {f : PlaneForest // PlaneTree.forestNumVertices f = n} where
  toFun τ := ⟨match τ.val with | .node ts => ts, by
    obtain ⟨⟨ts⟩, h⟩ := τ; simpa [numVertices_node] using h⟩
  invFun f := ⟨.node f.val, by rw [numVertices_node, f.property]⟩
  left_inv τ := by obtain ⟨⟨ts⟩, h⟩ := τ; rfl
  right_inv f := rfl

/-- **The plane trees with `n + 1` vertices are counted by the Catalan number `C_n`.** -/
theorem card_planeTree (n : ℕ) :
    Nat.card {τ : PlaneTree // τ.numVertices = n + 1} = catalan n := by
  rw [Nat.card_congr (treeEquivForest n), card_forest]

/-! ## The chord diagram of a plane forest -/

/-- The chord diagram of a plane forest with `N` vertices: an involution of `{0, …, 2N − 1}`
(the identity beyond). For `node cs :: ts`, the chord from `0` to `k = 2|cs| + 1` is the edge
to the first tree, the chords strictly inside it are those of `cs` and the chords after it those
of `ts`. -/
def mt : PlaneForest → ℕ → ℕ
  | [], i => i
  | .node cs :: ts, i =>
    if i = 0 then 2 * PlaneTree.forestNumVertices cs + 1
    else if i < 2 * PlaneTree.forestNumVertices cs + 1 then mt cs (i - 1) + 1
    else if i = 2 * PlaneTree.forestNumVertices cs + 1 then 0
    else mt ts (i - (2 * PlaneTree.forestNumVertices cs + 2)) +
      (2 * PlaneTree.forestNumVertices cs + 2)

local notation "‖" f "‖" => PlaneTree.forestNumVertices f

theorem mt_nil (i : ℕ) : mt [] i = i := by simp [mt]

theorem mt_cons (cs ts : PlaneForest) (i : ℕ) : mt (.node cs :: ts) i =
    if i = 0 then 2 * ‖cs‖ + 1
    else if i < 2 * ‖cs‖ + 1 then mt cs (i - 1) + 1
    else if i = 2 * ‖cs‖ + 1 then 0
    else mt ts (i - (2 * ‖cs‖ + 2)) + (2 * ‖cs‖ + 2) := by
  rw [mt]

/-- `mt f` maps `{0, …, 2N − 1}` to itself and is the identity beyond. -/
theorem mt_range (f : PlaneForest) :
    (∀ i, i < 2 * ‖f‖ → mt f i < 2 * ‖f‖) ∧ ∀ i, 2 * ‖f‖ ≤ i → mt f i = i := by
  induction f using forestToBinary.induct with
  | case1 => simp [mt_nil]
  | case2 cs ts ih1 ih2 =>
    simp only [forestNumVertices_cons]
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩ <;> rw [mt_cons] <;> split_ifs
    all_goals first
      | omega
      | (have := ih1.left (i - 1) (by omega); omega)
      | (have := ih2.left (i - (2 * ‖cs‖ + 2)) (by omega); omega)
      | (have := ih2.right (i - (2 * ‖cs‖ + 2)) (by omega); omega)

theorem mt_cons_zero (cs ts : PlaneForest) : mt (.node cs :: ts) 0 = 2 * ‖cs‖ + 1 := by
  rw [mt_cons]; simp

theorem mt_cons_inner (cs ts : PlaneForest) {i : ℕ} (h0 : 0 < i) (h : i < 2 * ‖cs‖ + 1) :
    mt (.node cs :: ts) i = mt cs (i - 1) + 1 := by
  rw [mt_cons]; split_ifs <;> omega

theorem mt_cons_mid (cs ts : PlaneForest) : mt (.node cs :: ts) (2 * ‖cs‖ + 1) = 0 := by
  rw [mt_cons]; split_ifs <;> omega

theorem mt_cons_outer (cs ts : PlaneForest) {i : ℕ} (h : 2 * ‖cs‖ + 1 < i) :
    mt (.node cs :: ts) i = mt ts (i - (2 * ‖cs‖ + 2)) + (2 * ‖cs‖ + 2) := by
  rw [mt_cons]; split_ifs <;> omega

theorem mt_mt (f : PlaneForest) (i : ℕ) : mt f (mt f i) = i := by
  induction f using forestToBinary.induct generalizing i with
  | case1 => simp [mt_nil]
  | case2 cs ts ih1 ih2 =>
    have r1 := (mt_range cs).left
    rcases Nat.lt_or_ge i 1 with h | h
    · obtain rfl : i = 0 := by omega
      rw [mt_cons_zero, mt_cons_mid]
    rcases Nat.lt_or_ge i (2 * ‖cs‖ + 1) with h' | h'
    · have hr := r1 (i - 1) (by omega)
      rw [mt_cons_inner cs ts h h',
        mt_cons_inner cs ts (i := mt cs (i - 1) + 1) (by omega) (by omega),
        Nat.add_sub_cancel, ih1]
      omega
    rcases Nat.lt_or_ge i (2 * ‖cs‖ + 2) with h'' | h''
    · obtain rfl : i = 2 * ‖cs‖ + 1 := by omega
      rw [mt_cons_mid, mt_cons_zero]
    · have := (mt_range ts).right
      rw [mt_cons_outer cs ts (i := i) (by omega),
        mt_cons_outer cs ts (i := mt ts (i - (2 * ‖cs‖ + 2)) + (2 * ‖cs‖ + 2)) (by omega),
        Nat.add_sub_cancel, ih2]
      omega

theorem mt_ne (f : PlaneForest) (i : ℕ) (hi : i < 2 * ‖f‖) : mt f i ≠ i := by
  induction f using forestToBinary.induct generalizing i with
  | case1 => simp at hi
  | case2 cs ts ih1 ih2 =>
    simp only [forestNumVertices_cons] at hi
    rw [mt_cons]; split_ifs
    all_goals first
      | omega
      | (have := ih1 (i - 1) (by omega); omega)
      | (have := ih2 (i - (2 * ‖cs‖ + 2)) (by omega); omega)

/-- The chords of `mt f` do not cross. -/
theorem mt_nonCrossing (f : PlaneForest) (a b : ℕ) (hab : a < b) (hb : b < mt f a)
    (hc : mt f a < mt f b) : False := by
  induction f using forestToBinary.induct generalizing a b with
  | case1 => simp [mt_nil] at hb; omega
  | case2 cs ts ih1 ih2 =>
    have r1 := (mt_range cs).left
    have r2 := (mt_range ts).left
    have s2 := (mt_range ts).right
    rw [mt_cons cs ts a] at hb hc
    rw [mt_cons cs ts b] at hc
    split_ifs at hb hc
    all_goals first
      | omega
      | (have := r1 (b - 1) (by omega); omega)
      | (have := r1 (a - 1) (by omega); have := r1 (b - 1) (by omega)
         exact ih1 (a - 1) (b - 1) (by omega) (by omega) (by omega))
      | (have := ih2 (a - (2 * ‖cs‖ + 2)) (b - (2 * ‖cs‖ + 2)) (by omega) (by omega) (by omega)
         exact this)

theorem mt_injective : Function.Injective mt := by
  intro f
  induction f using forestToBinary.induct with
  | case1 =>
    intro g h
    rcases g with _ | ⟨⟨cs'⟩, ts'⟩
    · rfl
    · have := congrFun h 0; rw [mt_nil, mt_cons_zero] at this; omega
  | case2 cs ts ih1 ih2 =>
    intro g h
    rcases g with _ | ⟨⟨cs'⟩, ts'⟩
    · have := congrFun h 0; rw [mt_nil, mt_cons_zero] at this; omega
    have h0 := congrFun h 0
    rw [mt_cons_zero, mt_cons_zero] at h0
    have hn : ‖cs‖ = ‖cs'‖ := by omega
    have e1 : mt cs = mt cs' := by
      funext j
      rcases Nat.lt_or_ge j (2 * ‖cs‖) with hj | hj
      · have := congrFun h (j + 1)
        rw [mt_cons_inner cs ts (by omega) (by omega),
          mt_cons_inner cs' ts' (by omega) (by omega)] at this
        simpa using this
      · rw [(mt_range cs).right j hj, (mt_range cs').right j (by omega)]
    have e2 : mt ts = mt ts' := by
      funext j
      have := congrFun h (j + (2 * ‖cs‖ + 2))
      rw [mt_cons_outer cs ts (by omega), mt_cons_outer cs' ts' (by omega)] at this
      rw [← hn] at this
      simpa using this
    rw [ih1 e1, ih2 e2]

/-- Every non-crossing fixed-point-free involution of `{0, …, L − 1}` (the identity beyond) is
the chord diagram of a plane forest, and then `L = 2N`. -/
theorem exists_mt (L : ℕ) : ∀ g : ℕ → ℕ, (∀ i < L, g i < L) → (∀ i, L ≤ i → g i = i) →
    (∀ i, g (g i) = i) → (∀ i < L, g i ≠ i) →
    (∀ a b, a < b → b < g a → g a < g b → False) → ∃ f, 2 * ‖f‖ = L ∧ mt f = g := by
  induction L using Nat.strong_induction_on with
  | _ L ih =>
  intro g hr hid hinv hne hnc
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · exact ⟨[], by simp, funext fun i => by rw [mt_nil, hid i (Nat.zero_le _)]⟩
  set k := g 0 with hk
  have hk0 : 0 < k := Nat.pos_of_ne_zero (hne 0 hL)
  have hkL : k < L := hr 0 hL
  have hgk : g k = 0 := hinv 0
  have S1 : ∀ i, 0 < i → i < k → 0 < g i ∧ g i < k := by
    intro i hi0 hik
    have h1 : g i ≠ 0 := fun h => by have := hinv i; rw [h] at this; omega
    have h2 : g i ≠ k := fun h => by have := hinv i; rw [h, hgk] at this; omega
    refine ⟨Nat.pos_of_ne_zero h1, ?_⟩
    by_contra h3
    exact hnc 0 i hi0 hik (by omega)
  have S2 : ∀ i, k < i → k < g i := by
    intro i hki
    have h1 : g i ≠ 0 := fun h => by have := hinv i; rw [h] at this; omega
    have h2 : g i ≠ k := fun h => by have := hinv i; rw [h, hgk] at this; omega
    by_contra h3
    have := S1 (g i) (Nat.pos_of_ne_zero h1) (by omega)
    rw [hinv] at this; omega
  -- the inner diagram
  obtain ⟨cs, hcs, ecs⟩ := ih (k - 1) (by omega) (fun j => if j < k - 1 then g (j + 1) - 1 else j)
    (fun j hj => by have := S1 (j + 1) (by omega) (by omega); simp only [ite_eq_left hj]; omega)
    (fun j hj => by simp only [ite_eq_right (show ¬ j < k - 1 by omega)])
    (fun j => by
      by_cases hj : j < k - 1
      · have := S1 (j + 1) (by omega) (by omega)
        simp only [ite_eq_left hj, ite_eq_left (show g (j + 1) - 1 < k - 1 by omega),
          show g (j + 1) - 1 + 1 = g (j + 1) by omega, hinv]
        omega
      · simp only [ite_eq_right hj])
    (fun j hj => by
      have := S1 (j + 1) (by omega) (by omega)
      have := hne (j + 1) (by omega)
      simp only [ite_eq_left hj]; omega)
    (fun a b hab hb hc => by
      by_cases ha : a < k - 1
      · have := S1 (a + 1) (by omega) (by omega)
        simp only [ite_eq_left ha] at hb hc
        have hb' : b < k - 1 := by omega
        have := S1 (b + 1) (by omega) (by omega)
        simp only [ite_eq_left hb'] at hc
        exact hnc (a + 1) (b + 1) (by omega) (by omega) (by omega)
      · simp only [ite_eq_right ha] at hb; omega)
  -- the outer diagram
  obtain ⟨ts, hts, ets⟩ := ih (L - (k + 1)) (by omega)
    (fun j => if j < L - (k + 1) then g (j + (k + 1)) - (k + 1) else j)
    (fun j hj => by
      have := S2 (j + (k + 1)) (by omega); have := hr (j + (k + 1)) (by omega)
      simp only [ite_eq_left hj]; omega)
    (fun j hj => by simp only [ite_eq_right (show ¬ j < L - (k + 1) by omega)])
    (fun j => by
      by_cases hj : j < L - (k + 1)
      · have := S2 (j + (k + 1)) (by omega); have := hr (j + (k + 1)) (by omega)
        simp only [ite_eq_left hj,
          ite_eq_left (show g (j + (k + 1)) - (k + 1) < L - (k + 1) by omega),
          show g (j + (k + 1)) - (k + 1) + (k + 1) = g (j + (k + 1)) by omega, hinv]
        omega
      · simp only [ite_eq_right hj])
    (fun j hj => by
      have := S2 (j + (k + 1)) (by omega)
      have := hne (j + (k + 1)) (by omega)
      simp only [ite_eq_left hj]; omega)
    (fun a b hab hb hc => by
      by_cases ha : a < L - (k + 1)
      · have := S2 (a + (k + 1)) (by omega); have := hr (a + (k + 1)) (by omega)
        simp only [ite_eq_left ha] at hb hc
        have hb' : b < L - (k + 1) := by omega
        have := S2 (b + (k + 1)) (by omega)
        simp only [ite_eq_left hb'] at hc
        exact hnc (a + (k + 1)) (b + (k + 1)) (by omega) (by omega) (by omega)
      · simp only [ite_eq_right ha] at hb; omega)
  refine ⟨.node cs :: ts, by simp only [forestNumVertices_cons]; omega, funext fun i => ?_⟩
  have hk' : 2 * ‖cs‖ + 1 = k := by omega
  rcases Nat.lt_or_ge i 1 with h | h
  · obtain rfl : i = 0 := by omega
    rw [mt_cons_zero, hk']
  rcases Nat.lt_or_ge i k with h' | h'
  · have := S1 i (by omega) h'
    rw [mt_cons_inner cs ts (by omega) (by omega), ecs]
    dsimp only
    rw [ite_eq_left (by omega), show i - 1 + 1 = i by omega]
    omega
  rcases Nat.lt_or_ge k i with h'' | h''
  · rw [mt_cons_outer cs ts (by omega), ets, show 2 * ‖cs‖ + 2 = k + 1 by omega]
    dsimp only
    by_cases hi : i < L
    · have := S2 i h''
      rw [ite_eq_left (by omega), show i - (k + 1) + (k + 1) = i by omega]
      omega
    · rw [ite_eq_right (by omega), hid i (by omega)]
      omega
  · obtain rfl : i = k := by omega
    rw [← hk', mt_cons_mid, hk', hgk]

/-! ## Non-crossing fixed-point-free involutions of `Fin (2n)` -/

open Equiv

/-- The non-crossing fixed-point-free involutions of `Fin (2n)`: the ways of gluing the `2n`
sides of a polygon in pairs by chords that do not cross. -/
abbrev NonCrossingMatching (n : ℕ) : Type :=
  {σ : Perm (Fin (2 * n)) // (∀ z, σ z ≠ z) ∧ (∀ z, σ (σ z) = z) ∧ NonCrossing σ}

/-- `σ` extended to `ℕ` by the identity. -/
def extend {n : ℕ} (σ : Perm (Fin (2 * n))) (i : ℕ) : ℕ :=
  if h : i < 2 * n then σ ⟨i, h⟩ else i

/-- The chord diagram of a plane forest with `n` vertices, as an involution of `Fin (2n)`. -/
def mtPerm {n : ℕ} (f : {f : PlaneForest // ‖f‖ = n}) : Perm (Fin (2 * n)) :=
  Function.Involutive.toPerm (fun z => ⟨mt f.val z, by
    have := (mt_range f.val).left z (by rw [f.property]; exact z.isLt); rwa [f.property] at this⟩)
    (fun z => Fin.ext (mt_mt f.val z))

@[simp] theorem mtPerm_apply {n : ℕ} (f : {f : PlaneForest // ‖f‖ = n}) (z : Fin (2 * n)) :
    (mtPerm f z : ℕ) = mt f.val z := rfl

theorem extend_mtPerm {n : ℕ} (f : {f : PlaneForest // ‖f‖ = n}) :
    extend (mtPerm f) = mt f.val := by
  funext i
  unfold extend
  split_ifs with h
  · rfl
  · exact ((mt_range f.val).right i (by rw [f.property]; omega)).symm

theorem exists_forest {n : ℕ} (σ : NonCrossingMatching n) :
    ∃ f : PlaneForest, 2 * ‖f‖ = 2 * n ∧ mt f = extend σ.val := by
  obtain ⟨σ, hfix, hinv, hnc⟩ := σ
  refine exists_mt (2 * n) (extend σ) (fun i hi => ?_) (fun i hi => ?_) (fun i => ?_)
    (fun i hi => ?_) (fun a b hab hb hc => ?_)
  · simp only [extend, dite_eq_left hi]; exact (σ _).isLt
  · simp only [extend, dite_eq_right (show ¬ i < 2 * n by omega)]
  · unfold extend
    split_ifs with h h'
    · simp [hinv]
    · exact absurd (σ _).isLt h'
    · rfl
  · simp only [extend, dite_eq_left hi]
    exact fun h => hfix ⟨i, hi⟩ (Fin.ext h)
  · unfold extend at hb hc
    split_ifs at hb hc with ha hb' <;> try omega
    exact hnc ⟨a, ha⟩ ⟨b, hb'⟩ hab hb hc

/-- **Plane forests with `n` vertices are the non-crossing matchings of `2n` points.** -/
noncomputable def forestEquivMatching (n : ℕ) :
    {f : PlaneForest // ‖f‖ = n} ≃ NonCrossingMatching n where
  toFun f := ⟨mtPerm f,
    fun z h => mt_ne f.val z (by rw [f.property]; exact z.isLt) (congrArg Fin.val h),
    fun z => Fin.ext (mt_mt f.val z),
    fun a b hab hb hc => mt_nonCrossing f.val a b hab hb hc⟩
  invFun σ := ⟨(exists_forest σ).choose, by have := (exists_forest σ).choose_spec.left; omega⟩
  left_inv f := Subtype.ext (mt_injective (by
    rw [(exists_forest _).choose_spec.right]; exact extend_mtPerm f))
  right_inv σ := by
    refine Subtype.ext (Equiv.ext fun z => Fin.ext ?_)
    have := congrFun (exists_forest σ).choose_spec.right z
    simp only [extend, dite_eq_left z.isLt] at this
    exact this

/-- **The non-crossing matchings of the `2n` sides of a polygon are counted by `C_n`.** -/
theorem card_nonCrossingMatching (n : ℕ) : Nat.card (NonCrossingMatching n) = catalan n := by
  rw [← Nat.card_congr (forestEquivMatching n), card_forest]

/-- **The page-9 criterion, counted.** For `n ≥ 1`, the fixed-point-free involutions `σ` of the
`2n` sides of one polygon for which the glued graph has `n + 1` vertices (the orbits of
`ρ_C σ_C`, `ρ_C = finRotate (2n)`), that is, is a tree, are counted by the Catalan number
`C_n`. -/
@[montpellier "152, 9"]
theorem card_numCycles_eq_succ {n : ℕ} (hn : 1 ≤ n) :
    Nat.card {σ : Perm (Fin (2 * n)) //
      (∀ z, σ z ≠ z) ∧ (∀ z, σ (σ z) = z) ∧ numCycles (finRotate (2 * n) * σ) = n + 1} =
      catalan n := by
  rw [← card_nonCrossingMatching n]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun σ =>
    and_congr_right fun hfix => and_congr_right fun hinv =>
      numCycles_finRotate_mul_eq_iff hn σ hfix hinv)

/-! ## The dual tree and Stanley's dissections -/

/-- The dual tree of a non-crossing matching: one vertex per region of the disc cut along the
chords, one edge per chord. -/
noncomputable def dualTree (n : ℕ) :
    NonCrossingMatching n ≃ {τ : PlaneTree // τ.numVertices = n + 1} :=
  (forestEquivMatching n).symm.trans (treeEquivForest n).symm

/-- Through the dual tree, the non-crossing matchings of `2n` sides whose dual tree has `m`
endpoints are in bijection with Stanley's dissections of the convex `(m + 1)`-gon into
`n + 1 − m` regions (Proposition 6.2.1 (vi), with `S = ℙ`: regions of any number of sides, the
`2`-gons being the curved copies of a chord). -/
theorem nonempty_sDissections_equiv {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    Nonempty (sDissections {i | 1 ≤ i} (n + 1) m ≃
      {σ : NonCrossingMatching n // (dualTree n σ).val.typeCount 0 = m}) := by
  obtain ⟨f, hf⟩ := exists_bijOn_sDissections_sTrees (S := {i | 1 ≤ i}) (n := n + 1) (m := m)
    (by simp) (by omega) hm (by simp; omega)
  refine ⟨hf.equiv f |>.trans ?_⟩
  exact
    { toFun := fun x => ⟨(dualTree n).symm ⟨x.val, x.property.right.left⟩,
        by simpa using x.property.right.right⟩
      invFun := fun y => ⟨(dualTree n y.val).val,
        fun i hi hS => absurd hi hS, (dualTree n y.val).property, y.property⟩
      left_inv := fun x => by simp
      right_inv := fun y => by simp }

end Grothendieck.Folder152
