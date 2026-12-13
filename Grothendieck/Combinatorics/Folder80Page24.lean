/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import OpenProblems.Pseudolines
public import Grothendieck.Combinatorics.Folder80
import Grothendieck.Attr

/-!
# Folder 80, pages 20 and 24: the dichotomy proved, the theorem of page 24 refuted

The two statements of page 24, as stated in `OpenProblems/Pseudolines.lean` for combinatorial
pseudoline maps: the boxed dichotomy (`OpenProblems.Pseudolines.Dichotomy`), and the theorem
from which the page derives it (`OpenProblems.Pseudolines.Page24Theorem`, with the hypothesis
`N ≥ 5` that the page strikes and restores).

## Main results

* `dichotomy`: `Dichotomy` holds; it is `PseudolineMap.map_dichotomy` of
  `Grothendieck/Combinatorics/Folder80Maps2.lean`.
* `sixMap`: the pseudoline map of the six straight lines `AB, BC, CA, a, b, c` of the edition's
  Example 12 (`Grothendieck.Folder80.six`): 84 flags, 9 vertices, 21 edges, 13 faces.
* `C_sixMap_iff`: three lines of `sixMap` are concurrent iff they are concurrent as lines of
  `six` (`Through six`: two of them equal, or the determinant of their triples vanishes), so
  that `six_concurrent` lists its triple points.
* `not_page24Theorem`: `sixMap` satisfies the hypotheses of `Page24Theorem` (no two vertices
  meet every line, six lines, no `II_5`) and is neither `III_6` (`not_hasIII6_sixMap`) nor
  `IV_7` (it has six lines, not seven), so `¬ Page24Theorem`.

## Implementation notes

The flags of `sixMap` are `Fin 84`, and `α₀, α₁, α₂`, the lines, and the vertex, edge and face of
each flag are tables. They were computed once, outside Lean, from the cell decomposition of the
sphere by the six great circles of `six`, divided by the antipodal map; Lean does not rely on
that computation, it checks every axiom of `GMap` and `PseudolineMap` on the tables by
`decide +kernel` (no `native_decide`). The vertices, edges and faces are quotients
(`GMap.Vtx`, …); a table `f` of labels identifies such a quotient with `Fin n` once `f` is
invariant under the two generating involutions and every flag reaches a chosen flag of its label
by alternating them (`quot_mk_eq_iff`, `bijective_liftQ`).

That `sixMap` is the cell decomposition cut out by the six lines in the real projective plane is
the passage from topological arrangements to maps, argued in prose and not formalised (see
`OpenProblems/Pseudolines.lean`); what Lean checks is that `sixMap` is a `PseudolineMap` and
that its incidence of lines through vertices has the concurrent triples of `six`.

## References

* A. Grothendieck, folder 80, pp. 20, 24
* the edition's article on folder 80 (`docs/bigon/article.tex`), Theorem 8, Section « The
  statement of page 24 as written », Example 12
-/

@[expose] public section


namespace Grothendieck.Folder80Page24

open Relation Grothendieck.Folder80 Grothendieck.Folder80Maps2 OpenProblems.Pseudolines

/-! ### The dichotomy -/

/-- **The dichotomy of pages 20 and 24** holds for every combinatorial pseudoline map. -/
@[montpellier "80, 20, 24"]
theorem dichotomy : Dichotomy := by
  intro D L _ _ X hbf
  exact X.map_dichotomy hbf

/-! ### Quotients by two involutions, read on a table of labels -/

section Quot

variable {α β : Type*}

theorem eqvGen_iterate {r : α → α → Prop} (w : α → α) (h : ∀ x, EqvGen r x (w x)) (k : ℕ)
    (x : α) : EqvGen r x (w^[k] x) := by
  induction k generalizing x with
  | zero => exact EqvGen.refl x
  | succ k ih => exact EqvGen.trans _ _ _ (h x) (ih (w x))

/-- A label invariant under `u` and `v`, on the classes. -/
def liftQ {u v : α → α} (f : α → β) (hu : ∀ x, f (u x) = f x) (hv : ∀ x, f (v x) = f x) :
    Quot (fun x y => y = u x ∨ y = v x) → β :=
  Quot.lift f fun a _ h => by rcases h with rfl | rfl; exacts [(hu a).symm, (hv a).symm]

/-- Two flags are in the same class iff they have the same label, when every flag reaches the
chosen flag `rep (f x)` of its label by alternating `u` and `v`. -/
theorem quot_mk_eq_iff {u v : α → α} (f : α → β) (hu : ∀ x, f (u x) = f x)
    (hv : ∀ x, f (v x) = f x) (rep : β → α)
    (hrep : ∀ x, ∃ k, (v ∘ u)^[k] x = rep (f x) ∨ u ((v ∘ u)^[k] x) = rep (f x)) (x y : α) :
    Quot.mk (fun x y => y = u x ∨ y = v x) x = Quot.mk _ y ↔ f x = f y := by
  refine ⟨fun h => congrArg (liftQ f hu hv) h, fun h => ?_⟩
  have step : ∀ z, EqvGen (fun x y => y = u x ∨ y = v x) z ((v ∘ u) z) := fun z =>
    EqvGen.trans _ _ _ (EqvGen.rel _ _ (.inl rfl)) (EqvGen.rel _ _ (.inr rfl))
  have key : ∀ z, Quot.mk (fun x y => y = u x ∨ y = v x) z = Quot.mk _ (rep (f z)) := fun z => by
    obtain ⟨k, hk | hk⟩ := hrep z
    · rw [← hk]; exact Quot.eqvGen_sound (eqvGen_iterate _ step k z)
    · rw [← hk]
      exact Quot.eqvGen_sound
        (EqvGen.trans _ _ _ (eqvGen_iterate _ step k z) (EqvGen.rel _ _ (.inl rfl)))
  rw [key x, key y, h]

theorem bijective_liftQ {u v : α → α} (f : α → β) (hu : ∀ x, f (u x) = f x)
    (hv : ∀ x, f (v x) = f x) (rep : β → α)
    (hrep : ∀ x, ∃ k, (v ∘ u)^[k] x = rep (f x) ∨ u ((v ∘ u)^[k] x) = rep (f x))
    (hsurj : ∀ b, f (rep b) = b) : Function.Bijective (liftQ f hu hv) := by
  refine ⟨fun a b h => ?_, fun b => ⟨Quot.mk _ (rep b), hsurj b⟩⟩
  induction a using Quot.ind
  induction b using Quot.ind
  exact (quot_mk_eq_iff f hu hv rep hrep _ _).2 h

/-- From a bounded search, as `decide` produces it. -/
theorem exists_of_bounded {p : ℕ → Prop} {n : ℕ} (h : ∃ k < n, p k) : ∃ k, p k :=
  let ⟨k, _, hk⟩ := h; ⟨k, hk⟩

end Quot

/-! ### The tables of the map of the six lines -/

/-- A table of naturals read as a function `Fin n → Fin m`. -/
def tab {n m : ℕ} [NeZero m] (l : List ℕ) (d : Fin n) : Fin m := Fin.ofNat m (l.getD d 0)

/-- `α₀` (change the vertex). -/
def a0L : List ℕ :=
  [2, 3, 0, 1, 6, 7, 4, 5, 10, 11, 8, 9, 14, 15, 12, 13, 18, 19, 16, 17, 22, 23, 20, 21, 26, 27,
   24, 25, 30, 31, 28, 29, 34, 35, 32, 33, 38, 39, 36, 37, 42, 43, 40, 41, 46, 47, 44, 45, 50, 51,
   48, 49, 54, 55, 52, 53, 58, 59, 56, 57, 62, 63, 60, 61, 66, 67, 64, 65, 70, 71, 68, 69, 74, 75,
   72, 73, 78, 79, 76, 77, 82, 83, 80, 81]

/-- `α₁` (change the edge). -/
def a1L : List ℕ :=
  [76, 74, 41, 27, 28, 38, 53, 15, 16, 67, 75, 77, 51, 36, 66, 7, 8, 52, 73, 34, 24, 70, 37, 50,
   20, 72, 39, 3, 4, 40, 55, 57, 54, 56, 19, 71, 13, 22, 5, 26, 29, 2, 80, 78, 81, 79, 63, 65, 62,
   64, 23, 12, 17, 6, 32, 30, 33, 31, 69, 82, 68, 83, 48, 46, 49, 47, 14, 9, 60, 58, 21, 35, 25,
   18, 1, 10, 0, 11, 43, 45, 42, 44, 59, 61]

/-- `α₂` (change the face). -/
def a2L : List ℕ :=
  [1, 0, 3, 2, 5, 4, 7, 6, 9, 8, 11, 10, 13, 12, 15, 14, 17, 16, 19, 18, 21, 20, 23, 22, 25, 24,
   27, 26, 29, 28, 31, 30, 33, 32, 35, 34, 37, 36, 39, 38, 41, 40, 43, 42, 45, 44, 47, 46, 49, 48,
   51, 50, 53, 52, 55, 54, 57, 56, 59, 58, 61, 60, 63, 62, 65, 64, 67, 66, 69, 68, 71, 70, 73, 72,
   75, 74, 77, 76, 79, 78, 81, 80, 83, 82]

/-- The line of each flag, `0, …, 5` for `AB, BC, CA, a, b, c`. -/
def lineL : List ℕ :=
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2,
   2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4,
   4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]

/-- The vertex of each flag, numbered `0, …, 8`. -/
def vtxL : List ℕ :=
  [5, 5, 8, 8, 8, 8, 4, 4, 4, 4, 5, 5, 2, 2, 4, 4, 4, 4, 7, 7, 7, 7, 2, 2, 7, 7, 8, 8, 8, 8, 6, 6,
   6, 6, 7, 7, 2, 2, 8, 8, 8, 8, 3, 3, 3, 3, 0, 0, 0, 0, 2, 2, 4, 4, 6, 6, 6, 6, 1, 1, 1, 1, 0, 0,
   0, 0, 4, 4, 1, 1, 7, 7, 7, 7, 5, 5, 5, 5, 3, 3, 3, 3, 1, 1]

/-- The edge of each flag, numbered `0, …, 20`. -/
def edgeL : List ℕ :=
  [0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 6, 6, 6, 6, 7, 7, 7, 7,
   8, 8, 8, 8, 9, 9, 9, 9, 10, 10, 10, 10, 11, 11, 11, 11, 12, 12, 12, 12, 13, 13, 13, 13, 14, 14,
   14, 14, 15, 15, 15, 15, 16, 16, 16, 16, 17, 17, 17, 17, 18, 18, 18, 18, 19, 19, 19, 19, 20, 20,
   20, 20]

/-- The face of each flag, numbered `0, …, 12`. -/
def faceL : List ℕ :=
  [1, 11, 1, 11, 7, 9, 7, 9, 12, 0, 12, 0, 2, 9, 2, 9, 12, 8, 12, 8, 10, 5, 10, 5, 10, 11, 10, 11,
   7, 4, 7, 4, 8, 6, 8, 6, 9, 10, 9, 10, 4, 1, 4, 1, 3, 0, 3, 0, 5, 2, 5, 2, 8, 7, 8, 7, 6, 4, 6,
   4, 5, 3, 5, 3, 2, 0, 2, 0, 5, 6, 5, 6, 11, 12, 11, 12, 1, 0, 1, 0, 4, 3, 4, 3]

/-- A flag at each vertex. -/
def vtxRep : List ℕ :=
  [46, 58, 12, 42, 6, 0, 30, 18, 2]

/-- A flag on each edge. -/
def edgeRep : List ℕ :=
  [0, 4, 8, 12, 16, 20, 24, 28, 32, 36, 40, 44, 48, 52, 56, 60, 64, 68, 72, 76, 80]

/-- A flag in each face. -/
def faceRep : List ℕ :=
  [9, 0, 12, 44, 29, 21, 33, 4, 17, 5, 20, 1, 8]

/-- For each flag, a flag at the same vertex on the same line and on the other edge. -/
def straightL : List ℕ :=
  [10, 10, 4, 4, 2, 2, 8, 8, 6, 6, 0, 0, 22, 22, 16, 16, 14, 14, 20, 20, 18, 18, 12, 12, 34, 34,
   28, 28, 26, 26, 32, 32, 30, 30, 24, 24, 50, 50, 40, 40, 38, 38, 44, 44, 42, 42, 48, 48, 46, 46,
   36, 36, 66, 66, 56, 56, 54, 54, 60, 60, 58, 58, 64, 64, 62, 62, 52, 52, 82, 82, 72, 72, 70, 70,
   76, 76, 74, 74, 80, 80, 78, 78, 68, 68]

/-- A flag on each line. -/
def lineRep : List ℕ :=
  [0, 12, 24, 36, 52, 68]

/-- The incidence of the nine vertices (rows) and the six lines (columns). -/
def incL : List ℕ :=
  [0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 0, 0, 1, 0, 1, 0,
   0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 1, 1, 0, 0]

/-- The vertex `i` is on the line `l`. -/
def Inc (i : Fin 9) (l : Fin 6) : Prop := incL.getD (6 * i + l) 0 = 1

instance (i : Fin 9) (l : Fin 6) : Decidable (Inc i l) := inferInstanceAs (Decidable (_ = _))

/-- The generalised map of the six lines of `six` in the real projective plane. -/
def sixGMap : GMap (Fin 84) where
  a0 := tab a0L
  a1 := tab a1L
  a2 := tab a2L
  a0_a0 := by decide +kernel
  a1_a1 := by decide +kernel
  a2_a2 := by decide +kernel
  a0_ne := by decide +kernel
  a1_ne := by decide +kernel
  a2_ne := by decide +kernel
  a0_a2 := by decide +kernel
  a02_ne := by decide +kernel

/-- The line of a flag. -/
def line : Fin 84 → Fin 6 := tab lineL

/-- The vertex of a flag, numbered. -/
def vl : Fin 84 → Fin 9 := tab vtxL

/-- The edge of a flag, numbered. -/
def el : Fin 84 → Fin 21 := tab edgeL

/-- The face of a flag, numbered. -/
def fl : Fin 84 → Fin 13 := tab faceL

/-- A flag at each vertex. -/
def vrep : Fin 9 → Fin 84 := tab vtxRep

/-- A flag on each edge. -/
def erep : Fin 21 → Fin 84 := tab edgeRep

/-- A flag in each face. -/
def frep : Fin 13 → Fin 84 := tab faceRep

/-- A flag on each line. -/
def lrep : Fin 6 → Fin 84 := tab lineRep

theorem vtx_walk : ∀ x : Fin 84, ∃ k < 6,
    (sixGMap.a2 ∘ sixGMap.a1)^[k] x = vrep (vl x) ∨
      sixGMap.a1 ((sixGMap.a2 ∘ sixGMap.a1)^[k] x) = vrep (vl x) := by
  decide +kernel

theorem edge_walk : ∀ x : Fin 84, ∃ k < 2,
    (sixGMap.a2 ∘ sixGMap.a0)^[k] x = erep (el x) ∨
      sixGMap.a0 ((sixGMap.a2 ∘ sixGMap.a0)^[k] x) = erep (el x) := by
  decide +kernel

theorem face_walk : ∀ x : Fin 84, ∃ k < 4,
    (sixGMap.a1 ∘ sixGMap.a0)^[k] x = frep (fl x) ∨
      sixGMap.a0 ((sixGMap.a1 ∘ sixGMap.a0)^[k] x) = frep (fl x) := by
  decide +kernel

theorem vtx_eq_iff (x y : Fin 84) :
    sixGMap.vtx x = sixGMap.vtx y ↔ vl x = vl y :=
  quot_mk_eq_iff _ (by decide +kernel) (by decide +kernel) _
    (fun x => exists_of_bounded (vtx_walk x)) x y

/-- The vertices are numbered by `Fin 9`. -/
def vtxNum : sixGMap.Vtx → Fin 9 := liftQ vl (by decide +kernel) (by decide +kernel)

theorem bijective_vtxNum : Function.Bijective vtxNum :=
  bijective_liftQ _ _ _ vrep (fun x => exists_of_bounded (vtx_walk x)) (by decide +kernel)

theorem card_vtx : Nat.card sixGMap.Vtx = 9 := by
  rw [Nat.card_eq_of_bijective _ bijective_vtxNum, Nat.card_eq_fintype_card, Fintype.card_fin]

theorem card_edge : Nat.card sixGMap.Edge = 21 :=
  (Nat.card_eq_of_bijective _ (bijective_liftQ el (by decide +kernel) (by decide +kernel) erep
    (fun x => exists_of_bounded (edge_walk x)) (by decide +kernel))).trans (by simp)

theorem card_face : Nat.card sixGMap.Face = 13 :=
  (Nat.card_eq_of_bijective _ (bijective_liftQ fl (by decide +kernel) (by decide +kernel) frep
    (fun x => exists_of_bounded (face_walk x)) (by decide +kernel))).trans (by simp)

/-- `V − E + F = 9 − 21 + 13 = 1`: the surface is a projective plane. -/
theorem euler_sixGMap : sixGMap.euler = 1 := by
  rw [GMap.euler, card_vtx, card_edge, card_face]
  norm_num

theorem inc_iff :
    ∀ (i : Fin 9) (l : Fin 6), (∃ d, vl d = i ∧ line d = l) ↔ Inc i l := by
  decide +kernel

/-- A flag is on line `l` at vertex `v` iff the vertex is on the line in the table `Inc`. -/
theorem on_iff (v : sixGMap.Vtx) (l : Fin 6) :
    (∃ d, sixGMap.vtx d = v ∧ line d = l) ↔ Inc (vtxNum v) l := by
  induction v using Quot.ind with
  | mk d₀ =>
    simp only [← GMap.vtx.eq_1, vtx_eq_iff]
    exact inc_iff _ l

/-- Going along a line: at the same vertex and on the same line, the other edge. -/
def straight : Fin 84 → Fin 84 := tab straightL

theorem straight_spec : ∀ x : Fin 84,
    vl (straight x) = vl x ∧ line (straight x) = line x := by
  decide +kernel

theorem line_walk : ∀ x : Fin 84, ∃ k < 4,
    vl ((sixGMap.a0 ∘ straight)^[k] x) = vl (lrep (line x)) ∧
      line ((sixGMap.a0 ∘ straight)^[k] x) = line x := by
  decide +kernel

theorem line_lrep : ∀ l : Fin 6, line (lrep l) = l := by decide +kernel

/-- The map of the six lines `AB, BC, CA, a, b, c` of `six`, as a pseudoline map. -/
def sixMap : PseudolineMap (Fin 84) (Fin 6) where
  M := sixGMap
  line := line
  line_a0 := by decide +kernel
  line_a2 := by decide +kernel
  pass := by
    intro d
    rw [Nat.card_congr (Equiv.subtypeEquivRight fun e => by rw [vtx_eq_iff]),
      Nat.card_eq_fintype_card, Fintype.card_subtype]
    revert d
    decide +kernel
  conn := by
    have hR : ∀ x : Fin 84, EqvGen (fun x y => y = sixGMap.a0 x ∨
        (sixGMap.vtx y = sixGMap.vtx x ∧ line y = line x)) x (sixGMap.a0 (straight x)) :=
      fun x => EqvGen.trans _ _ _
        (EqvGen.rel _ _ (.inr ⟨(vtx_eq_iff _ _).2 (straight_spec x).1, (straight_spec x).2⟩))
        (EqvGen.rel _ _ (.inl rfl))
    have key : ∀ x : Fin 84, EqvGen (fun x y => y = sixGMap.a0 x ∨
        (sixGMap.vtx y = sixGMap.vtx x ∧ line y = line x)) x (lrep (line x)) := by
      intro x
      obtain ⟨k, -, hv, hl⟩ := line_walk x
      refine EqvGen.trans _ _ _ (eqvGen_iterate _ hR k x) (EqvGen.rel _ _ (.inr ⟨?_, ?_⟩))
      · exact (vtx_eq_iff _ _).2 hv.symm
      · rw [line_lrep]; exact hl.symm
    intro d e h
    exact EqvGen.trans _ _ _ (key d) (h ▸ EqvGen.symm _ _ (key e))
  two := by
    intro d
    simp only [vtx_eq_iff]
    revert d
    decide +kernel
  meet := by
    intro l l' h
    simp only [on_iff]
    rw [← bijective_vtxNum.existsUnique_iff (p := fun i => Inc i l ∧ Inc i l')]
    have key : ∀ l l' : Fin 6, l ≠ l' →
        ∃ i, (Inc i l ∧ Inc i l') ∧ ∀ j, Inc j l ∧ Inc j l' → j = i := by
      decide +kernel
    exact key l l' h
  euler := euler_sixGMap

/-! ### The theorem of page 24 refuted -/

theorem on_sixMap (v : sixMap.M.Vtx) (l : Fin 6) : sixMap.On v l ↔ Inc (vtxNum v) l :=
  on_iff v l

theorem inc_through :
    ∀ a b c : Fin 6, (∃ i, Inc i a ∧ Inc i b ∧ Inc i c) ↔ Through six a b c := by
  decide +kernel

/-- **The map is that of `six`**: three of its lines are concurrent iff they are concurrent as
lines of `six` (two of them equal, or the determinant of their triples vanishes). -/
@[montpellier "80, 24"]
theorem C_sixMap_iff (a b c : Fin 6) : C sixMap.On a b c ↔ Through six a b c := by
  rw [← inc_through]
  simp only [C, on_sixMap]
  exact (bijective_vtxNum.surjective.exists (p := fun i => Inc i a ∧ Inc i b ∧ Inc i c)).symm

/-- No two distinct vertices of `sixMap` meet every line. -/
theorem sixMap_not_two_pencils :
    ¬∃ p q : sixMap.M.Vtx, p ≠ q ∧ ∀ l, sixMap.On p l ∨ sixMap.On q l := by
  rintro ⟨p, q, hpq, h⟩
  simp only [on_sixMap] at h
  have key : ∀ i j : Fin 9, i ≠ j → ¬∀ l, Inc i l ∨ Inc j l := by decide +kernel
  exact key _ _ (bijective_vtxNum.injective.ne hpq) h

/-- `sixMap` contains no five lines in general position. -/
theorem sixMap_no_II5 : ¬HasII5 sixMap.On := by
  simp only [HasII5, GP5, GP4, C_sixMap_iff]
  decide +kernel

/-- `sixMap` contains no complete quadrangle. -/
theorem not_hasIII6_sixMap : ¬HasIII6 sixMap.On := by
  rintro ⟨p, q, r, s, h⟩
  have key : ¬HasIII6 Inc := by
    unfold HasIII6 J NC
    decide +kernel
  simp only [J, NC, on_sixMap] at h
  exact key ⟨vtxNum p, vtxNum q, vtxNum r, vtxNum s, h⟩

/-- **The theorem of page 24, as written, is false.** The six straight lines of the edition's
Example 12 (a triangle `ABC` and one more line through each vertex) have no two vertices meeting
every line, number `N = 6 ≥ 5`, and contain no `II_5`; their map is neither `III_6` (three triple
points, not four) nor `IV_7` (six lines, not seven). -/
@[montpellier "80, 24"]
theorem not_page24Theorem : ¬Page24Theorem := by
  intro h
  rcases h sixMap sixMap_not_two_pencils (by simp) sixMap_no_II5 with ⟨h6, -⟩ | ⟨h7, -⟩
  · exact not_hasIII6_sixMap h6
  · simp at h7

end Grothendieck.Folder80Page24
