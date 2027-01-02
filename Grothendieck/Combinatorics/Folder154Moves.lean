/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import Grothendieck.Combinatorics.Folder154Surfaces
import Grothendieck.Attr

/-!
# Folder 154, page 8: the surfaces under the five maps

Page 8 says that the surfaces under `𝒳₂` and `𝒳₃` are homeomorphic, and those under
`𝒳₀, 𝒳₁, 𝒳₁'` too. Here each family is joined by elementary moves of maps (`GMap`).

## The moves

* `Contract M N`: contract edges which form disjoint stars, each of them joining two different
  vertices;
* `Contract (dual M) (dual N)`: the dual move, erase edges, each of them between two different
  faces;
* `Collapse M N`: flatten faces with two sides, which are different edges, into one edge;
* `star M F`: put a vertex inside the faces of `F` and join it to their corners.

`Step` is one of these moves and `SameSurface` the equivalence relation they generate. The last move
is a generator, not a composite of the others: they act on disjoint stars, so that the number of
steps needed to join a new vertex to the corners of a face would depend on its number of sides.

## Main results

* `contract_X₃`, `collapse_X₂`: contracting the `2m` edges across the band of `𝒳₃` makes its `2m`
  squares two-sided, and flattening these gives `𝒳₂`; `sameSurface_X₂_X₃`;
* `contract_X₁`: `𝒳₁` is `𝒳₁'` with every second side of the supersingular faces contracted;
* `contract_star`, `erase_loops`: with a vertex inside each supersingular face of `𝒳₁'` and the
  edges from it contracted, the sides of the face are loops, and erasing them gives `𝒳₀`;
  `sameSurface_X₀_X₁'`, `sameSurface_X₀_X₁`.

## What is not proved

**That a move keeps the surface up to homeomorphism** is the topological fact behind the
definitions; it is not proved in Lean, where a map has no underlying topological space. `𝒳₀` is a
map with marked vertices, as in `Folder154Surfaces`; that a system of pseudo-lines gives one is not
proved either.

## References

* A. Grothendieck, Folder 154, p. 8 (reading `transcripts/154/154.modern.tex`)
-/

@[expose] public section

namespace Grothendieck.Folder154Moves

open Folder80Maps2 Folder154Surfaces Function

universe u

/-! ## The moves -/

section Moves

variable {D D' : Type*}

/-- The dual map: vertices and faces are exchanged. -/
def dual (M : GMap D) : GMap D where
  a0 := M.a2
  a1 := M.a1
  a2 := M.a0
  a0_a0 := M.a2_a2
  a1_a1 := M.a1_a1
  a2_a2 := M.a0_a0
  a0_ne := M.a2_ne
  a1_ne := M.a1_ne
  a2_ne := M.a0_ne
  a0_a2 d := (M.a0_a2 d).symm
  a02_ne d := by rw [← M.a0_a2]; exact M.a02_ne d

/-- Turning around a vertex after the contraction of the edges `E`: from a flag of `E` one goes to
the other end of its edge and turns on, until a flag outside `E`. -/
inductive Through (M : GMap D) (E : D → Prop) : D → D → Prop
  | stop (x : D) (h : ¬ E x) : Through M E x x
  | next (x y : D) (h : E x) (h' : Through M E (M.a1 (M.a0 x)) y) : Through M E x y

/-- `N` is `M` with the edges `E` contracted. Each of these edges has an end, different from the
other one, where there is no other edge of `E` (`leaf`): they form disjoint stars. -/
@[montpellier "154, 8"]
structure Contract (M : GMap D) (N : GMap D') where
  /-- The flags of the contracted edges. -/
  E : D → Prop
  E_a0 : ∀ x, E (M.a0 x) ↔ E x
  E_a2 : ∀ x, E (M.a2 x) ↔ E x
  leaf : ∀ x, E x → ∃ z, (z = x ∨ z = M.a0 x) ∧ M.vtx (M.a0 z) ≠ M.vtx z ∧
    ∀ y, E y → M.vtx y = M.vtx z → y = z ∨ y = M.a2 z
  /-- Something is left of each component of `M`. Without this condition the sphere with one edge
  and two vertices (four flags) would contract to the map without flags, and the Euler
  characteristic would go from `2` to `0`. -/
  stops : ∀ x, E x → ∃ y, Through M E x y
  /-- The other flags are those of `N`. -/
  f : D' → D
  f_inj : Injective f
  f_range : ∀ x, ¬ E x ↔ ∃ d, f d = x
  f_a0 : ∀ d, f (N.a0 d) = M.a0 (f d)
  f_a2 : ∀ d, f (N.a2 d) = M.a2 (f d)
  f_a1 : ∀ d, Through M E (M.a1 (f d)) (f (N.a1 d))

/-- `N` is `M` with the two-sided faces `B` flattened: the two sides of each are glued. No side is
between two faces of `B` (`B_a2`), so that something is left of each component of `M`. -/
@[montpellier "154, 8"]
structure Collapse (M : GMap D) (N : GMap D') where
  /-- The flags of the flattened faces. -/
  B : D → Prop
  B_a0 : ∀ x, B (M.a0 x) ↔ B x
  B_a1 : ∀ x, B (M.a1 x) ↔ B x
  two : ∀ x, B x → M.a0 (M.a1 x) = M.a1 (M.a0 x) ∧ M.a1 x ≠ M.a0 x
  B_a2 : ∀ x, B x → ¬ B (M.a2 x)
  /-- The other flags are those of `N`. -/
  f : D' → D
  f_inj : Injective f
  f_range : ∀ x, ¬ B x ↔ ∃ d, f d = x
  f_a0 : ∀ d, f (N.a0 d) = M.a0 (f d)
  f_a1 : ∀ d, f (N.a1 d) = M.a1 (f d)
  f_a2 : ∀ d, ¬ B (M.a2 (f d)) → f (N.a2 d) = M.a2 (f d)
  f_a2' : ∀ d, B (M.a2 (f d)) → f (N.a2 d) = M.a2 (M.a1 (M.a2 (f d)))

/-- The flags of `star M F`: for each flag of a face of `F` there are two more, on the edge which
joins its corner to the new vertex, at the corner (`sp`) and at the new vertex (`ce`). -/
inductive StarFlag (F : D → Prop)
  | old (d : D)
  | sp (d : D) (h : F d)
  | ce (d : D) (h : F d)

open Classical in
/-- `M` with a vertex inside each face of `F`, joined to the corners of the face. -/
@[montpellier "154, 8"]
noncomputable def star (M : GMap D) (F : D → Prop) (F_a0 : ∀ d, F (M.a0 d) ↔ F d)
    (F_a1 : ∀ d, F (M.a1 d) ↔ F d) : GMap (StarFlag F) where
  a0
    | .old d => .old (M.a0 d)
    | .sp d h => .ce d h
    | .ce d h => .sp d h
  a1
    | .old d => if h : F d then .sp d h else .old (M.a1 d)
    | .sp d _ => .old d
    | .ce d h => .ce (M.a0 d) ((F_a0 d).2 h)
  a2
    | .old d => .old (M.a2 d)
    | .sp d h => .sp (M.a1 d) ((F_a1 d).2 h)
    | .ce d h => .ce (M.a1 d) ((F_a1 d).2 h)
  a0_a0 := by rintro (d | ⟨d, h⟩ | ⟨d, h⟩) <;> simp [M.a0_a0]
  a1_a1 := by
    rintro (d | ⟨d, h⟩ | ⟨d, h⟩)
    · by_cases h : F d
      · simp [h]
      · simp [h, F_a1, M.a1_a1]
    · simp [h]
    · simp [M.a0_a0]
  a2_a2 := by rintro (d | ⟨d, h⟩ | ⟨d, h⟩) <;> simp [M.a2_a2, M.a1_a1]
  a0_ne := by rintro (d | ⟨d, h⟩ | ⟨d, h⟩) <;> simp [M.a0_ne]
  a1_ne := by
    rintro (d | ⟨d, h⟩ | ⟨d, h⟩)
    · by_cases h : F d <;> simp [h, M.a1_ne]
    · simp
    · simp [M.a0_ne]
  a2_ne := by rintro (d | ⟨d, h⟩ | ⟨d, h⟩) <;> simp [M.a2_ne, M.a1_ne]
  a0_a2 := by rintro (d | ⟨d, h⟩ | ⟨d, h⟩) <;> simp [M.a0_a2]
  a02_ne := by rintro (d | ⟨d, h⟩ | ⟨d, h⟩) <;> simp [M.a02_ne]

/-- One move, from a map to another. -/
@[montpellier "154, 8"]
inductive Step : (Σ D : Type u, GMap D) → (Σ D : Type u, GMap D) → Prop
  | contract {D D' : Type u} {M : GMap D} {N : GMap D'} (c : Contract M N) : Step ⟨D, M⟩ ⟨D', N⟩
  | erase {D D' : Type u} {M : GMap D} {N : GMap D'} (c : Contract (dual M) (dual N)) :
      Step ⟨D, M⟩ ⟨D', N⟩
  | collapse {D D' : Type u} {M : GMap D} {N : GMap D'} (c : Collapse M N) : Step ⟨D, M⟩ ⟨D', N⟩
  | star {D : Type u} (M : GMap D) (F : D → Prop) (h0 : ∀ d, F (M.a0 d) ↔ F d)
      (h1 : ∀ d, F (M.a1 d) ↔ F d) : Step ⟨D, M⟩ ⟨StarFlag F, Folder154Moves.star M F h0 h1⟩

/-- Two maps joined by moves, in the two directions. -/
@[montpellier "154, 8"]
def SameSurface {D D' : Type u} (M : GMap D) (N : GMap D') : Prop :=
  Relation.EqvGen Step ⟨D, M⟩ ⟨D', N⟩

/-- What is kept by `a1` and `a2` is constant at a vertex. -/
theorem of_vtx {M : GMap D} (A : D → Prop) (h1 : ∀ x, A (M.a1 x) ↔ A x)
    (h2 : ∀ x, A (M.a2 x) ↔ A x) {x y : D} (h : M.vtx x = M.vtx y) : A x ↔ A y :=
  eqvGen_iff A (by rintro x y (rfl | rfl); exacts [(h1 x).symm, (h2 x).symm])
    (Quot.eqvGen_exact h)

theorem inner_a0 {M : GMap D} (C : Cut M) (t : Flag3 C.Q) :
    Cut.Inner (C.map.a0 t) ↔ Cut.Inner t := by
  rcases t with d | ⟨d, h⟩ | ⟨d, h⟩ <;> rfl

theorem inner_a1 {M : GMap D} (C : Cut M) (t : Flag3 C.Q) :
    Cut.Inner (C.map.a1 t) ↔ Cut.Inner t := by
  rcases t with d | ⟨d, h⟩ | ⟨d, h⟩
  · by_cases h : C.Q d
    · rw [C.a1_old_pos h]; rfl
    · rw [C.a1_old_neg h]; rfl
  all_goals rfl

end Moves

variable {D : Type*} {M : GMap D} (K : Marking M)

/-- `𝒳₀` with the corners at the marked vertices cut, the inner sides of the cuts being joined by
`nu`; `𝒳₁'` is the case `nu = a2`. -/
def cutBy (nu : D → D) (S_nu : ∀ d, K.S d → K.S (nu d)) (nu_nu : ∀ d, nu (nu d) = d)
    (nu_ne : ∀ d, nu d ≠ d) : Cut M where
  Q := K.S
  Q_a1 := K.S_a1
  nu := nu
  Q_nu := S_nu
  nu_nu := nu_nu
  nu_ne := nu_ne

/-- The flags `d` and `a2 d` are on one edge at a vertex. An involution of a map over `𝒳₀` which
changes the underlying flag by `a2` at most keeps this pair. -/
theorem pair_iff {T : Type*} (base : T → D) (g : T → T) (hS : ∀ t, K.S (base (g t)) ↔ K.S (base t))
    (hg : ∀ t, K.S (base t) → base (g t) = base t ∨ base (g t) = M.a2 (base t)) {d : D}
    (hd : K.S d) (t : T) :
    (base (g t) = d ∨ base (g t) = M.a2 d) ↔ (base t = d ∨ base t = M.a2 d) := by
  by_cases h : K.S (base t)
  · rcases hg t h with e | e
    · rw [e]
    · rw [e, GMap.a2_eq_iff, GMap.a2_eq_iff, M.a2_a2, or_comm]
  · have h2 : ∀ e, ¬ K.S e → ¬ (e = d ∨ e = M.a2 d) := by
      rintro e he (rfl | rfl)
      exacts [he hd, he ((K.S_a2 d).2 hd)]
    exact iff_of_false (h2 _ (mt (hS t).1 h)) (h2 _ h)

/-! ## `𝒳₂` and `𝒳₃` -/

section Band

open Classical in
/-- The opposite flag at a marked vertex, extended to all flags. -/
noncomputable def opp' (d : D) : D := if K.S d then K.opp d else M.a1 d

theorem opp'_pos {d : D} (h : K.S d) : opp' K d = K.opp d := ite_eq_left h

/-- The common map between `𝒳₃` and `𝒳₂`: the hole of `𝒳₂` is closed by `2m` two-sided faces. -/
@[montpellier "154, 8"]
noncomputable def cutBand : Cut M :=
  cutBy K (opp' K) (fun d h => by rw [opp'_pos K h]; exact (Marking.S_opp d).2 h)
    (fun d => by
      by_cases h : K.S d
      · rw [opp'_pos K h, opp'_pos K ((Marking.S_opp d).2 h), Marking.opp_opp h]
      · rw [opp', opp', ite_eq_right h, ite_eq_right (by rwa [K.S_a1]), M.a1_a1])
    (fun d => by
      by_cases h : K.S d
      · rw [opp'_pos K h]; exact Marking.opp_ne h
      · rw [opp', ite_eq_right h]; exact M.a1_ne d)

/-- The flags of the edges across the band. -/
def Cross {Q : D → Prop} : Flag4 Q → Prop
  | .tr _ _ => True
  | _ => False

/-- A vertex of `𝒳₃` on the band comes from the corner of two flags `d`, `a2 d`. -/
theorem base_vtx_X₃ {t : Flag4 K.S} {d : D} (h : K.S d)
    (e : K.X₃.vtx t = K.X₃.vtx (.tr d h)) : K.base₃ t = d ∨ K.base₃ t = M.a2 d := by
  refine (of_vtx (fun t => K.base₃ t = d ∨ K.base₃ t = M.a2 d)
    (pair_iff K K.base₃ K.X₃.a1 (fun t => Marking.S_of_vtx (K.over₃.vtx_a1 t)) ?_ h)
    (pair_iff K K.base₃ K.X₃.a2 (fun t => Marking.S_of_vtx (K.over₃.vtx_a2 t)) ?_ h) e).2 (.inl rfl)
  · rintro (e | ⟨e, h'⟩ | ⟨e, h'⟩ | ⟨e, h'⟩) he
    · exact .inl (congrArg K.base₃ (Marking.X₃_a1_pos K (d := e) he) |>.trans rfl)
    all_goals exact .inl rfl
  · rintro (e | ⟨e, h'⟩ | ⟨e, h'⟩ | ⟨e, h'⟩) -
    exacts [.inr rfl, .inl rfl, .inl rfl, .inr rfl]

/-- **The edges across the band of `𝒳₃` contracted.** They join opposite corners of the hole, one
at each corner. -/
@[montpellier "154, 8"]
noncomputable def contract_X₃ : Contract K.X₃ (cutBand K).map where
  E := Cross
  E_a0 := by rintro (d | ⟨d, h⟩ | ⟨d, h⟩ | ⟨d, h⟩) <;> rfl
  E_a2 := by rintro (d | ⟨d, h⟩ | ⟨d, h⟩ | ⟨d, h⟩) <;> rfl
  leaf := by
    rintro (d | ⟨d, h⟩ | ⟨d, h⟩ | ⟨d, h⟩) hd
    · exact hd.elim
    · exact hd.elim
    · exact hd.elim
    · refine ⟨_, .inl rfl, fun e => ?_, ?_⟩
      · rcases base_vtx_X₃ K h e with h' | h'
        exacts [Marking.opp_ne h h', Marking.opp_a2_ne h h']
      · rintro (e | ⟨e, h'⟩ | ⟨e, h'⟩ | ⟨e, h'⟩) he hv
        · exact he.elim
        · exact he.elim
        · exact he.elim
        · rcases base_vtx_X₃ K h hv with h'' | h''
          · exact .inl ((Flag4.tr.injEq _ _ _ _).mpr h'')
          · exact .inr ((Flag4.tr.injEq _ _ _ _).mpr h'')
  stops := by
    rintro (d | ⟨d, h⟩ | ⟨d, h⟩ | ⟨d, h⟩) hd
    exacts [hd.elim, hd.elim, hd.elim, ⟨_, .next _ _ hd (.stop _ id)⟩]
  f
    | .old d => .old d
    | .out d h => .out d h
    | .inn d h => .inn d h
  f_inj := by rintro (d | ⟨d, h⟩ | ⟨d, h⟩) (e | ⟨e, h'⟩ | ⟨e, h'⟩) he <;> cases he <;> rfl
  f_range := by
    rintro (d | ⟨d, h⟩ | ⟨d, h⟩ | ⟨d, h⟩)
    · exact iff_of_true id ⟨.old d, rfl⟩
    · exact iff_of_true id ⟨.out d h, rfl⟩
    · exact iff_of_true id ⟨.inn d h, rfl⟩
    · refine iff_of_false (not_not.2 trivial) ?_
      rintro ⟨e | ⟨e, h'⟩ | ⟨e, h'⟩, he⟩ <;> simp at he
  f_a0 := by rintro (d | ⟨d, h⟩ | ⟨d, h⟩) <;> rfl
  f_a2 := by rintro (d | ⟨d, h⟩ | ⟨d, h⟩) <;> rfl
  f_a1 := by
    rintro (d | ⟨d, h⟩ | ⟨d, h⟩)
    · by_cases h : K.S d
      · rw [Cut.a1_old_pos _ (show (cutBand K).Q d from h)]
        change Through _ _ (K.X₃.a1 (.old d)) _
        rw [Marking.X₃_a1_pos K h]; exact .stop _ id
      · rw [Cut.a1_old_neg _ (show ¬ (cutBand K).Q d from h)]
        change Through _ _ (K.X₃.a1 (.old d)) _
        rw [Marking.X₃_a1_neg K h]; exact .stop _ id
    · exact .stop _ id
    · refine .next _ _ trivial ?_
      have : K.X₃.a1 (K.X₃.a0 (K.X₃.a1 (.inn d h))) =
          .inn ((cutBand K).nu d) ((cutBand K).Q_nu d h) :=
        (Flag4.inn.injEq _ _ _ _).mpr (opp'_pos K h).symm
      exact this ▸ .stop _ id

/-- **The two-sided faces flattened**: this identifies opposite points of the boundary of the
hole. -/
@[montpellier "154, 8"]
noncomputable def collapse_X₂ : Collapse (cutBand K).map K.X₂ where
  B := Cut.Inner
  B_a0 := inner_a0 _
  B_a1 := inner_a1 _
  two := by
    rintro (d | ⟨d, h⟩ | ⟨d, h⟩) hd
    · exact hd.elim
    · exact hd.elim
    · have h : K.S d := h
      constructor
      · refine (Flag3.inn.injEq _ _ _ _).mpr ?_
        change M.a1 (opp' K d) = opp' K (M.a1 d)
        rw [opp'_pos K h, opp'_pos K ((K.S_a1 d).2 h), Marking.opp_a1 h]
      · intro e
        have := (Flag3.inn.injEq _ _ _ _).mp e
        change opp' K d = M.a1 d at this
        rw [opp'_pos K h] at this
        exact Marking.opp_a1_ne d this
  B_a2 := by rintro (d | ⟨d, h⟩ | ⟨d, h⟩) hd <;> first | exact hd.elim | exact id
  f
    | .old d => .old d
    | .out d h => .out d h
  f_inj := by rintro (d | ⟨d, h⟩) (e | ⟨e, h'⟩) he <;> cases he <;> rfl
  f_range := by
    rintro (d | ⟨d, h⟩ | ⟨d, h⟩)
    · exact iff_of_true id ⟨.old d, rfl⟩
    · exact iff_of_true id ⟨.out d h, rfl⟩
    · refine iff_of_false (not_not.2 trivial) ?_
      rintro ⟨e | ⟨e, h'⟩, he⟩ <;> simp at he
  f_a0 := by rintro (d | ⟨d, h⟩) <;> rfl
  f_a1 := by
    rintro (d | ⟨d, h⟩)
    · by_cases h : K.S d
      · rw [Marking.X₂_a1_pos K h]; exact (Cut.a1_old_pos _ (show (cutBand K).Q d from h)).symm
      · rw [Marking.X₂_a1_neg K h]; exact (Cut.a1_old_neg _ (show ¬ (cutBand K).Q d from h)).symm
    · rfl
  f_a2 := by
    rintro (d | ⟨d, h⟩) hd
    · rfl
    · exact absurd trivial hd
  f_a2' := by
    rintro (d | ⟨d, h⟩) hd
    · exact hd.elim
    · exact (Flag3.out.injEq _ _ _ _).mpr (opp'_pos K h).symm

end Band

/-- **Page 8**: `𝒳₂` and `𝒳₃` have the same underlying surface, in the sense of the moves. -/
@[montpellier "154, 8"]
theorem sameSurface_X₂_X₃ {D : Type u} {M : GMap D} (K : Marking M) : SameSurface K.X₂ K.X₃ :=
  .symm _ _ (.trans _ _ _ (.rel _ _ (.contract (contract_X₃ K)))
    (.rel _ _ (.collapse (collapse_X₂ K))))

/-! ## `𝒳₁` and `𝒳₁'` -/

section Disc

/-- A marked vertex is not of order `1`. -/
theorem a1_ne_a2 {d : D} (h : K.S d) : M.a1 d ≠ M.a2 d := by
  intro e
  obtain ⟨m, h0, hm⟩ := K.ord4 d h
  have : ord M d = 1 := minimalPeriod_eq_one_iff_isFixedPt.2 (by
    change M.a2 (M.a1 d) = d; rw [e, M.a2_a2])
  omega

theorem pair_a1_X₁' {d : D} (h : K.S d) (t : Flag3 K.cut₁'.Q) :
    (Cut.base (K.X₁'.a1 t) = d ∨ Cut.base (K.X₁'.a1 t) = M.a2 d) ↔
      (Cut.base t = d ∨ Cut.base t = M.a2 d) := by
  refine pair_iff K Cut.base K.X₁'.a1 (fun t => Marking.S_of_vtx (K.over₁'.vtx_a1 t)) ?_ h t
  rintro (e | ⟨e, h'⟩ | ⟨e, h'⟩) he
  · exact .inl (congrArg Cut.base (K.cut₁'.a1_old_pos (d := e) he) |>.trans rfl)
  · exact .inl rfl
  · exact .inr rfl

theorem pair_a2_X₁' {d : D} (h : K.S d) (t : Flag3 K.cut₁'.Q) :
    (Cut.base (K.X₁'.a2 t) = d ∨ Cut.base (K.X₁'.a2 t) = M.a2 d) ↔
      (Cut.base t = d ∨ Cut.base t = M.a2 d) := by
  refine pair_iff K Cut.base K.X₁'.a2 (fun t => Marking.S_of_vtx (K.over₁'.vtx_a2 t)) ?_ h t
  rintro (e | ⟨e, h'⟩ | ⟨e, h'⟩) -
  exacts [.inr rfl, .inl rfl, .inl rfl]

/-- The flags of the new sides which are on the stable faces. -/
def StableSide : Flag3 K.cut₁'.Q → Prop
  | .old _ => False
  | .out d _ => ¬ K.sub d
  | .inn d _ => ¬ K.sub d

/-- **`𝒳₁` is `𝒳₁'` with the sides of the supersingular faces on the stable faces contracted.** -/
@[montpellier "154, 8"]
noncomputable def contract_X₁ : Contract K.X₁' K.X₁ where
  E := StableSide K
  E_a0 := by
    rintro (d | ⟨d, h⟩ | ⟨d, h⟩)
    exacts [Iff.rfl, not_congr (K.sub_a1 d h), not_congr (K.sub_a1 d h)]
  E_a2 := by rintro (d | ⟨d, h⟩ | ⟨d, h⟩) <;> rfl
  leaf := by
    have key : ∀ {d} (h : K.S d) (h' : ¬ K.sub d) (z : Flag3 K.cut₁'.Q), Cut.base z = d →
        ∀ y, StableSide K y → K.X₁'.vtx y = K.X₁'.vtx z → Cut.base y = d := by
      intro d h h' z hz y hy e
      rcases (of_vtx (fun t => Cut.base t = d ∨ Cut.base t = M.a2 d) (pair_a1_X₁' K h)
        (pair_a2_X₁' K h) e).2 (.inl hz) with h1 | h1
      · exact h1
      · refine absurd ((K.sub_a2 d h).2 h') ?_
        rw [← h1]
        rcases y with e | ⟨e, he⟩ | ⟨e, he⟩
        exacts [hy.elim, hy, hy]
    have ne : ∀ {d} (_ : K.S d) (z : Flag3 K.cut₁'.Q), Cut.base z = d →
        ∀ y, Cut.base y = M.a1 d → K.X₁'.vtx y ≠ K.X₁'.vtx z := by
      intro d h z hz y hy e
      rcases (of_vtx (fun t => Cut.base t = d ∨ Cut.base t = M.a2 d) (pair_a1_X₁' K h)
        (pair_a2_X₁' K h) e).2 (.inl hz) with h1 | h1
      exacts [M.a1_ne d (hy.symm.trans h1), a1_ne_a2 K h (hy.symm.trans h1)]
    rintro (d | ⟨d, h⟩ | ⟨d, h⟩) hd
    · exact hd.elim
    · refine ⟨_, .inl rfl, ne h _ rfl _ rfl, fun y hy e => ?_⟩
      have := key h hd _ rfl y hy e
      rcases y with e' | ⟨e', he⟩ | ⟨e', he⟩ <;> obtain rfl : e' = d := this
      exacts [hy.elim, .inl rfl, .inr rfl]
    · refine ⟨_, .inl rfl, ne h _ rfl _ rfl, fun y hy e => ?_⟩
      have := key h hd _ rfl y hy e
      rcases y with e' | ⟨e', he⟩ | ⟨e', he⟩ <;> obtain rfl : e' = d := this
      exacts [hy.elim, .inr rfl, .inl rfl]
  stops := by
    rintro (d | ⟨d, h⟩ | ⟨d, h⟩) hd
    · exact hd.elim
    · exact ⟨_, .next _ _ hd (.stop _ id)⟩
    · refine ⟨_, .next _ _ hd (.stop _ (not_not.2 ?_))⟩
      exact (K.sub_a2 _ ((K.S_a1 d).2 h)).2 (mt (K.sub_a1 d h).1 hd)
  f
    | .old d => .old d
    | .out d h => .out d h.1
    | .inn d h => .inn d h.1
  f_inj := by rintro (d | ⟨d, h⟩ | ⟨d, h⟩) (e | ⟨e, h'⟩ | ⟨e, h'⟩) he <;> cases he <;> rfl
  f_range := by
    rintro (d | ⟨d, h⟩ | ⟨d, h⟩)
    · exact iff_of_true id ⟨.old d, rfl⟩
    · refine ⟨fun h' => ⟨.out d ⟨h, not_not.1 h'⟩, rfl⟩, ?_⟩
      rintro ⟨e | ⟨e, h'⟩ | ⟨e, h'⟩, he⟩ <;> cases he
      exact not_not.2 h'.2
    · refine ⟨fun h' => ⟨.inn d ⟨h, not_not.1 h'⟩, rfl⟩, ?_⟩
      rintro ⟨e | ⟨e, h'⟩ | ⟨e, h'⟩, he⟩ <;> cases he
      exact not_not.2 h'.2
  f_a0 := by rintro (d | ⟨d, h⟩ | ⟨d, h⟩) <;> rfl
  f_a2 := by rintro (d | ⟨d, h⟩ | ⟨d, h⟩) <;> rfl
  f_a1 := by
    rintro (d | ⟨d, h⟩ | ⟨d, h⟩)
    · change Through _ _ (K.cut₁'.map.a1 (.old d)) _
      by_cases h : K.S d
      · rw [K.cut₁'.a1_old_pos h]
        by_cases h' : K.sub d
        · rw [Marking.X₁, K.cut₁.a1_old_pos ⟨h, h'⟩]; exact .stop _ (not_not.2 h')
        · rw [Marking.X₁, K.cut₁.a1_old_neg fun e => h' e.2]
          exact .next _ _ h' (.stop _ id)
      · rw [K.cut₁'.a1_old_neg h, Marking.X₁, K.cut₁.a1_old_neg fun e => h e.1]
        exact .stop _ id
    · exact .stop _ id
    · refine .next _ _ (fun h' => (K.sub_a2 d h.1).1 h' h.2) (.stop _ (not_not.2 ?_))
      exact (K.cut₁.Q_nu d h).2

/-! ## `𝒳₀` -/

/-- `𝒳₁'` with a vertex inside each supersingular face. -/
@[montpellier "154, 8"]
noncomputable def coned : GMap (StarFlag (Cut.Inner (Q := K.cut₁'.Q))) :=
  star K.X₁' Cut.Inner (inner_a0 _) (inner_a1 _)

/-- `𝒳₀` with a loop around each corner at the marked vertices. -/
@[montpellier "154, 8"]
def cutLoops : Cut M := cutBy K M.a1 (fun d h => (K.S_a1 d).2 h) M.a1_a1 M.a1_ne

/-- The flags of the edges from the new vertices. -/
def Spoke {T : Type*} {F : T → Prop} : StarFlag F → Prop
  | .old _ => False
  | _ => True

/-- **The edges from the new vertices contracted**: a star for each supersingular face, whose sides
become loops. -/
@[montpellier "154, 8"]
noncomputable def contract_star : Contract (coned K) (cutLoops K).map where
  E := Spoke
  E_a0 := by rintro (d | ⟨d, h⟩ | ⟨d, h⟩) <;> rfl
  E_a2 := by rintro (d | ⟨d, h⟩ | ⟨d, h⟩) <;> rfl
  leaf := by
    have key : ∀ (d : D) (h : K.S d) (y : StarFlag (Cut.Inner (Q := K.cut₁'.Q))),
        (coned K).vtx y = (coned K).vtx (.sp (.inn d h) trivial) →
        match y with
          | .old t => Cut.base t = d ∨ Cut.base t = M.a2 d
          | .sp t _ => Cut.base t = d ∨ Cut.base t = M.a2 d
          | .ce _ _ => False := by
      intro d h y e
      refine (of_vtx (fun y => match y with
          | .old t => Cut.base t = d ∨ Cut.base t = M.a2 d
          | .sp t _ => Cut.base t = d ∨ Cut.base t = M.a2 d
          | .ce _ _ => False) ?_ ?_ e).2 (.inl rfl)
      · rintro (t | ⟨t, ht⟩ | ⟨t, ht⟩)
        · by_cases ht : Cut.Inner t
          · rw [show (coned K).a1 (.old t) = .sp t ht from dite_eq_left ht]
          · rw [show (coned K).a1 (.old t) = .old (K.X₁'.a1 t) from dite_eq_right ht]
            exact pair_a1_X₁' K h t
        · rfl
        · rfl
      · rintro (t | ⟨t, ht⟩ | ⟨t, ht⟩)
        exacts [pair_a2_X₁' K h t, pair_a1_X₁' K h t, Iff.rfl]
    have main : ∀ (d : D) (h : K.S d),
        (coned K).vtx ((coned K).a0 (.sp (.inn d h) trivial)) ≠
          (coned K).vtx (.sp (.inn d h) trivial) ∧
        ∀ y, Spoke y → (coned K).vtx y = (coned K).vtx (.sp (.inn d h) trivial) →
          y = .sp (.inn d h) trivial ∨ y = (coned K).a2 (.sp (.inn d h) trivial) := by
      refine fun d h => ⟨fun e => key d h _ e, ?_⟩
      rintro (t | ⟨t, ht⟩ | ⟨t, ht⟩) hy e
      · exact hy.elim
      · rcases t with e' | ⟨e', h'⟩ | ⟨e', h'⟩
        · exact ht.elim
        · exact ht.elim
        · rcases key d h _ e with h1 | h1
          · obtain rfl : e' = d := h1
            exact .inl rfl
          · obtain rfl : e' = M.a2 d := h1
            exact .inr rfl
      · exact (key d h _ e).elim
    rintro (t | ⟨t, ht⟩ | ⟨t, ht⟩) hd
    · exact hd.elim
    · rcases t with d | ⟨d, h⟩ | ⟨d, h⟩
      exacts [ht.elim, ht.elim, ⟨_, .inl rfl, main d h⟩]
    · rcases t with d | ⟨d, h⟩ | ⟨d, h⟩
      exacts [ht.elim, ht.elim, ⟨_, .inr rfl, main d h⟩]
  stops := by
    rintro (t | ⟨t, ht⟩ | ⟨t, ht⟩) hd
    exacts [hd.elim, ⟨_, .next _ _ hd (.next _ _ trivial (.stop _ id))⟩,
      ⟨_, .next _ _ hd (.stop _ id)⟩]
  f t := .old t
  f_inj _ _ h := by injection h
  f_range := by
    rintro (d | ⟨d, h⟩ | ⟨d, h⟩)
    · exact iff_of_true id ⟨d, rfl⟩
    · exact iff_of_false (not_not.2 trivial) (by rintro ⟨e, he⟩; injection he)
    · exact iff_of_false (not_not.2 trivial) (by rintro ⟨e, he⟩; injection he)
  f_a0 := by rintro (d | ⟨d, h⟩ | ⟨d, h⟩) <;> rfl
  f_a2 := by rintro (d | ⟨d, h⟩ | ⟨d, h⟩) <;> rfl
  f_a1 := by
    rintro (d | ⟨d, h⟩ | ⟨d, h⟩)
    · have e : (coned K).a1 (.old (.old d)) = .old (K.X₁'.a1 (.old d)) := dite_eq_right id
      change Through _ _ ((coned K).a1 (.old (.old d))) _
      rw [e]; exact .stop _ id
    · have e : (coned K).a1 (.old (.out d h)) = .old (K.X₁'.a1 (.out d h)) := dite_eq_right id
      change Through _ _ ((coned K).a1 (.old (.out d h))) _
      rw [e]; exact .stop _ id
    · have e : (coned K).a1 (.old (.inn d h)) = .sp (.inn d h) trivial :=
        dite_eq_left (show Cut.Inner (Flag3.inn d h) from trivial)
      exact e ▸ .next _ _ trivial (.next _ _ trivial (.stop _ id))

/-- The flags of the loops. -/
def Loop {Q : D → Prop} : Flag3 Q → Prop
  | .old _ => False
  | _ => True

/-- **The loops erased**: each of them is between a face with one side and another face, and `𝒳₀` is
left. -/
@[montpellier "154, 8"]
noncomputable def erase_loops : Contract (dual (cutLoops K).map) (dual M) where
  E := Loop
  E_a0 := by rintro (d | ⟨d, h⟩ | ⟨d, h⟩) <;> rfl
  E_a2 := by rintro (d | ⟨d, h⟩ | ⟨d, h⟩) <;> rfl
  leaf := by
    have key : ∀ (d : D) (h : (cutLoops K).Q d) (y : Flag3 (cutLoops K).Q),
        (dual (cutLoops K).map).vtx y = (dual (cutLoops K).map).vtx (.inn d h) →
        match y with
          | .inn e _ => e = d ∨ e = M.a1 d
          | _ => False := by
      intro d h y e
      refine (of_vtx (fun y => match y with
          | .inn e _ => e = d ∨ e = M.a1 d
          | _ => False) ?_ ?_ e).2 (.inl rfl)
      · rintro (e | ⟨e, h'⟩ | ⟨e, h'⟩)
        · change (match (cutLoops K).map.a1 (.old e) with
            | .inn e _ => e = d ∨ e = M.a1 d
            | _ => False) ↔ False
          by_cases h' : (cutLoops K).Q e
          · rw [Cut.a1_old_pos _ h']
          · rw [Cut.a1_old_neg _ h']
        · rfl
        · change (M.a1 e = d ∨ M.a1 e = M.a1 d) ↔ _
          rw [GMap.a1_eq_iff, GMap.a1_eq_iff, M.a1_a1, or_comm]
      · rintro (e | ⟨e, h'⟩ | ⟨e, h'⟩)
        · rfl
        · rfl
        · change (M.a1 e = d ∨ M.a1 e = M.a1 d) ↔ _
          rw [GMap.a1_eq_iff, GMap.a1_eq_iff, M.a1_a1, or_comm]
    have main : ∀ (d : D) (h : (cutLoops K).Q d),
        (dual (cutLoops K).map).vtx ((dual (cutLoops K).map).a0 (.inn d h)) ≠
          (dual (cutLoops K).map).vtx (.inn d h) ∧
        ∀ y, Loop y → (dual (cutLoops K).map).vtx y = (dual (cutLoops K).map).vtx (.inn d h) →
          y = .inn d h ∨ y = (dual (cutLoops K).map).a2 (.inn d h) := by
      refine fun d h => ⟨fun e => key d h _ e, ?_⟩
      rintro (e | ⟨e, h'⟩ | ⟨e, h'⟩) hy hv
      · exact hy.elim
      · exact (key d h _ hv).elim
      · rcases key d h _ hv with rfl | rfl
        exacts [.inl rfl, .inr rfl]
    rintro (d | ⟨d, h⟩ | ⟨d, h⟩) hd
    exacts [hd.elim, ⟨_, .inr rfl, main d h⟩, ⟨_, .inl rfl, main d h⟩]
  stops := by
    rintro (d | ⟨d, h⟩ | ⟨d, h⟩) hd
    exacts [hd.elim, ⟨_, .next _ _ hd (.next _ _ trivial (.stop _ id))⟩,
      ⟨_, .next _ _ hd (.stop _ id)⟩]
  f d := .old d
  f_inj _ _ h := by injection h
  f_range := by
    rintro (d | ⟨d, h⟩ | ⟨d, h⟩)
    · exact iff_of_true id ⟨d, rfl⟩
    · exact iff_of_false (not_not.2 trivial) (by rintro ⟨e, he⟩; injection he)
    · exact iff_of_false (not_not.2 trivial) (by rintro ⟨e, he⟩; injection he)
  f_a0 _ := rfl
  f_a2 _ := rfl
  f_a1 d := by
    change Through _ _ ((cutLoops K).map.a1 (.old d)) _
    by_cases h : (cutLoops K).Q d
    · rw [Cut.a1_old_pos _ h]
      exact .next _ _ trivial (.next _ _ trivial (.stop _ id))
    · rw [Cut.a1_old_neg _ h]; exact .stop _ id

end Disc

/-- **Page 8**: `𝒳₀` and `𝒳₁'` have the same underlying surface, in the sense of the moves. -/
@[montpellier "154, 8"]
theorem sameSurface_X₀_X₁' {D : Type u} {M : GMap D} (K : Marking M) : SameSurface M K.X₁' :=
  .symm _ _ (.trans _ _ _ (.rel _ _ (.star K.X₁' Cut.Inner (inner_a0 _) (inner_a1 _)))
    (.trans _ _ _ (.rel _ _ (.contract (contract_star K))) (.rel _ _ (.erase (erase_loops K)))))

/-- **Page 8**: `𝒳₀` and `𝒳₁` have the same underlying surface, in the sense of the moves. -/
@[montpellier "154, 8"]
theorem sameSurface_X₀_X₁ {D : Type u} {M : GMap D} (K : Marking M) : SameSurface M K.X₁ :=
  .trans _ _ _ (sameSurface_X₀_X₁' K) (.rel _ _ (.contract (contract_X₁ K)))

end Grothendieck.Folder154Moves
