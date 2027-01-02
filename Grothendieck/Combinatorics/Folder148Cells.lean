/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.Combinatorics.Folder148Elliptic
public import Mathlib.Combinatorics.SimpleGraph.Finite
import Grothendieck.Attr

/-!
# Folder 148, pages 17, 25, 26, 27 and 40: counts of cells

* `Cell`, `cellGraph`, `tetra_vertices`, `tetra_edges`, `tetra_faces`, `tetra_degree`,
  `tetra_hexagon` (p. 17): the map obtained from the tetrahedron by joining, on every face, the
  middles of the edges, and the vertices to the middles of the three new segments. It has 22
  vertices, 48 edges and 28 faces, of which 24 triangles and 4 hexagons.
* `frame_orientation`, `square_structures` (p. 17): `rep(J) ≃ J × ω_J`, and the numbers 3, 2, 6 of
  base points.
* `card_involution`, `torus_cells`, `torus_quotient` (p. 26): the numbers of cells of a double
  cover; the map with 6 vertices, 8 edges and 4 squares on the sphere, and its cover, the torus with
  8 vertices, 16 edges and 8 squares.
* `trousers_cells`, `glued_cells`, `honeycomb_cells` (pp. 26, 27).
* `order_three_or_one` (p. 25), `anabelian_iff`, `anabelian_exception` (p. 40).

The maps are given by their combinatorial data only: the surfaces which carry them, the
correspondence of p. 25 with the coverings of the projective line ramified at `0`, `1`, `∞`, and
the paths between the base points of p. 17 are not formalised. The descriptions of the maps are read
on the drawings of the pages; the pages themselves only give the numbers.

## References

* A. Grothendieck, folder 148, pp. 17, 25-27, 40, transcription `transcripts/148/batch-01.fr.tex`
  and `batch-02.fr.tex`. The facsimile was read.
-/

@[expose] public section

open Finset

namespace Grothendieck.Folder148

/-! ### The subdivided tetrahedron (p. 17) -/

/-- P. 17: the vertices of the map: the vertices of the tetrahedron, the middles of its edges, and
for each pair `(i, l)` with `i ≠ l`, the middle, on the face opposite to `l`, of the segment which
cuts the corner `i`. -/
@[montpellier "148, 17"]
abbrev Cell : Type :=
  Fin 4 ⊕ {p : Fin 4 × Fin 4 // p.1 < p.2} ⊕ {p : Fin 4 × Fin 4 // p.1 ≠ p.2}

/-- P. 17: the oriented incidence between the vertices of the map: a vertex and the middle of an
edge which contains it; a vertex and the middle of a segment which cuts it; the middle of an edge
and the middle of a segment which ends there. -/
@[montpellier "148, 17"]
def cellRel : Cell → Cell → Bool
  | .inl i, .inr (.inl e) => i == e.val.1 || i == e.val.2
  | .inl i, .inr (.inr m) => i == m.val.1
  | .inr (.inl e), .inr (.inr m) =>
      (m.val.1 == e.val.1 || m.val.1 == e.val.2) && !(m.val.2 == e.val.1 || m.val.2 == e.val.2)
  | _, _ => false

/-- P. 17: the graph of the vertices and edges of the map. -/
@[montpellier "148, 17"]
def cellGraph : SimpleGraph Cell where
  Adj a b := cellRel a b = true ∨ cellRel b a = true
  symm := ⟨fun _ _ => Or.symm⟩
  loopless := ⟨by decide⟩

instance : DecidableRel cellGraph.Adj := fun a b =>
  inferInstanceAs (Decidable (cellRel a b = true ∨ cellRel b a = true))

/-- P. 17: `s₀ = 4 + 6 + 4·3 = 22`. -/
@[montpellier "148, 17"]
theorem tetra_vertices : Fintype.card Cell = 22 ∧ 4 + 6 + 4 * 3 = 22 := by decide +kernel

/-- P. 17: four vertices of order 6, six vertices of order 6, twelve of order 3. -/
@[montpellier "148, 17"]
theorem tetra_degree : (∀ i, cellGraph.degree (.inl i) = 6) ∧
    (∀ e, cellGraph.degree (.inr (.inl e)) = 6) ∧ ∀ m, cellGraph.degree (.inr (.inr m)) = 3 := by
  decide +kernel

/-- P. 17: `s₁ = 12 + 4·9 = 48`. -/
@[montpellier "148, 17"]
theorem tetra_edges : cellGraph.edgeFinset.card = 48 ∧ 12 + 4 * 9 = 48 := by
  refine ⟨?_, by norm_num⟩
  have h := cellGraph.sum_degrees_eq_twice_card_edges
  have h1 : ∑ v, cellGraph.degree v = 96 := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [tetra_degree.1, tetra_degree.2.1, tetra_degree.2.2]
    decide +kernel
  lia

/-- P. 17: the triangles: a vertex, the middle of an edge which contains it, the middle of a segment
which joins them. -/
@[montpellier "148, 17"]
abbrev Triangle : Type := {p : Cell × Cell × Cell //
  cellRel p.1 p.2.1 = true ∧ cellRel p.1 p.2.2 = true ∧ cellRel p.2.1 p.2.2 = true}

/-- P. 17: 24 triangles and 4 hexagons, `s₂ = 4·7 = 28`, and the map is on a sphere:
`s₀ - s₁ + s₂ = 2` (the last clause is not on the page). -/
@[montpellier "148, 17"]
theorem tetra_faces : Fintype.card Triangle = 24 ∧ 24 + Fintype.card (Fin 4) = 28 ∧ 4 * 7 = 28 ∧
    (22 - 48 + 28 : ℤ) = 2 := by
  refine ⟨?_, by simp, by norm_num, by norm_num⟩
  have h : (univ.filter fun p : Cell × Cell × Cell => cellRel p.1 p.2.1 = true ∧
      cellRel p.1 p.2.2 = true ∧ cellRel p.2.1 p.2.2 = true).card = 24 := by decide +kernel
  rw [← h]
  exact Fintype.card_subtype _

/-- P. 17: the vertices of the hexagon in the middle of the face opposite to `l`. -/
@[montpellier "148, 17"]
def inHexagon (l : Fin 4) : Cell → Bool
  | .inl _ => false
  | .inr (.inl e) => l != e.val.1 && l != e.val.2
  | .inr (.inr m) => m.val.2 == l

/-- P. 17: the hexagon has six vertices, each joined to two others, and a middle of a segment is
joined to two middles of edges, so that these six vertices form one cycle. Every edge of the map is
on two faces: an edge which joins two middles is on one hexagon and one triangle, the others are on
two triangles. -/
@[montpellier "148, 17"]
theorem tetra_hexagon :
    (∀ l, (univ.filter fun x => inHexagon l x = true).card = 6 ∧ ∀ x, inHexagon l x = true →
      (univ.filter fun y => inHexagon l y = true ∧ cellGraph.Adj x y).card = 2) ∧
    ∀ x y, cellRel x y = true →
      (univ.filter fun l => inHexagon l x = true ∧ inHexagon l y = true).card +
        (univ.filter fun z => cellGraph.Adj x z ∧ cellGraph.Adj y z).card = 2 := by
  decide +kernel

/-! ### The base points (p. 17) -/

/-- P. 17: the three square structures on a set with four elements, given by the pair of diagonals,
that is by an involution without fixed point. -/
@[montpellier "148, 17"]
theorem square_structures :
    (univ.filter fun s : Equiv.Perm (Fin 4) => s * s = 1 ∧ ∀ i, s i ≠ i).card = 3 := by
  decide +kernel

/-- P. 17: `rep(J) ≃ J × ω_J` for a set `J` with three elements: a frame (a total order) of `J`
is given by its first element and by the orientation of `J` which it defines. Here the frames are
the bijections `Fin 3 ≃ J`, and an orientation is compared with a given one `e₀`. So there are 6
« bipantaloniques » structures and 6 « de guingois ». -/
@[montpellier "148, 17"]
theorem frame_orientation {J : Type*} [Fintype J] [DecidableEq J] (e₀ : Fin 3 ≃ J) :
    (Function.Bijective fun e : Fin 3 ≃ J => (e 0, Equiv.Perm.sign (e.trans e₀.symm))) ∧
      Fintype.card (Fin 3 ≃ J) = 6 := by
  have h : Function.Bijective fun e : Equiv.Perm (Fin 3) => (e 0, Equiv.Perm.sign e) := by
    decide +kernel
  have h2 : (fun e : Fin 3 ≃ J => (e 0, Equiv.Perm.sign (e.trans e₀.symm))) =
      (Equiv.prodCongr e₀ (Equiv.refl ℤˣ)) ∘ (fun e : Equiv.Perm (Fin 3) =>
        (e 0, Equiv.Perm.sign e)) ∘ (Equiv.equivCongr (Equiv.refl _) e₀.symm) := by
    funext e
    simp [Equiv.equivCongr]
  refine ⟨h2 ▸ (Equiv.bijective _).comp (h.comp (Equiv.bijective _)), ?_⟩
  rw [Fintype.card_equiv e₀, Fintype.card_fin]
  rfl

/-! ### Double covers (p. 26) -/

/-- The cells of a double cover and those of the quotient: if an involution of a set of `N`
cells has `r` fixed cells and `n` orbits, then `N + r = 2 n`. -/
theorem card_involution {D : Type*} [Fintype D] [DecidableEq D] (s : Equiv.Perm D)
    (hs : ∀ x, s (s x) = x) :
    Fintype.card D + (univ.filter fun x => s x = x).card = 2 * orbits s := by
  classical
  have h1 : ∀ x y, s.SameCycle x y ↔ y = x ∨ y = s x := by
    intro x y
    constructor
    · rintro ⟨n, rfl⟩
      have hsq : s ^ 2 = 1 := Equiv.ext fun x => by rw [sq, Equiv.Perm.mul_apply, hs]; rfl
      rcases Int.even_or_odd' n with ⟨m, rfl | rfl⟩
      · left
        rw [zpow_mul, zpow_two, ← sq, hsq, one_zpow]; rfl
      · right
        rw [zpow_add, zpow_mul, zpow_two, ← sq, hsq, one_zpow, one_mul, zpow_one]
    · rintro (rfl | rfl)
      exacts [Equiv.Perm.SameCycle.refl _ _, ⟨1, by rw [zpow_one]⟩]
  let q : D → Quotient (Equiv.Perm.SameCycle.setoid s) := Quotient.mk _
  have h2 : ∀ x, (univ.filter fun y => q y = q x).card + (if s x = x then 1 else 0) = 2 := by
    intro x
    have : (univ.filter fun y => q y = q x) = {x, s x} := by
      ext y
      rw [mem_filter, mem_insert, mem_singleton, ← h1]
      exact ⟨fun h => (Quotient.exact h.2).symm, fun h => ⟨mem_univ _, Quotient.sound h.symm⟩⟩
    rw [this]
    split_ifs with h
    · rw [h]; simp
    · rw [card_pair (Ne.symm h)]
  have h3 : ∀ c, (univ.filter fun y => q y = c).card +
      ((univ.filter fun x => s x = x).filter fun y => q y = c).card = 2 := by
    intro c
    obtain ⟨x, rfl⟩ := Quotient.exists_rep c
    have : ((univ.filter fun x => s x = x).filter fun y => q y = q x).card =
        if s x = x then 1 else 0 := by
      split_ifs with h
      · rw [card_eq_one]
        refine ⟨x, ?_⟩
        ext y
        rw [mem_filter, mem_filter, mem_singleton]
        constructor
        · intro h4
          rcases (h1 x y).1 (Quotient.exact h4.2).symm with h5 | h5
          exacts [h5, h5.trans h]
        · rintro rfl; exact ⟨⟨mem_univ _, h⟩, rfl⟩
      · rw [card_eq_zero, filter_eq_empty_iff]
        intro y hy h4
        rcases (h1 x y).1 (Quotient.exact h4).symm with rfl | rfl
        · exact h (mem_filter.1 hy).2
        · exact h (((hs x).symm.trans (mem_filter.1 hy).2).symm)
    exact this ▸ h2 x
  rw [orbits, Nat.card_eq_fintype_card, ← card_univ,
    card_eq_sum_card_fiberwise (f := q) (t := univ) fun _ _ => mem_coe.2 (mem_univ _),
    card_eq_sum_card_fiberwise (s := univ.filter fun x => s x = x) (f := q) (t := univ)
      fun _ _ => mem_coe.2 (mem_univ _), ← sum_add_distrib, sum_congr rfl fun c _ => h3 c,
    sum_const, smul_eq_mul, card_univ, mul_comm]

/-- P. 26, first count: a map with 4 hexagons, 16 edges and 10 vertices, of which 4 are ramified,
has a double cover with 8 hexagons, 32 edges and 16 vertices. Here `a`, `b`, `c` are the involutions
of the sets of faces, edges and vertices of the cover. -/
@[montpellier "148, 26"]
theorem double_cover_first {F E W : Type*} [Fintype F] [Fintype E] [Fintype W]
    [DecidableEq W] {a : Equiv.Perm F} {b : Equiv.Perm E} {c : Equiv.Perm W}
    (ha : ∀ x, a (a x) = x) (hb : ∀ x, b (b x) = x) (hc : ∀ x, c (c x) = x)
    (ha' : ∀ x, a x ≠ x) (hb' : ∀ x, b x ≠ x) (hc' : (univ.filter fun x => c x = x).card = 4)
    (h1 : orbits a = 4) (h2 : orbits b = 16) (h3 : orbits c = 10) :
    Fintype.card F = 8 ∧ Fintype.card E = 32 ∧ Fintype.card W = 16 := by
  classical
  have h4 := card_involution a ha
  have h5 := card_involution b hb
  have h6 := card_involution c hc
  rw [filter_false_of_mem fun x _ => ha' x, card_empty] at h4
  rw [filter_false_of_mem fun x _ => hb' x, card_empty] at h5
  lia

/-- The vertices of the torus `(ℤ/4 × ℤ/2)`, divided in squares. The squares are named by their
lower left corners. -/
abbrev Torus42 : Type := ZMod 4 × ZMod 2

/-- P. 26: `x ↦ -x` on the vertices. -/
@[montpellier "148, 26"]
def negVertex : Equiv.Perm Torus42 := Equiv.neg _

/-- P. 26: `x ↦ -x` on the edges; `(x, false)` joins `x` to `x + (1, 0)`, and `(x, true)` joins `x`
to `x + (0, 1)`. -/
@[montpellier "148, 26"]
def negEdge : Equiv.Perm (Torus42 × Bool) where
  toFun e := (-e.1 - if e.2 then (0, 1) else (1, 0), e.2)
  invFun e := (-e.1 - if e.2 then (0, 1) else (1, 0), e.2)
  left_inv e := by simp
  right_inv e := by simp

/-- P. 26: `x ↦ -x` on the squares. -/
@[montpellier "148, 26"]
def negSquare : Equiv.Perm Torus42 where
  toFun x := -x - (1, 1)
  invFun x := -x - (1, 1)
  left_inv x := by simp
  right_inv x := by simp

/-- P. 26, second count, on the right: 8 vertices, 16 edges, 8 squares. -/
@[montpellier "148, 26"]
theorem torus_cells : Fintype.card Torus42 = 8 ∧ Fintype.card (Torus42 × Bool) = 16 := by
  decide

/-- P. 26, second count, on the left: 6 vertices, of which 4 are ramified, 8 edges, 4 squares. -/
@[montpellier "148, 26"]
theorem torus_quotient : orbits negVertex = 6 ∧ (univ.filter fun x => negVertex x = x).card = 4 ∧
    orbits negEdge = 8 ∧ orbits negSquare = 4 := by
  have h1 := card_involution negVertex (by decide)
  have h2 := card_involution negEdge (by decide)
  have h3 := card_involution negSquare (by decide)
  have e1 : (univ.filter fun x => negVertex x = x).card = 4 := by decide
  have e2 : (univ.filter fun x => negEdge x = x).card = 0 := by decide
  have e3 : (univ.filter fun x => negSquare x = x).card = 0 := by decide
  have c1 := torus_cells
  rw [e1] at h1
  rw [e2] at h2
  rw [e3] at h3
  lia

/-! ### Trousers cut in two hexagons (pp. 26, 27) -/

/-- P. 26: the trousers cut in two hexagons. The vertices are the pairs `(i, j)` with `i ≠ j`: the
end on the boundary circle `i` of the seam which joins the circles `i` and `j`. -/
@[montpellier "148, 26"]
abbrev TrouserVertex : Type := {p : Fin 3 × Fin 3 // p.1 ≠ p.2}

/-- P. 26: the edges: the seams, numbered by the circle which they do not meet, and on every
boundary circle two arcs, one for each hexagon. -/
@[montpellier "148, 26"]
abbrev TrouserEdge : Type := Fin 3 ⊕ Fin 3 × Bool

/-- P. 26: 2 hexagons, 9 edges, 6 vertices; the hexagons have indeed six sides, three seams and
three arcs. -/
@[montpellier "148, 26"]
theorem trousers_cells : Fintype.card Bool = 2 ∧ Fintype.card TrouserEdge = 9 ∧
    Fintype.card TrouserVertex = 6 ∧ ∀ h : Bool, (univ.filter fun e : TrouserEdge =>
      e.elim (fun _ => true) (fun p => p.2 == h) = true).card = 6 := by
  decide

/-- P. 26: two trousers glued along a circle, the marked points and the arcs being identified: on
the glued circle, two vertices and two edges are counted once. This gives the 4 hexagons, 16 edges
and 10 vertices of the first count. -/
@[montpellier "148, 26"]
theorem glued_cells : 2 + 2 = 4 ∧
    2 * Fintype.card TrouserEdge - (univ.filter fun e : TrouserEdge =>
      e.elim (fun _ => false) (fun p => p.1 == 0) = true).card = 16 ∧
    2 * Fintype.card TrouserVertex -
      (univ.filter fun v : TrouserVertex => v.val.1 = 0).card = 10 := by
  decide

/-- P. 27: 4 vertices, 6 edges, 2 hexagons. In a map all whose faces are hexagons and all whose
vertices are of order 3, with `n` faces, there are `3 n` edges and `2 n` vertices: these are the
numbers of the page for `n = 2`. The page does not say that the vertices have order 3. -/
@[montpellier "148, 27"]
theorem honeycomb_cells {v e n : ℕ} (h1 : 2 * e = 6 * n) (h2 : 2 * e = 3 * v) :
    e = 3 * n ∧ v = 2 * n ∧ (n = 2 → v = 4 ∧ e = 6) := by lia

/-! ### Maps with vertices of order 1 or 3 (p. 25), and an inequality (p. 40) -/

/-- P. 25: all the vertices of a map have order `3` or `1` if and only if the permutation `p` which
turns around the vertices satisfies `p³ = 1`. The order of a vertex is the length of the cycle of
`p`. On the page `p = σ₀ σ₁`. -/
@[montpellier "148, 25"]
theorem order_three_or_one {F : Type*} (p : Equiv.Perm F) :
    p ^ 3 = 1 ↔ ∀ x, Function.minimalPeriod p x = 3 ∨ Function.minimalPeriod p x = 1 := by
  have h : ∀ x, (p ^ 3) x = x ↔ Function.minimalPeriod p x ∣ 3 := fun x => by
    rw [← Function.isPeriodicPt_iff_minimalPeriod_dvd, Function.IsPeriodicPt, Function.IsFixedPt,
      Equiv.Perm.iterate_eq_pow]
  constructor
  · intro h1 x
    exact ((Nat.dvd_prime Nat.prime_three).1 ((h x).1 (by rw [h1]; rfl))).symm
  · intro h1
    refine Equiv.ext fun x => (h x).2 ?_
    rcases h1 x with h2 | h2 <;> rw [h2]
    exact one_dvd 3

/-- P. 40: the « anabelian » condition, in its two forms. -/
@[montpellier "148, 40"]
theorem anabelian_iff (g n : ℕ) : 1 ≤ 2 * (g : ℤ) - 2 + n ↔ 3 ≤ 2 * g + n := by lia

/-- P. 40: the inequality `3 g - 3 + ν ≥ 0`, which stands above the two others, is weaker: it
differs from them for `(g, ν) = (1, 0)` only. The page writes the three without a word between them,
and keeps the last one in the condition d). -/
@[montpellier "148, 40"]
theorem anabelian_exception (g n : ℕ) :
    0 ≤ 3 * (g : ℤ) - 3 + n ↔ 3 ≤ 2 * g + n ∨ (g = 1 ∧ n = 0) := by lia

end Grothendieck.Folder148
