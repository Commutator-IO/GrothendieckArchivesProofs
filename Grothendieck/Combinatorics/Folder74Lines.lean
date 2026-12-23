/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.Geometry.Folder69SkewPairs
public import Mathlib.Data.Finset.Powerset
import Grothendieck.Attr

/-!
# Folder 74: triangles and triads of the cubic graph (pages 28–29, 46–47, 63–66, 120)

The « graphe cubique » of folder 74 is the graph of the twenty-seven lines of a cubic surface,
two lines linked when they meet: `Folder69.C` on `Fin 27`. A *triangle* is three pairwise linked
vertices, a *triad* three pairwise non-linked ones. For a triad `τ` and `x ∉ τ`, `ν_τ(x)` is the
number of elements of `τ` linked to `x` (p. 64).

## Main results

* (pp. 28–29, 120) the graph has `45` triangles (`card_triangles`); (pp. 46, 66) `720` triads
  (`card_triads`).
* (p. 64) for every triad `τ`, the values `ν_τ = 0, 1, 2, 3` are taken `6, 9, 6, 3` times; the
  `3` points with `ν = 3` form a triad (the « opposite » triad, p. 47 (5)); the `6` points with
  `ν = 0` (the set `L(τ)` of p. 47) induce a graph in which every vertex has two neighbours and
  which has no triangle (a hexagon); the `9` points with `ν = 1` induce a graph in which every
  vertex has four neighbours (`page64`), and form a pavé `3 × 3`, the bitriangle `bit(τ)`, by an
  explicit labelling of its cells (`page64_bit`); the `6` points with `ν = 2` form a hexagon
  `h̄(τ)` in the same sense as `h(τ)` (`page64_hbar`).
* (p. 47 (4)) every triad is « linked » to exactly two triads (disjoint from it, with discrete
  union), both contained in `L(τ)` (`page47`).

## Not formalised

The `120` pavés,
the `72` bases and `36` double-sixes, the `40` « trihexagones », the hexagons of triads of
pp. 46–49 and the relative positions of p. 62.

## References

* A. Grothendieck, folder 74, pp. 28–29, 46–47, 63–66, 120; modernised reading
  `transcripts/74/74.modern.tex`
-/

@[expose] public section

namespace Grothendieck.Folder74Lines

open Folder69 Folder69Skew

/-- The triangles of the cubic graph, as 3-sets. -/
def triangles : Finset (Finset (Fin 27)) :=
  (Finset.univ.powersetCard 3).filter fun s => ∀ x ∈ s, ∀ y ∈ s, x ≠ y → C.Adj x y

/-- The triads of the cubic graph, as 3-sets. -/
def triads : Finset (Finset (Fin 27)) :=
  (Finset.univ.powersetCard 3).filter fun s => ∀ x ∈ s, ∀ y ∈ s, ¬ C.Adj x y

/-- **Pages 28, 29, 120.** The cubic graph has `45` triangles. -/
@[montpellier "74, 29"]
theorem card_triangles : triangles.card = 45 := by
  decide +kernel

/-- **Pages 46, 66.** The cubic graph has `720` triads. -/
@[montpellier "74, 66"]
theorem card_triads : triads.card = 720 := by
  decide +kernel

/-- `ν_τ(x)` for `τ = {a, b, c}`. -/
def nu (a b c x : Fin 27) : ℕ := (mt x a).toNat + (mt x b).toNat + (mt x c).toNat

/-- The points `x ∉ {a, b, c}` with `ν(x) = k`. -/
def level (a b c : Fin 27) (k : ℕ) : List (Fin 27) :=
  (List.finRange 27).filter fun x => x != a && x != b && x != c && nu a b c x == k

/-- The number of neighbours of `x` in a list. -/
def deg (l : List (Fin 27)) (x : Fin 27) : ℕ := (l.filter fun y => mt x y).length

/-- **Page 64.** For every triad `{a, b, c}`: `6, 9, 6, 3` points with `ν = 0, 1, 2, 3`; the
points with `ν = 3` are pairwise non-linked; those with `ν = 0` have two neighbours each among
them and contain no triangle; those with `ν = 1` have four neighbours each among them. -/
@[montpellier "74, 64"]
theorem page64 : ∀ a b c : Fin 27, a < b → b < c → mt a b = false → mt b c = false →
    mt a c = false →
      (level a b c 0).length = 6 ∧ (level a b c 1).length = 9 ∧ (level a b c 2).length = 6 ∧
      (level a b c 3).length = 3 ∧
      ((level a b c 3).all fun x => (level a b c 3).all fun y => !mt x y) = true ∧
      ((level a b c 0).all fun x => deg (level a b c 0) x == 2) = true ∧
      ((level a b c 0).all fun x => (level a b c 0).all fun y => (level a b c 0).all fun z =>
        !(mt x y && mt y z && mt x z)) = true ∧
      ((level a b c 1).all fun x => deg (level a b c 1) x == 4) = true := by
  decide +kernel

/-- The first point of `l` satisfying `q` (`0` if none). -/
def first (l : List (Fin 27)) (q : Fin 27 → Bool) : Fin 27 := (l.find? q).getD 0

/-- A labelling of the points of `l` by the cells `3i + j` of the pavé `3 × 3`: `p`, the first
point, is the cell `(0, 0)`; `r₁` (its first neighbour) and `r₂` (the third vertex of their
triangle) complete its row; `c₁, c₂` (the next neighbour and the third vertex of that triangle)
its column; the cell `(i, j)`, `i, j ≠ 0`, is the point other than `p` linked to `cᵢ` and `rⱼ`. -/
def paveCells (l : List (Fin 27)) : List (Fin 27) :=
  let p := l.headD 0
  let r₁ := first l fun z => mt p z
  let r₂ := first l fun z => mt p z && mt r₁ z
  let c₁ := first l fun z => mt p z && z != r₁ && z != r₂
  let c₂ := first l fun z => mt p z && mt c₁ z
  let row := [p, r₁, r₂]
  let col := [p, c₁, c₂]
  (List.finRange 9).map fun k =>
    if k.val / 3 = 0 then row.getD (k.val % 3) 0
    else if k.val % 3 = 0 then col.getD (k.val / 3) 0
    else first l fun z => z != p && mt (col.getD (k.val / 3) 0) z && mt (row.getD (k.val % 3) 0) z

/-- **Page 64, the bitriangle `bit(τ)`.** For every triad `{a, b, c}`, the nine points with
`ν = 1` form a pavé `3 × 3`: `paveCells` lists them without repetition, and two of them are
linked exactly when their cells `3i + j`, `3i' + j'` share one of the row and the column (the
adjacency `radj` of `Folder74.rook`). -/
@[montpellier "74, 64"]
theorem page64_bit : ∀ a b c : Fin 27, a < b → b < c → mt a b = false → mt b c = false →
    mt a c = false →
      (paveCells (level a b c 1)).Nodup ∧
      ((paveCells (level a b c 1)).all fun x => (level a b c 1).contains x) = true ∧
      ∀ u v : Fin 9,
        mt ((paveCells (level a b c 1)).getD u 0) ((paveCells (level a b c 1)).getD v 0) =
          ((u.val / 3 == v.val / 3) != (u.val % 3 == v.val % 3)) := by
  decide +kernel

/-- **Page 64, the hexagon `h̄(τ)`.** For every triad `{a, b, c}`, the six points with `ν = 2`
have two neighbours each among them and contain no triangle: a hexagon (a graph on six
vertices, all of degree `2`, with no triangle, is a `6`-cycle). -/
@[montpellier "74, 64"]
theorem page64_hbar : ∀ a b c : Fin 27, a < b → b < c → mt a b = false → mt b c = false →
    mt a c = false →
      ((level a b c 2).all fun x => deg (level a b c 2) x == 2) = true ∧
      ((level a b c 2).all fun x => (level a b c 2).all fun y => (level a b c 2).all fun z =>
        !(mt x y && mt y z && mt x z)) = true := by
  decide +kernel

/-- The triads linked to `{a, b, c}` (disjoint from it, with discrete union), as sublists of
length `3` of `L(τ)`, the points with `ν = 0`. -/
def linked (a b c : Fin 27) : List (List (Fin 27)) :=
  ((level a b c 0).sublistsLen 3).filter fun l => l.all fun x => l.all fun y => !mt x y

/-- **Page 47, (4).** Every triad is linked to exactly two triads, contained in
`L(τ) = {x | ν_τ(x) = 0}`, and disjoint from each other. -/
@[montpellier "74, 47"]
theorem page47 : ∀ a b c : Fin 27, a < b → b < c → mt a b = false → mt b c = false →
    mt a c = false → (linked a b c).length = 2 ∧
      ((linked a b c).getD 0 []).all (fun x => !((linked a b c).getD 1 []).contains x) = true := by
  decide +kernel

end Grothendieck.Folder74Lines
