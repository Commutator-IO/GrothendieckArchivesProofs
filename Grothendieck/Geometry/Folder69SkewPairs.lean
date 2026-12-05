/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.Geometry.Folder69Petersen
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Grothendieck.Attr

/-!
# Folder 69, page 61: skew pairs of lines, Petersen subgraphs and the rows 2° and 3°

The table of page 61 lists, for configurations of the 27 lines, the number of them and (last
column) a list of integers. Row 2° is the « 2-base » (216 of them, group `𝔖₅ × 𝔖₂`), row 3° the
« 2 bases ordonnées » (432, group `𝔖₅`); the machine reading of 5 December 2026 (not checked by
a reader) gives their last columns as `2, 5, 10, 10` and `1, 1, 5, 5, 5, 10`. A 2-base is a pair
of skew lines. This file proves the two lists as orbit decompositions of the 27 lines, and the
bijection between skew pairs and induced Petersen subgraphs observed in the remark of
2026-12-05 on finding `69-petersen-hemidodecahedra-432` (issue 98, section 2).

The graph is `Folder69.C` (two lines joined when they meet); a skew pair is an edge of the
complement `Cᶜ`.

## Main results

* `card_skewPairs`: there are 216 skew pairs.
* `common_card`, `misses_two`, `labEmb`: for a skew pair `{ℓ, m}`, five lines meet both; each
  of the ten lines meeting neither misses exactly two of those five, and labelling it by these
  two indices is an induced embedding of the Petersen graph `K(5, 2)` onto the ten lines
  (`range_labEmb`).
* `recover`: `ℓ` and `m` are the only lines outside these ten that meet none of them.
* `isPetersenSet_iff`: a set of lines is the vertex set of an induced Petersen subgraph iff it
  is the set of lines meeting neither line of some skew pair; `skewPetersenEquiv`: skew pairs
  and induced Petersen subgraphs are in bijection, `card_petersenSets`: 216 of each.
* `orbit_ordered`, `orbit_sizes_ordered` (row 3°): for every ordered skew pair `(ℓ, m)`, two
  lines lie in one orbit of the automorphisms of `C` fixing `ℓ` and `m` iff they have the same
  type (`ℓ`; `m`; meeting both; meeting `ℓ` only; meeting `m` only; meeting neither), and the
  types have `1, 1, 5, 5, 5, 10` elements.
* `orbit_unordered`, `orbit_sizes_unordered` (row 2°): the same for the automorphisms
  preserving the unordered pair `{ℓ, m}`, with orbits `{ℓ, m}`, the lines meeting both, those
  meeting exactly one, those meeting neither, of sizes `2, 5, 10, 10`.

Both lists of the page, as read on 5 December, are therefore right.

## Implementation notes

Everything finite is decided by the kernel (`decide +kernel`) on an adjacency bit table `mt`
(`mt_eq : mt = meets`). Surjectivity onto Petersen subgraphs: in the Petersen graph, the
vertex `{1, 2}` has the neighbours `{3, 4}, {3, 5}, {4, 5}`, and each of the six other vertices
is joined to exactly one of them; so for an induced embedding `φ`, the ten lines `φ i` lie in the
set `U` of lines equal to `x = φ{1, 2}` or to one of the three `yᵢ`, or skew to `x` and meeting
exactly one `yᵢ`. After moving `x` to `a₀` by an automorphism (`gIso`), the kernel checks for
the 480 triples `(y₁, y₂, y₃)` that `U` lies in the set of lines meeting neither line of a skew
pair (`key`), which then equals the image of `φ` by cardinality.

The orbits are exhausted by explicit automorphisms, found by a program and checked by the
kernel: `gTab` (an automorphism sending `a₀` to each line), `hTab` (fixing `a₀` and sending `a₁`
to each line skew to `a₀`), so that the automorphism group is transitive on ordered skew pairs
(`exists_iso_of_skew`), and `tTab` (fixing `a₀`, `a₁` and sending a representative of each type
to each line of the type). That each type is a union of orbits is clear: automorphisms preserve
incidence. The type sizes are checked for all 432 ordered skew pairs.

## Not formalised

The orders `240` and `120` of the stabilisers in the third column of the page, and the group
`W(E₆)` itself; the orbit statements do not need them. Whether the 432 ordered skew pairs
correspond canonically to the 432 hemi-dodecahedra of `Folder69Petersen` stays open.

## References

* A. Grothendieck, folder 69, p. 61, rows 2° and 3° (machine reading of 2026-12-05,
  `transcripts/69/batch-04.fr.tex`), and pp. 77, 81 (finding `69-petersen-hemidodecahedra-432`,
  remark of 2026-12-05)
-/

@[expose] public section

namespace Grothendieck.Folder69Skew

open Grothendieck.Folder69

/-! ### An adjacency table -/

/-- The adjacency table of the 27 lines: bit `27 u + v` is set iff `u` and `v` meet. -/
def mb : ℕ :=
  0x99f0c0255d140933618219b24885554520cc986160e8a2542c925 * 2 ^ 512 +
    0x3068a2b80e0c316e086156c08a336809278e00a2fe000c3d22003f52200bd922 * 2 ^ 256 +
    0x1b8e2203b03c207a007c0fb4883e05488bc06489b80388bb000f0fa0001ff80

/-- Adjacency in the 27-line graph, read off the bit table `mb`. -/
def mt (u v : Fin 27) : Bool := mb.testBit (27 * u.val + v.val)

theorem mt_eq : ∀ u v : Fin 27, mt u v = meets u v := by decide +kernel

theorem adj_iff (u v : Fin 27) : C.Adj u v ↔ mt u v = true := by
  rw [mt_eq]; rfl

/-! ### Automorphisms given by tables -/

/-- A graph automorphism from a table row that preserves adjacency and is injective. -/
noncomputable def isoOf (f : Fin 27 → Fin 27) (hf : Function.Injective f)
    (h : ∀ u v, mt (f u) (f v) = mt u v) :
    C ≃g C where
  toEquiv := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf)
  map_rel_iff' := by
    intro u v
    simp only [Equiv.ofBijective_apply, adj_iff, h]

/-- Row `k` of a table, as a map of the 27 lines. -/
def row (T : List (List ℕ)) (k : ℕ) (u : Fin 27) : Fin 27 :=
  ⟨(T.getD k []).getD u 0 % 27, Nat.mod_lt _ (by decide)⟩


/-- Row `k`: an automorphism sending `a₀` to line `k` (found by a program). -/
def gTab : List (List ℕ) :=
  [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13,
      14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26],
    [1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11, 12, 17,
      18, 19, 20, 13, 14, 15, 16, 21, 22, 23, 24, 25, 26],
    [2, 0, 1, 3, 4, 5, 8, 6, 7, 9, 10, 11, 13, 17,
      21, 22, 23, 12, 14, 15, 16, 18, 19, 20, 24, 25, 26],
    [3, 0, 1, 2, 4, 5, 9, 6, 7, 8, 10, 11, 14, 18,
      21, 24, 25, 12, 13, 15, 16, 17, 19, 20, 22, 23, 26],
    [4, 0, 1, 2, 3, 5, 10, 6, 7, 8, 9, 11, 15, 19,
      22, 24, 26, 12, 13, 14, 16, 17, 18, 20, 21, 23, 25],
    [5, 0, 1, 2, 3, 4, 11, 6, 7, 8, 9, 10, 16, 20,
      23, 25, 26, 12, 13, 14, 15, 17, 18, 19, 21, 22, 24],
    [6, 0, 17, 18, 19, 20, 7, 1, 13, 14, 15, 16, 12, 2,
      3, 4, 5, 8, 9, 10, 11, 26, 25, 24, 23, 22, 21],
    [7, 1, 13, 14, 15, 16, 6, 0, 17, 18, 19, 20, 12, 2,
      3, 4, 5, 8, 9, 10, 11, 26, 25, 24, 23, 22, 21],
    [8, 2, 12, 14, 15, 16, 6, 0, 17, 21, 22, 23, 13, 1,
      3, 4, 5, 7, 9, 10, 11, 26, 25, 24, 20, 19, 18],
    [9, 3, 12, 13, 15, 16, 6, 0, 18, 21, 24, 25, 14, 1,
      2, 4, 5, 7, 8, 10, 11, 26, 23, 22, 20, 19, 17],
    [10, 4, 12, 13, 14, 16, 6, 0, 19, 22, 24, 26, 15, 1,
      2, 3, 5, 7, 8, 9, 11, 25, 23, 21, 20, 18, 17],
    [11, 5, 12, 13, 14, 15, 6, 0, 20, 23, 25, 26, 16, 1,
      2, 3, 4, 7, 8, 9, 10, 24, 22, 21, 19, 18, 17],
    [12, 2, 3, 4, 16, 20, 11, 24, 22, 21, 7, 6, 23, 25,
      26, 0, 1, 10, 9, 17, 13, 8, 18, 14, 19, 15, 5],
    [13, 1, 3, 4, 16, 23, 11, 24, 19, 18, 8, 6, 20, 25,
      26, 0, 2, 10, 9, 17, 12, 7, 21, 14, 22, 15, 5],
    [14, 1, 2, 4, 16, 25, 11, 22, 19, 17, 9, 6, 20, 23,
      26, 0, 3, 10, 8, 18, 12, 7, 21, 13, 24, 15, 5],
    [15, 1, 2, 3, 16, 26, 11, 21, 18, 17, 10, 6, 20, 23,
      25, 0, 4, 9, 8, 19, 12, 7, 22, 13, 24, 14, 5],
    [16, 1, 2, 3, 15, 26, 10, 21, 18, 17, 11, 6, 19, 22,
      24, 0, 5, 9, 8, 20, 12, 7, 23, 13, 25, 14, 4],
    [17, 0, 3, 4, 20, 23, 11, 24, 15, 14, 8, 7, 16, 25,
      26, 1, 2, 10, 9, 13, 12, 6, 21, 18, 22, 19, 5],
    [18, 0, 2, 4, 20, 25, 11, 22, 15, 13, 9, 7, 16, 23,
      26, 1, 3, 10, 8, 14, 12, 6, 21, 17, 24, 19, 5],
    [19, 0, 2, 3, 20, 26, 11, 21, 14, 13, 10, 7, 16, 23,
      25, 1, 4, 9, 8, 15, 12, 6, 22, 17, 24, 18, 5],
    [20, 0, 2, 3, 19, 26, 10, 21, 14, 13, 11, 7, 15, 22,
      24, 1, 5, 9, 8, 16, 12, 6, 23, 17, 25, 18, 4],
    [21, 0, 1, 4, 23, 25, 11, 19, 15, 12, 9, 8, 16, 20,
      26, 2, 3, 10, 7, 14, 13, 6, 18, 17, 24, 22, 5],
    [22, 0, 1, 3, 23, 26, 11, 18, 14, 12, 10, 8, 16, 20,
      25, 2, 4, 9, 7, 15, 13, 6, 19, 17, 24, 21, 5],
    [23, 0, 1, 3, 22, 26, 10, 18, 14, 12, 11, 8, 15, 19,
      24, 2, 5, 9, 7, 16, 13, 6, 20, 17, 25, 21, 4],
    [24, 0, 1, 2, 25, 26, 11, 17, 13, 12, 10, 9, 16, 20,
      23, 3, 4, 8, 7, 15, 14, 6, 19, 18, 22, 21, 5],
    [25, 0, 1, 2, 24, 26, 10, 17, 13, 12, 11, 9, 15, 19,
      22, 3, 5, 8, 7, 16, 14, 6, 20, 18, 23, 21, 4],
    [26, 0, 1, 2, 24, 25, 9, 17, 13, 12, 11, 10, 14, 18,
      21, 4, 5, 8, 7, 16, 15, 6, 20, 19, 23, 22, 3]]
/-- Row `k`: an automorphism fixing `a₀` and sending `a₁` to `k`, for `k` skew to `a₀`
(the identity otherwise). -/
def hTab : List (List ℕ) :=
  [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13,
      14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26],
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13,
      14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26],
    [0, 2, 1, 3, 4, 5, 6, 8, 7, 9, 10, 11, 13, 12,
      14, 15, 16, 17, 21, 22, 23, 18, 19, 20, 24, 25, 26],
    [0, 3, 1, 2, 4, 5, 6, 9, 7, 8, 10, 11, 14, 12,
      13, 15, 16, 18, 21, 24, 25, 17, 19, 20, 22, 23, 26],
    [0, 4, 1, 2, 3, 5, 6, 10, 7, 8, 9, 11, 15, 12,
      13, 14, 16, 19, 22, 24, 26, 17, 18, 20, 21, 23, 25],
    [0, 5, 1, 2, 3, 4, 6, 11, 7, 8, 9, 10, 16, 12,
      13, 14, 15, 20, 23, 25, 26, 17, 18, 19, 21, 22, 24],
    [0, 6, 17, 18, 19, 20, 1, 7, 13, 14, 15, 16, 12, 8,
      9, 10, 11, 2, 3, 4, 5, 26, 25, 24, 23, 22, 21],
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13,
      14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26],
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13,
      14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26],
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13,
      14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26],
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13,
      14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26],
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13,
      14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26],
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13,
      14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26],
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13,
      14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26],
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13,
      14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26],
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13,
      14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26],
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13,
      14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26],
    [0, 17, 3, 4, 20, 23, 24, 11, 15, 14, 8, 7, 16, 10,
      9, 13, 12, 25, 26, 1, 2, 6, 21, 18, 22, 19, 5],
    [0, 18, 2, 4, 20, 25, 22, 11, 15, 13, 9, 7, 16, 10,
      8, 14, 12, 23, 26, 1, 3, 6, 21, 17, 24, 19, 5],
    [0, 19, 2, 3, 20, 26, 21, 11, 14, 13, 10, 7, 16, 9,
      8, 15, 12, 23, 25, 1, 4, 6, 22, 17, 24, 18, 5],
    [0, 20, 2, 3, 19, 26, 21, 10, 14, 13, 11, 7, 15, 9,
      8, 16, 12, 22, 24, 1, 5, 6, 23, 17, 25, 18, 4],
    [0, 21, 1, 4, 23, 25, 19, 11, 15, 12, 9, 8, 16, 10,
      7, 14, 13, 20, 26, 2, 3, 6, 18, 17, 24, 22, 5],
    [0, 22, 1, 3, 23, 26, 18, 11, 14, 12, 10, 8, 16, 9,
      7, 15, 13, 20, 25, 2, 4, 6, 19, 17, 24, 21, 5],
    [0, 23, 1, 3, 22, 26, 18, 10, 14, 12, 11, 8, 15, 9,
      7, 16, 13, 19, 24, 2, 5, 6, 20, 17, 25, 21, 4],
    [0, 24, 1, 2, 25, 26, 17, 11, 13, 12, 10, 9, 16, 8,
      7, 15, 14, 20, 23, 3, 4, 6, 19, 18, 22, 21, 5],
    [0, 25, 1, 2, 24, 26, 17, 10, 13, 12, 11, 9, 15, 8,
      7, 16, 14, 19, 22, 3, 5, 6, 20, 18, 23, 21, 4],
    [0, 26, 1, 2, 24, 25, 17, 9, 13, 12, 11, 10, 14, 8,
      7, 16, 15, 18, 21, 4, 5, 6, 20, 19, 23, 22, 3]]
/-- Row `k`: an automorphism fixing `a₀`, `a₁` and sending the representative `rep k` of the
type of `k` to `k`. -/
def tTab : List (List ℕ) :=
  [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13,
      14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26],
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13,
      14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26],
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13,
      14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26],
    [0, 1, 3, 2, 4, 5, 6, 7, 9, 8, 10, 11, 12, 14,
      13, 15, 16, 18, 17, 19, 20, 21, 24, 25, 22, 23, 26],
    [0, 1, 4, 2, 3, 5, 6, 7, 10, 8, 9, 11, 12, 15,
      13, 14, 16, 19, 17, 18, 20, 22, 24, 26, 21, 23, 25],
    [0, 1, 5, 2, 3, 4, 6, 7, 11, 8, 9, 10, 12, 16,
      13, 14, 15, 20, 17, 18, 19, 23, 25, 26, 21, 22, 24],
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13,
      14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26],
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13,
      14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26],
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13,
      14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26],
    [0, 1, 3, 2, 4, 5, 6, 7, 9, 8, 10, 11, 12, 14,
      13, 15, 16, 18, 17, 19, 20, 21, 24, 25, 22, 23, 26],
    [0, 1, 4, 2, 3, 5, 6, 7, 10, 8, 9, 11, 12, 15,
      13, 14, 16, 19, 17, 18, 20, 22, 24, 26, 21, 23, 25],
    [0, 1, 5, 2, 3, 4, 6, 7, 11, 8, 9, 10, 12, 16,
      13, 14, 15, 20, 17, 18, 19, 23, 25, 26, 21, 22, 24],
    [0, 1, 2, 24, 25, 26, 17, 13, 12, 11, 10, 9, 8, 7,
      16, 15, 14, 6, 20, 19, 18, 23, 22, 21, 3, 4, 5],
    [0, 1, 2, 24, 25, 26, 17, 13, 12, 11, 10, 9, 8, 7,
      16, 15, 14, 6, 20, 19, 18, 23, 22, 21, 3, 4, 5],
    [0, 1, 3, 22, 23, 26, 18, 14, 12, 11, 10, 8, 9, 7,
      16, 15, 13, 6, 20, 19, 17, 25, 24, 21, 2, 4, 5],
    [0, 1, 4, 21, 23, 25, 19, 15, 12, 11, 9, 8, 10, 7,
      16, 14, 13, 6, 20, 18, 17, 26, 24, 22, 2, 3, 5],
    [0, 1, 5, 21, 22, 24, 20, 16, 12, 10, 9, 8, 11, 7,
      15, 14, 13, 6, 19, 18, 17, 26, 25, 23, 2, 3, 4],
    [0, 1, 2, 24, 25, 26, 17, 13, 12, 11, 10, 9, 8, 7,
      16, 15, 14, 6, 20, 19, 18, 23, 22, 21, 3, 4, 5],
    [0, 1, 3, 22, 23, 26, 18, 14, 12, 11, 10, 8, 9, 7,
      16, 15, 13, 6, 20, 19, 17, 25, 24, 21, 2, 4, 5],
    [0, 1, 4, 21, 23, 25, 19, 15, 12, 11, 9, 8, 10, 7,
      16, 14, 13, 6, 20, 18, 17, 26, 24, 22, 2, 3, 5],
    [0, 1, 5, 21, 22, 24, 20, 16, 12, 10, 9, 8, 11, 7,
      15, 14, 13, 6, 19, 18, 17, 26, 25, 23, 2, 3, 4],
    [0, 1, 21, 4, 23, 25, 19, 15, 11, 12, 9, 8, 10, 16,
      7, 14, 13, 20, 6, 18, 17, 26, 2, 3, 24, 22, 5],
    [0, 1, 22, 3, 23, 26, 18, 14, 11, 12, 10, 8, 9, 16,
      7, 15, 13, 20, 6, 19, 17, 25, 2, 4, 24, 21, 5],
    [0, 1, 23, 3, 22, 26, 18, 14, 10, 12, 11, 8, 9, 15,
      7, 16, 13, 19, 6, 20, 17, 24, 2, 5, 25, 21, 4],
    [0, 1, 24, 2, 25, 26, 17, 13, 11, 12, 10, 9, 8, 16,
      7, 15, 14, 20, 6, 19, 18, 23, 3, 4, 22, 21, 5],
    [0, 1, 25, 2, 24, 26, 17, 13, 10, 12, 11, 9, 8, 15,
      7, 16, 14, 19, 6, 20, 18, 22, 3, 5, 23, 21, 4],
    [0, 1, 26, 2, 24, 25, 17, 13, 9, 12, 11, 10, 8, 14,
      7, 16, 15, 18, 6, 20, 19, 21, 4, 5, 23, 22, 3]]


theorem gTab_ok : ∀ k u v : Fin 27, mt (row gTab k u) (row gTab k v) = mt u v ∧
    (row gTab k u = row gTab k v → u = v) := by decide +kernel
theorem hTab_ok : ∀ k u v : Fin 27, mt (row hTab k u) (row hTab k v) = mt u v ∧
    (row hTab k u = row hTab k v → u = v) := by decide +kernel
theorem tTab_ok : ∀ k u v : Fin 27, mt (row tTab k u) (row tTab k v) = mt u v ∧
    (row tTab k u = row tTab k v → u = v) := by decide +kernel

/-- The automorphism of row `k` of a checked table. -/
noncomputable def tabIso (T : List (List ℕ))
    (hT : ∀ k u v : Fin 27, mt (row T k u) (row T k v) = mt u v ∧
    (row T k u = row T k v → u = v)) (k : Fin 27) : C ≃g C :=
  isoOf (row T k) (fun u v e => (hT k u v).2 e) fun u v => (hT k u v).1

/-- `gIso k` sends `a₀` to `k`. -/
noncomputable def gIso (k : Fin 27) : C ≃g C := tabIso gTab gTab_ok k
/-- `hIso k` fixes `a₀` and sends `a₁` to `k`, for `k` skew to `a₀`. -/
noncomputable def hIso (k : Fin 27) : C ≃g C := tabIso hTab hTab_ok k
/-- `tIso k` fixes `a₀` and `a₁` and sends the representative of the type of `k` to `k`. -/
noncomputable def tIso (k : Fin 27) : C ≃g C := tabIso tTab tTab_ok k

theorem g_zero : ∀ k : Fin 27, row gTab k 0 = k := by decide +kernel
theorem h_zero_one : ∀ k : Fin 27, k ≠ 0 → mt 0 k = false →
    row hTab k 0 = 0 ∧ row hTab k 1 = k := by
  decide +kernel

theorem iso_trans_apply (f g : C ≃g C) (a : Fin 27) : (f.trans g) a = g (f a) := rfl

theorem compl_map (f : C ≃g C) {a b : Fin 27} (h : Cᶜ.Adj a b) : Cᶜ.Adj (f a) (f b) := by
  simpa [SimpleGraph.compl_adj, f.injective.ne_iff, f.map_adj_iff] using h

/-! ### Skew pairs and the ten lines meeting neither -/

/-- There are 216 pairs of skew lines: every line is skew to sixteen others. -/
@[montpellier "69, 61"]
theorem card_skewPairs : Cᶜ.edgeFinset.card = 216 := by
  have h : ∀ v, Cᶜ.degree v = 16 := fun v => by
    rw [SimpleGraph.degree_compl, ← SimpleGraph.card_neighborFinset_eq_degree,
      SimpleGraph.neighborFinset_eq_filter, degree_eq]
    rfl
  have := Cᶜ.sum_degrees_eq_twice_card_edges
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at this
  omega

/-- The lines meeting neither `l` nor `m` (and different from both). -/
def nbar (l m : Fin 27) : Finset (Fin 27) :=
  Finset.univ.filter fun v => v ≠ l ∧ v ≠ m ∧ ¬ C.Adj v l ∧ ¬ C.Adj v m

/-- Boolean form of membership in `nbar`. -/
def nbarB (l m v : Fin 27) : Bool := v != l && v != m && !mt v l && !mt v m

theorem mem_nbar {l m v : Fin 27} : v ∈ nbar l m ↔ nbarB l m v = true := by
  simp [nbar, nbarB, adj_iff, and_assoc]

/-- The lines meeting both `l` and `m`, in increasing order. -/
def common (l m : Fin 27) : List (Fin 27) := (List.finRange 27).filter fun v => mt v l && mt v m

/-- The line meeting neither `l` nor `m` that misses the `a`-th and `b`-th common lines
(`1 ≤ a < b ≤ 5`). -/
def labAt (l m : Fin 27) (a b : ℕ) : Fin 27 :=
  ((List.finRange 27).find? fun z => nbarB l m z && !mt z ((common l m).getD (a - 1) 0) &&
    !mt z ((common l m).getD (b - 1) 0)).getD 0

/-- The labelling of the ten lines by the pairs of `{1, …, 5}` (`Folder69Petersen.prs`). -/
def lab (l m : Fin 27) (i : Fin 10) : Fin 27 :=
  labAt l m (Folder69Petersen.prs.getD i (0, 0)).1 (Folder69Petersen.prs.getD i (0, 0)).2

/-- Boolean check, for one ordered skew pair, of everything said about `lab`. -/
def labOK (l m : Fin 27) : Bool :=
  (common l m).length == 5 &&
    (List.finRange 10).all fun i =>
      nbarB l m (lab l m i) &&
      ((List.range 5).all fun c => mt (lab l m i) ((common l m).getD c 0) ==
        !(c + 1 == (Folder69Petersen.prs.getD i (0, 0)).1 ||
          c + 1 == (Folder69Petersen.prs.getD i (0, 0)).2)) &&
      (List.finRange 10).all fun j =>
        mt (lab l m i) (lab l m j) == Folder69Petersen.adj i j && (lab l m i != lab l m j || i == j)

theorem labOK_all : ∀ l m : Fin 27, l ≠ m → mt l m = false → labOK l m = true := by
  decide +kernel

theorem skew_iff {l m : Fin 27} : Cᶜ.Adj l m ↔ l ≠ m ∧ mt l m = false := by
  simp [adj_iff]

theorem labOK_of_skew {l m : Fin 27} (h : Cᶜ.Adj l m) : labOK l m = true :=
  labOK_all l m (skew_iff.1 h).1 (skew_iff.1 h).2

/-- **Five lines meet both lines of a skew pair.** -/
@[montpellier "69, 61"]
theorem common_card {l m : Fin 27} (h : Cᶜ.Adj l m) : (common l m).length = 5 := by
  have := labOK_of_skew h
  simp only [labOK, Bool.and_eq_true, beq_iff_eq] at this
  exact this.1

theorem labOK_at {l m : Fin 27} (h : Cᶜ.Adj l m) (i j : Fin 10) :
    nbarB l m (lab l m i) = true ∧
      (∀ c < 5, mt (lab l m i) ((common l m).getD c 0) =
        !(c + 1 == (Folder69Petersen.prs.getD i (0, 0)).1 ||
          c + 1 == (Folder69Petersen.prs.getD i (0, 0)).2)) ∧
      mt (lab l m i) (lab l m j) = Folder69Petersen.adj i j ∧
      (lab l m i = lab l m j → i = j) := by
  have := labOK_of_skew h
  simp only [labOK, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, List.mem_range,
    beq_iff_eq, forall_const] at this
  obtain ⟨⟨h1, h2⟩, h3⟩ := this.2 i
  refine ⟨h1, fun c hc => h2 c hc, (h3 j).1, fun e => ?_⟩
  have := (h3 j).2
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at this
  exact this.resolve_left (not_not.2 e)

/-- **Each line meeting neither line of a skew pair misses exactly two of the five common
lines**, the `a`-th and the `b`-th where `{a, b}` is its label. -/
@[montpellier "69, 61"]
theorem misses_two {l m : Fin 27} (h : Cᶜ.Adj l m) (i : Fin 10) (c : ℕ) (hc : c < 5) :
    ¬ C.Adj (lab l m i) ((common l m).getD c 0) ↔
      c + 1 = (Folder69Petersen.prs.getD i (0, 0)).1 ∨
        c + 1 = (Folder69Petersen.prs.getD i (0, 0)).2 := by
  rw [adj_iff, (labOK_at h i i).2.1 c hc]
  simp [or_iff_not_imp_left]

/-- **The ten lines meeting neither line of a skew pair induce the Petersen graph**: the
labelling by pairs of missed common lines is an induced embedding. -/
@[montpellier "69, 61"]
def labEmb {l m : Fin 27} (h : Cᶜ.Adj l m) : Folder69Petersen.petersen ↪g C where
  toFun := lab l m
  inj' := fun ⦃i j⦄ e => (labOK_at h i j).2.2.2 e
  map_rel_iff' := by
    intro i j
    change C.Adj (lab l m i) (lab l m j) ↔ _
    rw [adj_iff, (labOK_at h i j).2.2.1]
    rfl

theorem nbar_card_of : ∀ l m : Fin 27, l ≠ m → mt l m = false →
    ((List.finRange 27).filter (nbarB l m)).length = 10 := by
  decide +kernel

theorem card_nbar {l m : Fin 27} (h : Cᶜ.Adj l m) : (nbar l m).card = 10 := by
  rw [← nbar_card_of l m (skew_iff.1 h).1 (skew_iff.1 h).2, ← List.toFinset_card_of_nodup
    ((List.nodup_finRange 27).filter _)]
  congr 1
  ext v
  simp [mem_nbar]

/-- The image of an embedding of the Petersen graph, as a finset. -/
def img (φ : Folder69Petersen.petersen ↪g C) : Finset (Fin 27) :=
  Finset.univ.map φ.toEmbedding

theorem card_img (φ : Folder69Petersen.petersen ↪g C) : (img φ).card = 10 := by
  simp [img]

/-- An image of ten elements inside `nbar l m` is all of it. -/
theorem img_eq_of_subset {l m : Fin 27} (h : Cᶜ.Adj l m) (φ : Folder69Petersen.petersen ↪g C)
    (hs : ∀ i, φ i ∈ nbar l m) : img φ = nbar l m :=
  Finset.eq_of_subset_of_card_le (fun v hv => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hv; exact hs i) (by rw [card_img, card_nbar h])

/-- The labelling is onto the ten lines. -/
@[montpellier "69, 61"]
theorem range_labEmb {l m : Fin 27} (h : Cᶜ.Adj l m) : img (labEmb h) = nbar l m :=
  img_eq_of_subset h _ fun i => mem_nbar.2 (labOK_at h i i).1

/-- Boolean form of « `v` lies outside `nbar l m` and meets none of its lines ». -/
def outsideB (l m v : Fin 27) : Bool :=
  !nbarB l m v && (List.finRange 27).all fun z => !nbarB l m z || !mt v z

theorem recover_all : ∀ l m : Fin 27, l ≠ m → mt l m = false → ∀ v : Fin 27,
    outsideB l m v = (v == l || v == m) := by
  decide +kernel

/-- **The skew pair is recovered from the ten lines**: `l` and `m` are the only lines outside
`nbar l m` meeting none of its lines. -/
@[montpellier "69, 61"]
theorem recover {l m : Fin 27} (h : Cᶜ.Adj l m) (v : Fin 27) :
    (v ∉ nbar l m ∧ ∀ z ∈ nbar l m, ¬ C.Adj v z) ↔ v = l ∨ v = m := by
  rw [show (v = l ∨ v = m) ↔ (v == l || v == m) = true by simp,
    ← recover_all l m (skew_iff.1 h).1 (skew_iff.1 h).2 v]
  simp only [outsideB, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, List.mem_finRange,
    true_implies, Bool.or_eq_true, mem_nbar, adj_iff]
  refine and_congr (by simp) (forall_congr' fun z => ?_)
  cases nbarB l m z <;> cases mt v z <;> simp

theorem nbar_injective {l m l' m' : Fin 27} (h : Cᶜ.Adj l m) (h' : Cᶜ.Adj l' m')
    (e : nbar l m = nbar l' m') : s(l, m) = s(l', m') := by
  have r := fun v => (recover h v).symm.trans (e ▸ recover h' v)
  have hl := (r l).1 (Or.inl rfl)
  have hm := (r m).1 (Or.inr rfl)
  have hl' := (r l').2 (Or.inl rfl)
  have hne := (skew_iff.1 h).1
  rw [Sym2.eq_iff]
  rcases hl with rfl | rfl <;> rcases hm with rfl | rfl
  · exact absurd rfl hne
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩
  · exact absurd rfl hne

/-! ### Every induced Petersen subgraph comes from a skew pair -/

/-- The set `U(x, y₁, y₂, y₃)`: the four lines, and the lines skew to `x` meeting exactly one
`yᵢ`. -/
def inU (x y₁ y₂ y₃ z : Fin 27) : Bool :=
  z == x || z == y₁ || z == y₂ || z == y₃ ||
    (!mt z x && (mt z y₁).toNat + (mt z y₂).toNat + (mt z y₃).toNat == 1)

/-- The lines outside `U` meeting none of its lines. -/
def outU (x y₁ y₂ y₃ : Fin 27) : List (Fin 27) :=
  (List.finRange 27).filter fun v =>
    !inU x y₁ y₂ y₃ v && (List.finRange 27).all fun z => !inU x y₁ y₂ y₃ z || !mt v z

/-- The skew pair attached to `(x, y₁, y₂, y₃)`. -/
def pr (x y₁ y₂ y₃ : Fin 27) : Fin 27 × Fin 27 :=
  ((outU x y₁ y₂ y₃).getD 0 0, (outU x y₁ y₂ y₃).getD 1 0)

/-- The kernel check, for `x = a₀`: for the 480 triples of pairwise skew lines meeting `a₀`,
`U(a₀, y₁, y₂, y₃)` lies in the set of lines meeting neither line of a skew pair. -/
theorem key : ∀ y₁ y₂ y₃ : Fin 27, mt 0 y₁ = true → mt 0 y₂ = true → mt 0 y₃ = true →
    mt y₁ y₂ = false → mt y₁ y₃ = false → mt y₂ y₃ = false → y₁ ≠ y₂ → y₁ ≠ y₃ → y₂ ≠ y₃ →
    ((pr 0 y₁ y₂ y₃).1 != (pr 0 y₁ y₂ y₃).2 && !mt (pr 0 y₁ y₂ y₃).1 (pr 0 y₁ y₂ y₃).2 &&
      (List.finRange 27).all fun z =>
        !inU 0 y₁ y₂ y₃ z || nbarB (pr 0 y₁ y₂ y₃).1 (pr 0 y₁ y₂ y₃).2 z) = true := by
  decide +kernel

/-- In the Petersen graph, `{1, 2}` (index 0) is joined to `{3, 4}, {3, 5}, {4, 5}`
(indices 7, 8, 9), these are pairwise not joined, and every other vertex is joined to exactly
one of them and not to `{1, 2}`. -/
theorem petersen_local : Folder69Petersen.petersen.Adj 0 7 ∧ Folder69Petersen.petersen.Adj 0 8 ∧
    Folder69Petersen.petersen.Adj 0 9 ∧ ¬ Folder69Petersen.petersen.Adj 7 8 ∧
    ¬ Folder69Petersen.petersen.Adj 7 9 ∧ ¬ Folder69Petersen.petersen.Adj 8 9 ∧
    ∀ i : Fin 10, i = 0 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ (¬ Folder69Petersen.petersen.Adj i 0 ∧
      (decide (Folder69Petersen.petersen.Adj i 7)).toNat +
        (decide (Folder69Petersen.petersen.Adj i 8)).toNat +
        (decide (Folder69Petersen.petersen.Adj i 9)).toNat = 1) := by
  decide +kernel

/-- An induced Petersen subgraph through `a₀` (at the vertex `{1, 2}`) lies in, hence is,
`nbar l m` for a skew pair. -/
theorem exists_skew_of_emb_zero (φ : Folder69Petersen.petersen ↪g C) (h0 : φ 0 = 0) :
    ∃ l m, Cᶜ.Adj l m ∧ img φ = nbar l m := by
  have e : ∀ i j, mt (φ i) (φ j) = decide (Folder69Petersen.petersen.Adj i j) := fun i j => by
    rw [← Bool.coe_iff_coe, ← adj_iff, φ.map_rel_iff]; simp
  obtain ⟨a7, a8, a9, n78, n79, n89, hi⟩ := petersen_local
  have k := key (φ 7) (φ 8) (φ 9) (by rw [← h0, e]; simpa using a7)
    (by rw [← h0, e]; simpa using a8) (by rw [← h0, e]; simpa using a9)
    (by rw [e]; simpa using n78) (by rw [e]; simpa using n79) (by rw [e]; simpa using n89)
    (φ.injective.ne (by decide)) (φ.injective.ne (by decide)) (φ.injective.ne (by decide))
  set p := pr 0 (φ 7) (φ 8) (φ 9)
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true', List.all_eq_true,
    List.mem_finRange, Bool.or_eq_true, true_implies] at k
  obtain ⟨⟨hne, hmt⟩, hU⟩ := k
  have hs : Cᶜ.Adj p.1 p.2 := skew_iff.2 ⟨hne, hmt⟩
  refine ⟨p.1, p.2, hs, img_eq_of_subset hs φ fun i => mem_nbar.2 ?_⟩
  refine (hU (φ i)).resolve_left ?_
  simp only [Bool.not_eq_false, inU, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true,
    Bool.not_eq_true', ← h0, e]
  rcases hi i with rfl | rfl | rfl | rfl | ⟨h0, h1⟩
  · simp
  · simp
  · simp
  · simp
  · right; simpa [h0] using h1

/-- An automorphism carries `nbar l m` to `nbar (f l) (f m)`. -/
theorem nbar_map (f : C ≃g C) (l m : Fin 27) :
    (nbar l m).map f.toEquiv.toEmbedding = nbar (f l) (f m) := by
  ext v
  obtain ⟨w, rfl⟩ := f.surjective v
  have key : ∀ w, w ∈ nbar l m ↔ f w ∈ nbar (f l) (f m) := fun w => by
    simp [nbar, f.injective.eq_iff, f.map_adj_iff]
  rw [Finset.mem_map, ← key]
  exact ⟨fun ⟨a, ha, e⟩ => f.injective e ▸ ha, fun h => ⟨w, h, rfl⟩⟩

/-- Every induced Petersen subgraph is `nbar l m` for a skew pair: move it through `a₀` by
`gIso`. -/
theorem exists_skew_of_emb (φ : Folder69Petersen.petersen ↪g C) :
    ∃ l m, Cᶜ.Adj l m ∧ img φ = nbar l m := by
  set k := gIso (φ 0)
  obtain ⟨l, m, hs, e⟩ := exists_skew_of_emb_zero (φ.trans k.symm.toEmbedding)
    (k.symm_apply_eq.2 (g_zero (φ 0)).symm)
  refine ⟨k l, k m, compl_map k hs, ?_⟩
  rw [← nbar_map, ← e]
  ext v
  simp only [img, Finset.mem_map_equiv]
  simp only [Finset.mem_map, Finset.mem_univ, true_and]
  exact exists_congr fun a => k.symm.injective.eq_iff.symm

/-- The vertex sets of the induced Petersen subgraphs of the 27-line graph. -/
def IsPetersenSet (S : Finset (Fin 27)) : Prop :=
  ∃ φ : Folder69Petersen.petersen ↪g C, img φ = S

/-- **The induced Petersen subgraphs are the sets of lines meeting neither line of a skew
pair.** -/
@[montpellier "69, 61"]
theorem isPetersenSet_iff (S : Finset (Fin 27)) :
    IsPetersenSet S ↔ ∃ l m, Cᶜ.Adj l m ∧ S = nbar l m := by
  constructor
  · rintro ⟨φ, rfl⟩; exact exists_skew_of_emb φ
  · rintro ⟨l, m, h, rfl⟩; exact ⟨labEmb h, range_labEmb h⟩

/-- `nbar` on an unordered skew pair. -/
def nbarSym (e : Sym2 (Fin 27)) : Finset (Fin 27) :=
  Sym2.lift ⟨nbar, fun l m => by ext v; simp only [nbar, Finset.mem_filter]; tauto⟩ e

/-- **Skew pairs and induced Petersen subgraphs are in bijection**, by `{ℓ, m} ↦` the lines
meeting neither. -/
@[montpellier "69, 61"]
noncomputable def skewPetersenEquiv : Cᶜ.edgeSet ≃ {S // IsPetersenSet S} :=
  Equiv.ofBijective (fun e => ⟨nbarSym e.val, by
      obtain ⟨e, he⟩ := e
      induction e using Sym2.ind with
      | h l m => exact (isPetersenSet_iff _).2 ⟨l, m, he, rfl⟩⟩) (by
    constructor
    · rintro ⟨e, he⟩ ⟨e', he'⟩ h
      induction e using Sym2.ind with
      | h l m =>
        induction e' using Sym2.ind with
        | h l' m' => exact Subtype.ext (nbar_injective he he' (congrArg Subtype.val h))
    · rintro ⟨S, hS⟩
      obtain ⟨l, m, h, rfl⟩ := (isPetersenSet_iff S).1 hS
      exact ⟨⟨s(l, m), h⟩, rfl⟩)

/-- **216 induced Petersen subgraphs**, as many as skew pairs. -/
@[montpellier "69, 61"]
theorem card_petersenSets : Nat.card {S // IsPetersenSet S} = 216 := by
  rw [← Nat.card_congr skewPetersenEquiv, ← card_skewPairs, SimpleGraph.edgeFinset]
  exact Nat.card_eq_card_toFinset _

/-! ### The orbits: rows 2° and 3° of page 61 -/

/-- **The automorphisms of the 27-line graph are transitive on ordered skew pairs.** -/
theorem exists_iso_of_skew {l m : Fin 27} (hlm : Cᶜ.Adj l m) : ∃ f : C ≃g C, f 0 = l ∧ f 1 = m := by
  set k := (gIso l).symm m
  have hk : Cᶜ.Adj 0 k := by
    have := compl_map (gIso l).symm hlm
    rwa [show (gIso l).symm l = 0 from (gIso l).symm_apply_eq.2 (g_zero l).symm] at this
  obtain ⟨h0, h1⟩ := h_zero_one k (fun e => (skew_iff.1 hk).1 e.symm) (skew_iff.1 hk).2
  refine ⟨(hIso k).trans (gIso l), ?_, ?_⟩
  · change row gTab l (row hTab k 0) = l
    rw [h0, g_zero]
  · change (gIso l) (row hTab k 1) = m
    rw [h1]; exact (gIso l).apply_symm_apply m

/-- The signature of a line `v` with respect to `(l, m)`: is it `l`, is it `m`, does it meet
`l`, does it meet `m`. -/
def sig (l m v : Fin 27) : Bool × Bool × Bool × Bool := (v == l, v == m, mt v l, mt v m)

/-- The six types of row 3°: `l`; `m`; meeting both; meeting `l` only; meeting `m` only; meeting
neither. -/
def typ3 (s : Bool × Bool × Bool × Bool) : Fin 6 :=
  match s with
  | (true, _, _, _) => 0
  | (false, true, _, _) => 1
  | (false, false, true, true) => 2
  | (false, false, true, false) => 3
  | (false, false, false, true) => 4
  | (false, false, false, false) => 5

/-- The four types of row 2°: `l` or `m`; meeting both; meeting exactly one; meeting neither. -/
def typ2 (s : Bool × Bool × Bool × Bool) : Fin 4 :=
  match s with
  | (true, _, _, _) => 0
  | (false, true, _, _) => 0
  | (false, false, true, true) => 1
  | (false, false, true, false) => 2
  | (false, false, false, true) => 2
  | (false, false, false, false) => 3

/-- The type of `v` for the ordered pair `(l, m)` (row 3°). -/
def cls (l m v : Fin 27) : Fin 6 := typ3 (sig l m v)

/-- The type of `v` for the unordered pair `{l, m}` (row 2°). -/
def cls2 (l m v : Fin 27) : Fin 4 := typ2 (sig l m v)

theorem sig_map (f : C ≃g C) (l m v : Fin 27) : sig (f l) (f m) (f v) = sig l m v := by
  have e : ∀ a b, mt (f a) (f b) = mt a b := fun a b => by
    rw [Bool.eq_iff_iff, ← adj_iff, ← adj_iff, f.map_rel_iff]
  have e' : ∀ a b, (f a == f b) = (a == b) := fun a b =>
    Bool.eq_iff_iff.2 (by simp [f.injective.eq_iff])
  simp only [sig, e, e']

/-- Exchanging the roles of `l` and `m` in a signature. -/
def swap4 (s : Bool × Bool × Bool × Bool) : Bool × Bool × Bool × Bool :=
  (s.2.1, s.1, s.2.2.2, s.2.2.1)

theorem sig_swap (l m v : Fin 27) : sig m l v = swap4 (sig l m v) := rfl

/-- The signatures that occur for a skew pair. -/
def valid (s : Bool × Bool × Bool × Bool) : Bool :=
  s == (true, false, false, false) || s == (false, true, false, false) || (!s.1 && !s.2.1)

theorem valid_all : ∀ l m v : Fin 27, l ≠ m → mt l m = false → valid (sig l m v) = true := by
  decide +kernel

theorem sig_valid {l m : Fin 27} (hlm : Cᶜ.Adj l m) (v : Fin 27) : valid (sig l m v) = true :=
  valid_all l m v (skew_iff.1 hlm).1 (skew_iff.1 hlm).2

theorem typ2_swap : ∀ s, typ2 (swap4 s) = typ2 s := by decide

/-- Representatives of the six types for `(a₀, a₁)`: `a₀, a₁, b₂, b₁, b₀, a₂`. -/
def rep (v : Fin 27) : Fin 27 := ![0, 1, 8, 7, 6, 2] (cls 0 1 v)

theorem t_ok : ∀ v : Fin 27, row tTab v 0 = 0 ∧ row tTab v 1 = 1 ∧ row tTab v (rep v) = v := by
  decide +kernel

/-- The orbits for `(a₀, a₁)`. -/
theorem base (u v : Fin 27) (e : cls 0 1 u = cls 0 1 v) :
    ∃ f : C ≃g C, f 0 = 0 ∧ f 1 = 1 ∧ f u = v := by
  have hs : ∀ (w : Fin 27) x, tIso w x = row tTab w x := fun _ _ => rfl
  have inv : ∀ (w : Fin 27) x y, row tTab w y = x → (tIso w).symm x = y := fun w _ _ h =>
    (tIso w).symm_apply_eq.2 h.symm
  refine ⟨(tIso u).symm.trans (tIso v), ?_, ?_, ?_⟩ <;> rw [iso_trans_apply, hs]
  · rw [inv u 0 0 (t_ok u).1]; exact (t_ok v).1
  · rw [inv u 1 1 (t_ok u).2.1]; exact (t_ok v).2.1
  · rw [inv u u (rep u) (t_ok u).2.2, show rep u = rep v by simp [rep, e]]; exact (t_ok v).2.2

/-- **Row 3° of page 61, the orbits.** For an ordered skew pair `(l, m)`, two lines lie in one
orbit of the automorphisms of the 27-line graph fixing `l` and `m` iff they have the same type:
`l`; `m`; meeting both; meeting `l` only; meeting `m` only; meeting neither. -/
@[montpellier "69, 61"]
theorem orbit_ordered {l m : Fin 27} (hlm : Cᶜ.Adj l m) (u v : Fin 27) :
    (∃ f : C ≃g C, f l = l ∧ f m = m ∧ f u = v) ↔ cls l m u = cls l m v := by
  constructor
  · rintro ⟨f, hl, hm, rfl⟩
    rw [cls, ← sig_map f, hl, hm]; rfl
  · intro e
    obtain ⟨k, hk0, hk1⟩ := exists_iso_of_skew hlm
    have e' : cls 0 1 (k.symm u) = cls 0 1 (k.symm v) := by
      simp only [cls] at e ⊢
      rwa [← sig_map k, ← sig_map k 0, hk0, hk1, k.apply_symm_apply, k.apply_symm_apply]
    obtain ⟨f, f0, f1, fu⟩ := base _ _ e'
    refine ⟨(k.symm.trans f).trans k, ?_, ?_, ?_⟩ <;> simp only [iso_trans_apply]
    · rw [← hk0, k.symm_apply_apply, f0]
    · rw [← hk1, k.symm_apply_apply, f1]
    · rw [fu, k.apply_symm_apply]

theorem sizes3_all : ∀ l m : Fin 27, l ≠ m → mt l m = false →
    (List.finRange 6).map (fun i => ((List.finRange 27).filter fun v => cls l m v == i).length) =
      [1, 1, 5, 5, 5, 10] := by
  decide +kernel

theorem sizes2_all : ∀ l m : Fin 27, l ≠ m → mt l m = false →
    (List.finRange 4).map (fun i => ((List.finRange 27).filter fun v => cls2 l m v == i).length) =
      [2, 5, 10, 10] := by
  decide +kernel

/-- The number of lines of type `i`. -/
theorem card_filter_eq {α : Type} [DecidableEq α] (c : Fin 27 → α) (i : α) :
    (Finset.univ.filter fun v => c v = i).card =
      ((List.finRange 27).filter fun v => c v == i).length := by
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange 27).filter _)]
  congr 1
  ext v
  simp

/-- **Row 3° of page 61, the list `1, 1, 5, 5, 5, 10`**: the sizes of the six orbits of
`orbit_ordered`. -/
@[montpellier "69, 61"]
theorem orbit_sizes_ordered {l m : Fin 27} (hlm : Cᶜ.Adj l m) :
    (List.finRange 6).map (fun i => (Finset.univ.filter fun v => cls l m v = i).card) =
      [1, 1, 5, 5, 5, 10] := by
  simp only [card_filter_eq]
  exact sizes3_all l m (skew_iff.1 hlm).1 (skew_iff.1 hlm).2

/-- Two signatures with the same unordered type have the same ordered type, up to exchanging
`l` and `m`. -/
theorem typ2_eq : ∀ s s' : Bool × Bool × Bool × Bool, valid s = true → valid s' = true →
    typ2 s = typ2 s' → typ3 s = typ3 s' ∨ typ3 s = typ3 (swap4 s') := by
  decide

/-- **Row 2° of page 61, the orbits.** For a skew pair `{l, m}`, two lines lie in one orbit of the
automorphisms of the 27-line graph preserving `{l, m}` iff they have the same type: `l` or `m`;
meeting both; meeting exactly one; meeting neither. -/
@[montpellier "69, 61"]
theorem orbit_unordered {l m : Fin 27} (hlm : Cᶜ.Adj l m) (u v : Fin 27) :
    (∃ f : C ≃g C, (f l = l ∧ f m = m ∨ f l = m ∧ f m = l) ∧ f u = v) ↔
      cls2 l m u = cls2 l m v := by
  constructor
  · rintro ⟨f, hf, rfl⟩
    rw [cls2, ← sig_map f]
    rcases hf with ⟨hl, hm⟩ | ⟨hl, hm⟩
    · rw [hl, hm]; rfl
    · rw [hl, hm, sig_swap]
      exact typ2_swap _
  · intro e
    rcases typ2_eq _ _ (sig_valid hlm u) (sig_valid hlm v) e with e3 | e3
    · obtain ⟨f, hl, hm, hu⟩ := (orbit_ordered hlm u v).2 e3
      exact ⟨f, Or.inl ⟨hl, hm⟩, hu⟩
    · -- `σ = s ∘ k⁻¹` exchanges `l` and `m`
      obtain ⟨s, hs0, hs1⟩ := exists_iso_of_skew (SimpleGraph.adj_symm _ hlm)
      obtain ⟨k, hk0, hk1⟩ := exists_iso_of_skew hlm
      set σ := k.symm.trans s
      have σl : σ l = m := by simp [σ, ← hk0, hs0]
      have σm : σ m = l := by simp [σ, ← hk1, hs1]
      have : cls l m u = cls l m (σ v) := by
        have hσ : sig l m (σ v) = sig m l v := by rw [← sig_map σ m l v, σl, σm]
        rw [cls, cls, hσ, sig_swap]; exact e3
      obtain ⟨f, hl, hm, hu⟩ := (orbit_ordered hlm u (σ v)).2 this
      refine ⟨f.trans σ.symm, Or.inr ⟨?_, ?_⟩, ?_⟩ <;> simp only [iso_trans_apply]
      · rw [hl, σ.symm_apply_eq, σm]
      · rw [hm, σ.symm_apply_eq, σl]
      · rw [hu, σ.symm_apply_apply]

/-- **Row 2° of page 61, the list `2, 5, 10, 10`**: the sizes of the four orbits of
`orbit_unordered`. -/
@[montpellier "69, 61"]
theorem orbit_sizes_unordered {l m : Fin 27} (hlm : Cᶜ.Adj l m) :
    (List.finRange 4).map (fun i => (Finset.univ.filter fun v => cls2 l m v = i).card) =
      [2, 5, 10, 10] := by
  simp only [card_filter_eq]
  exact sizes2_all l m (skew_iff.1 hlm).1 (skew_iff.1 hlm).2

end Grothendieck.Folder69Skew
