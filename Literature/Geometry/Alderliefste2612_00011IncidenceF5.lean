/-
Copyright (c) 2026 GrothendieckArchivesProofs contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GrothendieckArchivesProofs contributors
-/
module

public import Literature.Geometry.Alderliefste2612_00011ConfigurationF5
import Grothendieck.Attr

/-!
# Alderliefste, hexagon:2612.00011: the incidence geometry of the `𝔽₅` configuration

*Grothendieck's regular affine figures over rings…*, Alderliefste (AI-produced research
programme; not checked by a human), hexagon:2612.00011, version 3, Lemma 12.2, Proposition 12.3
and Theorem C. It bears on folder 70, pages 117–118 (the maps (26) and their bijectivity).

Version 4 (10 December 2026, https://hexagonmath.org/2612.00011v4), retitled « Odd-level Farey
polyhedra have distinct face planes exactly at levels 3, 5, 7 », keeps only the support theorem (the
point, line and plane stabilisers over `ℤ/N`, the count `C(N)` of `r² + 3s² = 1`, the Farey-covering
degree); it no longer contains Theorems A and C nor any statement checked in this file, which are
those of version 3, still posted at https://hexagonmath.org/2612.00011v3.

The configuration of `ConfigurationF5`: `vertices`, `edges`, `faces` are the orbits under
`G = ⟨s₀, s₁, s₂⟩` of the origin, of the `x`-axis and of the plane `z = 0`, as subsets of `𝔽₅³`;
incidence is membership and inclusion.

## Main results

* `ncard_vertices_on_edge`, `ncard_faces_on_edge`, `ncard_edges_between` (Lemma 12.2, the
  thinness conditions (11) of page 115): a selected line has exactly two selected points and lies
  in exactly two selected planes; between an incident selected point and plane lie exactly two
  selected lines.
* `exists_isFlag` (Lemma 12.2): every incident partial flag extends to a full flag.
* `affineSpan_vertices`: the selected points span `𝔸³`.
* `exists_smul_eq_flag`, `existsUnique_smul_eq_flag` (Theorem C): `G` is transitive, indeed
  regular, on all full flags, not only on the orbit of the base flag.
* `residue_two_hexagons` (Theorem C, Proposition 12.3): at every selected point the incidence
  graph of the selected lines and planes through it is two disjoint six-cycles.

## Method

The selected lines and planes are listed (`lineSet`, `planeSet`, parametrised lines and level
sets of linear forms) with explicit certificates, checked by `decide +kernel`, that the `i`-th
element of the table of `G` maps the base members to the listed ones (`f_image_xAxis`,
`f_image_plane`); the lists are injective because their sets of selected points, read as binary
numbers (`sig`), increase. The counts are then finite checks on the lists.
-/

@[expose] public section

namespace Grothendieck.Alderliefste2612_00011

open Grothendieck.Folder70 (V5)
open scoped Pointwise
open MulAction Set

instance fact_prime_five : Fact (Nat.Prime 5) := ⟨by norm_num⟩

/-! ## Affine maps: translation part and columns -/

/-- The translation part `c` of the data `(A, c)`. -/
def cv (d : Fin 12 → ZMod 5) : V5 := (d 9, d 10, d 11)

/-- The first column of `A`. -/
def col0 (d : Fin 12 → ZMod 5) : V5 := (d 0, d 3, d 6)

/-- The second column of `A`. -/
def col1 (d : Fin 12 → ZMod 5) : V5 := (d 1, d 4, d 7)

/-- The third column of `A`. -/
def col2 (d : Fin 12 → ZMod 5) : V5 := (d 2, d 5, d 8)

theorem evd_eq (d : Fin 12 → ZMod 5) (p : V5) :
    evd d p = cv d + p.1 • col0 d + p.2.1 • col1 d + p.2.2 • col2 d := by
  simp only [evd, cv, col0, col1, col2]
  ext <;> simp <;> ring

/-- The standard pairing `n · p` on `𝔽₅³`. -/
def dot (n p : V5) : ZMod 5 := n.1 * p.1 + n.2.1 * p.2.1 + n.2.2 * p.2.2

theorem dot_add (n p q : V5) : dot n (p + q) = dot n p + dot n q := by
  simp only [dot, Prod.fst_add, Prod.snd_add]; ring

theorem dot_smul (n p : V5) (t : ZMod 5) : dot n (t • p) = t * dot n p := by
  simp only [dot, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

/-! ## The elements of `G` through the table -/

/-- The `i`-th element of `G`. -/
noncomputable def eqv (i : Fin 300) : G := tG.equiv i

theorem exists_equiv (g : G) : ∃ i, eqv i = g := tG.equiv.surjective g

theorem equiv_smul (i : Fin 300) (p : V5) : eqv i • p = tG.f i p :=
  congrFun (tG.coe_equiv i) p

theorem equiv_smul_set (i : Fin 300) (S : Set V5) : eqv i • S = tG.f i '' S := by
  rw [← Set.image_smul]; exact Set.image_congr fun p _ => equiv_smul i p

theorem mem_orbit_iff' {α : Type*} [MulAction G α] {x y : α} :
    y ∈ orbit G x ↔ ∃ i, eqv i • x = y := by
  constructor
  · rintro ⟨g, rfl⟩
    obtain ⟨i, rfl⟩ := exists_equiv g; exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩
    exact mem_orbit _ _

/-! ## The certificates -/

/-- The `25` selected points, in lexicographic order. -/
def vtx : Fin 25 → V5 := ![
    (0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 2), (0, 2, 1), (0, 2, 2), (1, 0, 0), (1, 0, 2),
    (1, 2, 0), (1, 2, 4), (1, 4, 2), (1, 4, 4), (2, 0, 1), (2, 0, 2), (2, 1, 0), (2, 1, 4),
    (2, 2, 0), (2, 4, 1), (3, 4, 4), (4, 1, 2), (4, 1, 4), (4, 2, 1), (4, 3, 4), (4, 4, 1),
    (4, 4, 3)]

set_option maxRecDepth 4000 in
/-- `vI i`: the index of the image of the origin under the `i`-th element. -/
def vI : Fin 300 → Fin 25 := ![
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 2, 2, 2, 2, 2, 2, 2,
    2, 2, 2, 2, 2, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8,
    8, 8, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 12,
    12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 21, 21, 21,
    21, 21, 21, 21, 21, 21, 21, 21, 21, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 23, 23,
    23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 13, 13, 13, 13,
    13, 13, 13, 13, 13, 13, 13, 13, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 19, 19, 19, 19, 19, 19,
    19, 19, 19, 19, 19, 19, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 10, 10, 10, 10, 10, 10, 10, 10,
    10, 10, 10, 10, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 15, 15, 15, 15, 15, 15, 15,
    15, 15, 15, 15, 15, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 9, 9, 9, 9, 9, 9, 9, 9, 9,
    9, 9, 9, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 11, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18]

/-- An element mapping the origin to each selected point. -/
def vW : Fin 25 → Fin 300 := ![
    0, 72, 24, 168, 96, 192, 12, 144, 48, 252, 204, 276, 84, 156, 36, 228, 60, 120, 288, 180, 240,
    108, 264, 132, 216]

set_option maxRecDepth 4000 in
/-- A selected point of each selected line… -/
def lP : Fin 75 → V5 := ![
    (0, 0, 0), (0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 2), (0, 2, 1), (0, 0, 0), (0, 0, 1),
    (0, 1, 0), (0, 1, 2), (1, 2, 0), (0, 2, 1), (1, 0, 2), (0, 2, 2), (1, 0, 0), (1, 0, 0),
    (2, 0, 1), (1, 0, 2), (2, 0, 2), (2, 0, 1), (1, 0, 0), (2, 1, 0), (1, 0, 2), (1, 4, 2),
    (2, 1, 0), (1, 2, 0), (2, 2, 0), (2, 1, 0), (2, 2, 0), (1, 2, 0), (2, 4, 1), (2, 0, 1),
    (2, 4, 1), (0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 2), (0, 2, 1), (0, 2, 2), (0, 1, 2),
    (4, 1, 2), (4, 1, 2), (4, 1, 2), (2, 0, 1), (2, 4, 1), (0, 1, 0), (0, 2, 1), (1, 2, 0),
    (1, 4, 2), (2, 0, 2), (2, 4, 1), (0, 2, 1), (4, 2, 1), (4, 2, 1), (4, 2, 1), (2, 1, 0),
    (4, 2, 1), (0, 0, 0), (0, 0, 1), (1, 0, 0), (1, 0, 2), (2, 0, 1), (2, 0, 2), (0, 0, 1),
    (4, 4, 1), (4, 4, 1), (4, 4, 1), (4, 4, 1), (2, 2, 0), (0, 0, 0), (0, 1, 0), (1, 0, 0),
    (1, 2, 0), (2, 1, 0), (2, 2, 0)]

set_option maxRecDepth 4000 in
/-- …and its direction, the difference of its two selected points. -/
def lD : Fin 75 → V5 := ![
    (0, 0, 1), (0, 1, 0), (0, 1, 1), (0, 1, 1), (0, 1, 0), (0, 0, 1), (1, 0, 0), (1, 0, 1),
    (1, 1, 0), (1, 1, 2), (0, 0, 4), (1, 2, 1), (0, 4, 0), (1, 2, 2), (0, 4, 4), (1, 0, 1),
    (4, 4, 3), (1, 0, 0), (4, 4, 0), (0, 0, 1), (1, 1, 0), (4, 3, 4), (1, 1, 2), (1, 2, 2),
    (0, 0, 4), (1, 0, 0), (4, 0, 4), (0, 1, 0), (0, 4, 4), (1, 2, 1), (4, 3, 3), (0, 4, 0),
    (0, 1, 1), (3, 4, 4), (3, 4, 3), (3, 3, 4), (3, 3, 2), (3, 2, 3), (3, 2, 2), (4, 0, 0),
    (1, 1, 0), (2, 1, 2), (2, 3, 2), (2, 1, 1), (2, 2, 1), (4, 0, 4), (4, 4, 3), (3, 4, 4),
    (3, 2, 2), (2, 1, 2), (2, 2, 3), (4, 0, 0), (1, 0, 1), (2, 2, 1), (2, 2, 3), (2, 1, 1),
    (3, 4, 3), (4, 3, 4), (4, 3, 3), (3, 3, 4), (3, 3, 2), (2, 3, 3), (2, 3, 2), (4, 4, 0),
    (1, 2, 1), (2, 1, 1), (2, 3, 3), (3, 2, 3), (2, 2, 1), (4, 4, 3), (4, 3, 3), (3, 4, 3),
    (3, 2, 3), (2, 3, 3), (2, 2, 3)]

set_option maxRecDepth 4000 in
/-- `lI i`: the index of the image of the `x`-axis under the `i`-th element. -/
def lI : Fin 300 → Fin 75 := ![
    0, 0, 1, 6, 1, 6, 33, 57, 33, 57, 69, 69, 15, 15, 20, 6, 20, 6, 14, 59, 14, 59, 71, 71, 3, 3,
    1, 8, 1, 8, 35, 45, 35, 45, 70, 70, 55, 55, 20, 27, 20, 27, 21, 24, 21, 24, 73, 73, 29, 29, 8,
    25, 8, 25, 47, 10, 47, 10, 72, 72, 68, 68, 27, 25, 27, 25, 28, 26, 28, 26, 74, 74, 34, 58, 0,
    0, 2, 7, 34, 58, 63, 63, 2, 7, 16, 61, 15, 15, 43, 19, 16, 61, 31, 31, 43, 19, 46, 37, 3, 3,
    11, 5, 46, 37, 51, 51, 11, 5, 56, 54, 55, 55, 53, 52, 56, 54, 51, 51, 53, 52, 30, 50, 29, 29,
    44, 32, 30, 50, 31, 31, 44, 32, 66, 67, 68, 68, 64, 65, 66, 67, 63, 63, 64, 65, 7, 65, 22, 60,
    7, 65, 17, 12, 22, 60, 17, 12, 19, 32, 49, 62, 19, 32, 17, 18, 49, 62, 17, 18, 64, 2, 36, 9,
    2, 64, 4, 39, 36, 9, 39, 4, 44, 43, 42, 41, 43, 44, 40, 39, 42, 41, 39, 40, 5, 52, 13, 38, 5,
    52, 4, 40, 13, 38, 4, 40, 53, 11, 48, 23, 11, 53, 18, 12, 48, 23, 12, 18, 72, 74, 73, 70, 74,
    72, 71, 69, 73, 70, 69, 71, 23, 22, 67, 56, 22, 23, 28, 24, 67, 56, 24, 28, 48, 49, 50, 46,
    49, 48, 47, 45, 50, 46, 45, 47, 41, 9, 66, 30, 9, 41, 26, 10, 66, 30, 10, 26, 60, 62, 61, 58,
    62, 60, 59, 57, 61, 58, 57, 59, 42, 13, 54, 16, 13, 42, 21, 14, 54, 16, 14, 21, 36, 38, 37,
    34, 38, 36, 35, 33, 37, 34, 33, 35]

set_option maxRecDepth 4000 in
/-- The parameter of the image of the origin on that line… -/
def lS : Fin 300 → ZMod 5 := ![
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1,
    0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0,
    0, 1, 1, 0, 0, 1, 1, 1, 0, 0, 0, 1, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1,
    0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]

set_option maxRecDepth 4000 in
/-- …and the ratio of the image of `e₁` to the direction. -/
def lL : Fin 300 → ZMod 5 := ![
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 4, 1, 4, 1, 1, 1, 1, 1, 1, 1, 1, 4, 1, 4, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 4, 1, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 4, 1, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    4, 4, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 4, 4, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 4, 4, 1, 1, 1, 1, 4, 4, 1, 1, 1, 1, 4, 4,
    1, 1, 1, 1, 4, 4, 1, 1, 1, 1, 4, 4, 1, 1, 1, 1, 4, 4, 1, 1, 4, 4, 1, 1, 4, 4, 1, 1, 1, 1, 1,
    1, 4, 4, 1, 1, 4, 4, 4, 1, 1, 1, 4, 1, 4, 4, 1, 1, 4, 4, 1, 1, 1, 1, 1, 1, 4, 4, 1, 1, 4, 4,
    1, 4, 1, 1, 4, 1, 4, 4, 1, 1, 4, 4, 4, 4, 1, 1, 4, 4, 4, 4, 1, 1, 4, 4, 4, 4, 1, 1, 4, 4, 4,
    4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4,
    4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4,
    4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4]

set_option maxRecDepth 4000 in
/-- An element mapping the `x`-axis to each selected line. -/
def lW : Fin 75 → Fin 300 := ![
    0, 2, 76, 24, 174, 101, 3, 77, 27, 171, 55, 100, 151, 194, 18, 12, 84, 150, 163, 89, 14, 42,
    146, 207, 43, 51, 67, 39, 66, 48, 120, 92, 125, 6, 72, 30, 170, 97, 195, 175, 186, 183, 182,
    88, 124, 31, 96, 54, 206, 158, 121, 104, 113, 112, 109, 36, 108, 7, 73, 19, 147, 85, 159, 80,
    136, 137, 132, 133, 60, 10, 34, 22, 58, 46, 70]

/-- A normal vector of each selected plane… -/
def pn : Fin 25 → V5 := ![
    (4, 0, 0), (0, 1, 0), (2, 4, 0), (0, 0, 4), (1, 1, 4), (3, 0, 1), (4, 1, 4), (1, 3, 0),
    (4, 1, 1), (0, 2, 2), (0, 2, 4), (2, 4, 3), (4, 2, 3), (3, 0, 3), (0, 1, 3), (3, 2, 1),
    (4, 0, 2), (3, 2, 4), (4, 4, 3), (3, 4, 2), (1, 2, 1), (1, 2, 3), (3, 4, 4), (3, 3, 3),
    (3, 3, 0)]

/-- …and its value on the plane. -/
def pb : Fin 25 → ZMod 5 := ![
    0, 0, 3, 0, 4, 2, 1, 2, 4, 1, 3, 4, 4, 4, 2, 1, 3, 4, 0, 4, 0, 1, 0, 3, 4]

set_option maxRecDepth 4000 in
/-- `pI i`: the index of the image of the plane `z = 0` under the `i`-th element. -/
def pI : Fin 300 → Fin 25 := ![
    0, 1, 0, 1, 3, 3, 18, 18, 20, 22, 20, 22, 8, 1, 8, 1, 3, 3, 12, 12, 21, 23, 21, 23, 0, 6, 0,
    6, 3, 3, 11, 11, 23, 19, 23, 19, 8, 16, 8, 16, 3, 3, 2, 2, 22, 24, 22, 24, 6, 14, 6, 14, 3, 3,
    7, 7, 20, 24, 20, 24, 16, 14, 16, 14, 3, 3, 4, 4, 21, 19, 21, 19, 23, 23, 0, 1, 0, 1, 15, 17,
    15, 17, 4, 4, 22, 22, 8, 1, 8, 1, 5, 13, 5, 13, 7, 7, 20, 20, 6, 0, 6, 0, 10, 9, 10, 9, 2, 2,
    21, 21, 16, 8, 16, 8, 10, 9, 10, 9, 11, 11, 19, 19, 14, 6, 14, 6, 5, 13, 5, 13, 12, 12, 24,
    24, 14, 16, 14, 16, 15, 17, 15, 17, 18, 18, 4, 18, 4, 18, 1, 16, 1, 16, 10, 13, 10, 13, 7, 12,
    7, 12, 1, 6, 1, 6, 10, 17, 10, 17, 18, 4, 18, 4, 0, 14, 0, 14, 9, 5, 9, 5, 12, 7, 12, 7, 8,
    14, 8, 14, 9, 15, 9, 15, 2, 11, 2, 11, 0, 8, 0, 8, 5, 15, 5, 15, 11, 2, 11, 2, 6, 16, 6, 16,
    13, 17, 13, 17, 24, 19, 24, 19, 21, 20, 21, 20, 22, 23, 22, 23, 17, 10, 17, 10, 4, 2, 4, 2,
    24, 21, 24, 21, 13, 10, 13, 10, 7, 11, 7, 11, 19, 20, 19, 20, 15, 5, 15, 5, 4, 7, 4, 7, 24,
    19, 24, 19, 13, 17, 13, 17, 12, 18, 12, 18, 22, 23, 22, 23, 9, 5, 9, 5, 2, 12, 2, 12, 21, 22,
    21, 22, 9, 15, 9, 15, 11, 18, 11, 18, 20, 23, 20, 23]

/-- An element mapping the plane `z = 0` to each selected plane. -/
def pW : Fin 25 → Fin 300 := ![
    0, 1, 42, 4, 66, 90, 25, 54, 12, 103, 102, 30, 18, 91, 49, 78, 37, 79, 6, 33, 8, 20, 9, 21,
    45]

set_option maxRecDepth 4000 in
/-- The two selected points of each selected line. -/
def lEp : Fin 75 → Fin 2 → Fin 25 := ![
    ![0, 1], ![0, 2], ![1, 3], ![2, 4], ![3, 5], ![4, 5], ![0, 6], ![1, 7], ![2, 8], ![3, 9],
    ![8, 9], ![4, 10], ![7, 10], ![5, 11], ![6, 11], ![6, 12], ![12, 11], ![7, 13], ![13, 10],
    ![12, 13], ![6, 14], ![14, 11], ![7, 15], ![10, 15], ![14, 15], ![8, 16], ![16, 9], ![14, 16],
    ![16, 15], ![8, 17], ![17, 9], ![12, 17], ![17, 13], ![0, 18], ![1, 18], ![2, 18], ![3, 18],
    ![4, 18], ![5, 18], ![3, 19], ![19, 5], ![19, 9], ![19, 11], ![12, 19], ![17, 19], ![2, 20],
    ![4, 20], ![8, 20], ![10, 20], ![13, 20], ![17, 20], ![4, 21], ![21, 5], ![21, 10], ![21, 11],
    ![14, 21], ![21, 15], ![0, 22], ![1, 22], ![6, 22], ![7, 22], ![12, 22], ![13, 22], ![1, 23],
    ![23, 3], ![23, 7], ![23, 9], ![23, 15], ![16, 23], ![0, 24], ![2, 24], ![6, 24], ![8, 24],
    ![14, 24], ![16, 24]]

/-- The six selected lines of each selected plane. -/
def pL : Fin 25 → Fin 6 → Fin 75 := ![
    ![0, 1, 2, 3, 4, 5], ![0, 6, 7, 15, 17, 19], ![5, 11, 13, 21, 23, 24], ![1, 6, 8, 20, 25, 27],
    ![2, 7, 9, 22, 26, 28], ![4, 9, 13, 16, 30, 31], ![3, 8, 11, 18, 29, 32],
    ![10, 19, 41, 43, 47, 49], ![15, 20, 40, 43, 52, 55], ![36, 37, 39, 42, 51, 54],
    ![17, 22, 46, 49, 51, 56], ![35, 38, 45, 48, 52, 53], ![14, 32, 42, 44, 59, 62],
    ![12, 31, 48, 50, 60, 61], ![25, 29, 39, 44, 64, 68], ![34, 38, 40, 41, 63, 66],
    ![12, 27, 53, 55, 65, 68], ![18, 23, 58, 62, 63, 67], ![33, 36, 57, 60, 64, 65],
    ![26, 30, 45, 50, 70, 74], ![33, 37, 46, 47, 69, 72], ![14, 28, 54, 56, 71, 74],
    ![16, 21, 57, 61, 69, 73], ![34, 35, 58, 59, 70, 71], ![10, 24, 66, 67, 72, 73]]

/-- The element mapping the base flag to each flag, indexed by plane, line, point. -/
def fI : Fin 25 → Fin 6 → Fin 2 → Fin 300 := ![
    ![![0, 74], ![2, 26], ![76, 172], ![24, 99], ![174, 198], ![101, 196]],
    ![![1, 75], ![3, 15], ![77, 148], ![13, 87], ![150, 162], ![89, 160]],
    ![![107, 192], ![106, 205], ![194, 280], ![42, 282], ![207, 233], ![43, 235]],
    ![![4, 28], ![5, 17], ![29, 52], ![16, 40], ![53, 65], ![41, 64]],
    ![![82, 169], ![83, 144], ![171, 256], ![146, 232], ![67, 258], ![66, 234]],
    ![![179, 202], ![177, 253], ![200, 277], ![90, 279], ![126, 255], ![92, 128]],
    ![![25, 98], ![27, 50], ![100, 208], ![163, 210], ![48, 123], ![125, 161]],
    ![![55, 259], ![95, 156], ![183, 257], ![94, 181], ![54, 246], ![158, 244]],
    ![![12, 86], ![14, 38], ![186, 199], ![88, 184], ![113, 197], ![36, 111]],
    ![![176, 288], ![103, 290], ![178, 190], ![188, 276], ![105, 117], ![115, 278]],
    ![![154, 166], ![152, 229], ![102, 243], ![164, 241], ![104, 116], ![114, 231]],
    ![![30, 294], ![195, 292], ![31, 247], ![206, 245], ![119, 193], ![118, 204]],
    ![![18, 283], ![131, 157], ![182, 281], ![130, 180], ![19, 270], ![159, 268]],
    ![![155, 214], ![93, 129], ![212, 240], ![127, 242], ![153, 264], ![91, 266]],
    ![![51, 63], ![49, 122], ![175, 187], ![124, 185], ![136, 173], ![61, 134]],
    ![![78, 291], ![201, 289], ![191, 203], ![189, 252], ![80, 140], ![138, 254]],
    ![![151, 211], ![39, 62], ![112, 209], ![37, 110], ![137, 149], ![60, 135]],
    ![![167, 215], ![213, 228], ![79, 267], ![165, 265], ![81, 141], ![139, 230]],
    ![![6, 295], ![170, 293], ![7, 271], ![147, 269], ![142, 168], ![143, 145]],
    ![![69, 263], ![120, 261], ![33, 250], ![121, 248], ![35, 219], ![71, 217]],
    ![![8, 298], ![97, 296], ![96, 249], ![56, 251], ![10, 223], ![58, 221]],
    ![![20, 286], ![68, 239], ![109, 284], ![108, 237], ![22, 222], ![70, 220]],
    ![![84, 285], ![44, 287], ![9, 274], ![85, 272], ![11, 226], ![46, 224]],
    ![![72, 297], ![32, 299], ![73, 273], ![21, 275], ![34, 225], ![23, 227]],
    ![![57, 262], ![45, 238], ![132, 260], ![133, 236], ![59, 216], ![47, 218]]]

/-- The lines through each selected point, as two triples. -/
def rL : Fin 25 → Fin 2 → ZMod 3 → Fin 75 := ![
    ![![0, 6, 1], ![33, 69, 57]], ![![0, 7, 2], ![34, 58, 63]], ![![1, 8, 3], ![35, 70, 45]],
    ![![2, 9, 4], ![36, 64, 39]], ![![3, 11, 5], ![37, 46, 51]], ![![4, 13, 5], ![38, 40, 52]],
    ![![6, 20, 15], ![14, 71, 59]], ![![7, 22, 17], ![12, 65, 60]],
    ![![8, 29, 25], ![10, 72, 47]], ![![9, 30, 26], ![10, 66, 41]],
    ![![11, 18, 23], ![12, 53, 48]], ![![13, 16, 21], ![14, 54, 42]],
    ![![15, 43, 19], ![16, 61, 31]], ![![17, 49, 19], ![18, 62, 32]],
    ![![20, 55, 27], ![21, 73, 24]], ![![22, 56, 28], ![23, 67, 24]],
    ![![25, 68, 27], ![26, 74, 28]], ![![29, 44, 32], ![30, 50, 31]],
    ![![33, 37, 36], ![34, 35, 38]], ![![39, 44, 42], ![40, 41, 43]],
    ![![45, 50, 48], ![46, 47, 49]], ![![51, 56, 54], ![52, 53, 55]],
    ![![57, 61, 60], ![58, 59, 62]], ![![63, 67, 66], ![64, 65, 68]],
    ![![69, 73, 72], ![70, 71, 74]]]

/-- The planes through each selected point, as two triples. -/
def rP : Fin 25 → Fin 2 → ZMod 3 → Fin 25 := ![
    ![![0, 1, 3], ![18, 20, 22]], ![![0, 1, 4], ![15, 23, 17]], ![![0, 3, 6], ![11, 23, 19]],
    ![![0, 4, 5], ![9, 18, 14]], ![![0, 6, 2], ![9, 20, 10]], ![![0, 5, 2], ![11, 15, 8]],
    ![![1, 3, 8], ![12, 21, 23]], ![![1, 4, 10], ![13, 16, 18]], ![![3, 6, 14], ![7, 24, 20]],
    ![![4, 5, 19], ![7, 24, 15]], ![![2, 6, 17], ![13, 16, 11]], ![![2, 5, 22], ![12, 21, 9]],
    ![![1, 8, 7], ![5, 22, 13]], ![![1, 10, 7], ![6, 17, 12]], ![![3, 8, 16], ![2, 22, 24]],
    ![![4, 10, 21], ![2, 17, 24]], ![![3, 14, 16], ![4, 19, 21]], ![![6, 14, 12], ![5, 19, 13]],
    ![![18, 20, 9], ![15, 23, 11]], ![![9, 14, 12], ![8, 15, 7]], ![![11, 19, 13], ![10, 20, 7]],
    ![![9, 10, 21], ![8, 11, 16]], ![![18, 22, 13], ![17, 23, 12]],
    ![![15, 17, 24], ![14, 18, 16]], ![![20, 22, 24], ![19, 23, 21]]]

/-- The selected lines, as parametrised affine lines. -/
def lineSet (j : Fin 75) : Set V5 := range fun t : ZMod 5 => lP j + t • lD j

/-- The selected planes, as level sets of a linear form. -/
def planeSet (k : Fin 25) : Set V5 := {p | dot (pn k) p = pb k}

instance (j : Fin 75) (p : V5) : Decidable (p ∈ lineSet j) :=
  inferInstanceAs (Decidable (∃ t : ZMod 5, lP j + t • lD j = p))

instance (k : Fin 25) (p : V5) : Decidable (p ∈ planeSet k) :=
  inferInstanceAs (Decidable (dot (pn k) p = pb k))

/-- A line lies in a plane: decidable form. -/
def LineIn (j : Fin 75) (k : Fin 25) : Prop := dot (pn k) (lP j) = pb k ∧ dot (pn k) (lD j) = 0

instance : DecidableRel LineIn := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))

theorem lineSet_subset_planeSet {j : Fin 75} {k : Fin 25} :
    lineSet j ⊆ planeSet k ↔ LineIn j k := by
  constructor
  · intro h
    have h0 : dot (pn k) (lP j + (0 : ZMod 5) • lD j) = pb k := h ⟨0, rfl⟩
    have h1 : dot (pn k) (lP j + (1 : ZMod 5) • lD j) = pb k := h ⟨1, rfl⟩
    rw [dot_add, dot_smul] at h0 h1
    exact ⟨by linear_combination h0, by linear_combination h1 - h0⟩
  · rintro ⟨h0, h1⟩ _ ⟨t, rfl⟩
    change dot _ _ = _
    rw [dot_add, dot_smul, h0, h1, mul_zero, add_zero]

theorem cert_v : ∀ i, cv (dec (tabGCode i)) = vtx (vI i) := by decide +kernel

theorem cert_vW : ∀ j, vI (vW j) = j := by decide +kernel

theorem cert_l : ∀ i, cv (dec (tabGCode i)) = lP (lI i) + lS i • lD (lI i) ∧
    col0 (dec (tabGCode i)) = lL i • lD (lI i) ∧ lL i ≠ 0 := by decide +kernel

theorem cert_lW : ∀ j, lI (lW j) = j := by decide +kernel

theorem cert_p : ∀ i, dot (pn (pI i)) (cv (dec (tabGCode i))) = pb (pI i) ∧
    dot (pn (pI i)) (col0 (dec (tabGCode i))) = 0 ∧
    dot (pn (pI i)) (col1 (dec (tabGCode i))) = 0 ∧
    dot (pn (pI i)) (col2 (dec (tabGCode i))) ≠ 0 := by decide +kernel

theorem cert_pW : ∀ j, pI (pW j) = j := by decide +kernel

/-- The selected points of a set, as a binary number. -/
def sig (S : Set V5) [DecidablePred (· ∈ S)] : ℕ :=
  (List.finRange 25).foldr (fun v acc => 2 * acc + if vtx v ∈ S then 1 else 0) 0

theorem sig_congr {S T : Set V5} [DecidablePred (· ∈ S)] [DecidablePred (· ∈ T)] (h : S = T) :
    sig S = sig T := by
  subst h; congr

theorem sig_line_strictMono : StrictMono fun j => sig (lineSet j) :=
  Fin.strictMono_iff_lt_succ.2 (by decide +kernel)

theorem sig_plane_strictMono : StrictMono fun k => sig (planeSet k) :=
  Fin.strictMono_iff_lt_succ.2 (by decide +kernel)

theorem vtx_injective : Function.Injective vtx := by decide +kernel

theorem lineSet_injective : Function.Injective lineSet := fun _ _ h =>
  sig_line_strictMono.injective (sig_congr h)

theorem planeSet_injective : Function.Injective planeSet := fun _ _ h =>
  sig_plane_strictMono.injective (sig_congr h)

/-! ## The images of the base objects -/

theorem f_zero (i : Fin 300) : tG.f i 0 = vtx (vI i) := by
  change evd _ 0 = _
  rw [evd_eq, ← cert_v]; simp

theorem f_image_xAxis (i : Fin 300) : tG.f i '' xAxis = lineSet (lI i) := by
  obtain ⟨hc, ha, hl⟩ := cert_l i
  ext p
  constructor
  · rintro ⟨⟨t, y, z⟩, ⟨hy, hz⟩, rfl⟩
    refine ⟨lS i + t * lL i, ?_⟩
    change _ = evd _ _
    rw [evd_eq, hc, ha]
    simp only at hy hz
    simp only [hy, hz, zero_smul, add_zero, smul_smul]
    module
  · rintro ⟨s, rfl⟩
    refine ⟨((s - lS i) * (lL i)⁻¹, 0, 0), ⟨rfl, rfl⟩, ?_⟩
    change evd _ _ = _
    rw [evd_eq, hc, ha, smul_smul, inv_mul_cancel_right₀ hl]
    simp only [zero_smul, add_zero]
    module

theorem f_image_plane (i : Fin 300) : tG.f i '' plane = planeSet (pI i) := by
  obtain ⟨hc, h0, h1, h2⟩ := cert_p i
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    change dot _ (evd _ _) = _
    change p.2.2 = 0 at hp
    rw [evd_eq, dot_add, dot_add, dot_add, dot_smul, dot_smul, dot_smul, hc, h0, h1, hp]
    ring
  · intro hq
    have hfq : tG.f i (((eqv i : G) : Equiv.Perm V5).symm q) = q := by
      rw [← tG.coe_equiv i]; exact Equiv.apply_symm_apply _ _
    refine ⟨((eqv i : G) : Equiv.Perm V5).symm q, ?_, hfq⟩
    set p := ((eqv i : G) : Equiv.Perm V5).symm q
    have hq' : dot (pn (pI i)) (tG.f i p) = pb (pI i) := hfq ▸ hq
    change dot _ (evd _ p) = _ at hq'
    rw [evd_eq, dot_add, dot_add, dot_add, dot_smul, dot_smul, dot_smul, hc, h0, h1] at hq'
    have : p.2.2 * dot (pn (pI i)) (col2 (dec (tabGCode i))) = 0 := by linear_combination hq'
    exact (mul_eq_zero.1 this).resolve_right h2

/-! ## The configuration -/

/-- The selected points: the orbit of the origin. -/
def vertices : Set V5 := orbit G (0 : V5)

/-- The selected lines: the orbit of the `x`-axis. -/
def edges : Set (Set V5) := orbit G xAxis

/-- The selected planes: the orbit of the plane `z = 0`. -/
def faces : Set (Set V5) := orbit G plane

theorem mem_vertices {v : V5} : v ∈ vertices ↔ ∃ j, vtx j = v := by
  rw [vertices, mem_orbit_iff']
  exact ⟨fun ⟨i, h⟩ => ⟨vI i, by rw [← h, equiv_smul, f_zero]⟩,
    fun ⟨j, h⟩ => ⟨vW j, by rw [← h, equiv_smul, f_zero, cert_vW]⟩⟩

theorem mem_edges {e : Set V5} : e ∈ edges ↔ ∃ j, lineSet j = e := by
  rw [edges, mem_orbit_iff']
  exact ⟨fun ⟨i, h⟩ => ⟨lI i, by rw [← h, equiv_smul_set, f_image_xAxis]⟩,
    fun ⟨j, h⟩ => ⟨lW j, by rw [← h, equiv_smul_set, f_image_xAxis, cert_lW]⟩⟩

theorem mem_faces {f : Set V5} : f ∈ faces ↔ ∃ k, planeSet k = f := by
  rw [faces, mem_orbit_iff']
  exact ⟨fun ⟨i, h⟩ => ⟨pI i, by rw [← h, equiv_smul_set, f_image_plane]⟩,
    fun ⟨k, h⟩ => ⟨pW k, by rw [← h, equiv_smul_set, f_image_plane, cert_pW]⟩⟩

theorem smul_mem_orbit' {α : Type*} [MulAction G α] {x y : α} (g : G) (h : y ∈ orbit G x) :
    g • y ∈ orbit G x := by
  obtain ⟨h, rfl⟩ := h; exact ⟨g * h, mul_smul _ _ _⟩

/-- Counting a set enumerated by an injective family. -/
theorem ncard_eq_card {α : Type*} {n : ℕ} {φ : Fin n → α} (hφ : Function.Injective φ)
    (P : Fin n → Prop) [DecidablePred P] {S : Set α} (hS : ∀ x, x ∈ S ↔ ∃ i, P i ∧ φ i = x) :
    S.ncard = (Finset.univ.filter P).card := by
  have : S = φ '' (Finset.univ.filter P : Finset (Fin n)) := by
    ext x; simp [hS]
  rw [this, Set.ncard_image_of_injective _ hφ, Set.ncard_coe_finset]

/-! ## The thinness conditions -/

theorem card_vtx_on_line :
    ∀ j, (Finset.univ.filter fun v => vtx v ∈ lineSet j).card = 2 := by decide +kernel

theorem card_planes_on_line : ∀ j, (Finset.univ.filter fun k => LineIn j k).card = 2 := by
  decide +kernel

theorem card_lines_between :
    ∀ v k, vtx v ∈ planeSet k →
      (Finset.univ.filter fun j => LineIn j k ∧ vtx v ∈ lineSet j).card = 2 := by
  decide +kernel

/-- **Lemma 12.2**, (11): each selected line contains exactly two selected points. -/
@[montpellier "70, 117–118"]
theorem ncard_vertices_on_edge {e : Set V5} (he : e ∈ edges) :
    {v | v ∈ vertices ∧ v ∈ e}.ncard = 2 := by
  obtain ⟨j, rfl⟩ := mem_edges.1 he
  rw [ncard_eq_card vtx_injective (fun v => vtx v ∈ lineSet j) fun x => ?_, card_vtx_on_line]
  simp only [mem_ofPred_eq, mem_vertices]
  exact ⟨fun ⟨⟨i, hi⟩, h⟩ => ⟨i, hi ▸ h, hi⟩, fun ⟨i, h, hi⟩ => ⟨⟨i, hi⟩, hi ▸ h⟩⟩

/-- **Lemma 12.2**, (11): each selected line lies in exactly two selected planes. -/
@[montpellier "70, 117–118"]
theorem ncard_faces_on_edge {e : Set V5} (he : e ∈ edges) :
    {f | f ∈ faces ∧ e ⊆ f}.ncard = 2 := by
  obtain ⟨j, rfl⟩ := mem_edges.1 he
  rw [ncard_eq_card planeSet_injective (LineIn j) fun x => ?_, card_planes_on_line]
  simp only [mem_ofPred_eq, mem_faces]
  exact ⟨fun ⟨⟨k, hk⟩, h⟩ => ⟨k, lineSet_subset_planeSet.1 (hk ▸ h), hk⟩,
    fun ⟨k, h, hk⟩ => ⟨⟨k, hk⟩, hk ▸ lineSet_subset_planeSet.2 h⟩⟩

/-- **Lemma 12.2**, (11): between an incident selected point and plane lie exactly two selected
lines. -/
@[montpellier "70, 117–118"]
theorem ncard_edges_between {v : V5} {f : Set V5} (hv : v ∈ vertices) (hf : f ∈ faces)
    (hvf : v ∈ f) : {e | e ∈ edges ∧ v ∈ e ∧ e ⊆ f}.ncard = 2 := by
  obtain ⟨a, rfl⟩ := mem_vertices.1 hv
  obtain ⟨k, rfl⟩ := mem_faces.1 hf
  rw [ncard_eq_card lineSet_injective (fun j => LineIn j k ∧ vtx a ∈ lineSet j) fun x => ?_,
    card_lines_between a k hvf]
  simp only [mem_ofPred_eq, mem_edges]
  exact ⟨fun ⟨⟨j, hj⟩, h, h'⟩ => ⟨j, ⟨lineSet_subset_planeSet.1 (hj ▸ h'), hj ▸ h⟩, hj⟩,
    fun ⟨j, ⟨h, h'⟩, hj⟩ => ⟨⟨j, hj⟩, hj ▸ h', hj ▸ lineSet_subset_planeSet.2 h⟩⟩

/-! ## Flags -/

/-- A full flag `v ⊂ e ⊂ f` of selected members. -/
def IsFlag (v : V5) (e f : Set V5) : Prop :=
  v ∈ vertices ∧ e ∈ edges ∧ f ∈ faces ∧ v ∈ e ∧ e ⊆ f

theorem isFlag_base : IsFlag 0 xAxis plane :=
  ⟨mem_orbit_self _, mem_orbit_self _, mem_orbit_self _, ⟨rfl, rfl⟩, fun _ h => h.2⟩

theorem IsFlag.smul {v : V5} {e f : Set V5} (h : IsFlag v e f) (g : G) :
    IsFlag (g • v) (g • e) (g • f) :=
  ⟨smul_mem_orbit' g h.1, smul_mem_orbit' g h.2.1, smul_mem_orbit' g h.2.2.1,
    Set.smul_mem_smul_set h.2.2.2.1, Set.smul_set_mono h.2.2.2.2⟩

theorem cert_flag_line : ∀ k j, LineIn j k → ∃ m, pL k m = j := by decide +kernel

theorem cert_flag_point : ∀ j v, vtx v ∈ lineSet j → ∃ e, lEp j e = v := by decide +kernel

theorem cert_flag : ∀ k m e, vI (fI k m e) = lEp (pL k m) e ∧ lI (fI k m e) = pL k m ∧
    pI (fI k m e) = k := by decide +kernel

/-- **Theorem C**: `G` is transitive on the full flags. -/
@[montpellier "70, 117–118"]
theorem exists_smul_eq_flag {v : V5} {e f : Set V5} (h : IsFlag v e f) :
    ∃ g : G, g • ((0 : V5), xAxis, plane) = (v, e, f) := by
  obtain ⟨hv, he, hf, hve, hef⟩ := h
  obtain ⟨a, rfl⟩ := mem_vertices.1 hv
  obtain ⟨j, rfl⟩ := mem_edges.1 he
  obtain ⟨k, rfl⟩ := mem_faces.1 hf
  obtain ⟨m, rfl⟩ := cert_flag_line k j (lineSet_subset_planeSet.1 hef)
  obtain ⟨e, rfl⟩ := cert_flag_point _ a hve
  obtain ⟨h1, h2, h3⟩ := cert_flag k m e
  refine ⟨eqv (fI k m e), ?_⟩
  simp only [Prod.smul_mk, equiv_smul, equiv_smul_set, f_zero, f_image_xAxis, f_image_plane,
    h1, h2, h3]

/-- **Theorem C**: `G` is regular on its full flags. -/
@[montpellier "70, 117–118"]
theorem existsUnique_smul_eq_flag {v : V5} {e f : Set V5} (h : IsFlag v e f) :
    ∃! g : G, g • ((0 : V5), xAxis, plane) = (v, e, f) := by
  obtain ⟨g, hg⟩ := exists_smul_eq_flag h
  refine ⟨g, hg, fun g' hg' => ?_⟩
  have hs : Subsingleton (stabilizer G ((0 : V5), xAxis, plane)) :=
    (Nat.card_eq_one_iff_unique.1 card_stabilizer_flag).1
  have hmem : g⁻¹ * g' ∈ stabilizer G ((0 : V5), xAxis, plane) := by
    rw [mem_stabilizer_iff, mul_smul, hg', ← hg, inv_smul_smul]
  have := congrArg Subtype.val (hs.elim ⟨_, hmem⟩ ⟨1, one_mem _⟩)
  exact (inv_mul_eq_one.1 this).symm

/-- **Lemma 12.2**, (11): every incident partial flag extends to a full flag. -/
@[montpellier "70, 117–118"]
theorem exists_isFlag :
    (∀ v ∈ vertices, ∃ e f, IsFlag v e f) ∧ (∀ e ∈ edges, ∃ v f, IsFlag v e f) ∧
    (∀ f ∈ faces, ∃ v e, IsFlag v e f) ∧
    (∀ v ∈ vertices, ∀ e ∈ edges, v ∈ e → ∃ f, IsFlag v e f) ∧
    (∀ v ∈ vertices, ∀ f ∈ faces, v ∈ f → ∃ e, IsFlag v e f) ∧
    (∀ e ∈ edges, ∀ f ∈ faces, e ⊆ f → ∃ v, IsFlag v e f) := by
  refine ⟨fun v hv => ?_, fun e he => ?_, fun f hf => ?_, fun v hv e he hve => ?_,
    fun v hv f hf hvf => ?_, fun e he f hf hef => ?_⟩
  · obtain ⟨g, rfl⟩ := hv; exact ⟨_, _, isFlag_base.smul g⟩
  · obtain ⟨g, rfl⟩ := he; exact ⟨_, _, isFlag_base.smul g⟩
  · obtain ⟨g, rfl⟩ := hf; exact ⟨_, _, isFlag_base.smul g⟩
  · obtain ⟨f, hf, hef⟩ := Set.nonempty_of_ncard_ne_zero
      (by rw [ncard_faces_on_edge he]; decide : {f | f ∈ faces ∧ e ⊆ f}.ncard ≠ 0)
    exact ⟨f, hv, he, hf, hve, hef⟩
  · obtain ⟨e, he, hve, hef⟩ := Set.nonempty_of_ncard_ne_zero
      (by rw [ncard_edges_between hv hf hvf]; decide :
        {e | e ∈ edges ∧ v ∈ e ∧ e ⊆ f}.ncard ≠ 0)
    exact ⟨e, hv, he, hf, hve, hef⟩
  · obtain ⟨v, hv, hve⟩ := Set.nonempty_of_ncard_ne_zero
      (by rw [ncard_vertices_on_edge he]; decide : {v | v ∈ vertices ∧ v ∈ e}.ncard ≠ 0)
    exact ⟨v, hv, he, hf, hve, hef⟩

/-! ## The selected points span `𝔸³` -/

/-- **Definition 1.3** (1): the selected points span the affine space. -/
@[montpellier "70, 117–118"]
theorem affineSpan_vertices : affineSpan (ZMod 5) vertices = ⊤ := by
  have h0 : (0 : V5) ∈ vertices := mem_vertices.2 ⟨0, rfl⟩
  have hd : ∀ j, vtx j ∈ vectorSpan (ZMod 5) vertices := fun j => by
    simpa using vsub_mem_vectorSpan (ZMod 5) (mem_vertices.2 ⟨j, rfl⟩) h0
  refine eq_top_iff.2 fun p _ => ?_
  have hp : p = (p.1 • vtx 6 + p.2.1 • vtx 2 + p.2.2 • vtx 1 : V5) +ᵥ (0 : V5) := by
    ext <;> simp [vtx]
  rw [hp]
  refine AffineSubspace.vadd_mem_of_mem_direction ?_ (mem_affineSpan _ h0)
  rw [direction_affineSpan]
  exact add_mem (add_mem (Submodule.smul_mem _ _ (hd 6)) (Submodule.smul_mem _ _ (hd 2)))
    (Submodule.smul_mem _ _ (hd 1))

/-! ## Vertex residues -/

theorem cert_res_inj : ∀ x, Function.Injective (fun a : Fin 2 × ZMod 3 => rL x a.1 a.2) ∧
    Function.Injective (fun a : Fin 2 × ZMod 3 => rP x a.1 a.2) := by decide +kernel

theorem cert_res_lines : ∀ x j, vtx x ∈ lineSet j ↔ ∃ a b, rL x a b = j := by decide +kernel

theorem cert_res_planes : ∀ x k, vtx x ∈ planeSet k ↔ ∃ a b, rP x a b = k := by decide +kernel

theorem cert_res_inc :
    ∀ x a i b j, LineIn (rL x a i) (rP x b j) ↔ a = b ∧ (j = i ∨ j = i + 1) := by
  decide +kernel

/-- **Theorem C**, **Proposition 12.3**: at every selected point, the selected lines and planes
through it, with inclusion, form two disjoint six-cycles: they are indexed by `Fin 2 × ℤ/3` so
that the line `(a, i)` lies in the plane `(b, j)` exactly when `a = b` and `j ∈ {i, i + 1}`. -/
@[montpellier "70, 117–118"]
theorem residue_two_hexagons {v : V5} (hv : v ∈ vertices) :
    ∃ (ℓ π : Fin 2 × ZMod 3 → Set V5), Function.Injective ℓ ∧ Function.Injective π ∧
      (∀ e, e ∈ edges ∧ v ∈ e ↔ e ∈ range ℓ) ∧ (∀ f, f ∈ faces ∧ v ∈ f ↔ f ∈ range π) ∧
      ∀ a b, ℓ a ⊆ π b ↔ a.1 = b.1 ∧ (b.2 = a.2 ∨ b.2 = a.2 + 1) := by
  obtain ⟨x, rfl⟩ := mem_vertices.1 hv
  refine ⟨fun a => lineSet (rL x a.1 a.2), fun a => planeSet (rP x a.1 a.2),
    lineSet_injective.comp (cert_res_inj x).1, planeSet_injective.comp (cert_res_inj x).2,
    fun e => ?_, fun f => ?_, fun a b => ?_⟩
  · refine ⟨fun ⟨he, hxe⟩ => ?_, ?_⟩
    · obtain ⟨j, rfl⟩ := mem_edges.1 he
      obtain ⟨a, b, rfl⟩ := (cert_res_lines x j).1 hxe
      exact ⟨(a, b), rfl⟩
    · rintro ⟨a, rfl⟩; exact ⟨mem_edges.2 ⟨_, rfl⟩, (cert_res_lines x _).2 ⟨a.1, a.2, rfl⟩⟩
  · refine ⟨fun ⟨hf, hxf⟩ => ?_, ?_⟩
    · obtain ⟨k, rfl⟩ := mem_faces.1 hf
      obtain ⟨a, b, rfl⟩ := (cert_res_planes x k).1 hxf
      exact ⟨(a, b), rfl⟩
    · rintro ⟨a, rfl⟩; exact ⟨mem_faces.2 ⟨_, rfl⟩, (cert_res_planes x _).2 ⟨a.1, a.2, rfl⟩⟩
  · exact lineSet_subset_planeSet.trans (cert_res_inc x _ _ _ _)

end Grothendieck.Alderliefste2612_00011
