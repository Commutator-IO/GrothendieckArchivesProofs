/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.Geometry.Folder70
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.Data.Sym.Sym2
import Grothendieck.Attr

/-!
# Folder 70, pages 75–76 and 85–87: the group of the icosahedron, its edges, and page 76

A complement to `Folder70.lean`, on the icosahedron over a commutative ring `R` with
`α² + α − 1 = 0`, given by the reflections `σ₀, σ₁, σ₂` of page 74 and the twelve vertices of
page 75 (`vert`, in the order `s₀, s₁, s₂, s₃, s'₃, s''₃, ι s₀, …, ι s''₃`).

## What the pages say (read on the transcription `transcripts/70/batch-04`, `batch-05`)

Page 75 normalises `q₀` by `q₀(e) = 1` on an edge vector `e = s₁ − s₀` and computes
`q₀(f) = α + 2` on a « coarête » vector `f = s₃ − s₂`. Page 76 lists the remarkable vectors
of the icosahedron centred at `c`: the thirty edge vectors `Δ`, the thirty coedge vectors `Δ'`,
the twenty (tripled) barycentres of the faces `Φ` and of the « cofaces » `Φ'`, and writes
`Δ' = α'Δ, Δ = αΔ'` and `Φ' = λΦ, Φ = λ'Φ'` with `λ = 2α − 1`. Page 85 writes the group
`G = ⟨σ₀, σ₁, σ₂⟩` as `Aut` of the pinned combinatorial icosahedron and asks whether the
transforms of `s₀`, `Dr(s₀, s₁)` and `Pl(s₀, s₁, s₂)` form an icosahedron; page 87 « admits »
that `G` has order `120` (proved in `Folder70.lean`, `card_icoPermGroup`, `card_icoGroup`).

## Main results

* `q0_coedge` (page 75): the thirty coedges, listed in `coedge`, have `q₀ = α + 2`.
* `edgeVecs_eq_smul`, `coedgeVecs_eq_smul` (page 76): `Δ = αΔ'` and `Δ' = α'Δ`, as sets of
  vectors of `R³`, where `Δ` (resp. `Δ'`) is the set of the vectors `±(s_j − s_i)` over the
  edges (resp. coedges) `{i, j}`.
* `cofaceBarys_eq_smul`, `faceBarys_eq_smul` (page 76): `Φ' = (2α − 1)Φ` and
  `Φ = (2α' − 1)Φ'`, where `Φ` (resp. `Φ'`) is the set of the centred doubled barycentres
  `2(s_i + s_j + s_k) − 3·2c` of the faces (resp. cofaces); `2c = ι s₀`, so nothing is divided
  by `2`, and both statements hold over every ring with `α² + α − 1 = 0`.
* The edition's complement, not on the pages: `edge_orbit_perm` and `edge_orbit` (the thirty
  listed pairs `edge` are exactly the orbit of the edge `{s₀, s₁}` under the group of vertex
  permutations, and under the group `G` of `R³`); `icoPermGroupEquiv` and `icoGroupEquiv`
  (explicit group isomorphisms of these groups with `𝔄₅ × ℤ/2`, the Coxeter group `H₃`, the
  second over every nonzero commutative ring with `α² + α − 1 = 0`).

## Implementation notes

The coedges and cofaces are those of `transcripts/70/70.modern.tex` (§ VII, pages 75–76): the
pairs of vertices at distance `2` on the icosahedron, and the triangles of such pairs. The
relations of page 76 are checked coordinate by coordinate from explicit tables saying which edge
(coedge, face, coface) goes with which, by `linear_combination` against `α² + α − 1 = 0`.

The isomorphism with `𝔄₅ × ℤ/2` sends `σₖ` to `(πₖ, −1)`, where `πₖ` is the double transposition
by which `σₖ` permutes the five triples of mutually orthogonal pairs of opposite edges. That
this extends to a homomorphism is checked by the kernel on the table of the 120 elements of
`Folder70.lean` (`psiGen_mul_tgt`), injectivity on its kernel (`tgt_eq_one`), and bijectivity
follows from the orders `120 = 60 · 2`. The group of `R³` is identified with the group of
vertex permutations through the free group, as in `card_icoGroup`.

## Not formalised

The proposition « une représentation régulière est fidèle » of page 109: the notions of
acceptable and regular realisation of the combinatorial icosahedron are not formalised. The
other relations of page 76 (`Ψ = μΦ`, `Σ = ρS`), whose legends are uncertain.

## References

* A. Grothendieck, folder 70, pp. 74–76, 85–88 (finding `70-icosahedron-integral-faithful`);
  modernised reading `transcripts/70/70.modern.tex`, § VII
-/

@[expose] public section

namespace Grothendieck.Folder70

open Equiv Pointwise

/-! ## The relations of page 76 -/

section Relations

variable {R : Type*} [CommRing R] {α : R}

/-- The thirty coedges: the pairs of vertices at distance `2` on the icosahedron, at
`q₀`-distance `α + 2` (page 75). -/
def coedge : Fin 30 → Fin 12 × Fin 12 :=
  ![(0, 5), (0, 7), (0, 8), (0, 9), (0, 10), (1, 4), (1, 6), (1, 8), (1, 9), (1, 11), (2, 3),
    (2, 6), (2, 7), (2, 10), (2, 11), (3, 4), (3, 5), (3, 6), (3, 7), (4, 5), (4, 6), (4, 8),
    (5, 7), (5, 8), (6, 11), (7, 10), (8, 9), (9, 10), (9, 11), (10, 11)]

/-- The twenty cofaces: the triangles of coedges. -/
def coface : Fin 20 → Fin 12 × Fin 12 × Fin 12 :=
  ![(0, 5, 7), (0, 5, 8), (0, 7, 10), (0, 8, 9), (0, 9, 10), (1, 4, 6), (1, 4, 8), (1, 6, 11),
    (1, 8, 9), (1, 9, 11), (2, 3, 6), (2, 3, 7), (2, 6, 11), (2, 7, 10), (2, 10, 11), (3, 4, 5),
    (3, 4, 6), (3, 5, 7), (4, 5, 8), (9, 10, 11)]

/-- The coedges have `q₀ = α + 2` (page 75, `q(f) = α + 2` for a coedge vector `f`). -/
@[montpellier "70, 75"]
theorem q0_coedge (h : α ^ 2 + α - 1 = 0) (e : Fin 30) :
    q0 α (vert α (coedge e).2 - vert α (coedge e).1) = α + 2 := by
  fin_cases e <;> simp only [q0, vert, iota, coedge, Fin.reduceFinMk, Fin.isValue,
    Matrix.cons_val, Prod.fst_sub, Prod.snd_sub] <;>
    first
      | ring1
      | linear_combination h
      | linear_combination (-1 - α) * h
      | linear_combination (-2 - α) * h

variable (α) in
/-- The vector `s_j − s_i` of a pair `(i, j)`, or its opposite `s_i − s_j` if `b`. -/
def dvec (p : Fin 12 × Fin 12) (b : Bool) : R × R × R :=
  if b then vert α p.1 - vert α p.2 else vert α p.2 - vert α p.1

variable (α) in
/-- `Δ`: the thirty edge vectors of page 76 (both orientations of each edge, opposite edges
giving the same two vectors). -/
def edgeVecs : Set (R × R × R) := {v | ∃ e b, dvec α (edge e) b = v}

variable (α) in
/-- `Δ'`: the thirty coedge vectors of page 76. -/
def coedgeVecs : Set (R × R × R) := {v | ∃ e b, dvec α (coedge e) b = v}

variable (α) in
/-- Twice the barycentre of a triangle, centred at `c`: `2(s_i + s_j + s_k) − 3u`, where
`u = 2c = ι s₀` (page 75). -/
def bary (t : Fin 12 × Fin 12 × Fin 12) : R × R × R :=
  (2 : R) • (vert α t.1 + vert α t.2.1 + vert α t.2.2) - (3 : R) • vert α 6

variable (α) in
/-- `Φ`: the twenty centred barycentres of the faces (page 76), doubled. -/
def faceBarys : Set (R × R × R) := Set.range fun f => bary α (face f)

variable (α) in
/-- `Φ'`: the twenty centred barycentres of the cofaces (page 76), doubled. -/
def cofaceBarys : Set (R × R × R) := Set.range fun f => bary α (coface f)

/-- Which coedge, with which orientation, an edge is `α` times. -/
def edgeToCo : Fin 30 → Fin 30 × Bool :=
  ![(19, false), (16, false), (13, false), (8, false), (7, false), (15, false), (14, false),
    (3, false), (2, false), (9, false), (4, false), (1, false), (1, false), (0, false),
    (5, false), (2, false), (0, false), (10, false), (7, false), (5, false), (10, false),
    (19, true), (16, true), (13, true), (8, true), (15, true), (14, true), (3, true), (9, true),
    (4, true)]

/-- Which edge, with which orientation, a coedge is `α'` times. -/
def coToEdge : Fin 30 → Fin 30 × Bool :=
  ![(13, true), (11, true), (8, true), (7, true), (10, true), (14, true), (11, true), (4, true),
    (3, true), (9, true), (17, true), (8, true), (4, true), (2, true), (6, true), (5, true),
    (1, true), (7, true), (3, true), (0, true), (10, true), (2, true), (9, true), (6, true),
    (13, false), (14, false), (17, false), (5, false), (1, false), (0, false)]

/-- Which face a coface is `2α − 1` times (a permutation of the twenty indices). -/
def cofToFace : Fin 20 → Fin 20 :=
  ![8, 6, 11, 13, 5, 9, 3, 10, 15, 2, 7, 4, 12, 14, 1, 0, 19, 18, 17, 16]

/-- Which coface a face is `2α' − 1` times (a permutation of the twenty indices). -/
def faceToCof : Fin 20 → Fin 20 :=
  ![19, 18, 17, 13, 8, 16, 12, 3, 7, 2, 0, 5, 1, 10, 6, 11, 15, 14, 9, 4]

theorem dvec_edge (h : α ^ 2 + α - 1 = 0) (e : Fin 30) :
    dvec α (edge e) false = α • dvec α (coedge (edgeToCo e).1) (edgeToCo e).2 := by
  fin_cases e <;> simp only [dvec, edge, coedge, edgeToCo, vert, iota, Fin.reduceFinMk,
    Fin.isValue, Matrix.cons_val, Bool.false_eq_true, ↓reduceIte, Prod.ext_iff, Prod.fst_sub,
    Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> refine ⟨?_, ?_, ?_⟩ <;>
    first | ring1 | linear_combination h | linear_combination (-1 : R) * h

theorem dvec_coedge (h : α ^ 2 + α - 1 = 0) (e : Fin 30) :
    dvec α (coedge e) false = (-1 - α) • dvec α (edge (coToEdge e).1) (coToEdge e).2 := by
  fin_cases e <;> simp only [dvec, edge, coedge, coToEdge, vert, iota, Fin.reduceFinMk,
    Fin.isValue, Matrix.cons_val, Bool.false_eq_true, ↓reduceIte, Prod.ext_iff, Prod.fst_sub,
    Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> refine ⟨?_, ?_, ?_⟩ <;>
    first | ring1 | linear_combination h | linear_combination (-1 : R) * h

theorem bary_coface (h : α ^ 2 + α - 1 = 0) (f : Fin 20) :
    bary α (coface f) = (2 * α - 1) • bary α (face (cofToFace f)) := by
  fin_cases f <;> simp only [bary, face, coface, cofToFace, vert, iota, Fin.reduceFinMk,
    Fin.isValue, Matrix.cons_val, Prod.ext_iff, Prod.fst_sub, Prod.snd_sub, Prod.fst_add,
    Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> refine ⟨?_, ?_, ?_⟩ <;>
    first
      | linear_combination (2 : R) * h
      | linear_combination (-2 : R) * h
      | linear_combination (6 : R) * h
      | linear_combination (-6 : R) * h

theorem bary_face (h : α ^ 2 + α - 1 = 0) (f : Fin 20) :
    bary α (face f) = (2 * (-1 - α) - 1) • bary α (coface (faceToCof f)) := by
  fin_cases f <;> simp only [bary, face, coface, faceToCof, vert, iota, Fin.reduceFinMk,
    Fin.isValue, Matrix.cons_val, Prod.ext_iff, Prod.fst_sub, Prod.snd_sub, Prod.fst_add,
    Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> refine ⟨?_, ?_, ?_⟩ <;>
    first
      | linear_combination (2 : R) * h
      | linear_combination (-2 : R) * h
      | linear_combination (6 : R) * h
      | linear_combination (-6 : R) * h

theorem dvec_not (p : Fin 12 × Fin 12) (b : Bool) : dvec α p (!b) = -dvec α p b := by
  cases b <;> simp [dvec]

theorem cofToFace_surjective : Function.Surjective cofToFace := by
  unfold Function.Surjective; decide

theorem faceToCof_surjective : Function.Surjective faceToCof := by
  unfold Function.Surjective; decide

/-- If every `v ∈ A` is `c • w` for a `w ∈ B`, and every `w ∈ B` is `c' • v` for a `v ∈ A`,
with `c c' = −1` and `A` stable by `−`, then `A = c • B`. -/
theorem eq_smul_of {A B : Set (R × R × R)} {c c' : R} (hcc : c * c' = -1)
    (hA : ∀ v ∈ A, -v ∈ A) (hAB : ∀ v ∈ A, ∃ w ∈ B, c • w = v)
    (hBA : ∀ w ∈ B, ∃ v ∈ A, c' • v = w) : A = c • B := by
  ext v
  refine ⟨fun hv => Set.mem_smul_set.2 (hAB v hv), fun hv => ?_⟩
  obtain ⟨w, hw, rfl⟩ := Set.mem_smul_set.1 hv
  obtain ⟨u, hu, rfl⟩ := hBA w hw
  rw [smul_smul, hcc, neg_one_smul]
  exact hA u hu

theorem edgeVecs_neg (v : R × R × R) (hv : v ∈ edgeVecs α) : -v ∈ edgeVecs α := by
  obtain ⟨e, b, rfl⟩ := hv
  exact ⟨e, !b, dvec_not _ _⟩

theorem coedgeVecs_neg (v : R × R × R) (hv : v ∈ coedgeVecs α) : -v ∈ coedgeVecs α := by
  obtain ⟨e, b, rfl⟩ := hv
  exact ⟨e, !b, dvec_not _ _⟩

theorem edge_mem (h : α ^ 2 + α - 1 = 0) (v : R × R × R) (hv : v ∈ edgeVecs α) :
    ∃ w ∈ coedgeVecs α, α • w = v := by
  obtain ⟨e, b, rfl⟩ := hv
  cases b
  · exact ⟨_, ⟨(edgeToCo e).1, (edgeToCo e).2, rfl⟩, (dvec_edge h e).symm⟩
  · refine ⟨_, ⟨(edgeToCo e).1, !(edgeToCo e).2, rfl⟩, ?_⟩
    rw [dvec_not, smul_neg, ← dvec_edge h, ← dvec_not, Bool.not_false]

theorem coedge_mem (h : α ^ 2 + α - 1 = 0) (v : R × R × R) (hv : v ∈ coedgeVecs α) :
    ∃ w ∈ edgeVecs α, (-1 - α) • w = v := by
  obtain ⟨e, b, rfl⟩ := hv
  cases b
  · exact ⟨_, ⟨(coToEdge e).1, (coToEdge e).2, rfl⟩, (dvec_coedge h e).symm⟩
  · refine ⟨_, ⟨(coToEdge e).1, !(coToEdge e).2, rfl⟩, ?_⟩
    rw [dvec_not, smul_neg, ← dvec_coedge h, ← dvec_not, Bool.not_false]

/-- **`Δ = αΔ'`** (page 76): the edge vectors are `α` times the coedge vectors. -/
@[montpellier "70, 76"]
theorem edgeVecs_eq_smul (h : α ^ 2 + α - 1 = 0) : edgeVecs α = α • coedgeVecs α :=
  eq_smul_of (c' := -1 - α) (by linear_combination (-1 : R) * h) edgeVecs_neg (edge_mem h)
    (coedge_mem h)

/-- **`Δ' = α'Δ`** (page 76), `α' = −1 − α`. -/
@[montpellier "70, 76"]
theorem coedgeVecs_eq_smul (h : α ^ 2 + α - 1 = 0) : coedgeVecs α = (-1 - α) • edgeVecs α :=
  eq_smul_of (c' := α) (by linear_combination (-1 : R) * h) coedgeVecs_neg (coedge_mem h)
    (edge_mem h)

/-- **`Φ' = λΦ`, `λ = 2α − 1`** (page 76): the centred barycentres of the cofaces are
`2α − 1` times those of the faces. -/
@[montpellier "70, 76"]
theorem cofaceBarys_eq_smul (h : α ^ 2 + α - 1 = 0) :
    cofaceBarys α = (2 * α - 1) • faceBarys α := by
  ext v
  refine ⟨?_, fun hv => ?_⟩
  · rintro ⟨f, rfl⟩
    exact Set.mem_smul_set.2 ⟨_, ⟨cofToFace f, rfl⟩, (bary_coface h f).symm⟩
  · obtain ⟨w, ⟨g, rfl⟩, rfl⟩ := Set.mem_smul_set.1 hv
    obtain ⟨f, rfl⟩ := cofToFace_surjective g
    exact ⟨f, bary_coface h f⟩

/-- **`Φ = λ'Φ'`, `λ' = 2α' − 1`** (page 76). -/
@[montpellier "70, 76"]
theorem faceBarys_eq_smul (h : α ^ 2 + α - 1 = 0) :
    faceBarys α = (2 * (-1 - α) - 1) • cofaceBarys α := by
  ext v
  refine ⟨?_, fun hv => ?_⟩
  · rintro ⟨f, rfl⟩
    exact Set.mem_smul_set.2 ⟨_, ⟨faceToCof f, rfl⟩, (bary_face h f).symm⟩
  · obtain ⟨w, ⟨g, rfl⟩, rfl⟩ := Set.mem_smul_set.1 hv
    obtain ⟨f, rfl⟩ := faceToCof_surjective g
    exact ⟨f, bary_face h f⟩

end Relations

/-! ## The edges are the orbit of `{s₀, s₁}` -/

section Orbit

theorem elt120_zero : elt120 0 = 1 := rfl

theorem elt120_mem (i : Fin 120) : elt120 i ∈ icoPermGroup :=
  Subgroup.list_prod_mem _ fun g hg => by
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hg; exact Subgroup.subset_closure ⟨k, rfl⟩

theorem exists_elt120 {g : Perm (Fin 12)} (hg : g ∈ icoPermGroup) : ∃ i, elt120 i = g := by
  induction hg using Subgroup.closure_induction_left with
  | one => exact ⟨0, rfl⟩
  | mul_left x hx y _ ih =>
    obtain ⟨⟨k, rfl⟩, ⟨i, rfl⟩⟩ := And.intro hx ih
    exact ⟨next120 k i, (gen_mul_elt120 k i).symm⟩
  | inv_mul_cancel x hx y _ ih =>
    obtain ⟨⟨k, rfl⟩, ⟨i, rfl⟩⟩ := And.intro hx ih
    exact ⟨next120 k i, by rw [genPerm_inv, gen_mul_elt120]⟩

/-- The edge onto which the element `elt120 i` sends `{s₀, s₁}`. -/
def edgeOf : Fin 120 → Fin 30 :=
  ![0, 0, 1, 0, 1, 0, 5, 2, 1, 5, 2, 1, 6, 3, 5, 2, 6, 3, 5, 2, 9, 7, 4, 6, 3, 9, 7, 4, 6, 3, 10,
    14, 8, 4, 9, 7, 10, 14, 8, 4, 9, 7, 13, 17, 11, 8, 10, 14, 13, 17, 11, 8, 10, 14, 16, 20, 11,
    12, 13, 17, 16, 20, 11, 12, 13, 17, 19, 29, 12, 15, 16, 20, 19, 29, 12, 15, 16, 20, 28, 27,
    15, 18, 19, 29, 28, 27, 15, 18, 19, 29, 26, 24, 18, 27, 28, 26, 24, 18, 27, 28, 23, 25, 24,
    26, 23, 25, 24, 26, 22, 23, 25, 22, 23, 25, 21, 22, 21, 22, 21, 21]

/-- An element `elt120 (edgeWord e)` sending `{s₀, s₁}` onto the edge `e`. -/
def edgeWord : Fin 30 → Fin 120 :=
  ![0, 2, 7, 13, 22, 6, 12, 21, 32, 20, 30, 44, 57, 42, 31, 69, 54, 43, 81, 66, 55, 114, 108,
    100, 91, 101, 90, 79, 78, 67]

theorem edgeOf_spec (i : Fin 120) :
    s(elt120 i 0, elt120 i 1) = s((edge (edgeOf i)).1, (edge (edgeOf i)).2) := by
  have H : ∀ i : Fin 120,
      (elt120 i 0 = (edge (edgeOf i)).1 ∧ elt120 i 1 = (edge (edgeOf i)).2) ∨
      (elt120 i 0 = (edge (edgeOf i)).2 ∧ elt120 i 1 = (edge (edgeOf i)).1) := by
    decide +kernel
  exact Sym2.eq_iff.2 (H i)

theorem edgeWord_spec (e : Fin 30) :
    s(elt120 (edgeWord e) 0, elt120 (edgeWord e) 1) = s((edge e).1, (edge e).2) := by
  have H : ∀ e : Fin 30,
      (elt120 (edgeWord e) 0 = (edge e).1 ∧ elt120 (edgeWord e) 1 = (edge e).2) ∨
      (elt120 (edgeWord e) 0 = (edge e).2 ∧ elt120 (edgeWord e) 1 = (edge e).1) := by
    decide +kernel
  exact Sym2.eq_iff.2 (H e)

/-- **The edges are the orbit of `{s₀, s₁}`** (the edition's complement): the thirty pairs
`edge` are exactly the images of the pair `{0, 1}` under the group of vertex permutations
generated by `σ₀, σ₁, σ₂`. -/
theorem edge_orbit_perm :
    (fun g : Perm (Fin 12) => s(g 0, g 1)) '' (icoPermGroup : Set (Perm (Fin 12))) =
      Set.range fun e => s((edge e).1, (edge e).2) := by
  ext x
  constructor
  · rintro ⟨g, hg, rfl⟩
    obtain ⟨i, rfl⟩ := exists_elt120 hg
    exact ⟨edgeOf i, (edgeOf_spec i).symm⟩
  · rintro ⟨e, rfl⟩
    exact ⟨_, elt120_mem (edgeWord e), edgeWord_spec e⟩

variable {R : Type*} [CommRing R] {α : R}

theorem sigPerm_inv (k : Fin 3) : (sigPerm α k)⁻¹ = sigPerm α k := rfl

theorem exists_vert_of_mem (h : α ^ 2 + α - 1 = 0) {g : Perm (R × R × R)}
    (hg : g ∈ Subgroup.closure (Set.range (sigPerm α))) :
    ∃ i : Fin 120, ∀ j, g (vert α j) = vert α (elt120 i j) := by
  induction hg using Subgroup.closure_induction_left with
  | one => exact ⟨0, fun j => rfl⟩
  | mul_left x hx y _ ih =>
    obtain ⟨⟨k, rfl⟩, ⟨i, hi⟩⟩ := And.intro hx ih
    refine ⟨next120 k i, fun j => ?_⟩
    rw [← gen_mul_elt120, Perm.mul_apply, Perm.mul_apply, hi]
    exact sigmaOf_vert h k _
  | inv_mul_cancel x hx y _ ih =>
    obtain ⟨⟨k, rfl⟩, ⟨i, hi⟩⟩ := And.intro hx ih
    refine ⟨next120 k i, fun j => ?_⟩
    rw [sigPerm_inv, ← gen_mul_elt120, Perm.mul_apply, Perm.mul_apply, hi]
    exact sigmaOf_vert h k _

theorem word_vert (h : α ^ 2 + α - 1 = 0) (w : List (Fin 3)) (j : Fin 12) :
    (w.map (sigPerm α)).prod (vert α j) = vert α ((w.map genPerm).prod j) := by
  induction w with
  | nil => rfl
  | cons k w ih =>
    simp only [List.map_cons, List.prod_cons, Perm.mul_apply, ih]
    exact sigmaOf_vert h k _

theorem word_mem (w : List (Fin 3)) :
    (w.map (sigPerm α)).prod ∈ Subgroup.closure (Set.range (sigPerm α)) :=
  Subgroup.list_prod_mem _ fun g hg => by
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hg; exact Subgroup.subset_closure ⟨k, rfl⟩

/-- **The edges are the orbit of the edge `{s₀, s₁}` under `G`** (the edition's complement;
page 85 asks whether the transforms of `s₀`, `Dr(s₀, s₁)`, `Pl(s₀, s₁, s₂)` form an
icosahedron): over any commutative ring with `α² + α − 1 = 0`, the images of the pair
`{s₀, s₁}` under the group of permutations of `R³` generated by `σ₀, σ₁, σ₂` are exactly the
thirty pairs `{vert (edge e).1, vert (edge e).2}`. -/
theorem edge_orbit (h : α ^ 2 + α - 1 = 0) :
    (fun g : Perm (R × R × R) => s(g (vert α 0), g (vert α 1))) ''
        (Subgroup.closure (Set.range (sigPerm α)) : Set (Perm (R × R × R))) =
      Set.range fun e => s(vert α (edge e).1, vert α (edge e).2) := by
  ext x
  constructor
  · rintro ⟨g, hg, rfl⟩
    obtain ⟨i, hi⟩ := exists_vert_of_mem h hg
    refine ⟨edgeOf i, ?_⟩
    dsimp only
    rw [hi, hi, ← Sym2.map_mk (vert α), ← Sym2.map_mk (vert α), edgeOf_spec]
  · rintro ⟨e, rfl⟩
    refine ⟨_, word_mem (word120 (edgeWord e)), ?_⟩
    simp only [word_vert h]
    rw [← Sym2.map_mk (vert α), ← Sym2.map_mk (vert α), ← edgeWord_spec]
    rfl

end Orbit

/-! ## The group is `𝔄₅ × ℤ/2` -/

section Structure

/-- The images of `σ₀, σ₁, σ₂` in `𝔖₅ × ℤ/2`: the double transpositions by which they permute
the five triples of mutually orthogonal pairs of opposite edges, and the generator of `ℤ/2`. -/
def psiGen : Fin 3 → Perm (Fin 5) × Multiplicative (ZMod 2) :=
  ![(swap 1 4 * swap 2 3, .ofAdd 1), (swap 0 1 * swap 2 3, .ofAdd 1),
    (swap 1 2 * swap 3 4, .ofAdd 1)]

/-- The image of the element `elt120 i` (irreducible, so that the elaborator never unfolds the
table `word120`; the kernel checks below do). -/
@[irreducible] def tgt (i : Fin 120) : Perm (Fin 5) × Multiplicative (ZMod 2) :=
  ((word120 i).map psiGen).prod

theorem psiGen_mul_tgt : ∀ k i, psiGen k * tgt i = tgt (next120 k i) := by
  decide +kernel

theorem tgt_eq_one : ∀ i, tgt i = 1 → i = 0 := by
  decide +kernel

theorem tgt_zero : tgt 0 = 1 := by
  decide +kernel

theorem psiGen_mem (k : Fin 3) : (psiGen k).1 ∈ alternatingGroup (Fin 5) := by
  fin_cases k <;> simp [psiGen, Perm.mem_alternatingGroup, Perm.sign_swap']

theorem list_prod_mem (w : List (Fin 3)) : (w.map psiGen).prod.1 ∈ alternatingGroup (Fin 5) := by
  induction w with
  | nil => exact one_mem _
  | cons k w ih =>
    rw [List.map_cons, List.prod_cons, Prod.fst_mul]
    exact mul_mem (psiGen_mem k) ih

theorem tgt_mem (i : Fin 120) : (tgt i).1 ∈ alternatingGroup (Fin 5) := by
  unfold tgt; exact list_prod_mem _

open Classical in
/-- The index in the table `elt120` of an element of the group. -/
noncomputable def idx (g : Perm (Fin 12)) : Fin 120 :=
  if hg : ∃ i, elt120 i = g then hg.choose else 0

theorem elt120_idx {g : Perm (Fin 12)} (hg : g ∈ icoPermGroup) : elt120 (idx g) = g := by
  unfold idx
  split_ifs with H
  · exact H.choose_spec
  · exact absurd (exists_elt120 hg) H

theorem idx_elt120 (i : Fin 120) : idx (elt120 i) = i :=
  elt120_injective (elt120_idx (elt120_mem i))

/-- The map to `𝔖₅ × ℤ/2`, read on the table. -/
noncomputable def toProd (g : Perm (Fin 12)) : Perm (Fin 5) × Multiplicative (ZMod 2) :=
  tgt (idx g)

theorem toProd_one : toProd 1 = 1 := by
  rw [toProd, ← elt120_zero, idx_elt120, tgt_zero]

theorem toProd_gen_mul (k : Fin 3) {g : Perm (Fin 12)} (hg : g ∈ icoPermGroup) :
    toProd (genPerm k * g) = psiGen k * toProd g := by
  obtain ⟨i, rfl⟩ := exists_elt120 hg
  rw [toProd, toProd, gen_mul_elt120, idx_elt120, idx_elt120, psiGen_mul_tgt]

theorem toProd_mul {x y : Perm (Fin 12)} (hx : x ∈ icoPermGroup) (hy : y ∈ icoPermGroup) :
    toProd (x * y) = toProd x * toProd y := by
  induction hx using Subgroup.closure_induction_left with
  | one => rw [one_mul, toProd_one, one_mul]
  | mul_left x hx z hz ih =>
    obtain ⟨k, rfl⟩ := hx
    rw [mul_assoc, toProd_gen_mul k (mul_mem hz hy), ih, toProd_gen_mul k hz, mul_assoc]
  | inv_mul_cancel x hx z hz ih =>
    obtain ⟨k, rfl⟩ := hx
    rw [genPerm_inv, mul_assoc, toProd_gen_mul k (mul_mem hz hy), ih, toProd_gen_mul k hz,
      mul_assoc]

theorem toProd_mem (g : Perm (Fin 12)) : (toProd g).1 ∈ alternatingGroup (Fin 5) := by
  rw [toProd]; exact tgt_mem _

theorem toProd_coe_one : toProd ((1 : icoPermGroup) : Perm (Fin 12)) = 1 := by
  rw [OneMemClass.coe_one]; exact toProd_one

theorem toProd_coe_mul (x y : icoPermGroup) :
    toProd ((x * y : icoPermGroup) : Perm (Fin 12)) = toProd x.val * toProd y.val := by
  rw [Subgroup.coe_mul]; exact toProd_mul x.prop y.prop

/-- The homomorphism from the group of vertex permutations to `𝔖₅ × ℤ/2`. -/
noncomputable def toProdHom : icoPermGroup →* Perm (Fin 5) × Multiplicative (ZMod 2) where
  toFun g := toProd g.val
  map_one' := toProd_coe_one
  map_mul' := toProd_coe_mul

theorem toProdHom_apply (g : icoPermGroup) : toProdHom g = toProd g.val := rfl

theorem toProdHom_injective : Function.Injective toProdHom := by
  refine (injective_iff_map_eq_one _).2 fun g hg => ?_
  rw [toProdHom_apply, toProd] at hg
  have h0 := tgt_eq_one _ hg
  have hg1 : g.val = 1 := by rw [← elt120_idx g.prop, h0, elt120_zero]
  exact Subtype.ext hg1

/-- The homomorphism from the group of vertex permutations to `𝔄₅ × ℤ/2`. -/
noncomputable def toA5Z2 : icoPermGroup →* alternatingGroup (Fin 5) × Multiplicative (ZMod 2) :=
  (((MonoidHom.fst _ _).comp toProdHom).codRestrict (alternatingGroup (Fin 5)) fun g =>
    toProd_mem g.val).prod ((MonoidHom.snd _ _).comp toProdHom)

theorem toA5Z2_injective : Function.Injective toA5Z2 := by
  intro x y hxy
  apply toProdHom_injective
  have h1 : (toProdHom x).1 = (toProdHom y).1 := congrArg (fun p => (p.1 : Perm (Fin 5))) hxy
  have h2 : (toProdHom x).2 = (toProdHom y).2 :=
    congrArg (fun p : alternatingGroup (Fin 5) × Multiplicative (ZMod 2) => p.2) hxy
  exact Prod.ext h1 h2

theorem card_A5Z2 : Nat.card (alternatingGroup (Fin 5) × Multiplicative (ZMod 2)) = 120 := by
  rw [Nat.card_prod, nat_card_alternatingGroup,
    Nat.card_congr (Multiplicative.toAdd : Multiplicative (ZMod 2) ≃ ZMod 2), Nat.card_zmod,
    Nat.card_eq_fintype_card, Fintype.card_fin]
  rfl

/-- **The group of the icosahedron is `𝔄₅ × ℤ/2`** (the edition's complement; the Coxeter group
`H₃`, `Aut` of the pinned combinatorial icosahedron of page 85): an explicit isomorphism from
the group of vertex permutations generated by `σ₀, σ₁, σ₂`. -/
noncomputable def icoPermGroupEquiv :
    icoPermGroup ≃* alternatingGroup (Fin 5) × Multiplicative (ZMod 2) :=
  MulEquiv.ofBijective toA5Z2
    (toA5Z2_injective.bijective_of_nat_card_le (by rw [card_icoPermGroup, card_A5Z2]))

theorem toProd_genPerm (k : Fin 3) : toProd (genPerm k) = psiGen k := by
  rw [← mul_one (genPerm k), toProd_gen_mul k (one_mem _), toProd_one, mul_one]

/-- The isomorphism sends `σₖ` to `(πₖ, 1)`, `πₖ` the double transposition `psiGen k`. -/
theorem icoPermGroupEquiv_genPerm (k : Fin 3) :
    ((icoPermGroupEquiv ⟨genPerm k, Subgroup.subset_closure ⟨k, rfl⟩⟩).1 : Perm (Fin 5)) =
        (psiGen k).1 ∧
      (icoPermGroupEquiv ⟨genPerm k, Subgroup.subset_closure ⟨k, rfl⟩⟩).2 = (psiGen k).2 := by
  exact ⟨congrArg Prod.fst (toProd_genPerm k), congrArg Prod.snd (toProd_genPerm k)⟩

variable {R : Type*} [CommRing R] {α : R}

/-- The kernels of the free group onto `G` and onto the group of vertex permutations agree
(the argument of `card_icoGroup`). -/
theorem ker_lift_sigPerm [Nontrivial R] (h : α ^ 2 + α - 1 = 0) :
    (FreeGroup.lift (sigPerm α)).ker = (FreeGroup.lift genPerm).ker := by
  set f₁ := FreeGroup.lift (sigPerm α)
  set f₂ := FreeGroup.lift genPerm
  have key (x : FreeGroup (Fin 3)) :
      (∀ i, f₁ x (vert α i) = vert α (f₂ x i)) ∧ IsAff (f₁ x) := by
    induction x with
    | one => exact ⟨fun i => rfl, fun p => by simp⟩
    | of k => exact ⟨fun i => by simp [f₁, f₂, sigPerm, genPerm, sigmaOf_vert h],
        by simpa [f₁, sigPerm] using isAff_sigmaOf k⟩
    | inv_of k ih => simpa [f₁, f₂, sigPerm, genPerm, Equiv.Perm.inv_def] using ih
    | mul x y hx hy => exact ⟨fun i => by simp [hx.1, hy.1], by
      rw [map_mul, Equiv.Perm.coe_mul]; exact isAff_comp hx.2 hy.2⟩
  ext x
  simp only [MonoidHom.mem_ker]
  constructor
  · refine fun h1 => Equiv.ext fun i => vert_injective_any h ?_
    rw [← (key x).1, h1]; rfl
  · refine fun h2 => Equiv.ext fun p => ?_
    have hv (i : Fin 12) : f₁ x (vert α i) = vert α i := by rw [(key x).1, h2]; rfl
    have h0 := hv 0; have h1 := hv 1; have h2 := hv 2; have h3 := hv 3
    simp only [vert, Matrix.cons_val] at h0 h1 h2 h3
    rw [(key x).2 p, show (0 : R × R × R) = (0, 0, 0) from rfl, h0, h1, h2, h3]
    simp

/-- The group `G` of `R³` is isomorphic to the group of vertex permutations, over every nonzero
commutative ring with `α² + α − 1 = 0`. -/
noncomputable def icoGroupEquivPerm [Nontrivial R] (h : α ^ 2 + α - 1 = 0) :
    Subgroup.closure (Set.range (sigPerm α)) ≃* icoPermGroup :=
  (MulEquiv.subgroupCongr FreeGroup.range_lift_eq_closure).symm.trans <|
    (QuotientGroup.quotientKerEquivRange _).symm.trans <|
      (QuotientGroup.quotientMulEquivOfEq (ker_lift_sigPerm h)).trans <|
        (QuotientGroup.quotientKerEquivRange _).trans
          (MulEquiv.subgroupCongr FreeGroup.range_lift_eq_closure)

/-- **The group of the icosahedron is `𝔄₅ × ℤ/2`** (the edition's complement): over every
nonzero commutative ring with `α² + α − 1 = 0`, characteristics `2` and `5` included, the group
of permutations of `R³` generated by `σ₀, σ₁, σ₂` is isomorphic to `𝔄₅ × ℤ/2`. -/
noncomputable def icoGroupEquiv [Nontrivial R] (h : α ^ 2 + α - 1 = 0) :
    Subgroup.closure (Set.range (sigPerm α)) ≃*
      alternatingGroup (Fin 5) × Multiplicative (ZMod 2) :=
  (icoGroupEquivPerm h).trans icoPermGroupEquiv

end Structure

end Grothendieck.Folder70
