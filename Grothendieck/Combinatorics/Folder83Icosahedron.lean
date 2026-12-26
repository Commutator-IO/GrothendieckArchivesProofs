/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
import Grothendieck.Attr

/-!
# Folder 83: the icosahedron in `M₂(𝔽₄)`, the bi-icosahedron and the nilpotent cone of `M₂(𝔽₅)`

Folder 83 of the Montpellier archive. Pages 2–15 (November 1982) find the icosahedron among the
`2 × 2` matrices over `𝔽₄`: the twelve matrices `S` of trace `1` and determinant `α`
(`α² + α + 1 = 0`), with `{u, v}` an edge when `Tr(uv) = α` and a « coarête » when
`Tr(uv) = α'`. Pages 52–63 and 69–73 (April 1986) realise the bi-icosahedron in the vectors of
`𝔽₅²` up to sign and in the nilpotent cone of `M₂(𝔽₅)`. Everything here is a finite check
(`decide`), in explicit models: `F4` is `𝔽₂ ⊕ 𝔽₂α` with `α² = α + 1` (its field axioms are
`F4_field`), a matrix is a quadruple of entries. Page numbers are those of our transcription.

## Main results

* `F4_field`; `counts_by_det` (page 5: `20, 20, 12, 12`, total `64`);
* `powers` (page 2: `u² = u + α`, `u⁴ = u'`, `u⁵ = α`, `u` of order 15, `u³` of order 5);
* `free_action`, `kS_inter`, `conjugate_in_S`, `transitive` (page 7 and its margin);
* `det_translate` (page 11); `det_add_page_false`, `det_add` (pages 2, 5, 11: the formula
  `det(u + v) = Tr(uv)` of the page is false, `det(u + v) = 1 + Tr(uv)` on `S`);
* `table15`, `prop15` (page 15: the table and the Proposition); `antipodal_unique`;
* `degrees`, `pair_counts`, `triangle_counts`, `edge_in_two_triangles`, `link_is_pentagon`
  (page 15: `66 = 6 + 30 + 30`, `220 = 20 + 20 + 60 + 60 + 60`, and the local structure of the
  icosahedron and of the great icosahedron);
* `trGraph_α_iso`, `trGraph_α'_iso` (page 15: both graphs, `Tr(uv) = α` and `Tr(uv) = α'`, are
  isomorphic to the graph of the icosahedron `icosahedron`, by an explicit labelling);
* `alpha_u` and `triangle_det` (page 15);
* `bi_icosahedron` (pages 52–58, in `(𝔽₅² ∖ 0)/±1`), `gl_counts` (page 58);
* `nilpotent_cone` (pages 59–62 and 73: the 24 non-zero nilpotents of `M₂(𝔽₅)` form two classes
  `C*(e)`, `2C*(e)`; on `C*(e)` the relation `Tr(uv) = −1` is an icosahedron, and the relation
  `Tr(uv) = +1` asked about in the margin of page 73 is the complementary one).

## Not formalised

That the graphs of pages 52–73 are *the* icosahedron (only their local structure is checked),
the automorphism groups of pages 55–59 beyond the orders of `GL₂(𝔽₅)` and `SL₂(𝔽₅)`, the
orientations.

## References

* A. Grothendieck, Folder 83 of the Montpellier archive, pages 2–15 and 52–73.
-/

@[expose] public section

namespace Grothendieck.Folder83Icosahedron

/-! ## The field `𝔽₄` and `M₂(𝔽₄)` -/

/-- `𝔽₄ = 𝔽₂ ⊕ 𝔽₂α`, the element `x + yα`. -/
@[ext] structure F4 where
  /-- the coefficient of `1` -/
  x : ZMod 2
  /-- the coefficient of `α` -/
  y : ZMod 2
deriving DecidableEq, Fintype

namespace F4

instance : Zero F4 := ⟨⟨0, 0⟩⟩
instance : One F4 := ⟨⟨1, 0⟩⟩
instance : Add F4 := ⟨fun p q => ⟨p.x + q.x, p.y + q.y⟩⟩
instance : Mul F4 := ⟨fun p q => ⟨p.x * q.x + p.y * q.y, p.x * q.y + p.y * q.x + p.y * q.y⟩⟩

/-- `α`, a root of `α² + α + 1 = 0`. -/
def α : F4 := ⟨0, 1⟩
/-- `α' = α² = α + 1`, the other root. -/
def α' : F4 := ⟨1, 1⟩

end F4

open F4

/-- `F4` is a field with four elements in which `α² + α + 1 = 0` (characteristic `2`, so
`−x = x`). -/
theorem F4_field :
    Fintype.card F4 = 4 ∧ (∀ a b c : F4, a * (b * c) = a * b * c) ∧ (∀ a b : F4, a * b = b * a) ∧
      (∀ a b c : F4, a * (b + c) = a * b + a * c) ∧ (∀ a b c : F4, a + (b + c) = a + b + c) ∧
      (∀ a : F4, a + a = 0) ∧ (∀ a : F4, a ≠ 0 → ∃ b, a * b = 1) ∧
      α * α + α + 1 = 0 ∧ α' = α * α ∧ α' = α + 1 := by
  decide +kernel

/-- A `2 × 2` matrix `[[a, b], [c, d]]` over `𝔽₄`. -/
@[ext] structure M where
  /-- entry (1, 1) -/
  a : F4
  /-- entry (1, 2) -/
  b : F4
  /-- entry (2, 1) -/
  c : F4
  /-- entry (2, 2) -/
  d : F4
deriving DecidableEq, Fintype

namespace M

instance : Mul M := ⟨fun p q => ⟨p.a * q.a + p.b * q.c, p.a * q.b + p.b * q.d,
  p.c * q.a + p.d * q.c, p.c * q.b + p.d * q.d⟩⟩
instance : Add M := ⟨fun p q => ⟨p.a + q.a, p.b + q.b, p.c + q.c, p.d + q.d⟩⟩
instance : One M := ⟨⟨1, 0, 0, 1⟩⟩

/-- The scalar matrix `λ1`. -/
def sc (l : F4) : M := ⟨l, 0, 0, l⟩
/-- The trace. -/
def tr (m : M) : F4 := m.a + m.d
/-- The determinant. -/
def det (m : M) : F4 := m.a * m.d + m.b * m.c
/-- Powers. -/
def pw (m : M) : ℕ → M
  | 0 => 1
  | n + 1 => pw m n * m
/-- The conjugate `u' = Tr(u)1 − u` (`= Tr(u) + u` in characteristic 2). -/
def conj (m : M) : M := sc (tr m) + m

end M

open M

/-- `S`: the matrices of trace `1` and determinant `α`. -/
def S : Finset M := Finset.univ.filter fun m => tr m = 1 ∧ det m = α

/-- The twelve elements of `S`, listed. -/
def SL : List M :=
  [⟨⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 0⟩⟩,
    ⟨⟨0, 0⟩, ⟨1, 1⟩, ⟨1, 1⟩, ⟨1, 0⟩⟩, ⟨⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩⟩,
    ⟨⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩⟩, ⟨⟨1, 0⟩, ⟨1, 1⟩, ⟨1, 1⟩, ⟨0, 0⟩⟩,
    ⟨⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 1⟩, ⟨1, 1⟩⟩, ⟨⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 1⟩⟩,
    ⟨⟨0, 1⟩, ⟨1, 1⟩, ⟨1, 0⟩, ⟨1, 1⟩⟩, ⟨⟨1, 1⟩, ⟨1, 0⟩, ⟨1, 1⟩, ⟨0, 1⟩⟩,
    ⟨⟨1, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩⟩, ⟨⟨1, 1⟩, ⟨1, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩⟩]

theorem S_eq : S = SL.toFinset := by
  decide +kernel

/-- Conjugators used for `transitive`. -/
def GT : List M :=
  [⟨⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩⟩, ⟨⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 1⟩⟩,
    ⟨⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 1⟩, ⟨0, 1⟩⟩, ⟨⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩⟩,
    ⟨⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 1⟩, ⟨0, 0⟩⟩,
    ⟨⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 1⟩⟩, ⟨⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩⟩,
    ⟨⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 1⟩, ⟨1, 0⟩⟩, ⟨⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩⟩,
    ⟨⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩⟩, ⟨⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 1⟩, ⟨1, 1⟩⟩]

/-- Page 5: the matrices of trace `1` by determinant: `0` (projectors) `20`, `1` `20`,
`α` `12`, `α'` `12`; `64 = 4³` in all. -/
@[montpellier "83, 5"]
theorem counts_by_det :
    (Finset.univ.filter fun m : M => tr m = 1 ∧ det m = 0).card = 20 ∧
      (Finset.univ.filter fun m : M => tr m = 1 ∧ det m = 1).card = 20 ∧
      S.card = 12 ∧ (Finset.univ.filter fun m : M => tr m = 1 ∧ det m = α').card = 12 ∧
      (Finset.univ.filter fun m : M => tr m = 1).card = 64 := by
  rw [S_eq]; decide +kernel

/-- Conjugation by `u^i`: `u^i v u^{−i}` (`u^{15} = 1` on `S`, `powers`). -/
def cj (u : M) (i : ℕ) (v : M) : M := pw u i * v * pw u (15 - i)

/-- Page 2: for `u ∈ S`, `u² = u + α`, `u⁴ = u + 1 = u'`, `u⁵ = α`; `u` has order `15`, `u³` has
order `5` and `u⁵` order `3`. -/
@[montpellier "83, 2"]
theorem powers : ∀ u ∈ S, pw u 2 = u + sc α ∧ pw u 4 = conj u ∧ pw u 4 = u + 1 ∧
    pw u 5 = sc α ∧ pw u 15 = 1 ∧ pw u 3 ≠ 1 ∧ pw u 5 ≠ 1 ∧ pw (pw u 3) 5 = 1 ∧
    pw (pw u 5) 3 = 1 := by
  rw [S_eq]; decide +kernel

/-- Page 7: `k[u] ∩ S = {u, u'}`. -/
@[montpellier "83, 7"]
theorem kS_inter : ∀ u ∈ S, ∀ l m : F4, sc m + sc l * u ∈ S ↔ l = 1 ∧ (m = 0 ∨ m = 1) := by
  rw [S_eq]; decide +kernel

/-- Page 7: `u` and `u'` are in `S`, the conjugates of `v ∈ S` by the powers of `u` stay in `S`, and
`k[u]^*/k^*` (generated by `u`, of order `5`) acts without fixed point on the ten elements of
`S ∖ {u, u'}`, which therefore form two orbits of five. -/
@[montpellier "83, 7"]
theorem free_action : ∀ u ∈ S, conj u ∈ S ∧ ∀ v ∈ S, (∀ i : Fin 5, cj u i v ∈ S) ∧
    (v ≠ u → v ≠ conj u → ∀ i : Fin 5, i ≠ 0 → cj u i v ≠ v) := by
  rw [S_eq]; decide +kernel

/-- Page 7, margin, « Cor. 1, Cor. 2 »: `M^*/k^*` acts transitively on `S` by conjugation. -/
@[montpellier "83, 7"]
theorem transitive : ∀ u ∈ S, ∀ v ∈ S, ∃ g : M, det g ≠ 0 ∧ g * u = v * g := by
  have h : ∀ u ∈ SL, ∀ v ∈ SL, ∃ g ∈ GT, det g ≠ 0 ∧ g * u = v * g := by decide +kernel
  intro u hu v hv
  rw [S_eq, List.mem_toFinset] at hu hv
  obtain ⟨g, -, hg⟩ := h u hu v hv
  exact ⟨g, hg⟩

/-- Page 11: for `v = u + μ`, `det v = α + μ² + μ`; it is `α` iff `μ ∈ {0, 1}` (`v ∈ {u, u'}`)
and `α'` iff `μ ∈ {α, α'}`. -/
@[montpellier "83, 11"]
theorem det_translate : ∀ u ∈ S, ∀ μ : F4, det (u + sc μ) = α + μ * μ + μ ∧
    (det (u + sc μ) = α ↔ μ = 0 ∨ μ = 1) ∧ (det (u + sc μ) = α' ↔ μ = α ∨ μ = α') := by
  rw [S_eq]; decide +kernel

/-- Pages 2, 5, 11: the formula `det(u + v) = det u + det v + Tr(uv) = Tr(uv)` used on the page is
false on `S` (it omits `Tr u Tr v`): for `v = u`, `det(u + u) = 0` and `Tr(u²) = 1`. -/
@[montpellier "83, 2, 5, 11"]
theorem det_add_page_false : ∃ u ∈ S, det (u + u) ≠ tr (u * u) := by
  rw [S_eq]; decide +kernel

/-- Pages 2, 5, 11, corrected: on `S`, `det(u + v) = 1 + Tr(uv)` (polarisation in
characteristic `2`, with `Tr u Tr v = 1`). -/
@[montpellier "83, 2, 5, 11"]
theorem det_add : ∀ u ∈ S, ∀ v ∈ S, det (u + v) = 1 + tr (u * v) := by
  rw [S_eq]; decide +kernel

/-- Page 15, the table: `(det(u − v), Tr(uv))` is `(0, 1)` for `v = u`, `(1, 0)` for `v = u'`,
`(α', α)` on an edge and `(α, α')` on a coarête, and every pair is of one of the four kinds
(in characteristic `2`, `u − v = u + v`). -/
@[montpellier "83, 15"]
theorem table15 : ∀ u ∈ S, ∀ v ∈ S,
    (tr (u * v) = 1 ↔ v = u) ∧ (tr (u * v) = 0 ↔ v = conj u) ∧
      (v = u → det (u + v) = 0) ∧ (v = conj u → det (u + v) = 1) ∧
      (tr (u * v) = α → det (u + v) = α') ∧ (tr (u * v) = α' → det (u + v) = α) ∧
      (tr (u * v) = 1 ∨ tr (u * v) = 0 ∨ tr (u * v) = α ∨ tr (u * v) = α') := by
  rw [S_eq]; decide +kernel

/-- Page 15, Proposition: for `u, v ∈ S`, `v ≠ u, u'`, `Tr(v u^i(v)) = α` for `i ≡ ±1 (5)`,
`α'` for `i ≡ ±2 (5)`, and `1` for `i ≡ 0`. -/
@[montpellier "83, 15"]
theorem prop15 : ∀ u ∈ S, ∀ v ∈ S, v ≠ u → v ≠ conj u →
    tr (v * cj u 1 v) = α ∧ tr (v * cj u 4 v) = α ∧ tr (v * cj u 2 v) = α' ∧
      tr (v * cj u 3 v) = α' ∧ tr (v * cj u 0 v) = 1 := by
  rw [S_eq]; decide +kernel

/-- Page 15: every vertex has five neighbours for `Tr(uv) = α` (edges) and five for
`Tr(uv) = α'` (coarêtes). -/
@[montpellier "83, 15"]
theorem degrees : ∀ u ∈ S, (S.filter fun v => tr (u * v) = α).card = 5 ∧
    (S.filter fun v => tr (u * v) = α').card = 5 := by
  rw [S_eq]; decide +kernel

/-- Page 15: `12·11/2 = 66 = 6 + 30 + 30`: counted on ordered pairs, `12` antipodal, `60` edges,
`60` coarêtes. -/
@[montpellier "83, 15"]
theorem pair_counts :
    ((S ×ˢ S).filter fun q => q.2 = conj q.1).card = 12 ∧
      ((S ×ˢ S).filter fun q => tr (q.1 * q.2) = α).card = 60 ∧
      ((S ×ˢ S).filter fun q => tr (q.1 * q.2) = α').card = 60 := by
  rw [S_eq]; decide +kernel

/-- The number of ordered pairs of distinct elements of `t` in the relation `r`. -/
def npairs (r : M → M → Prop) [DecidableRel r] (t : Finset M) : ℕ :=
  ((t ×ˢ t).filter fun q => q.1 ≠ q.2 ∧ r q.1 q.2).card

/-- Page 15: `12·11·10/6 = 220 = 20 + 20 + 60 + 60 + 60` triples: `20` faces of the icosahedron
(three edges), `20` of the great icosahedron (three coarêtes), `60` with an antipodal pair,
`60` with two edges and a coarête, `60` with one edge and two coarêtes. -/
@[montpellier "83, 15"]
theorem triangle_counts :
    (S.powersetCard 3).card = 220 ∧
      ((S.powersetCard 3).filter fun t => npairs (fun u v => tr (u * v) = α) t = 6).card = 20 ∧
      ((S.powersetCard 3).filter fun t => npairs (fun u v => tr (u * v) = α') t = 6).card = 20 ∧
      ((S.powersetCard 3).filter fun t => npairs (fun u v => v = conj u) t = 2).card = 60 ∧
      ((S.powersetCard 3).filter fun t => npairs (fun u v => tr (u * v) = α) t = 4 ∧
        npairs (fun u v => tr (u * v) = α') t = 2).card = 60 ∧
      ((S.powersetCard 3).filter fun t => npairs (fun u v => tr (u * v) = α) t = 2 ∧
        npairs (fun u v => tr (u * v) = α') t = 4).card = 60 := by
  rw [S_eq]; decide +kernel

/-- Page 15, the figure: each edge lies in exactly two triangles, so the link of every vertex is a
pentagon (a `2`-regular graph on five vertices); likewise for the coarêtes. -/
@[montpellier "83, 15"]
theorem edge_in_two_triangles : ∀ u ∈ S, ∀ v ∈ S,
    (tr (u * v) = α → (S.filter fun w => tr (u * w) = α ∧ tr (v * w) = α).card = 2) ∧
      (tr (u * v) = α' → (S.filter fun w => tr (u * w) = α' ∧ tr (v * w) = α').card = 2) := by
  rw [S_eq]; decide +kernel

/-- Page 15: `(αu)⁵ = 1` and `det(αu) = 1`: `αu` lifts the rotation of order 5 to `SL₂(𝔽₄)`. -/
@[montpellier "83, 15"]
theorem alpha_u : ∀ u ∈ S, pw (sc α * u) 5 = 1 ∧ det (sc α * u) = 1 := by
  rw [S_eq]; decide +kernel

/-- Page 15: for a triangle `(u, v, w)`, `det(u + v + w) = 1`. -/
@[montpellier "83, 15"]
theorem triangle_det : ∀ u ∈ S, ∀ v ∈ S, ∀ w ∈ S,
    (tr (u * v) = α ∧ tr (v * w) = α ∧ tr (w * u) = α) → det (u + v + w) = 1 := by
  rw [S_eq]; decide +kernel

/-! ## The two graphs of page 15 are icosahedra -/

/-- The thirty edges of the icosahedron, vertices `Fin 12`: `0` a pole, `1`–`5` the upper
pentagon, `6`–`10` the lower pentagon (vertex `k` above joined to `k + 5` and `k + 6`, cyclically),
`11` the other pole. -/
def icoEdges : List (Fin 12 × Fin 12) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 5), (1, 6), (1, 7), (2, 3), (2, 7), (2, 8),
    (3, 4), (3, 8), (3, 9), (4, 5), (4, 9), (4, 10), (5, 6), (5, 10), (6, 7), (6, 10), (6, 11),
    (7, 8), (7, 11), (8, 9), (8, 11), (9, 10), (9, 11), (10, 11)]

/-- The icosahedron as a graph. -/
def icosahedron : SimpleGraph (Fin 12) := SimpleGraph.fromRel fun i j => (i, j) ∈ icoEdges

/-- The graph on `S` of the relation `Tr(uv) = β`. -/
def trGraph (β : F4) : SimpleGraph S := SimpleGraph.fromRel fun u v => tr (u.1 * v.1) = β

/-- An isomorphism `icosahedron ≃g trGraph β` from a labelling of the vertices by `S`. -/
noncomputable def isoOfLabel (β : F4) (f : Fin 12 → M) (hS : ∀ i, f i ∈ S)
    (hf : Function.Injective f)
    (hadj : ∀ i j, (i ≠ j ∧ ((i, j) ∈ icoEdges ∨ (j, i) ∈ icoEdges)) ↔
      (f i ≠ f j ∧ (tr (f i * f j) = β ∨ tr (f j * f i) = β))) :
    icosahedron ≃g trGraph β where
  toEquiv := Equiv.ofBijective (fun i => ⟨f i, hS i⟩) <| by
    refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun i j h => hf ?_, ?_⟩
    · exact congrArg Subtype.val h
    · rw [Fintype.card_fin, Fintype.card_coe, S_eq]
      decide +kernel
  map_rel_iff' {i j} := by
    simp only [icosahedron, trGraph, SimpleGraph.fromRel_adj, Equiv.ofBijective_apply, ne_eq,
      Subtype.mk.injEq]
    exact (hadj i j).symm

/-- The labelling of the vertices of the icosahedron by the edges `Tr(uv) = α`. -/
def labelα (i : Fin 12) : M := SL.getD (![0, 4, 6, 7, 5, 11, 10, 2, 8, 1, 9, 3] i) 1
/-- The labelling of the vertices of the icosahedron by the coarêtes `Tr(uv) = α'`. -/
def labelα' (i : Fin 12) : M := SL.getD (![0, 1, 2, 9, 8, 10, 6, 11, 7, 4, 5, 3] i) 1

/-- Page 15: the graph `Tr(uv) = α` on the twelve elements of `S` is the icosahedron. -/
@[montpellier "83, 15"]
theorem trGraph_α_iso : Nonempty (icosahedron ≃g trGraph α) := by
  refine ⟨isoOfLabel α labelα ?_ ?_ ?_⟩
  · intro i; rw [S_eq]; revert i; decide +kernel
  · decide +kernel
  · decide +kernel

/-- Page 15: the graph `Tr(uv) = α'` (the coarêtes) on `S` is a second icosahedron. -/
@[montpellier "83, 15"]
theorem trGraph_α'_iso : Nonempty (icosahedron ≃g trGraph α') := by
  refine ⟨isoOfLabel α' labelα' ?_ ?_ ?_⟩
  · intro i; rw [S_eq]; revert i; decide +kernel
  · decide +kernel
  · decide +kernel

/-! ## `𝔽₅`: the bi-icosahedron and the nilpotent cone (pages 52–73) -/

/-- `x ∧ y` on `𝔽₅²`. -/
def wedge (x y : ZMod 5 × ZMod 5) : ZMod 5 := x.1 * y.2 - x.2 * y.1

/-- Pages 52–58, in the congruence-map model of page 58: on the `24` non-zero vectors of `𝔽₅²`
(`12` classes up to sign), `x ∧ y = ±1` (the icosahedron `𝓘`) and `x ∧ y = ±2` (`𝓘'`) give
each class five neighbours, `{s, s'}` is an edge of `𝓘'` iff `{s, 2s'}` is one of `𝓘` (the
antipody is the homothety `2`), and each edge of `𝓘` lies in two triangles. -/
@[montpellier "83, 52–58"]
theorem bi_icosahedron :
    (Finset.univ.filter fun x : ZMod 5 × ZMod 5 => x ≠ 0).card = 24 ∧
      (∀ x : ZMod 5 × ZMod 5, x ≠ 0 →
        (Finset.univ.filter fun y => wedge x y = 1 ∨ wedge x y = -1).card = 10 ∧
        (Finset.univ.filter fun y => wedge x y = 2 ∨ wedge x y = -2).card = 10) ∧
      (∀ x y : ZMod 5 × ZMod 5, (wedge x y = 2 ∨ wedge x y = -2) ↔
        (wedge x (2 • y) = 1 ∨ wedge x (2 • y) = -1)) ∧
      (∀ x y : ZMod 5 × ZMod 5, (wedge x y = 1 ∨ wedge x y = -1) →
        (Finset.univ.filter fun z => (wedge x z = 1 ∨ wedge x z = -1) ∧
          (wedge y z = 1 ∨ wedge y z = -1)).card = 4) := by
  decide +kernel

/-- A `2 × 2` matrix over `𝔽₅`. -/
@[ext] structure M5 where
  /-- entry (1, 1) -/
  a : ZMod 5
  /-- entry (1, 2) -/
  b : ZMod 5
  /-- entry (2, 1) -/
  c : ZMod 5
  /-- entry (2, 2) -/
  d : ZMod 5
deriving DecidableEq, Fintype

namespace M5

instance : Mul M5 := ⟨fun p q => ⟨p.a * q.a + p.b * q.c, p.a * q.b + p.b * q.d,
  p.c * q.a + p.d * q.c, p.c * q.b + p.d * q.d⟩⟩
instance : Zero M5 := ⟨⟨0, 0, 0, 0⟩⟩
instance : SMul (ZMod 5) M5 := ⟨fun l m => ⟨l * m.a, l * m.b, l * m.c, l * m.d⟩⟩

/-- The trace. -/
def tr (m : M5) : ZMod 5 := m.a + m.d
/-- The determinant. -/
def det (m : M5) : ZMod 5 := m.a * m.d - m.b * m.c

end M5

/-- `φ^e(x) = x ⊗ x : z ↦ (x ∧ z)x` (pages 59, 64–66). -/
def phi (x : ZMod 5 × ZMod 5) : M5 := ⟨-(x.1 * x.2), x.1 ^ 2, -(x.2 ^ 2), x.1 * x.2⟩

/-- The class `C*(e)`: the `φ^e(x)` for `x ≠ 0`. -/
def Ce : Finset M5 := (Finset.univ.filter fun x : ZMod 5 × ZMod 5 => x ≠ 0).image phi

/-- The twelve elements of `C*(e)`, listed. -/
def CeL : List M5 :=
  [⟨0, 0, 4, 0⟩, ⟨0, 0, 1, 0⟩, ⟨0, 1, 0, 0⟩, ⟨4, 1, 4, 1⟩, ⟨3, 1, 1, 2⟩, ⟨2, 1, 1, 3⟩,
    ⟨1, 1, 4, 4⟩, ⟨0, 4, 0, 0⟩, ⟨3, 4, 4, 2⟩, ⟨1, 4, 1, 4⟩, ⟨4, 4, 1, 1⟩, ⟨2, 4, 4, 3⟩]

theorem Ce_eq : Ce = CeL.toFinset := by
  decide +kernel

/-- Page 58: `|GL₂(𝔽₅)| = 480`, `|SL₂(𝔽₅)| = 120`, and `𝔽₅^*` is cyclic of order `4`
(generated by `2`), so `GL₂(𝔽₅)/±1 → 𝔽₅^* ≃ ℤ/4` has kernel `SL₂(𝔽₅)/±1` of order `60`. -/
@[montpellier "83, 58"]
theorem gl_counts :
    (Finset.univ.filter fun m : M5 => M5.det m ≠ 0).card = 480 ∧
      (Finset.univ.filter fun m : M5 => M5.det m = 1).card = 120 ∧
      ∀ u : ZMod 5, u ≠ 0 → ∃ n : Fin 4, (2 : ZMod 5) ^ (n : ℕ) = u := by
  decide +kernel

/-- Pages 59–62, for `p = 5`: the non-zero nilpotents of `M₂(𝔽₅)` are `24`; they split into
the two classes `C*(e)` and `2C*(e)` of `12` elements each, and `λC*(e) = C*(e)` iff `λ` is a
square (`λ = ±1`). -/
@[montpellier "83, 59–62"]
theorem nilpotent_classes :
    (Finset.univ.filter fun m : M5 => m ≠ 0 ∧ M5.tr m = 0 ∧ M5.det m = 0).card = 24 ∧
      Ce.card = 12 ∧
      (∀ m : M5, (m ≠ 0 ∧ M5.tr m = 0 ∧ M5.det m = 0) → (m ∈ Ce ↔ (2 : ZMod 5) • m ∉ Ce)) := by
  rw [Ce_eq]; decide +kernel

/-- Pages 60–61: `λC*(e) = C*(e)` iff `λ ∈ 𝔽₅^{*2} = {±1}`. -/
@[montpellier "83, 60–61"]
theorem nilpotent_homothety :
    ∀ l : ZMod 5, l ≠ 0 → ((∀ m ∈ Ce, l • m ∈ Ce) ↔ (l = 1 ∨ l = -1)) := by
  rw [Ce_eq]; decide +kernel

/-- Page 71, for `p = 5`: `φ(x) = φ(y)` iff `y = ±x`. -/
@[montpellier "83, 71"]
theorem phi_eq_iff : ∀ x y : ZMod 5 × ZMod 5, phi x = phi y ↔ (y = x ∨ y = -x) := by
  decide +kernel

/-- Pages 62 and 73, for `p = 5`: on `C*(e)` the relation `Tr(uv) = −1` gives every element five
neighbours (the icosahedron of page 62), the relation `Tr(uv) = +1` asked about in the margin of
page 73 five other neighbours (the complementary icosahedron), and `Tr(uv) = 0` the element and
its antipode. -/
@[montpellier "83, 62, 73"]
theorem nilpotent_graphs : ∀ u ∈ Ce, (Ce.filter fun v => M5.tr (u * v) = -1).card = 5 ∧
    (Ce.filter fun v => M5.tr (u * v) = 1).card = 5 ∧
    (Ce.filter fun v => M5.tr (u * v) = 0).card = 2 := by
  rw [Ce_eq]; decide +kernel

/-- Page 72, for `p = 5`: each edge `Tr(uv) = −1` of `C*(e)` lies in exactly two triangles. -/
@[montpellier "83, 72"]
theorem nilpotent_edges : ∀ u ∈ Ce, ∀ v ∈ Ce, M5.tr (u * v) = -1 →
    (Ce.filter fun w => M5.tr (u * w) = -1 ∧ M5.tr (v * w) = -1).card = 2 := by
  rw [Ce_eq]; decide +kernel

end Grothendieck.Folder83Icosahedron
