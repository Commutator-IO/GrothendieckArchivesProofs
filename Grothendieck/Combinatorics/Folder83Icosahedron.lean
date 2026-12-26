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
  `Tr(uv) = +1` asked about in the margin of page 73 is the complementary one);
* `BiIco.aut_bi_icosahedron` (pages 55–58: `Aut(I, I') ≃ GL₂(𝔽₅)/±1` for the bi-icosahedron
  `(𝔽₅² ∖ 0)/±1` of page 58), `BiIco.aut_exact_sequence` (page 55:
  `1 → Aut(I) → Aut(I, I') → ℤ/2ℤ → 1`, `|Aut(I)| = 120`), `BiIco.gl_exact_sequence` (page 58:
  `1 → SL₂(𝔽₅)/±1 → GL₂(𝔽₅)/±1 → 𝔽₅^* → 1`, `𝔽₅^*` cyclic of order 4).

The bound `|Aut(I, I')| ≤ 240` is structural: an automorphism preserving `𝓘` and fixing the three
vertices of a triangle fixes everything (each edge lies in two triangles), so an automorphism is
determined by the image of one ordered triangle of `𝓘`, and there are `240` ordered triangles in
`𝓘` and `𝓘'`. The action of `GL₂(𝔽₅)/±1` is faithful and of order `240`, hence onto.

## Not formalised

That the graphs of pages 52–73 are *the* icosahedron (only their local structure is checked);
the orientations, hence `Aut⁺(I)`, the identification `Aut(I⃗) = SL₂(𝔽₅)/±1` of page 58, the
decomposition `Aut(I) ≃ Aut⁺(I) × ±1` of page 55 and the two extensions of page 57.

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
def trGraph (β : F4) : SimpleGraph S := SimpleGraph.fromRel fun u v => tr (u.val * v.val) = β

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

/-! ## `Aut(I, I') ≃ GL₂(𝔽₅)/±1` and the exact sequences of pages 55–58 -/

namespace BiIco

/-- `5` is prime (a local instance, for `ZMod 5` as a field). -/
theorem fact_prime_five : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

attribute [local instance] fact_prime_five

/-- Representatives of the twelve classes `(𝔽₅² ∖ 0)/±1`. -/
def rep : Fin 12 → ZMod 5 × ZMod 5 :=
  ![(1, 0), (0, 1), (1, 1), (2, 0), (0, 2), (2, 2), (1, 2), (2, 4), (1, 3), (2, 1), (1, 4), (2, 3)]

/-- The class of a vector up to sign (`0` for the zero vector). -/
def cls (x : ZMod 5 × ZMod 5) : Fin 12 :=
  ((List.finRange 12).find? fun i => decide (rep i = x ∨ rep i = -x)).getD 0

theorem rep_cls : ∀ x : ZMod 5 × ZMod 5, x ≠ 0 → rep (cls x) = x ∨ rep (cls x) = -x := by
  decide +kernel

theorem cls_neg : ∀ x : ZMod 5 × ZMod 5, cls (-x) = cls x := by
  decide +kernel

theorem cls_rep : ∀ i, cls (rep i) = i := by
  decide +kernel

theorem rep_ne_zero : ∀ i, rep i ≠ 0 := by
  decide +kernel

/-- A matrix acting on `𝔽₅²`. -/
def act (A : Matrix (Fin 2) (Fin 2) (ZMod 5)) (x : ZMod 5 × ZMod 5) : ZMod 5 × ZMod 5 :=
  (A 0 0 * x.1 + A 0 1 * x.2, A 1 0 * x.1 + A 1 1 * x.2)

theorem act_mul (A B : Matrix (Fin 2) (Fin 2) (ZMod 5)) (x : ZMod 5 × ZMod 5) :
    act (A * B) x = act A (act B x) := by
  simp only [act, Matrix.mul_apply, Fin.sum_univ_two, Prod.mk.injEq]
  constructor <;> ring

theorem act_one (x : ZMod 5 × ZMod 5) : act 1 x = x := by
  simp [act]

theorem act_neg (A : Matrix (Fin 2) (Fin 2) (ZMod 5)) (x : ZMod 5 × ZMod 5) :
    act A (-x) = -act A x := by
  simp only [act, Prod.fst_neg, Prod.snd_neg, Prod.neg_mk, Prod.mk.injEq]
  constructor <;> ring

theorem act_neg_mat (A : Matrix (Fin 2) (Fin 2) (ZMod 5)) (x : ZMod 5 × ZMod 5) :
    act (-A) x = -act A x := by
  simp only [act, Matrix.neg_apply, Prod.neg_mk, Prod.mk.injEq]
  constructor <;> ring

theorem wedge_act (A : Matrix (Fin 2) (Fin 2) (ZMod 5)) (x y : ZMod 5 × ZMod 5) :
    wedge (act A x) (act A y) = A.det * wedge x y := by
  simp only [wedge, act, Matrix.det_fin_two]
  ring

theorem wedge_neg_left (x y : ZMod 5 × ZMod 5) : wedge (-x) y = -wedge x y := by
  simp only [wedge, Prod.fst_neg, Prod.snd_neg]
  ring

theorem wedge_neg_right (x y : ZMod 5 × ZMod 5) : wedge x (-y) = -wedge x y := by
  simp only [wedge, Prod.fst_neg, Prod.snd_neg]
  ring

theorem act_inv_act (g : GL (Fin 2) (ZMod 5)) (x : ZMod 5 × ZMod 5) :
    act (↑g⁻¹ : Matrix (Fin 2) (Fin 2) (ZMod 5)) (act g x) = x := by
  rw [← act_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, act_one]

theorem act_ne_zero (g : GL (Fin 2) (ZMod 5)) {x : ZMod 5 × ZMod 5} (hx : x ≠ 0) :
    act g x ≠ 0 := fun h => hx <| by
  have := act_inv_act g x
  rw [h] at this
  rw [← this]
  simp [act]

theorem cls_act_cls (A : Matrix (Fin 2) (Fin 2) (ZMod 5)) {x : ZMod 5 × ZMod 5} (hx : x ≠ 0) :
    cls (act A (rep (cls x))) = cls (act A x) := by
  rcases rep_cls x hx with h | h <;> rw [h]
  rw [act_neg, cls_neg]

/-- The action of `GL₂(𝔽₅)` on the twelve classes. -/
def rhoPerm (g : GL (Fin 2) (ZMod 5)) : Equiv.Perm (Fin 12) where
  toFun i := cls (act g (rep i))
  invFun i := cls (act ↑g⁻¹ (rep i))
  left_inv i := by
    simp only
    rw [cls_act_cls _ (act_ne_zero g (rep_ne_zero i)), act_inv_act, cls_rep]
  right_inv i := by
    simp only
    rw [cls_act_cls _ (act_ne_zero g⁻¹ (rep_ne_zero i))]
    have := act_inv_act g⁻¹ (rep i)
    rw [inv_inv] at this
    rw [this, cls_rep]

theorem rhoPerm_apply (g : GL (Fin 2) (ZMod 5)) (i : Fin 12) :
    rhoPerm g i = cls (act g (rep i)) := rfl

/-- `GL₂(𝔽₅) → 𝔖(S)`. -/
def rho : GL (Fin 2) (ZMod 5) →* Equiv.Perm (Fin 12) where
  toFun := rhoPerm
  map_one' := Equiv.ext fun i => by
    rw [rhoPerm_apply, Units.val_one, act_one, cls_rep, Equiv.Perm.one_apply]
  map_mul' g h := Equiv.ext fun i => by
    rw [Equiv.Perm.mul_apply, rhoPerm_apply, rhoPerm_apply, rhoPerm_apply, Units.val_mul,
      act_mul, cls_act_cls _ (act_ne_zero h (rep_ne_zero i))]

/-- The icosahedron `𝓘`: `x ∧ y = ±1`. -/
def IR (i j : Fin 12) : Prop := wedge (rep i) (rep j) = 1 ∨ wedge (rep i) (rep j) = -1
/-- The complementary icosahedron `𝓘'`: `x ∧ y = ±2`. -/
def IR' (i j : Fin 12) : Prop := wedge (rep i) (rep j) = 2 ∨ wedge (rep i) (rep j) = -2

instance : DecidableRel IR := fun i j => by unfold IR; infer_instance
instance : DecidableRel IR' := fun i j => by unfold IR'; infer_instance

/-- `σ` carries the relation `R` to `T`: `R (σ i) (σ j) ↔ T i j`. -/
def Pres (σ : Equiv.Perm (Fin 12)) (R T : Fin 12 → Fin 12 → Prop) : Prop :=
  ∀ i j, R (σ i) (σ j) ↔ T i j

instance (σ : Equiv.Perm (Fin 12)) (R T : Fin 12 → Fin 12 → Prop) [DecidableRel R]
    [DecidableRel T] : Decidable (Pres σ R T) := by
  unfold Pres; infer_instance

theorem pres_mul {σ τ : Equiv.Perm (Fin 12)} {R T U : Fin 12 → Fin 12 → Prop}
    (hσ : Pres σ R T) (hτ : Pres τ T U) : Pres (σ * τ) R U := fun i j =>
  (hσ (τ i) (τ j)).trans (hτ i j)

theorem pres_inv {σ : Equiv.Perm (Fin 12)} {R T : Fin 12 → Fin 12 → Prop}
    (hσ : Pres σ R T) : Pres σ⁻¹ T R := fun i j => by
  have := hσ (σ⁻¹ i) (σ⁻¹ j)
  simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at this ⊢
  exact this.symm

/-- `Aut(I, I')`: the permutations of `S` that preserve the pair `{𝓘, 𝓘'}`, either each of
the two icosahedra or exchanging them. -/
def biAut : Subgroup (Equiv.Perm (Fin 12)) where
  carrier := {σ | (Pres σ IR IR ∧ Pres σ IR' IR') ∨ (Pres σ IR IR' ∧ Pres σ IR' IR)}
  one_mem' := Or.inl ⟨fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩
  mul_mem' := by
    rintro σ τ (⟨h1, h2⟩ | ⟨h1, h2⟩) (⟨k1, k2⟩ | ⟨k1, k2⟩)
    · exact Or.inl ⟨pres_mul h1 k1, pres_mul h2 k2⟩
    · exact Or.inr ⟨pres_mul h1 k1, pres_mul h2 k2⟩
    · exact Or.inr ⟨pres_mul h1 k2, pres_mul h2 k1⟩
    · exact Or.inl ⟨pres_mul h1 k2, pres_mul h2 k1⟩
  inv_mem' := by
    rintro σ (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨pres_inv h1, pres_inv h2⟩
    · exact Or.inr ⟨pres_inv h2, pres_inv h1⟩

theorem mem_biAut {σ : Equiv.Perm (Fin 12)} :
    σ ∈ biAut ↔ (Pres σ IR IR ∧ Pres σ IR' IR') ∨ (Pres σ IR IR' ∧ Pres σ IR' IR) := Iff.rfl

theorem IR_01 : IR 0 1 ∧ ¬ IR' 0 1 := by decide +kernel

theorem not_pres_and_swap {σ : Equiv.Perm (Fin 12)} (h : Pres σ IR IR) (h' : Pres σ IR IR') :
    False :=
  IR_01.2 ((h' 0 1).1 ((h 0 1).2 IR_01.1))

theorem wedge_rho (g : GL (Fin 2) (ZMod 5)) (i j : Fin 12) :
    ∃ s : ZMod 5, (s = 1 ∨ s = -1) ∧
      wedge (rep (rho g i)) (rep (rho g j)) = s * (g : Matrix (Fin 2) (Fin 2) (ZMod 5)).det *
        wedge (rep i) (rep j) := by
  have hi := rep_cls _ (act_ne_zero g (rep_ne_zero i))
  have hj := rep_cls _ (act_ne_zero g (rep_ne_zero j))
  change ∃ s : ZMod 5, (s = 1 ∨ s = -1) ∧ wedge (rep (cls (act g (rep i))))
    (rep (cls (act g (rep j)))) = s * (g : Matrix (Fin 2) (Fin 2) (ZMod 5)).det *
      wedge (rep i) (rep j)
  rcases hi with hi | hi <;> rcases hj with hj | hj <;> rw [hi, hj]
  · exact ⟨1, Or.inl rfl, by rw [wedge_act]; ring⟩
  · exact ⟨-1, Or.inr rfl, by rw [wedge_neg_right, wedge_act]; ring⟩
  · exact ⟨-1, Or.inr rfl, by rw [wedge_neg_left, wedge_act]; ring⟩
  · exact ⟨1, Or.inl rfl, by rw [wedge_neg_left, wedge_neg_right, wedge_act]; ring⟩

theorem zmod5_aux : ∀ δ s w : ZMod 5, δ ≠ 0 → (s = 1 ∨ s = -1) →
    ((δ = 1 ∨ δ = -1) →
      ((s * δ * w = 1 ∨ s * δ * w = -1) ↔ (w = 1 ∨ w = -1)) ∧
      ((s * δ * w = 2 ∨ s * δ * w = -2) ↔ (w = 2 ∨ w = -2))) ∧
    (¬ (δ = 1 ∨ δ = -1) →
      ((s * δ * w = 1 ∨ s * δ * w = -1) ↔ (w = 2 ∨ w = -2)) ∧
      ((s * δ * w = 2 ∨ s * δ * w = -2) ↔ (w = 1 ∨ w = -1))) := by
  decide

theorem det_ne_zero (g : GL (Fin 2) (ZMod 5)) :
    (g : Matrix (Fin 2) (Fin 2) (ZMod 5)).det ≠ 0 := by
  rw [← Matrix.GeneralLinearGroup.val_det_apply]
  exact Units.ne_zero _

theorem rho_pres (g : GL (Fin 2) (ZMod 5)) :
    let δ := (g : Matrix (Fin 2) (Fin 2) (ZMod 5)).det
    ((δ = 1 ∨ δ = -1) → Pres (rho g) IR IR ∧ Pres (rho g) IR' IR') ∧
    (¬ (δ = 1 ∨ δ = -1) → Pres (rho g) IR IR' ∧ Pres (rho g) IR' IR) := by
  intro δ
  constructor
  · intro hδ
    constructor <;> intro i j <;> obtain ⟨s, hs, h⟩ := wedge_rho g i j <;>
      simp only [IR, IR', h] <;> [exact ((zmod5_aux _ _ _ (det_ne_zero g) hs).1 hδ).1;
        exact ((zmod5_aux _ _ _ (det_ne_zero g) hs).1 hδ).2]
  · intro hδ
    constructor <;> intro i j <;> obtain ⟨s, hs, h⟩ := wedge_rho g i j <;>
      simp only [IR, IR', h] <;> [exact ((zmod5_aux _ _ _ (det_ne_zero g) hs).2 hδ).1;
        exact ((zmod5_aux _ _ _ (det_ne_zero g) hs).2 hδ).2]

theorem rho_mem (g : GL (Fin 2) (ZMod 5)) : rho g ∈ biAut := by
  by_cases hδ : (g : Matrix (Fin 2) (Fin 2) (ZMod 5)).det = 1 ∨
      (g : Matrix (Fin 2) (Fin 2) (ZMod 5)).det = -1
  · exact Or.inl ((rho_pres g).1 hδ)
  · exact Or.inr ((rho_pres g).2 hδ)


/-! ### The kernel of `ρ` is `±1` -/

theorem cls_rep_iff_aux : ∀ a b c d : ZMod 5,
    (cls (a, c) = 0 ∧ cls (b, d) = 1 ∧ cls (a + b, c + d) = 2) →
      (a = 1 ∧ b = 0 ∧ c = 0 ∧ d = 1) ∨ (a = -1 ∧ b = 0 ∧ c = 0 ∧ d = -1) := by
  decide +kernel

theorem neg_one_ne_one : (-1 : GL (Fin 2) (ZMod 5)) ≠ 1 := by
  intro h
  have := congrArg (fun g : GL (Fin 2) (ZMod 5) => (g : Matrix (Fin 2) (Fin 2) (ZMod 5)) 0 0) h
  simp only [Units.val_neg, Units.val_one, Matrix.neg_apply, Matrix.one_apply_eq] at this
  exact absurd this (by decide)

theorem mem_ker_rho (g : GL (Fin 2) (ZMod 5)) : rho g = 1 ↔ g = 1 ∨ g = -1 := by
  constructor
  · intro h
    have hk : ∀ i, cls (act g (rep i)) = i := fun i => by
      have := congrArg (fun σ : Equiv.Perm (Fin 12) => σ i) h
      exact this
    have h0 := hk 0
    have h1 := hk 1
    have h2 := hk 2
    simp only [act, rep, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      mul_one, mul_zero, add_zero, zero_add] at h0 h1 h2
    rcases cls_rep_iff_aux _ _ _ _ ⟨h0, h1, h2⟩ with ⟨ha, hb, hc, hd⟩ | ⟨ha, hb, hc, hd⟩
    · left
      ext i j
      fin_cases i <;> fin_cases j <;> simp [ha, hb, hc, hd]
    · right
      ext i j
      fin_cases i <;> fin_cases j <;> simp [ha, hb, hc, hd]
  · rintro (rfl | rfl)
    · exact map_one rho
    · refine Equiv.ext fun i => ?_
      have : act ((-1 : GL (Fin 2) (ZMod 5)) : Matrix (Fin 2) (Fin 2) (ZMod 5)) (rep i) =
          -rep i := by
        rw [Units.val_neg, Units.val_one, act_neg_mat, act_one]
      rw [Equiv.Perm.one_apply]
      exact (congrArg cls this).trans ((cls_neg _).trans (cls_rep i))

theorem mem_zpowers_neg_one (g : GL (Fin 2) (ZMod 5)) :
    g ∈ Subgroup.zpowers (-1) ↔ g = 1 ∨ g = -1 := by
  rw [Subgroup.mem_zpowers_iff]
  constructor
  · rintro ⟨k, rfl⟩
    rcases Int.even_or_odd k with hk | hk
    · exact Or.inl hk.neg_one_zpow
    · exact Or.inr hk.neg_one_zpow
  · rintro (rfl | rfl)
    · exact ⟨0, zpow_zero _⟩
    · exact ⟨1, zpow_one _⟩

theorem ker_rho : rho.ker = Subgroup.zpowers (-1) := by
  ext g
  rw [MonoidHom.mem_ker, mem_ker_rho, mem_zpowers_neg_one]

instance : (Subgroup.zpowers (-1 : GL (Fin 2) (ZMod 5))).Normal :=
  ker_rho ▸ MonoidHom.normal_ker rho

theorem card_zpowers_neg_one : Nat.card (Subgroup.zpowers (-1 : GL (Fin 2) (ZMod 5))) = 2 := by
  rw [Nat.card_zpowers]
  exact orderOf_eq_prime (by rw [neg_one_sq]) neg_one_ne_one

theorem card_GL : Nat.card (GL (Fin 2) (ZMod 5)) = 480 := by
  rw [Matrix.card_GL_field, ZMod.card]
  decide

theorem card_range_rho : Nat.card rho.range = 240 := by
  have h1 := Subgroup.card_mul_index rho.ker
  rw [Subgroup.index_ker, ker_rho, card_zpowers_neg_one, card_GL] at h1
  omega

/-! ### `|Aut(I, I')| ≤ 240`: an automorphism is fixed by the image of a triangle -/

/-- One step of the rigidity: if `π` preserves `𝓘` and fixes the ends `a, b` of an edge and one
`c` of the two vertices `c, d` adjacent to both, then it fixes `d`. -/
theorem fix_step {π : Equiv.Perm (Fin 12)} (h : Pres π IR IR) {a b c d : Fin 12}
    (hab : ∀ x, (IR a x ∧ IR b x) ↔ (x = c ∨ x = d)) (hcd : c ≠ d) (ha : π a = a)
    (hb : π b = b) (hc : π c = c) : π d = d := by
  have hd := (hab d).2 (Or.inr rfl)
  have h' : IR a (π d) ∧ IR b (π d) :=
    ⟨by rw [← ha]; exact (h a d).2 hd.1, by rw [← hb]; exact (h b d).2 hd.2⟩
  rcases (hab _).1 h' with h'' | h''
  · exact absurd (π.injective (h''.trans hc.symm)).symm hcd
  · exact h''

theorem rigid {π : Equiv.Perm (Fin 12)} (h : Pres π IR IR) (h0 : π 0 = 0) (h1 : π 1 = 1)
    (h2 : π 2 = 2) : π = 1 := by
  have h10 := fix_step h (a := 0) (b := 1) (c := 2) (d := 10) (by decide +kernel) (by decide)
    h0 h1 h2
  have h9 := fix_step h (a := 0) (b := 2) (c := 1) (d := 9) (by decide +kernel) (by decide)
    h0 h2 h1
  have h7 := fix_step h (a := 0) (b := 10) (c := 1) (d := 7) (by decide +kernel) (by decide)
    h0 h10 h1
  have h6 := fix_step h (a := 1) (b := 2) (c := 0) (d := 6) (by decide +kernel) (by decide)
    h1 h2 h0
  have h8 := fix_step h (a := 1) (b := 10) (c := 0) (d := 8) (by decide +kernel) (by decide)
    h1 h10 h0
  have h11 := fix_step h (a := 2) (b := 9) (c := 0) (d := 11) (by decide +kernel) (by decide)
    h2 h9 h0
  have h4 := fix_step h (a := 9) (b := 11) (c := 2) (d := 4) (by decide +kernel) (by decide)
    h9 h11 h2
  have h5 := fix_step h (a := 7) (b := 10) (c := 0) (d := 5) (by decide +kernel) (by decide)
    h7 h10 h0
  have h3 := fix_step h (a := 6) (b := 8) (c := 1) (d := 3) (by decide +kernel) (by decide)
    h6 h8 h1
  have hall : ∀ i : Fin 12, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
      i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 := by decide
  refine Equiv.ext fun i => ?_
  rw [Equiv.Perm.one_apply]
  rcases hall i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    assumption

/-- The ordered triangles of `𝓘` and of `𝓘'`. -/
def triangles : Finset (Fin 12 × Fin 12 × Fin 12) :=
  Finset.univ.filter fun t => (IR t.1 t.2.1 ∧ IR t.2.1 t.2.2 ∧ IR t.1 t.2.2) ∨
    (IR' t.1 t.2.1 ∧ IR' t.2.1 t.2.2 ∧ IR' t.1 t.2.2)

theorem card_triangles : triangles.card = 240 := by
  decide +kernel

theorem IR_012 : IR 0 1 ∧ IR 1 2 ∧ IR 0 2 := by decide +kernel

theorem card_biAut_le : Nat.card biAut ≤ 240 := by
  let f : biAut → triangles := fun σ => ⟨(σ.val 0, σ.val 1, σ.val 2), by
    simp only [triangles, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases σ.property with ⟨h, -⟩ | ⟨-, h⟩
    · exact Or.inl ⟨(h 0 1).2 IR_012.1, (h 1 2).2 IR_012.2.1, (h 0 2).2 IR_012.2.2⟩
    · exact Or.inr ⟨(h 0 1).2 IR_012.1, (h 1 2).2 IR_012.2.1, (h 0 2).2 IR_012.2.2⟩⟩
  have hf : Function.Injective f := by
    intro σ τ hστ
    simp only [f, Subtype.mk.injEq, Prod.mk.injEq] at hστ
    obtain ⟨e0, e1, e2⟩ := hστ
    have hπ : σ.val⁻¹ * τ.val ∈ biAut := biAut.mul_mem (biAut.inv_mem σ.property) τ.property
    have fix : ∀ k, σ.val k = τ.val k → (σ.val⁻¹ * τ.val) k = k := fun k hk => by
      rw [Equiv.Perm.mul_apply, ← hk]
      simp only [Equiv.Perm.inv_def, Equiv.symm_apply_apply]
    have p0 := fix 0 e0
    have p1 := fix 1 e1
    have p2 := fix 2 e2
    rcases hπ with ⟨h, -⟩ | ⟨h, -⟩
    · have := rigid h p0 p1 p2
      exact Subtype.ext (inv_mul_eq_one.1 this)
    · exact absurd ((h 0 1).1 (by rw [p0, p1]; exact IR_01.1)) IR_01.2
  calc Nat.card biAut ≤ Nat.card triangles := Nat.card_le_card_of_injective f hf
    _ = 240 := by rw [Nat.card_eq_finsetCard, card_triangles]

theorem range_rho : rho.range = biAut :=
  Subgroup.eq_of_le_of_card_ge (by rintro _ ⟨g, rfl⟩; exact rho_mem g)
    (card_range_rho ▸ card_biAut_le)

/-- Page 58: `GL₂(𝔽₅)/±1 ≃ Aut(I, I')`. -/
noncomputable def glEquiv : GL (Fin 2) (ZMod 5) ⧸ Subgroup.zpowers (-1) ≃* biAut :=
  (QuotientGroup.quotientMulEquivOfEq ker_rho.symm).trans
    ((QuotientGroup.quotientKerEquivRange rho).trans (MulEquiv.subgroupCongr range_rho))

theorem card_biAut : Nat.card biAut = 240 := range_rho ▸ card_range_rho

/-! ### The exact sequence of page 55 -/

theorem pres_or_swap {σ : Equiv.Perm (Fin 12)} (hσ : σ ∈ biAut) :
    (Pres σ IR IR ∧ Pres σ IR' IR') ∨ (¬ Pres σ IR IR ∧ Pres σ IR IR' ∧ Pres σ IR' IR) := by
  rcases hσ with h | ⟨h1, h2⟩
  · exact Or.inl h
  · exact Or.inr ⟨fun h => not_pres_and_swap h h1, h1, h2⟩

/-- Whether a permutation preserves `𝓘` (`1`) or not (the generator of `ℤ/2ℤ`). -/
@[irreducible] def swapFun (σ : Equiv.Perm (Fin 12)) : Multiplicative (ZMod 2) :=
  if Pres σ IR IR then 1 else Multiplicative.ofAdd 1

theorem swapFun_pos {σ : Equiv.Perm (Fin 12)} (h : Pres σ IR IR) : swapFun σ = 1 := by
  unfold swapFun
  exact ite_eq_left h

theorem swapFun_neg {σ : Equiv.Perm (Fin 12)} (h : ¬ Pres σ IR IR) :
    swapFun σ = Multiplicative.ofAdd 1 := by
  unfold swapFun
  exact ite_eq_right h

/-- `Aut(I, I') → ℤ/2ℤ`: whether an automorphism exchanges `𝓘` and `𝓘'`. -/
def swapHom : biAut →* Multiplicative (ZMod 2) where
  toFun σ := swapFun σ.val
  map_one' := swapFun_pos fun _ _ => Iff.rfl
  map_mul' σ τ := by
    rcases pres_or_swap σ.property with ⟨h1, h2⟩ | ⟨h0, h1, h2⟩ <;>
      rcases pres_or_swap τ.property with ⟨k1, k2⟩ | ⟨k0, k1, k2⟩
    · rw [swapFun_pos h1, swapFun_pos k1, Subgroup.coe_mul, swapFun_pos (pres_mul h1 k1),
        mul_one]
    · rw [swapFun_pos h1, swapFun_neg k0, Subgroup.coe_mul,
        swapFun_neg fun h => not_pres_and_swap h (pres_mul h1 k1), one_mul]
    · rw [swapFun_neg h0, swapFun_pos k1, Subgroup.coe_mul,
        swapFun_neg fun h => not_pres_and_swap h (pres_mul h1 k2), mul_one]
    · rw [swapFun_neg h0, swapFun_neg k0, Subgroup.coe_mul, swapFun_pos (pres_mul h1 k2)]
      rfl

theorem swapHom_apply (σ : biAut) : swapHom σ = swapFun σ.val := rfl

theorem ofAdd_one_ne_one : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 := fun h =>
  absurd (congrArg Multiplicative.toAdd h) (show ¬ ((1 : ZMod 2) = 0) by decide)

theorem swapHom_eq_one (σ : biAut) : swapHom σ = 1 ↔ Pres σ.val IR IR := by
  rw [swapHom_apply]
  by_cases h : Pres σ.val IR IR
  · exact iff_of_true (swapFun_pos h) h
  · rw [swapFun_neg h]
    exact iff_of_false ofAdd_one_ne_one h

/-- `ρ(g)` preserves `𝓘` iff `det g = ±1`, i.e. iff `det g` is a square in `𝔽₅^*`. -/
theorem rho_pres_iff (g : GL (Fin 2) (ZMod 5)) :
    Pres (rho g) IR IR ↔ ((g : Matrix (Fin 2) (Fin 2) (ZMod 5)).det = 1 ∨
      (g : Matrix (Fin 2) (Fin 2) (ZMod 5)).det = -1) := by
  constructor
  · intro h
    by_contra hδ
    exact not_pres_and_swap h ((rho_pres g).2 hδ).1
  · exact fun hδ => ((rho_pres g).1 hδ).1

/-- `diag(2, 1)`, of determinant `2`. -/
def g2 : GL (Fin 2) (ZMod 5) :=
  ⟨!![2, 0; 0, 1], !![3, 0; 0, 1], by decide, by decide⟩

theorem g2_det : (g2 : Matrix (Fin 2) (Fin 2) (ZMod 5)).det = 2 := by
  change (!![2, 0; 0, 1] : Matrix (Fin 2) (Fin 2) (ZMod 5)).det = 2
  rw [Matrix.det_fin_two_of]
  decide

theorem swapHom_surjective : Function.Surjective swapHom := by
  have hall : ∀ x : Multiplicative (ZMod 2), x = 1 ∨ x = Multiplicative.ofAdd 1 := fun x => by
    have h01 : ∀ y : ZMod 2, y = 0 ∨ y = 1 := by decide
    rcases h01 (Multiplicative.toAdd x) with h | h
    · exact Or.inl h
    · exact Or.inr h
  intro x
  rcases hall x with rfl | rfl
  · exact ⟨1, map_one _⟩
  · refine ⟨⟨rho g2, rho_mem g2⟩, ?_⟩
    rw [swapHom_apply, swapFun_neg]
    rw [rho_pres_iff, g2_det]
    decide

theorem card_ker_swapHom : Nat.card swapHom.ker = 120 := by
  have h := Subgroup.card_mul_index swapHom.ker
  rw [Subgroup.index_ker, MonoidHom.range_eq_top.2 swapHom_surjective, Subgroup.card_top,
    card_biAut] at h
  have h2 : Nat.card (Multiplicative (ZMod 2)) = 2 := by
    rw [Nat.card_eq_fintype_card]
    rfl
  rw [h2] at h
  omega

/-! ### The exact sequence of page 58 -/

theorem zpowers_le_ker_det :
    Subgroup.zpowers (-1 : GL (Fin 2) (ZMod 5)) ≤ (Matrix.GeneralLinearGroup.det).ker := by
  intro g hg
  rcases (mem_zpowers_neg_one g).1 hg with rfl | rfl
  · exact one_mem _
  · rw [MonoidHom.mem_ker]
    ext
    rw [Matrix.GeneralLinearGroup.val_det_apply, Units.val_neg, Units.val_one,
      Matrix.det_neg, Matrix.det_one, Fintype.card_fin, Units.val_one]
    decide

/-- `GL₂(𝔽₅)/±1 → 𝔽₅^*`, induced by the determinant. -/
noncomputable def detBar : GL (Fin 2) (ZMod 5) ⧸ Subgroup.zpowers (-1) →* (ZMod 5)ˣ :=
  QuotientGroup.lift _ Matrix.GeneralLinearGroup.det zpowers_le_ker_det

theorem det_surjective : Function.Surjective
    (Matrix.GeneralLinearGroup.det : GL (Fin 2) (ZMod 5) →* (ZMod 5)ˣ) := by
  intro u
  refine ⟨⟨!![(u : ZMod 5), 0; 0, 1], !![((u⁻¹ : (ZMod 5)ˣ) : ZMod 5), 0; 0, 1], ?_, ?_⟩, ?_⟩
  · rw [Matrix.mul_fin_two, Units.mul_inv, Matrix.one_fin_two]
    simp only [mul_zero, zero_mul, add_zero, mul_one, zero_add]
  · rw [Matrix.mul_fin_two, Units.inv_mul, Matrix.one_fin_two]
    simp only [mul_zero, zero_mul, add_zero, mul_one, zero_add]
  · ext
    rw [Matrix.GeneralLinearGroup.val_det_apply]
    change (!![(u : ZMod 5), 0; 0, 1]).det = _
    rw [Matrix.det_fin_two_of]
    ring

theorem card_quotient : Nat.card (GL (Fin 2) (ZMod 5) ⧸ Subgroup.zpowers (-1)) = 240 := by
  have h := Subgroup.card_eq_card_quotient_mul_card_subgroup
    (Subgroup.zpowers (-1 : GL (Fin 2) (ZMod 5)))
  rw [card_GL, card_zpowers_neg_one] at h
  omega

theorem detBar_surjective : Function.Surjective detBar := fun u => by
  obtain ⟨g, rfl⟩ := det_surjective u
  exact ⟨g, QuotientGroup.lift_mk _ _ g⟩


/-! ### The statements of pages 55–58 -/

/-- Page 55: the exact sequence `1 → Aut(I) → Aut(I, I') → ℤ/2ℤ → 1`, in the model of page 58
(`S = (𝔽₅² ∖ 0)/±1`, `𝓘 : x ∧ y = ±1`, `𝓘' : x ∧ y = ±2`). `swapHom` says whether an
automorphism of the bi-icosahedron exchanges the two icosahedra; it is onto, its kernel is the
group of the automorphisms that preserve `𝓘` (they preserve `𝓘'` too, so the kernel is also
`Aut(I')`), of order `120`, and `|Aut(I, I')| = 240`. -/
@[montpellier "83, 55"]
theorem aut_exact_sequence :
    Function.Surjective swapHom ∧ (∀ σ : biAut, swapHom σ = 1 ↔ Pres σ.val IR IR) ∧
      (∀ σ ∈ biAut, Pres σ IR IR → Pres σ IR' IR') ∧ Nat.card swapHom.ker = 120 ∧
      Nat.card biAut = 240 := by
  refine ⟨swapHom_surjective, swapHom_eq_one, fun σ hσ h => ?_, card_ker_swapHom, card_biAut⟩
  rcases pres_or_swap hσ with ⟨-, h'⟩ | ⟨h', -⟩
  · exact h'
  · exact absurd h h'

/-- Page 58: the exact sequence `1 → SL₂(𝔽₅)/±1 → GL₂(𝔽₅)/±1 → 𝔽₅^* → 1` given by the
determinant, with `𝔽₅^*` cyclic of order `4` (« `ℤ/4ℤ` !!! »); the kernel, the image of
`SL₂(𝔽₅)`, has order `60`. -/
@[montpellier "83, 58"]
theorem gl_exact_sequence :
    Function.Surjective detBar ∧
      detBar.ker = (Matrix.GeneralLinearGroup.det (n := Fin 2) (R := ZMod 5)).ker.map
        (QuotientGroup.mk' _) ∧
      Nat.card detBar.ker = 60 ∧ Nat.card (ZMod 5)ˣ = 4 ∧ IsCyclic (ZMod 5)ˣ := by
  have h4 : Nat.card (ZMod 5)ˣ = 4 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units]
  refine ⟨detBar_surjective, QuotientGroup.ker_lift _ _ _, ?_, h4, inferInstance⟩
  have h := Subgroup.card_mul_index detBar.ker
  rw [Subgroup.index_ker, MonoidHom.range_eq_top.2 detBar_surjective, Subgroup.card_top, h4,
    card_quotient] at h
  omega

/-- Pages 55–58: `Aut(I, I') ≃ GL₂(𝔽₅)/±1`. `GL₂(𝔽₅)` acts on the twelve classes `±x`, with
kernel `±1`, and its image is the whole group of automorphisms of the bi-icosahedron;
`g` preserves each of `𝓘`, `𝓘'` iff `det g = ±1` is a square of `𝔽₅^*`, and exchanges them
otherwise, so that `𝔽₅^* → 𝔽₅^*/𝔽₅^{*2}` is the map `Aut(I, I') → ℤ/2ℤ` of page 55. -/
@[montpellier "83, 55–58"]
theorem aut_bi_icosahedron :
    Nonempty (GL (Fin 2) (ZMod 5) ⧸ Subgroup.zpowers (-1) ≃* biAut) ∧
      rho.ker = Subgroup.zpowers (-1) ∧ rho.range = biAut ∧
      ∀ g : GL (Fin 2) (ZMod 5), Pres (rho g) IR IR ↔
        ((g : Matrix (Fin 2) (Fin 2) (ZMod 5)).det = 1 ∨
          (g : Matrix (Fin 2) (Fin 2) (ZMod 5)).det = -1) :=
  ⟨⟨glEquiv⟩, ker_rho, range_rho, rho_pres_iff⟩

end BiIco

end Grothendieck.Folder83Icosahedron
