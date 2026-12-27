/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.Combinatorics.Folder74Counts
import Grothendieck.Attr

/-!
# Folder 74: no band of three squares, prisms and cubes (page 135)

On the graph of the 27 lines: there is no « bande de trois carrés », that is no eight lines
`a, a', a'', a'''` and `b, b', b'', b'''` whose links are exactly those of a ladder with three
rungs-squares; hence no pentagonal or hexagonal prism, while there are cubes.

## Main results

* `page135_band`: no eight lines (distinct or not) have the links of the ladder `lad`.
* `page135_prisms`: no induced prism over a pentagon or a hexagon.
* `page135_cube`: an induced cube exists.

## Implementation notes

The statement is checked by the kernel for `a ∈ τ₀`, by a search pruned at each step
(`band_core`); every line lies in a triad, and the triads are permuted transitively
(`triad_transitive`), which moves the first line into `τ₀`. The argument of the page (the third
vertices of triangles on the rungs) is partly illegible and is not followed.

## References

* A. Grothendieck, folder 74, p. 135; modernised reading `transcripts/74/74.modern.tex`
-/

@[expose] public section

namespace Grothendieck.Folder74Bands

open Function Folder69 Folder69Skew Folder74Lines Folder74Counts

/-- The ladder with three squares: `0, 1, 2, 3` above, `4, 5, 6, 7` below, the rungs `i, i + 4`. -/
def lad (i j : Fin 8) : Bool :=
  (i.val / 4 == j.val / 4 && (i.val % 4 + 1 == j.val % 4 || j.val % 4 + 1 == i.val % 4)) ||
    (i.val % 4 == j.val % 4 && i.val != j.val)

set_option synthInstance.maxSize 1024 in
theorem band_core : ∀ a ∈ τ₀, ∀ b, mt a b = true → ∀ x1, (mt a x1 && !mt b x1) = true →
    ∀ x5, (mt b x5 && mt x1 x5 && !mt a x5) = true →
    ∀ x2, (mt x1 x2 && !mt a x2 && !mt b x2 && !mt x5 x2) = true →
    ∀ x6, (mt x5 x6 && mt x2 x6 && !mt a x6 && !mt b x6 && !mt x1 x6) = true →
    ∀ x3, (mt x2 x3 && !mt a x3 && !mt b x3 && !mt x1 x3 && !mt x5 x3 && !mt x6 x3) = true →
    ∀ x7, (mt x6 x7 && mt x3 x7 && !mt a x7 && !mt b x7 && !mt x1 x7 && !mt x5 x7 &&
      !mt x2 x7) = true → False := by
  decide +kernel

theorem exists_triad (x : Fin 27) : ∃ y z : Fin 27, ({x, y, z} : Finset (Fin 27)).card = 3 ∧
    ∀ p ∈ ({x, y, z} : Finset (Fin 27)), ∀ q ∈ ({x, y, z} : Finset (Fin 27)), ¬ C.Adj p q := by
  revert x
  decide +kernel

theorem exists_τ₀ (x : Fin 27) : ∃ h : C ≃g C, ∃ y ∈ τ₀, x = h y := by
  obtain ⟨y, z, h3, h⟩ := exists_triad x
  obtain ⟨g, e⟩ := triad_transitive (mem_triads.2 ⟨h3, h⟩)
  have hx : x ∈ τ₀.image g := e ▸ Finset.mem_insert_self _ _
  obtain ⟨y', hy', rfl⟩ := Finset.mem_image.1 hx
  exact ⟨g, y', hy', rfl⟩

/-- **Page 135.** « Une bande de trois carrés » does not exist: no eight lines `v 0, …, v 7` are
linked exactly as the vertices of the ladder `lad` (even allowing repetitions). -/
@[montpellier "74, 135"]
theorem page135_band : ¬ ∃ v : Fin 8 → Fin 27, ∀ i j, C.Adj (v i) (v j) ↔ lad i j = true := by
  rintro ⟨v, hv⟩
  obtain ⟨h, y, hy, e⟩ := exists_τ₀ (v 0)
  set w : Fin 8 → Fin 27 := fun i => h.symm (v i) with hw_def
  have hw : ∀ i j, C.Adj (w i) (w j) ↔ lad i j = true := fun i j => by
    rw [hw_def, h.symm.map_adj_iff]
    exact hv i j
  have A : ∀ i j, lad i j = true → mt (w i) (w j) = true := fun i j hl =>
    (adj_iff _ _).1 ((hw i j).2 hl)
  have N : ∀ i j, lad i j = false → mt (w i) (w j) = false := fun i j hl =>
    Bool.eq_false_iff.2 fun e' => by
      have := (hw i j).1 ((adj_iff _ _).2 e')
      rw [hl] at this
      exact Bool.noConfusion this
  have h0 : w 0 = y := by
    rw [hw_def]
    simp only [e, RelIso.symm_apply_apply]
  exact band_core (w 0) (h0 ▸ hy) (w 4) (A 0 4 rfl) (w 1)
    (by rw [A 0 1 rfl, N 4 1 rfl]; rfl) (w 5)
    (by rw [A 4 5 rfl, A 1 5 rfl, N 0 5 rfl]; rfl) (w 2)
    (by rw [A 1 2 rfl, N 0 2 rfl, N 4 2 rfl, N 5 2 rfl]; rfl) (w 6)
    (by rw [A 5 6 rfl, A 2 6 rfl, N 0 6 rfl, N 4 6 rfl, N 1 6 rfl]; rfl) (w 3)
    (by rw [A 2 3 rfl, N 0 3 rfl, N 4 3 rfl, N 1 3 rfl, N 5 3 rfl, N 6 3 rfl]; rfl) (w 7)
    (by rw [A 6 7 rfl, A 3 7 rfl, N 0 7 rfl, N 4 7 rfl, N 1 7 rfl, N 5 7 rfl, N 2 7 rfl]; rfl)

/-- The prism over the `n`-gon: two `n`-cycles joined by the rungs `(0, i)`, `(1, i)`. -/
def prism (n : ℕ) [NeZero n] (p q : Fin 2 × Fin n) : Bool :=
  (p.1 == q.1 && (p.2 + 1 == q.2 || q.2 + 1 == p.2)) || (p.1 != q.1 && p.2 == q.2)

/-- Three consecutive squares of the prism over the `n`-gon. -/
def inPrism (n : ℕ) [NeZero n] (i : Fin 8) : Fin 2 × Fin n :=
  (Fin.ofNat 2 (i.val / 4), Fin.ofNat n (i.val % 4))

theorem prism_lad5 : ∀ i j, prism 5 (inPrism 5 i) (inPrism 5 j) = lad i j := by
  decide

theorem prism_lad6 : ∀ i j, prism 6 (inPrism 6 i) (inPrism 6 j) = lad i j := by
  decide

/-- **Page 135.** « Pas de prismes à base pentagonale et hexagonale »: no lines indexed by the
vertices of the prism over a pentagon or a hexagon are linked exactly as these vertices. -/
@[montpellier "74, 135"]
theorem page135_prisms : (¬ ∃ v : Fin 2 × Fin 5 → Fin 27,
      ∀ p q, C.Adj (v p) (v q) ↔ prism 5 p q = true) ∧
    ¬ ∃ v : Fin 2 × Fin 6 → Fin 27, ∀ p q, C.Adj (v p) (v q) ↔ prism 6 p q = true := by
  refine ⟨fun ⟨v, hv⟩ => page135_band ⟨v ∘ inPrism 5, fun i j => ?_⟩,
    fun ⟨v, hv⟩ => page135_band ⟨v ∘ inPrism 6, fun i j => ?_⟩⟩
  · rw [comp_apply, comp_apply, hv, prism_lad5]
  · rw [comp_apply, comp_apply, hv, prism_lad6]

/-- The cube: the vertices `Fin 8` read as three bits, linked when they differ in one bit. -/
def cube (i j : Fin 8) : Bool := [1, 2, 4].contains (i.val ^^^ j.val)

/-- **Page 135.** « Par contre … prismes à base carrée, i.e. cubes »: eight distinct lines are
linked exactly as the vertices of a cube. -/
@[montpellier "74, 135"]
theorem page135_cube : ∃ v : Fin 8 → Fin 27, Injective v ∧
    ∀ i j, C.Adj (v i) (v j) ↔ cube i j = true := by
  refine ⟨![0, 7, 8, 3, 9, 2, 1, 6], by decide, fun i j => ?_⟩
  rw [adj_iff]
  revert i j
  decide +kernel

end Grothendieck.Folder74Bands
