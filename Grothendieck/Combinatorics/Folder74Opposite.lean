/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Prod
import Grothendieck.Attr

/-!
# Folder 74: the opposite graph, products and coproducts of graphs (pages 86–87)

The product of p. 86 (`x`, `y` linked iff they differ in one coordinate, where they are linked)
is Mathlib's box product `G □ H`; the opposite graph `Γ°` is the complement `Gᶜ`; the coproduct
is defined by `Γ° = ∏ Γᵢ°`, here for two factors (`coprod`).

## Main results

* `page86_opposition`: opposition is an involution, without fixed point when there are at least
  two vertices.
* `page86_margin`: `(Γ₁ × Γ₂)° = Γ₁° ×° Γ₂°`.
* `page87_doublets`, `page87_segments`: the coproduct of two doublets is the sum of two segments
  (the two diagonals of the square), the product of two segments is the square, and their
  coproduct is the complete graph on four vertices.

## References

* A. Grothendieck, folder 74, pp. 86–87; modernised reading `transcripts/74/74.modern.tex`
-/

@[expose] public section

namespace Grothendieck.Folder74Opposite

open SimpleGraph

variable {V W : Type*}

/-- **Page 86.** The coproduct `Γ₁ ×° Γ₂` of two graphs: `(Γ₁ ×° Γ₂)° = Γ₁° × Γ₂°`. -/
def coprod (G : SimpleGraph V) (H : SimpleGraph W) : SimpleGraph (V × W) := (Gᶜ □ Hᶜ)ᶜ

/-- **Page 86, NB.** Opposition (passing to the complement in `𝔓₂(Γ)`) is an involution on the
graph structures, without fixed point when `card Γ ≥ 2`. -/
@[montpellier "74, 86"]
theorem page86_opposition : (∀ G : SimpleGraph V, Gᶜᶜ = G) ∧
    (Nontrivial V → ∀ G : SimpleGraph V, Gᶜ ≠ G) := by
  refine ⟨compl_compl, fun _ G e => ?_⟩
  obtain ⟨x, y, hxy⟩ := exists_pair_ne V
  have h := congrArg (fun K : SimpleGraph V => K.Adj x y) e
  simp only [compl_adj, eq_iff_iff] at h
  by_cases hG : G.Adj x y
  · exact (h.2 hG).2 hG
  · exact hG (h.1 ⟨hxy, hG⟩)

/-- **Page 86, margin.** `(∏ Γᵢ)° = ∏° Γᵢ°`, for two factors. -/
@[montpellier "74, 86"]
theorem page86_margin (G : SimpleGraph V) (H : SimpleGraph W) :
    (G □ H)ᶜ = coprod Gᶜ Hᶜ := by
  rw [coprod, compl_compl, compl_compl]

/-- **Page 87.** The coproduct of two doublets `{a, b}`, `{a', b'}` (discrete graphs on two
vertices) links `(x, x')` and `(y, y')` iff `x ≠ y` and `x' ≠ y'`: the two diagonals of the square
drawn. -/
@[montpellier "74, 87"]
theorem page87_doublets : ∀ x y : Fin 2 × Fin 2,
    (coprod (⊥ : SimpleGraph (Fin 2)) (⊥ : SimpleGraph (Fin 2))).Adj x y ↔
      x.1 ≠ y.1 ∧ x.2 ≠ y.2 := by
  intro x y
  simp only [coprod, compl_adj, boxProd_adj, bot_adj, not_false_eq_true, and_true]
  revert x y
  decide

/-- **Page 87.** For two segments (complete graphs on two vertices): their product is the square
(`(x, x')`, `(y, y')` linked iff they differ in exactly one coordinate), and their coproduct is
the complete graph on four vertices; the square drawn under « coproduit » is the product. -/
@[montpellier "74, 87"]
theorem page87_segments : (∀ x y : Fin 2 × Fin 2, ((⊤ : SimpleGraph (Fin 2)) □ ⊤).Adj x y ↔
      (x.1 ≠ y.1 ∧ x.2 = y.2 ∨ x.1 = y.1 ∧ x.2 ≠ y.2)) ∧
    coprod (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 2)) =
      (⊤ : SimpleGraph (Fin 2 × Fin 2)) := by
  refine ⟨fun x y => ?_, ?_⟩
  · simp only [boxProd_adj, top_adj]
    revert x y
    decide
  · ext x y
    simp only [coprod, compl_adj, boxProd_adj, top_adj]
    revert x y
    decide

end Grothendieck.Folder74Opposite
