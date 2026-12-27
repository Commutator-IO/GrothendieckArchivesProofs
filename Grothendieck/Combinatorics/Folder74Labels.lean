/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.Combinatorics.Folder74System
public import Grothendieck.Combinatorics.Folder74Types
import Grothendieck.Attr

/-!
# Folder 74: the 18 triads of the `X_α` labelled by `(i, α)` (page 53)

In the model of p. 52 (`Folder74System.pair52`), for `i ∈ I` and `α ∈ Λ` with `p(i) ≠ α`, `τ i α`
is the set of the pairs `A ∋ i` with `p(A) = Λ ∖ {α}`.

## Main results

* `page53_labels`: `(i, α) ↦ τ i α` is a bijection from the couples with `p(i) ≠ α` onto the
  triads contained in one of the `X_α`.
* `page53_opp`: the triad opposite to `τ i α` is `τ i β`, `β` the third element of `Λ`.
* `page53_linked`: the two triads linked to `τ i α` are `τ j β`, `τ k β`, where `j`, `k` are the
  two other elements of the fibre of `i`.
* `page53_bilie`: the two triads biliées with `τ i α` are `τ j α`, `τ k α`, as the hexagon of
  p. 55 shows; the page repeats `τ j β`, `τ k β` (*sic*).
* `page53_hexagon`: the six `τ i α` with `p(i), α ≠ γ` cover `S ∖ X_γ`.

## References

* A. Grothendieck, folder 74, pp. 52–53; modernised reading `transcripts/74/74.modern.tex`
-/

@[expose] public section

namespace Grothendieck.Folder74Labels

open Function Folder69 Folder69Skew Folder74Lines Folder74Counts Folder74Hexagons Folder74System
  Folder74Types

/-- The triad `τ_{i, α}`: the pairs `A ∋ i` with `p(A) = Λ ∖ {α}`. -/
def τ (i : Fin 9) (α : Fin 3) : Finset (Fin 27) :=
  Finset.univ.filter fun x => (pair52 x).1 / 3 ≠ α.val ∧ (pair52 x).2 / 3 ≠ α.val ∧
    (i.val = (pair52 x).1 ∨ i.val = (pair52 x).2)

/-- The fibre `p(i)` of `i`. -/
def p (i : Fin 9) : Fin 3 := Fin.ofNat 3 (i.val / 3)

/-- The two other elements of the fibre of `i`. -/
def o1 (i : Fin 9) : Fin 9 := Fin.ofNat 9 (3 * (i.val / 3) + (i.val + 1) % 3)

/-- The two other elements of the fibre of `i`. -/
def o2 (i : Fin 9) : Fin 9 := Fin.ofNat 9 (3 * (i.val / 3) + (i.val + 2) % 3)

/-- The third element of `Λ`. -/
def third (a b : Fin 3) : Fin 3 := Fin.ofNat 3 (3 - a.val - b.val)

instance (σ σ' : Finset (Fin 27)) : Decidable (Opp σ σ') := by
  unfold Opp
  infer_instance

theorem labels_core : ∀ i α, p i ≠ α → τ i α ∈ triads ∧ τ i α ⊆ Xm α := by
  decide +kernel

theorem labels_inj : ∀ i α j β, p i ≠ α → p j ≠ β → τ i α = τ j β → i = j ∧ α = β := by
  decide +kernel

set_option synthInstance.maxSize 1024 in
theorem surj_core : ∀ α, ∀ a ∈ Xm α, ∀ b ∈ Xm α, ∀ c ∈ Xm α,
    ({a, b, c} : Finset (Fin 27)).card = 3 →
    (∀ x ∈ ({a, b, c} : Finset (Fin 27)), ∀ y ∈ ({a, b, c} : Finset (Fin 27)), ¬ C.Adj x y) →
    ∃ i, p i ≠ α ∧ ({a, b, c} : Finset (Fin 27)) = τ i α := by
  decide +kernel

theorem three_sub {σ X : Finset (Fin 27)} (h3 : σ.card = 3) (hX : σ ⊆ X) :
    ∃ a ∈ X, ∃ b ∈ X, ∃ c ∈ X, ({a, b, c} : Finset (Fin 27)).card = 3 ∧ σ = {a, b, c} := by
  obtain ⟨a, b, c, -, -, -, rfl⟩ := Finset.card_eq_three.1 h3
  exact ⟨a, hX (Finset.mem_insert_self _ _), b, hX (by simp only [Finset.mem_insert,
    Finset.mem_singleton, true_or, or_true]), c, hX (by simp only [Finset.mem_insert,
    Finset.mem_singleton, or_true]), h3, rfl⟩

theorem labels_surj {σ : Finset (Fin 27)} (hσ : σ ∈ triads) (h : ∃ α, σ ⊆ Xm α) :
    ∃ i α, p i ≠ α ∧ σ = τ i α := by
  obtain ⟨α, hα⟩ := h
  obtain ⟨a, ha, b, hb, c, hc, h3, rfl⟩ := three_sub (mem_triads.1 hσ).1 hα
  obtain ⟨i, hi, e⟩ := surj_core α a ha b hb c hc h3 (mem_triads.1 hσ).2
  exact ⟨i, α, hi, e⟩

/-- **Page 53, (13).** The 18 triads contained in one of the `X_α` are in bijection with the
couples `(i, α)`, `p(i) ≠ α`, by `(i, α) ↦ τ_{i, α} ⊂ X_α`. -/
@[montpellier "74, 53"]
theorem page53_labels : Bijective fun c : {c : Fin 9 × Fin 3 // p c.1 ≠ c.2} =>
    (⟨τ c.val.1 c.val.2, (labels_core _ _ c.property).1,
      ⟨_, (labels_core _ _ c.property).2⟩⟩ : {σ // σ ∈ triads ∧ ∃ α, σ ⊆ Xm α}) := by
  refine ⟨fun c d e => ?_, fun σ => ?_⟩
  · have h := labels_inj _ _ _ _ c.property d.property (congrArg Subtype.val e)
    exact Subtype.ext (Prod.ext h.1 h.2)
  · obtain ⟨i, α, h, e⟩ := labels_surj σ.property.1 σ.property.2
    exact ⟨⟨(i, α), h⟩, Subtype.ext e.symm⟩

/-- **Page 53.** The triad opposite to `τ_{i, α}` is `τ_{i, β}`, `β` the other element of
`Λ ∖ {p(i)}`. -/
@[montpellier "74, 53"]
theorem page53_opp : ∀ i α, p i ≠ α → Opp (τ i α) (τ i (third (p i) α)) := by
  decide +kernel

set_option synthInstance.maxSize 1024 in
theorem linked_core : ∀ i α, p i ≠ α → ∀ a ∈ Lset (τ i α), ∀ b ∈ Lset (τ i α),
    ∀ c ∈ Lset (τ i α), ({a, b, c} : Finset (Fin 27)).card = 3 →
    (Linked (τ i α) {a, b, c} ↔ ({a, b, c} : Finset (Fin 27)) = τ (o1 i) (third (p i) α) ∨
      ({a, b, c} : Finset (Fin 27)) = τ (o2 i) (third (p i) α)) := by
  decide +kernel

theorem linked_yes : ∀ i α, p i ≠ α → Linked (τ i α) (τ (o1 i) (third (p i) α)) ∧
    Linked (τ i α) (τ (o2 i) (third (p i) α)) := by
  decide +kernel

set_option synthInstance.maxSize 1024 in
theorem bilie_core : ∀ i α, p i ≠ α → ∀ a ∈ lev2 (τ i α), ∀ b ∈ lev2 (τ i α),
    ∀ c ∈ lev2 (τ i α), ({a, b, c} : Finset (Fin 27)).card = 3 →
    (BidB (τ i α) {a, b, c} ↔ ({a, b, c} : Finset (Fin 27)) = τ (o1 i) α ∨
      ({a, b, c} : Finset (Fin 27)) = τ (o2 i) α) := by
  decide +kernel

theorem bilie_yes : ∀ i α, p i ≠ α → BidB (τ i α) (τ (o1 i) α) ∧ BidB (τ i α) (τ (o2 i) α) := by
  decide +kernel

theorem sub_Lset {τ σ : Finset (Fin 27)} (h : Linked τ σ) : σ ⊆ Lset τ := fun x hx =>
  Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.disjoint_right.1 h.1 hx, fun y hy =>
    h.2 x (Finset.mem_union_right _ hx) y (Finset.mem_union_left _ hy)⟩

theorem sub_lev2 {τ σ : Finset (Fin 27)} (hτ : τ.card = 3) (h : BidB τ σ) : σ ⊆ lev2 τ :=
  fun x hx => by
    have h1 := h.2.2.2.2 x hx
    have hs := Finset.card_filter_add_card_filter_not (s := τ) (C.Adj x)
    have e : (τ.filter fun y => ¬ C.Adj y x) = τ.filter fun y => ¬ C.Adj x y :=
      Finset.filter_congr fun y _ => not_congr (C.adj_comm y x)
    rw [e] at h1
    rw [h1, hτ] at hs
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.disjoint_right.1 h.1 hx, by omega⟩

/-- **Page 53.** The two triads linked to `τ_{i, α}` are `τ_{j, β}`, `τ_{k, β}`, where `j`, `k`
are the two other elements of the fibre of `i` and `β` the third element of `Λ`. -/
@[montpellier "74, 53"]
theorem page53_linked {i : Fin 9} {α : Fin 3} (h : p i ≠ α) {σ : Finset (Fin 27)}
    (hσ : σ ∈ triads) : Linked (τ i α) σ ↔
      σ = τ (o1 i) (third (p i) α) ∨ σ = τ (o2 i) (third (p i) α) := by
  refine ⟨fun hl => ?_, fun e => ?_⟩
  · obtain ⟨a, ha, b, hb, c, hc, h3, rfl⟩ := three_sub (mem_triads.1 hσ).1 (sub_Lset hl)
    exact (linked_core i α h a ha b hb c hc h3).1 hl
  · rcases e with rfl | rfl
    exacts [(linked_yes i α h).1, (linked_yes i α h).2]

/-- **Page 53.** The two triads biliées with `τ_{i, α}` are `τ_{j, α}`, `τ_{k, α}`, as the hexagon
of p. 55 shows; the page writes `τ_{j, β}`, `τ_{k, β}` again (the linked ones). -/
@[montpellier "74, 53"]
theorem page53_bilie {i : Fin 9} {α : Fin 3} (h : p i ≠ α) {σ : Finset (Fin 27)}
    (hσ : σ ∈ triads) : Bidisc C (τ i α) σ ↔ σ = τ (o1 i) α ∨ σ = τ (o2 i) α := by
  rw [bidisc_iff]
  refine ⟨fun hl => ?_, fun e => ?_⟩
  · obtain ⟨a, ha, b, hb, c, hc, h3, rfl⟩ :=
      three_sub (mem_triads.1 hσ).1 (sub_lev2 (mem_triads.1 (labels_core i α h).1).1 hl)
    exact (bilie_core i α h a ha b hb c hc h3).1 hl
  · rcases e with rfl | rfl
    exacts [(bilie_yes i α h).1, (bilie_yes i α h).2]

/-- **Page 53.** The six triads `τ_{i, α}` with `p(i) ≠ γ`, `α ≠ γ` (and `p(i) ≠ α`) cover
the complement of `X_γ`: the hexagons of these triads correspond to `Λ`. -/
@[montpellier "74, 53"]
theorem page53_hexagon : ∀ γ : Fin 3,
    ((Finset.univ.filter fun c : Fin 9 × Fin 3 => p c.1 ≠ c.2 ∧ p c.1 ≠ γ ∧ c.2 ≠ γ).biUnion
      fun c => τ c.1 c.2) = Finset.univ \ Xm γ := by
  decide +kernel

end Grothendieck.Folder74Labels
