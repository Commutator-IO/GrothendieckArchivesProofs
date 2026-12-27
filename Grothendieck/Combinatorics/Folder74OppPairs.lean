/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.Combinatorics.Folder74Hexagons
import Grothendieck.Attr

/-!
# Folder 74: the 360 pairs of opposite triads (page 72)

`Tria'` is the set of the pairs `{τ, τ̄}` of opposite triads (« paires de triades opposées »).

## Main results

* `page72_tria'`: there are `360` of them; each triad lies in exactly one.

## Implementation notes

Double counting of the triads in the pairs, with the unique opposite triad of
`Folder74Hexagons.page46_2`.

## References

* A. Grothendieck, folder 74, p. 72; modernised reading `transcripts/74/74.modern.tex`
-/

@[expose] public section

namespace Grothendieck.Folder74OppPairs

open Function Folder69 Folder74Lines Folder74Counts Folder74Hexagons

instance (σ σ' : Finset (Fin 27)) : Decidable (Opp σ σ') := by
  unfold Opp
  infer_instance

/-- `Tria'`: the pairs of opposite triads. -/
def triaP : Finset (Finset (Finset (Fin 27))) :=
  (triads.powersetCard 2).filter fun P => ∀ τ ∈ P, ∀ σ ∈ P, τ ≠ σ → Opp τ σ

theorem opp_symm {τ σ : Finset (Fin 27)} (h : Opp τ σ) : Opp σ τ :=
  fun x hx y hy => (h y hy x hx).symm

theorem opp_ne {τ σ : Finset (Fin 27)} (hτ : τ ∈ triads) (h : Opp τ σ) : τ ≠ σ := by
  rintro rfl
  obtain ⟨x, hx⟩ : τ.Nonempty := Finset.card_pos.1 (by rw [(mem_triads.1 hτ).1]; omega)
  exact C.irrefl (h x hx x hx)

theorem below_eq {τ σ : Finset (Fin 27)} (hτ : τ ∈ triads) (hσ : σ ∈ triads) (ho : Opp τ σ)
    (hu : ∀ σ', σ' ∈ triads ∧ Opp τ σ' → σ' = σ) :
    triaP.filter (τ ∈ ·) = {{τ, σ}} := by
  ext P
  rw [Finset.mem_filter, Finset.mem_singleton, triaP, Finset.mem_filter, Finset.mem_powersetCard]
  constructor
  · rintro ⟨⟨⟨hP, h2⟩, hopp⟩, hτP⟩
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 h2
    rcases Finset.mem_insert.1 hτP with rfl | hb
    · rw [hu b ⟨hP (by simp only [Finset.mem_insert, Finset.mem_singleton, or_true]),
        hopp _ (Finset.mem_insert_self _ _) b (by simp only [Finset.mem_insert,
          Finset.mem_singleton, or_true]) hab⟩]
    · rw [Finset.mem_singleton] at hb
      subst hb
      rw [hu a ⟨hP (Finset.mem_insert_self _ _), opp_symm (hopp a (Finset.mem_insert_self _ _) τ
        (by simp only [Finset.mem_insert, Finset.mem_singleton, or_true]) hab)⟩,
        Finset.pair_comm]
  · rintro rfl
    have hne := opp_ne hτ ho
    refine ⟨⟨⟨fun x hx => ?_, Finset.card_pair hne⟩, fun a ha b hb hab => ?_⟩,
      Finset.mem_insert_self _ _⟩
    · rcases Finset.mem_insert.1 hx with rfl | hx
      · exact hτ
      · rw [Finset.mem_singleton.1 hx]
        exact hσ
    · simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      exacts [absurd rfl hab, ho, opp_symm ho, absurd rfl hab]

/-- **Page 72.** `Tria'`, the set of the pairs of opposite triads, has `360` elements; every triad
lies in exactly one of them. -/
@[montpellier "74, 72"]
theorem page72_tria' : triaP.card = 360 ∧ ∀ τ ∈ triads, (triaP.filter (τ ∈ ·)).card = 1 := by
  have hn : ∀ τ ∈ triads, (triaP.filter (τ ∈ ·)).card = 1 := fun τ hτ => by
    obtain ⟨σ, ⟨hσ, ho⟩, hu⟩ := (page46_2.2 τ hτ)
    rw [below_eq hτ hσ ho hu, Finset.card_singleton]
  refine ⟨?_, hn⟩
  have h := Finset.card_mul_eq_card_mul (s := triaP) (t := triads) (r := fun P τ => τ ∈ P)
    (m := 2) (n := 1) (fun P hP => ?_) (fun τ hτ => hn τ hτ)
  · rw [card_triads] at h
    omega
  · rw [triaP, Finset.mem_filter, Finset.mem_powersetCard] at hP
    rw [Finset.bipartiteAbove, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hP.1.1, hP.1.2]

end Grothendieck.Folder74OppPairs
