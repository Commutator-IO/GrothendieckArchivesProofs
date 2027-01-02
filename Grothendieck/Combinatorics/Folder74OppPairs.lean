/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.Combinatorics.Folder74Hexagons
import Grothendieck.Attr
import LeanPool.TwentySevenLines.OppositePairs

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
* lean-pool, `LeanPool.TwentySevenLines` (the proofs taken from there)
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

theorem opp_ne {τ σ : Finset (Fin 27)} (hτ : τ ∈ triads) (h : Opp τ σ) : τ ≠ σ :=
  LeanPool.TwentySevenLines.Opposite.ne hτ h

theorem below_eq {τ σ : Finset (Fin 27)} (hτ : τ ∈ triads) (hσ : σ ∈ triads) (ho : Opp τ σ)
    (hu : ∀ σ', σ' ∈ triads ∧ Opp τ σ' → σ' = σ) :
    triaP.filter (τ ∈ ·) = {{τ, σ}} :=
  LeanPool.TwentySevenLines.oppositePairs_filter_mem hτ hσ ho hu

/-- **Page 72.** `Tria'`, the set of the pairs of opposite triads, has `360` elements; every triad
lies in exactly one of them. -/
@[montpellier "74, 72"]
theorem page72_tria' : triaP.card = 360 ∧ ∀ τ ∈ triads, (triaP.filter (τ ∈ ·)).card = 1 :=
  LeanPool.TwentySevenLines.card_oppositePairs

end Grothendieck.Folder74OppPairs
