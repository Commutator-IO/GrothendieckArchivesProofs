/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Algebra.Ring.Int.Defs
import Grothendieck.Attr

/-!
# Folder 133: the score of a game of go (pages 29–33)

Folder 133 of the Montpellier archive, pages 29–33 (transcription
`transcripts/133/batch-02.fr.tex`; the second transcription has no page of this run; modernised
reading `transcripts/133/133.modern.tex`, section IV). Five pages in his hand on the game of go:
the bookkeeping between the count by territory and prisoners and the count by stones and
territory, and a rule saying which player plays last.

## Setting (p. 29)

On a `ν × ν` board black plays `N` moves and white `N'`, `ε = N - N'` (`0` if white plays last).
At the end `P`, `P'` stones of each colour are on the board, `Q`, `Q'` stones of each colour have
been taken, `T`, `T'` are the territories, so `N = P + Q`, `N' = P' + Q'`, and every point is a
stone or territory, `P + P' + T + T' = ν²`. The scores are `S = Q' + T`, `S' = Q + T'`, and
`D = S - S'`. Everything is in `ℤ`.

## Main results

* `go_score` (p. 29): `D = (Q' - Q) + (T - T') = (P - P') + (T - T') - ε`,
  `D + ν² = 2(P + T) - ε`, and the two boxed formulas `D = 2(P + T) - ν² - ε`,
  `D' = 2(P' + T') - ν² + ε` with `D' = -D`.
* `go_score_slip`, `go_score_slip_iff` (p. 29, against the page): the intermediate
  « `ν² - D' = 2(P' + T') + ε` » holds only when `D = 0`; a position with `D = 3` refutes it.
  `go_score_slip_corrected`: `ν² + D' = 2(P' + T') + ε`.
* `go_settled` (p. 30): in a settled position with `n = n'`, `d = 2(p + t) - ν²`, and `D = d - ε`
  when `p + t = P + T`.
* `blackLast_iff` (p. 33): if, from the settled position with black to move, black has `a` moves
  left and white `b`, and the game stops when the player to move has none, black plays last
  if and only if `b < a`. With `a = t - 2ρ`, `b = t' - 2ρ'` this is the page's rule. That each side
  only fills its own territory down to two eyes per group is the modernised reading's hypothesis,
  not the page's.
-/

@[expose] public section

namespace Grothendieck.Folder133

/-- **Page 29.** The bookkeeping of the two counts, and the two boxed formulas. -/
@[montpellier "133, 29"]
theorem go_score {ν N N' P P' Q Q' T T' ε S S' D : ℤ} (hN : N = P + Q) (hN' : N' = P' + Q')
    (hε : ε = N - N') (hboard : P + P' + T + T' = ν ^ 2) (hS : S = Q' + T) (hS' : S' = Q + T')
    (hD : D = S - S') :
    D = (Q' - Q) + (T - T') ∧ D = (P - P') + (T - T') - ε ∧ D + ν ^ 2 = 2 * (P + T) - ε ∧
      D = 2 * (P + T) - ν ^ 2 - ε ∧ -D = 2 * (P' + T') - ν ^ 2 + ε := by
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- Under the hypotheses of p. 29, the page's « `ν² - D' = 2(P' + T') + ε` » (`D' = -D`) holds
exactly when `D = 0`. -/
theorem go_score_slip_iff {ν N N' P P' Q Q' T T' ε S S' D : ℤ} (hN : N = P + Q)
    (hN' : N' = P' + Q') (hε : ε = N - N') (hboard : P + P' + T + T' = ν ^ 2) (hS : S = Q' + T)
    (hS' : S' = Q + T') (hD : D = S - S') :
    ν ^ 2 - (-D) = 2 * (P' + T') + ε ↔ D = 0 := by
  constructor <;> intro h <;> linarith

/-- **Page 29, against the page.** « `ν² - D' = 2(P' + T') + ε` » fails: on a `2 × 2` board,
black with two stones and two points of territory, one white stone taken, black playing last
(`ε = 1`), gives `D = 3`, `ν² - D' = 7` and `2(P' + T') + ε = 1`. -/
@[montpellier "133, 29"]
theorem go_score_slip :
    ∃ ν N N' P P' Q Q' T T' ε S S' D : ℤ, N = P + Q ∧ N' = P' + Q' ∧ ε = N - N' ∧
      P + P' + T + T' = ν ^ 2 ∧ S = Q' + T ∧ S' = Q + T' ∧ D = S - S' ∧ (ε = 0 ∨ ε = 1) ∧
      ν ^ 2 - (-D) ≠ 2 * (P' + T') + ε :=
  ⟨2, 2, 1, 2, 0, 0, 1, 2, 0, 1, 3, 0, 3, by decide⟩

/-- **Page 29, corrected.** `ν² + D' = 2(P' + T') + ε`. -/
theorem go_score_slip_corrected {ν N N' P P' Q Q' T T' ε S S' D : ℤ} (hN : N = P + Q)
    (hN' : N' = P' + Q') (hε : ε = N - N') (hboard : P + P' + T + T' = ν ^ 2) (hS : S = Q' + T)
    (hS' : S' = Q + T') (hD : D = S - S') : ν ^ 2 + (-D) = 2 * (P' + T') + ε := by
  linarith

/-- **Page 30.** In the settled position, `n = p + q = n' = p' + q'`, `s = t + q'`, `s' = t' + q`,
`d = s - s'`, and the board is full: `d = (t - t') + (p - p') = 2(p + t) - ν²`; and `D = d - ε`
when `p + t = P + T` (« NB `p + t = P + T` »), the notation of p. 29 being in force. -/
@[montpellier "133, 30"]
theorem go_settled {ν n n' p p' q q' t t' s s' d : ℤ} (hn : n = p + q) (hn' : n' = p' + q')
    (hnn : n = n') (hboard : p + p' + t + t' = ν ^ 2) (hs : s = t + q') (hs' : s' = t' + q)
    (hd : d = s - s') :
    d = (t - t') + (p - p') ∧ d = 2 * (p + t) - ν ^ 2 ∧
      ∀ {N N' P P' Q Q' T T' ε S S' D : ℤ}, N = P + Q → N' = P' + Q' → ε = N - N' →
        P + P' + T + T' = ν ^ 2 → S = Q' + T → S' = Q + T' → D = S - S' → p + t = P + T →
          D = d - ε := by
  refine ⟨by linarith, by linarith, fun hN hN' hε hb hS hS' hD hpt => ?_⟩
  linarith

/-- Black to move with `a` moves left, white with `b`; the game stops when the player to move has
none. `blackLast a b` is `true` when black makes the last move, `false` when white does (when
black cannot move at once, white made the last move, before the settled position). -/
def blackLast : ℕ → ℕ → Bool
  | 0, _ => false
  | _ + 1, 0 => true
  | a + 1, b + 1 => blackLast a b

/-- **Page 33.** Black plays last if and only if `b < a`: with `a = t - 2ρ`, `b = t' - 2ρ'`,
« si `t - 2ρ ≤ t' - 2ρ'` alors c'est blanc qui joue le dernier », and black otherwise. -/
@[montpellier "133, 33"]
theorem blackLast_iff (a b : ℕ) : blackLast a b = true ↔ b < a := by
  induction a generalizing b with
  | zero => simp [blackLast]
  | succ a ih =>
    cases b with
    | zero => simp [blackLast]
    | succ b => simp [blackLast, ih]

end Grothendieck.Folder133
