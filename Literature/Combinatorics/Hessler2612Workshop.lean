/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import Grothendieck.Combinatorics.Folder154Positions
public import Grothendieck.Combinatorics.Folder154Transport
import Grothendieck.Attr

/-!
# Hessler, *The Workshop behind the Sketch*: positions close to a pseudo-line, and the half-turn

J. Hessler, *The Workshop behind the Sketch. Grothendieck's pseudo-lines manuscript* (December
2026) is a transcription and a commentary of the dated pages of folder 154. This file proves three
points of the commentary, on statements which Grothendieck leaves without proof, or which the
numbers of his page do not support. The explanations are Hessler's; the model of words, lines
through the same vertex, and the choice between two translations are ours.

* Commentary of page 1, « Is it 4n? »: the supersingular vertex of `𝒳₀` has order `4 nᵢ`, that is
  `4 (n - 1)` for a simple system, and not `4n` as page 1 reads: `card_position`, `four_mul_lt`,
  `four_mul_eq_of_simple`.
* Commentary of page 5: the framed formula `λ(t) = t - (n - 1)` of page 57 is the effect of a
  half-turn, made of `n - 1` exchanges of neighbouring places: `sweep_one`, `turn_marked`,
  `turn_eq`.
* The same: the full turn displaces the polygon by `2 (n - 1)`, so the ramification index is `n`,
  and the polygons do not form a local system on `𝒳₀`, since a turn which shrinks to a point would
  have no effect: `turn_turn_eq`, `lam_sq_pow_eq_one_iff`, `no_extension`, `no_extension_disc`.

## The model

`D` meets the `n` lines at `2n` places, on its two banks, numbered by `ℤ/2n` in cyclic order; `t`
and `t + n` are the same point of `D` on the two banks. A position is recorded by the word
`w : ℤ/2n → L` of the names of the lines, with `w (t + n) = w t`. When `D` sweeps over a vertex of
`Σ`, the lines through this vertex, which occupy consecutive places, are reversed on both banks
(`sweep`); at a double point this is an exchange of two neighbours (`sweep_one`). A half-turn
(`turn`) is the succession of the sweeps over the vertices of `D_i`, the crossing point of `D` and
`D_i` going once along `D_i`; if the vertices carry `k₁, k₂, …` lines other than `D_i`, then
`∑ kⱼ = n - 1`. Lines through the same vertex of `D_i` get the same name (`Grouped`); for a simple
system this is no condition (`grouped_of_simple`).

## Two translations

Names of lines alone do not decide between the two banks: exactly two translations identify them,
`t - (n - 1)` and `t + 1` (`translation_iff`). The formula of the page is the first, the only one
which brings the crossing point with `D_i`, followed along the way, back to its place
(`existsUnique_translation`). The word gives names of lines, not points. On the double covering of
the plane, a crossing point which goes once along `D_i` arrives at the opposite point, that is on
the other bank. So the formula supposes that the positions before and after the half-turn, on each
side of `D_i`, are identified with an exchange of the banks; identified point by point, they give
`t + 1`. The full turn does not depend on this.

## What is not proved

The words are a model of the positions close to `D_i`; that a topological pseudo-line close to
`D_i` gives these words is not proved. Neither is the fact that a small circuit around the
supersingular vertex of `𝒳₀` is the full turn: it is the hypothesis `hg` of `no_extension`.

The declarations keep the namespaces of the files on folder 154, where they were first placed.

## References

* J. Hessler, *The Workshop behind the Sketch*, December 2026, commentaries of pages 1 and 5
* A. Grothendieck, Folder 154, pp. 1, 3, 6, 55, 57 (reading `transcripts/154/154.modern.tex`)
-/

@[expose] public section

namespace Grothendieck.Folder154Positions

/-! ## The order of the supersingular vertex of `𝒳₀` -/

section Order

variable {m : ℕ}

/-- `4m` positions in all: the order of the supersingular vertex of `𝒳₀`. -/
@[montpellier "154, 1"]
theorem card_position (m : ℕ) [NeZero m] : Fintype.card (ZMod (4 * m)) = 4 * m := ZMod.card _

/-- If the `m` vertices of `D_i` have orders `ν j ≥ 2` and carry together the `n - 1` other lines,
the number `4m` of positions close to `D_i` is less than `4n`. As read, page 1 writes that the
supersingular vertices of `𝒳₀` are of order `4n`. -/
@[montpellier "154, 1"]
theorem four_mul_lt {n : ℕ} (ν : Fin m → ℕ) (h2 : ∀ j, 2 ≤ ν j) (hs : ∑ j, (ν j - 1) + 1 = n) :
    4 * m < 4 * n := by
  have : ∑ _j : Fin m, 1 ≤ ∑ j, (ν j - 1) :=
    Finset.sum_le_sum fun j _ => by have := h2 j; omega
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at this
  omega

/-- When all the vertices of `D_i` are double, `m = n - 1` and the order is `4 (n - 1)`. -/
@[montpellier "154, 1"]
theorem four_mul_eq_of_simple {n : ℕ} (ν : Fin m → ℕ) (h2 : ∀ j, ν j = 2)
    (hs : ∑ j, (ν j - 1) + 1 = n) : 4 * m = 4 * (n - 1) := by
  simp only [h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hs
  omega

end Order

end Grothendieck.Folder154Positions

namespace Grothendieck.Folder154Transport

open DihedralGroup

/-! ## Words on the two banks, and sweeping over a vertex -/

section Words

variable {n : ℕ} {L : Type*}

/-- `D` sweeps over a vertex where `k + 1` lines meet, met by `D` at the places `a, …, a + k`: the
order of these lines along `D` is reversed, on both banks (`t` and `t + n`). -/
@[montpellier "154, 57"]
def sweep (a : ZMod (2 * n)) (k : ℕ) (w : ZMod (2 * n) → L) (t : ZMod (2 * n)) : L :=
  if (t - a).val ≤ k ∨ (t - a - n).val ≤ k then w (2 * a + k - t) else w t

/-- The crossing point of `D` with `D_i`, at the place `a`, passes the successive vertices of
`D_i`, which carry `k₁, k₂, …` lines other than `D_i`. -/
@[montpellier "154, 57"]
def turn (ks : List ℕ) (a : ZMod (2 * n)) (w : ZMod (2 * n) → L) : ZMod (2 * n) → L :=
  match ks with
  | [] => w
  | k :: ks => turn ks (a + k) (sweep a k w)

/-- Lines through the same vertex of `D_i` carry the same name in the word `w`. No condition when
every vertex of `D_i` is double (`grouped_of_simple`). -/
def Grouped (ks : List ℕ) (a : ZMod (2 * n)) (w : ZMod (2 * n) → L) : Prop :=
  ∀ l k l', ks = l ++ k :: l' → ∀ i j : ℕ, 1 ≤ i → i ≤ k → 1 ≤ j → j ≤ k →
    w (a + l.sum + i) = w (a + l.sum + j)

theorem grouped_of_simple {ks : List ℕ} (h : ∀ k ∈ ks, k = 1) (a : ZMod (2 * n))
    (w : ZMod (2 * n) → L) : Grouped ks a w := by
  rintro l k l' rfl i j hi hik hj hjk
  have := h k (by simp)
  rw [show i = j by omega]

theorem sub_bank (t : ZMod (2 * n)) : t - n = t + n := by linear_combination -bank n

/-- A sweep keeps the property that both banks carry the same lines. -/
theorem sweep_bank {w : ZMod (2 * n) → L} (hw : ∀ t, w (t + n) = w t) (a : ZMod (2 * n)) (k : ℕ)
    (t : ZMod (2 * n)) : sweep a k w (t + n) = sweep a k w t := by
  have h1 : t + n - a = t - a - n := by linear_combination bank n
  have h2 : t - a - n - n = t - a := by linear_combination -bank n
  have h3 : w (2 * a + k - (t + n)) = w (2 * a + k - t) := by
    rw [← hw]; congr 1; ring
  simp only [sweep, h1, h2, hw, h3, or_comm]

theorem turn_bank {w : ZMod (2 * n) → L} (hw : ∀ t, w (t + n) = w t) (ks : List ℕ)
    (a t : ZMod (2 * n)) : turn ks a w (t + n) = turn ks a w t := by
  induction ks generalizing a w with
  | nil => exact hw t
  | cons k ks ih => exact ih (sweep_bank hw a k) _

theorem natCast_inj {i j : ℕ} (hi : i < 2 * n) (hj : j < 2 * n) :
    (i : ZMod (2 * n)) = j ↔ i = j := by
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj]

theorem val_le_one (hn : 0 < n) (x : ZMod (2 * n)) : x.val ≤ 1 ↔ x = 0 ∨ x = 1 := by
  have : NeZero (2 * n) := ⟨by omega⟩
  have h0 := natCast_inj (n := n) (i := x.val) (j := 0) (ZMod.val_lt x) (by omega)
  have h1 := natCast_inj (n := n) (i := x.val) (j := 1) (ZMod.val_lt x) (by omega)
  rw [ZMod.natCast_zmod_val, Nat.cast_zero] at h0
  rw [ZMod.natCast_zmod_val, Nat.cast_one] at h1
  rw [h0, h1]; omega

/-- Sweeping over a double point exchanges the lines at two neighbouring places. -/
theorem sweep_one (hn : 2 ≤ n) (a : ZMod (2 * n)) (w : ZMod (2 * n) → L) :
    sweep a 1 w = w ∘ (Equiv.swap a (a + 1) * Equiv.swap (a + n) (a + n + 1)) := by
  have h10 : (1 : ZMod (2 * n)) ≠ 0 := by
    simpa using (natCast_inj (n := n) (i := 1) (j := 0) (by omega) (by omega)).not.2 (by omega)
  have hn0 : (n : ZMod (2 * n)) ≠ 0 := by
    simpa using (natCast_inj (n := n) (i := n) (j := 0) (by omega) (by omega)).not.2 (by omega)
  have hn1 : (n : ZMod (2 * n)) ≠ 1 := by
    simpa using (natCast_inj (n := n) (i := n) (j := 1) (by omega) (by omega)).not.2 (by omega)
  have hs0 : (n : ZMod (2 * n)) + 1 ≠ 0 := by
    simpa using (natCast_inj (n := n) (i := n + 1) (j := 0) (by omega) (by omega)).not.2 (by omega)
  funext t
  obtain ⟨x, rfl⟩ : ∃ x, t = a + x := ⟨t - a, by ring⟩
  have e1 : a + x - a = x := by ring
  have e2 : a + x - a - n = 0 ↔ x = n := by rw [e1, sub_eq_zero]
  have e3 : a + x - a - n = 1 ↔ x = n + 1 := by rw [e1, sub_eq_iff_eq_add, add_comm]
  simp only [sweep, val_le_one (show 0 < n by omega), e2, e3, Function.comp_apply,
    Equiv.Perm.mul_apply]
  simp only [e1]
  have f1 : ∀ y z : ZMod (2 * n), a + y = a + z ↔ y = z := fun y z => add_right_inj a
  have f2 : ∀ y : ZMod (2 * n), a + y = a ↔ y = 0 := fun y => add_eq_left
  by_cases h0 : x = 0
  · subst h0
    rw [ite_eq_left (by simp), Equiv.swap_apply_of_ne_of_ne (a := a + n), add_zero,
      Equiv.swap_apply_left]
    · congr 1; push_cast; ring
    · rw [ne_eq, f1]; exact hn0.symm
    · rw [ne_eq, add_assoc, f1]; exact hs0.symm
  by_cases h1 : x = 1
  · subst h1
    rw [ite_eq_left (by simp), Equiv.swap_apply_of_ne_of_ne (a := a + n), Equiv.swap_apply_right]
    · congr 1; push_cast; ring
    · rw [ne_eq, f1]; exact hn1.symm
    · rw [ne_eq, add_assoc, f1]; simpa using hn0
  by_cases h2 : x = n
  · subst h2
    rw [ite_eq_left (by simp), Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne]
    · congr 1; push_cast; linear_combination -bank n
    · rw [ne_eq, add_assoc, f2]; exact hs0
    · rw [ne_eq, add_assoc, f1]; simpa using hn0
  by_cases h3 : x = n + 1
  · subst h3
    rw [ite_eq_left (by simp), ← add_assoc, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne]
    · congr 1; push_cast; linear_combination -bank n
    · rw [ne_eq, f2]; exact hn0
    · rw [ne_eq, f1]; exact hn1
  · rw [ite_eq_right (by tauto), Equiv.swap_apply_of_ne_of_ne (a := a + n),
      Equiv.swap_apply_of_ne_of_ne]
    · rwa [ne_eq, f2]
    · rwa [ne_eq, f1]
    · rwa [ne_eq, f1]
    · rwa [ne_eq, add_assoc, f1]

/-- The crossing point with `D_i` moves from the place `a` to the place `a + ∑ kⱼ`, for every
naming of the crossings. -/
@[montpellier "154, 55"]
theorem turn_marked (ks : List ℕ) (a : ZMod (2 * n)) (w : ZMod (2 * n) → L) :
    turn ks a w (a + ks.sum) = w a := by
  induction ks generalizing a w with
  | nil => simp [turn]
  | cons k ks ih =>
    have h1 : a + ((k :: ks).sum : ℕ) = a + k + ks.sum := by push_cast [List.sum_cons]; ring
    rw [h1, turn, ih, sweep, ite_eq_left]
    · congr 1; ring
    · rw [add_sub_cancel_left]
      exact .inl ((ZMod.val_natCast _ _).trans_le (Nat.mod_le _ _))

theorem turn_concat (ks : List ℕ) (k : ℕ) (a : ZMod (2 * n)) (w : ZMod (2 * n) → L) :
    turn (ks ++ [k]) a w = sweep (a + (ks.sum : ZMod (2 * n))) k (turn ks a w) := by
  induction ks generalizing a w with
  | nil => simp [turn]
  | cons k' ks ih =>
    simp only [List.cons_append, turn, ih, List.sum_cons, Nat.cast_add, add_assoc]

theorem val_le_iff {P S k : ℕ} (hP : P < n) (hS : S + k < n) :
    (((P : ZMod (2 * n)) - S).val ≤ k ∨ ((P : ZMod (2 * n)) - S - n).val ≤ k) ↔
      S ≤ P ∧ P ≤ S + k := by
  rcases le_or_gt S P with h | h
  · have h1 : (P : ZMod (2 * n)) - S = ((P - S : ℕ) : ZMod (2 * n)) := by push_cast [h]; ring
    have h2 : (P : ZMod (2 * n)) - S - n = ((P - S + n : ℕ) : ZMod (2 * n)) := by
      rw [sub_bank]; push_cast [h]; ring
    rw [h2, h1, ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)]
    omega
  · have h2 : (P : ZMod (2 * n)) - S - n = ((n + P - S : ℕ) : ZMod (2 * n)) := by
      rw [sub_bank, Nat.cast_sub (by omega)]; push_cast; ring
    have h1 : (P : ZMod (2 * n)) - S = ((2 * n + P - S : ℕ) : ZMod (2 * n)) := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self]; ring
    rw [h2, h1, ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)]
    omega

/-- The word while the crossing point travels: the places it has passed have received the next
line, those ahead have not changed. -/
theorem turn_apply {w : ZMod (2 * n) → L} (ks : List ℕ) (a : ZMod (2 * n))
    (hs : ks.sum < n) (hg : Grouped ks a w) {P : ℕ} (hP : P < n) :
    turn ks a w (a + P) =
      if P < ks.sum then w (a + P + 1) else if P = ks.sum then w a else w (a + P) := by
  induction ks using List.reverseRecOn generalizing P with
  | nil => rcases Nat.eq_zero_or_pos P with rfl | h <;> simp [turn, Nat.ne_of_gt, *]
  | append_singleton ks k ih =>
    rw [List.sum_append, List.sum_singleton] at hs ⊢
    have hg' : Grouped ks a w := fun l k' l' h => hg l k' (l' ++ [k]) (by simp [h])
    have hb := hg ks k [] rfl
    rw [turn_concat, sweep]
    have e1 : a + P - (a + ks.sum) = (P : ZMod (2 * n)) - ks.sum := by ring
    rw [e1]
    by_cases hc : ks.sum ≤ P ∧ P ≤ ks.sum + k
    · rw [ite_eq_left ((val_le_iff hP hs).2 hc)]
      have e2 : 2 * (a + (ks.sum : ZMod (2 * n))) + k - (a + P) =
          a + ((2 * ks.sum + k - P : ℕ) : ZMod (2 * n)) := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [e2, ih (by omega) hg' (by omega), ite_eq_right (by omega)]
      by_cases hk : P = ks.sum + k
      · rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left hk]
      · rw [ite_eq_right (by omega), ite_eq_left (by omega)]
        have := hb (ks.sum + k - P) (P - ks.sum + 1) (by omega) (by omega) (by omega) (by omega)
        rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_add, Nat.cast_sub hc.1] at this
        rw [Nat.cast_sub (by omega)]
        convert this using 2 <;> push_cast <;> ring
    · rw [ite_eq_right (fun h => hc ((val_le_iff hP hs).1 h)), ih (by omega) hg' hP]
      split_ifs <;> first | rfl | omega

/-- Every place is `a + P` or `a + P + n` with `P < n`. -/
theorem exists_place (hn : 0 < n) (a t : ZMod (2 * n)) :
    ∃ P < n, t = a + (P : ℕ) ∨ t = a + (P : ℕ) + n := by
  have : NeZero (2 * n) := ⟨by omega⟩
  have hv := ZMod.val_lt (t - a)
  have hc := ZMod.natCast_zmod_val (t - a)
  rcases lt_or_ge (t - a).val n with h | h
  · exact ⟨_, h, .inl (by rw [hc]; ring)⟩
  · refine ⟨(t - a).val - n, by omega, .inr ?_⟩
    rw [Nat.cast_sub h, hc]; ring

/-- **The half-turn, before any choice of bank.** After the crossing point has passed all the
vertices of `D_i`, which carry the `n - 1` other lines, the line at the place `t` is the one that
was at the place `t + 1`. -/
theorem turn_succ {w : ZMod (2 * n) → L} (hw : ∀ t, w (t + n) = w t) (ks : List ℕ)
    (a : ZMod (2 * n)) (hs : ks.sum + 1 = n) (hg : Grouped ks a w) (t : ZMod (2 * n)) :
    turn ks a w t = w (t + 1) := by
  have key : ∀ P < n, turn ks a w (a + (P : ℕ)) = w (a + (P : ℕ) + 1) := by
    intro P hP
    rw [turn_apply ks a (by omega) hg hP]
    by_cases h : P < ks.sum
    · rw [ite_eq_left h]
    · rw [ite_eq_right h, ite_eq_left (by omega), ← hw a]
      congr 1
      have : (n : ZMod (2 * n)) = (P : ℕ) + 1 := by rw [← hs, show ks.sum = P by omega]; simp
      rw [this]; ring
  obtain ⟨P, hP, rfl | rfl⟩ := exists_place (by omega) a t
  · exact key P hP
  · rw [turn_bank hw, key P hP, ← hw]; congr 1; ring

/-- **Pages 55 and 57, « `λ(t) = t − (n − 1)` ».** After a half-turn the line at the place `t` is
the one that was at the place `t - (n - 1)`; for this identification the crossing point with
`D_i`, followed along the half-turn, comes back to the place `a` it started from. -/
@[montpellier "154, 57"]
theorem turn_eq {w : ZMod (2 * n) → L} (hw : ∀ t, w (t + n) = w t) (ks : List ℕ)
    (a : ZMod (2 * n)) (hs : ks.sum + 1 = n) (hg : Grouped ks a w) (t : ZMod (2 * n)) :
    turn ks a w t = w (t - (n - 1)) := by
  rw [turn_succ hw ks a hs hg, ← hw, show t - ((n : ZMod (2 * n)) - 1) = t - n + 1 by ring,
    sub_bank]
  congr 1; ring

/-- When the `n` lines have different names, exactly two translations of the places identify the
lines after a half-turn: `t ↦ t - (n - 1)` and `t ↦ t + 1`; they differ by the change of bank. -/
@[montpellier "154, 57"]
theorem translation_iff {w : ZMod (2 * n) → L} (hw : ∀ s t, w s = w t ↔ s = t ∨ s = t + n)
    (ks : List ℕ) (a : ZMod (2 * n)) (hs : ks.sum + 1 = n) (hg : Grouped ks a w)
    (c : ZMod (2 * n)) :
    (∀ t, turn ks a w t = w (t + c)) ↔ c = -(n - 1) ∨ c = 1 := by
  have hb : ∀ t, w (t + n) = w t := fun t => (hw _ _).2 (.inr rfl)
  have e : ∀ c : ZMod (2 * n), c = -(n - 1) ↔ c + n = 1 := fun c => by
    constructor <;> intro h
    · rw [h]; ring
    · linear_combination h - bank n + bank n
  constructor
  · intro h
    have := (hw _ _).1 ((turn_succ hb ks a hs hg 0).symm.trans (h 0))
    rw [e]
    rcases this with h | h
    · right; linear_combination -h
    · left; linear_combination -h
  · rintro (rfl | rfl) t
    · rw [turn_eq hb ks a hs hg, sub_eq_add_neg]
    · exact turn_succ hb ks a hs hg t

/-- Among the translations identifying the lines after a half-turn, `t ↦ t - (n - 1)` is the only
one which brings the crossing point with `D_i` back to its starting place. -/
@[montpellier "154, 57"]
theorem existsUnique_translation {w : ZMod (2 * n) → L} (hw : ∀ t, w (t + n) = w t)
    (ks : List ℕ) (a : ZMod (2 * n)) (hs : ks.sum + 1 = n) (hg : Grouped ks a w)
    (c : ZMod (2 * n)) :
    ((∀ t, turn ks a w t = w (t + c)) ∧ a + ks.sum + c = a) ↔ c = -(n - 1) := by
  have h1 : (n : ZMod (2 * n)) = ks.sum + 1 := by rw [← hs]; simp
  constructor
  · rintro ⟨-, h⟩; rw [h1]; linear_combination h
  · rintro rfl
    exact ⟨fun t => by rw [turn_eq hw ks a hs hg, sub_eq_add_neg], by rw [h1]; ring⟩

/-- **The full turn.** The crossing point goes on and passes the same vertices again; `D` is back
at its first position, and the line at the place `t` is the one that was at `t - 2 (n - 1)`. -/
@[montpellier "154, 57"]
theorem turn_turn_eq {w : ZMod (2 * n) → L} (hw : ∀ t, w (t + n) = w t) (ks : List ℕ)
    (a : ZMod (2 * n)) (hs : ks.sum + 1 = n) (hg : Grouped ks a w) (t : ZMod (2 * n)) :
    turn ks (a + (ks.sum : ZMod (2 * n))) (turn ks a w) t = w (t - 2 * (n - 1)) := by
  have h1 : (n : ZMod (2 * n)) = ks.sum + 1 := by rw [← hs]; simp
  rw [turn_eq (turn_bank hw ks a) ks _ hs, turn_eq hw ks a hs hg]
  · congr 1; ring
  · intro l k l' h i j hi hik hj hjk
    rw [turn_eq hw ks a hs hg, turn_eq hw ks a hs hg, h1]
    convert hg l k l' h i j hi hik hj hjk using 2 <;> ring

end Words

/-! ## The half-turn and the full turn in the dihedral group -/

section Turns

variable {n : ℕ} {L : Type*}

/-- The half-turn of the words is the transport `λ`. -/
@[montpellier "154, 57"]
theorem turn_eq_lam {w : ZMod (2 * n) → L} (hw : ∀ t, w (t + n) = w t) (ks : List ℕ)
    (a : ZMod (2 * n)) (hs : ks.sum + 1 = n) (hg : Grouped ks a w) :
    turn ks a w = w ∘ polyAct (2 * n) (lam n) := by
  funext t; rw [turn_eq hw ks a hs hg, Function.comp_apply, polyAct_lam]

/-- The full turn of the words is the square of `λ`. -/
@[montpellier "154, 57"]
theorem turn_turn_eq_lam_sq {w : ZMod (2 * n) → L} (hw : ∀ t, w (t + n) = w t) (ks : List ℕ)
    (a : ZMod (2 * n)) (hs : ks.sum + 1 = n) (hg : Grouped ks a w) :
    turn ks (a + (ks.sum : ZMod (2 * n))) (turn ks a w) = w ∘ polyAct (2 * n) (lam n ^ 2) := by
  funext t; rw [turn_turn_eq hw ks a hs hg, Function.comp_apply, polyAct_lam_sq]

/-- `k` full turns act trivially on the polygon exactly when `n` divides `k`. -/
@[montpellier "154, 6"]
theorem lam_sq_pow_eq_one_iff (hn : 0 < n) (k : ℕ) : (lam n ^ 2) ^ k = 1 ↔ n ∣ k := by
  rw [← orderOf_dvd_iff_pow_eq_one, orderOf_lam_sq hn]

/-- The full turn is the identity only for `n = 1`. -/
@[montpellier "154, 6"]
theorem lam_sq_ne_one (hn : 2 ≤ n) : lam n ^ 2 ≠ 1 := by
  intro h
  have := orderOf_lam_sq (n := n) (by omega)
  rw [h, orderOf_one] at this
  omega

end Turns

/-! ## No local system on `𝒳₀` -/

section Extension

/-- The transport along the first `j` steps of a circuit, `g i` being the transport from the
`i`-th position to the next. -/
def holonomy {G : Type*} [Group G] (g : ℕ → G) : ℕ → G
  | 0 => 1
  | j + 1 => g j * holonomy g j

/-- The polygons of the `m` faces around a vertex can be identified with a fixed one, compatibly
with the `m` transports between neighbouring faces, if and only if the transport along the whole
circuit is trivial. This is the condition for the local system to extend over the vertex. -/
@[montpellier "154, 6"]
theorem exists_compatible_iff {G : Type*} [Group G] (g : ℕ → G) (m : ℕ) :
    (∃ ψ : ℕ → G, (∀ j < m, ψ (j + 1) = g j * ψ j) ∧ ψ m = ψ 0) ↔ holonomy g m = 1 := by
  constructor
  · rintro ⟨ψ, h, hm⟩
    have key : ∀ j ≤ m, ψ j = holonomy g j * ψ 0 := by
      intro j
      induction j with
      | zero => simp [holonomy]
      | succ j ih => intro hj; rw [h j hj, ih (by omega), holonomy, mul_assoc]
    simpa [key m le_rfl] using hm
  · exact fun h => ⟨holonomy g, fun _ _ => rfl, h⟩

/-- **Pages 3 and 6: the polygons `Pol(D)` do not form a local system on `𝒳₀`.** For `n ≥ 2`, if
the transport along the circuit of the faces around a supersingular vertex is a full turn, no
identification of the polygons of these faces with a fixed one is compatible with it. -/
@[montpellier "154, 6"]
theorem no_extension {n : ℕ} (hn : 2 ≤ n) (g : ℕ → DihedralGroup (2 * n)) (m : ℕ)
    (hg : holonomy g m = lam n ^ 2) :
    ¬ ∃ ψ : ℕ → DihedralGroup (2 * n), (∀ j < m, ψ (j + 1) = g j * ψ j) ∧ ψ m = ψ 0 := by
  rw [exists_compatible_iff, hg]; exact lam_sq_ne_one hn

/-- The same with the fundamental group: a representation of `π₁(U, x)` which comes from a simply
connected space `V` through a continuous map `U → V` is trivial on every loop. So one that takes
some loop to the full turn does not extend to a disc `V`. -/
@[montpellier "154, 6"]
theorem no_extension_disc {n : ℕ} (hn : 2 ≤ n) {U V : Type*} [TopologicalSpace U]
    [TopologicalSpace V] [SimplyConnectedSpace V] (f : C(U, V)) (x : U)
    (ρ : FundamentalGroup U x →* DihedralGroup (2 * n)) (γ : FundamentalGroup U x)
    (hγ : ρ γ = lam n ^ 2) :
    ¬ ∃ ρ' : FundamentalGroup V (f x) →* DihedralGroup (2 * n),
      ρ = ρ'.comp (FundamentalGroup.map f x) := by
  rintro ⟨ρ', rfl⟩
  apply lam_sq_ne_one hn
  rw [← hγ, MonoidHom.comp_apply, Subsingleton.elim (FundamentalGroup.map f x γ) 1, map_one]

end Extension

end Grothendieck.Folder154Transport
