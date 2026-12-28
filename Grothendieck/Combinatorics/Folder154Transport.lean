/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
import Grothendieck.Attr

/-!
# Folder 154, pages 3, 6, 55 and 57: the half-turn around a pseudo-line of the system

`Σ` is a system of `n` pseudo-lines, `D_i` one of them, `D` a relative position close to `D_i`.
Page 57 frames the parallel transport of the polygon `Pol(D)` along a half-turn of `D` around
`D_i`, « `λ(t) = t − (n − 1)` ». Page 6 says that the polygons are ramified « avec indice de
ramification `n` » around the supersingular vertices of the surface `𝒳₀`, and asks in the margin
why they do not form a local system there.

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

## Main results

* `turn_eq`, `turn_marked`, `existsUnique_translation`: after the half-turn the line at `t` is the
  one that was at `t - (n - 1)`, and this is the only translation identifying the lines which
  brings the crossing point with `D_i`, followed along the way, back to its place;
* `translation_iff`: lines alone do not decide between the two banks. Exactly two translations
  identify them, `t - (n - 1)` and `t + 1`. The formula of the page is the first; the results on
  the half-turn below depend on this choice, those on the full turn do not;
* `turn_turn_eq`: the full turn is `t - 2 (n - 1)`; `orderOf_lam_sq`: it has order `n`, the
  ramification index of page 6; `lam_sq_ne_one`: it is not the identity for `n ≥ 2`;
* `exists_compatible_iff`, `no_extension`, `no_extension_disc`: a transport around a vertex which
  is a full turn admits no compatible identification of the polygons, and a representation of the
  fundamental group which takes a loop to the full turn does not extend to a simply connected space;
* `gcd_half`, `gcd_full`, `zpowers_lam_of_even`, `zpowers_lam_of_odd`, `zpowers_lam_sq`,
  `index_of_lam_mem`, `index_of_lam_sq_mem`, `toKlein_surjective_ker`: the subgroups of page 57 in
  the dihedral group of order `4n` and their indices, for every `n ≥ 1`. As read the page writes
  « `𝔻⁺_{2n} ≃ ℤ/nℤ` », but this group has order `2n` (`rotations_equiv_fails`,
  `rotations_equiv`); its indices are right;
* `rho_eq`, `chi_eq`, `rho_eq_lam`: page 55, the same formula from the reflections
  `σ_i(t) = l_i - t` along a chain of faces, with `χ = ∑ (ν_s - 1) = n - 1`.

## What is not proved

The words are a model of the positions close to `D_i`; that a topological pseudo-line close to
`D_i` gives these words is not proved. Neither is the fact that a small circuit around the
supersingular vertex of `𝒳₀` is the full turn: it is the hypothesis `hg` of `no_extension`. The
numbers `l_s`, `l_a` of page 55 are taken from the page. That page takes a chain of `2n` faces, and
page 58 corrects the number to `2 (n - 1)`; only its parity matters in `rho_eq`, and `rho_eq_lam`
has two faces for each vertex of `D_i`. The image of `π₁` is not computed here.

The word gives names of lines, not points. On the double covering of the plane, a crossing point
which goes once along `D_i` arrives at the opposite point, that is on the other bank. So the formula
of the page supposes that the positions before and after the half-turn, on each side of `D_i`, are
identified with an exchange of the banks; identified point by point, they give `t + 1`, the other
translation of `translation_iff`. The full turn does not depend on this.

## References

* A. Grothendieck, Folder 154, pp. 3, 6, 55, 57 (reading `transcripts/154/154.modern.tex`)
* J. Hessler, *The Workshop behind the Sketch*, December 2026: the explanation of the half-turn by
  `n - 1` exchanges of neighbouring places, and of the ramification by the full turn
-/

@[expose] public section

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

/-- Two banks: `n + n = 0`. -/
theorem bank (n : ℕ) : (n : ZMod (2 * n)) + n = 0 := by
  have := ZMod.natCast_self (2 * n)
  push_cast at this
  linear_combination this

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

/-! ## The transport in the dihedral group, order and ramification -/

section Transport

/-- The dihedral group `𝔻_N` acting on the places `ℤ/N` of the polygon: `r i` is the translation
`t ↦ t + i`, `sr i` the reflection `t ↦ -i - t`. -/
def polyAct (N : ℕ) : DihedralGroup N →* Equiv.Perm (ZMod N) :=
  MonoidHom.mk' (fun g => match g with
    | r i => Equiv.addRight i
    | sr i => Equiv.subLeft (-i)) (by
    rintro (i | i) (j | j) <;> ext t <;> simp <;> ring)

@[simp] theorem polyAct_r (N : ℕ) (i t : ZMod N) : polyAct N (r i) t = t + i := rfl
@[simp] theorem polyAct_sr (N : ℕ) (i t : ZMod N) : polyAct N (sr i) t = -i - t := rfl

/-- The parallel transport `λ` along a half-turn, in the group `𝔻_{2n}` of the polygon `Pol(D)`:
the translation by `-(n - 1)`. That this is the transport is `turn_eq_lam`. -/
@[montpellier "154, 57"]
def lam (n : ℕ) : DihedralGroup (2 * n) := r (-((n : ZMod (2 * n)) - 1))

/-- Page 57: `λ(t) = t - (n - 1)`. -/
@[montpellier "154, 57"]
theorem polyAct_lam (n : ℕ) (t : ZMod (2 * n)) : polyAct (2 * n) (lam n) t = t - (n - 1) := by
  rw [lam, polyAct_r]; ring

/-- Page 57: the square of the half-turn is `λ'(t) = t - 2 (n - 1)`. -/
@[montpellier "154, 57"]
theorem polyAct_lam_sq (n : ℕ) (t : ZMod (2 * n)) :
    polyAct (2 * n) (lam n ^ 2) t = t - 2 * (n - 1) := by
  rw [lam, r_pow, polyAct_r]; push_cast; ring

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

/-- The half-turn made in the other direction has the inverse effect, `t ↦ t + (n - 1)`; it is
the conjugate of `λ` by the reflections of the polygon. -/
@[montpellier "154, 57"]
theorem lam_inv (n : ℕ) (i : ZMod (2 * n)) :
    sr i * lam n * (sr i)⁻¹ = (lam n)⁻¹ ∧
      ∀ t, polyAct (2 * n) (lam n)⁻¹ t = t + (n - 1) := by
  constructor
  · simp only [lam, inv_sr, sr_mul_r, sr_mul_sr, inv_r]; congr 1; ring
  · intro t; rw [lam, inv_r, polyAct_r, neg_neg]

/-- The full turn is the rotation by two places. -/
theorem lam_sq (n : ℕ) : lam n ^ 2 = r 2 := by
  rw [lam, r_pow]; congr 1; push_cast; linear_combination -bank n

theorem lam_eq_pow (hn : 0 < n) : lam n = (r 1 ^ (n - 1))⁻¹ := by
  rw [r_one_pow, inv_r, lam, Nat.cast_sub hn, Nat.cast_one]

/-- **Page 57: the greatest common divisor of `n - 1` and `2n`** is `1` if `n` is even and `2` if
`n` is odd (`n = 1` included: `gcd (0, 2) = 2`). -/
@[montpellier "154, 57"]
theorem gcd_half (hn : 0 < n) : Nat.gcd (n - 1) (2 * n) = if Even n then 1 else 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have : 2 * (m + 1) = 2 + m * 2 := by ring
  rw [Nat.add_sub_cancel, this, Nat.gcd_add_mul_left_right]
  split_ifs with h
  · exact Nat.Coprime.symm (Nat.coprime_two_left.2 (by grind))
  · exact Nat.gcd_eq_right (by grind)

/-- **Page 57: the greatest common divisor of `2 (n - 1)` and `2n` is always `2`.** -/
@[montpellier "154, 57"]
theorem gcd_full (hn : 0 < n) : Nat.gcd (2 * (n - 1)) (2 * n) = 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.gcd_mul_left, Nat.add_sub_cancel]; simp

/-- The order of the half-turn: `2n` if `n` is even, `n` if `n` is odd. -/
@[montpellier "154, 57"]
theorem orderOf_lam (hn : 0 < n) : orderOf (lam n) = if Even n then 2 * n else n := by
  have : NeZero (2 * n) := ⟨by omega⟩
  rw [lam_eq_pow hn, orderOf_inv, orderOf_pow, orderOf_r_one, Nat.gcd_comm, gcd_half hn]
  split_ifs <;> simp

/-- **Page 6, « indice de ramification `n` »**: the full turn around a supersingular position has
order `n` in the group of the polygon. -/
@[montpellier "154, 6"]
theorem orderOf_lam_sq (hn : 0 < n) : orderOf (lam n ^ 2) = n := by
  have : NeZero (2 * n) := ⟨by omega⟩
  have h : lam n ^ 2 = r 1 ^ 2 := by rw [lam_sq, r_one_pow]; rfl
  rw [h, orderOf_pow, orderOf_r_one, Nat.gcd_eq_right (Dvd.intro n rfl)]; simp

/-- The half-turn is also the translation by `n + 1`, as page 85 writes it (as read). -/
@[montpellier "154, 85"]
theorem lam_eq_add (n : ℕ) : lam n = r ((n : ZMod (2 * n)) + 1) := by
  rw [lam]; congr 1; linear_combination -bank n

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

end Transport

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

/-! ## The subgroups generated and their indices -/

section Index

variable {n : ℕ}

/-- The rotations `𝔻⁺_{2n}` of the polygon. -/
@[montpellier "154, 57"]
def rotations (n : ℕ) : Subgroup (DihedralGroup (2 * n)) := Subgroup.zpowers (r 1)

/-- The rotations by an even number of places. -/
@[montpellier "154, 57"]
def evenRotations (n : ℕ) : Subgroup (DihedralGroup (2 * n)) := Subgroup.zpowers (r 2)

theorem card_mult (m : ℕ) : Nat.card (Multiplicative (ZMod m)) = m :=
  (Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod m)

theorem card_rotations (n : ℕ) : Nat.card (rotations n) = 2 * n := by
  rw [rotations, Nat.card_zpowers, orderOf_r_one]

theorem card_evenRotations (hn : 0 < n) : Nat.card (evenRotations n) = n := by
  rw [evenRotations, Nat.card_zpowers, ← lam_sq, orderOf_lam_sq hn]

theorem index_rotations (hn : 0 < n) : (rotations n).index = 2 := by
  have h := (rotations n).card_mul_index
  rw [card_rotations, nat_card] at h
  exact Nat.eq_of_mul_eq_mul_left (by omega) (h.trans (by ring))

/-- « d'indice `4` ». -/
@[montpellier "154, 57"]
theorem index_evenRotations (hn : 0 < n) : (evenRotations n).index = 4 := by
  have h := (evenRotations n).card_mul_index
  rw [card_evenRotations hn, nat_card] at h
  exact Nat.eq_of_mul_eq_mul_left hn (h.trans (by ring))

/-- « `ℤ/nℤ` »: the rotations by an even number of places form a cyclic group of order `n`. -/
@[montpellier "154, 57"]
theorem evenRotations_equiv (hn : 0 < n) :
    Nonempty (evenRotations n ≃* Multiplicative (ZMod n)) := by
  have h1 : IsCyclic (evenRotations n) := inferInstanceAs (IsCyclic (Subgroup.zpowers _))
  exact ⟨mulEquivOfCyclicCardEq (by rw [card_evenRotations hn, card_mult])⟩

/-- As read, the page writes « `𝔻⁺_{2n} ≃ ℤ/nℤ` »; the group of rotations has order `2n`. -/
@[montpellier "154, 57"]
theorem rotations_equiv_fails (hn : 0 < n) :
    ¬ Nonempty (rotations n ≃* Multiplicative (ZMod n)) := by
  rintro ⟨e⟩
  have := Nat.card_congr e.toEquiv
  rw [card_rotations, card_mult] at this
  omega

/-- The rotations form a cyclic group of order `2n`. -/
@[montpellier "154, 57"]
theorem rotations_equiv (n : ℕ) : Nonempty (rotations n ≃* Multiplicative (ZMod (2 * n))) := by
  have h1 : IsCyclic (rotations n) := inferInstanceAs (IsCyclic (Subgroup.zpowers _))
  exact ⟨mulEquivOfCyclicCardEq (by rw [card_rotations, card_mult])⟩

theorem lam_mem_rotations (hn : 0 < n) : lam n ∈ rotations n := by
  rw [lam_eq_pow hn]
  exact inv_mem (pow_mem (Subgroup.mem_zpowers _) _)

/-- **Page 57, `n` even**: the half-turn generates all the rotations. -/
@[montpellier "154, 57"]
theorem zpowers_lam_of_even (hn : 0 < n) (h : Even n) :
    Subgroup.zpowers (lam n) = rotations n := by
  have : NeZero (2 * n) := ⟨by omega⟩
  refine Subgroup.eq_of_le_of_card_ge ?_ ?_
  · rw [Subgroup.zpowers_le]; exact lam_mem_rotations hn
  · rw [card_rotations, Nat.card_zpowers, orderOf_lam hn, ite_eq_left h]

/-- The full turn generates the rotations by an even number of places, for every `n`. -/
@[montpellier "154, 57"]
theorem zpowers_lam_sq (n : ℕ) : Subgroup.zpowers (lam n ^ 2) = evenRotations n := by
  rw [lam_sq, evenRotations]

/-- **Page 57, `n` odd**: the half-turn generates only the rotations by an even number of
places. -/
@[montpellier "154, 57"]
theorem zpowers_lam_of_odd (h : Odd n) : Subgroup.zpowers (lam n) = evenRotations n := by
  have : NeZero (2 * n) := ⟨by have := h.pos; omega⟩
  symm
  refine Subgroup.eq_of_le_of_card_ge ?_ ?_
  · rw [← zpowers_lam_sq, Subgroup.zpowers_le]; exact pow_mem (Subgroup.mem_zpowers _) 2
  · rw [card_evenRotations h.pos, Nat.card_zpowers, orderOf_lam h.pos,
      ite_eq_right (Nat.not_even_iff_odd.2 h)]

/-- **Page 57, the image of `π₁(𝒳)`**: a subgroup of `𝔻_{2n}` which contains the half-turn has
index `1` or `2` if `n` is even, `1`, `2` or `4` if `n` is odd. -/
@[montpellier "154, 57"]
theorem index_of_lam_mem (hn : 0 < n) (G : Subgroup (DihedralGroup (2 * n))) (hG : lam n ∈ G) :
    (Even n → G.index = 1 ∨ G.index = 2) ∧
      (Odd n → G.index = 1 ∨ G.index = 2 ∨ G.index = 4) := by
  have h := Subgroup.index_dvd_of_le ((Subgroup.zpowers_le).2 hG)
  constructor <;> intro hp
  · rw [zpowers_lam_of_even hn hp, index_rotations hn] at h
    exact (Nat.dvd_prime Nat.prime_two).1 h
  · rw [zpowers_lam_of_odd hp, index_evenRotations hn] at h
    have := Nat.le_of_dvd (by omega) h
    interval_cases G.index <;> omega

/-- **Page 57, the image of `π₁(𝒳~)`**: a subgroup which contains the full turn contains the
rotations by an even number of places, and has index `1`, `2` or `4`. -/
@[montpellier "154, 57"]
theorem index_of_lam_sq_mem (hn : 0 < n) (G : Subgroup (DihedralGroup (2 * n)))
    (hG : lam n ^ 2 ∈ G) : evenRotations n ≤ G ∧ (G.index = 1 ∨ G.index = 2 ∨ G.index = 4) := by
  have h : evenRotations n ≤ G := by rw [← zpowers_lam_sq]; exact (Subgroup.zpowers_le).2 hG
  refine ⟨h, ?_⟩
  have h := Subgroup.index_dvd_of_le h
  rw [index_evenRotations hn] at h
  have := Nat.le_of_dvd (by omega) h
  interval_cases G.index <;> omega

/-- Reduction of the places modulo `2`, `𝔻_{2n} → 𝔻₂`. -/
@[montpellier "154, 57"]
def toKlein (n : ℕ) : DihedralGroup (2 * n) →* DihedralGroup 2 :=
  MonoidHom.mk' (fun g => match g with
    | r i => r (ZMod.castHom (Dvd.intro n rfl) (ZMod 2) i)
    | sr i => sr (ZMod.castHom (Dvd.intro n rfl) (ZMod 2) i)) (by
    rintro (i | i) (j | j) <;> simp)

/-- « le quotient étant `𝔻₂ ≃ 𝔽₂ × 𝔽₂` »: `𝔻_{2n} → 𝔻₂` is surjective and its kernel is the
group of rotations by an even number of places (`𝔻₂` is Mathlib's `IsKleinFour`). -/
@[montpellier "154, 57"]
theorem toKlein_surjective_ker (n : ℕ) :
    Function.Surjective (toKlein n) ∧ (toKlein n).ker = evenRotations n := by
  constructor
  · have hs := ZMod.castHom_surjective (Dvd.intro n rfl : 2 ∣ 2 * n)
    rintro (i | i) <;> obtain ⟨j, rfl⟩ := hs i
    · exact ⟨r j, rfl⟩
    · exact ⟨sr j, rfl⟩
  · ext g
    rw [MonoidHom.mem_ker, evenRotations, Subgroup.mem_zpowers_iff]
    rcases g with i | i
    · obtain ⟨z, rfl⟩ := ZMod.intCast_surjective i
      change r (ZMod.castHom (Dvd.intro n rfl) (ZMod 2) (z : ZMod (2 * n))) = r 0 ↔ _
      rw [r.injEq, map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]
      constructor
      · rintro ⟨k, rfl⟩; exact ⟨k, by rw [r_zpow]; push_cast; rfl⟩
      · rintro ⟨k, hk⟩
        rw [r_zpow, r.injEq] at hk
        have h2 : ((2 * k : ℤ) : ZMod (2 * n)) = z := by push_cast; exact hk
        rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h2
        obtain ⟨c, hc⟩ := h2
        exact ⟨k + n * c, by push_cast at hc ⊢; linear_combination hc⟩
    · constructor
      · intro h; exact absurd h (by change sr _ ≠ r 0; exact fun h => by injection h)
      · rintro ⟨k, hk⟩; rw [r_zpow] at hk; exact absurd hk (by simp)

end Index

/-! ## Page 55: a composite of reflections -/

section Reflections

variable {R : Type*} [CommRing R]

/-- The composite `ρ_p = σ_{p-1} ⋯ σ₀` of the reflections `σ_i(t) = l_i - t`. -/
@[montpellier "154, 55"]
def rho (l : ℕ → R) : ℕ → R → R
  | 0, t => t
  | p + 1, t => l p - rho l p t

/-- The alternating sum `χ_p = l₀ - l₁ + ⋯ + (-1)^{p-1} l_{p-1}`. -/
@[montpellier "154, 55"]
def chi (l : ℕ → R) (p : ℕ) : R := ∑ i ∈ Finset.range p, (-1) ^ i * l i

/-- **Page 55**: `ρ_p(t) = (-1)^p (t - χ_p)`. -/
@[montpellier "154, 55"]
theorem rho_eq (l : ℕ → R) (p : ℕ) (t : R) : rho l p t = (-1) ^ p * (t - chi l p) := by
  induction p with
  | zero => simp [rho, chi]
  | succ p ih =>
    have h : ((-1 : R) ^ p) * (-1) ^ p = 1 := by rw [← mul_pow]; simp
    have hc : chi l (p + 1) = chi l p + (-1) ^ p * l p := Finset.sum_range_succ _ _
    rw [rho, ih, hc, pow_succ]
    linear_combination -l p * h

/-- Page 55: with `l_s = n - ν_s` at the vertices and `l_a = n - (ν_s + ν_t - 1)` at the edges
`a = (s, t)` of `D_i`, taken alternately along `r` vertices `s₀, s₁, …, s_r = s₀`, the alternating
sum is `∑ (ν_s - 1)`. -/
@[montpellier "154, 55"]
theorem chi_eq (n : R) (ν l : ℕ → R) (r : ℕ) (hν : ν r = ν 0)
    (hs : ∀ j < r, l (2 * j) = n - ν j)
    (ha : ∀ j < r, l (2 * j + 1) = n - (ν j + ν (j + 1) - 1)) :
    chi l (2 * r) = ∑ j ∈ Finset.range r, (ν j - 1) := by
  have key : ∀ k ≤ r, chi l (2 * k) = ∑ j ∈ Finset.range k, (ν j - 1) + ν k - ν 0 := by
    intro k
    induction k with
    | zero => simp [chi]
    | succ k ih =>
      intro hk
      have := ih (by omega)
      rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, chi, Finset.sum_range_succ,
        Finset.sum_range_succ, ← chi, this, hs k hk, ha k hk, Finset.sum_range_succ, pow_succ,
        pow_mul]
      simp; ring
  rw [key r le_rfl, hν]; ring

/-- **Page 55, « `λ(t) = t − χ_{2n} = t − (n − 1)` »**, by the second road: the composite of the
reflections along the chain of faces, `2r` in number for `r` vertices on `D_i`, when
`∑ (ν_s - 1) = n - 1`. It is the transport of `turn_eq`. -/
@[montpellier "154, 55"]
theorem rho_eq_lam {n : ℕ} (ν : ℕ → ℕ) (l : ℕ → ZMod (2 * n)) (k : ℕ) (hν : ν k = ν 0)
    (h1 : ∀ j, 1 ≤ ν j) (hsum : ∑ j ∈ Finset.range k, (ν j - 1) + 1 = n)
    (hs : ∀ j < k, l (2 * j) = n - ν j)
    (ha : ∀ j < k, l (2 * j + 1) = n - (ν j + ν (j + 1) - 1)) (t : ZMod (2 * n)) :
    rho l (2 * k) t = polyAct (2 * n) (lam n) t := by
  rw [polyAct_lam, rho_eq, chi_eq (n : ZMod (2 * n)) (fun j => ν j) l k (by simp [hν]) hs ha,
    pow_mul]
  have : (n : ZMod (2 * n)) - 1 = ∑ j ∈ Finset.range k, ((ν j : ZMod (2 * n)) - 1) := by
    have := congrArg (Nat.cast : ℕ → ZMod (2 * n)) hsum
    push_cast [h1] at this
    linear_combination -this
  rw [this]; simp

end Reflections

end Grothendieck.Folder154Transport
