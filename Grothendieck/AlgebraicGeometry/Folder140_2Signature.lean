/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.AlgebraicGeometry.Folder140_2Legendre
import Grothendieck.Attr

/-!
# The signature of the quotient of `U_{0,3}` by `𝔖₃` (folder 140-2, page 534)

The example of page 534, table (4): the quotient of `ℙ¹(ℂ)` by `𝔖₃`, which operates by the six
fractions, is identified to `ℙ¹(ℂ)`, so that `0, 1, ∞` go to `0`, with `d₀ = 2`; `2, -1, 1/2` go to
`1`, with `d₁ = 2`; `j, j̄` go to `∞`, with `d_∞ = 3`. Here `d` is the order of the stabilisers.

* `stab_two`, `stab_rot`, `stab_other`: the stabilisers on `U_{0,3}`, of order `2`, `3` and `1`;
* `cusp_stab`: the stabiliser of each of the points `0, 1, ∞`, of order `2`;
* `f_value`, `f_eq_iff`: the identification is given by the function `f` of page 563.

The points which the page calls `j, j̄` are the two roots of `x² - x + 1`. The isomorphism (5) of
the page, on the fundamental groups, is not treated here.

## References

* A. Grothendieck, folder 140-2 (*La Longue Marche à travers la théorie de Galois*),
  p. 534, facsimile
-/

@[expose] public noncomputable section

namespace Grothendieck.Folder140_2Legendre

open MulAction
open Equiv (Perm)

/-- The fixed points of the six elements of `𝔖₃` on `U_{0,3}`. -/
theorem smul_eq_iff (x : U03) :
    ((Equiv.swap 0 1 : Perm (Fin 3)) • x = x ↔ x.val = 1 / 2) ∧
    ((Equiv.swap 0 2 : Perm (Fin 3)) • x = x ↔ x.val = -1) ∧
    ((Equiv.swap 1 2 : Perm (Fin 3)) • x = x ↔ x.val = 2) ∧
    (finRotate 3 • x = x ↔ x.val ^ 2 - x.val + 1 = 0) ∧
    ((finRotate 3)⁻¹ • x = x ↔ x.val ^ 2 - x.val + 1 = 0) := by
  obtain ⟨x, h0, h1⟩ := x
  have h1' := sub_ne_zero.2 h1
  have h1'' : 1 - x ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
  simp only [Subtype.ext_iff, coe_smul, act_swap01, act_swap02, act_swap12, act_rot, act_rot_inv]
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩,
    ⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
  · linear_combination -h / 2
  · rw [h]; norm_num
  · rw [div_eq_iff h0] at h
    exact mul_left_cancel₀ h1' (by linear_combination -h)
  · rw [h]; norm_num
  · rw [div_eq_iff h1'] at h
    exact mul_left_cancel₀ h0 (by linear_combination -h)
  · rw [h]; norm_num
  · rw [div_eq_iff h1''] at h
    linear_combination h
  · rw [div_eq_iff h1'']
    linear_combination h
  · rw [div_eq_iff h0] at h
    linear_combination -h
  · rw [div_eq_iff h0]
    linear_combination -h

theorem card_of_mem {x : U03} (s : Finset (Perm (Fin 3)))
    (h : ∀ u : Perm (Fin 3), u • x = x ↔ u ∈ s) :
    Nat.card (stabilizer (Perm (Fin 3)) x) = s.card := by
  have h1 : (stabilizer (Perm (Fin 3)) x : Set (Perm (Fin 3))) = s := Set.ext h
  rw [← Set.ncard_coe_finset, ← h1]
  rfl

/-- **Page 534**, (4), second line: the stabilisers of `2`, `-1`, `1/2` in `𝔖₃` are of
order `2`. -/
@[montpellier "140-2, 534"]
theorem stab_two (x : U03) (h : x.val = 2 ∨ x.val = -1 ∨ x.val = 1 / 2) :
    Nat.card (stabilizer (Perm (Fin 3)) x) = 2 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := smul_eq_iff x
  rcases h with h | h | h
  · rw [card_of_mem {1, Equiv.swap 1 2}]
    · decide
    · intro u
      refine perm_cases (fun u => u • x = x ↔
        u ∈ ({1, Equiv.swap 1 2} : Finset (Perm (Fin 3)))) ?_ ?_ ?_ ?_ ?_ ?_ u
      · exact iff_of_true (one_smul _ _) (by decide)
      · exact iff_of_false (by rw [h1, h]; norm_num) (by decide)
      · exact iff_of_false (by rw [h2, h]; norm_num) (by decide)
      · exact iff_of_true (h3.2 h) (by decide)
      · exact iff_of_false (by rw [h4, h]; norm_num) (by decide)
      · exact iff_of_false (by rw [h5, h]; norm_num) (by decide)
  · rw [card_of_mem {1, Equiv.swap 0 2}]
    · decide
    · intro u
      refine perm_cases (fun u => u • x = x ↔
        u ∈ ({1, Equiv.swap 0 2} : Finset (Perm (Fin 3)))) ?_ ?_ ?_ ?_ ?_ ?_ u
      · exact iff_of_true (one_smul _ _) (by decide)
      · exact iff_of_false (by rw [h1, h]; norm_num) (by decide)
      · exact iff_of_true (h2.2 h) (by decide)
      · exact iff_of_false (by rw [h3, h]; norm_num) (by decide)
      · exact iff_of_false (by rw [h4, h]; norm_num) (by decide)
      · exact iff_of_false (by rw [h5, h]; norm_num) (by decide)
  · rw [card_of_mem {1, Equiv.swap 0 1}]
    · decide
    · intro u
      refine perm_cases (fun u => u • x = x ↔
        u ∈ ({1, Equiv.swap 0 1} : Finset (Perm (Fin 3)))) ?_ ?_ ?_ ?_ ?_ ?_ u
      · exact iff_of_true (one_smul _ _) (by decide)
      · exact iff_of_true (h1.2 h) (by decide)
      · exact iff_of_false (by rw [h2, h]; norm_num) (by decide)
      · exact iff_of_false (by rw [h3, h]; norm_num) (by decide)
      · exact iff_of_false (by rw [h4, h]; norm_num) (by decide)
      · exact iff_of_false (by rw [h5, h]; norm_num) (by decide)

/-- **Page 534**, (4), third line: the stabilisers of `j`, `j̄`, the two roots of `x² - x + 1`, are
of order `3`. -/
@[montpellier "140-2, 534"]
theorem stab_rot (x : U03) (h : x.val ^ 2 - x.val + 1 = 0) :
    Nat.card (stabilizer (Perm (Fin 3)) x) = 3 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := smul_eq_iff x
  rw [card_of_mem {1, finRotate 3, (finRotate 3)⁻¹}]
  · decide
  · intro u
    refine perm_cases (fun u => u • x = x ↔
      u ∈ ({1, finRotate 3, (finRotate 3)⁻¹} : Finset (Perm (Fin 3)))) ?_ ?_ ?_ ?_ ?_ ?_ u
    · exact iff_of_true (one_smul _ _) (by decide)
    · exact iff_of_false (fun k => by rw [h1.1 k] at h; norm_num at h) (by decide)
    · exact iff_of_false (fun k => by rw [h2.1 k] at h; norm_num at h) (by decide)
    · exact iff_of_false (fun k => by rw [h3.1 k] at h; norm_num at h) (by decide)
    · exact iff_of_true (h4.2 h) (by decide)
    · exact iff_of_true (h5.2 h) (by decide)

/-- **Page 534**: at the other points of `U_{0,3}` the stabiliser is reduced to `1`, so that the
signature on `Y` is `2{1} + 3{∞}`. -/
@[montpellier "140-2, 534"]
theorem stab_other (x : U03) (h : ¬(x.val = 2 ∨ x.val = -1 ∨ x.val = 1 / 2))
    (h' : x.val ^ 2 - x.val + 1 ≠ 0) : stabilizer (Perm (Fin 3)) x = ⊥ := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := smul_eq_iff x
  refine (Subgroup.eq_bot_iff_forall _).2 fun u => ?_
  refine perm_cases (fun u => u • x = x → u = 1) ?_ ?_ ?_ ?_ ?_ ?_ u
  · exact fun _ => rfl
  · exact fun k => (h (.inr (.inr (h1.1 k)))).elim
  · exact fun k => (h (.inr (.inl (h2.1 k)))).elim
  · exact fun k => (h (.inl (h3.1 k))).elim
  · exact fun k => (h' (h4.1 k)).elim
  · exact fun k => (h' (h5.1 k)).elim

/-- **Page 534**, (4), first line: the stabiliser of each of the points `0`, `1`, `∞` is of
order `2`. By `act_homography` the group `𝔖₃` permutes the points `pt i` as the indices `i`. -/
@[montpellier "140-2, 534"]
theorem cusp_stab (i : Fin 3) : Nat.card (stabilizer (Perm (Fin 3)) i) = 2 := by
  have h1 : (stabilizer (Perm (Fin 3)) i : Set (Perm (Fin 3))) =
      ((Finset.univ.filter fun u : Perm (Fin 3) => u i = i : Finset _) : Set _) := by
    ext u
    simp
  change (stabilizer (Perm (Fin 3)) i : Set (Perm (Fin 3))).ncard = 2
  rw [h1, Set.ncard_coe_finset]
  clear h1
  revert i
  decide

/-- **Page 534**, (4): the function `f` of page 563 identifies the quotient so that `2, -1, 1/2` go
to `1`, and `j, j̄` go to `∞`: they are the zeros of the denominator, where the numerator is not
zero. The function `f` is zero at `0` and `1`, and it is not zero on `U_{0,3}`, except for the value
`0` which Lean gives at the poles. -/
@[montpellier "140-2, 534"]
theorem f_value : f563 0 = 0 ∧ f563 1 = 0 ∧
    ∀ x : U03, (f563 x = 1 ↔ x.val = 2 ∨ x.val = -1 ∨ x.val = 1 / 2) ∧
      (f563 x = 0 ↔ x.val ^ 2 - x.val + 1 = 0) := by
  refine ⟨by norm_num [f563], by norm_num [f563], fun x => ⟨?_, ?_⟩⟩
  · rw [← (j_values x).2, (j_eq_f x).1]
    constructor
    · intro h; rw [h, inv_one, mul_one]
    · intro h
      exact inv_eq_one.1 (mul_left_cancel₀ (by norm_num) (h.trans (mul_one _).symm))
  · rw [← (j_values x).1, (j_eq_f x).1, mul_eq_zero, or_iff_right (by norm_num), inv_eq_zero]

/-- **Page 534**: two points of `U_{0,3}` have the same image by `f` if and only if they are in the
same orbit of `𝔖₃`. -/
@[montpellier "140-2, 534"]
theorem f_eq_iff (x y : U03) : f563 x = f563 y ↔ ∃ u : Perm (Fin 3), u • x = y := by
  rw [← j_eq_iff, (j_eq_f x).1, (j_eq_f y).1, mul_right_inj' (by norm_num), inv_inj]

end Grothendieck.Folder140_2Legendre
