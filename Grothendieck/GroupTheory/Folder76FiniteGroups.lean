/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
import Grothendieck.Attr

/-!
# Folder 76, page 45: small sets as finite geometries, orders of linear groups over `𝔽_q`

Page 45 of folder 76 is an aside on listing paper. Its upper half identifies small sets with
finite geometries (a set of 3 elements is the projective line over `𝔽₂`, of 4 the projective
line over `𝔽₃`, an « oriented » set of 5 the projective line over `𝔽₄`); its lower half counts
the points of linear groups over `𝔽_q` through the Bruhat cells of `G/B`:
`card G(𝔽_q) = q^N (q - 1)^r card (G/B)(𝔽_q)`, `card (G/B)(𝔽_q) = P_{G/B}(√q)`, the boxed
`card G(𝔽_q) = q^N (q - 1)^r ∏ (q^{d_λ} - 1)/(q - 1)` written for `G = GP(2, 𝔽_q)`
(`N = 3`, `r = 2`, `d_λ = 2, 3`), and a table of orders for `q = 2, 3, 4, 5`.

## Main results

* `card_projectiveLine`: the projective line over `𝔽_q` has `q + 1` points (Mathlib's
  `Projectivization.card_of_finrank_two`), hence 3, 4, 5 points over `𝔽₂, 𝔽₃, 𝔽₄`.
* `page45_card_GL_two`: `card GL(2, 𝔽_q) = q (q - 1)² (q + 1) = q^N (q - 1)^r card ℙ¹(𝔽_q)`
  with `N = 1`, `r = 2`, the flag variety of `GL₂` being the projective line.
* `page45_card_SL_two`: `card SL(2, 𝔽_q) = q (q - 1) (q + 1)`.
* `page45_card_GL_three`: `card GL(3, 𝔽_q) = (q - 1) q³ (q - 1)² (q + 1) (q² + q + 1)`, the
  boxed formula for `GP(2, 𝔽_q) = GL(3, 𝔽_q)/𝔽_q^*` times `card 𝔽_q^*`.
* `page45_table`: the rows `GL(1)`, `Aff(1)`, `SL(2)`, `GL(2)`, `Aff(2)` of the table are the
  values of the page's formulas at `q = 2, 3, 4, 5`.
* `page45_poincare`: the page's `P_{G/B} = (1 - T²)^r / ∏ (1 - T^{2d_λ})` is inverted. For
  `GL₂` (`r = 2`, `d_λ = 1, 2`) at `T = √q` it gives `1/(q + 1)`, not the `q + 1` points of
  `ℙ¹(𝔽_q)`; the quotient the other way, `∏ (1 - T^{2d_λ}) / (1 - T²)^r`, which the page's own
  `P_{BG} · P_{G/B} = P_{BT}` gives, is right. `page45_poincare_GP_two`: the same for the page's
  own example `GP(2)` (`d_λ = 2, 3`), against `card (G/B)(𝔽_q) = (q + 1)(q² + q + 1)` obtained
  from the page's formula and `page45_card_GL_three`.

## Not formalised

Chevalley groups, their Bruhat cells and the formula for a general `G`; `GP(2, 𝔽_q)` as a group
(Mathlib has the projective general linear group, `Matrix.ProjGenLinGroup`, but it is not used
here); the affine groups `Aff(n, 𝔽_q)`, whose rows of the table are checked as values of the
page's formulas only.

## References

* A. Grothendieck, folder 76, p. 45; modernised reading `transcripts/76/76.modern.tex`
-/

@[expose] public section

namespace Grothendieck.Folder76FiniteGroups

variable (F : Type*) [Field F] [Fintype F]

local notation "q" => Fintype.card F

/-- The projective line over `𝔽_q` has `q + 1` points. -/
@[montpellier "76, 45"]
theorem card_projectiveLine :
    Nat.card (Projectivization F (Fin 2 → F)) = q + 1 := by
  rw [Projectivization.card_of_finrank_two F (Fin 2 → F) (by simp), Nat.card_eq_fintype_card]

theorem one_le_card : 1 ≤ q := Fintype.card_pos

/-- **Page 45.** `card GL(2, 𝔽_q) = q (q - 1)² (q + 1) = q^N (q - 1)^r card (G/B)(𝔽_q)`, with
`N = 1`, `r = 2` and `G/B = ℙ¹`. -/
@[montpellier "76, 45"]
theorem page45_card_GL_two :
    Nat.card (GL (Fin 2) F) = q * (q - 1) ^ 2 * (q + 1) ∧
      Nat.card (GL (Fin 2) F) =
        q ^ 1 * (q - 1) ^ 2 * Nat.card (Projectivization F (Fin 2 → F)) := by
  have h1 := one_le_card F
  have h2 : 1 ≤ q ^ 2 := Nat.one_le_pow _ _ h1
  have h3 : q ≤ q ^ 2 := by nlinarith
  have hGL : Nat.card (GL (Fin 2) F) = q * (q - 1) ^ 2 * (q + 1) := by
    rw [Matrix.card_GL_field, Fin.prod_univ_two]
    simp only [Fin.val_zero, pow_zero, Fin.val_one, pow_one]
    zify [h1, h2, h3]
    ring
  refine ⟨hGL, ?_⟩
  rw [hGL, card_projectiveLine, pow_one]

/-- **Page 45.** `card SL(2, 𝔽_q) = q (q - 1) (q + 1)`. -/
@[montpellier "76, 45"]
theorem page45_card_SL_two :
    Nat.card (Matrix.SpecialLinearGroup (Fin 2) F) = q * (q - 1) * (q + 1) := by
  have hq : 0 < q - 1 := by
    have := Fintype.one_lt_card (α := F)
    omega
  rw [Matrix.card_SL, (page45_card_GL_two F).1, Nat.card_units, Nat.card_eq_fintype_card]
  rw [show q * (q - 1) ^ 2 * (q + 1) = q * (q - 1) * (q + 1) * (q - 1) by ring]
  exact Nat.mul_div_cancel _ hq

/-- **Page 45, boxed.** `card GL(3, 𝔽_q) = card 𝔽_q^* · q^N (q - 1)^r ∏_λ (q^{d_λ} - 1)/(q - 1)`
with `N = 3`, `r = 2`, `d_λ = 2, 3`: the page's formula for `GP(2, 𝔽_q) = GL(3, 𝔽_q)/𝔽_q^*`. -/
@[montpellier "76, 45"]
theorem page45_card_GL_three :
    Nat.card (GL (Fin 3) F) = (q - 1) * (q ^ 3 * (q - 1) ^ 2 * (q + 1) * (q ^ 2 + q + 1)) := by
  have h1 := one_le_card F
  have h2 : 1 ≤ q ^ 3 := Nat.one_le_pow _ _ h1
  have h3 : q ≤ q ^ 3 := by nlinarith [Nat.one_le_pow 2 q h1]
  have h4 : q ^ 2 ≤ q ^ 3 := Nat.pow_le_pow_right h1 (by norm_num)
  rw [Matrix.card_GL_field, Fin.prod_univ_three]
  simp only [Fin.val_zero, pow_zero, Fin.val_one, pow_one, Fin.val_two]
  zify [h1, h2, h3, h4]
  ring

/-- **The table of page 45.** Its rows `GL(1)`, `Aff(1)`, `SL(2)` (and `GP(1)`), `GL(2)`, `Aff(2)`
at `q = 2, 3, 4, 5` are the values of `q - 1`, `q (q - 1)`, `q (q - 1) (q + 1)`,
`q (q - 1)² (q + 1)`, `q³ (q - 1)² (q + 1)`; the last row is written `24`, `9 · 48`, `16 · 180`,
`25 · 480`. -/
@[montpellier "76, 45"]
theorem page45_table :
    [2, 3, 4, 5].map (fun m : ℕ => m - 1) = [1, 2, 3, 4] ∧
      [2, 3, 4, 5].map (fun m : ℕ => m * (m - 1)) = [2, 6, 12, 20] ∧
      [2, 3, 4, 5].map (fun m : ℕ => m * (m - 1) * (m + 1)) = [6, 24, 60, 120] ∧
      [2, 3, 4, 5].map (fun m : ℕ => m * (m - 1) ^ 2 * (m + 1)) = [6, 48, 180, 480] ∧
      [2, 3, 4, 5].map (fun m : ℕ => m ^ 3 * (m - 1) ^ 2 * (m + 1)) =
        [24, 9 * 48, 16 * 180, 25 * 480] := by
  decide

/-- **Page 45: the Poincaré series of `G/B`.** For `GL₂` (`r = 2`, `d_λ = 1, 2`), with
`t = √q`, the page's `P_{G/B} = (1 - T²)^r / ∏ (1 - T^{2d_λ})` gives `1/(q + 1)`, which is not
the number `q + 1` of points of `G/B = ℙ¹`; the inverse quotient
`∏ (1 - T^{2d_λ}) / (1 - T²)^r` gives it. -/
@[montpellier "76, 45"]
theorem page45_poincare :
    ((1 - (q : ℚ)) ^ 2 / ((1 - q) * (1 - q ^ 2)) ≠
        Nat.card (Projectivization F (Fin 2 → F))) ∧
      ((1 - (q : ℚ)) * (1 - q ^ 2) / (1 - q) ^ 2 =
        Nat.card (Projectivization F (Fin 2 → F))) := by
  have hq : (1 : ℚ) < q := by exact_mod_cast Fintype.one_lt_card (α := F)
  have h1 : (1 - (q : ℚ)) ≠ 0 := by linarith
  have h2 : (1 + (q : ℚ)) ≠ 0 := by linarith
  have h3 : (1 - (q : ℚ) ^ 2) ≠ 0 := by nlinarith
  rw [card_projectiveLine]
  push_cast
  constructor
  · rw [show (1 - (q : ℚ)) ^ 2 / ((1 - q) * (1 - q ^ 2)) = 1 / (q + 1) by
      field_simp
      ring]
    rw [Ne, div_eq_iff (by linarith)]
    nlinarith
  · field_simp
    ring

/-- **Page 45: the Poincaré series for the page's own example `GP(2)`.** With `N = 3`, `r = 2`,
`d_λ = 2, 3`, the page's `card G(𝔽_q) = q^N (q - 1)^r card (G/B)(𝔽_q)` gives
`card (G/B)(𝔽_q) = card GP(2, 𝔽_q) / (q³ (q - 1)²)`, with
`card GP(2, 𝔽_q) = card GL(3, 𝔽_q) / (q - 1)`. At `T = √q` the page's
`(1 - T²)^r / ∏ (1 - T^{2d_λ})` is `(1 - q)² / ((1 - q²)(1 - q³))`, which is not that number;
the inverse quotient `∏ (1 - q^{d_λ}) / (1 - q)^r = (q + 1)(q² + q + 1)` is. -/
@[montpellier "76, 45"]
theorem page45_poincare_GP_two :
    ((1 - (q : ℚ)) ^ 2 / ((1 - q ^ 2) * (1 - q ^ 3)) ≠
        Nat.card (GL (Fin 3) F) / (((q : ℚ) - 1) * (q ^ 3 * (q - 1) ^ 2))) ∧
      ((1 - (q : ℚ) ^ 2) * (1 - q ^ 3) / (1 - q) ^ 2 =
        Nat.card (GL (Fin 3) F) / (((q : ℚ) - 1) * (q ^ 3 * (q - 1) ^ 2))) := by
  have hq : (1 : ℚ) < q := by exact_mod_cast Fintype.one_lt_card (α := F)
  have h1 : (1 - (q : ℚ)) ≠ 0 := by linarith
  have h2 : (1 - (q : ℚ) ^ 2) ≠ 0 := by nlinarith
  have h3 : (1 - (q : ℚ) ^ 3) ≠ 0 := by
    have : (1 : ℚ) < q ^ 3 := one_lt_pow₀ hq (by norm_num)
    linarith
  have h4 : ((q : ℚ) - 1) ≠ 0 := by linarith
  have h5 : (q : ℚ) ≠ 0 := by linarith
  have hflags : (Nat.card (GL (Fin 3) F) : ℚ) / (((q : ℚ) - 1) * (q ^ 3 * (q - 1) ^ 2)) =
      (q + 1) * (q ^ 2 + q + 1) := by
    rw [page45_card_GL_three]
    push_cast [Nat.cast_sub (one_le_card F)]
    field_simp
  rw [hflags]
  constructor
  · rw [show (1 - (q : ℚ)) ^ 2 / ((1 - q ^ 2) * (1 - q ^ 3)) =
        1 / ((q + 1) * (q ^ 2 + q + 1)) by
      field_simp
      ring]
    have hX : (1 : ℚ) < (q + 1) * (q ^ 2 + q + 1) := by nlinarith
    rw [Ne, div_eq_iff (by positivity)]
    nlinarith
  · field_simp
    ring

end Grothendieck.Folder76FiniteGroups
