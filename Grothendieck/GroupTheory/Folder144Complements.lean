/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.GroupTheory.Folder144Lifts
import Grothendieck.Attr

/-!
# Folder 144, pages 37 and 130: complements on braids and on the lifts

* `abracadabra_iff`, `boxed_implies` (p. 37): the « équation abracadabrante » in `ε₀`, `ρ'₀` is a
  commutation, and it follows from the boxed relations of the page.
* `abracadabra_not_sufficient` (p. 37): it does not imply them; in an abelian group it always holds.
  The page says that one may keep this equation alone.
* `gamF_commutator`, `rhoF_pow_six`, `gamF_one_mul_two` (p. 130): the action of `r̃₀`, `r̃₁`, `r̃_∞`
  on the commutator `[ũ, ṽ]`.

The relations and the formulas of p. 130 for the images of `ũ` and `ṽ` are those of p. 32, in
`Folder144Lifts` (`gamF`, `rhoF_apply`, `sigF_apply`, `autF_relations`).

## References

* A. Grothendieck, folder 144, pp. 37 and 130, transcription `transcripts/144/batch-02.fr.tex` and
  `batch-07.fr.tex`. The facsimile was read for both pages.
-/

@[expose] public section

namespace Grothendieck.Folder144

section Braid

variable {G : Type*} [Group G]

/-- P. 37: the two forms of the « équation abracadabrante », `e` being `ε₀` and `r` being `ρ'₀`. -/
@[montpellier "144, 37"]
theorem abracadabra_iff (e r : G) :
    r * e * r⁻¹ * e * r * e * (r⁻¹ * e⁻¹ * r * e⁻¹ * r⁻¹) * e⁻¹ = 1 ↔
      Commute (r * e * r⁻¹ * e * r) e := by
  have h : r⁻¹ * e⁻¹ * r * e⁻¹ * r⁻¹ = (r * e * r⁻¹ * e * r)⁻¹ := by group
  rw [h, commute_iff_eq, mul_inv_eq_one, mul_inv_eq_iff_eq_mul, eq_comm, eq_comm]

/-- P. 37: the boxed relations `ρ'₀ = (ρ'₀(ε₀)ε₀)²`, `[ρ'₀³, ε₀] = 1` imply the « équation
abracadabrante », the element on the left being `(ρ'₀(ε₀)ε₀)³`. -/
@[montpellier "144, 37"]
theorem boxed_implies {e r : G} (h : r = (r * e * r⁻¹ * e) ^ 2) (h' : Commute (r ^ 3) e) :
    r * e * r⁻¹ * e * r = (r * e * r⁻¹ * e) ^ 3 ∧ Commute (r * e * r⁻¹ * e * r) e := by
  obtain ⟨b, hb⟩ : ∃ b, b = r * e * r⁻¹ := ⟨_, rfl⟩
  rw [← hb] at h ⊢
  have h1 : b * e * r = (b * e) ^ 3 := by
    nth_rw 1 [h]
    rw [← pow_succ']
  refine ⟨h1, ?_⟩
  have h2 : r * (b * e) = b * e * r := by
    rw [h1]
    nth_rw 1 [h]
    rw [← pow_succ]
  have h3 : r * b * r⁻¹ = b * e * b⁻¹ := by
    rw [mul_inv_eq_iff_eq_mul]
    calc r * b = r * (b * e) * e⁻¹ := by group
      _ = b * e * b⁻¹ * (b * r * e⁻¹) := by rw [h2]; group
      _ = b * e * b⁻¹ * r := by rw [hb]; group
  have h4 : b * e * b = e * b * e := by
    have h7 : e = b * e * b * e⁻¹ * b⁻¹ := by
      calc e = r ^ 3 * e * (r ^ 3)⁻¹ := by rw [h'.eq, mul_inv_cancel_right]
        _ = r * (r * (r * e * r⁻¹) * r⁻¹) * r⁻¹ := by
          rw [pow_succ, sq]
          group
        _ = r * (b * e * b⁻¹) * r⁻¹ := by rw [← hb, h3]
        _ = r * b * r⁻¹ * (r * e * r⁻¹) * (r * b * r⁻¹)⁻¹ := by group
        _ = b * e * b * e⁻¹ * b⁻¹ := by
          rw [← hb, h3]
          group
    calc b * e * b = b * e * b * e⁻¹ * b⁻¹ * (b * e) := by group
      _ = e * b * e := by rw [← h7, mul_assoc]
  have h5 : (b * e) ^ 3 = (e * b * e) ^ 2 := by
    calc (b * e) ^ 3 = (b * e * b) * (e * b * e) := by
          rw [pow_succ, sq]
          simp only [mul_assoc]
      _ = (e * b * e) ^ 2 := by rw [h4, sq]
  have h6 : e * b * e * e = b * (e * b * e) := by
    nth_rw 1 [← h4]
    simp only [mul_assoc]
  have h7 : e * b * e * b = e * (e * b * e) := by
    calc e * b * e * b = e * (b * e * b) := by simp only [mul_assoc]
      _ = e * (e * b * e) := by rw [h4]
  rw [h1, h5, sq, commute_iff_eq, mul_assoc, h6, ← mul_assoc, h7, mul_assoc]

/-- P. 37: the « équation abracadabrante » does not imply the boxed relations, already in `ℤ`. The
page, read on the facsimile, says that one may keep it alone and that it implies the first one. -/
theorem abracadabra_not_sufficient : ∃ e r : Multiplicative ℤ,
    Commute (r * e * r⁻¹ * e * r) e ∧ r ≠ (r * e * r⁻¹ * e) ^ 2 :=
  ⟨1, .ofAdd 1, Commute.one_right _, by decide⟩

end Braid

/-- P. 130: `r̃₀`, `r̃₁` map `[ũ, ṽ] = ũṽũ⁻¹ṽ⁻¹` to its inverse, and so does `r̃_∞`. For `r̃₀` and
`r̃₁` the page writes it with `l'₀ = [ũ, ṽ]⁻¹`; for `r̃_∞` this is ours. -/
@[montpellier "144, 130"]
theorem gamF_commutator (i : Fin 3) :
    gamF i (uF * vF * uF⁻¹ * vF⁻¹) = (uF * vF * uF⁻¹ * vF⁻¹)⁻¹ := by
  revert i
  decide

/-- `ρ̃⁶ = (r̃₀r̃₁)⁶` acts by the inner automorphism of `[ũ, ṽ]⁻¹`, that is, of `l'₀` with the first
line of p. 130. In the presentation at the foot of the page `(r̃₀r̃₁)⁶` is written `[ũ, ṽ]`, with an
overwritten exponent. -/
theorem rhoF_pow_six : (gamF 0 * gamF 1) ^ 6 = MulAut.conj (uF * vF * uF⁻¹ * vF⁻¹)⁻¹ :=
  autF_ext (by decide) (by decide)

/-- P. 130, « NB »: `r̃₁r̃_∞ = (σ̃ρ̃)⁻¹ = ε̃₀⁻¹`, for the automorphisms of the free group. -/
@[montpellier "144, 130"]
theorem gamF_one_mul_two : gamF 1 * gamF 2 = epsF₀⁻¹ :=
  autF_ext (by decide) (by decide)

end Grothendieck.Folder144
