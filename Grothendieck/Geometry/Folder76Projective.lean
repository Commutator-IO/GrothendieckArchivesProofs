/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
import Grothendieck.Attr

/-!
# Folder 76, pages 50 and 62: the cube and projective geometry

Two remarks of the cube run of folder 76 that bring in projective maps.

* Page 50, after the Corollary `Aut((𝔹, σ)) ≃ Aut_aff(C) ≃ Aut_ord(Comb(C))`: « Au lieu de
  `Isom_aff(C, C')` on peut aussi écrire `Isom_proj(C, C')` ». For `n = 1` this fails: the
  homography `t ↦ (2t + 1)/(t + 2)` of the real projective line maps the segment `[-1, 1]` onto
  itself, fixing its two ends, and is not affine, while the maquette of the segment has only the
  two automorphisms `±id`. (For `n ≥ 2` the vertices contain a projective frame, as the reading
  notes; that is not formalised.)
* Page 62, on the « cube gauche » `∂C/σ = P(E)`: « `p(F̄) ⊂ p(F̄') ⇔ F̄ ⊂ F̄'` », `p` sending a
  point to the line through it. For two opposite facets `F̄`, `F̄' = σ F̄` the images are equal and
  `F̄ ⊄ F̄'`; the figure next to the statement draws exactly this for the square, the opposite
  sides `a`, `c` becoming one arc. The equivalence holds for the cells of `∂C/σ`, faces up to
  `σ` (`F̄ ⊂ F̄'` or `F̄ ⊂ σ F̄'`), as the reading corrects it; that is not formalised.

## Main results

* `page50_proj_one`: the homography `t ↦ (2t + 1)/(t + 2)` is a bijection of `[-1, 1]` onto
  itself fixing `±1`, and agrees with no affine map on `[-1, 1]`.
* `page62`: for `n ≥ 1`, the opposite facets `{x₀ = 1}` and `{x₀ = -1}` of `[-1, 1]ⁿ` have the
  same lines through the origin, and the first is not contained in the second.

## References

* A. Grothendieck, folder 76, pp. 50, 61–62; modernised reading `transcripts/76/76.modern.tex`
-/

@[expose] public section

namespace Grothendieck.Folder76Projective

open Set

/-- The homography of page 50's counterexample, `t ↦ (2t + 1)/(t + 2)`. -/
noncomputable def homography (t : ℝ) : ℝ := (2 * t + 1) / (t + 2)

theorem homography_mem {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) : homography t ∈ Icc (-1 : ℝ) 1 := by
  obtain ⟨h1, h2⟩ := ht
  have hp : 0 < t + 2 := by linarith
  unfold homography
  constructor
  · rw [le_div_iff₀ hp]
    linarith
  · rw [div_le_iff₀ hp]
    linarith

/-- **Page 50, for `n = 1`.** The homography `t ↦ (2t + 1)/(t + 2)` of the projective line maps
the segment `[-1, 1]` bijectively onto itself, fixes its ends `±1`, and agrees with no affine map
on it: `Isom_proj` is larger than `Isom_aff` for the segment. -/
@[montpellier "76, 50"]
theorem page50_proj_one :
    BijOn homography (Icc (-1) 1) (Icc (-1) 1) ∧ homography (-1) = -1 ∧ homography 1 = 1 ∧
      ∀ a b : ℝ, ¬ ∀ t ∈ Icc (-1 : ℝ) 1, homography t = a * t + b := by
  refine ⟨⟨fun t ht => homography_mem ht, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro s hs t ht hst
    have hs' : 0 < s + 2 := by linarith [hs.1]
    have ht' : 0 < t + 2 := by linarith [ht.1]
    unfold homography at hst
    rw [div_eq_div_iff hs'.ne' ht'.ne'] at hst
    nlinarith
  · intro y hy
    obtain ⟨h1, h2⟩ := hy
    have hp : 0 < 2 - y := by linarith
    refine ⟨(2 * y - 1) / (2 - y), ⟨?_, ?_⟩, ?_⟩
    · rw [le_div_iff₀ hp]
      linarith
    · rw [div_le_iff₀ hp]
      linarith
    · unfold homography
      field_simp
      ring
  · norm_num [homography]
  · norm_num [homography]
  · intro a b h
    have h0 := h 0 ⟨by norm_num, by norm_num⟩
    have h1 := h 1 ⟨by norm_num, le_refl _⟩
    have hm := h (-1) ⟨le_refl _, by norm_num⟩
    norm_num [homography] at h0 h1 hm
    linarith

/-- The cube `[-1, 1]ⁿ`. -/
def cube (n : ℕ) : Set (Fin n → ℝ) := univ.pi fun _ => Icc (-1) 1

/-- The closed facet `{x ∈ C | x i = c}` (`c = ±1`). -/
def facet {n : ℕ} (i : Fin n) (c : ℝ) : Set (Fin n → ℝ) := {x | x ∈ cube n ∧ x i = c}

/-- `p(A)`: the points of `P(E)` that `A` meets, i.e. the lines through the origin spanned by
the points of `A`. -/
def lines {n : ℕ} (A : Set (Fin n → ℝ)) : Set (Submodule ℝ (Fin n → ℝ)) :=
  (fun x => ℝ ∙ x) '' A

/-- **Page 62.** « `p(F̄) ⊂ p(F̄') ⇔ F̄ ⊂ F̄'` » fails for two opposite facets: `F̄ = {x₀ = 1}` and
`F̄' = σ F̄ = {x₀ = -1}` have the same image in `P(E)`, and `F̄ ⊄ F̄'`. -/
@[montpellier "76, 62"]
theorem page62 {n : ℕ} (i : Fin n) :
    lines (facet i 1) ⊆ lines (facet i (-1)) ∧ ¬ facet i 1 ⊆ facet i (-1) := by
  refine ⟨?_, fun h => ?_⟩
  · rintro _ ⟨x, ⟨hx, hxi⟩, rfl⟩
    refine ⟨-x, ⟨fun j _ => ?_, by simp [hxi]⟩, ?_⟩
    · obtain ⟨h1, h2⟩ := hx j (mem_univ j)
      exact ⟨by simp only [Pi.neg_apply]; linarith, by simp only [Pi.neg_apply]; linarith⟩
    · change ℝ ∙ (-x) = ℝ ∙ x
      rw [← Set.neg_singleton, Submodule.span_neg]
  · have h1 : (fun _ => (1 : ℝ)) ∈ facet i 1 :=
      ⟨fun _ _ => ⟨by norm_num, le_refl _⟩, rfl⟩
    have := (h h1).2
    norm_num at this

end Grothendieck.Folder76Projective
