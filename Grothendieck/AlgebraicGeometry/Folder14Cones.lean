/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
import Grothendieck.Attr

/-!
# Folder 14, page 95: the positive cone of a surface is self-polar

Page 95 of folder 14 (transcription `transcripts/14/batch-05.fr.tex`, second transcription
Book II) compares, in the real Néron–Severi space of a projective surface, the cone `P⁺` of
effective classes, the cone `Q⁺ = {x | x² ≥ 0, x·a ≥ 0}` (`a` ample) and the ample cone `R`.
He uses that `Q⁺` is its own polar (« comme `Q⁺ = Q^{+∘}` ») to deduce from the boxed
`Q̊⁺ ⊂ P⁺` that `P^{+∘} ⊂ Q⁺`.

## The model

By the Hodge index theorem the intersection form on `NS(X) ⊗ ℝ` has signature `(1, ρ − 1)`; it
is the form `x·y = t s − ⟪v, w⟫` on `ℝ × E`, `E` a real inner product space, with the ample
class `a = (1, 0)`. The index theorem is the hypothesis carried by this model; Riemann–Roch,
effective and ample classes are not formalised.

## Main results

* `mem_posCone_iff`: `x ∈ Q⁺` iff `‖v‖ ≤ t`.
* `polar_posCone` (p. 95): `Q⁺ = Q^{+∘}`.
* `polar_subset_posCone` (p. 95): if `Q̊⁺ ⊂ P` then `P° ⊂ Q⁺`, for any set `P` (the deduction
  « d'où par polarité » from the boxed `Q̊⁺ ⊂ P⁺`).

## References

* A. Grothendieck, folder 14, p. 95.
* S. Kleiman, Toward a numerical theory of ampleness, Ann. of Math. 84 (1966).
-/

@[expose] public section

namespace Grothendieck.Folder14.Cones

open RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The intersection form of signature `(1, dim E)` on `ℝ × E`. -/
def form (x y : ℝ × E) : ℝ :=
  x.1 * y.1 - ⟪x.2, y.2⟫

/-- The ample class `a = (1, 0)`. -/
def ampleClass : ℝ × E :=
  (1, 0)

/-- `Q⁺ = {x | x² ≥ 0, x·a ≥ 0}` (p. 95). -/
def posCone : Set (ℝ × E) :=
  {x | 0 ≤ form x x ∧ 0 ≤ form x ampleClass}

/-- `Q̊⁺ = {x | x² > 0, x·a ≥ 0}` (p. 95). -/
def posConeInt : Set (ℝ × E) :=
  {x | 0 < form x x ∧ 0 ≤ form x ampleClass}

/-- The polar `P° = {x | x·y ≥ 0 for all y ∈ P}`. -/
def polar (P : Set (ℝ × E)) : Set (ℝ × E) :=
  {x | ∀ y ∈ P, 0 ≤ form x y}

theorem form_self (x : ℝ × E) : form x x = x.1 ^ 2 - ‖x.2‖ ^ 2 := by
  simp [form, sq]

theorem form_ampleClass (x : ℝ × E) : form x ampleClass = x.1 := by
  simp [form, ampleClass]

theorem mem_posCone_iff (x : ℝ × E) : x ∈ posCone ↔ ‖x.2‖ ≤ x.1 := by
  change 0 ≤ form x x ∧ 0 ≤ form x ampleClass ↔ _
  rw [form_self, form_ampleClass]
  have hn := norm_nonneg x.2
  constructor
  · rintro ⟨h1, h2⟩
    nlinarith
  · intro h
    exact ⟨by nlinarith, hn.trans h⟩

theorem posConeInt_subset : (posConeInt : Set (ℝ × E)) ⊆ posCone :=
  fun _ hx => ⟨hx.1.le, hx.2⟩

theorem posCone_subset_polar : (posCone : Set (ℝ × E)) ⊆ polar posCone := by
  intro x hx y hy
  rw [mem_posCone_iff] at hx hy
  have hcs : ⟪x.2, y.2⟫ ≤ ‖x.2‖ * ‖y.2‖ := real_inner_le_norm _ _
  have := mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx)
  simp only [form]
  linarith

/-- (p. 95, « d'où par polarité ») If `Q̊⁺ ⊂ P`, then `P° ⊂ Q⁺`. -/
@[montpellier "14, 95"]
theorem polar_subset_posCone {P : Set (ℝ × E)} (hP : posConeInt ⊆ P) :
    polar P ⊆ posCone := by
  intro x hx
  rw [mem_posCone_iff]
  have hn := norm_nonneg x.2
  have ht : 0 ≤ x.1 := by
    have := hx ampleClass (hP ⟨by rw [form_self]; simp [ampleClass],
      by rw [form_ampleClass]; simp [ampleClass]⟩)
    simpa [form, ampleClass] using this
  by_contra! hlt
  set δ := ‖x.2‖ - x.1 with hδ
  have hδpos : 0 < δ := by linarith
  let y : ℝ × E := (‖x.2‖ + δ / 2, x.2)
  have hy : y ∈ posConeInt := by
    refine ⟨?_, ?_⟩
    · rw [form_self]
      change 0 < (‖x.2‖ + δ / 2) ^ 2 - ‖x.2‖ ^ 2
      nlinarith
    · rw [form_ampleClass]
      change 0 ≤ ‖x.2‖ + δ / 2
      positivity
  have h := hx y (hP hy)
  simp only [form, y, real_inner_self_eq_norm_sq] at h
  nlinarith

/-- (p. 95) « comme `Q⁺ = Q^{+∘}` »: the positive cone is its own polar. -/
@[montpellier "14, 95"]
theorem polar_posCone : polar (posCone : Set (ℝ × E)) = posCone :=
  le_antisymm (polar_subset_posCone posConeInt_subset) posCone_subset_polar

end Grothendieck.Folder14.Cones
