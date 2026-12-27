/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import Grothendieck.NumberTheory.Folder78Programme
import Grothendieck.Attr

/-!
# Folder 78, pages 16–17: the admissible `s₀` form a torsor under the commutant

Pages 16–17 of folder 78 (transcription `transcripts/78/batch-01.fr.tex`, reading
`transcripts/78/78.modern.tex`) announce (« on verra ») that, for the `φ` coming from regular
polygons, `σ = σ₁` and `σ' = σ₀` are reflections with distinct lines, that a point `s₀` is
admissible (`σ₁ s₀ = s₀`, and `s₀, us₀, u²s₀` not aligned, `u = σ₀σ₁`) iff it lies on
`D*_σ = D_σ − D_σ'`, and that the admissible points form a torsor under the commutant `𝔊` of
`φ(Γ)`. The reflections and the simply transitive action of `𝔊` on `D*_σ` are
`Folder78Programme.IsRegular.reflection` and `Folder78Programme.prop3_torsor`; this file adds
the identification of the admissible points with `D*_σ`. Page numbers are those of the archive
(our transcription).

Everything is stated for a unimodular realisation in coordinates of type `(α, 0)`
(`Folder78Realisations.HasCoords σ₀ σ₁ s₀ α 0`), which every finite unimodular regular polygon has
(`Folder78Programme.IsRegular.reflection`).

## Main results

* `collinear_model`: in `k²`, `p`, `p + (a, 0)`, `p + (b, a)` are aligned iff `a = 0`.
* `admissible_iff`: `x` is admissible iff `σ₁ x = x` and `σ₀ x ≠ x`, i.e. `x ∈ D*_σ`; in the
  coordinates, `x = (t, t)` and the alignment determinant is `(1 + (α − 2)t)²`.
* `page17`: the admissible points form a torsor under the commutant: `s₀` is admissible, the
  commutant preserves admissibility, and it acts simply transitively on the admissible points.

## References

* A. Grothendieck, folder 78 (Montpellier), pp. 16–19.
-/

@[expose] public section

namespace Grothendieck.Folder78Admissible

open Folder78Polygons Folder78Realisations Folder78Programme

variable {k : Type*} [Field k]

/-- In `k²`, the points `p`, `q = p + (a, 0)`, `r = p + (b, a)` are aligned iff `a = 0`. -/
theorem collinear_model {p q r : k × k} {a b : k} (h1 : q - p = (a, 0)) (h2 : r - p = (b, a)) :
    Collinear k ({p, q, r} : Set (k × k)) ↔ a = 0 := by
  constructor
  · intro hc
    by_contra ha
    rw [collinear_iff_of_mem (p₀ := p) (Set.mem_insert _ _)] at hc
    obtain ⟨v, hv⟩ := hc
    obtain ⟨r1, e1⟩ := hv q (by simp)
    obtain ⟨r2, e2⟩ := hv r (by simp)
    rw [vadd_eq_add, ← sub_eq_iff_eq_add, h1] at e1
    rw [vadd_eq_add, ← sub_eq_iff_eq_add, h2] at e2
    have f1 : a = r1 * v.1 := by simpa using congrArg Prod.fst e1
    have f2 : (0 : k) = r1 * v.2 := by simpa using congrArg Prod.snd e1
    have f3 : a = r2 * v.2 := by simpa using congrArg Prod.snd e2
    have hr1 : r1 ≠ 0 := fun h => ha (by rw [f1, h, zero_mul])
    have hv2 : v.2 = 0 := (mul_eq_zero.1 f2.symm).resolve_left hr1
    exact ha (by rw [f3, hv2, mul_zero])
  · intro ha
    have hq : q = p := by rw [← sub_eq_zero, h1, ha, Prod.mk_zero_zero]
    rw [hq, Set.insert_idem]
    exact collinear_pair k p r

variable {V P : Type*} [AddCommGroup V] [Module k V] [AddTorsor V P]

/-- A point `x` is admissible for `(σ₀, σ₁)` (p. 16, (13)): `σ₁ x = x` and `x, ux, u²x` are not
aligned, `u = σ₀σ₁`. -/
def Admissible (σ₀ σ₁ : P ≃ᵃ[k] P) (x : P) : Prop :=
  σ₁ x = x ∧ ¬ Collinear k {x, (σ₀ * σ₁) x, (σ₀ * σ₁) ((σ₀ * σ₁) x)}

theorem collinear_map_iff (e : P ≃ᵃ[k] k × k) (a b c : P) :
    Collinear k {e a, e b, e c} ↔ Collinear k {a, b, c} := by
  rw [← not_iff_not, ← affineIndependent_iff_not_collinear_set,
    ← affineIndependent_iff_not_collinear_set, ← e.affineIndependent_iff]
  have : (⇑e ∘ ![a, b, c]) = ![e a, e b, e c] := by
    ext i : 1
    fin_cases i <;> rfl
  rw [this]

variable {σ₀ σ₁ : P ≃ᵃ[k] P} {s₀ : P} {α : k}

/-- **Pages 16–17.** For a unimodular realisation, a point `x` with `σ₁ x = x` is admissible
(`x, ux, u²x` not aligned) iff `σ₀ x ≠ x`: the admissible points are those of
`D*_σ = D_σ − D_σ'`. In the coordinates `x = (t, t)`, and `x, ux, u²x` are aligned iff
`1 + (α − 2)t = 0`, iff `σ₀ x = x`. -/
@[montpellier "78, 16–17"]
theorem admissible_iff (he : HasCoords σ₀ σ₁ s₀ α 0) (x : P) :
    Admissible σ₀ σ₁ x ↔ σ₁ x = x ∧ σ₀ x ≠ x := by
  refine and_congr_right fun hx => ?_
  obtain ⟨e, -, h0, h1⟩ := he
  have fx : (e x).2 = (e x).1 := by
    have := congrArg Prod.fst (h1 x)
    rw [hx] at this
    exact this.symm
  have hu : ∀ z, e ((σ₀ * σ₁) z) = σ0 α 0 (σ1 (e z)) := fun z => by
    rw [aff_mul_apply, h0, h1]
  have hfix : σ₀ x = x ↔ 1 + (α - 2) * (e x).1 = 0 := by
    rw [← e.injective.eq_iff, h0, Prod.ext_iff]
    simp only [σ0]
    rw [fx]
    constructor
    · rintro ⟨h, -⟩
      linear_combination h
    · intro h
      exact ⟨by linear_combination h, by ring⟩
  have k1 : σ0 α 0 (σ1 (e x)) - e x = (1 + (α - 2) * (e x).1, 0) := by
    simp only [σ0, σ1, Prod.ext_iff, Prod.fst_sub, Prod.snd_sub]
    rw [fx]
    constructor <;> ring
  have k2 : σ0 α 0 (σ1 (σ0 α 0 (σ1 (e x)))) - e x =
      (1 - 2 * (e x).1 + α * (1 - (e x).1 + α * (e x).1), 1 + (α - 2) * (e x).1) := by
    simp only [σ0, σ1, Prod.ext_iff, Prod.fst_sub, Prod.snd_sub]
    rw [fx]
    constructor <;> ring
  rw [← collinear_map_iff e, hu, hu, hu, collinear_model k1 k2]
  exact not_congr hfix.symm

/-- **Pages 16–19, « on verra ».** For a unimodular realisation, the admissible points form a
torsor under the commutant `𝔊` of `φ(Γ)` (the affinities commuting with `σ₀` and `σ₁`): `s₀` is
admissible, `𝔊` preserves admissibility, and `𝔊` acts simply transitively on the admissible
points (`prop3_torsor` on `D*_σ`, with `admissible_iff`). -/
@[montpellier "78, 16–17"]
theorem page17 (he : HasCoords σ₀ σ₁ s₀ α 0) :
    Admissible σ₀ σ₁ s₀ ∧
      (∀ f : P ≃ᵃ[k] P, Commutes f σ₀ σ₁ → ∀ x, Admissible σ₀ σ₁ x →
        Admissible σ₀ σ₁ (f x)) ∧
      ∀ x y, Admissible σ₀ σ₁ x → Admissible σ₀ σ₁ y →
        ∃! f : P ≃ᵃ[k] P, Commutes f σ₀ σ₁ ∧ f x = y := by
  refine ⟨(admissible_iff he s₀).2 ?_, fun f hf x hx => ?_, fun x y hx hy => ?_⟩
  · obtain ⟨e, hs, h0, h1⟩ := he
    refine ⟨e.injective ?_, fun h => ?_⟩
    · rw [h1, hs]
      rfl
    · have := congrArg (fun z => (e z).1) h
      simp only [h0, hs, σ0] at this
      norm_num at this
  · rw [admissible_iff he] at hx ⊢
    refine ⟨by rw [← hf.2, hx.1], fun h => hx.2 (f.injective ?_)⟩
    rw [hf.1, h]
  · rw [admissible_iff he] at hx hy
    exact prop3_torsor he hx.1 hy.1 hx.2 hy.2

end Grothendieck.Folder78Admissible
