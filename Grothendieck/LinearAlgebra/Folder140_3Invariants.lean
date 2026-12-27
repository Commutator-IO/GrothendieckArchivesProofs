/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.LinearAlgebra.Folder140_3Borel
import Grothendieck.Attr

/-!
# Folder 140-3, pages 201, 202: the « invariants adéliques » `(μ, c, d, t, u)`

The pages take `μ ∈ Ẑ^*`, its signs `ε₂ ≡ μ (4)`, `ε₃ ≡ μ (3)`, and `c, d, t, u ∈ Ẑ`, and ask for
matrices `α = (a b; c d)`, `β = (r s; t u)` with `det α = ε₃`, `det β = 1` and the « relation des
lacets » `α ρ(α)⁻¹ = ε₂ (β σ_∞(β)⁻¹) l₁^ν`, `ν = (μ − 1)/2`. The statements are proved here over
any commutative ring `R`, for signs `ε₂, ε₃ = ±1` and `ν ∈ R` with no hypothesis of congruence:
that `ε₂ ≡ μ (4)` and `ε₃ ≡ μ (3)` follows (`congr_four`, `congr_three` of `Folder140_3Borel`).

* `exists_isSol_iff` (Proposition of page 201): there are solutions with the second rows `(c, d)`,
  `(t, u)` if and only if `ε₃(c² + cd + d²) = ε₂(t² + u²) = 1/μ`, (88);
* `IsSol.smul`, `IsSol.existsUnique` (pages 201, 202): they form a torsor under `R`, `n` acting by
  `(α, β) ↦ (ε₀ⁿα, ε₀ⁿβ)`;
* `exists_isSol_congr_iff` (Corollaire of page 202): there are solutions with `α ≡ β ≡ 1 (2)` if
  and only if moreover `c ≡ t ≡ 0`, `d ≡ u ≡ 1 (2)`, (89);
* `IsSol.smul_congr`, `IsSol.existsUnique_congr`: these form a torsor under `R`, `n` acting by `(α,
  β) ↦ (l₀ⁿα, l₀ⁿβ)`, `l₀ = ε₀²`, if `2` is not a zero divisor in `R`, as in `Ẑ`.

Not formalised: the margin of page 201 (for each `μ` there are `c, d, t, u` with (88)), and the
Scholie of page 202 on the elements of `𝒩^{!∼}_{0,3}`.

The pages were located through the transcription of KokunoYumeto/grothendieck-longue-marche
(edition 18, AI-produced, checked by no person) and read on the Montpellier facsimile; page numbers
are ours (the archivists').

## References

* A. Grothendieck, cote 140-3, pp. 201, 202; `docs/review/folder-140-inventory.md`
-/

@[expose] public section

namespace Grothendieck.Folder140_3

open Matrix

variable {R : Type*} [CommRing R]

/-- The one-parameter subgroup `ε₁^x = σ_∞(ε₀^x) = (1, 0; x, 1)`; `l₁^n = ε₁^{2n}`. -/
def epsOneG (x : R) : GL (Fin 2) R := sigG * epsG x * sigG⁻¹

lemma epsOneG_val (x : R) : (epsOneG x).val = !![1, 0; x, 1] := by
  rw [epsOneG, Units.val_mul, Units.val_mul, sigG_val, epsG_val, sigG_inv_val]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- `ε₁ = ρ(ε₀)`. -/
lemma epsOneG_eq_rho (x : R) : rhoG * epsG x * rhoG⁻¹ = epsOneG x := by
  refine Units.ext ?_
  rw [Units.val_mul, Units.val_mul, epsOneG_val, rhoG_val, epsG_val, rhoG_inv_val]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Page 201: the solutions `(α, β)` of `det α = ε₃`, `det β = 1`, `α ρ(α)⁻¹ = ε₂ (β σ_∞(β)⁻¹)
l₁^ν`. -/
@[montpellier "140-3, 201"]
structure IsSol (α β : GL (Fin 2) R) (e₂ e₃ n : R) : Prop where
  /-- `a d − b c = ε₃` -/
  detα : α.val.det = e₃
  /-- `r u − s t = 1` -/
  detβ : β.val.det = 1
  /-- the « relation des lacets » -/
  rel : (α * rhoG * α⁻¹ * rhoG⁻¹).val = e₂ • (β * sigG * β⁻¹ * sigG⁻¹ * epsOneG (2 * n)).val

/-- Page 201, (88), the necessity: `ε₃(c² + cd + d²) = ε₂(t² + u²) = 1/μ`, `μ = 2ν + 1`. -/
@[montpellier "140-3, 201"]
theorem IsSol.eqs {α β : GL (Fin 2) R} {e₂ e₃ n : R}
    (h₃ : e₃ = 1 ∨ e₃ = -1) (h : IsSol α β e₂ e₃ n) :
    (2 * n + 1) * (e₃ * (α.val 1 0 ^ 2 + α.val 1 0 * α.val 1 1 + α.val 1 1 ^ 2)) = 1 ∧
      (2 * n + 1) * (e₂ * (β.val 1 0 ^ 2 + β.val 1 1 ^ 2)) = 1 := by
  have e3 := sign_sq h₃
  have hd := h.detα
  have h01 := congr_fun (congr_fun h.rel 0) 1
  have h10 := congr_fun (congr_fun h.rel 1) 0
  have h11 := congr_fun (congr_fun h.rel 1) 1
  rw [Matrix.det_fin_two] at hd
  simp only [Units.val_mul, inv_val_of_det e3 h.detα, inv_val_of_det (one_mul 1) h.detβ,
    epsOneG_val, sigG_val, rhoG_val, sigG_inv_val, rhoG_inv_val, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h01 h10 h11
  have h1 : (2 * n + 1) *
      (e₃ * (α.val 1 0 ^ 2 + α.val 1 0 * α.val 1 1 + α.val 1 1 ^ 2)) = 1 := by
    linear_combination -h10 + e₃ * hd + e3 + h01 + 2 * n * h11
  exact ⟨h1, by linear_combination h1 - (2 * n + 1) * h11⟩

/-- An explicit solution with the second rows `(c, d)`, `(t, u)`. -/
lemma exists_isSol {c d t u e₂ e₃ n : R} (h₂ : e₂ = 1 ∨ e₂ = -1) (h₃ : e₃ = 1 ∨ e₃ = -1)
    (h1 : (2 * n + 1) * (e₃ * (c ^ 2 + c * d + d ^ 2)) = 1)
    (h2 : (2 * n + 1) * (e₂ * (t ^ 2 + u ^ 2)) = 1) :
    ∃ α β : GL (Fin 2) R, IsSol α β e₂ e₃ n ∧
      α.val = !![(2 * n + 1) * (c + d), -((2 * n + 1) * c); c, d] ∧
      β.val = !![(2 * n + 1) * e₂ * u, -((2 * n + 1) * e₂ * t); t, u] := by
  have e2 := sign_sq h₂
  have e3 := sign_sq h₃
  let α' : Matrix (Fin 2) (Fin 2) R := !![(2 * n + 1) * (c + d), -((2 * n + 1) * c); c, d]
  let β' : Matrix (Fin 2) (Fin 2) R := !![(2 * n + 1) * e₂ * u, -((2 * n + 1) * e₂ * t); t, u]
  have h1' : (2 * n + 1) * (c ^ 2 + c * d + d ^ 2) = e₃ := by
    linear_combination e₃ * h1 - (2 * n + 1) * (c ^ 2 + c * d + d ^ 2) * e3
  have h2' : (2 * n + 1) * (t ^ 2 + u ^ 2) = e₂ := by
    linear_combination e₂ * h2 - (2 * n + 1) * (t ^ 2 + u ^ 2) * e2
  have hα : α'.det = e₃ := by
    rw [Matrix.det_fin_two_of]
    linear_combination h1'
  have hβ : β'.det = 1 := by
    rw [Matrix.det_fin_two_of]
    linear_combination h2
  let α : GL (Fin 2) R := Matrix.GeneralLinearGroup.mk'' α' (by
    rw [hα]
    exact IsUnit.of_mul_eq_one _ e3)
  let β : GL (Fin 2) R := Matrix.GeneralLinearGroup.mk'' β' (by rw [hβ]; exact isUnit_one)
  have hαv : α.val = α' := rfl
  have hβv : β.val = β' := rfl
  refine ⟨α, β, ⟨hα, hβ, ?_⟩, rfl, rfl⟩
  have hαi := inv_val_of_det e3 (X := α) hα
  have hβi := inv_val_of_det (one_mul 1) (X := β) hβ
  ext i j
  simp only [Units.val_mul, hαi, hβi, hαv, hβv, epsOneG_val, sigG_val, rhoG_val, sigG_inv_val,
    rhoG_inv_val, α', β']
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Fin.zero_eta, Fin.mk_one, Fin.isValue] <;>
    grind

/-- **Page 201, Proposition.** There are `a, b, r, s` such that `α = (a b; c d)`, `β = (r s; t u)`
satisfy `det α = ε₃`, `det β = 1` and the « relation des lacets » if and only if `ε₃(c² + cd + d²)
= ε₂(t² + u²) = 1/μ`, (88), `μ = 2ν + 1`. -/
@[montpellier "140-3, 201"]
theorem exists_isSol_iff {c d t u e₂ e₃ n : R} (h₂ : e₂ = 1 ∨ e₂ = -1) (h₃ : e₃ = 1 ∨ e₃ = -1) :
    (∃ α β : GL (Fin 2) R, IsSol α β e₂ e₃ n ∧ α.val 1 0 = c ∧ α.val 1 1 = d ∧ β.val 1 0 = t ∧
      β.val 1 1 = u) ↔
    (2 * n + 1) * (e₃ * (c ^ 2 + c * d + d ^ 2)) = 1 ∧
      (2 * n + 1) * (e₂ * (t ^ 2 + u ^ 2)) = 1 := by
  constructor
  · rintro ⟨α, β, h, rfl, rfl, rfl, rfl⟩
    exact h.eqs h₃
  · rintro ⟨h1, h2⟩
    obtain ⟨α, β, h, ha, hb⟩ := exists_isSol h₂ h₃ h1 h2
    exact ⟨α, β, h, by rw [ha]; rfl, by rw [ha]; rfl, by rw [hb]; rfl, by rw [hb]; rfl⟩

lemma epsG_inv (x : R) : (epsG x)⁻¹ = epsG (-x) :=
  inv_eq_of_mul_eq_one_right (by rw [← epsG_add, add_neg_cancel, epsG_zero])

lemma epsOneG_add (x y : R) : epsOneG (x + y) = epsOneG x * epsOneG y := by
  rw [epsOneG, epsG_add, epsOneG, epsOneG]
  group

lemma epsG_row (x : R) (α : GL (Fin 2) R) (j : Fin 2) :
    (epsG x * α).val 1 j = α.val 1 j ∧ (epsG x * α).val 0 j = α.val 0 j - x * α.val 1 j := by
  constructor
  · simp [epsG_val, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [epsG_val, Matrix.mul_apply, Fin.sum_univ_two, sub_eq_add_neg]

lemma epsG_det (x : R) (α : GL (Fin 2) R) : (epsG x * α).val.det = α.val.det := by
  rw [Units.val_mul, Matrix.det_mul, epsG, borel_det, Units.val_one, one_mul]

/-- Pages 201, 202: `(α, β) ↦ (ε₀ⁿα, ε₀ⁿβ)` preserves the solutions, and the second rows by
`epsG_row`. -/
@[montpellier "140-3, 201", montpellier "140-3, 202"]
theorem IsSol.smul {α β : GL (Fin 2) R} {e₂ e₃ n : R} (h : IsSol α β e₂ e₃ n) (x : R) :
    IsSol (epsG x * α) (epsG x * β) e₂ e₃ n where
  detα := (epsG_det x α).trans h.detα
  detβ := (epsG_det x β).trans h.detβ
  rel := by
    have h1 : epsG x * α * rhoG * (epsG x * α)⁻¹ * rhoG⁻¹ =
        epsG x * (α * rhoG * α⁻¹ * rhoG⁻¹) * epsOneG (-x) := by
      rw [← epsOneG_eq_rho, ← epsG_inv]
      group
    have h2 : epsG x * β * sigG * (epsG x * β)⁻¹ * sigG⁻¹ * epsOneG (2 * n) =
        epsG x * (β * sigG * β⁻¹ * sigG⁻¹ * epsOneG (2 * n)) * epsOneG (-x) := by
      have h3 : epsOneG (2 * n) * epsOneG (-x) = epsOneG (-x) * epsOneG (2 * n) := by
        rw [← epsOneG_add, ← epsOneG_add, add_comm]
      have h4 : epsOneG (-x) = sigG * (epsG x)⁻¹ * sigG⁻¹ := by rw [epsOneG, epsG_inv]
      rw [mul_assoc _ _ (epsOneG (-x)), mul_assoc _ _ (epsOneG (-x)), h3,
        h4]
      group
    rw [h1, h2, Units.val_mul, Units.val_mul, h.rel, Matrix.mul_smul, Matrix.smul_mul,
      ← Units.val_mul, ← Units.val_mul]

/-- Two matrices with the same second row and the same determinant `±1` differ by an `ε₀ˣ`. -/
lemma exists_epsG {α α' : GL (Fin 2) R} {e : R} (he : e * e = 1) (h : α.val.det = e)
    (h' : α'.val.det = e) (h0 : α'.val 1 0 = α.val 1 0) (h1 : α'.val 1 1 = α.val 1 1) :
    ∃ x, α' = epsG x * α := by
  rw [Matrix.det_fin_two] at h h'
  rw [h0, h1] at h'
  refine ⟨-(e * (α.val 0 0 * (α'.val 0 1 - α.val 0 1) - α.val 0 1 * (α'.val 0 0 - α.val 0 0))),
    ?_⟩
  apply glExt
  · rw [(epsG_row _ _ _).2]
    linear_combination (α.val 0 0 - α'.val 0 0) * he + e * α.val 0 0 * h' -
      e * α'.val 0 0 * h
  · rw [(epsG_row _ _ _).2]
    linear_combination (α.val 0 1 - α'.val 0 1) * he + e * α.val 0 1 * h' -
      e * α'.val 0 1 * h
  · rw [(epsG_row _ _ _).1, h0]
  · rw [(epsG_row _ _ _).1, h1]

/-- **Page 201, Proposition**, the second part: two solutions with the same `(c, d)`, `(t, u)`
differ by one and only one `x`, so that the solutions form a torsor under `R`. -/
@[montpellier "140-3, 201"]
theorem IsSol.existsUnique {α β α' β' : GL (Fin 2) R} {e₂ e₃ n : R}
    (h₃ : e₃ = 1 ∨ e₃ = -1) (h : IsSol α β e₂ e₃ n) (h' : IsSol α' β' e₂ e₃ n)
    (h0 : α'.val 1 0 = α.val 1 0) (h1 : α'.val 1 1 = α.val 1 1) (h2 : β'.val 1 0 = β.val 1 0)
    (h3 : β'.val 1 1 = β.val 1 1) : ∃! x, α' = epsG x * α ∧ β' = epsG x * β := by
  have e3 := sign_sq h₃
  have hq := (h.eqs h₃).1
  obtain ⟨x, hx⟩ := exists_epsG e3 h.detα h'.detα h0 h1
  obtain ⟨y, hy⟩ := exists_epsG (one_mul 1) h.detβ h'.detβ h2 h3
  -- an `ε₀ᶻ` that fixes `α ρ α⁻¹` is `1`
  have key : ∀ z, IsSol (epsG z * α) β e₂ e₃ n → z = 0 := by
    intro z hz
    have hr := hz.rel.trans h.rel.symm
    have hr' : epsG z * (α * rhoG * α⁻¹) = α * rhoG * α⁻¹ * epsG z := by
      have := Units.ext hr
      rw [mul_left_inj, _root_.mul_inv_rev] at this
      rw [← mul_inv_eq_iff_eq_mul]
      refine Eq.trans ?_ this
      group
    have h00 := congr_arg (fun g : GL (Fin 2) R => g.val 0 0) hr'
    simp only [Units.val_mul, inv_val_of_det e3 h.detα, epsG_val, rhoG_val, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] at h00
    have h5 : z * (e₃ * (α.val 1 0 ^ 2 + α.val 1 0 * α.val 1 1 + α.val 1 1 ^ 2)) = 0 := by
      linear_combination h00
    linear_combination (2 * n + 1) * h5 - z * hq
  have hxy : x = y := by
    have h4 := h'.smul (-y)
    rw [hx, hy, ← mul_assoc, ← mul_assoc, ← epsG_add, ← epsG_add, neg_add_cancel, epsG_zero,
      one_mul] at h4
    linear_combination key _ h4
  subst hxy
  refine ⟨x, ⟨hx, hy⟩, fun z hz => ?_⟩
  have h6 : epsG z * α = epsG x * α := hz.1.symm.trans hx
  have h7 := key (z - x) (by
    rw [sub_eq_add_neg, add_comm, epsG_add, mul_assoc, h6, ← mul_assoc, ← epsG_add,
      neg_add_cancel, epsG_zero, one_mul]
    exact h)
  linear_combination h7

/-- `α ≡ 1 (2)`. -/
def IsOneModTwo (α : GL (Fin 2) R) : Prop :=
  2 ∣ α.val 0 0 - 1 ∧ 2 ∣ α.val 0 1 ∧ 2 ∣ α.val 1 0 ∧ 2 ∣ α.val 1 1 - 1

/-- **Page 202, Corollaire.** There are solutions with `α ≡ β ≡ 1 (2)` if and only if moreover `c ≡
t ≡ 0 (2)`, `d ≡ u ≡ 1 (2)`, (89). -/
@[montpellier "140-3, 202"]
theorem exists_isSol_congr_iff {c d t u e₂ e₃ n : R} (h₂ : e₂ = 1 ∨ e₂ = -1)
    (h₃ : e₃ = 1 ∨ e₃ = -1) :
    (∃ α β : GL (Fin 2) R, IsSol α β e₂ e₃ n ∧ α.val 1 0 = c ∧ α.val 1 1 = d ∧ β.val 1 0 = t ∧
      β.val 1 1 = u ∧ IsOneModTwo α ∧ IsOneModTwo β) ↔
    ((2 * n + 1) * (e₃ * (c ^ 2 + c * d + d ^ 2)) = 1 ∧
      (2 * n + 1) * (e₂ * (t ^ 2 + u ^ 2)) = 1) ∧
      (2 ∣ c ∧ 2 ∣ t) ∧ 2 ∣ d - 1 ∧ 2 ∣ u - 1 := by
  constructor
  · rintro ⟨α, β, h, rfl, rfl, rfl, rfl, ha, hb⟩
    exact ⟨h.eqs h₃, ⟨ha.2.2.1, hb.2.2.1⟩, ha.2.2.2, hb.2.2.2⟩
  · rintro ⟨⟨h1, h2⟩, ⟨⟨c', rfl⟩, t', rfl⟩, ⟨d', hd⟩, u', hu⟩
    obtain ⟨α, β, h, ha, hb⟩ := exists_isSol h₂ h₃ h1 h2
    obtain ⟨f, hf⟩ : 2 ∣ e₂ - 1 := by
      rcases h₂ with rfl | rfl
      · exact ⟨0, by ring⟩
      · exact ⟨-1, by ring⟩
    refine ⟨α, β, h, by rw [ha]; rfl, by rw [ha]; rfl, by rw [hb]; rfl, by rw [hb]; rfl, ?_, ?_⟩
    · unfold IsOneModTwo
      rw [ha]
      refine ⟨⟨n * (2 * c' + d) + c' + d', ?_⟩, ⟨-((2 * n + 1) * c'), ?_⟩, ⟨c', rfl⟩, d', hd⟩
      · change (2 * n + 1) * (2 * c' + d) - 1 = _
        linear_combination hd
      · change -((2 * n + 1) * (2 * c')) = _
        ring
    · unfold IsOneModTwo
      rw [hb]
      refine ⟨⟨n * e₂ * u + f * u + u', ?_⟩, ⟨-((2 * n + 1) * e₂ * t'), ?_⟩, ⟨t', rfl⟩, u', hu⟩
      · change (2 * n + 1) * e₂ * u - 1 = _
        linear_combination u * hf + hu
      · change -((2 * n + 1) * e₂ * (2 * t')) = _
        ring

/-- Page 202: `(α, β) ↦ (l₀ⁿα, l₀ⁿβ)`, `l₀ = ε₀²`, preserves the condition `α ≡ 1 (2)`. -/
@[montpellier "140-3, 202"]
theorem IsOneModTwo.smul {α : GL (Fin 2) R} (h : IsOneModTwo α) (x : R) :
    IsOneModTwo (epsG (2 * x) * α) := by
  obtain ⟨⟨p, hp⟩, ⟨q, hq⟩, h3, h4⟩ := h
  unfold IsOneModTwo
  rw [(epsG_row _ _ _).1, (epsG_row _ _ _).1, (epsG_row _ _ _).2, (epsG_row _ _ _).2]
  exact ⟨⟨p - x * α.val 1 0, by linear_combination hp⟩,
    ⟨q - x * α.val 1 1, by linear_combination hq⟩, h3, h4⟩

/-- **Page 202, Corollaire**, the second part: if `2` is not a zero divisor in `R`, two solutions
`≡ 1 (2)` with the same `(c, d)`, `(t, u)` differ by one and only one `l₀ˣ`. -/
@[montpellier "140-3, 202"]
theorem IsSol.existsUnique_congr (hR : ∀ x : R, 2 * x = 0 → x = 0) {α β α' β' : GL (Fin 2) R}
    {e₂ e₃ n : R} (h₃ : e₃ = 1 ∨ e₃ = -1) (h : IsSol α β e₂ e₃ n)
    (h' : IsSol α' β' e₂ e₃ n) (h0 : α'.val 1 0 = α.val 1 0) (h1 : α'.val 1 1 = α.val 1 1)
    (h2 : β'.val 1 0 = β.val 1 0) (h3 : β'.val 1 1 = β.val 1 1) (ha : IsOneModTwo α)
    (ha' : IsOneModTwo α') : ∃! x, α' = epsG (2 * x) * α ∧ β' = epsG (2 * x) * β := by
  obtain ⟨x, hx, hu⟩ := h.existsUnique h₃ h' h0 h1 h2 h3
  obtain ⟨-, ⟨q, hq⟩, -, ⟨p, hp⟩⟩ := ha
  obtain ⟨-, ⟨q', hq'⟩, -, -⟩ := ha'
  have h4 : α'.val 0 1 = α.val 0 1 - x * α.val 1 1 := by rw [hx.1, (epsG_row _ _ _).2]
  have hxx : x = 2 * (q - q' - x * p) := by linear_combination h4 - hq' + hq - x * hp
  refine ⟨q - q' - x * p, ?_, fun y hy => ?_⟩
  · change α' = epsG (2 * (q - q' - x * p)) * α ∧ β' = epsG (2 * (q - q' - x * p)) * β
    rw [← hxx]
    exact hx
  · have h5 := hu _ hy
    have h6 := hR (y - (q - q' - x * p)) (by linear_combination h5 + hxx)
    linear_combination h6

end Grothendieck.Folder140_3
