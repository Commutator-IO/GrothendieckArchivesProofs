/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.LinearAlgebra.Folder140_3Borel
import Grothendieck.Attr

/-!
# Folder 140-3, pp. 21–22 and 146–160: the matrices of `α_0`, `f`, `g` and `u`

The end of section 44 of the notes takes the relation of loops to `GL(2, Ẑ)`. The statements here
hold over any commutative ring `R`, with the matrices `sigG`, `rhoG`, `epsG` of
`Folder140_3Borel`, and `l_0^n = epsG (2 n)`. We write `α_0 = (a, b; c, d)`, `f = (r, s; t, u)`,
`ξ = α_0 ρ(α_0)⁻¹ = (A, B; C, D)`, `φ = f σ_∞(f)⁻¹ = (R, S; T, U)` and `μ = 2 ν + 1`.

## What is proved

* `norm_eq_sign`, pages 146 and 147, (44) and (45): the sign in `ξ = ε l_0^ν φ` is that of
  `g ρ(g) ρ²(g) = ε`.
* `val_xi`, `val_phi`, page 148, (51)–(55).
* `rel_iff`, `rel_last`, page 150, (57), (61) and (62): the relation `ξ = ε l_0^ν φ` is equivalent
  to three equations, and the fourth one of (62) follows from them.
* `val_alpha`, `val_g`, page 152, (64) and (65).
* `sign_eq`, `comm_eq_iff`, page 153, (68 bis) and (69); `scalar_of_conj`, page 153: `(67)` and
  `(68)` determine the matrix `u` up to a scalar `λ`, and `λ² = 1` if `det u` is given.
* `commute_rho_iff`, `det_commutant`, pages 153 and 154, (70) and (71).
* `inner_iff_isSquare_det`, page 22, (5): the map from the units modulo squares to the outer
  automorphisms of `SL(2)` is well defined and injective.
* `loop_mul`, page 158, (79).
* `IsData162.loop_form`, `IsData162.eq_84`, `IsData162.eq_82`, pages 159 and 160, (81), (84) and
  (82).

The multiplier in terms of `ξ` or `φ`, (58) and (59), and the matrix `u` with (75)–(78), are in
`Folder140_3Borel` (`theoreme_p150`, `theoreme_p157`); `val_g` identifies the matrix `g` of
`theoreme_p157` with that of (65).

As read, (48), page 148, is `ab - cd = δ`; pages 151, 159 and 160 have `δ = ad - bc`, which we take.

The pages were located through the transcription of KokunoYumeto/grothendieck-longue-marche
(edition 18, AI-produced, checked by no person) and read on the Montpellier facsimile; page numbers
are ours (the archivists').

## References

* A. Grothendieck, cote 140-3, pp. 21–22, 146–160; `docs/review/folder-140-inventory.md`
-/

@[expose] public section

namespace Grothendieck.Folder140_3

open Matrix

namespace Multiplier

section Abstract

variable {E : Type*} [Group E] {ρ z : E}

/-- Pages 146 and 147, (44) and (45): let `ξ = α_0 ρ(α_0)⁻¹ = z L φ` and
`g = (L f)⁻¹ (L φ) ρ(L f)`, where `z` is central with `z² = 1` and `ρ³` is central. Then
`g = z α ρ(α)⁻¹` for `α = (L f)⁻¹ α_0`, and `g ρ(g) ρ²(g) = z`; so `ξ = L φ` if and only if
`g ρ(g) ρ²(g) = 1`. On the pages `z = ε · 1`, `ε = ±1`, `L = l_0^ν`, in `SL(2, Ẑ)`, where
`ρ³ = -1`. -/
@[montpellier "140-3, 146–147"]
theorem norm_eq_sign (hz : ∀ x, Commute z x) (hz2 : z ^ 2 = 1) (h3 : ∀ x, Commute (ρ ^ 3) x)
    {α₀ f L φ g : E} (hξ : α₀ * (ρ * α₀ * ρ⁻¹)⁻¹ = z * (L * φ))
    (hg : g = (L * f)⁻¹ * (L * φ) * (ρ * (L * f) * ρ⁻¹)) :
    g = z * ((L * f)⁻¹ * α₀ * (ρ * ((L * f)⁻¹ * α₀) * ρ⁻¹)⁻¹) ∧
      g * (ρ * g * ρ⁻¹) * (ρ ^ 2 * g * (ρ ^ 2)⁻¹) = z ∧
      (α₀ * (ρ * α₀ * ρ⁻¹)⁻¹ = L * φ ↔ g * (ρ * g * ρ⁻¹) * (ρ ^ 2 * g * (ρ ^ 2)⁻¹) = 1) := by
  have hzz : z * z = 1 := by rw [← sq, hz2]
  have h1 : g = z * ((L * f)⁻¹ * α₀ * (ρ * ((L * f)⁻¹ * α₀) * ρ⁻¹)⁻¹) := by
    have h4 : L * φ = z * (α₀ * (ρ * α₀ * ρ⁻¹)⁻¹) := by rw [hξ, ← mul_assoc z z, hzz, one_mul]
    rw [hg, h4, ← mul_assoc (L * f)⁻¹ z, ← (hz _).eq]
    group
  have h2 : g * (ρ * g * ρ⁻¹) * (ρ ^ 2 * g * (ρ ^ 2)⁻¹) = z := by
    generalize (L * f)⁻¹ * α₀ = α at h1
    have h5 : g * ρ = z * (α * ρ * α⁻¹) := by rw [h1]; group
    calc g * (ρ * g * ρ⁻¹) * (ρ ^ 2 * g * (ρ ^ 2)⁻¹) = (g * ρ) ^ 3 * (ρ ^ 3)⁻¹ := by
          simp only [pow_succ, pow_zero, one_mul, _root_.mul_inv_rev, mul_assoc,
            inv_mul_cancel_left, mul_inv_cancel_left]
      _ = z ^ 3 * (α * ρ ^ 3 * α⁻¹) * (ρ ^ 3)⁻¹ := by rw [h5, (hz _).mul_pow, conj_pow]
      _ = z ^ 3 * (ρ ^ 3 * α * α⁻¹) * (ρ ^ 3)⁻¹ := by rw [(h3 α).eq]
      _ = z := by rw [pow_succ z, hz2]; group
  refine ⟨h1, h2, ?_⟩
  rw [h2, hξ]
  exact mul_eq_right

/-- Page 153, (68 bis): if `u ρ u⁻¹ = z' g ρ` with `z'` central, `z'² = 1`, and
`g ρ(g) ρ²(g) = z`, then `z' = z`; `ρ³` is central. On the page `z' = ε''` and `z = ε_2`. -/
@[montpellier "140-3, 153"]
theorem sign_eq {z' : E} (hz : ∀ x, Commute z' x) (hz2 : z' ^ 2 = 1) (h3 : ∀ x, Commute (ρ ^ 3) x)
    {u g : E} (hu : u * ρ * u⁻¹ = z' * (g * ρ))
    (hg : g * (ρ * g * ρ⁻¹) * (ρ ^ 2 * g * (ρ ^ 2)⁻¹) = z) : z' = z := by
  have h1 : g * (ρ * g * ρ⁻¹) * (ρ ^ 2 * g * (ρ ^ 2)⁻¹) = (g * ρ) ^ 3 * (ρ ^ 3)⁻¹ := by
    simp only [pow_succ, pow_zero, one_mul, _root_.mul_inv_rev, mul_assoc,
      inv_mul_cancel_left, mul_inv_cancel_left]
  have h2 := congr_arg (· ^ 3) hu
  simp only [conj_pow, (hz _).mul_pow] at h2
  rw [← (h3 u).eq, mul_inv_cancel_right, pow_succ z', hz2, one_mul] at h2
  rw [← hg, h1, eq_mul_inv_iff_mul_eq, h2, ← mul_assoc, ← sq, hz2, one_mul]

/-- Page 153, (69): `u ρ(u)⁻¹ = α ρ(α)⁻¹` if and only if `u = α u_0` with `u_0` commuting with
`ρ`. -/
@[montpellier "140-3, 153"]
theorem comm_eq_iff (u α : E) :
    u * (ρ * u * ρ⁻¹)⁻¹ = α * (ρ * α * ρ⁻¹)⁻¹ ↔ ∃ u₀, u = α * u₀ ∧ Commute u₀ ρ := by
  constructor
  · intro h
    refine ⟨α⁻¹ * u, by group, ?_⟩
    calc α⁻¹ * u * ρ = α⁻¹ * (u * (ρ * u * ρ⁻¹)⁻¹) * ρ * u := by group
      _ = ρ * (α⁻¹ * u) := by rw [h]; group
  · rintro ⟨u₀, rfl, h⟩
    calc _ = α * (u₀ * ρ) * u₀⁻¹ * α⁻¹ * ρ⁻¹ := by group
      _ = _ := by rw [h.eq]; group

end Abstract

variable {R : Type*} [CommRing R]

/-! ### Pages 148–150: the coefficients -/

/-- Page 148, (50), (52) and (54): the coefficients of `ξ = α_0 ρ(α_0)⁻¹`, for `det α_0 = δ = ±1`,
and `C + D - B = 1`. -/
@[montpellier "140-3, 148"]
theorem val_xi {α : GL (Fin 2) R} {a b c d e : R} (hα : α.val = !![a, b; c, d])
    (h : a * d - b * c = e) (he : e = 1 ∨ e = -1) :
    (α * rhoG * α⁻¹ * rhoG⁻¹).val =
        e • !![a ^ 2 + b ^ 2 + a * b - (a * c + b * d + b * c), a * c + b * d + b * c;
          a * c + b * d + a * d - (c ^ 2 + d ^ 2 + c * d), c ^ 2 + d ^ 2 + c * d] ∧
      (α * rhoG * α⁻¹ * rhoG⁻¹).val 1 0 + (α * rhoG * α⁻¹ * rhoG⁻¹).val 1 1 -
        (α * rhoG * α⁻¹ * rhoG⁻¹).val 0 1 = 1 := by
  have ee := sign_sq he
  have h1 : (α * rhoG * α⁻¹ * rhoG⁻¹).val =
      e • !![a ^ 2 + b ^ 2 + a * b - (a * c + b * d + b * c), a * c + b * d + b * c;
        a * c + b * d + a * d - (c ^ 2 + d ^ 2 + c * d), c ^ 2 + d ^ 2 + c * d] := by
    have hd : α.val.det = e := by rw [hα, Matrix.det_fin_two_of, h]
    rw [Units.val_mul, Units.val_mul, Units.val_mul, inv_val_of_det ee hd, hα, rhoG_val,
      rhoG_inv_val]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  refine ⟨h1, ?_⟩
  rw [h1]
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  linear_combination e * h + ee

/-- Page 148, (51), (53) and (55): `φ = f σ_∞(f)⁻¹ = f ᵗf`, for `det f = 1`; its coefficients. -/
@[montpellier "140-3, 148"]
theorem val_phi {f : GL (Fin 2) R} {r s t u : R} (hf : f.val = !![r, s; t, u])
    (h : r * u - s * t = 1) :
    (f * sigG * f⁻¹ * sigG⁻¹).val = f.val * f.valᵀ ∧
      (f * sigG * f⁻¹ * sigG⁻¹).val =
        !![r ^ 2 + s ^ 2, r * t + s * u; r * t + s * u, t ^ 2 + u ^ 2] := by
  have hd : f.val.det = 1 := by rw [hf, Matrix.det_fin_two_of, h]
  have h1 : (f * sigG * f⁻¹ * sigG⁻¹).val =
      !![r ^ 2 + s ^ 2, r * t + s * u; r * t + s * u, t ^ 2 + u ^ 2] := by
    rw [Units.val_mul, Units.val_mul, Units.val_mul, inv_val_of_det (one_mul 1) hd, hf, sigG_val,
      sigG_inv_val]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  refine ⟨?_, h1⟩
  rw [h1, hf]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- The relation (56) in coefficients. -/
lemma rel_coeff {α f : GL (Fin 2) R} {a b c d r s t u δ ε n : R} (hα : α.val = !![a, b; c, d])
    (hf : f.val = !![r, s; t, u]) (hδ : a * d - b * c = δ) (h1 : r * u - s * t = 1)
    (sδ : δ = 1 ∨ δ = -1) :
    (α * rhoG * α⁻¹ * rhoG⁻¹).val = ε • (epsG (2 * n) * (f * sigG * f⁻¹ * sigG⁻¹)).val ↔
      (δ * (a ^ 2 + b ^ 2 + a * b - (a * c + b * d + b * c)) =
          ε * (r ^ 2 + s ^ 2 - 2 * n * (r * t + s * u)) ∧
        δ * (a * c + b * d + b * c) = ε * (r * t + s * u - 2 * n * (t ^ 2 + u ^ 2))) ∧
      (δ * (a * c + b * d + a * d - (c ^ 2 + d ^ 2 + c * d)) = ε * (r * t + s * u) ∧
        δ * (c ^ 2 + d ^ 2 + c * d) = ε * (t ^ 2 + u ^ 2)) := by
  rw [(val_xi hα hδ sδ).1, Units.val_mul, (val_phi hf h1).2, epsG_val, ← Matrix.ext_iff,
    Fin.forall_fin_two, Fin.forall_fin_two, Fin.forall_fin_two]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul,
    zero_mul, zero_add, neg_mul, ← sub_eq_add_neg]

/-- Page 150, (61) and (62), the boxed equations: the relation of loops (56), `ξ = ε l_0^ν φ`, is
equivalent to `μ (c² + d² + c d) = δ`, `c² + d² + c d = ε δ (t² + u²)` and
`a c + b d + a d - (c² + d² + c d) = δ ε (r t + s u)`, where `μ = 2 ν + 1`. -/
@[montpellier "140-3, 149–150"]
theorem rel_iff {α f : GL (Fin 2) R} {a b c d r s t u δ ε n : R} (hα : α.val = !![a, b; c, d])
    (hf : f.val = !![r, s; t, u]) (hδ : a * d - b * c = δ) (h1 : r * u - s * t = 1)
    (sδ : δ = 1 ∨ δ = -1) (sε : ε = 1 ∨ ε = -1) :
    (α * rhoG * α⁻¹ * rhoG⁻¹).val = ε • (epsG (2 * n) * (f * sigG * f⁻¹ * sigG⁻¹)).val ↔
      (2 * n + 1) * (c ^ 2 + d ^ 2 + c * d) = δ ∧
        c ^ 2 + d ^ 2 + c * d = ε * δ * (t ^ 2 + u ^ 2) ∧
        a * c + b * d + a * d - (c ^ 2 + d ^ 2 + c * d) = δ * ε * (r * t + s * u) := by
  have dd := sign_sq sδ
  have ee := sign_sq sε
  rw [rel_coeff hα hf hδ h1 sδ]
  constructor
  · rintro ⟨⟨-, h01⟩, h10, h11⟩
    refine ⟨?_, ?_, ?_⟩
    · linear_combination δ * (h01 - h10 + 2 * n * h11) + dd * (a * d - b * c) -
        dd * (2 * n + 1) * (c ^ 2 + d ^ 2 + c * d) + hδ
    · linear_combination δ * h11 - (c ^ 2 + d ^ 2 + c * d) * dd
    · linear_combination δ * h10 - (a * c + b * d + a * d - (c ^ 2 + d ^ 2 + c * d)) * dd
  · rintro ⟨h2, h3, h4⟩
    have h11 : δ * (c ^ 2 + d ^ 2 + c * d) = ε * (t ^ 2 + u ^ 2) := by
      linear_combination δ * h3 + ε * (t ^ 2 + u ^ 2) * dd
    have h10 : δ * (a * c + b * d + a * d - (c ^ 2 + d ^ 2 + c * d)) = ε * (r * t + s * u) := by
      linear_combination δ * h4 + ε * (r * t + s * u) * dd
    have h01 : δ * (a * c + b * d + b * c) = ε * (r * t + s * u - 2 * n * (t ^ 2 + u ^ 2)) := by
      linear_combination h10 - 2 * n * h11 + δ * h2 - δ * hδ
    refine ⟨⟨?_, h01⟩, h10, h11⟩
    -- multiply by the unit `D`
    have h5 : (2 * n + 1) * (δ * (c ^ 2 + d ^ 2 + c * d)) = 1 := by linear_combination δ * h2 + dd
    have h6 : δ * (c ^ 2 + d ^ 2 + c * d) *
        (δ * (a ^ 2 + b ^ 2 + a * b - (a * c + b * d + b * c))) = 1 +
          δ * (a * c + b * d + b * c) *
            (δ * (a * c + b * d + a * d - (c ^ 2 + d ^ 2 + c * d))) := by
      linear_combination (a * d - b * c) ^ 2 * dd + (a * d - b * c + δ) * hδ + dd
    have h7 : ε * (t ^ 2 + u ^ 2) * (ε * (r ^ 2 + s ^ 2)) =
        1 + ε * (r * t + s * u) * (ε * (r * t + s * u)) := by
      linear_combination (r * u - s * t) ^ 2 * ee + (r * u - s * t + 1) * h1
    rw [h01, h10] at h6
    rw [← h11] at h7
    generalize δ * (a ^ 2 + b ^ 2 + a * b - (a * c + b * d + b * c)) = X at h6 ⊢
    generalize δ * (c ^ 2 + d ^ 2 + c * d) = D at *
    linear_combination (2 * n + 1) * (h6 - h7 + 2 * n * ε * (r * t + s * u) * h11) -
      (X - ε * (r ^ 2 + s ^ 2) + 2 * n * ε * (r * t + s * u)) * h5

/-- Page 150, (62), the last equation, which the margin deduces from the others. -/
@[montpellier "140-3, 150"]
theorem rel_last {α f : GL (Fin 2) R} {a b c d r s t u δ ε n : R} (hα : α.val = !![a, b; c, d])
    (hf : f.val = !![r, s; t, u]) (hδ : a * d - b * c = δ) (h1 : r * u - s * t = 1)
    (sδ : δ = 1 ∨ δ = -1) (sε : ε = 1 ∨ ε = -1)
    (h2 : (2 * n + 1) * (c ^ 2 + d ^ 2 + c * d) = δ)
    (h3 : c ^ 2 + d ^ 2 + c * d = ε * δ * (t ^ 2 + u ^ 2))
    (h4 : a * c + b * d + a * d - (c ^ 2 + d ^ 2 + c * d) = δ * ε * (r * t + s * u)) :
    a ^ 2 + b ^ 2 + a * b - (a * c + b * d + b * c) =
      δ * ε * (r ^ 2 + s ^ 2 - (2 * n + 1 - 1) * (r * t + s * u)) := by
  have h5 := ((rel_coeff hα hf hδ h1 sδ).1 ((rel_iff hα hf hδ h1 sδ sε).2 ⟨h2, h3, h4⟩)).1.1
  linear_combination δ * h5 -
    (a ^ 2 + b ^ 2 + a * b - (a * c + b * d + b * c)) * sign_sq sδ

/-! ### Pages 152–154: `α`, `g` and the commutant of `ρ` -/

/-- Page 152, (64): the coefficients of `α = f⁻¹ l_0^{-ν} α_0`. -/
@[montpellier "140-3, 152"]
theorem val_alpha {α f : GL (Fin 2) R} {a b c d r s t u : R} (n : R)
    (hα : α.val = !![a, b; c, d]) (hf : f.val = !![r, s; t, u]) (h1 : r * u - s * t = 1) :
    (f⁻¹ * epsG (-(2 * n)) * α).val =
      !![u * (a + 2 * n * c) - c * s, u * (b + 2 * n * d) - d * s;
        -t * (a + 2 * n * c) + c * r, -t * (b + 2 * n * d) + d * r] := by
  have hd : f.val.det = 1 := by rw [hf, Matrix.det_fin_two_of, h1]
  rw [Units.val_mul, Units.val_mul, inv_val_of_det (one_mul 1) hd, hf, hα, epsG_val]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Page 152, (65): the coefficients of `g = σ_∞(f)⁻¹ l_1^ν ρ(f)`; they depend on `μ = 2 ν + 1` and
on the second row of `f`. -/
@[montpellier "140-3, 152"]
theorem val_g {f : GL (Fin 2) R} {r s t u : R} (n : R) (hf : f.val = !![r, s; t, u])
    (h1 : r * u - s * t = 1) :
    ((sigG * f * sigG⁻¹)⁻¹ * (sigG * epsG (2 * n) * sigG⁻¹) * (rhoG * f * rhoG⁻¹)).val =
      !![1 + (2 * n + 1) * t * (t + u), -((2 * n + 1) * t ^ 2);
        (2 * n + 1) * u * (t + u) - 1, 1 - (2 * n + 1) * u * t] := by
  have hd : f.val.det = 1 := by rw [hf, Matrix.det_fin_two_of, h1]
  rw [show (sigG * f * sigG⁻¹)⁻¹ * (sigG * epsG (2 * n) * sigG⁻¹) * (rhoG * f * rhoG⁻¹) =
    sigG * f⁻¹ * epsG (2 * n) * sigG⁻¹ * rhoG * f * rhoG⁻¹ by group]
  simp only [Units.val_mul, inv_val_of_det (one_mul 1) hd, hf, epsG_val, sigG_val, sigG_inv_val,
    rhoG_val, rhoG_inv_val]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> grind

/-- Page 153, (70): the matrices that commute with `ρ` are the `p + q ρ = (p, q; -q, p + q)`. -/
@[montpellier "140-3, 153"]
theorem commute_rho_iff (M : Matrix (Fin 2) (Fin 2) R) :
    M * rhoG.val = rhoG.val * M ↔
      ∃ p q : R, M = p • (1 : Matrix (Fin 2) (Fin 2) R) + q • rhoG.val := by
  constructor
  · intro h
    have h1 := congr_fun (congr_fun h 0) 0
    have h2 := congr_fun (congr_fun h 0) 1
    simp only [rhoG_val, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1 h2
    refine ⟨M 0 0, M 0 1, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rhoG_val]
    · linear_combination -h1
    · linear_combination -h2
  · rintro ⟨p, q, rfl⟩
    simp [Matrix.add_mul, Matrix.mul_add]

/-- Pages 153 and 154, (70) and (71): `p + q ρ = (p, q; -q, p + q)`, and its determinant is
`p² + p q + q²`. -/
@[montpellier "140-3, 153–154"]
theorem det_commutant (p q : R) :
    p • (1 : Matrix (Fin 2) (Fin 2) R) + q • rhoG.val = !![p, q; -q, p + q] ∧
      (p • (1 : Matrix (Fin 2) (Fin 2) R) + q • rhoG.val).det = p ^ 2 + p * q + q ^ 2 := by
  have h1 : p • (1 : Matrix (Fin 2) (Fin 2) R) + q • rhoG.val = !![p, q; -q, p + q] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rhoG_val]
  refine ⟨h1, ?_⟩
  rw [h1, Matrix.det_fin_two_of]
  ring

/-- Page 153: two matrices `u`, `u'` that act in the same way on `σ_∞` and `ρ` differ by a scalar
`λ`, and `λ² = 1` if they have the same determinant. So (67) and (68) determine `u` up to a
scalar. -/
@[montpellier "140-3, 153"]
theorem scalar_of_conj {u u' : GL (Fin 2) R} (h1 : u' * sigG * u'⁻¹ = u * sigG * u⁻¹)
    (h2 : u' * rhoG * u'⁻¹ = u * rhoG * u⁻¹) :
    ∃ l : R, u'.val = l • u.val ∧ (u'.val.det = u.val.det → l ^ 2 = 1) := by
  have key {x : GL (Fin 2) R} (h : u' * x * u'⁻¹ = u * x * u⁻¹) :
      u⁻¹ * u' * x = x * (u⁻¹ * u') := by
    calc u⁻¹ * u' * x = u⁻¹ * (u' * x * u'⁻¹) * u' := by group
      _ = _ := by rw [h]; group
  have h3 := congr_arg Units.val (key h1)
  have h4 := congr_arg Units.val (key h2)
  rw [Units.val_mul _ sigG, Units.val_mul sigG] at h3
  rw [Units.val_mul _ rhoG, Units.val_mul rhoG] at h4
  obtain ⟨p, q, h5⟩ := (commute_rho_iff _).1 h4
  rw [h5, (det_commutant p q).1] at h3
  have h6 := congr_fun (congr_fun h3 0) 0
  have h7 := congr_fun (congr_fun h3 1) 0
  simp only [sigG_val, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h6 h7
  have h8 : q = 0 := by linear_combination h7
  rw [h8, zero_smul, add_zero] at h5
  have h9 : u'.val = p • u.val := by
    calc u'.val = u.val * (u⁻¹ * u').val := by rw [← Units.val_mul, mul_inv_cancel_left]
      _ = _ := by rw [h5, Matrix.mul_smul, Matrix.mul_one]
  refine ⟨p, h9, fun h => ?_⟩
  rw [h9, Matrix.det_smul, Fintype.card_fin] at h
  exact ((Matrix.isUnit_iff_isUnit_det _).1 u.isUnit).mul_right_cancel (h.trans (one_mul _).symm)

/-! ### Pages 21 and 22: the outer automorphisms of `SL(2)` -/

/-- Pages 21 and 22, (3) and (5), over any commutative ring; the pages have `Ẑ`. The matrix
`u ∈ GL(2, R)` induces on `SL(2, R)` an inner automorphism if and only if `u = λ u_0` with `λ` a
unit and `det u_0 = 1`, and if and only if `det u` is a square. So `det u` modulo squares
determines the outer class, and the map (5) from `R^*/R^{*2}` to the outer automorphisms is
injective. -/
@[montpellier "140-3, 21–22"]
theorem inner_iff_isSquare_det (u : GL (Fin 2) R) :
    ((∃ u₀ : GL (Fin 2) R, u₀.val.det = 1 ∧
        ∀ x : GL (Fin 2) R, x.val.det = 1 → u * x * u⁻¹ = u₀ * x * u₀⁻¹) ↔
      ∃ (l : Rˣ) (u₀ : GL (Fin 2) R), u₀.val.det = 1 ∧ u.val = (l : R) • u₀.val) ∧
    ((∃ (l : Rˣ) (u₀ : GL (Fin 2) R), u₀.val.det = 1 ∧ u.val = (l : R) • u₀.val) ↔
      IsSquare (Matrix.GeneralLinearGroup.det u)) := by
  have hdet {l : R} {u₀ : GL (Fin 2) R} (h : u.val = l • u₀.val) (h0 : u₀.val.det = 1) :
      u.val.det = l * l := by
    rw [h, Matrix.det_smul, Fintype.card_fin, h0, mul_one, sq]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rintro ⟨u₀, h0, h⟩
    obtain ⟨l, h1, -⟩ := scalar_of_conj (h sigG (by simp [sigG_val, Matrix.det_fin_two]))
      (h rhoG rhoG_det)
    have h2 : IsUnit (l * l) := hdet h1 h0 ▸ (Matrix.isUnit_iff_isUnit_det _).1 u.isUnit
    obtain ⟨l, rfl⟩ := isUnit_of_mul_isUnit_left h2
    exact ⟨l, u₀, h0, h1⟩
  · rintro ⟨l, u₀, h0, h⟩
    refine ⟨u₀, h0, fun x _ => ?_⟩
    have h1 : u * x = u₀ * x * u₀⁻¹ * u := by
      refine Units.ext ?_
      rw [Units.val_mul, Units.val_mul _ u, h, Matrix.mul_smul, Matrix.smul_mul, ← Units.val_mul,
        ← Units.val_mul, inv_mul_cancel_right]
    rw [h1, mul_inv_cancel_right]
  · rintro ⟨l, u₀, h0, h⟩
    exact ⟨l, Units.ext (hdet h h0)⟩
  · rintro ⟨l, h⟩
    have h1 : u.val.det = l * l := congr_arg Units.val h
    have h2 : (((l⁻¹ : Rˣ) : R) • u.val).det = 1 := by
      rw [Matrix.det_smul, Fintype.card_fin, h1, sq, mul_mul_mul_comm, Units.inv_mul, one_mul]
    refine ⟨l, Matrix.GeneralLinearGroup.mk'' _ (by rw [h2]; exact isUnit_one), h2, ?_⟩
    change u.val = (l : R) • (((l⁻¹ : Rˣ) : R) • u.val)
    rw [smul_smul, Units.mul_inv, one_smul]

/-! ### Pages 158–160 -/

/-- Page 158, (79): `l_0^n f`; the second row `(t, u)` does not change. -/
@[montpellier "140-3, 158"]
theorem loop_mul {f : GL (Fin 2) R} {r s t u : R} (n : R) (hf : f.val = !![r, s; t, u]) :
    (epsG (2 * n) * f).val = !![r - 2 * n * t, s - 2 * n * u; t, u] := by
  rw [Units.val_mul, hf, epsG_val]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

end Multiplier

open Multiplier

variable {R : Type*} [CommRing R]

/-- Page 159, (81): `l_0^{-ν} α_0 (c ρ + d) = δ (1, C; 0, D)`, where `(C, D)` is the second row of
`ξ = α_0 ρ(α_0)⁻¹`, for the data of page 162. -/
@[montpellier "140-3, 159"]
theorem IsData162.loop_form {α f : GL (Fin 2) R} {δ ε n : R} (h : IsData162 α f ε δ n) :
    (epsG (-(2 * n)) * α).val * (α.val 1 1 • 1 + α.val 1 0 • rhoG.val) =
      δ • !![1, (α * rhoG * α⁻¹ * rhoG⁻¹).val 1 0; 0, (α * rhoG * α⁻¹ * rhoG⁻¹).val 1 1] := by
  have hα := Matrix.eta_fin_two α.val
  have hf := Matrix.eta_fin_two f.val
  have hδ := h.detα
  have h1 := h.detf
  rw [Matrix.det_fin_two] at hδ h1
  have h2 := h.eqs.2
  have dd := sign_sq h.sign₃
  rw [(val_xi hα hδ h.sign₃).1, (det_commutant _ _).1, Units.val_mul, epsG_val]
  generalize α.val = A at *
  clear hα
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Fin.zero_eta, Fin.mk_one, Fin.isValue] <;>
    grind

/-- Page 160, (84): `f (t σ_∞ + u) τ_∞^{α_2} = δ l_0^{-ν} α_0 (c ρ + d)`, for the data of page 162;
`(c, d)` and `(t, u)` are the second rows of `α_0` and `f`, and `τ_∞^{α_2}` is `(1, 0; 0, ε_2)`. In
this formula `σ_∞` is `(0, 1; -1, 0)`, as in (74) and (75), so `t σ_∞ + u = (u, t; -t, u)`. -/
@[montpellier "140-3, 160"]
theorem IsData162.eq_84 {α f : GL (Fin 2) R} {δ ε n : R} (h : IsData162 α f ε δ n) :
    f.val * !![f.val 1 1, f.val 1 0; -f.val 1 0, f.val 1 1] * !![1, 0; 0, ε] =
      δ • ((epsG (-(2 * n)) * α).val * (α.val 1 1 • 1 + α.val 1 0 • rhoG.val)) := by
  have hf := Matrix.eta_fin_two f.val
  have hd := h.detf
  rw [Matrix.det_fin_two] at hd
  have h1 := h.rel
  rw [Units.val_mul (epsG _), (val_phi hf hd).2, epsG_val] at h1
  have h2 := congr_fun (congr_fun h1 1) 0
  have h3 := congr_fun (congr_fun h1 1) 1
  rw [h.loop_form, h2, h3, smul_smul, sign_sq h.sign₃, one_smul]
  generalize f.val = F at *
  clear hf
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Fin.zero_eta, Fin.mk_one, Fin.isValue] <;>
    grind

/-- Page 160, (82): `u = δ μ α (c ρ + d)`, where `u = μ (u, ε_2 t; -t, ε_2 u)` is the matrix (75),
`α = f⁻¹ l_0^{-ν} α_0` and `μ = 2 ν + 1`. Formula (80), page 159, is the case `δ = 1`. -/
@[montpellier "140-3, 159–160"]
theorem IsData162.eq_82 {α f : GL (Fin 2) R} {δ ε n : R} (h : IsData162 α f ε δ n) :
    mat75 (2 * n + 1) ε (f.val 1 0) (f.val 1 1) = (δ * (2 * n + 1)) •
      ((f⁻¹ * epsG (-(2 * n)) * α).val * (α.val 1 1 • 1 + α.val 1 0 • rhoG.val)) := by
  have h1 := congr_arg (fun M => (2 * n + 1) • (f⁻¹.val * M)) h.eq_84
  have h2 : (f⁻¹).val * f.val = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  simp only [← Matrix.mul_assoc, h2, Matrix.one_mul, Matrix.mul_smul, smul_smul,
    ← Units.val_mul] at h1
  rw [← mul_assoc f⁻¹] at h1
  rw [mul_comm δ, ← h1, mat75]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

end Grothendieck.Folder140_3
