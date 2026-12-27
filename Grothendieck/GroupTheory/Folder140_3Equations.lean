/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.GroupTheory.Folder140_3Lift
import Grothendieck.Attr

/-!
# Folder 140-3, pp. 129–143: the relation of loops, and the equations it gives

Section 44 of the notes puts an automorphism `u` of `𝔊̂⁺_{0,3}` in the form `u(σ_∞) = h σ_∞`,
`u(ρ) = g ρ`, and the condition on the loops, `u(ε_0) = f⁻¹ ε_0^μ f`, in the form (11),
`σ_∞(h) g = σ_∞(f)⁻¹ l_1^ν ρ(f)`. Here `ε_0 = σ_∞ ρ`, `l_0 = ε_0²`, `μ = 2 ν + 1`, `σ_∞(x)` and
`ρ(x)` are the conjugates of `x`.

## What is proved

The computations hold in any group with two elements `σ`, `ρ`, `σ² = 1`. In place of `l_0^ν` we take
any element `L` that commutes with `ε_0 = σ ρ`; then `l_1^ν` is `σ(L) = ρ(L)`.

* `conj_loop`, `conj_loop_two`, page 135, (7) and (8): the elements `f_1` and `f_∞`.
* `conj_eps`, `loops_iff`, `loops_mul_left`, pages 135 to 137: (9), (11), and the change of `f` to
  `l_0^n f`.
* `inner_loops`, `inner_alpha`, `inner_beta`, pages 136 to 138: (12), (16) and (17).
* `val_g`, `eq_h_iff`, `eq_f_iff`, pages 139 to 141: (17), (13)–(16), and (20)–(24).
* `conj_tau`, page 141, 1): the multiplier `-μ`.
* `change_phi`, page 142, (26).
* `val_h`, `solution_alpha`, `solution_beta`, pages 142 and 143: (27)–(32).
* `commute_sigma_iff`, `conj_sigma_iff`, `sigma_tau_injective`, `mem_range_iff`, pages 130 and 131,
  (40) and (41), for the profinite group.

Formulas (33)–(38), pages 128 to 130, are in `Folder140_3Lift`.

## Formulas (27) to (32)

For `g = 1` and `η = L⁻¹ f ρ(f)⁻¹`, `η σ(η) = 1`, we find `σ(h) = σ(f⁻¹ L) η⁻¹ (f⁻¹ L)⁻¹` and
`h = (f⁻¹ L) η σ(f⁻¹ L)⁻¹`. As read, page 142 has `η` in the first formula, (27), and `η⁻¹` in the
second one, (28). `val_h_as_read_iff` says that the formula (28), as read, holds if and only if
`η² = 1`. With the exponents above, `h` is a `σ`-conjugate of `η` itself by `f⁻¹ L`, so (28 bis) is
not needed, and in (32) the factor `η⁻¹` goes away: `β = f⁻¹ L β_0`.

The pages were located through the transcription of KokunoYumeto/grothendieck-longue-marche
(edition 18, AI-produced, checked by no person) and read on the Montpellier facsimile; page numbers
are ours (the archivists').

## References

* A. Grothendieck, cote 140-3, pp. 129–143; `docs/review/folder-140-inventory.md`
-/

@[expose] public section

namespace Grothendieck.Folder140_3.Equations

section Abstract

variable {E : Type*} [Group E] {σ ρ : E}

/-! ### Pages 135–138: the relation of loops -/

/-- Page 135, (7) and (8): if `u(ρ) = g ρ` and `u(x) = f⁻¹ y f`, then
`u(ρ(x)) = f_1⁻¹ ρ(y) f_1` with `f_1 = ρ(f) g⁻¹`. On the page `x = ε_0` and `y = ε_0^μ`, or
`x = l_0` and `y = l_0^μ`. -/
@[montpellier "140-3, 135"]
theorem conj_loop (u : E →* E) {g f x y : E} (hρ : u ρ = g * ρ) (hx : u x = f⁻¹ * y * f) :
    u (ρ * x * ρ⁻¹) =
      (ρ * f * ρ⁻¹ * g⁻¹)⁻¹ * (ρ * y * ρ⁻¹) * (ρ * f * ρ⁻¹ * g⁻¹) := by
  rw [map_mul, map_mul, map_inv, hρ, hx]
  group

/-- Page 135, (7) and (8), for `f_∞ = ρ(f_1) g⁻¹ = ρ²(f) ρ(g)⁻¹ g⁻¹`. -/
@[montpellier "140-3, 135"]
theorem conj_loop_two (u : E →* E) {g f x y : E} (hρ : u ρ = g * ρ) (hx : u x = f⁻¹ * y * f) :
    ρ * (ρ * f * ρ⁻¹ * g⁻¹) * ρ⁻¹ * g⁻¹ = ρ ^ 2 * f * (ρ ^ 2)⁻¹ * (ρ * g * ρ⁻¹)⁻¹ * g⁻¹ ∧
      u (ρ ^ 2 * x * (ρ ^ 2)⁻¹) = (ρ ^ 2 * f * (ρ ^ 2)⁻¹ * (ρ * g * ρ⁻¹)⁻¹ * g⁻¹)⁻¹ *
        (ρ ^ 2 * y * (ρ ^ 2)⁻¹) * (ρ ^ 2 * f * (ρ ^ 2)⁻¹ * (ρ * g * ρ⁻¹)⁻¹ * g⁻¹) := by
  simp only [map_mul, map_inv, hρ, hx, sq, _root_.mul_inv_rev, inv_inv, mul_assoc,
    inv_mul_cancel_left, true_and]

/-- Page 135, (9): `f u(ε_0) f⁻¹ = [f h σ(g ρ(f)⁻¹)] ε_0`. -/
@[montpellier "140-3, 135"]
theorem conj_eps (u : E →* E) {h g : E} (f : E) (hσ : u σ = h * σ) (hρ : u ρ = g * ρ) :
    f * u (σ * ρ) * f⁻¹ = f * h * (σ * (g * (ρ * f * ρ⁻¹)⁻¹) * σ⁻¹) * (σ * ρ) := by
  rw [map_mul, hσ, hρ]
  group

/-- For `L` that commutes with `σ ρ`, `ρ(L) = σ(L)`. On the pages, `ρ(l_0) = σ_∞(l_0) = l_1`. -/
lemma rho_eq_sigma (h2 : σ ^ 2 = 1) {L : E} (hL : Commute L (σ * ρ)) :
    ρ * L * ρ⁻¹ = σ * L * σ⁻¹ := by
  have h3 : σ⁻¹ = σ := inv_eq_of_mul_eq_one_right (by rw [← sq, h2])
  calc ρ * L * ρ⁻¹ = σ⁻¹ * (σ * ρ * L) * ρ⁻¹ := by group
    _ = σ⁻¹ * L * σ := by rw [← hL.eq]; group
    _ = _ := by rw [h3]

/-- Page 136, (11), the relation of loops: `u(ε_0) = f⁻¹ (L ε_0) f` if and only if
`σ(h) g = σ(f)⁻¹ σ(L) ρ(f)`. On the page `L = l_0^ν`, so that `L ε_0 = ε_0^μ` and
`σ(L) = l_1^ν`. -/
@[montpellier "140-3, 135–136"]
theorem loops_iff (h2 : σ ^ 2 = 1) (u : E →* E) {h g f L : E} (hσ : u σ = h * σ)
    (hρ : u ρ = g * ρ) : u (σ * ρ) = f⁻¹ * (L * (σ * ρ)) * f ↔
      σ * h * σ⁻¹ * g = (σ * f * σ⁻¹)⁻¹ * (σ * L * σ⁻¹) * (ρ * f * ρ⁻¹) := by
  have h3 : σ * σ = 1 := by rw [← sq, h2]
  have h4 : σ⁻¹ = σ := inv_eq_of_mul_eq_one_right h3
  have e1 : σ * h * σ⁻¹ * g = σ * (h * σ * g * ρ) * ρ⁻¹ := by rw [h4]; group
  have e2 : (σ * f * σ⁻¹)⁻¹ * (σ * L * σ⁻¹) * (ρ * f * ρ⁻¹) =
      σ * (f⁻¹ * (L * (σ * ρ)) * f) * ρ⁻¹ := by
    calc _ = σ * f⁻¹ * L * σ⁻¹ * ρ * f * ρ⁻¹ := by group
      _ = _ := by rw [h4]; group
  rw [map_mul, hσ, hρ, e1, e2, mul_left_inj, mul_right_inj, ← mul_assoc]

/-- Page 137: the second member of the relation of loops does not change with `f ↦ D f`, for `D`
that commutes with `ε_0` and `L`; on the page `D = l_0^n`. -/
@[montpellier "140-3, 137"]
theorem loops_mul_left (h2 : σ ^ 2 = 1) (f : E) {L D : E} (hD : Commute D (σ * ρ))
    (hDL : Commute D L) :
    (σ * (D * f) * σ⁻¹)⁻¹ * (σ * L * σ⁻¹) * (ρ * (D * f) * ρ⁻¹) =
      (σ * f * σ⁻¹)⁻¹ * (σ * L * σ⁻¹) * (ρ * f * ρ⁻¹) := by
  calc _ = (σ * f * σ⁻¹)⁻¹ * (σ * (D⁻¹ * L) * σ⁻¹) * (ρ * D * ρ⁻¹) * (ρ * f * ρ⁻¹) := by group
    _ = (σ * f * σ⁻¹)⁻¹ * (σ * (D⁻¹ * (L * D)) * σ⁻¹) * (ρ * f * ρ⁻¹) := by
      rw [rho_eq_sigma h2 hD]
      group
    _ = _ := by rw [← hDL.eq, inv_mul_cancel_left]

/-- Page 136, (12): to `u' = int(γ) ∘ u` correspond `g' = γ g ρ(γ)⁻¹`, `h' = γ h σ(γ)⁻¹` and
`f' = f γ⁻¹`. -/
@[montpellier "140-3, 136"]
theorem inner_loops (u : E →* E) (γ : E) {h g f x y : E} (hσ : u σ = h * σ) (hρ : u ρ = g * ρ)
    (hx : u x = f⁻¹ * y * f) :
    γ * u ρ * γ⁻¹ = γ * g * (ρ * γ * ρ⁻¹)⁻¹ * ρ ∧ γ * u σ * γ⁻¹ = γ * h * (σ * γ * σ⁻¹)⁻¹ * σ ∧
      γ * u x * γ⁻¹ = (f * γ⁻¹)⁻¹ * y * (f * γ⁻¹) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [hρ]; group
  · rw [hσ]; group
  · rw [hx]; group

/-- Page 137, (16): for `g = α ρ(α)⁻¹`, `h = β σ(β)⁻¹` and `γ = β⁻¹` in (12). -/
@[montpellier "140-3, 137"]
theorem inner_beta (α β : E) :
    β⁻¹ * (α * (ρ * α * ρ⁻¹)⁻¹) * (ρ * β⁻¹ * ρ⁻¹)⁻¹ =
        β⁻¹ * α * (ρ * (β⁻¹ * α) * ρ⁻¹)⁻¹ ∧
      β⁻¹ * (β * (σ * β * σ⁻¹)⁻¹) * (σ * β⁻¹ * σ⁻¹)⁻¹ = 1 := by
  constructor <;> group

/-- Page 138, (17): for `g = α ρ(α)⁻¹`, `h = β σ(β)⁻¹` and `γ = α⁻¹` in (12). -/
@[montpellier "140-3, 138"]
theorem inner_alpha (α β : E) :
    α⁻¹ * (α * (ρ * α * ρ⁻¹)⁻¹) * (ρ * α⁻¹ * ρ⁻¹)⁻¹ = 1 ∧
      α⁻¹ * (β * (σ * β * σ⁻¹)⁻¹) * (σ * α⁻¹ * σ⁻¹)⁻¹ =
        α⁻¹ * β * (σ * (α⁻¹ * β) * σ⁻¹)⁻¹ := by
  constructor <;> group

/-! ### Pages 139–141: the equations in `ξ`, `φ` and in `ψ`, `η` -/

/-- Page 139, (17), and the first member of (27), page 142:
`σ(f)⁻¹ σ(L) ρ(f) = (L f)⁻¹ ξ ρ(L f)`, where `ξ = L φ` and `φ = f σ(f)⁻¹`. -/
@[montpellier "140-3, 139", montpellier "140-3, 142"]
theorem val_g (h2 : σ ^ 2 = 1) (f : E) {L : E} (hL : Commute L (σ * ρ)) :
    (σ * f * σ⁻¹)⁻¹ * (σ * L * σ⁻¹) * (ρ * f * ρ⁻¹) =
      (L * f)⁻¹ * (L * (f * (σ * f * σ⁻¹)⁻¹)) * (ρ * (L * f) * ρ⁻¹) := by
  rw [← rho_eq_sigma h2 hL]
  group

/-- `g ρ(g) ρ²(g) = 1` is stable under `g ↦ a⁻¹ g ρ(a)`, if `ρ³` commutes with `a`. -/
lemma cocycle_conj {a : E} (h3 : Commute (ρ ^ 3) a) (g : E) :
    a⁻¹ * g * (ρ * a * ρ⁻¹) * (ρ * (a⁻¹ * g * (ρ * a * ρ⁻¹)) * ρ⁻¹) *
        (ρ ^ 2 * (a⁻¹ * g * (ρ * a * ρ⁻¹)) * (ρ ^ 2)⁻¹) = 1 ↔
      g * (ρ * g * ρ⁻¹) * (ρ ^ 2 * g * (ρ ^ 2)⁻¹) = 1 := by
  have h4 : a⁻¹ * g * (ρ * a * ρ⁻¹) * (ρ * (a⁻¹ * g * (ρ * a * ρ⁻¹)) * ρ⁻¹) *
        (ρ ^ 2 * (a⁻¹ * g * (ρ * a * ρ⁻¹)) * (ρ ^ 2)⁻¹) =
      a⁻¹ * (g * (ρ * g * ρ⁻¹) * (ρ ^ 2 * g * (ρ ^ 2)⁻¹)) * a := by
    calc _ = a⁻¹ * (g * (ρ * g * ρ⁻¹) * (ρ ^ 2 * g * (ρ ^ 2)⁻¹)) * (ρ ^ 3 * a) * (ρ ^ 3)⁻¹ := by
          group
      _ = _ := by rw [h3.eq]; group
  rw [h4]
  constructor
  · intro h
    have h5 := congr_arg (fun x => a * x * a⁻¹) h
    simpa [mul_assoc] using h5
  · intro h
    rw [h, mul_one, inv_mul_cancel]

/-- Pages 138 and 139, (13)–(16), the case `h = 1`: for `g = σ(f)⁻¹ σ(L) ρ(f)`, `φ = f σ(f)⁻¹` and
`ξ = L φ`, the equation `g ρ(g) ρ²(g) = 1` is `ξ ρ(ξ) ρ²(ξ) = 1`; and `φ σ(φ) = 1`. -/
@[montpellier "140-3, 138–139"]
theorem eq_f_iff (h2 : σ ^ 2 = 1) (h3 : ρ ^ 3 = 1) {f L g φ ξ : E} (hL : Commute L (σ * ρ))
    (hg : g = (σ * f * σ⁻¹)⁻¹ * (σ * L * σ⁻¹) * (ρ * f * ρ⁻¹)) (hφ : φ = f * (σ * f * σ⁻¹)⁻¹)
    (hξ : ξ = L * φ) : (g * (ρ * g * ρ⁻¹) * (ρ ^ 2 * g * (ρ ^ 2)⁻¹) = 1 ↔
      ξ * (ρ * ξ * ρ⁻¹) * (ρ ^ 2 * ξ * (ρ ^ 2)⁻¹) = 1) ∧ φ * (σ * φ * σ⁻¹) = 1 := by
  constructor
  · rw [hg, val_g h2 f hL, ← hφ, ← hξ]
    exact cocycle_conj (by rw [h3]; exact Commute.one_left _) ξ
  · have h4 : σ⁻¹ = σ := inv_eq_of_mul_eq_one_right (by rw [← sq, h2])
    calc φ * (σ * φ * σ⁻¹) = f * (σ * f⁻¹ * σ⁻¹) * (σ * f * σ * f⁻¹ * σ⁻¹ * σ⁻¹) := by
          rw [hφ]; group
      _ = f * (σ * σ) * f⁻¹ * (σ * σ)⁻¹ := by group
      _ = 1 := by rw [← sq, h2]; group

/-- Pages 140 and 141, (20)–(24), the case `g = 1`: for `σ(h) = σ(f)⁻¹ σ(L) ρ(f)`, one has (21)
`h = f⁻¹ L (σ ρ)(f)`; with `ψ = f ρ(f)⁻¹` and `η = L⁻¹ ψ`, the equation `h σ(h) = 1` is
`η σ(η) = 1`; and `ψ ρ(ψ) ρ²(ψ) = 1`. -/
@[montpellier "140-3, 140–141"]
theorem eq_h_iff (h2 : σ ^ 2 = 1) (h3 : ρ ^ 3 = 1) {f L h ψ η : E}
    (hh : σ * h * σ⁻¹ = (σ * f * σ⁻¹)⁻¹ * (σ * L * σ⁻¹) * (ρ * f * ρ⁻¹))
    (hψ : ψ = f * (ρ * f * ρ⁻¹)⁻¹) (hη : η = L⁻¹ * ψ) :
    h = f⁻¹ * L * (σ * ρ * f * (σ * ρ)⁻¹) ∧ (h * (σ * h * σ⁻¹) = 1 ↔ η * (σ * η * σ⁻¹) = 1) ∧
      ψ * (ρ * ψ * ρ⁻¹) * (ρ ^ 2 * ψ * (ρ ^ 2)⁻¹) = 1 := by
  have h4 : σ⁻¹ = σ := inv_eq_of_mul_eq_one_right (by rw [← sq, h2])
  have h5 : h = f⁻¹ * L * (σ⁻¹ * ρ * f * ρ⁻¹ * σ) := by
    calc h = σ⁻¹ * (σ * h * σ⁻¹) * σ := by group
      _ = _ := by rw [hh]; group
  have h6 : h = f⁻¹ * L * (σ * ρ * f * (σ * ρ)⁻¹) := by
    rw [h5, h4, _root_.mul_inv_rev, h4]
    group
  refine ⟨h6, ?_, ?_⟩
  · have h7 : h * (σ * h * σ⁻¹) = f⁻¹ * L * (η * (σ * η * σ⁻¹))⁻¹ * (f⁻¹ * L)⁻¹ := by
      calc _ = f⁻¹ * L * σ⁻¹ * (ρ * f * ρ⁻¹) * (σ * σ) * (f⁻¹ * L * σ⁻¹ * (ρ * f * ρ⁻¹)) := by
            rw [hh, h5]; group
        _ = f⁻¹ * L * σ * (ρ * f * ρ⁻¹) * (f⁻¹ * L * σ⁻¹ * (ρ * f * ρ⁻¹)) := by
            rw [← sq, h2, h4, mul_one]
        _ = _ := by rw [hη, hψ]; group
    rw [h7]
    constructor
    · intro h8
      refine inv_eq_one.1 ?_
      calc _ = (f⁻¹ * L)⁻¹ * (f⁻¹ * L * (η * (σ * η * σ⁻¹))⁻¹ * (f⁻¹ * L)⁻¹) * (f⁻¹ * L) := by group
        _ = 1 := by rw [h8]; group
    · intro h8
      rw [h8]
      group
  · calc _ = f * (ρ * ρ * ρ) * f⁻¹ * (ρ * ρ * ρ)⁻¹ := by
          simp only [hψ, sq, _root_.mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left]
      _ = 1 := by rw [← pow_three', h3]; group

/-- Page 141, remark 1): if `u(x) = f⁻¹ y f` with `f = τ f_0` and `τ⁻¹ y τ = y⁻¹`, then
`u(x) = f_0⁻¹ y⁻¹ f_0`. On the page `x = l_0`, `y = l_0^μ` and `τ = τ_∞`: the multiplier is `-μ`. -/
@[montpellier "140-3, 141"]
theorem conj_tau {f₀ y τ : E} (hτ : τ⁻¹ * y * τ = y⁻¹) :
    (τ * f₀)⁻¹ * y * (τ * f₀) = f₀⁻¹ * y⁻¹ * f₀ := by
  rw [← hτ]
  group

/-- Page 142, (25) and (26): for `f' = D f`, where `D` commutes with `ε_0` and `L`; on the page
`D = l_0^n`, and `σ(D) = l_1^n`. -/
@[montpellier "140-3, 142"]
theorem change_phi (h2 : σ ^ 2 = 1) (f : E) {L D : E} (hD : Commute D (σ * ρ))
    (hDL : Commute D L) :
    D * f * (σ * (D * f) * σ⁻¹)⁻¹ = D * (f * (σ * f * σ⁻¹)⁻¹) * (σ * D * σ⁻¹)⁻¹ ∧
      D * f * (ρ * (D * f) * ρ⁻¹)⁻¹ = D * (f * (ρ * f * ρ⁻¹)⁻¹) * (σ * D * σ⁻¹)⁻¹ ∧
      L * (D * f * (σ * (D * f) * σ⁻¹)⁻¹) =
        D * (L * (f * (σ * f * σ⁻¹)⁻¹)) * (σ * D * σ⁻¹)⁻¹ ∧
      L⁻¹ * (D * f * (ρ * (D * f) * ρ⁻¹)⁻¹) =
        D * (L⁻¹ * (f * (ρ * f * ρ⁻¹)⁻¹)) * (σ * D * σ⁻¹)⁻¹ := by
  have e1 : D * f * (σ * (D * f) * σ⁻¹)⁻¹ =
      D * (f * (σ * f * σ⁻¹)⁻¹) * (σ * D * σ⁻¹)⁻¹ := by group
  have e2 : D * f * (ρ * (D * f) * ρ⁻¹)⁻¹ =
      D * (f * (ρ * f * ρ⁻¹)⁻¹) * (σ * D * σ⁻¹)⁻¹ := by
    rw [← rho_eq_sigma h2 hD]
    group
  refine ⟨e1, e2, ?_, ?_⟩
  · rw [e1, mul_assoc D, ← mul_assoc L, ← hDL.eq]
    simp only [mul_assoc]
  · rw [e2, mul_assoc D, ← mul_assoc L⁻¹, ← hDL.inv_right.eq]
    simp only [mul_assoc]

/-! ### Pages 142 and 143: `h` in terms of `η` -/

/-- Pages 142 and 143, (27) and (28), with the exponents that we find: for `g = 1` and
`η = L⁻¹ f ρ(f)⁻¹`, one has `σ(h) = σ(f⁻¹ L) η⁻¹ (f⁻¹ L)⁻¹`, and `h = (f⁻¹ L) η σ(f⁻¹ L)⁻¹` when
`h σ(h) = 1`. As read, the page has `η` in (27) and `η⁻¹` in (28); see `val_h_as_read_iff`. -/
theorem val_h {f L h η : E}
    (hh : σ * h * σ⁻¹ = (σ * f * σ⁻¹)⁻¹ * (σ * L * σ⁻¹) * (ρ * f * ρ⁻¹))
    (hη : η = L⁻¹ * (f * (ρ * f * ρ⁻¹)⁻¹)) :
    σ * h * σ⁻¹ = σ * (f⁻¹ * L) * σ⁻¹ * η⁻¹ * (f⁻¹ * L)⁻¹ ∧
      (h * (σ * h * σ⁻¹) = 1 → h = f⁻¹ * L * η * (σ * (f⁻¹ * L) * σ⁻¹)⁻¹) := by
  have h1 : σ * h * σ⁻¹ = σ * (f⁻¹ * L) * σ⁻¹ * η⁻¹ * (f⁻¹ * L)⁻¹ := by
    rw [hh, hη]
    group
  refine ⟨h1, fun h3 => ?_⟩
  rw [eq_inv_of_mul_eq_one_left h3, h1]
  group

/-- Page 142: the formula (28) as read, `h = (f⁻¹ L) η⁻¹ σ(f⁻¹ L)⁻¹`, holds if and only if
`η² = 1`. -/
theorem val_h_as_read_iff {f L h η : E}
    (hh : σ * h * σ⁻¹ = (σ * f * σ⁻¹)⁻¹ * (σ * L * σ⁻¹) * (ρ * f * ρ⁻¹))
    (hη : η = L⁻¹ * (f * (ρ * f * ρ⁻¹)⁻¹)) (h1 : h * (σ * h * σ⁻¹) = 1) :
    h = f⁻¹ * L * η⁻¹ * (σ * (f⁻¹ * L) * σ⁻¹)⁻¹ ↔ η ^ 2 = 1 := by
  nth_rw 1 [(val_h hh hη).2 h1]
  rw [mul_left_inj, mul_right_inj, sq, eq_inv_iff_mul_eq_one]

/-- Page 143, (29) and (30), the case `h = 1`: if `ξ = L f σ(f)⁻¹ = α_0 ρ(α_0)⁻¹`, then
`g = α ρ(α)⁻¹` for `α = (L f)⁻¹ α_0`. -/
@[montpellier "140-3, 143"]
theorem solution_alpha (h2 : σ ^ 2 = 1) {f L α₀ : E} (hL : Commute L (σ * ρ))
    (h : L * (f * (σ * f * σ⁻¹)⁻¹) = α₀ * (ρ * α₀ * ρ⁻¹)⁻¹) :
    (σ * f * σ⁻¹)⁻¹ * (σ * L * σ⁻¹) * (ρ * f * ρ⁻¹) =
      (L * f)⁻¹ * α₀ * (ρ * ((L * f)⁻¹ * α₀) * ρ⁻¹)⁻¹ := by
  rw [val_g h2 f hL, h]
  group

/-- Page 143, (31) and (32), the case `g = 1`: if `η = β_0 σ(β_0)⁻¹`, then `h = β σ(β)⁻¹` for
`β = f⁻¹ L β_0`. As read, (32) has the factor `η⁻¹` before `β_0`, which comes from (28). -/
theorem solution_beta {f L h η β₀ : E}
    (hh : σ * h * σ⁻¹ = (σ * f * σ⁻¹)⁻¹ * (σ * L * σ⁻¹) * (ρ * f * ρ⁻¹))
    (hη : η = L⁻¹ * (f * (ρ * f * ρ⁻¹)⁻¹)) (h1 : h * (σ * h * σ⁻¹) = 1)
    (h2 : η = β₀ * (σ * β₀ * σ⁻¹)⁻¹) :
    h = f⁻¹ * L * β₀ * (σ * (f⁻¹ * L * β₀) * σ⁻¹)⁻¹ := by
  rw [(val_h hh hη).2 h1, h2]
  group

end Abstract

/-! ### Pages 130 and 131: the commutant of `σ_∞` -/

section Commutant

open Folder140_2 Equiv

universe u

variable {E : Type u} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E]
  [TotallyDisconnectedSpace E] {σ ρ : E} {θ : E →* Perm (ZMod 3)} {F : Type*} [Group F]
  {j : E →* F} {τ : F}

lemma eq_one_or_sigma (hE : IsModularBasis σ ρ) (h : IsProj σ ρ θ) {a : E} (ha : Commute a σ) :
    a = 1 ∨ a = σ := by
  have h2 : ∀ x : Perm (ZMod 3), Commute x (Equiv.neg _) → x = 1 ∨ x = Equiv.neg _ := by
    unfold Commute SemiconjBy
    decide
  have h3 := ha.map θ
  rw [h.sigma] at h3
  rcases h2 _ h3 with h4 | h4
  · exact .inl (eq_one_of_commute_sigma hE h h4 ha)
  · refine .inr (mul_inv_eq_one.1 (eq_one_of_commute_sigma hE h (n := a * σ⁻¹) ?_
      (ha.mul_left (Commute.refl σ).inv_left)))
    rw [map_mul, map_inv, h4, h.sigma, mul_inv_cancel]

/-- Page 130, (40), for the profinite groups: the elements of `𝔊̂_{0,3} = 𝔊̂⁺_{0,3} · {1, τ_∞}` that
commute with `σ_∞` are the `σ_∞^ε τ_∞^ε'`. -/
@[montpellier "140-3, 130"]
theorem commute_sigma_iff (hE : IsModularBasis σ ρ) (h : IsProj σ ρ θ) (ht : IsTau σ ρ j τ) {b : F}
    (hb : ∃ a, b = j a ∨ b = j a * τ) :
    Commute b (j σ) ↔ ∃ e e' : Fin 2, b = j σ ^ (e : ℕ) * τ ^ (e' : ℕ) := by
  have hτ : Commute τ (j σ) := mul_inv_eq_iff_eq_mul.1 ht.sigma
  constructor
  · intro hc
    obtain ⟨a, rfl | rfl⟩ := hb
    · have h1 : Commute a σ := ht.injective (by rw [map_mul, map_mul]; exact hc)
      rcases eq_one_or_sigma hE h h1 with rfl | rfl
      · exact ⟨0, 0, by simp⟩
      · exact ⟨1, 0, by simp⟩
    · have h0 : Commute (j a) (j σ) := by
        have h1 := hc.mul_left hτ.inv_left
        rwa [mul_inv_cancel_right] at h1
      have h1 : Commute a σ := ht.injective (by rw [map_mul, map_mul]; exact h0)
      rcases eq_one_or_sigma hE h h1 with rfl | rfl
      · exact ⟨0, 1, by simp⟩
      · exact ⟨1, 1, by simp⟩
  · rintro ⟨e, e', rfl⟩
    exact ((Commute.refl _).pow_left _).mul_left (hτ.pow_left _)

/-- Page 130, (41), for the profinite groups: if `h = β_0 σ(β_0)⁻¹`, the other solutions
`β ∈ 𝔊̂_{0,3}` of `h = β σ(β)⁻¹` are the `β_0 σ_∞^ε τ_∞^ε'`. -/
@[montpellier "140-3, 130"]
theorem conj_sigma_iff (hE : IsModularBasis σ ρ) (h : IsProj σ ρ θ) (ht : IsTau σ ρ j τ) (b₀ : E)
    {b : F} (hb : ∃ a, b = j a ∨ b = j a * τ) :
    b * (j σ * b * (j σ)⁻¹)⁻¹ = j b₀ * (j σ * j b₀ * (j σ)⁻¹)⁻¹ ↔
      ∃ e e' : Fin 2, b = j b₀ * j σ ^ (e : ℕ) * τ ^ (e' : ℕ) := by
  have h1 : b * (j σ * b * (j σ)⁻¹)⁻¹ = j b₀ * (j σ * j b₀ * (j σ)⁻¹)⁻¹ ↔
      Commute ((j b₀)⁻¹ * b) (j σ) := by
    rw [show b * (j σ * b * (j σ)⁻¹)⁻¹ = b * j σ * b⁻¹ * (j σ)⁻¹ by group,
      show j b₀ * (j σ * j b₀ * (j σ)⁻¹)⁻¹ = j b₀ * j σ * (j b₀)⁻¹ * (j σ)⁻¹ by group, mul_left_inj,
      Commute, SemiconjBy, mul_inv_eq_iff_eq_mul]
    simp only [mul_assoc, inv_mul_eq_iff_eq_mul]
  have h2 : ∃ a, (j b₀)⁻¹ * b = j a ∨ (j b₀)⁻¹ * b = j a * τ := by
    obtain ⟨a, rfl | rfl⟩ := hb
    · exact ⟨b₀⁻¹ * a, .inl (by rw [map_mul, map_inv])⟩
    · exact ⟨b₀⁻¹ * a, .inr (by rw [map_mul, map_inv, mul_assoc])⟩
  rw [h1, commute_sigma_iff hE h ht h2]
  simp only [inv_mul_eq_iff_eq_mul, mul_assoc]

omit [IsTopologicalGroup E] [CompactSpace E] [TotallyDisconnectedSpace E] in
/-- `τ_∞` is not in `𝔊̂⁺_{0,3}`. -/
lemma tau_ne (hE : IsModularBasis σ ρ) (ht : IsTau σ ρ j τ) (a : E) : j a ≠ τ := by
  rintro rfl
  refine not_conj_inv hE (a⁻¹ * σ) (ht.injective ?_)
  have h1 := ht.rho
  rw [← map_inv, ← map_mul, ← map_mul] at h1
  have h2 := ht.injective h1
  congr 1
  calc a⁻¹ * σ * ρ⁻¹ * (a⁻¹ * σ)⁻¹ = a⁻¹ * (σ * ρ⁻¹ * σ⁻¹) * a := by group
    _ = ρ := by rw [← h2]; group

omit [IsTopologicalGroup E] [CompactSpace E] [TotallyDisconnectedSpace E] in
/-- Page 131: `β_0 σ_∞^ε τ_∞^ε'` is in `𝔊̂⁺_{0,3}` if and only if `ε' = 0`. -/
@[montpellier "140-3, 131"]
theorem mem_range_iff (hE : IsModularBasis σ ρ) (ht : IsTau σ ρ j τ) (b₀ : E) (e e' : Fin 2) :
    j b₀ * j σ ^ (e : ℕ) * τ ^ (e' : ℕ) ∈ j.range ↔ e' = 0 := by
  constructor
  · rintro ⟨a, ha⟩
    by_contra hne
    have h1 : e' = 1 := by omega
    subst h1
    refine tau_ne hE ht ((b₀ * σ ^ (e : ℕ))⁻¹ * a) ?_
    rw [map_mul, ha, map_inv, map_mul, map_pow, Fin.val_one, pow_one, inv_mul_cancel_left]
  · rintro rfl
    exact ⟨b₀ * σ ^ (e : ℕ), by simp⟩

omit [IsTopologicalGroup E] [CompactSpace E] [TotallyDisconnectedSpace E] in
/-- Page 131: in (41), `ε` and `ε'` are unique. -/
@[montpellier "140-3, 131"]
theorem sigma_tau_injective (hE : IsModularBasis σ ρ) (ht : IsTau σ ρ j τ) (b₀ : E) :
    Function.Injective fun p : Fin 2 × Fin 2 => j b₀ * j σ ^ (p.1 : ℕ) * τ ^ (p.2 : ℕ) := by
  rintro ⟨a, a'⟩ ⟨b, b'⟩ h
  have h1 := mem_range_iff hE ht b₀ a a'
  have h2 := mem_range_iff hE ht b₀ b b'
  have h' : j b₀ * j σ ^ (a : ℕ) * τ ^ (a' : ℕ) = j b₀ * j σ ^ (b : ℕ) * τ ^ (b' : ℕ) := h
  rw [h'] at h1
  have h3 : a' = b' := by
    have h4 := h1.symm.trans h2
    omega
  subst h3
  have h5 : σ ^ (a : ℕ) = σ ^ (b : ℕ) := ht.injective (by
    rw [map_pow, map_pow]
    exact mul_left_cancel (mul_right_cancel h'))
  have h6 : a = b := by
    have h7 := hE.orderOf_eq.1
    have h8 : σ ≠ 1 := by
      rintro rfl
      simp at h7
    fin_cases a <;> fin_cases b <;> simp_all [eq_comm]
  rw [h6]

end Commutant

end Grothendieck.Folder140_3.Equations
