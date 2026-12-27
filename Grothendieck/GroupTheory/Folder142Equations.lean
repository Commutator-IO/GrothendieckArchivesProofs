/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.Algebra.Group.End
public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic
import Grothendieck.Attr

/-!
# Folder 142, pages 23 to 36 and 53 to 59: the equations of the automorphisms of the groupoids

The pages describe the automorphisms of six groupoids attached to the sphere minus three points, by
elements `λ, η, ζ, β, α, α̃` of the profinite completion of `Π₀₃`, on which `σ = σ_∞`, `ρ`,
`ε₀ = ρ⁻¹σ`, `τ = τ_∞` act. We take any group `P` with automorphisms `σ`, `ρ` such that `σ² = 1`,
`ρ³ = 1`; this is enough for all the computations.

* Pp. 23 to 31, the relations of the groupoids give the equations: `edge_relation_iff`,
  `triangle_relation_iff`, `spoke_relation_iff`.
* Pp. 26, 27, 30: `isSol_twist_iff`, `isSol_rho_iff`, `alpha_eq`, `isSol_alpha_iff`, `loop_image`,
  `isSol_coboundary`, `beta_mul_sigma`.
* P. 28: the action on the solutions, `isSol_reflect`, `isSol_of_commute`.
* P. 24: the page asks for a direct verification that the equations (12) for `β` imply those for
  `τ(β)`; it is `p24_equations`.
* Pp. 34 to 36: `equation_iff` ((56) ⇔ (60)), `equation_conj` and `equation_translate` (margins of
  p. 36). In (60) and (63) the exponent `-1` of `ρ` is struck on the facsimile: `ρ(ζ')⁻¹`.
* P. 23: the formulas `ε₀² = l₀`, `ρ⁻¹ = ε₀σ_∞` and the table of `ρ` do not agree with
  `l_∞ l₁ l₀ = 1`: `p23_fails`. They agree with `l₀ l₁ l_∞ = 1`: `p23_other_order`. The formulas of
  p. 54, with `ε₀ = σ_∞ ρ`, are right: `p54_formulas`, `p54_reflections`.
* Pp. 54, 57, 59: frames of a set with three elements: `frame_bijective`, `frame_rho`,
  `frame_sigma`.

That the groupoids of the pages are the fundamental groupoids of the sphere minus three points, and
the profinite completions, are not treated.

## References

* A. Grothendieck, folder 142, transcriptions `transcripts/142/batch-02.fr.tex`,
  `batch-03.fr.tex`. The facsimile was read for pp. 23 to 32, 34 to 36, 53 to 59.
-/

@[expose] public section

namespace Grothendieck.Folder142.Equations

open CategoryTheory

/-! ### From the relations of the groupoid to the equations -/

section Groupoid

variable {P : Type*} [Group P] {C : Type*} [Category* C]

/-- Pp. 24, 31, first equation of (12) and (47): let `b : X ⟶ Y`, `b' : Y ⟶ X` be such that
`b'b = 1` and `b(φ(g)) = φ'(σ g)`. The arrows `bφ(β)`, `b'φ'(β)` satisfy the same relation if and
only if `β σ(β) = 1`. (`CategoryTheory` writes `b ≫ b'` for `b'b`.) -/
@[montpellier "142, 24"]
theorem edge_relation_iff {X Y : C} {φ : P →* End X} (hφ : Function.Injective φ) {φ' : P →* End Y}
    {σ : MulAut P} (hσ : σ * σ = 1) {b : X ⟶ Y} {b' : Y ⟶ X} (hb : b ≫ b' = 𝟙 X)
    (h : ∀ g, (φ g).asHom ≫ b = b ≫ (φ' (σ g)).asHom) (β : P) :
    ((φ β).asHom ≫ b) ≫ (φ' β).asHom ≫ b' = 𝟙 X ↔ β * σ β = 1 := by
  have hσ' : ∀ g, σ (σ g) = g := fun g => by rw [← MulAut.mul_apply, hσ, MulAut.one_apply]
  have h1 : b ≫ (φ' β).asHom = (φ (σ β)).asHom ≫ b := by rw [h, hσ']
  have h2 : ((φ β).asHom ≫ b) ≫ (φ' β).asHom ≫ b' = (φ (σ β * β)).asHom := by
    rw [Category.assoc, reassoc_of% h1, hb, Category.comp_id, map_mul]
    rfl
  rw [h2, show 𝟙 X = (φ 1).asHom by rw [map_one]; rfl, ← End.ext_iff, hφ.eq_iff]
  exact mul_eq_one_comm

/-- Pp. 24, 27, second equation of (12), and (26): let `b₀, b₁, b₂` be the three arrows of a
triangle, with `b₂b₁b₀ = 1` and `bᵢ(φᵢ(g)) = φᵢ₊₁(ρ⁻¹ g)`. The arrows `bᵢφᵢ(α)` satisfy the same
relation if and only if `α ρ⁻¹(α) ρ⁻²(α) = 1`. -/
@[montpellier "142, 24"]
theorem triangle_relation_iff {X Y Z : C} {φ₀ : P →* End X} (hφ : Function.Injective φ₀)
    {φ₁ : P →* End Y} {φ₂ : P →* End Z} {ρ : MulAut P} (hρ : ρ ^ 3 = 1) {b₀ : X ⟶ Y} {b₁ : Y ⟶ Z}
    {b₂ : Z ⟶ X} (hb : b₀ ≫ b₁ ≫ b₂ = 𝟙 X) (h₀ : ∀ g, (φ₀ (ρ g)).asHom ≫ b₀ = b₀ ≫ (φ₁ g).asHom)
    (h₁ : ∀ g, (φ₁ (ρ g)).asHom ≫ b₁ = b₁ ≫ (φ₂ g).asHom) (α : P) :
    ((φ₀ α).asHom ≫ b₀) ≫ ((φ₁ α).asHom ≫ b₁) ≫ (φ₂ α).asHom ≫ b₂ = 𝟙 X ↔
      α * ρ⁻¹ α * ρ⁻¹ (ρ⁻¹ α) = 1 := by
  have hρ' : ∀ g, ρ (ρ (ρ g)) = g := fun g => by
    rw [← MulAut.mul_apply, ← MulAut.mul_apply, ← pow_three', hρ, MulAut.one_apply]
  have hi : ∀ g, ρ⁻¹ g = ρ (ρ g) := fun g => by
    rw [MulAut.inv_apply, MulEquiv.symm_apply_eq, hρ']
  have e : ((φ₀ α).asHom ≫ b₀) ≫ ((φ₁ α).asHom ≫ b₁) ≫ (φ₂ α).asHom ≫ b₂ =
      (φ₀ (ρ (ρ α) * ρ α * α)).asHom := by
    have e1 : b₁ ≫ (φ₂ α).asHom ≫ b₂ = (φ₁ (ρ α)).asHom ≫ b₁ ≫ b₂ := by rw [← reassoc_of% (h₁ α)]
    have e2 : b₀ ≫ (φ₁ (ρ α * α)).asHom ≫ b₁ ≫ b₂ =
        (φ₀ (ρ (ρ α * α))).asHom ≫ b₀ ≫ b₁ ≫ b₂ := by
      rw [← reassoc_of% (h₀ (ρ α * α))]
    have e3 : (φ₁ (ρ α * α)).asHom = (φ₁ α).asHom ≫ (φ₁ (ρ α)).asHom := by rw [map_mul]; rfl
    rw [Category.assoc, Category.assoc, e1, ← Category.assoc (φ₁ α).asHom, ← e3, e2, hb,
      Category.comp_id, map_mul ρ, map_mul φ₀ _ α]
    rfl
  rw [e, show 𝟙 X = (φ₀ 1).asHom by rw [map_one]; rfl, ← End.ext_iff, hφ.eq_iff, hi, hi, hρ',
    mul_assoc α, mul_eq_one_comm]

/-- P. 29, (35) to (37): let `d₀, d₁` be two arrows from the same object and `a = d₁d₀⁻¹`, with
`a(ψ₀(g)) = ψ₁(ρ⁻¹ g)`. If `dᵢ` is replaced by `ψᵢ(ζ)dᵢ`, then `a` is replaced by `ψ₁(α̃)a` with
`α̃ = ζ ρ⁻¹(ζ⁻¹)`. -/
@[montpellier "142, 29"]
theorem spoke_relation_iff {X Y Z : C} {ψ₀ : P →* End Y} {ψ₁ : P →* End Z}
    (hψ : Function.Injective ψ₁) {ρ : MulAut P} (d₀ : X ≅ Y) (d₁ : X ≅ Z) {a : Y ≅ Z}
    (ha : a = d₀.symm ≪≫ d₁)
    (h : ∀ g, (ψ₀ g).asHom ≫ a.hom = a.hom ≫ (ψ₁ (ρ⁻¹ g)).asHom) (α ζ : P) :
    (d₀.hom ≫ (ψ₀ ζ).asHom) ≫ a.hom ≫ (ψ₁ α).asHom = d₁.hom ≫ (ψ₁ ζ).asHom ↔ α = ζ * ρ⁻¹ ζ⁻¹ := by
  have e : (d₀.hom ≫ (ψ₀ ζ).asHom) ≫ a.hom ≫ (ψ₁ α).asHom = d₁.hom ≫ (ψ₁ (α * ρ⁻¹ ζ)).asHom := by
    rw [Category.assoc, reassoc_of% (h ζ), ha, map_mul]
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc]
    rfl
  rw [e, cancel_epi, ← End.ext_iff, hψ.eq_iff, map_inv, eq_mul_inv_iff_mul_eq]

end Groupoid

/-! ### The equations -/

section Equations

variable {P : Type*} [Group P]

/-- The equation `x ρ⁻¹(x) ρ⁻²(x) = 1` of pp. 24, 27, 28. -/
@[montpellier "142, 28"]
def IsSol (ρ : MulAut P) (x : P) : Prop := x * ρ⁻¹ x * ρ⁻¹ (ρ⁻¹ x) = 1

variable {σ ρ τ : MulAut P}

theorem rho_three (hρ : ρ ^ 3 = 1) (x : P) : ρ⁻¹ (ρ⁻¹ (ρ⁻¹ x)) = x := by
  rw [← MulAut.mul_apply, ← MulAut.mul_apply, ← pow_three', inv_pow, hρ, inv_one, MulAut.one_apply]

theorem sigma_two (hσ : σ ^ 2 = 1) (x : P) : σ (σ x) = x := by
  rw [← MulAut.mul_apply, ← sq, hσ, MulAut.one_apply]

/-- P. 26: the equation is invariant under `α ↦ x α ρ⁻¹(x)⁻¹`. -/
@[montpellier "142, 26"]
theorem isSol_twist_iff (hρ : ρ ^ 3 = 1) (x α : P) : IsSol ρ (x * α * (ρ⁻¹ x)⁻¹) ↔ IsSol ρ α := by
  rw [IsSol, IsSol, map_mul, map_mul, map_mul, map_mul, map_inv, map_inv, rho_three hρ]
  rw [show x * α * (ρ⁻¹ x)⁻¹ * (ρ⁻¹ x * ρ⁻¹ α * (ρ⁻¹ (ρ⁻¹ x))⁻¹) *
      (ρ⁻¹ (ρ⁻¹ x) * ρ⁻¹ (ρ⁻¹ α) * x⁻¹) = x * (α * ρ⁻¹ α * ρ⁻¹ (ρ⁻¹ α)) * x⁻¹ by group]
  exact conj_eq_one_iff

/-- P. 26: the equation is invariant under `α ↦ ρ⁻¹(α)`. -/
@[montpellier "142, 26"]
theorem isSol_rho_iff (α : P) : IsSol ρ (ρ⁻¹ α) ↔ IsSol ρ α := by
  rw [IsSol, IsSol, ← map_mul, ← map_mul, EmbeddingLike.map_eq_one_iff]

/-- P. 30: the elements `ζ ρ⁻¹(ζ⁻¹)` of (37) are solutions of (26). -/
@[montpellier "142, 30"]
theorem isSol_coboundary (hρ : ρ ^ 3 = 1) (ζ : P) : IsSol ρ (ζ * ρ⁻¹ ζ⁻¹) := by
  have h := (isSol_twist_iff hρ ζ 1).mpr (by rw [IsSol, map_one, map_one, mul_one, mul_one])
  rwa [mul_one, ← map_inv] at h

/-- Pp. 26, 30: `β = σ(η)η⁻¹` satisfies `β σ(β) = 1`, and so does `ζ σ(ζ)⁻¹`: (23), (44), (45). -/
@[montpellier "142, 26"]
theorem beta_mul_sigma (hσ : σ ^ 2 = 1) (η : P) :
    σ η * η⁻¹ * σ (σ η * η⁻¹) = 1 ∧ η * (σ η)⁻¹ * σ (η * (σ η)⁻¹) = 1 := by
  constructor <;> simp [sigma_two hσ]

/-- P. 26, (25 bis): with `ε₀ = ρ⁻¹σ`, `α̃ = η⁻¹ε₀(λη)` and `α = σ(λ)σ(η)η⁻¹`, one has
`α = ρ(η α̃ ρ⁻¹(η)⁻¹)`. -/
@[montpellier "142, 26"]
theorem alpha_eq (η l : P) :
    σ l * (σ η * η⁻¹) = ρ (η * (η⁻¹ * (ρ⁻¹ * σ) (l * η)) * (ρ⁻¹ η)⁻¹) := by
  simp [mul_assoc]

/-- P. 27: the equation (24) for `α` is equivalent to the equation (26) for `α̃`. -/
@[montpellier "142, 27"]
theorem isSol_alpha_iff (hρ : ρ ^ 3 = 1) (η l : P) :
    IsSol ρ (σ l * (σ η * η⁻¹)) ↔ IsSol ρ (η⁻¹ * (ρ⁻¹ * σ) (l * η)) := by
  rw [alpha_eq (ρ := ρ), ← isSol_rho_iff, MulAut.inv_apply_self, isSol_twist_iff hρ]

/-- P. 27, (30): if `ε₀² = int(l₀)`, `ε₀(l₀) = l₀` and `α̃ = η⁻¹ l₀^γ ε₀(η)`, then
`α̃ ε₀(α̃) l₀ = η⁻¹ l₀^(2γ+1) η`. -/
@[montpellier "142, 27"]
theorem loop_image {ε : MulAut P} {l₀ : P} (h : ε ^ 2 = MulAut.conj l₀) (h₀ : ε l₀ = l₀) (η : P)
    (γ : ℤ) : (η⁻¹ * l₀ ^ γ * ε η) * ε (η⁻¹ * l₀ ^ γ * ε η) * l₀ = η⁻¹ * l₀ ^ (2 * γ + 1) * η := by
  have h1 : ε (ε η) = l₀ * η * l₀⁻¹ := by
    rw [← MulAut.mul_apply, ← sq, h, MulAut.conj_apply]
  rw [map_mul, map_mul, map_zpow, h₀, h1, map_inv]
  group

/-- P. 28: if `s` exchanges `ρ` and `ρ⁻¹`, then `x ↦ s(x⁻¹)` preserves the solutions. -/
@[montpellier "142, 28"]
theorem isSol_reflect {s : MulAut P} (hs : s * ρ * s⁻¹ = ρ⁻¹) (hρ : ρ ^ 3 = 1) {x : P}
    (hx : IsSol ρ x) : IsSol ρ (s x⁻¹) := by
  have h1 : ∀ y, ρ⁻¹ (s y) = s (ρ y) := fun y => by
    rw [← hs, MulAut.mul_apply, MulAut.mul_apply, MulAut.inv_apply_self]
  have h2 : ∀ y, ρ y = ρ⁻¹ (ρ⁻¹ y) := fun y => by
    conv_lhs => rw [← rho_three hρ y]
    rw [MulAut.apply_inv_self]
  rw [IsSol] at hx ⊢
  rw [h1, h1, ← map_mul, ← map_mul, h2 x⁻¹, h2 (ρ⁻¹ (ρ⁻¹ x⁻¹)), rho_three hρ, map_inv, map_inv,
    ← mul_inv_rev, ← mul_inv_rev, EmbeddingLike.map_eq_one_iff, inv_eq_one]
  have h3 : ρ⁻¹ x * ρ⁻¹ (ρ⁻¹ x) = x⁻¹ := (inv_eq_of_mul_eq_one_right (by rwa [← mul_assoc])).symm
  rw [← mul_assoc, h3, inv_mul_cancel]

/-- P. 28: an automorphism commuting with `ρ`, such as a power of `ρ`, preserves the solutions. With
`isSol_reflect` this is the action (32) `Θ_g(x) = g(x^{sg(g)})`. -/
@[montpellier "142, 28"]
theorem isSol_of_commute {g : MulAut P} (hg : g * ρ⁻¹ = ρ⁻¹ * g) {x : P} (hx : IsSol ρ x) :
    IsSol ρ (g x) := by
  have h : ∀ y, ρ⁻¹ (g y) = g (ρ⁻¹ y) := fun y => by
    rw [← MulAut.mul_apply, ← hg, MulAut.mul_apply]
  rw [IsSol] at hx ⊢
  rw [h, h, ← map_mul, ← map_mul, hx, map_one]

/-- P. 24: the direct verification which the page asks for. If `β` satisfies the equations (12),
`β σ(β) = 1` and `α ρ⁻¹(α) ρ⁻²(α) = 1` for `α = l₁^γ β`, then so does `τ(β)`, with the same `γ`. We
use that `τ` commutes with `σ`, that `στ` exchanges `ρ` and `ρ⁻¹`, and the values of `ρ`, `σ`, `τ`
on `l₀`, `l₁`. -/
@[montpellier "142, 24"]
theorem p24_equations (hσ : σ ^ 2 = 1) (hρ : ρ ^ 3 = 1) (hτ : σ * τ = τ * σ)
    (hs : (σ * τ) * ρ * (σ * τ)⁻¹ = ρ⁻¹) {l₀ l₁ : P} (hρl : ρ l₀ = l₁) (hσl : σ l₁ = l₀)
    (hτl : τ l₀ = l₀⁻¹) {β : P} {γ : ℤ} (h1 : β * σ β = 1) (h2 : IsSol ρ (l₁ ^ γ * β)) :
    τ β * σ (τ β) = 1 ∧ IsSol ρ (l₁ ^ γ * τ β) := by
  have hc : ∀ y, σ (τ y) = τ (σ y) := fun y => by
    rw [← MulAut.mul_apply, hτ, MulAut.mul_apply]
  have hb : β⁻¹ = σ β := inv_eq_of_mul_eq_one_right h1
  refine ⟨by rw [hc, ← map_mul, h1, map_one], ?_⟩
  have h3 := (isSol_twist_iff hρ (l₁ ^ γ) _).mpr (isSol_reflect hs hρ h2)
  have h4 : ρ⁻¹ l₁ = l₀ := by rw [← hρl, MulAut.inv_apply_self]
  have h5 : (σ * τ) (l₁ ^ γ * β)⁻¹ = τ β * l₀ ^ γ := by
    rw [MulAut.mul_apply, hc, mul_inv_rev, hb, map_mul, sigma_two hσ, map_mul, ← zpow_neg,
      map_zpow, map_zpow, hσl, hτl, inv_zpow', neg_neg]
  rwa [h5, map_zpow, h4, mul_assoc, mul_assoc, mul_inv_cancel, mul_one] at h3

/-- Pp. 34, 35: the relation (56) `η⁻¹ε₀(λη) = ζ ρ⁻¹(ζ)⁻¹` is equivalent to (60), the « relation des
lacets » `η σ(η)⁻¹ = (ζ' ρ(ζ')⁻¹) σ(λ)`, with `ζ' = ηζ`. -/
@[montpellier "142, 35"]
theorem equation_iff (η l ζ : P) :
    η⁻¹ * (ρ⁻¹ * σ) (l * η) = ζ * (ρ⁻¹ ζ)⁻¹ ↔
      η * (σ η)⁻¹ = (η * ζ) * (ρ (η * ζ))⁻¹ * σ l := by
  rw [← ρ.injective.eq_iff, MulAut.mul_apply, map_mul ρ, map_mul ρ, map_inv ρ, map_inv ρ,
    MulAut.apply_inv_self, MulAut.apply_inv_self, map_mul σ, map_mul ρ]
  constructor
  · intro h
    have h' : σ l * σ η = ρ η * (ρ ζ * ζ⁻¹) := by rw [← h]; group
    rw [eq_mul_inv_of_mul_eq h']
    group
  · intro h
    have h' : σ l = ρ η * ρ ζ * ζ⁻¹ * (σ η)⁻¹ := by
      rw [← mul_right_inj (η * ζ * (ρ η * ρ ζ)⁻¹), ← h]
      group
    rw [h']
    group

/-- P. 36, left margin: if `(λ, η, ζ)` satisfies (56), so does
`(ε₀⁻¹(τ(λ⁻¹)), τ(η), στ(ζ))`, which corresponds to `τ(u)`. -/
@[montpellier "142, 36"]
theorem equation_conj (hσ : σ ^ 2 = 1) (hτ : σ * τ = τ * σ)
    (hs : (σ * τ) * ρ * (σ * τ)⁻¹ = ρ⁻¹) {η l ζ : P}
    (h : η⁻¹ * (ρ⁻¹ * σ) (l * η) = ζ * (ρ⁻¹ ζ)⁻¹) :
    (τ η)⁻¹ * (ρ⁻¹ * σ) ((ρ⁻¹ * σ)⁻¹ (τ l⁻¹) * τ η) =
      (σ * τ) ζ * (ρ⁻¹ ((σ * τ) ζ))⁻¹ := by
  have h1 : ∀ y, ρ⁻¹ ((σ * τ) y) = (σ * τ) (ρ y) := fun y => by
    rw [← hs, MulAut.mul_apply, MulAut.mul_apply, MulAut.inv_apply_self]
  have h2 : ζ * (ρ ζ)⁻¹ = ρ (η⁻¹ * (ρ⁻¹ * σ) (l * η))⁻¹ := by
    rw [h, mul_inv_rev, inv_inv, map_mul, MulAut.apply_inv_self, map_inv]
  have h3 : (σ * τ) (σ (l * η)) = τ (l * η) := by
    rw [hτ, MulAut.mul_apply, sigma_two hσ]
  have h4 : (σ * τ) (ρ ((ρ⁻¹ * σ) (l * η)))⁻¹ = (τ (l * η))⁻¹ := by
    rw [map_inv, MulAut.mul_apply _ ρ⁻¹, MulAut.apply_inv_self, h3]
  rw [h1, ← map_inv (σ * τ), ← map_mul (σ * τ), h2, mul_inv_rev η⁻¹, inv_inv, map_mul ρ,
    map_inv ρ, map_mul (σ * τ), h4, ← h1, map_mul (ρ⁻¹ * σ), MulAut.apply_inv_self,
    MulAut.mul_apply _ ρ⁻¹, MulAut.mul_apply _ σ τ, map_mul τ, mul_inv_rev, map_inv τ, mul_assoc]

/-- P. 36, right margin: the solutions of (63) are stable under `ζ' ↦ l₀ⁿζ'`, `η ↦ l₀ⁿη`, if `λ`
commutes with `l₀` (for instance `λ = l₀^γ`). -/
@[montpellier "142, 36"]
theorem equation_translate {l₀ : P} (h₀ : ρ l₀ = σ l₀) {l : P} (hl : Commute l l₀) (n : ℤ)
    {η ζ : P} (h : η * (σ η)⁻¹ = ζ * (ρ ζ)⁻¹ * σ l) :
    (l₀ ^ n * η) * (σ (l₀ ^ n * η))⁻¹ = (l₀ ^ n * ζ) * (ρ (l₀ ^ n * ζ))⁻¹ * σ l := by
  have h1 : (σ (l₀ ^ n))⁻¹ * σ l = σ l * (σ (l₀ ^ n))⁻¹ := by
    have := (hl.zpow_right n).map σ
    exact this.inv_right.eq.symm
  have h2 : ρ (l₀ ^ n) = σ (l₀ ^ n) := by rw [map_zpow, map_zpow, h₀]
  rw [map_mul, map_mul, mul_inv_rev, mul_inv_rev, h2]
  calc _ = l₀ ^ n * (η * (σ η)⁻¹) * (σ (l₀ ^ n))⁻¹ := by group
    _ = l₀ ^ n * (ζ * (ρ ζ)⁻¹) * (σ l * (σ (l₀ ^ n))⁻¹) := by rw [h]; group
    _ = _ := by rw [← h1]; group

end Equations

/-! ### Pages 23 and 54: the formulas for the loops -/

section Loops

/-- P. 23: in the free group on `l₀`, `l₁`, with `l_∞ l₁ l₀ = 1` as in (4), there are no
automorphisms `ρ`, `σ`, `ε₀` with the values of `ρ` and `σ` of the page and with `ρ⁻¹ = ε₀σ`,
`ε₀² = int(l₀)`: these formulas give `ε₀² = int(l₀⁻¹)`. -/
@[montpellier "142, 23"]
theorem p23_fails (l₀ l₁ li : FreeGroup (Fin 2)) (h0 : l₀ = FreeGroup.of 0)
    (h1 : l₁ = FreeGroup.of 1) (hl : li * l₁ * l₀ = 1) :
    ¬ ∃ ρ σ ε : MulAut (FreeGroup (Fin 2)), ρ l₀ = l₁ ∧ ρ l₁ = li ∧ ρ li = l₀ ∧ σ l₀ = l₁ ∧
      σ l₁ = l₀ ∧ ρ⁻¹ = ε * σ ∧ ε ^ 2 = MulAut.conj l₀ := by
  rintro ⟨ρ, σ, ε, r0, r1, r2, s0, s1, he, h⟩
  have a0 : ρ⁻¹ l₀ = li := by rw [← r2, MulAut.inv_apply_self]
  have a1 : ρ⁻¹ l₁ = l₀ := by rw [← r0, MulAut.inv_apply_self]
  have b0 : ε l₁ = li := by rw [← a0, he, MulAut.mul_apply, s0]
  have b1 : ε l₀ = l₀ := by rw [← s1, ← MulAut.mul_apply, ← he, a1, s1]
  have hli : li = l₀⁻¹ * l₁⁻¹ := by
    rw [← mul_inv_rev, eq_inv_iff_mul_eq_one, ← mul_assoc, hl]
  have c : ε (ε l₁) = l₀⁻¹ * l₁ * l₀ := by
    rw [b0, hli, map_mul, map_inv, map_inv, b1, b0, hli]
    group
  rw [← MulAut.mul_apply, ← sq, h, MulAut.conj_apply, h0, h1] at c
  have := congrArg (FreeGroup.lift ![finRotate 3, Equiv.swap 0 1]) c
  simp only [map_mul, map_inv, FreeGroup.lift_apply_of] at this
  revert this
  decide

variable {G : Type*} [Group G] {r s : G}

/-- P. 23: the same formulas are right with `l₀ l₁ l_∞ = 1`: in a group with `s² = r³ = 1`, put
`ε₀ = r⁻¹s`, `l₀ = ε₀²`, `l₁ = s l₀ s⁻¹`, `l_∞ = (l₀l₁)⁻¹`. This order is ours; the page has
`l_∞ l₁ l₀ = 1`. -/
theorem p23_other_order (hr : r ^ 3 = 1) (hs : s ^ 2 = 1) :
    let l₀ := (r⁻¹ * s) ^ 2
    let l₁ := s * l₀ * s⁻¹
    let li := (l₀ * l₁)⁻¹
    r * l₀ * r⁻¹ = l₁ ∧ r * l₁ * r⁻¹ = li ∧ r * li * r⁻¹ = l₀ ∧ s * l₁ * s⁻¹ = l₀ := by
  have hs1 : s⁻¹ = s := inv_eq_of_mul_eq_one_right (by rw [← sq, hs])
  have hr1 : r⁻¹ = r * r := inv_eq_of_mul_eq_one_right (by rw [← pow_three, hr])
  have hs2 : ∀ x, s * (s * x) = x := fun x => by rw [← mul_assoc, ← sq, hs, one_mul]
  have hr2 : ∀ x, r * (r * (r * x)) = x := fun x => by
    rw [← mul_assoc, ← mul_assoc, ← pow_three', hr, one_mul]
  have hs3 : s * s = 1 := by rw [← sq, hs]
  have hr3 : r * (r * r) = 1 := by rw [← pow_three, hr]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [sq, mul_inv_rev, hs1, hr1, mul_assoc, hs2, hr2, hs3, hr3, mul_one]

/-- P. 54, first (33): in a group with `s² = r³ = 1` (`s = σ_∞`, `r = ρ`), put `ε₀ = sr`,
`l₀ = ε₀²`, `l₁ = r l₀ r⁻¹`, `l_∞ = r l₁ r⁻¹`. Then `l_∞ l₁ l₀ = 1`, `ρ(l_∞) = l₀`, `σ_∞` exchanges
`l₀` and `l₁`, and `σ_∞(l_∞) = l₁⁻¹l₀⁻¹ = int(l₀)(l_∞)`. -/
@[montpellier "142, 54"]
theorem p54_formulas (hr : r ^ 3 = 1) (hs : s ^ 2 = 1) :
    let l₀ := (s * r) ^ 2
    let l₁ := r * l₀ * r⁻¹
    let li := r * l₁ * r⁻¹
    li * l₁ * l₀ = 1 ∧ r * li * r⁻¹ = l₀ ∧ s * l₀ * s⁻¹ = l₁ ∧ s * l₁ * s⁻¹ = l₀ ∧
      s * li * s⁻¹ = l₁⁻¹ * l₀⁻¹ ∧ l₁⁻¹ * l₀⁻¹ = l₀ * li * l₀⁻¹ := by
  have hs1 : s⁻¹ = s := inv_eq_of_mul_eq_one_right (by rw [← sq, hs])
  have hr1 : r⁻¹ = r * r := inv_eq_of_mul_eq_one_right (by rw [← pow_three, hr])
  have hs2 : ∀ x, s * (s * x) = x := fun x => by rw [← mul_assoc, ← sq, hs, one_mul]
  have hr2 : ∀ x, r * (r * (r * x)) = x := fun x => by
    rw [← mul_assoc, ← mul_assoc, ← pow_three', hr, one_mul]
  have hs3 : s * s = 1 := by rw [← sq, hs]
  have hr3 : r * (r * r) = 1 := by rw [← pow_three, hr]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [sq, mul_inv_rev, hs1, hr1, mul_assoc, hs2, hr2, hs3, hr3, mul_one]

/-- P. 54, second (33): with moreover `t = σ̃_∞`, `t² = 1`, `t r t⁻¹ = r⁻¹`, `ts = st`, one has
`σ̃_∞(l₀) = l₁⁻¹`, `σ̃_∞(l₁) = l₀⁻¹`, `σ̃_∞(l_∞) = l_∞⁻¹`, and for `τ_∞ = σ_∞σ̃_∞`:
`τ_∞(l₀) = l₀⁻¹`, `τ_∞(l₁) = l₁⁻¹`, `τ_∞(l_∞) = l₀l₁`. -/
@[montpellier "142, 54"]
theorem p54_reflections {t : G} (hr : r ^ 3 = 1) (hs : s ^ 2 = 1) (ht : t ^ 2 = 1)
    (htr : t * r * t⁻¹ = r⁻¹) (hts : t * s = s * t) :
    let l₀ := (s * r) ^ 2
    let l₁ := r * l₀ * r⁻¹
    let li := r * l₁ * r⁻¹
    (s * t) ^ 2 = 1 ∧ t * l₀ * t⁻¹ = l₁⁻¹ ∧ t * l₁ * t⁻¹ = l₀⁻¹ ∧ t * li * t⁻¹ = li⁻¹ ∧
      (s * t) * l₀ * (s * t)⁻¹ = l₀⁻¹ ∧ (s * t) * l₁ * (s * t)⁻¹ = l₁⁻¹ ∧
      (s * t) * li * (s * t)⁻¹ = l₀ * l₁ := by
  have hs1 : s⁻¹ = s := inv_eq_of_mul_eq_one_right (by rw [← sq, hs])
  have ht1 : t⁻¹ = t := inv_eq_of_mul_eq_one_right (by rw [← sq, ht])
  have hr1 : r⁻¹ = r * r := inv_eq_of_mul_eq_one_right (by rw [← pow_three, hr])
  have hs2 : ∀ x, s * (s * x) = x := fun x => by rw [← mul_assoc, ← sq, hs, one_mul]
  have ht3 : t * t = 1 := by rw [← sq, ht]
  have hr2 : ∀ x, r * (r * (r * x)) = x := fun x => by
    rw [← mul_assoc, ← mul_assoc, ← pow_three', hr, one_mul]
  have hs3 : s * s = 1 := by rw [← sq, hs]
  have hr3 : r * (r * r) = 1 := by rw [← pow_three, hr]
  have hts2 : ∀ x, t * (s * x) = s * (t * x) := fun x => by rw [← mul_assoc, hts, mul_assoc]
  have htr1 : t * r = r * (r * t) := by
    rw [← mul_assoc, ← hr1, ← htr, inv_mul_cancel_right]
  have htr2 : ∀ x, t * (r * x) = r * (r * (t * x)) := fun x => by
    rw [← mul_assoc, htr1, mul_assoc, mul_assoc]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [sq, mul_inv_rev, hs1, hr1, ht1, mul_assoc, hs2, hr2, hs3, hr3, ht3, hts2, htr2,
      hts, htr1, mul_one]

end Loops

/-! ### Pages 54 to 59: frames of a set with three elements -/

section Frames

variable {J : Type*}

/-- P. 55: the pair `(i, ω)` attached to a frame `r : {0, 1, ∞} ≃ J` (`∞` is `2` here): `i = r(∞)`
and `ω` is the cyclic orientation, the permutation of `J` image of `0 ↦ 1 ↦ ∞ ↦ 0`. So
`ω i = r(0)`, `ω' i = r(1)`. -/
@[montpellier "142, 55"]
def frame (r : Fin 3 ≃ J) : J × Equiv.Perm J := (r 2, r.symm.trans ((finRotate 3).trans r))

theorem frame_values (r : Fin 3 ≃ J) :
    (frame r).2 (frame r).1 = r 0 ∧ (frame r).2⁻¹ (frame r).1 = r 1 := by
  constructor
  · change r (finRotate 3 (r.symm (r 2))) = r 0
    rw [r.symm_apply_apply]
    rfl
  · rw [Equiv.Perm.inv_eq_iff_eq]
    change r 2 = r (finRotate 3 (r.symm (r 1)))
    rw [r.symm_apply_apply]
    rfl

/-- Pp. 54, 55: the frames of `J` are the pairs `(i, ω)`, with `ω` one of the two cyclic
orientations of `J`, that is a permutation without fixed point. -/
@[montpellier "142, 54"]
theorem frame_bijective (r₀ : Fin 3 ≃ J) :
    Set.BijOn (frame (J := J)) Set.univ {p | ∀ x, p.2 x ≠ x} := by
  refine ⟨fun r _ x h => ?_, fun r _ r' _ h => ?_, ?_⟩
  · have : finRotate 3 (r.symm x) = r.symm x := (r.eq_symm_apply).mpr h
    revert this
    generalize r.symm x = y
    revert y
    decide
  · have h0 := frame_values r
    have h1 := frame_values r'
    rw [h] at h0
    ext x
    fin_cases x
    · exact h0.1.symm.trans h1.1
    · exact h0.2.symm.trans h1.2
    · exact congrArg Prod.fst h
  · rintro ⟨i, w⟩ hw
    have key : ∀ (j : Fin 3) (v : Equiv.Perm (Fin 3)), (∀ x, v x ≠ x) →
        ∃ q : Equiv.Perm (Fin 3), q 2 = j ∧ q⁻¹.trans ((finRotate 3).trans q) = v := by
      decide
    obtain ⟨q, h1, h2⟩ := key (r₀.symm i) (r₀.trans (w.trans r₀.symm)) fun x hx =>
      hw (r₀ x) ((r₀.symm_apply_eq).mp hx)
    refine ⟨q.trans r₀, Set.mem_univ _, Prod.ext ?_ ?_⟩
    · exact (congrArg r₀ h1).trans (r₀.apply_symm_apply i)
    · ext x
      have := congrArg (fun p : Equiv.Perm (Fin 3) => r₀ (p (r₀.symm x))) h2
      change r₀ (q (finRotate 3 (q⁻¹ (r₀.symm x)))) = r₀ (r₀.symm (w (r₀ (r₀.symm x)))) at this
      rw [r₀.apply_symm_apply, r₀.apply_symm_apply] at this
      exact this

/-- P. 57: for `r = (i, ω)` one has `r ∘ ρ = (ω i, ω)`. -/
@[montpellier "142, 57"]
theorem frame_rho (r : Fin 3 ≃ J) :
    frame ((finRotate 3).trans r) = ((frame r).2 (frame r).1, (frame r).2) := by
  refine Prod.ext ((frame_values r).1.symm) ?_
  ext x
  change r (finRotate 3 (finRotate 3 ((finRotate 3).symm (r.symm x)))) = _
  rw [Equiv.apply_symm_apply]
  rfl

/-- Pp. 57, 59: for the transposition of `0` and `1`, `r ∘ σ_∞ = (i, ω')`. -/
@[montpellier "142, 59"]
theorem frame_sigma (r : Fin 3 ≃ J) :
    frame ((Equiv.swap 0 1).trans r) = ((frame r).1, (frame r).2⁻¹) := by
  refine Prod.ext rfl ?_
  ext x
  change r (Equiv.swap 0 1 (finRotate 3 ((Equiv.swap 0 1).symm (r.symm x)))) =
    r ((finRotate 3).symm (r.symm x))
  congr 1
  generalize r.symm x = y
  revert y
  decide

end Frames

end Grothendieck.Folder142.Equations
