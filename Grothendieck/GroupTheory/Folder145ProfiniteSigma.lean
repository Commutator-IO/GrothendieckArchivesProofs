/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import Grothendieck.GroupTheory.Folder145Profinite
import Grothendieck.Attr

/-!
# Folder 145, page 2: the automorphisms of `π̂_{0,3}` that commute with `σ₀`

Page 2 describes the automorphisms `u` of `π = π̂_{0,3}` that respect the loops, commute with `σ₀`,
and commute with `ρ` up to an inner automorphism, by `g₁ ∈ π` and `p ∈ ℤ̂*`, with
`u(l₁) = int(g₁)(l₁ᵖ)`, `u(l_∞) = int(σ₀(g₁))(l_∞ᵖ)` and two relations (1) and (2) on
`h₁ = σ₀(g₁)⁻¹ g₁`. This file has the statement of the page, for the profinite group, `p ∈ ℤ̂*` and
automorphisms. `Folder145.Mixed` (in `Folder145Presentation`) has the discrete case, for
endomorphisms.

The convention of this page is `l_∞ l₁ l₀ = 1`, not `l₀ l₁ l_∞ = 1`; `m_∞` is `(l₁ l₀)⁻¹`. The group
is free profinite on `l₀`, `l₁`, and `g ^ᶻ a` is the power with exponent `a ∈ ℤ̂`.

## Main results

* `exists_params_iff`: the automorphisms are described by (1) and (2). The page does not say that
  one must check that `u` is invertible; this is automatic;
* `relOne'_iff`: under (2), relation (1) is (1′);
* `relTwo_exponents`, `gamma_unique`: `β = γ`, and `γ` is determined by `(p, g₁)`;
* `rel_change_iff`: the replacement of `g₁` by `g₁ l₁^μ`.
-/

@[expose] public section

namespace Grothendieck.Folder145.Hat.Mixed

open Folder140_2
open GTInvertibility (ZHat subst subst_x subst_y hom_ext' closedZpowers_pow)

/-- The power `g^a`, `a ∈ ℤ̂`, in a profinite group. -/
local infixr:80 " ^ᶻ " => GTInvertibility.pow

variable {π : Type} [Group π] [TopologicalSpace π] [IsTopologicalGroup π] [CompactSpace π]
  [TotallyDisconnectedSpace π] {l₀ l₁ : π} (hb : IsFreeProfinite ![l₀, l₁])

/-- Two powers of the same element commute. -/
theorem conj_pow_pow (g : π) (a b : ZHat) : g ^ᶻ a * g ^ᶻ b * (g ^ᶻ a)⁻¹ = g ^ᶻ b := by
  rw [mul_inv_eq_iff_eq_mul, ← GTInvertibility.pow_add, ← GTInvertibility.pow_add, add_comm]

omit [IsTopologicalGroup π] [CompactSpace π] [TotallyDisconnectedSpace π] in
/-- A continuous homomorphism `π → ℤ̂` is a linear combination of the two exponents. -/
theorem ofMul_eq (φ : π →ₜ* TauCeti.zHat.{0}) (x : π) : (Additive.ofMul (φ x) : ZHat) =
    Additive.ofMul (φ l₀) * ab0 hb x + Additive.ofMul (φ l₁) * ab1 hb x := by
  let c : ZHat := Additive.ofMul (φ l₀)
  let d : ZHat := Additive.ofMul (φ l₁)
  have c0 : Continuous fun x : π => ab0 hb x :=
    continuous_ofMul.comp (map_continuous (subst hb TauCeti.zHat.gen 1))
  have c1 : Continuous fun x : π => ab1 hb x :=
    continuous_ofMul.comp (map_continuous (subst hb 1 TauCeti.zHat.gen))
  let ψ : π →ₜ* TauCeti.zHat.{0} :=
    { toFun := fun x => (c * ab0 hb x + d * ab1 hb x).toMul
      map_one' := Additive.ofMul.injective (by
        change c * ab0 hb 1 + d * ab1 hb 1 = 0
        rw [(ab_one hb).1, (ab_one hb).2, mul_zero, mul_zero, add_zero])
      map_mul' := fun x y => Additive.ofMul.injective (by
        change c * ab0 hb (x * y) + d * ab1 hb (x * y) =
          (c * ab0 hb x + d * ab1 hb x) + (c * ab0 hb y + d * ab1 hb y)
        rw [ab0_mul, ab1_mul]
        ring)
      continuous_toFun := continuous_toMul.comp
        ((continuous_const.mul c0).add (continuous_const.mul c1)) }
  have h : φ = ψ := hom_ext' hb
    (Additive.ofMul.injective (by
      change c = c * ab0 hb l₀ + d * ab1 hb l₀
      rw [ab0_l0, ab1_l0, mul_one, mul_zero, add_zero]))
    (Additive.ofMul.injective (by
      change d = c * ab0 hb l₁ + d * ab1 hb l₁
      rw [ab0_l1, ab1_l1, mul_one, mul_zero, zero_add]))
  exact congrArg Additive.ofMul (DFunLike.congr_fun h x)

/-! ### The automorphisms `ρ` and `σ₀` -/

/-- P. 2: `ρ`, `l₀ ↦ l₁ ↦ l_∞ ↦ l₀`, for the convention `l_∞ l₁ l₀ = 1`. -/
@[montpellier "145, 2"]
noncomputable def rho : π →ₜ* π := subst hb l₁ (l₁ * l₀)⁻¹

/-- P. 2: `σ₀`, which exchanges `l₁` and `l_∞`, for the convention `l_∞ l₁ l₀ = 1`. -/
@[montpellier "145, 2"]
noncomputable def s0 : π →ₜ* π := subst hb (l₁ * (l₁ * l₀)⁻¹)⁻¹ (l₁ * l₀)⁻¹

theorem rho_l0 : rho hb l₀ = l₁ := subst_x hb _ _

theorem rho_l1 : rho hb l₁ = (l₁ * l₀)⁻¹ := subst_y hb _ _

theorem rho_mInf : rho hb (l₁ * l₀)⁻¹ = l₀ := by
  rw [map_inv, map_mul, rho_l0, rho_l1]
  group

theorem s0_l1 : s0 hb l₁ = (l₁ * l₀)⁻¹ := subst_y hb _ _

theorem s0_mInf : s0 hb (l₁ * l₀)⁻¹ = l₁ := by
  rw [map_inv, map_mul, s0_l1, show s0 hb l₀ = _ from subst_x hb _ _]
  group

include hb in
/-- Two homomorphisms from `π` with the same values at `l₁` and `l_∞` are equal. -/
theorem hom_ext_mInf {f f' : π →ₜ* π} (h1 : f l₁ = f' l₁)
    (hi : f (l₁ * l₀)⁻¹ = f' (l₁ * l₀)⁻¹) : f = f' := by
  refine hom_ext' hb ?_ h1
  rw [map_inv, map_inv, inv_inj, map_mul, map_mul, h1] at hi
  exact mul_left_cancel hi

/-- `ρ³ = 1`. -/
theorem rho_rho_rho (x : π) : rho hb (rho hb (rho hb x)) = x := by
  have h : (rho hb).comp ((rho hb).comp (rho hb)) = ContinuousMonoidHom.id π := hom_ext' hb
    (by change rho hb (rho hb (rho hb l₀)) = l₀; rw [rho_l0, rho_l1, rho_mInf])
    (by change rho hb (rho hb (rho hb l₁)) = l₁; rw [rho_l1, rho_mInf, rho_l0])
  exact DFunLike.congr_fun h x

/-- `σ₀² = 1`. -/
theorem s0_s0 (x : π) : s0 hb (s0 hb x) = x := by
  have h : (s0 hb).comp (s0 hb) = ContinuousMonoidHom.id π := hom_ext_mInf hb
    (by change s0 hb (s0 hb l₁) = l₁; rw [s0_l1, s0_mInf])
    (by change s0 hb (s0 hb (l₁ * l₀)⁻¹) = (l₁ * l₀)⁻¹; rw [s0_mInf, s0_l1])
  exact DFunLike.congr_fun h x

/-- The inverse `ρ⁻¹ = ρ²`. -/
noncomputable def rhoInv : π →ₜ* π := (rho hb).comp (rho hb)

theorem rhoInv_apply (x : π) : rhoInv hb x = rho hb (rho hb x) := rfl

theorem rho_rhoInv (x : π) : rho hb (rhoInv hb x) = x ∧ rhoInv hb (rho hb x) = x :=
  ⟨rho_rho_rho hb x, rho_rho_rho hb x⟩

theorem ab_rho (x : π) : ab0 hb (rho hb x) = -ab1 hb x ∧
    ab1 hb (rho hb x) = ab0 hb x - ab1 hb x := by
  have h0 : ab0 hb (rho hb x) = ab0 hb (rho hb l₀) * ab0 hb x + ab0 hb (rho hb l₁) * ab1 hb x :=
    ofMul_eq hb ((subst hb TauCeti.zHat.gen 1).comp (rho hb)) x
  have h1 : ab1 hb (rho hb x) = ab1 hb (rho hb l₀) * ab0 hb x + ab1 hb (rho hb l₁) * ab1 hb x :=
    ofMul_eq hb ((subst hb 1 TauCeti.zHat.gen).comp (rho hb)) x
  simp only [rho_l0, rho_l1, ab0_inv, ab1_inv, ab0_mul, ab1_mul, ab0_l0, ab0_l1, ab1_l0,
    ab1_l1] at h0 h1
  exact ⟨by linear_combination h0, by linear_combination h1⟩

include hb in
/-- The elements that commute with `l_∞ᵖ`, `p ≠ 0`, are the powers of `l_∞`. -/
theorem conj_mInf_iff {a : π} {p : ZHat} (hp : p ≠ 0) :
    a * (l₁ * l₀)⁻¹ ^ᶻ p * a⁻¹ = (l₁ * l₀)⁻¹ ^ᶻ p ↔ ∃ r : ZHat, a = (l₁ * l₀)⁻¹ ^ᶻ r := by
  have hi : Function.Injective (rho hb) :=
    Function.LeftInverse.injective (g := fun x => rho hb (rho hb x)) (rho_rho_rho hb)
  have h := conj_l0_iff hb (a := rho hb a) hp
  rw [← hi.eq_iff, map_mul, map_mul, map_inv, GTInvertibility.map_pow, rho_mInf, h]
  exact exists_congr fun r => by
    rw [← hi.eq_iff (a := a), GTInvertibility.map_pow, rho_mInf]

/-! ### The relations (1), (1′) and (2) -/

/-- P. 2: `h₁ = σ₀(g₁)⁻¹ g₁`. -/
@[montpellier "145, 2"]
noncomputable def hOf (g : π) : π := (s0 hb g)⁻¹ * g

/-- P. 2, relation (1): `l_∞ᵖ · int(h₁)(l₁ᵖ) · int(h₁ l₁^{-γ} ρ⁻¹(h₁))(l₀ᵖ) = 1`. -/
@[montpellier "145, 2"]
def RelOne (p γ : ZHat) (h : π) : Prop :=
  (l₁ * l₀)⁻¹ ^ᶻ p * (h * l₁ ^ᶻ p * h⁻¹) *
    (h * l₁ ^ᶻ (-γ) * rhoInv hb h * l₀ ^ᶻ p * (h * l₁ ^ᶻ (-γ) * rhoInv hb h)⁻¹) = 1

/-- P. 2, relation (2): `ρ(h₁) (l_∞^{-γ} h₁ l₁^{-γ}) ρ⁻¹(h₁) = l₀^β`. -/
@[montpellier "145, 2"]
def RelTwo (β γ : ZHat) (h : π) : Prop :=
  rho hb h * ((l₁ * l₀)⁻¹ ^ᶻ (-γ) * h * l₁ ^ᶻ (-γ)) * rhoInv hb h = l₀ ^ᶻ β

/-- P. 2, relation (1′): `l_∞ᵖ · int(h₁)(l₁ᵖ) · int(l_∞^γ ρ(h₁)⁻¹)(l₀ᵖ) = 1`. -/
@[montpellier "145, 2"]
def RelOne' (p γ : ZHat) (h : π) : Prop :=
  (l₁ * l₀)⁻¹ ^ᶻ p * (h * l₁ ^ᶻ p * h⁻¹) *
    ((l₁ * l₀)⁻¹ ^ᶻ γ * (rho hb h)⁻¹ * l₀ ^ᶻ p * ((l₁ * l₀)⁻¹ ^ᶻ γ * (rho hb h)⁻¹)⁻¹) = 1

/-- P. 2: under (2), relation (1) takes the form (1′). -/
@[montpellier "145, 2"]
theorem relOne'_iff {p β γ : ZHat} {h : π} (h2 : RelTwo hb β γ h) :
    RelOne' hb p γ h ↔ RelOne hb p γ h := by
  have h3 : h * l₁ ^ᶻ (-γ) * rhoInv hb h = (l₁ * l₀)⁻¹ ^ᶻ γ * (rho hb h)⁻¹ * l₀ ^ᶻ β := by
    rw [← h2, zpow_neg (l₁ * l₀)⁻¹]
    group
  rw [RelOne, RelOne', h3]
  have h4 : (l₁ * l₀)⁻¹ ^ᶻ γ * (rho hb h)⁻¹ * l₀ ^ᶻ β * l₀ ^ᶻ p *
      ((l₁ * l₀)⁻¹ ^ᶻ γ * (rho hb h)⁻¹ * l₀ ^ᶻ β)⁻¹ =
      (l₁ * l₀)⁻¹ ^ᶻ γ * (rho hb h)⁻¹ * l₀ ^ᶻ p * ((l₁ * l₀)⁻¹ ^ᶻ γ * (rho hb h)⁻¹)⁻¹ := by
    conv_rhs => rw [← conj_pow_pow l₀ β p]
    group
  rw [h4]

/-- The exponents in a relation of the shape of (2) are not independent. -/
theorem exponents {β γ δ : ZHat} {h : π}
    (h2 : rho hb h * ((l₁ * l₀)⁻¹ ^ᶻ (-γ) * h * l₁ ^ᶻ δ) * rhoInv hb h = l₀ ^ᶻ β) :
    β = γ ∧ δ = -γ := by
  have h3 := congrArg (ab0 hb) h2
  have h4 := congrArg (ab1 hb) h2
  simp only [rhoInv_apply, ab0_mul, ab1_mul, ab0_inv, ab1_inv, ab0_pow, ab1_pow, ab0_l0, ab0_l1,
    ab1_l0, ab1_l1, ab_rho] at h3 h4
  exact ⟨by linear_combination -h3, by linear_combination h4⟩

/-- P. 2, margin: in relation (2) the two exponents are equal, `β = γ`, as one sees in the
abelianised group. -/
@[montpellier "145, 2"]
theorem relTwo_exponents {β γ : ZHat} {h : π} (h2 : RelTwo hb β γ h) : β = γ := (exponents hb h2).1

/-- P. 2: `γ` is determined by `(p, g₁)`, for `p ≠ 0`; so is `β`, by `relTwo_exponents`. -/
@[montpellier "145, 2"]
theorem gamma_unique {p γ γ' : ZHat} (hp : p ≠ 0) {h : π} (h1 : RelOne' hb p γ h)
    (h1' : RelOne' hb p γ' h) : γ = γ' := by
  have h2 := mul_left_cancel (h1.trans h1'.symm)
  have h3 : rho hb h * ((l₁ * l₀)⁻¹ ^ᶻ γ)⁻¹ * (l₁ * l₀)⁻¹ ^ᶻ γ' * (rho hb h)⁻¹ * l₀ ^ᶻ p *
      (rho hb h * ((l₁ * l₀)⁻¹ ^ᶻ γ)⁻¹ * (l₁ * l₀)⁻¹ ^ᶻ γ' * (rho hb h)⁻¹)⁻¹ = l₀ ^ᶻ p := by
    calc _ = rho hb h * ((l₁ * l₀)⁻¹ ^ᶻ γ)⁻¹ * ((l₁ * l₀)⁻¹ ^ᶻ γ' * (rho hb h)⁻¹ * l₀ ^ᶻ p *
            ((l₁ * l₀)⁻¹ ^ᶻ γ' * (rho hb h)⁻¹)⁻¹) * (rho hb h * ((l₁ * l₀)⁻¹ ^ᶻ γ)⁻¹)⁻¹ := by group
      _ = l₀ ^ᶻ p := by
        rw [← h2]
        group
  obtain ⟨m, hm⟩ := (conj_l0_iff hb hp).1 h3
  have h4 := congrArg (ab1 hb) hm
  simp only [ab1_mul, ab1_pow, ab1_l0, ab1_l1, ab1_inv] at h4
  linear_combination h4

/-- P. 2, *NB*: if `g₁` is replaced by `g₁ l₁^μ`, then `h₁` is replaced by `l_∞^{-μ} h₁ l₁^μ`, and
(1′) and (2) keep the same exponents: `γ′ = γ`, `β′ = β`. -/
@[montpellier "145, 2"]
theorem rel_change_iff (p β γ μ : ZHat) (g : π) :
    hOf hb (g * l₁ ^ᶻ μ) = (l₁ * l₀)⁻¹ ^ᶻ (-μ) * hOf hb g * l₁ ^ᶻ μ ∧
      (RelOne' hb p γ (hOf hb (g * l₁ ^ᶻ μ)) ↔ RelOne' hb p γ (hOf hb g)) ∧
      (RelTwo hb β γ (hOf hb (g * l₁ ^ᶻ μ)) ↔ RelTwo hb β γ (hOf hb g)) := by
  have e : hOf hb (g * l₁ ^ᶻ μ) = (l₁ * l₀)⁻¹ ^ᶻ (-μ) * hOf hb g * l₁ ^ᶻ μ := by
    rw [hOf, hOf, map_mul, GTInvertibility.map_pow, s0_l1, zpow_neg]
    group
  set h := hOf hb g
  have r1 : rho hb ((l₁ * l₀)⁻¹ ^ᶻ (-μ) * h * l₁ ^ᶻ μ) =
      (l₀ ^ᶻ μ)⁻¹ * rho hb h * (l₁ * l₀)⁻¹ ^ᶻ μ := by
    rw [map_mul, map_mul, GTInvertibility.map_pow, GTInvertibility.map_pow, rho_mInf, rho_l1,
      zpow_neg]
  have r2 : rhoInv hb ((l₁ * l₀)⁻¹ ^ᶻ (-μ) * h * l₁ ^ᶻ μ) =
      (l₁ ^ᶻ μ)⁻¹ * rhoInv hb h * l₀ ^ᶻ μ := by
    rw [rhoInv_apply, r1, map_mul, map_mul, map_inv, GTInvertibility.map_pow,
      GTInvertibility.map_pow, rho_mInf, rho_l0, rhoInv_apply]
  refine ⟨e, ?_, ?_⟩
  · rw [RelOne', RelOne', e, r1, ← conj_eq_one_iff (a := (l₁ * l₀)⁻¹ ^ᶻ μ), zpow_neg]
    refine Eq.congr_left ?_
    set a := (l₁ * l₀)⁻¹ ^ᶻ μ
    calc _ = a * (l₁ * l₀)⁻¹ ^ᶻ p * a⁻¹ * (h * (l₁ ^ᶻ μ * l₁ ^ᶻ p * (l₁ ^ᶻ μ)⁻¹) * h⁻¹) *
          (a * (l₁ * l₀)⁻¹ ^ᶻ γ * a⁻¹ * (rho hb h)⁻¹ * (l₀ ^ᶻ μ * l₀ ^ᶻ p * (l₀ ^ᶻ μ)⁻¹) *
            (a * (l₁ * l₀)⁻¹ ^ᶻ γ * a⁻¹ * (rho hb h)⁻¹)⁻¹) := by group
      _ = _ := by simp only [a, conj_pow_pow]
  · rw [RelTwo, RelTwo, e, r1, r2, zpow_neg _ μ]
    set a := (l₁ * l₀)⁻¹ ^ᶻ μ
    have h1 : (l₀ ^ᶻ μ)⁻¹ * rho hb h * a * ((l₁ * l₀)⁻¹ ^ᶻ (-γ) * (a⁻¹ * h * l₁ ^ᶻ μ) *
        l₁ ^ᶻ (-γ)) * ((l₁ ^ᶻ μ)⁻¹ * rhoInv hb h * l₀ ^ᶻ μ) =
        (l₀ ^ᶻ μ)⁻¹ * (rho hb h * ((l₁ * l₀)⁻¹ ^ᶻ (-γ) * h * l₁ ^ᶻ (-γ)) * rhoInv hb h) *
          l₀ ^ᶻ μ := by
      calc _ = (l₀ ^ᶻ μ)⁻¹ * (rho hb h * (a * (l₁ * l₀)⁻¹ ^ᶻ (-γ) * a⁻¹ * h *
            (l₁ ^ᶻ μ * l₁ ^ᶻ (-γ) * (l₁ ^ᶻ μ)⁻¹)) * rhoInv hb h) * l₀ ^ᶻ μ := by group
        _ = _ := by simp only [a, conj_pow_pow]
    rw [h1, mul_assoc, inv_mul_eq_iff_eq_mul, ← eq_mul_inv_iff_mul_eq, conj_pow_pow]

/-! ### The description of the automorphisms -/

omit [IsTopologicalGroup π] [CompactSpace π] [TotallyDisconnectedSpace π] in
include hb in
theorem isFreeProfinite_swap : IsFreeProfinite ![l₁, l₀] := by
  intro P _ _ _ _ _ f
  obtain ⟨φ, h, hu⟩ := hb P ![f 1, f 0]
  exact ⟨φ, Fin.forall_fin_two.2 ⟨h 1, h 0⟩,
    fun ψ hψ => hu ψ (Fin.forall_fin_two.2 ⟨hψ 1, hψ 0⟩)⟩

include hb in
/-- An endomorphism of `π` that maps `l₀`, `l₁`, `l_∞` to conjugates of `l₀ᵖ`, `l₁ᵖ`, `l_∞ᵖ`, with
`p ∈ ℤ̂*`, is an automorphism. -/
theorem bijective_of_loops {u : π →ₜ* π} (p : ZHatˣ) {a b c : π}
    (h0 : u l₀ = a * l₀ ^ᶻ (p : ZHat) * a⁻¹) (h1 : u l₁ = b * l₁ ^ᶻ (p : ZHat) * b⁻¹)
    (hi : u (l₁ * l₀)⁻¹ = c * (l₁ * l₀)⁻¹ ^ᶻ (p : ZHat) * c⁻¹) : Function.Bijective u := by
  have h2 : Function.Bijective ((GTInvertibility.conjHom b⁻¹).comp u) := by
    refine GTInvertibility.bijective_free (isFreeProfinite_swap hb) (closedZpowers_pow l₁ p)
      (closedZpowers_pow l₀ p) (closedZpowers_pow _ p) (g := b⁻¹ * a) (h := b⁻¹ * c) ?_ _ ?_ ?_
    · have h3 : u l₁ * u l₀ * u (l₁ * l₀)⁻¹ = 1 := by
        rw [← map_mul, ← map_mul, mul_inv_cancel, map_one]
      rw [h0, h1, hi, ← conj_eq_one_iff (a := b⁻¹)] at h3
      refine Eq.trans ?_ h3
      group
    · change b⁻¹ * u l₁ * b⁻¹⁻¹ = _
      rw [h1]
      group
    · change b⁻¹ * u l₀ * b⁻¹⁻¹ = _
      rw [h0]
      group
  exact (Function.Bijective.of_comp_iff' (MulAut.conj b⁻¹).bijective u).1 h2

/-- P. 2: let `p ∈ ℤ̂*` and `g₁ ∈ π`. There is an automorphism `u` of `π` that commutes with `σ₀`,
commutes with `ρ` up to an inner automorphism, and has `u(l₁) = int(g₁)(l₁ᵖ)`,
`u(l_∞) = int(σ₀(g₁))(l_∞ᵖ)`, if and only if (1) and (2) hold for some `β`, `γ`. It is unique by
`hom_ext_mInf`. -/
@[montpellier "145, 2"]
theorem exists_params_iff (p : ZHatˣ) (g : π) :
    (∃ u : π →ₜ* π, Function.Bijective u ∧ (∀ x, u (s0 hb x) = s0 hb (u x)) ∧
      u l₁ = g * l₁ ^ᶻ (p : ZHat) * g⁻¹ ∧
      u (l₁ * l₀)⁻¹ = s0 hb g * (l₁ * l₀)⁻¹ ^ᶻ (p : ZHat) * (s0 hb g)⁻¹ ∧
      ∃ k, CommUpTo u (rho hb) k) ↔
      ∃ β γ : ZHat, RelOne hb p γ (hOf hb g) ∧ RelTwo hb β γ (hOf hb g) := by
  have hp := unit_ne_zero hb p
  constructor
  · rintro ⟨u, -, -, h1, hi, k, hk⟩
    -- the exponent `γ` is given by the relation at `l₁`
    obtain ⟨γ, hγ⟩ : ∃ γ : ZHat, (s0 hb g)⁻¹ * k * rho hb g = (l₁ * l₀)⁻¹ ^ᶻ γ := by
      refine (conj_mInf_iff hb hp).1 ?_
      have h := hk l₁
      rw [rho_l1, h1, hi, map_mul, map_mul, map_inv, GTInvertibility.map_pow, rho_l1] at h
      calc _ = (s0 hb g)⁻¹ * (k * (rho hb g * (l₁ * l₀)⁻¹ ^ᶻ (p : ZHat) * (rho hb g)⁻¹) * k⁻¹) *
            s0 hb g := by group
        _ = _ := by
          rw [← h]
          group
    have hk' : k = s0 hb g * (l₁ * l₀)⁻¹ ^ᶻ γ * (rho hb g)⁻¹ := by
      rw [← hγ]
      group
    have h0 : u l₀ = k * rho hb (s0 hb g) * l₀ ^ᶻ (p : ZHat) * (k * rho hb (s0 hb g))⁻¹ := by
      have h := hk (l₁ * l₀)⁻¹
      rw [rho_mInf, hi, map_mul, map_mul, map_inv, GTInvertibility.map_pow, rho_mInf] at h
      rw [h]
      group
    have hone : RelOne' hb p γ (hOf hb g) := by
      have h : u (l₁ * l₀)⁻¹ * u l₁ * u l₀ = 1 := by
        rw [← map_mul, ← map_mul, mul_assoc, inv_mul_cancel, map_one]
      rw [h1, hi, h0, hk', ← conj_eq_one_iff (a := (s0 hb g)⁻¹)] at h
      rw [RelOne', hOf, map_mul, map_inv]
      refine Eq.trans ?_ h
      group
    -- the relation at `l₀` gives (2)
    obtain ⟨δ, hδ⟩ : ∃ δ : ZHat,
        g⁻¹ * k * rho hb k * rho hb (rho hb (s0 hb g)) = l₁ ^ᶻ δ := by
      refine (conj_l1_iff hb hp).1 ?_
      have h := hk l₀
      rw [rho_l0, h1, h0, map_mul, map_mul, map_inv, GTInvertibility.map_pow, rho_l0, map_mul] at h
      calc _ = g⁻¹ * (k * (rho hb k * rho hb (rho hb (s0 hb g)) * l₁ ^ᶻ (p : ZHat) *
            (rho hb k * rho hb (rho hb (s0 hb g)))⁻¹) * k⁻¹) * g := by group
        _ = _ := by
          rw [← h]
          group
    have htwo : rho hb (hOf hb g) * ((l₁ * l₀)⁻¹ ^ᶻ (-γ) * hOf hb g * l₁ ^ᶻ δ) *
        rhoInv hb (hOf hb g) = l₀ ^ᶻ γ := by
      rw [← hδ, rhoInv_apply, hk', zpow_neg]
      simp only [hOf, map_mul, map_inv, GTInvertibility.map_pow, rho_l0, rho_l1]
      group
    obtain ⟨-, rfl⟩ := exponents hb htwo
    exact ⟨γ, γ, (relOne'_iff hb htwo).1 hone, htwo⟩
  · rintro ⟨β, γ, hone, htwo⟩
    obtain rfl := relTwo_exponents hb htwo
    have hone := (relOne'_iff hb htwo).2 hone
    let a := (s0 hb g * (l₁ * l₀)⁻¹ ^ᶻ (p : ZHat) * (s0 hb g)⁻¹ *
      (g * l₁ ^ᶻ (p : ZHat) * g⁻¹))⁻¹
    let u : π →ₜ* π := subst hb a (g * l₁ ^ᶻ (p : ZHat) * g⁻¹)
    have h1 : u l₁ = g * l₁ ^ᶻ (p : ZHat) * g⁻¹ := subst_y hb _ _
    have h0 : u l₀ = a := subst_x hb _ _
    have hi : u (l₁ * l₀)⁻¹ = s0 hb g * (l₁ * l₀)⁻¹ ^ᶻ (p : ZHat) * (s0 hb g)⁻¹ := by
      rw [map_inv, map_mul, h1, h0]
      simp only [a]
      group
    let k := s0 hb g * (l₁ * l₀)⁻¹ ^ᶻ β * (rho hb g)⁻¹
    have h0' : u l₀ = k * rho hb (s0 hb g) * l₀ ^ᶻ (p : ZHat) * (k * rho hb (s0 hb g))⁻¹ := by
      rw [RelOne', hOf, map_mul, map_inv, ← conj_eq_one_iff (a := s0 hb g)] at hone
      rw [h0]
      refine inv_eq_of_mul_eq_one_right (Eq.trans ?_ hone)
      simp only [k]
      group
    refine ⟨u, bijective_of_loops hb p h0' h1 hi, fun x => ?_, h1, hi, k, ?_⟩
    · refine DFunLike.congr_fun (f := u.comp (s0 hb)) (g := (s0 hb).comp u)
        (hom_ext_mInf hb ?_ ?_) x
      · change u (s0 hb l₁) = s0 hb (u l₁)
        rw [s0_l1, hi, h1, map_mul, map_mul, map_inv, GTInvertibility.map_pow, s0_l1]
      · change u (s0 hb (l₁ * l₀)⁻¹) = s0 hb (u (l₁ * l₀)⁻¹)
        rw [s0_mInf, hi, h1, map_mul, map_mul, map_inv, GTInvertibility.map_pow, s0_mInf, s0_s0]
    · refine fun x => DFunLike.congr_fun (hom_ext_mInf hb (f := u.comp (rho hb))
        (f' := (GTInvertibility.conjHom k).comp ((rho hb).comp u)) ?_ ?_) x
      · change u (rho hb l₁) = k * rho hb (u l₁) * k⁻¹
        rw [rho_l1, hi, h1, map_mul, map_mul, map_inv, GTInvertibility.map_pow, rho_l1]
        calc _ = s0 hb g * ((l₁ * l₀)⁻¹ ^ᶻ β * (l₁ * l₀)⁻¹ ^ᶻ (p : ZHat) *
              ((l₁ * l₀)⁻¹ ^ᶻ β)⁻¹) * (s0 hb g)⁻¹ := by rw [conj_pow_pow]
          _ = _ := by
            simp only [k]
            group
      · change u (rho hb (l₁ * l₀)⁻¹) = k * rho hb (u (l₁ * l₀)⁻¹) * k⁻¹
        rw [rho_mInf, h0', hi, map_mul, map_mul, map_inv, GTInvertibility.map_pow, rho_mInf]
        group

end Grothendieck.Folder145.Hat.Mixed
