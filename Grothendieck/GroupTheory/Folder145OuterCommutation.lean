/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import Grothendieck.GroupTheory.Folder145Automorphisms
import Grothendieck.Attr

/-!
# Folder 145, pages 7 to 11: endomorphisms of `π_{0,3}` that commute with `𝔖₃` up to inner ones

An endomorphism `u` of `π = π_{0,3}` with `u(l₀) = l₀ᵖ` commutes with `ρ` up to `int(g)`, that is
`u ρ = int(g) ρ u`, if and only if `u(l₁) = int(g)(l₁ᵖ)` and `u(l_∞) = int(g ρ(g))(l_∞ᵖ)`; such
a `u` exists for a given pair `(p, g)` if and only if the product of the three values is `1`. It
commutes with `σ_∞` up to an inner automorphism if and only if `g l₁^q σ_∞(g) = l₀^r` for some `q`,
`r`.

The pages work with the profinite completion, `p ∈ ℤ̂*` and `g ∈ π̂`. Everything here is for the
discrete free group and `p`, `q`, `r` integers. The pages ask how to see on `(p, g)` that `u` is an
automorphism, and leave it open; we only speak of endomorphisms.

## Main results

* `comm_rho_iff`, `existsUnique_comm_rho`: page 7, the values of `u` and the boxed relation;
* `comm_rho_conj`: page 7, the effect of the replacement of `u` by `int(l₀^α) u`;
* `comm_sInf_iff`: page 8, the condition for `σ_∞`;
* `rel_conj_iff`: page 9, `(q, r)` does not change if `g` is replaced by `l₀^α g l₁^{-α}`;
* `rel_t_iff`: page 9, the case of `τ`;
* `rel_exponents`, `rel_iff`, `beta_unique`: pages 9 and 11, one exponent `β` instead of two.
-/

@[expose] public section

namespace Grothendieck.Folder145

/-- The exponent sum of `l₁`. -/
def degOne : Pi03 →* Multiplicative ℤ := FreeGroup.lift ![1, .ofAdd 1]

/-- The exponent sums, as integers: the exponent of `l₀`. -/
def ab0 (x : Pi03) : ℤ := (deg x).toAdd

/-- The exponent sums, as integers: the exponent of `l₁`. -/
def ab1 (x : Pi03) : ℤ := (degOne x).toAdd

@[simp] theorem ab0_mul (x y : Pi03) : ab0 (x * y) = ab0 x + ab0 y := by simp [ab0]

@[simp] theorem ab1_mul (x y : Pi03) : ab1 (x * y) = ab1 x + ab1 y := by simp [ab1]

@[simp] theorem ab0_inv (x : Pi03) : ab0 x⁻¹ = -ab0 x := by simp [ab0]

@[simp] theorem ab1_inv (x : Pi03) : ab1 x⁻¹ = -ab1 x := by simp [ab1]

@[simp] theorem ab0_zpow (x : Pi03) (n : ℤ) : ab0 (x ^ n) = n * ab0 x := by simp [ab0]

@[simp] theorem ab1_zpow (x : Pi03) (n : ℤ) : ab1 (x ^ n) = n * ab1 x := by simp [ab1]

@[simp] theorem ab0_l0 : ab0 l0 = 1 := by simp [ab0, deg, l0]

@[simp] theorem ab0_l1 : ab0 l1 = 0 := by simp [ab0, deg, l1]

@[simp] theorem ab1_l0 : ab1 l0 = 0 := by simp [ab1, degOne, l0]

@[simp] theorem ab1_l1 : ab1 l1 = 1 := by simp [ab1, degOne, l1]

/-- `σ_∞` exchanges the exponents of `l₀` and `l₁`. -/
theorem ab_sInf (x : Pi03) : ab0 (sInf x) = ab1 x ∧ ab1 (sInf x) = ab0 x := by
  have h0 : deg.comp sInf.toMonoidHom = degOne := hom_ext
    (congrArg Multiplicative.ofAdd (ab0_l1.trans ab1_l0.symm))
    (congrArg Multiplicative.ofAdd (ab0_l0.trans ab1_l1.symm))
  have h1 : degOne.comp sInf.toMonoidHom = deg := hom_ext
    (congrArg Multiplicative.ofAdd (ab1_l1.trans ab0_l0.symm))
    (congrArg Multiplicative.ofAdd (ab1_l0.trans ab0_l1.symm))
  exact ⟨congrArg Multiplicative.toAdd (DFunLike.congr_fun h0 x),
    congrArg Multiplicative.toAdd (DFunLike.congr_fun h1 x)⟩

/-- In a free group, an element that commutes with `xᵖ`, `p ≠ 0`, commutes with `x`. -/
theorem conj_eq_of_conj_zpow {α : Type*} {a x : FreeGroup α} {p : ℤ} (hp : p ≠ 0)
    (h : a * x ^ p * a⁻¹ = x ^ p) : a * x * a⁻¹ = x := by
  rw [← conj_zpow] at h
  exact zpow_left_injective hp h

/-- The elements that commute with `l₀ᵖ`, `p ≠ 0`, are the powers of `l₀`. -/
theorem conj_l0_zpow_iff {a : Pi03} {p : ℤ} (hp : p ≠ 0) :
    a * l0 ^ p * a⁻¹ = l0 ^ p ↔ ∃ r : ℤ, a = l0 ^ r := by
  refine ⟨fun h => ?_, ?_⟩
  · have h1 : a ∈ Subgroup.centralizer {l0} :=
      Subgroup.mem_centralizer_singleton_iff.2 (mul_inv_eq_iff_eq_mul.1 (conj_eq_of_conj_zpow hp h))
    rw [show l0 = FreeGroup.of 0 from rfl, FreeGroup.centralizer_of] at h1
    exact h1.imp fun _ => Eq.symm
  · rintro ⟨r, rfl⟩
    group

/-- The elements that commute with `l₁ᵖ`, `p ≠ 0`, are the powers of `l₁`. -/
theorem conj_l1_zpow_iff {a : Pi03} {p : ℤ} (hp : p ≠ 0) :
    a * l1 ^ p * a⁻¹ = l1 ^ p ↔ ∃ r : ℤ, a = l1 ^ r := by
  refine ⟨fun h => ?_, ?_⟩
  · have h1 : a ∈ Subgroup.centralizer {l1} :=
      Subgroup.mem_centralizer_singleton_iff.2 (mul_inv_eq_iff_eq_mul.1 (conj_eq_of_conj_zpow hp h))
    rw [show l1 = FreeGroup.of 1 from rfl, FreeGroup.centralizer_of] at h1
    exact h1.imp fun _ => Eq.symm
  · rintro ⟨r, rfl⟩
    group

variable {u : Pi03 →* Pi03} {p : ℤ} {g h : Pi03}

/-- The relation `u v = int(g) v u` between an endomorphism `u` and an automorphism `v`. -/
def CommUpTo (u : Pi03 →* Pi03) (v : MulAut Pi03) (g : Pi03) : Prop :=
  ∀ x, u (v x) = g * v (u x) * g⁻¹

/-- It is enough to check it on two generators. -/
theorem commUpTo_iff {v : MulAut Pi03} :
    CommUpTo u v g ↔ u (v l0) = g * v (u l0) * g⁻¹ ∧ u (v l1) = g * v (u l1) * g⁻¹ :=
  ⟨fun h => ⟨h l0, h l1⟩, fun h x => DFunLike.congr_fun (hom_ext (f := u.comp v.toMonoidHom)
    (g := (inn g).toMonoidHom.comp (v.toMonoidHom.comp u)) h.1 h.2) x⟩

/-- P. 7: if `u(l₀) = l₀ᵖ`, then `u ρ = int(g) ρ u` if and only if `u(l₁) = int(g)(l₁ᵖ)` and
`u(l_∞) = int(g ρ(g))(l_∞ᵖ)`. Discrete case. -/
@[montpellier "145, 7"]
theorem comm_rho_iff (h0 : u l0 = l0 ^ p) :
    CommUpTo u rho g ↔ u l1 = g * l1 ^ p * g⁻¹ ∧
      u lInf = g * rho g * lInf ^ p * (g * rho g)⁻¹ := by
  obtain ⟨-, r0, r1, -⟩ := rho_pow_three
  rw [commUpTo_iff, r0, r1, h0, map_zpow, r0]
  refine and_congr_right fun h1 => ?_
  rw [h1, map_mul, map_mul, map_inv, map_zpow, r1]
  simp only [mul_inv_rev, mul_assoc]

/-- P. 7: for given `p` and `g`, there is an endomorphism `u` with `u(l₀) = l₀ᵖ` and
`u ρ = int(g) ρ u` if and only if the boxed relation
`l₀ᵖ · int(g)(l₁ᵖ) · int(g ρ(g))(l_∞ᵖ) = 1` holds, and then it is unique. Discrete case. -/
@[montpellier "145, 7"]
theorem existsUnique_comm_rho (p : ℤ) (g : Pi03) :
    (∃! u : Pi03 →* Pi03, u l0 = l0 ^ p ∧ CommUpTo u rho g) ↔
      l0 ^ p * (g * l1 ^ p * g⁻¹) * (g * rho g * lInf ^ p * (g * rho g)⁻¹) = 1 := by
  refine ⟨?_, fun h => ⟨endo (l0 ^ p) (g * l1 ^ p * g⁻¹), ⟨endo_l0 _ _, ?_⟩, ?_⟩⟩
  · rintro ⟨u, ⟨h0, h1⟩, -⟩
    obtain ⟨h2, h3⟩ := (comm_rho_iff h0).1 h1
    rw [← h0, ← h2, ← h3, ← map_mul, ← map_mul, l0_mul_l1_mul_lInf, map_one]
  · refine (comm_rho_iff (endo_l0 _ _)).2 ⟨endo_l1 _ _, ?_⟩
    rw [endo_lInf]
    exact inv_eq_of_mul_eq_one_right h
  · rintro u ⟨h0, h1⟩
    exact hom_ext (h0.trans (endo_l0 _ _).symm)
      (((comm_rho_iff h0).1 h1).1.trans (endo_l1 _ _).symm)

/-- P. 7: if `u` is replaced by `int(l₀^α) u`, then `g` is replaced by `l₀^α g l₁^{-α}`. -/
@[montpellier "145, 7"]
theorem comm_rho_conj (h : CommUpTo u rho g) (α : ℤ) :
    CommUpTo ((inn (l0 ^ α)).toMonoidHom.comp u) rho (l0 ^ α * g * l1 ^ (-α)) := by
  intro x
  change l0 ^ α * u (rho x) * (l0 ^ α)⁻¹ = _ * rho (l0 ^ α * u x * (l0 ^ α)⁻¹) * _
  rw [h x, map_mul, map_mul, map_inv, map_zpow, rho_pow_three.2.1]
  group

/-- P. 8: let `u(l₀) = l₀ᵖ` and `u(l₁) = int(g)(l₁ᵖ)` with `p ≠ 0`. Then `u σ_∞ = int(h) σ_∞ u` if
and only if `h = g l₁^q` for some `q`, and `g l₁^q σ_∞(g)` is a power of `l₀`. Discrete case. -/
@[montpellier "145, 8"]
theorem comm_sInf_iff (hp : p ≠ 0) (h0 : u l0 = l0 ^ p) (h1 : u l1 = g * l1 ^ p * g⁻¹) :
    CommUpTo u sInf h ↔ ∃ q r : ℤ, h = g * l1 ^ q ∧ g * l1 ^ q * sInf g = l0 ^ r := by
  have s0 : sInf l0 = l1 := by decide
  have s1 : sInf l1 = l0 := by decide
  rw [commUpTo_iff, s0, s1, h0, h1, map_mul, map_mul, map_inv, map_zpow, map_zpow, s0, s1]
  have e0 : g * l1 ^ p * g⁻¹ = h * l1 ^ p * h⁻¹ ↔ ∃ q : ℤ, h = g * l1 ^ q := by
    have h2 := conj_l1_zpow_iff (a := g⁻¹ * h) hp
    simp only [inv_mul_eq_iff_eq_mul] at h2
    rw [← h2]
    refine ⟨fun h3 => ?_, fun h3 => ?_⟩
    · calc g⁻¹ * h * l1 ^ p * (g⁻¹ * h)⁻¹ = g⁻¹ * (h * l1 ^ p * h⁻¹) * g := by group
        _ = l1 ^ p := by rw [← h3]; group
    · calc g * l1 ^ p * g⁻¹ = g * (g⁻¹ * h * l1 ^ p * (g⁻¹ * h)⁻¹) * g⁻¹ := by rw [h3]
        _ = _ := by group
  have e1 : l0 ^ p = h * (sInf g * l0 ^ p * (sInf g)⁻¹) * h⁻¹ ↔ ∃ r : ℤ, h * sInf g = l0 ^ r := by
    rw [← conj_l0_zpow_iff hp, eq_comm]
    simp only [mul_inv_rev, mul_assoc]
  rw [e0, e1]
  constructor
  · rintro ⟨⟨q, rfl⟩, r, hr⟩
    exact ⟨q, r, rfl, hr⟩
  · rintro ⟨q, r, rfl, hr⟩
    exact ⟨⟨q, rfl⟩, r, hr⟩

/-- P. 9: the boxed relation `g l₁^q σ_∞(g) = l₀^r` keeps the same `(q, r)` if `g` is replaced by
`l₀^α g l₁^{-α}`. -/
@[montpellier "145, 9"]
theorem rel_conj_iff (g : Pi03) (α q r : ℤ) :
    l0 ^ α * g * l1 ^ (-α) * l1 ^ q * sInf (l0 ^ α * g * l1 ^ (-α)) = l0 ^ r ↔
      g * l1 ^ q * sInf g = l0 ^ r := by
  have h : l0 ^ α * g * l1 ^ (-α) * l1 ^ q * sInf (l0 ^ α * g * l1 ^ (-α)) =
      l0 ^ α * (g * l1 ^ q * sInf g) * (l0 ^ α)⁻¹ := by
    rw [map_mul, map_mul, map_zpow, map_zpow, show sInf l0 = l1 by decide,
      show sInf l1 = l0 by decide]
    group
  rw [h, mul_inv_eq_iff_eq_mul]
  refine ⟨fun h1 => mul_left_cancel (h1.trans ?_), fun h1 => ?_⟩
  · group
  · rw [h1]
    group

/-- P. 9: for `τ`, where `g = l₁`, the relation holds for `q = -1`, `r = 1` only. -/
@[montpellier "145, 9"]
theorem rel_t_iff (q r : ℤ) : l1 * l1 ^ q * sInf l1 = l0 ^ r ↔ q = -1 ∧ r = 1 := by
  rw [show sInf l1 = l0 by decide]
  constructor
  · intro h
    have h0 := congrArg ab0 h
    have h1 := congrArg ab1 h
    simp only [ab0_mul, ab0_zpow, ab0_l0, ab0_l1, ab1_mul, ab1_zpow, ab1_l0, ab1_l1] at h0 h1
    exact ⟨by lia, by lia⟩
  · rintro ⟨rfl, rfl⟩
    group

/-- P. 9, margin: in the relation of the page, `q = -r`, as one sees in the abelianised group. -/
@[montpellier "145, 9"]
theorem rel_exponents {q r : ℤ} (h : g * l1 ^ q * sInf g = l0 ^ r) : r = -q := by
  have h0 := congrArg ab0 h
  have h1 := congrArg ab1 h
  simp only [ab0_mul, ab0_zpow, ab0_l0, ab0_l1, ab1_mul, ab1_zpow, ab1_l0, ab1_l1, ab_sInf] at h0 h1
  lia

/-- P. 9, margin, and p. 11: the condition is `σ_∞(g⁻¹) = l₀^β g l₁^β` for some `β`; here
`β = q = -r`. On the page `q, r ∈ ℤ̂` (a star after `ℤ̂` is blotted out): `q = r = 0` for `g = 1`,
the case of the identity. -/
@[montpellier "145, 9, 11"]
theorem rel_iff (g : Pi03) :
    (∃ q r : ℤ, g * l1 ^ q * sInf g = l0 ^ r) ↔ ∃ β : ℤ, sInf g⁻¹ = l0 ^ β * g * l1 ^ β := by
  constructor
  · rintro ⟨q, r, h⟩
    obtain rfl := rel_exponents h
    refine ⟨q, ?_⟩
    rw [map_inv, inv_eq_iff_mul_eq_one, mul_eq_one_iff_eq_inv, eq_comm, inv_eq_iff_mul_eq_one,
      mul_assoc, mul_assoc, ← mul_assoc g, h]
    group
  · rintro ⟨β, h⟩
    refine ⟨β, -β, ?_⟩
    rw [map_inv, inv_eq_iff_eq_inv] at h
    rw [h]
    group

/-- P. 11: `β` is determined by `g`. -/
@[montpellier "145, 11"]
theorem beta_unique {β β' : ℤ} (h : sInf g⁻¹ = l0 ^ β * g * l1 ^ β)
    (h' : sInf g⁻¹ = l0 ^ β' * g * l1 ^ β') : β = β' := by
  have h0 := congrArg ab0 (h.symm.trans h')
  simp only [ab0_mul, ab0_zpow, ab0_l0, ab0_l1] at h0
  lia

end Grothendieck.Folder145
