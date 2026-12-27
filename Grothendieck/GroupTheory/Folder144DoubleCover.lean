/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.GroupTheory.Folder140_1GammaTwo
public import Grothendieck.GroupTheory.Folder144Amalgam
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Grothendieck.Attr

/-!
# Folder 144, pages 102 to 114: the double cover `z ↦ (2z - 1)²` and `Π_{0,3}`

The symmetry `z ↦ 1 - z` of the projective line has the quotient `g(z) = (2z - 1)²`, which is
ramified over `0` and `∞`. The pages describe the subgroup `π'` of index two of `Π_{0,3}` which
corresponds to it, its four generators, and look for the homomorphisms from `Π_{0,3}` to
`Π_{0,3}·{1, σ_∞}` which extend given homomorphisms `π' → Π_{0,3}`.

* Page 102: `page102_det`, `page102_roots`; `gq`, `gq_symm`, `gq_eq_iff`, `gq_values`.
* Page 104: `page104_jbar`, `lam104`, `page104_lam`.
* Page 106: `sgn106`, `coverEquiv`: `π'` is free on `λ₀`, `λ_{1/2}`, `λ₁`; `page106`: the
  homomorphism `ψ̂`, and `page106_restrict`, `page106_surjective`.
* Page 108: `page108_1`, `page108_2`: when `ψ̂` commutes with an automorphism;
  `page108_centraliser`: the centraliser of `σ_∞` in `SL(2, ℤ)`, modulo sign.
* Page 110: `page110`, `page110_ker`: the homomorphisms to `ℤ/4`.
* Page 112: `page112`, `page112_no_hom`: the values tried there do not satisfy the relation, as
  the page itself concludes; `page112_fails`: the product is `ρ`, not `ρ⁻¹σ_∞`.
* Page 114: `page114_first`, `page114_first_fails`: `(l₁ε₀)⁻¹` is `ρσ_∞ρ⁻¹`, not `σ_∞ρ⁻¹`;
  `page114`, `page114_restrict`; `sl12Equiv`, `sl12QuotEquiv`.

**Discrete case.** The pages are about profinite groups; here `Π_{0,3}` is the discrete group, free
on `l₀`, `l₁`, with `l_∞ = (l₁l₀)⁻¹`. The group which contains `σ_∞` and `ρ` is any group with two
elements such that `σ_∞² = ρ³ = 1`. The identification of `π'` with a fundamental group is not
formalised, nor are the last lines of p. 110 (the group `Autext(π'')`, `M_{0,3}`, `N'_{1,1}`).

On p. 104, `(-2j̄ + 1)²` is followed by `4(j̄² - j̄)`, where a `+ 1` is missing; the next line of
the page, which is `page104_jbar`, has it.

## References

* A. Grothendieck, folder 144, pp. 102-114, transcription `transcripts/144/batch-06.fr.tex`. The
  facsimile was read.
-/

@[expose] public noncomputable section

namespace Grothendieck.Folder144.DoubleCover

open Matrix (SpecialLinearGroup)
open scoped MatrixGroups

/-! ### Pages 102 and 104: the map `g` -/

/-- P. 102: the characteristic polynomial of `(1, -1; 1, 0)` is `λ² - λ + 1`. -/
@[montpellier "144, 102"]
theorem page102_det {K : Type*} [CommRing K] (c : K) :
    (!![(1 : K), -1; 1, 0] - c • 1).det = c ^ 2 - c + 1 := by
  rw [Matrix.det_fin_two]
  simp
  ring

/-- P. 102: its roots are the primitive sixth roots of `1`. The characteristic does not divide `6`,
which the page does not say, being about `ℂ`. -/
@[montpellier "144, 102"]
theorem page102_roots {K : Type*} [Field K] (h : (6 : K) ≠ 0) (c : K) :
    c ^ 2 - c + 1 = 0 ↔ IsPrimitiveRoot c 6 := by
  have : NeZero ((6 : ℕ) : K) := ⟨by exact_mod_cast h⟩
  rw [← Polynomial.isRoot_cyclotomic_iff, Polynomial.cyclotomic_six]
  simp

section MapG

variable {K : Type*} [Field K]

/-- P. 102: `g(z) = (2z - 1)²`. -/
@[montpellier "144, 102"]
def gq (z : K) : K := (2 * z - 1) ^ 2

/-- P. 102: `g(1 - z) = (1 - 2z)² = g(z)`. -/
@[montpellier "144, 102"]
theorem gq_symm (z : K) : gq (1 - z) = (1 - 2 * z) ^ 2 ∧ gq (1 - z) = gq z := by
  constructor <;> (unfold gq; ring)

/-- The fibres of `g` are the orbits of `z ↦ 1 - z`. -/
theorem gq_eq_iff (h : (2 : K) ≠ 0) (z w : K) : gq z = gq w ↔ z = w ∨ z = 1 - w := by
  unfold gq
  rw [sq_eq_sq_iff_eq_or_eq_neg]
  refine or_congr ⟨fun e => mul_left_cancel₀ h (by linear_combination e), fun e => by rw [e]⟩
    ⟨fun e => mul_left_cancel₀ h (by linear_combination e), fun e => by rw [e]; ring⟩

/-- P. 102: over `0` the only point is `1/2`; over `1` the points are `0` and `1`. -/
@[montpellier "144, 102"]
theorem gq_values (h : (2 : K) ≠ 0) (z : K) :
    (gq z = 0 ↔ z = 1 / 2) ∧ (gq z = 1 ↔ z = 0 ∨ z = 1) := by
  constructor
  · rw [gq, sq_eq_zero_iff, sub_eq_zero, eq_div_iff h, mul_comm]
  · have h0 : gq (0 : K) = 1 := by unfold gq; ring
    have h1 := gq_eq_iff h z 0
    rwa [h0, sub_zero] at h1

/-- P. 104: if `j̄² - j̄ + 1 = 0` then `(2j̄ - 1)² = 4(j̄² - j̄) + 1 = -3`. -/
@[montpellier "144, 104"]
theorem page104_jbar {j : K} (h : j ^ 2 - j + 1 = 0) :
    gq j = 4 * (j ^ 2 - j) + 1 ∧ gq j = -3 := by
  unfold gq
  exact ⟨by ring, by linear_combination 4 * h⟩

end MapG

/-- P. 104: `(2x - 1 + 2iy)² = (2x - 1)² - 4y² + 4iy(2x - 1)`; hence `g(z)` is a real number `≤ 0`
exactly on the line `x = 1/2`, and is real exactly on the two lines `y = 0`, `x = 1/2`. -/
@[montpellier "144, 104"]
theorem page104_real (x y : ℝ) :
    gq (x + y * Complex.I) = ((2 * x - 1) ^ 2 - 4 * y ^ 2 : ℝ) + (4 * y * (2 * x - 1) : ℝ) *
      Complex.I ∧ ((gq (x + y * Complex.I)).im = 0 ↔ y = 0 ∨ x = 1 / 2) := by
  have h : gq (x + y * Complex.I) = ((2 * x - 1) ^ 2 - 4 * y ^ 2 : ℝ) +
      (4 * y * (2 * x - 1) : ℝ) * Complex.I := by
    unfold gq
    push_cast
    linear_combination (4 * (y : ℂ) ^ 2) * Complex.I_sq
  refine ⟨h, ?_⟩
  rw [h, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im, zero_add, mul_one,
    mul_eq_zero, mul_eq_zero]
  constructor
  · rintro ((h | h) | h)
    · norm_num at h
    · exact .inl h
    · exact .inr (by linarith)
  · rintro (h | h)
    · exact .inl (.inr h)
    · exact .inr (by rw [h]; norm_num)

/-! ### Pages 104 and 106: the subgroup `π'` -/

/-- `Π_{0,3}`, free on `l₀` and `l₁`. -/
abbrev Pi3 : Type := FreeGroup Bool

/-- `l₀`. -/
def l0 : Pi3 := .of false

/-- `l₁`. -/
def l1 : Pi3 := .of true

/-- `l_∞`, defined by the relation `l₁l₀l_∞ = 1` of p. 104. -/
@[montpellier "144, 104"]
def lInf : Pi3 := (l1 * l0)⁻¹

theorem l_relation : l1 * l0 * lInf = 1 := mul_inv_cancel _

/-- P. 104: `λ₀ = l₀⁻¹l₁l₀`, `λ_{1/2} = l₀²`, `λ₁ = l₁`; the generators `0`, `1`, `2` of the group
on the left are `λ₀`, `λ_{1/2}`, `λ₁`. -/
@[montpellier "144, 104"]
def lam104 : FreeGroup (Fin 3) →* Pi3 := FreeGroup.lift ![l0⁻¹ * l1 * l0, l0 ^ 2, l1]

lemma lam104_apply : lam104 (.of 0) = l0⁻¹ * l1 * l0 ∧ lam104 (.of 1) = l0 ^ 2 ∧
    lam104 (.of 2) = l1 :=
  ⟨FreeGroup.lift_apply_of, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of⟩

/-- P. 104: `λ₀ = (l_∞²l₁l₀²)⁻¹ = l₀⁻²l₁⁻¹l_∞⁻² = l₀⁻¹l_∞⁻¹ = l₀⁻¹l₁l₀ = (l_∞l₀)⁻¹`; the first
equality is the relation `λ_∞λ₁λ_{1/2}λ₀ = 1`, with `λ_∞ = l_∞²`, written `l_∞l₁l_{1/2}l₀ = 1` on
p. 102. -/
@[montpellier "144, 104", montpellier "144, 102"]
theorem page104_lam : lInf ^ 2 * l1 * l0 ^ 2 * (l0⁻¹ * l1 * l0) = 1 ∧
    l0 ^ (-2 : ℤ) * l1⁻¹ * lInf ^ (-2 : ℤ) = l0⁻¹ * l1 * l0 ∧ l0⁻¹ * lInf⁻¹ = l0⁻¹ * l1 * l0 ∧
    (lInf * l0)⁻¹ = l0⁻¹ * l1 * l0 := by
  have e : lInf = l0⁻¹ * l1⁻¹ := mul_inv_rev _ _
  have e2 : lInf ^ (-2 : ℤ) = l1 * l0 * (l1 * l0) := by
    rw [zpow_neg, ← inv_zpow, lInf, inv_inv]
    rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e, sq, sq]
    group
  · rw [e2, zpow_neg, zpow_two]
    group
  · rw [e]
    group
  · rw [e]
    group

/-- P. 102 and 106: the homomorphism `Π_{0,3} → {±1}` with `l₀, l_∞ ↦ -1`, `l₁ ↦ 1`. -/
@[montpellier "144, 106", montpellier "144, 102"]
def sgn106 : Pi3 →* ℤˣ := FreeGroup.lift fun b => cond b 1 (-1)

@[montpellier "144, 106", montpellier "144, 102"]
theorem sgn106_apply : sgn106 l0 = -1 ∧ sgn106 l1 = 1 ∧ sgn106 lInf = -1 := by
  have h0 : sgn106 l0 = -1 := FreeGroup.lift_apply_of
  have h1 : sgn106 l1 = 1 := FreeGroup.lift_apply_of
  refine ⟨h0, h1, ?_⟩
  rw [lInf, map_inv, map_mul, h0, h1]
  rfl

/-- The action of `Π_{0,3}` on the two sheets of the cover, with values in the free group on
`λ₀`, `λ_{1/2}`, `λ₁`. -/
def sheets : Pi3 →* Equiv.Perm (FreeGroup (Fin 3) × Bool) :=
  FreeGroup.lift fun b => cond b
    { toFun := fun p => (cond p.2 (.of 0) (.of 2) * p.1, p.2)
      invFun := fun p => ((cond p.2 (.of 0) (.of 2))⁻¹ * p.1, p.2)
      left_inv := fun p => Prod.ext (inv_mul_cancel_left _ _) rfl
      right_inv := fun p => Prod.ext (mul_inv_cancel_left _ _) rfl }
    { toFun := fun p => (cond p.2 (.of 1) 1 * p.1, !p.2)
      invFun := fun p => ((cond p.2 1 (.of 1))⁻¹ * p.1, !p.2)
      left_inv := fun ⟨p, b⟩ => by cases b <;> simp
      right_inv := fun ⟨p, b⟩ => by cases b <;> simp }

lemma sheets_l0 (x : FreeGroup (Fin 3)) : sheets l0 (x, false) = (x, true) ∧
    sheets l0 (x, true) = (.of 1 * x, false) := by
  constructor
  · change (1 * x, true) = _
    rw [one_mul]
  · rfl

lemma sheets_l1 (x : FreeGroup (Fin 3)) : sheets l1 (x, false) = (.of 2 * x, false) ∧
    sheets l1 (x, true) = (.of 0 * x, true) := ⟨rfl, rfl⟩

lemma sheets_lam (w x : FreeGroup (Fin 3)) :
    sheets (lam104 w) (x, false) = (w * x, false) := by
  induction w using FreeGroup.induction_on generalizing x with
  | one => rw [map_one, map_one, one_mul]; rfl
  | of i =>
    fin_cases i
    · change sheets (l0⁻¹ * l1 * l0) (x, false) = _
      rw [map_mul, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, (sheets_l0 x).1,
        (sheets_l1 x).2, map_inv, Equiv.Perm.inv_eq_iff_eq]
      exact (sheets_l0 _).1.symm
    · change sheets (l0 ^ 2) (x, false) = _
      rw [sq, map_mul, Equiv.Perm.mul_apply, (sheets_l0 x).1]
      exact (sheets_l0 x).2
    · exact (sheets_l1 x).1
  | inv_of i ih =>
    rw [map_inv, map_inv, Equiv.Perm.inv_eq_iff_eq, ih, mul_inv_cancel_left]
  | mul v w hv hw => rw [map_mul, map_mul, Equiv.Perm.mul_apply, hw, hv, mul_assoc]

theorem lam104_injective : Function.Injective lam104 := fun v w h => by
  have h1 := sheets_lam v 1
  rw [h, sheets_lam, mul_one, mul_one] at h1
  exact (Prod.ext_iff.1 h1).1.symm

/-- Every element of `Π_{0,3}` is in `π'` or in `l₀π'`. -/
lemma exists_lam (g : Pi3) : (∃ w, g = lam104 w) ∨ ∃ w, g = l0 * lam104 w := by
  obtain ⟨a0, a1, a2⟩ := lam104_apply
  have hg : g ∈ Subgroup.closure (Set.range (FreeGroup.of : Bool → Pi3)) := by
    rw [FreeGroup.closure_range_of]
    trivial
  induction hg using Subgroup.closure_induction_left with
  | one => exact .inl ⟨1, (map_one _).symm⟩
  | mul_left x hx y _ ih =>
    obtain ⟨b, rfl⟩ := hx
    cases b with
    | false =>
      change (∃ w, l0 * y = _) ∨ ∃ w, l0 * y = _
      rcases ih with ⟨w, rfl⟩ | ⟨w, rfl⟩
      · exact .inr ⟨w, rfl⟩
      · exact .inl ⟨.of 1 * w, by rw [map_mul, a1, sq, mul_assoc]⟩
    | true =>
      change (∃ w, l1 * y = _) ∨ ∃ w, l1 * y = _
      rcases ih with ⟨w, rfl⟩ | ⟨w, rfl⟩
      · exact .inl ⟨.of 2 * w, by rw [map_mul, a2]⟩
      · exact .inr ⟨.of 0 * w, by rw [map_mul, a0]; group⟩
  | inv_mul_cancel x hx y _ ih =>
    obtain ⟨b, rfl⟩ := hx
    cases b with
    | false =>
      change (∃ w, l0⁻¹ * y = _) ∨ ∃ w, l0⁻¹ * y = _
      rcases ih with ⟨w, rfl⟩ | ⟨w, rfl⟩
      · exact .inr ⟨(.of 1)⁻¹ * w, by rw [map_mul, map_inv, a1, sq]; group⟩
      · exact .inl ⟨w, inv_mul_cancel_left _ _⟩
    | true =>
      change (∃ w, l1⁻¹ * y = _) ∨ ∃ w, l1⁻¹ * y = _
      rcases ih with ⟨w, rfl⟩ | ⟨w, rfl⟩
      · exact .inl ⟨(.of 2)⁻¹ * w, by rw [map_mul, map_inv, a2]⟩
      · exact .inr ⟨(.of 0)⁻¹ * w, by rw [map_mul, map_inv, a0]; group⟩

/-- P. 106: `π'` is the kernel of `Π_{0,3} → {±1}`. -/
@[montpellier "144, 106"]
theorem range_lam104 : lam104.range = sgn106.ker := by
  obtain ⟨a0, a1, a2⟩ := lam104_apply
  obtain ⟨s0, s1, -⟩ := sgn106_apply
  have h : ∀ w, sgn106 (lam104 w) = 1 := fun w => by
    have : sgn106.comp lam104 = 1 := FreeGroup.ext_hom _ _ fun i => by
      fin_cases i
      · change sgn106 (lam104 (.of 0)) = 1
        rw [a0, map_mul, map_mul, map_inv, s0, s1]; rfl
      · change sgn106 (lam104 (.of 1)) = 1
        rw [a1, map_pow, s0]; rfl
      · change sgn106 (lam104 (.of 2)) = 1
        rw [a2, s1]
    exact DFunLike.congr_fun this w
  apply le_antisymm
  · rintro _ ⟨w, rfl⟩
    exact h w
  · intro g hg
    rcases exists_lam g with ⟨w, rfl⟩ | ⟨w, rfl⟩
    · exact ⟨w, rfl⟩
    · have h1 : sgn106 (l0 * lam104 w) = 1 := hg
      rw [map_mul, h, s0] at h1
      exact absurd h1 (by decide)

/-- P. 106: `π'` is free on `λ₀`, `λ_{1/2}`, `λ₁`; the page says « engendré par » these and `λ_∞`,
with the relation of `page104_lam`. -/
@[montpellier "144, 106"]
def coverEquiv : FreeGroup (Fin 3) ≃* sgn106.ker :=
  (MonoidHom.ofInjective lam104_injective).trans (MulEquiv.subgroupCongr range_lam104)

theorem coverEquiv_apply (w : FreeGroup (Fin 3)) : (coverEquiv w).val = lam104 w := rfl

/-! ### Pages 106, 112 and 114: the homomorphisms `ψ̂` -/

section Psi

variable {G : Type*} [Group G] (ρ σ : G)

/-- P. 106: `ε₀ = σ_∞ρ`, `ε₁ = ρσ_∞`, `ε_∞ = ρ⁻¹σ_∞ρ⁻¹`; the index `2` is `∞`. -/
@[montpellier "144, 106", montpellier "144, 112"]
def eps106 : Fin 3 → G := ![σ * ρ, ρ * σ, ρ⁻¹ * σ * ρ⁻¹]

/-- The homomorphism from `Π_{0,3}` with given values on `l₀` and `l₁`. -/
def homPi (a b : G) : Pi3 →* G := FreeGroup.lift fun c => cond c b a

lemma homPi_apply (a b : G) : homPi a b l0 = a ∧ homPi a b l1 = b ∧
    homPi a b lInf = (b * a)⁻¹ := by
  have h0 : homPi a b l0 = a := FreeGroup.lift_apply_of
  have h1 : homPi a b l1 = b := FreeGroup.lift_apply_of
  exact ⟨h0, h1, by rw [lInf, map_inv, map_mul, h0, h1]⟩

/-- P. 106: `ψ̂`, with `l₀ ↦ σ_∞`, `l₁ ↦ l₁ = ε₁²`. -/
@[montpellier "144, 106"]
def psi106 : Pi3 →* G := homPi σ (eps106 ρ σ 1 ^ 2)

/-- P. 114: `ψ̂_∞`, with `l₀ ↦ ε_∞`, `l₁ ↦ l₀ = ε₀²`. -/
@[montpellier "144, 114"]
def psi114 : Pi3 →* G := homPi (eps106 ρ σ 2) (eps106 ρ σ 0 ^ 2)

variable {ρ σ}

lemma inv_of_sq (h : σ ^ 2 = 1) : σ⁻¹ = σ := inv_eq_of_mul_eq_one_left (by rw [← sq, h])

lemma sq_mul_cancel (h : σ ^ 2 = 1) (x : G) : σ * (σ * x) = x := by
  rw [← mul_assoc, ← sq, h, one_mul]

/-- P. 106: `ε_∞l₁σ_∞ = ε_∞ε₁²σ_∞ = 1`, so that `ψ̂(l_∞) = ε_∞`. Only `σ_∞² = 1` is needed. -/
@[montpellier "144, 106"]
theorem page106 (h : σ ^ 2 = 1) : eps106 ρ σ 2 * eps106 ρ σ 1 ^ 2 * σ = 1 ∧
    psi106 ρ σ l0 = σ ∧ psi106 ρ σ l1 = eps106 ρ σ 1 ^ 2 ∧ psi106 ρ σ lInf = eps106 ρ σ 2 := by
  have h1 : eps106 ρ σ 2 * eps106 ρ σ 1 ^ 2 * σ = 1 := by
    change ρ⁻¹ * σ * ρ⁻¹ * (ρ * σ) ^ 2 * σ = 1
    simp only [sq, mul_assoc, inv_mul_cancel_left, sq_mul_cancel h]
    rw [← sq, h]
  obtain ⟨a, b, c⟩ := homPi_apply σ (eps106 ρ σ 1 ^ 2)
  refine ⟨h1, a, b, c.trans ?_⟩
  rw [inv_eq_iff_mul_eq_one]
  rw [mul_assoc] at h1
  exact mul_eq_one_comm.1 h1

/-- P. 106: on `π'`, `ψ̂` is `λ₀ ↦ l₀`, `λ_{1/2} ↦ 1`, `λ₁ ↦ l₁`, `λ_∞ ↦ l_∞`, where
`l_i = ε_i²`. -/
@[montpellier "144, 106"]
theorem page106_restrict (h : σ ^ 2 = 1) :
    psi106 ρ σ (l0⁻¹ * l1 * l0) = eps106 ρ σ 0 ^ 2 ∧ psi106 ρ σ (l0 ^ 2) = 1 ∧
    psi106 ρ σ l1 = eps106 ρ σ 1 ^ 2 ∧ psi106 ρ σ (lInf ^ 2) = eps106 ρ σ 2 ^ 2 := by
  obtain ⟨-, a, b, c⟩ := page106 (ρ := ρ) h
  refine ⟨?_, by rw [map_pow, a, h], b, by rw [map_pow, c]⟩
  rw [map_mul, map_mul, map_inv, a, b, inv_of_sq h]
  change σ * (ρ * σ) ^ 2 * σ = (σ * ρ) ^ 2
  simp only [sq, mul_assoc]
  rw [← sq σ, h, mul_one]

/-- P. 106: `π' → Π_{0,3}` is an epimorphism: the image of `π'` by `ψ̂` is the subgroup generated by
`l₀`, `l₁`, `l_∞`. -/
@[montpellier "144, 106"]
theorem page106_surjective (h : σ ^ 2 = 1) : sgn106.ker.map (psi106 ρ σ) =
    Subgroup.closure (Set.range fun i => eps106 ρ σ i ^ 2) := by
  obtain ⟨r0, r1, r2, r3⟩ := page106_restrict (ρ := ρ) h
  obtain ⟨a0, a1, a2⟩ := lam104_apply
  let C := Subgroup.closure (Set.range fun i => eps106 ρ σ i ^ 2)
  apply le_antisymm
  · rw [← range_lam104, MonoidHom.map_range, MonoidHom.range_eq_map,
      ← FreeGroup.closure_range_of, Subgroup.map_le_iff_le_comap, Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    change psi106 ρ σ (lam104 (.of i)) ∈ C
    fin_cases i
    · change psi106 ρ σ (lam104 (.of 0)) ∈ C
      rw [a0, r0]
      exact Subgroup.subset_closure ⟨0, rfl⟩
    · change psi106 ρ σ (lam104 (.of 1)) ∈ C
      rw [a1, r1]
      exact one_mem _
    · change psi106 ρ σ (lam104 (.of 2)) ∈ C
      rw [a2, r2]
      exact Subgroup.subset_closure ⟨1, rfl⟩
  · rw [Subgroup.closure_le]
    obtain ⟨s0, s1, s2⟩ := sgn106_apply
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · refine ⟨l0⁻¹ * l1 * l0, ?_, r0⟩
      change sgn106 _ = 1
      rw [map_mul, map_mul, map_inv, s0, s1]
      rfl
    · exact ⟨l1, s1, r2⟩
    · refine ⟨lInf ^ 2, ?_, r3⟩
      change sgn106 _ = 1
      rw [map_pow, s2]
      rfl

/-- P. 112: for the values `l₀ ↦ ε₀`, `l₁ ↦ l₁`, `l_∞ ↦ ε_∞` tried there, `ε_∞l₁ε₀ = ρ`; so they do
not define a homomorphism, unless `ρ = 1`. The page rejects them too, but with the value `ρ⁻¹σ_∞`,
see `page112_fails`. -/
@[montpellier "144, 112"]
theorem page112 (h : σ ^ 2 = 1) :
    eps106 ρ σ 2 * eps106 ρ σ 1 ^ 2 * eps106 ρ σ 0 = ρ := by
  have h1 := (page106 (ρ := ρ) h).1
  rw [mul_eq_one_iff_eq_inv, inv_of_sq h] at h1
  rw [h1]
  exact sq_mul_cancel h ρ

/-- P. 112: the value `ρ⁻¹σ_∞` which the page gives for `ε_∞l₁ε₀` is right only if `ρ = σ_∞ = 1`. -/
theorem page112_fails (h : σ ^ 2 = 1) (h' : ρ ^ 3 = 1) :
    eps106 ρ σ 2 * eps106 ρ σ 1 ^ 2 * eps106 ρ σ 0 = ρ⁻¹ * σ ↔ ρ = 1 ∧ σ = 1 := by
  rw [page112 h, eq_inv_mul_iff_mul_eq]
  constructor
  · intro e
    have h1 : ρ = 1 := by
      have h2 : ρ ^ 4 = 1 := by rw [show 4 = 2 * 2 from rfl, pow_mul, sq ρ, e, h]
      rwa [pow_succ, h', one_mul] at h2
    exact ⟨h1, by rw [← e, h1, one_mul]⟩
  · rintro ⟨rfl, rfl⟩
    exact one_mul 1

/-- P. 112: the values wanted there on `π'`, `λ₀ ↦ 1` and `λ₁ ↦ l₁`, are those of no homomorphism
defined on `Π_{0,3}`, as `λ₀` and `λ₁` are conjugate. This argument is ours. -/
theorem page112_no_hom (f : Pi3 →* G) (h : f (l0⁻¹ * l1 * l0) = 1) : f l1 = 1 := by
  rw [map_mul, map_mul, map_inv, mul_eq_one_iff_eq_inv, mul_eq_left] at h
  exact h

/-- P. 114: `(l₁ε₀)⁻¹ = ρσ_∞ρ⁻¹`. The page has `σ_∞ρ⁻¹`: see `page114_first_fails`. -/
theorem page114_first (h : σ ^ 2 = 1) (h' : ρ ^ 3 = 1) :
    (eps106 ρ σ 1 ^ 2 * eps106 ρ σ 0)⁻¹ = ρ * σ * ρ⁻¹ := by
  have h2 : ρ⁻¹ = ρ * ρ := inv_eq_of_mul_eq_one_left (by rw [← h', pow_succ, sq])
  rw [inv_eq_iff_mul_eq_one, h2]
  change (ρ * σ) ^ 2 * (σ * ρ) * _ = 1
  simp only [sq, mul_assoc, sq_mul_cancel h]
  rw [← mul_assoc ρ ρ (ρ * _), ← mul_assoc (ρ * ρ), ← h2, inv_mul_cancel, one_mul,
    sq_mul_cancel h, mul_inv_cancel]

/-- P. 114: the value `σ_∞ρ⁻¹` which the page gives for `(l₁ε₀)⁻¹` is right only if `ρ = 1`. -/
theorem page114_first_fails (h : σ ^ 2 = 1) (h' : ρ ^ 3 = 1) :
    (eps106 ρ σ 1 ^ 2 * eps106 ρ σ 0)⁻¹ = σ * ρ⁻¹ ↔ ρ = 1 := by
  rw [page114_first h h', mul_left_inj, mul_eq_right]

/-- P. 114: `(l₀ε_∞)⁻¹ = σ_∞`, so that `ψ̂_∞(l_∞) = σ_∞`. -/
@[montpellier "144, 114"]
theorem page114 (h : σ ^ 2 = 1) : (eps106 ρ σ 0 ^ 2 * eps106 ρ σ 2)⁻¹ = σ ∧
    psi114 ρ σ l0 = eps106 ρ σ 2 ∧ psi114 ρ σ l1 = eps106 ρ σ 0 ^ 2 ∧ psi114 ρ σ lInf = σ := by
  have h1 : (eps106 ρ σ 0 ^ 2 * eps106 ρ σ 2)⁻¹ = σ := by
    rw [inv_eq_iff_eq_inv, inv_of_sq h]
    change (σ * ρ) ^ 2 * (ρ⁻¹ * σ * ρ⁻¹) = σ
    simp only [sq, mul_assoc, mul_inv_cancel_left, sq_mul_cancel h]
    rw [mul_inv_cancel, mul_one]
  obtain ⟨a, b, c⟩ := homPi_apply (eps106 ρ σ 2) (eps106 ρ σ 0 ^ 2)
  exact ⟨h1, a, b, c.trans h1⟩

/-- P. 114: on `π'`, `ψ̂_∞` is `λ₀ ↦ l₁`, `λ_{1/2} ↦ l_∞`, `λ₁ ↦ l₀`, `λ_∞ ↦ 1`. -/
@[montpellier "144, 114"]
theorem page114_restrict (h : σ ^ 2 = 1) :
    psi114 ρ σ (l0⁻¹ * l1 * l0) = eps106 ρ σ 1 ^ 2 ∧
    psi114 ρ σ (l0 ^ 2) = eps106 ρ σ 2 ^ 2 ∧ psi114 ρ σ l1 = eps106 ρ σ 0 ^ 2 ∧
    psi114 ρ σ (lInf ^ 2) = 1 := by
  obtain ⟨-, a, b, c⟩ := page114 (ρ := ρ) h
  refine ⟨?_, by rw [map_pow, a], b, by rw [map_pow, c, h]⟩
  rw [map_mul, map_mul, map_inv, a, b]
  change (ρ⁻¹ * σ * ρ⁻¹)⁻¹ * (σ * ρ) ^ 2 * (ρ⁻¹ * σ * ρ⁻¹) = (ρ * σ) ^ 2
  simp only [sq, mul_inv_rev, inv_inv, inv_of_sq h, mul_assoc, mul_inv_cancel_left,
    sq_mul_cancel h]
  rw [mul_inv_cancel, mul_one]

end Psi

/-! ### Page 108: the automorphisms with which `ψ̂` commutes -/

section Commutation

variable {G : Type*} [Group G]

/-- `int(a)(y) = int(b)(y)` if and only if `b⁻¹a` commutes with `y`. -/
lemma conj_eq_conj_iff (a b y : G) : a * y * a⁻¹ = b * y * b⁻¹ ↔ Commute (b⁻¹ * a) y := by
  rw [commute_iff_eq, mul_inv_eq_iff_eq_mul]
  constructor <;> intro h
  · rw [mul_assoc, h]
    group
  · rw [show a * y = b * (b⁻¹ * a * y) by group, h]
    group

/-- P. 108, 1): for `u(l₀) = int(g₀)(l₀^p)`, `p` odd, `ψ̂(l₀) = σ_∞` and `u(σ_∞) = σ_∞`, the
condition `ψ̂(u(l₀)) = u(ψ̂(l₀))` is that `ψ̂(g₀)` commutes with `σ_∞`. The endomorphism of the
target is written `U`; `p` is an integer, where the page has a profinite number. -/
@[montpellier "144, 108"]
theorem page108_1 {ψ : Pi3 →* G} {u : Pi3 →* Pi3} {U : G →* G} {σ : G} {g₀ : Pi3} {p : ℤ}
    (hσ : σ ^ 2 = 1) (hp : Odd p) (hu : u l0 = g₀ * l0 ^ p * g₀⁻¹) (hψ : ψ l0 = σ)
    (hU : U σ = σ) : ψ (u l0) = U (ψ l0) ↔ Commute (ψ g₀) σ := by
  have h1 : σ ^ p = σ := by
    obtain ⟨k, rfl⟩ := hp
    rw [zpow_add, zpow_mul, zpow_ofNat, hσ, one_zpow, one_mul, zpow_one]
  rw [hu, map_mul, map_mul, map_inv, map_zpow, hψ, hU, h1, mul_inv_eq_iff_eq_mul]
  rfl

/-- P. 108, 2) and 3): for `u(x) = int(g)(x^p)` and `u(ψ̂(x)) = int(g)(ψ̂(x)^p)`, the condition
`ψ̂(u(x)) = u(ψ̂(x))` is that `g⁻¹ψ̂(g)` commutes with `ψ̂(x)^p`; this is so if `ψ̂(g) = gψ̂(x)^β`,
as in 2), and if `ψ̂(g) = g`, as in 3). The inclusion of `Π_{0,3}` in the target is written `i`. -/
@[montpellier "144, 108"]
theorem page108_2 {ψ i : Pi3 →* G} {u : Pi3 →* Pi3} {U : G →* G} {x g : Pi3} {p : ℤ}
    (hu : u x = g * x ^ p * g⁻¹) (hU : U (ψ x) = i g * ψ x ^ p * (i g)⁻¹) :
    (ψ (u x) = U (ψ x) ↔ Commute ((i g)⁻¹ * ψ g) (ψ x ^ p)) ∧
    (∀ β : ℤ, ψ g = i g * ψ x ^ β → ψ (u x) = U (ψ x)) := by
  have h : ψ (u x) = U (ψ x) ↔ Commute ((i g)⁻¹ * ψ g) (ψ x ^ p) := by
    rw [hu, hU, map_mul, map_mul, map_inv, map_zpow, conj_eq_conj_iff]
  refine ⟨h, fun β hβ => h.2 ?_⟩
  rw [hβ, inv_mul_cancel_left]
  exact (Commute.refl _).zpow_zpow _ _

lemma sq_add_sq_eq_one {a b : ℤ} (h : a * a + b * b = 1) :
    (a = 1 ∧ b = 0) ∨ (a = -1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = -1) := by
  have a1 : a ≤ 1 := by nlinarith [mul_self_nonneg b]
  have a2 : -1 ≤ a := by nlinarith [mul_self_nonneg b]
  have b1 : b ≤ 1 := by nlinarith [mul_self_nonneg a]
  have b2 : -1 ≤ b := by nlinarith [mul_self_nonneg a]
  interval_cases a <;> interval_cases b <;> revert h <;> decide

/-- P. 108: an element which commutes with `σ_∞` is a power of `σ_∞`. Here for the image of
`σ = (0, -1; 1, 0)` in `SL(2, ℤ)/±1`, which contains `Π_{0,3}·{1, σ_∞}`: if `g` commutes with `σ` up
to sign, then `g = ±1` or `g = ±σ`. -/
@[montpellier "144, 108"]
theorem page108_centraliser (g : SL(2, ℤ)) :
    (g * ModularGroup.S = ModularGroup.S * g ∨ g * ModularGroup.S = -(ModularGroup.S * g)) ↔
      g = 1 ∨ g = -1 ∨ g = ModularGroup.S ∨ g = -ModularGroup.S := by
  constructor
  · intro h
    have hd : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
      rw [← Matrix.det_fin_two]
      exact g.property
    let T : Matrix (Fin 2) (Fin 2) ℤ := !![0, -1; 1, 0]
    have e : ∀ i j, (g * ModularGroup.S) i j = (g.val * T) i j ∧
        (ModularGroup.S * g) i j = (T * g.val) i j ∧
        (-(ModularGroup.S * g)) i j = -(T * g.val) i j := fun i j =>
      ⟨rfl, rfl, rfl⟩
    have key : g 1 1 = g 0 0 ∧ g 1 0 = -g 0 1 := by
      rcases h with h | h
      · have h1 := congrArg (fun m : SL(2, ℤ) => m 0 0) h
        have h2 := congrArg (fun m : SL(2, ℤ) => m 0 1) h
        simp only [T, (e _ _).1, (e _ _).2.1, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one] at h1 h2
        constructor <;> linarith
      · have h1 := congrArg (fun m : SL(2, ℤ) => m 0 0) h
        have h2 := congrArg (fun m : SL(2, ℤ) => m 0 1) h
        simp only [T, (e _ _).1, (e _ _).2.2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one] at h1 h2
        have h3 : g 0 1 = g 1 0 := by linarith
        have h4 : g 1 1 = -g 0 0 := by linarith
        rw [h3, h4] at hd
        nlinarith [mul_self_nonneg (g 0 0), mul_self_nonneg (g 1 0)]
    obtain ⟨k1, k2⟩ := key
    rw [k1, k2] at hd
    have ext4 : ∀ m : SL(2, ℤ), g 0 0 = m 0 0 → g 0 1 = m 0 1 → g 1 0 = m 1 0 →
        g 1 1 = m 1 1 → g = m := fun m a b c d => by
      ext i j
      fin_cases i <;> fin_cases j
      exacts [a, b, c, d]
    rcases sq_add_sq_eq_one (by linarith : g 0 0 * g 0 0 + g 0 1 * g 0 1 = 1) with
      ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rw [ha] at k1 <;> rw [hb] at k2
    · exact .inl (ext4 _ ha hb k2 k1)
    · exact .inr (.inl (ext4 _ ha hb k2 k1))
    · exact .inr (.inr (.inr (ext4 _ ha hb k2 k1)))
    · exact .inr (.inr (.inl (ext4 _ ha hb k2 k1)))
  · rintro (rfl | rfl | rfl | rfl) <;> decide

end Commutation

/-! ### Page 110: the homomorphisms to `ℤ/4` -/

/-- P. 110: the homomorphisms from `Π_{0,3}` to `ℤ/4` which send `λ₀`, `λ_{1/2}`, `λ₁`, `λ_∞` to `2`
are those with `l₁ ↦ 2` and `l₀, l_∞ ↦ 1`, or `l₀, l_∞ ↦ -1`. -/
@[montpellier "144, 110"]
theorem page110 (f : Pi3 →* Cyc 4) :
    (f (l0⁻¹ * l1 * l0) = cgen 4 ^ 2 ∧ f (l0 ^ 2) = cgen 4 ^ 2 ∧ f l1 = cgen 4 ^ 2 ∧
      f (lInf ^ 2) = cgen 4 ^ 2) ↔ f l1 = cgen 4 ^ 2 ∧
      ((f l0 = cgen 4 ∧ f lInf = cgen 4) ∨ (f l0 = (cgen 4)⁻¹ ∧ f lInf = (cgen 4)⁻¹)) := by
  have key : ∀ a b : Cyc 4, (a⁻¹ * b * a = cgen 4 ^ 2 ∧ a ^ 2 = cgen 4 ^ 2 ∧ b = cgen 4 ^ 2 ∧
      (b * a)⁻¹ ^ 2 = cgen 4 ^ 2) ↔ b = cgen 4 ^ 2 ∧
      ((a = cgen 4 ∧ (b * a)⁻¹ = cgen 4) ∨ (a = (cgen 4)⁻¹ ∧ (b * a)⁻¹ = (cgen 4)⁻¹)) := by
    decide
  have h : f lInf = (f l1 * f l0)⁻¹ := by rw [lInf, map_inv, map_mul]
  rw [map_mul, map_mul, map_inv, map_pow, map_pow, h]
  exact key _ _

/-- P. 110: `l₀, l_∞ ↦ 1`, `l₁ ↦ 2` modulo `4`. -/
@[montpellier "144, 110"]
def chi110 : Pi3 →* Cyc 4 := homPi (cgen 4) (cgen 4 ^ 2)

/-- P. 110: the kernel `π''` of `Π_{0,3} → ℤ/4`, an epimorphism, is contained in `π'`; it is the
kernel of the homomorphism from `π'` to `{±1}` with all four `λ ↦ -1`. -/
@[montpellier "144, 110"]
theorem page110_ker : Function.Surjective chi110 ∧ chi110.ker ≤ sgn106.ker ∧
    ∀ g ∈ sgn106.ker, chi110 g = 1 ∨ chi110 g = cgen 4 ^ 2 := by
  obtain ⟨a, b, -⟩ := homPi_apply (cgen 4) (cgen 4 ^ 2)
  obtain ⟨s0, s1, -⟩ := sgn106_apply
  have hs : (cycHom 4 (-1 : ℤˣ) (by decide : (-1 : ℤˣ) ^ 4 = 1)).comp chi110 = sgn106 :=
    FreeGroup.ext_hom _ _ fun c => by
      cases c
      · change cycHom 4 (-1 : ℤˣ) (by decide : (-1 : ℤˣ) ^ 4 = 1) (chi110 l0) = sgn106 l0
        rw [s0, chi110, a, cycHom_cgen]
      · change cycHom 4 (-1 : ℤˣ) (by decide : (-1 : ℤˣ) ^ 4 = 1) (chi110 l1) = sgn106 l1
        rw [s1, chi110, b, map_pow, cycHom_cgen]
        rfl
  refine ⟨fun x => ?_, fun g hg => ?_, fun g hg => ?_⟩
  · refine ⟨l0 ^ (Multiplicative.toAdd x).val, ?_⟩
    rw [map_pow, chi110, a]
    revert x
    decide
  · change sgn106 g = 1
    rw [← hs, MonoidHom.comp_apply, show chi110 g = 1 from hg, map_one]
  · have h : cycHom 4 (-1 : ℤˣ) (by decide) (chi110 g) = 1 :=
      (DFunLike.congr_fun hs g).trans hg
    generalize chi110 g = x at h ⊢
    obtain ⟨n, hn, rfl⟩ : ∃ n < 4, x = cgen 4 ^ n := by revert x; decide
    rw [map_pow, cycHom_cgen] at h
    revert n
    decide

/-! ### Page 114: `SL(2, ℤ/12)` -/

/-- `SL(2, R × S) ≃ SL(2, R) × SL(2, S)`. -/
def slProdEquiv (R S : Type*) [CommRing R] [CommRing S] : SL(2, R × S) ≃* SL(2, R) × SL(2, S) :=
  MulEquiv.ofBijective ((SpecialLinearGroup.map (RingHom.fst R S)).prod
    (SpecialLinearGroup.map (RingHom.snd R S))) ⟨fun a b h => by
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      ext i j
      · exact congrArg (fun m : SL(2, R) => m i j) h1
      · exact congrArg (fun m : SL(2, S) => m i j) h2, fun ⟨a, b⟩ => by
      refine ⟨⟨.of fun i j => (a i j, b i j), ?_⟩, ?_⟩
      · have ha := a.property
        have hb := b.property
        rw [Matrix.det_fin_two] at ha hb ⊢
        exact Prod.ext ha hb
      · exact Prod.ext (by ext i j; rfl) (by ext i j; rfl)⟩

/-- P. 114: `SL(2, ℤ/12) ≃ SL(2, ℤ/4) × SL(2, ℤ/3)`. -/
@[montpellier "144, 114"]
def sl12Equiv : SL(2, ZMod 12) ≃* SL(2, ZMod 4) × SL(2, ZMod 3) :=
  (SpecialLinearGroup.mapEquiv (Fin 2)
    (ZMod.chineseRemainder (m := 4) (n := 3) (by decide))).trans (slProdEquiv _ _)

lemma zpowers_neg_normal {G : Type*} [Group G] [HasDistribNeg G] :
    (Subgroup.zpowers (-1 : G)).Normal := ⟨by
  rintro _ ⟨k, rfl⟩ g
  refine ⟨k, ?_⟩
  change (-1 : G) ^ k = g * (-1 : G) ^ k * g⁻¹
  rw [((Commute.neg_one_right g).zpow_right k).eq, mul_inv_cancel_right]⟩

lemma sl12Equiv_neg : sl12Equiv (-1) = -1 := by decide

instance normal12 : (Subgroup.zpowers (-1 : SL(2, ZMod 12))).Normal := zpowers_neg_normal

instance normal43 : (Subgroup.zpowers (-1 : SL(2, ZMod 4) × SL(2, ZMod 3))).Normal := ⟨by
  rintro _ ⟨k, rfl⟩ g
  refine ⟨k, ?_⟩
  change (-1 : SL(2, ZMod 4) × SL(2, ZMod 3)) ^ k = g * _ * g⁻¹
  have h : Commute g (-1) := Prod.ext (Commute.neg_one_right g.1).eq (Commute.neg_one_right g.2).eq
  rw [(h.zpow_right k).eq, mul_inv_cancel_right]⟩

/-- P. 114: `SL(2, ℤ/12)' ≃ (SL(2, ℤ/4) × SL(2, ℤ/3))/±1`, where the prime is the quotient by `±1`.
The isomorphism `𝔖₃ ≃ SL(2, ℤ/2)` of the same page is `Folder140_1GammaTwo.sl2F2Equiv`. -/
@[montpellier "144, 114"]
def sl12QuotEquiv : SL(2, ZMod 12) ⧸ Subgroup.zpowers (-1 : SL(2, ZMod 12)) ≃*
    (SL(2, ZMod 4) × SL(2, ZMod 3)) ⧸ Subgroup.zpowers (-1 : SL(2, ZMod 4) × SL(2, ZMod 3)) :=
  QuotientGroup.congr _ _ sl12Equiv (by
    rw [MonoidHom.map_zpowers]
    exact congrArg _ sl12Equiv_neg)

end Grothendieck.Folder144.DoubleCover
