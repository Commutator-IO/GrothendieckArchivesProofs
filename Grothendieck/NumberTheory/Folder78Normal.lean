/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import Grothendieck.NumberTheory.Folder78Polygons
import Grothendieck.Attr

/-!
# Folder 78, pages 62–63: the normal form `u = diag(ζ, ζ⁻¹)`

Pages 62–63 of folder 78 (transcription `transcripts/78/batch-04.fr.tex`, reading
`transcripts/78/78.modern.tex`) put a regular polygon over an algebraically closed field `k` of
characteristic `p ∤ n` in normal form: the barycentre is fixed, the eigenvalues `ζ`, `ζ'` of `u`
are distinct (`ζ = ζ'` would make `u` a homothety), `ζ' = ζ⁻¹`, and in the frame of the
eigenlines `u = diag(ζ, ζ⁻¹)`, `σ₁` is the exchange of the coordinates and `s_i = (ζ^i, ζ^{−i})`.
Page 8 announces the same form over `ℂ`. Page numbers are those of the archive (our
transcription).

Here the polygon is in the universal coordinates of page 83 (`Folder78.u`, `Folder78.s`,
`Folder78.σ₁`; every unimodular regular polygon is put in them by
`Folder78Realisations.IsRegular.unimodular_vertex`).

## Main results

* `page62`: for `ζ ≠ 0` with `ζ² ≠ 1` in any field and `α = ζ + ζ⁻¹`, an affine change of
  coordinates `e` with `e ∘ u_α = diag(ζ, ζ⁻¹) ∘ e`, `e ∘ σ₁ = swap ∘ e`, `e(s_i) = (ζ^i, ζ^{−i})`,
  and `e(c) = 0` for the centre `c` (the only fixed point of `u_α`).
* `page62_alpha`: over an algebraically closed field, every `α ≠ ±2` is `ζ + ζ⁻¹` with
  `ζ² ≠ 1` (the eigenvalues of `u_α` are distinct).
* `page62_barycentre`: for `ζ` a primitive `n`-th root of unity, `n ≥ 2`, the barycentre of the
  vertices `(ζ^i, ζ^{−i})`, `0 ≤ i < n`, is the origin.
* `orderOf_not_dvd_char` (p. 91, cas I): in characteristic `p` an element of finite order of
  `K*`, such as `ζ`, has order prime to `p`.

## References

* A. Grothendieck, folder 78 (Montpellier), pp. 8, 62–63, 91.
-/

@[expose] public section

namespace Grothendieck.Folder78Normal

open Grothendieck.Folder78

variable {K : Type*} [Field K]

/-- The linear map `(x, y) ↦ (a x + b y, b x + a y)`. -/
def symLin (a b : K) : (K × K) →ₗ[K] (K × K) where
  toFun v := (a * v.1 + b * v.2, b * v.1 + a * v.2)
  map_add' v w := by
    refine Prod.ext ?_ ?_ <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring
  map_smul' r v := by
    refine Prod.ext ?_ ?_ <;>
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply] <;> ring

theorem symLin_apply (a b : K) (v : K × K) :
    symLin a b v = (a * v.1 + b * v.2, b * v.1 + a * v.2) := rfl

theorem symLin_comp (a b c d : K) :
    (symLin a b).comp (symLin c d) = symLin (a * c + b * d) (a * d + b * c) := by
  refine LinearMap.ext fun v => Prod.ext ?_ ?_ <;>
    simp only [LinearMap.comp_apply, symLin_apply] <;> ring

theorem symLin_one : symLin (1 : K) 0 = LinearMap.id := by
  refine LinearMap.ext fun v => Prod.ext ?_ ?_ <;>
    simp only [symLin_apply, LinearMap.id_apply] <;> ring

theorem symLin_inv {a b : K} (h : a ^ 2 - b ^ 2 ≠ 0) :
    a * (a / (a ^ 2 - b ^ 2)) + b * (-b / (a ^ 2 - b ^ 2)) = 1 ∧
      a * (-b / (a ^ 2 - b ^ 2)) + b * (a / (a ^ 2 - b ^ 2)) = 0 ∧
      a / (a ^ 2 - b ^ 2) * a + -b / (a ^ 2 - b ^ 2) * b = 1 ∧
      a / (a ^ 2 - b ^ 2) * b + -b / (a ^ 2 - b ^ 2) * a = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring

/-- `symLin a b` is invertible when `a² ≠ b²`. -/
def symLinEquiv (a b : K) (h : a ^ 2 - b ^ 2 ≠ 0) : (K × K) ≃ₗ[K] (K × K) :=
  LinearEquiv.ofLinearMap (symLin a b) (symLin (a / (a ^ 2 - b ^ 2)) (-b / (a ^ 2 - b ^ 2)))
    (by rw [symLin_comp, (symLin_inv h).1, (symLin_inv h).2.1, symLin_one])
    (by rw [symLin_comp, (symLin_inv h).2.2.1, (symLin_inv h).2.2.2, symLin_one])

theorem symLinEquiv_apply (a b : K) (h : a ^ 2 - b ^ 2 ≠ 0) (v : K × K) :
    symLinEquiv a b h v = symLin a b v := rfl

/-- **Pages 62–63, normal form.** For `ζ ≠ 0`, `ζ² ≠ 1` and `α = ζ + ζ⁻¹`, the affine change of
coordinates `e(x, y) = ((ζ − 1)x − (1 − ζ⁻¹)y + 1, (ζ − 1)y − (1 − ζ⁻¹)x + 1)` turns `u_α` into
`diag(ζ, ζ⁻¹)`, `σ₁` into the exchange of the coordinates, the vertices `s_i` into
`(ζ^i, ζ^{−i})`, and the centre `c = ((2 − α)⁻¹, (2 − α)⁻¹)` into the origin. -/
@[montpellier "78, 62–63"]
theorem page62 {ζ : K} (hζ : ζ ≠ 0) (h2 : ζ ^ 2 ≠ 1) :
    ∃ e : (K × K) ≃ᵃ[K] (K × K),
      (∀ q, e (u (ζ + ζ⁻¹) q) = (ζ * (e q).1, ζ⁻¹ * (e q).2)) ∧
      (∀ q, e ((σ₁ : Equiv.Perm (K × K)) q) = ((e q).2, (e q).1)) ∧
      (∀ i : ℤ, e (s (ζ + ζ⁻¹) i) = (ζ ^ i, ζ⁻¹ ^ i)) ∧
      e ((2 - (ζ + ζ⁻¹))⁻¹, (2 - (ζ + ζ⁻¹))⁻¹) = (0, 0) := by
  have h1 : ζ - 1 ≠ 0 := fun h => h2 (by rw [sub_eq_zero.1 h, one_pow])
  have hp : ζ + 1 ≠ 0 := fun h => h2 (by rw [eq_neg_of_add_eq_zero_left h]; ring)
  have hD : (ζ - 1) ^ 2 - (-(1 - ζ⁻¹)) ^ 2 ≠ 0 := by
    have : (ζ - 1) ^ 2 - (-(1 - ζ⁻¹)) ^ 2 = (ζ - 1) ^ 3 * (ζ + 1) / ζ ^ 2 := by
      field_simp
      ring
    rw [this]
    exact div_ne_zero (mul_ne_zero (pow_ne_zero _ h1) hp) (pow_ne_zero _ hζ)
  set L := symLinEquiv (ζ - 1) (-(1 - ζ⁻¹)) hD
  set e : (K × K) ≃ᵃ[K] (K × K) := L.toAffineEquiv.trans (AffineEquiv.constVAdd K (K × K) (1, 1))
  have he : ∀ q : K × K, e q = ((ζ - 1) * q.1 - (1 - ζ⁻¹) * q.2 + 1,
      (ζ - 1) * q.2 - (1 - ζ⁻¹) * q.1 + 1) := fun q => by
    simp only [e, L, AffineEquiv.trans_apply, AffineEquiv.constVAdd_apply,
      LinearEquiv.coe_toAffineEquiv, symLinEquiv_apply, symLin_apply, vadd_eq_add]
    refine Prod.ext ?_ ?_ <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring
  have hu : ∀ q, e (u (ζ + ζ⁻¹) q) = (ζ * (e q).1, ζ⁻¹ * (e q).2) := fun q => by
    rw [he, he, u_apply]
    refine Prod.ext ?_ ?_ <;> simp only <;> field_simp <;> ring
  refine ⟨e, hu, fun q => ?_, fun i => ?_, ?_⟩
  · rw [he, he]
    rfl
  · induction i using Int.induction_on with
    | zero => rw [s_zero, he]; simp
    | succ i ih =>
      rw [s, zpow_succ_apply, ← s, hu, ih, zpow_add_one₀ hζ, zpow_add_one₀ (inv_ne_zero hζ),
        mul_comm ζ, mul_comm ζ⁻¹]
    | pred i ih =>
      have hs : s (ζ + ζ⁻¹) (-(i : ℤ)) = u (ζ + ζ⁻¹) (s (ζ + ζ⁻¹) (-(i : ℤ) - 1)) := by
        rw [s, s, ← zpow_succ_apply, show -(i : ℤ) - 1 + 1 = -i by ring]
      have := hu (s (ζ + ζ⁻¹) (-(i : ℤ) - 1))
      rw [← hs, ih] at this
      have e1 := congrArg Prod.fst this
      have e2 := congrArg Prod.snd this
      simp only at e1 e2
      refine Prod.ext ?_ ?_
      · simp only
        rw [zpow_sub_one₀ hζ, e1]
        field_simp
      · simp only
        rw [zpow_sub_one₀ (inv_ne_zero hζ), e2]
        field_simp
  · rw [he]
    have h2a : (2 : K) - (ζ + ζ⁻¹) ≠ 0 := by
      have : (2 : K) - (ζ + ζ⁻¹) = -((ζ - 1) ^ 2 / ζ) := by field_simp; ring
      rw [this, neg_ne_zero]
      exact div_ne_zero (pow_ne_zero _ h1) hζ
    refine Prod.ext ?_ ?_ <;> simp only <;> linear_combination -(mul_inv_cancel₀ h2a)

/-- **Page 62.** Over an algebraically closed field, `α ≠ ±2` is `ζ + ζ⁻¹` with `ζ ≠ 0` and
`ζ² ≠ 1`: the eigenvalues `ζ`, `ζ⁻¹` of `u_α` are distinct. -/
@[montpellier "78, 62"]
theorem page62_alpha [IsAlgClosed K] {α : K} (h2 : α ≠ 2) (hm2 : α ≠ -2) :
    ∃ ζ : K, ζ ≠ 0 ∧ ζ ^ 2 ≠ 1 ∧ α = ζ + ζ⁻¹ := by
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_root (Polynomial.X ^ 2 - Polynomial.C α * Polynomial.X + 1)
    (by
      rw [show (Polynomial.X ^ 2 - Polynomial.C α * Polynomial.X + 1 : Polynomial K).degree = 2 by
        compute_degree!]
      exact two_ne_zero)
  simp only [Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one] at hζ
  have hζ0 : ζ ≠ 0 := by
    rintro rfl
    simp at hζ
  have hα : α = ζ + ζ⁻¹ := by
    field_simp
    linear_combination -hζ
  refine ⟨ζ, hζ0, fun h => ?_, hα⟩
  have : (ζ - 1) * (ζ + 1) = 0 := by linear_combination h
  rcases mul_eq_zero.1 this with h | h
  · rw [sub_eq_zero.1 h, inv_one] at hα
    exact h2 (by rw [hα]; norm_num)
  · rw [eq_neg_of_add_eq_zero_left h, inv_neg, inv_one] at hα
    exact hm2 (by rw [hα]; norm_num)

/-- **Page 62.** The barycentre of the vertices `(ζ^i, ζ^{−i})`, `0 ≤ i < n`, of the normal form
is the origin, for `ζ` a primitive `n`-th root of unity, `n ≥ 2`. -/
@[montpellier "78, 62"]
theorem page62_barycentre {ζ : K} {n : ℕ} (hζ : IsPrimitiveRoot ζ n) (hn : 2 ≤ n) :
    ∑ i ∈ Finset.range n, ((ζ ^ i, ζ⁻¹ ^ i) : K × K) = 0 := by
  refine Prod.ext ?_ ?_
  · rw [Prod.fst_sum]
    exact hζ.geom_sum_eq_zero (by omega)
  · rw [Prod.snd_sum]
    exact hζ.inv.geom_sum_eq_zero (by omega)

/-- **Page 91, cas I.** In characteristic `p`, the order of an element of finite order of `K*`
(such as the eigenvalue `ζ` of `u_α`, whose order is that of `u_α`) is prime to `p`. -/
@[montpellier "78, 91"]
theorem orderOf_not_dvd_char {p : ℕ} [hp : Fact p.Prime] [CharP K p] {ζ : K}
    (h : 0 < orderOf ζ) : ¬ p ∣ orderOf ζ := by
  rintro ⟨m, hm⟩
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | hm0
    · rw [mul_zero] at hm; omega
    · exact hm0
  have h1 : (ζ ^ m) ^ p = 1 := by rw [← pow_mul, mul_comm, ← hm, pow_orderOf_eq_one]
  have h2 : (ζ ^ m - 1) ^ p = 0 := by rw [sub_pow_char, h1, one_pow, sub_self]
  have h3 : ζ ^ m = 1 := sub_eq_zero.1 (pow_eq_zero_iff hp.out.ne_zero |>.1 h2)
  have h4 := Nat.le_of_dvd hm0 (orderOf_dvd_of_pow_eq_one h3)
  have := hp.out.two_le
  rw [hm] at h4
  nlinarith

end Grothendieck.Folder78Normal
