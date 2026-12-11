/-
Copyright (c) 2026 GrothendieckArchivesProofs contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GrothendieckArchivesProofs contributors
-/
module

public import Mathlib
public import Literature.Geometry.Alderliefste2612_00006Orbits
import Grothendieck.Attr

/-!
# Alderliefste, hexagon:2612.00006: `E₀` on the abelianization

Alderliefste (AI-produced research programme; not checked by a human), *Grothendieck's
elementary operations: continuum index and the tetrahedral action*, hexagon:2612.00006,
version 3 (https://hexagonmath.org/2612.00006v3), Proposition `prop-discrete` (`E₀ = Aut(F₂)`,
cited from Nielsen's theorem) and the proof of the abelianization assertion of Theorem
`thm-index` (« the image of the discrete group on abelianization contains `SL₂(ℤ)` »; « the
determinant of every discrete automorphism is `1` or `-1` »). Montpellier folder 85, page 87.

## Main results

* `abMat : MulAut F₂ →* Matrix (Fin 2) (Fin 2) ℤ`, the action on `F₂^ab = ℤ²`, and
  `det_abMat`: its determinant is `±1`.
* `exists_mem_E₀_abMat`: every integer matrix of determinant `±1` is the action of an element
  of `E₀` (the image of `E₀` is all of `GL₂(ℤ)`).
* `mem_E₀_iff_IA`: hence, since `Inn(F₂) ≤ E₀` (`conj_mem_E₀`), `E₀ = Aut(F₂)` holds iff
  every automorphism acting trivially on `ℤ²` lies in `E₀`; what is missing for Nielsen's
  theorem is that such an automorphism is inner (`IA(F₂) = Inn(F₂)`).
-/

@[expose] public section

namespace Grothendieck.Alderliefste2612_00006

open Matrix

/-- The exponent sums `F₂ → ℤ²`. -/
def es : F₂ →* Multiplicative (Fin 2 → ℤ) :=
  FreeGroup.lift fun i => Multiplicative.ofAdd (Pi.single i 1)

/-- The matrix of `φ` on `F₂^ab = ℤ²`: its columns are the exponent sums of `φ x`, `φ y`. -/
def abMatFun (φ : MulAut F₂) : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j => (es (φ (FreeGroup.of j))).toAdd i

theorem es_apply (φ : MulAut F₂) (w : F₂) :
    (es (φ w)).toAdd = abMatFun φ *ᵥ (es w).toAdd := by
  induction w using FreeGroup.induction_on with
  | one => simp
  | of j =>
    ext i
    fin_cases j <;> simp [abMatFun, es, mulVec, dotProduct, Fin.sum_univ_two]
  | inv_of j ih =>
    simp only [map_inv, toAdd_inv, ih, mulVec_neg]
  | mul u v hu hv =>
    simp only [map_mul, toAdd_mul, hu, hv, mulVec_add]

/-- The action on `ℤ²`, a homomorphism to the integer matrices. -/
def abMat : MulAut F₂ →* Matrix (Fin 2) (Fin 2) ℤ where
  toFun := abMatFun
  map_one' := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [abMatFun, es]
  map_mul' φ ψ := by
    ext i j
    rw [abMatFun, of_apply, MulAut.mul_apply, es_apply]
    simp only [mulVec, dotProduct, abMatFun, of_apply, Matrix.mul_apply]

theorem abMat_apply (φ : MulAut F₂) (i j : Fin 2) :
    abMat φ i j = (es (φ (FreeGroup.of j))).toAdd i := rfl

/-- The determinant of the action on `ℤ²` is `±1`. -/
theorem det_abMat (φ : MulAut F₂) : (abMat φ).det = 1 ∨ (abMat φ).det = -1 := by
  have h : (abMat φ).det * (abMat φ⁻¹).det = 1 := by
    rw [← det_mul, ← map_mul, mul_inv_cancel, map_one, det_one]
  exact Int.eq_one_or_neg_one_of_mul_eq_one h

/-- `M : (x, y) ↦ (xy, y)` acts by `[[1, 0], [1, 1]]`. -/
theorem abMat_Mt : abMat Mt = !![1, 0; 1, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [abMat_apply, Mt, endo, gx, gy, es]

/-- `S : (x, y) ↦ (y, x)` acts by `[[0, 1], [1, 0]]`. -/
theorem abMat_St : abMat St = !![0, 1; 1, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [abMat_apply, St, ofInvol, endo, gx, gy, es]

/-- `R : (x, y) ↦ (x⁻¹, y)` acts by `[[-1, 0], [0, 1]]`. -/
theorem abMat_R : abMat R = !![-1, 0; 0, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [abMat_apply, R, ofInvol, endo, gx, gy, es]

/-- The matrices realized by `E₀`. -/
def Realized (M : Matrix (Fin 2) (Fin 2) ℤ) : Prop := ∃ φ ∈ E₀, abMat φ = M

theorem Realized.mul_left {M : Matrix (Fin 2) (Fin 2) ℤ} {φ : MulAut F₂} (hφ : φ ∈ E₀)
    (h : Realized (abMat φ * M)) : Realized M := by
  obtain ⟨ψ, hψ, e⟩ := h
  refine ⟨φ⁻¹ * ψ, E₀.mul_mem (E₀.inv_mem hφ) hψ, ?_⟩
  rw [map_mul, e, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]

theorem St_mul (M : Matrix (Fin 2) (Fin 2) ℤ) :
    abMat St * M = !![M 1 0, M 1 1; M 0 0, M 0 1] := by
  rw [abMat_St]
  ext i j; fin_cases i <;> fin_cases j <;> simp [vecMul, dotProduct, Fin.sum_univ_two]

theorem R_mul (M : Matrix (Fin 2) (Fin 2) ℤ) :
    abMat R * M = !![-M 0 0, -M 0 1; M 1 0, M 1 1] := by
  rw [abMat_R]; ext i j; fin_cases i <;> fin_cases j <;> simp [vecMul, dotProduct, Fin.sum_univ_two]

theorem abMat_Mt_inv : abMat Mt⁻¹ = !![1, 0; -1, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [abMat_apply, Mt, endo, gx, gy, es]

theorem abMat_pow (φ : MulAut F₂) (c : ℤ) (hφ : abMat φ = !![1, 0; c, 1]) (n : ℕ) :
    abMat (φ ^ n) = !![1, 0; n * c, 1] := by
  induction n with
  | zero => rw [pow_zero, map_one]; ext i j; fin_cases i <;> fin_cases j <;> simp
  | succ n ih =>
    rw [pow_succ, map_mul, ih, hφ]
    ext i j; fin_cases i <;> fin_cases j <;> simp; ring

theorem Mt_zpow_mul (k : ℤ) (M : Matrix (Fin 2) (Fin 2) ℤ) :
    abMat (Mt ^ k) * M = !![M 0 0, M 0 1; M 1 0 + k * M 0 0, M 1 1 + k * M 0 1] := by
  have hk : abMat (Mt ^ k) = !![1, 0; k, 1] := by
    rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
    · rw [zpow_natCast, abMat_pow Mt 1 abMat_Mt, mul_one]
    · rw [_root_.zpow_neg, zpow_natCast, ← inv_pow, abMat_pow _ (-1) abMat_Mt_inv]
      simp
  rw [hk]; ext i j; fin_cases i <;> fin_cases j <;> simp [vecMul, dotProduct] <;> ring

theorem Mt_zpow_mem (k : ℤ) : Mt ^ k ∈ E₀ := E₀.zpow_mem Mt_mem k

theorem det_mul_abMat {M : Matrix (Fin 2) (Fin 2) ℤ} (hM : M.det = 1 ∨ M.det = -1)
    (φ : MulAut F₂) : (abMat φ * M).det = 1 ∨ (abMat φ * M).det = -1 := by
  rw [det_mul]
  rcases det_abMat φ with h | h <;> rcases hM with h' | h' <;> simp [h, h']

/-- A matrix of determinant `±1` with first column `(a, 0)` is realized. -/
theorem realized_of_base (M : Matrix (Fin 2) (Fin 2) ℤ) (h10 : M 1 0 = 0)
    (hdet : M.det = 1 ∨ M.det = -1) : Realized M := by
  have key : ∀ N : Matrix (Fin 2) (Fin 2) ℤ, N 1 0 = 0 → N 0 0 = 1 →
      (N 1 1 = 1 ∨ N 1 1 = -1) → Realized N := by
    intro N h10 h00 h11
    refine Realized.mul_left St_mem (Realized.mul_left (Mt_zpow_mem (-(N 0 1 * N 1 1)))
      (Realized.mul_left St_mem ?_))
    rw [St_mul N, Mt_zpow_mul, St_mul]
    simp only [of_apply, cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one,
      h10, h00]
    rcases h11 with h | h
    · refine ⟨1, E₀.one_mem, ?_⟩
      rw [map_one]
      ext i j; fin_cases i <;> fin_cases j <;> simp [h]
    · refine ⟨St * R * St, E₀.mul_mem (E₀.mul_mem St_mem R_mem) St_mem, ?_⟩
      rw [map_mul, map_mul, abMat_St, abMat_R]
      ext i j; fin_cases i <;> fin_cases j <;> simp [h]
  have hd : M 0 0 * M 1 1 = 1 ∨ M 0 0 * M 1 1 = -1 := by simpa [det_fin_two, h10] using hdet
  have h0 : M 0 0 = 1 ∨ M 0 0 = -1 := by
    rcases hd with hd | hd
    · exact Int.eq_one_or_neg_one_of_mul_eq_one hd
    · exact Int.eq_one_or_neg_one_of_mul_eq_neg_one hd
  rcases h0 with h0 | h0
  · exact key M h10 h0 (by rw [h0, one_mul] at hd; exact hd)
  · refine Realized.mul_left R_mem (key _ ?_ ?_ ?_) <;> rw [R_mul] <;> simp [h10, h0]
    rw [h0] at hd; omega

theorem natAbs_emod_lt_aux (a : ℤ) {b : ℤ} (hb : b ≠ 0) (hle : b.natAbs ≤ a.natAbs) :
    b.natAbs + (a % b).natAbs < b.natAbs + a.natAbs := by
  have h1 := Int.emod_nonneg a hb
  have h2 := Int.emod_lt_abs a hb
  rw [Int.abs_eq_natAbs] at h2
  omega

theorem natAbs_emod_lt_aux' (a : ℤ) {b : ℤ} (hb : b ≠ 0) (hle : ¬ a.natAbs ≤ b.natAbs) :
    b.natAbs + (a % b).natAbs < a.natAbs + b.natAbs := by
  have h1 := Int.emod_nonneg a hb
  have h2 := Int.emod_lt_abs a hb
  rw [Int.abs_eq_natAbs] at h2
  omega

/-- `E₀` maps onto `GL₂(ℤ)`: every integer matrix of determinant `±1` is the action of an
element of `E₀` on `F₂^ab = ℤ²` (by the Euclidean algorithm on the first column). -/
@[montpellier "85, 87"]
theorem exists_mem_E₀_abMat (M : Matrix (Fin 2) (Fin 2) ℤ) (hdet : M.det = 1 ∨ M.det = -1) :
    ∃ φ ∈ E₀, abMat φ = M := by
  induction h : (M 0 0).natAbs + (M 1 0).natAbs using Nat.strong_induction_on generalizing M with
  | _ n ih =>
  by_cases h10 : M 1 0 = 0
  · exact realized_of_base M h10 hdet
  by_cases h00 : M 0 0 = 0
  · exact Realized.mul_left St_mem (realized_of_base _ (by rw [St_mul]; simpa using h00)
      (det_mul_abMat hdet _))
  by_cases hle : (M 0 0).natAbs ≤ (M 1 0).natAbs
  · refine Realized.mul_left (Mt_zpow_mem (-(M 1 0 / M 0 0)))
      (ih _ ?_ _ (det_mul_abMat hdet _) rfl)
    rw [Mt_zpow_mul]
    simp only [of_apply, cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one]
    have e : M 1 0 + -(M 1 0 / M 0 0) * M 0 0 = M 1 0 % M 0 0 := by
      rw [Int.emod_def]; ring
    rw [e]
    exact h ▸ natAbs_emod_lt_aux (M 1 0) h00 hle
  · refine Realized.mul_left St_mem (Realized.mul_left (Mt_zpow_mem (-(M 0 0 / M 1 0)))
      (ih _ ?_ _ (det_mul_abMat (det_mul_abMat hdet _) _) rfl))
    rw [St_mul, Mt_zpow_mul]
    simp only [of_apply, cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one]
    have e : M 0 0 + -(M 0 0 / M 1 0) * M 1 0 = M 0 0 % M 1 0 := by
      rw [Int.emod_def]; ring
    rw [e]
    exact h ▸ natAbs_emod_lt_aux' (M 0 0) h10 hle

/-- Every automorphism of `F₂` is an element of `E₀` followed by an automorphism acting
trivially on `ℤ²`: `Aut(F₂) = E₀ · IA(F₂)`. -/
@[montpellier "85, 87"]
theorem exists_mem_E₀_mul_IA (φ : MulAut F₂) : ∃ ψ ∈ E₀, abMat (ψ⁻¹ * φ) = 1 := by
  obtain ⟨ψ, hψ, e⟩ := exists_mem_E₀_abMat (abMat φ) (det_abMat φ)
  refine ⟨ψ, hψ, ?_⟩
  rw [map_mul, ← e, ← map_mul, inv_mul_cancel, map_one]

/-- `prop-discrete`, reduced to Nielsen's `IA(F₂) = Inn(F₂)`: `E₀ = Aut(F₂)` iff every
automorphism acting trivially on `ℤ²` lies in `E₀` (inner automorphisms do, `conj_mem_E₀`). -/
@[montpellier "85, 87"]
theorem eq_top_iff_IA : E₀ = ⊤ ↔ ∀ θ : MulAut F₂, abMat θ = 1 → θ ∈ E₀ := by
  refine ⟨fun h θ _ => h ▸ Subgroup.mem_top θ, fun h => eq_top_iff.2 fun φ _ => ?_⟩
  obtain ⟨ψ, hψ, e⟩ := exists_mem_E₀_mul_IA φ
  simpa using E₀.mul_mem hψ (h _ e)

end Grothendieck.Alderliefste2612_00006
