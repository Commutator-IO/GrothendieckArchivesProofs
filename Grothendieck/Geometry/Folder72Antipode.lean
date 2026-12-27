/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import Grothendieck.Geometry.Folder72Expansion
import Grothendieck.Attr

/-!
# Folder 72: the orthogonal sections of `𝒰_ρ` and the antipodism

Folder 72 of the Montpellier fonds (« Polyèdres réguliers et hyperpolyèdres réguliers (Calculs en
dimension quelconque) », transcription `transcripts/72/batch-02.fr.tex` and
`batch-03.fr.tex`, modernised reading `transcripts/72/72.modern.tex`). The endomorphisms of `E`
commuting with the reflections `τᵢ` are the `u_λ = id + λ π ⊗ c̃` (`Folder72.commute_iff`). This
file says which of them preserve the invariant form `f` of p. 47 (`Folder72Continuants.fE`),
with the values `ψ(c̃) = −σπ` and `f(c̃) = −σ'ρ'` of p. 52 (`psi_ct`, `fE_ct`), and studies the
antipodism of p. 53. Page numbers are ours (the archive's).

## Main results

* `fE_add`: the polar form of `fE` is given by the Gram matrix `gramE`.
* `fE_u`: `f(u_λ x) = f(x) − λ π(x)² (σ + λσ'ρ')`; `u_orthogonal_iff`: `u_λ` preserves `f` iff
  `λ(σ + λσ'ρ') = 0` (pp. 22 (3), 39 (**)), over any commutative ring; `u_orthogonal_iff_even`,
  `u_orthogonal_iff_odd`: the two forms `λσ'(λρ' + 1) = 0`, `λσ'(λρ' + 2) = 0` of p. 22 (4).
* `u_orthogonal_of_sigma_eq_zero`, `u_orthogonal_iff_even_of_isUnit`,
  `u_orthogonal_iff_odd_of_isUnit`: the Proposition of pp. 22–23 and its cases a), b), and the
  computations of pp. 40–41.
* `fE_plane_even`, `fE_plane_odd`: the form on the plane `⟨s₀, c̃⟩` factors as
  `−σμ(λ + ρ'μ)` (`n` even) and `−σ'μ(2λ + ρμ)` (`n` odd), pp. 53–54.
* The antipodism `a = −id + π ⊗ c'` of p. 53, `c' = κc̃` with `κρ = 2`: `antipode_pi`
  (`⟨c', π⟩ = 2`), `antipode_fixes`, `antipode_s0` (`a(s₀) = c' − s₀`), `antipode_sq`
  (`a² = id`), `antipode_comm` (it commutes with the `τᵢ`), `antipode_det` (`det(−a) = −1`),
  `fE_antipode` (it preserves `f`), and its fixed points `antipode_fixed_iff_of_two` (the line
  of `c'` when `2` is invertible) and `antipode_fixed_iff_of_char_two` (the hyperplane `V` in
  characteristic `2`).

## Not formalised

The group scheme `𝒰_ρ` itself and its sections over a base (only points over a commutative ring
are here), the projective statements (`Q_X`, `P(V) ∪ {c'}`), and the étale double cover
`Q_X ∩ D₀` of p. 53.

## References

* A. Grothendieck, folder 72, pp. 22–23, 39–42, 52–54; modernised reading
  `transcripts/72/72.modern.tex`.
-/

@[expose] public section

open Finset Matrix

namespace Grothendieck

namespace Folder72Continuants

open Grothendieck.Folder72

variable {R : Type*} [CommRing R]

/-! ### The polar form of `f` -/

/-- The polar form of `fE` is the bilinear form of Gram matrix `gramE` (p. 45). -/
theorem fE_add (n : ℕ) (β x z : ℕ → R) :
    fE n β (fun k => x k + z k) = fE n β x + fE n β z +
      ∑ i : Fin (n + 2), x i * (gramE n β *ᵥ fun j => z j) i := by
  have h1 : fE n β (fun k => x k + z k) = fE n β x + fE n β z + ∑ k ∈ range (n + 1),
      c β k * (2 * x (k + 1) * z (k + 1) - x k * z (k + 1) - z k * x (k + 1)) := by
    simp only [fE, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [h1, add_right_inj]
  let g : ℕ → R := fun i => x i * ((match i with | 0 => 0 | k + 1 => -c β k * z k) +
    (if i = 0 then 0 else 2 * c β (i - 1)) * z i + if i + 1 < n + 2 then -c β i * z (i + 1)
      else 0)
  have hg : ∀ i : Fin (n + 2), x i * (gramE n β *ᵥ fun j => z j) i = g i := fun i => by
    rw [gramE, tri_mulVec]
    rfl
  simp only [hg]
  rw [Fin.sum_univ_eq_sum_range g, sum_range_succ' g]
  have hB : ∑ k ∈ range (n + 1), (if k + 1 + 1 < n + 2 then x (k + 1) * (-c β (k + 1) *
      z (k + 1 + 1)) else 0) = -∑ k ∈ range n, c β (k + 1) * x (k + 1) * z (k + 1 + 1) := by
    rw [sum_range_succ, ← sum_neg_distrib]
    simp only [show ¬ n + 1 + 1 < n + 2 by omega, ↓reduceIte, add_zero]
    refine sum_congr rfl fun k hk => ?_
    simp only [show k + 1 + 1 < n + 2 by rw [mem_range] at hk; omega, ↓reduceIte]
    ring
  have hg' : ∀ k, g (k + 1) = (x (k + 1) * (-c β k * z k) + 2 * c β k * x (k + 1) * z (k + 1)) +
      if k + 1 + 1 < n + 2 then x (k + 1) * (-c β (k + 1) * z (k + 1 + 1)) else 0 := by
    intro k
    simp only [g, Nat.add_sub_cancel, Nat.add_one_ne_zero, ↓reduceIte]
    split_ifs <;> ring
  have h0 : g 0 = -(x 0 * z 1) := by simp [g, c]
  have hc0 : c β 0 = 1 := by simp [c]
  simp only [hg', sum_add_distrib, hB, h0]
  rw [show ∑ k ∈ range (n + 1), c β k * (2 * x (k + 1) * z (k + 1) - x k * z (k + 1) -
      z k * x (k + 1)) = ∑ k ∈ range (n + 1), 2 * c β k * x (k + 1) * z (k + 1) -
      ∑ k ∈ range (n + 1), c β k * x k * z (k + 1) +
      ∑ k ∈ range (n + 1), x (k + 1) * (-c β k * z k) by
    rw [← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring,
    sum_range_succ' (fun k => c β k * x k * z (k + 1)), hc0]
  ring

/-- `φ(x, c̃) = −σ π(x)`, from `ψ(c̃) = −σπ` (p. 52). -/
lemma pol_ct (n : ℕ) (β x : ℕ → R) :
    ∑ i : Fin (n + 2), x i * (gramE n β *ᵥ fun j => y (fun _ => -2) β (n + 1) j) i =
      -(L n (sh β) * x 0) := by
  rw [show (fun j : Fin (n + 2) => y (fun _ => -2) β (n + 1) j) = ct n (fun _ => -2) β from rfl]
  simp only [psi_ct, Fin.sum_univ_succ, ↓reduceIte, Fin.val_succ,
    Nat.add_one_ne_zero, mul_zero, sum_const_zero, add_zero, Fin.coe_ofNat_eq_mod,
    Nat.zero_mod]
  ring

/-! ### Which `u_λ` preserve `f` (pp. 22, 39–41) -/

/-- `f(u_λ x) = f(x) − λ π(x)² (σ + λσ'ρ')`, with `u_λ x = x + λ π(x) c̃` (`Folder72.u_apply`,
`π(x) = x₀`). -/
theorem fE_u (n : ℕ) (β x : ℕ → R) (l : R) :
    fE n β (fun k => x k + l * x 0 * y (fun _ => -2) β (n + 1) k) =
      fE n β x - l * x 0 ^ 2 * (L n (sh β) + l * (L' n (sh β) * L' (n + 1) β)) := by
  rw [fE_add, fE_smul, fE_ct]
  simp only [← smul_eq_mul (a := l * x 0), ← Pi.smul_def]
  rw [mulVec_smul]
  simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm (x _) (l * x 0), ← mul_sum, pol_ct]
  ring

/-- P. 22 (3), p. 39 (**): `u_λ` is orthogonal for `f` iff `λ(σ + λσ'ρ') = 0` (the page writes
`σ̃ρ̃` for `σ'ρ'`), over any commutative ring. -/
@[montpellier "72, 22, 39"]
theorem u_orthogonal_iff (n : ℕ) (β : ℕ → R) (l : R) :
    (∀ x : ℕ → R, fE n β (fun k => x k + l * x 0 * y (fun _ => -2) β (n + 1) k) = fE n β x) ↔
      l * (L n (sh β) + l * (L' n (sh β) * L' (n + 1) β)) = 0 := by
  simp only [fE_u, sub_eq_self]
  refine ⟨fun h => ?_, fun h x => by rw [mul_right_comm, h, zero_mul]⟩
  have := h fun k => if k = 0 then 1 else 0
  simpa [mul_right_comm] using this

/-- P. 22 (4), `n` even: `u_λ` is orthogonal iff `λσ'(λρ' + 1) = 0` (`σ' = σ`, `ρ = 2ρ'`). -/
@[montpellier "72, 22"]
theorem u_orthogonal_iff_even (m : ℕ) (β : ℕ → R) (l : R) :
    (∀ x : ℕ → R, fE (2 * m) β (fun k => x k + l * x 0 * y (fun _ => -2) β (2 * m + 1) k) =
      fE (2 * m) β x) ↔ l * L' (2 * m) (sh β) * (l * L' (2 * m + 1) β + 1) = 0 := by
  rw [u_orthogonal_iff, L'_even]
  constructor <;> intro h <;> linear_combination h

/-- P. 22 (4), `n` odd: `u_λ` is orthogonal iff `λσ'(λρ' + 2) = 0` (`σ = 2σ'`, `ρ' = ρ`). -/
@[montpellier "72, 22"]
theorem u_orthogonal_iff_odd (m : ℕ) (β : ℕ → R) (l : R) :
    (∀ x : ℕ → R, fE (2 * m + 1) β
      (fun k => x k + l * x 0 * y (fun _ => -2) β (2 * m + 1 + 1) k) = fE (2 * m + 1) β x) ↔
      l * L' (2 * m + 1) (sh β) * (l * L' (2 * m + 1 + 1) β + 2) = 0 := by
  rw [u_orthogonal_iff, ← two_mul_L'_odd]
  constructor <;> intro h <;> linear_combination h

/-- The Proposition of p. 22, 1): if `σ' = 0`, every `u_λ` is orthogonal. -/
@[montpellier "72, 22"]
theorem u_orthogonal_of_sigma_eq_zero (n : ℕ) (β : ℕ → R) (h : L' n (sh β) = 0) (l : R)
    (x : ℕ → R) :
    fE n β (fun k => x k + l * x 0 * y (fun _ => -2) β (n + 1) k) = fE n β x := by
  have hσ : L n (sh β) = 0 := by
    obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
    · rwa [L'_even] at h
    · rw [← two_mul_L'_odd, h, mul_zero]
  rw [fE_u, hσ, h]
  ring

/-- The Proposition of pp. 22–23, 2), and p. 23 a), p. 40 1): `n` even, `σ'` invertible, `λ`
invertible: `u_λ` is orthogonal iff `λρ' + 1 = 0`, i.e. `λ = −1/ρ'` (the antipodism). -/
@[montpellier "72, 23, 40"]
theorem u_orthogonal_iff_even_of_isUnit (m : ℕ) (β : ℕ → R) {l : R} (hl : IsUnit l)
    (hσ : IsUnit (L' (2 * m) (sh β))) :
    (∀ x : ℕ → R, fE (2 * m) β (fun k => x k + l * x 0 * y (fun _ => -2) β (2 * m + 1) k) =
      fE (2 * m) β x) ↔ l * L' (2 * m + 1) β + 1 = 0 := by
  rw [u_orthogonal_iff_even]
  exact (hl.mul hσ).mul_right_eq_zero

/-- The Proposition of pp. 22–23, 2), and p. 23 b), p. 41 β): `n` odd, `σ'` invertible, `λ`
invertible: `u_λ` is orthogonal iff `λρ + 2 = 0`, i.e. `λ = −2/ρ` (the antipodism). -/
@[montpellier "72, 23, 41"]
theorem u_orthogonal_iff_odd_of_isUnit (m : ℕ) (β : ℕ → R) {l : R} (hl : IsUnit l)
    (hσ : IsUnit (L' (2 * m + 1) (sh β))) :
    (∀ x : ℕ → R, fE (2 * m + 1) β
      (fun k => x k + l * x 0 * y (fun _ => -2) β (2 * m + 1 + 1) k) = fE (2 * m + 1) β x) ↔
      l * L' (2 * m + 1 + 1) β + 2 = 0 := by
  rw [u_orthogonal_iff_odd]
  exact (hl.mul hσ).mul_right_eq_zero

/-! ### The plane `⟨s₀, c̃⟩` (pp. 53–54) -/

/-- P. 53, 1), `n` even: `g(λ, μ) = −σμ(λ + ρ'μ)`; its zeros are `μ = 0` (the point `s₀`) and
the direction `(−ρ', 1)` (the margin). -/
@[montpellier "72, 53"]
theorem fE_plane_even (m : ℕ) (β : ℕ → R) (l t : R) :
    fE (2 * m) β (fun k => (if k = 0 then l else 0) + t * y (fun _ => -2) β (2 * m + 1) k) =
      -(L (2 * m) (sh β) * t * (l + L' (2 * m + 1) β * t)) := by
  rw [fE_plane, L'_even]
  ring

/-- P. 54, `n` odd: `g(λ, μ) = −σ'μ(2λ + ρμ)`; in characteristic `2`, `g = −σ'ρ'μ²`. -/
@[montpellier "72, 54"]
theorem fE_plane_odd (m : ℕ) (β : ℕ → R) (l t : R) :
    fE (2 * m + 1) β
      (fun k => (if k = 0 then l else 0) + t * y (fun _ => -2) β (2 * m + 1 + 1) k) =
      -(L' (2 * m + 1) (sh β) * t * (2 * l + L' (2 * m + 1 + 1) β * t)) := by
  rw [fE_plane, ← two_mul_L'_odd]
  ring

/-! ### The antipodism (p. 53) -/

variable (n : ℕ) (β : ℕ → R)

/-- The antipodism `a = −id + π ⊗ c'` of p. 53, `c' = κc̃`, where `κρ = 2` (`κ = 1/ρ'` for `n`
even, `κ = 2/ρ` for `n` odd): `a = −u_{−κ}`. -/
def antipode (κ : R) : Module.End R (Fin (n + 2) → R) := -u n (fun _ => -2) β (-κ)

variable {n β}

lemma antipode_apply (κ : R) (x : Fin (n + 2) → R) :
    antipode n β κ x = -x + (κ * x 0) • ct n (fun _ => -2) β := by
  simp only [antipode, LinearMap.neg_apply, u_apply, co_zero_apply, neg_add, neg_mul, neg_smul,
    neg_neg]

/-- `⟨c', π⟩ = κρ = 2` (p. 53). -/
@[montpellier "72, 53"]
theorem antipode_pi {κ : R} (hκ : κ * ρ n (fun _ => -2) β = 2) :
    (κ • ct n (fun _ => -2) β) 0 = 2 := by
  rw [Pi.smul_apply, ← co_zero_apply (ct n (fun _ => -2) β), co_ct_zero, smul_eq_mul, hκ]

/-- The antipodism fixes `c'` (p. 53). -/
@[montpellier "72, 53"]
theorem antipode_fixes {κ : R} (hκ : κ * ρ n (fun _ => -2) β = 2) :
    antipode n β κ (κ • ct n (fun _ => -2) β) = κ • ct n (fun _ => -2) β := by
  rw [antipode_apply, antipode_pi hκ, mul_two, add_smul]
  abel

/-- `a(s₀) = c' − s₀` (p. 53, `s̃₀`). -/
@[montpellier "72, 53"]
theorem antipode_s0 (κ : R) :
    antipode n β κ (e n 0) = κ • ct n (fun _ => -2) β - e n 0 := by
  rw [antipode_apply, show (e n 0 : Fin (n + 2) → R) 0 = 1 by simp [e], mul_one]
  abel

/-- `a² = id` when `κρ = 2`. -/
theorem antipode_sq {κ : R} (hκ : κ * ρ n (fun _ => -2) β = 2) :
    antipode n β κ * antipode n β κ = 1 := by
  rw [antipode, neg_mul_neg, u_mul, ← u_zero (n := n) (μ := fun _ => -2) (β := β)]
  congr 1
  linear_combination κ * hκ

/-- The antipodism commutes with the `τᵢ` (p. 53). -/
@[montpellier "72, 53"]
theorem antipode_comm {i : ℕ} (hi : i ≤ n) (κ : R) :
    antipode n β κ * τ n (fun _ => -2) β i = τ n (fun _ => -2) β i * antipode n β κ := by
  rw [antipode, neg_mul, mul_neg, u_comm hi]

/-- `−a = u_{−κ}` has determinant `1 − κρ = −1` (p. 53: `−a` is a reflection). -/
@[montpellier "72, 53"]
theorem antipode_det {κ : R} (hκ : κ * ρ n (fun _ => -2) β = 2) :
    LinearMap.det (-antipode n β κ) = -1 := by
  rw [antipode, neg_neg, det_u]
  linear_combination -hκ

/-- The antipodism preserves `f`: `n` even, `κρ' = 1` (p. 53). -/
@[montpellier "72, 53"]
theorem fE_antipode_even (m : ℕ) (β : ℕ → R) {κ : R} (hκ : κ * L' (2 * m + 1) β = 1)
    (x : ℕ → R) :
    fE (2 * m) β (fun k => -x k + κ * x 0 * y (fun _ => -2) β (2 * m + 1) k) =
      fE (2 * m) β x := by
  have h := fE_u (2 * m) β x (-κ)
  rw [L'_even] at h
  rw [show (fun k => -x k + κ * x 0 * y (fun _ => -2) β (2 * m + 1) k) =
      fun k => (-1) * (x k + -κ * x 0 * y (fun _ => -2) β (2 * m + 1) k) from
      funext fun _ => by ring, fE_smul, h]
  linear_combination (-(κ * x 0 ^ 2 * L (2 * m) (sh β))) * hκ

/-- The antipodism preserves `f`: `n` odd, `κρ = 2` (`ρ' = ρ`, p. 53). -/
@[montpellier "72, 53"]
theorem fE_antipode_odd (m : ℕ) (β : ℕ → R) {κ : R} (hκ : κ * L' (2 * m + 1 + 1) β = 2)
    (x : ℕ → R) :
    fE (2 * m + 1) β (fun k => -x k + κ * x 0 * y (fun _ => -2) β (2 * m + 1 + 1) k) =
      fE (2 * m + 1) β x := by
  have h := fE_u (2 * m + 1) β x (-κ)
  rw [← two_mul_L'_odd] at h
  rw [show (fun k => -x k + κ * x 0 * y (fun _ => -2) β (2 * m + 1 + 1) k) =
      fun k => (-1) * (x k + -κ * x 0 * y (fun _ => -2) β (2 * m + 1 + 1) k) from
      funext fun _ => by ring, fE_smul, h]
  linear_combination (-(κ * x 0 ^ 2 * L' (2 * m + 1) (sh β))) * hκ

/-- The NB of p. 53, `2` invertible: the fixed vectors of `a` are the line of `c'`. -/
@[montpellier "72, 53"]
theorem antipode_fixed_iff_of_two {K : Type*} [Field K] {β : ℕ → K} {κ : K}
    (h2 : (2 : K) ≠ 0) (hκ : κ * ρ n (fun _ => -2) β = 2) (x : Fin (n + 2) → K) :
    antipode n β κ x = x ↔ ∃ t : K, x = t • (κ • ct n (fun _ => -2) β) := by
  rw [antipode_apply]
  constructor
  · intro h
    refine ⟨x 0 / 2, ?_⟩
    have h' : (2 : K) • x = (κ * x 0) • ct n (fun _ => -2) β := by
      rw [two_smul]; nth_rewrite 2 [← h]; abel
    rw [smul_smul, div_mul_eq_mul_div, mul_comm (x 0) κ, div_eq_inv_mul, ← smul_smul, ← h',
      smul_smul, inv_mul_cancel₀ h2, one_smul]
  · rintro ⟨t, rfl⟩
    have h0 : (t • κ • ct n (fun _ => -2) β) 0 = 2 * t := by
      rw [Pi.smul_apply, antipode_pi hκ, smul_eq_mul, mul_comm]
    rw [h0, smul_smul, show κ * (2 * t) = t * κ + t * κ by ring, add_smul]
    abel

/-- The NB of p. 53, characteristic `2`: the fixed vectors of `a` are those of `V = Ker π`. -/
@[montpellier "72, 53"]
theorem antipode_fixed_iff_of_char_two {K : Type*} [Field K] [CharP K 2] {β : ℕ → K}
    {κ : K} (hκ : κ ≠ 0) (x : Fin (n + 2) → K) :
    antipode n β κ x = x ↔ x 0 = 0 := by
  rw [antipode_apply]
  have hneg : -x = x := by
    funext i
    exact CharTwo.neg_eq (x i)
  rw [hneg, add_eq_left, smul_eq_zero, mul_eq_zero, or_iff_left, or_iff_right hκ]
  intro h
  have := congrArg (co n (n + 1)) h
  rw [co_ct_top, map_zero] at this
  exact one_ne_zero this

end Folder72Continuants

end Grothendieck
