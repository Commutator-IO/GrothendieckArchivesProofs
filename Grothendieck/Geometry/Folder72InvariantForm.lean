/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import Grothendieck.Geometry.Folder72Antipode
import Grothendieck.Attr

/-!
# Folder 72: the invariance criterion of p. 16 and the canonical form `f` of `E`

Folder 72 of the Montpellier fonds (« Polyèdres réguliers et hyperpolyèdres réguliers (Calculs en
dimension quelconque) », transcription `transcripts/72/batch-01.fr.tex` and `batch-02.fr.tex`,
modernised reading `transcripts/72/72.modern.tex`). Page numbers are ours (the archive's).

## Main results

* `quad_transvection`: for a quadratic form `f` of polar form `φ`, a vector `a` and a linear
  form `a'`, `f(x + a'(x) a) = f(x) + a'(x) (f(a) a'(x) + φ(a, x))`.
* `quad_invariant_iff` (p. 16): `f` is invariant under `τ = id + a' ⊗ a` iff
  `f(a) a' + ψ(a) = 0`, where `ψ(a) = φ(a, ·)`, as soon as `a'` takes the value `1`, over any
  commutative ring; `quad_invariant_iff_of_field`: over a field, as soon as `a' ≠ 0`.
* `polar_of_invariant` (p. 16): then `φ(aᵢ, aⱼ) = −f(aᵢ) ⟨aⱼ, aᵢ^∨⟩`, so `φ(aᵢ, aⱼ) = 0` when
  `⟨aⱼ, aᵢ^∨⟩ = 0` (`i`, `j` non consecutive); `pairing_self_of_invariant` (p. 16): if `f(a)`
  is a unit, `⟨a, a^∨⟩ = −2`, i.e. `λ = −1` in the normalisation `⟨aᵢ, aᵢ^∨⟩ = λᵢ − 1` of p. 15.
* `fE_τ` (p. 39): the form `f` of `E` (`fE`, p. 47) is invariant under the reflections
  `τᵢ = id + a'ᵢ ⊗ aᵢ` of `E` (`μᵢ = −2`), and `fE_unique` (p. 39): it is the only quadratic
  form on `E` invariant under them with `f(a₋₁) = f(s₀) = 0` and `f(a₀) = 1`, over any
  commutative ring.

## Not formalised

The correspondence of p. 16 between invariant forms that are `≠ 0` on every fibre and invariant
hyperquadrics of `C = P(V)`: it needs projective bundles over a base.

## References

* A. Grothendieck, folder 72, pp. 15–16, 39; modernised reading `transcripts/72/72.modern.tex`.
-/

@[expose] public section

open Finset

namespace Grothendieck

namespace Folder72Continuants

open Grothendieck.Folder72

variable {R : Type*} [CommRing R]

/-! ### The criterion of p. 16 -/

section Criterion

variable {M : Type*} [AddCommGroup M] [Module R M]

/-- `f(x + a'(x) a) = f(x) + a'(x) (f(a) a'(x) + φ(a, x))`, `φ` the polar form of `f`. -/
theorem quad_transvection (Q : QuadraticForm R M) (a : M) (a' : Module.Dual R M) (x : M) :
    Q (x + a' x • a) = Q x + a' x * (Q a * a' x + QuadraticMap.polar Q a x) := by
  have h1 : Q (x + a' x • a) = Q x + Q (a' x • a) + QuadraticMap.polar Q x (a' x • a) := by
    rw [QuadraticMap.polar]; ring
  rw [h1, QuadraticMap.map_smul, QuadraticMap.polar_smul_right, QuadraticMap.polar_comm,
    smul_eq_mul, smul_eq_mul]
  ring

/-- **Page 16.** The form `f` is invariant under `τ = id + a' ⊗ a` iff `f(a) a' + ψ(a) = 0`,
`ψ(a) = φ(a, ·)`, as soon as `a'` takes the value `1` (any commutative ring). -/
@[montpellier "72, 16"]
theorem quad_invariant_iff (Q : QuadraticForm R M) (a : M) (a' : Module.Dual R M) {e : M}
    (he : a' e = 1) :
    (∀ x, Q (x + a' x • a) = Q x) ↔ Q a • a' + QuadraticMap.polarBilin Q a = 0 := by
  have hg : ∀ x, (Q a • a' + QuadraticMap.polarBilin Q a) x =
      Q a * a' x + QuadraticMap.polar Q a x := fun x => by simp
  constructor
  · intro h
    have h0 : ∀ x, a' x * (Q a * a' x + QuadraticMap.polar Q a x) = 0 := fun x => by
      have := h x
      rwa [quad_transvection, add_eq_left] at this
    have h1 : Q a + QuadraticMap.polar Q a e = 0 := by
      have := h0 e; rwa [he, one_mul, mul_one] at this
    refine LinearMap.ext fun x => ?_
    rw [hg, LinearMap.zero_apply]
    have h2 := h0 (x + (1 - a' x) • e)
    have ha : a' (x + (1 - a' x) • e) = 1 := by
      rw [map_add, map_smul, he, smul_eq_mul, mul_one]; ring
    rw [ha, one_mul, mul_one, QuadraticMap.polar_add_right, QuadraticMap.polar_smul_right,
      smul_eq_mul] at h2
    linear_combination h2 - (1 - a' x) * h1
  · intro h x
    have := LinearMap.congr_fun h x
    rw [hg, LinearMap.zero_apply] at this
    rw [quad_transvection, this, mul_zero, add_zero]

/-- **Page 16**, over a field: invariance iff `f(a) a' + ψ(a) = 0`, for `a' ≠ 0`. -/
@[montpellier "72, 16"]
theorem quad_invariant_iff_of_field {K : Type*} [Field K] {V : Type*} [AddCommGroup V]
    [Module K V] (Q : QuadraticForm K V) (a : V) {a' : Module.Dual K V} (ha' : a' ≠ 0) :
    (∀ x, Q (x + a' x • a) = Q x) ↔ Q a • a' + QuadraticMap.polarBilin Q a = 0 := by
  obtain ⟨x, hx⟩ := DFunLike.ne_iff.1 ha'
  refine quad_invariant_iff Q a a' (e := (a' x)⁻¹ • x) ?_
  rw [map_smul, smul_eq_mul, inv_mul_cancel₀ (by simpa using hx)]

/-- **Page 16.** Under the criterion, `φ(a, b) = −f(a) ⟨b, a'⟩`; in particular `φ(a, b) = 0`
when `⟨b, a'⟩ = 0` (`φ(aᵢ, aⱼ) = 0` for `i`, `j` non consecutive). -/
@[montpellier "72, 16"]
theorem polar_of_invariant {Q : QuadraticForm R M} {a : M} {a' : Module.Dual R M}
    (h : Q a • a' + QuadraticMap.polarBilin Q a = 0) (b : M) :
    QuadraticMap.polar Q a b = -(Q a * a' b) ∧ (a' b = 0 → QuadraticMap.polar Q a b = 0) := by
  have h1 := LinearMap.congr_fun h b
  simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    QuadraticMap.polarBilin_apply_apply, LinearMap.zero_apply] at h1
  refine ⟨by linear_combination h1, fun hb => ?_⟩
  rw [hb, mul_zero, zero_add] at h1
  exact h1

/-- **Page 16.** If `f` is invariant and `f(a)` is a unit, then `⟨a, a'⟩ = −2`: with
`⟨aᵢ, aᵢ^∨⟩ = λᵢ − 1` (p. 15), `λᵢ = −1` is necessary. -/
@[montpellier "72, 16"]
theorem pairing_self_of_invariant {Q : QuadraticForm R M} {a : M} {a' : Module.Dual R M}
    {e : M} (he : a' e = 1) (h : ∀ x, Q (x + a' x • a) = Q x) (hQ : IsUnit (Q a)) :
    a' a = -2 := by
  have h1 := (polar_of_invariant ((quad_invariant_iff Q a a' he).1 h) a).1
  rw [QuadraticMap.polar_self, nsmul_eq_mul, Nat.cast_ofNat] at h1
  have h2 : Q a * (a' a + 2) = 0 := by linear_combination h1
  have := hQ.mul_right_eq_zero.1 h2
  linear_combination this

end Criterion

/-! ### The canonical form of `E` (p. 39) -/

/-- **Page 39.** The form `f` of `E` is invariant under the reflections `τᵢ` of `E`
(`μᵢ = −2`, the « `μᵢ = 2` » of the page). -/
@[montpellier "72, 39"]
theorem fE_τ {n i : ℕ} (hi : i ≤ n) (β : ℕ → R) (x : Fin (n + 2) → R) :
    fE n β (fun k => co n k (τ n (fun _ => -2) β i x)) = fE n β (fun k => co n k x) := by
  set X : ℕ → R := fun k => co n k x with hX
  set t := F n (fun _ => -2) β i x with ht
  have hT : ∀ k, co n k (τ n (fun _ => -2) β i x) = X k + if k = i + 1 then t else 0 := by
    intro k
    rw [τ_apply, map_add, map_smul, co_e _ _ (by omega), smul_eq_mul]
    split_ifs <;> simp [hX, ht]
  have htX : t = X i - 2 * X (i + 1) + β i * X (i + 2) := by
    rw [ht, F_apply]; simp only [hX]; ring
  simp only [hT]
  have hsq : ∀ k, c β k * (X (k + 1) + if k + 1 = i + 1 then t else 0) ^ 2 =
      c β k * X (k + 1) ^ 2 + if k = i then c β i * (2 * X (i + 1) * t + t ^ 2) else 0 := by
    intro k
    split_ifs with h1 h2 h2
    · subst h2; ring
    · omega
    · omega
    · ring
  have hcr : ∀ k, c β k * (X k + if k = i + 1 then t else 0) *
      (X (k + 1) + if k + 1 = i + 1 then t else 0) =
      (c β k * X k * X (k + 1) + if k = i then c β i * X i * t else 0) +
        if k = i + 1 then c β (i + 1) * t * X (i + 2) else 0 := by
    intro k
    split_ifs <;> subst_vars <;> first | (exfalso; omega) | ring
  simp only [fE, hsq, hcr, sum_add_distrib, sum_ite_eq', mem_range,
    show i < n + 1 by omega, ↓reduceIte]
  have hlast : (if i + 1 < n + 1 then c β (i + 1) * t * X (i + 2) else 0) =
      c β (i + 1) * t * X (i + 2) := by
    split_ifs with h
    · rfl
    · rw [hX]; simp only; rw [co_of_le (by omega), mul_zero]
  rw [hlast, c_succ, htX]
  ring

/-- The expansion of a quadratic form along a family: `f(Σ xⱼvⱼ) = Σ xⱼ² f(vⱼ) +
Σ_{i < j} xᵢxⱼ φ(vᵢ, vⱼ)`. -/
lemma quad_sum {M : Type*} [AddCommGroup M] [Module R M] (Q : QuadraticForm R M) (v : ℕ → M)
    (x : ℕ → R) (m : ℕ) :
    Q (∑ j ∈ range m, x j • v j) = ∑ j ∈ range m,
      (x j ^ 2 * Q (v j) + x j * ∑ i ∈ range j, x i * QuadraticMap.polar Q (v i) (v j)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hp : QuadraticMap.polar Q (∑ j ∈ range m, x j • v j) (x m • v m) =
        x m * ∑ i ∈ range m, x i * QuadraticMap.polar Q (v i) (v m) := by
      rw [← QuadraticMap.polarBilin_apply_apply, map_sum, LinearMap.sum_apply, mul_sum]
      refine sum_congr rfl fun i _ => ?_
      simp only [map_smul, LinearMap.smul_apply, QuadraticMap.polarBilin_apply_apply,
        smul_eq_mul]
    have h1 : ∀ y z : M, Q (y + z) = Q y + Q z + QuadraticMap.polar Q y z := fun y z => by
      rw [QuadraticMap.polar]; ring
    rw [sum_range_succ, h1, ih, hp, QuadraticMap.map_smul, smul_eq_mul, sum_range_succ]
    ring

/-- **Page 39.** The form `f` of `E` is the only quadratic form on `E` invariant under the
`τᵢ` (`μᵢ = −2`) with `f(a₋₁) = f(s₀) = 0` and `f(a₀) = 1` (any commutative ring). -/
@[montpellier "72, 39"]
theorem fE_unique {n : ℕ} (β : ℕ → R) (Q : QuadraticForm R (Fin (n + 2) → R))
    (hinv : ∀ i ≤ n, ∀ x, Q (τ n (fun _ => -2) β i x) = Q x) (h0 : Q (e n 0) = 0)
    (h1 : Q (e n 1) = 1) (x : Fin (n + 2) → R) : Q x = fE n β (fun k => co n k x) := by
  -- the criterion for each `τᵢ`, read on the basis
  have hcrit : ∀ i ≤ n, ∀ j, QuadraticMap.polar Q (e n (i + 1)) (e n j) =
      -(Q (e n (i + 1)) * F n (fun _ => -2) β i (e n j)) := by
    intro i hi j
    have h := (quad_invariant_iff Q (e n (i + 1)) (F n (fun _ => -2) β i) (F_e_self i hi)).1
      (fun x => by rw [← τ_apply]; exact hinv i hi x)
    exact (polar_of_invariant h (e n j)).1
  -- `f(a_i) = c_i`
  have hval : ∀ i ≤ n, Q (e n (i + 1)) = c β i := by
    intro i hi
    induction i with
    | zero => simpa [c] using h1
    | succ i ih =>
      have ha := hcrit i (by omega) (i + 2)
      have hb := hcrit (i + 1) hi (i + 1)
      rw [QuadraticMap.polar_comm, F_e_self (i + 1) hi, mul_one] at hb
      rw [F_e_succ_succ, ih (by omega)] at ha
      simp only [show i + 2 < n + 2 by omega, ↓reduceIte] at ha
      rw [show i + 1 + 1 = i + 2 by ring] at hb ⊢
      rw [c_succ]
      linear_combination hb - ha
  -- the polar form on the basis, below the diagonal
  have hpol : ∀ l ≤ n, ∀ i < l + 1, QuadraticMap.polar Q (e n i) (e n (l + 1)) =
      if i = l then -c β l else 0 := by
    intro l hl i hil
    rw [QuadraticMap.polar_comm, hcrit l hl i, hval l hl, F_apply, co_e _ _ (by omega),
      co_e _ _ (by omega), co_e _ _ (by omega)]
    split_ifs <;> first | (exfalso; omega) | ring
  have hx : x = ∑ j ∈ range (n + 2), co n j x • e n j := by
    conv_lhs => rw [sum_e x]
    rw [← Fin.sum_univ_eq_sum_range (fun j => co n j x • e n j)]
    refine sum_congr rfl fun j _ => ?_
    rw [co_of_lt j.isLt]
  conv_lhs => rw [hx]
  rw [quad_sum, sum_range_succ', fE]
  simp only [range_zero, sum_empty, mul_zero, add_zero, h0]
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun l hl => ?_
  rw [mem_range] at hl
  rw [hval l (by omega)]
  have hs : ∑ i ∈ range (l + 1), co n i x * QuadraticMap.polar Q (e n i) (e n (l + 1)) =
      -(c β l * co n l x) := by
    rw [sum_congr rfl fun i hi => by rw [hpol l (by omega) i (mem_range.1 hi)]]
    simp only [mul_ite, mul_zero, sum_ite_eq', mem_range, show l < l + 1 by omega, ↓reduceIte]
    ring
  rw [hs]
  ring

end Folder72Continuants

end Grothendieck
