/-
Copyright (c) 2026 GrothendieckArchivesProofs contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GrothendieckArchivesProofs contributors
-/
module

public import Literature.RepresentationTheory.Alderliefste2612_01515OppositeBorels
import Grothendieck.Attr

/-!
# Alderliefste, hexagon:2612.01515: the composite case in type `A`

Alderliefste (AI-produced research programme; not checked by a human), hexagon:2612.01515,
version 1 (https://hexagonmath.org/2612.01515v1), Proposition 2.2, negative half: when `n` is
composite, some Borel subgroup through the diagonal torus and some Borel subgroup through the
torus in apposition are not opposite. `Alderliefste2612_01515OppositeBorels.lean` checks the
smallest case `n = 4` (Example 2.3); this file checks every composite `n`.

Montpellier folder 123, pp. 21–22: Grothendieck's letter to Kostant asks whether `B ⊇ T` and
`B' ⊇ T'` are in general position for some or for all choices. In type `A`, the « for all »
question is `OpenProblems.AbelianVarieties.KostantAllPairsOppositeTypeA`.

## The construction

Write `n = a b` with `2 ≤ b ≤ a`, and let `ζ` be a primitive `n`-th root of unity. The vector
`x = 1_{a ∣ j}`, supported on the `b` multiples of `a`, is the average of the `a` Fourier
vectors `v_{m b}`, `m < a`, since `ζ^b` is a primitive `a`-th root of unity. So `x` lies in the
step of dimension `a` of a Fourier flag that lists the `v_{m b}` first, which is stable under the
cyclic element. It also lies in the coordinate step of dimension `n - a` of an ordering that
lists the multiples of `a` first, since `b ≤ n - a`. Both steps contain `x ≠ 0`, so the two
flags are not opposite. For `n = 4` (`a = b = 2`) this is Example 2.3 with `e₀ + e₂` in place of
`e₁ + e₃`.

## Main results

* `not_kostantAllPairsOppositeTypeA_mul`: the question fails for `n = a b`, `2 ≤ b ≤ a`.
* `not_kostantAllPairsOppositeTypeA_of_not_prime`: it fails for every composite `n ≥ 2`.

The positive half, every pair opposite for `n` prime, is
`kostantAllPairsOppositeTypeA_of_prime` in `Alderliefste2612_01515Prime.lean`, through
Chebotarev's theorem on the minors of the Fourier matrix of prime order.
-/

@[expose] public section

namespace Grothendieck.Alderliefste2612_01515

open Matrix Module Submodule Finset

/-- An embedding `Fin m ↪ Fin n` extends to a permutation of `Fin n` along `Fin.castLE`. -/
theorem exists_perm_castLE_eq {m n : ℕ} (hm : m ≤ n) (f : Fin m ↪ Fin n) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i : Fin m, σ (Fin.castLE hm i) = f i := by
  let g : Fin m ↪ Fin n := Fin.castLEEmb hm
  let e : { x // x ∈ Set.range g } ≃ { x // x ∈ Set.range f } :=
    g.toEquivRange.symm.trans f.toEquivRange
  refine ⟨Equiv.extendSubtype e, fun i => ?_⟩
  have hi : g i ∈ Set.range g := ⟨i, rfl⟩
  rw [show Fin.castLE hm i = g i from rfl, Equiv.extendSubtype_apply_of_mem e _ hi]
  simp [e, Function.Embedding.toEquivRange_symm_apply_self]

variable {a b : ℕ} {ζ : ℂ}

/-- The sum of the `a` Fourier vectors `v_{m b}`, `m < a`, at the coordinate `j`: `a` if
`a ∣ j`, `0` otherwise (`ζ^b` is a primitive `a`-th root of unity). -/
theorem sum_pow_mul_pow (hζ : IsPrimitiveRoot ζ (a * b)) (hb : 0 < b) (j : ℕ) :
    ∑ m ∈ range a, (ζ ^ (m * b)) ^ j = if a ∣ j then (a : ℂ) else 0 := by
  have hω : IsPrimitiveRoot (ζ ^ b) a := by
    simpa [Nat.mul_div_cancel _ hb] using hζ.pow_of_dvd hb.ne' (dvd_mul_left b a)
  have h : ∀ m, (ζ ^ (m * b)) ^ j = ((ζ ^ b) ^ j) ^ m := fun m => by
    rw [← pow_mul, ← pow_mul, ← pow_mul]; ring_nf
  simp_rw [h]
  split_ifs with hj
  · rw [(hω.pow_eq_one_iff_dvd j).2 hj]; simp
  · have h1 : (ζ ^ b) ^ j ≠ 1 := fun h' => hj ((hω.pow_eq_one_iff_dvd j).1 h')
    rw [geom_sum_eq h1, ← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow, sub_self,
      zero_div]

/-- The indicator of the multiples of `a` in `Fin (a b)`. -/
def multIndicator (a b : ℕ) : Fin (a * b) → ℂ := fun j => if a ∣ (j : ℕ) then 1 else 0

/-- The indicator of the multiples of `a` is the average of the Fourier vectors `v_{m b}`. -/
theorem multIndicator_eq (hζ : IsPrimitiveRoot ζ (a * b)) (ha : 0 < a) (hb : 0 < b) :
    multIndicator a b = (a : ℂ)⁻¹ • ∑ m : Fin a,
      fourierVec ζ (⟨m * b, by nlinarith [m.isLt]⟩ : Fin (a * b)) := by
  funext j
  have hs := sum_pow_mul_pow hζ hb j
  rw [← Fin.sum_univ_eq_sum_range] at hs
  simp only [Pi.smul_apply, Finset.sum_apply, fourierVec, smul_eq_mul, hs, multIndicator]
  split_ifs <;> simp [ha.ne']

/-- **Proposition 2.2 of hexagon:2612.01515, negative half, for `n = a b` with `2 ≤ b ≤ a`**:
Grothendieck's question to Kostant with both Borels varying fails in type `A_{ab-1}`. -/
@[montpellier "123, 21–22"]
theorem not_kostantAllPairsOppositeTypeA_mul (hb : 2 ≤ b) (hba : b ≤ a) :
    ¬ OpenProblems.AbelianVarieties.KostantAllPairsOppositeTypeA (a * b) := by
  intro h
  have ha : 0 < a := by omega
  have hb0 : 0 < b := by omega
  have hn : a * b ≠ 0 := by positivity
  have hζ := Complex.isPrimitiveRoot_exp (a * b) hn
  set ζ := Complex.exp (2 * Real.pi * Complex.I / (a * b : ℕ))
  have hab : a ≤ a * b := Nat.le_mul_of_pos_right a hb0
  have hba' : b ≤ a * b := Nat.le_mul_of_pos_left b ha
  -- the Fourier ordering: `v_{m b}`, `m < a`, first
  obtain ⟨σ, hσ⟩ := exists_perm_castLE_eq hab
    ⟨fun m : Fin a => (⟨m * b, by nlinarith [m.isLt]⟩ : Fin (a * b)), fun m m' hm => by
      simp only [Fin.mk.injEq, Nat.mul_left_inj hb0.ne'] at hm; exact Fin.ext hm⟩
  -- the coordinate ordering: the multiples of `a` first
  obtain ⟨π, hπ⟩ := exists_perm_castLE_eq hba'
    ⟨fun i : Fin b => (⟨i * a, by nlinarith [i.isLt]⟩ : Fin (a * b)), fun i i' hi => by
      simp only [Fin.mk.injEq, Nat.mul_left_inj ha.ne'] at hi; exact Fin.ext hi⟩
  have hV := isCompleteFlag_fourierFlag hζ σ
  have hk : a < a * b + 1 := by omega
  -- `x` lies in the Fourier step of dimension `a`
  have hx : multIndicator a b ∈ fourierFlag ζ σ ⟨a, hk⟩ := by
    rw [multIndicator_eq hζ ha hb0]
    refine smul_mem _ _ (sum_mem fun m _ => subset_span ⟨m, ?_⟩)
    simp only
    exact congrArg (fourierVec ζ) (hσ m)
  -- `x` vanishes at the coordinates `π j`, `j ≥ a b - a`
  have hz : ∀ j : Fin (a * b), a * b - a ≤ (j : ℕ) → multIndicator a b (π j) = 0 := by
    intro j hj
    simp only [multIndicator, ite_eq_right_iff, one_ne_zero, imp_false]
    rintro ⟨i, hi⟩
    have hib : i < b := by
      by_contra hc
      have := (π j).isLt
      rw [hi] at this
      nlinarith
    have : π j = π (Fin.castLE hba' ⟨i, hib⟩) := by
      rw [hπ]; exact Fin.ext (by simp [hi, mul_comm])
    have hj' := congrArg Fin.val (π.injective this)
    simp only [Fin.val_castLE] at hj'
    have : b ≤ a * b - a := by
      have : a * (b - 1) = a * b - a := by rw [Nat.mul_sub_one]
      have : b ≤ a * (b - 1) := by nlinarith [Nat.sub_add_cancel (by omega : 1 ≤ b)]
      omega
    omega
  have h0 := h 1 (fun _ => one_ne_zero) π (fourierFlag ζ σ) hV.1 hV.2
    (fun k _ hv => cyclicElement_mulVec_mem_fourierFlag hζ σ k hv) ⟨a, hk⟩ _ hx hz
  have := congrFun h0 ⟨0, by positivity⟩
  simp [multIndicator] at this

/-- **Grothendieck's question to Kostant, both Borels varying, fails for every composite `n`**
(Proposition 2.2 of hexagon:2612.01515, negative half). Write `n = a p` with `p` the least prime
factor, so that `p ≤ a`. -/
@[montpellier "123, 21–22"]
theorem not_kostantAllPairsOppositeTypeA_of_not_prime {n : ℕ} (hn : 2 ≤ n) (hp : ¬ n.Prime) :
    ¬ OpenProblems.AbelianVarieties.KostantAllPairsOppositeTypeA n := by
  set p := n.minFac
  have hp2 : 2 ≤ p := (Nat.minFac_prime (by omega)).two_le
  have hsq : p ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hp
  have hpa : p ≤ n / p := (Nat.le_div_iff_mul_le (by omega)).2 (by nlinarith)
  have hn' : n = n / p * p := (Nat.div_mul_cancel n.minFac_dvd).symm
  rw [hn']
  exact not_kostantAllPairsOppositeTypeA_mul hp2 hpa

end Grothendieck.Alderliefste2612_01515
