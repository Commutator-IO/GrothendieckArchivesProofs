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

The construction is lean-pool's (`Matrix.GeneralLinearGroup.fourierFlag_inf_coordinateFlag_ne_bot`
in `LeanPool.NumberTheoryToolkit.ToriInApposition`, LeanPool/lean-pool#1433, adapted from this
file, over any field of characteristic zero); this file reads it in the statement of
`OpenProblems.AbelianVarieties`.

## Main results

* `not_kostantAllPairsOppositeTypeA_mul`: the question fails for `n = a b`, `2 ≤ b ≤ a`.
* `not_kostantAllPairsOppositeTypeA_of_not_prime`: it fails for every composite `n ≥ 2`.

The positive half, every pair opposite for `n` prime, is
`kostantAllPairsOppositeTypeA_of_prime` in `Alderliefste2612_01515Prime.lean`, through
Chebotarev's theorem on the minors of the Fourier matrix of prime order.
-/

@[expose] public section

namespace Grothendieck.Alderliefste2612_01515

open Matrix

variable {a b : ℕ}

/-- **Proposition 2.2 of hexagon:2612.01515, negative half, for `n = a b` with `2 ≤ b ≤ a`**:
Grothendieck's question to Kostant with both Borels varying fails in type `A_{ab-1}`. The
construction above is lean-pool's `Matrix.GeneralLinearGroup.fourierFlag_inf_coordinateFlag_ne_bot`
(adapted from this file), read through `kostantAllPairsOppositeTypeA_iff`. -/
@[montpellier "123, 21–22"]
theorem not_kostantAllPairsOppositeTypeA_mul (hb : 2 ≤ b) (hba : b ≤ a) :
    ¬ OpenProblems.AbelianVarieties.KostantAllPairsOppositeTypeA (a * b) := by
  rw [kostantAllPairsOppositeTypeA_iff]
  intro h
  have hζ := Complex.isPrimitiveRoot_exp (a * b) (Nat.mul_ne_zero (by omega) (by omega))
  obtain ⟨π, σ, k, hk⟩ := GeneralLinearGroup.fourierFlag_inf_coordinateFlag_ne_bot hζ hb hba
  exact hk (h 1 (fun _ => one_ne_zero) π _ (GeneralLinearGroup.isCompleteFlag_fourierFlag hζ σ)
    (fun k _ hv => GeneralLinearGroup.weightedCyclicShift_one_mulVec_mem_fourierFlag hζ σ k hv) k)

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
