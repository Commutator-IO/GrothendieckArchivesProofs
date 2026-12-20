/-
Copyright (c) 2026 GrothendieckArchivesProofs contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GrothendieckArchivesProofs contributors
-/
module

public import Literature.RepresentationTheory.Alderliefste2612_01515Chebotarev
public import Literature.RepresentationTheory.Alderliefste2612_01515Composite
public import Grothendieck.RepresentationTheory.Folder123KostantOpposite
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Grothendieck.Attr

/-!
# Alderliefste, hexagon:2612.01515: the prime case of Proposition 2.2

Alderliefste (AI-produced research programme; not checked by a human), hexagon:2612.01515,
version 1 (13 December 2026, https://hexagonmath.org/2612.01515v1), *Every Borel pair through
Kostant's tori in apposition is opposite exactly in types `A_{p−1}` for prime `p`, `B₂` and
`G₂*`: Proposition 2.2, prime case, read in the TeX source posted on Hexagon.

Folder 123, pp. 21–22, the letter to Kostant of 22 October 1969: in type `A_{n−1}` the question
with both Borels varying is `OpenProblems.AbelianVarieties.KostantAllPairsOppositeTypeA n`. It
fails for every composite `n` (`not_kostantAllPairsOppositeTypeA_of_not_prime`, in
`Alderliefste2612_01515Composite.lean`). This file proves it for every prime `p`
(`kostantAllPairsOppositeTypeA_of_prime`), so that the answer is « yes exactly for `n` prime »
(`kostantAllPairsOppositeTypeA_iff_prime`), as the paper states.

## The proof

Let `E' = cyclicElement p c`, all `cᵢ ≠ 0`, `γ = Π cᵢ`, `λᵖ = γ` and `ω` a primitive `p`-th root
of unity. The vectors `w_s(j) = μ_s^j / (c₀ ⋯ c_{j−1})`, `μ_s = λ ωˢ`, are eigenvectors of `E'`
for the `p` distinct eigenvalues `μ_s` (`cyclicElement_mulVec_eigenvec`), hence a basis. Let
`W` be `E'`-stable of dimension `k` and `v ∈ W` vanish on the coordinates `π(p − k), …, π(p − 1)`.
Write `v = Σ x_s w_s`. For each `s` with `x_s ≠ 0`, the polynomial `Π_{t ≠ s} (E' − μ_t)` sends
`v` to a nonzero multiple of `w_s`, so `w_s ∈ W`; hence at most `k` of the `x_s` are nonzero.
The vanishing of `v` on the `k` coordinates is then a square system with matrix
`(ω^{b_j a_i})`, up to nonzero factors on the rows, which is invertible by Chebotarev's theorem
(`Chebotarev.det_pow_mul_ne_zero`). So `x = 0` and `v = 0`.

This argument, formalised here first (merged 19 December 2026), is now lean-pool's
(`Matrix.GeneralLinearGroup.eq_zero_of_mem_of_prime` and
`Matrix.GeneralLinearGroup.inf_coordinateFlag_eq_bot_iff_prime` in
`LeanPool.NumberTheoryToolkit.ToriInApposition`, LeanPool/lean-pool#1433, over any algebraically
closed field of characteristic zero). This file keeps the statements in the form of
`OpenProblems.AbelianVarieties` and derives them from lean-pool through
`kostantAllPairsOppositeTypeA_iff`.

## Main results

* `kostantAllPairsOppositeTypeA_of_prime`: `KostantAllPairsOppositeTypeA p` for `p` prime.
* `kostantAllPairsOppositeTypeA_iff_prime`: for `n ≥ 2`, `KostantAllPairsOppositeTypeA n` iff
  `n` is prime (Proposition 2.2 and Theorem A of the paper, in type `A`).

## Discrepancies

None found.

## Not formalised

The other types of Theorem A (`B₂`, `G₂` and the failures), which need Chevalley groups.

## References

* A. Grothendieck, letter to Kostant of 22 October 1969, folder 123, pp. 21–22
* Alderliefste, hexagon:2612.01515v1, Proposition 2.2 and Theorem A
* P. E. Frenkel, « Simple proof of Chebotarev's theorem on roots of unity », arXiv:math/0312398
-/

@[expose] public section

namespace Grothendieck.Alderliefste2612_01515

open Matrix Module OpenProblems.AbelianVarieties Polynomial

variable {m : ℕ} (c : Fin (m + 1) → ℂ)

/-- `P j = c₀ ⋯ c_{j−1}` (lean-pool's `Matrix.GeneralLinearGroup.partialProd`). -/
noncomputable abbrev partialProd (j : Fin (m + 1)) : ℂ :=
  GeneralLinearGroup.partialProd c j

theorem partialProd_ne_zero (hc : ∀ i, c i ≠ 0) (j : Fin (m + 1)) : partialProd c j ≠ 0 :=
  GeneralLinearGroup.partialProd_ne_zero c hc j

theorem partialProd_zero : partialProd c 0 = 1 :=
  GeneralLinearGroup.partialProd_zero c

theorem partialProd_succ {j : Fin (m + 1)} (hj : (j : ℕ) < m) :
    partialProd c (j + 1) = partialProd c j * c j :=
  GeneralLinearGroup.partialProd_add_one c hj

theorem partialProd_last_mul : partialProd c (Fin.last m) * c (Fin.last m) = ∏ i, c i :=
  GeneralLinearGroup.partialProd_last_mul c

variable {ω : ℂ} (hω : IsPrimitiveRoot ω (m + 1)) {lam : ℂ} (hlam : lam ^ (m + 1) = ∏ i, c i)

include hω hlam in
/-- **The prime case.** For `p = m + 1` prime, every coordinate flag is opposite to every
`E'`-stable complete flag: lean-pool's `Matrix.GeneralLinearGroup.eq_zero_of_mem_of_prime`, whose
proof is the one described above. -/
theorem opposite_of_prime [Fact (m + 1).Prime] (hc : ∀ i, c i ≠ 0)
    (π : Equiv.Perm (Fin (m + 1))) (W : Submodule ℂ (Fin (m + 1) → ℂ)) (k : ℕ)
    (hk : k ≤ m + 1) (hdim : finrank ℂ W = k)
    (hW : ∀ v ∈ W, cyclicElement (m + 1) c *ᵥ v ∈ W) (v : Fin (m + 1) → ℂ) (hv : v ∈ W)
    (hvan : ∀ j : Fin (m + 1), m + 1 - k ≤ (j : ℕ) → v (π j) = 0) : v = 0 :=
  GeneralLinearGroup.eq_zero_of_mem_of_prime c hω hlam hc π W k hk hdim hW v hv hvan

/-- **Theorem A in type `A`**: for `n ≥ 2`, every Borel pair through Kostant's tori in apposition
in `PGL_n` is opposite iff `n` is prime. Through `kostantAllPairsOppositeTypeA_iff`, this is
lean-pool's `Matrix.GeneralLinearGroup.inf_coordinateFlag_eq_bot_iff_prime` over `ℂ`. -/
@[montpellier "123, 21–22"]
theorem kostantAllPairsOppositeTypeA_iff_prime {n : ℕ} (hn : 2 ≤ n) :
    KostantAllPairsOppositeTypeA n ↔ n.Prime :=
  kostantAllPairsOppositeTypeA_iff.trans (GeneralLinearGroup.inf_coordinateFlag_eq_bot_iff_prime hn)

/-- **Proposition 2.2, prime case**: `KostantAllPairsOppositeTypeA p` for every prime `p`. -/
@[montpellier "123, 21–22"]
theorem kostantAllPairsOppositeTypeA_of_prime {p : ℕ} (hp : p.Prime) :
    KostantAllPairsOppositeTypeA p :=
  (kostantAllPairsOppositeTypeA_iff_prime hp.two_le).2 hp

end Grothendieck.Alderliefste2612_01515
