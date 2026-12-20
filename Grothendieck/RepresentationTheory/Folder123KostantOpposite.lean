/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import OpenProblems.AbelianVarieties
public import LeanPool.NumberTheoryToolkit.WeightedCyclicShift
import Grothendieck.Attr

/-!
# Folder 123: Kostant's opposite Borels in type `A`

The letter to Kostant of 22 October 1969 (folder 123, pp. 21–22) asks whether, for maximal tori
`T, T'` in apposition and Borel subgroups `B ⊇ T`, `B' ⊇ T'`, the Borels `B` and `B'` are in
general position « for some or for all » such quadruples. Problem p:kostant of the note on the
open problems (`docs/problems/article.tex`) states, for `PGL_n(ℂ)`, the special case where `B` is
the Borel defining the cyclic element and only `B'` varies, as
`OpenProblems.AbelianVarieties.KostantOppositeTypeA`; this file proves that proposition for every
`n` (`kostantOppositeTypeA`). A special case of the question, not the question: with `B` varying
too (`OpenProblems.AbelianVarieties.KostantAllPairsOppositeTypeA`) the answer is no for `n = 4`
(`Literature/RepresentationTheory/Alderliefste2612_01515OppositeBorels.lean`) and yes for
`n ≤ 3` (`Grothendieck/RepresentationTheory/Folder123KostantAllPairs.lean`). The classical types
`B`, `C`, `D` (`B` fixed) are in `Grothendieck/RepresentationTheory/Folder123KostantClassical.lean`;
the exceptional types stay open.

## Main results

* `kostantOppositeTypeA`: the proposition `OpenProblems.AbelianVarieties.KostantOppositeTypeA`,
  for every `n`.
* `shiftInv_mem`, `opposite`: the steps of the proof below.

## Implementation notes

The proof uses no eigenvectors. Let `E' = cyclicElement n c`, all `cᵢ ≠ 0`, and let `W` be an
`E'`-stable subspace of dimension `k`. The weighted shift `x ↦ (x_{j-1} / c_{j-1})_j` (indices mod
`n`, `shiftInv`) is a left inverse of `E'`, so `E'` is injective, hence bijective on `W`, and `W`
is stable under `shiftInv` (`shiftInv_mem`). If `v ∈ W` is nonzero and vanishes on the coordinates
of index `≥ n - k`, let `p < n - k` be the largest index with `v_p ≠ 0`. For `r ≤ k` the vector
`shiftInv^r v` vanishes above `p + r` and not at `p + r` (no index wraps around, since
`p + k < n`), so the `k + 1` vectors `v, shiftInv v, …, shiftInv^k v` of `W` are linearly
independent, which contradicts `dim W = k` (`opposite`).

The general lemmas (the weighted shift and its inverse, `opposite`) are imported from lean-pool
(`LeanPool.NumberTheoryToolkit.WeightedCyclicShift`, LeanPool/lean-pool#1433, adapted from this
file, over any field); the names above are kept as aliases.

## Not formalised

The types other than `A` stay open.

## References

* A. Grothendieck, letter to Kostant of 22 October 1969, folder 123, pp. 21–22
* problem p:kostant of `docs/problems/article.tex`
-/

@[expose] public section


namespace Grothendieck.Folder123KostantOpposite

open Matrix Module OpenProblems.AbelianVarieties

/-- `cyclicElement n c` is lean-pool's weighted cyclic shift `Matrix.weightedCyclicShift n c`
(`LeanPool.NumberTheoryToolkit.WeightedCyclicShift`), over `ℂ`. -/
theorem cyclicElement_eq_weightedCyclicShift (n : ℕ) (c : Fin n → ℂ) :
    cyclicElement n c = weightedCyclicShift n c :=
  rfl

variable {m : ℕ} (c : Fin (m + 1) → ℂ)

/-- `(E' x)ᵢ = cᵢ x_{i+1}`, indices mod `m + 1`: lean-pool's
`Matrix.weightedCyclicShift_mulVec_apply`. -/
theorem cyclicElement_mulVec_apply (x : Fin (m + 1) → ℂ) (i : Fin (m + 1)) :
    (cyclicElement (m + 1) c *ᵥ x) i = c i * x (i + 1) :=
  weightedCyclicShift_mulVec_apply c x i

/-- The inverse of `cyclicElement`: shift the coordinates up by one (mod `m + 1`), dividing by
the weights; lean-pool's `Matrix.weightedCyclicUnshift`. -/
noncomputable abbrev shiftInv (x : Fin (m + 1) → ℂ) : Fin (m + 1) → ℂ :=
  weightedCyclicUnshift c x

/-- lean-pool's `Matrix.weightedCyclicUnshift_mulVec`. -/
theorem shiftInv_cyclicElement (hc : ∀ i, c i ≠ 0) (x : Fin (m + 1) → ℂ) :
    shiftInv c (cyclicElement (m + 1) c *ᵥ x) = x :=
  weightedCyclicUnshift_mulVec c hc x

/-- An `E'`-stable subspace is `shiftInv`-stable: `E'` is injective, so bijective on it.
lean-pool's `Matrix.weightedCyclicUnshift_mem`. -/
theorem shiftInv_mem (hc : ∀ i, c i ≠ 0) (W : Submodule ℂ (Fin (m + 1) → ℂ))
    (hE : ∀ v ∈ W, cyclicElement (m + 1) c *ᵥ v ∈ W) {w : Fin (m + 1) → ℂ} (hw : w ∈ W) :
    shiftInv c w ∈ W :=
  weightedCyclicUnshift_mem c hc W hE hw

/-- A `k`-dimensional `E'`-stable subspace meets `F_{m+1-k}` (the vectors whose coordinates of
index `≥ m + 1 - k` vanish) in `0`: lean-pool's
`Matrix.eq_zero_of_mem_of_weightedCyclicShift_mulVec_mem`, whose proof is the one described in
the implementation notes above. -/
theorem opposite (hc : ∀ i, c i ≠ 0) (W : Submodule ℂ (Fin (m + 1) → ℂ)) (k : ℕ)
    (hW : finrank ℂ W = k) (hE : ∀ v ∈ W, cyclicElement (m + 1) c *ᵥ v ∈ W)
    (v : Fin (m + 1) → ℂ) (hv : v ∈ W)
    (h0 : ∀ j : Fin (m + 1), m + 1 - k ≤ (j : ℕ) → v j = 0) : v = 0 :=
  eq_zero_of_mem_of_weightedCyclicShift_mulVec_mem c hc W k hW hE v hv h0

/-- **p:kostant in type `A_{n-1}`, `B` fixed** (folder 123, pp. 21–22): for `G = PGL_n(ℂ)`, the
upper triangular Borel and any Borel containing the centraliser of a cyclic element are opposite.
The upper triangular Borel is the one defining the cyclic element; for an arbitrary Borel through
the diagonal torus the statement fails for `n = 4` (`KostantAllPairsOppositeTypeA`). -/
@[montpellier "123, 21–22"]
theorem kostantOppositeTypeA (n : ℕ) : KostantOppositeTypeA n := by
  intro c hc V _ hdim hstab k v hv h0
  cases n with
  | zero => funext j; exact j.elim0
  | succ m => exact opposite c hc (V k) k (hdim k) (hstab k) v hv h0

end Grothendieck.Folder123KostantOpposite
