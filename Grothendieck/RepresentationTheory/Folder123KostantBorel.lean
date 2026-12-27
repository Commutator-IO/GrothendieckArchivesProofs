/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import OpenProblems.AbelianVarieties
public import Grothendieck.RepresentationTheory.Folder123KostantOpposite
public import LeanPool.NumberTheoryToolkit.WeightedCyclicShift
import Grothendieck.Attr

/-!
# Folder 123: from flags to Borel subgroups in type `A`

`Grothendieck/RepresentationTheory/Folder123KostantOpposite.lean` proves the flag statement of the
letter to Kostant (folder 123, pp. 21–22) in type `A` with the first Borel fixed (the upper
triangular one, which defines the cyclic element): a complete flag `V` stable under the cyclic
element `E'` meets the standard flag transversally, `V_k ∩ F_{n-k} = 0` for every `k`. This file
makes the step from flags to Borel subgroups, on the rational points of `GL_n` over a field.

* The Borel subgroup attached to a complete flag `V` is its stabiliser `stab V`; the standard Borel
  `borel` (the stabiliser of `F_m = ⟨e₀, …, e_{m-1}⟩`) is the group of upper triangular matrices
  (`mem_borel_iff`), and `borelOpp` is the stabiliser of the opposite flag
  `F⁻_k = ⟨e_{n-k}, …, e_{n-1}⟩`.
* A subgroup is *opposite to `borel`* (`IsOpposite`) if it is `b · borelOpp · b⁻¹` for some
  `b ∈ borel`: relative position `w₀`.
* `isOpposite_stab_iff`: for a complete flag `V`, `stab V` is opposite to `borel` if and only if
  `V_k ∩ F_{n-k} = 0` for every `k`.
* `le_stab_iff` (type `A`): the stabiliser of a complete flag contains the centraliser `T'` of
  `E'` (all `cᵢ ≠ 0`) if and only if the flag is `E'`-stable.
* `borel_through_torus_isOpposite`: the type `A` case of Theorem 2.1 of the article. Every Borel
  subgroup through `T'` (the stabiliser of a complete flag, containing `T'`) is opposite to the
  upper triangular Borel. Not « up to conjugacy » every pair: a Borel through the diagonal torus
  other than the upper triangular one need not be opposite to every Borel through `T'` (`n = 4`,
  `Literature/RepresentationTheory/Alderliefste2612_01515OppositeBorels.lean`).

## Implementation notes

The proof of `isOpposite_stab_iff` is the big cell. If `V` is transversal to `F`, the line
`V_{n-j} ∩ F_{j+1}` is spanned by a vector `w_j` with `(w_j)_j = 1` (`exists_column`); the
matrix `b` with columns `w_j` (`colGL`) is upper unitriangular, and `V_k = b · F⁻_k`
(`eq_act_colGL`). Conversely, a complete flag whose
stabiliser contains `borelOpp` is `F⁻` (the lower transvections already force it), so
`stab V = b · borelOpp · b⁻¹` gives `V = b · F⁻`, which is transversal to `F` because `b` fixes
`F`.

For `le_stab_iff`, `e₀` is a cyclic vector of `E'` (`E' e_x = c_{x-1} e_{x-1}`), so a matrix
commuting with `E'` is a polynomial in `E'` and preserves every `E'`-stable subspace.

These general arguments are imported from lean-pool (`LeanPool.NumberTheoryToolkit.OppositeBorels`
and `LeanPool.NumberTheoryToolkit.WeightedCyclicShift`, LeanPool/lean-pool#1433, adapted from this
file, over any field): the definitions of this file are abbreviations of lean-pool's
(`stab` is `flagStabilizer`, `borel` is `upperBorel`, `IsOpposite` is `IsOppositeUpperBorel`,
`torus'` is `cyclicTorus`, …) and its lemmas are restated under their names here.

## Not formalised

Tau Ceti (`TauCeti/Algebra/AlgebraicGroup/GeneralLinear/UpperTriangular/Borel.lean`) proves that
the Borel subgroup schemes of `GL_n` over an algebraically closed field are the conjugates of the
upper triangular subgroup; with it, `stab V` would be identified with the rational points of an
arbitrary Borel subgroup. At the pinned Tau Ceti commit (0642eae) these modules do not compile
against this workspace's Mathlib (6c9a0a0): Tau Ceti builds with `warningAsError`, and the
`numericProjections` linter of that Mathlib rejects 22 modules of their import closure. Here the
Borel subgroups of `GL_n` are therefore taken to be the flag stabilisers, on rational points;
that every Borel subgroup is of this form is the input from Tau Ceti that stays outside Lean.
`PGL_n` has the same Borel subgroups modulo the centre. The types `B`, `C`, `D` are in
`Grothendieck/RepresentationTheory/Folder123KostantBorelClassical.lean`.

## References

* A. Grothendieck, letter to Kostant of 22 October 1969, folder 123, pp. 21–22
* problem p:kostant of `docs/problems/article.tex`
-/

@[expose] public section

namespace Grothendieck.Folder123KostantBorel

open Matrix Module

section Flags

/-! The general part (flags, stabilisers, the big cell) is imported from lean-pool
(`LeanPool.NumberTheoryToolkit.OppositeBorels`, namespace `Matrix.GeneralLinearGroup`); the names
below are kept, as abbreviations of the lean-pool definitions and restatements of its lemmas. -/

variable {K : Type*} [Field K] {n : ℕ}

/-- The standard flag: `F_m = ⟨e₀, …, e_{m-1}⟩`, the vectors vanishing at the indices `≥ m`
(lean-pool's `Matrix.GeneralLinearGroup.standardFlag`). -/
abbrev stdFlag (m : ℕ) : Submodule K (Fin n → K) := GeneralLinearGroup.standardFlag m

/-- The opposite flag: `F⁻_k = ⟨e_{n-k}, …, e_{n-1}⟩`, the vectors vanishing at the indices
`< n - k` (lean-pool's `Matrix.GeneralLinearGroup.oppositeFlag`). -/
abbrev oppFlag (k : ℕ) : Submodule K (Fin n → K) := GeneralLinearGroup.oppositeFlag k

theorem mem_stdFlag {m : ℕ} {v : Fin n → K} : v ∈ stdFlag m ↔ ∀ j : Fin n, m ≤ j → v j = 0 :=
  GeneralLinearGroup.mem_standardFlag

theorem mem_oppFlag {k : ℕ} {v : Fin n → K} :
    v ∈ oppFlag k ↔ ∀ j : Fin n, (j : ℕ) < n - k → v j = 0 :=
  GeneralLinearGroup.mem_oppositeFlag

theorem finrank_stdFlag {m : ℕ} (hm : m ≤ n) : finrank K (stdFlag (K := K) (n := n) m) = m :=
  GeneralLinearGroup.finrank_standardFlag hm

/-- The action of `GL_n` on subspaces (lean-pool's `Matrix.GeneralLinearGroup.mapSubmodule`). -/
abbrev act (g : GL (Fin n) K) (W : Submodule K (Fin n → K)) : Submodule K (Fin n → K) :=
  GeneralLinearGroup.mapSubmodule g W

theorem mem_act {g : GL (Fin n) K} {W : Submodule K (Fin n → K)} {v : Fin n → K} :
    v ∈ act g W ↔ ∃ w ∈ W, (g : Matrix (Fin n) (Fin n) K) *ᵥ w = v :=
  GeneralLinearGroup.mem_mapSubmodule

theorem act_act_inv (g : GL (Fin n) K) (W : Submodule K (Fin n → K)) : act g (act g⁻¹ W) = W :=
  GeneralLinearGroup.mapSubmodule_mapSubmodule_inv g W

theorem finrank_act (g : GL (Fin n) K) (W : Submodule K (Fin n → K)) :
    finrank K (act g W) = finrank K W :=
  GeneralLinearGroup.finrank_mapSubmodule g W

/-- The stabiliser of a family of subspaces (a flag); lean-pool's
`Matrix.GeneralLinearGroup.flagStabilizer`. -/
abbrev stab {ι : Type*} (V : ι → Submodule K (Fin n → K)) : Subgroup (GL (Fin n) K) :=
  GeneralLinearGroup.flagStabilizer V

theorem mem_stab_iff {ι : Type*} {V : ι → Submodule K (Fin n → K)} {g : GL (Fin n) K} :
    g ∈ stab V ↔ ∀ i, ∀ v ∈ V i, (g : Matrix (Fin n) (Fin n) K) *ᵥ v ∈ V i :=
  GeneralLinearGroup.mem_flagStabilizer_iff

theorem mem_stab_act {ι : Type*} {V : ι → Submodule K (Fin n → K)} {g b : GL (Fin n) K} :
    g ∈ stab (fun i => act b (V i)) ↔ b⁻¹ * g * b ∈ stab V :=
  GeneralLinearGroup.mem_flagStabilizer_mapSubmodule

theorem stab_act {ι : Type*} (V : ι → Submodule K (Fin n → K)) (b : GL (Fin n) K) :
    stab (fun i => act b (V i)) = (stab V).map (MulAut.conj b).toMonoidHom :=
  GeneralLinearGroup.flagStabilizer_mapSubmodule V b

variable (K n) in
/-- The standard Borel subgroup: the stabiliser of the standard flag `F` (lean-pool's
`Matrix.GeneralLinearGroup.upperBorel`). -/
abbrev borel : Subgroup (GL (Fin n) K) := GeneralLinearGroup.upperBorel K n

variable (K n) in
/-- The opposite Borel subgroup: the stabiliser of the opposite flag `F⁻` (lean-pool's
`Matrix.GeneralLinearGroup.lowerBorel`). -/
abbrev borelOpp : Subgroup (GL (Fin n) K) := GeneralLinearGroup.lowerBorel K n

/-- **The standard Borel is the upper triangular group.** -/
theorem mem_borel_iff {g : GL (Fin n) K} :
    g ∈ borel K n ↔ ∀ i j : Fin n, j < i → (g : Matrix (Fin n) (Fin n) K) i j = 0 :=
  GeneralLinearGroup.mem_upperBorel_iff

/-- A subgroup of `GL_n` is *opposite to the upper triangular Borel* if it is `b · borelOpp · b⁻¹`
for some upper triangular `b` (lean-pool's `Matrix.GeneralLinearGroup.IsOppositeUpperBorel`). -/
abbrev IsOpposite (H : Subgroup (GL (Fin n) K)) : Prop :=
  GeneralLinearGroup.IsOppositeUpperBorel H

/-- A complete flag is a monotone family `V_0 ⊆ … ⊆ V_n` with `dim V_k = k` (lean-pool's
`Matrix.GeneralLinearGroup.IsCompleteFlag`). -/
abbrev IsCompleteFlag (V : Fin (n + 1) → Submodule K (Fin n → K)) : Prop :=
  GeneralLinearGroup.IsCompleteFlag V

/-- `b · F⁻` is transversal to `F` when `b` is upper triangular. -/
theorem act_oppFlag_inf_stdFlag {b : GL (Fin n) K} (hb : b ∈ borel K n) (k : Fin (n + 1)) :
    act b (oppFlag k) ⊓ stdFlag (n - k) = ⊥ :=
  GeneralLinearGroup.mapSubmodule_oppositeFlag_inf_standardFlag hb k

/-- A complete flag stable under `borelOpp` is the opposite flag. -/
theorem eq_oppFlag_of_le_stab {W : Fin (n + 1) → Submodule K (Fin n → K)}
    (hdim : ∀ k, finrank K (W k) = k) (h : borelOpp K n ≤ stab W) (k : Fin (n + 1)) :
    W k = oppFlag k :=
  GeneralLinearGroup.eq_oppositeFlag_of_le_flagStabilizer hdim h k

/-- The column vectors of the big cell: if `V` is transversal to `F`, the line `V_{n-j} ∩ F_{j+1}`
contains a vector `w` with `w_j = 1`. -/
theorem exists_column {V : Fin (n + 1) → Submodule K (Fin n → K)} (hV : IsCompleteFlag V)
    (htr : ∀ k : Fin (n + 1), V k ⊓ stdFlag (n - k) = ⊥) (j : Fin n) :
    ∃ w : Fin n → K, w ∈ V ⟨n - j, by omega⟩ ∧
      w ∈ stdFlag (K := K) (n := n) ((j : ℕ) + 1) ∧ w j = 1 :=
  GeneralLinearGroup.exists_column hV htr j

/-- The matrix whose columns are `w₀, …, w_{n-1}` (lean-pool's
`Matrix.GeneralLinearGroup.columnMatrix`). -/
abbrev colMat (w : Fin n → Fin n → K) : Matrix (Fin n) (Fin n) K :=
  GeneralLinearGroup.columnMatrix w

/-- The matrix of columns `w_j`, for `w_j ∈ F_{j+1}` with `w_j(j) = 1`: upper unitriangular, so
in `GL_n` (lean-pool's `Matrix.GeneralLinearGroup.columnUnit`). -/
noncomputable abbrev colGL (w : Fin n → Fin n → K)
    (hwF : ∀ j : Fin n, w j ∈ stdFlag (K := K) (n := n) ((j : ℕ) + 1)) (hwj : ∀ j, w j j = 1) :
    GL (Fin n) K :=
  GeneralLinearGroup.columnUnit w hwF hwj

section colGL

variable {w : Fin n → Fin n → K}
    {hwF : ∀ j : Fin n, w j ∈ stdFlag (K := K) (n := n) ((j : ℕ) + 1)} {hwj : ∀ j, w j j = 1}

theorem coe_colGL : (colGL w hwF hwj : Matrix (Fin n) (Fin n) K) = colMat w :=
  rfl

theorem det_colGL : (colGL w hwF hwj : Matrix (Fin n) (Fin n) K).det = 1 :=
  GeneralLinearGroup.det_columnMatrix hwF hwj

theorem colGL_mem_borel : colGL w hwF hwj ∈ borel K n :=
  GeneralLinearGroup.columnUnit_mem_upperBorel

/-- If `w_j ∈ V_{n-j}`, the matrix of columns `w_j` carries `F⁻` to `V`. -/
theorem eq_act_colGL {V : Fin (n + 1) → Submodule K (Fin n → K)} (hV : IsCompleteFlag V)
    (hwV : ∀ j : Fin n, w j ∈ V ⟨n - j, by omega⟩) (k : Fin (n + 1)) :
    V k = act (colGL w hwF hwj) (oppFlag k) :=
  GeneralLinearGroup.eq_mapSubmodule_columnUnit hV hwV k

end colGL

/-- **Transversal flags are in the big cell**: if `V_k ∩ F_{n-k} = 0` for every `k`, then
`V = b · F⁻` for some upper unitriangular `b`. -/
theorem exists_borel_act_oppFlag {V : Fin (n + 1) → Submodule K (Fin n → K)}
    (hV : IsCompleteFlag V) (htr : ∀ k : Fin (n + 1), V k ⊓ stdFlag (n - k) = ⊥) :
    ∃ b ∈ borel K n, ∀ k, V k = act b (oppFlag k) :=
  GeneralLinearGroup.exists_upperBorel_mapSubmodule_oppositeFlag hV htr

/-- **Opposite Borel subgroups and transversal flags.** The stabiliser of a complete flag `V` is
opposite to the upper triangular Borel if and only if `V_k ∩ F_{n-k} = 0` for every `k`. -/
theorem isOpposite_stab_iff {V : Fin (n + 1) → Submodule K (Fin n → K)} (hV : IsCompleteFlag V) :
    IsOpposite (stab V) ↔ ∀ k : Fin (n + 1), V k ⊓ stdFlag (n - k) = ⊥ :=
  GeneralLinearGroup.isOppositeUpperBorel_flagStabilizer_iff hV

end Flags

section TypeA

open OpenProblems.AbelianVarieties Grothendieck.Folder123KostantOpposite Polynomial

/-- Kostant's torus `T'` in type `A`, on points: the centraliser of the cyclic element `E'` in
`GL_n(ℂ)` (lean-pool's `Matrix.GeneralLinearGroup.cyclicTorus`). -/
noncomputable abbrev torus' {n : ℕ} (c : Fin n → ℂ) : Subgroup (GL (Fin n) ℂ) :=
  GeneralLinearGroup.cyclicTorus c

variable {m : ℕ} (c : Fin (m + 1) → ℂ)

/-- `e₀` is a cyclic vector of `E'`: an `E'`-stable subspace containing `e₀` is everything
(lean-pool's `Matrix.eq_top_of_single_zero_mem`). -/
theorem eq_top_of_cyclic (hc : ∀ i, c i ≠ 0) (S : Submodule ℂ (Fin (m + 1) → ℂ))
    (h0 : Pi.single 0 1 ∈ S) (hS : ∀ v ∈ S, cyclicElement (m + 1) c *ᵥ v ∈ S) : S = ⊤ :=
  eq_top_of_single_zero_mem c hc S h0 hS

/-- A matrix commuting with `E'` is a polynomial in `E'` (lean-pool's
`Matrix.exists_eq_aeval_of_commute`). -/
theorem exists_eq_aeval (hc : ∀ i, c i ≠ 0) {g : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ}
    (hg : g * cyclicElement (m + 1) c = cyclicElement (m + 1) c * g) :
    ∃ p : ℂ[X], g = aeval (cyclicElement (m + 1) c) p :=
  exists_eq_aeval_of_commute c hc hg

/-- **Borel subgroups through `T'` in type `A`.** For all `cᵢ ≠ 0`, the stabiliser of a family of
subspaces contains `T'` if and only if each subspace is `E'`-stable (lean-pool's
`Matrix.GeneralLinearGroup.cyclicTorus_le_flagStabilizer_iff`). -/
theorem le_stab_iff (hc : ∀ i, c i ≠ 0) {ι : Type*} (V : ι → Submodule ℂ (Fin (m + 1) → ℂ)) :
    torus' c ≤ stab V ↔ ∀ k, ∀ v ∈ V k, cyclicElement (m + 1) c *ᵥ v ∈ V k :=
  GeneralLinearGroup.cyclicTorus_le_flagStabilizer_iff c hc V

/-- `T'` fixes every `E'`-stable family of subspaces, for every `n` (also `n = 0`). -/
theorem torus'_le_stab {N : ℕ} (c : Fin N → ℂ) (hc : ∀ i, c i ≠ 0) {ι : Type*}
    (V : ι → Submodule ℂ (Fin N → ℂ)) (h : ∀ k, ∀ v ∈ V k, cyclicElement N c *ᵥ v ∈ V k) :
    torus' c ≤ stab V := by
  cases N with
  | zero =>
    intro g _
    rw [mem_stab_iff]
    intro k v hv
    rwa [Subsingleton.elim ((g : Matrix (Fin 0) (Fin 0) ℂ) *ᵥ v) v]
  | succ m => exact (le_stab_iff c hc V).2 h

/-- **Theorem 2.1 of the article in type `A`** (folder 123, pp. 21–22): for all `cᵢ ≠ 0`, every
Borel subgroup of `GL_n(ℂ)` containing `T'`, that is the stabiliser of a complete flag containing
`T'`, is opposite to the upper triangular Borel. -/
@[montpellier "123, 21–22"]
theorem borel_through_torus_isOpposite (n : ℕ) (c : Fin n → ℂ) (hc : ∀ i, c i ≠ 0)
    {V : Fin (n + 1) → Submodule ℂ (Fin n → ℂ)} (hV : IsCompleteFlag V)
    (hT : torus' c ≤ stab V) : IsOpposite (stab V) := by
  rw [isOpposite_stab_iff hV]
  cases n with
  | zero => exact fun k => Submodule.eq_bot_of_subsingleton
  | succ m =>
    have hst := (le_stab_iff c hc V).1 hT
    intro k
    rw [eq_bot_iff]
    rintro v ⟨hv1, hv2⟩
    exact (Submodule.mem_bot ℂ).2
      (kostantOppositeTypeA (m + 1) c hc V hV.1 hV.2 hst k v hv1 (mem_stdFlag.1 hv2))

end TypeA

end Grothendieck.Folder123KostantBorel
