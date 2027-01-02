/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import OpenProblems.AbelianVarieties
public import Grothendieck.RepresentationTheory.Folder123KostantOpposite
import Grothendieck.Attr

/-!
# Folder 123: Kostant's question with both Borel subgroups varying, small `n`

The letter to Kostant of 22 October 1969 (folder 123, pp. 21–22) asks, for maximal tori `T, T'`
in apposition and Borel subgroups `B ⊇ T`, `B' ⊇ T'`, whether `B` and `B'` are in general
position « for some or for all » such quadruples. In type `A_{n-1}` the « for all » question is
`OpenProblems.AbelianVarieties.KostantAllPairsOppositeTypeA`: every coordinate flag
`F^π_m = ⟨e_{π 0}, …, e_{π (m-1)}⟩` is opposite to every `E'`-stable complete flag. Its case
`π = 1` (`B` the Borel defining the cyclic element) is `KostantOppositeTypeA`, proved for every
`n` in `Grothendieck/RepresentationTheory/Folder123KostantOpposite.lean`. With `π` varying it is
false for `n = 4` (`Grothendieck.Alderliefste2612_01515.not_kostantAllPairsOppositeTypeA_four`,
in `Literature/RepresentationTheory/Alderliefste2612_01515OppositeBorels.lean`); this file proves
it for `n ≤ 3`.

## Main results

* `kostantOppositeTypeA_of_allPairs`: the question with both Borels varying implies the case `B`
  fixed.
* `opposite_rotate`: an `E'`-stable subspace of dimension `k` meets the image of the standard
  subspace `F_{n-k}` under a cyclic rotation `e_j ↦ e_{j-s}` of the coordinates in `0`: the
  rotation maps `E'` to the cyclic element of the rotated coefficients, and
  `Folder123KostantOpposite.opposite` applies.
* `allPairs_step`: for every `n`, every permutation `π` and `k ∈ {0, 1, n - 1, n}`, the step
  `V_k` of an `E'`-stable complete flag meets `F^π_{n-k}` in `0`: a coordinate subspace of
  dimension `n - 1` or `1` is a rotation of `F_{n-1}` or `F_1`.
* `kostantAllPairsOppositeTypeA_of_le_three`: `KostantAllPairsOppositeTypeA n` for `n ≤ 3` (for
  `n = 3`, the `3! × 3! = 36` pairs of the note for `c = 1`, and every `c`).

## Not formalised

Nothing for type `A`: the case `n` prime in general is
`Grothendieck.Alderliefste2612_01515.kostantAllPairsOppositeTypeA_of_prime`, through Chebotarev's
theorem on the minors of the prime Fourier matrix
(`Literature/RepresentationTheory/Alderliefste2612_01515Prime.lean`, from lean-pool's
`LeanPool.NumberTheoryToolkit.ToriInApposition`), and the failure for every
composite `n` is `Grothendieck.Alderliefste2612_01515.not_kostantAllPairsOppositeTypeA_of_not_prime`
(`Literature/RepresentationTheory/Alderliefste2612_01515Composite.lean`).

## References

* A. Grothendieck, letter to Kostant of 22 October 1969, folder 123, pp. 21–22
* Alderliefste, hexagon:2612.01515v1, Theorem A and Proposition 2.2
-/

@[expose] public section

namespace Grothendieck.Folder123KostantAllPairs

open Matrix Module OpenProblems.AbelianVarieties Grothendieck.Folder123KostantOpposite

/-- The question with both Borels varying implies the case `B` fixed (`π = 1`). -/
theorem kostantOppositeTypeA_of_allPairs {n : ℕ} (h : KostantAllPairsOppositeTypeA n) :
    KostantOppositeTypeA n :=
  fun c hc V hV hdim hst k v hv h0 => h c hc 1 V hV hdim hst k v hv h0

variable {m : ℕ} (c : Fin (m + 1) → ℂ)

/-- The cyclic rotation of the coordinates commutes with `E'` up to rotating the coefficients:
`E'_{c(· + s)} (v(· + s)) = (E'_c v)(· + s)`. -/
theorem cyclicElement_mulVec_rotate (s : Fin (m + 1)) (v : Fin (m + 1) → ℂ) :
    cyclicElement (m + 1) (fun i => c (i + s)) *ᵥ (fun j => v (j + s)) =
      fun j => (cyclicElement (m + 1) c *ᵥ v) (j + s) := by
  funext i
  rw [cyclicElement_mulVec_apply, cyclicElement_mulVec_apply, add_right_comm]

/-- **Rotated standard subspaces.** A `k`-dimensional `E'`-stable subspace meets, in `0`, the
subspace of the vectors whose coordinates of index `j + s`, `j ≥ m + 1 - k`, vanish: the image of
`F_{m+1-k}` under the rotation `e_j ↦ e_{j-s}`. -/
theorem opposite_rotate (hc : ∀ i, c i ≠ 0) (s : Fin (m + 1)) (W : Submodule ℂ (Fin (m + 1) → ℂ))
    (k : ℕ) (hW : finrank ℂ W = k) (hE : ∀ v ∈ W, cyclicElement (m + 1) c *ᵥ v ∈ W)
    (v : Fin (m + 1) → ℂ) (hv : v ∈ W)
    (h0 : ∀ j : Fin (m + 1), m + 1 - k ≤ (j : ℕ) → v (j + s) = 0) : v = 0 := by
  let e : (Fin (m + 1) → ℂ) ≃ₗ[ℂ] (Fin (m + 1) → ℂ) :=
    LinearEquiv.funCongrLeft ℂ ℂ (Equiv.addRight s)
  have he : ∀ w : Fin (m + 1) → ℂ, e w = fun j => w (j + s) := fun _ => rfl
  have hrot : (fun j => v (j + s)) = 0 := by
    refine opposite (fun i => c (i + s)) (fun i => hc _) (W.map (e : _ →ₗ[ℂ] _)) k
      (by rw [LinearEquiv.finrank_map_eq, hW]) ?_ _ ⟨v, hv, he v⟩ h0
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨_, hE w hw, by simp only [LinearEquiv.coe_toLinearMap, he, cyclicElement_mulVec_rotate]⟩
  funext j
  simpa using congrFun hrot (j - s)

/-- **The steps `k ∈ {0, 1, n - 1, n}`.** For every permutation `π` of the coordinates and every
`E'`-stable subspace `W` of dimension `k ∈ {0, 1, n - 1, n}`, `W ∩ F^π_{n-k} = 0`, where `F^π_m` is
the set of vectors whose coordinates of index `π j`, `j ≥ m`, vanish. -/
theorem allPairs_step (hc : ∀ i, c i ≠ 0) (π : Equiv.Perm (Fin (m + 1)))
    (W : Submodule ℂ (Fin (m + 1) → ℂ)) (k : ℕ)
    (hk : k = 0 ∨ k = 1 ∨ k = m ∨ k = m + 1) (hW : finrank ℂ W = k)
    (hE : ∀ v ∈ W, cyclicElement (m + 1) c *ᵥ v ∈ W)
    (v : Fin (m + 1) → ℂ) (hv : v ∈ W)
    (h0 : ∀ j : Fin (m + 1), m + 1 - k ≤ (j : ℕ) → v (π j) = 0) : v = 0 := by
  rcases hk with rfl | rfl | hk | rfl
  · exact opposite_rotate c hc 0 W 0 hW hE v hv fun j hj => absurd j.isLt (by omega)
  · -- `F^π_{n-1}` is the hyperplane `v (π m) = 0`, the rotation of `F_m` by `s = π m - m`.
    refine opposite_rotate c hc (π (Fin.last m) - Fin.last m) W 1 hW hE v hv fun j hj => ?_
    have : j = Fin.last m := Fin.ext (by have := j.isLt; simp only [Fin.val_last]; omega)
    subst this
    rw [add_sub_cancel]
    exact h0 _ (by simp)
  · -- `F^π_1` is the line `ℂ e_{π 0}`, the rotation of `F_1` by `s = π 0`.
    rw [hk] at hW h0
    refine opposite_rotate c hc (π 0) W m hW hE v hv fun j hj => ?_
    have hj0 : j ≠ 0 := fun h => by subst h; simp at hj
    refine (π.apply_symm_apply (j + π 0)).symm ▸ h0 _ ?_
    suffices π.symm (j + π 0) ≠ 0 by
      have := Fin.val_ne_iff.2 this
      simp only [Fin.val_zero] at this
      omega
    intro h
    apply hj0
    have := congrArg π h
    rw [π.apply_symm_apply] at this
    simpa using this
  · funext i
    simpa using h0 (π.symm i) (by simp)

/-- **The letter's question with both Borels varying, `n ≤ 3`** (folder 123, pp. 21–22): for
`G = PGL_n(ℂ)`, `n ≤ 3`, every Borel through the diagonal torus and every Borel through the
centraliser of a cyclic element are opposite. -/
@[montpellier "123, 21–22"]
theorem kostantAllPairsOppositeTypeA_of_le_three {n : ℕ} (hn : n ≤ 3) :
    KostantAllPairsOppositeTypeA n := by
  intro c hc π V _ hdim hst k v hv h0
  cases n with
  | zero => funext j; exact j.elim0
  | succ m =>
    have := k.isLt
    exact allPairs_step c hc π (V k) k (by omega) (hdim k) (hst k) v hv h0

end Grothendieck.Folder123KostantAllPairs
