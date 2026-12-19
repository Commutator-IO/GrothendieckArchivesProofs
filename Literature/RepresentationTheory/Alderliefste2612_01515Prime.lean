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

/-- `P j = c₀ ⋯ c_{j−1}`. -/
noncomputable def partialProd (j : Fin (m + 1)) : ℂ :=
  ∏ i ∈ Finset.univ.filter fun i : Fin (m + 1) => (i : ℕ) < j, c i

theorem partialProd_ne_zero (hc : ∀ i, c i ≠ 0) (j : Fin (m + 1)) : partialProd c j ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun i _ => hc i

theorem partialProd_zero : partialProd c 0 = 1 := by
  simp [partialProd]

theorem partialProd_succ {j : Fin (m + 1)} (hj : (j : ℕ) < m) :
    partialProd c (j + 1) = partialProd c j * c j := by
  have hval : ((j + 1 : Fin (m + 1)) : ℕ) = j + 1 := Fin.val_add_one_of_lt (by
    rw [Fin.lt_def, Fin.val_last]; exact hj)
  have : (Finset.univ.filter fun i : Fin (m + 1) => (i : ℕ) < (j + 1 : Fin (m + 1))) =
      insert j (Finset.univ.filter fun i : Fin (m + 1) => (i : ℕ) < j) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, hval]
    constructor
    · intro h
      rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | h
      · exact Or.inr h
      · exact Or.inl (Fin.ext h)
    · rintro (rfl | h) <;> omega
  rw [partialProd, this, Finset.prod_insert (by simp), mul_comm]
  rfl

theorem partialProd_last_mul : partialProd c (Fin.last m) * c (Fin.last m) = ∏ i, c i := by
  have : (Finset.univ.filter fun i : Fin (m + 1) => (i : ℕ) < (Fin.last m : ℕ)) =
      Finset.univ.erase (Fin.last m) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq, and_true,
      Fin.val_last]
    constructor
    · intro h h'; rw [h'] at h; simp at h
    · intro h
      have hi := i.isLt
      have : (i : ℕ) ≠ m := fun h' => h (Fin.ext (by simpa using h'))
      omega
  rw [partialProd, this, Finset.prod_erase_mul _ _ (Finset.mem_univ _)]

/-- The eigenvector `w(j) = μ^j / P j`. -/
noncomputable def eigvec (μ : ℂ) : Fin (m + 1) → ℂ := fun j => μ ^ (j : ℕ) / partialProd c j

theorem eigvec_zero_ne (μ : ℂ) : eigvec c μ 0 ≠ 0 := by
  simp [eigvec, partialProd_zero]

/-- `E' w = μ w` when `μ^{m+1} = Π cᵢ`. -/
theorem cyclicElement_mulVec_eigvec (hc : ∀ i, c i ≠ 0) {μ : ℂ} (hμ : μ ^ (m + 1) = ∏ i, c i) :
    cyclicElement (m + 1) c *ᵥ eigvec c μ = μ • eigvec c μ := by
  funext i
  rw [Folder123KostantOpposite.cyclicElement_mulVec_apply, Pi.smul_apply, smul_eq_mul, eigvec,
    eigvec]
  by_cases hi : (i : ℕ) < m
  · have hval : ((i + 1 : Fin (m + 1)) : ℕ) = i + 1 := Fin.val_add_one_of_lt (by
      rw [Fin.lt_def, Fin.val_last]; exact hi)
    rw [hval, partialProd_succ c hi]
    have h1 := partialProd_ne_zero c hc i
    have h2 := hc i
    field_simp
    ring
  · have hlast : i = Fin.last m := Fin.ext (by have := i.isLt; simp; omega)
    subst hlast
    rw [Fin.last_add_one, Fin.val_zero, pow_zero, partialProd_zero, div_one, Fin.val_last]
    have h1 := partialProd_ne_zero c hc (Fin.last m)
    rw [← partialProd_last_mul c] at hμ
    field_simp
    rw [← pow_succ', hμ]
    ring

/-! ### The eigenbasis -/

variable {ω : ℂ} (hω : IsPrimitiveRoot ω (m + 1)) {lam : ℂ} (hlam : lam ^ (m + 1) = ∏ i, c i)

/-- The eigenvalue `μ_s = λ ωˢ`. -/
def eigval (lam ω : ℂ) (s : Fin (m + 1)) : ℂ := lam * ω ^ (s : ℕ)

include hω hlam in
theorem eigval_pow (s : Fin (m + 1)) : eigval lam ω s ^ (m + 1) = ∏ i, c i := by
  have h1 : (ω ^ (s : ℕ)) ^ (m + 1) = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow]
  rw [eigval, mul_pow, hlam, h1, mul_one]

include hω hlam in
theorem eigval_injective (hc : ∀ i, c i ≠ 0) : Function.Injective (eigval (m := m) lam ω) := by
  intro s t h
  have hl : lam ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by omega)] at hlam
    exact (Finset.prod_ne_zero_iff.2 fun i _ => hc i) hlam.symm
  simp only [eigval, mul_right_inj' hl] at h
  exact Fin.ext (hω.pow_inj s.isLt t.isLt h)

/-- The family `w_s`, `s : Fin (m + 1)`. -/
noncomputable def eigvecs (s : Fin (m + 1)) : Fin (m + 1) → ℂ := eigvec c (eigval lam ω s)

include hω hlam in
theorem hasEigenvector (hc : ∀ i, c i ≠ 0) (s : Fin (m + 1)) :
    Module.End.HasEigenvector (toLin' (cyclicElement (m + 1) c)) (eigval lam ω s)
      (eigvecs c (lam := lam) (ω := ω) s) := by
  refine ⟨?_, fun h => eigvec_zero_ne c (eigval lam ω s) (congrFun h 0)⟩
  rw [Module.End.mem_eigenspace_iff, toLin'_apply]
  exact cyclicElement_mulVec_eigvec c hc (eigval_pow c hω hlam s)

include hω hlam in
theorem linearIndependent_eigvecs (hc : ∀ i, c i ≠ 0) :
    LinearIndependent ℂ (eigvecs c (lam := lam) (ω := ω)) :=
  Module.End.eigenvectors_linearIndependent' (toLin' (cyclicElement (m + 1) c)) _
    (eigval_injective c hω hlam hc) _ (hasEigenvector c hω hlam hc)

/-! ### Invariant subspaces -/

theorem aeval_mem {f : Module.End ℂ (Fin (m + 1) → ℂ)} {W : Submodule ℂ (Fin (m + 1) → ℂ)}
    (hW : ∀ v ∈ W, f v ∈ W) (q : ℂ[X]) {v : Fin (m + 1) → ℂ} (hv : v ∈ W) : aeval f q v ∈ W := by
  induction q using Polynomial.induction_on' with
  | add q r hq hr => simpa using W.add_mem hq hr
  | monomial k a =>
    rw [aeval_monomial, mul_apply_eq_comp, Module.algebraMap_end_apply]
    refine W.smul_mem _ ?_
    induction k with
    | zero => simpa using hv
    | succ k ih => rw [pow_succ', mul_apply_eq_comp]; exact hW _ ih

include hω hlam in
/-- **The prime case.** For `p = m + 1` prime, every coordinate flag is opposite to every
`E'`-stable complete flag. -/
theorem opposite_of_prime [Fact (m + 1).Prime] (hc : ∀ i, c i ≠ 0)
    (π : Equiv.Perm (Fin (m + 1))) (W : Submodule ℂ (Fin (m + 1) → ℂ)) (k : ℕ)
    (hk : k ≤ m + 1) (hdim : finrank ℂ W = k)
    (hW : ∀ v ∈ W, cyclicElement (m + 1) c *ᵥ v ∈ W) (v : Fin (m + 1) → ℂ) (hv : v ∈ W)
    (hvan : ∀ j : Fin (m + 1), m + 1 - k ≤ (j : ℕ) → v (π j) = 0) : v = 0 := by
  set f := toLin' (cyclicElement (m + 1) c)
  set w := eigvecs c (lam := lam) (ω := ω)
  have hli := linearIndependent_eigvecs c hω hlam hc
  set B := basisOfLinearIndependentOfCardEqFinrank hli (by simp)
  have hBw : ∀ s, B s = w s := fun s => by simp [B, w]
  set x := B.repr v
  have hvx : v = ∑ s, x s • w s := by
    conv_lhs => rw [← B.sum_repr v]
    simp only [hBw]
    rfl
  -- every eigenvector with a nonzero coefficient lies in `W`
  have hmem : ∀ s, x s ≠ 0 → w s ∈ W := by
    intro s hs
    set q : ℂ[X] := ∏ t ∈ Finset.univ.erase s, (X - C (eigval lam ω t))
    have hfW : ∀ u ∈ W, f u ∈ W := fun u hu => by rw [toLin'_apply]; exact hW u hu
    have h1 := aeval_mem hfW q hv
    have hq : ∀ u, aeval f q (w u) = q.eval (eigval lam ω u) • w u := fun u =>
      Module.End.aeval_apply_of_hasEigenvector (hasEigenvector c hω hlam hc u)
    have hqz : ∀ u, u ≠ s → q.eval (eigval lam ω u) = 0 := by
      intro u hu
      rw [eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hu, Finset.mem_univ u⟩) (by simp)
    have hqs : q.eval (eigval lam ω s) ≠ 0 := by
      rw [eval_prod]
      refine Finset.prod_ne_zero_iff.2 fun t ht => ?_
      simp only [eval_sub, eval_X, eval_C, sub_ne_zero]
      exact fun h => (Finset.mem_erase.1 ht).1 (eigval_injective c hω hlam hc h).symm
    have h2 : aeval f q v = (x s * q.eval (eigval lam ω s)) • w s := by
      rw [hvx, map_sum, Finset.sum_eq_single s]
      · rw [map_smul, hq, smul_smul]
      · intro u _ hu; rw [map_smul, hq, hqz u hu, zero_smul, smul_zero]
      · simp
    rw [h2] at h1
    exact (W.smul_mem_iff (mul_ne_zero hs hqs)).1 h1
  -- at most `k` nonzero coefficients
  set T := Finset.univ.filter fun s => x s ≠ 0
  have hT : T.card ≤ k := by
    have hliT : LinearIndependent ℂ
        (fun s : T => (⟨w s, hmem s (Finset.mem_filter.1 s.property).2⟩ : W)) :=
      LinearIndependent.of_comp W.subtype (hli.comp _ Subtype.val_injective)
    have := hliT.fintype_card_le_finrank
    simpa [hdim] using this
  obtain ⟨T', hTT', hT'⟩ := Finset.exists_superset_card_eq hT (by simpa using hk)
  -- the square system on the `k` coordinates `π(m + 1 − k + j)`
  have hl : lam ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by omega)] at hlam
    exact (Finset.prod_ne_zero_iff.2 fun i _ => hc i) hlam.symm
  set e := T'.orderIsoOfFin hT'
  set a : Fin k → Fin (m + 1) := fun i => ((e i : T') : Fin (m + 1))
  have ha : Function.Injective a := Subtype.val_injective.comp e.injective
  set b : Fin k → Fin (m + 1) := fun j => π ⟨m + 1 - k + j, by omega⟩
  have hb : Function.Injective b := by
    intro j j' h
    have := Fin.ext_iff.1 (π.injective h)
    exact Fin.ext (by simpa using this)
  have hsupp : ∀ s, s ∉ T' → x s = 0 := by
    intro s hs
    by_contra h
    exact hs (hTT' (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩))
  have hsumT : ∀ g : Fin (m + 1) → ℂ, (∀ s, s ∉ T' → g s = 0) → ∑ s, g s = ∑ i, g (a i) := by
    intro g hg
    rw [← Finset.sum_subset (Finset.subset_univ T') (fun s _ hs => hg s hs),
      ← Finset.sum_coe_sort T']
    exact (Equiv.sum_comp e.toEquiv (fun s : T' => g s)).symm
  have hsys : (Matrix.of fun j i => ω ^ ((b j : ℕ) * (a i : ℕ))) *ᵥ (fun i => x (a i)) = 0 := by
    funext j
    have h0 : v (b j) = 0 := hvan ⟨m + 1 - k + j, by omega⟩ (by simp)
    rw [hvx, Finset.sum_apply] at h0
    simp only [Pi.smul_apply, smul_eq_mul] at h0
    have hw : ∀ s, x s * w s (b j) =
        (lam ^ (b j : ℕ) / partialProd c (b j)) * (x s * ω ^ ((s : ℕ) * (b j : ℕ))) := by
      intro s
      simp only [w, eigvecs, eigvec, eigval]
      rw [mul_pow, ← pow_mul]
      ring
    simp only [hw] at h0
    rw [← Finset.mul_sum, mul_eq_zero] at h0
    have hne : lam ^ (b j : ℕ) / partialProd c (b j) ≠ 0 :=
      div_ne_zero (pow_ne_zero _ hl) (partialProd_ne_zero c hc _)
    have h1 := h0.resolve_left hne
    rw [hsumT _ (fun s hs => by rw [hsupp s hs, zero_mul])] at h1
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
    rw [← h1]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_comm (b j : ℕ), mul_comm]
  have hxa := Matrix.eq_zero_of_mulVec_eq_zero
    (Literature.Alderliefste2612_01515.Chebotarev.det_pow_mul_ne_zero hω hb ha) hsys
  have hx : ∀ s, x s = 0 := by
    intro s
    by_cases hs : s ∈ T'
    · obtain ⟨i, hi⟩ := e.surjective ⟨s, hs⟩
      have := congrFun hxa i
      simp only [Pi.zero_apply] at this
      rwa [show a i = s from congrArg Subtype.val hi] at this
    · exact hsupp s hs
  rw [hvx]
  simp [hx]

/-- **Proposition 2.2, prime case**: `KostantAllPairsOppositeTypeA p` for every prime `p`. -/
@[montpellier "123, 21–22"]
theorem kostantAllPairsOppositeTypeA_of_prime {p : ℕ} (hp : p.Prime) :
    KostantAllPairsOppositeTypeA p := by
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by have := hp.pos; omega⟩
  have := Fact.mk hp
  intro c hc π V _ hdim hstab k v hv hvan
  obtain ⟨lam, hlam⟩ := IsAlgClosed.exists_pow_nat_eq (∏ i, c i) (Nat.succ_pos m)
  exact opposite_of_prime c (Complex.isPrimitiveRoot_exp (m + 1) (by omega)) hlam hc π (V k) k
    (by omega) (hdim k) (hstab k) v hv hvan

/-- **Theorem A in type `A`**: for `n ≥ 2`, every Borel pair through Kostant's tori in apposition
in `PGL_n` is opposite iff `n` is prime. -/
@[montpellier "123, 21–22"]
theorem kostantAllPairsOppositeTypeA_iff_prime {n : ℕ} (hn : 2 ≤ n) :
    KostantAllPairsOppositeTypeA n ↔ n.Prime :=
  ⟨fun h => by_contra fun hp => not_kostantAllPairsOppositeTypeA_of_not_prime hn hp h,
    kostantAllPairsOppositeTypeA_of_prime⟩

end Grothendieck.Alderliefste2612_01515
