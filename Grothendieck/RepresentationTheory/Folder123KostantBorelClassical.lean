/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import OpenProblems.AbelianVarieties
public import Grothendieck.RepresentationTheory.Folder123KostantBorel
public import Grothendieck.RepresentationTheory.Folder123KostantClassical
import Grothendieck.Attr

/-!
# Folder 123: from isotropic flags to opposite Borel subgroups in types `B`, `C`, `D`

`Grothendieck/RepresentationTheory/Folder123KostantClassical.lean` proves the flag statements of
the letter to Kostant (folder 123, pp. 21–22) for `SO_{2n+1}`, `Sp_{2n}` and `SO_{2n}`: the
complete self-orthogonal flags attached to Kostant's cyclic element `E'` meet the standard flag
transversally. This file turns transversality into opposition of Borel subgroups *inside* the
classical group, on rational points.

Let `J` be a matrix of antidiagonal shape (`J a c = 0` unless `a + c + 1 = N`), as
`antidiagForm N` and `sympForm n` are, and `G_J = {g ∈ GL_N | gᵀ J g = J, det g = 1}`
(`isomGroup`): `SO_N` for `antidiagForm N`, `Sp_{2n}` for `sympForm n`.

* `exists_isom_act_oppFlag`: a complete flag `V` with `V_{N-k} = V_k^⊥` and `V_k ∩ F_{N-k} = 0`
  for every `k` is `b · F⁻` for some `b` in the upper triangular Borel of `G_J`. The matrix `b` of
  the big cell, normalised to be unipotent, already lies in `G_J`: its Gram matrix `bᵀ J b` is
  `J`, below the antidiagonal by the triangular shape, above it by self-orthogonality.
* `isOppositeIn_of_transversal`: the stabiliser of `V` in `G_J` is then
  `b · (borelOpp ∩ G_J) · b⁻¹`, opposite to the upper triangular Borel of `G_J` (`IsOppositeIn`).
* `kostantBorelOppositeTypeB`, `kostantBorelOppositeTypeC`, `kostantBorelOppositeTypeD`: the
  classical cases of Theorem 2.1 of the article, from `kostantOppositeTypeB`,
  `kostantOppositeTypeC` and `kostantOppositeTypeD_full`. In type `D` the middle step is the one of
  the two maximal isotropic subspaces through `V_{n-1}` that meets `F_n` in `0`; by
  `kostantOppositeTypeD_full` exactly one of the two does.
* `torusC_le_stab`: in type `C`, the centraliser `T'` of `E'` in `Sp_{2n}(ℂ)` (`torusC`) fixes
  every `E'`-stable flag, since `E'` is a type `A_{2n-1}` cyclic element.

## Not formalised

* That the Borel subgroups of `G_J` containing `T'` (the centraliser of `E'`) are the stabilisers
  of the complete self-orthogonal `E'`-stable flags: here this is the definition of a Borel
  subgroup through `T'`. In type `C` one inclusion is `torusC_le_stab`; the other (a flag fixed by
  `T'` is `E'`-stable), and both in types `B` and `D` (where `E'` has a kernel), are not proved.
  Tau Ceti has the symplectic case at the level of group schemes
  (`TauCeti/Algebra/AlgebraicGroup/Symplectic/IsotropicFlag/Borel.lean`), but at the pinned commit
  (0642eae) its modules do not compile against this workspace's Mathlib (6c9a0a0), see
  `Folder123KostantBorel.lean`.
* The converse (opposition inside `G_J` implies transversality) is proved in `GL_N` only
  (`isOpposite_stab_iff`). In type `D` it fails for complete flags as stated: a Borel subgroup of
  `SO_{2n}` fixes both maximal isotropic subspaces through `V_{n-1}`, so the two complete flags
  through `V_{n-1}` have the same stabiliser in `SO_{2n}`, while only one of them is transversal
  to `F` (`kostantOppositeTypeD_full`).
* Theorem 2.1 in the exceptional types, through Chevalley groups (Lemmas 2.2 and 2.3 of the
  article): Tau Ceti's Chevalley and Bruhat modules do not compile here either.

## References

* A. Grothendieck, letter to Kostant of 22 October 1969, folder 123, pp. 21–22
* problem p:kostant of `docs/problems/article.tex`
-/

@[expose] public section

namespace Grothendieck.Folder123KostantBorelClassical

open Matrix Module Grothendieck.Folder123KostantBorel

section General

variable {K : Type*} [Field K] {N : ℕ}

/-- The group of the form `J`, of determinant one: `gᵀ J g = J`, `det g = 1`. -/
def isomGroup (J : Matrix (Fin N) (Fin N) K) : Subgroup (GL (Fin N) K) where
  carrier := {g | (g : Matrix (Fin N) (Fin N) K)ᵀ * J * g = J ∧
    (g : Matrix (Fin N) (Fin N) K).det = 1}
  mul_mem' {a b} ha hb := by
    obtain ⟨ha1, ha2⟩ := ha
    obtain ⟨hb1, hb2⟩ := hb
    refine ⟨?_, ?_⟩
    · rw [Units.val_mul, transpose_mul]
      calc (b : Matrix (Fin N) (Fin N) K)ᵀ * (a : Matrix (Fin N) (Fin N) K)ᵀ * J * (↑a * ↑b)
          = (b : Matrix (Fin N) (Fin N) K)ᵀ * ((a : Matrix (Fin N) (Fin N) K)ᵀ * J * a) * b := by
            simp only [Matrix.mul_assoc]
        _ = J := by rw [ha1, hb1]
    · rw [Units.val_mul, det_mul, ha2, hb2, one_mul]
  one_mem' := ⟨by simp, by simp⟩
  inv_mem' {g} hg := by
    obtain ⟨hg1, hg2⟩ := hg
    set A : Matrix (Fin N) (Fin N) K := g.val
    set B : Matrix (Fin N) (Fin N) K := (g⁻¹).val
    have hgi : A * B = 1 := Units.mul_inv g
    change Bᵀ * J * B = J ∧ B.det = 1
    refine ⟨?_, ?_⟩
    · calc Bᵀ * J * B = Bᵀ * (Aᵀ * J * A) * B := by rw [hg1]
        _ = (A * B)ᵀ * J * (A * B) := by rw [transpose_mul]; simp only [Matrix.mul_assoc]
        _ = J := by rw [hgi]; simp
    · have := congrArg det hgi
      rwa [det_mul, hg2, one_mul, det_one] at this

/-- A subgroup `H` of `G` is opposite to the upper triangular Borel of `G` if it is
`b · (borelOpp ∩ G) · b⁻¹` for some upper triangular `b ∈ G`. -/
def IsOppositeIn (G H : Subgroup (GL (Fin N) K)) : Prop :=
  ∃ b ∈ borel K N ⊓ G, H = (borelOpp K N ⊓ G).map (MulAut.conj b).toMonoidHom

/-- If `V = b · F⁻` with `b ∈ G`, the stabiliser of `V` in `G` is `b · (borelOpp ∩ G) · b⁻¹`. -/
theorem stab_inf_eq {G : Subgroup (GL (Fin N) K)} {b : GL (Fin N) K} (hb : b ∈ G)
    {V : Fin (N + 1) → Submodule K (Fin N → K)} (hVb : ∀ k, V k = act b (oppFlag k)) :
    stab V ⊓ G = (borelOpp K N ⊓ G).map (MulAut.conj b).toMonoidHom := by
  have hV : stab V = (borelOpp K N).map (MulAut.conj b).toMonoidHom := by
    rw [show borelOpp K N = stab fun k : Fin (N + 1) => oppFlag (K := K) (n := N) k from rfl,
      ← stab_act]
    congr 1
    funext k
    exact hVb k
  rw [hV, Subgroup.map_inf_eq _ _ _ (MulAut.conj b).injective]
  congr 1
  ext g
  rw [Subgroup.mem_map_equiv, MulAut.conj_symm_apply]
  refine ⟨fun h => G.mul_mem (G.mul_mem (G.inv_mem hb) h) hb, fun h => ?_⟩
  have := G.mul_mem (G.mul_mem hb h) (G.inv_mem hb)
  simpa [mul_assoc] using this

variable {J : Matrix (Fin N) (Fin N) K} (hJ : ∀ a c : Fin N, (a : ℕ) + c + 1 ≠ N → J a c = 0)
include hJ

/-- Below the antidiagonal, the Gram matrix of a unitriangular basis is `J`. -/
theorem form_col {w : Fin N → Fin N → K}
    (hwF : ∀ j : Fin N, w j ∈ stdFlag (K := K) (n := N) ((j : ℕ) + 1)) (hwj : ∀ j, w j j = 1)
    {i j : Fin N} (hij : (i : ℕ) + j + 1 ≤ N) : w i ⬝ᵥ (J *ᵥ w j) = J i j := by
  simp only [dotProduct, mulVec]
  rw [Finset.sum_eq_single i]
  · rw [hwj i, one_mul, Finset.sum_eq_single j]
    · rw [hwj j, mul_one]
    · intro c _ hc
      rcases lt_or_gt_of_ne hc with h | h
      · rw [hJ i c (by rw [Fin.lt_def] at h; omega), zero_mul]
      · rw [mem_stdFlag.1 (hwF j) c (by rw [Fin.lt_def] at h; omega), mul_zero]
    · simp
  · intro a _ ha
    rcases lt_or_gt_of_ne ha with h | h
    · rw [Finset.sum_eq_zero, mul_zero]
      intro c _
      by_cases hc : (a : ℕ) + c + 1 = N
      · rw [mem_stdFlag.1 (hwF j) c (by rw [Fin.lt_def] at h; omega), mul_zero]
      · rw [hJ a c hc, zero_mul]
    · rw [mem_stdFlag.1 (hwF i) a (by rw [Fin.lt_def] at h; omega), zero_mul]
  · simp

/-- **Transversal self-orthogonal flags are in the big cell of `G_J`.** -/
theorem exists_isom_act_oppFlag {V : Fin (N + 1) → Submodule K (Fin N → K)}
    (hV : IsCompleteFlag V) (hself : ∀ k, V k.rev = (Matrix.toBilin' J).orthogonal (V k))
    (htr : ∀ k : Fin (N + 1), V k ⊓ stdFlag (N - k) = ⊥) :
    ∃ b ∈ borel K N ⊓ isomGroup J, ∀ k, V k = act b (oppFlag k) := by
  choose w hwV hwF hwj using exists_column hV htr
  refine ⟨colGL w hwF hwj, Subgroup.mem_inf.2 ⟨colGL_mem_borel, show _ ∧ _ from ⟨?_, det_colGL⟩⟩,
    eq_act_colGL hV hwV⟩
  rw [coe_colGL]
  ext i j
  rw [mul_mul_apply]
  change w i ⬝ᵥ (J *ᵥ w j) = J i j
  rcases le_or_gt ((i : ℕ) + j + 1) N with h | h
  · exact form_col hJ hwF hwj h
  · rw [hJ i j (by omega)]
    have hrev : (⟨i, by omega⟩ : Fin (N + 1)) = Fin.rev ⟨N - i, by omega⟩ := by
      ext; simp; omega
    have hj : w j ∈ V (Fin.rev ⟨N - i, by omega⟩) := by
      rw [← hrev]
      exact hV.1 (show (⟨N - j, by omega⟩ : Fin (N + 1)) ≤ ⟨i, by omega⟩ by
        rw [Fin.le_def]; simp only; omega) (hwV j)
    rw [hself, LinearMap.BilinForm.mem_orthogonal_iff] at hj
    simpa [Matrix.toBilin'_apply'] using hj (w i) (by convert hwV i using 2)

/-- **Opposition inside `G_J`.** The stabiliser in `G_J` of a complete self-orthogonal flag
transversal to the standard flag is opposite to the upper triangular Borel of `G_J`. -/
theorem isOppositeIn_of_transversal {V : Fin (N + 1) → Submodule K (Fin N → K)}
    (hV : IsCompleteFlag V) (hself : ∀ k, V k.rev = (Matrix.toBilin' J).orthogonal (V k))
    (htr : ∀ k : Fin (N + 1), V k ⊓ stdFlag (N - k) = ⊥) :
    IsOppositeIn (isomGroup J) (stab V ⊓ isomGroup J) := by
  obtain ⟨b, hb, hVb⟩ := exists_isom_act_oppFlag hJ hV hself htr
  exact ⟨b, hb, stab_inf_eq hb.2 hVb⟩

end General

section Kostant

open OpenProblems.AbelianVarieties Grothendieck.Folder123KostantClassical

theorem inf_stdFlag_eq_bot {N m : ℕ} {W : Submodule ℂ (Fin N → ℂ)}
    (h : ∀ v ∈ W, (∀ j : Fin N, m ≤ (j : ℕ) → v j = 0) → v = 0) : W ⊓ stdFlag m = ⊥ :=
  (Submodule.eq_bot_iff _).2 fun v hv => h v hv.1 (mem_stdFlag.1 hv.2)

theorem stdF_eq_stdFlag (N m : ℕ) : stdF N m = stdFlag (K := ℂ) (n := N) m := by
  ext v
  rw [mem_stdF, mem_stdFlag]

theorem antidiagForm_shape (N : ℕ) (a c : Fin N) (h : (a : ℕ) + c + 1 ≠ N) :
    antidiagForm N a c = 0 := by
  simp [antidiagForm, h]

theorem sympForm_shape (n : ℕ) (a c : Fin (2 * n)) (h : (a : ℕ) + c + 1 ≠ 2 * n) :
    sympForm n a c = 0 := by
  simp [sympForm, h]

/-- **Theorem 2.1 of the article in type `B_n`** (folder 123, pp. 21–22): for `n ≥ 1` and all
`aᵢ ≠ 0`, the stabiliser in `SO_{2n+1}(ℂ)` of a complete self-orthogonal `E'`-stable flag (a Borel
subgroup through `T'`) is opposite to the upper triangular Borel of `SO_{2n+1}(ℂ)`. -/
@[montpellier "123, 21–22"]
theorem kostantBorelOppositeTypeB (n : ℕ) (hn : 1 ≤ n) (a : Fin (n + 1) → ℂ) (ha : ∀ i, a i ≠ 0)
    {V : Fin (2 * n + 1 + 1) → Submodule ℂ (Fin (2 * n + 1) → ℂ)} (hV : IsCompleteFlag V)
    (hstab : ∀ k, ∀ v ∈ V k, cyclicElementB n a *ᵥ v ∈ V k)
    (hself : ∀ k, V k.rev = (Matrix.toBilin' (antidiagForm (2 * n + 1))).orthogonal (V k)) :
    IsOppositeIn (isomGroup (antidiagForm (2 * n + 1)))
      (stab V ⊓ isomGroup (antidiagForm (2 * n + 1))) :=
  isOppositeIn_of_transversal (antidiagForm_shape _) hV hself fun k =>
    inf_stdFlag_eq_bot (kostantOppositeTypeB n hn a ha V hV.1 hV.2 hstab hself k)

/-- Kostant's torus `T'` in type `C_n`, on points: the centraliser of `E' = cyclicElementC n a` in
`Sp_{2n}(ℂ)`. -/
noncomputable def torusC (n : ℕ) (a : Fin (n + 1) → ℂ) : Subgroup (GL (Fin (2 * n)) ℂ) :=
  torus' (coeffC n a) ⊓ isomGroup (sympForm n)

/-- **`T'` lies in the Borel subgroups of the `E'`-stable flags, type `C_n`.** In the basis
`e₀, …, e_{2n-1}`, `E'` is a type `A_{2n-1}` cyclic element with all weights nonzero, so a matrix
commuting with it is a polynomial in it (`le_stab_iff`): `T'` fixes every `E'`-stable flag. -/
theorem torusC_le_stab (n : ℕ) (a : Fin (n + 1) → ℂ) (ha : ∀ i, a i ≠ 0) {ι : Type*}
    (V : ι → Submodule ℂ (Fin (2 * n) → ℂ))
    (hstab : ∀ k, ∀ v ∈ V k, cyclicElementC n a *ᵥ v ∈ V k) :
    torusC n a ≤ stab V ⊓ isomGroup (sympForm n) :=
  le_inf (inf_le_left.trans (torus'_le_stab _ (coeffC_ne_zero n a ha) V hstab)) inf_le_right

/-- **Theorem 2.1 of the article in type `C_n`** (folder 123, pp. 21–22): for all `aᵢ ≠ 0`, the
stabiliser in `Sp_{2n}(ℂ)` of a complete self-orthogonal `E'`-stable flag (a Borel subgroup
through `T'`) is opposite to the upper triangular Borel of `Sp_{2n}(ℂ)`. -/
@[montpellier "123, 21–22"]
theorem kostantBorelOppositeTypeC (n : ℕ) (a : Fin (n + 1) → ℂ) (ha : ∀ i, a i ≠ 0)
    {V : Fin (2 * n + 1) → Submodule ℂ (Fin (2 * n) → ℂ)} (hV : IsCompleteFlag V)
    (hstab : ∀ k, ∀ v ∈ V k, cyclicElementC n a *ᵥ v ∈ V k)
    (hself : ∀ k, V k.rev = (Matrix.toBilin' (sympForm n)).orthogonal (V k)) :
    IsOppositeIn (isomGroup (sympForm n)) (stab V ⊓ isomGroup (sympForm n)) :=
  isOppositeIn_of_transversal (sympForm_shape n) hV hself fun k =>
    inf_stdFlag_eq_bot (kostantOppositeTypeC n a ha V hV.1 hV.2 hstab hself k)

/-- **Theorem 2.1 of the article in type `D_n`** (folder 123, pp. 21–22): for `n ≥ 3` and all
`aᵢ ≠ 0`, let `V` be a complete self-orthogonal flag of `ℂ^{2n}` whose isotropic steps
`V_k` (`k < n`) are `E'`-stable, and whose middle step `V_n` is the one of the two maximal isotropic
subspaces through `V_{n-1}` that meets `F_n` in `0` (exactly one does, by
`kostantOppositeTypeD_full`). Its stabiliser in `SO_{2n}(ℂ)` (a Borel subgroup through `T'`) is
opposite to the upper triangular Borel of `SO_{2n}(ℂ)`. -/
@[montpellier "123, 21–22"]
theorem kostantBorelOppositeTypeD (n : ℕ) (hn : 3 ≤ n) (a : Fin (n + 1) → ℂ) (ha : ∀ i, a i ≠ 0)
    {V : Fin (2 * n + 1) → Submodule ℂ (Fin (2 * n) → ℂ)} (hV : IsCompleteFlag V)
    (hstab : ∀ k : Fin (2 * n + 1), (k : ℕ) < n → ∀ v ∈ V k, cyclicElementD n a *ᵥ v ∈ V k)
    (hself : ∀ k, V k.rev = (Matrix.toBilin' (antidiagForm (2 * n))).orthogonal (V k))
    (hmid : V ⟨n, by omega⟩ ⊓ stdFlag n = ⊥) :
    IsOppositeIn (isomGroup (antidiagForm (2 * n)))
      (stab V ⊓ isomGroup (antidiagForm (2 * n))) := by
  -- the steps below the middle are isotropic
  have hiso : ∀ k : Fin (2 * n + 1), (k : ℕ) ≤ n →
      ∀ x ∈ V k, ∀ y ∈ V k, x ⬝ᵥ (antidiagForm (2 * n) *ᵥ y) = 0 := by
    intro k hk x hx y hy
    have hy' : y ∈ V k.rev := hV.1 (show k ≤ k.rev by rw [Fin.le_def, Fin.val_rev]; omega) hy
    rw [hself, LinearMap.BilinForm.mem_orthogonal_iff] at hy'
    simpa [Matrix.toBilin'_apply'] using hy' x hx
  have low : ∀ k : Fin (2 * n + 1), (k : ℕ) < n → V k ⊓ stdFlag (2 * n - k) = ⊥ := by
    intro k hk
    refine inf_stdFlag_eq_bot fun v hv h0 => ?_
    refine kostantOppositeTypeD n hn a ha (fun l : Fin n => V ⟨l, by omega⟩)
      (fun l l' hll' => hV.1 (Fin.le_def.2 (Fin.le_def.1 hll'))) (fun l => hV.2 _)
      (fun l => hstab _ l.isLt) (fun l => hiso _ l.isLt.le) ⟨k, hk⟩ v hv h0
  refine isOppositeIn_of_transversal (antidiagForm_shape _) hV hself fun k => ?_
  rcases lt_trichotomy (k : ℕ) n with h | h | h
  · exact low k h
  · rw [show k = ⟨n, by omega⟩ from Fin.ext h, show 2 * n - n = n by omega]
    exact hmid
  · set k' : Fin (2 * n + 1) := ⟨2 * n - k, by omega⟩
    have hkk : k = k'.rev := by ext; simp only [Fin.val_rev, k']; omega
    have h' := orth_inf_stdF (V k') (hV.2 k')
      (by rw [stdF_eq_stdFlag]; exact low k' (by simp [k']; omega))
    rw [hkk, hself, show 2 * n - (k'.rev : ℕ) = k' by simp [k']; omega, ← stdF_eq_stdFlag]
    exact h'

end Kostant

end Grothendieck.Folder123KostantBorelClassical
