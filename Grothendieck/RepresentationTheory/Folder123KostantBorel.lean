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

variable {K : Type*} [Field K] {n : ℕ}

/-- The vectors vanishing on the coordinates of `J`. -/
def coordSub (J : Set (Fin n)) : Submodule K (Fin n → K) :=
  ⨅ i ∈ J, LinearMap.ker (LinearMap.proj i)

theorem mem_coordSub {J : Set (Fin n)} {v : Fin n → K} : v ∈ coordSub J ↔ ∀ i ∈ J, v i = 0 := by
  simp [coordSub, Submodule.mem_iInf]

theorem finrank_coordSub (J : Set (Fin n)) [DecidablePred (· ∈ Jᶜ)] :
    finrank K (coordSub (K := K) J) = Fintype.card (Jᶜ : Set (Fin n)) := by
  unfold coordSub
  rw [(LinearMap.iInfKerProjEquiv K (fun _ : Fin n => K) (I := Jᶜ) (J := J)
    disjoint_compl_left (by simp)).finrank_eq, Module.finrank_fintype_fun_eq_card]

/-- The standard flag: `F_m = ⟨e₀, …, e_{m-1}⟩`, the vectors vanishing at the indices `≥ m`. -/
def stdFlag (m : ℕ) : Submodule K (Fin n → K) := coordSub {j | m ≤ (j : ℕ)}

/-- The opposite flag: `F⁻_k = ⟨e_{n-k}, …, e_{n-1}⟩`, the vectors vanishing at the indices
`< n - k`. -/
def oppFlag (k : ℕ) : Submodule K (Fin n → K) := coordSub {j : Fin n | (j : ℕ) < n - k}

theorem mem_stdFlag {m : ℕ} {v : Fin n → K} : v ∈ stdFlag m ↔ ∀ j : Fin n, m ≤ j → v j = 0 :=
  mem_coordSub

theorem mem_oppFlag {k : ℕ} {v : Fin n → K} :
    v ∈ oppFlag k ↔ ∀ j : Fin n, (j : ℕ) < n - k → v j = 0 :=
  mem_coordSub

theorem finrank_stdFlag {m : ℕ} (hm : m ≤ n) : finrank K (stdFlag (K := K) (n := n) m) = m := by
  classical
  rw [stdFlag, finrank_coordSub]
  simp [Fintype.card_subtype, Fin.card_filter_val_lt]
  omega

theorem finrank_oppFlag {k : ℕ} (hk : k ≤ n) : finrank K (oppFlag (K := K) (n := n) k) = k := by
  classical
  rw [oppFlag, finrank_coordSub, Fintype.card_compl_set]
  simp [Fintype.card_subtype, Fin.card_filter_val_lt]
  omega

theorem single_eq_smul (i : Fin n) (a : K) :
    (Pi.single i a : Fin n → K) = a • Pi.single i 1 := by
  ext l; by_cases hl : l = i <;> simp [hl]

/-- The action of `GL_n` on subspaces. -/
def act (g : GL (Fin n) K) (W : Submodule K (Fin n → K)) : Submodule K (Fin n → K) :=
  W.map (Matrix.toLin' (g : Matrix (Fin n) (Fin n) K))

theorem mem_act {g : GL (Fin n) K} {W : Submodule K (Fin n → K)} {v : Fin n → K} :
    v ∈ act g W ↔ ∃ w ∈ W, (g : Matrix (Fin n) (Fin n) K) *ᵥ w = v := by
  simp [act]

theorem act_mul (g h : GL (Fin n) K) (W : Submodule K (Fin n → K)) :
    act (g * h) W = act g (act h W) := by
  simp [act, Submodule.map_comp, Matrix.toLin'_mul]

theorem act_one (W : Submodule K (Fin n → K)) : act 1 W = W := by
  simp [act]

theorem act_inv_act (g : GL (Fin n) K) (W : Submodule K (Fin n → K)) : act g⁻¹ (act g W) = W := by
  rw [← act_mul, inv_mul_cancel, act_one]

theorem act_act_inv (g : GL (Fin n) K) (W : Submodule K (Fin n → K)) : act g (act g⁻¹ W) = W := by
  rw [← act_mul, mul_inv_cancel, act_one]

theorem finrank_act (g : GL (Fin n) K) (W : Submodule K (Fin n → K)) :
    finrank K (act g W) = finrank K W := by
  have : act g W = W.map ((Matrix.GeneralLinearGroup.toLin g).toLinearEquiv :
      (Fin n → K) →ₗ[K] (Fin n → K)) := by
    rfl
  rw [this, LinearEquiv.finrank_map_eq]

theorem act_eq_of_le {g : GL (Fin n) K} {W : Submodule K (Fin n → K)} (h : act g W ≤ W) :
    act g W = W :=
  Submodule.eq_of_le_of_finrank_eq h (finrank_act g W)

/-- The stabiliser of a family of subspaces (a flag). -/
def stab {ι : Type*} (V : ι → Submodule K (Fin n → K)) : Subgroup (GL (Fin n) K) where
  carrier := {g | ∀ i, act g (V i) = V i}
  mul_mem' {a b} ha hb i := by rw [act_mul, hb i, ha i]
  one_mem' i := act_one _
  inv_mem' {g} hg i := by
    conv_lhs => rw [← hg i]
    exact act_inv_act g (V i)

theorem mem_stab_iff {ι : Type*} {V : ι → Submodule K (Fin n → K)} {g : GL (Fin n) K} :
    g ∈ stab V ↔ ∀ i, ∀ v ∈ V i, (g : Matrix (Fin n) (Fin n) K) *ᵥ v ∈ V i := by
  refine ⟨fun h i v hv => ?_, fun h i => act_eq_of_le ?_⟩
  · rw [← h i]; exact mem_act.2 ⟨v, hv, rfl⟩
  · rintro _ ⟨w, hw, rfl⟩
    exact h i w hw

theorem mem_stab_act {ι : Type*} {V : ι → Submodule K (Fin n → K)} {g b : GL (Fin n) K} :
    g ∈ stab (fun i => act b (V i)) ↔ b⁻¹ * g * b ∈ stab V := by
  refine ⟨fun h i => ?_, fun h i => ?_⟩
  · rw [act_mul, act_mul, h i, act_inv_act]
  · rw [← act_mul, show g * b = b * (b⁻¹ * g * b) by group, act_mul, h i]

theorem stab_act {ι : Type*} (V : ι → Submodule K (Fin n → K)) (b : GL (Fin n) K) :
    stab (fun i => act b (V i)) = (stab V).map (MulAut.conj b).toMonoidHom := by
  ext g
  rw [Subgroup.mem_map_equiv, MulAut.conj_symm_apply, mem_stab_act]

variable (K n) in
/-- The standard Borel subgroup: the stabiliser of the standard flag `F`. -/
def borel : Subgroup (GL (Fin n) K) := stab fun k : Fin (n + 1) => stdFlag (K := K) (n := n) k

variable (K n) in
/-- The opposite Borel subgroup: the stabiliser of the opposite flag `F⁻`. -/
def borelOpp : Subgroup (GL (Fin n) K) := stab fun k : Fin (n + 1) => oppFlag (K := K) (n := n) k

/-- **The standard Borel is the upper triangular group.** -/
theorem mem_borel_iff {g : GL (Fin n) K} :
    g ∈ borel K n ↔ ∀ i j : Fin n, j < i → (g : Matrix (Fin n) (Fin n) K) i j = 0 := by
  rw [borel, mem_stab_iff]
  refine ⟨fun h i j hij => ?_, fun h k v hv => ?_⟩
  · have hj : Pi.single j 1 ∈ stdFlag (K := K) (n := n) ((j : ℕ) + 1) := by
      rw [mem_stdFlag]; intro l hl
      exact Pi.single_eq_of_ne (by rintro rfl; omega) _
    have := mem_stdFlag.1 (h ⟨(j : ℕ) + 1, by omega⟩ _ hj) i (by
      simp only [Order.add_one_le_iff, Fin.val_fin_lt]; exact hij)
    simpa [mulVec_single_one] using this
  · rw [mem_stdFlag] at hv ⊢
    intro i hi
    simp only [mulVec, dotProduct]
    refine Finset.sum_eq_zero fun j _ => ?_
    rcases lt_or_ge j i with hji | hji
    · rw [h i j hji, zero_mul]
    · rw [hv j (by rw [Fin.le_def] at hji; omega), mul_zero]

theorem mem_borelOpp_of {g : GL (Fin n) K}
    (h : ∀ i j : Fin n, i < j → (g : Matrix (Fin n) (Fin n) K) i j = 0) : g ∈ borelOpp K n := by
  rw [borelOpp, mem_stab_iff]
  intro k v hv
  rw [mem_oppFlag] at hv ⊢
  intro i hi
  simp only [mulVec, dotProduct]
  refine Finset.sum_eq_zero fun j _ => ?_
  rcases lt_or_ge i j with hij | hij
  · rw [h i j hij, zero_mul]
  · rw [hv j (by rw [Fin.le_def] at hij; omega), mul_zero]

/-- A subgroup of `GL_n` is *opposite to the upper triangular Borel* if it is `b · borelOpp · b⁻¹`
for some upper triangular `b`. -/
def IsOpposite (H : Subgroup (GL (Fin n) K)) : Prop :=
  ∃ b ∈ borel K n, H = (borelOpp K n).map (MulAut.conj b).toMonoidHom

/-- A complete flag is a monotone family `V_0 ⊆ … ⊆ V_n` with `dim V_k = k`. -/
def IsCompleteFlag (V : Fin (n + 1) → Submodule K (Fin n → K)) : Prop :=
  Monotone V ∧ ∀ k, finrank K (V k) = k

/-- `b · F⁻` is transversal to `F` when `b` is upper triangular. -/
theorem act_oppFlag_inf_stdFlag {b : GL (Fin n) K} (hb : b ∈ borel K n) (k : Fin (n + 1)) :
    act b (oppFlag k) ⊓ stdFlag (n - k) = ⊥ := by
  rw [eq_bot_iff]
  rintro v ⟨hv1, hv2⟩
  obtain ⟨x, hx, rfl⟩ := mem_act.1 hv1
  have hbinv : b⁻¹ ∈ borel K n := inv_mem hb
  have hx2 : x ∈ stdFlag (K := K) (n := n) (n - k) := by
    have := mem_stab_iff.1 hbinv ⟨n - k, by omega⟩ _ hv2
    simpa [mulVec_mulVec] using this
  have hx0 : x = 0 := by
    funext j
    rcases lt_or_ge (j : ℕ) (n - k) with h | h
    · exact mem_oppFlag.1 hx j h
    · exact mem_stdFlag.1 hx2 j h
  simp [hx0]

/-- The transvection `1 + c E_{ij}` as an element of `GL_n`. -/
noncomputable def transvectionGL (i j : Fin n) (hij : i ≠ j) (c : K) : GL (Fin n) K :=
  Matrix.GeneralLinearGroup.mk'' (transvection i j c) (by
    rw [det_transvection_of_ne i j hij]; exact isUnit_one)

theorem transvectionGL_mulVec (i j : Fin n) (hij : i ≠ j) (c : K) (v : Fin n → K) :
    ((transvectionGL i j hij c : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ v =
      v + (c * v j) • Pi.single i 1 := by
  simp only [transvectionGL, Matrix.GeneralLinearGroup.val_mk'', transvection, add_mulVec,
    one_mulVec, single_mulVec]
  congr 1
  funext l
  simp [Function.update_apply, Pi.single_apply]

theorem transvectionGL_mem_borelOpp {i j : Fin n} (hij : j < i) (c : K) :
    transvectionGL i j hij.ne' c ∈ borelOpp K n := by
  refine mem_borelOpp_of fun a b hab => ?_
  change (1 : Matrix (Fin n) (Fin n) K) a b + single i j c a b = 0
  rw [one_apply_ne hab.ne, single_apply, zero_add, ite_eq_right_iff]
  rintro ⟨rfl, rfl⟩
  exact absurd (hab.trans hij) (lt_irrefl _)

/-- A complete flag stable under `borelOpp` is the opposite flag. -/
theorem eq_oppFlag_of_le_stab {W : Fin (n + 1) → Submodule K (Fin n → K)}
    (hdim : ∀ k, finrank K (W k) = k) (h : borelOpp K n ≤ stab W) (k : Fin (n + 1)) :
    W k = oppFlag k := by
  have hstab : ∀ g ∈ borelOpp K n, ∀ v ∈ W k, (g : Matrix (Fin n) (Fin n) K) *ᵥ v ∈ W k :=
    fun g hg => mem_stab_iff.1 (h hg) k
  refine Submodule.eq_of_le_of_finrank_eq ?_ (by rw [hdim, finrank_oppFlag (by omega)])
  intro v hv
  rw [mem_oppFlag]
  by_contra hcon
  push Not at hcon
  obtain ⟨j₁, hj₁, hvj₁⟩ := hcon
  classical
  obtain ⟨j₀, hj₀, hmin⟩ := Finset.exists_min_image (Finset.univ.filter fun j => v j ≠ 0)
    (fun j : Fin n => (j : ℕ)) ⟨j₁, by simp [hvj₁]⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₀ hmin
  have hj₀lt : (j₀ : ℕ) < n - k := lt_of_le_of_lt (hmin j₁ hvj₁) hj₁
  -- every `e_i` with `i > j₀` lies in `W k`
  have hsingle : ∀ i : Fin n, j₀ < i → Pi.single i 1 ∈ W k := by
    intro i hi
    have := hstab _ (transvectionGL_mem_borelOpp hi (v j₀)⁻¹) v hv
    rw [transvectionGL_mulVec, inv_mul_cancel₀ hj₀, one_smul] at this
    simpa using (W k).sub_mem this hv
  -- so `F⁻_{n - j₀} ≤ W k`
  have hle : oppFlag (K := K) (n := n) (n - j₀) ≤ W k := by
    intro x hx
    rw [mem_oppFlag] at hx
    set y := x - (x j₀ / v j₀) • v with hy
    have hy0 : ∀ i : Fin n, (i : ℕ) ≤ j₀ → y i = 0 := by
      intro i hi
      rcases lt_or_eq_of_le hi with hi | hi
      · have hvi : v i = 0 := by
          by_contra hne; exact absurd (hmin i hne) (by omega)
        simp [hy, hx i (by omega), hvi]
      · have : i = j₀ := Fin.ext hi
        subst this
        simp [hy, div_mul_cancel₀ _ hj₀]
    have hyW : y ∈ W k := by
      rw [← Finset.univ_sum_single y]
      refine Submodule.sum_mem _ fun i _ => ?_
      rcases le_or_gt (i : ℕ) j₀ with hi | hi
      · rw [hy0 i hi, Pi.single_zero]; exact zero_mem _
      · rw [single_eq_smul]
        exact Submodule.smul_mem _ _ (hsingle i hi)
    have : x = y + (x j₀ / v j₀) • v := by simp [hy]
    rw [this]
    exact Submodule.add_mem _ hyW (Submodule.smul_mem _ _ hv)
  have := Submodule.finrank_mono hle
  rw [finrank_oppFlag (by omega), hdim] at this
  omega

/-- The column vectors of the big cell: if `V` is transversal to `F`, the line `V_{n-j} ∩ F_{j+1}`
contains a vector `w` with `w_j = 1`. -/
theorem exists_column {V : Fin (n + 1) → Submodule K (Fin n → K)} (hV : IsCompleteFlag V)
    (htr : ∀ k : Fin (n + 1), V k ⊓ stdFlag (n - k) = ⊥) (j : Fin n) :
    ∃ w : Fin n → K, w ∈ V ⟨n - j, by omega⟩ ∧
      w ∈ stdFlag (K := K) (n := n) ((j : ℕ) + 1) ∧ w j = 1 := by
  set k : Fin (n + 1) := ⟨n - j, by omega⟩
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq (V k)
    (stdFlag (K := K) (n := n) ((j : ℕ) + 1))
  have htop := Submodule.finrank_le (V k ⊔ stdFlag (K := K) (n := n) ((j : ℕ) + 1))
  rw [hV.2, finrank_stdFlag (by omega)] at hdim
  rw [Module.finrank_fin_fun] at htop
  have hpos : 0 < finrank K ↥(V k ⊓ stdFlag (K := K) (n := n) ((j : ℕ) + 1)) := by
    have hk : (k : ℕ) = n - j := rfl
    omega
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (Submodule.one_le_finrank_iff.1 hpos)
  have hwj : w j ≠ 0 := by
    intro hwj
    refine hw0 ?_
    have hmem : w ∈ V k ⊓ stdFlag (n - k) := by
      refine ⟨hw.1, mem_stdFlag.2 fun l hl => ?_⟩
      rcases eq_or_lt_of_le (show (j : ℕ) ≤ l by simp [k] at hl; omega) with h | h
      · rw [show l = j from Fin.ext h.symm]; exact hwj
      · exact mem_stdFlag.1 hw.2 l h
    rw [htr k] at hmem
    exact hmem
  exact ⟨(w j)⁻¹ • w, (V k).smul_mem _ hw.1, Submodule.smul_mem _ _ hw.2,
    by simp [inv_mul_cancel₀ hwj]⟩

/-- The matrix whose columns are `w₀, …, w_{n-1}`. -/
def colMat (w : Fin n → Fin n → K) : Matrix (Fin n) (Fin n) K := Matrix.of fun i j => w j i

theorem colMat_isUpperTriangular {w : Fin n → Fin n → K}
    (hwF : ∀ j : Fin n, w j ∈ stdFlag (K := K) (n := n) ((j : ℕ) + 1)) :
    (colMat w).IsUpperTriangular := fun i j hij => by
  simp only [colMat, of_apply]
  exact mem_stdFlag.1 (hwF j) i (by simpa using hij)

theorem det_colMat {w : Fin n → Fin n → K}
    (hwF : ∀ j : Fin n, w j ∈ stdFlag (K := K) (n := n) ((j : ℕ) + 1)) (hwj : ∀ j, w j j = 1) :
    (colMat w).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular (colMat_isUpperTriangular hwF)]
  simp [colMat, hwj]

/-- The matrix of columns `w_j`, for `w_j ∈ F_{j+1}` with `w_j(j) = 1`: upper unitriangular, so
in `GL_n`. -/
noncomputable def colGL (w : Fin n → Fin n → K)
    (hwF : ∀ j : Fin n, w j ∈ stdFlag (K := K) (n := n) ((j : ℕ) + 1)) (hwj : ∀ j, w j j = 1) :
    GL (Fin n) K :=
  Matrix.GeneralLinearGroup.mk'' (colMat w) (by rw [det_colMat hwF hwj]; exact isUnit_one)

section colGL

variable {w : Fin n → Fin n → K}
    {hwF : ∀ j : Fin n, w j ∈ stdFlag (K := K) (n := n) ((j : ℕ) + 1)} {hwj : ∀ j, w j j = 1}

theorem coe_colGL : (colGL w hwF hwj : Matrix (Fin n) (Fin n) K) = colMat w :=
  rfl

theorem det_colGL : (colGL w hwF hwj : Matrix (Fin n) (Fin n) K).det = 1 :=
  det_colMat hwF hwj

theorem colGL_mem_borel : colGL w hwF hwj ∈ borel K n :=
  mem_borel_iff.2 (colMat_isUpperTriangular hwF)

/-- If `w_j ∈ V_{n-j}`, the matrix of columns `w_j` carries `F⁻` to `V`. -/
theorem eq_act_colGL {V : Fin (n + 1) → Submodule K (Fin n → K)} (hV : IsCompleteFlag V)
    (hwV : ∀ j : Fin n, w j ∈ V ⟨n - j, by omega⟩) (k : Fin (n + 1)) :
    V k = act (colGL w hwF hwj) (oppFlag k) := by
  refine (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm
  · intro v hv
    obtain ⟨x, hx, rfl⟩ := mem_act.1 hv
    rw [← Finset.univ_sum_single x, mulVec_sum]
    refine Submodule.sum_mem _ fun j _ => ?_
    rcases lt_or_ge (j : ℕ) (n - k) with h | h
    · rw [mem_oppFlag.1 hx j h, Pi.single_zero, mulVec_zero]; exact zero_mem _
    · rw [single_eq_smul, mulVec_smul, mulVec_single_one]
      refine Submodule.smul_mem _ _ (hV.1 (show (⟨n - j, by omega⟩ : Fin (n + 1)) ≤ k from ?_) ?_)
      · simp only [Fin.le_def]; omega
      · convert hwV j using 1
        exact funext fun i => rfl
  · rw [finrank_act, finrank_oppFlag (by omega), hV.2]

end colGL

/-- **Transversal flags are in the big cell**: if `V_k ∩ F_{n-k} = 0` for every `k`, then
`V = b · F⁻` for some upper unitriangular `b`. -/
theorem exists_borel_act_oppFlag {V : Fin (n + 1) → Submodule K (Fin n → K)}
    (hV : IsCompleteFlag V) (htr : ∀ k : Fin (n + 1), V k ⊓ stdFlag (n - k) = ⊥) :
    ∃ b ∈ borel K n, ∀ k, V k = act b (oppFlag k) := by
  choose w hwV hwF hwj using exists_column hV htr
  exact ⟨colGL w hwF hwj, colGL_mem_borel, eq_act_colGL hV hwV⟩

/-- **Opposite Borel subgroups and transversal flags.** The stabiliser of a complete flag `V` is
opposite to the upper triangular Borel if and only if `V_k ∩ F_{n-k} = 0` for every `k`. -/
theorem isOpposite_stab_iff {V : Fin (n + 1) → Submodule K (Fin n → K)} (hV : IsCompleteFlag V) :
    IsOpposite (stab V) ↔ ∀ k : Fin (n + 1), V k ⊓ stdFlag (n - k) = ⊥ := by
  constructor
  · rintro ⟨b, hb, hH⟩
    have hle : borelOpp K n ≤ stab fun k => act b⁻¹ (V k) := by
      intro g hg
      rw [mem_stab_act, inv_inv, hH, Subgroup.mem_map_equiv, MulAut.conj_symm_apply]
      simpa [mul_assoc] using hg
    have hW := eq_oppFlag_of_le_stab (fun k => by rw [finrank_act, hV.2]) hle
    intro k
    have : V k = act b (oppFlag k) := by rw [← hW k, act_act_inv]
    rw [this]
    exact act_oppFlag_inf_stdFlag hb k
  · intro htr
    obtain ⟨b, hb, hVb⟩ := exists_borel_act_oppFlag hV htr
    refine ⟨b, hb, ?_⟩
    rw [borelOpp, ← stab_act]
    congr 1
    funext k
    exact hVb k

end Flags

section TypeA

open OpenProblems.AbelianVarieties Grothendieck.Folder123KostantOpposite Polynomial Fin.NatCast

/-- Kostant's torus `T'` in type `A`, on points: the centraliser of the cyclic element `E'` in
`GL_n(ℂ)`. -/
def torus' {n : ℕ} (c : Fin n → ℂ) : Subgroup (GL (Fin n) ℂ) where
  carrier := {g | (g : Matrix (Fin n) (Fin n) ℂ) * cyclicElement n c =
    cyclicElement n c * (g : Matrix (Fin n) (Fin n) ℂ)}
  mul_mem' {a _} ha hb := (Commute.mul_left (a := (a : Matrix (Fin n) (Fin n) ℂ)) ha hb).eq
  one_mem' := (Commute.one_left (cyclicElement n c)).eq
  inv_mem' {g} hg := (Commute.units_inv_left (u := g) (a := cyclicElement n c) hg).eq

variable {m : ℕ} (c : Fin (m + 1) → ℂ)

/-- `E' e_x = c_{x-1} e_{x-1}`. -/
theorem cyclicElement_mulVec_single (x : Fin (m + 1)) :
    cyclicElement (m + 1) c *ᵥ Pi.single x 1 = c (x - 1) • Pi.single (x - 1) 1 := by
  funext i
  rw [cyclicElement_mulVec_apply]
  by_cases h : i = x - 1
  · subst h; simp
  · have h' : i + 1 ≠ x := fun h' => h (by rw [← h', add_sub_cancel_right])
    simp [h, h']

/-- `e₀` is a cyclic vector of `E'`: an `E'`-stable subspace containing `e₀` is everything. -/
theorem eq_top_of_cyclic (hc : ∀ i, c i ≠ 0) (S : Submodule ℂ (Fin (m + 1) → ℂ))
    (h0 : Pi.single 0 1 ∈ S) (hS : ∀ v ∈ S, cyclicElement (m + 1) c *ᵥ v ∈ S) : S = ⊤ := by
  have key : ∀ r : ℕ, Pi.single (-(r : Fin (m + 1))) 1 ∈ S := by
    intro r
    induction r with
    | zero => simpa using h0
    | succ r ih =>
      have h1 := S.smul_mem (c (-(r : Fin (m + 1)) - 1))⁻¹ (hS _ ih)
      rw [cyclicElement_mulVec_single, smul_smul, inv_mul_cancel₀ (hc _), one_smul] at h1
      convert h1 using 2
      rw [Nat.cast_succ, neg_add']
  rw [eq_top_iff]
  intro v _
  rw [← Finset.univ_sum_single v]
  refine S.sum_mem fun j _ => ?_
  rw [single_eq_smul]
  refine S.smul_mem _ ?_
  have := key ((-j : Fin (m + 1)) : ℕ)
  rwa [Fin.cast_val_eq_self, neg_neg] at this

theorem isUnit_cyclicElement (hc : ∀ i, c i ≠ 0) : IsUnit (cyclicElement (m + 1) c) :=
  mulVec_injective_iff_isUnit.1 fun x y h => by
    have := congrArg (shiftInv c) h
    rwa [shiftInv_cyclicElement c hc, shiftInv_cyclicElement c hc] at this

/-- A matrix commuting with `E'` is a polynomial in `E'`. -/
theorem exists_eq_aeval (hc : ∀ i, c i ≠ 0) {g : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ}
    (hg : g * cyclicElement (m + 1) c = cyclicElement (m + 1) c * g) :
    ∃ p : ℂ[X], g = aeval (cyclicElement (m + 1) c) p := by
  have hcomm : ∀ p : ℂ[X], aeval (cyclicElement (m + 1) c) p * cyclicElement (m + 1) c =
      cyclicElement (m + 1) c * aeval (cyclicElement (m + 1) c) p := fun p => by
    simpa using ((Commute.all p X).map (aeval (cyclicElement (m + 1) c) : ℂ[X] →ₐ[ℂ] _)).eq
  let S : Submodule ℂ (Fin (m + 1) → ℂ) :=
    { carrier := {x | ∃ p : ℂ[X], aeval (cyclicElement (m + 1) c) p *ᵥ Pi.single 0 1 = x}
      add_mem' := by
        rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩
        exact ⟨p + q, by rw [map_add, add_mulVec]⟩
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := by
        rintro a _ ⟨p, rfl⟩
        exact ⟨a • p, by rw [map_smul, smul_mulVec]⟩ }
  have hS : S = ⊤ := eq_top_of_cyclic c hc S ⟨1, by rw [map_one, one_mulVec]⟩ fun v ⟨p, hp⟩ =>
    ⟨X * p, by rw [← hp, map_mul, aeval_X, mulVec_mulVec]⟩
  obtain ⟨p, hp⟩ : g *ᵥ Pi.single 0 1 ∈ S := hS ▸ Submodule.mem_top
  refine ⟨p, ?_⟩
  have hker : LinearMap.ker (toLin' (g - aeval (cyclicElement (m + 1) c) p)) = ⊤ := by
    refine eq_top_of_cyclic c hc _ ?_ fun v hv => ?_
    · simp [hp]
    · simp only [LinearMap.mem_ker, toLin'_apply, sub_mulVec, sub_eq_zero] at hv ⊢
      rw [mulVec_mulVec, hg, ← mulVec_mulVec, hv, mulVec_mulVec, ← hcomm, ← mulVec_mulVec]
  have h0 := LinearMap.ker_eq_top.1 hker
  rw [← map_zero toLin'] at h0
  exact sub_eq_zero.1 (toLin'.injective h0)

/-- A polynomial in `E'` preserves every `E'`-stable subspace. -/
theorem aeval_mulVec_mem (W : Submodule ℂ (Fin (m + 1) → ℂ))
    (hW : ∀ v ∈ W, cyclicElement (m + 1) c *ᵥ v ∈ W) (p : ℂ[X]) :
    ∀ v ∈ W, aeval (cyclicElement (m + 1) c) p *ᵥ v ∈ W := by
  have hpow : ∀ k : ℕ, ∀ v ∈ W, cyclicElement (m + 1) c ^ k *ᵥ v ∈ W := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro v hv
      rw [pow_succ', ← mulVec_mulVec]
      exact hW _ (ih v hv)
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    intro v hv
    rw [map_add, add_mulVec]
    exact W.add_mem (hp v hv) (hq v hv)
  | monomial k a =>
    intro v hv
    rw [aeval_monomial, ← Algebra.smul_def, smul_mulVec]
    exact W.smul_mem a (hpow k v hv)

/-- **Borel subgroups through `T'` in type `A`.** For all `cᵢ ≠ 0`, the stabiliser of a family of
subspaces contains `T'` if and only if each subspace is `E'`-stable. -/
theorem le_stab_iff (hc : ∀ i, c i ≠ 0) {ι : Type*} (V : ι → Submodule ℂ (Fin (m + 1) → ℂ)) :
    torus' c ≤ stab V ↔ ∀ k, ∀ v ∈ V k, cyclicElement (m + 1) c *ᵥ v ∈ V k := by
  constructor
  · intro h k v hv
    let u := (isUnit_cyclicElement c hc).unit
    have hu : u ∈ torus' c := by
      change (u : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) * _ = _ * u
      rw [IsUnit.unit_spec]
    simpa [u] using mem_stab_iff.1 (h hu) k v hv
  · intro h g hg
    obtain ⟨p, hp⟩ := exists_eq_aeval c hc hg
    rw [mem_stab_iff]
    intro k v hv
    rw [hp]
    exact aeval_mulVec_mem c (V k) (h k) p v hv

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
