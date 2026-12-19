/-
Copyright (c) 2026 GrothendieckArchivesProofs contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GrothendieckArchivesProofs contributors
-/
module

public import Mathlib
public import Grothendieck.RepresentationTheory.Folder123KostantBorel
import Grothendieck.Attr

/-!
# Alderliefste, hexagon:2612.01515: Borel pairs through tori in apposition, type `A`

Alderliefste (AI-produced research programme; not checked by a human), hexagon:2612.01515,
version 1 (posted 13 December 2026; the date line of the source reads 10 December 2026), *Every
Borel pair through Kostant's tori in apposition is opposite exactly in types `A_{p−1}` for prime
`p`, `B₂` and `G₂`* (https://hexagonmath.org/2612.01515v1): Lemma 2.1, Proposition 2.2 and
Example 2.3 (« The smallest failure »), read in the source posted on Hexagon.

Montpellier folder 123, pp. 21–22: Grothendieck's letter to Kostant of 22 October 1969, which
asks whether, for maximal tori `T`, `T'` in apposition, Borel subgroups `B ⊇ T`, `B' ⊇ T'` are
in general position for some or for all choices. Hua's theorem (Theorem 2.1 of hexagon:2611.01016,
« Michel Hua's theorem » in the paper) fixes `B`, the Borel defining the cyclic element, and lets
`B'` vary; in type `A` it is `Folder123KostantBorel.borel_through_torus_isOpposite`. The paper
lets both vary, as the letter does: in type `A` that question is
`OpenProblems.AbelianVarieties.KostantAllPairsOppositeTypeA`, refuted here for `n = 4`
(`not_kostantAllPairsOppositeTypeA_four`) and proved for `n ≤ 3` in
`Grothendieck/RepresentationTheory/Folder123KostantAllPairs.lean`.

## Setting

`T` is the diagonal torus of `GL_n(ℂ)` and `T'` the Fourier torus, diagonal in the basis
`v_a = (ζ^{ja})_j`, `ζ` a primitive `n`-th root of unity (`fourierVec`, written
`((ζ^a)^j)_j`). The paper's cyclic element is the shift `X e_j = e_{j+1}`; the one of
`Folder123KostantBorel` (`cyclicElement n 1`) is its transpose `e_j ↦ e_{j-1}`. Both have the
eigenlines `ℂ v_a` (`cyclicElement_mulVec_fourierVec`), so `T'` is the same. The Borels through
`T` and `T'` are the stabilisers of the flags (2.2) of the paper:
`E^π_k = ⟨e_{π 0}, …, e_{π (k-1)}⟩` (`coordFlag`, the image of the standard flag `F_k` of
`Folder123KostantBorel` under `e_j ↦ e_{π j}`, `permGL`) and
`V^σ_k = ⟨v_{σ 0}, …, v_{σ (k-1)}⟩` (`fourierFlag`), for orderings `π`, `σ` of `{0, …, n-1}`.
`Folder123KostantBorel.IsOpposite H` says that `H` is opposite to the upper triangular Borel `B`
(the stabiliser of `F = E^{id}`); with both Borels variable, `AreOpposite H₁ H₂` says that
`H₁ = g B g⁻¹` and `H₂ = g B⁻ g⁻¹` for one `g ∈ GL_n(ℂ)` (`areOpposite_borel_of_isOpposite`).
As in `Folder123KostantBorel`, Borel subgroups are flag stabilisers on rational points, in `GL_n`
rather than `PGL_n` (same Borels modulo the centre).

## Main results

* `not_areOpposite_of_transvection_mem`: if `N = x ⊗ λ ≠ 0`, `λ(x) = 0` (so `N² = 0`), and the
  unipotent `1 + N` (`transvection`) lies in `H₁` and `H₂`, then `H₁`, `H₂` are not opposite
  (Lemma 2.1, the converse half, in the form used in Proposition 2.2). `transvection_mem_stab`:
  `1 + tN` stabilises every family of subspaces each of which lies in `ker λ` or contains `x`.
* Example 2.3, `n = 4`, `ζ = i`, `π = (1, 3, 0, 2)` (`π₄`), `σ = (0, 2, 1, 3)` (`σ₄`),
  `x = e₁ + e₃` (`x₄`), `λ = e₀* − e₂*` (`l₄`):
  `fourierVec_zero_two` (`v₀ = (1, 1, 1, 1)`, `v₂ = (1, −1, 1, −1)`); `N₄_eq` (`N` is the matrix
  of the paper and `N² = 0`); `x₄_mem` (`e₁ + e₃ = (v₀ − v₂)/2 ∈ E^π_2 ∩ V^σ_2`);
  `smallFailure_not_transversal` (`E^π_2 ∩ V^σ_{4−2} ≠ 0`, so the minor test (2.3) fails at
  `k = 2`); `smallFailure_mem_stab` (`1 + tN` fixes both complete flags, every `t`);
  `smallFailure_not_areOpposite` (the two Borels are not opposite); `smallFailure_not_isOpposite`
  (the same through `Folder123KostantBorel.isOpposite_stab_iff`: after `e_{π j} ↦ e_j`, which
  makes `E^π` the standard flag, the transported Fourier flag is not opposite to `B`).
* `not_kostantAllPairsOppositeTypeA_four`: the same example refutes
  `OpenProblems.AbelianVarieties.KostantAllPairsOppositeTypeA 4`, the letter's question with
  both Borels varying, stated with flags (`c = 1`; `cyclicElement_mulVec_mem_fourierFlag`: the
  Fourier flags are stable under `cyclicElement n 1`). It lives here, not under `Grothendieck/`
  or `OpenProblems/`, because these do not import `Literature/`.
* Proposition 2.2, last assertion, for every `n` and every primitive `n`-th root `ζ`:
  `isOpposite_stab_fourierFlag` (the standard coordinate ordering is opposite to every Fourier
  ordering; this is Hua's theorem in type `A`, obtained from
  `borel_through_torus_isOpposite`) and `areOpposite_coordFlag_fourierFlag_refl` (the standard
  Fourier ordering is opposite to every coordinate ordering; `fourierFlag_refl_inf_coordFlag`:
  `V^{id}_k ∩ E^π_{n−k} = 0` by a Vandermonde determinant in the distinct `ζ^{π j}`).
* `isCompleteFlag_coordFlag`, `isCompleteFlag_fourierFlag`: both families are complete flags
  (`linearIndependent_fourierVec`: the `v_a` are the rows of a Vandermonde matrix).

## Discrepancies

None found in Example 2.3: the indices, the vectors `v₀`, `v₂`, the matrix `N`, `N² = 0` and the
claim (`1 + tN` fixes both flags, so the Borels are not opposite) are all as the paper states.
The example is the case `a = b = 2` of the negative assertion of Proposition 2.2 (last two
coordinate labels `0, a`, first two Fourier labels `0, b`), with `x = (v₀ − v₂)/2` in place of
`v₀ − v₂`. Of the ordering `σ` only the first two labels matter, and of `π` only the last two.

## Not formalised

Theorem A outside type `A` (types `B₂` and `G₂` and the failures in the other types); in type `A`
it is proved in `Alderliefste2612_01515Prime.lean` (`kostantAllPairsOppositeTypeA_iff_prime`,
with Chebotarev's theorem) and `Alderliefste2612_01515Composite.lean`. Also not formalised: the
equivalence of
Lemma 2.1 in full (here only the direction « common unipotent ⇒ not opposite » and, through
`isOpposite_stab_iff`, « transversal ⇒ opposite »); Kostant's conjugacy theorem (Proposition 1.1)
in general (its type-`A` content, that `(T, Z(E'))` is conjugate by an element of `T` to the
coordinate and Fourier tori, is `commute_cyclicElement_iff_fourier` in
`Alderliefste2612_01515Conjugacy.lean`); Sections 3–5 (Theorem
B on digit orders, the unipotent dimensions, the counting recurrence, the classical and
exceptional types).

## References

* Alderliefste, hexagon:2612.01515v1, https://hexagonmath.org/2612.01515v1
* M. Hua, *Kostant's tori in apposition: the Borel subgroups are opposite*, hexagon:2611.01016v2,
  Theorem 2.1
* A. Grothendieck, letter to Kostant of 22 October 1969, folder 123, pp. 21–22
* `Grothendieck/RepresentationTheory/Folder123KostantBorel.lean`
-/

@[expose] public section

namespace Grothendieck.Alderliefste2612_01515

open Matrix Module Submodule Grothendieck.Folder123KostantBorel

/-! ### Opposite pairs of Borel subgroups and a common unipotent -/

section Opposite

variable {K : Type*} [Field K] {n : ℕ}

/-- Two subgroups of `GL_n(K)` are *opposite Borel subgroups* if they are `g B g⁻¹` and
`g B⁻ g⁻¹` for one `g`, with `B` upper and `B⁻` lower triangular: both Borels may vary, unlike
`IsOpposite`, where the first one is `B`. -/
def AreOpposite (H₁ H₂ : Subgroup (GL (Fin n) K)) : Prop :=
  ∃ g : GL (Fin n) K, H₁ = (borel K n).map (MulAut.conj g).toMonoidHom ∧
    H₂ = (borelOpp K n).map (MulAut.conj g).toMonoidHom

/-- `IsOpposite H` (`H` opposite to the upper triangular Borel) implies `AreOpposite B H`. -/
theorem areOpposite_borel_of_isOpposite {H : Subgroup (GL (Fin n) K)} (h : IsOpposite H) :
    AreOpposite (borel K n) H := by
  obtain ⟨b, hb, rfl⟩ := h
  refine ⟨b, ?_, rfl⟩
  ext g
  rw [Subgroup.mem_map_equiv, MulAut.conj_symm_apply]
  refine ⟨fun hg => (borel K n).mul_mem ((borel K n).mul_mem (inv_mem hb) hg) hb, fun hg => ?_⟩
  simpa [mul_assoc] using (borel K n).mul_mem ((borel K n).mul_mem hb hg) (inv_mem hb)

/-- The lower triangular Borel `B⁻` is lower triangular. -/
theorem lower_of_mem_borelOpp {g : GL (Fin n) K} (hg : g ∈ borelOpp K n) {i j : Fin n}
    (hij : i < j) : (g : Matrix (Fin n) (Fin n) K) i j = 0 := by
  rw [borelOpp, mem_stab_iff] at hg
  have hj : Pi.single j 1 ∈ oppFlag (K := K) (n := n) (n - j) := by
    rw [mem_oppFlag]; intro l hl
    exact Pi.single_eq_of_ne (by rintro rfl; omega) _
  have := mem_oppFlag.1 (hg ⟨n - j, by omega⟩ _ hj) i (by
    have := j.isLt; rw [Fin.lt_def] at hij; change (i : ℕ) < n - (n - (j : ℕ)); omega)
  simpa [mulVec_single_one] using this

/-- The square of `x ⊗ λ` is `λ(x) · x ⊗ λ`: zero when `λ(x) = 0`. -/
theorem vecMulVec_mul_self {x l : Fin n → K} (h : l ⬝ᵥ x = 0) :
    vecMulVec x l * vecMulVec x l = 0 := by
  rw [vecMulVec_mul_vecMulVec, h, zero_smul]
  ext i j
  simp [vecMulVec_apply]

/-- The unipotent element `1 + t N`, `N = x ⊗ λ`, when `λ(x) = 0` (so `N² = 0`); its inverse is
`1 - t N`. -/
def transvection (x l : Fin n → K) (h : l ⬝ᵥ x = 0) (t : K) : GL (Fin n) K where
  val := 1 + t • vecMulVec x l
  inv := 1 - t • vecMulVec x l
  val_inv := by
    rw [mul_sub, mul_one, add_mul, one_mul, smul_mul_smul_comm, vecMulVec_mul_self h,
      smul_zero, add_zero, add_sub_cancel_right]
  inv_val := by
    rw [mul_add, mul_one, sub_mul, one_mul, smul_mul_smul_comm, vecMulVec_mul_self h,
      smul_zero, sub_zero, sub_add_cancel]

theorem coe_transvection (x l : Fin n → K) (h : l ⬝ᵥ x = 0) (t : K) :
    (transvection x l h t : Matrix (Fin n) (Fin n) K) = 1 + t • vecMulVec x l := rfl

theorem transvection_mulVec (x l : Fin n → K) (h : l ⬝ᵥ x = 0) (t : K) (v : Fin n → K) :
    (transvection x l h t : Matrix (Fin n) (Fin n) K) *ᵥ v = v + (t * (l ⬝ᵥ v)) • x := by
  rw [coe_transvection, add_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec,
    op_smul_eq_smul, smul_smul]

/-- `1 + t (x ⊗ λ)` stabilises a family of subspaces each of which lies in `ker λ` or contains
`x`. -/
theorem transvection_mem_stab {ι : Type*} {x l : Fin n → K} (h : l ⬝ᵥ x = 0) (t : K)
    {W : ι → Submodule K (Fin n → K)} (hW : ∀ i, (∀ v ∈ W i, l ⬝ᵥ v = 0) ∨ x ∈ W i) :
    transvection x l h t ∈ stab W := by
  rw [mem_stab_iff]
  intro i v hv
  rw [transvection_mulVec]
  rcases hW i with hl | hx
  · rw [hl v hv, mul_zero, zero_smul, add_zero]; exact hv
  · exact add_mem hv (smul_mem _ _ hx)

/-- **A common unipotent obstructs opposition.** If `N = x ⊗ λ ≠ 0` with `λ(x) = 0` and `1 + N`
lies in both `H₁` and `H₂`, they are not opposite Borel subgroups: `g⁻¹ (1 + N) g` would be
upper and lower triangular, so `g⁻¹ N g` diagonal of square zero, hence zero. -/
theorem not_areOpposite_of_transvection_mem {x l : Fin n → K} (h : l ⬝ᵥ x = 0)
    (hN : vecMulVec x l ≠ 0) {H₁ H₂ : Subgroup (GL (Fin n) K)}
    (h₁ : transvection x l h 1 ∈ H₁) (h₂ : transvection x l h 1 ∈ H₂) :
    ¬ AreOpposite H₁ H₂ := by
  rintro ⟨g, rfl, rfl⟩
  rw [Subgroup.mem_map_equiv, MulAut.conj_symm_apply] at h₁ h₂
  set N := vecMulVec x l
  set G : Matrix (Fin n) (Fin n) K := (g : Matrix (Fin n) (Fin n) K)
  set Gi : Matrix (Fin n) (Fin n) K := ((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)
  have hGiG : Gi * G = 1 := Units.inv_mul g
  have hGGi : G * Gi = 1 := Units.mul_inv g
  set A : Matrix (Fin n) (Fin n) K := Gi * N * G with hA
  have hu : ((g⁻¹ * transvection x l h 1 * g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) =
      1 + A := by
    rw [Units.val_mul, Units.val_mul, coe_transvection, one_smul, mul_add, add_mul, mul_one]
    exact congrArg (· + A) hGiG
  have hoff : ∀ i j, i ≠ j → A i j = 0 := by
    intro i j hij
    have h1 : (1 + A) i j = A i j := by
      rw [Matrix.add_apply, Matrix.one_apply_ne hij, zero_add]
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · rw [← h1, ← hu]; exact lower_of_mem_borelOpp h₂ hlt
    · rw [← h1, ← hu]; exact (mem_borel_iff.1 h₁) i j hlt
  have hAA : A * A = 0 := by
    have : A * A = Gi * (N * (G * Gi) * N) * G := by
      simp only [hA, mul_assoc]
    rw [this, hGGi, mul_one, vecMulVec_mul_self h, mul_zero, zero_mul]
  have hA0 : A = 0 := by
    ext i j
    by_cases hij : i = j
    · subst hij
      have := congrFun (congrFun hAA i) i
      rw [Matrix.mul_apply, Finset.sum_eq_single i (fun k _ hk => by rw [hoff i k (Ne.symm hk),
        zero_mul]) (by simp), Matrix.zero_apply] at this
      rw [Matrix.zero_apply]
      exact mul_self_eq_zero.1 this
    · exact hoff i j hij
  apply hN
  calc N = G * A * Gi := by
        simp only [hA, ← mul_assoc, hGGi, one_mul]
        rw [mul_assoc, hGGi, mul_one]
    _ = 0 := by rw [hA0, mul_zero, zero_mul]

end Opposite

/-! ### Coordinate and Fourier flags -/

section Flags

variable {n : ℕ}

/-- The permutation matrix `e_j ↦ e_{π j}`, in `GL_n`. -/
noncomputable def permGL (K : Type*) [Field K] (π : Equiv.Perm (Fin n)) : GL (Fin n) K where
  val := π⁻¹.permMatrix K
  inv := π.permMatrix K
  val_inv := by rw [← permMatrix_mul, mul_inv_cancel, permMatrix_one]
  inv_val := by rw [← permMatrix_mul, inv_mul_cancel, permMatrix_one]

theorem permGL_mulVec {K : Type*} [Field K] (π : Equiv.Perm (Fin n)) (v : Fin n → K) :
    (permGL K π : Matrix (Fin n) (Fin n) K) *ᵥ v = v ∘ π.symm := by
  simp [permGL, permMatrix_mulVec]

theorem permGL_inv_mulVec {K : Type*} [Field K] (π : Equiv.Perm (Fin n)) (v : Fin n → K) :
    (↑(permGL K π)⁻¹ : Matrix (Fin n) (Fin n) K) *ᵥ v = v ∘ π :=
  permMatrix_mulVec π

/-- The coordinate flag of the ordering `π`: `E^π_k = ⟨e_{π 0}, …, e_{π (k-1)}⟩`, the image of
the standard flag `F_k` under `e_j ↦ e_{π j}`. -/
noncomputable def coordFlag (π : Equiv.Perm (Fin n)) (k : ℕ) : Submodule ℂ (Fin n → ℂ) :=
  act (permGL ℂ π) (stdFlag k)

theorem mem_coordFlag {π : Equiv.Perm (Fin n)} {k : ℕ} {v : Fin n → ℂ} :
    v ∈ coordFlag π k ↔ ∀ j : Fin n, k ≤ (j : ℕ) → v (π j) = 0 := by
  rw [coordFlag, mem_act]
  constructor
  · rintro ⟨w, hw, rfl⟩ j hj
    rw [permGL_mulVec, Function.comp_apply, Equiv.symm_apply_apply]
    exact mem_stdFlag.1 hw j hj
  · intro h
    refine ⟨v ∘ π, mem_stdFlag.2 fun j hj => h j hj, ?_⟩
    rw [permGL_mulVec]
    funext i
    simp

theorem isCompleteFlag_coordFlag (π : Equiv.Perm (Fin n)) :
    IsCompleteFlag fun k : Fin (n + 1) => coordFlag π k := by
  refine ⟨fun a b hab v hv => ?_, fun k => ?_⟩
  · rw [mem_coordFlag] at hv ⊢
    exact fun j hj => hv j (le_trans (Fin.le_def.1 hab) hj)
  · change finrank ℂ (act (permGL ℂ π) (stdFlag k)) = k
    rw [finrank_act, finrank_stdFlag (by omega)]

/-- The Fourier vector `v_a = (ζ^{ja})_j`, written `((ζ^a)^j)_j`. -/
def fourierVec (ζ : ℂ) (a : Fin n) : Fin n → ℂ := fun j => (ζ ^ (a : ℕ)) ^ (j : ℕ)

/-- The Fourier flag of the ordering `σ`: `V^σ_k = ⟨v_{σ 0}, …, v_{σ (k-1)}⟩`. -/
def fourierFlag (ζ : ℂ) (σ : Equiv.Perm (Fin n)) (k : Fin (n + 1)) : Submodule ℂ (Fin n → ℂ) :=
  span ℂ (Set.range fun a : Fin k => fourierVec ζ (σ (Fin.castLE (Nat.lt_succ_iff.1 k.isLt) a)))

variable {ζ : ℂ}

/-- The Fourier vectors are the rows of the Vandermonde matrix of `ζ^a`, `a < n`: linearly
independent when `ζ` is a primitive `n`-th root of unity. -/
theorem linearIndependent_fourierVec (hζ : IsPrimitiveRoot ζ n) :
    LinearIndependent ℂ (fourierVec (n := n) ζ) := by
  have hdet : (vandermonde fun a : Fin n => ζ ^ (a : ℕ)).det ≠ 0 :=
    det_vandermonde_ne_zero_iff.2 fun a b hab => Fin.ext (hζ.pow_inj a.isLt b.isLt hab)
  exact linearIndependent_rows_of_det_ne_zero hdet

theorem isCompleteFlag_fourierFlag (hζ : IsPrimitiveRoot ζ n) (σ : Equiv.Perm (Fin n)) :
    IsCompleteFlag (fourierFlag ζ σ) := by
  refine ⟨fun a b hab => span_mono ?_, fun k => ?_⟩
  · rintro _ ⟨c, rfl⟩
    exact ⟨Fin.castLE (Fin.le_def.1 hab) c, rfl⟩
  · rw [fourierFlag, finrank_span_eq_card, Fintype.card_fin]
    exact (linearIndependent_fourierVec hζ).comp _
      (σ.injective.comp (Fin.castLE_injective _))

theorem fourierVec_mem_fourierFlag (σ : Equiv.Perm (Fin n)) (k : Fin (n + 1)) (a : Fin n)
    (ha : (σ.symm a : ℕ) < k) : fourierVec ζ a ∈ fourierFlag ζ σ k :=
  subset_span ⟨⟨σ.symm a, ha⟩, by simp⟩

/-- Each Fourier vector is an eigenvector of the cyclic element `E'` (all `cᵢ = 1`) of
`Folder123KostantBorel`: `E' v_a = ζ^a v_a`. -/
theorem cyclicElement_mulVec_fourierVec (hζ : IsPrimitiveRoot ζ n) (a : Fin n) :
    OpenProblems.AbelianVarieties.cyclicElement n 1 *ᵥ fourierVec ζ a =
      ζ ^ (a : ℕ) • fourierVec ζ a := by
  funext i
  cases n with
  | zero => exact i.elim0
  | succ m =>
    have h1 : (ζ ^ (a : ℕ)) ^ (m + 1) = 1 := by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one,
      one_pow]
    rw [Folder123KostantOpposite.cyclicElement_mulVec_apply, Pi.one_apply, one_mul,
      fourierVec, Fin.val_add, Fin.val_one', Nat.add_mod_mod, ← pow_eq_pow_mod _ h1, pow_succ,
      Pi.smul_apply, smul_eq_mul, mul_comm, fourierVec]

/-- The Fourier flags are stable under the cyclic element `E'` (all `cᵢ = 1`) of
`OpenProblems.AbelianVarieties`: they are spanned by eigenvectors. -/
theorem cyclicElement_mulVec_mem_fourierFlag (hζ : IsPrimitiveRoot ζ n) (σ : Equiv.Perm (Fin n))
    (k : Fin (n + 1)) {v : Fin n → ℂ} (hv : v ∈ fourierFlag ζ σ k) :
    OpenProblems.AbelianVarieties.cyclicElement n 1 *ᵥ v ∈ fourierFlag ζ σ k := by
  have : fourierFlag ζ σ k ≤ (fourierFlag ζ σ k).comap
      (Matrix.toLin' (OpenProblems.AbelianVarieties.cyclicElement n 1)) := by
    refine span_le.2 ?_
    rintro _ ⟨c, rfl⟩
    simp only [SetLike.mem_coe, mem_comap, Matrix.toLin'_apply,
      cyclicElement_mulVec_fourierVec hζ]
    exact smul_mem _ _ (subset_span ⟨c, rfl⟩)
  simpa using this hv

/-- **The standard coordinate ordering is opposite to every Fourier ordering** (Proposition 2.2,
last assertion, second half): the Fourier flags are the flags fixed by the centraliser of `E'`,
so this is the type `A` case of Theorem 2.1 of Hua's article,
`Folder123KostantBorel.borel_through_torus_isOpposite`. -/
@[montpellier "123, 21–22"]
theorem isOpposite_stab_fourierFlag (hζ : IsPrimitiveRoot ζ n) (σ : Equiv.Perm (Fin n)) :
    IsOpposite (stab (fourierFlag ζ σ)) :=
  borel_through_torus_isOpposite n 1 (fun _ => one_ne_zero)
    (isCompleteFlag_fourierFlag hζ σ) (torus'_le_stab 1 (fun _ => one_ne_zero) _
      (cyclicElement_mulVec_mem_fourierFlag hζ σ))

/-- The `k`-th Fourier step of the standard ordering meets the coordinate step of dimension
`n - k` of any ordering in `0`: a vector `∑_{a<k} c_a v_a` vanishing at the `k` coordinates
`π (n-k), …, π (n-1)` has `c` in the kernel of a Vandermonde matrix in the distinct `ζ^{π j}`. -/
theorem fourierFlag_refl_inf_coordFlag (hζ : IsPrimitiveRoot ζ n) (π : Equiv.Perm (Fin n))
    (k : Fin (n + 1)) : fourierFlag ζ (Equiv.refl _) k ⊓ coordFlag π (n - k) = ⊥ := by
  rw [eq_bot_iff]
  rintro v ⟨hv1, hv2⟩
  rw [Submodule.mem_bot]
  obtain ⟨c, rfl⟩ := (mem_span_range_iff_exists_fun ℂ).1 hv1
  rw [SetLike.mem_coe, mem_coordFlag] at hv2
  have hk := k.isLt
  let p : Fin k → Fin n := fun r => π ⟨n - k + r, by omega⟩
  have hinj : Function.Injective fun r => ζ ^ (p r : ℕ) := by
    intro r s hrs
    have := π.injective (Fin.ext (hζ.pow_inj (p r).isLt (p s).isLt hrs))
    simp only [Fin.mk.injEq] at this
    exact Fin.ext (by omega)
  have hc : c = 0 := by
    refine eq_zero_of_mulVec_eq_zero (det_vandermonde_ne_zero_iff.2 hinj) ?_
    funext r
    have := hv2 ⟨n - k + r, by omega⟩ (by simp)
    rw [Finset.sum_apply] at this
    rw [Pi.zero_apply, ← this]
    simp only [mulVec, dotProduct, vandermonde_apply, Pi.smul_apply, smul_eq_mul,
      Equiv.refl_apply, fourierVec, Fin.val_castLE]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← pow_mul, ← pow_mul, mul_comm (p r : ℕ), mul_comm (c a)]
  simp [hc]

/-- **The standard Fourier ordering is opposite to every coordinate ordering** (Proposition 2.2,
last assertion, first half), with both Borels as flag stabilisers: through `e_j ↦ e_{π j}` this
is `isOpposite_stab_iff` of `Folder123KostantBorel`. -/
@[montpellier "123, 21–22"]
theorem areOpposite_coordFlag_fourierFlag_refl (hζ : IsPrimitiveRoot ζ n)
    (π : Equiv.Perm (Fin n)) :
    AreOpposite (stab fun k : Fin (n + 1) => coordFlag π k)
      (stab (fourierFlag ζ (Equiv.refl _))) := by
  set P := permGL ℂ π
  set V := fourierFlag ζ (Equiv.refl (Fin n))
  let W : Fin (n + 1) → Submodule ℂ (Fin n → ℂ) := fun k => act P⁻¹ (V k)
  have hV := isCompleteFlag_fourierFlag hζ (Equiv.refl (Fin n))
  have hW : IsCompleteFlag W :=
    ⟨fun a b hab => Submodule.map_mono (hV.1 hab), fun k => by rw [finrank_act, hV.2]⟩
  have htr : ∀ k : Fin (n + 1), W k ⊓ stdFlag (n - k) = ⊥ := by
    intro k
    rw [eq_bot_iff]
    rintro v ⟨hv1, hv2⟩
    obtain ⟨w, hw, rfl⟩ := mem_act.1 hv1
    have hw' : w ∈ coordFlag π (n - k) := by
      refine mem_act.2 ⟨_, hv2, ?_⟩
      rw [mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mulVec]
    have := (fourierFlag_refl_inf_coordFlag hζ π k).le ⟨hw, hw'⟩
    rw [mem_bot] at this ⊢
    rw [this, mulVec_zero]
  obtain ⟨b, hb, hWb⟩ := (isOpposite_stab_iff hW).2 htr
  refine ⟨P * b, ?_, ?_⟩
  · ext x
    rw [Subgroup.mem_map_equiv, MulAut.conj_symm_apply]
    have : x ∈ stab (fun k : Fin (n + 1) => coordFlag π k) ↔ P⁻¹ * x * P ∈ borel ℂ n :=
      mem_stab_act (V := fun k : Fin (n + 1) => stdFlag (k : ℕ))
    rw [this, show (P * b)⁻¹ * x * (P * b) = b⁻¹ * (P⁻¹ * x * P) * b by group]
    exact ⟨fun h => (borel ℂ n).mul_mem ((borel ℂ n).mul_mem (inv_mem hb) h) hb, fun h => by
      simpa [mul_assoc] using (borel ℂ n).mul_mem ((borel ℂ n).mul_mem hb h) (inv_mem hb)⟩
  · ext x
    rw [Subgroup.mem_map_equiv, MulAut.conj_symm_apply]
    have hVW : V = fun k => act P (W k) := funext fun k => (act_act_inv P (V k)).symm
    rw [hVW, mem_stab_act, hWb, Subgroup.mem_map_equiv, MulAut.conj_symm_apply,
      show (P * b)⁻¹ * x * (P * b) = b⁻¹ * (P⁻¹ * x * P) * b by group]

end Flags

/-! ### The smallest failure: `n = 4` (Example 2.3) -/

section Four

/-- `π = (1, 3, 0, 2)`: the coordinate ordering `e₁, e₃, e₀, e₂`. -/
def π₄ : Equiv.Perm (Fin 4) :=
  ⟨![1, 3, 0, 2], ![2, 0, 3, 1], fun x => by fin_cases x <;> rfl,
    fun x => by fin_cases x <;> rfl⟩

/-- `σ = (0, 2, 1, 3)`: the Fourier ordering `v₀, v₂, v₁, v₃`. -/
def σ₄ : Equiv.Perm (Fin 4) :=
  ⟨![0, 2, 1, 3], ![0, 2, 1, 3], fun x => by fin_cases x <;> rfl,
    fun x => by fin_cases x <;> rfl⟩

/-- `x = e₁ + e₃`. -/
def x₄ : Fin 4 → ℂ := ![0, 1, 0, 1]

/-- `λ = e₀* − e₂*`. -/
def l₄ : Fin 4 → ℂ := ![1, 0, -1, 0]

theorem l₄_dotProduct_x₄ : l₄ ⬝ᵥ x₄ = 0 := by
  simp [l₄, x₄, dotProduct, Fin.sum_univ_four]

/-- `N = (e₁ + e₃) ⊗ (e₀* − e₂*)` is the matrix of the paper, and `N² = 0`. -/
theorem N₄_eq : vecMulVec x₄ l₄ = !![0, 0, 0, 0; 1, 0, -1, 0; 0, 0, 0, 0; 1, 0, -1, 0] ∧
    vecMulVec x₄ l₄ * vecMulVec x₄ l₄ = 0 := by
  refine ⟨?_, vecMulVec_mul_self l₄_dotProduct_x₄⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [vecMulVec_apply, x₄, l₄]

theorem N₄_ne_zero : vecMulVec x₄ l₄ ≠ 0 := by
  intro h
  have := congrFun (congrFun h 1) 0
  simp [vecMulVec_apply, x₄, l₄] at this

/-- `v₀ = (1, 1, 1, 1)` and `v₂ = (1, −1, 1, −1)` for `ζ = i`. -/
theorem fourierVec_zero_two :
    fourierVec Complex.I (0 : Fin 4) = ![1, 1, 1, 1] ∧
      fourierVec Complex.I (2 : Fin 4) = ![1, -1, 1, -1] := by
  refine ⟨?_, ?_⟩ <;> funext j <;> fin_cases j <;>
    simp [fourierVec, pow_succ, Complex.I_mul_I]

/-- `e₁ + e₃ = (v₀ − v₂)/2` lies in the two-dimensional steps of both flags. -/
theorem x₄_mem : x₄ ∈ coordFlag π₄ 2 ⊓ fourierFlag Complex.I σ₄ 2 := by
  refine ⟨mem_coordFlag.2 fun j hj => ?_, ?_⟩
  · fin_cases j <;> simp_all [x₄, π₄]
  · refine (mem_span_range_iff_exists_fun ℂ).2 ⟨![1 / 2, -1 / 2], ?_⟩
    funext j
    fin_cases j <;>
      simp [Fin.sum_univ_two, σ₄, x₄, fourierVec, pow_succ, Complex.I_mul_I] <;> norm_num

/-- `λ = e₀* − e₂*` vanishes on `V^σ_2 = ⟨v₀, v₂⟩`. -/
theorem l₄_dotProduct_of_mem {v : Fin 4 → ℂ} (hv : v ∈ fourierFlag Complex.I σ₄ 2) :
    l₄ ⬝ᵥ v = 0 := by
  induction hv using span_induction with
  | mem _ h =>
    obtain ⟨a, rfl⟩ := h
    fin_cases a <;>
      simp [σ₄, l₄, fourierVec, dotProduct, Fin.sum_univ_four, pow_succ, Complex.I_mul_I]
  | zero => exact dotProduct_zero _
  | add _ _ _ _ h₁ h₂ => rw [dotProduct_add, h₁, h₂, add_zero]
  | smul a _ _ h => rw [dotProduct_smul, h, smul_zero]

/-- **The smallest failure** (Example 2.3), as flags: for `n = 4`, `π = (1, 3, 0, 2)`,
`σ = (0, 2, 1, 3)`, the steps `E^π_2` and `V^σ_{4-2}` meet in `e₁ + e₃ ≠ 0`: the two flags are
not transversal. -/
@[montpellier "123, 21–22"]
theorem smallFailure_not_transversal :
    coordFlag π₄ 2 ⊓ fourierFlag Complex.I σ₄ 2 ≠ ⊥ := by
  intro h
  have := h ▸ x₄_mem
  rw [mem_bot] at this
  have := congrFun this 1
  simp [x₄] at this

/-- **The smallest failure** (Example 2.3): `1 + tN`, `N = (e₁ + e₃) ⊗ (e₀* − e₂*)`, fixes both
complete flags `E^π` and `V^σ`, for every `t`. -/
@[montpellier "123, 21–22"]
theorem smallFailure_mem_stab (t : ℂ) :
    transvection x₄ l₄ l₄_dotProduct_x₄ t ∈
      stab (fun k : Fin 5 => coordFlag π₄ k) ⊓ stab (fourierFlag Complex.I σ₄) := by
  have hV := (isCompleteFlag_fourierFlag Complex.isPrimitiveRoot_I σ₄).1
  refine ⟨transvection_mem_stab _ _ fun k => ?_, transvection_mem_stab _ _ fun k => ?_⟩
  · by_cases hk : (k : ℕ) ≤ 2
    · refine Or.inl fun v hv => ?_
      rw [mem_coordFlag] at hv
      have h2 : v 0 = 0 := hv 2 (by simp; omega)
      have h3 : v 2 = 0 := hv 3 (by simp; omega)
      simp [l₄, dotProduct, Fin.sum_univ_four, h2, h3]
    · refine Or.inr (mem_coordFlag.2 fun j hj => ?_)
      have : (j : ℕ) ≥ 2 := by omega
      fin_cases j <;> simp_all [x₄, π₄]
  · by_cases hk : (k : ℕ) ≤ 2
    · exact Or.inl fun v hv => l₄_dotProduct_of_mem (hV (Fin.le_def.2 hk) hv)
    · exact Or.inr (hV (Fin.le_def.2 (by simp; omega)) x₄_mem.2)

/-- **The smallest failure** (Example 2.3): the Borel subgroups of the coordinate flag `E^π`
and of the Fourier flag `V^σ`, both containing one of the two tori in apposition, are not
opposite. -/
@[montpellier "123, 21–22"]
theorem smallFailure_not_areOpposite :
    ¬ AreOpposite (stab fun k : Fin 5 => coordFlag π₄ k) (stab (fourierFlag Complex.I σ₄)) :=
  not_areOpposite_of_transvection_mem l₄_dotProduct_x₄ N₄_ne_zero
    (smallFailure_mem_stab 1).1 (smallFailure_mem_stab 1).2

/-- The same failure through the criterion `isOpposite_stab_iff` of `Folder123KostantBorel`:
moved by `e_{π j} ↦ e_j`, so that `E^π` becomes the standard flag, the Fourier flag `V^σ` is not
opposite to the upper triangular Borel. -/
@[montpellier "123, 21–22"]
theorem smallFailure_not_isOpposite :
    ¬ IsOpposite (stab fun k : Fin 5 => act (permGL ℂ π₄)⁻¹ (fourierFlag Complex.I σ₄ k)) := by
  have hV := isCompleteFlag_fourierFlag Complex.isPrimitiveRoot_I σ₄
  intro hop
  have h := (isOpposite_stab_iff (V := fun k : Fin 5 => act (permGL ℂ π₄)⁻¹
    (fourierFlag Complex.I σ₄ k)) ⟨fun a b hab => Submodule.map_mono (hV.1 hab),
    fun k => by rw [finrank_act, hV.2]⟩).1 hop
  have hx : x₄ ∘ π₄ ∈ act (permGL ℂ π₄)⁻¹ (fourierFlag Complex.I σ₄ 2) ⊓ stdFlag (4 - 2) := by
    refine ⟨mem_act.2 ⟨x₄, x₄_mem.2, ?_⟩, mem_stdFlag.2 fun j hj => ?_⟩
    · exact permGL_inv_mulVec π₄ x₄
    · fin_cases j <;> simp_all [x₄, π₄]
  have := (h 2).le hx
  rw [mem_bot] at this
  have := congrFun this 0
  simp [x₄, π₄] at this

/-- **Grothendieck's question to Kostant, both Borels varying, fails for `n = 4`** (folder 123,
pp. 21–22): `OpenProblems.AbelianVarieties.KostantAllPairsOppositeTypeA 4` is false. Example 2.3
read in the flags of that proposition: `c = 1` (all coefficients of `E' = cyclicElement 4 1`
equal to `1`), the coordinate flag of `π = (1, 3, 0, 2)` and the Fourier flag `V^σ` of
`σ = (0, 2, 1, 3)`, `ζ = i`. The Fourier vectors are eigenvectors of `cyclicElement 4 1` itself
(`cyclicElement_mulVec_fourierVec`, the transpose of the paper's shift has the same eigenlines),
so `V^σ` is `E'`-stable, and `e₁ + e₃ ∈ V^σ_2` vanishes at the coordinates `π 2 = 0` and
`π 3 = 2`. -/
@[montpellier "123, 21–22"]
theorem not_kostantAllPairsOppositeTypeA_four :
    ¬ OpenProblems.AbelianVarieties.KostantAllPairsOppositeTypeA 4 := by
  intro h
  have hV := isCompleteFlag_fourierFlag Complex.isPrimitiveRoot_I σ₄
  have hx := h 1 (fun _ => one_ne_zero) π₄ (fourierFlag Complex.I σ₄) hV.1 hV.2
    (fun k _ hv => cyclicElement_mulVec_mem_fourierFlag Complex.isPrimitiveRoot_I σ₄ k hv) 2 x₄
    x₄_mem.2 (fun j hj => by fin_cases j <;> simp_all [x₄, π₄])
  have := congrFun hx 1
  simp [x₄] at this

end Four

end Grothendieck.Alderliefste2612_01515
