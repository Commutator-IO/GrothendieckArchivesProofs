/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.GroupTheory.GTInvertibility

/-!
# Endomorphisms of the profinite loop groups that respect the loops

Let `π = Π̂_{g,ν}` be the profinite completion of the fundamental group of a surface of genus `g`
with `ν ≥ 1` points removed, with the loops `l_i`. A continuous endomorphism that maps each `l_i`
to a conjugate of `l_i^{λ_i}`, `λ_i ∈ Ẑ^*`, is an automorphism: `bijective_of_loops`,
`bijective_of_pow`. For `g = 0`, `ν = 3` this is `GTInvertibility.bijective_free`. There is no
condition on the images of the other generators.

## The proof

Let `U` be an open subgroup that contains the image. The covering of the surface defined by `U` has
above each removed point `i` a point `p_i` without ramification. In `H₁(U, ℤ/2)` the sum of the
classes of the loops around the `p_i` is `0`, since commutators of elements of `U` vanish there. The
only relation between the classes of the loops around all the points above the removed ones is that
their sum is `0`. So the `p_i` are all these points, and the covering has degree `1`.

In Lean, `H₁(U, ℤ/2)` is replaced by the actions of `π` on `π/U × ℤ/2` above the action on `π/U`
(`exists_cocycle`): since `π` is free, the translations of the generators can be chosen. The last
loop is a product of the others; writing that each choice gives the sum `0`, we find that the path
of this product from `p_ν` stays at `p_ν`, so that every generator fixes `p_ν`.

The proof was produced by an AI and is checked by Lean; no person has reviewed it. No claim of
novelty is made.
-/

@[expose] public section

namespace Grothendieck.GTInvertibility

open Folder140_2 Folder140_3 Equiv
open scoped commutatorElement

universe u

variable {π : Type u} [Group π] [TopologicalSpace π]

/-! ### Actions above `π/U` -/

section Cocycle

variable [IsTopologicalGroup π] [CompactSpace π] [TotallyDisconnectedSpace π]

/-- Let `U` be an open subgroup of a free profinite group with the basis `b`. The translations of
the `b i` in an action on `π/U × ℤ/2` above the action on `π/U` can be prescribed. `D k p` is the
translation of `k` above the point `p`. -/
theorem exists_cocycle {I : Type*} {b : I → π} (hb : IsFreeProfinite b) {U : Subgroup π}
    (hU : IsOpen (U : Set π)) (t : I → π ⧸ U → ZMod 2) :
    ∃ D : π → π ⧸ U → ZMod 2, (∀ i p, D (b i) p = t i p) ∧
      (∀ k k' p, D (k * k') p = D k (k' • p) + D k' p) ∧
      ∀ p, ∃ S : Subgroup π, IsClosed (S : Set π) ∧ ∀ k, k ∈ S ↔ k • p = p ∧ D k p = 0 := by
  classical
  have hUc := Subgroup.isClosed_of_isOpen _ hU
  have : Finite (π ⧸ U) := Subgroup.quotient_finite_of_isOpen _ hU
  have hfin : U.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  let s (i : I) : Perm ((π ⧸ U) × ZMod 2) :=
    { toFun := fun p => (b i • p.1, p.2 + t i p.1)
      invFun := fun p => ((b i)⁻¹ • p.1, p.2 - t i ((b i)⁻¹ • p.1))
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  obtain ⟨φ, hφ, h1⟩ := hb.exists_hom (Perm ((π ⧸ U) × ZMod 2)) s
  have hbi (i p) : φ (b i) p = (b i • p.1, p.2 + t i p.1) := congr($(h1 i) p)
  -- `φ(k)` is a translation above the action of `k`
  let H : Subgroup π :=
    { carrier := {k | ∀ p c, φ k (p, c) = (k • p, c + (φ k (p, 0)).2)}
      one_mem' := fun p c => by rw [map_one, one_smul, Perm.one_apply, Perm.one_apply, add_zero]
      mul_mem' := fun {k k'} hk hk' p c => by
        rw [map_mul, Perm.mul_apply, Perm.mul_apply, hk' p c, hk, hk' p 0, hk _ (0 + _), mul_smul,
          zero_add]
        congr 1
        ring
      inv_mem' := fun {k} hk p c => by
        have h2 : φ k (k⁻¹ • p, c - (φ k (k⁻¹ • p, 0)).2) = (p, c) := by
          rw [hk, smul_inv_smul, sub_add_cancel]
        have h3 : φ k (k⁻¹ • p, 0 - (φ k (k⁻¹ • p, 0)).2) = (p, 0) := by
          rw [hk, smul_inv_smul, sub_add_cancel]
        rw [map_inv, Perm.inv_eq_iff_eq.2 h2.symm, Perm.inv_eq_iff_eq.2 h3.symm, zero_sub,
          sub_eq_add_neg] }
  have hH : H = ⊤ := by
    refine hb.eq_top_of_isClosed H (Subgroup.isClosed_of_isOpen _ ?_) fun i p c => ?_
    · have h3 : IsOpen (U.normalCore : Set π) := U.normalCore.isOpen_of_isClosed_of_finiteIndex
        (U.normalCore_isClosed hUc)
      refine Subgroup.isOpen_mono (H₁ := φ.ker ⊓ U.normalCore) ?_ (hφ.inter h3)
      rintro k ⟨h4, h5⟩ p c
      rw [Subgroup.normalCore_eq_ker] at h5
      rw [show φ k = 1 from h4, show k • p = p from
        congr($(show MulAction.toPermHom π _ k = 1 from h5) p), Perm.one_apply, Perm.one_apply,
        add_zero]
    · rw [hbi, hbi, zero_add]
  have key (k p c) : φ k (p, c) = (k • p, c + (φ k (p, 0)).2) := hH.ge (Subgroup.mem_top k) p c
  refine ⟨fun k p => (φ k (p, 0)).2, fun i p => ?_, fun k k' p => ?_, fun p => ?_⟩
  · change (φ (b i) (p, 0)).2 = _
    rw [hbi, zero_add]
  · change (φ (k * k') (p, 0)).2 = (φ k (k' • p, 0)).2 + (φ k' (p, 0)).2
    rw [map_mul, Perm.mul_apply, key k' p 0, key k, zero_add]
    exact add_comm _ _
  · refine ⟨(MulAction.stabilizer (Perm ((π ⧸ U) × ZMod 2)) (p, (0 : ZMod 2))).comap φ, ?_,
      fun k => ?_⟩
    · refine Subgroup.isClosed_of_isOpen _ (Subgroup.isOpen_mono (H₁ := φ.ker) (fun k hk => ?_) hφ)
      change φ k (p, 0) = (p, 0)
      rw [show φ k = 1 from hk, Perm.one_apply]
    · change φ k (p, 0) = (p, 0) ↔ _
      rw [key, zero_add, Prod.mk.injEq]

end Cocycle

/-! ### Paths of products -/

section Path

variable {E : Type*} [MulAction π E]

/-- The point reached from `q` by the factors of the product `F 0 ⋯ F (n-1)` after the factor
`i`. -/
def after {n : ℕ} (F : Fin n → π) (q : E) (i : Fin n) : E :=
  ((List.ofFn F).drop (i + 1)).prod • q

omit [TopologicalSpace π] in
lemma after_zero {n : ℕ} (F : Fin (n + 1) → π) (q : E) :
    after F q 0 = (List.ofFn fun i : Fin n => F i.succ).prod • q := by
  simp [after, List.ofFn_succ]

omit [TopologicalSpace π] in
lemma after_succ {n : ℕ} (F : Fin (n + 1) → π) (q : E) (i : Fin n) :
    after F q i.succ = after (fun i : Fin n => F i.succ) q i := by
  simp [after, List.ofFn_succ]

omit [TopologicalSpace π] in
/-- The translation of a product is the sum of the translations along the path. -/
lemma cocycle_prod {D : π → E → ZMod 2} (hD : ∀ k k' p, D (k * k') p = D k (k' • p) + D k' p)
    {n : ℕ} (F : Fin n → π) (q : E) :
    D (List.ofFn F).prod q = ∑ i, D (F i) (after F q i) := by
  induction n with
  | zero =>
    have h1 := hD 1 1 q
    rw [mul_one, one_smul] at h1
    simpa using h1
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons, hD, ih, Fin.sum_univ_succ, after_zero]
    simp only [after_succ]

omit [TopologicalSpace π] in
/-- If each factor fixes the point where the path meets it, each factor fixes `q`. -/
lemma smul_eq_of_after {n : ℕ} (F : Fin n → π) (q : E)
    (h : ∀ i, F i • after F q i = after F q i) :
    (∀ i, F i • q = q) ∧ (List.ofFn F).prod • q = q ∧ ∀ i, after F q i = q := by
  induction n with
  | zero => exact ⟨fun i => i.elim0, by simp, fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨h1, h2, h3⟩ := ih (fun i => F i.succ) fun i => by
      have h4 := h i.succ
      rwa [after_succ] at h4
    have h5 : after F q 0 = q := by rw [after_zero, h2]
    have h6 : F 0 • q = q := by
      have h7 := h 0
      rwa [h5] at h7
    refine ⟨Fin.cases h6 h1, ?_, Fin.cases h5 fun i => by rw [after_succ, h3]⟩
    rw [List.ofFn_succ, List.prod_cons, mul_smul, h2, h6]

omit [TopologicalSpace π] in
/-- The translation of a commutator. -/
lemma cocycle_commutator {D : π → E → ZMod 2}
    (hD : ∀ k k' p, D (k * k') p = D k (k' • p) + D k' p) (a b : π) (p : E) :
    D ⁅a, b⁆ p = D a (b • a⁻¹ • b⁻¹ • p) + D b (a⁻¹ • b⁻¹ • p) + D a (a⁻¹ • b⁻¹ • p) +
      D b (b⁻¹ • p) := by
  have h1 (p : E) : D 1 p = 0 := by simpa using hD 1 1 p
  have hinv (k : π) (p : E) : D k⁻¹ p = D k (k⁻¹ • p) := by
    have h2 := hD k k⁻¹ p
    rw [mul_inv_cancel, h1] at h2
    exact (CharTwo.add_eq_zero.1 h2.symm).symm
  rw [commutatorElement_def, hD, hD, hD, hinv, hinv]

end Path

/-! ### The main theorem -/

section Main

variable [IsTopologicalGroup π] [CompactSpace π] [TotallyDisconnectedSpace π] {g n : ℕ}
  {x y : Fin g → π} {l : Fin (n + 1) → π}

omit [TopologicalSpace π] [IsTopologicalGroup π] [CompactSpace π]
  [TotallyDisconnectedSpace π] in
lemma after_of_mem {U : Subgroup π} {m : ℕ} (F : Fin m → π) (hF : ∀ i, F i ∈ U) (i : Fin m) :
    after F ((1 : π) : π ⧸ U) i = ((1 : π) : π ⧸ U) := by
  change ((_ * 1 : π) : π ⧸ U) = _
  rw [mul_one, eq_comm, QuotientGroup.eq, inv_one, one_mul]
  refine Subgroup.list_prod_mem _ fun k hk => ?_
  obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).1 (List.mem_of_mem_drop hk)
  exact hF j

/-- Let `x_a`, `y_a`, `l_i` be a basis of a loop group `π` of type `(g, ν)`, `ν ≥ 1`. An open
subgroup `U` that contains elements `X_a`, `Y_a` and `G_i L_i G_i⁻¹` with
`∏ [X_a, Y_a] · ∏ G_i L_i G_i⁻¹ = 1`, where `L_i` generates the same closed subgroup as `l_i`,
is `π`. -/
theorem eq_top_of_isOpen_loops (h : IsLoopBasis x y l) {X Y : Fin g → π} {L G : Fin (n + 1) → π}
    (hL : ∀ i, closedZpowers (L i) = closedZpowers (l i))
    (hrel : loopWord X Y (fun i => G i * L i * (G i)⁻¹) = 1) {U : Subgroup π}
    (hU : IsOpen (U : Set π)) (hX : ∀ a, X a ∈ U) (hY : ∀ a, Y a ∈ U)
    (hG : ∀ i, G i * L i * (G i)⁻¹ ∈ U) : U = ⊤ := by
  classical
  let v : π ⧸ U := ((1 : π) : π ⧸ U)
  have hv (k : π) : k • v = v ↔ k ∈ U := by
    change ((k * 1 : π) : π ⧸ U) = ((1 : π) : π ⧸ U) ↔ _
    rw [mul_one, eq_comm, QuotientGroup.eq, inv_one, one_mul]
  let p (i : Fin (n + 1)) : π ⧸ U := (G i)⁻¹ • v
  let l' : Fin n → π := l ∘ Fin.castSucc
  let q := p (Fin.last n)
  have hb := h.isFreeProfinite
  -- `l_i` fixes `p_i`
  have hLp (i) : L i • p i = p i := by
    have h1 := (hv _).2 (hG i)
    rw [mul_smul, mul_smul] at h1
    exact eq_inv_smul_iff.2 h1
  -- the sum over the `p_i`
  have hsum (t : (Fin g ⊕ Fin g) ⊕ Fin n → π ⧸ U → ZMod 2) : ∃ D : π → π ⧸ U → ZMod 2,
      (∀ i p, D (loopGens x y l i) p = t i p) ∧
      (∀ k k' p, D (k * k') p = D k (k' • p) + D k' p) ∧ (∀ i, l i • p i = p i) ∧
      ∑ i, D (l i) (p i) = 0 := by
    obtain ⟨D, h1, hD, h3⟩ := exists_cocycle hb hU t
    have hD1 (p) : D 1 p = 0 := by simpa using hD 1 1 p
    have key (i) : l i • p i = p i ∧ D (L i) (p i) = D (l i) (p i) := by
      obtain ⟨S, hS, h4⟩ := h3 (p i)
      have h5 (z : π) : z ∈ S ↔ closedZpowers z ≤ S :=
        ⟨fun hz => Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.2 hz) hS,
          fun hz => hz (mem_closedZpowers z)⟩
      have h6 : L i ∈ S ↔ l i ∈ S := by rw [h5, h5, hL]
      have hst : IsClosed (MulAction.stabilizer π (p i) : Set π) := by
        have h7 : MulAction.stabilizer π (p i) = U.comap (MulAut.conj (G i)).toMonoidHom := by
          ext k
          rw [MulAction.mem_stabilizer_iff, Subgroup.mem_comap]
          change _ ↔ G i * k * (G i)⁻¹ ∈ U
          rw [← hv, mul_smul, mul_smul]
          exact eq_inv_smul_iff
        rw [h7]
        exact (Subgroup.isClosed_of_isOpen _ hU).preimage
          ((continuous_const.mul continuous_id).mul continuous_const)
      have h8 : l i • p i = p i := by
        have h9 : closedZpowers (L i) ≤ MulAction.stabilizer π (p i) :=
          Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.2 (hLp i)) hst
        exact h9 (hL i ▸ mem_closedZpowers (l i))
      refine ⟨h8, ?_⟩
      rw [h4, h4, and_iff_right (hLp i), and_iff_right h8] at h6
      have h10 : ∀ a b : ZMod 2, (a = 0 ↔ b = 0) → a = b := by decide
      exact h10 _ _ h6
    refine ⟨D, h1, hD, fun i => (key i).1, ?_⟩
    have h4 := hD1 v
    have hc : D (List.ofFn fun a => ⁅X a, Y a⁆).prod v = 0 := by
      have hXY (a) : ⁅X a, Y a⁆ ∈ U := by
        rw [commutatorElement_def]
        exact mul_mem (mul_mem (mul_mem (hX a) (hY a)) (inv_mem (hX a))) (inv_mem (hY a))
      rw [cocycle_prod hD]
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [after_of_mem _ hXY, cocycle_commutator hD, (hv _).2 (inv_mem (hY a)),
        (hv _).2 (inv_mem (hX a)), (hv _).2 (hY a)]
      generalize D (X a) _ = c
      generalize D (Y a) _ = d
      revert c d
      decide
    rw [← hrel, loopWord, hD, (hv _).2 (Subgroup.list_prod_mem _ fun k hk => ?_), hc, zero_add,
      cocycle_prod hD] at h4
    · rw [← h4]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [after_of_mem _ hG, hD, hD, ← (key i).2]
      have h5 := hD (G i) (G i)⁻¹ v
      rw [mul_inv_cancel, hD1] at h5
      change _ = D (G i) (L i • p i) + D (L i) (p i) + _
      rw [hLp, add_right_comm]
      change _ = D (G i) ((G i)⁻¹ • v) + D (G i)⁻¹ v + _
      rw [← h5, zero_add]
    · obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).1 hk
      exact hG j
  let F (a : Fin g) : π := ⁅x a, y a⁆
  -- the same for the path of the product of the loops except the last
  have hpath (t : (Fin g ⊕ Fin g) ⊕ Fin n → π ⧸ U → ZMod 2) : ∃ D : π → π ⧸ U → ZMod 2,
      (∀ i p, D (loopGens x y l i) p = t i p) ∧
      (∀ k k' p, D (k * k') p = D k (k' • p) + D k' p) ∧
      ∑ a, D (F a) (after F ((List.ofFn l').prod • q) a) + ∑ i, t (.inr i) (after l' q i) =
        ∑ i : Fin n, t (.inr i) (p i.castSucc) := by
    obtain ⟨D, h1, hD, h2, h3⟩ := hsum t
    refine ⟨D, h1, hD, ?_⟩
    have h4 := h.rel
    rw [loopWord_succ] at h4
    have h5 := hD (loopWord x y l') (l (Fin.last n)) q
    rw [h4, h2, show D 1 q = 0 by simpa using hD 1 1 q, loopWord, hD, cocycle_prod hD,
      cocycle_prod hD] at h5
    rw [Fin.sum_univ_castSucc] at h3
    have h6 (i : Fin n) (p) : D (l' i) p = t (.inr i) p := h1 (.inr i) p
    have h7 (i : Fin n) (p) : D (l i.castSucc) p = t (.inr i) p := h1 (.inr i) p
    simp only [h6] at h5
    simp only [h7] at h3
    exact (CharTwo.add_eq_zero.1 h5.symm).trans (CharTwo.add_eq_zero.1 h3).symm
  -- the loops fix `q`
  have hl (i : Fin n) : l' i • after l' q i = after l' q i := by
    obtain ⟨-, -, -, h2, -⟩ := hsum fun _ _ => 0
    obtain ⟨D, h1, hD, h3⟩ := hpath fun j r => match j with
      | .inl _ => 0
      | .inr j => if j = i ∧ r = after l' q i then 1 else 0
    have h4 (a : Fin g) (r) : D (F a) r = 0 := by
      have hx (r) : D (x a) r = 0 := h1 (.inl (.inl a)) r
      have hy (r) : D (y a) r = 0 := h1 (.inl (.inr a)) r
      rw [cocycle_commutator hD, hx, hx, hy, hy]
      rfl
    rw [Finset.sum_eq_zero fun a _ => h4 a _, zero_add,
      Finset.sum_eq_single i (fun j _ hj => ite_eq_right fun h => hj h.1)
        (fun hi => absurd (Finset.mem_univ i) hi),
      Finset.sum_eq_single i (fun j _ hj => ite_eq_right fun h => hj h.1)
        (fun hi => absurd (Finset.mem_univ i) hi), ite_eq_left ⟨rfl, rfl⟩] at h3
    have h5 : p i.castSucc = after l' q i := by
      by_contra hne
      rw [ite_eq_right fun h => hne h.2] at h3
      exact absurd h3 (by decide)
    rw [← h5]
    exact h2 i.castSucc
  obtain ⟨hl1, hl2, -⟩ := smul_eq_of_after l' q hl
  -- the other generators fix `q`
  have hxy (a : Fin g) : x a • after F q a = after F q a ∧ y a • after F q a = after F q a := by
    let r₁ := (y a)⁻¹ • after F q a
    let r₂ := (x a)⁻¹ • r₁
    let r₃ := y a • r₂
    have key (tx ty : π ⧸ U → ZMod 2) : tx r₃ + ty r₂ + tx r₂ + ty r₁ = 0 := by
      obtain ⟨D, h1, hD, h3⟩ := hpath fun j r => match j with
        | .inl (.inl j) => if j = a then tx r else 0
        | .inl (.inr j) => if j = a then ty r else 0
        | .inr _ => 0
      have h4 (b r) : D (x b) r = if b = a then tx r else 0 := h1 (.inl (.inl b)) r
      have h5 (b r) : D (y b) r = if b = a then ty r else 0 := h1 (.inl (.inr b)) r
      rw [hl2] at h3
      simp only [Finset.sum_const_zero, add_zero] at h3
      rw [Finset.sum_eq_single a (fun b _ hba => by
          rw [cocycle_commutator hD]
          simp only [h4, h5, ite_eq_right hba, add_zero])
        (fun hi => absurd (Finset.mem_univ a) hi), cocycle_commutator hD] at h3
      simpa only [h4, h5, ite_true] using h3
    have h1 : r₂ = r₃ := by
      by_contra hne
      have h2 := key (fun r => if r = r₃ then 1 else 0) fun _ => 0
      rw [ite_eq_left rfl, ite_eq_right hne] at h2
      exact absurd h2 (by decide)
    have h2 : r₂ = r₁ := by
      by_contra hne
      have h2 := key (fun _ => 0) fun r => if r = r₁ then 1 else 0
      rw [ite_eq_left rfl, ite_eq_right hne] at h2
      exact absurd h2 (by decide)
    have h3 : after F q a = r₁ := by
      calc _ = y a • r₁ := (smul_inv_smul _ _).symm
        _ = r₁ := by rw [← h2]; exact h1.symm
    have h4 : x a • r₁ = r₁ := by
      calc _ = x a • r₂ := by rw [h2]
        _ = r₁ := smul_inv_smul _ _
    rw [h3]
    exact ⟨h4, (smul_inv_smul _ _ : y a • r₁ = after F q a).trans h3⟩
  have hF := (smul_eq_of_after F q fun a => by
    change ⁅x a, y a⁆ • _ = _
    rw [commutatorElement_def, mul_smul, mul_smul, mul_smul, inv_smul_eq_iff.2 (hxy a).2.symm,
      inv_smul_eq_iff.2 (hxy a).1.symm, (hxy a).2, (hxy a).1]).2.2
  -- so `π` fixes `q`
  have hq (k : π) : k • q = q := by
    have h1 : U.comap (MulAut.conj (G (Fin.last n))).toMonoidHom = ⊤ := by
      refine hb.eq_top_of_isClosed _ ((Subgroup.isClosed_of_isOpen _ hU).preimage
        ((continuous_const.mul continuous_id).mul continuous_const)) fun i => ?_
      have h2 : loopGens x y l i • q = q := by
        rcases i with (a | a) | i
        · have h3 := (hxy a).1
          rwa [hF] at h3
        · have h3 := (hxy a).2
          rwa [hF] at h3
        · exact hl1 i
      change G _ * loopGens x y l i * (G _)⁻¹ ∈ U
      rw [← hv, mul_smul, mul_smul]
      exact eq_inv_smul_iff.1 h2
    have h2 : G (Fin.last n) * k * (G (Fin.last n))⁻¹ ∈ U := h1.ge (Subgroup.mem_top k)
    rw [← hv, mul_smul, mul_smul] at h2
    exact eq_inv_smul_iff.2 h2
  refine eq_top_iff.2 fun k _ => (hv k).1 ?_
  have h1 : v = q := by
    calc v = G (Fin.last n) • q := (smul_inv_smul _ _).symm
      _ = q := hq _
  rw [h1, hq]

/-- A continuous endomorphism of a loop group of type `(g, ν)`, `ν ≥ 1`, that maps each loop `l_i`
to a conjugate of a generator of the closed subgroup of `l_i` is an automorphism. -/
theorem bijective_of_loops (h : IsLoopBasis x y l) (u : π →ₜ* π)
    (hu : ∀ i, ∃ g L, closedZpowers L = closedZpowers (l i) ∧ u (l i) = g * L * g⁻¹) :
    Function.Bijective u := by
  choose G L hL hG using hu
  have hrel : loopWord (u ∘ x) (u ∘ y) (fun i => G i * L i * (G i)⁻¹) = 1 := by
    rw [show (fun i => G i * L i * (G i)⁻¹) = u ∘ l from funext fun i => (hG i).symm,
      ← map_loopWord, h.rel, map_one]
  have hc : IsClosed (u.toMonoidHom.range : Set π) := (isCompact_range (map_continuous u)).isClosed
  have hsurj : Function.Surjective u := by
    by_contra hne
    simp only [Function.Surjective, not_forall] at hne
    obtain ⟨z, hz⟩ := hne
    have hz' : z ∉ u.toMonoidHom.range := hz
    obtain ⟨V, hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
      (hc.isOpen_compl.preimage (continuous_const_mul z))
      (show z * 1 ∉ u.toMonoidHom.range by rwa [mul_one])
    have hle : u.toMonoidHom.range ≤ u.toMonoidHom.range ⊔ V.toSubgroup := le_sup_left
    have h4 := eq_top_of_isOpen_loops h hL hrel
      (Subgroup.isOpen_mono (le_sup_right : V.toSubgroup ≤ u.toMonoidHom.range ⊔ _) V.isOpen')
      (fun a => hle ⟨x a, rfl⟩) (fun a => hle ⟨y a, rfl⟩) (fun i => hle ⟨l i, hG i⟩)
    have h5 : z ∈ u.toMonoidHom.range ⊔ V.toSubgroup := h4.ge (Subgroup.mem_top z)
    have := V.isNormal'
    obtain ⟨w, hw, k, hk, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 h5
    refine hV (inv_mem hk : k⁻¹ ∈ V.toSubgroup) ?_
    change w * k * k⁻¹ ∈ u.toMonoidHom.range
    rwa [mul_inv_cancel_right]
  refine ⟨?_, hsurj⟩
  let e := Finite.equivFin ((Fin g ⊕ Fin g) ⊕ Fin n)
  exact injective_of_surjective (loopGens x y l ∘ e.symm)
    (fun H hH hs => h.isFreeProfinite.eq_top_of_isClosed H hH fun i => by
      have h1 := hs (e i)
      rwa [Function.comp_apply, e.symm_apply_apply] at h1)
    u.toMonoidHom (map_continuous u) hsurj

/-- `bijective_of_loops` with exponents: if `u(l_i)` is conjugate to `l_i^{λ_i}`, `λ_i ∈ Ẑ^*`, for
all the loops, then `u` is an automorphism. The `λ_i` may be different. -/
theorem bijective_of_pow (h : IsLoopBasis x y l) (u : π →ₜ* π) (c : Fin (n + 1) → ZHatˣ)
    (hu : ∀ i, ∃ g, u (l i) = g * pow (l i) (c i) * g⁻¹) : Function.Bijective u :=
  bijective_of_loops h u fun i =>
    (hu i).imp fun _ hg => ⟨_, closedZpowers_pow (l i) (c i), hg⟩

/-- The case of genus `0`: let `l_1, …, l_n` be a basis of a free profinite group. An endomorphism
that maps each `l_i`, and the product `l_1 ⋯ l_n`, to a conjugate of its power with an exponent in
`Ẑ^*` is an automorphism. -/
theorem bijective_of_pow_free {l : Fin n → π} (hb : IsFreeProfinite l) (u : π →ₜ* π)
    (c : Fin n → ZHatˣ) (c₀ : ZHatˣ) (hu : ∀ i, ∃ g, u (l i) = g * pow (l i) (c i) * g⁻¹)
    (hu₀ : ∃ g, u (List.ofFn l).prod = g * pow (List.ofFn l).prod c₀ * g⁻¹) :
    Function.Bijective u := by
  have hb' : IsFreeProfinite (Sum.elim (Sum.elim (![] : Fin 0 → π) ![]) l) := by
    intro P _ _ _ _ _ f
    obtain ⟨φ, h1, h2⟩ := hb P fun i => f (.inr i)
    exact ⟨φ, by rintro ((a | a) | i); exacts [a.elim0, a.elim0, h1 i],
      fun ψ hψ => h2 ψ fun i => hψ (.inr i)⟩
  have hw : loopWord ![] ![] l = (List.ofFn l).prod := by simp [loopWord]
  refine bijective_of_loops hb'.isLoopBasis u fun i => ?_
  refine Fin.lastCases ?_ (fun i => ?_) i
  · obtain ⟨g, hg⟩ := hu₀
    refine ⟨g, (pow (List.ofFn l).prod c₀)⁻¹, ?_, ?_⟩
    · rw [Fin.snoc_last, hw, closedZpowers, closedZpowers, Subgroup.zpowers_inv,
        Subgroup.zpowers_inv]
      exact closedZpowers_pow _ c₀
    · rw [Fin.snoc_last, hw, map_inv, hg]
      group
  · obtain ⟨g, hg⟩ := hu i
    refine ⟨g, pow (l i) (c i), ?_, ?_⟩
    · rw [Fin.snoc_castSucc]
      exact closedZpowers_pow _ _
    · rw [Fin.snoc_castSucc, hg]

end Main

end Grothendieck.GTInvertibility
