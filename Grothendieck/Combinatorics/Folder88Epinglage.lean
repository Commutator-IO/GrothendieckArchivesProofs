/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.Combinatorics.Folder88
public import Mathlib.GroupTheory.Coxeter.Basic
public import Mathlib.GroupTheory.Subgroup.Center
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Grothendieck.Attr

/-!
# Folder 88, pages 2 to 6: the quadruple `(W, R, I, φ)` of a root system, and its automorphisms

A root system `Σ` gives `Φ(Σ) = (W, R, I, φ)`: the Weyl group, the torsor of the bases, the set of
the types, and `φ(r, i)`, the simple reflection of index `i` for the base `r`. `Folder88` has the
structure (`Epinglage`) and the order `2ν` of page 8. This file has what precedes.

## Main results

* `psi_injective_iff` (page 2): `r ↦ (φ(r, i))ᵢ` is injective if and only if the centre of `W` is
  trivial.
* `autGroup`: the group of the automorphisms `(u_W, u_R, u_I)` of `(W, R, I, φ)`. `alpha`,
  `alpha_injective`, `range_alpha` (pages 3 and 4): the map `w ↦ (int(w), w_R, id_I)` identifies
  `W` with the automorphisms which induce the identity on `I`.
* `range_toPerm` (ours; the lower row of the diagram of page 4, completed): if the `φ(r, i)` and the
  `n_{ij}` give a Coxeter presentation of `W`, the permutations of `I` which come from an
  automorphism are those which preserve the `n_{ij}`.
* `sigmaPos_mul_self`, `sigmaPos_comm`, `sigmaPos_comm_sigmaDernier`, `sigmaPos_cube` (page 6): the
  relations between the operations `σ₀, …, σ_{ℓ-1}` on the « repères ».

## Where the page differs

Read on the facsimile, pages 2, 3, 4 and 6.

* Pages 2 and 3: if `Φ(Σ) ≃ Φ(Σ')`, the Dynkin diagrams are isomorphic, « donc » `Σ` and `Σ'` are
  isomorphic. The `n_{ij}` give the Coxeter graph and not the Dynkin diagram (which has also the
  direction of the multiple edges), and the conclusion is false for `B_n` and `C_n`, `n ≥ 3`:
  `reflection_two_smul` and `not_exists_B3_C3`.
* Page 4: the two rows of the diagram end with the same group `Aut(I)`, and the five lemma then
  gives `Aut(Σ) ≃ Aut(Φ(Σ))`. The upper row must end with the automorphisms of the Dynkin diagram,
  the lower row with those of `I` with the `n_{ij}` (`range_toPerm`). These are different, and
  `Aut(Σ) → Aut(Φ(Σ))` is not surjective, if `Σ` is of type `B₂` (`b2_exists_swap`,
  `b2_not_exists_swap`); the same happens for `G₂` and `F₄`. So `Φ` is not an equivalence of
  categories. What the page proves in detail, that `W` is the group of the automorphisms of `Φ(Σ)`
  which induce the identity on `I`, is right.
* Page 6: `σ_i(r, u) = (r, u ∘ τ_i)`, `0 ≤ i ≤ ℓ - 1`, should be `(r, u ∘ τ_{i+1})`,
  `0 ≤ i ≤ ℓ - 2`, as the lines before and after have it. In « `(σ_i σ_{i+1})³ = id` […]
  `0 ≤ i ≤ ℓ - 2` », the bound should be `ℓ - 3`: for `i = ℓ - 2` the second factor is
  `σ_{ℓ-1}`, which is the case the page then studies (as `i = ℓ - 1`, for `i = ℓ - 2`).

## References

* A. Grothendieck, folder 88, pages 2 to 6, facsimile; transcription
  `transcripts/88/batch-01.fr.tex`
* N. Bourbaki, *Groupes et algèbres de Lie*, chapter VI, § 1 and § 4

The proofs were produced by an AI and are checked by Lean; no person has reviewed them. No claim of
novelty is made.
-/

@[expose] public section

namespace Grothendieck.Folder88

open Equiv

section Aut

variable {W R I : Type*} [Group W] [MulAction W R] (E : Epinglage W R I)

/-- **Page 2.** `Ψ : r ↦ (φ(r, i))ᵢ` is injective if and only if the centre of `W` is trivial. The
hypothesis is b): the `φ(r, i)` generate `W`. -/
@[montpellier "88, 2"]
theorem psi_injective_iff [Nonempty R]
    (hgen : ∀ r, Subgroup.closure (Set.range (E.φ r)) = ⊤) :
    Function.Injective E.φ ↔ Subgroup.center W = ⊥ := by
  have key : ∀ w r, E.φ (w • r) = E.φ r ↔ w ∈ Subgroup.center W := by
    intro w r
    rw [Subgroup.mem_center_iff]
    constructor
    · intro h g
      have hg : g ∈ Subgroup.closure (Set.range (E.φ r)) := by rw [hgen]; trivial
      induction hg using Subgroup.closure_induction with
      | mem x hx =>
        obtain ⟨i, rfl⟩ := hx
        have h1 := congrFun h i
        rw [E.equivariant, mul_inv_eq_iff_eq_mul] at h1
        exact h1.symm
      | one => rw [one_mul, mul_one]
      | mul x y _ _ hx hy => rw [mul_assoc, hy, ← mul_assoc, hx, mul_assoc]
      | inv x _ hx => rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, hx, mul_inv_cancel_right]
    · intro h
      funext i
      rw [E.equivariant, ← h, mul_inv_cancel_right]
  constructor
  · intro h
    obtain ⟨r⟩ := ‹Nonempty R›
    exact (Subgroup.eq_bot_iff_forall _).2 fun w hw => E.libre w r (h ((key w r).2 hw))
  · intro h r r' hr
    obtain ⟨w, rfl⟩ := E.transitif r r'
    have h1 := (key w r).1 hr.symm
    rw [h, Subgroup.mem_bot] at h1
    rw [h1, one_smul]

/-- The automorphisms `(u_W, u_R, u_I)` of `(W, R, I, φ)`: `u_R` is affine with homogeneous part
`u_W`, and `φ(u_R r, u_I i) = u_W φ(r, i)`. -/
def autGroup : Subgroup (MulAut W × Perm R × Perm I) where
  carrier := {u | (∀ (w : W) (r : R), u.2.1 (w • r) = u.1 w • u.2.1 r) ∧
    ∀ r i, E.φ (u.2.1 r) (u.2.2 i) = u.1 (E.φ r i)}
  one_mem' := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  mul_mem' := by
    rintro u v ⟨h1, h2⟩ ⟨h3, h4⟩
    refine ⟨fun w r => ?_, fun r i => ?_⟩
    · change u.2.1 (v.2.1 (w • r)) = u.1 (v.1 w) • u.2.1 (v.2.1 r)
      rw [h3, h1]
    · change E.φ (u.2.1 (v.2.1 r)) (u.2.2 (v.2.2 i)) = u.1 (v.1 (E.φ r i))
      rw [h2, h4]
  inv_mem' := by
    rintro u ⟨h1, h2⟩
    refine ⟨fun w r => ?_, fun r i => ?_⟩
    · change u.2.1.symm (w • r) = u.1.symm w • u.2.1.symm r
      rw [Equiv.symm_apply_eq, h1, MulEquiv.apply_symm_apply, Equiv.apply_symm_apply]
    · change E.φ (u.2.1.symm r) (u.2.2.symm i) = u.1.symm (E.φ r i)
      rw [MulEquiv.eq_symm_apply, ← h2, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- **Page 3.** `α(w) = (int(w), w_R, id_I)`. -/
@[montpellier "88, 3"]
def alpha : W →* autGroup E where
  toFun w := ⟨(MulAut.conj w, MulAction.toPerm w, 1), by
    refine ⟨fun w' r => ?_, fun r i => ?_⟩
    · change w • w' • r = (w * w' * w⁻¹) • w • r
      rw [smul_smul, smul_smul, inv_mul_cancel_right]
    · exact E.equivariant w r i⟩
  map_one' := by
    refine Subtype.ext (Prod.ext (map_one _) (Prod.ext (Equiv.ext fun r => one_smul W r) rfl))
  map_mul' w w' := by
    refine Subtype.ext (Prod.ext (map_mul _ _ _)
      (Prod.ext (Equiv.ext fun r => mul_smul w w' r) (one_mul _).symm))

/-- The permutation `u_I` of the types induced by an automorphism. -/
def toPerm : autGroup E →* Perm I :=
  (MonoidHom.snd (Perm R) (Perm I)).comp ((MonoidHom.snd _ _).comp (autGroup E).subtype)

/-- **Page 3.** « `α` est évidemment injectif ». -/
@[montpellier "88, 3"]
theorem alpha_injective [Nonempty R] : Function.Injective (alpha E) := by
  rw [injective_iff_map_eq_one]
  intro w hw
  obtain ⟨r⟩ := ‹Nonempty R›
  refine E.libre w r ?_
  exact congrArg (fun u : autGroup E => u.val.2.1 r) hw

/-- **Pages 3 and 4.** The image of `α` is formed by the automorphisms of `(W, R, I, φ)` which
induce the identity on `I`. The hypothesis is b): the `φ(r₀, i)` generate `W`. -/
@[montpellier "88, 3–4"]
theorem range_alpha (r₀ : R) (hgen : Subgroup.closure (Set.range (E.φ r₀)) = ⊤) :
    (alpha E).range = (toPerm E).ker := by
  ext u
  constructor
  · rintro ⟨w, rfl⟩
    rfl
  · intro hu
    obtain ⟨⟨uW, uR, uI⟩, h1, h2⟩ := u
    have hu' : uI = 1 := hu
    subst hu'
    obtain ⟨a, ha⟩ := E.transitif r₀ (uR r₀)
    -- `u_W = int(a)` on the generators
    have h3 : uW = MulAut.conj a := by
      have h4 : uW.toMonoidHom = (MulAut.conj a).toMonoidHom := by
        refine MonoidHom.eq_of_eqOn_dense hgen ?_
        rintro _ ⟨i, rfl⟩
        change uW (E.φ r₀ i) = a * E.φ r₀ i * a⁻¹
        rw [← E.equivariant, ha]
        exact (h2 r₀ i).symm
      exact MulEquiv.ext fun w => DFunLike.congr_fun h4 w
    subst h3
    refine ⟨a, Subtype.ext (Prod.ext rfl (Prod.ext (Equiv.ext fun r => ?_) rfl))⟩
    obtain ⟨w, rfl⟩ := E.transitif r₀ r
    change a • w • r₀ = uR (w • r₀)
    refine ((h1 w r₀).trans ?_).symm
    change (a * w * a⁻¹) • uR r₀ = _
    rw [← ha, smul_smul, smul_smul, inv_mul_cancel_right]

/-- An automorphism preserves the orders `n_{ij}` of the products `φ(r, i) φ(r, j)`. -/
theorem orderOf_toPerm (u : autGroup E) (r : R) (i j : I) :
    orderOf (E.φ r (toPerm E u i) * E.φ r (toPerm E u j)) = orderOf (E.φ r i * E.φ r j) := by
  obtain ⟨⟨uW, uR, uI⟩, h1, h2⟩ := u
  rw [← orderOf_indep E r (uR r)]
  change orderOf (E.φ (uR r) (uI i) * E.φ (uR r) (uI j)) = _
  have h3 : ∀ i, E.φ (uR r) (uI i) = uW (E.φ r i) := h2 r
  rw [h3, h3, ← map_mul, MulEquiv.orderOf_eq]

/-- **The lower row of the diagram of page 4, completed.** If the `φ(r₀, i)` are the simple
reflections of a Coxeter system (this is c)), the permutations of `I` induced by the automorphisms
of `(W, R, I, φ)` are exactly those which preserve the Coxeter matrix `(n_{ij})`. On the page the
row stops at `Aut(I)`; this theorem is ours. -/
theorem range_toPerm (r₀ : R) {M : CoxeterMatrix I} (cs : CoxeterSystem M W)
    (hcs : ∀ i, cs.simple i = E.φ r₀ i) (hM : ∀ i j, M i j = orderOf (E.φ r₀ i * E.φ r₀ j))
    (e : Perm I) : e ∈ (toPerm E).range ↔ ∀ i j, M (e i) (e j) = M i j := by
  constructor
  · rintro ⟨u, rfl⟩ i j
    rw [hM, hM, orderOf_toPerm]
  · intro he
    have hlift : ∀ e : Perm I, (∀ i j, M (e i) (e j) = M i j) →
        M.IsLiftable fun i => cs.simple (e i) := fun e he i j => by
      rw [← he i j]; exact cs.simple_mul_simple_pow _ _
    have he' : ∀ i j, M (e.symm i) (e.symm j) = M i j := fun i j => by
      rw [← he, apply_symm_apply, apply_symm_apply]
    let F := cs.lift ⟨_, hlift e he⟩
    let G := cs.lift ⟨_, hlift e.symm he'⟩
    have hF : ∀ i, F (cs.simple i) = cs.simple (e i) := cs.lift_apply_simple (hlift e he)
    have hG : ∀ i, G (cs.simple i) = cs.simple (e.symm i) :=
      cs.lift_apply_simple (hlift e.symm he')
    let uW : MulAut W := MonoidHom.toMulEquiv F G
      (cs.ext_simple fun i => by
        rw [MonoidHom.comp_apply, hF, hG, symm_apply_apply, MonoidHom.id_apply])
      (cs.ext_simple fun i => by
        rw [MonoidHom.comp_apply, hG, hF, apply_symm_apply, MonoidHom.id_apply])
    let t : W ≃ R := Equiv.ofBijective (· • r₀) ⟨fun w w' h => by
        have h1 : (w'⁻¹ * w) • r₀ = r₀ := by
          rw [mul_smul, show w • r₀ = w' • r₀ from h, inv_smul_smul]
        exact (inv_mul_eq_one.1 (E.libre _ _ h1)).symm, E.transitif r₀⟩
    have ht : ∀ w, t w = w • r₀ := fun _ => rfl
    let uR : Perm R := t.symm.trans (uW.toEquiv.trans t)
    have hR : ∀ w, uR (w • r₀) = uW w • r₀ := fun w => by
      change t (uW (t.symm (w • r₀))) = _
      rw [← ht w, symm_apply_apply, ht]
    refine ⟨⟨(uW, uR, e), fun w r => ?_, fun r i => ?_⟩, rfl⟩
    · obtain ⟨w', rfl⟩ := E.transitif r₀ r
      change uR (w • w' • r₀) = uW w • uR (w' • r₀)
      rw [smul_smul, hR, hR, map_mul, smul_smul]
    · obtain ⟨w, rfl⟩ := E.transitif r₀ r
      change E.φ (uR (w • r₀)) (e i) = uW (E.φ (w • r₀) i)
      rw [hR, E.equivariant, E.equivariant, map_mul, map_mul, map_inv, ← hcs, ← hcs]
      congr 2
      exact (hF i).symm

end Aut

/-! ### The relations of page 6 -/

section Relations

variable {W R I : Type*} [Group W] [MulAction W R] (E : Epinglage W R I) (n : ℕ)

/-- `σ_k(r, u) = (r, u ∘ τ_{k+1})`, `0 ≤ k ≤ ℓ - 2`, with `ℓ = n + 2`: `τ_{k+1}` exchanges the
positions `k + 1` and `k + 2`, which are `k` and `k + 1` in `Fin (n + 2)`. -/
def sigmaPos (k : Fin (n + 1)) : Perm (R × Rep' n I) :=
  (1 : Perm R).prodCongr (Equiv.equivCongr (swap k.castSucc k.succ) (Equiv.refl I))

theorem sigmaPos_apply (k : Fin (n + 1)) (r : R) (u : Rep' n I) :
    sigmaPos n k (r, u) = (r, (swap k.castSucc k.succ).trans u) := by
  simp only [sigmaPos, prodCongr_apply, Prod.map_apply, Perm.coe_one, id]
  rfl

/-- `σ_{ℓ-2}` is `sigmaAvant`. -/
theorem sigmaPos_last : sigmaPos (R := R) (I := I) n (Fin.last n) = sigmaAvant n :=
  Equiv.ext fun x => sigmaPos_apply n _ x.1 x.2

theorem swap_trans_mul {m : ℕ} (a b : Perm (Fin m)) (u : Fin m ≃ I) :
    a.trans (b.trans u) = (b * a).trans u := rfl

/-- `σ_k² = 1`; for `σ_{ℓ-1}` this is `sigmaDernier_involutive`. -/
@[montpellier "88, 6"]
theorem sigmaPos_mul_self (k : Fin (n + 1)) :
    sigmaPos (R := R) (I := I) n k * sigmaPos n k = 1 := by
  refine Equiv.ext fun ⟨r, u⟩ => ?_
  rw [Perm.mul_apply, sigmaPos_apply, sigmaPos_apply, swap_trans_mul, swap_mul_self]
  rfl

/-- `σ_i` and `σ_j` commute for `j ≥ i + 2`, `j ≤ ℓ - 2`. -/
@[montpellier "88, 6"]
theorem sigmaPos_comm {i j : Fin (n + 1)} (h : i.val + 2 ≤ j.val) :
    Commute (sigmaPos (R := R) (I := I) n i) (sigmaPos n j) := by
  refine Equiv.ext fun ⟨r, u⟩ => ?_
  rw [Perm.mul_apply, Perm.mul_apply, sigmaPos_apply, sigmaPos_apply, sigmaPos_apply,
    sigmaPos_apply, swap_trans_mul, swap_trans_mul]
  congr 2
  refine (Perm.Disjoint.commute ?_).eq
  refine Perm.disjoint_iff_disjoint_supportFinset.2 ?_
  rw [Perm.supportFinset_swap (by simp [Fin.ext_iff]),
    Perm.supportFinset_swap (by simp [Fin.ext_iff]),
    Finset.disjoint_left]
  intro x
  simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
  omega

/-- `σ_i` and `σ_{ℓ-1}` commute for `i ≤ ℓ - 3`, « le seul cas non trivial ». -/
@[montpellier "88, 6"]
theorem sigmaPos_comm_sigmaDernier {i : Fin (n + 1)} (h : i.val + 1 ≤ n) :
    Commute (sigmaPos (R := R) (I := I) n i) (sigmaDernier E n) := by
  refine Equiv.ext fun ⟨r, u⟩ => ?_
  have h1 : swap i.castSucc i.succ (dernier n) = dernier n := by
    refine swap_apply_of_ne_of_ne ?_ ?_ <;>
      simp only [ne_eq, Fin.ext_iff, dernier, Fin.val_last, Fin.val_castSucc, Fin.val_succ] <;>
      omega
  rw [Perm.mul_apply, Perm.mul_apply, sigmaPos_apply, sigmaDernier_apply, sigmaDernier_apply,
    sigmaPos_apply]
  change _ = (E.φ r (u (swap i.castSucc i.succ (dernier n))) • r, _)
  rw [h1]

/-- `(σ_i σ_{i+1})³ = 1` for `i ≤ ℓ - 3` (the page has `ℓ - 2`). -/
@[montpellier "88, 6"]
theorem sigmaPos_cube {i j : Fin (n + 1)} (h : j.val = i.val + 1) :
    (sigmaPos (R := R) (I := I) n i * sigmaPos n j) ^ 3 = 1 := by
  have h1 : i.succ = j.castSucc := by
    simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]; omega
  have h2 : (swap j.castSucc j.succ * swap i.castSucc j.castSucc) ^ 3 = 1 := by
    have h3 : (swap j.castSucc j.succ * swap i.castSucc j.castSucc).IsThreeCycle := by
      rw [swap_comm i.castSucc]
      refine Perm.isThreeCycle_swap_mul_swap_same ?_ ?_ ?_ <;>
        simp only [ne_eq, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] <;> omega
    rw [← h3.orderOf, pow_orderOf_eq_one]
  have h4 : ∀ (m : ℕ) (r : R) (u : Rep' n I),
      ((sigmaPos n i * sigmaPos n j : Perm (R × Rep' n I)) ^ m) (r, u) =
      (r, ((swap j.castSucc j.succ * swap i.castSucc j.castSucc) ^ m).trans u) := by
    intro m
    induction m with
    | zero => intro r u; rfl
    | succ m ih =>
      intro r u
      rw [pow_succ, Perm.mul_apply, Perm.mul_apply, sigmaPos_apply, sigmaPos_apply, ih,
        swap_trans_mul, swap_trans_mul, h1, pow_succ', mul_assoc]
  refine Equiv.ext fun ⟨r, u⟩ => ?_
  rw [h4, h2]
  rfl

end Relations

/-! ### `B₂`, and `B₃` against `C₃` -/

section Counterexamples

/-- The Weyl group of `B₂`, the dihedral group of order `8`, acting on the plane: `sr 0` and `sr 1`
are the reflections in the simple roots `β = (0, 1)` and `α = (1, -1)`. -/
def b2Rep : DihedralGroup 4 →* Matrix (Fin 2) (Fin 2) ℤ where
  toFun
    | .r i => !![0, 1; -1, 0] ^ i.val
    | .sr i => !![1, 0; 0, -1] * !![0, 1; -1, 0] ^ i.val
  map_one' := by decide
  map_mul' := by decide

theorem b2Rep_injective : Function.Injective b2Rep := by decide

/-- `sr 0` is the reflection in `β = (0, 1)`, `sr 1` the reflection in `α = (1, -1)`. -/
theorem b2Rep_simple (x y : ℤ) :
    (b2Rep (.sr 0)).mulVec ![x, y] = ![x, y] - (2 * y) • ![0, 1] ∧
      (b2Rep (.sr 1)).mulVec ![x, y] = ![x, y] - (x - y) • ![1, -1] := by
  have h0 : b2Rep (.sr 0) = !![1, 0; 0, -1] := by decide
  have h1 : b2Rep (.sr 1) = !![0, 1; 1, 0] := by decide
  rw [h0, h1]
  constructor <;> ext i <;> fin_cases i <;> simp; ring

/-- The quadruple `(W, R, I, φ)` of the root system `B₂`; the torsor of the bases is identified to
`W` by the base `(β, α)`. -/
def b2 : Epinglage (DihedralGroup 4) (DihedralGroup 4) (Fin 2) where
  φ w i := w * .sr i.val * w⁻¹
  equivariant w r i := by rw [smul_eq_mul]; group
  involution := by decide
  libre w r h := mul_eq_right.1 h
  transitif r r' := ⟨r' * r⁻¹, inv_mul_cancel_right _ _⟩

/-- **`B₂`, in `Aut(Φ(Σ))`.** The quadruple of `B₂` has an automorphism which exchanges the two
types. -/
theorem b2_exists_swap : swap 0 1 ∈ (toPerm b2).range := by
  let F : MulAut (DihedralGroup 4) :=
    { toFun := fun | .r i => .r (-i) | .sr i => .sr (1 - i)
      invFun := fun | .r i => .r (-i) | .sr i => .sr (1 - i)
      left_inv := by decide
      right_inv := by decide
      map_mul' := by decide }
  refine ⟨⟨(F, F.toEquiv, swap 0 1), fun w r => map_mul F w r, ?_⟩, rfl⟩
  change ∀ r i, F r * .sr (swap (0 : Fin 2) 1 i).val * (F r)⁻¹ = F (r * .sr i.val * r⁻¹)
  decide

/-- **`B₂`, in `Aut(Σ)`.** No linear map preserving the roots `±(1, 0), ±(0, 1), ±(1, 1), ±(1, -1)`
exchanges the simple roots `α = (1, -1)` and `β = (0, 1)`: it would send the root `α + 2β` to
`2α + β`. With `b2_exists_swap`, `Aut(Σ) → Aut(Φ(Σ))` is not surjective, against page 4. -/
theorem b2_not_exists_swap (f : ℚ × ℚ →ₗ[ℚ] ℚ × ℚ)
    (hf : f (1, 1) ∈ ({(1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (-1, -1), (1, -1), (-1, 1)} :
      Set (ℚ × ℚ))) : ¬(f (1, -1) = (0, 1) ∧ f (0, 1) = (1, -1)) := by
  rintro ⟨h1, h2⟩
  have h3 : f (1, 1) = (2, -1) := by
    rw [show ((1, 1) : ℚ × ℚ) = (1, -1) + (2 : ℚ) • (0, 1) by norm_num, map_add, map_smul, h1, h2]
    norm_num
  rw [h3] at hf
  norm_num at hf

/-- The roots of `B₃` (`k = 1`) are the integral vectors of `ℝ³` of square length `1` and `2`; those
of `C₃` (`k = 4`) are those of square length `2`, and the `±2eᵢ`, which are the integral vectors of
square length `4`. -/
def roots (k : ℤ) : Finset (ℤ × ℤ × ℤ) :=
  ({-2, -1, 0, 1, 2} ×ˢ {-2, -1, 0, 1, 2} ×ˢ {-2, -1, 0, 1, 2} : Finset _).filter fun v =>
    v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 = 2 ∨ v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 = k

theorem card_roots : (roots 1).card = 18 ∧ (roots 4).card = 18 := by decide +kernel

/-- A vector `a` and its double define the same reflection: `B₃` and `C₃`, which differ by the
roots `±eᵢ` and `±2eᵢ`, have the same Weyl group with the same simple reflections, so the same
`(W, R, I, φ)`. -/
theorem reflection_two_smul {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (a v : V) :
    v - (2 * inner ℝ v ((2 : ℝ) • a) / inner ℝ ((2 : ℝ) • a) ((2 : ℝ) • a)) • (2 : ℝ) • a =
      v - (2 * inner ℝ v a / inner ℝ a a) • a := by
  rw [real_inner_smul_right, real_inner_smul_left, real_inner_smul_right, smul_smul]
  congr 2
  by_cases h : (inner ℝ a a : ℝ) = 0
  · rw [h]; simp
  · field_simp

/-- The inclusion of the integral vectors. -/
def emb : ℤ × ℤ × ℤ →+ ℚ × ℚ × ℚ :=
  (Int.castAddHom ℚ).prodMap ((Int.castAddHom ℚ).prodMap (Int.castAddHom ℚ))

theorem emb_injective : Function.Injective emb :=
  Int.cast_injective.prodMap (Int.cast_injective.prodMap Int.cast_injective)

theorem roots_four_aux : ∀ x ∈ roots 4, ∀ y ∈ roots 4, x + y ∈ roots 4 → x - y ∈ roots 4 →
    ∀ z ∈ roots 4, x + z ∈ roots 4 → x - z ∈ roots 4 → y + z ∈ roots 4 → y - z ∉ roots 4 := by
  decide +kernel

/-- **`B₃` and `C₃` are not isomorphic**, against pages 2 and 3: no linear map sends the roots of
`B₃` to roots of `C₃`. For the images `x, y, z` of `e₁, e₂, e₃`, all of `x ± y`, `x ± z`, `y ± z`
would be roots. -/
theorem not_exists_B3_C3 (f : ℚ × ℚ × ℚ →ₗ[ℚ] ℚ × ℚ × ℚ) :
    ¬∀ v ∈ roots 1, ∃ w ∈ roots 4, f (emb v) = emb w := by
  intro h
  obtain ⟨x, hx, hfx⟩ := h (1, 0, 0) (by decide +kernel)
  obtain ⟨y, hy, hfy⟩ := h (0, 1, 0) (by decide +kernel)
  obtain ⟨z, hz, hfz⟩ := h (0, 0, 1) (by decide +kernel)
  have hadd : ∀ {a b c d : ℤ × ℤ × ℤ}, a + b ∈ roots 1 → f (emb a) = emb c → f (emb b) = emb d →
      c + d ∈ roots 4 := by
    intro a b c d hab ha hb
    obtain ⟨w, hw, hfw⟩ := h _ hab
    rw [map_add, map_add, ha, hb, ← map_add] at hfw
    rwa [emb_injective hfw]
  have hsub : ∀ {a b c d : ℤ × ℤ × ℤ}, a - b ∈ roots 1 → f (emb a) = emb c → f (emb b) = emb d →
      c - d ∈ roots 4 := by
    intro a b c d hab ha hb
    obtain ⟨w, hw, hfw⟩ := h _ hab
    rw [map_sub, map_sub, ha, hb, ← map_sub] at hfw
    rwa [emb_injective hfw]
  exact roots_four_aux x hx y hy (hadd (by decide +kernel) hfx hfy)
    (hsub (by decide +kernel) hfx hfy) z hz (hadd (by decide +kernel) hfx hfz)
    (hsub (by decide +kernel) hfx hfz) (hadd (by decide +kernel) hfy hfz)
    (hsub (by decide +kernel) hfy hfz)

end Counterexamples

end Grothendieck.Folder88
