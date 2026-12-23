/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.AlgebraicGeometry.Folder11Poincare
import Grothendieck.Attr

/-!
# Folder 11 (page 50): the tautological relations, derived from the theory on `𝒫₀`

Page 50 lists generators and relations of the tautological subalgebra of `H^*(X)` and
`H^*(X × X)`: `y ∈ H^n(X)` with `y² = 0`; on `X × X`, `y₁ = y ⊗ 1`, `y₂ = 1 ⊗ y` and the diagonal
class `δ`, with `y₁² = y₂² = 0`, `y₁ δ = y₂ δ = y₁ y₂` and `δ² = χ y₁ y₂`, `χ ∈ ℤ` the
Euler–Poincaré characteristic. `Folder11.table_two` proves them in a commutative model whose
axioms (`Folder11.DiagData`) are these very relations: `δ` symmetric, `δ^*(δ) = χ y`,
`y₁ δ = y₁ y₂`, `y² = 0`. Here they are derived instead from the bivariant theory `A ↦ A`,
`f ↦ (f_*, f^*)` on `𝒫₀` (`GAlg.P0.theory`, page 30), graded with the Koszul signs.

`X` is an object of `𝒫₀` (a Poincaré algebra of even degree `n = d(X)`), `pt` the point (`k` in
degree `0`, `GAlg.P0.pt`), `x : pt → X` a point of `X` and `y = x_*(1)` its class
(`GAlg.P0.ptClass`); `δ = Δ_X = δ_{X*}(1)` (`Signed.Δ`), `y₁ = p₁^*(y)`, `y₂ = p₂^*(y)`.

## Main results

* `GAlg.P0.tr_Δ`: `δ` is symmetric, `ᵗδ = δ` (`δᵢⱼ = δⱼᵢ`).
* `GAlg.P0.ptClass_mul_self` (page 50): `y² = 0`, for `n ≠ 0`; `GAlg.P0.ptClass_mul_self_pt`: at
  `n = 0` it fails, for `X = pt`.
* `GAlg.P0.pull_fst_mul_Δ`, `GAlg.P0.pull_snd_mul_Δ` (page 50): `y₁ δ = y₁ y₂ = y₂ δ`;
  `GAlg.P0.pull_fst_sq`, `GAlg.P0.pull_snd_sq`: `y₁² = y₂² = 0`.
* `GAlg.euler`, `GAlg.trace_signOp`: `χ(A) = Σ (-1)^i dim A^i` is the supertrace of the identity;
  `GAlg.P0.κ_pull_diag`: `κ(δ^*(u)) = str(ũ)` for a correspondence `u ∈ X ⊗ X`.
* `GAlg.P0.pull_diag_Δ`: `δ^*(δ) = χ y` (`δᵢᵢ = χ yᵢ`), for `X` connected (`H⁰(X) = k`).
* `GAlg.P0.Δ_mul_Δ` (page 50): `δ² = χ y₁ y₂`, for `X` connected.
* `GAlg.P0.table_two` (page 50): the relations of the table of `X × X` together.

## Differences with the page

The page puts no hypothesis on `X`. Lean asks `n ≠ 0` for `y² = 0` (at `n = 0`, `X = pt` has
`y = 1`), and `H⁰(X) = k` for the relations involving `χ` (two disjoint curves do not satisfy
`δ² = χ y₁ y₂` with `y` the class of a point on one of them); both are implicit on the page, whose
« base » of `H^*(X)` is `1` in degree `0` and `y` in degree `n`. The relations for an arbitrary
pair `i ≠ j` in `X^m` follow by pulling back along the projection `X^m → X × X`, a ring
homomorphism. `δᵢⱼ = δⱼᵢ` and `δᵢᵢ = χ yᵢ` are not written on the page (it writes `δ₃₁` beside
`δ₁₂`, `δ₂₃`, and `δ² = χ y₁ y₂`); they carry no tag.

## Not formalised

The table of `X × X × X`, and the « bases » (spanning families, free only generically).

## References

* A. Grothendieck, cote 11, p. 50
-/

@[expose] public section

namespace Grothendieck.Folder11.Signed.GAlg

open CategoryTheory
open _root_.Folder11.Correspondences (Bivariant)
open BinaryProducts
open BivAlg (Hom)
open scoped TensorProduct

universe u v

section Euler

variable {k : Type u} [Field k]

/-- The Euler–Poincaré characteristic `χ(A) = Σ_i (-1)^i dim A^i` (page 50, « la car. d'EP »). -/
noncomputable def euler (A : GAlg.{u, v} k) : ℤ :=
  ∑ i ∈ Finset.Icc 0 A.d, (i.negOnePow : ℤ) * Module.finrank k (A.gr i)

/-- `χ(A)` is the supertrace of the identity, the trace of `x ↦ (-1)^{|x|} x`. -/
theorem trace_signOp (A : GAlg.{u, v} k) (hA : A.IsPoincare) :
    LinearMap.trace k A (signOp A.gr fun i => i) = (A.euler : k) := by
  have := hA.finite
  have hmaps : ∀ i, Set.MapsTo (signOp A.gr fun i => i) (A.gr i) (A.gr i) := fun i a ha => by
    rw [SetLike.mem_coe, signOp_apply _ ha, Units.smul_def]
    exact zsmul_mem ha _
  have hsub : {i | A.gr i ≠ ⊥} ⊆ Set.Icc (0 : ℤ) A.d := fun i hi => by
    obtain ⟨a, ha, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hi
    exact Set.mem_Icc.2 (A.bounded ha h0)
  have hN : {i | A.gr i ≠ ⊥}.Finite := (Set.finite_Icc 0 A.d).subset hsub
  have hr : ∀ i, (signOp A.gr fun i => i).restrict (hmaps i) =
      ((i.negOnePow : ℤ) : k) • LinearMap.id := fun i => LinearMap.ext fun a => Subtype.ext (by
    change signOp A.gr (fun i => i) (a : A) = ((i.negOnePow : ℤ) : k) • (a : A)
    rw [signOp_apply _ a.property, Units.smul_def, Int.cast_smul_eq_zsmul])
  rw [LinearMap.trace_eq_sum_trace_restrict' (DirectSum.Decomposition.isInternal A.gr) hN hmaps]
  simp_rw [hr, map_smul, LinearMap.trace_id, smul_eq_mul]
  rw [euler, Int.cast_sum]
  simp only [Int.cast_mul, Int.cast_natCast]
  apply Finset.sum_subset
  · exact fun i hi => Finset.mem_Icc.2 (Set.mem_Icc.1 (hsub (hN.mem_toFinset.1 hi)))
  intro i _ hi
  rw [hN.mem_toFinset, Set.mem_ofPred_eq, not_not] at hi
  rw [hi, finrank_bot, Nat.cast_zero, mul_zero]

end Euler

namespace P0

variable {k : Type u} [Field k]

/-! ## The point and its class -/

variable (k) in
/-- The point `pt`: `k` in degree `0` (page 28), an object of `𝒫₀`. -/
noncomputable def pt : P0.{u, u} k := ⟨unit k, unit_isPoincare, ⟨0, (add_zero 0).symm⟩⟩

variable {X : P0.{u, u} k}

/-- The class `y = x_*(1)` of a point `x : pt → X`. -/
noncomputable def ptClass (x : pt k ⟶ X) : (theory k).obj X := (theory k).push x 1

/-- `κ(y) = 1`. -/
theorem κ_ptClass (x : pt k ⟶ X) : X.alg.κ (push (toG x) 1) = 1 := by
  rw [← one_mul (push (toG x) 1), κ_push, map_one, mul_one]
  rfl

/-- `y` has degree `n = d(X)`. -/
theorem ptClass_mem (x : pt k ⟶ X) : push (toG x) 1 ∈ X.alg.gr X.alg.d := by
  have h := Hom.push_mem (under (toG x)) (SetLike.GradedOne.one_mem (A := (pt k).alg.gr))
  have hd : (0 : ℤ) + (X.alg.d - (pt k).alg.d) = X.alg.d := by
    change (0 : ℤ) + (X.alg.d - 0) = X.alg.d
    ring
  rw [hd] at h
  exact h

/-- For `X` connected (`H⁰(X) = k`), `H^n(X) = k y`: `z = κ(z) y`. -/
theorem eq_smul_ptClass (hX : ∀ a ∈ X.alg.gr 0, ∃ c : k, a = algebraMap k X.alg c)
    (x : pt k ⟶ X) {z : X.alg} (hz : z ∈ X.alg.gr X.alg.d) :
    z = X.alg.κ z • push (toG x) (1 : (pt k).alg) := by
  refine eq_of_κ_homogeneous X.poincare.bijective.1 fun i a ha => ?_
  rw [mul_smul_comm, map_smul, smul_eq_mul, κ_push]
  by_cases hi : i = 0
  · subst hi
    obtain ⟨c, rfl⟩ := hX a ha
    rw [AlgHom.commutes, mul_one, Algebra.algebraMap_eq_smul_one c, smul_mul_assoc, one_mul,
      map_smul, smul_eq_mul, mul_comm]
    rfl
  · have h0 : pull (toG x) a = 0 :=
      eq_zero_of_mem_unitGr (k := k) hi (Hom.pull_mem (under (toG x)) ha)
    rw [X.alg.κ_mul_zero ha hz (by omega), h0, zero_mul, map_zero, mul_zero]

/-- **Page 50**: `y² = 0`, for `n = d(X) ≠ 0`. -/
@[montpellier "11, 50"]
theorem ptClass_mul_self (hd : X.alg.d ≠ 0) (x : pt k ⟶ X) : ptClass x * ptClass x = 0 := by
  by_contra h
  have h1 := X.alg.bounded (SetLike.GradedMul.mul_mem (ptClass_mem x) (ptClass_mem x)) h
  have h2 := X.alg.bounded (ptClass_mem x) fun h0 => h (by
    change push (toG x) 1 * push (toG x) 1 = 0
    rw [h0, zero_mul])
  omega

/-- `n ≠ 0` is needed: for `X = pt` (`n = 0`) and `x = id`, `y = 1` and `y² ≠ 0`. -/
theorem ptClass_mul_self_pt : ptClass (𝟙 (pt k)) * ptClass (𝟙 (pt k)) ≠ 0 := by
  change (1 : k) * 1 ≠ 0
  rw [mul_one]
  exact one_ne_zero

/-! ## The diagonal -/

/-- `δᵢⱼ = δⱼᵢ`: the diagonal class is symmetric, `ᵗΔ = Δ`. -/
theorem tr_Δ (X : P0.{u, v} k) : tr (theory k) (Δ (theory k) X) = Δ (theory k) X :=
  tr_unit theory_exch X

theorem fst_comp_diag_pt : fst (pt k) (pt k) ≫ diag (pt k) = 𝟙 _ := by
  refine BinaryProducts.hom_ext _ _ ?_ ?_
  · rw [Category.assoc, lift_fst, Category.comp_id, Category.id_comp]
  · rw [Category.assoc, lift_snd, Category.comp_id, Category.id_comp]
    exact Hom.ext (unitIsTerminal.hom_ext _ _)

/-- `Δ_pt = 1`. -/
theorem push_diag_pt_one : (theory k).push (diag (pt k)) 1 = 1 := by
  have h1 : (theory k).push (fst (pt k) (pt k)) 1 = 1 := by
    change push (fstHom (unit k) (unit k)) 1 = 1
    rw [← map_one (pull (fstHom (unit k) (unit k))), fstHom_pull, fstHom_push]
    exact one_smul k (1 : k)
  calc (theory k).push (diag (pt k)) 1
      = (theory k).push (diag (pt k)) ((theory k).push (fst (pt k) (pt k)) 1) := by rw [h1]
    _ = 1 := by rw [← (theory k).push_comp, fst_comp_diag_pt, (theory k).push_id]

/-- `δ_* y = y₁ y₂`. -/
theorem push_diag_ptClass (x : pt k ⟶ X) :
    (theory k).push (diag X) (ptClass x) = box (theory k) (ptClass x) (ptClass x) := by
  have hd : x ≫ diag X = diag (pt k) ≫ Signed.prodMap x x := by
    refine BinaryProducts.hom_ext _ _ ?_ ?_ <;> simp
  have h := push_prodMap_box theory_exch x x (1 : (theory k).obj (pt k)) 1
  rw [box, map_one, map_one, one_mul] at h
  rw [ptClass, ← (theory k).push_comp, hd, (theory k).push_comp, push_diag_pt_one, h]

/-- **Page 50**: `y₁ δ = y₁ y₂`. -/
@[montpellier "11, 50"]
theorem pull_fst_mul_Δ (x : pt k ⟶ X) :
    (theory k).pull (fst X X) (ptClass x) * Δ (theory k) X =
      box (theory k) (ptClass x) (ptClass x) := by
  rw [Δ, ← (theory k).proj_left, ← (theory k).pull_comp, lift_fst, (theory k).pull_id, mul_one,
    push_diag_ptClass]

/-- `y₁ y₂ = y₂ y₁`: `y` has even degree. -/
theorem box_ptClass_comm (x : pt k ⟶ X) :
    (theory k).pull (snd X X) (ptClass x) * (theory k).pull (fst X X) (ptClass x) =
      box (theory k) (ptClass x) (ptClass x) := by
  change tm (1 : X.alg) (push (toG x) 1) * tm (push (toG x) 1) (1 : X.alg) =
    tm (push (toG x) 1) (1 : X.alg) * tm (1 : X.alg) (push (toG x) 1)
  rw [tm_one_mul, tm_mul (ptClass_mem x) (ptClass_mem x), one_mul, mul_one,
    Int.negOnePow_even _ (X.even.mul_left _), one_smul]

/-- **Page 50**: `y₂ δ = y₁ y₂`. -/
@[montpellier "11, 50"]
theorem pull_snd_mul_Δ (x : pt k ⟶ X) :
    (theory k).pull (snd X X) (ptClass x) * Δ (theory k) X =
      box (theory k) (ptClass x) (ptClass x) := by
  have h := congrArg ((theory k).pull (swapIso X X).hom) (pull_fst_mul_Δ x)
  have h2 : (theory k).pull (swapIso X X).hom (Δ (theory k) X) = Δ (theory k) X := tr_Δ X
  rw [map_mul, h2, ← (theory k).pull_comp, swapIso_hom, lift_fst, box, map_mul,
    ← (theory k).pull_comp, ← (theory k).pull_comp, lift_fst, lift_snd] at h
  rw [h, box_ptClass_comm]

/-- **Page 50**: `y₁² = 0`, for `n ≠ 0`. -/
@[montpellier "11, 50"]
theorem pull_fst_sq (hd : X.alg.d ≠ 0) (x : pt k ⟶ X) :
    (theory k).pull (fst X X) (ptClass x) * (theory k).pull (fst X X) (ptClass x) = 0 := by
  rw [← map_mul, ptClass_mul_self hd, map_zero]

/-- **Page 50**: `y₂² = 0`, for `n ≠ 0`. -/
@[montpellier "11, 50"]
theorem pull_snd_sq (hd : X.alg.d ≠ 0) (x : pt k ⟶ X) :
    (theory k).pull (snd X X) (ptClass x) * (theory k).pull (snd X X) (ptClass x) = 0 := by
  rw [← map_mul, ptClass_mul_self hd, map_zero]

/-! ## The Euler characteristic -/

/-- The map `x ↦ (-1)^{|x|} ũ(x)` of `u = a ⊗ b` is rank one, `x ↦ ± κ(a x) b`. -/
theorem signOp_comp_corr_tm (X : P0.{u, v} k) {i j : ℤ} {a b : X.alg} (ha : a ∈ X.alg.gr i)
    (hb : b ∈ X.alg.gr j) :
    signOp X.alg.gr (fun i => i) ∘ₗ corr X.alg X.alg (tm a b) =
      (X.alg.d * (X.alg.d + j) + j * (X.alg.d - i) + j).negOnePow •
        dualTensorHom k X.alg X.alg (X.alg.φ.flip a ⊗ₜ b) := by
  refine LinearMap.ext fun x => ?_
  induction x using DirectSum.Decomposition.inductionOn X.alg.gr with
  | zero => simp only [map_zero]
  | @homogeneous l x =>
    rw [LinearMap.comp_apply, corr_tm_gen a hb x.property, map_sign_smul, map_smul,
      signOp_apply _ hb, LinearMap.smul_apply, dualTensorHom_apply, LinearMap.flip_apply, φ_apply,
      smul_comm (X.alg.κ _) j.negOnePow b, sign_smul_smul]
    by_cases hl : i + l = X.alg.d
    · obtain rfl : l = X.alg.d - i := by omega
      rfl
    · rw [X.alg.κ_mul_zero ha x.property hl, zero_smul, smul_zero, smul_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- The restriction `δ^* : X ⊗ X → X` to the diagonal, `a ⊗ b ↦ a b`. -/
noncomputable def mulMap (X : P0.{u, v} k) : X.alg.tensor X.alg →ₐ[k] X.alg := pull (toG (diag X))

theorem mulMap_tm (X : P0.{u, v} k) (a b : X.alg) : mulMap X (tm a b) = a * b := rfl

/-- `κ(δ^*(u)) = str(ũ)`: the gauge of the restriction of `u ∈ X ⊗ X` to the diagonal is the
supertrace of the map `ũ` of `u`. -/
theorem κ_pull_diag (X : P0.{u, v} k) (u : (theory k).obj (X ⊗ X)) :
    X.alg.κ ((theory k).pull (diag X) u) =
      LinearMap.trace k X.alg (signOp X.alg.gr (fun i => i) ∘ₗ corr X.alg X.alg u) := by
  have := X.poincare.finite
  suffices h : ∀ u : X.alg.tensor X.alg, X.alg.κ (mulMap X u) =
      LinearMap.trace k X.alg (signOp X.alg.gr (fun i => i) ∘ₗ corr X.alg X.alg u) from h u
  intro u
  refine tensor_induction (p := fun u => X.alg.κ (mulMap X u) =
      LinearMap.trace k X.alg (signOp X.alg.gr (fun i => i) ∘ₗ corr X.alg X.alg u)) ?_
    (fun u u' h h' => ?_) (fun i j a ha b hb => ?_) u
  · rw [map_zero, map_zero, map_zero, LinearMap.comp_zero, map_zero]
  · rw [map_add, map_add, h, h', map_add, LinearMap.comp_add, map_add]
  rw [mulMap_tm, signOp_comp_corr_tm X ha hb, map_sign_smul, LinearMap.trace_eq_contract_apply,
    contractLeft_apply, LinearMap.flip_apply, φ_apply]
  by_cases hij : i + j = X.alg.d
  · rw [show X.alg.d * (X.alg.d + j) + j * (X.alg.d - i) + j =
        X.alg.d * (X.alg.d + j) + j * (j + 1) by rw [show X.alg.d - i = j by omega]; ring,
      Int.negOnePow_even _ ((X.even.mul_right _).add (Int.even_mul_succ_self j)), one_smul]
  · rw [X.alg.κ_mul_zero ha hb hij, smul_zero]

/-- `δ^*(δ)`, the restriction of the diagonal class to the diagonal, has gauge `χ`. -/
theorem κ_pull_diag_Δ (X : P0.{u, v} k) :
    X.alg.κ ((theory k).pull (diag X) (Δ (theory k) X)) = (X.alg.euler : k) := by
  have h : corr X.alg X.alg (Δ (theory k) X) = LinearMap.id :=
    LinearMap.ext fun x => act_unit (A := theory k) x
  rw [κ_pull_diag, h, LinearMap.comp_id, trace_signOp _ X.poincare]

/-- `δᵢᵢ = χ yᵢ`: `δ^*(δ) = χ y`, for `X` connected (`H⁰(X) = k`). -/
theorem pull_diag_Δ (hX : ∀ a ∈ X.alg.gr 0, ∃ c : k, a = algebraMap k X.alg c)
    (x : pt k ⟶ X) :
    (theory k).pull (diag X) (Δ (theory k) X) = X.alg.euler • ptClass x := by
  have hΔ : (theory k).pull (diag X) (Δ (theory k) X) ∈ X.alg.gr X.alg.d := by
    have h := Hom.push_mem (under (toG (diag X))) (SetLike.GradedOne.one_mem (A := X.alg.gr))
    have hd : (0 : ℤ) + ((X ⊗ X).alg.d - X.alg.d) = X.alg.d := by
      change (0 : ℤ) + (X.alg.d + X.alg.d - X.alg.d) = X.alg.d
      ring
    rw [hd] at h
    exact Hom.pull_mem (under (toG (diag X))) h
  have h1 := eq_smul_ptClass hX x hΔ
  rw [κ_pull_diag_Δ] at h1
  exact h1.trans (Int.cast_smul_eq_zsmul k _ _)

/-- **Page 50**: `δ² = χ y₁ y₂`, for `X` connected. -/
@[montpellier "11, 50"]
theorem Δ_mul_Δ (hX : ∀ a ∈ X.alg.gr 0, ∃ c : k, a = algebraMap k X.alg c) (x : pt k ⟶ X) :
    Δ (theory k) X * Δ (theory k) X =
      X.alg.euler • box (theory k) (ptClass x) (ptClass x) := by
  have h := (theory k).proj_left (diag X) (Δ (theory k) X) 1
  rw [mul_one, pull_diag_Δ hX x, map_zsmul, push_diag_ptClass] at h
  exact h.symm

/-- **Page 50, the table of `X × X`**, derived from the theory on `𝒫₀`: for `X` connected of
degree `n ≠ 0`, `y₁² = y₂² = 0`, `y₁ δ = y₂ δ = y₁ y₂` and `δ² = χ y₁ y₂`. -/
@[montpellier "11, 50"]
theorem table_two (hd : X.alg.d ≠ 0) (hX : ∀ a ∈ X.alg.gr 0, ∃ c : k, a = algebraMap k X.alg c)
    (x : pt k ⟶ X) :
    let y₁ := (theory k).pull (fst X X) (ptClass x)
    let y₂ := (theory k).pull (snd X X) (ptClass x)
    let δ := Δ (theory k) X
    y₁ * y₁ = 0 ∧ y₂ * y₂ = 0 ∧ y₁ * δ = y₁ * y₂ ∧ y₂ * δ = y₁ * y₂ ∧
      δ * δ = X.alg.euler • (y₁ * y₂) :=
  ⟨pull_fst_sq hd x, pull_snd_sq hd x, pull_fst_mul_Δ x, pull_snd_mul_Δ x, Δ_mul_Δ hX x⟩

end P0

end Grothendieck.Folder11.Signed.GAlg
