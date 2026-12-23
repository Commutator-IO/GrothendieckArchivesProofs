/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.AlgebraicGeometry.Folder11Signed
import Grothendieck.Attr

/-!
# Folder 11 (pages 26 to 30): Poincaré algebras with signs

The category `𝒫` of Poincaré algebras (page 26): finite dimensional graded anticommutative
algebras `A` with a linear form `κ_A` zero outside the degree `d(A)` and `(x, y) ↦ κ_A(x y)`
perfect; a morphism `f : A → B` is a homomorphism of graded algebras `f^* : B → A`, and `f_*` is
its adjoint, `κ_A(f^*(b) a) = κ_B(b f_*(a))`. In Lean `𝒫` is the full subcategory of the gauged
algebras `GAlg` on the `IsPoincare` objects: into a Poincaré algebra a morphism of `GAlg` is its
`f^*` (`GAlg.hom_ext_pull`, `GAlg.ofPull`).

## Main results

* `GAlg.tensor_isPoincare` (page 28): `A ⊗ B`, with the Koszul product and `κ_A ⊗ κ_B`, is a
  Poincaré algebra of degree `d(A) + d(B)`.
* `GAlg.tensorIsLimit` (page 28): it is the product of `A` and `B`, with the projections
  `p_A^*(a) = a ⊗ 1`, `p_B^*(b) = 1 ⊗ b`.
* `GAlg.unit_isPoincare`, `GAlg.unitIsTerminal` (page 28): `k` is a Poincaré algebra and is final.
* `GAlg.push_prodMap_tm` (page 28, sign added): `(f × g)_*(a ⊗ b) =
  (-1)^{|f|(d(B) + |b|)} f_*(a) ⊗ g_*(b)`, `|f| = d(A') - d(A)`; `GAlg.push_prodMap_tm_even`: no
  sign when `|f|` is even.

The page works in `𝒱°`, the Poincaré algebras with the homomorphisms of graded algebras, and
says that `k` is initial and `A ⊗ B` a coproduct there; `𝒫` is its opposite, where `f_*` comes
along with `f^*`. The product and the final object are proved among all gauged algebras, which is
more. `k` is an algebra in its own universe, so `unitIsTerminal` is stated in `GAlg.{u, u} k`.

## References

* A. Grothendieck, cote 11, pp. 26-30
-/

@[expose] public section

namespace Grothendieck.Folder11.Signed.GAlg

open CategoryTheory Limits
open BivAlg (Hom)
open scoped TensorProduct DirectSum
open GradedTensorProduct (tmul)

universe u v

/-! ## The Koszul sign of the pairing -/

section Ring

variable {k : Type u} [CommRing k] {A B : GAlg.{u, v} k}

variable (A B) in
/-- The operator `a ⊗ b ↦ (-1)^{|a|(d(B) + |b|)} a ⊗ b` on `A ⊗ B`. -/
noncomputable def koszul : A.tensor B →ₗ[k] A.tensor B :=
  TensorProduct.lift ((DirectSum.toModule k ℤ (B →ₗ[k] A.tensor B) fun i =>
      ((tmulₗ A.gr B.gr).compl₂ (signOp B.gr fun j => i * (B.d + j))) ∘ₗ (A.gr i).subtype) ∘ₗ
    (DirectSum.decomposeLinearEquiv A.gr).toLinearMap) ∘ₗ
  (GradedTensorProduct.of k A.gr B.gr).symm.toLinearMap

theorem koszul_tm {i j : ℤ} {a : A} {b : B} (ha : a ∈ A.gr i) (hb : b ∈ B.gr j) :
    koszul A B (tm a b) = (i * (B.d + j)).negOnePow • tm a b := by
  have h1 : DirectSum.decomposeLinearEquiv A.gr a = DirectSum.lof k ℤ (fun i => A.gr i) i ⟨a, ha⟩ :=
    DirectSum.decompose_of_mem A.gr ha
  change TensorProduct.lift _ (a ⊗ₜ b) = _
  rw [TensorProduct.lift.tmul, LinearMap.comp_apply, LinearEquiv.coe_coe, h1,
    DirectSum.toModule_lof]
  change tm a (signOp B.gr _ b) = _
  rw [signOp_apply _ hb]
  exact tmul_sign_right _ _ _

theorem koszul_koszul (x : A.tensor B) : koszul A B (koszul A B x) = x := by
  refine tensor_induction (p := fun x => koszul A B (koszul A B x) = x) (by simp only [map_zero])
    (fun x y h h' => by rw [map_add, map_add, h, h']) (fun i j a ha b hb => ?_) x
  rw [koszul_tm ha hb, map_sign_smul, koszul_tm ha hb, sign_smul_smul,
    Int.negOnePow_even _ ⟨_, rfl⟩, one_smul]

variable (A B) in
/-- The ordinary tensor product of the pairings of `A` and `B`, on `A ⊗ B`. -/
noncomputable def pairOrd : A.tensor B →ₗ[k] A.tensor B →ₗ[k] k :=
  (GradedTensorProduct.of k A.gr B.gr).symm.toLinearMap.dualMap ∘ₗ
    TensorProduct.dualDistrib k A B ∘ₗ TensorProduct.map A.φ B.φ ∘ₗ
    (GradedTensorProduct.of k A.gr B.gr).symm.toLinearMap

/-- The pairing of `A ⊗ B`, twisted by `koszul`, is the ordinary tensor product of the pairings of
`A` and `B`. -/
theorem κ_mul_koszul (z w : A.tensor B) :
    (A.tensor B).κ (w * koszul A B z) = pairOrd A B z w := by
  refine tensor_induction (p := fun z => ∀ w, (A.tensor B).κ (w * koszul A B z) = pairOrd A B z w)
    (fun w => by simp only [map_zero, mul_zero, LinearMap.zero_apply])
    (fun x y h h' w => by rw [map_add, mul_add, map_add, h, h', map_add, LinearMap.add_apply])
    (fun i j a ha b hb => ?_) z w
  intro w
  refine tensor_induction
    (p := fun w => (A.tensor B).κ (w * koszul A B (tm a b)) = pairOrd A B (tm a b) w)
    (by simp only [map_zero, zero_mul]) (fun x y h h' => by rw [add_mul, map_add, h, h', map_add])
    (fun i' j' a' ha' b' hb' => ?_) w
  change _ = TensorProduct.dualDistrib k A B (TensorProduct.map A.φ B.φ (a ⊗ₜ b)) (a' ⊗ₜ b')
  rw [TensorProduct.map_tmul, TensorProduct.dualDistrib_apply, φ_apply, φ_apply, koszul_tm ha hb,
    mul_sign_smul, tm_mul hb' ha, map_sign_smul, map_sign_smul, κ_tm, sign_smul_smul]
  by_cases hd : j' + j = B.d
  · rw [show i * (B.d + j) + j' * i = (i * j' + i * j) + (i * j' + i * j) by rw [← hd]; ring,
      Int.negOnePow_even _ ⟨_, rfl⟩, one_smul]
  · rw [B.κ_mul_zero hb' hb hd, mul_zero, smul_zero]

end Ring

/-! ## The tensor product of Poincaré algebras (page 28) -/

section Field

variable {k : Type u} [Field k] {A B : GAlg.{u, v} k}

/-- **Page 28**: the tensor product of two Poincaré algebras, with
`(a ⊗ b)(a' ⊗ b') = (-1)^{|b||a'|} a a' ⊗ b b'` and `κ_{A ⊗ B} = κ_A ⊗ κ_B`, is a Poincaré
algebra, of degree `d(A) + d(B)` (`GAlg.tensor`). -/
@[montpellier "11, 28"]
theorem tensor_isPoincare (hA : A.IsPoincare) (hB : B.IsPoincare) : (A.tensor B).IsPoincare := by
  have := hA.finite
  have := hB.finite
  let e := GradedTensorProduct.of k A.gr B.gr
  let Ψ : A ⊗[k] B ≃ₗ[k] Module.Dual k (A ⊗[k] B) :=
    TensorProduct.congr (LinearEquiv.ofBijective A.φ hA.bijective)
      (LinearEquiv.ofBijective B.φ hB.bijective) ≪≫ₗ TensorProduct.dualDistribEquiv k A B
  let F := e.symm ≪≫ₗ Ψ ≪≫ₗ e.symm.dualMap
  have hF : ∀ z, (A.tensor B).φ (koszul A B z) = F z := fun z => LinearMap.ext fun w => by
    rw [φ_apply, κ_mul_koszul]
    change TensorProduct.dualDistrib k A B _ _ = _
    rw [← TensorProduct.toLinearMap_dualDistribEquiv]
    rfl
  have h : ⇑(A.tensor B).φ = F ∘ koszul A B := funext fun z => by
    change _ = F (koszul A B z)
    rw [← hF, koszul_koszul]
  refine ⟨Module.Finite.equiv e, ?_⟩
  rw [h]
  exact F.bijective.comp (Function.Involutive.bijective koszul_koszul)

/-- The morphism `T → A ⊗ B` with inverse image `a ⊗ b ↦ f^*(a) g^*(b)`. -/
noncomputable def tensorLift (hA : A.IsPoincare) (hB : B.IsPoincare) {T : GAlg.{u, v} k}
    (f : T ⟶ A) (g : T ⟶ B) : T ⟶ A.tensor B :=
  ofPull (tensor_isPoincare hA hB) (liftPull (pull f) (pull g) (Hom.pull_mem (under f))
    (Hom.pull_mem (under g))) (liftPull_mem _ _ _ _)

theorem tensorLift_pull (hA : A.IsPoincare) (hB : B.IsPoincare) {T : GAlg.{u, v} k}
    (f : T ⟶ A) (g : T ⟶ B) (a : A) (b : B) :
    pull (tensorLift hA hB f g) (tm a b) = pull f a * pull g b := rfl

/-- **Page 28**: for Poincaré algebras `A` and `B`, `A ⊗ B` with its two projections is the
product of `A` and `B`; it is so among all gauged algebras, hence in `𝒫`. -/
@[montpellier "11, 28"]
noncomputable def tensorIsLimit (hA : A.IsPoincare) (hB : B.IsPoincare) :
    IsLimit (BinaryFan.mk (fstHom A B) (sndHom A B)) :=
  BinaryFan.IsLimit.mk _ (fun f g => tensorLift hA hB f g)
    (fun f g => hom_ext_pull hA.bijective.1 (AlgHom.ext fun a => by
      change pull (tensorLift hA hB f g) (tm a 1) = _
      rw [tensorLift_pull, map_one, mul_one]))
    (fun f g => hom_ext_pull hB.bijective.1 (AlgHom.ext fun b => by
      change pull (tensorLift hA hB f g) (tm 1 b) = _
      rw [tensorLift_pull, map_one, one_mul]))
    (fun f g m h₁ h₂ => hom_ext_pull (tensor_isPoincare hA hB).bijective.1 <|
      tensor_algHom_ext (fun a => by
        rw [tensorLift_pull, map_one, mul_one, ← h₁]; rfl) (fun b => by
        rw [tensorLift_pull, map_one, one_mul, ← h₂]; rfl))

/-! ## The sign of `(f × g)_*` (page 28) -/

variable {A' B' : GAlg.{u, v} k}

/-- `f × g : A ⊗ B → A' ⊗ B'`, for `A'`, `B'` Poincaré. -/
noncomputable def prodMap (hA' : A'.IsPoincare) (hB' : B'.IsPoincare) (f : A ⟶ A') (g : B ⟶ B') :
    A.tensor B ⟶ A'.tensor B' :=
  tensorLift hA' hB' (fstHom A B ≫ f) (sndHom A B ≫ g)

theorem pull_prodMap_tm (hA' : A'.IsPoincare) (hB' : B'.IsPoincare) (f : A ⟶ A') (g : B ⟶ B')
    (a : A') (b : B') : pull (prodMap hA' hB' f g) (tm a b) = tm (pull f a) (pull g b) :=
  tm_one_mul _ _

/-- **The sign of `(f × g)_*`** (page 28; the sign is ours, see below): for `a`, `b` homogeneous,
`(f × g)_*(a ⊗ b) = (-1)^{|f|(d(B) + |b|)} f_*(a) ⊗ g_*(b)`, with `|f| = d(A') - d(A)`.

The page boxes `(f × g)_* = (f_* ⊗ g_*)(id_A ⊗ [(-1)^B]^{deg f})` with an ordinary tensor product
of maps; the bracket is overwritten and its reading is uncertain, so the sign is not tagged. Two
lines above, the page finds that the two sides of the naive formula differ by
`(-1)^{ag + bf + Bf}`; with the ordinary `κ_A ⊗ κ_B` that it then chooses, the factor `(-1)^{ag}`
of the naive formula is gone, and what is left, `(-1)^{f(b + B)}`, is the sign here. -/
theorem push_prodMap_tm (hA' : A'.IsPoincare) (hB' : B'.IsPoincare) (f : A ⟶ A') (g : B ⟶ B')
    {i j : ℤ} {a : A} {b : B} (ha : a ∈ A.gr i) (hb : b ∈ B.gr j) :
    push (prodMap hA' hB' f g) (tm a b) =
      ((A'.d - A.d) * (B.d + j)).negOnePow • tm (push f a) (push g b) := by
  refine eq_of_κ_homogeneous (tensor_isPoincare hA' hB').bijective.1 fun n y hy => ?_
  refine mem_induction (p := fun y => (A'.tensor B').κ (y * push (prodMap hA' hB' f g) (tm a b)) =
      (A'.tensor B').κ (y * _)) (by simp only [zero_mul, map_zero])
    (fun x y h h' => by rw [add_mul, add_mul, map_add, map_add, h, h'])
    (fun i' j' a' b' _ ha' hb' => ?_) hy
  rw [κ_push, pull_prodMap_tm, tm_mul (Hom.pull_mem (under g) hb') ha, map_sign_smul, κ_tm,
    ← κ_push, ← κ_push, mul_sign_smul, tm_mul hb' (Hom.push_mem (under f) ha), map_sign_smul,
    map_sign_smul, κ_tm, sign_smul_smul]
  by_cases hd : j' + (j + (B'.d - B.d)) = B'.d
  · obtain rfl : j' = B.d - j := by omega
    exact sign_smul_congr ⟨-((A'.d - A.d) * B.d), by ring⟩ _
  · rw [B'.κ_mul_zero hb' (Hom.push_mem (under g) hb) hd, mul_zero, smul_zero, smul_zero]

/-- **Page 28**: « Il n'y a aucun signe dès que `f` est pair »: if `d(A') - d(A)` is even,
`(f × g)_*(a ⊗ b) = f_*(a) ⊗ g_*(b)`. -/
@[montpellier "11, 28"]
theorem push_prodMap_tm_even (hA' : A'.IsPoincare) (hB' : B'.IsPoincare) (f : A ⟶ A')
    (g : B ⟶ B') (hf : Even (A'.d - A.d)) (a : A) (b : B) :
    push (prodMap hA' hB' f g) (tm a b) = tm (push f a) (push g b) := by
  induction a using DirectSum.Decomposition.inductionOn A.gr with
  | zero => simp only [tm_zero_left, map_zero]
  | homogeneous a =>
    induction b using DirectSum.Decomposition.inductionOn B.gr with
    | zero => simp only [tm_zero_right, map_zero]
    | homogeneous b =>
      rw [push_prodMap_tm hA' hB' f g a.property b.property, Int.negOnePow_even _ (hf.mul_right _),
        one_smul]
    | add b b' h h' => rw [tm_add_right, map_add, h, h', map_add, tm_add_right]
  | add a a' h h' => rw [tm_add_left, map_add, h, h', map_add, tm_add_left]

/-! ## The final object `k` (page 28) -/

variable (k) in
/-- The grading of `k` concentrated in degree `0`. -/
def unitGr (i : ℤ) : Submodule k k := if i = 0 then ⊤ else ⊥

theorem mem_unitGr_zero (c : k) : c ∈ unitGr k 0 := by simp [unitGr]

theorem eq_zero_of_mem_unitGr {i : ℤ} {c : k} (hi : i ≠ 0) (h : c ∈ unitGr k i) : c = 0 := by
  simpa [unitGr, hi] using h

instance : SetLike.GradedMonoid (unitGr k) where
  one_mem := mem_unitGr_zero 1
  mul_mem {i j a b} ha hb := by
    by_cases hi : i = 0
    · subst hi
      by_cases hj : j = 0
      · subst hj
        exact mem_unitGr_zero _
      · rw [eq_zero_of_mem_unitGr hj hb, mul_zero]
        exact zero_mem _
    · rw [eq_zero_of_mem_unitGr hi ha, zero_mul]
      exact zero_mem _

noncomputable instance : GradedAlgebra (unitGr k) :=
  { toDecomposition := DirectSum.Decomposition.ofLinearMap _
      (DirectSum.lof k ℤ (fun i => unitGr k i) 0 ∘ₗ
        LinearMap.codRestrict _ LinearMap.id mem_unitGr_zero)
      (LinearMap.ext fun c => by simp)
      (DirectSum.linearMap_ext k fun i => LinearMap.ext fun x => by
        obtain ⟨x, hx⟩ := x
        by_cases hi : i = 0
        · subst hi
          simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof, LinearMap.id_apply]
          rfl
        · obtain rfl := eq_zero_of_mem_unitGr hi hx
          simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof, LinearMap.id_apply,
            map_zero]
          exact ((DirectSum.lof k ℤ (fun i => unitGr k i) i).map_zero).symm.trans
            (congrArg _ (Subtype.ext rfl))) }

variable (k) in
/-- **Page 28**: `k` in degree `0`, with `κ = id`. -/
@[montpellier "11, 28"]
noncomputable def unit : GAlg.{u, u} k where
  carrier := k
  gr := unitGr k
  comm {i j a b} ha hb := by
    by_cases hi : i = 0
    · subst hi
      rw [zero_mul, Int.negOnePow_zero, one_smul, mul_comm]
    · rw [eq_zero_of_mem_unitGr hi ha, zero_mul, mul_zero, smul_zero]
  d := 0
  bounded {i a} ha h0 := by
    by_cases hi : i = 0
    · exact ⟨hi.ge, hi.le⟩
    · exact absurd (eq_zero_of_mem_unitGr hi ha) h0
  κ := LinearMap.id
  κ_zero hi ha := eq_zero_of_mem_unitGr hi ha

/-- **Page 28**: `k` is a Poincaré algebra. -/
@[montpellier "11, 28"]
theorem unit_isPoincare : (unit k).IsPoincare where
  finite := inferInstanceAs (Module.Finite k k)
  bijective := by
    have hinj : Function.Injective (unit k).φ := fun x y h =>
      (by simpa using DFunLike.congr_fun h 1 : (unit k).κ x = (unit k).κ y)
    refine ⟨hinj, ?_⟩
    have : Module.Finite k (unit k) := inferInstanceAs (Module.Finite k k)
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (Subspace.dual_finrank_eq).symm).1 hinj

/-- The morphism `T → k`: `f^*` the structure map, `f_* = κ_T`. -/
noncomputable def toUnit (T : GAlg.{u, u} k) : T ⟶ unit k where
  push := T.κ
  pull :=
    { toFun := fun c => algebraMap k T c
      map_one' := map_one (algebraMap k T)
      map_mul' := map_mul (algebraMap k T)
      map_zero' := map_zero (algebraMap k T)
      map_add' := map_add (algebraMap k T)
      commutes' := fun _ => rfl }
  push_mem {i x} hx := by
    change T.κ x ∈ unitGr k (i + (0 - T.d))
    by_cases hi : i = T.d
    · rw [show i + (0 - T.d) = 0 by omega]
      exact mem_unitGr_zero _
    · rw [T.κ_zero hi hx]
      exact zero_mem _
  pull_mem := by
    change ∀ {i : ℤ} {c : k}, c ∈ unitGr k i → algebraMap k T c ∈ T.gr i
    intro i c hc
    by_cases hi : i = 0
    · subst hi
      exact SetLike.algebraMap_mem_graded T.gr c
    · rw [eq_zero_of_mem_unitGr hi hc, map_zero]
      exact zero_mem _
  proj := by
    change ∀ (c : k) (x : T), T.κ (algebraMap k T c * x) = c * T.κ x
    intro c x
    rw [Algebra.algebraMap_eq_smul_one, smul_one_mul, map_smul, smul_eq_mul]
  gauge _ := rfl

noncomputable instance (T : GAlg.{u, u} k) : Unique (T ⟶ unit k) where
  default := toUnit T
  uniq f := hom_ext (LinearMap.ext fun x => GHom.gauge f x) (AlgHom.ext fun c => by
    change pull f (algebraMap k k c) = algebraMap k T c
    exact (pull f).commutes c)

/-- **Page 28**: `k` is final, among all gauged algebras, hence in `𝒫`. -/
@[montpellier "11, 28"]
noncomputable def unitIsTerminal : IsTerminal (unit k) := IsTerminal.ofUnique _

end Field

end Grothendieck.Folder11.Signed.GAlg
