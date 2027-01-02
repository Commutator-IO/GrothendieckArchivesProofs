/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.AlgebraicGeometry.Folder11Signed
import Grothendieck.Attr

/-!
# Folder 11 (pages 26 to 47): Poincaré algebras with signs, powers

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
* `GAlg.tensor_prod_bijective` (page 37): the same, as the page says it, `f ↦ (p_A f, p_B f)`.
* `GAlg.corr` (page 43): the map `ũ : A → B` of a correspondence `u ∈ A ⊗ B`;
  `GAlg.corr_bijective`: `u ↦ ũ` is a bijection `A ⊗ B → Hom_k(A, B)` for `A` Poincaré;
  `GAlg.corr_tm`: `ũ(x) = (-1)^{|b||x|} κ_A(a x) b` for `u = a ⊗ b`, `d(A)` even;
  `GAlg.κ_corr_transpose`: `κ_A(ᵗũ(y) x) = (-1)^{j(i+1)} κ_B(y ũ(x))` for `u ∈ A^i ⊗ B^j`,
  `d(A)`, `d(B)` even (`𝒫₀`). These signs are not on the pages and carry no tag.
* `GAlg.P0`, `GAlg.P0.theory`, `GAlg.P0.theory_exch` (pages 28 and 30): on `𝒫₀`, the Poincaré
  algebras of even degree, `A ↦ A`, `f ↦ (f_*, f^*)` is a bivariant theory on a category with
  binary products (`A ⊗ B`) and satisfies the exchange conditions `Exch` of `Folder11Signed`:
  the canonical isomorphisms respect the gauges (`GAlg.P0.gauge_of_canonical`), and base change
  along the projections holds.
* `NEFin`, `powCategory`, `comp_page45`, `pow_act_unit`, `pow_act_comp`, `powActFunctor`
  (pages 43 to 47): for a bivariant theory on the powers `X^I`, `I` finite non-empty (the
  category `NEFinᵒᵖ`, products `X^{I ⊔ I'}`, no final object) satisfying `Exch`, the
  `A(I ⊔ I')` form a category with units `Δ_I = δ_*(1)`, acting functorially: `corrCategory`.

The page works in `𝒱°`, the Poincaré algebras with the homomorphisms of graded algebras, and
says that `k` is initial and `A ⊗ B` a coproduct there; `𝒫` is its opposite, where `f_*` comes
along with `f^*`. The product and the final object are proved among all gauged algebras, which is
more. `k` is an algebra in its own universe, so `unitIsTerminal` is stated in `GAlg.{u, u} k`.

## References

* A. Grothendieck, cote 11, pp. 26-47
-/

@[expose] public section

namespace Grothendieck.Folder11.Signed.GAlg

open CategoryTheory Limits
open _root_.Folder11.Correspondences (Bivariant)
open BinaryProducts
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
  rw [TensorProduct.lift.tmul, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, h1,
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

/-- **Page 37** (item C2 of #353): « c'est un produit (dans `C`) quand `A`, `B` sont toutes deux
des alg. de Poincaré »: in the category of gauged bivariant algebras, graded anticommutative and
with the signs, `f ↦ (p_A f, p_B f)` is a bijection from the morphisms `T → A ⊗ B` onto the pairs
of morphisms `T → A`, `T → B`, for every `T`. -/
@[montpellier "11, 37"]
theorem tensor_prod_bijective (hA : A.IsPoincare) (hB : B.IsPoincare) (T : GAlg.{u, v} k) :
    Function.Bijective fun f : T ⟶ A.tensor B => (f ≫ fstHom A B, f ≫ sndHom A B) := by
  refine ⟨fun f g h => BinaryFan.IsLimit.hom_ext (tensorIsLimit hA hB)
    (congrArg Prod.fst h) (congrArg Prod.snd h), fun p => ?_⟩
  obtain ⟨l, h₁, h₂⟩ := BinaryFan.IsLimit.lift' (tensorIsLimit hA hB) p.1 p.2
  exact ⟨l, Prod.ext h₁ h₂⟩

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

/-! ## Correspondences (page 43) -/

section CorrRing

variable {k : Type u} [CommRing k] {A B : GAlg.{u, v} k}

variable (A B) in
/-- The operator `a ⊗ b ↦ (-1)^{s(|a|, |b|)} a ⊗ b` on `A ⊗ B`. -/
noncomputable def bisign (s : ℤ → ℤ → ℤ) : A.tensor B →ₗ[k] A.tensor B :=
  TensorProduct.lift ((DirectSum.toModule k ℤ (B →ₗ[k] A.tensor B) fun i =>
      ((tmulₗ A.gr B.gr).compl₂ (signOp B.gr (s i))) ∘ₗ (A.gr i).subtype) ∘ₗ
    (DirectSum.decomposeLinearEquiv A.gr).toLinearMap) ∘ₗ
  (GradedTensorProduct.of k A.gr B.gr).symm.toLinearMap

theorem bisign_tm (s : ℤ → ℤ → ℤ) {i j : ℤ} {a : A} {b : B} (ha : a ∈ A.gr i)
    (hb : b ∈ B.gr j) : bisign A B s (tm a b) = (s i j).negOnePow • tm a b := by
  have h1 : DirectSum.decomposeLinearEquiv A.gr a = DirectSum.lof k ℤ (fun i => A.gr i) i ⟨a, ha⟩ :=
    DirectSum.decompose_of_mem A.gr ha
  change TensorProduct.lift _ (a ⊗ₜ b) = _
  rw [TensorProduct.lift.tmul, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, h1,
    DirectSum.toModule_lof]
  change tm a (signOp B.gr _ b) = _
  rw [signOp_apply _ hb]
  exact tmul_sign_right _ _ _

theorem bisign_bisign (s : ℤ → ℤ → ℤ) (x : A.tensor B) : bisign A B s (bisign A B s x) = x := by
  refine tensor_induction (p := fun x => bisign A B s (bisign A B s x) = x)
    (by simp only [map_zero]) (fun x y h h' => by rw [map_add, map_add, h, h'])
    (fun i j a ha b hb => ?_) x
  rw [bisign_tm s ha hb, map_sign_smul, bisign_tm s ha hb, sign_smul_smul,
    Int.negOnePow_even _ ⟨_, rfl⟩, one_smul]

variable (A B) in
/-- **Page 43**: the map `x ↦ C(x) = α'_*(C α^*(x))`, `A → B`, of a correspondence `C ∈ A ⊗ B`
(the page's `A(I ⊔ I')`), with `α^*(x) = x ⊗ 1` and `α'_*` the direct image by the second
projection. The page leaves the choice between `C y` and `y C` open; this is its `C y`. -/
@[montpellier "11, 43"]
noncomputable def corr : A.tensor B →ₗ[k] A →ₗ[k] B :=
  ((LinearMap.mul k (A.tensor B)).compl₂ (pull (fstHom A B)).toLinearMap).compr₂
    (push (sndHom A B))

theorem corr_apply (u : A.tensor B) (x : A) :
    corr A B u x = push (sndHom A B) (u * pull (fstHom A B) x) := rfl

/-- `C(x)` on homogeneous elements, in any degrees. -/
theorem corr_tm_gen (a : A) {j l : ℤ} {b : B} {x : A} (hb : b ∈ B.gr j) (hx : x ∈ A.gr l) :
    corr A B (tm a b) x = (A.d * (B.d + j) + j * l).negOnePow • A.κ (a * x) • b := by
  rw [corr_apply, fstHom_pull, tm_mul hb hx, mul_one, map_sign_smul, sndHom_push _ hb,
    sign_smul_smul, add_comm]

/-- **Correspondences on `𝒫₀`** (item C4 of #353): for `d(A)` even,
`ũ(x) = (-1)^{|b||x|} κ_A(a x) b` for `u = a ⊗ b`. -/
theorem corr_tm (hA : Even A.d) (a : A) {j l : ℤ} {b : B} {x : A} (hb : b ∈ B.gr j)
    (hx : x ∈ A.gr l) : corr A B (tm a b) x = (j * l).negOnePow • A.κ (a * x) • b :=
  (corr_tm_gen a hb hx).trans
    (sign_smul_congr (by rw [add_sub_cancel_right]; exact hA.mul_right _) _)

variable (A B) in
/-- The symmetry `A ⊗ B → B ⊗ A`, `a ⊗ b ↦ (-1)^{|a||b|} b ⊗ a` (page 30); on correspondences it
is the transposition. -/
noncomputable def transpose : A.tensor B →ₐ[k] B.tensor A :=
  (GradedTensorProduct.comm A.gr B.gr).toAlgHom

theorem transpose_tm {i j : ℤ} {a : A} {b : B} (ha : a ∈ A.gr i) (hb : b ∈ B.gr j) :
    transpose A B (tm a b) = (j * i).negOnePow • tm b a :=
  GradedTensorProduct.comm_coe_tmul_coe A.gr B.gr (i := i) (j := j) ⟨a, ha⟩ ⟨b, hb⟩

/-- The transposition on `𝒫₀`, for a pure tensor `u = a ⊗ b`, `a`, `b` homogeneous. -/
theorem κ_corr_transpose_tm (hA : Even A.d) (hB : Even B.d) {i j : ℤ} {a : A} {b : B}
    (ha : a ∈ A.gr i) (hb : b ∈ B.gr j) (x : A) (y : B) :
    A.κ (corr B A (transpose A B (tm a b)) y * x) =
      (j * (i + 1)).negOnePow • B.κ (y * corr A B (tm a b) x) := by
  induction x using DirectSum.Decomposition.inductionOn A.gr with
  | zero => simp only [map_zero, mul_zero, smul_zero]
  | @homogeneous l x =>
    induction y using DirectSum.Decomposition.inductionOn B.gr with
    | zero => simp only [map_zero, zero_mul, smul_zero]
    | @homogeneous m y =>
      rw [transpose_tm ha hb, corr_apply, sign_smul_mul, map_sign_smul, ← corr_apply,
        corr_tm_gen b ha y.property, sign_smul_mul, sign_smul_mul, smul_mul_assoc,
        map_sign_smul, map_sign_smul, map_smul, smul_eq_mul, sign_smul_smul,
        corr_tm_gen a hb x.property, mul_sign_smul, mul_smul_comm, map_sign_smul, map_smul,
        smul_eq_mul, B.κ_mul_comm hb y.property, mul_sign_smul, sign_smul_smul, sign_smul_smul,
        mul_comm (A.κ _)]
      by_cases h1 : i + l = A.d
      · by_cases h2 : j + m = B.d
        · obtain rfl : l = A.d - i := by omega
          obtain rfl : m = B.d - j := by omega
          obtain ⟨r, hr⟩ := hA
          obtain ⟨t, ht⟩ := hB
          obtain ⟨w, hw⟩ := Int.even_mul_pred_self j
          exact sign_smul_congr ⟨2 * t * i - 2 * r * j - t * j + w, by
            rw [hr, ht]; linear_combination hw⟩ _
        · rw [B.κ_mul_zero hb y.property h2, zero_mul, smul_zero, smul_zero]
      · rw [A.κ_mul_zero ha x.property h1, mul_zero, smul_zero, smul_zero]
    | add y y' h h' =>
      simp only [map_add, add_mul, smul_add, h, h']
  | add x x' h h' => simp only [map_add, mul_add, smul_add, h, h']

/-- **Correspondences on `𝒫₀`** (item C4 of #353): for `d(A)`, `d(B)` even and
`u ∈ A^i ⊗ B^j`, `κ_A(ᵗũ(y) x) = (-1)^{j(i+1)} κ_B(y ũ(x))`, where `ᵗũ` is the map of the
transpose `ᵗu ∈ B ⊗ A`. -/
theorem κ_corr_transpose (hA : Even A.d) (hB : Even B.d) {i j : ℤ} {u : A.tensor B}
    (hu : u ∈ Submodule.span k {z | ∃ a b, a ∈ A.gr i ∧ b ∈ B.gr j ∧ z = tm a b}) (x : A)
    (y : B) : A.κ (corr B A (transpose A B u) y * x) =
      (j * (i + 1)).negOnePow • B.κ (y * corr A B u x) := by
  induction hu using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨a, b, ha, hb, rfl⟩ := hz
    exact κ_corr_transpose_tm hA hB ha hb x y
  | zero => simp only [map_zero, LinearMap.zero_apply, zero_mul, mul_zero, smul_zero]
  | add z z' _ _ h h' =>
    simp only [map_add, LinearMap.add_apply, add_mul, mul_add, smul_add, h, h']
  | smul c z _ h =>
    rw [map_smul, map_smul, LinearMap.smul_apply, smul_mul_assoc, map_smul, h, map_smul,
      LinearMap.smul_apply, mul_smul_comm, map_smul, smul_comm]

end CorrRing

section CorrField

variable {k : Type u} [Field k] {A B : GAlg.{u, v} k}

/-- **Correspondences on `𝒫₀`** (item C4 of #353): for `A` a Poincaré algebra, `u ↦ ũ` is a
bijection `A ⊗ B → Hom_k(A, B)`. Neither `d(A)` nor `d(B)` need be even here. -/
theorem corr_bijective (hA : A.IsPoincare) : Function.Bijective (corr A B) := by
  have := hA.finite
  let s : ℤ → ℤ → ℤ := fun i j => A.d * (B.d + j) + j * (A.d - i)
  have : A.φ.IsPerfPair := LinearMap.IsPerfPair.of_bijective A.φ hA.bijective
  let F : A.tensor B ≃ₗ[k] (A →ₗ[k] B) := (GradedTensorProduct.of k A.gr B.gr).symm ≪≫ₗ
    TensorProduct.congr (LinearEquiv.ofBijective A.φ.flip
      (LinearMap.IsPerfPair.bijective_right A.φ)) (LinearEquiv.refl k B) ≪≫ₗ
    dualTensorHomEquiv k A B
  have hF : ∀ z, corr A B (bisign A B s z) = F z := by
    intro z
    refine tensor_induction (p := fun z => corr A B (bisign A B s z) = F z)
      (by simp only [map_zero]) (fun x y h h' => by rw [map_add, map_add, h, h', map_add])
      (fun i j a ha b hb => ?_) z
    refine LinearMap.ext fun x => ?_
    induction x using DirectSum.Decomposition.inductionOn A.gr with
    | zero => simp only [map_zero]
    | @homogeneous l x =>
      change _ = dualTensorHomEquiv k A B (A.φ.flip a ⊗ₜ b) x
      rw [dualTensorHomEquiv_tmul, LinearMap.flip_apply, φ_apply, corr_apply, bisign_tm s ha hb,
        sign_smul_mul, map_sign_smul, ← corr_apply, corr_tm_gen a hb x.property, sign_smul_smul]
      by_cases hl : i + l = A.d
      · obtain rfl : l = A.d - i := by omega
        rw [Int.negOnePow_even _ ⟨A.d * (B.d + j) + j * (A.d - i), by ring⟩, one_smul]
      · rw [A.κ_mul_zero ha x.property hl, zero_smul, smul_zero]
    | add x y h h' => rw [map_add, map_add, h, h']
  have h : ⇑(corr A B) = F ∘ bisign A B s := funext fun z => by
    change _ = F (bisign A B s z)
    rw [← hF, bisign_bisign]
  rw [h]
  exact F.bijective.comp (Function.Involutive.bijective (bisign_bisign s))

end CorrField

/-! ## The bivariant theory on `𝒫₀` (pages 28 and 30) -/

section P0

variable {k : Type u} [Field k]

theorem tensorLift_fst {A B : GAlg.{u, v} k} (hA : A.IsPoincare) (hB : B.IsPoincare)
    {T : GAlg.{u, v} k} (f : T ⟶ A) (g : T ⟶ B) : tensorLift hA hB f g ≫ fstHom A B = f :=
  hom_ext_pull hA.bijective.1 (AlgHom.ext fun a => by
    change pull (tensorLift hA hB f g) (tm a 1) = _
    rw [tensorLift_pull, map_one, mul_one])

theorem tensorLift_snd {A B : GAlg.{u, v} k} (hA : A.IsPoincare) (hB : B.IsPoincare)
    {T : GAlg.{u, v} k} (f : T ⟶ A) (g : T ⟶ B) : tensorLift hA hB f g ≫ sndHom A B = g :=
  hom_ext_pull hB.bijective.1 (AlgHom.ext fun b => by
    change pull (tensorLift hA hB f g) (tm 1 b) = _
    rw [tensorLift_pull, map_one, one_mul])

/-- A morphism into a Poincaré algebra is good, `f_*(1) = 1`, as soon as `κ_A f^* = κ_B`. -/
theorem push_one_of_gauge {A B : GAlg.{u, v} k} (hB : B.IsPoincare) (f : A ⟶ B)
    (hf : ∀ y, A.κ (pull f y) = B.κ y) : push f 1 = 1 :=
  eq_of_κ hB.bijective.1 fun y => by rw [κ_push, mul_one, mul_one, hf]

/-- The symmetry `A ⊗ B → B ⊗ A` respects the gauges when `d(A)` is even. -/
theorem κ_pull_swap {A B : GAlg.{u, v} k} (hA : A.IsPoincare) (hB : B.IsPoincare)
    (hev : Even A.d) (y : B.tensor A) :
    (A.tensor B).κ (pull (tensorLift hB hA (sndHom A B) (fstHom A B)) y) = (B.tensor A).κ y := by
  refine tensor_induction (p := fun y =>
      (A.tensor B).κ (pull (tensorLift hB hA (sndHom A B) (fstHom A B)) y) = (B.tensor A).κ y)
    (by simp only [map_zero]) (fun y y' h h' => by rw [map_add, map_add, map_add, h, h'])
    (fun j i b hb a ha => ?_) y
  change (A.tensor B).κ (tm (1 : A) b * tm a (1 : B)) = _
  rw [tm_mul hb ha, map_sign_smul, κ_tm, κ_tm, one_mul, mul_one]
  by_cases hi : i = A.d
  · subst hi
    rw [Int.negOnePow_even _ (hev.mul_left _), one_smul]
    exact mul_comm _ _
  · rw [A.κ_zero hi ha, zero_mul, smul_zero, mul_zero]

/-- The associativity `(A ⊗ B) ⊗ C → A ⊗ (B ⊗ C)` respects the gauges. -/
theorem κ_pull_assoc {A B C : GAlg.{u, v} k} (hA : A.IsPoincare) (hB : B.IsPoincare)
    (hC : C.IsPoincare) (y : A.tensor (B.tensor C)) :
    ((A.tensor B).tensor C).κ (pull (tensorLift hA (tensor_isPoincare hB hC)
      (fstHom (A.tensor B) C ≫ fstHom A B)
      (tensorLift hB hC (fstHom (A.tensor B) C ≫ sndHom A B) (sndHom (A.tensor B) C))) y) =
      (A.tensor (B.tensor C)).κ y := by
  refine tensor_induction (p := fun y => ((A.tensor B).tensor C).κ (pull (tensorLift hA
      (tensor_isPoincare hB hC) (fstHom (A.tensor B) C ≫ fstHom A B)
      (tensorLift hB hC (fstHom (A.tensor B) C ≫ sndHom A B) (sndHom (A.tensor B) C))) y) =
      (A.tensor (B.tensor C)).κ y)
    (by simp only [map_zero]) (fun y y' h h' => by rw [map_add, map_add, map_add, h, h'])
    (fun i j a _ w _ => ?_) y
  refine tensor_induction (p := fun w => ((A.tensor B).tensor C).κ (pull (tensorLift hA
      (tensor_isPoincare hB hC) (fstHom (A.tensor B) C ≫ fstHom A B)
      (tensorLift hB hC (fstHom (A.tensor B) C ≫ sndHom A B) (sndHom (A.tensor B) C)))
      (tm a w)) = (A.tensor (B.tensor C)).κ (tm a w))
    (by simp only [tm_zero_right, map_zero])
    (fun w w' h h' => by rw [tm_add_right, map_add, map_add, map_add, h, h'])
    (fun j' l b hb c _ => ?_) w
  change ((A.tensor B).tensor C).κ
      (tm (tm a (1 : B)) (1 : C) * (tm (tm (1 : A) b) (1 : C) * tm 1 c)) = _
  rw [tm_one_mul, tm_mul_one_left _ (tm_mem SetLike.GradedOne.one_mem hb), tm_one_mul, κ_tm,
    κ_tm, κ_tm, κ_tm, mul_assoc]

/-- `e × P` respects the gauges if `e` does. -/
theorem κ_pull_wr {X Y P : GAlg.{u, v} k} (hY : Y.IsPoincare) (hP : P.IsPoincare) (e : X ⟶ Y)
    (he : ∀ y, X.κ (pull e y) = Y.κ y) (y : Y.tensor P) :
    (X.tensor P).κ (pull (tensorLift hY hP (fstHom X P ≫ e) (sndHom X P)) y) =
      (Y.tensor P).κ y := by
  refine tensor_induction (p := fun y =>
      (X.tensor P).κ (pull (tensorLift hY hP (fstHom X P ≫ e) (sndHom X P)) y) =
        (Y.tensor P).κ y)
    (by simp only [map_zero]) (fun y y' h h' => by rw [map_add, map_add, map_add, h, h'])
    (fun i j a _ b _ => ?_) y
  change (X.tensor P).κ (tm (pull e a) (1 : P) * tm 1 b) = _
  rw [tm_one_mul, κ_tm, κ_tm, he]

variable (k) in
/-- An object of `𝒫₀` (page 30: « on se borne aux `f` de degré pair »): a Poincaré algebra of
even degree `d(A)`; the morphisms are those of gauged algebras, so all of even degree. -/
structure P0 where
  /-- The algebra. -/
  alg : GAlg.{u, v} k
  poincare : alg.IsPoincare
  even : Even alg.d

namespace P0

/-- A morphism of `𝒫₀`: a morphism of gauged algebras. -/
@[ext]
structure Hom (X Y : P0.{u, v} k) where
  /-- The underlying morphism. -/
  hom : X.alg ⟶ Y.alg

instance : Category.{v} (P0.{u, v} k) where
  Hom := Hom
  id X := ⟨𝟙 X.alg⟩
  comp f g := ⟨f.hom ≫ g.hom⟩
  id_comp f := Hom.ext (Category.id_comp f.hom)
  comp_id f := Hom.ext (Category.comp_id f.hom)
  assoc f g h := Hom.ext (Category.assoc f.hom g.hom h.hom)

/-- A morphism of `𝒫₀` as a morphism of gauged algebras. -/
abbrev toG {X Y : P0.{u, v} k} (f : X ⟶ Y) : X.alg ⟶ Y.alg := Hom.hom f

/-- The product `A ⊗ B` in `𝒫₀`. -/
noncomputable def tensor (X Y : P0.{u, v} k) : P0.{u, v} k :=
  ⟨X.alg.tensor Y.alg, tensor_isPoincare X.poincare Y.poincare, X.even.add Y.even⟩

/-- **Page 28**: `𝒫₀` has binary products, `A ⊗ B`. -/
noncomputable instance : BinaryProducts (P0.{u, v} k) where
  prod := tensor
  fst X Y := ⟨fstHom X.alg Y.alg⟩
  snd X Y := ⟨sndHom X.alg Y.alg⟩
  lift {_ X Y} f g := ⟨tensorLift X.poincare Y.poincare (toG f) (toG g)⟩
  lift_fst {_ X Y} f g := Hom.ext (tensorLift_fst X.poincare Y.poincare (toG f) (toG g))
  lift_snd {_ X Y} f g := Hom.ext (tensorLift_snd X.poincare Y.poincare (toG f) (toG g))
  hom_ext {_ X Y} f g h₁ h₂ :=
    Hom.ext (BinaryFan.IsLimit.hom_ext (tensorIsLimit X.poincare Y.poincare) (f := toG f)
      (g := toG g) (congrArg Hom.hom h₁) (congrArg Hom.hom h₂))

variable (k) in
/-- **Page 28** (« on trouve un foncteur contravariant `𝒱 →` algèbres bivariantes graduées »),
restricted to `𝒫₀` as on page 30: `A ↦ A`, `f ↦ (f_*, f^*)` is a bivariant theory; the second
projection formula holds without sign because `f_*` has even degree. -/
@[montpellier "11, 28, 30"]
noncomputable def theory : Bivariant (P0.{u, v} k) where
  obj X := X.alg
  pull f := (pull (toG f)).toRingHom
  push f := (push (toG f)).toAddMonoidHom
  pull_id _ _ := rfl
  pull_comp _ _ _ := rfl
  push_id _ _ := rfl
  push_comp _ _ _ := rfl
  proj_left f y x := Hom.proj (under (toG f)) y x
  proj_right {X Y} f y x := (two_projection_formulas_even X.alg.gr Y.alg.gr X.alg.comm Y.alg.comm
    (pull (toG f)).toRingHom (push (toG f)).toAddMonoidHom (Hom.pull_mem (under (toG f)))
    (Hom.push_mem (under (toG f))) (Y.even.sub X.even)).1
      (fun x y => Hom.proj (under (toG f)) y x) x y

/-- The canonical isomorphisms of `𝒫₀` (symmetries, associativities, and what they generate)
respect the gauges. -/
theorem gauge_of_canonical {X Y : P0.{u, v} k} {e : X ≅ Y} (he : Canonical e) (y : Y.alg) :
    X.alg.κ (pull (toG e.hom) y) = Y.alg.κ y := by
  induction he with
  | refl X => rfl
  | @symm X Y e _ ih =>
    change Y.alg.κ (pull (toG e.inv) y) = _
    rw [← ih (pull (toG e.inv) y)]
    congr 1
    change pull (toG (e.hom ≫ e.inv)) y = y
    rw [e.hom_inv_id]
    rfl
  | trans _ _ ih ih' =>
    rw [← ih', ← ih]
    rfl
  | swap X Y => exact κ_pull_swap X.poincare Y.poincare X.even y
  | assoc X Y Z => exact κ_pull_assoc X.poincare Y.poincare Z.poincare y
  | @wr X Y e P _ ih => exact κ_pull_wr Y.poincare P.poincare (toG e.hom) ih y

/-- **Page 30** (item C3 of #353): the theory `A ↦ A` on `𝒫₀` satisfies the exchange
conditions `Exch`: `(E0)` `e_* = (e⁻¹)^*` for the canonical isomorphisms (for the symmetry, the
page's check that `s` commutes with `(f × g)_*`), and `(E1)` base change along the projections
`X × S → X`, the page's « formules de permutation » `p^*(f_*(x)) = f'_*(q^*(x))`. -/
@[montpellier "11, 30"]
theorem theory_exch : Exch (theory k) where
  iso {X Y} e he x := by
    change push (toG e.hom) x = pull (toG e.inv) x
    have h1 := push_one_of_gauge Y.poincare (toG e.hom) (gauge_of_canonical he)
    have h2 : pull (toG e.hom) (pull (toG e.inv) x) = x := by
      change pull (toG (e.hom ≫ e.inv)) x = x
      rw [e.hom_inv_id]
      rfl
    conv_lhs => rw [← h2]
    rw [push_pull, h1, mul_one]
  base {X Y} f P x := by
    change tm (push (toG f) x) (1 : P.alg) = push (tensorLift Y.poincare P.poincare
      (fstHom X.alg P.alg ≫ toG f) (sndHom X.alg P.alg)) (tm x 1)
    rw [← Category.comp_id (sndHom X.alg P.alg)]
    exact (push_prodMap_tm_even Y.poincare P.poincare (toG f) (𝟙 P.alg) (Y.even.sub X.even) x
      1).symm

end P0

end P0

end Grothendieck.Folder11.Signed.GAlg

/-! ## Powers without a final object (pages 43 to 47) -/

namespace Grothendieck.Folder11.Signed

open CategoryTheory
open _root_.Folder11.Correspondences (Bivariant)
open BinaryProducts

/-- A finite non-empty set, the exponent `I` of a power `X^I` (page 37: « ens. finis non
vides »). -/
structure NEFin where
  /-- The set. -/
  carrier : Type
  [fintype : Fintype carrier]
  [nonempty : Nonempty carrier]

namespace NEFin

/-- The category of finite non-empty sets and all maps. -/
instance : Category NEFin where
  Hom X Y := X.carrier → Y.carrier
  id _ := id
  comp f g := g ∘ f

/-- `I ⊔ I'`, the exponent of `X^I × X^{I'} = X^{I ⊔ I'}`. -/
def sum (X Y : NEFin) : NEFin where
  carrier := X.carrier ⊕ Y.carrier
  fintype := @instFintypeSum _ _ X.fintype Y.fintype
  nonempty := ⟨Sum.inl (@Classical.ofNonempty _ X.nonempty)⟩

/-- **Page 37**: the powers `X^I` form the category `NEFinᵒᵖ`, which has binary products
`X^I × X^{I'} = X^{I ⊔ I'}`, and no final object is needed. -/
instance : BinaryProducts NEFinᵒᵖ where
  prod X Y := Opposite.op (sum X.unop Y.unop)
  fst X Y := Quiver.Hom.op (X := X.unop) (Y := sum X.unop Y.unop) Sum.inl
  snd X Y := Quiver.Hom.op (X := Y.unop) (Y := sum X.unop Y.unop) Sum.inr
  lift {T X Y} f g :=
    Quiver.Hom.op (X := sum X.unop Y.unop) (Y := T.unop) (Sum.elim f.unop g.unop)
  lift_fst _ _ := rfl
  lift_snd _ _ := rfl
  hom_ext _ _ h₁ h₂ := Quiver.Hom.unop_inj (funext fun
    | .inl a => congrFun (congrArg Quiver.Hom.unop h₁) a
    | .inr b => congrFun (congrArg Quiver.Hom.unop h₂) b)

end NEFin

variable (A : Bivariant NEFinᵒᵖ)

/-- **Pages 43 to 47** (item C5 of #353): for a simplicial bivariant algebra `I ↦ A(I)` (a
bivariant theory on the powers `X^I`) satisfying the exchange conditions, the `A(I ⊔ I')` are
the morphisms of a category, composition `v ∘ u` and units `Δ_I = δ_*(1)` (page 47); this is
`corrCategory` for `𝒱 = NEFinᵒᵖ`, which has no final object. -/
@[montpellier "11, 45-47"]
abbrev powCategory (hA : Exch A) : Category (Corr A hA) := corrCategory hA

/-- **Page 45**: `v ∘ u = p_{31*}(p_{21}^*(u) p_{32}^*(v))`, in the page's order, for
commutative `A(I)`; `comp` puts the factors the other way, as page 2 does. -/
@[montpellier "11, 45"]
theorem comp_page45 (hc : ∀ (X : NEFinᵒᵖ) (a b : A.obj X), a * b = b * a) {X Y Z : NEFinᵒᵖ}
    (u : A.obj (X ⊗ Y)) (v : A.obj (Y ⊗ Z)) :
    comp A u v = A.push (fst X Y ▷ Z) (A.pull (fst (X ⊗ Y) Z) u * A.pull (snd X Y ▷ Z) v) := by
  rw [comp, hc]

/-- **Page 47**: `Δ_I = δ_*(1)` acts as the identity, `Δ̃_I(x) = x`. -/
@[montpellier "11, 47"]
theorem pow_act_unit {X : NEFinᵒᵖ} (x : A.obj X) : act A (Δ A X) x = x := act_unit x

/-- **Page 45**: `(v ∘ u)~ = ṽ ∘ ũ`. -/
@[montpellier "11, 45"]
theorem pow_act_comp (hA : Exch A) {X Y Z : NEFinᵒᵖ} (u : A.obj (X ⊗ Y)) (v : A.obj (Y ⊗ Z))
    (x : A.obj X) :
    act A (comp A u v) x = act A v (act A u x) := act_comp hA u v x

/-- **Pages 43 to 47**: the `A(I)` with the maps `ũ` form a functor on this category. -/
@[montpellier "11, 43-47"]
def powActFunctor (hA : Exch A) : Corr A hA ⥤ AddCommGrpCat := actFunctor hA

end Grothendieck.Folder11.Signed
