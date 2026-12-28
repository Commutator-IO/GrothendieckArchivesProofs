/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.AlgebraicGeometry.GroupesPart02c
public import Buffalo.AlgebraicGeometry.GroupesPart02i
public import Mathlib.RingTheory.HopfAlgebra.TensorProduct
public import TauCeti.Algebra.HopfAlgebra.FiniteDual.Functoriality
import Grothendieck.Attr

/-!
# Buffalo, algebraic groups, Part 02 (q): Cartier duality

Entries of `docs/buffalo-groupes/index.tex` (video `_lTf_L0yvrU`): 31268, 31728, 31922, 31988
(Cartier duality), 32051 and 32185 (`ℤ/n` and `μ_n`).

For `G = Spec A`, with `A` finitely generated projective over `k`, the dual `H = A^∨` is the
bialgebra `TauCeti.ConvolutionDual k A`: its product is the transpose of `π : A → A ⊗ A`, its
coproduct the transpose of the product of `A`.

## Main results

* `groupLike_iff_pairing`: `u ∈ R ⊗ A` is group-like over `R` iff `s ↦ s(u)` is an algebra map
  `H → R`.
* `dualPointsEquiv`, `dualPointsEquiv_mul`, `dualPointsEquiv_map`: `Spec H` represents the functor
  `R ↦ Hom(G_R, 𝔾_{m,R})`, with its product.
* `cartierPoints`: the same with homomorphisms `G_R → 𝔾_{m,R}`.
* `dualHomEquiv`: `A ↦ A^∨` is fully faithful; it is its own inverse by `A = A^∨^∨`.
* `dualGroupAlgebra`: the dual of `k[M]`, `M` finite, is the algebra of functions on `M`.

## References

* the Buffalo lectures on algebraic groups (1973), video `_lTf_L0yvrU`
-/

@[expose] public section


namespace Buffalo.Groupes.Part02

open TensorProduct WithConv Part01 TauCeti

universe u

section Dual

variable {k : Type u} [CommRing k] {A : Type u} [CommRing A] [Bialgebra k A]
  {R : Type u} [CommRing R] [Algebra k R]

/-- The `R`-linear form `r ⊗ a ↦ r s(a)` on `R ⊗ A` attached to `s ∈ A^∨`. -/
noncomputable def evForm (R : Type u) [CommRing R] [Algebra k R] (s : ConvolutionDual k A) :
    WithConv (R ⊗[k] A →ₗ[R] R) :=
  toConv (Module.Dual.baseChange R s.ofConv)

theorem evForm_tmul (s : ConvolutionDual k A) (r : R) (a : A) :
    (evForm R s).ofConv (r ⊗ₜ a) = s.ofConv a • r := by
  rw [evForm, WithConv.ofConv_toConv, Module.Dual.baseChange_apply_tmul]

theorem evForm_mul (s t : ConvolutionDual k A) : evForm R (s * t) = evForm R s * evForm R t := by
  refine WithConv.ext (TensorProduct.AlgebraTensorModule.ext fun r a ↦ ?_)
  rw [evForm_tmul]
  change LinearMap.mul' k k (TensorProduct.map s.ofConv t.ofConv (Coalgebra.comul (R := k) a)) • r =
    LinearMap.mul' R R (TensorProduct.map (evForm R s).ofConv (evForm R t).ofConv
      (Coalgebra.comul (R := R) (r ⊗ₜ[k] a)))
  rw [TensorProduct.comul_tmul]
  generalize Coalgebra.comul (R := k) a = z
  induction z using TensorProduct.inductionOn with
  | tmul b c =>
    simp only [CommSemiring.comul_apply,
      TensorProduct.AlgebraTensorModule.tensorTensorTensorComm_tmul, TensorProduct.map_tmul,
      evForm_tmul, LinearMap.mul'_apply]
    simp only [smul_mul_smul_comm, one_mul]
  | add x y hx hy => simp only [map_add, add_smul, TensorProduct.tmul_add, hx, hy]

theorem evForm_one : evForm R (1 : ConvolutionDual k A) = 1 := by
  refine WithConv.ext (TensorProduct.AlgebraTensorModule.ext fun r a ↦ ?_)
  rw [evForm_tmul]
  change (algebraMap k k (Coalgebra.counit (R := k) a)) • r =
    algebraMap R R (Coalgebra.counit (R := R) (r ⊗ₜ[k] a))
  simp

variable [Module.Finite k A] [Module.Projective k A]

/-- **The pairing** `u ↦ (s ↦ s(u))`, `R ⊗ A ≃ Hom_k(A^∨, R)`, for `A` finitely generated
projective. -/
noncomputable def pairing (R : Type u) [CommRing R] [Algebra k R] :
    R ⊗[k] A ≃ₗ[k] (ConvolutionDual k A →ₗ[k] R) :=
  (TensorProduct.comm k R A).trans
    ((TensorProduct.congr (Module.evalEquiv k A) (LinearEquiv.refl k R)).trans
      ((dualTensorHomEquiv k (Module.Dual k A) R).trans
        (LinearEquiv.arrowCongr (WithConv.linearEquiv k (Module.Dual k A)).symm
          (LinearEquiv.refl k R))))

theorem pairing_tmul (r : R) (a : A) (s : ConvolutionDual k A) :
    pairing R (r ⊗ₜ[k] a) s = s.ofConv a • r := rfl

theorem pairing_eq (u : R ⊗[k] A) (s : ConvolutionDual k A) :
    pairing R u s = evAt u (evForm R s) := by
  rw [evAt_apply]
  induction u using TensorProduct.inductionOn with
  | tmul r a => rw [pairing_tmul, evForm_tmul]
  | add x y hx hy => rw [map_add, map_add, LinearMap.add_apply, hx, hy]

/-- The forms `s_R`, `s ∈ A^∨`, generate the `R`-linear forms on `R ⊗ A`. -/
theorem mem_span_evForm (S : WithConv (R ⊗[k] A →ₗ[R] R)) :
    S ∈ Submodule.span R (Set.range (evForm (k := k) (A := A) R)) := by
  have h1 : ∀ z : Module.Dual k A ⊗[k] R, toConv ((dualTensorHom k A R z).liftBaseChange R) ∈
      Submodule.span R (Set.range (evForm (k := k) (A := A) R)) := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul φ r =>
      have : toConv ((dualTensorHom k A R (φ ⊗ₜ r)).liftBaseChange R) =
          r • evForm R (toConv φ) := by
        refine WithConv.ext (TensorProduct.AlgebraTensorModule.ext fun x a ↦ ?_)
        change _ = r • (evForm R (toConv φ)).ofConv (x ⊗ₜ a)
        rw [evForm_tmul]
        simp [mul_comm]
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
    | add x y hx hy =>
      have : toConv ((dualTensorHom k A R (x + y)).liftBaseChange R) =
          toConv ((dualTensorHom k A R x).liftBaseChange R) +
            toConv ((dualTensorHom k A R y).liftBaseChange R) := by
        refine WithConv.ext (TensorProduct.AlgebraTensorModule.ext fun r a ↦ ?_)
        change _ = (dualTensorHom k A R x).liftBaseChange R (r ⊗ₜ a) +
          (dualTensorHom k A R y).liftBaseChange R (r ⊗ₜ a)
        simp
      rw [this]
      exact Submodule.add_mem _ hx hy
  obtain ⟨z, hz⟩ := (dualTensorHomEquiv k A R).surjective
    ((S.ofConv.restrictScalars k) ∘ₗ TensorProduct.mk k R A 1)
  have h2 : S = toConv ((dualTensorHom k A R z).liftBaseChange R) := by
    refine WithConv.ext (TensorProduct.AlgebraTensorModule.ext fun r a ↦ ?_)
    change _ = (dualTensorHom k A R z).liftBaseChange R (r ⊗ₜ a)
    rw [LinearMap.liftBaseChange_tmul, show dualTensorHom k A R z = _ from hz]
    change _ = r • S.ofConv (1 ⊗ₜ a)
    rw [← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [h2]
  exact h1 z

/-- `u ∈ R ⊗ A` is group-like over `R` iff `s ↦ s(u)` is multiplicative on `H = A^∨`. -/
theorem groupLike_iff_pairing (u : R ⊗[k] A) : IsGroupLikeElem R u ↔
    pairing R u 1 = 1 ∧ ∀ s t, pairing R u (s * t) = pairing R u s * pairing R u t := by
  constructor
  · intro hu
    refine ⟨by rw [pairing_eq, evForm_one, evAt_one hu], fun s t ↦ ?_⟩
    simp only [pairing_eq, evForm_mul, evAt_mul hu]
  · rintro ⟨h1, h2⟩
    refine grouplike_of_evAt (fun S T ↦ ?_) (by rw [← evForm_one (k := k), ← pairing_eq, h1])
    induction mem_span_evForm (k := k) S using Submodule.span_induction with
    | zero => simp
    | add x y _ _ hx hy => rw [add_mul, map_add, map_add, add_mul, hx, hy]
    | smul r x _ hx => rw [smul_mul_assoc, map_smul, map_smul, hx, smul_mul_assoc]
    | mem x hx =>
      obtain ⟨s, rfl⟩ := hx
      induction mem_span_evForm (k := k) T using Submodule.span_induction with
      | zero => simp
      | add x y _ _ hx hy => rw [mul_add, map_add, map_add, mul_add, hx, hy]
      | smul r x _ hx => rw [mul_smul_comm, map_smul, map_smul, hx, mul_smul_comm]
      | mem x hx =>
        obtain ⟨t, rfl⟩ := hx
        rw [← evForm_mul, ← pairing_eq, ← pairing_eq, ← pairing_eq, h2]

/-- _lTf_L0yvrU-31728 (8:48:48) [prop] **`D(G) = Spec H` with `H = A^∨`**, for `G = Spec A` finite
and locally free: for every `k`-algebra `R`, `D(G)(R)`, the set of group-like elements of
`R ⊗ A`, is `Hom_{k-alg}(H, R)`, by `u ↦ (s ↦ s(u))`. The comultiplication of `H` is the transpose
of the multiplication of `A` (`TauCeti.ConvolutionDual`) and gives the group law:
`dualPointsEquiv_mul`; functoriality in `R` is `dualPointsEquiv_map`. -/
@[buffalo "_lTf_L0yvrU-31728"]
noncomputable def dualPointsEquiv (R : Type u) [CommRing R] [Algebra k R] :
    GroupLike R (R ⊗[k] A) ≃ (ConvolutionDual k A →ₐ[k] R) where
  toFun u := AlgHom.ofLinearMap (pairing R u.val)
    ((groupLike_iff_pairing _).mp u.isGroupLikeElem_val).1
    ((groupLike_iff_pairing _).mp u.isGroupLikeElem_val).2
  invFun f := ⟨(pairing R).symm f.toLinearMap, (groupLike_iff_pairing _).mpr (by
    rw [LinearEquiv.apply_symm_apply]
    exact ⟨map_one f, map_mul f⟩)⟩
  left_inv u := GroupLike.ext ((pairing R).symm_apply_apply _)
  right_inv f := AlgHom.ext fun s ↦ LinearMap.congr_fun ((pairing R).apply_symm_apply _) s

theorem dualPointsEquiv_apply (u : GroupLike R (R ⊗[k] A)) (s : ConvolutionDual k A) :
    dualPointsEquiv R u s = pairing R u.val s := rfl

/-- The pairing with a product: `s(uv) = (π(s))(u, v)`. -/
theorem pairing_mul (u v : R ⊗[k] A) (s : ConvolutionDual k A) :
    pairing R (u * v) s = LinearMap.mul' k R
      (TensorProduct.map (pairing R u) (pairing R v) (Coalgebra.comul (R := k) s)) := by
  induction u using TensorProduct.inductionOn with
  | add x y hx hy =>
    rw [add_mul, map_add, map_add, LinearMap.add_apply, hx, hy, TensorProduct.map_add_left,
      LinearMap.add_apply, map_add]
  | tmul r a =>
    induction v using TensorProduct.inductionOn with
    | add x y hx hy =>
      rw [mul_add, map_add, map_add, LinearMap.add_apply, hx, hy, TensorProduct.map_add_right,
        LinearMap.add_apply, map_add]
    | tmul r' a' =>
      have key : ∀ z : ConvolutionDual k A ⊗[k] ConvolutionDual k A, LinearMap.mul' k R
          (TensorProduct.map (pairing R (r ⊗ₜ[k] a)) (pairing R (r' ⊗ₜ[k] a')) z) =
            ConvolutionDual.dualDistribEquiv k A z (a ⊗ₜ a') • (r * r') := by
        intro z
        induction z using TensorProduct.inductionOn with
        | tmul s t =>
          rw [TensorProduct.map_tmul, LinearMap.mul'_apply, pairing_tmul, pairing_tmul,
            ConvolutionDual.dualDistribEquiv_tmul_apply, smul_mul_smul_comm]
        | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, LinearMap.add_apply, add_smul]
      rw [key, ConvolutionDual.dualDistribEquiv_comul_apply, Algebra.TensorProduct.tmul_mul_tmul,
        pairing_tmul]

/-- _lTf_L0yvrU-31728 (8:48:48) [prop] The group law of `D(G)`, the product of the group-like
elements, is given by the comultiplication of `H`, the transpose of the product of `A`. -/
@[buffalo "_lTf_L0yvrU-31728"]
theorem dualPointsEquiv_mul (u v : GroupLike R (R ⊗[k] A)) :
    toConv (dualPointsEquiv R (u * v)) =
      toConv (dualPointsEquiv R u) * toConv (dualPointsEquiv R v) := by
  refine WithConv.ext (AlgHom.ext fun s ↦ ?_)
  change pairing R (u.val * v.val) s = (toConv (dualPointsEquiv R u) *
    toConv (dualPointsEquiv R v)) s
  rw [AlgHom.convMul_apply, pairing_mul]
  generalize Coalgebra.comul (R := k) s = z
  induction z using TensorProduct.inductionOn with
  | tmul s t => simp [dualPointsEquiv_apply]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The representation of `D(G)` is functorial in `R`. -/
theorem dualPointsEquiv_map {R' : Type u} [CommRing R'] [Algebra k R'] (f : R →ₐ[k] R')
    (u : GroupLike R (R ⊗[k] A)) (u' : GroupLike R' (R' ⊗[k] A))
    (h : u'.val = f.toLinearMap.rTensor A u.val) :
    dualPointsEquiv R' u' = f.comp (dualPointsEquiv R u) := by
  refine AlgHom.ext fun s ↦ ?_
  change pairing R' u'.val s = f (pairing R u.val s)
  rw [h]
  generalize u.val = z
  induction z using TensorProduct.inductionOn with
  | tmul r a => simp [pairing_tmul]
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]

/-- _lTf_L0yvrU-31268 (8:41:08) [thm] **Cartier duality.** For `G = Spec A` finite and locally free,
the functor `D(G)`, `R ↦ Hom(G_R, 𝔾_{m,R})`, is represented by `Spec A^∨`, finite and locally free
(see also `dualPointsEquiv` for monoids). -/
@[buffalo "_lTf_L0yvrU-31268"]
noncomputable def cartierPoints {A : Type u} [CommRing A] [HopfAlgebra k A] [Module.Finite k A]
    [Module.Projective k A] (R : Type u) [CommRing R] [Algebra k R] :
    (MonoidAlgebra R (ULift.{u} (Multiplicative ℤ)) →ₐc[R] R ⊗[k] A) ≃
      (ConvolutionDual k A →ₐ[k] R) :=
  (gmHomEquiv (k := R) (R ⊗[k] A)).trans
    (Equiv.trans
      { toFun u := ⟨u.val, ⟨u.property.1, u.property.2⟩⟩
        invFun u := ⟨u.val, u.isGroupLikeElem_val.counit_eq_one,
          u.isGroupLikeElem_val.comul_eq_tmul_self⟩
        left_inv _ := rfl
        right_inv _ := rfl } (dualPointsEquiv (k := k) (A := A) R))

/-- _lTf_L0yvrU-31268 (8:41:08) [thm] The dual is finite and locally free, and commutative as a
monoid scheme. -/
@[buffalo "_lTf_L0yvrU-31268"]
theorem dual_finite_projective : Module.Finite k (ConvolutionDual k A) ∧
    Module.Projective k (ConvolutionDual k A) ∧ Coalgebra.IsCocomm k (ConvolutionDual k A) :=
  ⟨inferInstance, inferInstance, inferInstance⟩

/-- _lTf_L0yvrU-31268 (8:41:08) [thm] **`G → D(D(G))` is an isomorphism**: the evaluation
`A → A^∨^∨`, `a ↦ (s ↦ s(a))`, is an isomorphism of bialgebras, for `A` finitely generated
projective (Tau Ceti `ConvolutionDual.evalBialgEquiv`). -/
@[buffalo "_lTf_L0yvrU-31268"]
noncomputable def biduality_bialg (k A : Type u) [CommRing k] [CommRing A] [Bialgebra k A]
    [Module.Finite k A] [Module.Projective k A] :
    A ≃ₐc[k] ConvolutionDual k (ConvolutionDual k A) :=
  ConvolutionDual.evalBialgEquiv k A

/-- _lTf_L0yvrU-31988 (8:53:08) [prop] `D(D(G)) = Spec A^∨^∨ = G`: the biduality isomorphism of
locally free modules exchanges multiplication and diagonal, i.e. it is an isomorphism of
bialgebras, given by evaluation. -/
@[buffalo "_lTf_L0yvrU-31988"]
theorem biduality_bialg_apply (a : A) (s : ConvolutionDual k A) :
    (biduality_bialg k A a).ofConv s = s.ofConv a :=
  ConvolutionDual.evalBialgEquiv_apply_apply k A a s

variable {B : Type u} [CommRing B] [Bialgebra k B] [Module.Finite k B] [Module.Projective k B]

/-- Biduality is natural: `f^∨^∨ ∘ ev = ev ∘ f`. -/
theorem biduality_natural (f : A →ₐc[k] B) (a : A) :
    biduality_bialg k B (f a) =
      ConvolutionDual.map k (ConvolutionDual.map k f) (biduality_bialg k A a) :=
  DFunLike.congr_fun (ConvolutionDual.evalBialgEquiv_naturality k A f) a

/-- _lTf_L0yvrU-31922 (8:52:02) [prop] **`A ↦ A^∨` is an involution** of the category of finite
locally free commutative monoid schemes, exchanging multiplication and comultiplication: it is
contravariant (`dual_comp`), fully faithful by the present bijection, and equal to its own inverse
by `biduality_bialg`. -/
@[buffalo "_lTf_L0yvrU-31922"]
noncomputable def dualHomEquiv :
    (A →ₐc[k] B) ≃ (ConvolutionDual k B →ₐc[k] ConvolutionDual k A) where
  toFun f := ConvolutionDual.map k f
  invFun g := ((biduality_bialg k B).symm.toBialgHom.comp (ConvolutionDual.map k g)).comp
    (biduality_bialg k A).toBialgHom
  left_inv f := by
    refine BialgHom.ext fun a ↦ ?_
    change (biduality_bialg k B).symm (ConvolutionDual.map k (ConvolutionDual.map k f)
      (biduality_bialg k A a)) = f a
    rw [← biduality_natural]
    exact (biduality_bialg k B).toEquiv.symm_apply_apply _
  right_inv g := by
    refine BialgHom.ext fun s ↦ WithConv.ext (LinearMap.ext fun a ↦ ?_)
    rw [ConvolutionDual.map_apply_apply]
    change s.ofConv ((ConvolutionDual.evalBialgEquiv k B).symm
      (ConvolutionDual.map k g (biduality_bialg k A a))) = _
    rw [ConvolutionDual.evalBialgEquiv_symm_apply_apply, ConvolutionDual.map_apply_apply,
      biduality_bialg_apply]

/-- _lTf_L0yvrU-31922 (8:52:02) [prop] `A ↦ A^∨` is a contravariant functor. -/
@[buffalo "_lTf_L0yvrU-31922"]
theorem dual_comp {C : Type u} [CommRing C] [Bialgebra k C] [Module.Finite k C]
    [Module.Projective k C] (g : B →ₐc[k] C) (f : A →ₐc[k] B) :
    ConvolutionDual.map k (g.comp f) = (ConvolutionDual.map k f).comp (ConvolutionDual.map k g) ∧
      ConvolutionDual.map k (BialgHom.id k A) = BialgHom.id k _ :=
  ⟨ConvolutionDual.map_comp k g f, ConvolutionDual.map_id k⟩

end Dual

/-! ## `ℤ/n` and `μ_n` -/

section Constant

variable (k : Type u) [CommRing k] (M : Type u) [CommGroup M] [Finite M]

/-- _lTf_L0yvrU-32051 (8:54:11) [ex] **The dual of `D(M) = Spec k[M]`, `M` a finite commutative
group, is the constant group `M`**, in particular the dual of `μ_n = D(ℤ/n)` is `ℤ/n`: the
algebra `k[M]^∨` is the product algebra `k^M` of the functions on `M`, that is `Spec` of it is
`∐_M Spec k`; the coproduct is given by the product of `M` (`dualGroupAlgebra_comul`). -/
@[buffalo "_lTf_L0yvrU-32051"]
noncomputable def dualGroupAlgebra : ConvolutionDual k (MonoidAlgebra k M) ≃ₐ[k] (M → k) :=
  AlgEquiv.ofLinearEquiv
    ((WithConv.linearEquiv k (Module.Dual k (MonoidAlgebra k M))).trans
      ((MonoidAlgebra.coeffLinearEquiv k).symm.dualMap.trans
        ((Finsupp.lsum k (M := k) (N := k) (R := k)).symm.trans
          (LinearEquiv.piCongrRight fun _ ↦ LinearMap.ringLmapEquivSelf k k k))))
    (by
      ext m
      change (algebraMap k k) (Coalgebra.counit (R := k) (MonoidAlgebra.single m (1 : k))) = 1
      simp)
    (fun s t ↦ by
      ext m
      change LinearMap.mul' k k (TensorProduct.map s.ofConv t.ofConv
        (Coalgebra.comul (R := k) (MonoidAlgebra.single m (1 : k)))) =
          s.ofConv (MonoidAlgebra.single m 1) * t.ofConv (MonoidAlgebra.single m 1)
      simp)

omit [CommGroup M] [Finite M] in
theorem dualGroupAlgebra_apply (s : ConvolutionDual k (MonoidAlgebra k M)) (m : M) :
    dualGroupAlgebra k M s m = s.ofConv (MonoidAlgebra.single m 1) := rfl

/-- _lTf_L0yvrU-32051 (8:54:11) [ex] The coproduct of `k^M = k[M]^∨` is `(π f)(m, n) = f(mn)`, its
counit `f ↦ f(1)`: this is the constant group `M`. -/
@[buffalo "_lTf_L0yvrU-32051"]
theorem dualGroupAlgebra_comul (s : ConvolutionDual k (MonoidAlgebra k M)) (m n : M) :
    ConvolutionDual.dualDistribEquiv k (MonoidAlgebra k M) (Coalgebra.comul (R := k) s)
        (MonoidAlgebra.single m 1 ⊗ₜ MonoidAlgebra.single n 1) = dualGroupAlgebra k M s (m * n) ∧
      Coalgebra.counit (R := k) s = dualGroupAlgebra k M s 1 := by
  constructor
  · rw [ConvolutionDual.dualDistribEquiv_comul_apply, dualGroupAlgebra_apply,
      MonoidAlgebra.single_mul_single, mul_one]
  · rw [ConvolutionDual.counit_apply, dualGroupAlgebra_apply, MonoidAlgebra.one_def]

/-- _lTf_L0yvrU-32185 (8:56:25) [ex] **`ℤ/p` and `μ_p` are dual to each other**: the dual of
`μ_p = Spec k[ℤ/p]` is `ℤ/p` by `dualGroupAlgebra`, and the dual of the constant group is
`Spec k[ℤ/p]` by biduality. That `μ_p` is infinitesimal in characteristic `p` is
`Part01.mu_p_trivial`. -/
@[buffalo "_lTf_L0yvrU-32185"]
noncomputable def dual_mu_p (p : ℕ) [Fact p.Prime] :
    (ConvolutionDual k (MonoidAlgebra k (ULift.{u} (Multiplicative (ZMod p)))) ≃ₐ[k]
      (ULift.{u} (Multiplicative (ZMod p)) → k)) ×
    (MonoidAlgebra k (ULift.{u} (Multiplicative (ZMod p))) ≃ₐc[k] ConvolutionDual k
      (ConvolutionDual k (MonoidAlgebra k (ULift.{u} (Multiplicative (ZMod p)))))) :=
  have : Finite (ULift.{u} (Multiplicative (ZMod p))) :=
    Finite.of_equiv (ZMod p) (Multiplicative.ofAdd.trans Equiv.ulift.symm)
  ⟨dualGroupAlgebra k _, biduality_bialg k _⟩

end Constant

end Buffalo.Groupes.Part02
