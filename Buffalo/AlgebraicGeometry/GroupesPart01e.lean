/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.AlgebraicGeometry.GroupesPart01b
public import Buffalo.AlgebraicGeometry.GroupesPart01d
import Grothendieck.Attr

/-!
# Buffalo, algebraic groups, Part 01 (e): representability of `W(M)`, full faithfulness of `V`

Entries `_lTf_L0yvrU-2966` to `_lTf_L0yvrU-20270` of `docs/buffalo-groupes/index.tex`, completing
`GroupesPart01b` and `GroupesPart01d`.

## Main results

* `W_corep_iff`: `W(M)` is representable iff `M` is finitely generated projective.
* `V_equiv`: `Hom(M, N) ≃ Hom_𝒪(V(N), V(M))`; `VBil_equiv`: linear maps `R → P ⊗ Q` are the same
  as `𝒪`-bilinear maps `V(P) × V(Q) → V(R)`.
* `coalgebraEquiv`: coalgebra structures on `A` = algebra structures on the functor `V(A)`.
* `isComodule_iff_V`: comodules over `A` = modules over the algebra functor `V(A)`.
* `comoduleEquiv`: for `A` finitely generated projective, comodules = `A^∨`-modules.

## Implementation notes

The universal point used for `V(M)` is the inclusion of `M` in the square-zero extension `k ⊕ M`;
over it the "coefficient of `ε`" argument replaces the degree-one part of the symmetric algebra.

## References

* the Buffalo lectures on algebraic groups (1973), video `_lTf_L0yvrU`
-/

@[expose] public section


namespace Buffalo.Groupes.Part01

open TensorProduct CategoryTheory

universe u

variable (k : Type u) [CommRing k]

/-! ## Representability of `W(M)` -/

section Corep

variable (M : Type u) [AddCommGroup M] [Module k M]

/-- The comparison map `A^I ⊗ M → (A ⊗ M)^I` for `A = k`, read on `k^I ⊗ M → M^I`. -/
noncomputable def prodCmp (I : Type u) : (I → k) ⊗[k] M →ₗ[k] (I → M) :=
  LinearMap.pi fun i ↦ (TensorProduct.lid k M).toLinearMap ∘ₗ
    LinearMap.rTensor M (LinearMap.proj (R := k) (φ := fun _ : I ↦ k) i)

theorem prodCmp_tmul (I : Type u) (a : I → k) (m : M) : prodCmp k M I (a ⊗ₜ m) = fun i ↦ a i • m :=
  rfl

/-- _lTf_L0yvrU-3734 (1:02:14) [prop] If `W(M)` is representable, it commutes with products:
`k^I ⊗ M → M^I` is bijective for every set `I`. -/
@[buffalo "_lTf_L0yvrU-3734"]
theorem prodCmp_bijective_of_corep (h : (WF k M).IsCorepresentable) (I : Type u) :
    Function.Bijective (prodCmp k M I) := by
  obtain ⟨R, ⟨e⟩⟩ := h
  have key : ∀ (φ : R ⟶ CommAlgCat.of k (I → k)) (i : I),
      TensorProduct.lid k M (e.homEquiv (φ ≫ CommAlgCat.ofHom (Pi.evalAlgHom k (fun _ ↦ k) i))) =
        prodCmp k M I (e.homEquiv φ) i := fun φ i ↦ by
    rw [e.homEquiv_comp]; rfl
  constructor
  · intro x y hxy
    obtain ⟨φ, rfl⟩ := (e.homEquiv (Y := CommAlgCat.of k (I → k))).surjective x
    obtain ⟨ψ, rfl⟩ := (e.homEquiv (Y := CommAlgCat.of k (I → k))).surjective y
    congr 1
    apply CommAlgCat.hom_ext
    apply AlgHom.ext
    intro r
    funext i
    have := (key φ i).trans ((congrFun hxy i).trans (key ψ i).symm)
    have := e.homEquiv.injective ((TensorProduct.lid k M).injective this)
    exact DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom this) r
  · intro m
    let φ : ∀ i, R ⟶ CommAlgCat.of k k := fun i ↦
      (e.homEquiv (Y := CommAlgCat.of k k)).symm ((1 : k) ⊗ₜ[k] m i)
    refine ⟨e.homEquiv (CommAlgCat.ofHom (AlgHom.pi fun i ↦ (φ i).hom)), funext fun i ↦ ?_⟩
    rw [← key]
    have : CommAlgCat.ofHom (AlgHom.pi fun i ↦ (φ i).hom) ≫
        CommAlgCat.ofHom (Pi.evalAlgHom k (fun _ ↦ k) i) = φ i := rfl
    rw [this]
    have h3 : e.homEquiv (φ i) = ((1 : k) ⊗ₜ[k] m i : k ⊗[k] M) := e.homEquiv.apply_symm_apply _
    exact (congrArg (TensorProduct.lid k M) h3).trans (by simp)

/-- _lTf_L0yvrU-3734 (1:02:14) [prop] If `W(M)` is representable, `M` is finitely generated. -/
@[buffalo "_lTf_L0yvrU-3734"]
theorem finite_of_corep (h : (WF k M).IsCorepresentable) : Module.Finite k M := by
  refine finite_of_tensor_pi_surjective k M fun m ↦ ?_
  obtain ⟨x, hx⟩ := (prodCmp_bijective_of_corep k M h M).2 m
  refine ⟨TensorProduct.comm k _ _ x, ?_⟩
  rw [← hx]
  clear hx
  induction x using TensorProduct.inductionOn with
  | tmul a m => ext i; simp [prodCmp_tmul]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]

/-- _lTf_L0yvrU-3925 (1:05:25) [prop] The five lemma step: for `0 → R → L → M → 0` exact with
`k^I ⊗ L → L^I` onto and `k^I ⊗ M → M^I` injective, `k^I ⊗ R → R^I` is onto. -/
@[buffalo "_lTf_L0yvrU-3925"]
theorem prodCmp_surjective_of_exact {R L : Type u} [AddCommGroup R] [Module k R] [AddCommGroup L]
    [Module k L] (f : R →ₗ[k] L) (g : L →ₗ[k] M) (hf : Function.Injective f)
    (hg : Function.Surjective g) (hfg : Function.Exact f g) (I : Type u)
    (hL : Function.Surjective (prodCmp k L I)) (hM : Function.Injective (prodCmp k M I)) :
    Function.Surjective (prodCmp k R I) := by
  have nat : ∀ {P Q : Type u} [AddCommGroup P] [Module k P] [AddCommGroup Q] [Module k Q]
      (l : P →ₗ[k] Q) (x : (I → k) ⊗[k] P) (i : I),
      prodCmp k Q I (LinearMap.lTensor _ l x) i = l (prodCmp k P I x i) := by
    intro P Q _ _ _ _ l x i
    induction x using TensorProduct.inductionOn with
    | tmul a m => simp [prodCmp_tmul]
    | add x y hx hy => rw [map_add, map_add, Pi.add_apply, hx, hy, map_add, Pi.add_apply, map_add]
  intro r
  obtain ⟨y, hy⟩ := hL fun i ↦ f (r i)
  have h0 : LinearMap.lTensor (I → k) g y = 0 := by
    apply hM
    rw [map_zero]
    funext i
    rw [nat, hy]
    exact hfg.apply_apply_eq_zero _
  obtain ⟨z, rfl⟩ := (lTensor_exact (I → k) hfg hg y).mp h0
  refine ⟨z, funext fun i ↦ hf ?_⟩
  rw [← nat, hy]

/-- _lTf_L0yvrU-3925 (1:05:25) [prop] If `W(M)` is representable, `M` is finitely presented. -/
@[buffalo "_lTf_L0yvrU-3925"]
theorem finitePresentation_of_corep (h : (WF k M).IsCorepresentable) :
    Module.FinitePresentation k M := by
  have := finite_of_corep k M h
  obtain ⟨n, g, hg⟩ := Module.Finite.exists_fin' k M
  let L : Type u := ULift.{u} (Fin n) → k
  let g' : L →ₗ[k] M := g ∘ₗ (LinearEquiv.funCongrLeft k k Equiv.ulift.symm).toLinearMap
  have hg' : Function.Surjective g' := hg.comp (LinearEquiv.surjective _)
  have hL : Function.Surjective (prodCmp k L (LinearMap.ker g')) :=
    (prodCmp_bijective_of_corep k L ⟨_, ⟨W_corep k L⟩⟩ _).2
  have hR := prodCmp_surjective_of_exact k M (LinearMap.ker g').subtype g'
    (Submodule.injective_subtype _) hg' (LinearMap.exact_subtype_ker_map g') _ hL
    (prodCmp_bijective_of_corep k M h _).1
  have hfin : Module.Finite k (LinearMap.ker g') := by
    refine finite_of_tensor_pi_surjective k _ fun m ↦ ?_
    obtain ⟨x, hx⟩ := hR m
    refine ⟨TensorProduct.comm k _ _ x, ?_⟩
    rw [← hx]
    clear hx
    induction x using TensorProduct.inductionOn with
    | tmul a m => ext i; simp [prodCmp_tmul]
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]
  exact Module.finitePresentation_of_surjective g' hg' (Module.Finite.iff_fg.mp hfin)

/-- _lTf_L0yvrU-3227 (0:53:47) [prop] `W(M)` is representable if and only if `M` is finitely
generated and projective. -/
@[buffalo "_lTf_L0yvrU-3227"]
theorem W_corep_iff : (WF k M).IsCorepresentable ↔ Module.Finite k M ∧ Module.Projective k M := by
  constructor
  · intro h
    have := finitePresentation_of_corep k M h
    have := flat_of_W_corep k M h
    exact ⟨inferInstance, projective_of_flat_fp k M⟩
  · rintro ⟨_, _⟩
    exact ⟨_, ⟨W_corep k M⟩⟩

/-- _lTf_L0yvrU-2966 (0:49:26) [prop] If `p` is a projector of `L`, with image `M`, then `W(M)` is
the kernel of `1 - p : W(L) → W(L)`: for every `A`, `A ⊗ M → A ⊗ L` is injective with image the
kernel of `1 - A ⊗ p`. -/
@[buffalo "_lTf_L0yvrU-2966"]
theorem W_eq_ker {L : Type u} [AddCommGroup L] [Module k L] (p : L →ₗ[k] L) (hp : p ∘ₗ p = p)
    (A : Type u) [CommRing A] [Algebra k A] :
    Function.Injective ((LinearMap.range p).subtype.baseChange A) ∧
      LinearMap.range ((LinearMap.range p).subtype.baseChange A) =
        LinearMap.ker (LinearMap.id - p.baseChange A) := by
  have h1 : p.rangeRestrict ∘ₗ (LinearMap.range p).subtype = LinearMap.id := by
    ext ⟨_, x, rfl⟩
    exact LinearMap.congr_fun hp x
  have h2 : (LinearMap.range p).subtype ∘ₗ p.rangeRestrict = p := rfl
  have h1' := congrArg (LinearMap.baseChange A) h1
  have h2' := congrArg (LinearMap.baseChange A) h2
  rw [LinearMap.baseChange_comp] at h1' h2'
  rw [LinearMap.baseChange_id] at h1'
  refine ⟨Function.LeftInverse.injective (g := p.rangeRestrict.baseChange A)
    fun x ↦ LinearMap.congr_fun h1' x, le_antisymm ?_ fun x hx ↦ ?_⟩
  · rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker, LinearMap.sub_apply, ← h2', LinearMap.comp_apply]
    have := LinearMap.congr_fun h1' x
    rw [LinearMap.comp_apply] at this
    rw [this]
    simp
  · rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero, ← h2'] at hx
    exact ⟨_, hx.symm⟩

end Corep

/-! ## Morphisms between the functors `V` -/

section VHom

variable (M N : Type u) [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]

/-- A morphism of `𝒪`-modules `V(N) → V(M)`: `A`-linear maps `Hom(N, A) → Hom(M, A)`, natural
in `A`. -/
@[ext]
structure VHom where
  /-- the component at `A` -/
  app : ∀ (A : Type u) [CommRing A] [Algebra k A], V k N A →ₗ[A] V k M A
  nat : ∀ (A B : Type u) [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
    (f : A →ₐ[k] B) (u : V k N A), app B (f.toLinearMap ∘ₗ u) = f.toLinearMap ∘ₗ app A u

variable {M N} in
/-- `V` on morphisms. -/
def V_map (g : M →ₗ[k] N) : VHom k M N where
  app A _ _ := LinearMap.lcomp A A g
  nat _ _ _ _ _ _ _ _ := rfl

/-- The square-zero extension `k ⊕ M`. -/
@[ext]
structure Sq where
  /-- the component in `k` -/
  fst : k
  /-- the component in `M` -/
  snd : M

namespace Sq

variable {k M}

section Basic

omit [Module k M]

instance : Zero (Sq k M) := ⟨⟨0, 0⟩⟩
instance : One (Sq k M) := ⟨⟨1, 0⟩⟩
instance : Add (Sq k M) := ⟨fun x y ↦ ⟨x.fst + y.fst, x.snd + y.snd⟩⟩
instance : Neg (Sq k M) := ⟨fun x ↦ ⟨-x.fst, -x.snd⟩⟩

@[simp] theorem zero_fst : (0 : Sq k M).fst = 0 := rfl
@[simp] theorem zero_snd : (0 : Sq k M).snd = 0 := rfl
@[simp] theorem one_fst : (1 : Sq k M).fst = 1 := rfl
@[simp] theorem one_snd : (1 : Sq k M).snd = 0 := rfl
@[simp] theorem add_fst (x y : Sq k M) : (x + y).fst = x.fst + y.fst := rfl
@[simp] theorem add_snd (x y : Sq k M) : (x + y).snd = x.snd + y.snd := rfl
@[simp] theorem neg_fst (x : Sq k M) : (-x).fst = -x.fst := rfl
@[simp] theorem neg_snd (x : Sq k M) : (-x).snd = -x.snd := rfl

end Basic

instance : Mul (Sq k M) := ⟨fun x y ↦ ⟨x.fst * y.fst, x.fst • y.snd + y.fst • x.snd⟩⟩

@[simp] theorem mul_fst (x y : Sq k M) : (x * y).fst = x.fst * y.fst := rfl
@[simp] theorem mul_snd (x y : Sq k M) :
    (x * y).snd = x.fst • y.snd + y.fst • x.snd := rfl

instance : CommRing (Sq k M) where
  add_assoc _ _ _ := by ext <;> simp [add_assoc]
  zero_add _ := by ext <;> simp
  add_zero _ := by ext <;> simp
  nsmul := nsmulRec
  add_comm _ _ := by ext <;> simp [add_comm]
  left_distrib _ _ _ := by
    ext
    · simp [mul_add]
    · simp only [mul_snd, add_fst, add_snd]
      module
  right_distrib _ _ _ := by
    ext
    · simp [add_mul]
    · simp only [mul_snd, add_fst, add_snd]
      module
  zero_mul _ := by ext <;> simp
  mul_zero _ := by ext <;> simp
  mul_assoc _ _ _ := by
    ext
    · simp [mul_assoc]
    · simp only [mul_snd, mul_fst]
      module
  one_mul _ := by ext <;> simp
  mul_one _ := by ext <;> simp
  zsmul := zsmulRec
  neg_add_cancel _ := by ext <;> simp
  mul_comm _ _ := by ext <;> simp [mul_comm, add_comm]

instance : Algebra k (Sq k M) := RingHom.toAlgebra
  { toFun c := ⟨c, 0⟩
    map_one' := rfl
    map_zero' := rfl
    map_mul' _ _ := by ext <;> simp
    map_add' _ _ := by ext <;> simp }

@[simp] theorem algebraMap_fst (c : k) : (algebraMap k (Sq k M) c).fst = c := rfl
@[simp] theorem algebraMap_snd (c : k) : (algebraMap k (Sq k M) c).snd = 0 := rfl
@[simp] theorem smul_fst (c : k) (x : Sq k M) : (c • x).fst = c * x.fst := by
  rw [Algebra.smul_def, mul_fst, algebraMap_fst]
@[simp] theorem smul_snd (c : k) (x : Sq k M) : (c • x).snd = c • x.snd := by
  rw [Algebra.smul_def, mul_snd, algebraMap_fst, algebraMap_snd, smul_zero, add_zero]

end Sq

/-- The universal point `M → k ⊕ M` of `V(M)` used below. -/
def sqInr : M →ₗ[k] Sq k M where
  toFun m := ⟨0, m⟩
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

/-- The projection `k ⊕ M → M`. -/
def sqSnd : Sq k M →ₗ[k] M where
  toFun := Sq.snd
  map_add' _ _ := rfl
  map_smul' _ _ := Sq.smul_snd _ _

theorem sqSnd_inr (m : M) : sqSnd k M (sqInr k M m) = m := rfl

/-- A linear map `u : M → B` with `u(x) u(y) = 0` extends to `k ⊕ M → B`. -/
def sqLift {B : Type u} [CommRing B] [Algebra k B] (u : M →ₗ[k] B)
    (hu : ∀ x y, u x * u y = 0) : Sq k M →ₐ[k] B where
  toFun x := algebraMap k B x.fst + u x.snd
  map_one' := by simp
  map_mul' x y := by
    simp only [Sq.mul_fst, Sq.mul_snd, map_mul, map_add, map_smul, add_mul, mul_add, hu,
      Algebra.smul_def, add_zero]
    ring
  map_zero' := by simp
  map_add' x y := by
    simp only [Sq.add_fst, Sq.add_snd, map_add]
    ring
  commutes' c := by simp

theorem sqLift_apply {B : Type u} [CommRing B] [Algebra k B] (u : M →ₗ[k] B)
    (hu : ∀ x y, u x * u y = 0) (x : Sq k M) :
    sqLift k M u hu x = algebraMap k B x.fst + u (sqSnd k M x) := rfl

theorem sqLift_inr {B : Type u} [CommRing B] [Algebra k B] (u : M →ₗ[k] B)
    (hu : ∀ x y, u x * u y = 0) (m : M) : sqLift k M u hu (sqInr k M m) = u m := by
  rw [sqLift_apply, sqSnd_inr]
  change algebraMap k B 0 + _ = _
  rw [map_zero, zero_add]

variable {k}

/-- `(u ⊠ v)(p ⊗ q) = u(p) v(q)`, for `u ∈ V(P)(A)` and `v ∈ V(Q)(A)`. -/
noncomputable def mulBox {P Q : Type u} [AddCommGroup P] [Module k P] [AddCommGroup Q] [Module k Q]
    {A : Type u} [CommRing A] [Algebra k A] (u : P →ₗ[k] A) (v : Q →ₗ[k] A) : P ⊗[k] Q →ₗ[k] A :=
  LinearMap.mul' k A ∘ₗ TensorProduct.map u v

@[simp]
theorem mulBox_tmul {P Q : Type u} [AddCommGroup P] [Module k P] [AddCommGroup Q] [Module k Q]
    {A : Type u} [CommRing A] [Algebra k A] (u : P →ₗ[k] A) (v : Q →ₗ[k] A) (p : P) (q : Q) :
    mulBox u v (p ⊗ₜ q) = u p * v q := rfl

/-- Points separate: an element of `P ⊗ Q` is determined by its images under all `u ⊠ v`. -/
theorem tensor_ext₂ {P Q : Type u} [AddCommGroup P] [Module k P] [AddCommGroup Q] [Module k Q]
    {x y : P ⊗[k] Q} (h : ∀ (A : Type u) [CommRing A] [Algebra k A] (u : P →ₗ[k] A) (v : Q →ₗ[k] A),
      mulBox u v x = mulBox u v y) : x = y := by
  have h1 := h (Sq k P ⊗[k] Sq k Q)
    (Algebra.TensorProduct.includeLeft.toLinearMap ∘ₗ sqInr k P)
    (Algebra.TensorProduct.includeRight.toLinearMap ∘ₗ sqInr k Q)
  have h2 : TensorProduct.map (sqSnd k P) (sqSnd k Q) ∘ₗ
      mulBox (Algebra.TensorProduct.includeLeft.toLinearMap ∘ₗ sqInr k P)
        (Algebra.TensorProduct.includeRight.toLinearMap ∘ₗ sqInr k Q) = LinearMap.id := by
    ext p q
    simp [sqSnd_inr]
  have h3 := congrArg (TensorProduct.map (sqSnd k P) (sqSnd k Q)) h1
  rwa [← LinearMap.comp_apply, ← LinearMap.comp_apply, h2] at h3

/-- The same with three factors. -/
theorem tensor_ext₃ {P Q R : Type u} [AddCommGroup P] [Module k P] [AddCommGroup Q] [Module k Q]
    [AddCommGroup R] [Module k R] {x y : P ⊗[k] (Q ⊗[k] R)}
    (h : ∀ (A : Type u) [CommRing A] [Algebra k A] (u : P →ₗ[k] A) (v : Q →ₗ[k] A)
      (w : R →ₗ[k] A), mulBox u (mulBox v w) x = mulBox u (mulBox v w) y) : x = y := by
  have h1 := h (Sq k P ⊗[k] (Sq k Q ⊗[k] Sq k R))
    (Algebra.TensorProduct.includeLeft.toLinearMap ∘ₗ sqInr k P)
    ((Algebra.TensorProduct.includeRight.comp
      Algebra.TensorProduct.includeLeft).toLinearMap ∘ₗ sqInr k Q)
    ((Algebra.TensorProduct.includeRight.comp
      Algebra.TensorProduct.includeRight).toLinearMap ∘ₗ sqInr k R)
  have h2 : TensorProduct.map (sqSnd k P) (TensorProduct.map (sqSnd k Q) (sqSnd k R)) ∘ₗ
      mulBox (Algebra.TensorProduct.includeLeft.toLinearMap ∘ₗ sqInr k P)
        (mulBox ((Algebra.TensorProduct.includeRight.comp
          Algebra.TensorProduct.includeLeft).toLinearMap ∘ₗ sqInr k Q)
        ((Algebra.TensorProduct.includeRight.comp
          Algebra.TensorProduct.includeRight).toLinearMap ∘ₗ sqInr k R)) = LinearMap.id := by
    ext p q r
    simp [sqSnd_inr]
  have h3 := congrArg (TensorProduct.map (sqSnd k P) (TensorProduct.map (sqSnd k Q) (sqSnd k R))) h1
  rwa [← LinearMap.comp_apply, ← LinearMap.comp_apply, h2] at h3

section Eps

variable (k) (B : Type u) [CommRing B] [Algebra k B]

/-- The dual numbers `B[ε] = B ⊗ (k ⊕ kε)`. -/
abbrev Eps : Type u := B ⊗[k] Sq k k

/-- `B → B[ε]`. -/
noncomputable def epsInl : B →ₐ[k] Eps k B := Algebra.TensorProduct.includeLeft

/-- The element `ε` of `B[ε]`. -/
noncomputable def eps : Eps k B := 1 ⊗ₜ sqInr k k 1

/-- The coefficient of `ε`. -/
noncomputable def epsSnd : Eps k B →ₗ[k] B :=
  (TensorProduct.rid k B).toLinearMap ∘ₗ (sqSnd k k).lTensor B

theorem sqInr_mul_inr (x y : M) : sqInr k M x * sqInr k M y = 0 := by
  ext <;> simp [sqInr]

theorem sqSnd_one : sqSnd k M 1 = 0 := rfl

variable {k B}

theorem eps_mul_eps : eps k B * eps k B = 0 := by
  rw [eps, Algebra.TensorProduct.tmul_mul_tmul, sqInr_mul_inr, tmul_zero]

theorem epsSnd_inl (b : B) : epsSnd k B (epsInl k B b) = 0 := by
  simp [epsSnd, epsInl, sqSnd_one]

theorem epsSnd_eps_mul (b : B) : epsSnd k B (eps k B * epsInl k B b) = b := by
  simp [epsSnd, epsInl, eps, sqSnd_inr]

theorem epsSnd_inl_mul (b : B) (x : Eps k B) :
    epsSnd k B (epsInl k B b * x) = b * epsSnd k B x := by
  induction x using TensorProduct.inductionOn with
  | tmul a y => simp [epsSnd, epsInl]
  | add x y hx hy => rw [mul_add, map_add, hx, hy, map_add, mul_add]

theorem algebraMap_eps (c : k) : algebraMap k (Eps k B) c = epsInl k B (algebraMap k B c) :=
  ((epsInl k B).commutes c).symm

end Eps

variable {M N}

/-- The linear map `M → N` underlying a morphism `V(N) → V(M)`: its value at the universal point
of the square-zero extension `k ⊕ N`. -/
noncomputable def VHom.toLin (φ : VHom k M N) : M →ₗ[k] N :=
  sqSnd k N ∘ₗ φ.app (Sq k N) (sqInr k N)

/-- _lTf_L0yvrU-4515 (1:15:15) [thm] `V` is full: every morphism of `𝒪`-modules `V(N) → V(M)` is
the composition with a linear map `M → N`. -/
@[buffalo "_lTf_L0yvrU-4515"]
theorem V_full (φ : VHom k M N) : V_map k φ.toLin = φ := by
  ext B _ _ u m
  change u (sqSnd k N (φ.app (Sq k N) (sqInr k N) m)) = φ.app B u m
  let u' : N →ₗ[k] Eps k B := eps k B • ((epsInl k B).toLinearMap ∘ₗ u)
  have hu' : ∀ n, u' n = eps k B * epsInl k B (u n) := fun _ ↦ rfl
  have hu : ∀ x y, u' x * u' y = 0 := fun x y ↦ by
    rw [hu', hu', mul_mul_mul_comm, eps_mul_eps, zero_mul]
  have h1 := φ.nat (Sq k N) (Eps k B) (sqLift k N u' hu) (sqInr k N)
  have h2 : (sqLift k N u' hu).toLinearMap ∘ₗ sqInr k N = u' := by
    ext1 n
    exact sqLift_inr k N _ hu n
  have h3 := φ.nat B (Eps k B) (epsInl k B) u
  rw [h2, map_smul, h3] at h1
  have h4 : eps k B * epsInl k B (φ.app B u m) = sqLift k N u' hu (φ.app (Sq k N) (sqInr k N) m) :=
    LinearMap.congr_fun h1 m
  rw [sqLift_apply, hu', algebraMap_eps] at h4
  have h5 := congrArg (epsSnd k B) h4
  rw [map_add, epsSnd_inl, epsSnd_eps_mul, epsSnd_eps_mul, zero_add] at h5
  exact h5.symm

/-- _lTf_L0yvrU-4515 (1:15:15) [thm] `V` is fully faithful:
`Hom_k(M, N) ≃ Hom_𝒪(V(N), V(M))`. -/
@[buffalo "_lTf_L0yvrU-4515"]
noncomputable def V_equiv : (M →ₗ[k] N) ≃ VHom k M N where
  toFun := V_map k
  invFun := VHom.toLin
  left_inv _ := rfl
  right_inv := V_full

end VHom

/-! ## Bilinear morphisms -/

section VBil

variable (P Q R : Type u) [AddCommGroup P] [Module k P] [AddCommGroup Q] [Module k Q]
  [AddCommGroup R] [Module k R]

/-- An `𝒪`-bilinear morphism `V(P) × V(Q) → V(R)`. -/
@[ext]
structure VBil where
  /-- the component at `A` -/
  app : ∀ (A : Type u) [CommRing A] [Algebra k A], V k P A →ₗ[A] V k Q A →ₗ[A] V k R A
  nat : ∀ (A B : Type u) [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
    (f : A →ₐ[k] B) (u : V k P A) (v : V k Q A),
    app B (f.toLinearMap ∘ₗ u) (f.toLinearMap ∘ₗ v) = f.toLinearMap ∘ₗ app A u v

variable {k P Q R}

theorem comp_mulBox {A B : Type u} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
    (f : A →ₐ[k] B) (u : V k P A) (v : V k Q A) :
    f.toLinearMap ∘ₗ mulBox u v = mulBox (f.toLinearMap ∘ₗ u) (f.toLinearMap ∘ₗ v) := by
  ext p q
  simp

/-- The pairing `V(P) × V(Q) → V(R)`, `(u, v) ↦ (u ⊠ v) ∘ d`, attached to `d : R → P ⊗ Q`. -/
noncomputable def VBil.ofLin (d : R →ₗ[k] P ⊗[k] Q) : VBil k P Q R where
  app A _ _ := LinearMap.mk₂ A (fun u v ↦ mulBox u v ∘ₗ d)
    (fun u u' v ↦ by
      rw [← LinearMap.add_comp]
      congr 1
      ext p q
      simp [add_mul])
    (fun c u v ↦ by
      rw [← LinearMap.smul_comp]
      congr 1
      ext p q
      simp [mul_assoc])
    (fun u v v' ↦ by
      rw [← LinearMap.add_comp]
      congr 1
      ext p q
      simp [mul_add])
    (fun c u v ↦ by
      rw [← LinearMap.smul_comp]
      congr 1
      ext p q
      simp [mul_left_comm])
  nat A B _ _ _ _ f u v := by
    change mulBox _ _ ∘ₗ d = f.toLinearMap ∘ₗ (mulBox u v ∘ₗ d)
    rw [← LinearMap.comp_assoc, comp_mulBox]

theorem VBil.ofLin_app (d : R →ₗ[k] P ⊗[k] Q) (A : Type u) [CommRing A] [Algebra k A] (u : V k P A)
    (v : V k Q A) (r : R) : (VBil.ofLin d).app A u v r = mulBox u v (d r) := rfl

/-- The linear map `R → P ⊗ Q` underlying a bilinear morphism `V(P) × V(Q) → V(R)`: its value at
the universal points of `(k ⊕ P) ⊗ (k ⊕ Q)`. -/
noncomputable def VBil.toLin (φ : VBil k P Q R) : R →ₗ[k] P ⊗[k] Q :=
  TensorProduct.map (sqSnd k P) (sqSnd k Q) ∘ₗ φ.app (Sq k P ⊗[k] Sq k Q)
    (Algebra.TensorProduct.includeLeft.toLinearMap ∘ₗ sqInr k P)
    (Algebra.TensorProduct.includeRight.toLinearMap ∘ₗ sqInr k Q)

theorem VBil.ofLin_toLin (φ : VBil k P Q R) : VBil.ofLin φ.toLin = φ := by
  ext B _ _ u v r
  rw [VBil.ofLin_app]
  let j : B →ₐ[k] Eps k (Eps k B) := (epsInl k _).comp (epsInl k B)
  let e₂ : Eps k (Eps k B) := epsInl k _ (eps k B)
  let u' : P →ₗ[k] Eps k (Eps k B) := eps k (Eps k B) • (j.toLinearMap ∘ₗ u)
  let v' : Q →ₗ[k] Eps k (Eps k B) := e₂ • (j.toLinearMap ∘ₗ v)
  have hu' : ∀ p, u' p = eps k (Eps k B) * epsInl k _ (epsInl k B (u p)) := fun _ ↦ rfl
  have hv' : ∀ q, v' q = epsInl k _ (eps k B * epsInl k B (v q)) := fun q ↦
    (map_mul (epsInl k (Eps k B)) _ _).symm
  have hu : ∀ x y, u' x * u' y = 0 := fun x y ↦ by
    rw [hu', hu', mul_mul_mul_comm, eps_mul_eps, zero_mul]
  have hv : ∀ x y, v' x * v' y = 0 := fun x y ↦ by
    rw [hv', hv', ← map_mul, mul_mul_mul_comm, eps_mul_eps, zero_mul, map_zero]
  let F : Sq k P ⊗[k] Sq k Q →ₐ[k] Eps k (Eps k B) :=
    Algebra.TensorProduct.lift (sqLift k P u' hu) (sqLift k Q v' hv) fun _ _ ↦ Commute.all _ _
  have hF : ∀ w, epsSnd k B (epsSnd k _ (F w)) =
      mulBox u v (TensorProduct.map (sqSnd k P) (sqSnd k Q) w) := by
    intro w
    induction w using TensorProduct.inductionOn with
    | tmul x y =>
      simp only [F, Algebra.TensorProduct.lift_tmul, sqLift_apply, hu', hv',
        TensorProduct.map_tmul, mulBox_tmul]
      rw [algebraMap_eps, algebraMap_eps, algebraMap_eps, algebraMap_eps, ← map_add, add_mul,
        mul_assoc, ← map_mul, ← map_mul, map_add, epsSnd_inl, zero_add, epsSnd_eps_mul,
        epsSnd_inl_mul, map_add, epsSnd_inl, zero_add, epsSnd_eps_mul]
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy, map_add, map_add]
  have h1 := φ.nat _ _ F (Algebra.TensorProduct.includeLeft.toLinearMap ∘ₗ sqInr k P)
    (Algebra.TensorProduct.includeRight.toLinearMap ∘ₗ sqInr k Q)
  have h2 : F.toLinearMap ∘ₗ (Algebra.TensorProduct.includeLeft.toLinearMap ∘ₗ sqInr k P) = u' := by
    ext1 p
    simp [F, sqLift_inr]
  have h3 : F.toLinearMap ∘ₗ (Algebra.TensorProduct.includeRight.toLinearMap ∘ₗ sqInr k Q) =
      v' := by
    ext1 q
    simp [F, sqLift_inr]
  rw [h2, h3] at h1
  have h4 := φ.nat _ _ j u v
  have h5 : φ.app _ u' v' = eps k (Eps k B) • e₂ • (j.toLinearMap ∘ₗ φ.app B u v) := by
    rw [map_smul]
    change e₂ • φ.app _ (eps k (Eps k B) • (j.toLinearMap ∘ₗ u)) _ = _
    rw [LinearMap.map_smul₂, h4, smul_comm]
  rw [h5] at h1
  have h6 : eps k (Eps k B) * (epsInl k _ (eps k B) * epsInl k _ (epsInl k B (φ.app B u v r))) =
    F _ := LinearMap.congr_fun h1 r
  rw [← map_mul] at h6
  have h7 := congrArg (fun z ↦ epsSnd k B (epsSnd k _ z)) h6
  rw [hF, epsSnd_eps_mul, epsSnd_eps_mul] at h7
  exact h7.symm

/-- _lTf_L0yvrU-19270 (5:21:10) [prop] The linear maps `R → P ⊗ Q` correspond bijectively to the
`𝒪`-bilinear morphisms `V(P) × V(Q) → V(R)`. -/
@[buffalo "_lTf_L0yvrU-19270"]
noncomputable def VBil_equiv : (R →ₗ[k] P ⊗[k] Q) ≃ VBil k P Q R where
  toFun := VBil.ofLin
  invFun := VBil.toLin
  left_inv d := by
    ext r
    refine tensor_ext₂ fun A _ _ u v ↦ ?_
    have := congrArg (fun φ ↦ φ.app A u v r) (VBil.ofLin_toLin (VBil.ofLin d))
    exact this
  right_inv := VBil.ofLin_toLin

end VBil

/-! ## Coalgebras, comodules and the functor `V(A)` -/

section Laws

variable {k} {A M : Type u} [AddCommGroup A] [Module k A] [AddCommGroup M] [Module k M]

theorem mulBox_comp_left {P P' Q : Type u} [AddCommGroup P] [Module k P] [AddCommGroup P']
    [Module k P'] [AddCommGroup Q] [Module k Q] {R : Type u} [CommRing R] [Algebra k R]
    (f : P' →ₗ[k] P) (u : V k P R) (v : V k Q R) :
    mulBox (u ∘ₗ f) v = mulBox u v ∘ₗ f.rTensor Q := by
  ext p q
  simp

theorem mulBox_comp_right {P Q Q' : Type u} [AddCommGroup P] [Module k P] [AddCommGroup Q]
    [Module k Q] [AddCommGroup Q'] [Module k Q'] {R : Type u} [CommRing R] [Algebra k R]
    (f : Q' →ₗ[k] Q) (u : V k P R) (v : V k Q R) :
    mulBox u (v ∘ₗ f) = mulBox u v ∘ₗ f.lTensor P := by
  ext p q
  simp

theorem mulBox_assoc {P Q S : Type u} [AddCommGroup P] [Module k P] [AddCommGroup Q] [Module k Q]
    [AddCommGroup S] [Module k S] {R : Type u} [CommRing R] [Algebra k R]
    (u : V k P R) (v : V k Q R) (w : V k S R) :
    mulBox u (mulBox v w) ∘ₗ (TensorProduct.assoc k P Q S).toLinearMap =
      mulBox (mulBox u v) w := by
  ext p q r
  simp [mul_assoc]

/-- _lTf_L0yvrU-19661 (5:27:41) [prop] The associativity axiom. Let `π : A → A ⊗ A` and
`δ : M → M ⊗ A`, with the corresponding pairings `V(A) × V(A) → V(A)` and
`V(M) × V(A) → V(M)`. Then `(id ⊗ π) δ = (δ ⊗ id) δ` iff `(m · a) · b = m · (a b)` for all points
`m` of `V(M)` and `a`, `b` of `V(A)`. -/
@[buffalo "_lTf_L0yvrU-19661"]
theorem coassoc_iff (π : A →ₗ[k] A ⊗[k] A) (δ : M →ₗ[k] M ⊗[k] A) :
    π.lTensor M ∘ₗ δ = (TensorProduct.assoc k M A A).toLinearMap ∘ₗ δ.rTensor A ∘ₗ δ ↔
      ∀ (R : Type u) [CommRing R] [Algebra k R] (m : V k M R) (a b : V k A R),
        (VBil.ofLin δ).app R ((VBil.ofLin δ).app R m a) b =
          (VBil.ofLin δ).app R m ((VBil.ofLin π).app R a b) := by
  have h1 : ∀ (R : Type u) [CommRing R] [Algebra k R] (m : V k M R) (a b : V k A R),
      (VBil.ofLin δ).app R ((VBil.ofLin δ).app R m a) b =
        mulBox m (mulBox a b) ∘ₗ ((TensorProduct.assoc k M A A).toLinearMap ∘ₗ
          δ.rTensor A ∘ₗ δ) := fun R _ _ m a b ↦ by
    change mulBox (mulBox m a ∘ₗ δ) b ∘ₗ δ = _
    rw [mulBox_comp_left, ← mulBox_assoc]
    rfl
  have h2 : ∀ (R : Type u) [CommRing R] [Algebra k R] (m : V k M R) (a b : V k A R),
      (VBil.ofLin δ).app R m ((VBil.ofLin π).app R a b) =
        mulBox m (mulBox a b) ∘ₗ (π.lTensor M ∘ₗ δ) := fun R _ _ m a b ↦ by
    change mulBox m (mulBox a b ∘ₗ π) ∘ₗ δ = _
    rw [mulBox_comp_right]
    rfl
  refine ⟨fun h R _ _ m a b ↦ by rw [h1, h2, h], fun h ↦ ?_⟩
  ext1 x
  refine tensor_ext₃ fun R _ _ m a b ↦ ?_
  have := LinearMap.congr_fun (h R m a b) x
  rw [h1, h2] at this
  exact this.symm

/-- _lTf_L0yvrU-19661 (5:27:41) [prop] The unit axiom: `(id ⊗ ε) δ = id` iff `m · ε = m` for all
points `m` of `V(M)`. -/
@[buffalo "_lTf_L0yvrU-19661"]
theorem counit_iff (ε : A →ₗ[k] k) (δ : M →ₗ[k] M ⊗[k] A) :
    (TensorProduct.rid k M).toLinearMap ∘ₗ ε.lTensor M ∘ₗ δ = LinearMap.id ↔
      ∀ (R : Type u) [CommRing R] [Algebra k R] (m : V k M R),
        (VBil.ofLin δ).app R m (Algebra.linearMap k R ∘ₗ ε) = m := by
  have h1 : ∀ (R : Type u) [CommRing R] [Algebra k R] (m : V k M R),
      (VBil.ofLin δ).app R m (Algebra.linearMap k R ∘ₗ ε) =
        m ∘ₗ ((TensorProduct.rid k M).toLinearMap ∘ₗ ε.lTensor M ∘ₗ δ) := fun R _ _ m ↦ by
    change mulBox m (Algebra.linearMap k R ∘ₗ ε) ∘ₗ δ = _
    rw [← LinearMap.comp_assoc, ← LinearMap.comp_assoc]
    congr 1
    ext x a
    simp [Algebra.smul_def, mul_comm]
  refine ⟨fun h R _ _ m ↦ by rw [h1, h, LinearMap.comp_id], fun h ↦ ?_⟩
  ext x
  have := congrArg (sqSnd k M) (LinearMap.congr_fun (h (Sq k M) (sqInr k M)) x)
  rw [h1] at this
  exact this

/-- _lTf_L0yvrU-19134 (5:18:54) [prop] `δ : M → M ⊗ A` is a comodule structure over the coalgebra
`A` iff the corresponding pairing `V(M) × V(A) → V(M)` makes `V(M)` a right module over the
algebra functor `V(A)` (whose product is the convolution product). -/
@[buffalo "_lTf_L0yvrU-19134"]
theorem isComodule_iff_V [Coalgebra k A] (δ : M →ₗ[k] M ⊗[k] A) :
    IsComodule k A M δ ↔ ∀ (R : Type u) [CommRing R] [Algebra k R],
      (∀ m : V k M R, (VBil.ofLin δ).app R m
        (1 : WithConv (V k A R)).ofConv = m) ∧
      ∀ (m : V k M R) (a b : V k A R), (VBil.ofLin δ).app R ((VBil.ofLin δ).app R m a) b =
        (VBil.ofLin δ).app R m (WithConv.toConv a * WithConv.toConv b).ofConv := by
  constructor
  · intro h R _ _
    exact ⟨(counit_iff _ δ).mp h.counit R, (coassoc_iff _ δ).mp h.coassoc R⟩
  · intro h
    exact ⟨(counit_iff _ δ).mpr fun R _ _ ↦ (h R).1, (coassoc_iff _ δ).mpr fun R _ _ ↦ (h R).2⟩

variable (k A) in
/-- An algebra structure on the module functor `V(A)`, over the ring functor `𝒪`: an `𝒪`-bilinear
associative product, with a two-sided unit in each `V(A)(R)` (necessarily unique). -/
@[ext]
structure VAlg where
  /-- the product -/
  mul : VBil k A A A
  assoc : ∀ (R : Type u) [CommRing R] [Algebra k R] (u v w : V k A R),
    mul.app R (mul.app R u v) w = mul.app R u (mul.app R v w)
  exists_one : ∀ (R : Type u) [CommRing R] [Algebra k R], ∃ e : V k A R, ∀ u : V k A R,
    mul.app R e u = u ∧ mul.app R u e = u

/-- _lTf_L0yvrU-19532 (5:25:32) [prop] If the product attached to `π : A → A ⊗ A` has a two-sided
unit in every `V(A)(R)` (no naturality assumed), then `π` has a counit. -/
@[buffalo "_lTf_L0yvrU-19532"]
theorem exists_counit (π : A →ₗ[k] A ⊗[k] A) (h : ∀ (R : Type u) [CommRing R] [Algebra k R],
    ∃ e : V k A R, ∀ u : V k A R,
      (VBil.ofLin π).app R e u = u ∧ (VBil.ofLin π).app R u e = u) :
    ∃ ε : A →ₗ[k] k,
      (TensorProduct.lid k A).toLinearMap ∘ₗ ε.rTensor A ∘ₗ π = LinearMap.id ∧
      (TensorProduct.rid k A).toLinearMap ∘ₗ ε.lTensor A ∘ₗ π = LinearMap.id := by
  obtain ⟨e, he⟩ := h (Sq k A)
  obtain ⟨h1, h2⟩ := he (sqInr k A)
  let p : Sq k A →ₗ[k] k :=
    { toFun := Sq.fst, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ Sq.smul_fst _ _ }
  refine ⟨p ∘ₗ e, ?_, ?_⟩
  · have h3 : (TensorProduct.lid k A).toLinearMap ∘ₗ (p ∘ₗ e).rTensor A =
        sqSnd k A ∘ₗ mulBox e (sqInr k A) := by
      ext x y
      simp [p, sqSnd, sqInr]
    rw [← LinearMap.comp_assoc, h3]
    exact congrArg (fun f ↦ sqSnd k A ∘ₗ f) h1
  · have h3 : (TensorProduct.rid k A).toLinearMap ∘ₗ (p ∘ₗ e).lTensor A =
        sqSnd k A ∘ₗ mulBox (sqInr k A) e := by
      ext x y
      simp [p, sqSnd, sqInr]
    rw [← LinearMap.comp_assoc, h3]
    exact congrArg (fun f ↦ sqSnd k A ∘ₗ f) h2

/-- The left counit law read on points. -/
theorem left_counit_iff (ε : A →ₗ[k] k) (δ : M →ₗ[k] A ⊗[k] M) :
    (TensorProduct.lid k M).toLinearMap ∘ₗ ε.rTensor M ∘ₗ δ = LinearMap.id ↔
      ∀ (R : Type u) [CommRing R] [Algebra k R] (m : V k M R),
        (VBil.ofLin δ).app R (Algebra.linearMap k R ∘ₗ ε) m = m := by
  have h1 : ∀ (R : Type u) [CommRing R] [Algebra k R] (m : V k M R),
      (VBil.ofLin δ).app R (Algebra.linearMap k R ∘ₗ ε) m =
        m ∘ₗ ((TensorProduct.lid k M).toLinearMap ∘ₗ ε.rTensor M ∘ₗ δ) := fun R _ _ m ↦ by
    change mulBox (Algebra.linearMap k R ∘ₗ ε) m ∘ₗ δ = _
    rw [← LinearMap.comp_assoc, ← LinearMap.comp_assoc]
    congr 1
    ext x a
    simp [Algebra.smul_def]
  refine ⟨fun h R _ _ m ↦ by rw [h1, h, LinearMap.comp_id], fun h ↦ ?_⟩
  ext x
  have := congrArg (sqSnd k M) (LinearMap.congr_fun (h (Sq k M) (sqInr k M)) x)
  rw [h1] at this
  exact this

/-- The algebra structure on `V(A)` attached to a coalgebra structure on `A`. -/
noncomputable def VAlg.ofCoalgebra (c : Coalgebra k A) : VAlg k A where
  mul := VBil.ofLin c.comul
  assoc := (coassoc_iff _ _).mp (Coalgebra.coassoc (R := k) (A := A)).symm
  exists_one R _ _ := ⟨Algebra.linearMap k R ∘ₗ c.counit, fun u ↦
    ⟨(left_counit_iff _ _).mp (by ext a; simp) R u, (counit_iff _ _).mp (by ext a; simp) R u⟩⟩

/-- _lTf_L0yvrU-19072 (5:17:52) [prop] Coalgebra structures on the module `A` correspond
bijectively to algebra structures on the module functor `V(A)` over `𝒪`. -/
@[buffalo "_lTf_L0yvrU-19072"]
theorem VAlg.ofCoalgebra_bijective :
    Function.Bijective (VAlg.ofCoalgebra : Coalgebra k A → VAlg k A) := by
  constructor
  · intro c c' h
    have hL (d : Coalgebra k A) : (TensorProduct.lid k A).toLinearMap ∘ₗ d.counit.rTensor A ∘ₗ
        d.comul = LinearMap.id := by ext a; simp
    have hR (d : Coalgebra k A) : (TensorProduct.rid k A).toLinearMap ∘ₗ d.counit.lTensor A ∘ₗ
        d.comul = LinearMap.id := by ext a; simp
    have h1 : c.comul = c'.comul := VBil_equiv.injective (congrArg VAlg.mul h)
    have h2 : c.counit = c'.counit := counit_unique k c.comul _ _ (hL c)
      (by rw [h1]; exact hR c')
    cases c with | @mk t _ _ _ => cases c' with | @mk t' _ _ _ =>
    cases t; cases t'
    cases h1; cases h2
    rfl
  · intro φ
    obtain ⟨m, ha, ho⟩ := φ
    obtain ⟨π, rfl⟩ := VBil_equiv.surjective m
    obtain ⟨ε, h1, h2⟩ := exists_counit π ho
    refine ⟨{ comul := π, counit := ε, coassoc := ((coassoc_iff _ _).mpr ha).symm,
              rTensor_counit_comp_comul := ?_, lTensor_counit_comp_comul := ?_ }, rfl⟩
    · ext a
      apply (TensorProduct.lid k A).injective
      simpa using LinearMap.congr_fun h1 a
    · ext a
      apply (TensorProduct.rid k A).injective
      simpa using LinearMap.congr_fun h2 a

/-- _lTf_L0yvrU-19532 (5:25:32) [prop] A morphism `π : A → A ⊗ A` is a product on `V(A)`: it is
coassociative iff this product is associative, and has a (two-sided) counit iff the product has a
two-sided unit. -/
@[buffalo "_lTf_L0yvrU-19532"]
theorem product_iff (π : A →ₗ[k] A ⊗[k] A) :
    ((TensorProduct.assoc k A A A).toLinearMap ∘ₗ π.rTensor A ∘ₗ π = π.lTensor A ∘ₗ π ↔
      ∀ (R : Type u) [CommRing R] [Algebra k R] (u v w : V k A R),
        (VBil.ofLin π).app R ((VBil.ofLin π).app R u v) w =
          (VBil.ofLin π).app R u ((VBil.ofLin π).app R v w)) ∧
    ((∃ ε : A →ₗ[k] k,
      (TensorProduct.lid k A).toLinearMap ∘ₗ ε.rTensor A ∘ₗ π = LinearMap.id ∧
      (TensorProduct.rid k A).toLinearMap ∘ₗ ε.lTensor A ∘ₗ π = LinearMap.id) ↔
      ∀ (R : Type u) [CommRing R] [Algebra k R], ∃ e : V k A R, ∀ u : V k A R,
        (VBil.ofLin π).app R e u = u ∧ (VBil.ofLin π).app R u e = u) :=
  ⟨eq_comm.trans (coassoc_iff π π), fun ⟨ε, h1, h2⟩ R _ _ ↦ ⟨_, fun u ↦
    ⟨(left_counit_iff ε π).mp h1 R u, (counit_iff ε π).mp h2 R u⟩⟩, exists_counit π⟩

end Laws

end Buffalo.Groupes.Part01
