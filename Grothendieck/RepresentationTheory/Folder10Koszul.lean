/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.RepresentationTheory.Folder10Functors
import Grothendieck.Attr

/-!
# Folder 10, pages 122–125: twisted flips and the Koszul rule

Here `𝒞` is `FinComod k A` with a tensor law `L` (`Folder10TensorLaws`), `m : A ⊗ A → A` its
multiplication, `U = A*` and `U ⊗̂ U = (A ⊗ A)*` with their convolution products, `Δ(u) = u ∘ m`
and `Δ(u)' = u ∘ m ∘ τ` (`τ` the flip). An element `σ ∈ (A ⊗ A)*` acts on every `F(X) ⊗ F(Y)`;
the *flip twisted by `σ`* is `τ ∘ σ` (`twist`), the page's convention `F(ψ) = τ ∘ σ`.

* `twist_hom_iff` (p. 125, the second condition of (1)): the twisted flips `X ⊗ Y → Y ⊗ X` are
  morphisms of `𝒞` for all `X`, `Y` iff `σ Δ(u) = Δ(u)' σ` for every `u ∈ U` (the page writes
  `σ (Δu) σ⁻¹ = (Δu)'`, with `σ` invertible).
* The graded case (p. 122, n° 8, and the margin of p. 125): a decomposition of the fibre functor
  into even and odd parts is given by `π⁺`, `π⁻ ∈ U`; the margin's element
  `Θ = π⁺ ⊗ π⁺ + π⁺ ⊗ π⁻ + π⁻ ⊗ π⁺ − π⁻ ⊗ π⁻` (`theta`) twists the flip into the Koszul flip:
  `twist_theta_tmul` checks `x ⊗ y ↦ (−1)^{ij} y ⊗ x` on homogeneous `x`, `y` of parities `i`,
  `j`. Hence `koszul_hom_iff`: the Koszul symmetry is a morphism of `𝒞` (« il y a une structure
  de symétrie respectée par le foncteur », p. 122) iff `Θ Δ(u) = Δ(u)' Θ` for all `u`; this is
  #353's B5, and it is the margin of p. 125 read with condition (1).
* `koszul_hom_of_central` (p. 123): if `A` is commutative (`G` an affine group scheme, so that
  `Δ(u) = Δ(u)'`) and the decomposition into even and odd parts is invariant under `G` (`π⁺`, `π⁻`
  central in `U`: « Il suffit … que l'homomorphisme induit μ₂ → G soit central », « Cela signifie
  que la décomposition d'un M en composants pairs et impairs soit invariante sous G »), the
  Koszul symmetry is a morphism. No hypothesis on the characteristic is needed in this form.

The page's own form of the criterion on p. 122 — the multiplication of `A` « anticommutative »
for the grading of `U` by the degree of operators — is not formalised: written out on the
coefficients it reads `(−1)^{pp'} ab = (−1)^{qq'} ba` for `a`, `b` of bidegrees `(p, q)`,
`(p', q')`, which the page itself leaves « à vérifier ». The issue asks for `char k ≠ 2`; the
statements here do not need it, because the margin of p. 125 is written with `π⁺`, `π⁻`.

## References

* A. Grothendieck, cote 10, pp. 121–125; modernised reading `transcripts/10/10.modern.tex`
-/

@[expose] public section

namespace Grothendieck.Folder10.Koszul

open TensorProduct Coalgebra WithConv Grothendieck.Folder10.Reconstruction
open Grothendieck.Folder10.Reconstruction.FinComod Grothendieck.Folder10.TensorLaws
open Grothendieck.Folder10.Functors

universe u v

variable {k : Type v} [Field k] {A C : Type u} [AddCommGroup A] [Module k A] [Coalgebra k A]
  [AddCommGroup C] [Module k C] [Coalgebra k C]

/-! ### Composing actions -/

lemma coef_rid (Z : FinComod k C) (φ : Z.V →ₗ[k] k) (f : C →ₗ[k] k) (t : Z.V ⊗[k] C) :
    Z.coef φ (TensorProduct.rid k Z.V (f.lTensor Z.V t)) =
      TensorProduct.rid k C (TensorProduct.map (Z.coef φ) f t) := by
  induction t using TensorProduct.inductionOn with
  | tmul z c => simp
  | add s t hs ht => simp only [map_add, hs, ht]

/-- Acting by `f ∈ C*` then by `g : C → R` is acting by `c ↦ ∑ g(c₁) f(c₂)`. -/
lemma act_rid_act {R : Type*} [AddCommGroup R] [Module k R] (Z : FinComod k C)
    (f : C →ₗ[k] k) (g : C →ₗ[k] R) (z : Z.V) :
    Z.act g (TensorProduct.rid k Z.V (Z.act f z)) =
      Z.act ((TensorProduct.rid k R).toLinearMap ∘ₗ TensorProduct.map g f ∘ₗ comul) z := by
  refine sep₁ Z.V fun φ => ?_
  rw [eval_act, eval_act, act, LinearMap.comp_apply, coef_rid, ← LinearMap.lTensor_comp_rTensor,
    LinearMap.comp_apply, ← comul_coef]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  generalize comul (R := k) (Z.coef φ z) = w
  induction w using TensorProduct.inductionOn with
  | tmul a b => simp
  | add s t hs ht => simp only [map_add, hs, ht]

/-- Acting by `g : C → R` then by `f ∈ C*` on the `F(Z)` factor is acting by
`c ↦ ∑ f(c₁) g(c₂)`. -/
lemma rTensor_act_act {R : Type*} [AddCommGroup R] [Module k R] (Z : FinComod k C)
    (f : C →ₗ[k] k) (g : C →ₗ[k] R) (z : Z.V) :
    ((TensorProduct.rid k Z.V).toLinearMap ∘ₗ Z.act f).rTensor R (Z.act g z) =
      Z.act ((TensorProduct.lid k R).toLinearMap ∘ₗ TensorProduct.map f g ∘ₗ comul) z := by
  refine sep₁ Z.V fun φ => ?_
  rw [eval_act, ← LinearMap.rTensor_comp_apply,
    show Z.act g z = g.lTensor Z.V (Z.ρ z) from rfl, lid_rTensor_lTensor]
  have hψ : φ ∘ₗ (TensorProduct.rid k Z.V).toLinearMap ∘ₗ Z.act f = f ∘ₗ Z.coef φ := by
    refine LinearMap.ext fun z' => ?_
    simp only [LinearMap.comp_apply, act, coef]
    generalize Z.ρ z' = t
    induction t using TensorProduct.inductionOn with
    | tmul a b => simp [mul_comm]
    | add s t hs ht => simp only [map_add, hs, ht]
  rw [hψ, LinearMap.rTensor_comp_apply, ← comul_coef]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  generalize comul (R := k) (Z.coef φ z) = w
  induction w using TensorProduct.inductionOn with
  | tmul a b => simp
  | add s t hs ht => simp only [map_add, hs, ht]

/-! ### Twisted flips -/

/-- The action of `σ ∈ (A ⊗ A)*` on `F(X) ⊗ F(Y)`. -/
noncomputable def twistAct (σ : A ⊗[k] A →ₗ[k] k) (X Y : FinComod k A) :
    X.V ⊗[k] Y.V →ₗ[k] X.V ⊗[k] Y.V :=
  (TensorProduct.rid k (box X Y).V).toLinearMap ∘ₗ (box X Y).act σ

/-- The flip twisted by `σ ∈ (A ⊗ A)*`: `t ↦ τ(σ · t)`, the convention `F(ψ) = τ ∘ σ`. -/
noncomputable def twist (σ : A ⊗[k] A →ₗ[k] k) (X Y : FinComod k A) :
    X.V ⊗[k] Y.V →ₗ[k] Y.V ⊗[k] X.V :=
  (TensorProduct.comm k X.V Y.V).toLinearMap ∘ₗ twistAct σ X Y

/-- `Δ(u) = u ∘ m ∈ (A ⊗ A)*`. -/
noncomputable def diag (L : TensorLaw k A) (u : A →ₗ[k] k) : WithConv (A ⊗[k] A →ₗ[k] k) :=
  toConv (u ∘ₗ L.toCoalgHom.toLinearMap)

/-- `Δ(u)' = u ∘ m ∘ τ`, the opposite diagonal. -/
noncomputable def diag' (L : TensorLaw k A) (u : A →ₗ[k] k) : WithConv (A ⊗[k] A →ₗ[k] k) :=
  toConv (u ∘ₗ L.toCoalgHom.toLinearMap ∘ₗ (TensorProduct.comm k A A).toLinearMap)

lemma box_ρ_comm (X Y : FinComod k A) (w : X.V ⊗[k] Y.V) :
    (box Y X).ρ (TensorProduct.comm k X.V Y.V w) =
      TensorProduct.map (TensorProduct.comm k X.V Y.V).toLinearMap
        (TensorProduct.comm k A A).toLinearMap ((box X Y).ρ w) := by
  let ρYX : Y.V ⊗[k] X.V →ₗ[k] (Y.V ⊗[k] X.V) ⊗[k] (A ⊗[k] A) := (box Y X).ρ
  have h : ρYX ∘ₗ (TensorProduct.comm k X.V Y.V).toLinearMap =
      TensorProduct.map (TensorProduct.comm k X.V Y.V).toLinearMap
        (TensorProduct.comm k A A).toLinearMap ∘ₗ (box X Y).ρ := TensorProduct.ext' fun x y => by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, TensorProduct.comm_tmul]
    change TensorProduct.tensorTensorTensorComm k Y.V A X.V A (Y.ρ y ⊗ₜ X.ρ x) =
      TensorProduct.map _ _ (TensorProduct.tensorTensorTensorComm k X.V A Y.V A (X.ρ x ⊗ₜ Y.ρ y))
    generalize X.ρ x = p
    generalize Y.ρ y = q
    induction p using TensorProduct.inductionOn with
    | tmul v a =>
      induction q using TensorProduct.inductionOn with
      | tmul w b => simp
      | add s t hs ht =>
        simp only [map_add, TensorProduct.add_tmul, TensorProduct.tmul_add] at hs ht ⊢
        rw [hs, ht]
    | add s t hs ht =>
      simp only [map_add, TensorProduct.add_tmul, TensorProduct.tmul_add] at hs ht ⊢
      rw [hs, ht]
  exact LinearMap.congr_fun h w

lemma lTensor_map_comm {V W P Q R : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W]
    [Module k W] [AddCommGroup P] [Module k P] [AddCommGroup Q] [Module k Q] [AddCommGroup R]
    [Module k R] (f : V →ₗ[k] W) (g : P →ₗ[k] Q) (m : Q →ₗ[k] R) (t : V ⊗[k] P) :
    m.lTensor W (TensorProduct.map f g t) = f.rTensor R ((m ∘ₗ g).lTensor V t) := by
  induction t using TensorProduct.inductionOn with
  | tmul a b => simp
  | add s t hs ht => simp only [map_add, hs, ht]

lemma rTensor_comm_injective (X Y : FinComod k A) :
    Function.Injective ((TensorProduct.comm k X.V Y.V).toLinearMap.rTensor A) := by
  intro v w h
  have key : ∀ t : (X.V ⊗[k] Y.V) ⊗[k] A, (TensorProduct.comm k Y.V X.V).toLinearMap.rTensor A
      ((TensorProduct.comm k X.V Y.V).toLinearMap.rTensor A t) = t := fun t => by
    induction t using TensorProduct.inductionOn with
    | tmul a b =>
      induction a using TensorProduct.inductionOn with
      | tmul x y => simp
      | add s t hs ht => simp only [map_add, TensorProduct.add_tmul] at hs ht ⊢; rw [hs, ht]
    | add s t hs ht => simp only [map_add, hs, ht]
  rw [← key v, ← key w, h]

omit [Coalgebra k C] in
lemma dual_ext {V : Type*} [AddCommGroup V] [Module k V] {f g : C →ₗ[k] V}
    (h : ∀ u : V →ₗ[k] k, u ∘ₗ f = u ∘ₗ g) : f = g := by
  refine LinearMap.ext fun c => ?_
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff k]
  intro u
  rw [map_sub, sub_eq_zero]
  exact LinearMap.congr_fun (h u) c

/-- Page 125, condition (1): the flips twisted by `σ` are morphisms `X ⊗ Y → Y ⊗ X` of `𝒞` for
all `X`, `Y` iff `σ Δ(u) = Δ(u)' σ` for every `u ∈ U`. -/
@[montpellier "10, 125"]
theorem twist_hom_iff (L : TensorLaw k A) (σ : A ⊗[k] A →ₗ[k] k) :
    (∀ X Y : FinComod k A, ∀ t, (L.obj Y X).ρ (twist σ X Y t) =
      (twist σ X Y).rTensor A ((L.obj X Y).ρ t)) ↔
      ∀ u : A →ₗ[k] k, toConv σ * diag L u = diag' L u * toConv σ := by
  set m := L.toCoalgHom.toLinearMap
  set F : A ⊗[k] A →ₗ[k] A := (TensorProduct.rid k A).toLinearMap ∘ₗ
    TensorProduct.map (m ∘ₗ (TensorProduct.comm k A A).toLinearMap) σ ∘ₗ comul
  set G : A ⊗[k] A →ₗ[k] A :=
    (TensorProduct.lid k A).toLinearMap ∘ₗ TensorProduct.map σ m ∘ₗ comul
  have key : ∀ X Y : FinComod k A, ∀ t,
      ((L.obj Y X).ρ (twist σ X Y t) = (twist σ X Y).rTensor A ((L.obj X Y).ρ t) ↔
        (box X Y).act F t = (box X Y).act G t) := fun X Y t => by
    have hl : (L.obj Y X).ρ (twist σ X Y t) =
        (TensorProduct.comm k X.V Y.V).toLinearMap.rTensor A ((box X Y).act F t) := by
      have e1 : (L.obj Y X).ρ (twist σ X Y t) = L.toNatMap₂.toLin.lTensor (Y.V ⊗[k] X.V)
          ((box Y X).ρ (TensorProduct.comm k X.V Y.V
            (TensorProduct.rid k (box X Y).V ((box X Y).act σ t)))) :=
        congrArg (fun f => f (twist σ X Y t)) (L.ρ_eq Y X)
      exact e1.trans ((congrArg _ (box_ρ_comm X Y _)).trans ((lTensor_map_comm _ _ _ _).trans
        (congrArg _ (act_rid_act (box X Y) σ _ t))))
    have hr : (twist σ X Y).rTensor A ((L.obj X Y).ρ t) =
        (TensorProduct.comm k X.V Y.V).toLinearMap.rTensor A ((box X Y).act G t) := by
      have e2 : (twist σ X Y).rTensor A ((L.obj X Y).ρ t) =
          (twist σ X Y).rTensor A ((box X Y).act L.toNatMap₂.toLin t) :=
        congrArg (fun f => (twist σ X Y).rTensor A (f t)) (L.ρ_eq X Y)
      have e3 : ∀ w : (X.V ⊗[k] Y.V) ⊗[k] A, (twist σ X Y).rTensor A w =
          (TensorProduct.comm k X.V Y.V).toLinearMap.rTensor A ((twistAct σ X Y).rTensor A w) :=
        fun w => by rw [twist, LinearMap.rTensor_comp_apply]
      exact e2.trans ((e3 _).trans (congrArg _ (rTensor_act_act (box X Y) σ _ t)))
    rw [hl, hr]
    exact (rTensor_comm_injective X Y).eq_iff
  have h1 : (∀ X Y : FinComod k A, ∀ t, (L.obj Y X).ρ (twist σ X Y t) =
      (twist σ X Y).rTensor A ((L.obj X Y).ρ t)) ↔ F = G := by
    rw [← FunctorOver.act_eq_act_iff]
    exact forall_congr' fun X => forall_congr' fun Y =>
      (forall_congr' fun t => key X Y t).trans
        ⟨fun h => LinearMap.ext h, fun h t => LinearMap.congr_fun h t⟩
  rw [h1]
  have hF : ∀ u : A →ₗ[k] k, u ∘ₗ F = (diag' L u * toConv σ).ofConv := fun u => by
    refine LinearMap.ext fun c => ?_
    simp only [LinearMap.comp_apply, LinearMap.convMul_apply, diag', F]
    generalize comul (R := k) c = w
    induction w using TensorProduct.inductionOn with
    | tmul a b => simp [mul_comm, m]
    | add s t hs ht => simp only [map_add, hs, ht]
  have hG : ∀ u : A →ₗ[k] k, u ∘ₗ G = (toConv σ * diag L u).ofConv := fun u => by
    refine LinearMap.ext fun c => ?_
    simp only [LinearMap.comp_apply, LinearMap.convMul_apply, diag, G]
    generalize comul (R := k) c = w
    induction w using TensorProduct.inductionOn with
    | tmul a b => simp [m]
    | add s t hs ht => simp only [map_add, hs, ht]
  refine ⟨fun h u => ?_, fun h => dual_ext fun u => ?_⟩
  · have := congrArg (fun f => u ∘ₗ f) h
    simp only [hF, hG] at this
    exact congrArg toConv this.symm
  · rw [hF, hG, h u]

/-! ### The Koszul rule -/

/-- The margin of p. 125: `Θ = π⁺ ⊗ π⁺ + π⁺ ⊗ π⁻ + π⁻ ⊗ π⁺ − π⁻ ⊗ π⁻ ∈ (A ⊗ A)*`. -/
noncomputable def theta (pp pm : A →ₗ[k] k) : A ⊗[k] A →ₗ[k] k :=
  pair pp pp + pair pp pm + pair pm pp - pair pm pm

/-- `x ∈ F(X)` is homogeneous of parity `i`: `π⁺ x = x`, `π⁻ x = 0` for `i` even, and the
other way round for `i` odd. -/
def IsHomog (pp pm : A →ₗ[k] k) (X : FinComod k A) (x : X.V) (i : ℕ) : Prop :=
  X.act pp x = x ⊗ₜ (if Even i then 1 else 0) ∧ X.act pm x = x ⊗ₜ (if Even i then 0 else 1)

/-- The coaction of `X ⊗ Y` over `A ⊗ A`, typed on `F(X) ⊗ F(Y)`. -/
def rhoXY (X Y : FinComod k A) : X.V ⊗[k] Y.V →ₗ[k] (X.V ⊗[k] Y.V) ⊗[k] (A ⊗[k] A) :=
  (box X Y).ρ

lemma act_pair_tmul {X Y : FinComod k A} {a b : A →ₗ[k] k} {x : X.V} {y : Y.V} {α β : k}
    (hx : X.act a x = x ⊗ₜ α) (hy : Y.act b y = y ⊗ₜ β) :
    (pair a b).lTensor (X.V ⊗[k] Y.V) (rhoXY X Y (x ⊗ₜ y)) = (x ⊗ₜ y) ⊗ₜ (α * β) := by
  have h : ∀ (p : X.V ⊗[k] A) (q : Y.V ⊗[k] A), (pair a b).lTensor (X.V ⊗[k] Y.V)
      (TensorProduct.tensorTensorTensorComm k X.V A Y.V A (p ⊗ₜ q)) =
      (LinearMap.mul' k k).lTensor _ (TensorProduct.tensorTensorTensorComm k X.V k Y.V k
        (a.lTensor X.V p ⊗ₜ b.lTensor Y.V q)) := fun p q => by
    induction p using TensorProduct.inductionOn with
    | tmul v c =>
      induction q using TensorProduct.inductionOn with
      | tmul w d => simp
      | add s t hs ht => simp only [map_add, TensorProduct.tmul_add, hs, ht]
    | add s t hs ht => simp only [map_add, TensorProduct.add_tmul, hs, ht]
  refine (h (X.ρ x) (Y.ρ y)).trans ?_
  change (LinearMap.mul' k k).lTensor _ (TensorProduct.tensorTensorTensorComm k X.V k Y.V k
    (X.act a x ⊗ₜ Y.act b y)) = _
  rw [hx, hy]
  simp only [TensorProduct.tensorTensorTensorComm_tmul, LinearMap.lTensor_tmul,
    LinearMap.mul'_apply]

/-- Page 122 with the margin of p. 125: `Θ` twists the flip into the Koszul flip,
`x ⊗ y ↦ (−1)^{ij} y ⊗ x` for `x`, `y` homogeneous of parities `i`, `j`. -/
@[montpellier "10, 125"]
theorem twist_theta_tmul {pp pm : A →ₗ[k] k} {X Y : FinComod k A} {x : X.V} {y : Y.V} {i j : ℕ}
    (hx : IsHomog pp pm X x i) (hy : IsHomog pp pm Y y j) :
    twist (theta pp pm) X Y (x ⊗ₜ y) = ((-1 : k) ^ (i * j)) • (y ⊗ₜ x) := by
  have hact : twistAct (theta pp pm) X Y (x ⊗ₜ y) =
      ((if Even i then 1 else 0) * (if Even j then 1 else 0) +
        (if Even i then 1 else 0) * (if Even j then 0 else 1) +
        (if Even i then 0 else 1) * (if Even j then 1 else 0) -
        (if Even i then 0 else 1) * (if Even j then 0 else 1) : k) • (x ⊗ₜ y) := by
    change TensorProduct.rid k (X.V ⊗[k] Y.V)
      ((theta pp pm).lTensor (X.V ⊗[k] Y.V) (rhoXY X Y (x ⊗ₜ y))) = _
    rw [theta, LinearMap.lTensor_sub, LinearMap.lTensor_add, LinearMap.lTensor_add,
      LinearMap.sub_apply, LinearMap.add_apply, LinearMap.add_apply, act_pair_tmul hx.1 hy.1,
      act_pair_tmul hx.1 hy.2, act_pair_tmul hx.2 hy.1, act_pair_tmul hx.2 hy.2,
      ← TensorProduct.tmul_add, ← TensorProduct.tmul_add, ← TensorProduct.tmul_sub,
      TensorProduct.rid_tmul]
  change TensorProduct.comm k X.V Y.V (twistAct (theta pp pm) X Y (x ⊗ₜ y)) = _
  rw [hact, map_smul, TensorProduct.comm_tmul]
  congr 1
  by_cases hi : Even i <;> by_cases hj : Even j
  · simp [hi, hj, (hi.mul_right j).neg_one_pow]
  · simp [hi, hj, (hi.mul_right j).neg_one_pow]
  · simp [hi, hj, (hj.mul_left i).neg_one_pow]
  · have : Odd (i * j) := Nat.odd_mul.mpr ⟨Nat.not_even_iff_odd.mp hi, Nat.not_even_iff_odd.mp hj⟩
    simp [hi, hj, this.neg_one_pow]

/-- The margin of p. 125 with condition (1), answering the question of p. 122: the Koszul
symmetry `τ ∘ Θ` is a morphism of `𝒞` for all `X`, `Y` iff
`Θ Δ(u) = Δ(u)' Θ` for every `u ∈ U` (#353, B5). -/
@[montpellier "10, 125"]
theorem koszul_hom_iff (L : TensorLaw k A) (pp pm : A →ₗ[k] k) :
    (∀ X Y : FinComod k A, ∀ t, (L.obj Y X).ρ (twist (theta pp pm) X Y t) =
      (twist (theta pp pm) X Y).rTensor A ((L.obj X Y).ρ t)) ↔
      ∀ u : A →ₗ[k] k, toConv (theta pp pm) * diag L u = diag' L u * toConv (theta pp pm) :=
  twist_hom_iff L (theta pp pm)

/-- An element `e ∈ U` central for the convolution product: `∑ a₁ e(a₂) = ∑ e(a₁) a₂`. -/
lemma central_iff_lr (e : A →ₗ[k] k)
    (he : ∀ u : WithConv (A →ₗ[k] k), u * toConv e = toConv e * u) :
    (TensorProduct.rid k A).toLinearMap ∘ₗ e.lTensor A ∘ₗ comul =
      (TensorProduct.lid k A).toLinearMap ∘ₗ e.rTensor A ∘ₗ comul := by
  refine dual_ext fun u => LinearMap.ext fun a => ?_
  have h := LinearMap.congr_fun (congrArg WithConv.ofConv (he (toConv u))) a
  have h1 : ∀ w : A ⊗[k] A, u (TensorProduct.rid k A (e.lTensor A w)) =
      LinearMap.mul' k k (TensorProduct.map u e w) := fun w => by
    induction w using TensorProduct.inductionOn with
    | tmul a b => simp [mul_comm]
    | add s t hs ht => simp only [map_add, hs, ht]
  have h2 : ∀ w : A ⊗[k] A, u (TensorProduct.lid k A (e.rTensor A w)) =
      LinearMap.mul' k k (TensorProduct.map e u w) := fun w => by
    induction w using TensorProduct.inductionOn with
    | tmul a b => simp
    | add s t hs ht => simp only [map_add, hs, ht]
  simp only [LinearMap.convMul_apply] at h
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, h1, h2]
  exact h

lemma pair_mul_eq (e f : A →ₗ[k] k) (w : WithConv (A ⊗[k] A →ₗ[k] k)) (a b : A) :
    (toConv (pair e f) * w).ofConv (a ⊗ₜ b) =
      w.ofConv (TensorProduct.lid k A (e.rTensor A (comul a)) ⊗ₜ
        TensorProduct.lid k A (f.rTensor A (comul b))) := by
  simp only [LinearMap.convMul_apply, TensorProduct.comul_tmul]
  generalize comul (R := k) a = p
  generalize comul (R := k) b = q
  induction p using TensorProduct.inductionOn with
  | tmul v c =>
    induction q using TensorProduct.inductionOn with
    | tmul w' d =>
      simp [← TensorProduct.smul_tmul']
      ring
    | add s t hs ht => simp only [map_add, TensorProduct.tmul_add, hs, ht]
  | add s t hs ht => simp only [map_add, TensorProduct.add_tmul, hs, ht]

lemma mul_pair_eq (e f : A →ₗ[k] k) (w : WithConv (A ⊗[k] A →ₗ[k] k)) (a b : A) :
    (w * toConv (pair e f)).ofConv (a ⊗ₜ b) =
      w.ofConv (TensorProduct.rid k A (e.lTensor A (comul a)) ⊗ₜ
        TensorProduct.rid k A (f.lTensor A (comul b))) := by
  simp only [LinearMap.convMul_apply, TensorProduct.comul_tmul]
  generalize comul (R := k) a = p
  generalize comul (R := k) b = q
  induction p using TensorProduct.inductionOn with
  | tmul v c =>
    induction q using TensorProduct.inductionOn with
    | tmul w' d =>
      simp [← TensorProduct.smul_tmul']
      ring
    | add s t hs ht => simp only [map_add, TensorProduct.tmul_add, hs, ht]
  | add s t hs ht => simp only [map_add, TensorProduct.add_tmul, hs, ht]

lemma pair_central {e f : A →ₗ[k] k}
    (he : ∀ u : WithConv (A →ₗ[k] k), u * toConv e = toConv e * u)
    (hf : ∀ u : WithConv (A →ₗ[k] k), u * toConv f = toConv f * u)
    (w : WithConv (A ⊗[k] A →ₗ[k] k)) : toConv (pair e f) * w = w * toConv (pair e f) := by
  have key : (toConv (pair e f) * w).ofConv = (w * toConv (pair e f)).ofConv :=
    TensorProduct.ext' fun a b => by
      rw [pair_mul_eq, mul_pair_eq]
      have h1 := LinearMap.congr_fun (central_iff_lr e he) a
      have h2 := LinearMap.congr_fun (central_iff_lr f hf) b
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at h1 h2
      rw [h1, h2]
  rw [← WithConv.toConv_ofConv (toConv (pair e f) * w), key, WithConv.toConv_ofConv]

/-- Page 123: if `A` is commutative (`G` a group scheme) and the decomposition into even and odd
parts is invariant under `G` (`π⁺`, `π⁻` central in `U`, « μ₂ → G central »), the Koszul symmetry
is a morphism of `𝒞`. -/
@[montpellier "10, 123"]
theorem koszul_hom_of_central (L : TensorLaw k A)
    (hm : ∀ a b : A, L.toCoalgHom (a ⊗ₜ b) = L.toCoalgHom (b ⊗ₜ a)) {pp pm : A →ₗ[k] k}
    (hp : ∀ u : WithConv (A →ₗ[k] k), u * toConv pp = toConv pp * u)
    (hn : ∀ u : WithConv (A →ₗ[k] k), u * toConv pm = toConv pm * u) (X Y : FinComod k A)
    (t : X.V ⊗[k] Y.V) : (L.obj Y X).ρ (twist (theta pp pm) X Y t) =
      (twist (theta pp pm) X Y).rTensor A ((L.obj X Y).ρ t) := by
  refine (koszul_hom_iff L pp pm).mpr (fun u => ?_) X Y t
  have hd : diag' L u = diag L u := congrArg toConv (TensorProduct.ext' fun a b => by
    simp [hm a b])
  rw [hd]
  have c1 : Commute (toConv (pair pp pp)) (diag L u) := pair_central hp hp _
  have c2 : Commute (toConv (pair pp pm)) (diag L u) := pair_central hp hn _
  have c3 : Commute (toConv (pair pm pp)) (diag L u) := pair_central hn hp _
  have c4 : Commute (toConv (pair pm pm)) (diag L u) := pair_central hn hn _
  exact (((c1.add_left c2).add_left c3).sub_left c4).eq

end Grothendieck.Folder10.Koszul
