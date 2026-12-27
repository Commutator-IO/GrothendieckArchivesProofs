/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.RepresentationTheory.Folder10Reconstruction
import Grothendieck.Attr

/-!
# Folder 10, page 120: tensor laws compatible with the fibre functor

Page 120 (typescript « ⊗-catégories », n° 6): for `𝒞` the finite comodules over a coalgebra `A`
with its forgetful functor `F`, « la donnée d'un foncteur ⊗ bilinéaire compatible avec F (i.e.
pour lequel on a égalité F(X ⊗ Y) = F(X) ⊗ F(Y)) équivaut à la donnée d'un morphisme diagonal
U → U ⊗̂ U, ou encore d'une loi de multiplication sur A ». Pages 162–164 redo this by hand.

A tensor law strictly compatible with `F` (`TensorLaw`) is a coaction on each `X ⊗ Y`, natural
in `X` and `Y`: then `X ⊗ Y` is the comodule `TensorLaw.obj` and `f ⊗ g` the morphism
`TensorLaw.map` (bilinear, and exact in each variable since `⊗` over a field is). The
multiplication law on `A` is a linear map `A ⊗ A → A` compatible with the coalgebra structures,
a coalgebra map: this compatibility is implicit on the page (it is what makes `U → U ⊗̂ U` a map
of algebras), and it is forced, `TensorLaw.toCoalgHom`.

* `tensorLawEquiv` (p. 120): tensor laws ≃ coalgebra maps `A ⊗ A → A`, the law `m` giving
  `X ⊗ Y` the coaction `x ⊗ y ↦ ∑ (x₀ ⊗ y₀) ⊗ m(x₁ ⊗ y₁)`.

It rests on the reconstruction lemma `natMap₂Equiv` of `Folder10Reconstruction`.

## References

* A. Grothendieck, cote 10, pp. 120, 162–164; modernised reading
  `transcripts/10/10.modern.tex`
-/

@[expose] public section

namespace Grothendieck.Folder10.TensorLaws

open TensorProduct Coalgebra Grothendieck.Folder10.Reconstruction
open Grothendieck.Folder10.Reconstruction.FinComod

universe u v

variable {k : Type v} [Field k] {A : Type u} [AddCommGroup A] [Module k A] [Coalgebra k A]

lemma push_coef (X : FinComod k (A ⊗[k] A)) (m : A ⊗[k] A →ₗc[k] A) (φ : X.V →ₗ[k] k)
    (x : X.V) : (X.push m).coef φ x = m (X.coef φ x) :=
  lid_rTensor_lTensor φ m.toLinearMap (X.ρ x)

variable (k A) in
/-- A tensor law on the finite comodules strictly compatible with the fibre functor: a coaction
on every `X ⊗ Y`, natural in `X` and `Y`. -/
@[ext]
structure TensorLaw where
  /-- The coaction of `X ⊗ Y`. -/
  ρ : ∀ X Y : FinComod k A, X.V ⊗[k] Y.V →ₗ[k] (X.V ⊗[k] Y.V) ⊗[k] A
  coassoc : ∀ X Y t, TensorProduct.assoc k _ A A ((ρ X Y).rTensor A (ρ X Y t)) =
    comul.lTensor _ (ρ X Y t)
  counit : ∀ X Y t, counit.lTensor _ (ρ X Y t) = t ⊗ₜ[k] (1 : k)
  natural : ∀ {X X' Y Y' : FinComod k A} (f : X ⟶ X') (g : Y ⟶ Y') (t : X.V ⊗[k] Y.V),
    ρ X' Y' (TensorProduct.map f.f g.f t) = (TensorProduct.map f.f g.f).rTensor A (ρ X Y t)

namespace TensorLaw

/-- The comodule `X ⊗ Y`, with `F(X ⊗ Y) = F(X) ⊗ F(Y)`. -/
def obj (L : TensorLaw k A) (X Y : FinComod k A) : FinComod k A where
  V := X.V ⊗[k] Y.V
  ρ := L.ρ X Y
  coassoc := L.coassoc X Y
  counit := L.counit X Y

/-- The morphism `f ⊗ g`, with `F(f ⊗ g) = F(f) ⊗ F(g)`. -/
def map (L : TensorLaw k A) {X X' Y Y' : FinComod k A} (f : X ⟶ X') (g : Y ⟶ Y') :
    L.obj X Y ⟶ L.obj X' Y' :=
  ⟨TensorProduct.map f.f g.f, L.natural f g⟩

/-- A tensor law as a natural map `F(X) ⊗ F(Y) → F(X) ⊗ F(Y) ⊗ A`. -/
def toNatMap₂ (L : TensorLaw k A) : NatMap₂ k A A := ⟨L.ρ, L.natural⟩

/-- The tensor law defined by a coalgebra map `m : A ⊗ A → A`. -/
noncomputable def ofCoalgHom (m : A ⊗[k] A →ₗc[k] A) : TensorLaw k A where
  ρ X Y := ((box X Y).push m).ρ
  coassoc X Y := ((box X Y).push m).coassoc
  counit X Y := ((box X Y).push m).counit
  natural f g t := act_natural m.toLinearMap (boxMap f g) t

lemma ρ_eq (L : TensorLaw k A) (X Y : FinComod k A) :
    L.ρ X Y = (box X Y).act L.toNatMap₂.toLin :=
  congrArg (fun η : NatMap₂ k A A => η.η X Y) L.toNatMap₂.eq_ofLin

lemma coef_obj (L : TensorLaw k A) (X Y : FinComod k A) (φ : (L.obj X Y).V →ₗ[k] k) (t) :
    (L.obj X Y).coef φ t = L.toNatMap₂.toLin ((box X Y).coef φ t) := by
  change TensorProduct.lid k A (φ.rTensor A (L.ρ X Y t)) = _
  rw [L.ρ_eq]
  exact lid_rTensor_lTensor φ _ _

lemma exists_coef_box (a b : A) : ∃ (X Y : FinComod k A) (φ : X.V →ₗ[k] k) (ψ : Y.V →ₗ[k] k)
    (x : X.V) (y : Y.V), (box X Y).coef (pair φ ψ) (x ⊗ₜ y) = a ⊗ₜ b := by
  obtain ⟨X, φ, x, rfl⟩ := exists_coef_eq (k := k) a
  obtain ⟨Y, ψ, y, rfl⟩ := exists_coef_eq (k := k) b
  exact ⟨X, Y, φ, ψ, x, y, coef_box X Y φ ψ x y⟩

lemma coef_obj_eq (L : TensorLaw k A) (X Y : FinComod k A) (φ : X.V ⊗[k] Y.V →ₗ[k] k) :
    (L.obj X Y).coef φ = L.toNatMap₂.toLin ∘ₗ (box X Y).coef φ :=
  LinearMap.ext fun t => L.coef_obj X Y φ t

/-- The multiplication law on `A` defined by a tensor law: a coalgebra map `A ⊗ A → A`. -/
noncomputable def toCoalgHom (L : TensorLaw k A) : A ⊗[k] A →ₗc[k] A where
  toLinearMap := L.toNatMap₂.toLin
  counit_comp := TensorProduct.ext' fun a b => by
    obtain ⟨X, φ, x, rfl⟩ := exists_coef_eq (k := k) a
    obtain ⟨Y, ψ, y, rfl⟩ := exists_coef_eq (k := k) b
    have h1 : Coalgebra.counit (R := k) (L.toNatMap₂.toLin (X.coef φ x ⊗ₜ Y.coef ψ y)) =
        pair φ ψ (x ⊗ₜ y) := by
      rw [← coef_box]
      exact (congrArg (Coalgebra.counit (R := k)) (L.coef_obj X Y (pair φ ψ) (x ⊗ₜ y))).symm.trans
        (counit_coef (L.obj X Y) (pair φ ψ) (x ⊗ₜ y))
    rw [LinearMap.comp_apply, h1, TensorProduct.counit_tmul, counit_coef, counit_coef, pair_tmul,
      smul_eq_mul, mul_comm]
  map_comp_comul := TensorProduct.ext' fun a b => by
    obtain ⟨X, φ, x, rfl⟩ := exists_coef_eq (k := k) a
    obtain ⟨Y, ψ, y, rfl⟩ := exists_coef_eq (k := k) b
    rw [← coef_box]
    set s := L.toNatMap₂.toLin
    set cb := (box X Y).coef (pair φ ψ)
    have hl : TensorProduct.map s s (comul (R := k) (cb (x ⊗ₜ y))) =
        TensorProduct.map (s ∘ₗ cb) s ((box X Y).ρ (x ⊗ₜ y)) :=
      (congrArg (TensorProduct.map s s) (comul_coef (box X Y) (pair φ ψ) (x ⊗ₜ y))).trans
        (LinearMap.map_rTensor (A ⊗[k] A) s s cb ((box X Y).ρ (x ⊗ₜ y)))
    have e3 : (L.obj X Y).ρ (x ⊗ₜ y) = s.lTensor _ ((box X Y).ρ (x ⊗ₜ y)) :=
      congrArg (fun f => f (x ⊗ₜ y)) (L.ρ_eq X Y)
    have hr : comul (R := k) (s (cb (x ⊗ₜ y))) =
        TensorProduct.map (s ∘ₗ cb) s ((box X Y).ρ (x ⊗ₜ y)) :=
      (congrArg (comul (R := k)) (L.coef_obj X Y (pair φ ψ) (x ⊗ₜ y))).symm.trans
        ((comul_coef (L.obj X Y) (pair φ ψ) (x ⊗ₜ y)).trans
          ((congrArg₂ (fun f t => LinearMap.rTensor A f t) (L.coef_obj_eq X Y (pair φ ψ)) e3).trans
            (LinearMap.congr_fun (LinearMap.rTensor_comp_lTensor (f := s ∘ₗ cb) (g := s)) _)))
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hl, hr]

/-- Page 120: the tensor laws strictly compatible with the fibre functor are the multiplication
laws `A ⊗ A → A` compatible with the coalgebra structure. -/
@[montpellier "10, 120"]
noncomputable def tensorLawEquiv : TensorLaw k A ≃ (A ⊗[k] A →ₗc[k] A) where
  toFun := toCoalgHom
  invFun := ofCoalgHom
  left_inv L := TensorLaw.ext (funext fun X => funext fun Y => (L.ρ_eq X Y).symm)
  right_inv m := CoalgHom.ext fun a => LinearMap.congr_fun (NatMap₂.toLin_ofLin m.toLinearMap) a

end TensorLaw

end Grothendieck.Folder10.TensorLaws
