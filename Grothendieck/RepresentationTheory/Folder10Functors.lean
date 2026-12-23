/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.RepresentationTheory.Folder10TensorLaws
import Grothendieck.Attr

/-!
# Folder 10, pages 120 and 159–166: functors over the fibre functors are coalgebra maps

Page 120 (typescript « ⊗-catégories », n° 6): for `(𝒞, F)` and `(𝒞', F')` over the same field `k`,
« les foncteurs G : 𝒞 → 𝒞' compatibles avec F, F' correspondent exactement aux hom. de
k-algèbre top U' → U, ou de k-coalgèbres A → A' ». And if `𝒞`, `𝒞'` carry bilinear `⊗`, then `G`
is a `⊗`-functor with an isomorphism `c` sent by `F'` to the identity « sss U' → U est compatible
avec les diagonales i.e. A → A' est compatible avec les multiplications ». Page 159 states the
first half on the topological algebras (« les hom. continus V → U s'identifient aux hom. … des
foncteurs »; the middle of that page is struck and illegible), and page 166 the second (« il faut
et il suffit que φ soit compatible avec Δ »).

Here `𝒞` is the category `FinComod k A` of finite-dimensional comodules over a coalgebra `A`
and `F` the underlying space, as in `Folder10Reconstruction`.

* `FunctorOver k A A'`: a functor `G` strictly over the fibre functors, `F' ∘ G = F` on objects
  and morphisms. Such a functor is a coaction of `A'` on every `X.V`, natural in `X`; it is then
  automatically `k`-linear, the issue's « `k`-linear functors over `F`, `F'` ». The page says
  « compatibles avec F, F' »; we read it strictly (`F'(G X) = F X`, `F'(G f) = F f`), as for the
  tensor laws of `Folder10TensorLaws`, which is the reading in which `c = id` makes sense.
* `functorOverEquiv` (p. 120): these functors ≃ coalgebra maps `A → A'`.
* `isTensor_iff` (p. 120): for tensor laws `L` on `𝒞` and `L'` on `𝒞'` (multiplications
  `m : A ⊗ A → A`, `m'`), the identity of `F(X) ⊗ F(Y)` is a morphism
  `G(X ⊗ Y) → G(X) ⊗ G(Y)` for all `X`, `Y` — `G` is a `⊗`-functor with `c` sent to the identity —
  iff `s ∘ m = m' ∘ (s ⊗ s)`, `s : A → A'` the coalgebra map of `G`.

The margin of p. 120 (unit: « il faut supposer compatible avec augment. de U resp. avec unité
de A, A' ») is not formalised here.

## References

* A. Grothendieck, cote 10, pp. 120, 159, 166; modernised reading `transcripts/10/10.modern.tex`
-/

@[expose] public section

namespace Grothendieck.Folder10.Functors

open CategoryTheory TensorProduct Coalgebra Grothendieck.Folder10.Reconstruction
open Grothendieck.Folder10.Reconstruction.FinComod Grothendieck.Folder10.TensorLaws

universe u v

variable {k : Type v} [Field k] {A A' : Type u} [AddCommGroup A] [Module k A] [Coalgebra k A]
  [AddCommGroup A'] [Module k A'] [Coalgebra k A']

variable (k A A') in
/-- A functor `FinComod k A ⥤ FinComod k A'` strictly over the fibre functors: on each space
`X.V` a coaction of `A'`, natural in `X` (so that the morphisms of `𝒞` stay morphisms). -/
@[ext]
structure FunctorOver where
  /-- The coaction of `A'` on `F(X)`. -/
  ρ : ∀ X : FinComod k A, X.V →ₗ[k] X.V ⊗[k] A'
  coassoc : ∀ X x, TensorProduct.assoc k _ A' A' ((ρ X).rTensor A' (ρ X x)) =
    comul.lTensor _ (ρ X x)
  counit : ∀ X x, counit.lTensor _ (ρ X x) = x ⊗ₜ[k] (1 : k)
  natural : ∀ {X Y : FinComod k A} (f : X ⟶ Y) (x : X.V), ρ Y (f.f x) = f.f.rTensor A' (ρ X x)

namespace FunctorOver

/-- The image `G(X)`, with `F'(G X) = F(X)`. -/
def obj (G : FunctorOver k A A') (X : FinComod k A) : FinComod k A' where
  V := X.V
  ρ := G.ρ X
  coassoc := G.coassoc X
  counit := G.counit X

/-- The functor `G`, with `F'(G f) = F(f)`. -/
def toFunctor (G : FunctorOver k A A') : FinComod k A ⥤ FinComod k A' where
  obj := G.obj
  map f := ⟨f.f, G.natural f⟩
  map_id _ := rfl
  map_comp _ _ := rfl

@[simp] lemma toFunctor_map_f (G : FunctorOver k A A') {X Y : FinComod k A} (f : X ⟶ Y) :
    (G.toFunctor.map f).f = f.f := rfl

/-- The functor `G` as a natural map `F(X) → F(X) ⊗ A'`. -/
def toNatMap (G : FunctorOver k A A') : NatMap k A A' := ⟨G.ρ, G.natural⟩

/-- The functor defined by a coalgebra map `s : A → A'`: `X ↦ X` with the pushed coaction. -/
noncomputable def ofCoalgHom (s : A →ₗc[k] A') : FunctorOver k A A' where
  ρ X := (X.push s).ρ
  coassoc X := (X.push s).coassoc
  counit X := (X.push s).counit
  natural f x := act_natural s.toLinearMap f x

lemma ρ_eq (G : FunctorOver k A A') (X : FinComod k A) : G.ρ X = X.act G.toNatMap.toLin :=
  congrArg (fun η : NatMap k A A' => η.η X) G.toNatMap.eq_ofLin

lemma coef_obj (G : FunctorOver k A A') (X : FinComod k A) (φ : X.V →ₗ[k] k) (x : X.V) :
    (G.obj X).coef φ x = G.toNatMap.toLin (X.coef φ x) := by
  change TensorProduct.lid k A' (φ.rTensor A' (G.ρ X x)) = _
  rw [G.ρ_eq]
  exact lid_rTensor_lTensor φ _ _

/-- The coalgebra map `A → A'` of a functor over the fibre functors. -/
noncomputable def toCoalgHom (G : FunctorOver k A A') : A →ₗc[k] A' where
  toLinearMap := G.toNatMap.toLin
  counit_comp := LinearMap.ext fun a => by
    obtain ⟨X, φ, x, rfl⟩ := exists_coef_eq (k := k) a
    refine (congrArg (Coalgebra.counit (R := k)) (G.coef_obj X φ x)).symm.trans ?_
    exact (counit_coef (G.obj X) φ x).trans (counit_coef X φ x).symm
  map_comp_comul := LinearMap.ext fun a => by
    obtain ⟨X, φ, x, rfl⟩ := exists_coef_eq (k := k) a
    set s := G.toNatMap.toLin
    have e3 : (G.obj X).ρ x = s.lTensor _ (X.ρ x) := congrArg (fun f => f x) (G.ρ_eq X)
    have hl : TensorProduct.map s s (comul (R := k) (X.coef φ x)) =
        TensorProduct.map (s ∘ₗ X.coef φ) s (X.ρ x) :=
      (congrArg (TensorProduct.map s s) (comul_coef X φ x)).trans
        (LinearMap.map_rTensor A s s (X.coef φ) (X.ρ x))
    have hr : comul (R := k) (s (X.coef φ x)) = TensorProduct.map (s ∘ₗ X.coef φ) s (X.ρ x) := by
      have : (G.obj X).coef φ = s ∘ₗ X.coef φ := LinearMap.ext fun y => G.coef_obj X φ y
      refine (congrArg (comul (R := k)) (G.coef_obj X φ x)).symm.trans ?_
      refine (comul_coef (G.obj X) φ x).trans ?_
      rw [this, e3]
      exact LinearMap.congr_fun (LinearMap.rTensor_comp_lTensor (f := s ∘ₗ X.coef φ) (g := s)) _
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hl, hr]

@[simp] lemma toCoalgHom_apply (G : FunctorOver k A A') (a : A) :
    G.toCoalgHom a = G.toNatMap.toLin a := rfl

/-- Page 120: the functors `𝒞 → 𝒞'` compatible with the fibre functors `F`, `F'` are the
coalgebra maps `A → A'` (dually, the continuous algebra maps `U' → U`, p. 159). -/
@[montpellier "10, 120, 159"]
noncomputable def functorOverEquiv : FunctorOver k A A' ≃ (A →ₗc[k] A') where
  toFun := toCoalgHom
  invFun := ofCoalgHom
  left_inv G := FunctorOver.ext (funext fun X => (G.ρ_eq X).symm)
  right_inv s := CoalgHom.ext fun a => LinearMap.congr_fun (NatMap.toLin_ofLin s.toLinearMap) a

/-! ### Compatibility with the tensor products -/

lemma box_obj_ρ (G : FunctorOver k A A') (X Y : FinComod k A) :
    (box (G.obj X) (G.obj Y)).ρ =
      (TensorProduct.map G.toCoalgHom.toLinearMap G.toCoalgHom.toLinearMap).lTensor _ ∘ₗ
        (box X Y).ρ := by
  change (TensorProduct.tensorTensorTensorComm k X.V A' Y.V A').toLinearMap ∘ₗ
      TensorProduct.map (G.ρ X) (G.ρ Y) = _
  rw [G.ρ_eq, G.ρ_eq]
  simp only [box, act, TensorProduct.map_comp, ← LinearMap.comp_assoc,
    LinearMap.lTensor, TensorProduct.tensorTensorTensorComm_comp_map, TensorProduct.map_id]
  rfl

lemma act_eq_act_iff {R : Type*} [AddCommGroup R] [Module k R] (f g : A ⊗[k] A →ₗ[k] R) :
    (∀ X Y : FinComod k A, (box X Y).act f = (box X Y).act g) ↔ f = g := by
  refine ⟨fun h => ?_, fun h _ _ => h ▸ rfl⟩
  rw [← NatMap₂.toLin_ofLin f, ← NatMap₂.toLin_ofLin g]
  exact congrArg NatMap₂.toLin (NatMap₂.ext (funext fun X => funext fun Y => h X Y))

/-- Page 120: for tensor laws `L` on `𝒞` and `L'` on `𝒞'`, the functor `G` is a `⊗`-functor with
`c = id` (the identity of `F(X) ⊗ F(Y)` is an isomorphism `G(X ⊗ Y) ≅ G(X) ⊗ G(Y)` in `𝒞'`) iff
its coalgebra map `A → A'` is compatible with the multiplications. The equality of coactions is
the statement that the identity is a morphism of comodules. -/
@[montpellier "10, 120, 166"]
theorem isTensor_iff (G : FunctorOver k A A') (L : TensorLaw k A) (L' : TensorLaw k A') :
    (∀ X Y : FinComod k A, G.ρ (L.obj X Y) = (L'.obj (G.obj X) (G.obj Y)).ρ) ↔
      G.toCoalgHom.toLinearMap ∘ₗ L.toCoalgHom.toLinearMap =
        L'.toCoalgHom.toLinearMap ∘ₗ
          TensorProduct.map G.toCoalgHom.toLinearMap G.toCoalgHom.toLinearMap := by
  rw [← act_eq_act_iff]
  refine forall_congr' fun X => forall_congr' fun Y => ?_
  have hl : G.ρ (L.obj X Y) = (box X Y).act (G.toCoalgHom.toLinearMap ∘ₗ L.toNatMap₂.toLin) := by
    refine LinearMap.ext fun t => ?_
    rw [G.ρ_eq]
    change G.toNatMap.toLin.lTensor _ (L.ρ X Y t) = _
    rw [L.ρ_eq]
    exact (LinearMap.lTensor_comp_apply _ _ _ _).symm
  have hr : (L'.obj (G.obj X) (G.obj Y)).ρ = (box X Y).act (L'.toCoalgHom.toLinearMap ∘ₗ
      TensorProduct.map G.toCoalgHom.toLinearMap G.toCoalgHom.toLinearMap) := by
    refine LinearMap.ext fun t => ?_
    change L'.ρ (G.obj X) (G.obj Y) t = _
    rw [L'.ρ_eq]
    change L'.toNatMap₂.toLin.lTensor _ ((box (G.obj X) (G.obj Y)).ρ t) = _
    rw [box_obj_ρ]
    exact (LinearMap.lTensor_comp_apply _ _ _ _).symm
  rw [hl, hr]
  exact Iff.rfl

end FunctorOver

end Grothendieck.Folder10.Functors
