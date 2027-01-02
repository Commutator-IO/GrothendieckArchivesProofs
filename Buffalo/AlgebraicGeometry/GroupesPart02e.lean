/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.AlgebraicGeometry.GroupesPart01e
public import Buffalo.AlgebraicGeometry.GroupesPart02
import Grothendieck.Attr

/-!
# Buffalo, algebraic groups, Parts 01 and 02 (e): linear actions as comodules

Linear actions of a monoid `G = Spec A` on a module `M`, read on all points, and the actions of the
functor `Dist(G)` on `W(M)`: both are the comodule structures `δ : M → M ⊗ A`. Entries
`_lTf_L0yvrU-12640` to `-13155`, `-18563`, `-18879`, `-19931`, `-20270` (Part 01), `-22019`,
`-27567` (Part 02) of `docs/buffalo-groupes/index.tex`.

## Main results

* `pointActEquiv`: families `G(R) × W(M)(R) → W(N)(R)`, `R`-linear and natural, are the linear maps
  `M → N ⊗ A`.
* `isComodule_iff_points`: such a family is an action of the monoid `G` iff `δ` is a comodule.
* `distActEquiv`, `isComodule_iff_dist`: the same for the functor `Dist(G) = V(A)`.
* `dualModule`, `comoduleEquivModule`: the `A^∨`-module attached to a comodule, a bijection for `A`
  finitely generated projective.

## Implementation notes

`W(M)(R)` is written `R ⊗ M`, an `R`-module, and `δ : M → M ⊗ A`, the convention of the lecture of
13 June.

## References

* the Buffalo lectures on algebraic groups (1973), video `_lTf_L0yvrU`
-/

@[expose] public section


namespace Buffalo.Groupes.Part02

open TensorProduct WithConv Part01

universe u

variable {k : Type u} [CommRing k] {A M N : Type u} [AddCommGroup M] [Module k M]
  [AddCommGroup N] [Module k N]

section Ev

variable [AddCommGroup A] [Module k A] {R : Type u} [CommRing R] [Algebra k R]

/-- The evaluation `N ⊗ A → R ⊗ N`, `n ⊗ a ↦ s(a) ⊗ n`, at `s : A → R`. -/
noncomputable def ev (N : Type u) [AddCommGroup N] [Module k N] (s : A →ₗ[k] R) :
    N ⊗[k] A →ₗ[k] R ⊗[k] N :=
  (TensorProduct.comm k N R).toLinearMap ∘ₗ s.lTensor N

@[simp]
theorem ev_tmul (s : A →ₗ[k] R) (n : N) (a : A) : ev N s (n ⊗ₜ a) = s a ⊗ₜ n := rfl

/-- _lTf_L0yvrU-18563 (5:09:23) [prop] The action attached to `δ : M → N ⊗ A`: an element `s` of
`V(A)(R)`, for instance a point `g : A → R`, acts on `W(M)(R)` by `(id ⊗ s) ∘ δ`, extended by
`R`-linearity. -/
@[buffalo "_lTf_L0yvrU-18563"]
noncomputable def pact (δ : M →ₗ[k] N ⊗[k] A) (s : A →ₗ[k] R) : R ⊗[k] M →ₗ[R] R ⊗[k] N :=
  (ev N s ∘ₗ δ).liftBaseChange R

@[simp]
theorem pact_tmul (δ : M →ₗ[k] N ⊗[k] A) (s : A →ₗ[k] R) (r : R) (m : M) :
    pact δ s (r ⊗ₜ m) = r • ev N s (δ m) := by
  simp [pact]

theorem pact_natural {R' : Type u} [CommRing R'] [Algebra k R'] (δ : M →ₗ[k] N ⊗[k] A)
    (f : R →ₐ[k] R') (s : A →ₗ[k] R) (x : R ⊗[k] M) :
    pact δ (f.toLinearMap ∘ₗ s) (f.toLinearMap.rTensor M x) =
      f.toLinearMap.rTensor N (pact δ s x) := by
  induction x using TensorProduct.inductionOn with
  | tmul r m =>
    simp only [LinearMap.rTensor_tmul, pact_tmul, AlgHom.toLinearMap_apply]
    generalize δ m = z
    induction z using TensorProduct.inductionOn with
    | tmul n a => simp [TensorProduct.smul_tmul']
    | add x y hx hy => rw [map_add, smul_add, hx, hy, map_add, smul_add, map_add]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

/-- Two successive actions. -/
theorem pact_pact {P : Type u} [AddCommGroup P] [Module k P] (δ : N →ₗ[k] P ⊗[k] A)
    (δ' : M →ₗ[k] N ⊗[k] A) (s t : A →ₗ[k] R) (m : M) :
    pact δ s (pact δ' t (1 ⊗ₜ m)) =
      ev P (mulBox s t) (TensorProduct.assoc k P A A (δ.rTensor A (δ' m))) := by
  rw [pact_tmul, one_smul]
  generalize δ' m = z
  induction z using TensorProduct.inductionOn with
  | tmul n a =>
    rw [ev_tmul, pact_tmul, LinearMap.rTensor_tmul]
    generalize δ n = w
    induction w using TensorProduct.inductionOn with
    | tmul p b => simp [TensorProduct.smul_tmul', mul_comm]
    | add x y hx hy => rw [map_add, smul_add, hx, hy, add_tmul, map_add, map_add]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The action of a product `s ⋆ t = (s ⊠ t) ∘ π`. -/
theorem pact_mul (π : A →ₗ[k] A ⊗[k] A) (δ : M →ₗ[k] N ⊗[k] A) (s t : A →ₗ[k] R) (m : M) :
    pact δ (mulBox s t ∘ₗ π) (1 ⊗ₜ m) = ev N (mulBox s t) (π.lTensor N (δ m)) := by
  rw [pact_tmul, one_smul]
  generalize δ m = z
  induction z using TensorProduct.inductionOn with
  | tmul n a => rfl
  | add x y hx hy => simp only [map_add, hx, hy]

theorem pact_ext {f g : R ⊗[k] M →ₗ[R] R ⊗[k] N} (h : ∀ m, f (1 ⊗ₜ m) = g (1 ⊗ₜ m)) : f = g := by
  ext m
  exact h m

end Ev

/-! ## Actions of the monoid functor `G = Spec A` -/

section Points

variable [CommRing A]

/-- _lTf_L0yvrU-12640 (3:30:40) [def] A family of `R`-linear maps `W(M)(R) → W(N)(R)`, indexed by
the points `g ∈ G(R)` of `G = Spec A` and natural in `R` (for `M = N`, an action without the
axioms). -/
@[ext]
structure PointAct (k : Type u) [CommRing k] (A M N : Type u) [AddCommGroup M] [Module k M]
    [AddCommGroup N] [Module k N] [CommRing A] [Algebra k A] where
  /-- the component at `g ∈ G(R)` -/
  app : ∀ (R : Type u) [CommRing R] [Algebra k R], (A →ₐ[k] R) → (R ⊗[k] M →ₗ[R] R ⊗[k] N)
  nat : ∀ (R R' : Type u) [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R']
    (f : R →ₐ[k] R') (g : A →ₐ[k] R) (x : R ⊗[k] M),
    app R' (f.comp g) (f.toLinearMap.rTensor M x) = f.toLinearMap.rTensor N (app R g x)

variable [Algebra k A]

/-- _lTf_L0yvrU-12640 (3:30:40) [prop] If `G = Spec A`, such a family is the same as a `k`-linear
map `u₀ : M → N ⊗ A`: the action of the universal point `id_A ∈ G(A)`. -/
@[buffalo "_lTf_L0yvrU-12640"]
noncomputable def pointActEquiv : (M →ₗ[k] N ⊗[k] A) ≃ PointAct k A M N where
  toFun δ :=
    { app := fun _ _ _ g ↦ pact δ g.toLinearMap
      nat := fun _ _ _ _ _ _ f g x ↦ pact_natural δ f g.toLinearMap x }
  invFun φ := (TensorProduct.comm k A N).toLinearMap ∘ₗ
    (φ.app A (AlgHom.id k A)).restrictScalars k ∘ₗ TensorProduct.mk k A M 1
  left_inv δ := by
    ext m
    simp only [LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, LinearMap.coe_restrictScalars,
      Function.comp_apply, TensorProduct.mk_apply, pact_tmul, one_smul]
    generalize δ m = z
    induction z using TensorProduct.inductionOn with
    | tmul n a => rfl
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  right_inv φ := by
    ext R _ _ g m
    simp only [AlgebraTensorModule.curry_apply, curry_apply, LinearMap.coe_restrictScalars,
      pact_tmul, one_smul]
    have h := φ.nat A R g (AlgHom.id k A) (1 ⊗ₜ m)
    rw [AlgHom.comp_id, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, map_one] at h
    rw [h]
    simp only [LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, LinearMap.coe_restrictScalars,
      Function.comp_apply, TensorProduct.mk_apply]
    generalize φ.app A (AlgHom.id k A) (1 ⊗ₜ[k] m) = z
    induction z using TensorProduct.inductionOn with
    | tmul a n => rfl
    | add x y hx hy => simp only [map_add, hx, hy]

end Points

section Laws

variable [CommRing A] [Bialgebra k A]

theorem ev_universal : ev N (mulBox
    (Algebra.TensorProduct.includeLeft (R := k) (S := k) (A := A) (B := A)).toLinearMap
    (Algebra.TensorProduct.includeRight (R := k) (A := A) (B := A)).toLinearMap) =
      (TensorProduct.comm k N (A ⊗[k] A)).toLinearMap := by
  ext n a b
  simp

theorem conv_points {R : Type u} [CommRing R] [Algebra k R] (g h : WithConv (A →ₐ[k] R)) :
    (g * h).ofConv.toLinearMap =
      mulBox g.ofConv.toLinearMap h.ofConv.toLinearMap ∘ₗ Coalgebra.comul := by
  have := conv_extends R g h
  exact congrArg ofConv this

/-- _lTf_L0yvrU-12836 (3:33:56) [prop] The associativity axiom of the action of `G = Spec A` on
`W(M)`, `g(hx) = (gh)x` on all points, is `(id ⊗ π) δ = (δ ⊗ id) δ`. -/
@[buffalo "_lTf_L0yvrU-12836"]
theorem assoc_iff_points (δ : M →ₗ[k] M ⊗[k] A) :
    (Coalgebra.comul (R := k) (A := A)).lTensor M ∘ₗ δ =
        (TensorProduct.assoc k M A A).toLinearMap ∘ₗ δ.rTensor A ∘ₗ δ ↔
      ∀ (R : Type u) [CommRing R] [Algebra k R] (g h : WithConv (A →ₐ[k] R)) (x : R ⊗[k] M),
        pact δ g.ofConv.toLinearMap (pact δ h.ofConv.toLinearMap x) =
          pact δ (g * h).ofConv.toLinearMap x := by
  constructor
  · intro H R _ _ g h x
    refine LinearMap.congr_fun (f := pact δ g.ofConv.toLinearMap ∘ₗ pact δ h.ofConv.toLinearMap)
      (pact_ext fun m ↦ ?_) x
    rw [LinearMap.comp_apply, pact_pact, conv_points, pact_mul]
    exact congrArg _ (LinearMap.congr_fun H m).symm
  · intro H
    ext1 m
    have h1 := H (A ⊗[k] A) (toConv Algebra.TensorProduct.includeLeft)
      (toConv Algebra.TensorProduct.includeRight) (1 ⊗ₜ m)
    rw [pact_pact, conv_points, pact_mul] at h1
    simp only [ev_universal] at h1
    exact ((TensorProduct.comm k M (A ⊗[k] A)).injective h1).symm

/-- _lTf_L0yvrU-12770 (3:32:50) [prop] The unit axiom of the action of `G = Spec A` on `W(M)`,
`1 · x = x` on all points, is `(id ⊗ ε) δ = id`. -/
@[buffalo "_lTf_L0yvrU-12770"]
theorem unit_iff_points (δ : M →ₗ[k] M ⊗[k] A) :
    (TensorProduct.rid k M).toLinearMap ∘ₗ (Coalgebra.counit (R := k) (A := A)).lTensor M ∘ₗ δ =
        LinearMap.id ↔
      ∀ (R : Type u) [CommRing R] [Algebra k R] (x : R ⊗[k] M),
        pact δ (1 : WithConv (A →ₐ[k] R)).ofConv.toLinearMap x = x := by
  have key : ∀ (R : Type u) [CommRing R] [Algebra k R] (m : M),
      pact δ (1 : WithConv (A →ₐ[k] R)).ofConv.toLinearMap (1 ⊗ₜ m) =
        (1 : R) ⊗ₜ TensorProduct.rid k M
          ((Coalgebra.counit (R := k) (A := A)).lTensor M (δ m)) := by
    intro R _ _ m
    rw [pact_tmul, one_smul]
    generalize δ m = z
    induction z using TensorProduct.inductionOn with
    | tmul n a =>
      rw [ev_tmul, LinearMap.lTensor_tmul, TensorProduct.rid_tmul, ← TensorProduct.smul_tmul]
      congr 1
      simp [AlgHom.convOne_apply, Algebra.algebraMap_eq_smul_one]
    | add x y hx hy => rw [map_add, hx, hy, map_add, map_add, tmul_add]
  constructor
  · intro H R _ _ x
    refine LinearMap.congr_fun (g := LinearMap.id) (pact_ext fun m ↦ ?_) x
    rw [key]
    exact congrArg _ (LinearMap.congr_fun H m)
  · intro H
    ext m
    have h1 := H k (1 ⊗ₜ m)
    rw [key] at h1
    simpa using congrArg (TensorProduct.lid k M) h1

/-- _lTf_L0yvrU-13155 (3:39:15) [prop] The linear actions of the monoid `G = Spec A` on `M` are
the comodule structures on `M` over the coalgebra `A` (with `pointActEquiv` for the underlying
families; the right-hand side of `IsComodule` only involves the coalgebra). -/
@[buffalo "_lTf_L0yvrU-13155", buffalo "_lTf_L0yvrU-18879"]
theorem isComodule_iff_points (δ : M →ₗ[k] M ⊗[k] A) :
    IsComodule k A M δ ↔ ∀ (R : Type u) [CommRing R] [Algebra k R],
      (∀ x : R ⊗[k] M, pact δ (1 : WithConv (A →ₐ[k] R)).ofConv.toLinearMap x = x) ∧
      ∀ (g h : WithConv (A →ₐ[k] R)) (x : R ⊗[k] M),
        pact δ g.ofConv.toLinearMap (pact δ h.ofConv.toLinearMap x) =
          pact δ (g * h).ofConv.toLinearMap x :=
  ⟨fun H R _ _ ↦ ⟨(unit_iff_points δ).mp H.counit R, (assoc_iff_points δ).mp H.coassoc R⟩,
    fun H ↦ ⟨(unit_iff_points δ).mpr fun R _ _ ↦ (H R).1,
      (assoc_iff_points δ).mpr fun R _ _ ↦ (H R).2⟩⟩

/-- _lTf_L0yvrU-13155 (3:39:15) [prop] Morphisms: a linear map `f : M → N` between comodules is a
morphism of comodules iff it commutes with the action of all points of `G`. -/
@[buffalo "_lTf_L0yvrU-13155"]
theorem comodule_hom_iff_points (δ : M →ₗ[k] M ⊗[k] A) (δ' : N →ₗ[k] N ⊗[k] A) (f : M →ₗ[k] N) :
    δ' ∘ₗ f = f.rTensor A ∘ₗ δ ↔
      ∀ (R : Type u) [CommRing R] [Algebra k R] (g : A →ₐ[k] R) (x : R ⊗[k] M),
        pact δ' g.toLinearMap (f.baseChange R x) = f.baseChange R (pact δ g.toLinearMap x) := by
  have key : ∀ (R : Type u) [CommRing R] [Algebra k R] (g : A →ₐ[k] R) (z : M ⊗[k] A),
      f.baseChange R (ev M g.toLinearMap z) = ev N g.toLinearMap (f.rTensor A z) := by
    intro R _ _ g z
    induction z using TensorProduct.inductionOn with
    | tmul n a => simp
    | add x y hx hy => simp only [map_add, hx, hy]
  constructor
  · intro H R _ _ g x
    refine LinearMap.congr_fun (f := pact δ' g.toLinearMap ∘ₗ f.baseChange R)
      (g := f.baseChange R ∘ₗ pact δ g.toLinearMap) (pact_ext fun m ↦ ?_) x
    simp only [LinearMap.comp_apply, LinearMap.baseChange_tmul, pact_tmul, one_smul, key]
    exact congrArg _ (LinearMap.congr_fun H m)
  · intro H
    ext1 m
    have h1 := H A (AlgHom.id k A) (1 ⊗ₜ m)
    simp only [LinearMap.baseChange_tmul, pact_tmul, one_smul, key] at h1
    have h2 : ev N (AlgHom.id k A).toLinearMap = (TensorProduct.comm k N A).toLinearMap := by
      ext n a
      simp
    rw [h2] at h1
    exact (TensorProduct.comm k N A).injective h1

/-- _lTf_L0yvrU-22019 (6:06:59) [prop] Let `G = Spec A` act on `M`, `A` arbitrary, and let
`q : M → M''` be surjective. An action `δ''` on `M''` with `q` equivariant is unique … -/
@[buffalo "_lTf_L0yvrU-22019"]
theorem quotient_action_unique {q : M →ₗ[k] N} (hq : Function.Surjective q)
    (δ : M →ₗ[k] M ⊗[k] A) {δ₁ δ₂ : N →ₗ[k] N ⊗[k] A}
    (h₁ : ∀ (R : Type u) [CommRing R] [Algebra k R] (g : A →ₐ[k] R) (x : R ⊗[k] M),
      pact δ₁ g.toLinearMap (q.baseChange R x) = q.baseChange R (pact δ g.toLinearMap x))
    (h₂ : ∀ (R : Type u) [CommRing R] [Algebra k R] (g : A →ₐ[k] R) (x : R ⊗[k] M),
      pact δ₂ g.toLinearMap (q.baseChange R x) = q.baseChange R (pact δ g.toLinearMap x)) :
    δ₁ = δ₂ := by
  rw [← comodule_hom_iff_points] at h₁ h₂
  exact LinearMap.cancel_right hq |>.mp (h₁.trans h₂.symm)

/-- _lTf_L0yvrU-22019 (6:06:59) [prop] … and exists iff the kernel of `M → M''` goes to `0` in
`M'' ⊗ A` (the quotient is stable); it is then automatically an action. -/
@[buffalo "_lTf_L0yvrU-22019"]
theorem quotient_action_iff {q : M →ₗ[k] N} (hq : Function.Surjective q)
    {δ : M →ₗ[k] M ⊗[k] A} (hδ : IsComodule k A M δ) :
    (∀ x, q x = 0 → q.rTensor A (δ x) = 0) ↔ ∃ δ'' : N →ₗ[k] N ⊗[k] A, IsComodule k A N δ'' ∧
      ∀ (R : Type u) [CommRing R] [Algebra k R] (g : A →ₐ[k] R) (x : R ⊗[k] M),
        pact δ'' g.toLinearMap (q.baseChange R x) = q.baseChange R (pact δ g.toLinearMap x) := by
  constructor
  · intro H
    obtain ⟨δ'', h⟩ : ∃ δ'' : N →ₗ[k] N ⊗[k] A, δ'' ∘ₗ q = q.rTensor A ∘ₗ δ := by
      refine ⟨(LinearMap.ker q).liftQ (q.rTensor A ∘ₗ δ) (fun x hx ↦ H x hx) ∘ₗ
        (q.quotKerEquivOfSurjective hq).symm.toLinearMap, ?_⟩
      ext1 x
      have : (q.quotKerEquivOfSurjective hq).symm (q x) = (LinearMap.ker q).mkQ x := by
        rw [LinearEquiv.symm_apply_eq]
        rfl
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, this]
      rfl
    refine ⟨δ'', ⟨?_, ?_⟩, (comodule_hom_iff_points δ δ'' q).mp h⟩
    · refine LinearMap.cancel_right hq |>.mp ?_
      rw [LinearMap.comp_assoc, LinearMap.comp_assoc, h]
      have e : (TensorProduct.rid k N).toLinearMap ∘ₗ
          (Coalgebra.counit (R := k) (A := A)).lTensor N ∘ₗ q.rTensor A =
            q ∘ₗ (TensorProduct.rid k M).toLinearMap ∘ₗ
              (Coalgebra.counit (R := k) (A := A)).lTensor M := by
        ext m a
        simp
      ext1 x
      have e1 := LinearMap.congr_fun e (δ x)
      have e2 := LinearMap.congr_fun hδ.counit x
      simp only [LinearMap.comp_apply, LinearMap.id_apply] at e1 e2 ⊢
      rw [e1, e2]
    · refine LinearMap.cancel_right hq |>.mp ?_
      have e : (Coalgebra.comul (R := k) (A := A)).lTensor N ∘ₗ q.rTensor A =
          q.rTensor (A ⊗[k] A) ∘ₗ (Coalgebra.comul (R := k) (A := A)).lTensor M := by
        rw [LinearMap.lTensor_comp_rTensor, LinearMap.rTensor_comp_lTensor]
      have e' : (TensorProduct.assoc k N A A).toLinearMap ∘ₗ (q.rTensor A).rTensor A =
          q.rTensor (A ⊗[k] A) ∘ₗ (TensorProduct.assoc k M A A).toLinearMap := by
        ext m a b
        simp
      have e'' : δ''.rTensor A ∘ₗ q.rTensor A = (q.rTensor A).rTensor A ∘ₗ δ.rTensor A := by
        rw [← LinearMap.rTensor_comp, ← LinearMap.rTensor_comp, h]
      ext1 x
      have h1 := LinearMap.congr_fun h x
      have h2 := LinearMap.congr_fun e (δ x)
      have h3 := LinearMap.congr_fun e' (δ.rTensor A (δ x))
      have h4 := LinearMap.congr_fun e'' (δ x)
      have h5 := LinearMap.congr_fun hδ.coassoc x
      simp only [LinearMap.comp_apply] at h1 h2 h3 h4 h5 ⊢
      rw [h1, h2, h5, h4, h3]
  · rintro ⟨δ'', -, h⟩ x hx
    rw [← comodule_hom_iff_points] at h
    have := LinearMap.congr_fun h x
    rw [LinearMap.comp_apply, hx, map_zero] at this
    exact this.symm

end Laws

end Buffalo.Groupes.Part02
