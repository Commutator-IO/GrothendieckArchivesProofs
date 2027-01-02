/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.AlgebraicGeometry.GroupesPart02e
import Grothendieck.Attr

/-!
# Buffalo, algebraic groups, Parts 01 and 02 (f): the functor `Dist(G)` and its modules

Entries `_lTf_L0yvrU-4831`, `-5101`, `-19931`, `-20270` (Part 01), `-26180`, `-26634`, `-27165`,
`-27234`, `-27567` (Part 02) of `docs/buffalo-groupes/index.tex`.

## Main results

* `distActEquiv`, `isComodule_iff_dist`: actions of the algebra functor `Dist(G) = V(A)` on `W(M)`
  are comodules over `A`.
* `bidual_equiv`: `Hom_𝒪(V(M), W(N)) ≃ N ⊗ M`, in particular `W(M)` is the dual of `V(M)`.
* `comoduleEquivModule`: comodules over `A` finitely generated projective = `A^∨`-modules.
* `law_of_dist`: a law on `Dist(X)` compatible with the diagonal comes from a law on `X`.
* `dist_unit_not_unit`: the unit of `Dist(X)` need not be a point of `X`.

## References

* the Buffalo lectures on algebraic groups (1973), video `_lTf_L0yvrU`
-/

@[expose] public section


namespace Buffalo.Groupes.Part02

open TensorProduct WithConv Part01

universe u

variable {k : Type u} [CommRing k] {A M N : Type u} [AddCommGroup M] [Module k M]
  [AddCommGroup N] [Module k N] [AddCommGroup A] [Module k A]

/-! ## Morphisms from `V(A)` to `W(N)` -/

section Bidual

/-- A morphism of `𝒪`-modules `V(A) → W(N)`. -/
@[ext]
structure VWHom (k : Type u) [CommRing k] (A N : Type u) [AddCommGroup A] [Module k A]
    [AddCommGroup N] [Module k N] where
  /-- the component at `R` -/
  app : ∀ (R : Type u) [CommRing R] [Algebra k R], (A →ₗ[k] R) →ₗ[R] R ⊗[k] N
  nat : ∀ (R R' : Type u) [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R']
    (f : R →ₐ[k] R') (s : A →ₗ[k] R),
    app R' (f.toLinearMap ∘ₗ s) = f.toLinearMap.rTensor N (app R s)

theorem ev_natural {R R' : Type u} [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R']
    (f : R →ₐ[k] R') (s : A →ₗ[k] R) (z : N ⊗[k] A) :
    ev N (f.toLinearMap ∘ₗ s) z = f.toLinearMap.rTensor N (ev N s z) := by
  induction z using TensorProduct.inductionOn with
  | tmul n a => simp
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The morphism `s ↦ (id ⊗ s)(z)` attached to `z ∈ N ⊗ A`. -/
noncomputable def VWHom.of (z : N ⊗[k] A) : VWHom k A N where
  app R _ _ :=
    { toFun s := ev N s z
      map_add' s t := by
        induction z using TensorProduct.inductionOn with
        | tmul n a => simp [add_tmul]
        | add x y hx hy => simp only [map_add, hx, hy]; abel
      map_smul' r s := by
        induction z using TensorProduct.inductionOn with
        | tmul n a => simp [TensorProduct.smul_tmul']
        | add x y hx hy => simp only [map_add, hx, hy, RingHom.id_apply, smul_add] }
  nat _ _ _ _ _ _ f s := ev_natural f s z

/-- _lTf_L0yvrU-4831 (1:20:31) [thm] `Hom_𝒪(V(A), W(N)) ≃ N ⊗ A`: a morphism of `𝒪`-modules from
`V(A)` to `W(N)` is the evaluation at a unique element. -/
@[buffalo "_lTf_L0yvrU-4831"]
noncomputable def bidual_equiv : N ⊗[k] A ≃ VWHom k A N where
  toFun := VWHom.of
  invFun φ := TensorProduct.comm k A N ((sqSnd k A).rTensor N (φ.app (Sq k A) (sqInr k A)))
  left_inv z := by
    change TensorProduct.comm k A N ((sqSnd k A).rTensor N (ev N (sqInr k A) z)) = z
    induction z using TensorProduct.inductionOn with
    | tmul n a => simp [sqSnd_inr]
    | add x y hx hy => simp only [map_add, hx, hy]
  right_inv φ := by
    ext R _ _ s
    let s' : A →ₗ[k] Eps k R := eps k R • ((epsInl k R).toLinearMap ∘ₗ s)
    have hs' : ∀ a, s' a = eps k R * epsInl k R (s a) := fun _ ↦ rfl
    have hs : ∀ x y, s' x * s' y = 0 := fun x y ↦ by
      rw [hs', hs', mul_mul_mul_comm, eps_mul_eps, zero_mul]
    have h1 := φ.nat (Sq k A) (Eps k R) (sqLift k A s' hs) (sqInr k A)
    have h2 : (sqLift k A s' hs).toLinearMap ∘ₗ sqInr k A = s' := by
      ext1 n
      exact sqLift_inr k A _ hs n
    have h3 := φ.nat R (Eps k R) (epsInl k R) s
    rw [h2, map_smul, h3] at h1
    have h4 := congrArg ((epsSnd k R).rTensor N) h1
    have h5 : ∀ w : R ⊗[k] N, (epsSnd k R).rTensor N
        (eps k R • (epsInl k R).toLinearMap.rTensor N w) = w := by
      intro w
      induction w using TensorProduct.inductionOn with
      | tmul r n =>
        rw [LinearMap.rTensor_tmul, TensorProduct.smul_tmul', LinearMap.rTensor_tmul, smul_eq_mul,
          AlgHom.toLinearMap_apply, epsSnd_eps_mul]
      | add x y hx hy => rw [map_add, smul_add, map_add, hx, hy]
    rw [h5] at h4
    change ev N s (TensorProduct.comm k A N ((sqSnd k A).rTensor N
      (φ.app (Sq k A) (sqInr k A)))) = _
    rw [h4]
    generalize φ.app (Sq k A) (sqInr k A) = w
    induction w using TensorProduct.inductionOn with
    | tmul x n =>
      rw [LinearMap.rTensor_tmul, TensorProduct.comm_tmul, ev_tmul, LinearMap.rTensor_tmul,
        LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, sqLift_apply, map_add, algebraMap_eps,
        epsSnd_inl, zero_add, hs', epsSnd_eps_mul]
    | add x y hx hy => simp only [map_add, hx, hy]

end Bidual

/-! ## `𝒪`-duality over an arbitrary base -/

section Internal

/-- The value at `A` of the internal `Hom` from `W(M)` to `W(N)`: families of `B`-linear maps
`W(M)(B) → W(N)(B)`, natural in the `A`-algebra `B`. -/
@[ext]
structure WHomOver (k : Type u) [CommRing k] (M N : Type u) [AddCommGroup M] [Module k M]
    [AddCommGroup N] [Module k N] (R : Type u) [CommRing R] [Algebra k R] where
  /-- the component at the `R`-algebra `B` -/
  app : ∀ (B : Type u) [CommRing B] [Algebra k B] [Algebra R B] [IsScalarTower k R B],
    B ⊗[k] M →ₗ[B] B ⊗[k] N
  nat : ∀ (B B' : Type u) [CommRing B] [Algebra k B] [Algebra R B] [IsScalarTower k R B]
    [CommRing B'] [Algebra k B'] [Algebra R B'] [IsScalarTower k R B'] (f : B →ₐ[R] B')
    (x : B ⊗[k] M), app B' ((f.restrictScalars k).toLinearMap.rTensor M x) =
      (f.restrictScalars k).toLinearMap.rTensor N (app B x)

/-- _lTf_L0yvrU-5101 (1:25:01) [prop] The functor `k' ↦ Hom_{k'}(M_{k'}, N_{k'})` is the internal
`Hom_𝒪(W(M), W(N))`: evaluation at `B = R` is a bijection. -/
@[buffalo "_lTf_L0yvrU-5101"]
theorem homW_internal (R : Type u) [CommRing R] [Algebra k R] :
    Function.Bijective fun φ : WHomOver k M N R ↦ φ.app R := by
  have key : ∀ (φ : WHomOver k M N R) (B : Type u) [CommRing B] [Algebra k B] [Algebra R B]
      [IsScalarTower k R B] (m : M), φ.app B (1 ⊗ₜ m) =
        ((Algebra.ofId R B).restrictScalars k).toLinearMap.rTensor N (φ.app R (1 ⊗ₜ m)) := by
    intro φ B _ _ _ _ m
    have := φ.nat R B (Algebra.ofId R B) (1 ⊗ₜ m)
    rwa [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, map_one] at this
  constructor
  · intro φ ψ h
    ext B _ _ _ _ m
    have h' : φ.app R = ψ.app R := h
    change φ.app B (1 ⊗ₜ m) = ψ.app B (1 ⊗ₜ m)
    rw [key φ, key ψ, h']
  · intro g
    let a (B : Type u) [CommRing B] [Algebra k B] [Algebra R B] [IsScalarTower k R B] :
        B ⊗[k] M →ₗ[B] B ⊗[k] N :=
      (((Algebra.ofId R B).restrictScalars k).toLinearMap.rTensor N ∘ₗ g.restrictScalars k ∘ₗ
        TensorProduct.mk k R M 1).liftBaseChange B
    have ha (B : Type u) [CommRing B] [Algebra k B] [Algebra R B] [IsScalarTower k R B] (b : B)
        (m : M) : a B (b ⊗ₜ m) = b •
          ((Algebra.ofId R B).restrictScalars k).toLinearMap.rTensor N (g (1 ⊗ₜ m)) := by
      simp [a]
    refine ⟨⟨fun B _ _ _ _ ↦ a B, ?_⟩, ?_⟩
    · intro B B' _ _ _ _ _ _ _ _ f x
      induction x using TensorProduct.inductionOn with
      | tmul b m =>
        rw [LinearMap.rTensor_tmul, ha, ha]
        generalize g (1 ⊗ₜ[k] m) = w
        induction w using TensorProduct.inductionOn with
        | tmul r n => simp [TensorProduct.smul_tmul']
        | add x y hx hy => simp only [map_add, smul_add, hx, hy]
      | add x y hx hy => simp only [map_add, hx, hy]
    · change a R = g
      ext m
      change a R (1 ⊗ₜ m) = _
      rw [ha, one_smul]
      have : ((Algebra.ofId R R).restrictScalars k).toLinearMap = LinearMap.id := rfl
      rw [this, LinearMap.rTensor_id]
      rfl

end Internal

/-! ## Actions of `Dist(G)` on `W(M)` -/

section DistAct

/-- An `𝒪`-bilinear morphism `V(A) × W(M) → W(N)`. -/
@[ext]
structure DistAct (k : Type u) [CommRing k] (A M N : Type u) [AddCommGroup M] [Module k M]
    [AddCommGroup N] [Module k N] [AddCommGroup A] [Module k A] where
  /-- the component at `R` -/
  app : ∀ (R : Type u) [CommRing R] [Algebra k R], (A →ₗ[k] R) →ₗ[R] (R ⊗[k] M →ₗ[R] R ⊗[k] N)
  nat : ∀ (R R' : Type u) [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R']
    (f : R →ₐ[k] R') (s : A →ₗ[k] R) (x : R ⊗[k] M),
    app R' (f.toLinearMap ∘ₗ s) (f.toLinearMap.rTensor M x) = f.toLinearMap.rTensor N (app R s x)

/-- _lTf_L0yvrU-27567 (7:39:27) [prop] `𝒪`-bilinear morphisms `V(A) × W(M) → W(N)` are the linear
maps `δ : M → N ⊗ A`, through `s · m = (id ⊗ s)(δ m)`. -/
@[buffalo "_lTf_L0yvrU-27567"]
theorem distAct_exists_unique (φ : DistAct k A M N) :
    ∃! δ : M →ₗ[k] N ⊗[k] A, ∀ (R : Type u) [CommRing R] [Algebra k R] (s : A →ₗ[k] R),
      φ.app R s = pact δ s := by
  let ψ (m : M) : VWHom k A N :=
    { app := fun R _ _ ↦ LinearMap.applyₗ (R := R) (1 ⊗ₜ[k] m) ∘ₗ φ.app R
      nat := fun R R' _ _ _ _ f s ↦ by
        have := φ.nat R R' f s (1 ⊗ₜ m)
        rwa [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, map_one] at this }
  have hψ : ∀ (m : M) (R : Type u) [CommRing R] [Algebra k R] (s : A →ₗ[k] R),
      ev N s (bidual_equiv.symm (ψ m)) = φ.app R s (1 ⊗ₜ m) := fun m R _ _ s ↦
    congrArg (fun θ : VWHom k A N ↦ θ.app R s) (bidual_equiv.apply_symm_apply (ψ m))
  have hinj : ∀ z z' : N ⊗[k] A, (∀ (R : Type u) [CommRing R] [Algebra k R] (s : A →ₗ[k] R),
      ev N s z = ev N s z') → z = z' := fun z z' h ↦ bidual_equiv.injective
    (VWHom.ext (funext fun R ↦ funext fun _ ↦ funext fun _ ↦ LinearMap.ext fun s ↦ h R s))
  refine ⟨{ toFun := fun m ↦ bidual_equiv.symm (ψ m), map_add' := ?_, map_smul' := ?_ }, ?_, ?_⟩
  · intro m m'
    refine hinj _ _ fun R _ _ s ↦ ?_
    rw [map_add, hψ, hψ, hψ, tmul_add, map_add]
  · intro c m
    refine hinj _ _ fun R _ _ s ↦ ?_
    rw [RingHom.id_apply, map_smul, hψ, hψ, tmul_smul, ← algebraMap_smul R c (1 ⊗ₜ[k] m),
      map_smul, algebraMap_smul]
  · intro R _ _ s
    refine pact_ext fun m ↦ ?_
    rw [pact_tmul, one_smul]
    exact (hψ m R s).symm
  · intro δ' h
    ext1 m
    refine hinj _ _ fun R _ _ s ↦ ?_
    refine Eq.trans ?_ (hψ m R s).symm
    rw [h R s, pact_tmul, one_smul]

/-- _lTf_L0yvrU-27567 (7:39:27) [prop] Let `δ : M → M ⊗ A`, `A` the coalgebra of a monoid `G`.
Then `δ` is a comodule structure (an action of `G` on `M`) iff `s · x = (id ⊗ s) δ(x)` makes
`W(M)` a left module over the algebra functor `Dist(G) = V(A)`. -/
@[buffalo "_lTf_L0yvrU-27567"]
theorem isComodule_iff_dist [Coalgebra k A] (δ : M →ₗ[k] M ⊗[k] A) :
    IsComodule k A M δ ↔ ∀ (R : Type u) [CommRing R] [Algebra k R],
      (∀ x : R ⊗[k] M, pact δ (1 : WithConv (A →ₗ[k] R)).ofConv x = x) ∧
      ∀ (s t : WithConv (A →ₗ[k] R)) (x : R ⊗[k] M),
        pact δ s.ofConv (pact δ t.ofConv x) = pact δ (s * t).ofConv x := by
  have hone : ∀ (R : Type u) [CommRing R] [Algebra k R] (m : M),
      pact δ (1 : WithConv (A →ₗ[k] R)).ofConv (1 ⊗ₜ m) =
        (1 : R) ⊗ₜ TensorProduct.rid k M
          ((Coalgebra.counit (R := k) (A := A)).lTensor M (δ m)) := by
    intro R _ _ m
    rw [pact_tmul, one_smul]
    generalize δ m = z
    induction z using TensorProduct.inductionOn with
    | tmul n a =>
      rw [ev_tmul, LinearMap.lTensor_tmul, TensorProduct.rid_tmul, ← TensorProduct.smul_tmul]
      congr 1
      exact Algebra.algebraMap_eq_smul_one _
    | add x y hx hy => rw [map_add, hx, hy, map_add, map_add, tmul_add]
  have hmul : ∀ (R : Type u) [CommRing R] [Algebra k R] (s t : WithConv (A →ₗ[k] R)) (m : M),
      pact δ (s * t).ofConv (1 ⊗ₜ m) = ev M (mulBox s.ofConv t.ofConv)
        ((Coalgebra.comul (R := k) (A := A)).lTensor M (δ m)) := fun R _ _ s t m ↦
    pact_mul Coalgebra.comul δ s.ofConv t.ofConv m
  constructor
  · intro H R _ _
    constructor
    · intro x
      refine LinearMap.congr_fun (g := LinearMap.id) (pact_ext fun m ↦ ?_) x
      rw [hone]
      exact congrArg _ (LinearMap.congr_fun H.counit m)
    · intro s t x
      refine LinearMap.congr_fun (f := pact δ s.ofConv ∘ₗ pact δ t.ofConv)
        (pact_ext fun m ↦ ?_) x
      rw [LinearMap.comp_apply, pact_pact, hmul]
      exact congrArg _ (LinearMap.congr_fun H.coassoc m).symm
  · intro H
    constructor
    · ext m
      have h1 := (H k).1 (1 ⊗ₜ m)
      rw [hone] at h1
      simpa using congrArg (TensorProduct.lid k M) h1
    · ext1 m
      have h1 := (H (Sq k A ⊗[k] Sq k A)).2
        (toConv (Algebra.TensorProduct.includeLeft.toLinearMap ∘ₗ sqInr k A))
        (toConv (Algebra.TensorProduct.includeRight.toLinearMap ∘ₗ sqInr k A)) (1 ⊗ₜ m)
      rw [pact_pact, hmul] at h1
      have h2 : (TensorProduct.comm k (A ⊗[k] A) M).toLinearMap ∘ₗ
          (TensorProduct.map (sqSnd k A) (sqSnd k A)).rTensor M ∘ₗ
          ev M (mulBox (Algebra.TensorProduct.includeLeft.toLinearMap ∘ₗ sqInr k A)
            (Algebra.TensorProduct.includeRight.toLinearMap ∘ₗ sqInr k A)) = LinearMap.id := by
        ext m a b
        simp [sqSnd_inr]
      have h3 := congrArg ((TensorProduct.comm k (A ⊗[k] A) M).toLinearMap ∘ₗ
          (TensorProduct.map (sqSnd k A) (sqSnd k A)).rTensor M) h1
      have h4 := fun z ↦ LinearMap.congr_fun h2 z
      simp only [LinearMap.comp_apply, LinearMap.id_apply] at h3 h4
      exact ((h4 _).symm.trans (h3.trans (h4 _))).symm

end DistAct

/-! ## Comodules and modules over `H = A^∨` -/

section DualModule

variable [Coalgebra k A]

/-- _lTf_L0yvrU-19931 (5:32:11) [prop] A comodule `M` over `A` is a left module over the algebra
`H = A^∨` (convolution product), `s ∈ H` acting by `(id ⊗ s) ∘ δ`. -/
@[buffalo "_lTf_L0yvrU-19931"]
noncomputable abbrev dualModule {δ : M →ₗ[k] M ⊗[k] A} (hδ : IsComodule k A M δ) :
    Module (WithConv (A →ₗ[k] k)) M where
  smul s x := act δ s.ofConv x
  one_smul x := by
    change act δ (1 : WithConv (A →ₗ[k] k)).ofConv x = x
    exact act_counit hδ x
  mul_smul s t x := (act_act hδ s.ofConv t.ofConv x).symm
  smul_zero s := map_zero _
  smul_add s := map_add _
  add_smul s t x := by
    change act δ (s.ofConv + t.ofConv) x = act δ s.ofConv x + act δ t.ofConv x
    simp only [act, LinearMap.comp_apply, LinearMap.lTensor_add, LinearMap.add_apply, map_add]
  zero_smul x := by
    change act δ (0 : A →ₗ[k] k) x = 0
    simp [act]

/-- The same structure as a morphism of `k`-algebras `H → End_k(M)`. -/
noncomputable def dualHom {δ : M →ₗ[k] M ⊗[k] A} (hδ : IsComodule k A M δ) :
    WithConv (A →ₗ[k] k) →ₐ[k] Module.End k M :=
  AlgHom.ofLinearMap
    { toFun s := act δ s.ofConv
      map_add' s t := by
        change act δ (s.ofConv + t.ofConv) = _
        simp only [act, LinearMap.lTensor_add, LinearMap.add_comp, LinearMap.comp_add]
      map_smul' c s := by
        change act δ (c • s.ofConv) = _
        simp only [act, LinearMap.lTensor_smul, LinearMap.smul_comp, LinearMap.comp_smul]
        rfl }
    (LinearMap.ext fun x ↦ act_counit hδ x)
    (fun s t ↦ LinearMap.ext fun x ↦ (act_act hδ s.ofConv t.ofConv x).symm)

theorem dualHom_apply {δ : M →ₗ[k] M ⊗[k] A} (hδ : IsComodule k A M δ)
    (s : WithConv (A →ₗ[k] k)) (x : M) : dualHom hδ s x = act δ s.ofConv x := rfl

omit [Coalgebra k A] in
/-- Forms `s ⊠ t` separate the elements of `M ⊗ (A ⊗ A)` for `A` projective. -/
theorem eq_of_forall_forms [Module.Projective k A] {z z' : M ⊗[k] (A ⊗[k] A)}
    (h : ∀ s t : A →ₗ[k] k, TensorProduct.rid k M ((mulBox s t).lTensor M z) =
      TensorProduct.rid k M ((mulBox s t).lTensor M z')) : z = z' := by
  rw [← sub_eq_zero]
  apply (TensorProduct.assoc k M A A).symm.injective
  rw [map_zero]
  refine eq_zero_of_forall_form _ fun t ↦ eq_zero_of_forall_form _ fun s ↦ ?_
  have key : ∀ w : M ⊗[k] (A ⊗[k] A), TensorProduct.rid k M (s.lTensor M
      (TensorProduct.rid k (M ⊗[k] A) (t.lTensor (M ⊗[k] A)
        ((TensorProduct.assoc k M A A).symm w)))) =
      TensorProduct.rid k M ((mulBox s t).lTensor M w) := by
    have : (TensorProduct.rid k M).toLinearMap ∘ₗ s.lTensor M ∘ₗ
        (TensorProduct.rid k (M ⊗[k] A)).toLinearMap ∘ₗ t.lTensor (M ⊗[k] A) ∘ₗ
          (TensorProduct.assoc k M A A).symm.toLinearMap =
        (TensorProduct.rid k M).toLinearMap ∘ₗ (mulBox s t).lTensor M := by
      ext m a b
      simp [smul_smul, mul_comm]
    exact fun w ↦ LinearMap.congr_fun this w
  rw [key, map_sub, map_sub, h, sub_self]

/-- For `A` projective, `δ : M → M ⊗ A` is a comodule structure as soon as `s · x = (id ⊗ s) δ(x)`
satisfies the axioms of a module over `H = A^∨`. -/
theorem isComodule_iff_act [Module.Projective k A] (δ : M →ₗ[k] M ⊗[k] A) :
    IsComodule k A M δ ↔ (∀ x, act δ (1 : WithConv (A →ₗ[k] k)).ofConv x = x) ∧
      ∀ (s t : WithConv (A →ₗ[k] k)) (x : M),
        act δ s.ofConv (act δ t.ofConv x) = act δ (s * t).ofConv x := by
  refine ⟨fun h ↦ ⟨act_counit h, fun s t ↦ act_act h _ _⟩, fun ⟨h1, h2⟩ ↦
    ⟨LinearMap.ext h1, LinearMap.ext fun x ↦ eq_of_forall_forms fun s t ↦ ?_⟩⟩
  have h := h2 (toConv s) (toConv t) x
  have e1 : ∀ z : M ⊗[k] A, act δ s (TensorProduct.rid k M (t.lTensor M z)) =
      TensorProduct.rid k M ((mulBox s t).lTensor M
        (TensorProduct.assoc k M A A (δ.rTensor A z))) := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul m a =>
      simp only [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, map_smul, LinearMap.rTensor_tmul]
      simp only [act, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
      generalize δ m = w
      induction w using TensorProduct.inductionOn with
      | tmul p b => simp [smul_smul, mul_comm]
      | add x y hx hy => simp only [map_add, smul_add, hx, hy, add_tmul]
    | add x y hx hy => simp only [map_add, hx, hy]
  have e2 : act δ (toConv s * toConv t).ofConv x = TensorProduct.rid k M ((mulBox s t).lTensor M
      ((Coalgebra.comul (R := k) (A := A)).lTensor M (δ x))) := by
    rw [← LinearMap.comp_apply (LinearMap.lTensor M (mulBox s t)), ← LinearMap.lTensor_comp]
    rfl
  rw [e2] at h
  exact h.symm.trans (e1 (δ x))

/-- _lTf_L0yvrU-20270 (5:37:50) [prop] If `A` is finitely generated projective, the comodule
structures on the `k`-module `M` correspond bijectively to the left `H`-module structures on `M`,
`H = A^∨` (morphisms of `k`-algebras `H → End_k(M)`). -/
@[buffalo "_lTf_L0yvrU-20270"]
theorem dualHom_bijective [Module.Finite k A] [Module.Projective k A] :
    Function.Bijective fun d : {δ : M →ₗ[k] M ⊗[k] A // IsComodule k A M δ} ↦
      dualHom d.property := by
  constructor
  · rintro ⟨δ, hδ⟩ ⟨δ', hδ'⟩ h
    ext1
    ext1 x
    change δ x = δ' x
    rw [← sub_eq_zero]
    refine eq_zero_of_forall_form _ fun s ↦ ?_
    have := LinearMap.congr_fun (DFunLike.congr_fun h (toConv s)) x
    rw [map_sub, map_sub, sub_eq_zero]
    exact this
  · intro a
    obtain ⟨n, f, g, -, -, hfg⟩ := Module.Finite.exists_comp_eq_id_of_projective k A
    let c : Fin n → A := fun i ↦ f (Pi.single i 1)
    let φ : Fin n → A →ₗ[k] k := fun i ↦ LinearMap.proj i ∘ₗ g
    have hc : ∀ s : A →ₗ[k] k, ∑ i, s (c i) • φ i = s := by
      intro s
      ext y
      have h1 : f (g y) = y := LinearMap.congr_fun hfg y
      conv_rhs => rw [← h1, ← Finset.univ_sum_single (g y), map_sum, map_sum]
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have : (Pi.single i (g y i) : Fin n → k) = g y i • Pi.single i 1 := by
        rw [← Pi.single_smul, smul_eq_mul, mul_one]
      rw [this, map_smul, map_smul, smul_eq_mul, mul_comm]
      rfl
    let δ : M →ₗ[k] M ⊗[k] A :=
      ∑ i, (TensorProduct.mk k M A).flip (c i) ∘ₗ a (toConv (φ i))
    have hδ : ∀ (s : A →ₗ[k] k) (x : M), act δ s x = a (toConv s) x := by
      intro s x
      conv_rhs => rw [← hc s]
      simp only [toConv_sum, toConv_smul, map_sum, map_smul, LinearMap.sum_apply,
        LinearMap.smul_apply]
      simp [act, δ]
    have hcom : IsComodule k A M δ := (isComodule_iff_act δ).mpr
      ⟨fun x ↦ by rw [hδ, toConv_ofConv, map_one]; rfl,
        fun s t x ↦ by rw [hδ, hδ, hδ, toConv_ofConv, toConv_ofConv, toConv_ofConv, map_mul]; rfl⟩
    exact ⟨⟨δ, hcom⟩, AlgHom.ext fun s ↦ LinearMap.ext fun x ↦ hδ s.ofConv x⟩

end DualModule

/-! ## Laws on `Dist(X)` -/

section DistLaw

variable {B P : Type u} [AddCommGroup B] [Module k B] [AddCommGroup P] [Module k P]

/-- _lTf_L0yvrU-26180 (7:16:20) [prop] Universal property of `Dist(X × Y)`: every `𝒪`-bilinear
pairing `V(A) × V(B) → V(N)` is `(u, v) ↦ (u ⊠ v) ∘ φ` for a unique `φ : N → A ⊗ B`; so
`(u, v) ↦ u ⊠ v` is the universal pairing. -/
@[buffalo "_lTf_L0yvrU-26180"]
theorem pairing_exists_unique (φ : VBil k A B N) :
    ∃! f : N →ₗ[k] A ⊗[k] B, ∀ (R : Type u) [CommRing R] [Algebra k R],
      φ.app R = pairingOf R f := by
  refine ⟨VBil_equiv.symm φ, fun R _ _ ↦ ?_, fun f hf ↦ ?_⟩
  · conv_lhs => rw [← VBil_equiv.apply_symm_apply φ]
    rfl
  · rw [Equiv.eq_symm_apply]
    refine VBil.ext (funext fun R ↦ funext fun _ ↦ funext fun _ ↦ ?_)
    rw [hf R]
    rfl

/-- _lTf_L0yvrU-26180 (7:16:20) [prop] `⊠` is functorial in `X` and `Y`:
`(u ∘ f) ⊠ (v ∘ g) = (u ⊠ v) ∘ (f ⊗ g)`. -/
@[buffalo "_lTf_L0yvrU-26180"]
theorem boxtimes_map (R : Type u) [CommRing R] [Algebra k R] (f : M →ₗ[k] A) (g : N →ₗ[k] B)
    (u : A →ₗ[k] R) (v : B →ₗ[k] R) :
    boxtimes R (distMap R f u) (distMap R g v) =
      distMap R (TensorProduct.map f g) (boxtimes R u v) := by
  ext x y
  rfl

/-- _lTf_L0yvrU-26634 (7:23:54) [prop] Every morphism of `𝒪`-modules `V(A) → V(A) ⊠ V(A)`, that is
`V(A) → V(A ⊗ A)`, is `u ↦ u ∘ μ` for a unique `μ : A ⊗ A → A`, and every morphism `V(A) → 𝒪` is
the evaluation at a unique `e ∈ A`; `μ` is associative with unit `e` iff the first one is
coassociative with counit the second. So the coalgebra structures on `V(A)` are the algebra
structures on `A`. -/
@[buffalo "_lTf_L0yvrU-26634"]
theorem coalgebra_on_V (δ : VHom k (A ⊗[k] A) A) (ε : VHom k k A) :
    ∃! p : (A ⊗[k] A →ₗ[k] A) × A,
      (∀ (R : Type u) [CommRing R] [Algebra k R] (u : A →ₗ[k] R), δ.app R u = u ∘ₗ p.1) ∧
      ∀ (R : Type u) [CommRing R] [Algebra k R] (u : A →ₗ[k] R), ε.app R u 1 = u p.2 := by
  refine ⟨(δ.toLin, ε.toLin 1), ⟨fun R _ _ u ↦ ?_, fun R _ _ u ↦ ?_⟩, ?_⟩
  · conv_lhs => rw [← V_full δ]
    rfl
  · conv_lhs => rw [← V_full ε]
    rfl
  · rintro ⟨μ, e⟩ ⟨h1, h2⟩
    have e1 : V_map k μ = δ := by
      ext R _ _ u x
      rw [h1]
      rfl
    have e2 : V_map k (LinearMap.toSpanSingleton k A e) = ε := by
      ext R _ _ u
      rw [h2]
      change u (LinearMap.toSpanSingleton k A e 1) = _
      rw [LinearMap.toSpanSingleton_apply, one_smul]
    refine Prod.ext ?_ ?_
    · rw [← e1]
      rfl
    · rw [← e2]
      change e = LinearMap.toSpanSingleton k A e 1
      rw [LinearMap.toSpanSingleton_apply, one_smul]

/-- The laws themselves, for `μ` and `e` as in `coalgebra_on_V`. -/
theorem coalgebra_on_V_laws (μ : A ⊗[k] A →ₗ[k] A) (e : A) :
    (μ ∘ₗ μ.rTensor A = μ ∘ₗ μ.lTensor A ∘ₗ (TensorProduct.assoc k A A A).toLinearMap ↔
      ∀ (R : Type u) [CommRing R] [Algebra k R] (u : A →ₗ[k] R),
        u ∘ₗ μ ∘ₗ μ.rTensor A =
          u ∘ₗ μ ∘ₗ μ.lTensor A ∘ₗ (TensorProduct.assoc k A A A).toLinearMap) ∧
    (μ ∘ₗ TensorProduct.mk k A A e = LinearMap.id ↔ ∀ (R : Type u) [CommRing R] [Algebra k R]
      (u : A →ₗ[k] R), u ∘ₗ μ ∘ₗ TensorProduct.mk k A A e = u) ∧
    (μ ∘ₗ (TensorProduct.mk k A A).flip e = LinearMap.id ↔ ∀ (R : Type u) [CommRing R]
      [Algebra k R] (u : A →ₗ[k] R), u ∘ₗ μ ∘ₗ (TensorProduct.mk k A A).flip e = u) :=
  ⟨assoc_iff_coassoc μ, unit_iff_counit μ e, fun h R _ _ u ↦ by rw [h, LinearMap.comp_id],
    fun h ↦ V_separates fun R _ _ u ↦ by rw [h, LinearMap.comp_id]⟩

end DistLaw

/-! ## Laws on `X` and laws on `Dist(X)` -/

section LawOfDist

variable {H : Type u} [CommRing H]

/-- _lTf_L0yvrU-27165 (7:32:45) [prop] The law of `Dist(G)` is compatible with the diagonal
`δ : Dist(G) → Dist(G × G)`: `δ(u ⋆ v) = δ(u) ⋆ δ(v)`, the product on the right being that of the
monoid `G × G`. -/
@[buffalo "_lTf_L0yvrU-27165"]
theorem diag_conv [Bialgebra k H] (R : Type u) [CommRing R] [Algebra k R]
    (u v : WithConv (H →ₗ[k] R)) :
    diag R (u * v).ofConv = (toConv (diag R u.ofConv) * toConv (diag R v.ofConv)).ofConv :=
  LinearMap.convMul_comp_coalgHom_distrib u v (Bialgebra.mulCoalgHom k H)

variable [Algebra k H]

/-- The law on `Dist(X × X)` attached to a law `φ` on `Dist(X)`:
`(a ⊠ b) (c ⊠ d) = (a c) ⊠ (b d)` (`VBil.sq_boxtimes`). -/
noncomputable def VBil.sq (φ : VBil k H H H) : VBil k (H ⊗[k] H) (H ⊗[k] H) (H ⊗[k] H) :=
  VBil.ofLin ((TensorProduct.tensorTensorTensorComm k H H H H).toLinearMap ∘ₗ
    TensorProduct.map φ.toLin φ.toLin)

theorem VBil.app_eq (φ : VBil k H H H) (R : Type u) [CommRing R] [Algebra k R] (u v : H →ₗ[k] R) :
    φ.app R u v = mulBox u v ∘ₗ φ.toLin := by
  conv_lhs => rw [← VBil.ofLin_toLin φ]
  rfl

theorem VBil.sq_boxtimes (φ : VBil k H H H) (R : Type u) [CommRing R] [Algebra k R]
    (a b c d : H →ₗ[k] R) : (VBil.sq φ).app R (boxtimes R a b) (boxtimes R c d) =
      boxtimes R (φ.app R a c) (φ.app R b d) := by
  rw [VBil.app_eq φ, VBil.app_eq φ]
  ext x y
  change mulBox (boxtimes R a b) (boxtimes R c d) (TensorProduct.tensorTensorTensorComm k H H H H
    (φ.toLin x ⊗ₜ φ.toLin y)) = mulBox a c (φ.toLin x) * mulBox b d (φ.toLin y)
  generalize φ.toLin x = z
  generalize φ.toLin y = w
  induction z using TensorProduct.inductionOn with
  | tmul p q =>
    induction w using TensorProduct.inductionOn with
    | tmul r s => simp [mul_mul_mul_comm]
    | add z w hz hw => simp only [tmul_add, map_add, mul_add, hz, hw]
  | add z w hz hw => simp only [add_tmul, map_add, add_mul, hz, hw]

/-- _lTf_L0yvrU-27234 (7:33:54) [prop] A law on `Dist(X)`, `X = Spec H`, compatible with the
diagonal `δ` and with the augmentation `u ↦ u(1)` comes from a unique law on `X`: an algebra
homomorphism `π : H → H ⊗ H` with `u ⋆ v = (u ⊠ v) ∘ π`. -/
@[buffalo "_lTf_L0yvrU-27234"]
theorem law_of_dist (φ : VBil k H H H)
    (hδ : ∀ (R : Type u) [CommRing R] [Algebra k R] (u v : H →ₗ[k] R),
      diag R (φ.app R u v) = (VBil.sq φ).app R (diag R u) (diag R v))
    (hε : ∀ (R : Type u) [CommRing R] [Algebra k R] (u v : H →ₗ[k] R),
      φ.app R u v 1 = u 1 * v 1) :
    ∃! π : H →ₐ[k] H ⊗[k] H, ∀ (R : Type u) [CommRing R] [Algebra k R] (u v : H →ₗ[k] R),
      φ.app R u v = boxtimes R u v ∘ₗ π.toLinearMap := by
  have h1 : φ.toLin 1 = 1 := by
    refine tensor_ext₂ fun R _ _ u v ↦ ?_
    have := hε R u v
    rw [VBil.app_eq φ] at this
    exact this
  have h2 : ∀ x y, φ.toLin (x * y) = φ.toLin x * φ.toLin y := by
    intro x y
    refine tensor_ext₂ fun R _ _ u v ↦ ?_
    have := LinearMap.congr_fun (hδ R u v) (x ⊗ₜ y)
    rw [VBil.app_eq φ] at this
    refine Eq.trans this ?_
    change mulBox (diag R u) (diag R v) (TensorProduct.tensorTensorTensorComm k H H H H
      (φ.toLin x ⊗ₜ φ.toLin y)) = _
    generalize φ.toLin x = z
    generalize φ.toLin y = w
    induction z using TensorProduct.inductionOn with
    | tmul p q =>
      induction w using TensorProduct.inductionOn with
      | tmul r s => simp [diag]
      | add z w hz hw => simp only [tmul_add, map_add, mul_add, hz, hw]
    | add z w hz hw => simp only [add_tmul, map_add, add_mul, hz, hw]
  refine ⟨AlgHom.ofLinearMap φ.toLin h1 h2, fun R _ _ u v ↦ VBil.app_eq φ R u v, fun π hπ ↦ ?_⟩
  ext1 x
  refine tensor_ext₂ fun R _ _ u v ↦ ?_
  have := LinearMap.congr_fun ((hπ R u v).symm.trans (VBil.app_eq φ R u v)) x
  exact this

/-- The law on the points of `X = Spec H` attached to `π : H → H ⊗ H`. -/
noncomputable def ptMul (π : H →ₐ[k] H ⊗[k] H) {R : Type u} [CommRing R] [Algebra k R]
    (f g : H →ₐ[k] R) : H →ₐ[k] R :=
  (Algebra.TensorProduct.lift f g fun _ _ ↦ Commute.all _ _).comp π

theorem ptMul_toLinearMap (π : H →ₐ[k] H ⊗[k] H) {R : Type u} [CommRing R] [Algebra k R]
    (f g : H →ₐ[k] R) : (ptMul π f g).toLinearMap =
      (VBil.ofLin π.toLinearMap).app R f.toLinearMap g.toLinearMap := by
  have : (Algebra.TensorProduct.lift f g fun _ _ ↦ Commute.all _ _).toLinearMap =
      mulBox f.toLinearMap g.toLinearMap := by
    ext x y
    simp
  exact congrArg (fun l ↦ l ∘ₗ π.toLinearMap) this

/-- _lTf_L0yvrU-27234 (7:33:54) [prop] The law on `X` is associative iff the law on `Dist(X)`
is. -/
@[buffalo "_lTf_L0yvrU-27234"]
theorem law_assoc_iff (π : H →ₐ[k] H ⊗[k] H) :
    (∀ (R : Type u) [CommRing R] [Algebra k R] (f g h : H →ₐ[k] R),
      ptMul π (ptMul π f g) h = ptMul π f (ptMul π g h)) ↔
    ∀ (R : Type u) [CommRing R] [Algebra k R] (u v w : H →ₗ[k] R),
      (VBil.ofLin π.toLinearMap).app R ((VBil.ofLin π.toLinearMap).app R u v) w =
        (VBil.ofLin π.toLinearMap).app R u ((VBil.ofLin π.toLinearMap).app R v w) := by
  constructor
  · intro H1
    refine (coassoc_iff _ _).mp ?_
    ext1 x
    let i₁ : H →ₐ[k] H ⊗[k] (H ⊗[k] H) := Algebra.TensorProduct.includeLeft
    let i₂ : H →ₐ[k] H ⊗[k] (H ⊗[k] H) :=
      Algebra.TensorProduct.includeRight.comp Algebra.TensorProduct.includeLeft
    let i₃ : H →ₐ[k] H ⊗[k] (H ⊗[k] H) :=
      Algebra.TensorProduct.includeRight.comp Algebra.TensorProduct.includeRight
    have hid : mulBox i₁.toLinearMap (mulBox i₂.toLinearMap i₃.toLinearMap) = LinearMap.id := by
      ext a b c
      simp [i₁, i₂, i₃]
    have h := congrArg AlgHom.toLinearMap (H1 _ i₁ i₂ i₃)
    simp only [ptMul_toLinearMap] at h
    have h' := LinearMap.congr_fun h x
    have e1 : (VBil.ofLin π.toLinearMap).app _ ((VBil.ofLin π.toLinearMap).app _
        i₁.toLinearMap i₂.toLinearMap) i₃.toLinearMap =
        mulBox i₁.toLinearMap (mulBox i₂.toLinearMap i₃.toLinearMap) ∘ₗ
          ((TensorProduct.assoc k H H H).toLinearMap ∘ₗ π.toLinearMap.rTensor H ∘ₗ
            π.toLinearMap) := by
      change mulBox (mulBox _ _ ∘ₗ π.toLinearMap) _ ∘ₗ π.toLinearMap = _
      rw [mulBox_comp_left, ← mulBox_assoc]
      rfl
    have e2 : (VBil.ofLin π.toLinearMap).app _ i₁.toLinearMap ((VBil.ofLin π.toLinearMap).app _
        i₂.toLinearMap i₃.toLinearMap) =
        mulBox i₁.toLinearMap (mulBox i₂.toLinearMap i₃.toLinearMap) ∘ₗ
          (π.toLinearMap.lTensor H ∘ₗ π.toLinearMap) := by
      change mulBox _ (mulBox _ _ ∘ₗ π.toLinearMap) ∘ₗ π.toLinearMap = _
      rw [mulBox_comp_right]
      rfl
    rw [e1, e2, hid, LinearMap.id_comp, LinearMap.id_comp] at h'
    exact h'.symm
  · intro H1 R _ _ f g h
    apply AlgHom.toLinearMap_injective
    simp only [ptMul_toLinearMap]
    exact H1 R _ _ _

/-- _lTf_L0yvrU-27234 (7:33:54) [prop] The law on `X` is commutative iff the law on `Dist(X)`
is. -/
@[buffalo "_lTf_L0yvrU-27234"]
theorem law_comm_iff (π : H →ₐ[k] H ⊗[k] H) :
    (∀ (R : Type u) [CommRing R] [Algebra k R] (f g : H →ₐ[k] R), ptMul π f g = ptMul π g f) ↔
    ∀ (R : Type u) [CommRing R] [Algebra k R] (u v : H →ₗ[k] R),
      (VBil.ofLin π.toLinearMap).app R u v = (VBil.ofLin π.toLinearMap).app R v u := by
  constructor
  · intro H1 R _ _ u v
    let i₁ : H →ₐ[k] H ⊗[k] H := Algebra.TensorProduct.includeLeft
    let i₂ : H →ₐ[k] H ⊗[k] H := Algebra.TensorProduct.includeRight
    have h := congrArg AlgHom.toLinearMap (H1 _ i₁ i₂)
    rw [ptMul_toLinearMap, ptMul_toLinearMap] at h
    have h1 : mulBox i₁.toLinearMap i₂.toLinearMap = LinearMap.id := by
      ext a b
      simp [i₁, i₂]
    have h2 : mulBox i₂.toLinearMap i₁.toLinearMap = (TensorProduct.comm k H H).toLinearMap := by
      ext a b
      simp [i₁, i₂]
    have h3 : π.toLinearMap = (TensorProduct.comm k H H).toLinearMap ∘ₗ π.toLinearMap := by
      rw [← h2, ← LinearMap.id_comp π.toLinearMap, ← h1]
      rw [h1, LinearMap.id_comp]
      rw [← LinearMap.id_comp π.toLinearMap, ← h1]
      exact h.trans (by rw [h1, LinearMap.id_comp]; rfl)
    have h4 : mulBox v u = mulBox u v ∘ₗ (TensorProduct.comm k H H).toLinearMap := by
      ext a b
      simp [mul_comm]
    change mulBox u v ∘ₗ π.toLinearMap = mulBox v u ∘ₗ π.toLinearMap
    rw [h4, LinearMap.comp_assoc, ← h3]
  · intro H1 R _ _ f g
    apply AlgHom.toLinearMap_injective
    rw [ptMul_toLinearMap, ptMul_toLinearMap]
    exact H1 R _ _

/-- _lTf_L0yvrU-27234 (7:33:54) [prop] A point `e ∈ X(k)` is a two-sided unit for the law on `X`
iff it is one for the law on `Dist(X)`. (The unit of `Dist(X)` must be assumed to be a point, see
`dist_unit_not_unit`.) -/
@[buffalo "_lTf_L0yvrU-27234"]
theorem law_unit_iff (π : H →ₐ[k] H ⊗[k] H) (e : H →ₐ[k] k) :
    (∀ (R : Type u) [CommRing R] [Algebra k R] (f : H →ₐ[k] R),
      ptMul π ((Algebra.ofId k R).comp e) f = f ∧ ptMul π f ((Algebra.ofId k R).comp e) = f) ↔
    ∀ (R : Type u) [CommRing R] [Algebra k R] (u : H →ₗ[k] R),
      (VBil.ofLin π.toLinearMap).app R (Algebra.linearMap k R ∘ₗ e.toLinearMap) u = u ∧
        (VBil.ofLin π.toLinearMap).app R u (Algebra.linearMap k R ∘ₗ e.toLinearMap) = u := by
  constructor
  · intro H1
    obtain ⟨h1, h2⟩ := H1 H (AlgHom.id k H)
    have h1' := congrArg AlgHom.toLinearMap h1
    have h2' := congrArg AlgHom.toLinearMap h2
    rw [ptMul_toLinearMap] at h1' h2'
    have e1 : (TensorProduct.lid k H).toLinearMap ∘ₗ e.toLinearMap.rTensor H ∘ₗ π.toLinearMap =
        LinearMap.id := by
      rw [← LinearMap.comp_assoc]
      refine Eq.trans (congrArg (fun l ↦ l ∘ₗ π.toLinearMap) ?_) h1'
      ext a b
      simp [Algebra.smul_def]
    have e2 : (TensorProduct.rid k H).toLinearMap ∘ₗ e.toLinearMap.lTensor H ∘ₗ π.toLinearMap =
        LinearMap.id := by
      rw [← LinearMap.comp_assoc]
      refine Eq.trans (congrArg (fun l ↦ l ∘ₗ π.toLinearMap) ?_) h2'
      ext a b
      simp [Algebra.smul_def, mul_comm]
    exact fun R _ _ u ↦ ⟨(left_counit_iff _ _).mp e1 R u, (counit_iff _ _).mp e2 R u⟩
  · intro H1 R _ _ f
    constructor <;> apply AlgHom.toLinearMap_injective <;> rw [ptMul_toLinearMap]
    · exact (H1 R f.toLinearMap).1
    · exact (H1 R f.toLinearMap).2

end LawOfDist

/-- The semilattice `{a, b, 0}` with `ab = 0`: a semigroup without unit. -/
inductive Vee : Type u
  | a | b | zero
  deriving DecidableEq

/-- the meet -/
def Vee.mul : Vee.{u} → Vee.{u} → Vee.{u}
  | .a, .a => .a
  | .b, .b => .b
  | _, _ => .zero

instance : Fintype Vee.{u} := ⟨{.a, .b, .zero}, fun x ↦ by cases x <;> simp⟩

/-- _lTf_L0yvrU-27234 (7:33:54) [cex] For the unit, the entry needs that the unit of `Dist(X)` be a
point: let `X` be the constant scheme on the semigroup `S = {a, b, 0}`, `ab = 0`, so that
`Dist(X)(k)` is the algebra of `S` (the evaluations `e_s` multiply like `S`). Then
`e_a + e_b - e_0` is a unit of this algebra, of augmentation `1`, and `S` has no unit. -/
@[buffalo "_lTf_L0yvrU-27234"]
theorem dist_unit_not_unit (k : Type u) [CommRing k] :
    (¬ ∃ e : Vee.{u}, ∀ s, Vee.mul e s = s ∧ Vee.mul s e = s) ∧
    ∀ p : Vee.{u} → Vee.{u} → k, ∀ E : Vee.{u} → k, E = (fun | .a => 1 | .b => 1 | .zero => -1) →
      p = (fun x y ↦ ∑ s, ∑ t, if Vee.mul s t = x then E s * (if t = y then 1 else 0) else 0) →
      (∑ s, E s = 1) ∧ ∀ x y, p x y = if x = y then 1 else 0 := by
  refine ⟨?_, ?_⟩
  · rintro ⟨e, he⟩
    cases e
    · exact absurd (he .b).1 (by simp [Vee.mul])
    · exact absurd (he .a).1 (by simp [Vee.mul])
    · exact absurd (he .a).1 (by simp [Vee.mul])
  · rintro p E rfl rfl
    have hu : (Finset.univ : Finset Vee.{u}) = {.a, .b, .zero} := rfl
    refine ⟨by simp [hu], fun x y ↦ ?_⟩
    cases x <;> cases y <;> simp [hu, Vee.mul]

end Buffalo.Groupes.Part02
