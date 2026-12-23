/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
import Grothendieck.Attr

/-!
# Folder 10: reconstruction of a coalgebra from its finite-dimensional comodules

Pages 120 and 125 of folder 10 take an abelian `k`-linear category `𝒞` with an exact faithful
functor `F : 𝒞 → Modf(k)`, « de sorte que » `𝒞` is the category of finite continuous
representations of a profinite algebra `U`, or of the comodules over its dual `A`, a coalgebra;
everything on pp. 120–128 and 159–171 is then read on `U = End(F)` and `U ⊗̂ U`. The pages take
this dictionary for granted. This file proves the lemma it rests on, working on `A` (no topology:
`U ⊗̂ U = (A ⊗ A)*`), as task B0 of issue #353 asks.

`FinComod k A` is the category of finite-dimensional comodules over a coalgebra `A` over a field
`k`, `X.V` the underlying space (the fibre functor `F`).

* `exists_stable`: every element of `A` lies in a finite-dimensional subspace `W` with
  `Δ(W) ⊂ W ⊗ A`, which is a comodule (`sub`); `exists_coef_eq`: every element of `A` is a
  coefficient `∑ φ(x₀) x₁` of a finite-dimensional comodule (the « N.B. » of p. 169).
* `natMapEquiv`: the natural maps `F(X) → F(X) ⊗ R` (`NatMap`) are the linear maps `A → R`,
  `s ↦ (x ↦ ∑ x₀ ⊗ s(x₁))`. For `R = k`, `End(F) = A* = U`.
* `natMap₂Equiv`: the natural maps `F(X) ⊗ F(Y) → F(X) ⊗ F(Y) ⊗ R` (`NatMap₂`) are the linear
  maps `A ⊗ A → R`. Naturality is asked for a pair of morphisms `(f, g)` at once; this is the
  same as naturality in each variable (take `g = 𝟙`, then `f = 𝟙`, and compose).

These are not statements of the pages, so nothing here carries a page tag. The external tensor
product `box` of a comodule over `A` and one over `B` is a comodule over `A ⊗ B`, and `push`
transports a comodule along a coalgebra map; both are used for the later items of #353.

## References

* A. Grothendieck, cote 10, pp. 120, 125, 156, 169; modernised reading
  `transcripts/10/10.modern.tex`
* N. Saavedra Rivano, *Catégories tannakiennes*, LNM 265, 1972, II.1.
-/

@[expose] public section

open CategoryTheory

namespace Grothendieck.Folder10.Reconstruction

open TensorProduct Coalgebra

universe u v

/-- A comodule of finite dimension over the coalgebra `A`: a finite-dimensional space `V` with a
coassociative and counital coaction `ρ : V → V ⊗ A`. -/
structure FinComod (k : Type v) (A : Type u) [Field k] [AddCommGroup A] [Module k A]
    [Coalgebra k A] where
  /-- The underlying space: the fibre functor. -/
  V : Type u
  [acg : AddCommGroup V]
  [mod : Module k V]
  [fin : FiniteDimensional k V]
  /-- The coaction. -/
  ρ : V →ₗ[k] V ⊗[k] A
  coassoc : ∀ x, TensorProduct.assoc k V A A (ρ.rTensor A (ρ x)) = comul.lTensor V (ρ x)
  counit : ∀ x, counit.lTensor V (ρ x) = x ⊗ₜ[k] (1 : k)

attribute [instance] FinComod.acg FinComod.mod FinComod.fin

namespace FinComod

variable {k : Type v} [Field k] {A B : Type u} [AddCommGroup A] [Module k A] [Coalgebra k A]
  [AddCommGroup B] [Module k B] [Coalgebra k B]
variable {R R' : Type*} [AddCommGroup R] [Module k R] [AddCommGroup R'] [Module k R']

/-- A morphism of comodules. -/
@[ext]
structure Hom (X Y : FinComod k A) where
  /-- The underlying linear map. -/
  f : X.V →ₗ[k] Y.V
  comm : ∀ x, Y.ρ (f x) = f.rTensor A (X.ρ x)

instance : Category (FinComod k A) where
  Hom X Y := Hom X Y
  id X := ⟨LinearMap.id, fun x => by simp⟩
  comp f g := ⟨g.f ∘ₗ f.f, fun x => by
    rw [LinearMap.comp_apply, g.comm, f.comm, LinearMap.rTensor_comp_apply]⟩

@[ext]
lemma hom_ext {X Y : FinComod k A} {f g : X ⟶ Y} (h : f.f = g.f) : f = g := Hom.ext h

@[simp] lemma id_f (X : FinComod k A) : (𝟙 X : X ⟶ X).f = LinearMap.id := rfl

@[simp] lemma comp_f {X Y Z : FinComod k A} (f : X ⟶ Y) (g : Y ⟶ Z) : (f ≫ g).f = g.f ∘ₗ f.f := rfl

/-- The map `V → V ⊗ R`, `x ↦ ∑ x₀ ⊗ s(x₁)`, defined by a linear map `s : A → R`: for `R = k`, the
action of the element `s` of the profinite algebra `U = A*`; in general the action of
`s ∈ Hom(A, R) = U ⊗̂ R`. -/
def act (X : FinComod k A) (s : A →ₗ[k] R) : X.V →ₗ[k] X.V ⊗[k] R := s.lTensor X.V ∘ₗ X.ρ

/-- The coefficient `x ↦ ∑ φ(x₀) x₁` of a comodule. -/
def coef (X : FinComod k A) (φ : X.V →ₗ[k] k) : X.V →ₗ[k] A :=
  (TensorProduct.lid k A).toLinearMap ∘ₗ φ.rTensor A ∘ₗ X.ρ

lemma lid_rTensor_lTensor {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (φ : V →ₗ[k] k) (s : W →ₗ[k] R) (t : V ⊗[k] W) :
    TensorProduct.lid k R (φ.rTensor R (s.lTensor V t)) =
      s (TensorProduct.lid k W (φ.rTensor W t)) := by
  induction t using TensorProduct.inductionOn with
  | tmul a b => simp
  | add s t hs ht => simp only [map_add, hs, ht]

lemma rTensor_lTensor_comm {V V' W W' : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W]
    [Module k W] [AddCommGroup V'] [Module k V'] [AddCommGroup W'] [Module k W']
    (f : V →ₗ[k] V') (g : W →ₗ[k] W') (t : V ⊗[k] W) :
    f.rTensor W' (g.lTensor V t) = g.lTensor V' (f.rTensor W t) := by
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor,
    LinearMap.lTensor_comp_rTensor]

lemma eval_act (X : FinComod k A) (s : A →ₗ[k] R) (φ : X.V →ₗ[k] k) (x : X.V) :
    TensorProduct.lid k R (φ.rTensor R (X.act s x)) = s (X.coef φ x) :=
  lid_rTensor_lTensor φ s (X.ρ x)

lemma counit_coef (X : FinComod k A) (φ : X.V →ₗ[k] k) (x : X.V) :
    Coalgebra.counit (R := k) (X.coef φ x) = φ x := by
  rw [← eval_act, act, LinearMap.comp_apply, X.counit]
  simp

/-- Two elements of `V ⊗ R` with the same images under all `φ ⊗ R` are equal. -/
lemma sep {V : Type*} [AddCommGroup V] [Module k V] {ι : Type*} (b : Module.Basis ι k V)
    {t t' : V ⊗[k] R}
    (h : ∀ i, TensorProduct.lid k R ((b.coord i).rTensor R t) =
      TensorProduct.lid k R ((b.coord i).rTensor R t')) : t = t' := by
  classical
  have key : ∀ (t : V ⊗[k] R) i, TensorProduct.equivFinsuppOfBasisLeft b t i =
      TensorProduct.lid k R ((b.coord i).rTensor R t) := fun t i => by
    induction t using TensorProduct.inductionOn with
    | tmul a r => simp
    | add s t hs ht => simp only [map_add, Finsupp.add_apply, hs, ht]
  apply (TensorProduct.equivFinsuppOfBasisLeft b).injective
  ext i
  rw [key, key, h]

lemma comul_coef (X : FinComod k A) (φ : X.V →ₗ[k] k) (x : X.V) :
    comul (R := k) (X.coef φ x) = (X.coef φ).rTensor A (X.ρ x) := by
  have h1 : ∀ (w : X.V ⊗[k] A) (a : A), TensorProduct.lid k (A ⊗[k] A) (φ.rTensor _
      (TensorProduct.assoc k X.V A A (w ⊗ₜ a))) =
        (TensorProduct.lid k A (φ.rTensor A w)) ⊗ₜ[k] a := fun w a => by
    induction w using TensorProduct.inductionOn with
    | tmul v b => simp [TensorProduct.smul_tmul']
    | add s t hs ht => simp only [map_add, TensorProduct.add_tmul, hs, ht]
  have h2 : ∀ t : X.V ⊗[k] A, TensorProduct.lid k (A ⊗[k] A) (φ.rTensor _
      (TensorProduct.assoc k X.V A A (X.ρ.rTensor A t))) = (X.coef φ).rTensor A t := fun t => by
    induction t using TensorProduct.inductionOn with
    | tmul v b => rw [LinearMap.rTensor_tmul, h1]; rfl
    | add s t hs ht => simp only [map_add, hs, ht]
  rw [← h2, X.coassoc, lid_rTensor_lTensor]
  rfl

/-- A subspace `W` of `A` with `Δ(W) ⊂ W ⊗ A`. -/
def Stable (W : Submodule k A) : Prop :=
  ∀ a ∈ W, comul (R := k) a ∈ LinearMap.range (W.subtype.rTensor A)

omit [Coalgebra k A] in
lemma rTensor_subtype_injective (W : Submodule k A) (M : Type*) [AddCommGroup M] [Module k M] :
    Function.Injective (W.subtype.rTensor M) :=
  Module.Flat.rTensor_preserves_injective_linearMap _ W.injective_subtype

/-- The coaction of a stable subspace. -/
noncomputable def subρ (W : Submodule k A) (h : Stable W) : W →ₗ[k] W ⊗[k] A :=
  (LinearEquiv.ofInjective _ (rTensor_subtype_injective W A)).symm.toLinearMap ∘ₗ
    (comul ∘ₗ W.subtype).codRestrict _ (fun x => h x x.property)

lemma subρ_spec (W : Submodule k A) (h : Stable W) (x : W) :
    W.subtype.rTensor A (subρ W h x) = comul (R := k) (x : A) := by
  have := (LinearEquiv.ofInjective _ (rTensor_subtype_injective W A)).apply_symm_apply
    ((comul ∘ₗ W.subtype).codRestrict _ (fun x => h x x.property) x)
  exact congrArg Subtype.val this

/-- A finite-dimensional stable subspace of `A` as a comodule. -/
noncomputable def sub (W : Submodule k A) [FiniteDimensional k W] (h : Stable W) :
    FinComod k A where
  V := W
  ρ := subρ W h
  coassoc x := by
    apply rTensor_subtype_injective W (A ⊗[k] A)
    have h1 : ∀ t : W ⊗[k] A, W.subtype.rTensor (A ⊗[k] A)
        (TensorProduct.assoc k W A A ((subρ W h).rTensor A t)) =
        TensorProduct.assoc k A A A (comul.rTensor A (W.subtype.rTensor A t)) := fun t => by
      induction t using TensorProduct.inductionOn with
      | tmul w a =>
        rw [LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul,
          Submodule.subtype_apply, ← subρ_spec W h]
        generalize subρ W h w = s
        induction s using TensorProduct.inductionOn with
        | tmul v b => simp
        | add s t hs ht => simp only [map_add, TensorProduct.add_tmul, hs, ht]
      | add s t hs ht => simp only [map_add, hs, ht]
    rw [h1, subρ_spec, Coalgebra.coassoc_apply, rTensor_lTensor_comm, subρ_spec]
  counit x := by
    apply rTensor_subtype_injective W k
    rw [rTensor_lTensor_comm, subρ_spec, Coalgebra.lTensor_counit_comul]
    simp

/-- The coefficients of `W ⊂ A` for the counit are the elements of `W`. -/
lemma coef_sub (W : Submodule k A) [FiniteDimensional k W] (h : Stable W) (x : W) :
    (sub W h).coef (Coalgebra.counit ∘ₗ W.subtype) x = x := by
  change TensorProduct.lid k A ((Coalgebra.counit ∘ₗ W.subtype).rTensor A (subρ W h x)) = x
  rw [LinearMap.rTensor_comp_apply, subρ_spec, Coalgebra.rTensor_counit_comul]
  simp

/-- Every element of a coalgebra over a field lies in a finite-dimensional subspace `W` with
`Δ(W) ⊂ W ⊗ A`. -/
theorem exists_stable (a : A) : ∃ W : Submodule k A, FiniteDimensional k W ∧ Stable W ∧ a ∈ W := by
  classical
  obtain ⟨ι, ⟨b⟩⟩ : ∃ ι : Type u, Nonempty (Module.Basis ι k A) :=
    ⟨_, ⟨Module.Basis.ofVectorSpace k A⟩⟩
  let e := TensorProduct.equivFinsuppOfBasisRight (M := A) b
  let m := e (comul (R := k) a)
  have hm : ∀ (t : A ⊗[k] A) i, e t i = TensorProduct.rid k A ((b.coord i).lTensor A t) :=
    fun t i => by
      induction t using TensorProduct.inductionOn with
      | tmul x y => simp [e]
      | add s t hs ht => simp only [map_add, Finsupp.add_apply, hs, ht]
  let W := Submodule.span k (m.support.image m : Set A)
  have hW : ∀ i, m i ∈ W := fun i => by
    by_cases hi : m i = 0
    · rw [hi]; exact W.zero_mem
    · exact Submodule.subset_span
        (Finset.mem_coe.2 (Finset.mem_image_of_mem m (Finsupp.mem_support_iff.2 hi)))
  have hsum : comul (R := k) a = ∑ i ∈ m.support, m i ⊗ₜ[k] b i := by
    rw [← e.symm_apply_apply (comul (R := k) a)]
    exact TensorProduct.equivFinsuppOfBasisRight_symm_apply b m
  have hr : comul (R := k) a ∈ LinearMap.range (W.subtype.rTensor A) := by
    rw [hsum]
    exact Submodule.sum_mem _ fun i _ => ⟨(⟨m i, hW i⟩ : W) ⊗ₜ b i, by simp⟩
  have hco : ∀ φ : A →ₗ[k] k, comul (R := k) (TensorProduct.rid k A (φ.lTensor A (comul a))) =
      ((TensorProduct.rid k A).toLinearMap ∘ₗ φ.lTensor A ∘ₗ comul).lTensor A (comul a) := by
    intro φ
    have h1 : ∀ t : A ⊗[k] A, comul (R := k) (TensorProduct.rid k A (φ.lTensor A t)) =
        ((TensorProduct.rid k A).toLinearMap ∘ₗ φ.lTensor A).lTensor A
          (TensorProduct.assoc k A A A (comul.rTensor A t)) := fun t => by
      induction t using TensorProduct.inductionOn with
      | tmul x y =>
        simp only [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, map_smul,
          LinearMap.rTensor_tmul]
        generalize comul (R := k) x = s
        induction s using TensorProduct.inductionOn with
        | tmul v b => simp
        | add s t hs ht => simp only [map_add, TensorProduct.add_tmul, smul_add, hs, ht]
      | add s t hs ht => simp only [map_add, hs, ht]
    rw [h1, Coalgebra.coassoc_apply, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp]
    rfl
  refine ⟨W, FiniteDimensional.span_finset k _, ?_, ?_⟩
  · intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
      rw [show m i = _ from hm _ i, hco]
      obtain ⟨t, ht⟩ := hr
      rw [← ht, ← rTensor_lTensor_comm]
      exact ⟨_, rfl⟩
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx
  · have h1 := Coalgebra.lTensor_counit_comul (R := k) a
    rw [hsum] at h1
    have h2 := congrArg (TensorProduct.rid k A) h1
    simp only [map_sum, LinearMap.lTensor_tmul, TensorProduct.rid_tmul, one_smul] at h2
    rw [← h2]
    exact Submodule.sum_mem _ fun i _ => W.smul_mem _ (hW i)

lemma Stable.sup {W W' : Submodule k A} (h : Stable W) (h' : Stable W') : Stable (W ⊔ W') := by
  have mono : ∀ {W W' : Submodule k A}, W ≤ W' →
      LinearMap.range (W.subtype.rTensor A) ≤ LinearMap.range (W'.subtype.rTensor A) := by
    rintro W W' hle _ ⟨t, rfl⟩
    refine ⟨(Submodule.inclusion hle).rTensor A t, ?_⟩
    rw [← LinearMap.rTensor_comp_apply]
    rfl
  intro x hx
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hx
  rw [map_add]
  exact Submodule.add_mem _ (mono le_sup_left (h y hy)) (mono le_sup_right (h' z hz))

/-- The inclusion of a stable subspace in a larger one. -/
noncomputable def incl {W W' : Submodule k A} [FiniteDimensional k W] [FiniteDimensional k W']
    (h : Stable W) (h' : Stable W') (hle : W ≤ W') : sub W h ⟶ sub W' h' where
  f := Submodule.inclusion hle
  comm x := by
    apply rTensor_subtype_injective W' A
    exact (subρ_spec W' h' (Submodule.inclusion hle x)).trans ((subρ_spec W h x).symm.trans
      (LinearMap.congr_fun (LinearMap.rTensor_comp A W'.subtype (Submodule.inclusion hle)) _))

lemma stable_range (X : FinComod k A) (φ : X.V →ₗ[k] k) :
    Stable (LinearMap.range (X.coef φ)) := by
  rintro _ ⟨x, rfl⟩
  rw [comul_coef]
  refine ⟨(X.coef φ).rangeRestrict.rTensor A (X.ρ x), ?_⟩
  rw [← LinearMap.rTensor_comp_apply]
  rfl

/-- The coefficient map as a morphism of comodules `X → W ⊂ A`. -/
noncomputable def coefHom (X : FinComod k A) (φ : X.V →ₗ[k] k) :
    X ⟶ sub (LinearMap.range (X.coef φ)) (X.stable_range φ) where
  f := (X.coef φ).rangeRestrict
  comm x := by
    apply rTensor_subtype_injective _ A
    exact (subρ_spec _ (X.stable_range φ) _).trans ((comul_coef X φ x).trans
      (LinearMap.congr_fun (LinearMap.rTensor_comp A (LinearMap.range (X.coef φ)).subtype
        (X.coef φ).rangeRestrict) _))

/-- Every element of `A` is a coefficient of a finite-dimensional comodule. -/
lemma exists_coef_eq (a : A) :
    ∃ (X : FinComod k A) (φ : X.V →ₗ[k] k) (x : X.V), X.coef φ x = a := by
  obtain ⟨W, _, h, ha⟩ := exists_stable (k := k) a
  exact ⟨sub W h, Coalgebra.counit ∘ₗ W.subtype, (⟨a, ha⟩ : W), coef_sub W h ⟨a, ha⟩⟩

/-- `φ ⊗ ψ` as a linear form on `V ⊗ W`. -/
def pair {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (φ : V →ₗ[k] k) (ψ : W →ₗ[k] k) : V ⊗[k] W →ₗ[k] k :=
  LinearMap.mul' k k ∘ₗ TensorProduct.map φ ψ

@[simp]
lemma pair_tmul {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (φ : V →ₗ[k] k) (ψ : W →ₗ[k] k) (v : V) (w : W) : pair φ ψ (v ⊗ₜ w) = φ v * ψ w := rfl

lemma pair_comp_map {V W V' W' : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    [AddCommGroup V'] [Module k V'] [AddCommGroup W'] [Module k W']
    (φ : V' →ₗ[k] k) (ψ : W' →ₗ[k] k) (f : V →ₗ[k] V') (g : W →ₗ[k] W') :
    pair φ ψ ∘ₗ TensorProduct.map f g = pair (φ ∘ₗ f) (ψ ∘ₗ g) :=
  TensorProduct.ext' fun _ _ => rfl

/-- Two elements of `V ⊗ R` with the same images under all `φ ⊗ R` are equal. -/
lemma sep₁ (V : Type*) [AddCommGroup V] [Module k V] {t t' : V ⊗[k] R}
    (h : ∀ φ : V →ₗ[k] k, TensorProduct.lid k R (φ.rTensor R t) =
      TensorProduct.lid k R (φ.rTensor R t')) : t = t' :=
  sep (Module.Basis.ofVectorSpace k V) fun _ => h _

/-- Two elements of `(V ⊗ W) ⊗ R` with the same images under all `(φ ⊗ ψ) ⊗ R` are equal. -/
lemma sep₂ {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    {t t' : (V ⊗[k] W) ⊗[k] R}
    (h : ∀ (φ : V →ₗ[k] k) (ψ : W →ₗ[k] k), TensorProduct.lid k R ((pair φ ψ).rTensor R t) =
      TensorProduct.lid k R ((pair φ ψ).rTensor R t')) : t = t' := by
  let b := Module.Basis.ofVectorSpace k V
  let b' := Module.Basis.ofVectorSpace k W
  refine sep (b.tensorProduct b') fun i => ?_
  obtain ⟨i, j⟩ := i
  have : (b.tensorProduct b').coord (i, j) = pair (b.coord i) (b'.coord j) :=
    TensorProduct.ext' fun v w => by simp [mul_comm]
  rw [this]
  exact h _ _

/-- The external tensor product of a comodule over `A` and a comodule over `B`, a comodule over
`A ⊗ B`. -/
def box (X : FinComod k A) (Y : FinComod k B) : FinComod k (A ⊗[k] B) where
  V := X.V ⊗[k] Y.V
  ρ := (TensorProduct.tensorTensorTensorComm k X.V A Y.V B).toLinearMap ∘ₗ
    TensorProduct.map X.ρ Y.ρ
  coassoc t := by
    let Φ : (X.V ⊗[k] (A ⊗[k] A)) ⊗[k] (Y.V ⊗[k] (B ⊗[k] B)) →ₗ[k]
        (X.V ⊗[k] Y.V) ⊗[k] ((A ⊗[k] B) ⊗[k] (A ⊗[k] B)) :=
      (TensorProduct.tensorTensorTensorComm k A A B B).toLinearMap.lTensor _ ∘ₗ
        (TensorProduct.tensorTensorTensorComm k X.V (A ⊗[k] A) Y.V (B ⊗[k] B)).toLinearMap
    have h0 : ∀ (p : X.V ⊗[k] A) (q : Y.V ⊗[k] B) (a : A) (b : B),
        TensorProduct.assoc k _ _ _
          (TensorProduct.tensorTensorTensorComm k X.V A Y.V B (p ⊗ₜ q) ⊗ₜ[k] (a ⊗ₜ[k] b)) =
        Φ (TensorProduct.assoc k _ _ _ (p ⊗ₜ a) ⊗ₜ[k] TensorProduct.assoc k _ _ _ (q ⊗ₜ b)) := by
      intro p q a b
      induction p using TensorProduct.inductionOn with
      | tmul v a' =>
        induction q using TensorProduct.inductionOn with
        | tmul w b' => simp [Φ]
        | add s t hs ht =>
          simp only [map_add, TensorProduct.add_tmul, TensorProduct.tmul_add, hs, ht]
      | add s t hs ht => simp only [map_add, TensorProduct.add_tmul, hs, ht]
    have h1 : ∀ (p : X.V ⊗[k] A) (q : Y.V ⊗[k] B), TensorProduct.assoc k _ _ _
        (((TensorProduct.tensorTensorTensorComm k X.V A Y.V B).toLinearMap ∘ₗ
          TensorProduct.map X.ρ Y.ρ).rTensor (A ⊗[k] B)
            (TensorProduct.tensorTensorTensorComm k X.V A Y.V B (p ⊗ₜ q))) =
        Φ (TensorProduct.assoc k _ _ _ (X.ρ.rTensor A p) ⊗ₜ[k]
          TensorProduct.assoc k _ _ _ (Y.ρ.rTensor B q)) := by
      intro p q
      induction p using TensorProduct.inductionOn with
      | tmul v a =>
        induction q using TensorProduct.inductionOn with
        | tmul w b =>
          rw [TensorProduct.tensorTensorTensorComm_tmul]
          exact h0 (X.ρ v) (Y.ρ w) a b
        | add s t hs ht => simp only [map_add, TensorProduct.tmul_add, hs, ht]
      | add s t hs ht => simp only [map_add, TensorProduct.add_tmul, hs, ht]
    have h2 : ∀ (p : X.V ⊗[k] A) (q : Y.V ⊗[k] B), comul.lTensor _
        (TensorProduct.tensorTensorTensorComm k X.V A Y.V B (p ⊗ₜ q)) =
        Φ (comul.lTensor _ p ⊗ₜ[k] comul.lTensor _ q) := by
      intro p q
      induction p using TensorProduct.inductionOn with
      | tmul v a =>
        induction q using TensorProduct.inductionOn with
        | tmul w b => rfl
        | add s t hs ht => simp only [map_add, TensorProduct.tmul_add, hs, ht]
      | add s t hs ht => simp only [map_add, TensorProduct.add_tmul, hs, ht]
    induction t using TensorProduct.inductionOn with
    | tmul x y =>
      refine (h1 (X.ρ x) (Y.ρ y)).trans (Eq.trans ?_ (h2 (X.ρ x) (Y.ρ y)).symm)
      rw [X.coassoc, Y.coassoc]
    | add s t hs ht => simp only [map_add, hs, ht]
  counit t := by
    have h1 : ∀ (p : X.V ⊗[k] A) (q : Y.V ⊗[k] B), Coalgebra.counit.lTensor _
        (TensorProduct.tensorTensorTensorComm k X.V A Y.V B (p ⊗ₜ q)) =
        (LinearMap.mul' k k).lTensor _ (TensorProduct.tensorTensorTensorComm k X.V k Y.V k
          (Coalgebra.counit.lTensor _ p ⊗ₜ[k] Coalgebra.counit.lTensor _ q)) := by
      intro p q
      induction p using TensorProduct.inductionOn with
      | tmul v a =>
        induction q using TensorProduct.inductionOn with
        | tmul w b => simp [mul_comm]
        | add s t hs ht => simp only [map_add, TensorProduct.tmul_add, hs, ht]
      | add s t hs ht => simp only [map_add, TensorProduct.add_tmul, hs, ht]
    induction t using TensorProduct.inductionOn with
    | tmul x y =>
      refine (h1 (X.ρ x) (Y.ρ y)).trans ?_
      rw [X.counit, Y.counit]
      simp
    | add s t hs ht => simp only [map_add, TensorProduct.add_tmul, hs, ht]

lemma coef_box (X : FinComod k A) (Y : FinComod k B) (φ : X.V →ₗ[k] k) (ψ : Y.V →ₗ[k] k)
    (x : X.V) (y : Y.V) :
    (box X Y).coef (pair φ ψ) (x ⊗ₜ[k] y) = X.coef φ x ⊗ₜ[k] Y.coef ψ y := by
  have h : ∀ (p : X.V ⊗[k] A) (q : Y.V ⊗[k] B), TensorProduct.lid k (A ⊗[k] B)
      ((pair φ ψ).rTensor _ (TensorProduct.tensorTensorTensorComm k X.V A Y.V B (p ⊗ₜ q))) =
      TensorProduct.lid k A (φ.rTensor A p) ⊗ₜ[k] TensorProduct.lid k B (ψ.rTensor B q) := by
    intro p q
    induction p using TensorProduct.inductionOn with
    | tmul v a =>
      induction q using TensorProduct.inductionOn with
      | tmul w b =>
        simp only [LinearMap.rTensor_tmul, pair_tmul, TensorProduct.lid_tmul,
          TensorProduct.tensorTensorTensorComm_tmul, TensorProduct.smul_tmul_smul]
      | add s t hs ht => simp only [map_add, TensorProduct.tmul_add, hs, ht]
    | add s t hs ht => simp only [map_add, TensorProduct.add_tmul, hs, ht]
  exact h _ _

/-- The external tensor product of two morphisms. -/
def boxMap {X X' : FinComod k A} {Y Y' : FinComod k B} (f : X ⟶ X') (g : Y ⟶ Y') :
    box X Y ⟶ box X' Y' where
  f := TensorProduct.map f.f g.f
  comm t := by
    have h : ∀ (p : X.V ⊗[k] A) (q : Y.V ⊗[k] B),
        TensorProduct.tensorTensorTensorComm k X'.V A Y'.V B
          (f.f.rTensor A p ⊗ₜ g.f.rTensor B q) = (TensorProduct.map f.f g.f).rTensor _
            (TensorProduct.tensorTensorTensorComm k X.V A Y.V B (p ⊗ₜ q)) := by
      intro p q
      induction p using TensorProduct.inductionOn with
      | tmul v a =>
        induction q using TensorProduct.inductionOn with
        | tmul w b => simp
        | add s t hs ht => simp only [map_add, TensorProduct.tmul_add, hs, ht]
      | add s t hs ht => simp only [map_add, TensorProduct.add_tmul, hs, ht]
    have key : (box X' Y').ρ ∘ₗ TensorProduct.map f.f g.f =
        (TensorProduct.map f.f g.f).rTensor _ ∘ₗ (box X Y).ρ :=
      TensorProduct.ext' fun x y => by
        refine Eq.trans ?_ (h (X.ρ x) (Y.ρ y))
        rw [← f.comm, ← g.comm]
        rfl
    exact LinearMap.congr_fun key t

/-- The comodule over `B` deduced from a comodule over `A` by a homomorphism of coalgebras
`m : A → B`. -/
def push (X : FinComod k A) (m : A →ₗc[k] B) : FinComod k B where
  V := X.V
  ρ := X.act m.toLinearMap
  coassoc x := by
    have h1 : ∀ (w : X.V ⊗[k] A) (a : A), TensorProduct.assoc k X.V B B
        ((m.toLinearMap.lTensor X.V w) ⊗ₜ[k] m a) =
        (TensorProduct.map m.toLinearMap m.toLinearMap).lTensor X.V
          (TensorProduct.assoc k X.V A A (w ⊗ₜ a)) := fun w a => by
      induction w using TensorProduct.inductionOn with
      | tmul v b => simp
      | add s t hs ht => simp only [map_add, TensorProduct.add_tmul, hs, ht]
    have h2 : ∀ t : X.V ⊗[k] A, TensorProduct.assoc k X.V B B
        ((X.act m.toLinearMap).rTensor B (m.toLinearMap.lTensor X.V t)) =
        (TensorProduct.map m.toLinearMap m.toLinearMap).lTensor X.V
          (TensorProduct.assoc k X.V A A (X.ρ.rTensor A t)) := fun t => by
      induction t using TensorProduct.inductionOn with
      | tmul v a => exact h1 (X.ρ v) a
      | add s t hs ht => simp only [map_add, hs, ht]
    refine (h2 (X.ρ x)).trans ?_
    rw [X.coassoc, act, LinearMap.comp_apply, ← LinearMap.lTensor_comp_apply,
      ← LinearMap.lTensor_comp_apply]
    congr 2
    exact m.map_comp_comul
  counit x := by
    rw [act, LinearMap.comp_apply, ← LinearMap.lTensor_comp_apply]
    refine Eq.trans ?_ (X.counit x)
    congr 2
    exact m.counit_comp

/-! ### Natural maps `F(X) → F(X) ⊗ R` -/

lemma act_natural (s : A →ₗ[k] R) {X Y : FinComod k A} (f : X ⟶ Y) (x : X.V) :
    Y.act s (f.f x) = f.f.rTensor R (X.act s x) := by
  simp only [act, LinearMap.comp_apply]
  rw [f.comm, rTensor_lTensor_comm]

variable (k A R) in
/-- A natural map `F(X) → F(X) ⊗ R`, `F` the forgetful functor of the finite-dimensional
comodules: a family of linear maps `η X : X → X ⊗ R` with `η Y ∘ f = (f ⊗ R) ∘ η X` for every
morphism of comodules `f : X → Y`. -/
@[ext]
structure NatMap where
  /-- The component at `X`. -/
  η : ∀ X : FinComod k A, X.V →ₗ[k] X.V ⊗[k] R
  natural : ∀ {X Y : FinComod k A} (f : X ⟶ Y) (x : X.V), η Y (f.f x) = f.f.rTensor R (η X x)

/-- The natural map defined by a linear map `s : A → R`: `x ↦ ∑ x₀ ⊗ s(x₁)`. -/
noncomputable def NatMap.ofLin (s : A →ₗ[k] R) : NatMap k A R where
  η X := X.act s
  natural f x := act_natural s f x

/-- The counit restricted to a subspace. -/
def εW (W : Submodule k A) : W →ₗ[k] k := Coalgebra.counit ∘ₗ W.subtype

/-- The value of a natural map on a stable subspace `W`, read through the counit. -/
noncomputable def NatMap.val (η : NatMap k A R) (W : Submodule k A) [FiniteDimensional k W]
    (h : Stable W) : W →ₗ[k] R :=
  (TensorProduct.lid k R).toLinearMap ∘ₗ (εW W).rTensor R ∘ₗ η.η (sub W h)

lemma NatMap.val_incl (η : NatMap k A R) {W W' : Submodule k A} [FiniteDimensional k W]
    [FiniteDimensional k W'] (h : Stable W) (h' : Stable W') (hle : W ≤ W') (w : W) :
    η.val W' h' (Submodule.inclusion hle w) = η.val W h w := by
  have hn := congrArg (fun t : (sub W' h').V ⊗[k] R => TensorProduct.lid k R
    ((εW W').rTensor R t)) (η.natural (incl h h' hle) w)
  refine hn.trans ((congrArg (TensorProduct.lid k R)
    (LinearMap.rTensor_comp_apply R (εW W') (incl h h' hle).f _).symm).trans ?_)
  rfl

lemma NatMap.val_indep (η : NatMap k A R) {W W' : Submodule k A} [FiniteDimensional k W]
    [FiniteDimensional k W'] (h : Stable W) (h' : Stable W') {a : A} (ha : a ∈ W)
    (ha' : a ∈ W') : η.val W h ⟨a, ha⟩ = η.val W' h' ⟨a, ha'⟩ := by
  rw [← η.val_incl h (h.sup h') le_sup_left, ← η.val_incl h' (h.sup h') le_sup_right]
  rfl

/-- The function `A → R` defined by a natural map: its value on a stable subspace containing
`a`. -/
noncomputable def NatMap.valFun (η : NatMap k A R) (a : A) : R :=
  haveI := (exists_stable (k := k) a).choose_spec.1
  η.val _ (exists_stable (k := k) a).choose_spec.2.1 ⟨a, (exists_stable (k := k) a).choose_spec.2.2⟩

lemma NatMap.valFun_eq (η : NatMap k A R) {W : Submodule k A} [FiniteDimensional k W]
    (h : Stable W) {a : A} (ha : a ∈ W) : η.valFun a = η.val W h ⟨a, ha⟩ := by
  have := (exists_stable (k := k) a).choose_spec.1
  exact η.val_indep _ h _ ha

/-- The linear map `A → R` defined by a natural map. -/
noncomputable def NatMap.toLin (η : NatMap k A R) : A →ₗ[k] R where
  toFun := η.valFun
  map_add' a b := by
    obtain ⟨W, _, h, ha⟩ := exists_stable (k := k) a
    obtain ⟨W', _, h', hb⟩ := exists_stable (k := k) b
    have ha' : a ∈ W ⊔ W' := le_sup_left (a := W) ha
    have hb' : b ∈ W ⊔ W' := le_sup_right (a := W) hb
    rw [η.valFun_eq (h.sup h') ha', η.valFun_eq (h.sup h') hb',
      η.valFun_eq (h.sup h') ((W ⊔ W').add_mem ha' hb'), ← map_add]
    rfl
  map_smul' c a := by
    obtain ⟨W, _, h, ha⟩ := exists_stable (k := k) a
    rw [η.valFun_eq h ha, η.valFun_eq h (W.smul_mem c ha), RingHom.id_apply, ← map_smul]
    rfl

lemma NatMap.toLin_apply (η : NatMap k A R) (a : A) : η.toLin a = η.valFun a := rfl

/-- The evaluation of a natural map against `φ ∈ X*` depends only on the coefficient
`∑ φ(x₀) x₁` of `x`. -/
lemma NatMap.eval (η : NatMap k A R) (X : FinComod k A) (φ : X.V →ₗ[k] k) (x : X.V) :
    TensorProduct.lid k R (φ.rTensor R (η.η X x)) = η.toLin (X.coef φ x) := by
  have hφ : φ = εW _ ∘ₗ (X.coefHom φ).f :=
    LinearMap.ext fun y => (counit_coef X φ y).symm
  rw [η.toLin_apply, η.valFun_eq (X.stable_range φ) (LinearMap.mem_range_self _ x)]
  have hn := congrArg (fun t : (sub _ (X.stable_range φ)).V ⊗[k] R => TensorProduct.lid k R
    ((εW (LinearMap.range (X.coef φ))).rTensor R t)) (η.natural (X.coefHom φ) x)
  refine Eq.trans (congrArg (TensorProduct.lid k R) ?_) hn.symm
  refine (LinearMap.congr_fun (congrArg (LinearMap.rTensor R) hφ) _).trans ?_
  exact LinearMap.rTensor_comp_apply R (εW _) (X.coefHom φ).f _

/-- A natural map is the action of its linear map `A → R`. -/
theorem NatMap.eq_ofLin (η : NatMap k A R) : η = NatMap.ofLin η.toLin := by
  refine NatMap.ext (funext fun X => LinearMap.ext fun x => ?_)
  refine sep₁ X.V fun φ => ?_
  rw [η.eval]
  exact (eval_act X η.toLin φ x).symm

theorem NatMap.toLin_ofLin (s : A →ₗ[k] R) : (NatMap.ofLin s).toLin = s := by
  ext a
  obtain ⟨X, φ, x, rfl⟩ := exists_coef_eq (k := k) a
  rw [← NatMap.eval]
  exact eval_act X s φ x

/-- **Reconstruction.** The natural maps `F(X) → F(X) ⊗ R` are the linear maps `A → R`. For
`R = k`: the endomorphisms of the forgetful functor form the dual `U = A*`. -/
noncomputable def natMapEquiv : NatMap k A R ≃ (A →ₗ[k] R) where
  toFun η := η.toLin
  invFun := NatMap.ofLin
  left_inv η := η.eq_ofLin.symm
  right_inv := NatMap.toLin_ofLin

/-! ### Natural maps `F(X) ⊗ F(Y) → F(X) ⊗ F(Y) ⊗ R` -/

variable (k A R) in
/-- A natural map `F(X) ⊗ F(Y) → F(X) ⊗ F(Y) ⊗ R`, natural in both comodules. -/
@[ext]
structure NatMap₂ where
  /-- The component at `(X, Y)`. -/
  η : ∀ X Y : FinComod k A, X.V ⊗[k] Y.V →ₗ[k] (X.V ⊗[k] Y.V) ⊗[k] R
  natural : ∀ {X X' Y Y' : FinComod k A} (f : X ⟶ X') (g : Y ⟶ Y') (t : X.V ⊗[k] Y.V),
    η X' Y' (TensorProduct.map f.f g.f t) = (TensorProduct.map f.f g.f).rTensor R (η X Y t)

/-- The natural map defined by a linear map `s : A ⊗ A → R`. -/
noncomputable def NatMap₂.ofLin (s : A ⊗[k] A →ₗ[k] R) : NatMap₂ k A R where
  η X Y := (box X Y).act s
  natural f g t := act_natural s (boxMap f g) t

/-- The value of a natural map on a pair of stable subspaces, read through the counits. -/
noncomputable def NatMap₂.val (η : NatMap₂ k A R) (W W' : Submodule k A) [FiniteDimensional k W]
    [FiniteDimensional k W'] (h : Stable W) (h' : Stable W') : W ⊗[k] W' →ₗ[k] R :=
  (TensorProduct.lid k R).toLinearMap ∘ₗ (pair (εW W) (εW W')).rTensor R ∘ₗ
    η.η (sub W h) (sub W' h')

lemma NatMap₂.val_incl (η : NatMap₂ k A R) {W₁ W₂ W₁' W₂' : Submodule k A}
    [FiniteDimensional k W₁] [FiniteDimensional k W₂] [FiniteDimensional k W₁']
    [FiniteDimensional k W₂'] (h₁ : Stable W₁) (h₂ : Stable W₂) (h₁' : Stable W₁')
    (h₂' : Stable W₂') (hle : W₁ ≤ W₁') (hle' : W₂ ≤ W₂') (t : W₁ ⊗[k] W₂) :
    η.val W₁' W₂' h₁' h₂'
      (TensorProduct.map (Submodule.inclusion hle) (Submodule.inclusion hle') t) =
      η.val W₁ W₂ h₁ h₂ t := by
  have hn := congrArg (fun t : (box (sub W₁' h₁') (sub W₂' h₂')).V ⊗[k] R =>
    TensorProduct.lid k R ((pair (εW W₁') (εW W₂')).rTensor R t))
    (η.natural (incl h₁ h₁' hle) (incl h₂ h₂' hle') t)
  refine hn.trans ((congrArg (TensorProduct.lid k R)
    (LinearMap.rTensor_comp_apply R (pair (εW W₁') (εW W₂'))
      (TensorProduct.map (incl h₁ h₁' hle).f (incl h₂ h₂' hle').f) _).symm).trans ?_)
  have hp : pair (εW W₁') (εW W₂') ∘ₗ TensorProduct.map (incl h₁ h₁' hle).f (incl h₂ h₂' hle').f =
      pair (εW W₁) (εW W₂) := pair_comp_map _ _ _ _
  exact congrArg (fun g : (sub W₁ h₁).V ⊗[k] (sub W₂ h₂).V →ₗ[k] k =>
    TensorProduct.lid k R (g.rTensor R (η.η (sub W₁ h₁) (sub W₂ h₂) t))) hp

lemma NatMap₂.val_indep (η : NatMap₂ k A R) {W₁ W₂ W₁' W₂' : Submodule k A}
    [FiniteDimensional k W₁] [FiniteDimensional k W₂] [FiniteDimensional k W₁']
    [FiniteDimensional k W₂'] (h₁ : Stable W₁) (h₂ : Stable W₂) (h₁' : Stable W₁')
    (h₂' : Stable W₂') {a b : A} (ha : a ∈ W₁) (hb : b ∈ W₂) (ha' : a ∈ W₁') (hb' : b ∈ W₂') :
    η.val W₁ W₂ h₁ h₂ (⟨a, ha⟩ ⊗ₜ ⟨b, hb⟩) = η.val W₁' W₂' h₁' h₂' (⟨a, ha'⟩ ⊗ₜ ⟨b, hb'⟩) := by
  rw [← η.val_incl h₁ h₂ (h₁.sup h₁') (h₂.sup h₂') le_sup_left le_sup_left,
    ← η.val_incl h₁' h₂' (h₁.sup h₁') (h₂.sup h₂') le_sup_right le_sup_right]
  rfl

/-- The function `A × A → R` defined by a natural map. -/
noncomputable def NatMap₂.valFun (η : NatMap₂ k A R) (a b : A) : R :=
  haveI := (exists_stable (k := k) a).choose_spec.1
  haveI := (exists_stable (k := k) b).choose_spec.1
  η.val _ _ (exists_stable (k := k) a).choose_spec.2.1 (exists_stable (k := k) b).choose_spec.2.1
    (⟨a, (exists_stable (k := k) a).choose_spec.2.2⟩ ⊗ₜ
      ⟨b, (exists_stable (k := k) b).choose_spec.2.2⟩)

lemma NatMap₂.valFun_eq (η : NatMap₂ k A R) {W W' : Submodule k A} [FiniteDimensional k W]
    [FiniteDimensional k W'] (h : Stable W) (h' : Stable W') {a b : A} (ha : a ∈ W)
    (hb : b ∈ W') : η.valFun a b = η.val W W' h h' (⟨a, ha⟩ ⊗ₜ ⟨b, hb⟩) := by
  have := (exists_stable (k := k) a).choose_spec.1
  have := (exists_stable (k := k) b).choose_spec.1
  exact η.val_indep _ _ h h' _ _ ha hb

/-- The linear map `A ⊗ A → R` defined by a natural map. -/
noncomputable def NatMap₂.toLin (η : NatMap₂ k A R) : A ⊗[k] A →ₗ[k] R :=
  TensorProduct.lift <| LinearMap.mk₂ k η.valFun
    (fun a a' b => by
      obtain ⟨W, _, h, ha⟩ := exists_stable (k := k) a
      obtain ⟨W', _, h', ha'⟩ := exists_stable (k := k) a'
      obtain ⟨W₂, _, h₂, hb⟩ := exists_stable (k := k) b
      have h1 : a ∈ W ⊔ W' := le_sup_left (a := W) ha
      have h2 : a' ∈ W ⊔ W' := le_sup_right (a := W) ha'
      rw [η.valFun_eq (h.sup h') h₂ h1 hb, η.valFun_eq (h.sup h') h₂ h2 hb,
        η.valFun_eq (h.sup h') h₂ ((W ⊔ W').add_mem h1 h2) hb, ← map_add,
        ← TensorProduct.add_tmul]
      rfl)
    (fun c a b => by
      obtain ⟨W, _, h, ha⟩ := exists_stable (k := k) a
      obtain ⟨W₂, _, h₂, hb⟩ := exists_stable (k := k) b
      rw [η.valFun_eq h h₂ ha hb, η.valFun_eq h h₂ (W.smul_mem c ha) hb, ← map_smul,
        TensorProduct.smul_tmul']
      rfl)
    (fun a b b' => by
      obtain ⟨W, _, h, ha⟩ := exists_stable (k := k) a
      obtain ⟨W₂, _, h₂, hb⟩ := exists_stable (k := k) b
      obtain ⟨W₂', _, h₂', hb'⟩ := exists_stable (k := k) b'
      have h1 : b ∈ W₂ ⊔ W₂' := le_sup_left (a := W₂) hb
      have h2 : b' ∈ W₂ ⊔ W₂' := le_sup_right (a := W₂) hb'
      rw [η.valFun_eq h (h₂.sup h₂') ha h1, η.valFun_eq h (h₂.sup h₂') ha h2,
        η.valFun_eq h (h₂.sup h₂') ha ((W₂ ⊔ W₂').add_mem h1 h2), ← map_add,
        ← TensorProduct.tmul_add]
      rfl)
    (fun c a b => by
      obtain ⟨W, _, h, ha⟩ := exists_stable (k := k) a
      obtain ⟨W₂, _, h₂, hb⟩ := exists_stable (k := k) b
      rw [η.valFun_eq h h₂ ha hb, η.valFun_eq h h₂ ha (W₂.smul_mem c hb), ← map_smul,
        ← TensorProduct.tmul_smul]
      rfl)

lemma NatMap₂.toLin_tmul (η : NatMap₂ k A R) (a b : A) : η.toLin (a ⊗ₜ b) = η.valFun a b := rfl

/-- The evaluation of a natural map against `φ ⊗ ψ` depends only on the coefficient. -/
lemma NatMap₂.eval (η : NatMap₂ k A R) (X Y : FinComod k A) (φ : X.V →ₗ[k] k)
    (ψ : Y.V →ₗ[k] k) (t : X.V ⊗[k] Y.V) :
    TensorProduct.lid k R ((pair φ ψ).rTensor R (η.η X Y t)) =
      η.toLin ((box X Y).coef (pair φ ψ) t) := by
  induction t using TensorProduct.inductionOn with
  | add s t hs ht =>
    simp only [map_add, hs, ht]
    rw [← map_add]
    exact congrArg η.toLin (map_add ((box X Y).coef (pair φ ψ)) s t).symm
  | tmul x y =>
    have hφ : φ = εW _ ∘ₗ (X.coefHom φ).f :=
      LinearMap.ext fun y => (counit_coef X φ y).symm
    have hψ : ψ = εW _ ∘ₗ (Y.coefHom ψ).f :=
      LinearMap.ext fun y => (counit_coef Y ψ y).symm
    rw [coef_box, η.toLin_tmul, η.valFun_eq (X.stable_range φ) (Y.stable_range ψ)
      (LinearMap.mem_range_self _ x) (LinearMap.mem_range_self _ y)]
    have hn := congrArg (fun t : (box (sub _ (X.stable_range φ)) (sub _ (Y.stable_range ψ))).V
      ⊗[k] R => TensorProduct.lid k R ((pair (εW (LinearMap.range (X.coef φ)))
        (εW (LinearMap.range (Y.coef ψ)))).rTensor R t))
      (η.natural (X.coefHom φ) (Y.coefHom ψ) (x ⊗ₜ y))
    refine Eq.trans (congrArg (TensorProduct.lid k R) ?_) hn.symm
    have hp : pair φ ψ = pair (εW _) (εW _) ∘ₗ
        TensorProduct.map (X.coefHom φ).f (Y.coefHom ψ).f :=
      ((pair_comp_map (εW _) (εW _) (X.coefHom φ).f (Y.coefHom ψ).f).trans
        (by rw [← hφ, ← hψ])).symm
    refine (LinearMap.congr_fun (congrArg (LinearMap.rTensor R) hp) _).trans ?_
    exact LinearMap.rTensor_comp_apply R _ _ _

/-- A natural map is the action of its linear map `A ⊗ A → R`. -/
theorem NatMap₂.eq_ofLin (η : NatMap₂ k A R) : η = NatMap₂.ofLin η.toLin := by
  refine NatMap₂.ext (funext fun X => funext fun Y => LinearMap.ext fun t => ?_)
  refine sep₂ fun φ ψ => ?_
  rw [η.eval]
  exact (eval_act (box X Y) η.toLin (pair φ ψ) t).symm

theorem NatMap₂.toLin_ofLin (s : A ⊗[k] A →ₗ[k] R) : (NatMap₂.ofLin s).toLin = s := by
  refine TensorProduct.ext' fun a b => ?_
  obtain ⟨X, φ, x, rfl⟩ := exists_coef_eq (k := k) a
  obtain ⟨Y, ψ, y, rfl⟩ := exists_coef_eq (k := k) b
  rw [← coef_box, ← NatMap₂.eval]
  exact eval_act (box X Y) s (pair φ ψ) (x ⊗ₜ y)

/-- **Reconstruction, two variables.** The natural maps `F(X) ⊗ F(Y) → F(X) ⊗ F(Y) ⊗ R` are the
linear maps `A ⊗ A → R`; for `R = k`, the elements of `U ⊗̂ U = (A ⊗ A)*`. -/
noncomputable def natMap₂Equiv : NatMap₂ k A R ≃ (A ⊗[k] A →ₗ[k] R) where
  toFun η := η.toLin
  invFun := NatMap₂.ofLin
  left_inv η := η.eq_ofLin.symm
  right_inv := NatMap₂.toLin_ofLin

end FinComod

end Grothendieck.Folder10.Reconstruction
