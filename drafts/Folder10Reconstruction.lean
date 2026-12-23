/-
DRAFT, does not compile yet: task B0 of issue #353 (reconstruction of a coalgebra from its
finite-dimensional comodules). Not imported anywhere. Three short steps are left, in `sep₂`,
`coef_box` and `boxMap`. To finish it, add the repository's header (`module`, `public import Mathlib`,
`Grothendieck.Attr`) and move it under `Grothendieck/RepresentationTheory/`.
-/
import Mathlib

open CategoryTheory MonoidalCategory Limits
namespace Grothendieck.Folder10.Axioms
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
    (comul ∘ₗ W.subtype).codRestrict _ (fun x => h x x.2)

lemma subρ_spec (W : Submodule k A) (h : Stable W) (x : W) :
    W.subtype.rTensor A (subρ W h x) = comul (R := k) (x : A) := by
  have := (LinearEquiv.ofInjective _ (rTensor_subtype_injective W A)).apply_symm_apply
    ((comul ∘ₗ W.subtype).codRestrict _ (fun x => h x x.2) x)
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
  have : (b.tensorProduct b').coord i = pair (b.coord i.1) (b'.coord i.2) :=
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
        | add s t hs ht => simp only [map_add, TensorProduct.add_tmul, TensorProduct.tmul_add, hs, ht]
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
      | tmul w b => simp [TensorProduct.smul_tmul_smul]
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
    induction t using TensorProduct.inductionOn with
    | tmul x y =>
      refine Eq.trans ?_ (h (X.ρ x) (Y.ρ y))
      rw [← f.comm, ← g.comm]
      rfl
    | add s t hs ht => simp only [map_add, hs, ht]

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

end FinComod

end Grothendieck.Folder10.Axioms
