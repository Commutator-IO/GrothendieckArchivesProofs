/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.AlgebraicGeometry.AGPart05m
public import Buffalo.AlgebraicGeometry.AGPart05n
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RingTheory.Localization.Free
import Grothendieck.Attr

/-!
# Buffalo, algebraic geometry, part 05: automorphisms of a locally free module over a scheme

For a quasi-coherent module `𝓜`, locally free of rank `n`, on an arbitrary scheme `S`, the functor
`T ↦ Aut(𝓜_T)` is representable by a group scheme over `S`, locally isomorphic to `GL_n`. An
automorphism `φ` is given by the quotient `(x, y) ↦ φ x + y` of `𝓜 × 𝓜`, of rank `n`; the quotients
obtained are those of which both factors `𝓜` are complements of the kernel, and they form an open
subscheme of the Grassmannian bundle of `𝓜 × 𝓜`.

## References

* the Buffalo lectures on algebraic geometry (1973), 21 June 1973, video `thSz9ZHDK9o`,
  10:20:47 (`docs/buffalo-ag/index.tex`)
-/

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry TensorProduct Module.Grassmannian

universe u

namespace Buffalo.AG.Part05

noncomputable section

variable {S : Scheme.{u}} {𝓜 : QCoh S} {n : ℕ} {T T' : Scheme.{u}} {t : T ⟶ S} {t' : T' ⟶ S}

/-! ### The group of automorphisms -/

variable (𝓜 t) in
/-- The automorphisms of `𝓜_T`, given by their values on the affine schemes over `T`. -/
structure QAut where
  /-- The automorphism on `b : Spec A ⟶ T`. -/
  app (A : Type u) [CommRing A] (b : Spec (.of A) ⟶ T) (s : Spec (.of A) ⟶ S) (h : b ≫ t = s) :
    𝓜.obj A s ≃ₗ[A] 𝓜.obj A s
  /-- Compatibility with base change. -/
  app_res {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B) {b : Spec (.of A) ⟶ T}
    {c : Spec (.of B) ⟶ T} (hc : specRing f ≫ b = c) {s : Spec (.of A) ⟶ S}
    {s' : Spec (.of B) ⟶ S} (h : b ≫ t = s) (h' : c ≫ t = s') (hs : specRing f ≫ s = s')
    (x : 𝓜.obj A s) : app B c s' h' (𝓜.res f hs x) = 𝓜.res f hs (app A b s h x)

namespace QAut

theorem ext_app {φ ψ : QAut 𝓜 t} (H : ∀ (A : Type u) [CommRing A] (b : Spec (.of A) ⟶ T)
    (s : Spec (.of A) ⟶ S) (h : b ≫ t = s) (x : 𝓜.obj A s), φ.app A b s h x = ψ.app A b s h x) :
    φ = ψ := by
  obtain ⟨φ, hφ⟩ := φ
  obtain ⟨ψ, hψ⟩ := ψ
  obtain rfl : @φ = @ψ := by
    funext A _ b s h
    exact LinearEquiv.ext (H A b s h)
  rfl

instance : Mul (QAut 𝓜 t) where
  mul φ ψ :=
    { app := fun A _ b s h => φ.app A b s h * ψ.app A b s h
      app_res := fun {A B} _ _ f b c hc s s' h h' hs x => by
        change φ.app B c s' h' (ψ.app B c s' h' _) = 𝓜.res f hs (φ.app A b s h (ψ.app A b s h x))
        rw [ψ.app_res f hc h h' hs, φ.app_res f hc h h' hs] }

instance : One (QAut 𝓜 t) where
  one := { app := fun _ _ _ _ _ => 1, app_res := fun _ _ _ _ _ _ _ _ _ _ => rfl }

instance : Inv (QAut 𝓜 t) where
  inv φ :=
    { app := fun A _ b s h => (φ.app A b s h)⁻¹
      app_res := fun {A B} _ _ f b c hc s s' h h' hs x => by
        change (φ.app B c s' h').symm _ = 𝓜.res f hs ((φ.app A b s h).symm x)
        rw [LinearEquiv.symm_apply_eq, φ.app_res f hc h h' hs, LinearEquiv.apply_symm_apply] }

theorem mul_app (φ ψ : QAut 𝓜 t) (A : Type u) [CommRing A] (b : Spec (.of A) ⟶ T)
    (s : Spec (.of A) ⟶ S) (h : b ≫ t = s) (x : 𝓜.obj A s) :
    (φ * ψ).app A b s h x = φ.app A b s h (ψ.app A b s h x) :=
  rfl

instance : Group (QAut 𝓜 t) where
  mul_assoc _ _ _ := ext_app fun _ _ _ _ _ _ => rfl
  one_mul _ := ext_app fun _ _ _ _ _ _ => rfl
  mul_one _ := ext_app fun _ _ _ _ _ _ => rfl
  inv_mul_cancel φ := ext_app fun A _ b s h x => (φ.app A b s h).symm_apply_apply x

/-- The inverse image of automorphisms is a homomorphism of groups. -/
def comap (g : T' ⟶ T) (hg : g ≫ t = t') : QAut 𝓜 t →* QAut 𝓜 t' where
  toFun φ :=
    { app := fun A _ b s h => φ.app A (b ≫ g) s (by rw [Category.assoc, hg, h])
      app_res := fun f _ _ hc _ _ _ _ hs x =>
        φ.app_res f (by rw [← Category.assoc, hc]) _ _ hs x }
  map_one' := rfl
  map_mul' _ _ := rfl

theorem app_congr (φ : QAut 𝓜 t) {A : Type u} [CommRing A] {b b' : Spec (.of A) ⟶ T} (e : b = b')
    (s : Spec (.of A) ⟶ S) (h : b ≫ t = s) (h' : b' ≫ t = s) :
    φ.app A b s h = φ.app A b' s h' := by
  subst e
  rfl

end QAut

/-! ### The quotient defined by an automorphism -/

/-- A quasi-coherent module is locally free of rank `n` if its modules of sections on the affine
schemes over `S` are finitely generated and projective of rank `n`. -/
structure QCoh.IsLocallyFree (𝓜 : QCoh S) (n : ℕ) : Prop where
  /-- The modules of sections are finitely generated. -/
  finite (A : Type u) [CommRing A] (a : Spec (.of A) ⟶ S) : Module.Finite A (𝓜.obj A a)
  /-- The modules of sections are projective. -/
  projective (A : Type u) [CommRing A] (a : Spec (.of A) ⟶ S) : Module.Projective A (𝓜.obj A a)
  /-- The rank is `n`. -/
  rank (A : Type u) [CommRing A] (a : Spec (.of A) ⟶ S) (p : PrimeSpectrum A) :
    Module.rankAtStalk (R := A) (𝓜.obj A a) p = n

section GraphPt

variable {A V : Type u} [CommRing A] [AddCommGroup V] [Module A V] [Module.Finite A V]
  [Module.Projective A V] (hV : ∀ p, Module.rankAtStalk (R := A) V p = n)

/-- The quotient `(x, y) ↦ φ x + y` of `V × V`. -/
def graphPt (φ : V ≃ₗ[A] V) : Module.Grassmannian A (V × V) n :=
  ofSurjective (φ.toLinearMap.coprod LinearMap.id)
    (fun y => ⟨(0, y), by
      change φ 0 + y = y
      rw [map_zero, zero_add]⟩) hV

theorem mem_graphPt {φ : V ≃ₗ[A] V} {z : V × V} :
    z ∈ (graphPt hV φ).toSubmodule ↔ φ z.1 + z.2 = 0 := by
  have h1 : (graphPt hV φ).toSubmodule = LinearMap.ker (φ.toLinearMap.coprod LinearMap.id) :=
    toSubmodule_ofSurjective _ _ _
  rw [h1, LinearMap.mem_ker]
  exact Iff.rfl

theorem surjective_graphPt_inl (φ : V ≃ₗ[A] V) :
    Function.Surjective ((graphPt hV φ).toSubmodule.mkQ ∘ₗ LinearMap.inl A V V) := by
  intro q
  obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ q
  refine ⟨z.1 + φ.symm z.2, (Submodule.Quotient.eq _).2 ((mem_graphPt hV).2 ?_)⟩
  change φ (z.1 + φ.symm z.2 - z.1) + (0 - z.2) = 0
  rw [add_sub_cancel_left, LinearEquiv.apply_symm_apply, zero_sub, add_neg_cancel]

theorem surjective_graphPt_inr (φ : V ≃ₗ[A] V) :
    Function.Surjective ((graphPt hV φ).toSubmodule.mkQ ∘ₗ LinearMap.inr A V V) := by
  intro q
  obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ q
  refine ⟨φ z.1 + z.2, (Submodule.Quotient.eq _).2 ((mem_graphPt hV).2 ?_)⟩
  change φ (0 - z.1) + (φ z.1 + z.2 - z.2) = 0
  rw [zero_sub, map_neg, add_sub_cancel_right, neg_add_cancel]

include hV in
/-- A quotient of rank `n` of `V × V` generated by each of the two factors comes from an
automorphism. -/
theorem exists_graphPt_eq (N : Module.Grassmannian A (V × V) n)
    (h1 : Function.Surjective (N.toSubmodule.mkQ ∘ₗ LinearMap.inl A V V))
    (h2 : Function.Surjective (N.toSubmodule.mkQ ∘ₗ LinearMap.inr A V V)) :
    ∃ φ : V ≃ₗ[A] V, graphPt hV φ = N := by
  have hr : ∀ (m : Ideal A) [m.IsMaximal], Module.rankAtStalk (R := A) V ⟨m, inferInstance⟩ =
      Module.rankAtStalk (R := A) ((V × V) ⧸ N.toSubmodule) ⟨m, inferInstance⟩ := by
    intro m _
    rw [hV, N.rankAtStalk_eq]
  let e₁ := LinearEquiv.ofBijective _
    (Module.bijective_of_surjective_of_rankAtStalk_eq h1 fun m _ => hr m)
  let e₂ := LinearEquiv.ofBijective _
    (Module.bijective_of_surjective_of_rankAtStalk_eq h2 fun m _ => hr m)
  refine ⟨e₁.trans e₂.symm, grassmannian_eq_of_le fun z hz => ?_⟩
  have h3 : e₂.symm (e₁ z.1) + z.2 = 0 := (mem_graphPt hV).1 hz
  have h4 : e₁ z.1 + e₂ z.2 = 0 := by
    rw [← LinearEquiv.apply_symm_apply e₂ (e₁ z.1), ← map_add, h3, map_zero]
  have h5 : N.toSubmodule.mkQ ((z.1, 0) + (0, z.2)) = 0 := (map_add _ _ _).trans h4
  have h6 : ((z.1, 0) + (0, z.2) : V × V) = z := Prod.ext (add_zero _) (zero_add _)
  rw [h6] at h5
  exact (Submodule.Quotient.mk_eq_zero _).1 h5

end GraphPt

variable (h𝓜 : 𝓜.IsLocallyFree n)

/-- The quotient `(x, y) ↦ φ x + y` of `(𝓜 × 𝓜)_T` defined by an automorphism of `𝓜_T`. -/
def graphFam (φ : QAut 𝓜 t) : QFam (𝓜.prod 𝓜) n t where
  pt A _ b s h :=
    have := h𝓜.finite A s
    have := h𝓜.projective A s
    graphPt (h𝓜.rank A s) (φ.app A b s h)
  map_pt {A B} _ _ f b c hc s s' h h' hs := by
    have := h𝓜.finite A s
    have := h𝓜.projective A s
    have := h𝓜.finite B s'
    have := h𝓜.projective B s'
    obtain ⟨N', hN'⟩ := exists_map_pt (𝓜 := 𝓜.prod 𝓜) f hs
      (graphPt (h𝓜.rank A s) (φ.app A b s h))
    rw [← hN']
    refine congrArg _ (grassmannian_eq_of_le ?_).symm
    refine (le_of_eq hN').trans (Submodule.span_le.2 ?_)
    rintro _ ⟨x, hx, rfl⟩
    refine (mem_graphPt (h𝓜.rank B s')).2 ?_
    have h1 := (mem_graphPt (h𝓜.rank A s)).1 hx
    change φ.app B c s' h' (𝓜.res f hs x.1) + 𝓜.res f hs x.2 = 0
    rw [φ.app_res f hc h h' hs, ← map_add, h1, map_zero]

theorem mem_graphFam {φ : QAut 𝓜 t} {A : Type u} [CommRing A] {b : Spec (.of A) ⟶ T}
    {s : Spec (.of A) ⟶ S} {h : b ≫ t = s} {z : 𝓜.obj A s × 𝓜.obj A s} :
    z ∈ ((graphFam h𝓜 φ).pt A b s h).toSubmodule ↔ φ.app A b s h z.1 + z.2 = 0 :=
  have := h𝓜.finite A s
  have := h𝓜.projective A s
  mem_graphPt (h𝓜.rank A s)

theorem graphFam_comap (φ : QAut 𝓜 t) (g : T' ⟶ T) (hg : g ≫ t = t') :
    graphFam h𝓜 (QAut.comap g hg φ) = (graphFam h𝓜 φ).comap g hg :=
  rfl

theorem graphFam_injective : Function.Injective (graphFam (t := t) h𝓜) := by
  intro φ ψ e
  refine QAut.ext_app fun A _ b s h x => ?_
  have h1 : ((x, -φ.app A b s h x) : 𝓜.obj A s × 𝓜.obj A s) ∈
      ((graphFam h𝓜 φ).pt A b s h).toSubmodule := (mem_graphFam h𝓜).2 (add_neg_cancel _)
  rw [e] at h1
  have h2 : ψ.app A b s h x + -φ.app A b s h x = 0 := (mem_graphFam h𝓜).1 h1
  exact (add_neg_eq_zero.1 h2).symm

variable (𝓜) in
/-- The first injection `𝓜 → 𝓜 × 𝓜`. -/
def inlHom : 𝓜.Hom (𝓜.prod 𝓜) where
  app A _ a := LinearMap.inl A (𝓜.obj A a) (𝓜.obj A a)
  app_res f _ _ h _ := Prod.ext rfl (map_zero (𝓜.res f h)).symm

variable (𝓜) in
/-- The second injection `𝓜 → 𝓜 × 𝓜`. -/
def inrHom : 𝓜.Hom (𝓜.prod 𝓜) where
  app A _ a := LinearMap.inr A (𝓜.obj A a) (𝓜.obj A a)
  app_res f _ _ h _ := Prod.ext (map_zero (𝓜.res f h)).symm rfl

/-- The quotients of `(𝓜 × 𝓜)_T` generated by the image of `v`. -/
def GeneratedBy (v : 𝓜.Hom (𝓜.prod 𝓜)) (y : QFam (𝓜.prod 𝓜) n t) : Prop :=
  ∀ (A : Type u) [CommRing A] (b : Spec (.of A) ⟶ T) (s : Spec (.of A) ⟶ S) (hb : b ≫ t = s),
    Function.Surjective ((y.pt A b s hb).toSubmodule.mkQ ∘ₗ v.app A s)

theorem exists_graphFam_iff (y : QFam (𝓜.prod 𝓜) n t) :
    (∃ φ, graphFam h𝓜 φ = y) ↔ GeneratedBy (inlHom 𝓜) y ∧ GeneratedBy (inrHom 𝓜) y := by
  constructor
  · rintro ⟨φ, rfl⟩
    refine ⟨fun A _ b s h => ?_, fun A _ b s h => ?_⟩
    · have := h𝓜.finite A s
      have := h𝓜.projective A s
      exact surjective_graphPt_inl (h𝓜.rank A s) (φ.app A b s h)
    · have := h𝓜.finite A s
      have := h𝓜.projective A s
      exact surjective_graphPt_inr (h𝓜.rank A s) (φ.app A b s h)
  · rintro ⟨h1, h2⟩
    have key : ∀ (A : Type u) [CommRing A] (b : Spec (.of A) ⟶ T) (s : Spec (.of A) ⟶ S)
        (h : b ≫ t = s), ∃ φ : 𝓜.obj A s ≃ₗ[A] 𝓜.obj A s, ∀ z : 𝓜.obj A s × 𝓜.obj A s,
          z ∈ (y.pt A b s h).toSubmodule ↔ φ z.1 + z.2 = 0 := by
      intro A _ b s h
      have := h𝓜.finite A s
      have := h𝓜.projective A s
      obtain ⟨φ, hφ⟩ := exists_graphPt_eq (h𝓜.rank A s) (y.pt A b s h) (h1 A b s h) (h2 A b s h)
      refine ⟨φ, fun z => ?_⟩
      rw [← hφ]
      exact mem_graphPt (h𝓜.rank A s)
    choose φ hφ using key
    refine ⟨⟨φ, fun {A B} _ _ f b c hc s s' h h' hs x => ?_⟩, ?_⟩
    · have h3 : ((x, -φ A b s h x) : 𝓜.obj A s × 𝓜.obj A s) ∈ (y.pt A b s h).toSubmodule :=
        (hφ A b s h _).2 (add_neg_cancel _)
      have h4 : ((𝓜.res f hs x, 𝓜.res f hs (-φ A b s h x)) : 𝓜.obj B s' × 𝓜.obj B s') ∈
          (y.pt B c s' h').toSubmodule := by
        rw [y.map_pt f hc h h' hs]
        exact Submodule.subset_span ⟨_, h3, rfl⟩
      have h5 : φ B c s' h' (𝓜.res f hs x) + 𝓜.res f hs (-φ A b s h x) = 0 :=
        (hφ B c s' h' _).1 h4
      rw [map_neg] at h5
      exact add_neg_eq_zero.1 h5
    · refine QFam.ext fun A _ b s h => Module.Grassmannian.ext (Submodule.ext fun z => ?_)
      exact (mem_graphFam h𝓜).trans (hφ A b s h z).symm

/-! ### Representability -/

open CartesianMonoidalCategory MonObj in
/-- The group law of an object that represents a functor with values in the groups. -/
theorem homEquiv'_mul {C : Type*} [Category* C] [CartesianMonoidalCategory C] {P : C}
    (F : Cᵒᵖ ⥤ GrpCat) (α : (F ⋙ forget _).RepresentableBy P) {Z : C} (g g' : Z ⟶ P) :
    letI := GrpObj.ofRepresentableBy P F α
    α.homEquiv' (g * g') = α.homEquiv' g * α.homEquiv' g' := by
  change α.homEquiv' (lift g g' ≫
    α.homEquiv'.symm (α.homEquiv' (fst P P) * α.homEquiv' (snd P P))) = _
  rw [α.homEquiv'_comp, Equiv.apply_symm_apply, map_mul, ← α.homEquiv'_comp,
    ← α.homEquiv'_comp, lift_fst, lift_snd]

variable (𝓜) in
/-- The functor `T ↦ Aut(𝓜_T)`, with values in the groups. -/
def autFunctor : (Over S)ᵒᵖ ⥤ GrpCat.{u + 1} where
  obj Z := GrpCat.of (QAut 𝓜 Z.unop.hom)
  map g := GrpCat.ofHom (QAut.comap g.unop.left (Over.w g.unop))
  map_id Z := by
    refine GrpCat.hom_ext (MonoidHom.ext fun φ => QAut.ext_app fun A _ b s h x => ?_)
    exact LinearEquiv.congr_fun (φ.app_congr (Category.comp_id b) s _ h) x
  map_comp g g' := by
    refine GrpCat.hom_ext (MonoidHom.ext fun φ => QAut.ext_app fun A _ b s h x => ?_)
    exact LinearEquiv.congr_fun (φ.app_congr (Category.assoc _ _ _).symm s _ _) x

include h𝓜 in
/-- The functor of automorphisms of a locally free module is representable. -/
theorem exists_representableBy_autFunctor :
    ∃ P : Over S, Nonempty ((autFunctor 𝓜 ⋙ forget _).RepresentableBy P) := by
  let G := bundle (𝓜.prod 𝓜) n
  obtain ⟨U₁, -, -, h₁, -⟩ := prop_33023_scheme (k := n) (inlHom 𝓜)
  obtain ⟨U₂, -, -, h₂, -⟩ := prop_33023_scheme (k := n) (inrHom 𝓜)
  let U : G.left.Opens := U₁ ⊓ U₂
  have hU : ∀ {T : Scheme.{u}} (h : T ⟶ G.left), (∃ q : T ⟶ U.toScheme, q ≫ U.ι = h) ↔
      ∃ φ : QAut 𝓜 (h ≫ G.hom), graphFam h𝓜 φ = bundleEquiv (𝓜.prod 𝓜) n _ ⟨h, rfl⟩ := by
    intro T h
    rw [exists_graphFam_iff]
    refine Iff.trans ?_ (and_congr (h₁ h rfl) (h₂ h rfl))
    rw [factors_ι_iff, factors_ι_iff, factors_ι_iff]
    exact Set.subset_inter_iff
  let P : Over S := Over.mk (U.ι ≫ G.hom)
  let ι : P ⟶ G := Over.homMk U.ι rfl
  have key : ∀ {Z : Over S} (h : Z ⟶ P), ∃ φ : QAut 𝓜 Z.hom, graphFam h𝓜 φ = homFam (h ≫ ι) := by
    intro Z h
    have h1 := (hU (h ≫ ι).left).1 ⟨h.left, rfl⟩
    have h2 : (h ≫ ι).left ≫ G.hom = Z.hom := Over.w (h ≫ ι)
    have gen : ∀ (z : Z.left ⟶ S) (h2 : (h ≫ ι).left ≫ G.hom = z), ∃ φ : QAut 𝓜 z,
        graphFam h𝓜 φ = bundleEquiv (𝓜.prod 𝓜) n z ⟨(h ≫ ι).left, h2⟩ := by
      rintro _ rfl
      exact h1
    exact gen _ h2
  choose aut haut using fun (Z : Over S) (h : Z ⟶ P) => key h
  have hbij : ∀ Z : Over S, Function.Bijective (aut Z) := by
    intro Z
    constructor
    · intro h h' e
      have h1 : h ≫ ι = h' ≫ ι := homFam_injective (by rw [← haut, ← haut, e])
      have h2 : h.left ≫ U.ι = h'.left ≫ U.ι := congrArg CommaMorphism.left h1
      exact Over.OverMorphism.ext ((cancel_mono U.ι).1 h2)
    · intro φ
      let g : Z ⟶ G := famHom (graphFam h𝓜 φ)
      have gen : ∀ (z : Z.left ⟶ S) (h2 : g.left ≫ G.hom = z) (ψ : QAut 𝓜 z),
          graphFam h𝓜 ψ = bundleEquiv (𝓜.prod 𝓜) n z ⟨g.left, h2⟩ →
            ∃ q : Z.left ⟶ U.toScheme, q ≫ U.ι = g.left := by
        rintro _ rfl ψ hψ
        exact (hU g.left).2 ⟨ψ, hψ⟩
      obtain ⟨q, hq⟩ := gen Z.hom (Over.w g) φ (homFam_famHom (graphFam h𝓜 φ)).symm
      have hq' : q ≫ P.hom = Z.hom := by
        change q ≫ U.ι ≫ G.hom = _
        rw [← Category.assoc, hq]
        exact Over.w g
      refine ⟨Over.homMk q hq', graphFam_injective h𝓜 ?_⟩
      rw [haut]
      have h3 : (Over.homMk q hq' : Z ⟶ P) ≫ ι = g := Over.OverMorphism.ext hq
      rw [h3]
      exact homFam_famHom _
  refine ⟨P, ⟨{ homEquiv := fun {Z} => Equiv.ofBijective (aut Z) (hbij Z), homEquiv_comp := ?_ }⟩⟩
  intro Z Z' f g
  refine graphFam_injective h𝓜 ?_
  refine (haut Z (f ≫ g)).trans ?_
  have h4 : graphFam h𝓜 (QAut.comap f.left (Over.w f) (aut Z' g)) =
      (homFam (g ≫ ι)).comap f.left (Over.w f) := by
    rw [graphFam_comap, haut]
  refine Eq.trans ?_ h4.symm
  rw [Category.assoc, homFam_comp]

/-! ### Local isomorphism with `GL_n` -/

section Matrix

variable {R : Type u} [CommRing R] (f : Spec (.of R) ⟶ S)
  (β : Module.Basis (Fin n) R (𝓜.obj R f)) (r : T ⟶ Spec (.of R))

/-- The basis of the module of sections on `Spec A ⟶ T ⟶ Spec R` deduced from a basis on
`Spec R`. -/
def basisAt {A : Type u} [CommRing A] (b : Spec (.of A) ⟶ T) (s : Spec (.of A) ⟶ S)
    (h : specRing (Spec.preimage (b ≫ r)).hom ≫ f = s) : Module.Basis (Fin n) A (𝓜.obj A s) :=
  letI : Algebra R A := (Spec.preimage (b ≫ r)).hom.toAlgebra
  (Algebra.TensorProduct.basis A β).map (𝓜.compEquiv f A s h)

theorem basisAt_apply {A : Type u} [CommRing A] (b : Spec (.of A) ⟶ T) (s : Spec (.of A) ⟶ S)
    (h : specRing (Spec.preimage (b ≫ r)).hom ≫ f = s) (i : Fin n) :
    basisAt f β r b s h i = 𝓜.res (Spec.preimage (b ≫ r)).hom h (β i) := by
  let _ : Algebra R A := (Spec.preimage (b ≫ r)).hom.toAlgebra
  change 𝓜.compEquiv f A s h (Algebra.TensorProduct.basis A β i) = _
  rw [Algebra.TensorProduct.basis_apply, QCoh.compEquiv_tmul, one_smul]
  rfl

theorem res_basisAt {A B : Type u} [CommRing A] [CommRing B] (g : A →+* B)
    {b : Spec (.of A) ⟶ T} {c : Spec (.of B) ⟶ T} (hc : specRing g ≫ b = c)
    {s : Spec (.of A) ⟶ S} {s' : Spec (.of B) ⟶ S}
    (h : specRing (Spec.preimage (b ≫ r)).hom ≫ f = s)
    (h' : specRing (Spec.preimage (c ≫ r)).hom ≫ f = s') (hs : specRing g ≫ s = s')
    (i : Fin n) : 𝓜.res g hs (basisAt f β r b s h i) = basisAt f β r c s' h' i := by
  rw [basisAt_apply, basisAt_apply]
  exact res_preimage r f (β i) g hc h h' hs

theorem specRing_preimage {A : Type u} [CommRing A] {b : Spec (.of A) ⟶ T}
    {s : Spec (.of A) ⟶ S} (h : b ≫ r ≫ f = s) :
    specRing (Spec.preimage (b ≫ r)).hom ≫ f = s := by
  have h1 : specRing (Spec.preimage (b ≫ r)).hom = b ≫ r := Spec.map_preimage _
  rw [h1, Category.assoc, h]

/-- The endomorphisms defined by a matrix with coefficients in `Γ(T, 𝒪_T)` are compatible with
base change. -/
theorem res_toLin (m : Matrix (Fin n) (Fin n) Γ(T, ⊤)) {A B : Type u} [CommRing A] [CommRing B]
    (g : A →+* B) {b : Spec (.of A) ⟶ T} {c : Spec (.of B) ⟶ T} (hc : specRing g ≫ b = c)
    {s : Spec (.of A) ⟶ S} {s' : Spec (.of B) ⟶ S}
    (h : specRing (Spec.preimage (b ≫ r)).hom ≫ f = s)
    (h' : specRing (Spec.preimage (c ≫ r)).hom ≫ f = s') (hs : specRing g ≫ s = s')
    (x : 𝓜.obj A s) :
    Matrix.toLin (basisAt f β r c s' h') (basisAt f β r c s' h') (m.map (evalRing c))
        (𝓜.res g hs x) =
      𝓜.res g hs (Matrix.toLin (basisAt f β r b s h) (basisAt f β r b s h)
        (m.map (evalRing b)) x) := by
  refine LinearMap.congr_fun (f := (Matrix.toLin (basisAt f β r c s' h') (basisAt f β r c s' h')
    (m.map (evalRing c))).comp (𝓜.res g hs)) (g := (𝓜.res g hs).comp
      (Matrix.toLin (basisAt f β r b s h) (basisAt f β r b s h) (m.map (evalRing b))))
    ((basisAt f β r b s h).ext fun i => ?_) x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, res_basisAt f β r g hc h h' hs, Matrix.toLin_self,
    Matrix.toLin_self, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [LinearMap.map_smulₛₗ, res_basisAt f β r g hc h h' hs, Matrix.map_apply, Matrix.map_apply,
    evalRing_apply g hc]

/-- The matrix of an automorphism. -/
theorem exists_matrix (φ : QAut 𝓜 (r ≫ f)) : ∃ m : Matrix (Fin n) (Fin n) Γ(T, ⊤),
    ∀ (A : Type u) [CommRing A] (b : Spec (.of A) ⟶ T) (s : Spec (.of A) ⟶ S)
      (h : b ≫ r ≫ f = s), m.map (evalRing b) =
        LinearMap.toMatrix (basisAt f β r b s (specRing_preimage f r h))
          (basisAt f β r b s (specRing_preimage f r h)) (φ.app A b s h).toLinearMap := by
  have key : ∀ i j, ∃ γ : Γ(T, ⊤), ∀ (A : Type u) [CommRing A] (b : Spec (.of A) ⟶ T),
      evalRing b γ = LinearMap.toMatrix (basisAt f β r b _ (specRing_preimage f r rfl))
        (basisAt f β r b _ (specRing_preimage f r rfl)) (φ.app A b _ rfl).toLinearMap i j := by
    intro i j
    refine exists_section _ fun {A B} _ _ g b => ?_
    have hs : specRing g ≫ b ≫ r ≫ f = (specRing g ≫ b) ≫ r ≫ f := (Category.assoc _ _ _).symm
    let x := φ.app A b _ rfl (basisAt f β r b _ (specRing_preimage f r rfl) j)
    rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
    have h1 : φ.app B (specRing g ≫ b) _ rfl
        (basisAt f β r (specRing g ≫ b) _ (specRing_preimage f r rfl) j) = 𝓜.res g hs x := by
      rw [← res_basisAt f β r g rfl (specRing_preimage f r rfl) (specRing_preimage f r rfl) hs j]
      exact φ.app_res g rfl rfl rfl hs _
    refine Eq.trans ?_ (congrArg (fun z =>
      (basisAt f β r (specRing g ≫ b) _ (specRing_preimage f r rfl)).repr z i) h1).symm
    have h2 := (basisAt f β r b _ (specRing_preimage f r rfl)).sum_repr x
    have h3 : 𝓜.res g hs x = ∑ l, g ((basisAt f β r b _ (specRing_preimage f r rfl)).repr x l) •
        basisAt f β r (specRing g ≫ b) _ (specRing_preimage f r rfl) l := by
      conv_lhs => rw [← h2, map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [LinearMap.map_smulₛₗ,
        res_basisAt f β r g rfl (specRing_preimage f r rfl) (specRing_preimage f r rfl) hs]
    rw [h3, Module.Basis.repr_sum_self]
    rfl
  choose m hm using key
  refine ⟨Matrix.of m, fun A _ b s h => ?_⟩
  subst h
  ext i j
  exact hm i j A b

/-- The matrix of an automorphism, as a homomorphism. -/
def matrixHom : QAut 𝓜 (r ≫ f) →* Matrix (Fin n) (Fin n) Γ(T, ⊤) where
  toFun φ := (exists_matrix f β r φ).choose
  map_one' := by
    ext i j
    refine section_ext fun A _ b => ?_
    have h1 := congrFun (congrFun ((exists_matrix f β r 1).choose_spec A b _ rfl) i) j
    refine h1.trans ?_
    refine (congrFun (congrFun (LinearMap.toMatrix_id _) i) j).trans ?_
    rw [Matrix.one_apply, Matrix.one_apply]
    split_ifs
    · exact (map_one _).symm
    · exact (map_zero _).symm
  map_mul' φ ψ := by
    ext i j
    refine section_ext fun A _ b => ?_
    have h1 := congrFun (congrFun ((exists_matrix f β r (φ * ψ)).choose_spec A b _ rfl) i) j
    refine h1.trans ?_
    refine (congrFun (congrFun (LinearMap.toMatrix_comp _
      (basisAt f β r b _ (specRing_preimage f r rfl)) _ (φ.app A b _ rfl).toLinearMap
        (ψ.app A b _ rfl).toLinearMap) i) j).trans ?_
    rw [← (exists_matrix f β r φ).choose_spec A b _ rfl,
      ← (exists_matrix f β r ψ).choose_spec A b _ rfl, ← Matrix.map_mul]
    rfl

theorem matrixHom_map (φ : QAut 𝓜 (r ≫ f)) (A : Type u) [CommRing A] (b : Spec (.of A) ⟶ T)
    (s : Spec (.of A) ⟶ S) (h : b ≫ r ≫ f = s) : (matrixHom f β r φ).map (evalRing b) =
      LinearMap.toMatrix (basisAt f β r b s (specRing_preimage f r h))
        (basisAt f β r b s (specRing_preimage f r h)) (φ.app A b s h).toLinearMap :=
  (exists_matrix f β r φ).choose_spec A b s h

theorem matrixHom_bijective : Function.Bijective (matrixHom f β r).toHomUnits := by
  constructor
  · intro φ ψ e
    have e' : matrixHom f β r φ = matrixHom f β r ψ := congrArg Units.val e
    refine QAut.ext_app fun A _ b s h x => ?_
    have h1 := matrixHom_map f β r φ A b s h
    rw [e', matrixHom_map f β r ψ A b s h] at h1
    exact (LinearMap.congr_fun ((LinearMap.toMatrix _ _).injective h1) x).symm
  · intro u
    have hmul : ∀ (m m' : Matrix (Fin n) (Fin n) Γ(T, ⊤)) (_ : m * m' = 1) (A : Type u)
        [CommRing A] (b : Spec (.of A) ⟶ T) (s : Spec (.of A) ⟶ S)
        (h : specRing (Spec.preimage (b ≫ r)).hom ≫ f = s),
        Matrix.toLin (basisAt f β r b s h) (basisAt f β r b s h) (m.map (evalRing b)) ∘ₗ
          Matrix.toLin (basisAt f β r b s h) (basisAt f β r b s h) (m'.map (evalRing b)) =
            LinearMap.id := by
      intro m m' hm A _ b s h
      rw [← Matrix.toLin_mul, ← Matrix.map_mul, hm, Matrix.map_one _ (map_zero _) (map_one _),
        Matrix.toLin_one]
    let φ : QAut 𝓜 (r ≫ f) :=
      { app := fun A _ b s h => LinearEquiv.ofLinearMap
          (Matrix.toLin (basisAt f β r b s (specRing_preimage f r h))
            (basisAt f β r b s (specRing_preimage f r h)) (u.val.map (evalRing b)))
          (Matrix.toLin (basisAt f β r b s (specRing_preimage f r h))
            (basisAt f β r b s (specRing_preimage f r h)) ((u⁻¹).val.map (evalRing b)))
          (hmul _ _ u.mul_inv A b s _) (hmul _ _ u.inv_mul A b s _)
        app_res := fun g _ _ hc _ _ _ _ hs x => res_toLin f β r u.val g hc _ _ hs x }
    refine ⟨φ, Units.ext ?_⟩
    change matrixHom f β r φ = u.val
    ext i j
    refine section_ext fun A _ b => ?_
    have h1 := congrFun (congrFun (matrixHom_map f β r φ A b _ rfl) i) j
    refine h1.trans ?_
    exact congrFun (congrFun (LinearMap.toMatrix_toLin _ _ (u.val.map (evalRing b))) i) j

end Matrix

include h𝓜 in
/-- A locally free module of rank `n` has a basis locally on `S`. -/
theorem exists_local_basis (z : S) : ∃ (R : Type u) (_ : CommRing R) (f : Spec (.of R) ⟶ S),
    IsOpenImmersion f ∧ z ∈ Set.range f ∧ Nonempty (Module.Basis (Fin n) R (𝓜.obj R f)) := by
  obtain ⟨i, w, rfl⟩ := S.affineOpenCover.openCover.exists_eq z
  let R : Type u := S.affineOpenCover.X i
  let a : Spec (.of R) ⟶ S := S.affineOpenCover.f i
  have ha : IsOpenImmersion a := S.affineOpenCover.openCover.map_prop i
  have := h𝓜.finite R a
  have := h𝓜.projective R a
  let p : PrimeSpectrum R := w
  let M := 𝓜.obj R a
  let Rp := Localization.AtPrime p.asIdeal
  have : Module.FinitePresentation R M := Module.finitePresentation_of_projective R M
  have hfree : Module.Free Rp (LocalizedModule.AtPrime p.asIdeal M) := by
    have h1 : p ∈ Module.freeLocus R M := by
      rw [Module.freeLocus_eq_univ]
      trivial
    exact (Module.mem_freeLocus).1 h1
  let bp : Module.Basis (Fin n) Rp (LocalizedModule.AtPrime p.asIdeal M) :=
    Module.finBasisOfFinrankEq _ _ (h𝓜.rank R a p)
  obtain ⟨g, hg, b', -⟩ := Module.FinitePresentation.exists_basis_localizedModule_powers
    p.asIdeal.primeCompl (LocalizedModule.mkLinearMap p.asIdeal.primeCompl M) Rp bp
  let Rg := Localization.Away g
  have hopen : IsOpenImmersion (specStr R Rg) := IsOpenImmersion.of_isLocalization g
  have hrange : w ∈ Set.range (specStr R Rg) := by
    have h1 : Set.range (specStr R Rg) = (PrimeSpectrum.basicOpen g : Set (PrimeSpectrum R)) :=
      PrimeSpectrum.localization_away_comap_range Rg g
    rw [h1]
    exact hg
  obtain ⟨w', hw'⟩ := hrange
  refine ⟨Rg, inferInstance, specStr R Rg ≫ a, inferInstance, ⟨w', ?_⟩, ⟨?_⟩⟩
  · exact (Scheme.Hom.comp_apply _ _ w').trans (congrArg a hw')
  · exact (b'.map (LocalizedModule.equivTensorProduct (.powers g) M)).map
      (𝓜.compEquiv a Rg (specStr R Rg ≫ a) rfl)

open scoped MonObj in
/-- thSz9ZHDK9o-37247 (10:20:47) [prop] If `𝓜` is locally free of rank `n` on an arbitrary scheme
`S`, the functor `T ↦ Aut(𝓜_T)`, with values in the groups, is representable by a scheme over `S`,
which is thus a group scheme over `S`; and it is locally isomorphic to `GL_n`: `S` is covered by
open subschemes `Spec R` on which `𝓜` has a basis, and for the schemes `T` over `Spec R` the matrix
in this basis is an isomorphism of `Aut(𝓜_T)` with the group `GL_n(Γ(T, 𝒪_T))`, functorial in
`T`. -/
@[buffalo "thSz9ZHDK9o-37247"]
theorem prop_37247_scheme (𝓜 : QCoh S) (n : ℕ) (h𝓜 : 𝓜.IsLocallyFree n) :
    (∃ (P : Over S) (_ : GrpObj P) (e : ∀ Z : Over S, (Z ⟶ P) ≃ QAut 𝓜 Z.hom),
      (∀ (Z : Over S) (g g' : Z ⟶ P), e Z (g * g') = e Z g * e Z g') ∧
      ∀ (Z Z' : Over S) (q : Z' ⟶ Z) (g : Z ⟶ P),
        e Z' (q ≫ g) = QAut.comap q.left (Over.w q) (e Z g)) ∧
    ∀ z : S, ∃ (R : Type u) (_ : CommRing R) (f : Spec (.of R) ⟶ S), IsOpenImmersion f ∧
      z ∈ Set.range f ∧
      ∃ Ψ : ∀ {T : Scheme.{u}} (r : T ⟶ Spec (.of R)),
          QAut 𝓜 (r ≫ f) ≃* Matrix.GeneralLinearGroup (Fin n) Γ(T, ⊤),
        ∀ {T T' : Scheme.{u}} (r : T ⟶ Spec (.of R)) (q : T' ⟶ T) (φ : QAut 𝓜 (r ≫ f)),
          (Ψ (q ≫ r) (QAut.comap q (Category.assoc _ _ _).symm φ)).val =
            (Ψ r φ).val.map q.appTop := by
  refine ⟨?_, fun z => ?_⟩
  · obtain ⟨P, ⟨α⟩⟩ := exists_representableBy_autFunctor h𝓜
    let _ : GrpObj P := GrpObj.ofRepresentableBy P (autFunctor 𝓜) α
    refine ⟨P, inferInstance, fun Z => α.homEquiv, fun Z g g' => ?_, fun Z Z' q g =>
      α.homEquiv_comp q g⟩
    exact homEquiv'_mul (autFunctor 𝓜) α g g'
  · obtain ⟨R, _, f, hf, hz, ⟨β⟩⟩ := exists_local_basis h𝓜 z
    refine ⟨R, inferInstance, f, hf, hz,
      fun r => MulEquiv.ofBijective _ (matrixHom_bijective f β r), ?_⟩
    intro T T' r q φ
    change matrixHom f β (q ≫ r) (QAut.comap q (Category.assoc _ _ _).symm φ) =
      (matrixHom f β r φ).map q.appTop
    ext i j
    refine section_ext fun A _ b => ?_
    have h1 := congrFun (congrFun (matrixHom_map f β (q ≫ r)
      (QAut.comap q (Category.assoc _ _ _).symm φ) A b _ rfl) i) j
    have h2 := congrFun (congrFun (matrixHom_map f β r φ A (b ≫ q) (b ≫ (q ≫ r) ≫ f)
      (by simp only [Category.assoc])) i) j
    have h3 : ∀ γ : Γ(T, ⊤), evalRing b (q.appTop γ) = evalRing (b ≫ q) γ := by
      intro γ
      have h : (b ≫ q).appTop ≫ (Scheme.ΓSpecIso (.of A)).hom =
          q.appTop ≫ b.appTop ≫ (Scheme.ΓSpecIso (.of A)).hom := by
        rw [Scheme.Hom.comp_appTop, Category.assoc]
      exact (ConcreteCategory.congr_hom h γ).symm
    refine h1.trans (Eq.trans ?_ (h2.symm.trans (h3 _).symm))
    have h4 : basisAt f β (q ≫ r) b (b ≫ (q ≫ r) ≫ f) (specRing_preimage f (q ≫ r) rfl) =
        basisAt f β r (b ≫ q) (b ≫ (q ≫ r) ≫ f)
          (specRing_preimage f r (by simp only [Category.assoc])) := by
      refine Module.Basis.eq_of_apply_eq fun l => ?_
      rw [basisAt_apply, basisAt_apply]
      exact 𝓜.res_congr (by rw [Category.assoc]) _ _ _
    rw [h4]
    rfl

end

end Buffalo.AG.Part05
