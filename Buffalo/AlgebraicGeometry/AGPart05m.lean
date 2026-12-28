/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.AlgebraicGeometry.AGPart05l
import Grothendieck.Attr

/-!
# Buffalo, algebraic geometry, part 05: the `𝔾_m`-torsor over a projective bundle

For a quasi-coherent module `𝓜` on a scheme `S`, let `𝐕*` be the functor of the epimorphisms
`𝓜_T → 𝒪_T` on the schemes `T` over `S` (the vector bundle of `𝓜` without its zero section). The
units of `Γ(T, 𝒪_T)` act on `𝐕*(T)`, and `𝐕* → 𝐏(𝓜)`, `u ↦ 𝓜_T / Ker u`, is a torsor under `𝔾_m`:
the group acts simply transitively on the non-empty fibres, and every point of `𝐏(𝓜)` lifts to `𝐕*`
locally for the Zariski topology. The fibre over an invertible quotient `L` is the set of the
trivializations `L ≃ 𝒪_T`.

## Implementation notes

As in `AGPart05k`, the modules, their quotients and their homomorphisms are given by their values on
the affine schemes over `T`.

## References

* the Buffalo lectures on algebraic geometry (1973), 21 June 1973, video `thSz9ZHDK9o`,
  8:33:58–8:40:32 (`docs/buffalo-ag/index.tex`)
-/

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry TensorProduct Module.Grassmannian

universe u

namespace Buffalo.AG.Part05

noncomputable section

variable {S : Scheme.{u}} {𝓜 : QCoh S} {T : Scheme.{u}} {t : T ⟶ S}

/-! ### Global sections and affine points -/

/-- The value of a global section of `𝒪_T` on `b : Spec A ⟶ T`. -/
def evalRing {A : Type u} [CommRing A] (b : Spec (.of A) ⟶ T) : Γ(T, ⊤) →+* A :=
  (b.appTop ≫ (Scheme.ΓSpecIso (.of A)).hom).hom

theorem comp_evalRing {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B)
    (b : Spec (.of A) ⟶ T) : (f.comp (evalRing b)) = evalRing (specRing f ≫ b) := by
  have h : (b.appTop ≫ (Scheme.ΓSpecIso (.of A)).hom) ≫ CommRingCat.ofHom f =
      (specRing f ≫ b).appTop ≫ (Scheme.ΓSpecIso (.of B)).hom := by
    rw [Scheme.Hom.comp_appTop, Category.assoc, Category.assoc, Scheme.ΓSpecIso_naturality]
  exact congrArg CommRingCat.Hom.hom h

theorem evalRing_apply {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B)
    {b : Spec (.of A) ⟶ T} {c : Spec (.of B) ⟶ T} (hc : specRing f ≫ b = c) (γ : Γ(T, ⊤)) :
    f (evalRing b γ) = evalRing c γ := by
  subst hc
  exact RingHom.congr_fun (comp_evalRing f b) γ

/-- A global section is determined by its values on the affine schemes over `T`. -/
theorem section_ext {γ δ : Γ(T, ⊤)}
    (h : ∀ (A : Type u) [CommRing A] (b : Spec (.of A) ⟶ T), evalRing b γ = evalRing b δ) :
    γ = δ := by
  refine Scheme.OpenCover.ext_elem (U := ⊤) γ δ T.affineOpenCover.openCover fun i => ?_
  have h1 := h (T.affineOpenCover.X i) (T.affineOpenCover.f i)
  exact (ConcreteCategory.bijective_of_isIso
    (Scheme.ΓSpecIso (T.affineOpenCover.X i)).hom).injective h1

/-- Compatible elements of the rings `A`, for `Spec A ⟶ T`, define a global section of `𝒪_T`. -/
theorem exists_section (g : ∀ (A : Type u) [CommRing A] (_ : Spec (.of A) ⟶ T), A)
    (hg : ∀ {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B) (b : Spec (.of A) ⟶ T),
      f (g A b) = g B (specRing f ≫ b)) :
    ∃ γ : Γ(T, ⊤), ∀ (A : Type u) [CommRing A] (b : Spec (.of A) ⟶ T), evalRing b γ = g A b := by
  let Z := MvPolynomial PUnit.{u + 1} (ULift.{u} ℤ)
  let X : Z := MvPolynomial.X PUnit.unit
  let ev : ∀ {A : Type u} [CommRing A], A → (Z →+* A) := fun {A} _ a =>
    MvPolynomial.eval₂Hom ((Int.castRingHom A).comp ULift.ringEquiv.toRingHom) fun _ => a
  have hev : ∀ {A : Type u} [CommRing A] (a : A), ev a X = a := fun a =>
    MvPolynomial.eval₂Hom_X' _ _ _
  have hev' : ∀ {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B) (a : A),
      f.comp (ev a) = ev (f a) := by
    intro A B _ _ f a
    refine MvPolynomial.ringHom_ext (fun r => ?_) fun _ => ?_
    · rw [RingHom.comp_apply]
      refine (congrArg f (MvPolynomial.eval₂Hom_C _ _ r)).trans
        (Eq.trans ?_ (MvPolynomial.eval₂Hom_C _ _ r).symm)
      exact map_intCast f _
    · exact (congrArg f (hev a)).trans (hev (f a)).symm
  let F : ∀ {A : CommRingCat.{u}}, (Spec A ⟶ T) → (Spec A ⟶ Spec (.of Z)) := fun {A} b =>
    Spec.map (CommRingCat.ofHom (ev (g A b)))
  have hF : ∀ {A B : CommRingCat.{u}} (φ : Spec B ⟶ Spec A) (b : Spec A ⟶ T),
      F (φ ≫ b) = φ ≫ F b := by
    intro A B φ b
    obtain ⟨χ, rfl⟩ := Spec.map_surjective φ
    have h1 : χ.hom (g A b) = g B (Spec.map χ ≫ b) := hg χ.hom b
    change Spec.map (CommRingCat.ofHom (ev (g B (Spec.map χ ≫ b)))) = _
    rw [← h1, ← hev' χ.hom (g A b)]
    exact Spec.map_comp (CommRingCat.ofHom (ev (g A b))) χ
  let φ : T ⟶ Spec (.of Z) := Scheme.homOfAffinePoints F hF
  refine ⟨φ.appTop ((Scheme.ΓSpecIso (.of Z)).inv X), fun A _ b => ?_⟩
  have h1 : b ≫ φ = specRing (ev (g A b)) := Scheme.comp_homOfAffinePoints F hF b
  have h2 : (Scheme.ΓSpecIso (.of Z)).inv ≫ φ.appTop ≫ b.appTop ≫
      (Scheme.ΓSpecIso (.of A)).hom = CommRingCat.ofHom (ev (g A b)) := by
    rw [← Scheme.Hom.comp_appTop_assoc, h1, Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]
  exact (ConcreteCategory.congr_hom h2 X).trans (hev _)

/-! ### Epimorphisms to the structure sheaf -/

variable (𝓜 t) in
/-- The points of `𝐕*` with values in `t : T ⟶ S`: the epimorphisms `𝓜_T → 𝒪_T`. -/
@[ext]
structure QSurj where
  /-- The homomorphism on `b : Spec A ⟶ T`. -/
  app (A : Type u) [CommRing A] (b : Spec (.of A) ⟶ T) (s : Spec (.of A) ⟶ S) (h : b ≫ t = s) :
    𝓜.obj A s →ₗ[A] A
  /-- Compatibility with base change. -/
  app_res {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B) {b : Spec (.of A) ⟶ T}
    {c : Spec (.of B) ⟶ T} (hc : specRing f ≫ b = c) {s : Spec (.of A) ⟶ S}
    {s' : Spec (.of B) ⟶ S} (h : b ≫ t = s) (h' : c ≫ t = s') (hs : specRing f ≫ s = s')
    (x : 𝓜.obj A s) : app B c s' h' (𝓜.res f hs x) = f (app A b s h x)
  /-- The homomorphism is an epimorphism. -/
  surj (A : Type u) [CommRing A] (b : Spec (.of A) ⟶ T) (s : Spec (.of A) ⟶ S) (h : b ≫ t = s) :
    Function.Surjective (app A b s h)

namespace QSurj

theorem ext_app {v w : QSurj 𝓜 t} (H : ∀ (A : Type u) [CommRing A] (b : Spec (.of A) ⟶ T)
    (s : Spec (.of A) ⟶ S) (h : b ≫ t = s) (x : 𝓜.obj A s), v.app A b s h x = w.app A b s h x) :
    v = w := by
  obtain ⟨v, hv, hv'⟩ := v
  obtain ⟨w, hw, hw'⟩ := w
  obtain rfl : @v = @w := by
    funext A _ b s h
    exact LinearMap.ext fun x => H A b s h x
  rfl

/-- The inverse image of an epimorphism along `g : T' ⟶ T`. -/
def comap (v : QSurj 𝓜 t) {T' : Scheme.{u}} {t' : T' ⟶ S} (g : T' ⟶ T) (hg : g ≫ t = t') :
    QSurj 𝓜 t' where
  app A _ b s h := v.app A (b ≫ g) s (by rw [Category.assoc, hg, h])
  app_res f _ _ hc _ _ h h' hs x :=
    v.app_res f (by rw [← Category.assoc, hc]) (by rw [Category.assoc, hg, h])
      (by rw [Category.assoc, hg, h']) hs x
  surj A _ b s h := v.surj A (b ≫ g) s _

/-- The units of `Γ(T, 𝒪_T)` act on the epimorphisms `𝓜_T → 𝒪_T`. -/
instance : MulAction (Γ(T, ⊤))ˣ (QSurj 𝓜 t) where
  smul γ v :=
    { app := fun A _ b s h => evalRing b (γ : Γ(T, ⊤)) • v.app A b s h
      app_res := fun {A B} _ _ f b c hc s s' h h' hs x => by
        change evalRing c (γ : Γ(T, ⊤)) * v.app B c s' h' (𝓜.res f hs x) =
          f (evalRing b (γ : Γ(T, ⊤)) * v.app A b s h x)
        rw [map_mul, evalRing_apply f hc, v.app_res f hc h h' hs]
      surj := fun A _ b s h a => by
        obtain ⟨x, hx⟩ := v.surj A b s h (evalRing b ((γ⁻¹ : (Γ(T, ⊤))ˣ) : Γ(T, ⊤)) * a)
        refine ⟨x, ?_⟩
        change evalRing b (γ : Γ(T, ⊤)) * v.app A b s h x = a
        rw [hx, ← mul_assoc, ← map_mul, Units.mul_inv, map_one, one_mul] }
  one_smul v := ext_app fun A _ b s h x => by
    change evalRing b 1 * v.app A b s h x = _
    rw [map_one, one_mul]
  mul_smul γ δ v := ext_app fun A _ b s h x => by
    change evalRing b ((γ : Γ(T, ⊤)) * δ) * v.app A b s h x =
      evalRing b (γ : Γ(T, ⊤)) * (evalRing b (δ : Γ(T, ⊤)) * v.app A b s h x)
    rw [map_mul, mul_assoc]

theorem smul_app (γ : (Γ(T, ⊤))ˣ) (v : QSurj 𝓜 t) (A : Type u) [CommRing A]
    (b : Spec (.of A) ⟶ T) (s : Spec (.of A) ⟶ S) (h : b ≫ t = s) (x : 𝓜.obj A s) :
    (γ • v).app A b s h x = evalRing b (γ : Γ(T, ⊤)) * v.app A b s h x :=
  rfl

/-- The invertible quotient `𝓜_T / Ker u`: the morphism `𝐕* → 𝐏(𝓜)` on the points. -/
def toQuot (v : QSurj 𝓜 t) : QFam 𝓜 1 t where
  pt A _ b s h := ofSurjective (v.app A b s h) (v.surj A b s h) fun p => by
    have : Nontrivial A := p.nontrivial
    rw [Module.rankAtStalk_self]
    rfl
  map_pt {A B} _ _ f b c hc s s' h h' hs := by
    obtain ⟨N', hN'⟩ := exists_map_pt f hs (ofSurjective (k := 1) (v.app A b s h)
      (v.surj A b s h) fun p => by
        have : Nontrivial A := p.nontrivial
        rw [Module.rankAtStalk_self]
        rfl)
    rw [← hN']
    refine congrArg _ (grassmannian_eq_of_le ?_).symm
    rw [hN', Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    rw [toSubmodule_ofSurjective, SetLike.mem_coe, LinearMap.mem_ker] at hx
    rw [toSubmodule_ofSurjective, SetLike.mem_coe, LinearMap.mem_ker, v.app_res f hc h h' hs, hx,
      map_zero]

theorem mem_toQuot (v : QSurj 𝓜 t) (A : Type u) [CommRing A] (b : Spec (.of A) ⟶ T)
    (s : Spec (.of A) ⟶ S) (h : b ≫ t = s) (x : 𝓜.obj A s) :
    x ∈ (v.toQuot.pt A b s h).toSubmodule ↔ v.app A b s h x = 0 := by
  refine Iff.trans ?_ LinearMap.mem_ker
  exact (toSubmodule_ofSurjective (k := 1) (v.app A b s h) _ _) ▸ Iff.rfl

theorem toQuot_eq_iff {v : QSurj 𝓜 t} {y : QFam 𝓜 1 t} :
    v.toQuot = y ↔ ∀ (A : Type u) [CommRing A] (b : Spec (.of A) ⟶ T) (s : Spec (.of A) ⟶ S)
      (h : b ≫ t = s) (x : 𝓜.obj A s), x ∈ (y.pt A b s h).toSubmodule ↔ v.app A b s h x = 0 := by
  constructor
  · rintro rfl A _ b s h x
    exact v.mem_toQuot A b s h x
  · intro H
    exact QFam.ext fun A _ b s h => Module.Grassmannian.ext (Submodule.ext fun x =>
      (v.mem_toQuot A b s h x).trans (H A b s h x).symm)

/-- `𝐕* → 𝐏(𝓜)` is a morphism of functors. -/
theorem toQuot_comap (v : QSurj 𝓜 t) {T' : Scheme.{u}} {t' : T' ⟶ S} (g : T' ⟶ T)
    (hg : g ≫ t = t') : (v.comap g hg).toQuot = v.toQuot.comap g hg :=
  toQuot_eq_iff.2 fun A _ b s _ x => v.mem_toQuot A (b ≫ g) s _ x

/-- Two epimorphisms with the same kernel differ by a unique unit. -/
theorem existsUnique_smul {v w : QSurj 𝓜 t} (h : v.toQuot = w.toQuot) :
    ∃! γ : (Γ(T, ⊤))ˣ, γ • v = w := by
  -- the factor from `v` to `w`, for two epimorphisms with the same kernel
  have key : ∀ {v w : QSurj 𝓜 t}, v.toQuot = w.toQuot → ∃ γ : Γ(T, ⊤),
      ∀ (A : Type u) [CommRing A] (b : Spec (.of A) ⟶ T) (s : Spec (.of A) ⟶ S) (h : b ≫ t = s)
        (x : 𝓜.obj A s), w.app A b s h x = evalRing b γ * v.app A b s h x := by
    intro v w h
    have hker : ∀ (A : Type u) [CommRing A] (b : Spec (.of A) ⟶ T) (x : 𝓜.obj A (b ≫ t)),
        v.app A b _ rfl x = 0 → w.app A b _ rfl x = 0 := fun A _ b x hx =>
      (w.mem_toQuot A b _ rfl x).1 (h ▸ (v.mem_toQuot A b _ rfl x).2 hx)
    choose e he using fun (A : Type u) [CommRing A] (b : Spec (.of A) ⟶ T) =>
      v.surj A b (b ≫ t) rfl 1
    have hmul : ∀ (A : Type u) [CommRing A] (b : Spec (.of A) ⟶ T) (x : 𝓜.obj A (b ≫ t)),
        w.app A b _ rfl x = w.app A b _ rfl (e A b) * v.app A b _ rfl x := by
      intro A _ b x
      have h1 : v.app A b _ rfl (x - v.app A b _ rfl x • e A b) = 0 := by
        rw [map_sub, map_smul, he, smul_eq_mul, mul_one, sub_self]
      have h2 := hker A b _ h1
      rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at h2
      rw [h2, mul_comm]
    obtain ⟨γ, hγ⟩ := exists_section (T := T) (fun A _ b => w.app A b _ rfl (e A b)) (by
      intro A B _ _ f b
      have hs : specRing f ≫ b ≫ t = (specRing f ≫ b) ≫ t := (Category.assoc _ _ _).symm
      rw [← w.app_res f rfl rfl rfl hs, hmul B, v.app_res f rfl rfl rfl hs, he, map_one, mul_one])
    refine ⟨γ, fun A _ b s h x => ?_⟩
    subst h
    rw [hγ, ← hmul]
  obtain ⟨γ, hγ⟩ := key h
  obtain ⟨δ, hδ⟩ := key h.symm
  have hone : ∀ {v w : QSurj 𝓜 t} {γ δ : Γ(T, ⊤)},
      (∀ (A : Type u) [CommRing A] (b : Spec (.of A) ⟶ T) (s : Spec (.of A) ⟶ S) (h : b ≫ t = s)
        (x : 𝓜.obj A s), w.app A b s h x = evalRing b γ * v.app A b s h x) →
      (∀ (A : Type u) [CommRing A] (b : Spec (.of A) ⟶ T) (s : Spec (.of A) ⟶ S) (h : b ≫ t = s)
        (x : 𝓜.obj A s), v.app A b s h x = evalRing b δ * w.app A b s h x) → γ * δ = 1 := by
    intro v w γ δ h1 h2
    refine section_ext fun A _ b => ?_
    obtain ⟨x, hx⟩ := w.surj A b _ rfl 1
    have h3 := h1 A b _ rfl x
    rw [h2, hx, mul_one, ← map_mul] at h3
    rw [← h3, map_one]
  refine ⟨⟨γ, δ, hone hγ hδ, hone hδ hγ⟩, ext_app fun A _ b s h x => (hγ A b s h x).symm, ?_⟩
  rintro γ' rfl
  refine Units.ext (section_ext fun A _ b => ?_)
  obtain ⟨x, hx⟩ := v.surj A b _ rfl 1
  have h3 := hγ A b _ rfl x
  rw [smul_app, hx, mul_one, mul_one] at h3
  exact h3

theorem toQuot_smul (γ : (Γ(T, ⊤))ˣ) (v : QSurj 𝓜 t) : (γ • v).toQuot = v.toQuot := by
  refine toQuot_eq_iff.2 fun A _ b s h x => ?_
  rw [mem_toQuot, smul_app]
  have h1 : IsUnit (evalRing b (γ : Γ(T, ⊤))) := γ.isUnit.map (evalRing b)
  exact (h1.mul_right_eq_zero).symm

end QSurj

/-! ### Local triviality -/

/-- A compatible family of sections whose images are bases of the invertible quotient `y` defines
an epimorphism with kernel `y`. -/
theorem exists_qsurj_of_basis (y : QFam 𝓜 1 t)
    (e : ∀ (A : Type u) [CommRing A] (b : Spec (.of A) ⟶ T) (s : Spec (.of A) ⟶ S),
      b ≫ t = s → 𝓜.obj A s)
    (he : ∀ {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B) {b : Spec (.of A) ⟶ T}
      {c : Spec (.of B) ⟶ T} (_ : specRing f ≫ b = c) {s : Spec (.of A) ⟶ S}
      {s' : Spec (.of B) ⟶ S} (h : b ≫ t = s) (h' : c ≫ t = s') (hs : specRing f ≫ s = s'),
        𝓜.res f hs (e A b s h) = e B c s' h')
    (hb : ∀ (A : Type u) [CommRing A] (b : Spec (.of A) ⟶ T) (s : Spec (.of A) ⟶ S)
      (h : b ≫ t = s), Function.Bijective ((y.pt A b s h).toSubmodule.mkQ ∘ₗ
        Fintype.linearCombination A fun _ : Fin 1 => e A b s h)) :
    ∃ v : QSurj 𝓜 t, v.toQuot = y := by
  let β : ∀ (A : Type u) [CommRing A] (b : Spec (.of A) ⟶ T) (s : Spec (.of A) ⟶ S)
      (h : b ≫ t = s), (Fin 1 → A) ≃ₗ[A] 𝓜.obj A s ⧸ (y.pt A b s h).toSubmodule :=
    fun A _ b s h => LinearEquiv.ofBijective _ (hb A b s h)
  have hβ : ∀ (A : Type u) [CommRing A] (b : Spec (.of A) ⟶ T) (s : Spec (.of A) ⟶ S)
      (h : b ≫ t = s) (c : Fin 1 → A),
      β A b s h c = (y.pt A b s h).toSubmodule.mkQ (c 0 • e A b s h) := by
    intro A _ b s h c
    refine congrArg (y.pt A b s h).toSubmodule.mkQ ?_
    rw [Fintype.linearCombination_apply, Fin.sum_univ_one]
  let app : ∀ (A : Type u) [CommRing A] (b : Spec (.of A) ⟶ T) (s : Spec (.of A) ⟶ S)
      (_ : b ≫ t = s), 𝓜.obj A s →ₗ[A] A := fun A _ b s h =>
    LinearMap.proj 0 ∘ₗ (β A b s h).symm.toLinearMap ∘ₗ (y.pt A b s h).toSubmodule.mkQ
  -- the characteristic property of the coordinate
  have happ : ∀ (A : Type u) [CommRing A] (b : Spec (.of A) ⟶ T) (s : Spec (.of A) ⟶ S)
      (h : b ≫ t = s) (x : 𝓜.obj A s) (a : A),
      app A b s h x = a ↔ x - a • e A b s h ∈ (y.pt A b s h).toSubmodule := by
    intro A _ b s h x a
    have h1 : β A b s h (fun _ => a) = (y.pt A b s h).toSubmodule.mkQ (a • e A b s h) :=
      hβ A b s h _
    have h2 : app A b s h x = a ↔
        (β A b s h).symm ((y.pt A b s h).toSubmodule.mkQ x) = fun _ => a := by
      constructor
      · intro h2
        funext i
        rw [Subsingleton.elim i 0]
        exact h2
      · intro h2
        exact congrFun h2 0
    rw [h2, LinearEquiv.symm_apply_eq, h1]
    exact Submodule.Quotient.eq _
  refine ⟨⟨app, ?_, ?_⟩, ?_⟩
  · intro A B _ _ f b c hc s s' h h' hs x
    rw [happ]
    have h1 := (happ A b s h x _).1 rfl
    have h2 : 𝓜.res f hs (x - app A b s h x • e A b s h) ∈ (y.pt B c s' h').toSubmodule := by
      rw [y.map_pt f hc h h' hs]
      exact Submodule.subset_span ⟨_, h1, rfl⟩
    rwa [map_sub, LinearMap.map_smulₛₗ, he f hc h h' hs] at h2
  · intro A _ b s h a
    refine ⟨a • e A b s h, (happ A b s h _ a).2 ?_⟩
    rw [sub_self]
    exact zero_mem _
  · refine QSurj.toQuot_eq_iff.2 fun A _ b s h x => ?_
    refine Iff.trans ?_ (happ A b s h x 0).symm
    rw [zero_smul, sub_zero]

theorem preimage_specRing_comp {R : CommRingCat.{u}} {A B : Type u} [CommRing A] [CommRing B]
    (f : A →+* B) (v : Spec (.of A) ⟶ Spec R) :
    (Spec.preimage (specRing f ≫ v)).hom = f.comp (Spec.preimage v).hom := by
  have h : Spec.preimage (specRing f ≫ v) = Spec.preimage v ≫ CommRingCat.ofHom f := by
    apply Spec.map_injective
    rw [Spec.map_preimage, Spec.map_comp, Spec.map_preimage]
  rw [h]
  rfl

section Local

variable {R : Type u} [CommRing R] {W : Scheme.{u}} (j : W ⟶ Spec (.of R))

/-- The inverse images of a section on `Spec R` along the morphisms `Spec A ⟶ W ⟶ Spec R` are
compatible. -/
theorem res_preimage (f : Spec (.of R) ⟶ S) (x : 𝓜.obj R f) {A B : Type u} [CommRing A]
    [CommRing B] (g : A →+* B) {b : Spec (.of A) ⟶ W} {c : Spec (.of B) ⟶ W}
    (hc : specRing g ≫ b = c) {s : Spec (.of A) ⟶ S} {s' : Spec (.of B) ⟶ S}
    (h : specRing (Spec.preimage (b ≫ j)).hom ≫ f = s)
    (h' : specRing (Spec.preimage (c ≫ j)).hom ≫ f = s') (hs : specRing g ≫ s = s') :
    𝓜.res g hs (𝓜.res (Spec.preimage (b ≫ j)).hom h x) =
      𝓜.res (Spec.preimage (c ≫ j)).hom h' x := by
  have h1 : (Spec.preimage (c ≫ j)).hom = g.comp (Spec.preimage (b ≫ j)).hom := by
    rw [← hc, Category.assoc]
    exact preimage_specRing_comp g _
  have h2 : specRing (g.comp (Spec.preimage (b ≫ j)).hom) ≫ f = s' := by rw [← h1, h']
  exact (𝓜.res_comp _ g _ hs h2 x).trans (𝓜.res_congr h1.symm _ _ _)

/-- Over a scheme `W ⟶ Spec R` where the quotient `y` is in the chart of a section `x`, the image
of `x` is a basis of the quotient. -/
theorem bijective_of_range_subset (a : Spec (.of R) ⟶ T) (y : QFam 𝓜 1 t)
    (x : Fin 1 → 𝓜.obj R (a ≫ t))
    (hx : Set.range (j ≫ (toFamily (a ≫ t) (𝟙 _) (Category.id_comp _) (y.comap a rfl)).toHom) ⊆
      Set.range (chartι R x))
    (A : Type u) [CommRing A] (b : Spec (.of A) ⟶ W) (s : Spec (.of A) ⟶ S)
    (h : b ≫ (j ≫ a) ≫ t = s) (h0 : specRing (Spec.preimage (b ≫ j)).hom ≫ a ≫ t = s) :
    Function.Bijective (((y.comap (j ≫ a) rfl).pt A b s h).toSubmodule.mkQ ∘ₗ
      Fintype.linearCombination A fun _ : Fin 1 =>
        𝓜.res (Spec.preimage (b ≫ j)).hom h0 (x 0)) := by
  let _ : Algebra R A := (Spec.preimage (b ≫ j)).hom.toAlgebra
  let F : QuotientFamily (𝓜.obj R (a ≫ t)) 1 (𝟙 (Spec (.of R))) :=
    toFamily (a ≫ t) (𝟙 _) (Category.id_comp _) (y.comap a rfl)
  have hb : b ≫ j = specStr R A := (Spec.map_preimage _).symm
  obtain rfl : specStr R A ≫ a ≫ t = s := h0
  have h1 : F.pt A (b ≫ j) ((Category.comp_id _).trans hb) ∈
      chart A (fun i => (1 : A) ⊗ₜ[R] x i) := by
    rw [← factors_chartι_iff, ← F.comp_toHom, Category.assoc]
    rintro _ ⟨q, rfl⟩
    exact hx ⟨b q, (Scheme.Hom.comp_apply _ _ q).symm⟩
  have h3 : F.pt A (b ≫ j) ((Category.comp_id _).trans hb) =
      (𝓜.compEquiv (a ≫ t) A (specStr R A ≫ a ≫ t) rfl).symm.grassmannianCongr
        ((y.comap (j ≫ a) rfl).pt A b (specStr R A ≫ a ≫ t) h) :=
    congrArg (𝓜.compEquiv (a ≫ t) A (specStr R A ≫ a ≫ t) rfl).symm.grassmannianCongr
      (y.pt_congr (Category.assoc _ _ _) _ _ _)
  rw [h3] at h1
  have h4 := (mem_chart_grassmannianCongr
    (𝓜.compEquiv (a ≫ t) A (specStr R A ≫ a ≫ t) rfl) _ _).2 h1
  rw [← LinearEquiv.grassmannianCongr_symm, Equiv.apply_symm_apply, mem_chart_iff] at h4
  have h5 : (𝓜.compEquiv (a ≫ t) A (specStr R A ≫ a ≫ t) rfl) ∘
      (fun i => (1 : A) ⊗ₜ[R] x i) =
        fun _ : Fin 1 => 𝓜.res (algebraMap R A) rfl (x 0) := by
    funext i
    rw [Function.comp_apply, QCoh.compEquiv_tmul, one_smul, Subsingleton.elim i 0]
  rw [h5] at h4
  exact h4

end Local

/-- Locally for the Zariski topology, every invertible quotient of `𝓜_T` is defined by an
epimorphism `𝓜_T → 𝒪_T`. -/
theorem exists_local_lift (y : QFam 𝓜 1 t) (z : T) :
    ∃ (W : Scheme.{u}) (q : W ⟶ T), IsOpenImmersion q ∧ z ∈ Set.range q ∧
      ∃ v : QSurj 𝓜 (q ≫ t), v.toQuot = y.comap q rfl := by
  obtain ⟨i, w, rfl⟩ := T.affineOpenCover.openCover.exists_eq z
  let R : Type u := T.affineOpenCover.X i
  let a : Spec (.of R) ⟶ T := T.affineOpenCover.f i
  have ha : IsOpenImmersion a := T.affineOpenCover.openCover.map_prop i
  let F := toFamily (a ≫ t) (𝟙 _) (Category.id_comp _) (y.comap a rfl)
  obtain ⟨x, p, hp⟩ := chartι_jointly_surjective (F.toHom w)
  let V : (Spec (.of R)).Opens := F.toHom ⁻¹ᵁ (chartι R x).opensRange
  have hw : w ∈ V := ⟨p, hp⟩
  have hV : Set.range (V.ι ≫ F.toHom) ⊆ Set.range (chartι R x) := by
    rintro _ ⟨q, rfl⟩
    exact (congrArg (· ∈ Set.range (chartι R x)) (Scheme.Hom.comp_apply V.ι F.toHom q)).mpr
      q.property
  have hs₀ : ∀ {A : Type u} [CommRing A] (b : Spec (.of A) ⟶ V.toScheme) (s : Spec (.of A) ⟶ S),
      b ≫ (V.ι ≫ a) ≫ t = s → specRing (Spec.preimage (b ≫ V.ι)).hom ≫ a ≫ t = s := by
    intro A _ b s h
    have h1 : specRing (Spec.preimage (b ≫ V.ι)).hom = b ≫ V.ι := Spec.map_preimage _
    rw [h1, ← h, Category.assoc, Category.assoc]
  refine ⟨V.toScheme, V.ι ≫ a, inferInstance,
    ⟨⟨w, hw⟩, Scheme.Hom.comp_apply V.ι a ⟨w, hw⟩⟩, ?_⟩
  exact exists_qsurj_of_basis (y.comap (V.ι ≫ a) rfl)
    (fun A _ b s h => 𝓜.res (Spec.preimage (b ≫ V.ι)).hom (hs₀ b s h) (x 0))
    (fun g _ _ hc _ _ _ _ hs => res_preimage V.ι (a ≫ t) (x 0) g hc _ _ hs)
    fun A _ b s h => bijective_of_range_subset V.ι a y x hV A b s h (hs₀ b s h)

/-! ### Trivializations -/

/-- The trivializations `L ≃ 𝒪_T` of an invertible quotient `L` of `𝓜_T`. -/
structure Trivialization (y : QFam 𝓜 1 t) where
  /-- The isomorphism on `b : Spec A ⟶ T`. -/
  equiv (A : Type u) [CommRing A] (b : Spec (.of A) ⟶ T) (s : Spec (.of A) ⟶ S) (h : b ≫ t = s) :
    (𝓜.obj A s ⧸ (y.pt A b s h).toSubmodule) ≃ₗ[A] A
  /-- Compatibility with base change. -/
  equiv_res {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B) {b : Spec (.of A) ⟶ T}
    {c : Spec (.of B) ⟶ T} (hc : specRing f ≫ b = c) {s : Spec (.of A) ⟶ S}
    {s' : Spec (.of B) ⟶ S} (h : b ≫ t = s) (h' : c ≫ t = s') (hs : specRing f ≫ s = s')
    (x : 𝓜.obj A s) : equiv B c s' h' ((y.pt B c s' h').toSubmodule.mkQ (𝓜.res f hs x)) =
      f (equiv A b s h ((y.pt A b s h).toSubmodule.mkQ x))

theorem Trivialization.ext_equiv {y : QFam 𝓜 1 t} {φ ψ : Trivialization y}
    (H : ∀ (A : Type u) [CommRing A] (b : Spec (.of A) ⟶ T) (s : Spec (.of A) ⟶ S) (h : b ≫ t = s)
      (x : 𝓜.obj A s), φ.equiv A b s h ((y.pt A b s h).toSubmodule.mkQ x) =
        ψ.equiv A b s h ((y.pt A b s h).toSubmodule.mkQ x)) : φ = ψ := by
  obtain ⟨φ, hφ⟩ := φ
  obtain ⟨ψ, hψ⟩ := ψ
  obtain rfl : @φ = @ψ := by
    funext A _ b s h
    refine LinearEquiv.ext fun q => ?_
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
    exact H A b s h x
  rfl

/-- The epimorphism `𝓜_T → L ≃ 𝒪_T` defined by a trivialization of `L`. -/
def Trivialization.toQSurj {y : QFam 𝓜 1 t} (φ : Trivialization y) : QSurj 𝓜 t where
  app A _ b s h := (φ.equiv A b s h).toLinearMap ∘ₗ (y.pt A b s h).toSubmodule.mkQ
  app_res f _ _ hc _ _ h h' hs x := φ.equiv_res f hc h h' hs x
  surj A _ b s h := (φ.equiv A b s h).surjective.comp (Submodule.mkQ_surjective _)

theorem Trivialization.toQuot_toQSurj {y : QFam 𝓜 1 t} (φ : Trivialization y) :
    φ.toQSurj.toQuot = y := by
  refine QSurj.toQuot_eq_iff.2 fun A _ b s h x => ?_
  change _ ↔ φ.equiv A b s h ((y.pt A b s h).toSubmodule.mkQ x) = 0
  rw [LinearEquiv.map_eq_zero_iff, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]

/-- The trivialization of `𝓜_T / Ker u` defined by `u`. -/
def QSurj.trivialization {y : QFam 𝓜 1 t} (v : QSurj 𝓜 t) (hv : v.toQuot = y) :
    Trivialization y where
  equiv A _ b s h := LinearEquiv.ofBijective
    ((y.pt A b s h).toSubmodule.liftQ (v.app A b s h) fun x hx =>
      LinearMap.mem_ker.2 ((QSurj.toQuot_eq_iff.1 hv A b s h x).1 hx)) (by
    constructor
    · refine (injective_iff_map_eq_zero _).2 fun q hx => ?_
      obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
      refine (Submodule.Quotient.mk_eq_zero _).2 ?_
      exact (QSurj.toQuot_eq_iff.1 hv A b s h x).2 hx
    · intro a
      obtain ⟨x, hx⟩ := v.surj A b s h a
      exact ⟨(y.pt A b s h).toSubmodule.mkQ x, hx⟩)
  equiv_res f _ _ hc _ _ h h' hs x := v.app_res f hc h h' hs x

/-- The points of `𝐕*` over a point `L` of `𝐏(𝓜)` are the trivializations of `L`. -/
def fibreEquiv (y : QFam 𝓜 1 t) : {v : QSurj 𝓜 t // v.toQuot = y} ≃ Trivialization y where
  toFun v := v.val.trivialization v.property
  invFun φ := ⟨φ.toQSurj, φ.toQuot_toQSurj⟩
  left_inv _ := Subtype.ext (QSurj.ext_app fun _ _ _ _ _ _ => rfl)
  right_inv _ := Trivialization.ext_equiv fun _ _ _ _ _ _ => rfl

/-- thSz9ZHDK9o-31232 (8:40:32) [prop] Let `h : T ⟶ 𝐏(𝓜)` be a morphism over `S`, defining the
invertible quotient `L` of `𝓜_T` (the inverse image of the universal quotient). The points of `𝐕*`
above `h`, i.e. the epimorphisms `u : 𝓜_T → 𝒪_T` such that the quotient `𝓜_T / Ker u` corresponds to
`h`, are the isomorphisms of `L` with `𝒪_T`: `φ : L ≃ 𝒪_T` corresponds to `𝓜_T → L ≃ 𝒪_T`. -/
@[buffalo "thSz9ZHDK9o-31232"]
theorem prop_31232_scheme (𝓜 : QCoh S) (h : T ⟶ (bundle 𝓜 1).left)
    (hh : h ≫ (bundle 𝓜 1).hom = t) :
    ∃ e : {v : QSurj 𝓜 t // ((bundleEquiv 𝓜 1 t).symm v.toQuot).val = h} ≃
        Trivialization ((univ 𝓜 1).comap h hh),
      ∀ v (A : Type u) [CommRing A] (b : Spec (.of A) ⟶ T) (s : Spec (.of A) ⟶ S) (hb : b ≫ t = s)
        (x : 𝓜.obj A s), v.val.app A b s hb x =
          (e v).equiv A b s hb ((((univ 𝓜 1).comap h hh).pt A b s hb).toSubmodule.mkQ x) := by
  have key : ∀ v : QSurj 𝓜 t, ((bundleEquiv 𝓜 1 t).symm v.toQuot).val = h ↔
      v.toQuot = (univ 𝓜 1).comap h hh := by
    intro v
    rw [← bundleEquiv_eq, ← Equiv.symm_apply_eq]
    exact ⟨fun h1 => Subtype.ext h1, fun h1 => congrArg Subtype.val h1⟩
  exact ⟨(Equiv.subtypeEquivRight key).trans (fibreEquiv _), fun _ _ _ _ _ _ _ => rfl⟩

/-- thSz9ZHDK9o-30838 (8:33:58) [prop] Let `𝐕*` be the functor of the epimorphisms `𝓜_T → 𝒪_T` (the
vector bundle of `𝓜` minus its zero section). The morphism `𝐕* → 𝐏(𝓜)`, `u ↦ 𝓜_T / Ker u`, is a
`𝔾_m`-torsor and `𝐏(𝓜) = 𝐕* / 𝔾_m`: it is functorial and invariant under `𝔾_m(T) = Γ(T, 𝒪_T)ˣ`; two
points of `𝐕*(T)` with the same image differ by a unique element of `𝔾_m(T)`; and every point of
`𝐏(𝓜)(T)` lifts to `𝐕*` locally on `T`. -/
@[buffalo "thSz9ZHDK9o-30838"]
theorem prop_30838_scheme (𝓜 : QCoh S) :
    ∃ π : ∀ {T : Scheme.{u}} (t : T ⟶ S), QSurj 𝓜 t →
        {h : T ⟶ (bundle 𝓜 1).left // h ≫ (bundle 𝓜 1).hom = t},
      (∀ {T : Scheme.{u}} (t : T ⟶ S) (v : QSurj 𝓜 t), bundleEquiv 𝓜 1 t (π t v) = v.toQuot) ∧
      (∀ {T T' : Scheme.{u}} (t : T ⟶ S) (t' : T' ⟶ S) (g : T' ⟶ T) (hg : g ≫ t = t')
        (v : QSurj 𝓜 t), (π t' (v.comap g hg)).val = g ≫ (π t v).val) ∧
      (∀ {T : Scheme.{u}} (t : T ⟶ S) (v w : QSurj 𝓜 t),
        π t v = π t w ↔ ∃! γ : (Γ(T, ⊤))ˣ, γ • v = w) ∧
      ∀ {T : Scheme.{u}} (t : T ⟶ S) (h : T ⟶ (bundle 𝓜 1).left)
        (_ : h ≫ (bundle 𝓜 1).hom = t) (z : T),
        ∃ (W : Scheme.{u}) (q : W ⟶ T), IsOpenImmersion q ∧ z ∈ Set.range q ∧
          ∃ v : QSurj 𝓜 (q ≫ t), (π (q ≫ t) v).val = q ≫ h := by
  refine ⟨fun t v => (bundleEquiv 𝓜 1 t).symm v.toQuot,
    fun t v => (bundleEquiv 𝓜 1 t).apply_symm_apply _, ?_, ?_, ?_⟩
  · intro T T' t t' g hg v
    let h := (bundleEquiv 𝓜 1 t).symm v.toQuot
    have hh : (g ≫ h.val) ≫ (bundle 𝓜 1).hom = t' := by rw [Category.assoc, h.property, hg]
    have h1 := bundleEquiv_comp t g t' hg h.val h.property hh
    have h2 : bundleEquiv 𝓜 1 t ⟨h.val, h.property⟩ = v.toQuot :=
      (bundleEquiv 𝓜 1 t).apply_symm_apply _
    rw [h2, ← v.toQuot_comap] at h1
    exact congrArg Subtype.val ((bundleEquiv 𝓜 1 t').symm_apply_eq.2 h1.symm)
  · intro T t v w
    rw [(bundleEquiv 𝓜 1 t).symm.injective.eq_iff]
    constructor
    · exact fun h => QSurj.existsUnique_smul h
    · rintro ⟨γ, rfl, -⟩
      exact (QSurj.toQuot_smul γ v).symm
  · intro T t h hh z
    obtain ⟨W, q, hq, hz, v, hv⟩ := exists_local_lift (bundleEquiv 𝓜 1 t ⟨h, hh⟩) z
    refine ⟨W, q, hq, hz, v, ?_⟩
    have hh' : (q ≫ h) ≫ (bundle 𝓜 1).hom = q ≫ t := by rw [Category.assoc, hh]
    have h1 := bundleEquiv_comp t q (q ≫ t) rfl h hh hh'
    rw [← hv] at h1
    exact congrArg Subtype.val ((bundleEquiv 𝓜 1 (q ≫ t)).symm_apply_eq.2 h1.symm)

end

end Buffalo.AG.Part05
