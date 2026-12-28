/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.InternalHom.Basic
import Grothendieck.Attr

/-!
# Buffalo lectures, algebraic geometry, part 3: the sheaf of homomorphisms on an affine scheme

Entry `thSz9ZHDK9o-3792` of `docs/buffalo-ag/index.tex`. For modules `M` and `N` over a ring `R`,
with `M` finitely presented, the sheaf `ℋom(M~, N~)` on `Spec R` is the sheaf associated with the
module `Hom_R(M, N)`.

A section of `ℋom(M~, N~)` over `D(f)` is determined by the homomorphism `M_f → N_f` which it
induces on the sections over `D(f)`; the homomorphisms `M → N` give such sections, and as `M` is
finitely presented, `Hom(M_f, N_f)` is the localization of `Hom(M, N)`.

## Main results

* `sheafHom`: the internal `Hom` of two sheaves of modules on `Spec R`.
* `evalHom_bijective`: its sections over `D(f)`, for `M~` and `N~`, are the homomorphisms
  `M_f → N_f`.
* `isIso_tildeHomMap`: the canonical morphism `Hom_R(M, N)~ ⟶ ℋom(M~, N~)` is an isomorphism.
* `evalHom_tildeHomMap`: on global sections, it sends `u : M → N` to a homomorphism `M~ ⟶ N~` which
  induces `u`.

## References

* the Buffalo lectures on algebraic geometry (1973), video `thSz9ZHDK9o`, 1:03:12
-/

@[expose] public section

namespace Buffalo.AG.Part03

open CategoryTheory AlgebraicGeometry Scheme.Modules Opposite TopologicalSpace MonoidalClosed
open PrimeSpectrum

universe u

/-- If `Hom(M, N) ≃ H₀ → H₁` is a homomorphism and `H₁ → Hom(M_f, N_f)` is injective, if `f` is
invertible on `H₁` and if the composite is the localization of homomorphisms, then for `M` finitely
presented `H₁ = Hom(M_f, N_f)`, and `H₁` is the localization of `H₀`. -/
theorem bijective_and_isLocalizedModule {R M N M' N' H₀ H₁ : Type*} [CommRing R] [AddCommGroup M]
    [AddCommGroup N] [AddCommGroup M'] [AddCommGroup N'] [AddCommGroup H₀] [AddCommGroup H₁]
    [Module R M] [Module R N] [Module R M'] [Module R N'] [Module R H₀] [Module R H₁]
    [Module.FinitePresentation R M] (f : R) (a : M →ₗ[R] M') (b : N →ₗ[R] N')
    [IsLocalizedModule (.powers f) a] [IsLocalizedModule (.powers f) b]
    (e : (M →ₗ[R] N) ≃ₗ[R] H₀) (ρ : H₀ →ₗ[R] H₁) (ψ : H₁ →ₗ[R] M' →ₗ[R] N')
    (hψ : Function.Injective ψ) (hf : IsUnit (algebraMap R (Module.End R H₁) f))
    (h : ∀ u x, ψ (ρ (e u)) (a x) = b (u x)) :
    Function.Bijective ψ ∧ IsLocalizedModule (.powers f) ρ := by
  let L := IsLocalizedModule.map (.powers f) a b
  have hL : IsLocalizedModule (.powers f) L := inferInstance
  have h1 : ψ ∘ₗ ρ ∘ₗ e.toLinearMap = L := by
    refine LinearMap.ext fun u ↦ IsLocalizedModule.ext (.powers f) a
      (IsLocalizedModule.map_units b) (LinearMap.ext fun x ↦ ?_)
    exact (h u x).trans (IsLocalizedModule.map_apply (.powers f) a b u x).symm
  have h2 : Function.Bijective ψ := by
    refine ⟨hψ, fun y ↦ ?_⟩
    obtain ⟨⟨u, s⟩, hu⟩ := IsLocalizedModule.surj (.powers f) L y
    obtain ⟨n, hn⟩ := s.property
    have h3 := hf.pow n
    rw [← map_pow, show f ^ n = s from hn] at h3
    obtain ⟨z, hz⟩ := ((Module.End.isUnit_iff _).1 h3).2 (ρ (e u))
    refine ⟨z, ((Module.End.isUnit_iff _).1 (IsLocalizedModule.map_units L s)).1 ?_⟩
    change (s : R) • ψ z = (s : R) • y
    rw [← ψ.map_smul]
    exact (congrArg ψ hz).trans ((LinearMap.congr_fun h1 u).trans hu.symm)
  refine ⟨h2, ?_⟩
  rwa [← IsLocalizedModule.comp_iff_of_bijective_right (S := .powers f) e.toLinearMap e.bijective,
    ← IsLocalizedModule.comp_iff_of_bijective_left (S := .powers f) ψ h2, h1]

noncomputable section

variable {R : CommRingCat.{u}}

/-- The sheaf of homomorphisms between two sheaves of modules on `Spec R`: its sections over `U`
are the homomorphisms `F|_U ⟶ G|_U`. -/
def sheafHom (F G : (Spec R).Modules) : (Spec R).Modules :=
  let F' : SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf (Spec R).sheaf) := F
  let G' : SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf (Spec R).sheaf) := G
  (ihom F').obj G'

/-- The sections of `sheafHom F G` over `U` are the homomorphisms from `F|_U` to `G|_U`. -/
def sheafHomEquiv (F G : (Spec R).Modules) (U : (Spec R).Opens) :
    (sheafHom F G).val.obj (op U) ≃ (SheafOfModules.over F U ⟶ SheafOfModules.over G U) :=
  SheafOfModules.ihomObjEquiv (R := (Spec R).sheaf) F G U

/-- The value on the sections over `V` of a section of `sheafHom F G` over `U ⊇ V`. -/
def evalAt {F G : (Spec R).Modules} {U V : (Spec R).Opens} (g : V ⟶ U)
    (s : Γ(sheafHom F G, U)) (m : Γ(F, V)) : Γ(G, V) :=
  (sheafHomEquiv F G U s).val.app (op (Over.mk g)) m

section Eval

variable {F G : (Spec R).Modules} {U V : (Spec R).Opens}

theorem evalAt_add (g : V ⟶ U) (s t : Γ(sheafHom F G, U)) (m : Γ(F, V)) :
    evalAt g (s + t) m = evalAt g s m + evalAt g t m :=
  SheafOfModules.ihomObjEquiv_add_app (R := (Spec R).sheaf) F G U s t g m

theorem evalAt_smul (g : V ⟶ U) (r : Γ(Spec R, U))
    (s : Γ(sheafHom F G, U)) (m : Γ(F, V)) :
    evalAt g (r • s) m = (Spec R).presheaf.map g.op r • evalAt g s m :=
  SheafOfModules.ihomObjEquiv_smul_app (R := (Spec R).sheaf) F G U r s g m

theorem evalAt_map {W : (Spec R).Opens} (g : V ⟶ U) (h : W ⟶ V)
    (s : Γ(sheafHom F G, U)) (m : Γ(F, W)) :
    evalAt h ((sheafHom F G).presheaf.map g.op s) m = evalAt (h ≫ g) s m :=
  SheafOfModules.ihomObjEquiv_map_app (R := (Spec R).sheaf) F G s g h m

theorem evalAt_apply_add (g : V ⟶ U) (s : Γ(sheafHom F G, U))
    (m n : Γ(F, V)) : evalAt g s (m + n) = evalAt g s m + evalAt g s n :=
  ((sheafHomEquiv F G U s).val.app (op (Over.mk g))).hom.map_add m n

theorem evalAt_apply_smul (g : V ⟶ U) (s : Γ(sheafHom F G, U))
    (r : Γ(Spec R, V)) (m : Γ(F, V)) :
    evalAt g s (r • m) = r • evalAt g s m :=
  ((sheafHomEquiv F G U s).val.app (op (Over.mk g))).hom.map_smul r m

theorem map_evalAt {W : (Spec R).Opens} (g : V ⟶ U) (h : W ⟶ V)
    (s : Γ(sheafHom F G, U)) (m : Γ(F, V)) :
    G.presheaf.map h.op (evalAt g s m) = evalAt (h ≫ g) s (F.presheaf.map h.op m) :=
  (PresheafOfModules.naturality_apply (sheafHomEquiv F G U s).val
    (Over.homMk h : Over.mk (h ≫ g) ⟶ Over.mk g).op m).symm

theorem sheafHom_ext {s t : Γ(sheafHom F G, U)}
    (h : ∀ (V : (Spec R).Opens) (g : V ⟶ U) (m : Γ(F, V)), evalAt g s m = evalAt g t m) :
    s = t := by
  apply (sheafHomEquiv F G U).injective
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro W
  refine ModuleCat.hom_ext (LinearMap.ext fun m ↦ ?_)
  exact h W.unop.left W.unop.hom m

/-- A section of `sheafHom F G` over `U` induces an `R`-linear map from the sections of `F` over `U`
to those of `G`. -/
def evalHom (U : (Spec R).Opens) :
    Γ(sheafHom F G, U) →ₗ[R] Γ(F, U) →ₗ[R] Γ(G, U) where
  toFun s :=
    { toFun := evalAt (𝟙 U) s
      map_add' := evalAt_apply_add (𝟙 U) s
      map_smul' := fun r m ↦ evalAt_apply_smul (𝟙 U) s _ m }
  map_add' s t := LinearMap.ext fun m ↦ evalAt_add (𝟙 U) s t m
  map_smul' r s := LinearMap.ext fun m ↦ by
    refine (evalAt_smul (𝟙 U) _ s m).trans ?_
    exact congrArg (fun x : Γ(Spec R, U) ↦ x • evalAt (𝟙 U) s m)
      (ConcreteCategory.congr_hom ((Spec R).presheaf.map_id (op U)) _)

theorem evalAt_apply_smul_spec (g : V ⟶ U) (s : Γ(sheafHom F G, U)) (r : R) (m : Γ(F, V)) :
    evalAt g s (r • m) = r • evalAt g s m :=
  evalAt_apply_smul g s _ m

theorem evalHom_apply (U : (Spec R).Opens) (s : Γ(sheafHom F G, U)) (m : Γ(F, U)) :
    evalHom U s m = evalAt (𝟙 U) s m := rfl

section Tilde

variable {M N : ModuleCat.{u} R}

theorem evalAt_restrict_eq {r : R} (h : (basicOpen r : (Spec R).Opens) ⟶ V) (g : V ⟶ U)
    {s t : Γ(sheafHom (tilde M) (tilde N), U)} (hst : evalHom U s = evalHom U t)
    (m : Γ(tilde M, V)) :
    (tilde N).presheaf.map h.op (evalAt g s m) = (tilde N).presheaf.map h.op (evalAt g t m) := by
  let D : (Spec R).Opens := basicOpen r
  let g' : D ⟶ U := h ≫ g
  let m' : Γ(tilde M, D) := (tilde M).presheaf.map h.op m
  obtain ⟨⟨a, ⟨_, n, rfl⟩⟩, ha⟩ :=
    IsLocalizedModule.surj (Submonoid.powers r) (tilde.toOpen M (basicOpen r)).hom m'
  have key (s : Γ(sheafHom (tilde M) (tilde N), U)) :
      r ^ n • evalAt g' s m' =
        (tilde N).presheaf.map g'.op (evalHom U s ((tilde.toOpen M U).hom a)) := by
    refine (evalAt_apply_smul_spec _ _ _ _).symm.trans ?_
    refine Eq.trans ?_ (map_evalAt (𝟙 U) g' s _).symm
    exact congrArg (evalAt g' s) ha
  refine (map_evalAt g h s m).trans (Eq.trans ?_ (map_evalAt g h t m).symm)
  refine ((isSMulRegular_of_le_basicOpen (M := tilde N) (U := D) (f := r) le_rfl).pow n) ?_
  exact (key s).trans ((congrArg (fun w ↦ (tilde N).presheaf.map g'.op
    (w ((tilde.toOpen M U).hom a))) hst).trans (key t).symm)

theorem evalHom_injective (U : (Spec R).Opens) :
    Function.Injective (evalHom (F := tilde M) (G := tilde N) U) := fun s t hst ↦ by
  refine sheafHom_ext fun V g m ↦ ?_
  -- check on the sections over the open sets `D(r)`, where the sections of `M~` are fractions
  apply TopCat.Presheaf.IsSheaf.section_ext (modulesSpecToSheaf.obj (tilde N)).property
  intro x hxV
  obtain ⟨_, ⟨_, ⟨r, rfl⟩, rfl⟩, hxr, hrV : basicOpen _ ≤ _⟩ :=
    PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open hxV V.isOpen
  refine ⟨basicOpen r, hrV, hxr, ?_⟩
  exact evalAt_restrict_eq (homOfLE hrV) g hst m

/-- The sections of `M~` over `U` which come from `M`. -/
def sec (M : ModuleCat.{u} R) (U : (Spec R).Opens) : M →ₗ[R] Γ(tilde M, U) :=
  (tilde.toOpen M U).hom

theorem map_sec {U V : (Spec R).Opens} (g : V ⟶ U) (x : M) :
    (tilde M).presheaf.map g.op (sec M U x) = sec M V x := rfl

theorem sec_top_bijective (M : ModuleCat.{u} R) : Function.Bijective (sec M ⊤) :=
  ConcreteCategory.bijective_of_isIso (tilde.toOpen M ⊤)

theorem evalHom_top_surjective :
    Function.Surjective (evalHom (F := tilde M) (G := tilde N) ⊤) := fun w ↦ by
  let eM := LinearEquiv.ofBijective _ (sec_top_bijective M)
  let eN := LinearEquiv.ofBijective _ (sec_top_bijective N)
  let u : M ⟶ N := ModuleCat.ofHom (eN.symm.toLinearMap ∘ₗ w ∘ₗ eM.toLinearMap)
  refine ⟨(sheafHomEquiv _ _ ⊤).symm (SheafOfModules.Hom.over (tilde.map u) ⊤),
    LinearMap.ext fun y ↦ ?_⟩
  obtain ⟨x, rfl⟩ := (sec_top_bijective M).2 y
  have h1 : evalAt (𝟙 ⊤) ((sheafHomEquiv _ _ ⊤).symm (SheafOfModules.Hom.over (tilde.map u) ⊤))
      (sec M ⊤ x) = (modulesSpecToSheaf.map (tilde.map u)).hom.app (op ⊤) (sec M ⊤ x) :=
    congrArg (fun α : SheafOfModules.over (tilde M) ⊤ ⟶ SheafOfModules.over (tilde N) ⊤ ↦
      α.val.app (op (Over.mk (𝟙 ⊤))) (sec M ⊤ x)) (Equiv.apply_symm_apply _ _)
  refine h1.trans ((ConcreteCategory.congr_hom (tilde.toOpen_map_app u ⊤) x).trans ?_)
  exact eN.apply_symm_apply _

variable (M N) in
/-- The global sections of `sheafHom M~ N~` are the homomorphisms `M → N`. -/
def homEquivSections : (M →ₗ[R] N) ≃ₗ[R] Γ(sheafHom (tilde M) (tilde N), ⊤) :=
  (LinearEquiv.arrowCongr (LinearEquiv.ofBijective _ (sec_top_bijective M))
    (LinearEquiv.ofBijective _ (sec_top_bijective N))).trans
    (LinearEquiv.ofBijective _ ⟨evalHom_injective ⊤, evalHom_top_surjective⟩).symm

/-- The global section of `sheafHom M~ N~` defined by `u : M → N` acts on the sections coming from
`M` as `u`. -/
theorem evalHom_homEquivSections (u : M →ₗ[R] N) (x : M) :
    evalHom ⊤ (homEquivSections M N u) (sec M ⊤ x) = sec N ⊤ (u x) := by
  let eM := LinearEquiv.ofBijective _ (sec_top_bijective M)
  let eN := LinearEquiv.ofBijective _ (sec_top_bijective N)
  have h1 : evalHom ⊤ (homEquivSections M N u) = LinearEquiv.arrowCongr eM eN u :=
    (LinearEquiv.ofBijective _ ⟨evalHom_injective ⊤, evalHom_top_surjective⟩).apply_symm_apply _
  rw [h1, LinearEquiv.arrowCongr_apply]
  exact congrArg (fun z ↦ eN (u z)) (eM.symm_apply_apply x)

/-- The open set `D(f)` of the scheme `Spec R`. -/
abbrev dOpen (f : R) : (Spec R).Opens := basicOpen f

variable (M N) in
/-- The restriction to `D(f)` of the global sections of `sheafHom M~ N~`. -/
def restrictHom (f : R) : Γ(sheafHom (tilde M) (tilde N), ⊤) →ₗ[R]
    Γ(sheafHom (tilde M) (tilde N), (dOpen f)) :=
  ((modulesSpecToSheaf.obj (sheafHom (tilde M) (tilde N))).obj.map (homOfLE le_top).op).hom

theorem evalHom_restrictHom (f : R) (u : M →ₗ[R] N) (x : M) :
    evalHom _ (restrictHom M N f (homEquivSections M N u)) (sec M (dOpen f) x) =
      sec N (dOpen f) (u x) := by
  let D : (Spec R).Opens := dOpen f
  let g : D ⟶ ⊤ := homOfLE le_top
  refine (evalAt_map g (𝟙 D) (homEquivSections M N u) (sec M D x)).trans ?_
  refine (map_evalAt (𝟙 ⊤) g (homEquivSections M N u) (sec M ⊤ x)).symm.trans ?_
  exact congrArg ((tilde N).presheaf.map g.op) (evalHom_homEquivSections u x)

instance (f : R) : IsLocalizedModule (Submonoid.powers f) (sec M (dOpen f)) :=
  inferInstanceAs (IsLocalizedModule.Away f (tilde.toOpen M (basicOpen f)).hom)

variable [Module.FinitePresentation R M]

/-- The two assertions on the sections over `D(f)` used for the comparison. -/
theorem evalHom_bijective_and_isLocalizedModule (f : R) :
    Function.Bijective (evalHom (F := tilde M) (G := tilde N) (dOpen f)) ∧
      IsLocalizedModule (Submonoid.powers f) (restrictHom M N f) :=
  bijective_and_isLocalizedModule f (sec M (dOpen f)) (sec N (dOpen f)) (homEquivSections M N)
    (restrictHom M N f) (evalHom (dOpen f)) (evalHom_injective _)
    (isUnit_algebraMap_end_of_le_basicOpen f le_rfl) (evalHom_restrictHom f)

/-- **The sections of `ℋom(M~, N~)` over `D(f)` are the homomorphisms `M_f → N_f`** if `M` is
finitely presented. -/
theorem evalHom_bijective (f : R) :
    Function.Bijective (evalHom (F := tilde M) (G := tilde N) (dOpen f)) :=
  (evalHom_bijective_and_isLocalizedModule f).1

instance isIso_fromTildeΓ_sheafHom :
    IsIso (Scheme.Modules.fromTildeΓ (sheafHom (tilde M) (tilde N))) :=
  (isIso_fromTildeΓ_iff_isLocalizing _).2 fun f ↦
    (evalHom_bijective_and_isLocalizedModule (M := M) (N := N) f).2

variable (M N) in
/-- The morphism `Hom_R(M, N)~ ⟶ ℋom(M~, N~)` corresponding to the homomorphisms `M~ ⟶ N~` defined
by the homomorphisms `M → N`. -/
def tildeHomMap : tilde (ModuleCat.of R (M →ₗ[R] N)) ⟶ sheafHom (tilde M) (tilde N) :=
  tilde.map (homEquivSections M N).toModuleIso.hom ≫
    Scheme.Modules.fromTildeΓ (sheafHom (tilde M) (tilde N))

/-- thSz9ZHDK9o-3792 (1:03:12) [prop] **For `M` finitely presented, `Hom_R(M, N)~ ≅ ℋom(M~, N~)`.**
-/
@[buffalo "thSz9ZHDK9o-3792"]
instance isIso_tildeHomMap : IsIso (tildeHomMap M N) := by
  have h1 : IsIso (tilde.map (homEquivSections M N).toModuleIso.hom) :=
    inferInstanceAs (IsIso ((tilde.functor R).map (homEquivSections M N).toModuleIso.hom))
  have h2 : IsIso (Scheme.Modules.fromTildeΓ (sheafHom (tilde M) (tilde N))) :=
    isIso_fromTildeΓ_sheafHom
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ h1 h2

omit [Module.FinitePresentation R M] in
/-- The global section of `ℋom(M~, N~)` which corresponds to `u : M → N` induces `u`. -/
theorem evalHom_tildeHomMap (u : M →ₗ[R] N) (x : M) :
    evalHom ⊤ ((modulesSpecToSheaf.map (tildeHomMap M N)).hom.app (op ⊤)
      (sec (ModuleCat.of R (M →ₗ[R] N)) ⊤ u)) (sec M ⊤ x) = sec N ⊤ (u x) := by
  refine Eq.trans ?_ (evalHom_homEquivSections u x)
  refine congrArg (fun z ↦ evalHom ⊤ z (sec M ⊤ x)) ?_
  let H := sheafHom (tilde M) (tilde N)
  let e := (homEquivSections M N).toModuleIso.hom
  have h1 := ConcreteCategory.congr_hom (tilde.toOpen_map_app e ⊤) u
  have h2 := ConcreteCategory.congr_hom (Scheme.Modules.toOpen_fromTildeΓ_app H ⊤) (e u)
  have h3 : (modulesSpecToSheaf.obj H).obj.map (homOfLE (le_top : (⊤ : (Spec R).Opens) ≤ ⊤)).op =
      𝟙 _ := (modulesSpecToSheaf.obj H).obj.map_id _
  exact (congrArg ((modulesSpecToSheaf.map H.fromTildeΓ).hom.app (op ⊤)) h1).trans
    (h2.trans (ConcreteCategory.congr_hom h3 _))

end Tilde

end Eval

end

end Buffalo.AG.Part03
