/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import StacksFrontier.AlgebraicGeometry.Modules.QuasicoherentLocal
import Grothendieck.Attr

/-!
# Buffalo lectures, algebraic groups, part 2: representations of `D(M)` over any base

Entry `_lTf_L0yvrU-29397` of `docs/buffalo-groupes/index.tex`: over an arbitrary base scheme `S`,
the representations of `D(M)_S` on quasi-coherent modules are the `M`-graded quasi-coherent
modules.

The group `D(M)_S` is affine over `S`, with algebra `𝒪_S[M] = ⨁_M 𝒪_S`, so that
`F ⊗ 𝒪_S[M] = ⨁_M F`. A representation of `D(M)_S` on `F` is, as over an affine base
(`GroupesPart02i`), a comodule: a morphism `δ : F ⟶ ⨁_M F` with `(δ ⊗ 1) δ = (1 ⊗ Δ) δ` and
`(1 ⊗ ε) δ = 1`, where `Δ(m) = m ⊗ m` and `ε(m) = 1`. These two conditions only involve direct
sums, and the equivalence with graded objects holds in every category with direct sums where
idempotents split.

## Main definitions

* `Rep M C`: the comodules under `𝒪[M]` in a category `C` with coproducts.
* `gradedToRep`: the representation defined by a graded object.
* `Rep.act`: the action on `F` of a point of `D(M)`.

## Main results

* `gradedToRep_isEquivalence`: graded objects and representations form equivalent categories.
* `isQuasicoherent_sigma`, `isStableUnderRetracts_isQuasicoherent`: quasi-coherent modules are
  stable under direct sums and direct summands.
* `qcohGradedToRep_isEquivalence`: the statement for quasi-coherent modules on a scheme.

## References

* the Buffalo lectures on algebraic groups (1973), video `_lTf_L0yvrU`
-/

@[expose] public section

namespace Buffalo.Groupes.Part02

open CategoryTheory Limits AlgebraicGeometry

universe w v u

section Category

variable (M : Type w) (C : Type u) [Category.{v} C] [HasCoproductsOfShape M C]

/-- A representation of `D(M)` in a category with direct sums: an object `F` with a coaction
`δ : F ⟶ F ⊗ 𝒪[M] = ⨁_M F`. -/
structure Rep where
  /-- the underlying object -/
  obj : C
  /-- the coaction -/
  δ : obj ⟶ ∐ fun _ : M ↦ obj
  /-- `(δ ⊗ 1) δ = (1 ⊗ Δ) δ` in `⨁_M ⨁_M F`, where `Δ(m) = m ⊗ m`. -/
  coassoc : δ ≫ Limits.Sigma.map (fun _ ↦ δ) = δ ≫ Sigma.desc fun m ↦
    Sigma.ι (fun _ : M ↦ obj) m ≫ Sigma.ι (fun _ : M ↦ ∐ fun _ : M ↦ obj) m
  /-- `(1 ⊗ ε) δ = 1`, where `ε(m) = 1`. -/
  counit : δ ≫ Sigma.desc (fun _ ↦ 𝟙 obj) = 𝟙 obj

namespace Rep

variable {M C}

/-- A morphism of representations: `δ f = (f ⊗ 1) δ`. -/
@[ext]
structure Hom (F G : Rep M C) where
  /-- the underlying morphism -/
  hom : F.obj ⟶ G.obj
  /-- compatibility with the coactions -/
  comm : hom ≫ G.δ = F.δ ≫ Limits.Sigma.map fun _ ↦ hom

@[simps id_hom comp_hom]
instance : Category (Rep M C) where
  Hom := Hom
  id F := ⟨𝟙 _, by
    rw [Category.id_comp]
    exact (Category.comp_id _).symm.trans (congrArg (F.δ ≫ ·) (Limits.Sigma.hom_ext _ _
      fun m ↦ by simp))⟩
  comp f g := ⟨f.hom ≫ g.hom, by
    rw [Category.assoc, g.comm, reassoc_of% f.comm]
    congr 1
    exact Limits.Sigma.hom_ext _ _ fun m ↦ by simp⟩

@[ext]
theorem hom_ext {F G : Rep M C} {f g : F ⟶ G} (h : f.hom = g.hom) : f = g := Hom.ext h

end Rep

/-- The representation defined by a graded object `(X_m)`: the module `⨁ X_m`, where `X_m` has
weight `m`. -/
@[simps]
noncomputable def gradedToRep : (M → C) ⥤ Rep M C where
  obj X :=
    { obj := ∐ X
      δ := Sigma.desc fun m ↦ Sigma.ι X m ≫ Sigma.ι (fun _ : M ↦ ∐ X) m
      coassoc := Limits.Sigma.hom_ext _ _ fun m ↦ by simp
      counit := Limits.Sigma.hom_ext _ _ fun m ↦ by simp }
  map f := ⟨Limits.Sigma.map f, Limits.Sigma.hom_ext _ _ fun m ↦ by simp⟩
  map_id X := by ext m; simp
  map_comp f g := by ext m; simp

variable {M C}

namespace Rep

/-- An isomorphism of representations from an isomorphism compatible with the coactions. -/
@[simps]
def isoMk {F G : Rep M C} (e : F.obj ≅ G.obj)
    (h : e.hom ≫ G.δ = F.δ ≫ Limits.Sigma.map fun _ ↦ e.hom) : F ≅ G where
  hom := ⟨e.hom, h⟩
  inv := ⟨e.inv, by
    rw [Iso.inv_comp_eq, reassoc_of% h]
    refine (Category.comp_id _).symm.trans (congrArg (F.δ ≫ ·) ?_)
    exact Limits.Sigma.hom_ext _ _ fun m ↦ by simp⟩

/-! ### The action of the points of `D(M)` -/

section Act

variable (F : Rep M C)

/-- The action on `F` of a point `χ` of `D(M)`: it is `(1 ⊗ χ) δ`. The values of `χ` are
endomorphisms of the identity functor, as given by the scalars. -/
noncomputable def act (χ : M → (𝟭 C ⟶ 𝟭 C)) : F.obj ⟶ F.obj :=
  F.δ ≫ Sigma.desc fun m ↦ (χ m).app F.obj

theorem act_one : F.act (fun _ ↦ 𝟙 _) = 𝟙 _ := F.counit

theorem act_comp (χ χ' : M → (𝟭 C ⟶ 𝟭 C)) :
    F.act χ ≫ F.act χ' = F.act fun m ↦ χ m ≫ χ' m := by
  have h : (Sigma.desc fun m ↦ (χ m).app F.obj) ≫ F.δ =
      Limits.Sigma.map (fun _ : M ↦ F.δ) ≫
        Sigma.desc fun m ↦ (χ m).app (∐ fun _ : M ↦ F.obj) :=
    Limits.Sigma.hom_ext _ _ fun m ↦ by simpa using ((χ m).naturality F.δ).symm
  rw [act, act, act, Category.assoc, reassoc_of% h, reassoc_of% F.coassoc]
  congr 1
  refine Limits.Sigma.hom_ext _ _ fun m ↦ ?_
  have h' := (χ m).naturality_assoc (Sigma.ι (fun _ : M ↦ F.obj) m)
    (Sigma.desc fun m ↦ (χ' m).app F.obj)
  simp only [Functor.id_map] at h'
  simpa using h'.trans (by simp)

/-- On the part of weight `m`, a point `χ` acts by `χ(m)`. -/
theorem act_gradedToRep (X : M → C) (χ : M → (𝟭 C ⟶ 𝟭 C)) (m : M) :
    Sigma.ι X m ≫ ((gradedToRep M C).obj X).act χ = (χ m).app (X m) ≫ Sigma.ι X m := by
  change Sigma.ι X m ≫ (Sigma.desc fun m ↦ Sigma.ι X m ≫ Sigma.ι (fun _ : M ↦ ∐ X) m) ≫
    Sigma.desc (fun m ↦ (χ m).app (∐ X)) = _
  simpa using (χ m).naturality (Sigma.ι X m)

end Act

/-! ### The projectors -/

variable [HasZeroMorphisms C] [DecidableEq M] (F : Rep M C)

/-- The projector on the part of weight `m`. -/
noncomputable def proj (m : M) : F.obj ⟶ F.obj := F.δ ≫ Sigma.π (fun _ : M ↦ F.obj) m

@[reassoc]
theorem proj_δ (m : M) : F.proj m ≫ F.δ = F.proj m ≫ Sigma.ι (fun _ : M ↦ F.obj) m := by
  have h := F.coassoc =≫ Sigma.π (fun _ : M ↦ ∐ fun _ : M ↦ F.obj) m
  have h1 : Limits.Sigma.map (fun _ : M ↦ F.δ) ≫ Sigma.π (fun _ : M ↦ ∐ fun _ : M ↦ F.obj) m =
      Sigma.π (fun _ : M ↦ F.obj) m ≫ F.δ := Limits.Sigma.hom_ext _ _ fun n ↦ by
    rcases eq_or_ne n m with rfl | hn
    · simp
    · simp [Sigma.ι_π_of_ne, Sigma.ι_π_of_ne_assoc, hn]
  have h2 : (Sigma.desc fun m ↦ Sigma.ι (fun _ : M ↦ F.obj) m ≫
      Sigma.ι (fun _ : M ↦ ∐ fun _ : M ↦ F.obj) m) ≫ Sigma.π (fun _ : M ↦ ∐ fun _ : M ↦ F.obj) m =
      Sigma.π (fun _ : M ↦ F.obj) m ≫ Sigma.ι (fun _ : M ↦ F.obj) m :=
    Limits.Sigma.hom_ext _ _ fun n ↦ by
      rcases eq_or_ne n m with rfl | hn
      · simp
      · simp [Sigma.ι_π_of_ne, Sigma.ι_π_of_ne_assoc, hn]
  rw [Category.assoc, Category.assoc, h1, h2] at h
  simpa only [proj, Category.assoc] using h

theorem proj_proj (m : M) : F.proj m ≫ F.proj m = F.proj m := by
  conv_lhs => rw [proj.eq_def F m, ← Category.assoc]
  change (F.proj m ≫ F.δ) ≫ _ = _
  rw [proj_δ, Category.assoc, Sigma.ι_π_eq_id, Category.comp_id]

/-- `F` is the sum of its parts. -/
theorem δ_desc_proj : F.δ ≫ Sigma.desc F.proj = 𝟙 F.obj := by
  have h : Sigma.desc F.proj = Limits.Sigma.map (fun _ : M ↦ F.δ) ≫
      Sigma.desc fun m ↦ Sigma.π (fun _ : M ↦ F.obj) m :=
    Limits.Sigma.hom_ext _ _ fun m ↦ by simp [proj]
  rw [h, reassoc_of% F.coassoc, ← F.counit]
  congr 1
  exact Limits.Sigma.hom_ext _ _ fun m ↦ by simp

/-- A representation whose projectors split comes from a graded object. -/
noncomputable def gradedIso (X : M → C) (i : ∀ m, X m ⟶ F.obj) (r : ∀ m, F.obj ⟶ X m)
    (hir : ∀ m, i m ≫ r m = 𝟙 _) (hri : ∀ m, r m ≫ i m = F.proj m) :
    (gradedToRep M C).obj X ≅ F :=
  have hi (m : M) : i m ≫ F.δ = i m ≫ Sigma.ι (fun _ : M ↦ F.obj) m := by
    have : i m = i m ≫ F.proj m := by rw [← hri, reassoc_of% hir]
    rw [this, Category.assoc, Category.assoc, proj_δ]
  have h1 : Sigma.desc i ≫ F.δ ≫ Limits.Sigma.map r = 𝟙 (∐ X) :=
    Limits.Sigma.hom_ext _ _ fun m ↦ by simp [reassoc_of% hi, reassoc_of% hir]
  have h2 : (F.δ ≫ Limits.Sigma.map r) ≫ Sigma.desc i = 𝟙 F.obj := by
    rw [Category.assoc, ← F.δ_desc_proj]
    congr 1
    exact Limits.Sigma.hom_ext _ _ fun m ↦ by simp [hri]
  have h3 : Sigma.desc i ≫ F.δ =
      (Sigma.desc fun m ↦ Sigma.ι X m ≫ Sigma.ι (fun _ : M ↦ ∐ X) m) ≫
        Limits.Sigma.map fun _ ↦ Sigma.desc i :=
    Limits.Sigma.hom_ext _ _ fun m ↦ by simp [hi]
  isoMk { hom := Sigma.desc i, inv := F.δ ≫ Limits.Sigma.map r, hom_inv_id := h1,
          inv_hom_id := h2 } h3

end Rep

section Equivalence

variable [HasZeroMorphisms C]

instance gradedToRep_faithful : (gradedToRep M C).Faithful where
  map_injective {X Y f g} h := by
    classical
    funext m
    have h0 : Limits.Sigma.map f = Limits.Sigma.map g := congrArg Rep.Hom.hom h
    have h1 := congr(Sigma.ι X m ≫ $h0 ≫ Sigma.π Y m)
    rwa [Sigma.ι_map_assoc, Sigma.ι_map_assoc, Sigma.ι_π_eq_id, Category.comp_id,
      Category.comp_id] at h1

instance gradedToRep_full : (gradedToRep M C).Full where
  map_surjective {X Y} g := by
    classical
    obtain ⟨g, hc⟩ := g
    change (∐ X ⟶ ∐ Y) at g
    change g ≫ (Sigma.desc fun m ↦ Sigma.ι Y m ≫ Sigma.ι (fun _ : M ↦ ∐ Y) m) =
      (Sigma.desc fun m ↦ Sigma.ι X m ≫ Sigma.ι (fun _ : M ↦ ∐ X) m) ≫
        Limits.Sigma.map (fun _ ↦ g) at hc
    let θ : (∐ fun _ : M ↦ ∐ Y) ⟶ ∐ Y := Sigma.desc fun m ↦ Sigma.π Y m ≫ Sigma.ι Y m
    have hθ : (Sigma.desc fun m ↦ Sigma.ι Y m ≫ Sigma.ι (fun _ : M ↦ ∐ Y) m) ≫ θ = 𝟙 _ :=
      Limits.Sigma.hom_ext _ _ fun m ↦ by simp [θ]
    refine ⟨fun m ↦ Sigma.ι X m ≫ g ≫ Sigma.π Y m, Rep.hom_ext ?_⟩
    change Limits.Sigma.map (fun m ↦ Sigma.ι X m ≫ g ≫ Sigma.π Y m) = g
    refine Limits.Sigma.hom_ext _ _ fun m ↦ ?_
    have h := congr(Sigma.ι X m ≫ $hc ≫ θ)
    rw [Category.assoc, hθ, Category.comp_id] at h
    simpa [θ] using h.symm

/-- `_lTf_L0yvrU-29397` (8:09:57) [prop] **In a category with direct sums where idempotents split,
the representations of `D(M)` are the `M`-graded objects.** -/
@[buffalo "_lTf_L0yvrU-29397"]
instance gradedToRep_isEquivalence [IsIdempotentComplete C] : (gradedToRep M C).IsEquivalence where
  essSurj.mem_essImage F := by
    classical
    choose X i r hir hri using
      fun m ↦ IsIdempotentComplete.idempotents_split F.obj (F.proj m) (F.proj_proj m)
    exact ⟨X, ⟨F.gradedIso X i r hir hri⟩⟩

variable (M) (P : ObjectProperty C)

/-- The representations on the objects satisfying `P`. -/
abbrev RepOn : Type _ := ObjectProperty.FullSubcategory fun F : Rep M C ↦ P F.obj

/-- The representation defined by a graded object with parts satisfying `P`. -/
noncomputable def gradedToRepOn (hP : ∀ X : M → C, (∀ m, P (X m)) → P (∐ X)) :
    (M → P.FullSubcategory) ⥤ RepOn M P :=
  ObjectProperty.lift _ (Functor.pi (fun _ ↦ P.ι) ⋙ gradedToRep M C) fun X ↦
    hP _ fun m ↦ (X m).property

theorem gradedToRepOn_isEquivalence [IsIdempotentComplete C] [P.IsStableUnderRetracts]
    (hP : ∀ X : M → C, (∀ m, P (X m)) → P (∐ X)) : (gradedToRepOn M P hP).IsEquivalence where
  faithful := ⟨fun {X Y f g} h ↦ by
    have h0 : ((gradedToRepOn M P hP).map f).hom = ((gradedToRepOn M P hP).map g).hom :=
      congrArg (fun φ ↦ InducedCategory.Hom.hom φ) h
    have h1 := (gradedToRep M C).map_injective (X := fun m ↦ (X m).obj) (Y := fun m ↦ (Y m).obj)
      (a₁ := fun m ↦ (f m).hom) (a₂ := fun m ↦ (g m).hom) h0
    funext m
    exact ObjectProperty.hom_ext _ (congrFun h1 m)⟩
  full := ⟨fun {X Y} g ↦ by
    obtain ⟨f, hf⟩ := (gradedToRep M C).map_surjective (X := fun m ↦ (X m).obj)
      (Y := fun m ↦ (Y m).obj) g.hom
    exact ⟨fun m ↦ ObjectProperty.homMk (f m), ObjectProperty.hom_ext _ hf⟩⟩
  essSurj.mem_essImage F := by
    classical
    choose X i r hir hri using
      fun m ↦ IsIdempotentComplete.idempotents_split F.obj.obj (F.obj.proj m) (F.obj.proj_proj m)
    have hX (m : M) : P (X m) := P.prop_of_retract ⟨i m, r m, hir m⟩ F.property
    exact ⟨fun m ↦ ⟨X m, hX m⟩, ⟨ObjectProperty.isoMk _ (F.obj.gradedIso X i r hir hri)⟩⟩

end Equivalence

end Category

section Quasicoherent

variable {S : Scheme.{u}}

/-- Quasi-coherence may be checked on the affine open immersions. -/
theorem isQuasicoherent_of_spec (N : S.Modules)
    (h : ∀ (R : CommRingCat.{u}) (f : Spec R ⟶ S) [IsOpenImmersion f],
      (N.restrict f).IsQuasicoherent) : N.IsQuasicoherent := by
  refine Stacks.Modules.isQuasicoherent_of_restrict N (fun U : S.affineOpens ↦ (U : S.Opens))
    (iSup_affineOpens_eq_top S) fun U ↦ ?_
  let e := U.property.isoSpec
  have := h _ (e.inv ≫ (U : S.Opens).ι)
  have i : (N.restrict (e.inv ≫ (U : S.Opens).ι)).restrict e.hom ≅ N.restrict (U : S.Opens).ι :=
    ((Scheme.Modules.restrictFunctorComp e.hom (e.inv ≫ (U : S.Opens).ι)).app N).symm ≪≫
      (Scheme.Modules.restrictFunctorCongr (by simp)).app N
  exact (SheafOfModules.isQuasicoherent (U : S.Opens).toScheme.ringCatSheaf).prop_of_iso i
    inferInstance

/-- A direct sum of quasi-coherent modules is quasi-coherent. -/
theorem isQuasicoherent_sigma {M : Type u} (F : M → S.Modules) (hF : ∀ m, (F m).IsQuasicoherent) :
    (∐ F).IsQuasicoherent := by
  refine isQuasicoherent_of_spec _ fun R f _ ↦ ?_
  have h (m : M) : IsIso ((F m).restrict f).fromTildeΓ := inferInstance
  let e : (∐ F).restrict f ≅ (tilde.functor R).obj
      (∐ fun m ↦ moduleSpecΓFunctor.obj ((F m).restrict f)) :=
    (PreservesCoproduct.iso (Scheme.Modules.restrictFunctor f) F) ≪≫
      Limits.Sigma.mapIso (fun m ↦ (asIso ((F m).restrict f).fromTildeΓ).symm) ≪≫
        (PreservesCoproduct.iso (tilde.functor R) _).symm
  exact (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf).prop_of_iso e.symm inferInstance

/-- A direct summand of a quasi-coherent module is quasi-coherent. -/
instance isStableUnderRetracts_isQuasicoherent :
    ObjectProperty.IsStableUnderRetracts (C := S.Modules)
      (SheafOfModules.isQuasicoherent S.ringCatSheaf) where
  of_retract {N N' : S.Modules} h hN' := by
    have : N'.IsQuasicoherent := hN'
    refine isQuasicoherent_of_spec _ fun R f _ ↦ ?_
    let h' := h.map (Scheme.Modules.restrictFunctor f)
    rw [isQuasicoherent_iff_isIso_fromTildeΓ]
    have hi : IsIso (N'.restrict f).fromTildeΓ := inferInstance
    let ν := Scheme.Modules.fromTildeΓNatTrans (R := R)
    let H : RetractArrow (ν.app (N.restrict f)) (ν.app (N'.restrict f)) :=
      { i := Arrow.homMk ((moduleSpecΓFunctor ⋙ tilde.functor R).map h'.i) h'.i
          (ν.naturality h'.i)
        r := Arrow.homMk ((moduleSpecΓFunctor ⋙ tilde.functor R).map h'.r) h'.r
          (ν.naturality h'.r)
        retract := Arrow.hom_ext _ _
          (((moduleSpecΓFunctor ⋙ tilde.functor R).map_comp _ _).symm.trans
            ((congrArg _ h'.retract).trans ((moduleSpecΓFunctor ⋙ tilde.functor R).map_id _)))
          h'.retract }
    exact (MorphismProperty.isomorphisms _).of_retract H hi

variable (S) in
/-- The representation of `D(M)_S` defined by an `M`-graded quasi-coherent module. -/
noncomputable def qcohGradedToRep (M : Type u) :
    (M → (SheafOfModules.isQuasicoherent S.ringCatSheaf).FullSubcategory) ⥤
      RepOn (C := S.Modules) M (SheafOfModules.isQuasicoherent S.ringCatSheaf) :=
  gradedToRepOn (C := S.Modules) M _ isQuasicoherent_sigma

/-- `_lTf_L0yvrU-29397` (8:09:57) [prop] **Over an arbitrary base scheme `S`, the representations of
`D(M)_S` on quasi-coherent modules are the `M`-graded quasi-coherent modules.** -/
@[buffalo "_lTf_L0yvrU-29397"]
theorem qcohGradedToRep_isEquivalence (M : Type u) : (qcohGradedToRep S M).IsEquivalence :=
  gradedToRepOn_isEquivalence (C := S.Modules) M
    (SheafOfModules.isQuasicoherent S.ringCatSheaf) isQuasicoherent_sigma

end Quasicoherent

end Buffalo.Groupes.Part02
