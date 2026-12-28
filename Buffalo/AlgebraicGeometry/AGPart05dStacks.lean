/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.AlgebraicGeometry.AGPart05f
public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import StacksFrontier.AlgebraicGeometry.AffineAlgebraEquivalence2.UniversalProperty
public import StacksFrontier.AlgebraicGeometry.RelativeSpecEssSurj.Basic
import Grothendieck.Attr

/-!
# Buffalo, algebraic geometry, part 05: spectra of quasi-coherent algebras

The spectrum `Spec 𝒜 ⟶ S` of a quasi-coherent `𝒪_S`-algebra: it is a fully faithful functor, whose
image consists of the schemes affine over `S`; its universal property; projective limits of
schemes affine over `S`; quasi-coherent algebras over an affine scheme. The construction of
`Spec 𝒜` and the anti-equivalence with the schemes affine over `S` come from AxiomMath/Stacks
(tags 01LX, 01SA).

## References

* the Buffalo lectures on algebraic geometry (1973), 13 June 1973, video `thSz9ZHDK9o`,
  9:19:13–10:06:41 (`docs/buffalo-ag/index.tex`)
-/

@[expose] public section

open CategoryTheory Limits Opposite AlgebraicGeometry
open Stacks.AffineAlgebraEquivalence Stacks.RelativeSpec

universe u

namespace Buffalo.AG.Part05

noncomputable section

variable (S : Scheme.{u})

/-! ### The functor `Spec` -/

/-- The functor `𝒜 ↦ Spec 𝒜` from the quasi-coherent `𝒪_S`-algebras to the schemes over `S`. -/
def specFunctor : (QuasicoherentAlgebra S)ᵒᵖ ⥤ Over S :=
  (affineQuasicoherentEquivalence S).inverse.leftOp ⋙ (IsAffineHomOver S).ι

variable {S} in
/-- The value of `specFunctor` on `𝒜` is the scheme over `S` glued from the spectra of the algebras
`Γ(U, 𝒜)`, for `U ⊂ S` affine. -/
def specFunctorObjIso (A : QuasicoherentAlgebra S) :
    (specFunctor S).obj (op A) ≅ @Over.mk _ _ S _ (@relativeSpecToBase S A.obj A.property) := by
  letI := A.property
  let E := affineQuasicoherentEquivalence S
  let e : E.functor.obj (op (relativeSpecAffineOver A.obj)) ≅ A :=
    (IsQuasicoherentAlgebra S).ι.preimageIso (pushforwardAlgebraIso A.obj)
  let e' : op (relativeSpecAffineOver A.obj) ≅ E.inverse.obj A :=
    E.unitIso.app _ ≪≫ E.inverse.mapIso e
  exact (IsAffineHomOver S).ι.mapIso e'.unop

/-- thSz9ZHDK9o-34198 (9:29:58) [prop] The functor `𝒜 ↦ Spec 𝒜`, from the opposite of the category
of quasi-coherent `𝒪_S`-algebras to the schemes over `S`, is fully faithful; its essential image
consists of the schemes affine over `S`. -/
@[buffalo "thSz9ZHDK9o-34198"]
theorem prop_34198_relative :
    (specFunctor S).Full ∧ (specFunctor S).Faithful ∧
      ∀ X : Over S, (specFunctor S).essImage X ↔ IsAffineHom X.hom := by
  refine ⟨inferInstanceAs (Functor.Full (_ ⋙ _)), inferInstanceAs (Functor.Faithful (_ ⋙ _)),
    fun X => ⟨?_, fun hX => ?_⟩⟩
  · rintro ⟨A, ⟨e⟩⟩
    have h1 : IsAffineHom ((specFunctor S).obj A).hom :=
      ((affineQuasicoherentEquivalence S).inverse.leftOp.obj A).property
    have h2 : e.inv.left ≫ ((specFunctor S).obj A).hom = X.hom := Over.w e.inv
    rw [← h2]
    infer_instance
  · let E := affineQuasicoherentEquivalence S
    let X' : AffineOver S := ⟨X, hX⟩
    exact ⟨op (E.functor.obj (op X')),
      ⟨(IsAffineHomOver S).ι.mapIso (E.unitIso.app (op X')).unop⟩⟩

/-! ### The universal property -/

instance (A : AlgebraSheaf S) [A.IsQuasicoherent] :
    IsAffineHom (Over.mk (relativeSpecToBase A)).hom :=
  inferInstanceAs (IsAffineHom (relativeSpecToBase A))

variable {S} in
/-- thSz9ZHDK9o-36401 (10:06:41) [prop] If `X = Spec 𝒜` is affine over `S` and `Z` is a scheme over
`S`, with structure morphism `g`, then `Hom_S(Z, X) = Hom_{𝒪_S-alg}(𝒜, g_* 𝒪_Z)`. -/
@[buffalo "thSz9ZHDK9o-36401"]
def prop_36401_relative (A : AlgebraSheaf S) [A.IsQuasicoherent] (Z : Over S) :
    (Z ⟶ Over.mk (relativeSpecToBase A)) ≃ (A ⟶ pushforwardAlgebra Z.hom) :=
  (overHomEquivAlgebraHom Z (Over.mk (relativeSpecToBase A))).trans
    (Iso.homCongr (pushforwardAlgebraIso A) (Iso.refl _))

variable {S} in
/-- thSz9ZHDK9o-36401 (10:06:41) [prop] The bijection `Hom_S(Z, Spec 𝒜) = Hom(𝒜, g_* 𝒪_Z)` is
natural in the scheme `Z` over `S`. -/
@[buffalo "thSz9ZHDK9o-36401"]
theorem prop_36401_natural (A : AlgebraSheaf S) [A.IsQuasicoherent] {Z Z' : Over S} (u : Z' ⟶ Z)
    (v : Z ⟶ Over.mk (relativeSpecToBase A)) :
    prop_36401_relative A Z' (u ≫ v) = prop_36401_relative A Z v ≫ pushforwardAlgebraMap u := by
  have key : ∀ (Y : Over S) (w : Y ⟶ Over.mk (relativeSpecToBase A)),
      prop_36401_relative A Y w = (pushforwardAlgebraIso A).inv ≫ pushforwardAlgebraMap w := by
    intro Y w
    refine (congrArg (Iso.homCongr (pushforwardAlgebraIso A) (Iso.refl _))
      (overHomEquivAlgebraHom_apply w)).trans ?_
    have h1 : pushforwardAlgebraMap w ≫ 𝟙 (pushforwardAlgebra Y.hom) = pushforwardAlgebraMap w :=
      Category.comp_id _
    exact congrArg (fun q : pushforwardAlgebra (relativeSpecToBase A) ⟶ pushforwardAlgebra Y.hom =>
      (pushforwardAlgebraIso A).inv ≫ q) h1
  rw [key, key, pushforwardAlgebraMap_comp, Category.assoc]

/-! ### Projective limits -/

/-- thSz9ZHDK9o-36147 (10:02:27) [prop] For a diagram of quasi-coherent `𝒪_S`-algebras `𝒜_i`, the
inductive limit exists in the category of quasi-coherent `𝒪_S`-algebras, and `Spec(lim→ 𝒜_i)` is
the projective limit of the `X_i = Spec 𝒜_i` in the category of all schemes over `S`; it is affine
over `S`. -/
@[buffalo "thSz9ZHDK9o-36147"]
theorem prop_36147_colimit {J : Type u} [SmallCategory J] (A : J ⥤ QuasicoherentAlgebra S) :
    ∃ (c : Cocone A) (_ : IsColimit c) (_ : IsLimit ((specFunctor S).mapCone c.op)),
      IsAffineHom ((specFunctor S).mapCone c.op).pt.hom := by
  let P := IsAffineHomOver S
  let F : (QuasicoherentAlgebra S)ᵒᵖ ⥤ AffineOver S :=
    (affineQuasicoherentEquivalence S).inverse.leftOp
  have hF : F.IsEquivalence := (affineQuasicoherentEquivalence S).symm.leftOp.isEquivalence_functor
  let D : Jᵒᵖ ⥤ AffineOver S := A.op ⋙ F
  have h1 : ∀ j, IsAffineHom ((D ⋙ P.ι).obj j).hom := fun j => (D.obj j).property
  obtain ⟨c, hc, hcp⟩ := prop_36147_exists (D ⋙ P.ι)
  let c' : Cone D :=
    { pt := ⟨c.pt, hcp⟩
      π :=
        { app := fun j => ObjectProperty.homMk (c.π.app j)
          naturality := fun j j' g => ObjectProperty.hom_ext _ (c.π.naturality g) } }
  have hι : IsLimit (P.ι.mapCone c') := hc
  have hc' : IsLimit c' := isLimitOfReflects P.ι hι
  have : HasLimit (A.op ⋙ F) := ⟨⟨⟨c', hc'⟩⟩⟩
  have : HasLimit A.op := Adjunction.hasLimit_of_comp_equivalence A.op F
  have : HasColimit A := hasColimit_of_hasLimit_op A
  have h2 : IsLimit (F.mapCone (colimit.cocone A).op) :=
    isLimitOfPreserves F (colimit.isColimit A).op
  have : PreservesLimit D P.ι := preservesLimit_of_preserves_limit_cone hc' hι
  have h3 : IsLimit (P.ι.mapCone (F.mapCone (colimit.cocone A).op)) := isLimitOfPreserves P.ι h2
  exact ⟨colimit.cocone A, colimit.isColimit A, h3, (F.obj (op (colimit A))).property⟩

/-! ### Quasi-coherent algebras on an affine scheme -/

section Affine

/-- The global sections of a scheme affine over `S`, as an algebra over the global sections of
`S`. -/
def sectionsFunctor : (AffineOver S)ᵒᵖ ⥤ Under Γ(S, ⊤) where
  obj X := Under.mk X.unop.obj.hom.appTop
  map {X Y} f := Under.homMk f.unop.hom.left.appTop (by
    change X.unop.obj.hom.appTop ≫ f.unop.hom.left.appTop = Y.unop.obj.hom.appTop
    rw [← Scheme.Hom.comp_appTop, Over.w])
  map_id X := by
    ext1
    exact Scheme.Hom.id_appTop
  map_comp f g := by
    ext1
    exact Scheme.Hom.comp_appTop _ _

instance sectionsFunctor_isEquivalence [IsAffine S] : (sectionsFunctor S).IsEquivalence where
  faithful :=
    { map_injective := fun {X Y} f g h => by
        have h0 : IsAffineHom X.unop.obj.hom := X.unop.property
        have : IsAffine X.unop.obj.left := isAffine_of_isAffineHom X.unop.obj.hom
        have h1 : f.unop.hom.left.appTop = g.unop.hom.left.appTop :=
          congrArg CommaMorphism.right h
        exact Quiver.Hom.unop_inj (ObjectProperty.hom_ext _
          (Over.OverMorphism.ext (ext_of_isAffine h1))) }
  full :=
    { map_surjective := fun {X Y} φ => by
        have h0 : IsAffineHom X.unop.obj.hom := X.unop.property
        have : IsAffine X.unop.obj.left := isAffine_of_isAffineHom X.unop.obj.hom
        let ψ : Γ(X.unop.obj.left, ⊤) ⟶ Γ(Y.unop.obj.left, ⊤) := φ.right
        have hψ : X.unop.obj.hom.appTop ≫ ψ = Y.unop.obj.hom.appTop := Under.w φ
        let f : Y.unop.obj.left ⟶ X.unop.obj.left :=
          Y.unop.obj.left.toSpecΓ ≫ Spec.map ψ ≫ X.unop.obj.left.isoSpec.inv
        have hf : f.appTop = ψ := by
          have h1 : f ≫ X.unop.obj.left.toSpecΓ = Y.unop.obj.left.toSpecΓ ≫ Spec.map ψ := by
            refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
            refine (Category.assoc _ _ _).trans ?_
            exact (congrArg (_ ≫ ·) X.unop.obj.left.isoSpec.inv_hom_id).trans (Category.comp_id _)
          rw [← cancel_epi (Scheme.ΓSpecIso _).hom]
          have h3 := (Scheme.Hom.comp_appTop _ _).symm.trans
            ((congrArg Scheme.Hom.appTop h1).trans (Scheme.Hom.comp_appTop _ _))
          rw [Scheme.toSpecΓ_appTop, Scheme.toSpecΓ_appTop, Scheme.ΓSpecIso_naturality] at h3
          exact h3
        have hw : f ≫ X.unop.obj.hom = Y.unop.obj.hom := by
          refine ext_of_isAffine ?_
          rw [Scheme.Hom.comp_appTop, hf, hψ]
        refine ⟨Quiver.Hom.op (ObjectProperty.homMk (Over.homMk f hw)), ?_⟩
        ext1
        exact hf }
  essSurj :=
    { mem_essImage := fun B => by
        let f : Spec B.right ⟶ S := Spec.map B.hom ≫ S.isoSpec.inv
        have hf : IsAffineHom f := inferInstance
        refine ⟨op ⟨Over.mk f, hf⟩, ⟨Under.isoMk (Scheme.ΓSpecIso B.right) ?_⟩⟩
        change f.appTop ≫ (Scheme.ΓSpecIso B.right).hom = B.hom
        have h1 : S.isoSpec.inv.appTop = (Scheme.ΓSpecIso Γ(S, ⊤)).inv := by
          have h2 : S.isoSpec.hom.appTop = (Scheme.ΓSpecIso Γ(S, ⊤)).hom := S.toSpecΓ_appTop
          have h3 : S.isoSpec.hom.appTop ≫ S.isoSpec.inv.appTop = 𝟙 _ :=
            (Scheme.Hom.comp_appTop _ _).symm.trans
              ((congrArg Scheme.Hom.appTop S.isoSpec.inv_hom_id).trans Scheme.Hom.id_appTop)
          rw [h2] at h3
          exact (Iso.hom_comp_eq_id _).1 h3
        rw [Scheme.Hom.comp_appTop, h1, Category.assoc, Scheme.ΓSpecIso_naturality,
          Iso.inv_hom_id_assoc] }

/-- thSz9ZHDK9o-33553 (9:19:13) [prop] Over `S = Spec K`, a quasi-coherent `𝒪_S`-algebra is
equivalent to a `K`-algebra. -/
@[buffalo "thSz9ZHDK9o-33553"]
def prop_33553 (K : CommRingCat.{u}) : QuasicoherentAlgebra (Spec K) ≌ CommAlgCat.{u} K :=
  (affineQuasicoherentEquivalence (Spec K)).symm.trans
    ((sectionsFunctor (Spec K)).asEquivalence.trans
      ((Under.mapIso (Scheme.ΓSpecIso K).symm).trans (commAlgCatEquivUnder K).symm))

/-- thSz9ZHDK9o-33553 (9:19:13) [prop] The equivalence of `prop_33553` on the schemes affine over
`Spec K`: to the quasi-coherent algebra `f_* 𝒪_X`, for `f : X ⟶ Spec K` affine, corresponds the
ring `Γ(X, 𝒪_X)`, with its structure of `K`-algebra defined by `f`. -/
@[buffalo "thSz9ZHDK9o-33553"]
def prop_33553_sections (K : CommRingCat.{u}) (X : AffineOver (Spec K)) :
    (commAlgCatEquivUnder K).functor.obj ((prop_33553 K).functor.obj
      ((affineQuasicoherentEquivalence (Spec K)).functor.obj (op X))) ≅
      Under.mk ((Scheme.ΓSpecIso K).inv ≫ X.obj.hom.appTop) :=
  (commAlgCatEquivUnder K).counitIso.app _ ≪≫
    (Under.map (Scheme.ΓSpecIso K).inv).mapIso ((sectionsFunctor (Spec K)).mapIso
      ((affineQuasicoherentEquivalence (Spec K)).unitIso.app (op X)).symm)

/-- thSz9ZHDK9o-33553 (9:19:13) [prop] The `𝒪_S`-module underlying a quasi-coherent algebra on
`S = Spec K` is `Ã`, where `A` is the `K`-module of its global sections. -/
@[buffalo "thSz9ZHDK9o-33553"]
theorem prop_33553_tilde (K : CommRingCat.{u}) (A : QuasicoherentAlgebra (Spec K)) :
    Nonempty (tilde (moduleSpecΓFunctor.obj A.obj.underlyingModule) ≅ A.obj.underlyingModule) := by
  have h : A.obj.underlyingModule.IsQuasicoherent := A.property
  have := Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent A.obj.underlyingModule
  exact ⟨@asIso _ _ _ _ A.obj.underlyingModule.fromTildeΓ this⟩

end Affine

end

end Buffalo.AG.Part05
