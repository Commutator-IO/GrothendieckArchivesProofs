/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.StrictGeneration
public import Buffalo.CategoryTheory.ToposPart06c
import Grothendieck.Attr

/-!
# Buffalo, topos theory: continuous functors and cocontinuous functors on sheaves

Let `(C, J)` be a small site, `C̃` its category of sheaves of sets and `ε : C ⥤ C̃` the sheafified
Yoneda functor. A functor `A : C ⥤ F` is continuous if all the presheaves `Hom(A(-), Y)` are
sheaves. We prove the entries 4gynb9uTEE4-26575, -26767, -26832 and -27021 of
`docs/buffalo-topos/index.tex`: the functors `C̃ ⥤ F` commuting with small colimits are the
continuous functors `C ⥤ F`; continuity and coverings are characterized by colimits over sieves; a
continuous functor inducing a morphism of topoi is left exact.

## References

* the Buffalo lectures on topos theory (1973), video `4gynb9uTEE4`, 7:21:48–7:30:21
* [SGA 4], exposés III and IV
-/

@[expose] public section

universe w v v₁ v₂ v₃ u u₁ u₂ u₃

open CategoryTheory Limits Opposite Functor

namespace Buffalo.Topos.Envelope

noncomputable section

section Sieve

variable {C : Type u₁} [Category.{v₁} C] {F : Type u₂} [Category.{v₂} F]

/-- `A(X)` is the colimit of the `A(Y)`, `Y → X` in the sieve `S`, if and only if the presheaves
`Hom(A(-), Y)` are sheaves for `S`. -/
theorem isColimit_sieve_iff (A : C ⥤ F) {X : C} (S : Sieve X) :
    Nonempty (IsColimit (A.mapCocone S.arrows.cocone)) ↔
      ∀ Y : F, Presieve.IsSheafFor ((Presheaf.restrictedYoneda A).obj Y) S.arrows := by
  have h := Presheaf.isLimit_iff_isSheafFor A.op S
  have h₁ : Nonempty (IsColimit (A.mapCocone S.arrows.cocone)) ↔
      Nonempty (IsLimit (A.op.mapCone S.arrows.cocone.op)) :=
    ⟨fun ⟨t⟩ => ⟨t.op⟩, fun ⟨t⟩ => ⟨isColimitOfOp t⟩⟩
  have e (Y : F) : (Presheaf.restrictedYoneda A).obj Y ≅ A.op ⋙ coyoneda.obj (op (op Y)) :=
    NatIso.ofComponents (fun Z => Equiv.toIso Quiver.Hom.opEquiv) (fun f => by ext g; rfl)
  rw [h₁, h]
  constructor
  · intro H Y
    exact Presieve.isSheafFor_iso (e Y).symm (H (op (op Y)))
  · intro H Y
    exact Presieve.isSheafFor_iso (e Y.unop.unop) (H Y.unop.unop)

/-- A functor `A : C ⥤ F` on a site is continuous if the presheaves `Hom(A(-), Y)` are sheaves. For
`F = C̃'` the category of sheaves on a site `C'` and `A = ε' ∘ f`, this is the continuity of
`f : C ⥤ C'` (`isContinuous_iff_continuousTo`). -/
def ContinuousTo (J : GrothendieckTopology C) : ObjectProperty (C ⥤ F) :=
  fun A => ∀ Y : F, Presheaf.IsSheaf J ((Presheaf.restrictedYoneda A).obj Y)

theorem continuousTo_iff_isColimit (J : GrothendieckTopology C) (A : C ⥤ F) :
    ContinuousTo J A ↔ ∀ (X : C) (S : Sieve X), S ∈ J X →
      Nonempty (IsColimit (A.mapCocone S.arrows.cocone)) := by
  constructor
  · intro h X S hS
    rw [isColimit_sieve_iff]
    exact fun Y => (isSheaf_iff_isSheaf_of_type J _).1 (h Y) S hS
  · intro h Y
    rw [isSheaf_iff_isSheaf_of_type]
    exact fun X S hS => (isColimit_sieve_iff A S).1 (h X S hS) Y

end Sieve

section Small

variable {C : Type u} [SmallCategory C] (J : GrothendieckTopology C)

/-- The functor `ε : C ⥤ C̃`. -/
abbrev toSheaves : C ⥤ Sheaf J (Type u) := yoneda ⋙ presheafToSheaf J (Type u)

/-- `Hom(ε(-), G) = G`, for a sheaf `G`. -/
abbrev restrictedToSheavesIso :
    Presheaf.restrictedYoneda (toSheaves J) ≅ sheafToPresheaf J (Type u) :=
  restrictedYonedaCompIso (sheafificationAdjunction J (Type u))

instance : (toSheaves J).IsDense := isDense_of_reflective (sheafificationAdjunction J (Type u))

instance : (Presheaf.restrictedYoneda (toSheaves J)).IsRightAdjoint :=
  restrictedYoneda_isRightAdjoint (sheafificationAdjunction J (Type u))

variable {F : Type u₃} [Category.{u} F]

instance hasColimitsOfSize_sheaf : HasColimitsOfSize.{u, u} (Sheaf J (Type u)) :=
  ⟨fun K _ => (inferInstance : HasColimitsOfShape K (Sheaf J (Type u)))⟩

theorem homIn_toSheaves_iff (A : C ⥤ F) : homIn (toSheaves J) A ↔ ContinuousTo J A := by
  refine forall_congr' (fun Y => ?_)
  rw [Functor.essImage_eq_of_natIso (restrictedToSheavesIso J)]
  constructor
  · rintro ⟨G, ⟨e⟩⟩
    exact (Presheaf.isSheaf_of_iso_iff e).1 G.property
  · intro h
    exact ⟨⟨_, h⟩, ⟨Iso.refl _⟩⟩

/-- 4gynb9uTEE4-26575 (7:22:55) [prop] By composition with `ε : C ⥤ C̃`, the functors `C̃ ⥤ F`
commuting with small colimits are identified with the continuous functors `C ⥤ F`, for every
category `F` with small colimits and small `Hom`s, in particular for `F = C̃'`. -/
@[buffalo "4gynb9uTEE4-26575"]
theorem cocontinuous_sheaf_isEquivalence [HasColimitsOfSize.{u, u} F] :
    (restrict (toSheaves J) (fun G : Sheaf J (Type u) ⥤ F => PreservesColimitsOfSize.{u, u} G)
      (ContinuousTo J) (fun G _ => (homIn_toSheaves_iff J _).1
        (homIn_of_cocontinuous (toSheaves J) G))).IsEquivalence :=
  restrict_isEquivalence _ _ _ _ (fun G _ X => isExtendedAt_of_cocontinuous _ G X) (fun A hA => by
    obtain ⟨G, _, h⟩ := homIn.exists_extension ((homIn_toSheaves_iff J A).2 hA)
    exact ⟨G, inferInstance, h⟩)

variable {C' : Type u} [SmallCategory C'] (J' : GrothendieckTopology C')

/-- `f : C ⥤ C'` is continuous if and only if `ε' ∘ f : C ⥤ C̃'` is. -/
theorem isContinuous_iff_continuousTo (f : C ⥤ C') :
    Functor.IsContinuous f J J' ↔ ContinuousTo J (f ⋙ toSheaves J') := by
  have e (G : Sheaf J' (Type u)) :
      (Presheaf.restrictedYoneda (f ⋙ toSheaves J')).obj G ≅ f.op ⋙ G.obj :=
    isoWhiskerLeft f.op ((restrictedToSheavesIso J').app G)
  constructor
  · intro h G
    refine (Presheaf.isSheaf_of_iso_iff (e G)).2 ((isSheaf_iff_isSheaf_of_type J _).2 ?_)
    exact h.op_comp_isSheaf_of_types G
  · intro h
    exact ⟨fun G => (isSheaf_iff_isSheaf_of_type J _).1
      ((Presheaf.isSheaf_of_iso_iff (e G)).1 (h G))⟩

/-- 4gynb9uTEE4-26767 (7:26:07) [prop] `f : C ⥤ C'` is continuous if and only if, for every covering
sieve `R` of `X`, `ε'(f(X)) = colim_{Y ∈ C/R} ε'(f(Y))`. -/
@[buffalo "4gynb9uTEE4-26767"]
theorem isContinuous_iff_isColimit (f : C ⥤ C') :
    Functor.IsContinuous f J J' ↔ ∀ (X : C) (R : Sieve X), R ∈ J X →
      Nonempty (IsColimit ((f ⋙ toSheaves J').mapCocone R.arrows.cocone)) := by
  rw [isContinuous_iff_continuousTo, continuousTo_iff_isColimit]

/-- 4gynb9uTEE4-26832 (7:27:12) [prop] A sieve `R` of `X` is covering if and only if
`ε(X) = colim_{Y ∈ C/R} ε(Y)` in `C̃`. -/
@[buffalo "4gynb9uTEE4-26832"]
theorem mem_iff_isColimit {X : C} (R : Sieve X) :
    R ∈ J X ↔ Nonempty (IsColimit ((toSheaves J).mapCocone R.arrows.cocone)) := by
  have h : R ∈ J X ↔ ∀ G : Sheaf J (Type u), Presieve.IsSheafFor G.obj R.arrows := by
    refine ⟨fun hR G => (isSheaf_iff_isSheaf_of_type J _).1 G.property R hR, fun h => ?_⟩
    have hW : J.W (Sieve.shrinkFunctor.{u} R).ι := fun G hG =>
      (Presieve.isSheafFor_iff_bijective_shrinkFunctor_ι_comp R G).1 (h ⟨G, hG⟩)
    rw [GrothendieckTopology.W_iff_isLocallyBijective] at hW
    have := hW.2
    refine J.superset_covering ?_ (Presheaf.imageSieve_mem J (Sieve.shrinkFunctor.{u} R).ι
      (U := op X) (shrinkYonedaObjObjEquiv.symm (𝟙 X)))
    rintro Y f ⟨⟨y, hy⟩, hy'⟩
    have hy₁ : y = shrinkYonedaObjObjEquiv.symm f := by
      refine hy'.trans ?_
      exact (shrinkYoneda_obj_map_shrinkYonedaObjObjEquiv_symm f.op (𝟙 X)).trans
        (congrArg shrinkYonedaObjObjEquiv.symm (Category.comp_id f))
    subst hy₁
    simpa using hy
  rw [h, isColimit_sieve_iff]
  exact forall_congr' (fun G => ⟨Presieve.isSheafFor_iso ((restrictedToSheavesIso J).app G).symm,
    Presieve.isSheafFor_iso ((restrictedToSheavesIso J).app G)⟩)

/-- Two functors `A, B : C ⥤ F` with the same presheaves `Hom(A(-), Y)`, functorially in `Y`, are
isomorphic. -/
theorem nonempty_iso_of_restrictedYoneda [HasColimitsOfSize.{u, u} F] {A B : C ⥤ F}
    (e : Presheaf.restrictedYoneda A ≅ Presheaf.restrictedYoneda B) : Nonempty (A ≅ B) := by
  obtain ⟨L, ⟨a⟩, ⟨adj⟩⟩ := exists_presheaf_extension A
  obtain ⟨L', ⟨b⟩, ⟨adj'⟩⟩ := exists_presheaf_extension B
  exact ⟨a.symm ≪≫ isoWhiskerLeft yoneda ((adj.ofNatIsoRight e).leftAdjointUniq adj') ≪≫ b⟩

/-- For `f` continuous, the inverse image functor `f^s : C̃ ⥤ C̃'` extends `f`, that is,
`f^s ∘ ε ≃ ε' ∘ f`. -/
theorem nonempty_toSheaves_comp_iso (f : C ⥤ C') [Functor.IsContinuous.{u} f J J']
    {G : Sheaf J (Type u) ⥤ Sheaf J' (Type u)}
    (adj : G ⊣ f.sheafPushforwardContinuous (Type u) J J') :
    Nonempty (toSheaves J ⋙ G ≅ f ⋙ toSheaves J') := by
  apply nonempty_iso_of_restrictedYoneda
  exact restrictedYonedaCompIso ((sheafificationAdjunction J (Type u)).comp adj) ≪≫
    (isoWhiskerRight (restrictedToSheavesIso J') ((whiskeringLeft _ _ _).obj f.op)).symm

/-- 4gynb9uTEE4-27021 (7:30:21) [prop] If `C`, `C'` have finite limits and the topology of `C'` is
coarser than the canonical one, a continuous `f : C ⥤ C'` induces a morphism of topoi, that is, its
inverse image functor `f^s` is left exact, if and only if `f` is left exact. -/
@[buffalo "4gynb9uTEE4-27021"]
theorem lex_sheafPullback_iff [HasFiniteLimits C] [HasFiniteLimits C'] [J'.Subcanonical]
    (f : C ⥤ C') [Functor.IsContinuous.{u} f J J'] :
    PreservesFiniteLimits (f.sheafPullback (Type u) J J') ↔ PreservesFiniteLimits f := by
  constructor
  · intro _
    obtain ⟨e⟩ := nonempty_toSheaves_comp_iso J J' f (f.sheafAdjunctionContinuous (Type u) J J')
    have : PreservesFiniteLimits (toSheaves J) := comp_preservesFiniteLimits _ _
    have : PreservesFiniteLimits (toSheaves J ⋙ f.sheafPullback (Type u) J J') :=
      comp_preservesFiniteLimits _ _
    have h : PreservesFiniteLimits (f ⋙ toSheaves J') := preservesFiniteLimits_of_natIso e
    let η := whiskerLeft yoneda (sheafificationAdjunction J' (Type u)).unit
    have : IsIso η := by
      suffices ∀ X, IsIso (η.app X) from NatIso.isIso_of_isIso_app _
      intro X
      exact (sheafificationAdjunction J' (Type u)).isIso_unit_app_of_iso
        (X := J'.yoneda.obj X) (Iso.refl _)
    have h' : PreservesFiniteLimits (f ⋙ yoneda) := by
      have : PreservesFiniteLimits ((f ⋙ toSheaves J') ⋙ sheafToPresheaf J' (Type u)) :=
        comp_preservesFiniteLimits _ _
      have : PreservesFiniteLimits
          (f ⋙ yoneda ⋙ presheafToSheaf J' (Type u) ⋙ sheafToPresheaf J' (Type u)) := this
      exact preservesFiniteLimits_of_natIso (isoWhiskerLeft f (asIso η)).symm
    exact preservesFiniteLimits_of_reflects_of_preserves f yoneda
  · intro _
    exact (Buffalo.Topos.Part06.morphismOfSites f J J').lex

end Small

end

end Buffalo.Topos.Envelope
