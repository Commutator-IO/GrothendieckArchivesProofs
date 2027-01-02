/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.AlgebraicGeometry.AGPart07RelativeGenerationStacks
public import Buffalo.AlgebraicGeometry.AGPart07SegreProductStacks
public import Buffalo.AlgebraicGeometry.AGPart07VeryAmpleFiniteTypeStacks
public import Buffalo.AlgebraicGeometry.AGPart08VeryAmpleDescentStacks
public import StacksFrontier.AlgebraicGeometry.RelativeAmple.CompositionThreshold
import Grothendieck.Attr

/-!
# Buffalo, algebraic geometry, part 07: very ample modules and composition

Let `f : X ⟶ Y` be of finite type and `g : Y ⟶ Z` quasi-compact, with `Z` quasi-compact. If `L` is
very ample relative to `f` and `M` relative to `g`, then `L ⊗ f^* M^{⊗ n}` is very ample relative
to `f ≫ g` for `n` large. Over an affine `Z`, `X` is immersed in `ℙ(E)` with `E` of finite type on
`Y`, and `E ⊗ M^{⊗ m}` is, for `m` large, a quotient of `g^*G` for a quasi-coherent module `G` on
`Z`. So `X` is immersed in `ℙ(G) ×_Z Y`, hence in `ℙ(G) ×_Z ℙ(H)`, where `Y` is immersed in
`ℙ(H)` by `M`. The Segre morphism gives the result for `n = m + 1`. The case of a general `Z`
follows, since the property of being very ample is local on the base.

## Main results

* `Buffalo.AG.Part07.isRelativelyVeryAmple_of_iSup_eq_top`: being very ample is local on the base.
* `Buffalo.AG.Part07.isRelativelyVeryAmple_comp_of_epi`: the composition, for given `E` and `G`.
* `Buffalo.AG.Part07.prop_32398_veryAmple`: the entry.

## References

* the Buffalo lectures on algebraic geometry (1973), video `Oqhr-Gt66es` (8:59:58)
* [EGA II] 4.4.5, 4.4.10
* [Stacks Project, Tag 0C4K](https://stacks.math.columbia.edu/tag/0C4K)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite MonoidalCategory
open Stacks.RelativeProj Stacks.Divisors Buffalo.AG.Part07.BundleQuotient
open Buffalo.AG.Part07.TensorQuotient
open Stacks.Ample Stacks.RelativeVeryAmple
open Stacks.Tag01VMVeryAmple (IsRelativelyVeryAmple)
open Stacks.AmplePullbackPart1 (tensorPullbackPowModule tensorIsoTensorModules)

universe u

namespace Buffalo.AG.Part07

attribute [local instance] Stacks.SheafOfModules.monoidalCategoryPresheafOfModules
  Stacks.SheafOfModules.symmetricCategoryPresheafOfModules
  Stacks.SheafInternalHom.isMonoidal_localIso
  Stacks.SheafInternalHom.isLocalization_sheafify Stacks.SheafInternalHom.monoidalCategory
  Stacks.SheafInternalHom.sheafifyMonoidal Stacks.SheafInternalHom.braidedCategory
  Stacks.SheafInternalHom.schemeMonoidalCategory
  Stacks.SectionRingGeometric.schemeBraidedCategory

theorem isRelativelyVeryAmple_of_iso {X S : Scheme.{u}} {f : X ⟶ S} {L L' : X.Modules}
    [IsInvertibleModule X L] [IsInvertibleModule X L'] (h : IsRelativelyVeryAmple f L)
    (e : L ≅ L') : IsRelativelyVeryAmple f L' := by
  obtain ⟨E, hE, i, hi, hif, ⟨e₁⟩⟩ := h
  exact ⟨E, hE, i, hi, hif, ⟨e.symm ≪≫ e₁⟩⟩

section Local

variable {X X' S S' : Scheme.{u}} {f : X ⟶ S} {f' : X' ⟶ S'} {p : X' ⟶ X} {g : S' ⟶ S}

/-- Let `g` be flat and let `L` be an invertible module whose inverse image by the base change `p`
of `g` is very ample relative to the base change `f'` of `f`. Then `f^* f_* L ⟶ L` is an
epimorphism over the image of `p`, and the morphism `X ⟶ ℙ(f_* L)` is an immersion after the base
change `g`. -/
theorem exists_isPullback_of_isRelativelyVeryAmple [Flat g] [QuasiCompact f] [QuasiSeparated f]
    (hsq : IsPullback p f' f g) (L : X.Modules)
    [IsInvertibleModule X L] [IsInvertibleModule X' ((Scheme.Modules.pullback p).obj L)]
    (h : IsRelativelyVeryAmple f' ((Scheme.Modules.pullback p).obj L)) :
    (∀ x', p x' ∈ Part08.epiLocus f (Part08.canonicalMap f L)) ∧
      ∀ r : X ⟶ projectiveBundle S ((Scheme.Modules.pushforward f).obj L),
        Classifies _ r f (Part08.canonicalMap f L) →
          ∃ (P : Scheme.{u}) (r' : X' ⟶ P) (b : P ⟶ _) (π' : P ⟶ S'), IsImmersion r' ∧
            IsPullback p r' r b ∧ IsPullback b π' (projectiveBundleToBase S _) g := by
  have hfqc : QuasiCompact f' := MorphismProperty.of_isPullback hsq inferInstance
  have hfqs : QuasiSeparated f' := MorphismProperty.of_isPullback hsq inferInstance
  obtain ⟨hepi', r', hr', H'⟩ := (Part08.prop_15264 f' _).mp h
  have hLq := Stacks.AmpleGlobalGeneration.isQuasicoherent_of_isInvertibleModule L
  have hβ := Stacks.AlgebraicGeometry.FlatBaseChangeCohomology.isIso_baseChangeNatTrans_of_flat
    hsq L
  let β : (Scheme.Modules.pullback g).obj ((Scheme.Modules.pushforward f).obj L) ≅
      (Scheme.Modules.pushforward f').obj ((Scheme.Modules.pullback p).obj L) := @asIso _ _ _ _ _ hβ
  have key : pullbackQuotient f' rfl β.symm.inv ≫ Part08.canonicalMap f' _ =
      pullbackQuotient p hsq.w (Part08.canonicalMap f L) := by
    have h₀ := Stacks.Modules.pullback_map_baseChangeNatTrans_app_comp_counit hsq.w L
    refine (Category.assoc _ _ _).trans ((whisker_eq _ h₀).trans ?_)
    refine (Category.assoc _ _ _).symm.trans (eq_whisker ?_ _)
    rw [compIso_rfl]
    refine (Iso.inv_hom_id_app_assoc (Scheme.Modules.pullbackComp f' g) _ _).trans ?_
    rfl
  refine ⟨?_, fun r H => ⟨_, r', _, _, hr', Part08.isPullback_of_classifies g β.symm hsq H H' key,
    isPullback_projectiveBundleBaseChange g _ _ β.symm⟩⟩
  have h₁ : Epi (pullbackQuotient p hsq.w (Part08.canonicalMap f L)) := by
    rw [← key]
    infer_instance
  rwa [Part08.epi_pullbackQuotient_iff] at h₁

/-- Being very ample relative to a quasi-compact and quasi-separated morphism is local on the
base. -/
theorem isRelativelyVeryAmple_of_iSup_eq_top (f : X ⟶ S) [QuasiCompact f] [QuasiSeparated f]
    (L : X.Modules) [IsInvertibleModule X L] {ι : Type*} (V : ι → S.Opens) (hV : ⨆ j, V j = ⊤)
    [∀ j, IsInvertibleModule _ ((Scheme.Modules.pullback (f ⁻¹ᵁ V j).ι).obj L)]
    (h : ∀ j, IsRelativelyVeryAmple (f ∣_ V j) ((Scheme.Modules.pullback (f ⁻¹ᵁ V j).ι).obj L)) :
    IsRelativelyVeryAmple f L := by
  have h' := fun j => exists_isPullback_of_isRelativelyVeryAmple
    (isPullback_morphismRestrict f (V j)).flip L (h j)
  have hepi : Epi (Part08.canonicalMap f L) := by
    rw [Part08.epi_iff_forall_mem_epiLocus]
    intro x
    obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.1
      (show f x ∈ ⨆ j, V j by rw [hV]; trivial)
    exact (h' j).1 ⟨x, hj⟩
  obtain ⟨r, H⟩ := exists_classifies f ((isInvertibleModule_iff L).mp inferInstance)
    (Part08.canonicalMap f L)
  refine (Part08.prop_15264 f L).mpr ⟨hepi, r, ?_, H⟩
  have : MorphismProperty.RespectsIso @IsImmersion :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  refine IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict (P := @IsImmersion) fun y => ?_
  obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.1
    (show projectiveBundleToBase S _ y ∈ ⨆ j, V j by rw [hV]; trivial)
  obtain ⟨P, r', b, π', hr', hb, hπ⟩ := (h' j).2 r H
  have hbo : IsOpenImmersion b := MorphismProperty.of_isPullback hπ.flip inferInstance
  refine ⟨b.opensRange, ?_, (MorphismProperty.arrow_mk_iso_iff @IsImmersion
    (morphismRestrictOpensRange r b)).2 ?_⟩
  · obtain ⟨z, hz, -⟩ := Scheme.exists_preimage_of_isPullback hπ y ⟨_, hj⟩ rfl
    exact ⟨z, hz⟩
  · have : r' = hb.isoPullback.hom ≫ pullback.snd r b := (hb.isoPullback_hom_snd).symm
    rw [this] at hr'
    exact (MorphismProperty.cancel_left_of_respectsIso @IsImmersion _ _).1 hr'

end Local

section Composition

variable {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (L : X.Modules) (M : Y.Modules)
  [IsInvertibleModule X L] [IsInvertibleModule Y M]

/-- Let `X` be immersed in `ℙ(E)` by the quotient `f^*E ⟶ L`, with `E` of finite type, let `K` be
invertible on `Y` and let `E ⊗ K` be a quotient of `g^*G`, with `G` quasi-coherent on `Z`. If `M` is
very ample relative to `g`, then `L ⊗ f^*K ⊗ f^*M` is very ample relative to `f ≫ g`. -/
theorem isRelativelyVeryAmple_comp_of_epi (K : Y.Modules) [IsInvertibleModule Y K] {E : Y.Modules}
    [E.IsQuasicoherent] [E.IsFiniteType] {i : X ⟶ projectiveBundle Y E} [IsImmersion i]
    {α : (Scheme.Modules.pullback f).obj E ⟶ L} [Epi α] (hi : Classifies E i f α) (G : Z.Modules)
    [G.IsQuasicoherent] (ψ : (Scheme.Modules.pullback g).obj G ⟶ (twistFunctor K).obj E) [Epi ψ]
    (hM : IsRelativelyVeryAmple g M)
    [IsInvertibleModule X ((twistFunctor ((Scheme.Modules.pullback f).obj M)).obj
      ((twistFunctor ((Scheme.Modules.pullback f).obj K)).obj L))] :
    IsRelativelyVeryAmple (f ≫ g) ((twistFunctor ((Scheme.Modules.pullback f).obj M)).obj
      ((twistFunctor ((Scheme.Modules.pullback f).obj K)).obj L)) := by
  have hL := (isInvertibleModule_iff L).1 inferInstance
  have hfK := isInvertible_pullback' f K ((isInvertibleModule_iff K).1 inferInstance)
  have hfM := isInvertible_pullback' f M ((isInvertibleModule_iff M).1 inferInstance)
  have hKq := Stacks.AmpleGlobalGeneration.isQuasicoherent_of_isInvertibleModule K
  have hKf : K.IsFiniteType := Stacks.AmpleEventualGeneration.isFiniteType_of_isInvertibleModule K
  have hq : ((twistFunctor K).obj E).IsQuasicoherent :=
    Scheme.Modules.isQuasicoherent_tensorObj E K inferInstance hKq
  have hft : ((twistFunctor K).obj E).IsFiniteType :=
    @AlgebraicGeometry.SheafOfModules.tensorSheaf_isFiniteType Y.toRingedSpace E K ‹_› hKf
  have hGq := isQuasicoherent_pullback' g G
  have hL' := isInvertible_twist L _ hL hfK
  let L' := (twistFunctor ((Scheme.Modules.pullback f).obj K)).obj L
  let q : (Scheme.Modules.pullback f).obj ((twistFunctor K).obj E) ⟶ L' := twistQuotient f K α
  obtain ⟨i', hi'⟩ := exists_classifies f hL' q
  have him' : IsImmersion i' := isImmersion_of_classifies_tensor hL α (𝟙 _) i hi i' hi'
  obtain ⟨s, hs, hsc⟩ := exists_isClosedImmersion_of_epi ψ
  have hb := hi'.comp_map ψ hsc
  let c : (Scheme.Modules.pullback (f ≫ g)).obj G ⟶ L' :=
    (compIso f g (f ≫ g) rfl).inv.app G ≫ (Scheme.Modules.pullback f).map ψ ≫ q
  have hc : (compIso f g (f ≫ g) rfl).hom.app G ≫ c = (Scheme.Modules.pullback f).map ψ ≫ q :=
    Iso.hom_inv_id_app_assoc _ _ _
  have hcepi : Epi c := epi_comp _ _
  rw [← hc] at hb
  obtain ⟨i₁, hi₁⟩ := exists_classifies (f ≫ g) hL' c
  have hl := isImmersion_lift_of_classifies_pullback f g rfl G c hb hi₁
  obtain ⟨H, hH, j, β, hj, hβ, hjc⟩ := (isRelativelyVeryAmple_iff_classifies g M).1 hM
  let β' : (Scheme.Modules.pullback (f ≫ g)).obj H ⟶ (Scheme.Modules.pullback f).obj M :=
    pullbackQuotient f rfl β
  have hjc' : Classifies H (f ≫ j) (f ≫ g) β' := hjc.pullback f rfl
  have hGH : ((twistFunctor H).obj G).IsQuasicoherent :=
    Scheme.Modules.isQuasicoherent_tensorObj G H inferInstance inferInstance
  have hepi : Epi ((pullbackTwistIso (f ≫ g) G H).hom ≫ tensorMor c β') := by
    have := epi_tensorMor c β'
    exact epi_comp _ _
  obtain ⟨r, hr⟩ := exists_classifies (f ≫ g) (isInvertible_twist L' _ hL' hfM)
    ((pullbackTwistIso (f ≫ g) G H).hom ≫ tensorMor c β')
  let m : pullback (projectiveBundleToBase Z G) g ⟶
      pullback (projectiveBundleToBase Z G) (projectiveBundleToBase Z H) :=
    pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ j) (by
      rw [Category.assoc, hjc.choose, pullback.condition])
  have hm : IsPullback m (pullback.snd _ _) (pullback.snd _ _) j := by
    refine IsPullback.of_right (h₁₂ := pullback.fst _ _) (h₂₂ := projectiveBundleToBase Z H)
      (v₁₃ := projectiveBundleToBase Z G) ?_ (pullback.lift_snd _ _ _)
      (IsPullback.of_hasPullback _ _)
    rw [pullback.lift_fst, hjc.choose]
    exact IsPullback.of_hasPullback _ _
  have hmi : IsImmersion m := IsImmersion.isStableUnderBaseChange.of_isPullback hm.flip hj
  let l := pullback.lift (f := projectiveBundleToBase Z G) (g := g) i₁ f hi₁.choose
  have hlm : IsImmersion (l ≫ m) := by
    have : IsImmersion l := hl
    infer_instance
  refine (isRelativelyVeryAmple_iff_classifies (f ≫ g) _).2 ⟨_, hGH, r, _, ?_, hepi, hr⟩
  refine isImmersion_of_classifies_tensor_of_lift hL' hfM c β' hi₁ hjc' r hr (l ≫ m) ?_ ?_
  · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst]
  · rw [Category.assoc, pullback.lift_snd, ← Category.assoc, pullback.lift_snd]

/-- The isomorphism `(L ⊗ f^* M^{⊗ m}) ⊗ f^*M ≅ L ⊗ f^* M^{⊗ (m + 1)}`. -/
def twistPowSuccIso (m : ℕ) :
    (twistFunctor ((Scheme.Modules.pullback f).obj M)).obj
        ((twistFunctor ((Scheme.Modules.pullback f).obj (tensorPowModule Y M (m : ℤ)))).obj L) ≅
      tensorPullbackPowModule f L M (m + 1) :=
  let K := tensorPowModule Y M (m : ℤ)
  let e : (twistFunctor M).obj K ≅ tensorPowModule Y M ((m + 1 : ℕ) : ℤ) :=
    (tensorIsoTensorModules Y K M).symm ≪≫ (Iso.refl _ ⊗ᵢ (tensorPowModuleOneIso Y M).symm) ≪≫
      Stacks.AmpleEventualGeneration.tensorPowAdd (a := (m : ℤ)) (b := 1) (by push_cast; rfl)
  (tensorIsoTensorModules X _ _).symm ≪≫
    ((tensorIsoTensorModules X L ((Scheme.Modules.pullback f).obj K)).symm ⊗ᵢ Iso.refl _) ≪≫
    α_ _ _ _ ≪≫
    (Iso.refl L ⊗ᵢ (tensorIsoTensorModules X _ _ ≪≫ (pullbackTwistIso f K M).symm ≪≫
      (Scheme.Modules.pullback f).mapIso e)) ≪≫
    tensorIsoTensorModules X _ _

/-- Over a quasi-compact and quasi-separated base, a very ample module relative to a morphism of
finite type is given by a quotient of the inverse image of a module of finite type. -/
theorem exists_classifies_of_isRelativelyVeryAmple [CompactSpace Y] [QuasiSeparatedSpace Y]
    [LocallyOfFiniteType f] [QuasiCompact f] (hL : IsRelativelyVeryAmple f L) :
    ∃ (E : Y.Modules) (_ : E.IsQuasicoherent) (_ : E.IsFiniteType) (i : X ⟶ projectiveBundle Y E)
      (α : (Scheme.Modules.pullback f).obj E ⟶ L),
      IsImmersion i ∧ Epi α ∧ Classifies E i f α := by
  obtain ⟨E, hE, hft, i, him, hover, ⟨e⟩⟩ :=
    isVeryAmpleOfFiniteType_of_isRelativelyVeryAmple f L hL
  let b := bundlePresentationIso E
  have hi' : (i ≫ b.hom) ≫ projectiveBundleToBase Y E = f := by
    rw [Category.assoc, bundlePresentationIso_hom_comp_toBase]
    exact hover
  let t : (Scheme.Modules.pullback (i ≫ b.hom)).obj (tautologicalDatum E).twist ≅ L :=
    (compIso (i ≫ b.hom) b.inv i (by simp)).app (Stacks.Tag01VMVeryAmple.twistOne E) ≪≫ e.symm
  have := (tautologicalDatum E).epi_univ
  exact ⟨E, hE, hft, i ≫ b.hom, pullbackQuotient (i ≫ b.hom) hi' (tautologicalDatum E).univ ≫ t.hom,
    inferInstance, epi_comp _ _, hi', t, rfl⟩

/-- The case of an affine base. -/
theorem exists_threshold_isRelativelyVeryAmple_comp [IsAffine Z] [LocallyOfFiniteType f]
    [QuasiCompact f] [QuasiCompact g] (hL : IsRelativelyVeryAmple f L)
    (hM : IsRelativelyVeryAmple g M) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      IsRelativelyVeryAmple (f ≫ g) (tensorPullbackPowModule f L M n) := by
  have hg : IsSeparated g := prop_25928 g M hM
  have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace g
  have : QuasiSeparatedSpace Y := quasiSeparatedSpace_of_quasiSeparated g
  obtain ⟨E, hE, hft, i, α, hi, hα, hc⟩ := exists_classifies_of_isRelativelyVeryAmple f L hL
  obtain ⟨n₀, hn₀⟩ := epi_counit_of_isRelativelyAmple g M
    (Stacks.RelativeAmple.isRelativelyAmple_of_isRelativelyVeryAmple g M inferInstance hM) E
  refine ⟨n₀ + 1, fun n hn => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  let K := tensorPowModule Y M (m : ℤ)
  have hKq : K.IsQuasicoherent := Stacks.AmpleGlobalGeneration.isQuasicoherent_tensorPowModule M m
  let e : (E ⊗ K : Y.Modules) ≅ (twistFunctor K).obj E := tensorIsoTensorModules Y E K
  have hEK : (E ⊗ K : Y.Modules).IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent Y.ringCatSheaf).prop_of_iso e.symm
      (Scheme.Modules.isQuasicoherent_tensorObj E K hE hKq)
  have hG : ((Scheme.Modules.pushforward g).obj (E ⊗ K : Y.Modules)).IsQuasicoherent :=
    AlgebraicGeometry.ProperCoherentFiniteType.isQuasicoherent_pushforward g _ hEK
  have := hn₀ m (by omega)
  let ψ := counitHom g (E ⊗ K : Y.Modules) ≫ e.hom
  have hψ : Epi ψ := epi_comp _ _
  have hinv : IsInvertibleModule X ((twistFunctor ((Scheme.Modules.pullback f).obj M)).obj
      ((twistFunctor ((Scheme.Modules.pullback f).obj K)).obj L)) :=
    (isInvertibleModule_iff _).2 (isInvertible_twist _ _
      (isInvertible_twist _ _ ((isInvertibleModule_iff L).1 inferInstance)
        (isInvertible_pullback' f K ((isInvertibleModule_iff K).1 inferInstance)))
      (isInvertible_pullback' f M ((isInvertibleModule_iff M).1 inferInstance)))
  exact isRelativelyVeryAmple_of_iso
    (isRelativelyVeryAmple_comp_of_epi f g L M K hc _ ψ hM) (twistPowSuccIso f L M m)

/-- Oqhr-Gt66es-32398 (8:59:58) [prop] (very ample case) Let `f : X ⟶ Y` be of finite type and
`g : Y ⟶ Z` quasi-compact, with `Z` quasi-compact, let `L` be very ample relative to `f` and `M`
very ample relative to `g`. Then `L ⊗ f^* M^{⊗ n}` is very ample relative to `f ≫ g` for all `n`
large enough. The hypothesis on `g` is needed, see `Buffalo.AG.Part07.cex_32398`. So is the
finiteness of `f` (this second example is not formalised): over a field, let `Y` be the projective
line, `X` the spectrum of the symmetric algebra of the direct sum of all the `𝒪(-k)`, `k > 0`, and
`L = 𝒪_X`; the sections of `f^* 𝒪(n)` do not involve the generators of degree `k > n`. -/
@[buffalo "Oqhr-Gt66es-32398", ega "II 4.4.10"]
theorem prop_32398_veryAmple [CompactSpace Z] [LocallyOfFiniteType f] [QuasiCompact f]
    [QuasiCompact g] (hL : IsRelativelyVeryAmple f L) (hM : IsRelativelyVeryAmple g M) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      IsRelativelyVeryAmple (f ≫ g) (tensorPullbackPowModule f L M n) := by
  classical
  have hfs : IsSeparated f := prop_25928 f L hL
  have hgs : IsSeparated g := prop_25928 g M hM
  obtain ⟨J, hJ⟩ := isCompact_univ.elim_finite_subcover (fun j : Z.affineOpens => (j.val : Set Z))
    (fun j => j.val.isOpen) fun x _ => by
      have hx : x ∈ ⨆ j : Z.affineOpens, j.val := iSup_affineOpens_eq_top Z ▸ trivial
      simpa using hx
  let V : J → Z.Opens := fun j => j.val.val
  have hcov : ⨆ j, V j = ⊤ := by
    refine top_unique fun x _ => ?_
    obtain ⟨j, hj, hx⟩ := Set.mem_iUnion₂.1 (hJ (Set.mem_univ x))
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨⟨j, hj⟩, hx⟩
  have h' : ∀ j : J, ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → IsRelativelyVeryAmple ((f ≫ g) ∣_ V j)
      ((Scheme.Modules.pullback ((f ≫ g) ⁻¹ᵁ V j).ι).obj (tensorPullbackPowModule f L M n)) := by
    intro j
    have : IsAffine (V j).toScheme := j.val.property
    obtain ⟨n₀, hn₀⟩ := exists_threshold_isRelativelyVeryAmple_comp (f ∣_ (g ⁻¹ᵁ V j)) (g ∣_ V j)
      ((Scheme.Modules.pullback (f ⁻¹ᵁ (g ⁻¹ᵁ V j)).ι).obj L)
      ((Scheme.Modules.pullback (g ⁻¹ᵁ V j).ι).obj M)
      (isRelativelyVeryAmple_of_isPullback (isPullback_morphismRestrict f _).flip L hL _
        (Iso.refl _))
      (isRelativelyVeryAmple_of_isPullback (isPullback_morphismRestrict g _).flip M hM _
        (Iso.refl _))
    refine ⟨n₀, fun n hn => ?_⟩
    rw [morphismRestrict_comp]
    have hI : IsInvertibleModule (f ⁻¹ᵁ (g ⁻¹ᵁ V j)).toScheme
        (tensorPullbackPowModule (f ∣_ (g ⁻¹ᵁ V j))
          ((Scheme.Modules.pullback (f ⁻¹ᵁ (g ⁻¹ᵁ V j)).ι).obj L)
          ((Scheme.Modules.pullback (g ⁻¹ᵁ V j).ι).obj M) n) := inferInstance
    have hI' : IsInvertibleModule ((f ≫ g) ⁻¹ᵁ V j).toScheme
        ((Scheme.Modules.pullback ((f ≫ g) ⁻¹ᵁ V j).ι).obj (tensorPullbackPowModule f L M n)) :=
      inferInstance
    exact @isRelativelyVeryAmple_of_iso _ _ _ _ _ hI hI' (hn₀ n hn)
      (Stacks.RelativeAmpleCompositionThreshold.restrictTensorPullbackPowIso f g L M (V j) n).symm
  choose N hN using h'
  refine ⟨Finset.univ.sup N, fun n hn => ?_⟩
  exact isRelativelyVeryAmple_of_iSup_eq_top (f ≫ g) _ V hcov fun j =>
    hN j n ((Finset.le_sup (Finset.mem_univ j)).trans hn)

end Composition

end Buffalo.AG.Part07

end
