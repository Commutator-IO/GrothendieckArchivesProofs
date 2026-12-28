/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.AlgebraicGeometry.AGPart07AmpleStacks
public import Buffalo.AlgebraicGeometry.AGPart07SegreBundleStacks
public import Grothendieck.Attr
public import StacksFrontier.AlgebraicGeometry.ColimitClose.Basic
public import StacksFrontier.AlgebraicGeometry.VeryAmpleAffineBase.CoordinateImmersion
public import StacksFrontier.AlgebraicGeometry.VeryAmpleGlue.ImmersionCover

/-!
# Buffalo, algebraic geometry, part 07: very ample modules and bundles of finite type

Let `Y` be a quasi-compact and quasi-separated scheme and `f : X ⟶ Y` a morphism of finite type. An
invertible module `L` on `X` which is very ample relative to `Y` is the inverse image of `𝒪(1)` by
an immersion into `ℙ(E)` over `Y` where `E` is quasi-coherent *of finite type*. The module `E` is a
submodule of `f_* L`: over each member of a finite affine covering of `Y`, finitely many sections of
`L` give an immersion into a projective space, and `E` contains all these sections.

The proof of `exists_immersion_of_cover` follows the proof of
`Stacks.VeryAmpleGlue.isRelativelyVeryAmple_of_cover` in the library, where `E` is all of `f_* L`.

## Main results

* `Buffalo.AG.Part07.exists_immersion_of_cover`: the immersion defined by a submodule of `f_* L`.
* `Buffalo.AG.Part07.prop_25928_finiteType`: one may choose `E` of finite type.

## References

* the Buffalo lectures on algebraic geometry (1973), video `Oqhr-Gt66es` (7:12:08)
* Stacks Project, tags 01VM, 01VR, 01PG, 02NQ
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open Stacks.Ample Stacks.ProjectiveFromSections
open Stacks.AlgebraicGeometry.RelativeProjBridge
open Stacks.AlgebraicGeometry.RelativeProj
open Stacks.AlgebraicGeometry.RelativeProjInvertibleMorphism
open Stacks.TensorPowers (natTensorPow)
open MonoidalCategory
open Buffalo.AG.Part07.TensorQuotient (compIso)
open Buffalo.AG.Part07.BundleQuotient Stacks.RelativeProj

universe u

namespace Buffalo.AG.Part07

attribute [local instance] Stacks.SheafOfModules.monoidalCategoryPresheafOfModules
  Stacks.SheafOfModules.symmetricCategoryPresheafOfModules
  Stacks.SheafInternalHom.isMonoidal_localIso
  Stacks.SheafInternalHom.isLocalization_sheafify Stacks.SheafInternalHom.monoidalCategory
  Stacks.SheafInternalHom.sheafifyMonoidal Stacks.SheafInternalHom.braidedCategory
  Stacks.SheafInternalHom.schemeMonoidalCategory
  Stacks.SectionRingGeometric.schemeBraidedCategory

variable {X S : Scheme.{u}}

/-- An invertible module which is very ample relative to `f` remains so after a base change. -/
theorem isRelativelyVeryAmple_of_isPullback {X' S' : Scheme.{u}} {f : X ⟶ S} {g : S' ⟶ S}
    {k : X' ⟶ X} {f' : X' ⟶ S'} (sq : IsPullback k f' f g) (L : X.Modules) [IsInvertibleModule X L]
    (hL : Stacks.Tag01VMVeryAmple.IsRelativelyVeryAmple f L) (L' : X'.Modules)
    [IsInvertibleModule X' L'] (e' : L' ≅ (Scheme.Modules.pullback k).obj L) :
    Stacks.Tag01VMVeryAmple.IsRelativelyVeryAmple f' L' := by
  obtain ⟨E, hE, i, him, hover, ⟨e⟩⟩ := hL
  have : E.IsQuasicoherent := hE
  let E' := (Scheme.Modules.pullback g).obj E
  have : E'.IsQuasicoherent := isQuasicoherent_pullback' g E
  let b := bundlePresentationIso E
  let b' := bundlePresentationIso E'
  let β := Stacks.RelativeProj.projectiveBundleBaseChange g E E' (Iso.refl _)
  have hsq := Stacks.RelativeProj.isPullback_projectiveBundleBaseChange g E E' (Iso.refl _)
  have hi : (i ≫ b.hom) ≫ Stacks.RelativeProj.projectiveBundleToBase S E = f := by
    rw [Category.assoc, bundlePresentationIso_hom_comp_toBase]
    exact hover
  let i' := hsq.lift (k ≫ i ≫ b.hom) f' (by rw [Category.assoc, hi, sq.w])
  have hfst : i' ≫ β = k ≫ i ≫ b.hom := hsq.lift_fst _ _ _
  have hsnd : i' ≫ Stacks.RelativeProj.projectiveBundleToBase S' E' = f' := hsq.lift_snd _ _ _
  have hs : IsPullback k (i' ≫ Stacks.RelativeProj.projectiveBundleToBase S' E')
      ((i ≫ b.hom) ≫ Stacks.RelativeProj.projectiveBundleToBase S E) g := by
    rw [hsnd, hi]
    exact sq
  have h₀ : IsPullback k i' (i ≫ b.hom) β := IsPullback.of_bot hs hfst.symm hsq
  have him' : IsImmersion i' :=
    IsImmersion.isStableUnderBaseChange.of_isPullback h₀ inferInstance
  let tE := Stacks.RelativeProj.tautologicalDatumTwist E
  let t : (Scheme.Modules.pullback (i ≫ b.hom)).obj tE ≅ L :=
    (compIso (i ≫ b.hom) b.inv i (by simp)).app (Stacks.Tag01VMVeryAmple.twistOne E) ≪≫ e.symm
  let t' : L' ≅ (Scheme.Modules.pullback i').obj
      (Stacks.RelativeProj.tautologicalDatumTwist E') :=
    e' ≪≫ (Scheme.Modules.pullback k).mapIso t.symm ≪≫
      (compIso k (i ≫ b.hom) (i' ≫ β) hfst.symm).app tE ≪≫
      ((compIso i' β (i' ≫ β) rfl).app tE).symm ≪≫
      (Scheme.Modules.pullback i').mapIso (tautologicalDatumTwistBaseChangeIso g E E' (Iso.refl _))
  refine Stacks.Tag01VMVeryAmple.isRelativelyVeryAmple_of_immersion f' L' E' (i' ≫ b'.inv)
    inferInstance ?_ (t' ≪≫ (compIso i' b'.inv (i' ≫ b'.inv) rfl).app
      (Stacks.Tag01VMVeryAmple.twistOne E'))
  rw [Category.assoc]
  exact (whisker_eq i' (bundlePresentationIso_inv_comp_toBase E')).trans hsnd

/-- `L` is the inverse image of `𝒪(1)` by an immersion over the base into `ℙ(E)`, where `E` is
quasi-coherent of finite type. -/
def IsVeryAmpleOfFiniteType (f : X ⟶ S) (L : X.Modules) : Prop :=
  ∃ (E : S.Modules) (hE : E.IsQuasicoherent), E.IsFiniteType ∧
    have := hE
    ∃ i : X ⟶ (relativeProj (Stacks.Tag01VMRelativeVeryAmple.symAlgebra E)).scheme,
      IsImmersion i ∧
        i ≫ (relativeProj (Stacks.Tag01VMRelativeVeryAmple.symAlgebra E)).toBase = f ∧
          Nonempty (L ≅ (Scheme.Modules.pullback i).obj (Stacks.Tag01VMVeryAmple.twistOne E))

theorem IsVeryAmpleOfFiniteType.isRelativelyVeryAmple {f : X ⟶ S} {L : X.Modules}
    [IsInvertibleModule X L] (h : IsVeryAmpleOfFiniteType f L) :
    Stacks.Tag01VMVeryAmple.IsRelativelyVeryAmple f L := by
  obtain ⟨E, hE, -, i, hi, hif, ⟨e⟩⟩ := h
  exact Stacks.Tag01VMVeryAmple.isRelativelyVeryAmple_of_immersion f L E i hi hif e

/-- The direct image of an invertible module, as the first piece of the algebra of the direct images
of the powers. -/
abbrev directImageOne (f : X ⟶ S) (M : X.Modules) [IsInvertibleModule X M] : S.Modules :=
  (Scheme.Modules.pushforward f).obj (Stacks.AmpleProjectiveImmersion.tensorPowerModule X M 1)

/-- The section over `f⁻¹(V)` of the restriction of `M` given by a section of `f_* M` over `V`. -/
abbrev restrictSection (f : X ⟶ S) (M : X.Modules) [IsInvertibleModule X M] (V : S.Opens)
    (σ : Γ(directImageOne f M, V)) :
    Γ(natTensorPow ((Scheme.Modules.pullback (f ⁻¹ᵁ V).ι).obj M) 1, ⊤) :=
  Stacks.AlgebraicGeometry.ProjChartRatioPullbackLocalMul.restrictPowSection M (f ⁻¹ᵁ V) 1
    ((Stacks.AlgebraicGeometry.CoherentMulSections.powCompare M 1).inv.app (f ⁻¹ᵁ V) σ)

theorem restrictSection_surjective (f : X ⟶ S) (M : X.Modules) [IsInvertibleModule X M]
    (V : S.Opens) : Function.Surjective (restrictSection f M V) := by
  intro y
  obtain ⟨z, hz⟩ := Stacks.QuasiProjectiveCompactification.restrictPowSection_surjective M
    (f ⁻¹ᵁ V) 1 y
  refine ⟨(Stacks.AlgebraicGeometry.CoherentMulSections.powCompare M 1).hom.app (f ⁻¹ᵁ V) z, ?_⟩
  have h1 : (Stacks.AlgebraicGeometry.CoherentMulSections.powCompare M 1).inv.app (f ⁻¹ᵁ V)
      ((Stacks.AlgebraicGeometry.CoherentMulSections.powCompare M 1).hom.app (f ⁻¹ᵁ V) z) = z :=
    Stacks.AlgebraicGeometry.ProjChartRatioPullbackLocalMul.hom_app_inv_app
      (Stacks.AlgebraicGeometry.CoherentMulSections.powCompare M 1).symm (f ⁻¹ᵁ V) z
  change Stacks.AlgebraicGeometry.ProjChartRatioPullbackLocalMul.restrictPowSection M _ 1 _ = y
  rw [h1, hz]

/-- Let `w : E ⟶ f_* M` be a morphism of quasi-coherent modules. If, over each member of an affine
covering of the base, finitely many sections of `E` give an immersion into a projective space, then
`w` gives an immersion into `ℙ(E)`. -/
theorem exists_immersion_of_cover (f : X ⟶ S) (M : X.Modules) [IsInvertibleModule X M]
    [QuasiCompact f] {ι : Type*} (V : ι → S.Opens) (hV : ∀ j, IsAffineOpen (V j))
    (hcov : ⨆ j, V j = ⊤) (n : ι → ℕ) (N : ∀ j, (f ⁻¹ᵁ V j).toScheme.Modules)
    [∀ j, IsInvertibleModule (f ⁻¹ᵁ V j).toScheme (N j)]
    (t : ∀ j, Fin (n j + 1) → Γ(N j, ⊤)) (ht : ∀ j, GeneratesStalks (t j))
    (himm : ∀ j (p : (f ⁻¹ᵁ V j).toScheme ⟶ projectiveSpaceOver (n j) (V j).toScheme),
      p ≫ pullback.fst (terminal.from _) (terminal.from (projectiveSpaceAtUniverse.{u} (n j))) =
        f ∣_ V j →
      (∀ i, (nvCover (t j) i).ι ≫ p ≫ projectiveSpaceOver.toIntegralAtUniverse (n j) _ =
        Stacks.SectionsToProjectiveSpace.toProjectiveSpaceAtUniverse (chartRatio (t j) i)
          (span_range_chartRatio (t j) i)) →
      IsImmersion p)
    (Φ : ∀ j, natTensorPow ((Scheme.Modules.pullback (f ⁻¹ᵁ V j).ι).obj M) 1 ≅ N j)
    (E : S.Modules) [E.IsQuasicoherent] (w : E ⟶ directImageOne f M)
    (σ : ∀ j, Fin (n j + 1) → Γ(E, V j))
    (hσ : ∀ j k, (Φ j).hom.app ⊤ (restrictSection f M (V j) (w.app (V j) (σ j k))) = t j k) :
    ∃ i : X ⟶ (relativeProj (Stacks.Tag01VMRelativeVeryAmple.symAlgebra E)).scheme,
      IsImmersion i ∧
        i ≫ (relativeProj (Stacks.Tag01VMRelativeVeryAmple.symAlgebra E)).toBase = f ∧
          Nonempty (M ≅ (Scheme.Modules.pullback i).obj (Stacks.Tag01VMVeryAmple.twistOne E)) := by
  classical
  have hsep : IsSeparated f :=
    IsZariskiLocalAtTarget.of_iSup_eq_top V hcov fun j =>
      Stacks.VeryAmpleGlue.isSeparated_of_generatesStalks (f ∣_ V j) (t j) (ht j) (himm j)
  let B := Stacks.RelativeAmple.directImageAlgebra f M
  let A := Stacks.Tag01VMRelativeVeryAmple.symAlgebra E
  let Q : GradedPowerMap A f :=
    (Stacks.RelativeAmple.directImagePowerMap f M).precomp
      (Stacks.QuasiProjectiveCompactification.symLift E B w)
  let a : ∀ j, Fin (n j + 1) → A.grading (V j) 1 := fun j k =>
    (A.componentEquiv (V j) 1).symm
      (Scheme.Modules.Hom.app (Scheme.Modules.symmetricAlgebraGen S E) (V j) (σ j k))
  have hval : ∀ j k, (Φ j).hom.app ⊤ ((Q.affineDatum (V j)).toFun 1 (a j k)) = t j k := by
    intro j k
    have h1 : A.componentEquiv (V j) 1 (a j k) =
        Scheme.Modules.Hom.app (Scheme.Modules.symmetricAlgebraGen S E) (V j) (σ j k) :=
      AddEquiv.apply_symm_apply _ _
    rw [GradedPowerMap.affineDatum_toFun_apply, h1]
    change (Φ j).hom.app ⊤
      (Stacks.AlgebraicGeometry.ProjChartRatioPullbackLocalMul.restrictPowSection M (f ⁻¹ᵁ V j) 1
        ((Stacks.RelativeAmple.directImagePowerMap f M).value 1 (V j)
          (((Stacks.QuasiProjectiveCompactification.symLift E B w).app 1).app (V j)
            (Scheme.Modules.Hom.app (Scheme.Modules.symmetricAlgebraGen S E) (V j) (σ j k))))) = _
    rw [Stacks.QuasiProjectiveCompactification.symLift_app_one_symmetricAlgebraGen E B w]
    exact hσ j k
  have hcharts := Stacks.QuasiProjectiveCompactification.chartsAreImmersions_of_cover Q V hV hcov
    n N t ht himm Φ a hval
  have hcovQ := Stacks.QuasiProjectiveCompactification.coveringOpen_eq_top_of_chartsAreImmersions Q
    hcharts
  have himmQ :=
    Stacks.QuasiProjectiveCompactification.isImmersion_globalMorphism_of_chartsAreImmersions
      Q (relativeProj A) hcharts
  have hgen : ∀ x : Q.coveringOpen.toScheme, ∃ (W : S.Opens) (b : Γ(A.piece ((1 : ℕ) : ℤ), W)),
      Q.coveringOpen.ι.base x ∈ Q.nonvanishingOpenAt 1 W b := by
    intro x
    obtain ⟨W, hW, g, hg, x', hx', -⟩ := hcharts (Q.coveringOpen.ι x)
    refine ⟨W, A.componentEquiv W 1 ⟨g, hg⟩, ?_⟩
    rw [← hx']
    exact (Q.nonvanishingOpenAt_affineDatum W 1 ⟨g, hg⟩).le x'.property
  refine ⟨X.topIso.inv ≫ (X.isoOfEq hcovQ).inv ≫ Q.globalMorphism (relativeProj A), inferInstance,
    ?_, ⟨Stacks.VeryAmpleGlue.pullbackTwistOneIso Q hcovQ hgen⟩⟩
  rw [Category.assoc, Category.assoc, Q.globalMorphism_comp_toBase (relativeProj A),
    GradedPowerMap.toBase, ← Category.assoc (X.isoOfEq hcovQ).inv, Scheme.isoOfEq_inv_ι,
    ← Category.assoc, Scheme.toIso_inv_ι, Category.id_comp]

/-- On a quasi-compact and quasi-separated scheme, finitely many sections over affine opens of a
quasi-coherent module belong to one quasi-coherent submodule of finite type. -/
theorem exists_finiteType_submodule [CompactSpace S] [QuasiSeparatedSpace S] (F : S.Modules)
    [F.IsQuasicoherent] {κ : Type*} [Finite κ] (V : κ → S.Opens) (hV : ∀ k, IsAffineOpen (V k))
    (s : ∀ k, Γ(F, V k)) :
    ∃ (E : S.Modules) (_ : E.IsQuasicoherent) (_ : E.IsFiniteType) (w : E ⟶ F),
      ∀ k, ∃ σ : Γ(E, V k), w.app (V k) σ = s k := by
  classical
  have := Fintype.ofFinite κ
  choose G τ hτ using fun k =>
    Stacks.AlgebraicGeometry.Tag01PGColimitClose.affineSections_of_qcqs F ⟨V k, hV k⟩ (s k)
  obtain ⟨H, hH⟩ := IsFiltered.sup_objs_exists (Finset.univ.image G)
  refine ⟨(H.obj : S.Modules), H.property.1, H.property.2, H.obj.arrow, fun k => ?_⟩
  obtain ⟨φ⟩ := hH (Finset.mem_image_of_mem G (Finset.mem_univ k))
  refine ⟨(Subobject.ofLE _ _ φ.hom.le).app (V k) (τ k), ?_⟩
  change ((Subobject.ofLE _ _ φ.hom.le ≫ H.obj.arrow).app (V k)) (τ k) = _
  rw [Subobject.ofLE_arrow]
  exact hτ k

/-- Over a quasi-compact and quasi-separated base, a module which is very ample relative to a
morphism of finite type is the inverse image of `𝒪(1)` by an immersion into the bundle of a
quasi-coherent module of finite type. -/
theorem isVeryAmpleOfFiniteType_of_isRelativelyVeryAmple [CompactSpace S] [QuasiSeparatedSpace S]
    (f : X ⟶ S) [LocallyOfFiniteType f] [QuasiCompact f] (L : X.Modules) [IsInvertibleModule X L]
    (hL : Stacks.Tag01VMVeryAmple.IsRelativelyVeryAmple f L) : IsVeryAmpleOfFiniteType f L := by
  classical
  obtain ⟨J, hJ⟩ := isCompact_univ.elim_finite_subcover (fun j : S.affineOpens => (j.val : Set S))
    (fun j => j.val.isOpen) fun x _ => by
      have hx : x ∈ ⨆ j : S.affineOpens, j.val := iSup_affineOpens_eq_top S ▸ trivial
      simpa using hx
  let V : J → S.Opens := fun j => j.val.val
  have hV : ∀ j, IsAffineOpen (V j) := fun j => j.val.property
  have h' : ∀ j, Stacks.AmpleProjectiveImmersion.HasImmersionTwistOver (f ∣_ V j)
      ((Scheme.Modules.pullback (f ⁻¹ᵁ V j).ι).obj L) := fun j => by
    have : IsAffine (V j).toScheme := hV j
    exact Stacks.CoordinateImmersion.hasImmersionTwistOver_of_isRelativelyVeryAmple (f ∣_ V j) _
      (isRelativelyVeryAmple_of_isPullback (isPullback_morphismRestrict f (V j)).flip L hL _
        (Iso.refl _))
  have hcov : ⨆ j, V j = ⊤ := by
    refine top_unique fun x _ => ?_
    obtain ⟨j, hj, hx⟩ := Set.mem_iUnion₂.1 (hJ (Set.mem_univ x))
    exact Opens.mem_iSup.2 ⟨⟨j, hj⟩, hx⟩
  choose n i him hover e using h'
  let N : ∀ j, (f ⁻¹ᵁ V j).toScheme.Modules := fun j => (Scheme.Modules.pullback
    (i j ≫ projectiveSpaceOver.toIntegralAtUniverse (n j) (V j).toScheme)).obj
      (Stacks.AmpleProjectiveImmersion.twistingSheafAtUniverse.{u} (n j))
  let t : ∀ j, Fin (n j + 1) → Γ(N j, ⊤) := fun j =>
    Stacks.TwistPullbackPinned.pullbackCoordSection
      (i j ≫ projectiveSpaceOver.toIntegralAtUniverse (n j) (V j).toScheme)
  let Φ : ∀ j, natTensorPow ((Scheme.Modules.pullback (f ⁻¹ᵁ V j).ι).obj L) 1 ≅ N j := fun j =>
    λ_ _ ≪≫ (e j).some ≪≫ (Scheme.Modules.pullbackComp (i j) _).app _
  have : IsSeparated f := prop_25928 f L hL
  have : (directImageOne f L).IsQuasicoherent :=
    Stacks.RelativeAmple.isQuasicoherent_pushforward_laurentPowers f L 1
  choose s hs using fun (j : J) (k : Fin (n j + 1)) =>
    restrictSection_surjective f L (V j) ((Φ j).inv.app ⊤ (t j k))
  obtain ⟨E, hE, hft, w, hw⟩ := exists_finiteType_submodule (directImageOne f L)
    (κ := Σ j : J, Fin (n j + 1)) (fun k => V k.1) (fun k => hV k.1) fun k => s k.1 k.2
  choose σ hσ using hw
  refine ⟨E, hE, hft, exists_immersion_of_cover f L V hV hcov n N t
    (fun j => Stacks.ProjectiveSpaceModuli.taut_generates _)
    (fun j p hp hpin => Stacks.VeryAmpleGlue.eq_of_pin_pullbackCoordSection (f ∣_ V j) (i j) p
      (hover j) hp hpin ▸ him j) Φ E w (fun j k => σ ⟨j, k⟩) fun j k => ?_⟩
  rw [hσ ⟨j, k⟩, hs j k]
  exact Stacks.AlgebraicGeometry.ProjChartRatioPullbackLocalMul.hom_app_inv_app _ _ _

/-- Oqhr-Gt66es-25928 (7:12:08) [prop] If `X` has an invertible module `L` very ample relative to
`Y`, then `X` is separated over `Y`. If moreover `Y` is quasi-compact and quasi-separated and `X` is
of finite type over `Y`, then `L` is the inverse image of `𝒪(1)` by an immersion over `Y` into
`ℙ(E)` with `E` quasi-coherent of finite type. -/
@[buffalo "Oqhr-Gt66es-25928"]
theorem prop_25928_finiteType (f : X ⟶ S) (L : X.Modules) [IsInvertibleModule X L]
    (hL : Stacks.Tag01VMVeryAmple.IsRelativelyVeryAmple f L) :
    IsSeparated f ∧ ∀ [CompactSpace S] [QuasiSeparatedSpace S] [LocallyOfFiniteType f]
      [QuasiCompact f], IsVeryAmpleOfFiniteType f L :=
  ⟨prop_25928 f L hL,
    isVeryAmpleOfFiniteType_of_isRelativelyVeryAmple f L hL⟩

end Buffalo.AG.Part07

end
