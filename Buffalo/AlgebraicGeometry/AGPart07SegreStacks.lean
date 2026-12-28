/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import StacksFrontier.AlgebraicGeometry.AmpleImmersionReduction.EventualGeneration
public import StacksFrontier.AlgebraicGeometry.ProductFamilyRatio.Basic
public import StacksFrontier.AlgebraicGeometry.VanishingSystemImmersion.ChartProjection
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpaceModuli.Basic
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpaceBaseChange.Basic
import Grothendieck.Attr

/-!
# Buffalo course, algebraic geometry, part 07: projective spaces and the Segre embedding

Projective spaces over a base scheme, that is the projective bundles of the free modules of finite
type. Let `a : X ⟶ ℙⁿ_S` and `b : X ⟶ ℙᵐ_S` be two morphisms over `S` such that
`X ⟶ ℙⁿ_S ×_S ℙᵐ_S` is an immersion. The products of the homogeneous coordinates define an
immersion of `X` into a projective space over `S`, and the inverse image of `𝒪(1)` is the tensor
product of the two inverse images of `𝒪(1)`. For `X = ℙⁿ_S ×_S ℙᵐ_S` this is the Segre embedding.

On the standard chart of the coordinate `T_{αβ}` the quotients `T_{α'β}/T_{αβ}` and
`T_{αβ'}/T_{αβ}` define a morphism to `ℙⁿ_S ×_S ℙᵐ_S`, whose composite with the morphism defined by
the products is the restriction of the given immersion.

## Main results

* `Buffalo.AG.Part07.exists_isImmersion_tensor`: the immersion defined by the products.
* `Buffalo.AG.Part07.prop_25734_projectiveSpace`, `Buffalo.AG.Part07.prop_26511_projectiveSpace`,
  `Buffalo.AG.Part07.prop_32732_scheme`: the entries of the index.

## References

* the Buffalo lectures on algebraic geometry (1973), video `Oqhr-Gt66es`
* [Stacks Project, Tag 01WD](https://stacks.math.columbia.edu/tag/01WD)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory TopologicalSpace
open Stacks.Ample Stacks.ProjectiveFromSections Stacks.AmpleProjectiveImmersion
open Stacks.SectionProduct Stacks.TensorSectionNonvanishing Stacks.SectionsToProjectiveSpace
open Stacks.ProductFamilyTwist Stacks.ProductFamilyRatio Stacks.ProjectiveSpaceModuli
open Stacks.TwistPullbackPinned

universe u

namespace Buffalo.AG.Part07

attribute [local instance] Stacks.SheafOfModules.monoidalCategoryPresheafOfModules
  Stacks.SheafOfModules.symmetricCategoryPresheafOfModules
  Stacks.SheafInternalHom.isMonoidal_localIso
  Stacks.SheafInternalHom.isLocalization_sheafify Stacks.SheafInternalHom.monoidalCategory
  Stacks.SheafInternalHom.sheafifyMonoidal Stacks.SheafInternalHom.braidedCategory
  Stacks.SheafInternalHom.schemeMonoidalCategory
  Stacks.SectionRingGeometric.schemeBraidedCategory
attribute [local instance] Stacks.TensorSectionNonvanishing.isInvertibleModule_tensorObj

section Product

variable {X : Scheme.{u}} {F G : X.Modules}

/-- The product of two global sections `s` and `t`, seen as the image of `t` by the multiplication
by `s`. -/
theorem prodSection_eq_mulLeft (s : Γ(F, ⊤)) (t : Γ(G, ⊤)) :
    prodSection s t = (mulLeft (unitOfSection F s) G).app ⊤ t := by
  have h : globalSection X (F ⊗ G) (unitOfSection G t ≫ mulLeft (unitOfSection F s) G) =
      (mulLeft (unitOfSection F s) G).app ⊤ (globalSection X G (unitOfSection G t)) :=
    globalSection_comp _ _ _ _
  rw [prodSection, unitMul_eq_mulLeft, h, globalSection_unitOfSection]

theorem resT_app (φ : F ⟶ G) (W : X.Opens) (x : Γ(F, ⊤)) :
    resT W (φ.app ⊤ x) = φ.app W (resT W x) :=
  (PresheafOfModules.naturality_apply φ.val (homOfLE (le_top : W ≤ ⊤)).op x).symm

variable [IsInvertibleModule X F] [IsInvertibleModule X G]

theorem nvCover_prodFamily_le_right {ι κ : Type*} (s : ι → Γ(F, ⊤)) (t : κ → Γ(G, ⊤)) (p : ι × κ) :
    nvCover (prodFamily s t) p ≤ nvCover t p.2 := by
  rw [show nvCover (prodFamily s t) p = nvOpen (F ⊗ G) (prodSection (s p.1) (t p.2)) from rfl,
    nvOpen_prodSection]
  exact inf_le_right

/-- The quotients `(s_α t_β') / (s_α t_β)` are the quotients `t_β' / t_β`. -/
theorem ratio_prodFamily_right {ι κ : Type*} (s : ι → Γ(F, ⊤)) (t : κ → Γ(G, ⊤)) (a : ι)
    (b b' : κ) :
    ratio (prodFamily s t) (a, b) (a, b') =
      Stacks.ProjectiveFromSections.resO (nvCover_prodFamily_le_right s t (a, b))
        (ratio t b b') := by
  refine (eq_div (prodFamily s t (a, b)) le_rfl ?_).symm
  have h (c : κ) : resT (nvCover (prodFamily s t) (a, b)) (prodSection (s a) (t c)) =
      (mulLeft (unitOfSection F (s a)) G).app _
        (resT (nvCover (prodFamily s t) (a, b)) (t c)) := by
    rw [prodSection_eq_mulLeft, resT_app]
  refine (congrArg (_ • ·) (h b)).trans (Eq.trans ?_ (h b').symm)
  rw [← Scheme.Modules.Hom.app_smul, resO_ratio_smul t (nvCover_prodFamily_le_right s t (a, b)) b']

end Product

section Chart

variable {X S : Scheme.{u}} {N m : ℕ} {M M' : X.Modules} [IsInvertibleModule X M]
  [IsInvertibleModule X M']

/-- Let `q : X ⟶ ℙᴺ_S` be defined by the sections `P` and `j : X ⟶ ℙᵐ_S` by the sections `s`. If
the quotients `P_{κ α'} / P_i`, with `κ α = i`, are the quotients `s_α' / s_α`, then `j` factors
through `q` on the chart of `P_i`, by a morphism over `S`. -/
theorem exists_chart_factor (P : Fin (N + 1) → Γ(M, ⊤)) (s : Fin (m + 1) → Γ(M', ⊤)) {f : X ⟶ S}
    (q : X ⟶ projectiveSpaceOver N S)
    (hqf : q ≫ pullback.fst (terminal.from S)
      (terminal.from (projectiveSpaceAtUniverse.{u} N)) = f)
    (j : X ⟶ projectiveSpaceOver m S)
    (hjf : j ≫ pullback.fst (terminal.from S)
      (terminal.from (projectiveSpaceAtUniverse.{u} m)) = f)
    (i : Fin (N + 1)) (α : Fin (m + 1)) (κ : Fin (m + 1) → Fin (N + 1)) (hκ : κ α = i)
    (hqchart : (nvCover P i).ι ≫ q ≫ projectiveSpaceOver.toIntegralAtUniverse N S =
      toProjectiveSpaceAtUniverse (chartRatio P i) (span_range_chartRatio P i))
    (hjchart : (nvCover s α).ι ≫ j ≫ projectiveSpaceOver.toIntegralAtUniverse m S =
      toProjectiveSpaceAtUniverse (chartRatio s α) (span_range_chartRatio s α))
    (hle : nvCover P i ≤ nvCover s α)
    (hr : ∀ α', ratio P i (κ α') =
      Stacks.ProjectiveFromSections.resO hle (ratio s α α'))
    (e : nvCover P i ≤ q ⁻¹ᵁ projectiveSpaceOver.standardChart N S i) :
    ∃ c : (projectiveSpaceOver.standardChart N S i).toScheme ⟶ projectiveSpaceOver m S,
      c ≫ pullback.fst (terminal.from S) (terminal.from (projectiveSpaceAtUniverse.{u} m)) =
        (projectiveSpaceOver.standardChart N S i).ι ≫ pullback.fst (terminal.from S)
          (terminal.from (projectiveSpaceAtUniverse.{u} N)) ∧
      q.resLE (projectiveSpaceOver.standardChart N S i) (nvCover P i) e ≫ c =
        (nvCover P i).ι ≫ j := by
  have hh : Ideal.span (Set.range fun α' => chartCoordScheme.{u} N S i (κ α')) = ⊤ := by
    rw [Ideal.eq_top_iff_one]
    refine Ideal.subset_span ⟨α, ?_⟩
    change chartCoordScheme.{u} N S i (κ α) = 1
    rw [hκ, chartCoordScheme_self]
  refine ⟨Stacks.LinearChartProjection.chartProjOf i _ hh, liftOver_fst _ _,
    Stacks.LinearChartProjection.resLE_comp_chartProjOf P s q hqf j hjf i α hjchart hle e _ hh
      fun α' => ?_⟩
  refine (appTop_resLE_chartCoordScheme P q i hqchart e (κ α')).trans ?_
  refine Eq.trans ?_
    (Stacks.ProjectiveFromSections.homOfLE_appTop_topIso_inv hle (ratio s α α')).symm
  rw [chartRatio, hr α']

end Chart

section Segre

variable {X S : Scheme.{u}} {n m : ℕ}

/-- Let `a : X ⟶ ℙⁿ_S` and `b : X ⟶ ℙᵐ_S` be morphisms over `S` such that `X ⟶ ℙⁿ_S ×_S ℙᵐ_S` is
an immersion. There is an immersion of `X` into `ℙ^{nm + n + m}_S` over `S`, for which the inverse
image of `𝒪(1)` is the tensor product of its inverse images by `a` and `b`. -/
theorem exists_isImmersion_tensor (f : X ⟶ S) (a : X ⟶ projectiveSpaceOver n S)
    (b : X ⟶ projectiveSpaceOver m S) (ha : a ≫ (projectiveSpaceOver n S ↘ S) = f)
    (hb : b ≫ (projectiveSpaceOver m S ↘ S) = f)
    (h : IsImmersion (pullback.lift a b (ha.trans hb.symm))) :
    ∃ k : X ⟶ projectiveSpaceOver (n * m + n + m) S, IsImmersion k ∧
      k ≫ (projectiveSpaceOver (n * m + n + m) S ↘ S) = f ∧
      Nonempty (((Scheme.Modules.pullback a).obj (projectiveSpaceTwistingSheaf n S) ⊗
          (Scheme.Modules.pullback b).obj (projectiveSpaceTwistingSheaf m S) : X.Modules) ≅
        (Scheme.Modules.pullback k).obj
          (projectiveSpaceTwistingSheaf (n * m + n + m) S)) := by
  let a' := a ≫ projectiveSpaceOver.toIntegralAtUniverse n S
  let b' := b ≫ projectiveSpaceOver.toIntegralAtUniverse m S
  let F := (Scheme.Modules.pullback a').obj (twistingSheafAtUniverse.{u} n)
  let G := (Scheme.Modules.pullback b').obj (twistingSheafAtUniverse.{u} m)
  have : IsInvertibleModule X F := (tautological a').isInvertible
  have : IsInvertibleModule X G := (tautological b').isInvertible
  let s : Fin (n + 1) → Γ(F, ⊤) := pullbackCoordSection.{u} a'
  let t : Fin (m + 1) → Γ(G, ⊤) := pullbackCoordSection.{u} b'
  let ε := segreIndexEquiv n m
  let P : Fin (n * m + n + m + 1) → Γ(F ⊗ G, ⊤) := prodFamily s t ∘ ε
  have hP : GeneratesStalks P :=
    generatesStalks_comp_equiv ε (generatesStalks_prodFamily (taut_generates a')
      (taut_generates b'))
  obtain ⟨q, hqf, hq⟩ :=
    Stacks.ProjGlobalSectionsAppTop.exists_hom_projectiveSpaceOver_of_generatesStalks P hP f
  obtain ⟨e⟩ := Stacks.AmpleImmersionReduction.twistPullback f (F ⊗ G) _ P hP q hqf hq
  refine ⟨q, ?_, hqf, ⟨(((Scheme.Modules.pullbackComp a
    (projectiveSpaceOver.toIntegralAtUniverse n S)).app (twistingSheafAtUniverse.{u} n)) ⊗ᵢ
    ((Scheme.Modules.pullbackComp b (projectiveSpaceOver.toIntegralAtUniverse m S)).app
      (twistingSheafAtUniverse.{u} m))) ≪≫ e⟩⟩
  refine Stacks.ChartImmersionFinish.isImmersion_of_isImmersion_standardChart_subcover P hP q hq
    (fun i : Fin (n * m + n + m + 1) => i) (exists_mem_nvCover_of_generatesStalks P hP)
    fun i => ?_
  have hpre := Stacks.AmpleImmersionReduction.preimage_standardChart P hP q hq i
  obtain ⟨c₁, hc₁, h₁⟩ := exists_chart_factor P s q hqf a ha i (ε i).1
    (fun α' => ε.symm (α', (ε i).2)) (ε.symm_apply_apply i) (hq i) (taut_pin a' (ε i).1)
    (nvCover_prodFamily_le_left s t (ε i))
    (fun α' => (congrArg (ratio (prodFamily s t) (ε i)) (ε.apply_symm_apply _)).trans
      (ratio_prodFamily s t (ε i).1 α' (ε i).2)) hpre.ge
  obtain ⟨c₂, hc₂, h₂⟩ := exists_chart_factor P t q hqf b hb i (ε i).2
    (fun β' => ε.symm ((ε i).1, β')) (ε.symm_apply_apply i) (hq i) (taut_pin b' (ε i).2)
    (nvCover_prodFamily_le_right s t (ε i))
    (fun β' => (congrArg (ratio (prodFamily s t) (ε i)) (ε.apply_symm_apply _)).trans
      (ratio_prodFamily_right s t (ε i).1 (ε i).2 β')) hpre.ge
  refine ⟨q.resLE (projectiveSpaceOver.standardChart (n * m + n + m) S i) (nvCover P i) hpre.ge,
    ?_, Scheme.Hom.resLE_comp_ι _ _⟩
  let c := pullback.lift (f := (projectiveSpaceOver n S ↘ S)) (g := (projectiveSpaceOver m S ↘ S))
    c₁ c₂ (hc₁.trans hc₂.symm)
  have hc : q.resLE (projectiveSpaceOver.standardChart (n * m + n + m) S i) (nvCover P i)
      hpre.ge ≫ c = (nvCover P i).ι ≫ pullback.lift a b (ha.trans hb.symm) := by
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, pullback.lift_fst]
      exact (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans h₁
    · rw [Category.assoc, Category.assoc, pullback.lift_snd]
      exact (congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans h₂
  have : IsImmersion (q.resLE (projectiveSpaceOver.standardChart (n * m + n + m) S i)
      (nvCover P i) hpre.ge ≫ c) := by
    rw [hc]
    infer_instance
  exact IsImmersion.of_comp _ c

/-- The Segre embedding `ℙⁿ_S ×_S ℙᵐ_S ⟶ ℙ^{nm + n + m}_S`, for which the inverse image of `𝒪(1)`
is the tensor product of the inverse images of the two sheaves `𝒪(1)`. -/
theorem exists_segre (n m : ℕ) (S : Scheme.{u}) :
    ∃ k : pullback (projectiveSpaceOver n S ↘ S) (projectiveSpaceOver m S ↘ S) ⟶
        projectiveSpaceOver (n * m + n + m) S, IsImmersion k ∧
      k ≫ (projectiveSpaceOver (n * m + n + m) S ↘ S) =
        pullback.fst _ _ ≫ (projectiveSpaceOver n S ↘ S) ∧
      Nonempty (((Scheme.Modules.pullback (pullback.fst _ _)).obj
            (projectiveSpaceTwistingSheaf n S) ⊗
          (Scheme.Modules.pullback (pullback.snd _ _)).obj
            (projectiveSpaceTwistingSheaf m S) : Scheme.Modules _) ≅
        (Scheme.Modules.pullback k).obj (projectiveSpaceTwistingSheaf (n * m + n + m) S)) := by
  refine exists_isImmersion_tensor _ (pullback.fst _ _) (pullback.snd _ _) rfl
    pullback.condition.symm ?_
  have h : pullback.lift (pullback.fst (projectiveSpaceOver n S ↘ S) (projectiveSpaceOver m S ↘ S))
      (pullback.snd _ _) pullback.condition = 𝟙 _ := by
    apply pullback.hom_ext <;> simp
  rw [h]
  infer_instance

/-- Oqhr-Gt66es-25734 (7:08:54) [prop] The case where the module `E` on `Y` is free of rank
`n + 1`, so that `ℙ(E) = ℙⁿ_Y`: the `Y`-morphisms `X ⟶ ℙⁿ_Y` correspond to the invertible
modules on `X` with `n + 1` sections which generate them, up to isomorphism, that is to the
invertible quotients of the inverse image `𝒪_X^{n + 1}` of `E`. To a morphism correspond the
inverse images of `𝒪(1)` and of the homogeneous coordinates. -/
@[buffalo "Oqhr-Gt66es-25734"]
theorem prop_25734_projectiveSpace (f : X ⟶ S) (n : ℕ) :
    Function.Bijective fun g : {g : X ⟶ projectiveSpaceOver n S //
        g ≫ (projectiveSpaceOver n S ↘ S) = f} =>
      pointsOfHom (g.val ≫ projectiveSpaceOver.toIntegralAtUniverse n S) := by
  refine ⟨fun g g' h => Subtype.ext ?_, fun t => ?_⟩
  · rw [← liftOver_eq f g.val g.property, ← liftOver_eq f g'.val g'.property,
      pointsOfHom_injective h]
  · obtain ⟨g, rfl⟩ := pointsOfHom_surjective t
    refine ⟨⟨liftOver f g, liftOver_fst f g⟩, ?_⟩
    exact congrArg pointsOfHom (liftOver_snd f g)

/-- Oqhr-Gt66es-26511 (7:21:51) [prop] The case of the immersions into projective spaces: the tensor
product of two invertible modules which are the inverse images of `𝒪(1)` by immersions into
projective spaces over `S` has the same property, by the Segre embedding; so have the positive
powers of such a module. -/
@[buffalo "Oqhr-Gt66es-26511"]
theorem prop_26511_projectiveSpace (f : X ⟶ S) (L : X.Modules) (hL : HasImmersionTwistOver f L) :
    (∀ L' : X.Modules, HasImmersionTwistOver f L' →
      HasImmersionTwistOver f (L ⊗ L' : X.Modules)) ∧
    ∀ [IsInvertibleModule X L] (d : ℕ), 0 < d →
      HasImmersionTwistOver f (tensorPowModule X L (d : ℤ)) := by
  have key {L₁ L₂ : X.Modules} (h₁ : HasImmersionTwistOver f L₁)
      (h₂ : HasImmersionTwistOver f L₂) : HasImmersionTwistOver f (L₁ ⊗ L₂ : X.Modules) := by
    obtain ⟨n, i, hi, hif, ⟨e₁⟩⟩ := h₁
    obtain ⟨m, j, hj, hjf, ⟨e₂⟩⟩ := h₂
    obtain ⟨k, hk, hkf, ⟨e⟩⟩ := exists_isImmersion_tensor f i j hif hjf
      (isImmersion_lift i j (hif.trans hjf.symm))
    exact ⟨_, k, hk, hkf, ⟨(e₁ ⊗ᵢ e₂) ≪≫ e⟩⟩
  have congr {L₁ L₂ : X.Modules} (e : L₁ ≅ L₂) (h₁ : HasImmersionTwistOver f L₁) :
      HasImmersionTwistOver f L₂ := by
    obtain ⟨n, i, hi, hif, ⟨e₁⟩⟩ := h₁
    exact ⟨n, i, hi, hif, ⟨e.symm ≪≫ e₁⟩⟩
  refine ⟨fun L' => key hL, fun d hd => ?_⟩
  induction d, hd using Nat.le_induction with
  | base => exact congr (tensorPowModuleOneIso X L).symm hL
  | succ d _ ih =>
    refine congr (Stacks.AmpleEventualGeneration.tensorPowAdd (a := (d : ℤ)) (b := 1) ?_)
      (key ih (congr (tensorPowModuleOneIso X L).symm hL))
    push_cast
    rfl

/-- Oqhr-Gt66es-32732 (9:05:32) [prop] Let `i : X ⟶ ℙⁿ_Y` be an immersion over `Y` and
`j : Y ⟶ ℙᵐ_Z` an immersion over `Z`, and let `L` and `M` be the inverse images of `𝒪(1)`. Then
`X ⟶ ℙⁿ_Z ×_Z ℙᵐ_Z` is an immersion, and by the Segre embedding there is an immersion of `X` into
`ℙ^{(n + 1)(m + 1) - 1}_Z` over `Z` for which the inverse image of `𝒪(1)` is `L ⊗ f^* M`. -/
@[buffalo "Oqhr-Gt66es-32732"]
theorem prop_32732_scheme {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (n m : ℕ)
    (i : X ⟶ projectiveSpaceOver n Y) [IsImmersion i] (hi : i ≫ (projectiveSpaceOver n Y ↘ Y) = f)
    (j : Y ⟶ projectiveSpaceOver m Z) [IsImmersion j]
    (hj : j ≫ (projectiveSpaceOver m Z ↘ Z) = g) :
    (∃ k : X ⟶ pullback (projectiveSpaceOver n Z ↘ Z) (projectiveSpaceOver m Z ↘ Z),
      IsImmersion k ∧ k ≫ pullback.fst _ _ = i ≫ projectiveSpaceOverMap n g ∧
        k ≫ pullback.snd _ _ = f ≫ j) ∧
    ∃ k : X ⟶ projectiveSpaceOver ((n + 1) * (m + 1) - 1) Z, IsImmersion k ∧
      k ≫ (projectiveSpaceOver ((n + 1) * (m + 1) - 1) Z ↘ Z) = f ≫ g ∧
      Nonempty (((Scheme.Modules.pullback i).obj (projectiveSpaceTwistingSheaf n Y) ⊗
          (Scheme.Modules.pullback f).obj
            ((Scheme.Modules.pullback j).obj (projectiveSpaceTwistingSheaf m Z)) : X.Modules) ≅
        (Scheme.Modules.pullback k).obj
          (projectiveSpaceTwistingSheaf ((n + 1) * (m + 1) - 1) Z)) := by
  have ha : (i ≫ projectiveSpaceOverMap n g) ≫ (projectiveSpaceOver n Z ↘ Z) = f ≫ g := by
    rw [← hi, Category.assoc, Category.assoc]
    exact congrArg (i ≫ ·) (projectiveSpaceOverMap_fst n g)
  have hb : (f ≫ j) ≫ (projectiveSpaceOver m Z ↘ Z) = f ≫ g := by rw [Category.assoc, hj]
  have hw : projectiveSpaceOverMap n g ≫ (projectiveSpaceOver n Z ↘ Z) =
      ((projectiveSpaceOver n Y ↘ Y) ≫ j) ≫ (projectiveSpaceOver m Z ↘ Z) := by
    rw [Category.assoc, hj]
    exact projectiveSpaceOverMap_fst n g
  let l := pullback.lift (projectiveSpaceOverMap n g) ((projectiveSpaceOver n Y ↘ Y) ≫ j) hw
  have hl : IsPullback l (projectiveSpaceOver n Y ↘ Y) (pullback.snd _ _) j := by
    refine IsPullback.of_right (h₁₂ := pullback.fst _ _) (h₂₂ := (projectiveSpaceOver m Z ↘ Z))
      ?_ (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback _ _)
    rw [pullback.lift_fst, hj]
    exact isPullback_projectiveSpaceOverMap n g
  have hlI : IsImmersion l := MorphismProperty.of_isPullback (P := @IsImmersion) hl.flip ‹_›
  have hk : pullback.lift (i ≫ projectiveSpaceOverMap n g) (f ≫ j) (ha.trans hb.symm) = i ≫ l := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst, Category.assoc, pullback.lift_fst]
    · rw [pullback.lift_snd, Category.assoc, pullback.lift_snd, ← Category.assoc, hi]
  have hkI : IsImmersion (pullback.lift (i ≫ projectiveSpaceOverMap n g) (f ≫ j)
      (ha.trans hb.symm)) := by
    rw [hk]
    infer_instance
  refine ⟨⟨_, hkI, pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩, ?_⟩
  have hN : n * m + n + m = (n + 1) * (m + 1) - 1 := by
    have : (n + 1) * (m + 1) = n * m + n + m + 1 := by ring
    omega
  obtain ⟨k, hk₁, hk₂, ⟨e⟩⟩ := exists_isImmersion_tensor (f ≫ g) _ _ ha hb hkI
  have hmap : projectiveSpaceOverMap n g ≫ projectiveSpaceOver.toIntegralAtUniverse n Z =
      projectiveSpaceOver.toIntegralAtUniverse n Y := projectiveSpaceOverMap_snd n g
  let e₁ : (Scheme.Modules.pullback i).obj (projectiveSpaceTwistingSheaf n Y) ≅
      (Scheme.Modules.pullback (i ≫ projectiveSpaceOverMap n g)).obj
        (projectiveSpaceTwistingSheaf n Z) :=
    (Scheme.Modules.pullback i).mapIso
      ((Scheme.Modules.pullbackCongr hmap).symm.app (twistingSheafAtUniverse.{u} n) ≪≫
        (Scheme.Modules.pullbackComp (projectiveSpaceOverMap n g)
          (projectiveSpaceOver.toIntegralAtUniverse n Z)).symm.app _) ≪≫
      (Scheme.Modules.pullbackComp i (projectiveSpaceOverMap n g)).app _
  let e₂ := (Scheme.Modules.pullbackComp f j).app (projectiveSpaceTwistingSheaf m Z)
  rw [← hN]
  exact ⟨k, hk₁, hk₂, ⟨(e₁ ⊗ᵢ e₂) ≪≫ e⟩⟩

end Segre

end Buffalo.AG.Part07
