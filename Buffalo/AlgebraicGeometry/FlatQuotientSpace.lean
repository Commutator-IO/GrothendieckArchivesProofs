/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import StacksFrontier.AlgebraicGeometry.Spaces.EtaleChartFppfDescent
public import StacksFrontier.AlgebraicGeometry.Spaces.Quotients.CoveringMap
public import StacksFrontier.AlgebraicGeometry.Spaces.Representable.Bootstrap.FlatRelationQuotient
public import StacksFrontier.CategoryTheory.EquivalenceRelation.Slice
public import StacksFrontier.CategoryTheory.EquivalenceRelation.Transfer
public import StacksFrontier.AlgebraicGeometry.Topologies.Fppf.QuasiCompactLocal

/-!
# The quotient space of a flat equivalence relation of schemes

Let `t s : R ⟶ X` be an equivalence relation in schemes over `S`, with `t` and `s` flat and
locally of finite presentation. The quotient `X/R` of the fppf sheaf `X` by `R` is an algebraic
space (Stacks 04S6). This file records what is needed to read properties of `X/R` on the relation:

* `prop_of_locallyLift`: a property of morphisms which is local on the target for the fppf
  topology may be checked after a locally surjective map of sheaves;
* `prop_quotientMap`: the projection `X ⟶ X/R` has every such property that `s` has;
* `prop_diag_quotientSpace`: the diagonal of `X/R` has every such property that
  `R ⟶ X ×_S X` has.

A quotient is always taken in the sense of sheaves for the fppf topology, on a big fppf site
containing the schemes under consideration.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space Opposite

universe u

namespace Buffalo.FlatQuotient

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- A property `P` of morphisms of schemes, read on the representable morphisms of presheaves
on the big fppf site of `S`. -/
abbrev Rep (hS : B.Contains S) (P : MorphismProperty Scheme.{u}) :
    MorphismProperty ((BigFppfOver B S hS)ᵒᵖ ⥤ Type u) :=
  (P.inverseImage (BigFppfOver.toScheme B S hS)).presheaf

/-- Every map of a scheme `T` to `F` lifts to `U` on an fppf covering of `T`. -/
def LocallyLifts {U F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (π : U ⟶ F) : Prop :=
  ∀ (T : BigFppfOver B S hS) (ξ : yoneda.obj T ⟶ F),
    ∃ W ∈ BigFppfOver.topology B S hS T, ∀ ⦃V : BigFppfOver B S hS⦄ ⦃f : V ⟶ T⦄, W.arrows f →
      ∃ a : yoneda.obj V ⟶ U, a ≫ π = yoneda.map f ≫ ξ

theorem LocallyLifts.of_isLocallySurjective {U F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (π : U ⟶ F)
    (hπ : Presheaf.IsLocallySurjective (BigFppfOver.topology B S hS) π) : LocallyLifts π := by
  intro T ξ
  refine ⟨Presheaf.imageSieve π (yonedaEquiv ξ), Presheaf.imageSieve_mem _ _ _, fun V f hf ↦ ?_⟩
  obtain ⟨a, ha⟩ := hf
  refine ⟨yonedaEquiv.symm a, yonedaEquiv.injective ?_⟩
  rw [← yonedaEquiv_naturality, yonedaEquiv_comp, Equiv.apply_symm_apply, ha]

/-- A property local on the target for the fppf topology may be checked on a covering sieve. -/
theorem descend {P : MorphismProperty Scheme.{u}} [P.IsLocalAtTarget Scheme.fppfPrecoverage]
    {Y T : BigFppfOver B S hS} (p : Y ⟶ T) {W : Sieve T}
    (hW : W ∈ BigFppfOver.topology B S hS T)
    (h : ∀ ⦃V : BigFppfOver B S hS⦄ ⦃f : V ⟶ T⦄, W.arrows f →
      ∃ (Y' : BigFppfOver B S hS) (f' : Y' ⟶ Y) (p' : Y' ⟶ V), IsPullback f' p' p f ∧
        P ((BigFppfOver.toScheme B S hS).map p')) :
    P ((BigFppfOver.toScheme B S hS).map p) := by
  obtain ⟨E, hE, hle⟩ := exists_fppf_hypercover_refining_sieve hS T W hW
  have hcov : ((E.map (BigFppfOver.forget B S hS)).map B.inclusion).presieve₀ ∈
      Scheme.fppfPrecoverage ((BigFppfOver.toScheme B S hS).obj T) := by
    simpa [AlgebraicGeometry.IsFppfCovering, Scheme.fppfPrecoverage,
      PreZeroHypercover.presieve₀_map]
      using B.isFppfCovering_of_isCovering hE
  refine MorphismProperty.IsLocalAtTarget.of_forall_pullbackSnd hcov ?_
  rintro _ _ _ ⟨i⟩
  obtain ⟨Y', f', p', hsq, hp'⟩ := h (hle _ _ (Presieve.ofArrows.mk i))
  have hsq' := hsq.map (BigFppfOver.toScheme B S hS)
  refine (P.cancel_left_of_respectsIso hsq'.isoPullback.hom _).1 ?_
  change P (hsq'.isoPullback.hom ≫ pullback.snd _ ((BigFppfOver.toScheme B S hS).map (E.f i)))
  rwa [hsq'.isoPullback_hom_snd]

/-- **Descent of a property along a locally surjective map.** Let `f : F ⟶ G` be representable
and let `π : U ⟶ G` be locally surjective. If the base change of `f` along `π` has a property `P`
which is local on the target for the fppf topology, then so has `f`. -/
theorem prop_of_locallyLift {P : MorphismProperty Scheme.{u}} [P.IsStableUnderBaseChange]
    [P.IsLocalAtTarget Scheme.fppfPrecoverage] {F G U E : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {f : F ⟶ G} {π : U ⟶ G} {g : E ⟶ U} {e : E ⟶ F} (hf : yoneda.relativelyRepresentable f)
    (hπ : LocallyLifts π) (h : IsPullback e g f π) (hg : Rep hS P g) : Rep hS P f := by
  have : (P.inverseImage (BigFppfOver.toScheme B S hS)).RespectsIso :=
    MorphismProperty.RespectsIso.inverseImage _ _
  refine MorphismProperty.relative_of_snd hf fun T ξ ↦ ?_
  obtain ⟨W, hW, hWl⟩ := hπ T ξ
  refine descend (hf.snd ξ) hW fun V v hv ↦ ?_
  obtain ⟨a, ha⟩ := hWl hv
  have hsq := hf.isPullback ξ
  have hVg := hg.rep.isPullback a
  have h₁ : IsPullback (hg.rep.fst a ≫ e) (yoneda.map (hg.rep.snd a)) f (yoneda.map v ≫ ξ) :=
    ha ▸ hVg.paste_horiz h
  let l := hsq.lift (hg.rep.fst a ≫ e) (yoneda.map (hg.rep.snd a) ≫ yoneda.map v)
    (by simpa using h₁.w)
  have hl₁ : l ≫ hf.fst ξ = hg.rep.fst a ≫ e := hsq.lift_fst _ _ _
  have hl₂ : l ≫ yoneda.map (hf.snd ξ) = yoneda.map (hg.rep.snd a) ≫ yoneda.map v :=
    hsq.lift_snd _ _ _
  have h₂ : IsPullback l (yoneda.map (hg.rep.snd a)) (yoneda.map (hf.snd ξ)) (yoneda.map v) :=
    IsPullback.of_right (by rwa [hl₁]) hl₂ hsq
  refine ⟨_, yoneda.preimage l, hg.rep.snd a, ?_, hg.property_snd a⟩
  refine IsPullback.of_map yoneda (yoneda.map_injective ?_) (by rwa [yoneda.map_preimage])
  rw [Functor.map_comp, Functor.map_comp, yoneda.map_preimage, hl₂]

variable [HasSheafify (BigFppfOver.topology B S hS) (Type u)] {R X : BigFppfOver B S hS}

/-- The relation `(t, s)`, as a relation of sheaves over the point. -/
noncomputable abbrev rel (t s : R ⟶ X) :
    PreRelation (Over.mk (terminal.from (yoneda.obj R))) (Over.mk (terminal.from (yoneda.obj X))) :=
  prod.lift (Over.homMk (yoneda.map t)) (Over.homMk (yoneda.map s))

/-- The quotient of the sheaf `X` by the relation `(t, s)`, for the fppf topology. -/
noncomputable abbrev quotientSpace (t s : R ⟶ X) : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u :=
  (quotientSheaf (rel t s)).obj

/-- The projection of `X` on its quotient. -/
noncomputable abbrev quotientMap (t s : R ⟶ X) : yoneda.obj X ⟶ quotientSpace t s :=
  toQuotientSheaf (rel t s)

/-- A flat equivalence relation of schemes, in the site: `t` and `s` are flat and locally of
finite presentation and `(t, s)` is an equivalence relation. -/
structure IsFlatRelation (t s : R ⟶ X) : Prop where
  rel : IsEquivalenceRelation ((BigFppfOver.toScheme B S hS).map t)
    ((BigFppfOver.toScheme B S hS).map s)
  flat_t : Flat ((BigFppfOver.toScheme B S hS).map t)
  flat_s : Flat ((BigFppfOver.toScheme B S hS).map s)
  lfp_t : LocallyOfFinitePresentation ((BigFppfOver.toScheme B S hS).map t)
  lfp_s : LocallyOfFinitePresentation ((BigFppfOver.toScheme B S hS).map s)

variable {t s : R ⟶ X}

omit [HasSheafify (BigFppfOver.topology B S hS) (Type u)] in
theorem rel_target : (rel t s).target = Over.homMk (yoneda.map t) := prod.lift_fst _ _

omit [HasSheafify (BigFppfOver.topology B S hS) (Type u)] in
theorem rel_source : (rel t s).source = Over.homMk (yoneda.map s) := prod.lift_snd _ _

omit [HasSheafify (BigFppfOver.topology B S hS) (Type u)] in
theorem isEquivalenceRelation_rel (h : IsFlatRelation t s) :
    IsEquivalenceRelation (rel t s).target (rel t s).source := by
  have hsite : IsEquivalenceRelation t s := by
    have : IsEquivalenceRelation t.left s.left := isEquivalenceRelation_of_map B.inclusion _ _ h.rel
    exact isEquivalenceRelation_of_left t s
  have _ : HasFiniteLimits (BigFppfOver B S hS) := hasFiniteLimits_of_hasTerminal_and_pullbacks
  have hy := isEquivalenceRelation_map yoneda _ _ hsite
  rw [rel_target, rel_source]
  exact isEquivalenceRelation_of_left (h := hy) _ _

/-- **Stacks 04S6.** The quotient of a scheme by a flat equivalence relation is an algebraic
space. -/
theorem isAlgebraicSpace_quotientSpace (h : IsFlatRelation t s) :
    IsAlgebraicSpace B S hS (quotientSpace t s) := by
  refine bootstrap04S6QuotientSheaf B S hS (rel t s) (isAlgebraicSpace_yoneda B S hS R)
    (isAlgebraicSpace_yoneda B S hS X) (isEquivalenceRelation_rel h) ?_ ?_ ?_ ?_
  · rw [rel_target]
    exact (holdsOnEveryEtaleChart_yoneda_map_iff B S hS
      Flat.isEtaleLocalOnSourceAndTarget t).2 h.flat_t
  · rw [rel_target]
    exact (holdsOnEveryEtaleChart_yoneda_map_iff B S hS
      LocallyOfFinitePresentation.isEtaleLocalOnSourceAndTarget t).2 h.lfp_t
  · rw [rel_source]
    exact (holdsOnEveryEtaleChart_yoneda_map_iff B S hS
      Flat.isEtaleLocalOnSourceAndTarget s).2 h.flat_s
  · rw [rel_source]
    exact (holdsOnEveryEtaleChart_yoneda_map_iff B S hS
      LocallyOfFinitePresentation.isEtaleLocalOnSourceAndTarget s).2 h.lfp_s

/-- The relation is the fibre square of the projection: `R = X ×_{X/R} X`. -/
theorem isPullback_quotientMap (h : IsFlatRelation t s) :
    IsPullback (yoneda.map s) (yoneda.map t) (quotientMap t s) (quotientMap t s) := by
  have := isPullback_toQuotientSheaf (rel t s) (isEquivalenceRelation_rel h)
    (isAlgebraicSpace_yoneda B S hS R).isSheaf (isAlgebraicSpace_yoneda B S hS X).isSheaf
  rwa [rel_target, rel_source] at this

theorem locallyLifts_quotientMap (t s : R ⟶ X) : LocallyLifts (quotientMap t s) :=
  .of_isLocallySurjective _ (isLocallySurjective_toQuotientSheaf _)

theorem relativelyRepresentable_quotientMap (h : IsFlatRelation t s) :
    yoneda.relativelyRepresentable (quotientMap t s) :=
  (isAlgebraicSpace_quotientSpace h).diagonal_representable.of_diag _

/-- The projection on the quotient has every property, local on the target for the fppf topology,
that `t` has. -/
theorem prop_quotientMap (h : IsFlatRelation t s) (P : MorphismProperty Scheme.{u})
    [P.IsStableUnderBaseChange] [P.IsLocalAtTarget Scheme.fppfPrecoverage]
    (ht : P ((BigFppfOver.toScheme B S hS).map t)) : Rep hS P (quotientMap t s) :=
  prop_of_locallyLift (relativelyRepresentable_quotientMap h) (locallyLifts_quotientMap t s)
    (isPullback_quotientMap h) ((BigFppfOver.presheaf_inverseImage_yoneda_map_iff B S hS P t).2 ht)

/-- The projection on the quotient is flat, as a morphism of algebraic spaces. -/
theorem isFlat_quotientMap (h : IsFlatRelation t s) : IsFlat B S hS (quotientMap t s) := by
  refine holdsOnEveryEtaleChart_toQuotientSheaf (rel t s) (isEquivalenceRelation_rel h)
    (isAlgebraicSpace_yoneda B S hS R) (isAlgebraicSpace_yoneda B S hS X)
    (isAlgebraicSpace_quotientSpace h) (@Flat) Flat.isEtaleLocalOnSourceAndTarget
    (holdsOnEveryEtaleChart_isStableUnderBaseChange B S hS (@Flat)
      Flat.isEtaleLocalOnSourceAndTarget) ?_
  rw [rel_target]
  exact (holdsOnEveryEtaleChart_yoneda_map_iff B S hS
      Flat.isEtaleLocalOnSourceAndTarget t).2 h.flat_t

/-- The projection on the quotient is locally of finite presentation, as a morphism of algebraic
spaces. -/
theorem isLocallyOfFinitePresentation_quotientMap (h : IsFlatRelation t s) :
    IsLocallyOfFinitePresentation B S hS (quotientMap t s) := by
  refine holdsOnEveryEtaleChart_toQuotientSheaf (rel t s) (isEquivalenceRelation_rel h)
    (isAlgebraicSpace_yoneda B S hS R) (isAlgebraicSpace_yoneda B S hS X)
    (isAlgebraicSpace_quotientSpace h) (@LocallyOfFinitePresentation)
    LocallyOfFinitePresentation.isEtaleLocalOnSourceAndTarget
    (holdsOnEveryEtaleChart_isStableUnderBaseChange B S hS (@LocallyOfFinitePresentation)
      LocallyOfFinitePresentation.isEtaleLocalOnSourceAndTarget) ?_
  rw [rel_target]
  exact (holdsOnEveryEtaleChart_yoneda_map_iff B S hS
    LocallyOfFinitePresentation.isEtaleLocalOnSourceAndTarget t).2 h.lfp_t

/-- The square of the projection lifts locally. -/
theorem locallyLifts_square (t s : R ⟶ X) {D : BigFppfOver B S hS} {p q : D ⟶ X}
    (hD : IsLimit (BinaryFan.mk p q)) :
    LocallyLifts (prod.lift (yoneda.map p ≫ quotientMap t s) (yoneda.map q ≫ quotientMap t s)) := by
  intro T ξ
  obtain ⟨W₁, hW₁, h₁⟩ := locallyLifts_quotientMap t s T (ξ ≫ prod.fst)
  obtain ⟨W₂, hW₂, h₂⟩ := locallyLifts_quotientMap t s T (ξ ≫ prod.snd)
  refine ⟨W₁ ⊓ W₂, GrothendieckTopology.intersection_covering _ hW₁ hW₂, fun V f hf ↦ ?_⟩
  obtain ⟨a, ha⟩ := h₁ hf.1
  obtain ⟨b, hb⟩ := h₂ hf.2
  obtain ⟨l, hl₁, hl₂⟩ := BinaryFan.IsLimit.lift' hD (yoneda.preimage a) (yoneda.preimage b)
  refine ⟨yoneda.map l, prod.hom_ext ?_ ?_⟩
  · replace hl₁ := congrArg yoneda.map hl₁
    simp only [BinaryFan.mk_fst, Functor.map_comp, yoneda.map_preimage] at hl₁
    simp only [Category.assoc, prod.lift_fst]
    rw [reassoc_of% hl₁, ha]
  · replace hl₂ := congrArg yoneda.map hl₂
    simp only [BinaryFan.mk_snd, Functor.map_comp, yoneda.map_preimage] at hl₂
    simp only [Category.assoc, prod.lift_snd]
    rw [reassoc_of% hl₂, hb]

/-- The diagonal of the quotient pulls back to the relation. -/
theorem isPullback_diag (h : IsFlatRelation t s) {D : BigFppfOver B S hS} {p q : D ⟶ X}
    (hD : IsLimit (BinaryFan.mk p q)) {d : R ⟶ D} (hd₁ : d ≫ p = t) (hd₂ : d ≫ q = s) :
    IsPullback (yoneda.map t ≫ quotientMap t s) (yoneda.map d) (diag (quotientSpace t s))
      (prod.lift (yoneda.map p ≫ quotientMap t s) (yoneda.map q ≫ quotientMap t s)) := by
  have hq := (isPullback_quotientMap h).flip
  have hdp : yoneda.map d ≫ yoneda.map p = yoneda.map t := by rw [← Functor.map_comp, hd₁]
  have hdq : yoneda.map d ≫ yoneda.map q = yoneda.map s := by rw [← Functor.map_comp, hd₂]
  have hD' := mapIsLimitOfPreservesOfIsLimit yoneda p q hD
  refine ⟨⟨prod.hom_ext ?_ ?_⟩, ⟨PullbackCone.IsLimit.mk _ (fun c ↦ hq.lift
    (c.snd ≫ yoneda.map p) (c.snd ≫ yoneda.map q) ?_) (fun c ↦ ?_) (fun c ↦ ?_)
    fun c m hm₁ hm₂ ↦ ?_⟩⟩
  · simp [reassoc_of% hdp]
  · simp [reassoc_of% hdq, hq.w]
  · have h₁ := c.condition =≫ prod.fst
    have h₂ := c.condition =≫ prod.snd
    simp only [Category.assoc, prod.lift_fst, prod.lift_snd, Category.comp_id] at h₁ h₂
    rw [Category.assoc, Category.assoc, ← h₁, ← h₂]
  · have h₁ := c.condition =≫ prod.fst
    simp only [Category.assoc, prod.lift_fst, Category.comp_id] at h₁
    rw [hq.lift_fst_assoc, Category.assoc, h₁]
  · refine BinaryFan.IsLimit.hom_ext hD' ?_ ?_
    · simp [hdp]
    · simp [hdq]
  · refine hq.hom_ext ?_ ?_
    · rw [hq.lift_fst, ← hm₂, Category.assoc, hdp]
    · rw [hq.lift_snd, ← hm₂, Category.assoc, hdq]

/-- The diagonal of the quotient has every property, local on the target for the fppf topology,
that the morphism `(t, s)` from `R` to `X ×_S X` has. -/
theorem prop_diag_quotientSpace (h : IsFlatRelation t s) (P : MorphismProperty Scheme.{u})
    [P.IsStableUnderBaseChange] [P.IsLocalAtTarget Scheme.fppfPrecoverage]
    {D : BigFppfOver B S hS} {p q : D ⟶ X} (hD : IsLimit (BinaryFan.mk p q)) {d : R ⟶ D}
    (hd₁ : d ≫ p = t) (hd₂ : d ≫ q = s) (hd : P ((BigFppfOver.toScheme B S hS).map d)) :
    Rep hS P (diag (quotientSpace t s)) :=
  prop_of_locallyLift (isAlgebraicSpace_quotientSpace h).diagonal_representable
    (locallyLifts_square t s hD) (isPullback_diag h hD hd₁ hd₂)
    ((BigFppfOver.presheaf_inverseImage_yoneda_map_iff B S hS P d).2 hd)

end Buffalo.FlatQuotient
