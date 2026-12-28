/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.AlgebraicGeometry.FlatQuotientSpace
public import StacksFrontier.AlgebraicGeometry.Spaces.ChowLemma.CoverDenseOpen
public import StacksFrontier.AlgebraicGeometry.Spaces.DenseSchematicLocusEquivalence
public import StacksFrontier.AlgebraicGeometry.Spaces.FlatOpenOnPoints
public import StacksFrontier.AlgebraicGeometry.Spaces.PointsBaseChange
public import StacksFrontier.AlgebraicGeometry.Spaces.ZariskiLocallyQuasiSeparated
public import StacksFrontier.AlgebraicGeometry.Spaces.ZariskiLocallyQuasiSeparatedSchematicLocus
public import StacksFrontier.AlgebraicGeometry.Topologies.Fppf.ContainingSet

/-!
# The quotient by a flat equivalence relation exists on a dense open set

Let `t s : R ⟶ X` be an equivalence relation in schemes over a scheme `S`, with `t` and `s` flat
and locally of finite presentation, and `R ⟶ X ×_S X` quasi-compact. The quotient `X/R` is a
quasi-separated algebraic space, so it has a dense open subspace which is a scheme (Stacks 06NH).
Its inverse image in `X` is a dense open set, stable under `R`, whose quotient by the induced
relation is a scheme.

The scheme `Y` is the quotient of `U` by the induced relation in the sense of sheaves: the map
`q : U ⟶ Y` is flat, locally of finite presentation and surjective, and the induced relation is
`U ×_Y U`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space Opposite

universe u

namespace Buffalo.FlatQuotient

/-- The square of a scheme of the site is in the site, and is the fibre square of schemes. -/
theorem exists_square {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    (X : BigFppfOver B S hS) : ∃ (D : BigFppfOver B S hS) (p q : D ⟶ X),
      Nonempty (IsLimit (BinaryFan.mk p q)) ∧
      IsPullback ((BigFppfOver.toScheme B S hS).map p) ((BigFppfOver.toScheme B S hS).map q)
        (B.inclusion.map X.hom) (B.inclusion.map X.hom) := by
  let D : BigFppfOver B S hS := Over.mk (pullback.fst X.hom X.hom ≫ X.hom)
  let p : D ⟶ X := Over.homMk (pullback.fst X.hom X.hom)
  let q : D ⟶ X := Over.homMk (pullback.snd X.hom X.hom)
    (show pullback.snd X.hom X.hom ≫ X.hom = pullback.fst X.hom X.hom ≫ X.hom from
      pullback.condition.symm)
  refine ⟨D, p, q, ⟨BinaryFan.isLimitMk (fun c ↦ Over.homMk
    (pullback.lift c.fst.left c.snd.left (by rw [Over.w, Over.w])) ?_) (fun c ↦ ?_) (fun c ↦ ?_)
    fun c m h₁ h₂ ↦ ?_⟩, (IsPullback.of_hasPullback X.hom X.hom).map B.inclusion⟩
  · simp [D]
  · ext; simp [p]
  · ext; simp [q]
  · refine Over.OverMorphism.ext (pullback.hom_ext ?_ ?_)
    · simpa [p] using congrArg CommaMorphism.left h₁
    · simpa [q] using congrArg CommaMorphism.left h₂

/-- The part of an equivalence relation of schemes over an open subscheme `P` whose quotient is
`Y`, read on the image of `P`. -/
theorem of_openImmersion {X R P Y E : Scheme.{u}} {t s : R ⟶ X} {m : P ⟶ X} {p : P ⟶ Y}
    {a : E ⟶ R} {b b' : E ⟶ P} [IsOpenImmersion m] (hs : IsPullback a b s m)
    (ht : IsPullback a b' t m) (hp : IsPullback b' b p p) :
    ∃ hU : s ⁻¹ᵁ m.opensRange = t ⁻¹ᵁ m.opensRange,
      IsPullback (t.resLE m.opensRange (t ⁻¹ᵁ m.opensRange) le_rfl)
        (s.resLE m.opensRange (t ⁻¹ᵁ m.opensRange) hU.ge)
        (m.isoOpensRange.inv ≫ p) (m.isoOpensRange.inv ≫ p) := by
  have ha : IsOpenImmersion a := MorphismProperty.of_isPullback hs.flip inferInstance
  have hrs : a.opensRange = s ⁻¹ᵁ m.opensRange := by
    ext1
    simpa using Scheme.image_preimage_eq_of_isPullback hs.flip Set.univ
  have hrt : a.opensRange = t ⁻¹ᵁ m.opensRange := by
    ext1
    simpa using Scheme.image_preimage_eq_of_isPullback ht.flip Set.univ
  refine ⟨hrs.symm.trans hrt, ?_⟩
  let e : E ≅ (t ⁻¹ᵁ m.opensRange).toScheme := a.isoOpensRange ≪≫ R.isoOfEq hrt
  have he : e.hom ≫ (t ⁻¹ᵁ m.opensRange).ι = a := by simp [e]
  refine IsPullback.of_iso hp e m.isoOpensRange m.isoOpensRange (Iso.refl _) ?_ ?_ ?_ ?_
  · rw [← cancel_mono m.opensRange.ι]
    simp [reassoc_of% he, ht.w]
  · rw [← cancel_mono m.opensRange.ι]
    simp [reassoc_of% he, hs.w]
  · simp
  · simp

section Site

attribute [local instance] pointTopology

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  [HasSheafify (BigFppfOver.topology B S hS) (Type u)] {R X : BigFppfOver B S hS} {t s : R ⟶ X}

/-- The part of `X` over an open subspace of the quotient which is a scheme `Y`. -/
theorem exists_chart (h : IsFlatRelation t s) {Y : BigFppfOver B S hS}
    (i : yoneda.obj Y ⟶ quotientSpace t s) (hi : Rep hS @IsOpenImmersion i) :
    ∃ (P : BigFppfOver B S hS) (m : P ⟶ X) (p : P ⟶ Y),
      IsPullback (yoneda.map m) (yoneda.map p) (quotientMap t s) i ∧
      IsOpenImmersion ((BigFppfOver.toScheme B S hS).map m) ∧
      ∀ (P' : MorphismProperty Scheme.{u}) [P'.IsStableUnderBaseChange]
        [P'.IsLocalAtTarget Scheme.fppfPrecoverage], P' ((BigFppfOver.toScheme B S hS).map t) →
          P' ((BigFppfOver.toScheme B S hS).map p) := by
  let hr := relativelyRepresentable_quotientMap h
  have hsq := hr.isPullback i
  refine ⟨hr.pullback i, yoneda.preimage (hr.fst i), hr.snd i, ?_, ?_, fun P' _ _ ht ↦ ?_⟩
  · rwa [yoneda.map_preimage]
  · refine hi.property (quotientMap t s) (yoneda.map (hr.snd i)) _ ?_
    rw [yoneda.map_preimage]
    exact hsq.flip
  · exact (prop_quotientMap h P' ht).property _ _ _ hsq

/-- The relation induced on that part is its fibre square over `Y`. -/
theorem exists_restrict (h : IsFlatRelation t s) {Y P : BigFppfOver B S hS}
    {i : yoneda.obj Y ⟶ quotientSpace t s} [Mono i] {m : P ⟶ X} {p : P ⟶ Y}
    (hm : IsPullback (yoneda.map m) (yoneda.map p) (quotientMap t s) i) :
    ∃ (E : BigFppfOver B S hS) (a : E ⟶ R) (b b' : E ⟶ P),
      IsPullback a b s m ∧ IsPullback a b' t m ∧ IsPullback b' b p p := by
  have hq := (isPullback_quotientMap h).flip
  have hpp := IsPullback.of_hasPullback p p
  have hw : pullback.fst p p ≫ p = pullback.snd p p ≫ p := pullback.condition
  have hwm : (yoneda.map (pullback.fst p p) ≫ yoneda.map m) ≫ quotientMap t s =
      (yoneda.map (pullback.snd p p) ≫ yoneda.map m) ≫ quotientMap t s := by
    simp only [Category.assoc, hm.w, ← Functor.map_comp_assoc, hw]
  let a : pullback p p ⟶ R := yoneda.preimage (hq.lift _ _ hwm)
  have ha₁ : a ≫ t = pullback.fst p p ≫ m := yoneda.map_injective (by simp [a])
  have ha₂ : a ≫ s = pullback.snd p p ≫ m := yoneda.map_injective (by simp [a])
  have key : ∀ {W : BigFppfOver B S hS} (r : W ⟶ R) (x : W ⟶ P),
      r ≫ s = x ≫ m → ∃ y : W ⟶ P, r ≫ t = y ≫ m ∧ y ≫ p = x ≫ p := by
    intro W r x hx
    have hx' := congrArg yoneda.map hx
    simp only [Functor.map_comp] at hx'
    have h₁ : yoneda.map (r ≫ t) ≫ quotientMap t s = yoneda.map (x ≫ p) ≫ i := by
      simp only [Functor.map_comp, Category.assoc]
      rw [hq.w, ← Category.assoc, hx', Category.assoc, hm.w]
    refine ⟨yoneda.preimage (hm.lift _ _ h₁), yoneda.map_injective ?_, yoneda.map_injective ?_⟩
    · exact (((yoneda.map_comp _ _).trans (congrArg (· ≫ yoneda.map m)
        (yoneda.map_preimage _))).trans (hm.lift_fst _ _ h₁)).symm
    · rw [Functor.map_comp, yoneda.map_preimage, hm.lift_snd]
  have key' : ∀ {W : BigFppfOver B S hS} (r : W ⟶ R) (x : W ⟶ P),
      r ≫ t = x ≫ m → ∃ y : W ⟶ P, r ≫ s = y ≫ m ∧ y ≫ p = x ≫ p := by
    intro W r x hx
    have hx' := congrArg yoneda.map hx
    simp only [Functor.map_comp] at hx'
    have h₁ : yoneda.map (r ≫ s) ≫ quotientMap t s = yoneda.map (x ≫ p) ≫ i := by
      simp only [Functor.map_comp, Category.assoc]
      rw [← hq.w, ← Category.assoc, hx', Category.assoc, hm.w]
    refine ⟨yoneda.preimage (hm.lift _ _ h₁), yoneda.map_injective ?_, yoneda.map_injective ?_⟩
    · exact (((yoneda.map_comp _ _).trans (congrArg (· ≫ yoneda.map m)
        (yoneda.map_preimage _))).trans (hm.lift_fst _ _ h₁)).symm
    · rw [Functor.map_comp, yoneda.map_preimage, hm.lift_snd]
  have hmm : Mono m := by
    refine yoneda.mono_of_mono_map ?_
    have : Mono (yoneda.map m) := MorphismProperty.of_isPullback (P := .monomorphisms _)
      hm.flip (MorphismProperty.monomorphisms.infer_property i)
    exact this
  have hRm : ∀ {W : BigFppfOver B S hS} (r r' : W ⟶ R), r ≫ t = r' ≫ t → r ≫ s = r' ≫ s →
      r = r' := by
    intro W r r' h₁ h₂
    refine yoneda.map_injective (hq.hom_ext ?_ ?_)
    · rw [← Functor.map_comp, h₁, Functor.map_comp]
    · rw [← Functor.map_comp, h₂, Functor.map_comp]
  refine ⟨pullback p p, a, pullback.snd p p, pullback.fst p p, ?_, ?_, hpp⟩
  · refine ⟨⟨ha₂⟩, ⟨PullbackCone.IsLimit.mk _ (fun c ↦ pullback.lift
      (key c.fst c.snd c.condition).choose c.snd (key c.fst c.snd c.condition).choose_spec.2)
      (fun c ↦ hRm _ _ ?_ ?_) (fun c ↦ by simp) fun c l _ h₂ ↦ pullback.hom_ext ?_ (by simpa)⟩⟩
    · rw [Category.assoc, ha₁, pullback.lift_fst_assoc]
      exact (key c.fst c.snd c.condition).choose_spec.1.symm
    · rw [Category.assoc, ha₂, pullback.lift_snd_assoc, c.condition]
    · rename_i h₁
      rw [pullback.lift_fst, ← cancel_mono m, Category.assoc, ← ha₁, reassoc_of% h₁]
      exact (key c.fst c.snd c.condition).choose_spec.1
  · refine ⟨⟨ha₁⟩, ⟨PullbackCone.IsLimit.mk _ (fun c ↦ pullback.lift
      c.snd (key' c.fst c.snd c.condition).choose (key' c.fst c.snd c.condition).choose_spec.2.symm)
      (fun c ↦ hRm _ _ ?_ ?_) (fun c ↦ by simp) fun c l _ h₂ ↦ pullback.hom_ext (by simpa) ?_⟩⟩
    · rw [Category.assoc, ha₁, pullback.lift_fst_assoc, c.condition]
    · rw [Category.assoc, ha₂, pullback.lift_snd_assoc]
      exact (key' c.fst c.snd c.condition).choose_spec.1.symm
    · rename_i h₁
      rw [pullback.lift_snd, ← cancel_mono m, Category.assoc, ← ha₂, reassoc_of% h₁]
      exact (key' c.fst c.snd c.condition).choose_spec.1

/-- The inverse image in `X` of a dense subspace of the quotient is dense. -/
theorem denseRange_chart (h : IsFlatRelation t s) {Y P : BigFppfOver B S hS}
    {i : yoneda.obj Y ⟶ quotientSpace t s} {m : P ⟶ X} {p : P ⟶ Y}
    (hm : IsPullback (yoneda.map m) (yoneda.map p) (quotientMap t s) i)
    (hi : DenseRange (pointsMap B S hS (yoneda.obj Y) i)) :
    DenseRange ((BigFppfOver.toScheme B S hS).map m) := by
  refine (denseRange_pointsMap_yoneda_map_iff B S hS m).1 ?_
  have ho := isOpenMap_pointsMap_of_isFlat_of_isLocallyOfFinitePresentation B S hS
    (isAlgebraicSpace_yoneda B S hS X) (isAlgebraicSpace_quotientSpace h) (quotientMap t s)
    (isFlat_quotientMap h) (isLocallyOfFinitePresentation_quotientMap h)
  refine (Dense.preimage hi ho).mono ?_
  rintro x ⟨y, hy⟩
  obtain ⟨w, hw, -⟩ := exists_points_of_isPullback B S hS hm x y hy.symm
  exact ⟨w, hw⟩

/-- **The quotient is quasi-separated** when `R ⟶ X ×_S X` is quasi-compact. -/
theorem isQuasiSeparatedOver_quotientSpace (h : IsFlatRelation t s) {D : BigFppfOver B S hS}
    {p q : D ⟶ X} (hD : IsLimit (BinaryFan.mk p q)) {d : R ⟶ D} (hd₁ : d ≫ p = t)
    (hd₂ : d ≫ q = s) (hd : QuasiCompact ((BigFppfOver.toScheme B S hS).map d)) :
    IsQuasiSeparatedOver B S hS (quotientSpace t s) :=
  prop_diag_quotientSpace h @QuasiCompact hD hd₁ hd₂ hd

/-- **A dense open subscheme of the quotient.** When `R ⟶ X ×_S X` is quasi-compact, there is a
scheme `Y` over `S` which is a dense open subspace of `X/R`. -/
theorem exists_dense_scheme (h : IsFlatRelation t s) (hZ : B.Contains (⊤_ Scheme.{u}))
    (hqs : IsQuasiSeparatedOver B S hS (quotientSpace t s)) :
    ∃ (Y : BigFppfOver B S hS) (i : yoneda.obj Y ⟶ quotientSpace t s), Mono i ∧
      Rep hS @IsOpenImmersion i ∧ DenseRange (pointsMap B S hS (yoneda.obj Y) i) := by
  have hF := isAlgebraicSpace_quotientSpace h
  obtain ⟨hopen, hrep⟩ := isOpenSubspace_and_isRepresentable_schematicLocus_of_isAlgebraicSpace
    B S hS hF
  have hd := denseRange_schematicLocus_of_isZariskiLocallyQuasiSeparatedOver B S hS
    hZ _ hF (isZariskiLocallyQuasiSeparatedOver_of_isQuasiSeparatedOver B S hS
      hF hqs)
  let G := schematicLocus B S hS (quotientSpace t s)
  let e : yoneda.obj G.toFunctor.reprX ≅ G.toFunctor := G.toFunctor.reprW
  refine ⟨_, e.hom ≫ G.ι, inferInstance, MorphismProperty.RespectsIso.precomp _ e.hom _ hopen.2, ?_⟩
  refine hd.mono ?_
  rintro _ ⟨x, rfl⟩
  refine ⟨pointsMap B S hS _ e.inv x, ?_⟩
  rw [← pointsMap_comp_apply, Iso.inv_hom_id_assoc]

end Site

/-- **The quotient by a flat equivalence relation exists on a dense open set.** Let
`t s : R ⟶ X` be an equivalence relation in schemes over a scheme `S`, `t` and `s` being flat and
locally of finite presentation, and let `R ⟶ X ×_S X` be quasi-compact. There is a dense open set
`U` of `X`, stable under `R` (its inverse images by `s` and `t` are equal), and a scheme `Y` over
`S` with a morphism `q : U ⟶ Y` over `S` which is flat, locally of finite presentation and
surjective, such that the relation induced on `U` is `U ×_Y U`. So `Y` is the quotient of `U` by
the induced relation, in the sense of sheaves for the fppf topology. -/
theorem exists_dense_open_quotient {S : Scheme.{u}} {R X : Over S} (t s : R ⟶ X)
    [hrel : IsEquivalenceRelation t s] [ht : Flat t.left] [hs : Flat s.left]
    [ht' : LocallyOfFinitePresentation t.left] [hs' : LocallyOfFinitePresentation s.left]
    (hqc : QuasiCompact (pullback.lift t.left s.left ((Over.w t).trans (Over.w s).symm))) :
    ∃ (U : X.left.Opens) (hU : s.left ⁻¹ᵁ U = t.left ⁻¹ᵁ U) (Y : Over S)
      (q : U.toScheme ⟶ Y.left), Dense (U : Set X.left) ∧ q ≫ Y.hom = U.ι ≫ X.hom ∧
      Flat q ∧ LocallyOfFinitePresentation q ∧ Surjective q ∧
      IsPullback (t.left.resLE U (t.left ⁻¹ᵁ U) le_rfl) (s.left.resLE U (t.left ⁻¹ᵁ U) hU.ge)
        q q := by
  obtain ⟨B, hB⟩ := BigFppfSite.exists_containing {⊤_ Scheme.{u}, S, X.left, R.left}
  have hS : B.Contains S := hB _ (by simp)
  have : HasSheafify (BigFppfOver.topology B S hS) (Type u) := hasSheafify_bigFppfOver B S hS
  let X' : BigFppfOver B S hS := siteObject B S hS (hB X.left (by simp)) X.hom
  let R' : BigFppfOver B S hS := siteObject B S hS (hB R.left (by simp)) R.hom
  let t' : R' ⟶ X' := Over.homMk (ObjectProperty.homMk t.left)
    (ObjectProperty.hom_ext _ (Over.w t))
  let s' : R' ⟶ X' := Over.homMk (ObjectProperty.homMk s.left)
    (ObjectProperty.hom_ext _ (Over.w s))
  have h : IsFlatRelation t' s' := ⟨isEquivalenceRelation_left t s hrel, ht, hs, ht', hs'⟩
  obtain ⟨D, p₁, p₂, ⟨hD⟩, hsq⟩ := exists_square X'
  replace hsq : IsPullback ((BigFppfOver.toScheme B S hS).map p₁)
    ((BigFppfOver.toScheme B S hS).map p₂) X.hom X.hom := hsq
  obtain ⟨d, hd₁, hd₂⟩ := BinaryFan.IsLimit.lift' hD t' s'
  have hqs : IsQuasiSeparatedOver B S hS (quotientSpace t' s') := by
    refine isQuasiSeparatedOver_quotientSpace h hD hd₁ hd₂ ?_
    have hd : (BigFppfOver.toScheme B S hS).map d ≫ hsq.isoPullback.hom =
        pullback.lift t.left s.left ((Over.w t).trans (Over.w s).symm) := by
      refine pullback.hom_ext ?_ ?_
      · rw [Category.assoc, hsq.isoPullback_hom_fst, pullback.lift_fst, ← Functor.map_comp]
        exact congrArg _ hd₁
      · rw [Category.assoc, hsq.isoPullback_hom_snd, pullback.lift_snd, ← Functor.map_comp]
        exact congrArg _ hd₂
    rw [← hd] at hqc
    have : MorphismProperty.RespectsIso (@QuasiCompact : MorphismProperty Scheme.{u}) :=
      MorphismProperty.IsStableUnderBaseChange.respectsIso
    exact (MorphismProperty.cancel_right_of_respectsIso
      (@QuasiCompact : MorphismProperty Scheme.{u}) _ _).1 hqc
  obtain ⟨Y, i, hmono, hi, hdense⟩ := exists_dense_scheme h (hB _ (by simp)) hqs
  obtain ⟨P, m, p, hm, hmo, hp⟩ := exists_chart h i hi
  obtain ⟨E, a, b, b', h₁, h₂, h₃⟩ := exists_restrict h hm
  let T := BigFppfOver.toScheme B S hS
  obtain ⟨hU, hpb⟩ := of_openImmersion (h₁.map T) (h₂.map T) (h₃.map T)
  have : MorphismProperty.IsLocalAtTarget (@Flat : MorphismProperty Scheme.{u})
      Scheme.fppfPrecoverage := Stacks.Descent.isLocalAtTarget_fppfPrecoverage _
  have : MorphismProperty.IsLocalAtTarget (@LocallyOfFinitePresentation :
      MorphismProperty Scheme.{u}) Scheme.fppfPrecoverage :=
    Stacks.Descent.isLocalAtTarget_fppfPrecoverage _
  have : Flat (T.map p) := hp @Flat ht
  have : LocallyOfFinitePresentation (T.map p) := hp @LocallyOfFinitePresentation ht'
  have : Surjective t.left := by
    obtain ⟨⟨e⟩⟩ := hrel
    have he : e.r.left ≫ t.left = 𝟙 _ := congrArg CommaMorphism.left e.reflexivity₁
    exact ⟨fun x ↦ ⟨e.r.left x, by rw [← Scheme.Hom.comp_apply, he]; rfl⟩⟩
  have : Surjective (T.map p) := hp @Surjective this
  refine ⟨(T.map m).opensRange, hU, Over.mk (B.inclusion.map Y.hom),
    (T.map m).isoOpensRange.inv ≫ T.map p, ?_, ?_, inferInstance, inferInstance, inferInstance, hpb⟩
  · exact denseRange_chart h hm hdense
  · have hpw : T.map p ≫ B.inclusion.map Y.hom = B.inclusion.map P.hom := by
      rw [← Over.w p]; exact (B.inclusion.map_comp _ _).symm
    have hmw : T.map m ≫ B.inclusion.map X'.hom = B.inclusion.map P.hom := by
      rw [← Over.w m]; exact (B.inclusion.map_comp _ _).symm
    change (_ ≫ T.map p) ≫ B.inclusion.map Y.hom = _
    rw [Category.assoc, hpw, ← hmw, Scheme.Hom.isoOpensRange_inv_comp_assoc]
    rfl

end Buffalo.FlatQuotient
