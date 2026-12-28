/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.AlgebraicGeometry.FlatQuotientPoints
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import StacksFrontier.AlgebraicGeometry.ChowNoetherian.DenseAffineCover
public import StacksFrontier.AlgebraicGeometry.Spaces.OverFields.DecentFiniteTypeScheme
public import StacksFrontier.AlgebraicGeometry.Spaces.FieldExtensionDescent.StructureMorphismBaseChange

/-!
# The quotient of an algebraic group by an invariant relation is a scheme

Let `G` be a group scheme of finite type over a field `k`, and let `R` be a flat equivalence
relation on `G`, stable under left translations, with `R ⟶ G × G` quasi-compact. The quotient `G/R`
of fppf sheaves is an algebraic space with a dense open subspace which is an affine scheme `V`.
Over an algebraic closure `K` of `k`, finitely many points of `G/R` have a common translate in `V`,
so that they are in an affine open subscheme of `(G/R)_K`. This is the criterion of the Stacks
Project (tag 0B88) for a decent algebraic space over `k` to be a scheme.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space Opposite

universe u

namespace Buffalo.FlatQuotient

section Dense

variable {k : Type u} [Field k] {B : BigFppfSite.{u}} {hS : B.Contains (Spec (.of k))}
  [HasSheafify (BigFppfOver.topology B _ hS) (Type u)] {R X : BigFppfOver B (Spec (.of k)) hS}
  {t s : R ⟶ X}

attribute [local instance] pointTopology

omit [HasSheafify (BigFppfOver.topology B _ hS) (Type u)] in
/-- A non-empty scheme `Y` of finite type over a field, here the target of a flat surjective
morphism from a noetherian scheme, has a dense affine open subscheme in the site. -/
theorem exists_dense_affine {Y : BigFppfOver B (Spec (.of k)) hS}
    [LocallyOfFiniteType (B.inclusion.map Y.hom)]
    [CompactSpace ((BigFppfOver.toScheme B _ hS).obj Y)]
    [Nonempty ((BigFppfOver.toScheme B _ hS).obj Y)] :
    ∃ (V : BigFppfOver B (Spec (.of k)) hS) (v : V ⟶ Y),
      IsAffine ((BigFppfOver.toScheme B _ hS).obj V) ∧
      IsOpenImmersion ((BigFppfOver.toScheme B _ hS).map v) ∧
      DenseRange ((BigFppfOver.toScheme B _ hS).map v) := by
  let T₀ := BigFppfOver.toScheme B _ hS
  have : IsLocallyNoetherian (T₀.obj Y) :=
    have : IsLocallyNoetherian (B.inclusion.obj (B.obj hS)) :=
      isLocallyNoetherian_Spec.mpr inferInstance
    LocallyOfFiniteType.isLocallyNoetherian (B.inclusion.map Y.hom)
  have : IsNoetherian (T₀.obj Y) := {}
  obtain ⟨F, U, haff, hcov, hle, hd⟩ := exists_finite_dense_affine_open_cover (X := T₀.obj Y)
  obtain ⟨V, hV, -⟩ := hcov (Classical.arbitrary _)
  let V' : BigFppfOver B (Spec (.of k)) hS := siteObject B _ hS
    (Scheme.size_lt_of_isOpenImmersion V.ι Y.left.property) (V.ι ≫ B.inclusion.map Y.hom)
  refine ⟨V', Over.homMk (ObjectProperty.homMk V.ι) (ObjectProperty.hom_ext _ rfl), haff V hV,
    inferInstanceAs (IsOpenImmersion V.ι), ?_⟩
  change Dense (Set.range V.ι)
  rw [Scheme.Opens.range_ι]
  exact hd.mono (hle V hV)

/-- **A dense affine open subscheme of the quotient** of a non-empty scheme of finite type over a
field, and its inverse image `P`. -/
theorem exists_dense_affine_chart (h : IsFlatRelation t s)
    (hsurj : Surjective ((BigFppfOver.toScheme B _ hS).map t))
    (hZ : B.Contains (⊤_ Scheme.{u})) (hqs : IsQuasiSeparatedOver B _ hS (quotientSpace t s))
    (hX : LocallyOfFiniteType (B.inclusion.map X.hom))
    (hXc : CompactSpace ((BigFppfOver.toScheme B _ hS).obj X))
    (hXn : Nonempty ((BigFppfOver.toScheme B _ hS).obj X)) :
    ∃ (V P : BigFppfOver B _ hS) (i : yoneda.obj V ⟶ quotientSpace t s) (m : P ⟶ X) (p : P ⟶ V),
      IsAffine ((BigFppfOver.toScheme B _ hS).obj V) ∧ Rep hS @IsOpenImmersion i ∧
      IsPullback (yoneda.map m) (yoneda.map p) (quotientMap t s) i ∧
      IsOpenImmersion ((BigFppfOver.toScheme B _ hS).map m) ∧
      DenseRange ((BigFppfOver.toScheme B _ hS).map m) := by
  let T₀ := BigFppfOver.toScheme B _ hS
  obtain ⟨Y, i, hmono, hi, hdense⟩ := exists_dense_scheme h hZ hqs
  obtain ⟨P, m, p, hm, hmo, hp⟩ := exists_chart h i hi
  have hmd := denseRange_chart h hm hdense
  have : IsLocallyNoetherian (T₀.obj X) :=
    have : IsLocallyNoetherian (B.inclusion.obj (B.obj hS)) :=
      isLocallyNoetherian_Spec.mpr inferInstance
    LocallyOfFiniteType.isLocallyNoetherian (B.inclusion.map X.hom)
  have : IsNoetherian (T₀.obj X) := {}
  have : TopologicalSpace.NoetherianSpace (T₀.obj P) :=
    (T₀.map m).isOpenEmbedding.isInducing.noetherianSpace
  have : MorphismProperty.IsLocalAtTarget (@Flat : MorphismProperty Scheme.{u})
      Scheme.fppfPrecoverage := Stacks.Descent.isLocalAtTarget_fppfPrecoverage _
  have : MorphismProperty.IsLocalAtTarget (@LocallyOfFinitePresentation :
      MorphismProperty Scheme.{u}) Scheme.fppfPrecoverage :=
    Stacks.Descent.isLocalAtTarget_fppfPrecoverage _
  have : Flat (T₀.map p) := hp @Flat h.flat_t
  have : LocallyOfFinitePresentation (T₀.map p) := hp @LocallyOfFinitePresentation h.lfp_t
  have hps : Surjective (T₀.map p) := hp @Surjective hsurj
  have : CompactSpace (T₀.obj Y) := hps.surj.compactSpace (T₀.map p).continuous
  have hPn : Nonempty (T₀.obj P) := hmd.nonempty
  have : Nonempty (T₀.obj Y) := hPn.map (T₀.map p)
  have hw {A A' : BigFppfOver B _ hS} (u : A ⟶ A') :
      T₀.map u ≫ B.inclusion.map A'.hom = B.inclusion.map A.hom := by
    rw [← Over.w u]; exact (B.inclusion.map_comp _ _).symm
  have : LocallyOfFiniteType (B.inclusion.map Y.hom) := by
    have : LocallyOfFiniteType (T₀.map p ≫ B.inclusion.map Y.hom) := by
      rw [hw, ← hw m]; infer_instance
    exact locallyOfFiniteType_of_comp_of_fppf (T₀.map p) _
  obtain ⟨V, v, hV, hv, hvd⟩ := exists_dense_affine (Y := Y)
  have hv' : Rep hS @IsOpenImmersion (yoneda.map v) :=
    (BigFppfOver.presheaf_inverseImage_yoneda_map_iff B _ hS _ v).2 hv
  have hi' : Rep hS @IsOpenImmersion (yoneda.map v ≫ i) :=
    MorphismProperty.comp_mem _ _ _ hv' hi
  have hd' : DenseRange (pointsMap B _ hS (yoneda.obj V) (yoneda.map v ≫ i)) := by
    have h1 := (denseRange_pointsMap_yoneda_map_iff B _ hS v).2 hvd
    have h2 := hdense.comp h1 (continuous_pointsMap B _ hS _)
    refine h2.mono ?_
    rintro _ ⟨x, rfl⟩
    exact ⟨x, by rw [Function.comp_apply, ← pointsMap_comp_apply]⟩
  obtain ⟨P', m', p', hm', hmo', -⟩ := exists_chart h _ hi'
  exact ⟨V, P', _, m', p', hV, hi', hm', hmo', denseRange_chart h hm' hd'⟩

end Dense

/-! ## Extension of the base field -/

theorem exists_app_eq {C : Type*} [Category* C] {F F' : C ⥤ Type u} (e : F ≅ F') (U : C)
    (w : F'.obj U) : ∃ w' : F.obj U, e.hom.app U w' = w :=
  ⟨e.inv.app U w, ConcreteCategory.congr_hom (NatTrans.congr_app e.inv_hom_id U) w⟩

section BaseChange

variable {S S' : Scheme.{u}} {B : BigFppfSite.{u}} {hS : B.Contains S} {hS' : B.Contains S'}
  (g : B.obj hS' ⟶ B.obj hS)

/-- The base change of a scheme, read on the functors of points. -/
noncomputable def pullbackIso (V : BigFppfOver B S hS) :
    yoneda.obj ((Over.pullback g).obj V) ≅ (OverShriek.relocalizeRestrict g).obj (yoneda.obj V) :=
  NatIso.ofComponents (fun U ↦ Equiv.toIso ((Over.mapPullbackAdj g).homEquiv U.unop V).symm)
    fun f ↦ by
      ext x
      exact (Over.mapPullbackAdj g).homEquiv_naturality_left_symm f.unop x

variable {G : BigFppfOver B S hS} [PointGroup G] {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- The base `S'`, as a scheme over `S`. -/
abbrev base : BigFppfOver B S hS := (Over.map g).obj (Over.mk (𝟙 (B.obj hS')))

/-- The structural morphism of a scheme over `S'`, read over `S`. -/
noncomputable abbrev toBase (U : BigFppfOver B S' hS') : (Over.map g).obj U ⟶ base g :=
  (Over.map g).map (Over.mkIdTerminal.from U)

/-- The action of a point `δ` of `G` with values in `S'` on the base change of `F`. -/
noncomputable def translation (a : FunctorToTypes.prod (yoneda.obj G) F ⟶ F) (δ : base g ⟶ G) :
    (OverShriek.relocalizeRestrict g).obj F ⟶ (OverShriek.relocalizeRestrict g).obj F where
  app U := TypeCat.ofHom fun z ↦ act a (toBase g U.unop ≫ δ) z
  naturality U U' f := by
    ext z
    refine Eq.trans ?_ (map_act a ((Over.map g).map f.unop) (toBase g U.unop ≫ δ) z).symm
    have : (Over.map g).map f.unop ≫ toBase g U.unop = toBase g U'.unop := by
      rw [toBase, toBase, ← Functor.map_comp]
      exact congrArg _ (Over.mkIdTerminal.hom_ext _ _)
    rw [reassoc_of% this]
    rfl

/-- Translations are automorphisms. -/
theorem isIso_translation (a : FunctorToTypes.prod (yoneda.obj G) F ⟶ F)
    (hmul : ∀ {T : BigFppfOver B S hS} (g g' : T ⟶ G) (z : F.obj (op T)),
      act a g (act a g' z) = act a (g * g') z)
    (hone : ∀ {T : BigFppfOver B S hS} (z : F.obj (op T)), act a (1 : T ⟶ G) z = z)
    (δ : base g ⟶ G) : IsIso (translation g a δ) := by
  have key (ε ε' : base g ⟶ G) (hε : ε * ε' = 1) :
      translation g a ε' ≫ translation g a ε = 𝟙 _ := by
    ext U z
    refine (hmul (T := (Over.map g).obj U.unop) _ _ z).trans ?_
    rw [← PointGroup.comp_mul, hε, PointGroup.comp_one, hone]
    rfl
  exact ⟨translation g a δ⁻¹, key _ _ (inv_mul_cancel δ), key _ _ (mul_inv_cancel δ)⟩

theorem toBase_self : toBase g (Over.mk (𝟙 (B.obj hS'))) = 𝟙 _ :=
  (congrArg _ (Over.mkIdTerminal.hom_ext _ (𝟙 _))).trans ((Over.map g).map_id _)

omit [PointGroup G] in
theorem translation_apply (a : FunctorToTypes.prod (yoneda.obj G) F ⟶ F) (δ : base g ⟶ G)
    (z : F.obj (op (base g))) :
    (translation g a δ).app (op (Over.mk (𝟙 (B.obj hS')))) z = act a δ z := by
  change act a (toBase g (Over.mk (𝟙 (B.obj hS'))) ≫ δ) z = _
  rw [toBase_self, Category.id_comp]

/-- The image of a point of `V` with values in `S'` by a map `V ⟶ F` followed by an endomorphism
of the base change of `F`. -/
def translatePoint {V : BigFppfOver B S hS} (i : yoneda.obj V ⟶ F)
    (τ : (OverShriek.relocalizeRestrict g).obj F ⟶ (OverShriek.relocalizeRestrict g).obj F)
    (l : base g ⟶ V) : F.obj (op (base g)) :=
  τ.app (op (Over.mk (𝟙 (B.obj hS')))) (i.app (op (base g)) l)

end BaseChange

section Group

variable {k : Type u} [Field k] {B : BigFppfSite.{u}} {hS : B.Contains (Spec (.of k))}
  [HasSheafify (BigFppfOver.topology B _ hS) (Type u)] {R G : BigFppfOver B (Spec (.of k)) hS}
  [PointGroup G] {t s : R ⟶ G}

/-- **The quotient by an invariant relation is a scheme.** Let `G` be a group scheme of finite
type over a field `k` and `R` a flat equivalence relation on `G`, stable under left translations,
the quotient of which is quasi-separated. Then the quotient, an algebraic space, is a scheme. -/
theorem isRepresentable_quotientSpace (h : IsFlatRelation t s) (hinv : IsInvariant t s)
    (hsurj : Surjective ((BigFppfOver.toScheme B _ hS).map t))
    (hZ : B.Contains (⊤_ Scheme.{u})) (hK : B.Contains (Spec (.of (AlgebraicClosure k))))
    (hqs : IsQuasiSeparatedOver B _ hS (quotientSpace t s))
    (hG : LocallyOfFiniteType (B.inclusion.map G.hom))
    (hGc : CompactSpace ((BigFppfOver.toScheme B _ hS).obj G))
    (hGn : Nonempty ((BigFppfOver.toScheme B _ hS).obj G)) :
    (quotientSpace t s).IsRepresentable := by
  classical
  have hQ := isAlgebraicSpace_quotientSpace h
  obtain ⟨V, P, i, m, p, hV, hi, hm, hmo, hmd⟩ :=
    exists_dense_affine_chart h hsurj hZ hqs hG hGc hGn
  obtain ⟨a, ha⟩ := exists_action h hinv
  let g : B.obj hK ⟶ B.obj hS :=
    ObjectProperty.homMk (Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k))))
  have hdec : IsDecentSpace B _ hS (quotientSpace t s) :=
    isDecentSpace_of_isZariskiLocallyQuasiSeparatedOver B _ hS hZ _ hQ
      (isZariskiLocallyQuasiSeparatedOver_of_isQuasiSeparatedOver B _ hS hQ hqs)
  let f : quotientSpace t s ⟶ yoneda.obj (Over.mk (𝟙 (B.obj hS))) :=
    { app := fun U ↦ TypeCat.ofHom fun _ ↦ Over.mkIdTerminal.from U.unop
      naturality := fun U U' u ↦ by
        ext z
        exact Over.mkIdTerminal.hom_ext _ _ }
  refine isRepresentable_of_isAlgClosure_finite_rationalPoints_isAffine k (AlgebraicClosure k)
    B hS hK _ hQ hdec f (isLocallyOfFiniteType_quotientSpace h hsurj hG f) ?_
  intro Xbase F
  have e : (BigFppfOver.toScheme B _ hS).obj (base g) ≅ Spec (.of (AlgebraicClosure k)) :=
    Iso.refl _
  choose x hx using fun z : (quotientSpace t s).obj (op (base g)) ↦ exists_lift t s e z
  obtain ⟨γ, hγ⟩ := exists_translate hG m hmd e (F.image x)
  have hiso := isIso_translation g a (action_mul ha) (action_one ha) γ⁻¹
  refine ⟨(Over.pullback g).obj V, (pullbackIso g V).hom ≫
    (OverShriek.relocalizeRestrict g).map i ≫ translation g a γ⁻¹, ?_, ?_, fun z hz ↦ ?_⟩
  · have hsq := (IsPullback.of_hasPullback V.hom g).map B.inclusion
    have : IsAffine (B.inclusion.obj (B.obj hS)) := inferInstanceAs (IsAffine (Spec _))
    have : IsAffine (B.inclusion.obj (B.obj hK)) := inferInstanceAs (IsAffine (Spec _))
    have : IsAffine (B.inclusion.obj V.left) := hV
    exact IsAffine.of_isIso hsq.isoPullback.hom
  · have h1 := presheaf_inverseImage_relocalizeRestrict_map B _ _ hK hS g @IsOpenImmersion
      inferInstance hi
    have : (MorphismProperty.inverseImage (@AlgebraicGeometry.IsOpenImmersion :
        MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B _ hK)).presheaf.RespectsIso :=
      inferInstance
    exact MorphismProperty.RespectsIso.precomp _ _ _
      (MorphismProperty.RespectsIso.postcomp _ _ _ h1)
  · obtain ⟨l, hl⟩ := hγ _ (Finset.mem_image_of_mem x hz)
    have h1 : i.app (op (base g)) (l ≫ p) = act a γ z := by
      have := ConcreteCategory.congr_hom (NatTrans.congr_app hm.w (op (base g))) l
      refine this.symm.trans ?_
      change (quotientMap t s).app _ (l ≫ m) = _
      rw [hl, ← ha, hx]
    obtain ⟨w, hw⟩ := exists_app_eq (pullbackIso g V) (op (Over.mk (𝟙 (B.obj hK))))
      (show base g ⟶ V from l ≫ p)
    refine ⟨w, ?_⟩
    have h2 : translatePoint g i (translation g a γ⁻¹) (l ≫ p) = z := by
      rw [translatePoint, translation_apply, h1, action_mul ha, inv_mul_cancel, action_one ha]
    exact (congrArg (translatePoint g i (translation g a γ⁻¹)) hw).trans h2

end Group

end Buffalo.FlatQuotient
