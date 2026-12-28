/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.AlgebraicGeometry.FlatQuotientAction
public import Buffalo.AlgebraicGeometry.FlatQuotientDense
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import StacksFrontier.AlgebraicGeometry.Morphisms.Open.OverField
public import StacksFrontier.AlgebraicGeometry.Descent.MorphismProperty.LocalFiniteness
public import StacksFrontier.AlgebraicGeometry.Spaces.FiniteType

/-!
# Rational points of a quotient over an algebraically closed field

Let `K` be an algebraically closed field.

* `exists_lift`: a point of the quotient `X/R` with values in `K` comes from a point of `X` with
  values in `K`, for an fppf covering of `Spec K` has a section.
* `exists_translate`: let `G` be a group scheme locally of finite type over a field `k`, and let
  `P` be a dense open subscheme of `G`. For finitely many points `x` of `G` with values in `K`
  there is a point `γ` of `G` with values in `K` such that every `γ x` is in `P`.
* `isLocallyOfFiniteType_quotientSpace`: the quotient of a scheme locally of finite type is
  locally of finite type.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space Opposite

universe u

namespace Buffalo.FlatQuotient

/-- The product of two schemes of the site is in the site, and is the fibre product of
schemes. -/
theorem exists_prod {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    (X Y : BigFppfOver B S hS) : ∃ (D : BigFppfOver B S hS) (p : D ⟶ X) (q : D ⟶ Y),
      Nonempty (IsLimit (BinaryFan.mk p q)) ∧
      IsPullback ((BigFppfOver.toScheme B S hS).map p) ((BigFppfOver.toScheme B S hS).map q)
        (B.inclusion.map X.hom) (B.inclusion.map Y.hom) := by
  let D : BigFppfOver B S hS := Over.mk (pullback.fst X.hom Y.hom ≫ X.hom)
  let p : D ⟶ X := Over.homMk (pullback.fst X.hom Y.hom)
  let q : D ⟶ Y := Over.homMk (pullback.snd X.hom Y.hom)
    (show pullback.snd X.hom Y.hom ≫ Y.hom = pullback.fst X.hom Y.hom ≫ X.hom from
      pullback.condition.symm)
  refine ⟨D, p, q, ⟨BinaryFan.isLimitMk (fun c ↦ Over.homMk
    (pullback.lift c.fst.left c.snd.left (by rw [Over.w, Over.w])) ?_) (fun c ↦ ?_) (fun c ↦ ?_)
    fun c m h₁ h₂ ↦ ?_⟩, (IsPullback.of_hasPullback X.hom Y.hom).map B.inclusion⟩
  · simp [D]
  · ext; simp [p]
  · ext; simp [q]
  · refine Over.OverMorphism.ext (pullback.hom_ext ?_ ?_)
    · simpa [p] using congrArg CommaMorphism.left h₁
    · simpa [q] using congrArg CommaMorphism.left h₂

section AlgClosed

variable {K : Type u} [Field K] [IsAlgClosed K]

/-- A scheme locally of finite type over an algebraically closed field has a rational point in
every finite intersection of dense open sets. -/
theorem exists_section {W : Scheme.{u}} (f : W ⟶ Spec (.of K)) [LocallyOfFiniteType f]
    [Nonempty W] {ι : Type*} (F : Finset ι) (V : ι → Set W) (hV : ∀ i ∈ F, IsOpen (V i))
    (hd : ∀ i ∈ F, Dense (V i)) :
    ∃ σ : Spec (.of K) ⟶ W, σ ≫ f = 𝟙 _ ∧ ∀ i ∈ F, Set.range σ ⊆ V i := by
  classical
  have key : IsOpen (⋂ i ∈ F, V i) ∧ Dense (⋂ i ∈ F, V i) := by
    induction F using Finset.induction_on with
    | empty => simp
    | insert a F ha ih =>
      obtain ⟨h₁, h₂⟩ := ih (fun i hi ↦ hV i (Finset.mem_insert_of_mem hi))
        fun i hi ↦ hd i (Finset.mem_insert_of_mem hi)
      rw [Finset.set_biInter_insert]
      exact ⟨(hV a (Finset.mem_insert_self _ _)).inter h₁,
        (hd a (Finset.mem_insert_self _ _)).inter_of_isOpen_left h₂
          (hV a (Finset.mem_insert_self _ _))⟩
  have : JacobsonSpace W := LocallyOfFiniteType.jacobsonSpace f
  obtain ⟨x, hx, hx'⟩ := nonempty_inter_closedPoints key.2.nonempty key.1.isLocallyClosed
  rw [mem_closedPoints_iff] at hx'
  refine ⟨pointOfClosedPoint f x hx', pointOfClosedPoint_comp f x hx', fun i hi ↦ ?_⟩
  rintro _ ⟨a, rfl⟩
  rw [pointOfClosedPoint_apply]
  exact Set.mem_iInter₂.1 hx i hi

end AlgClosed

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  [HasSheafify (BigFppfOver.topology B S hS) (Type u)] {R X G : BigFppfOver B S hS}
  {K : Type u} [Field K] [IsAlgClosed K]

omit [HasSheafify (BigFppfOver.topology B S hS) (Type u)] in
/-- A covering of the spectrum of an algebraically closed field is trivial. -/
theorem covering_eq_top {T : BigFppfOver B S hS}
    (e : (BigFppfOver.toScheme B S hS).obj T ≅ Spec (.of K)) {W : Sieve T}
    (hW : W ∈ BigFppfOver.topology B S hS T) : W = ⊤ := by
  obtain ⟨E, hE, hle⟩ := exists_fppf_hypercover_refining_sieve hS T W hW
  have hcov : ((E.map (BigFppfOver.forget B S hS)).map B.inclusion).presieve₀ ∈
      Scheme.fppfPrecoverage ((BigFppfOver.toScheme B S hS).obj T) := by
    simpa [AlgebraicGeometry.IsFppfCovering, Scheme.fppfPrecoverage,
      PreZeroHypercover.presieve₀_map]
      using B.isFppfCovering_of_isCovering hE
  let T₀ := BigFppfOver.toScheme B S hS
  obtain ⟨⟨i, y, -⟩, hprop⟩ := (Scheme.presieve₀_mem_precoverage_iff _).1 hcov |>.imp
    (fun h ↦ h (e.inv (IsLocalRing.closedPoint K))) id
  have hi : LocallyOfFiniteType (T₀.map (E.f i)) := by
    have : LocallyOfFinitePresentation (T₀.map (E.f i)) := (hprop i).2
    infer_instance
  have : Nonempty (T₀.obj (E.X i)) := ⟨y⟩
  obtain ⟨σ, hσ, -⟩ := exists_section (T₀.map (E.f i) ≫ e.hom) (∅ : Finset ℕ) (fun _ ↦ ∅)
    (by simp) (by simp)
  have hσ' : (e.hom ≫ σ) ≫ T₀.map (E.f i) = 𝟙 _ := by
    rw [← cancel_mono e.hom, Category.assoc, Category.assoc, hσ]
    simp
  let σ' : T ⟶ E.X i := Over.homMk (ObjectProperty.homMk (e.hom ≫ σ)) (by
    rw [← Over.w (E.f i)]
    refine ObjectProperty.hom_ext _ ?_
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ B.inclusion.map T.hom) hσ').trans (Category.id_comp _)))
  have h1 : σ' ≫ E.f i = 𝟙 T := Over.OverMorphism.ext (ObjectProperty.hom_ext _ hσ')
  rw [← Sieve.id_mem_iff_eq_top, ← h1]
  exact W.downward_closed (hle _ _ (Presieve.ofArrows.mk i)) σ'

/-- **Points of a quotient over an algebraically closed field.** They come from points of `X`. -/
theorem exists_lift (t s : R ⟶ X) {T : BigFppfOver B S hS}
    (e : (BigFppfOver.toScheme B S hS).obj T ≅ Spec (.of K))
    (z : (quotientSpace t s).obj (op T)) : ∃ x : T ⟶ X, (quotientMap t s).app (op T) x = z := by
  have := isLocallySurjective_toQuotientSheaf (rel t s)
  have h := Presheaf.imageSieve_mem (BigFppfOver.topology B S hS) (quotientMap t s) z
  obtain ⟨x, hx⟩ : (Presheaf.imageSieve (quotientMap t s) z).arrows (𝟙 T) := by
    rw [covering_eq_top e h]; trivial
  exact ⟨x, by simpa using hx⟩

omit [HasSheafify (BigFppfOver.topology B S hS) (Type u)] [IsAlgClosed K] in
/-- A point of `X` with values in a field, the image of which is in an open subscheme `P`, is a
point of `P`. -/
theorem exists_lift_of_range_subset {T P : BigFppfOver B S hS} (m : P ⟶ X)
    [IsOpenImmersion ((BigFppfOver.toScheme B S hS).map m)] (x : T ⟶ X)
    (hx : Set.range ((BigFppfOver.toScheme B S hS).map x) ⊆
      Set.range ((BigFppfOver.toScheme B S hS).map m)) : ∃ l : T ⟶ P, l ≫ m = x := by
  let T₀ := BigFppfOver.toScheme B S hS
  have hl := IsOpenImmersion.lift_fac (T₀.map m) (T₀.map x) hx
  refine ⟨Over.homMk (ObjectProperty.homMk (IsOpenImmersion.lift (T₀.map m) (T₀.map x) hx)) ?_, ?_⟩
  · refine ObjectProperty.hom_ext _ ?_
    rw [← Over.w m, ← Over.w x]
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ B.inclusion.map X.hom) hl)
  · exact Over.OverMorphism.ext (ObjectProperty.hom_ext _ hl)

end Buffalo.FlatQuotient

namespace Buffalo.FlatQuotient

variable {k K : Type u} [Field k] [Field K] [IsAlgClosed K] {B : BigFppfSite.{u}}
  {hS : B.Contains (Spec (.of k))} {G P : BigFppfOver B (Spec (.of k)) hS} [PointGroup G]

/-- **Translating finitely many points into a dense open set.** Let `G` be a group scheme locally
of finite type over a field `k`, let `P` be a dense open subscheme of `G`, and let `T` be the
spectrum of an algebraically closed extension of `k`. For finitely many points `x` of `G` with
values in `T` there is a point `γ` such that every `γ x` is a point of `P`. -/
theorem exists_translate (hG : LocallyOfFiniteType (B.inclusion.map G.hom)) (m : P ⟶ G)
    [IsOpenImmersion ((BigFppfOver.toScheme B _ hS).map m)]
    (hm : DenseRange ((BigFppfOver.toScheme B _ hS).map m)) {T : BigFppfOver B _ hS}
    (e : (BigFppfOver.toScheme B _ hS).obj T ≅ Spec (.of K)) (F : Finset (T ⟶ G)) :
    ∃ γ : T ⟶ G, ∀ x ∈ F, ∃ l : T ⟶ P, l ≫ m = γ * x := by
  let T₀ := BigFppfOver.toScheme B _ hS
  obtain ⟨D, p, q, ⟨hD⟩, hsq⟩ := exists_prod G T
  -- the automorphism of `G × T` over `T` which multiplies by a point
  have aut (x : T ⟶ G) : ∃ θ : D ≅ D, θ.hom ≫ p = p * (q ≫ x) := by
    have hl (y : T ⟶ G) : ∃ l : D ⟶ D, l ≫ p = p * (q ≫ y) ∧ l ≫ q = q := by
      obtain ⟨l, h₁, h₂⟩ := BinaryFan.IsLimit.lift' hD (p * (q ≫ y)) q
      exact ⟨l, h₁, h₂⟩
    obtain ⟨l, h₁, h₂⟩ := hl x
    obtain ⟨l', h₁', h₂'⟩ := hl x⁻¹
    refine ⟨⟨l, l', BinaryFan.IsLimit.hom_ext hD ?_ ?_, BinaryFan.IsLimit.hom_ext hD ?_ ?_⟩, h₁⟩
    · change (l ≫ l') ≫ p = 𝟙 D ≫ p
      rw [Category.assoc, h₁', PointGroup.comp_mul, h₁, reassoc_of% h₂, PointGroup.comp_inv,
        mul_inv_cancel_right, Category.id_comp]
    · change (l ≫ l') ≫ q = 𝟙 D ≫ q
      rw [Category.assoc, h₂', h₂, Category.id_comp]
    · change (l' ≫ l) ≫ p = 𝟙 D ≫ p
      rw [Category.assoc, h₁, PointGroup.comp_mul, h₁', reassoc_of% h₂', PointGroup.comp_inv,
        inv_mul_cancel_right, Category.id_comp]
    · change (l' ≫ l) ≫ q = 𝟙 D ≫ q
      rw [Category.assoc, h₂, h₂', Category.id_comp]
  have hT : UniversallyOpen (B.inclusion.map T.hom) := universallyOpen_of_field k _
  have hp : UniversallyOpen (T₀.map p) := MorphismProperty.of_isPullback hsq.flip hT
  have hopen (x : T ⟶ G) : IsOpenMap (T₀.map (p * (q ≫ x))) := by
    obtain ⟨θ, hθ⟩ := aut x
    rw [← hθ, Functor.map_comp]
    exact (T₀.map θ.hom ≫ T₀.map p).isOpenMap
  have hq : LocallyOfFiniteType (T₀.map q) := MorphismProperty.of_isPullback hsq hG
  have : Nonempty (T₀.obj D) := by
    obtain ⟨l, -, -⟩ := BinaryFan.IsLimit.lift' hD (1 : T ⟶ G) (𝟙 T)
    exact ⟨T₀.map l (e.inv (IsLocalRing.closedPoint K))⟩
  obtain ⟨σ, hσ, hσF⟩ := exists_section (T₀.map q ≫ e.hom) F
    (fun x ↦ T₀.map (p * (q ≫ x)) ⁻¹' Set.range (T₀.map m))
    (fun x _ ↦ (T₀.map m).isOpenEmbedding.isOpen_range.preimage (T₀.map _).continuous)
    (fun x _ ↦ Dense.preimage hm (hopen x))
  have hσ' : (e.hom ≫ σ) ≫ T₀.map q = 𝟙 _ := by
    rw [← cancel_mono e.hom, Category.assoc, Category.assoc, hσ]
    simp
  let σ' : T ⟶ D := Over.homMk (ObjectProperty.homMk (e.hom ≫ σ)) (by
    rw [← Over.w q]
    refine ObjectProperty.hom_ext _ ?_
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ B.inclusion.map T.hom) hσ').trans (Category.id_comp _)))
  have h1 : σ' ≫ q = 𝟙 T := Over.OverMorphism.ext (ObjectProperty.hom_ext _ hσ')
  refine ⟨σ' ≫ p, fun x hx ↦ exists_lift_of_range_subset m _ ?_⟩
  have h2 : σ' ≫ p * x = σ' ≫ (p * (q ≫ x)) := by
    rw [PointGroup.comp_mul, reassoc_of% h1]
  rw [h2, Functor.map_comp]
  rintro _ ⟨a, rfl⟩
  exact hσF x hx ⟨e.hom a, rfl⟩

end Buffalo.FlatQuotient

namespace Buffalo.FlatQuotient

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  [HasSheafify (BigFppfOver.topology B S hS) (Type u)] {R X : BigFppfOver B S hS} {t s : R ⟶ X}

/-- The quotient of a scheme locally of finite type over `S` is an algebraic space locally of
finite type over `S`. -/
theorem isLocallyOfFiniteType_quotientSpace (h : IsFlatRelation t s)
    (hsurj : Surjective ((BigFppfOver.toScheme B S hS).map t))
    (hX : LocallyOfFiniteType (B.inclusion.map X.hom)) {Z : BigFppfOver B S hS}
    (f : quotientSpace t s ⟶ yoneda.obj Z) : IsLocallyOfFiniteType B S hS f := by
  intro U V a b g ha _ _
  let T₀ := BigFppfOver.toScheme B S hS
  let hr := relativelyRepresentable_quotientMap h
  have hsq := hr.isPullback a
  have h1 : Flat (T₀.map (hr.snd a)) :=
    have : MorphismProperty.IsLocalAtTarget (@Flat : MorphismProperty Scheme.{u})
      Scheme.fppfPrecoverage := Stacks.Descent.isLocalAtTarget_fppfPrecoverage _
    (prop_quotientMap h @Flat h.flat_t).property _ _ _ hsq
  have h2 : LocallyOfFinitePresentation (T₀.map (hr.snd a)) :=
    have : MorphismProperty.IsLocalAtTarget (@LocallyOfFinitePresentation :
        MorphismProperty Scheme.{u}) Scheme.fppfPrecoverage :=
      Stacks.Descent.isLocalAtTarget_fppfPrecoverage _
    (prop_quotientMap h @LocallyOfFinitePresentation h.lfp_t).property _ _ _ hsq
  have h3 : Surjective (T₀.map (hr.snd a)) :=
    (prop_quotientMap h @Surjective hsurj).property _ _ _ hsq
  have h4 : Etale (T₀.map (yoneda.preimage (hr.fst a))) := by
    refine ha.property (quotientMap t s) (yoneda.map (hr.snd a)) _ ?_
    rw [yoneda.map_preimage]
    exact hsq.flip
  have hw {A A' : BigFppfOver B S hS} (u : A ⟶ A') :
      T₀.map u ≫ B.inclusion.map A'.hom = B.inclusion.map A.hom := by
    rw [← Over.w u]; exact (B.inclusion.map_comp _ _).symm
  have h5 : LocallyOfFiniteType (T₀.map (hr.snd a) ≫ B.inclusion.map U.hom) := by
    rw [hw, ← hw (yoneda.preimage (hr.fst a))]
    infer_instance
  have h6 : LocallyOfFiniteType (T₀.map g ≫ B.inclusion.map V.hom) := by
    rw [hw]
    exact locallyOfFiniteType_of_comp_of_fppf (T₀.map (hr.snd a)) _
  exact locallyOfFiniteType_of_comp _ (B.inclusion.map V.hom)

end Buffalo.FlatQuotient
