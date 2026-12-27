/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.CategoryTheory.Monad.Monadicity
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers
public import Buffalo.CategoryTheory.Birkhoff
public import Buffalo.CategoryTheory.ContinuousModels
import Grothendieck.Attr

/-!
# Buffalo, topos theory: the models of a theory with finite products are monadic

Let `R` be a small category with finite products, every object of which is a finite product of
objects of a family `b : I → R` of base objects, and let `S` be the category of the models of `R` in
sets. We prove that the functor `S ⥤ Set^I`, `M ↦ (M(b_i))_i`, has a left adjoint and is monadic, by
Beck's theorem (Mathlib). Entry 4gynb9uTEE4-24233 of `docs/buffalo-topos/index.tex`.

## References

* the Buffalo lectures on topos theory (1973), video `4gynb9uTEE4`, 6:43:53
-/

@[expose] public section

universe w v u

open CategoryTheory Limits Opposite Functor

namespace Buffalo.Topos.Envelope

noncomputable section

variable (R : Type u) [SmallCategory R]

/-- The category of the models in sets of the theory `R`. -/
abbrev ModelCat := (IsModel (R := R) : ObjectProperty (R ⥤ Type u)).FullSubcategory

/-- The finite discrete categories. -/
abbrev finShape (n : ULift.{u} ℕ) : Type u := Discrete (ULift.{u} (Fin n.down))

/-- The shape `(Discrete (Fin n))ᵒᵖ` is `Discrete (Fin n)`. -/
def finShapeEquiv (n : ULift.{u} ℕ) : (finShape n)ᵒᵖ ≌ Discrete (Fin n.down) :=
  (Discrete.opposite _).trans (Discrete.equivalence Equiv.ulift)

/-- The equivalence `Hom(R, Set) ≃ Hom(Rᵒᵖᵒᵖ, Set)`. -/
abbrev opOpFunctors : (R ⥤ Type u) ≌ (Rᵒᵖᵒᵖ ⥤ Type u) := (opOpEquivalence R).symm.congrLeft

/-- The models of `R` are the functors considered in `Buffalo.CategoryTheory.ContinuousModels`. -/
theorem isModel_eq : (modelProperty (C := Rᵒᵖ) finShape.{u}).inverseImage (opOpFunctors R).functor =
    (IsModel (R := R) : ObjectProperty (R ⥤ Type u)) := by
  ext M
  constructor
  · intro h
    refine ⟨fun n => ?_⟩
    have : PreservesLimitsOfShape (finShape.{u} ⟨n⟩)ᵒᵖ (unopUnop R ⋙ M) := h ⟨n⟩
    have : PreservesLimitsOfShape (Discrete (Fin n)) (unopUnop R ⋙ M) :=
      preservesLimitsOfShape_of_equiv (finShapeEquiv ⟨n⟩) _
    exact preservesLimitsOfShape_of_natIso (F := opOp R ⋙ unopUnop R ⋙ M)
      (NatIso.ofComponents (fun _ => Iso.refl _) (fun f =>
        (Category.comp_id _).trans (Category.id_comp _).symm))
  · intro h n
    have : PreservesFiniteProducts M := h
    have : PreservesLimitsOfShape (finShape n)ᵒᵖ M :=
      preservesLimitsOfShape_of_equiv (finShapeEquiv n).symm _
    exact comp_preservesLimitsOfShape (unopUnop R) M

/-- The category of models is reflective in the category of functors `R ⥤ Set`. -/
instance isRightAdjoint_ι_isModel :
    (IsModel (R := R) : ObjectProperty (R ⥤ Type u)).ι.IsRightAdjoint := by
  let e := (opOpFunctors R).congrFullSubcategory (isModel_eq R)
  have : (e.functor ⋙ (modelProperty (C := Rᵒᵖ) finShape.{u}).ι ⋙
      (opOpFunctors R).inverse).IsRightAdjoint := inferInstance
  exact isRightAdjoint_of_iso
    (F := e.functor ⋙ (modelProperty (C := Rᵒᵖ) finShape.{u}).ι ⋙ (opOpFunctors R).inverse)
    (isoWhiskerLeft IsModel.ι (opOpFunctors R).unitIso.symm)

section Monadic

variable {R} {I : Type u} (b : I → R)

/-- The functor `S ⥤ Set^I`, `M ↦ (M(b_i))_i`. -/
abbrev baseValues : ModelCat R ⥤ Discrete I ⥤ Type u :=
  IsModel.ι ⋙ (whiskeringLeft (Discrete I) R (Type u)).obj (Discrete.functor b)

/-- Every object of `R` is a finite product of objects `b i`. -/
def IsBase : Prop := ∀ r : R, ∃ (n : ℕ) (a : Fin n → I) (p : ∀ k, r ⟶ b (a k)),
  Nonempty (IsLimit (Fan.mk r p))

variable {b}

theorem baseValues_reflectsIsomorphisms (hb : IsBase b) :
    (baseValues b).ReflectsIsomorphisms := by
  refine ⟨fun {M N} φ hφ => ?_⟩
  have h (i : I) : Function.Bijective (φ.hom.app (b i)) := by
    have : IsIso (((baseValues b).map φ).app ⟨i⟩) := inferInstance
    exact (isIso_iff_bijective _).1 this
  have h' (r : R) : IsIso (φ.hom.app r) := by
    obtain ⟨n, a, p, ⟨hp⟩⟩ := hb r
    refine (isIso_iff_bijective _).2 ⟨fun x y hxy => ?_, fun y => ?_⟩
    · refine M.property.ext_elem hp (fun k => (h _).1 ?_)
      rw [NatTrans.naturality_apply, NatTrans.naturality_apply, hxy]
    · choose z hz using fun k => (h (a k)).2 (N.obj.map (p k) y)
      obtain ⟨x, hx⟩ := M.property.exists_elem hp z
      refine ⟨x, N.property.ext_elem hp (fun k => ?_)⟩
      rw [← NatTrans.naturality_apply, hx, hz]
  have : IsIso φ.hom := NatIso.isIso_of_isIso_app _
  exact (ObjectProperty.isIso_hom_iff φ).1 this

section Split

variable (hb : IsBase b) {M N : R ⥤ Type u} (hM : IsModel M) (hN : IsModel N) (f g : M ⟶ N)
  (Z : I → Type u) (e : ∀ i, N.obj (b i) → Z i) (s : ∀ i, Z i → N.obj (b i))
  (t : ∀ i, N.obj (b i) → M.obj (b i))
  (hfg : ∀ i x, e i (f.app _ x) = e i (g.app _ x))
  (hg : ∀ i y, g.app _ (t i y) = y) (hf : ∀ i y, f.app _ (t i y) = s i (e i y))

include hb hM hN hfg hg hf in
/-- The splittings at the base objects define, for every object `r`, a map `T : N(r) → M(r)` such
that `g T = 1` and `f T f = f T g`. -/
theorem exists_splitting (r : R) : ∃ T : N.obj r → M.obj r, (∀ y, g.app r (T y) = y) ∧
    ∀ x, f.app r (T (f.app r x)) = f.app r (T (g.app r x)) := by
  obtain ⟨n, a, p, ⟨hp⟩⟩ := hb r
  choose T hT using fun y => hM.exists_elem hp (fun k => t (a k) (N.map (p k) y))
  refine ⟨T, fun y => hN.ext_elem hp (fun k => ?_), fun x => hN.ext_elem hp (fun k => ?_)⟩
  · rw [← NatTrans.naturality_apply, hT, hg]
  · rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply, hT, hT, hf, hf,
      ← NatTrans.naturality_apply, ← NatTrans.naturality_apply, hfg]

include hb hM hN hfg hg hf in
/-- The coequalizer, computed argumentwise, is a model. -/
theorem isModel_coequalizer [HasFiniteProducts R] {Q : R ⥤ Type u} (π : N ⟶ Q)
    (w : f ≫ π = g ≫ π) (hQ : IsColimit (Cofork.ofπ π w)) : IsModel Q := by
  have hw (r : R) (x : M.obj r) : π.app r (f.app r x) = π.app r (g.app r x) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app w r) x
  have hr (r : R) : IsColimit (Cofork.ofπ (f := f.app r) (g := g.app r) (π.app r)
      (NatTrans.congr_app w r)) :=
    isColimitCoforkMapOfIsColimit ((evaluation R (Type u)).obj r) w hQ
  have hsurj (r : R) : Function.Surjective (π.app r) :=
    (epi_iff_surjective _).1 (Cofork.IsColimit.epi (hr r))
  choose T hT₁ hT₂ using exists_splitting hb hM hN f g Z e s t hfg hg hf
  -- `f T` factors through `Q`
  have hd (r : R) (y y' : N.obj r) (h : π.app r y = π.app r y') :
      f.app r (T r y) = f.app r (T r y') := by
    let d := (Cofork.IsColimit.desc' (hr r) (↾fun y => f.app r (T r y)) (by
      ext x
      exact hT₂ r x))
    have hd' (y) : d.val (π.app r y) = f.app r (T r y) := ConcreteCategory.congr_hom d.property y
    rw [← hd', ← hd', h]
  refine isModel_of_bijective (fun n X y => ?_) (fun n X q q' h => ?_)
  · choose y' hy' using fun i => hsurj _ (y i)
    obtain ⟨z, hz⟩ := hN.exists_elem (productIsProduct X) y'
    refine ⟨π.app _ z, fun i => ?_⟩
    rw [← NatTrans.naturality_apply, hz, hy']
  · obtain ⟨y, rfl⟩ := hsurj _ q
    obtain ⟨y', rfl⟩ := hsurj _ q'
    obtain ⟨m, hm⟩ := hM.exists_elem (productIsProduct X) (fun i => T _ (N.map (Pi.π X i) y))
    obtain ⟨m', hm'⟩ := hM.exists_elem (productIsProduct X)
      (fun i => T _ (N.map (Pi.π X i) y'))
    have h₁ : g.app _ m = y := hN.ext_elem (productIsProduct X) (fun i => by
      rw [← NatTrans.naturality_apply, hm, hT₁])
    have h₂ : g.app _ m' = y' := hN.ext_elem (productIsProduct X) (fun i => by
      rw [← NatTrans.naturality_apply, hm', hT₁])
    have h₃ : f.app _ m = f.app _ m' := hN.ext_elem (productIsProduct X) (fun i => by
      rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply, hm, hm']
      refine hd _ _ _ ?_
      rw [NatTrans.naturality_apply, NatTrans.naturality_apply, h])
    rw [← h₁, ← h₂, ← hw, ← hw, h₃]

end Split

/-- 4gynb9uTEE4-24233 (6:43:53) [prop] Let `S` be the category of the models in sets of a small
category `R` with finite products, every object of which is a finite product of base objects `b_i`,
`i ∈ I`. The functor `S ⥤ Set^I`, `M ↦ (M(b_i))`, that is, `X ↦ (Hom(i, X))_i`, has a left adjoint
and is monadic. -/
@[buffalo "4gynb9uTEE4-24233"]
theorem baseValues_monadic [HasFiniteProducts R] (hb : IsBase b) :
    (baseValues b).IsRightAdjoint ∧ Nonempty (MonadicRightAdjoint (baseValues b)) := by
  have : ((whiskeringLeft (Discrete I) R (Type u)).obj (Discrete.functor b)).IsRightAdjoint :=
    ⟨_, ⟨(Discrete.functor b).lanAdjunction (Type u)⟩⟩
  have hadj : (baseValues b).IsRightAdjoint := isRightAdjoint_comp
  have := baseValues_reflectsIsomorphisms hb
  have key {M N : ModelCat R} (f g : M ⟶ N) [(baseValues b).IsSplitPair f g] :
      HasCoequalizer f g ∧ PreservesColimit (parallelPair f g) (baseValues b) := by
    have hs : HasSplitCoequalizer ((baseValues b).map f) ((baseValues b).map g) := inferInstance
    obtain ⟨Z, e, ⟨σ⟩⟩ := hs.splittable
    let π := coequalizer.π f.hom g.hom
    have w := coequalizer.condition f.hom g.hom
    have hQ := isModel_coequalizer hb M.property N.property f.hom g.hom (fun i => Z.obj ⟨i⟩)
      (fun i => e.app ⟨i⟩) (fun i => σ.rightSection.app ⟨i⟩) (fun i => σ.leftSection.app ⟨i⟩)
      (fun i => ConcreteCategory.congr_hom (NatTrans.congr_app σ.condition ⟨i⟩))
      (fun i => ConcreteCategory.congr_hom (NatTrans.congr_app σ.leftSection_bottom ⟨i⟩))
      (fun i => ConcreteCategory.congr_hom (NatTrans.congr_app σ.leftSection_top ⟨i⟩))
      π w (coequalizerIsCoequalizer _ _)
    let Q : ModelCat R := ⟨coequalizer f.hom g.hom, hQ⟩
    let π' : N ⟶ Q := ObjectProperty.homMk π
    have w' : f ≫ π' = g ≫ π' := ObjectProperty.hom_ext _ w
    let c : Cofork f g := Cofork.ofπ π' w'
    have hc : IsColimit (IsModel.ι.mapCocone c) :=
      (isColimitMapCoconeCoforkEquiv IsModel.ι w').symm (coequalizerIsCoequalizer _ _)
    have hc' : IsColimit c := isColimitOfReflects IsModel.ι hc
    have : PreservesColimit (parallelPair f g) IsModel.ι :=
      preservesColimit_of_preserves_colimit_cocone hc' hc
    exact ⟨⟨_, hc'⟩, inferInstance⟩
  have h₁ : Monad.HasCoequalizerOfIsSplitPair (baseValues b) := ⟨fun f g _ => (key f g).1⟩
  have h₂ : Monad.PreservesColimitOfIsSplitPair (baseValues b) := ⟨fun f g _ => (key f g).2⟩
  exact ⟨hadj, ⟨Monad.monadicOfHasPreservesGSplitCoequalizersOfReflectsIsomorphisms
    (Adjunction.ofIsRightAdjoint (baseValues b))⟩⟩

end Monadic

end

end Buffalo.Topos.Envelope
