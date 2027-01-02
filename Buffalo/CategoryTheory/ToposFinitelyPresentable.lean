/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.ToposDiaconescu
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Category.Grp.ForgetCorepresentable
public import Mathlib.Algebra.Category.Ring.Adjunctions
public import Mathlib.Algebra.Category.Ring.Colimits
public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.CategoryTheory.Functor.KanExtension.DenseIff
public import Mathlib.CategoryTheory.Limits.FullSubcategory
public import Mathlib.CategoryTheory.Limits.Indization.IndObject
public import Mathlib.CategoryTheory.Presentable.Dense
public import Mathlib.CategoryTheory.Presentable.Finite
public import Mathlib.CategoryTheory.Presentable.StrongGenerator
public import Mathlib.CategoryTheory.Sites.Limits
import Grothendieck.Attr

/-!
# Buffalo, topos theory: the classifying topos of groups, of commutative rings

Let `A` be a locally finitely presentable category (groups, commutative rings, ...), and `K` a
small category equivalent to that of its finitely presentable objects. The topos of the functors
`K ⥤ Set`, that is of the presheaves on `Kᵒᵖ`, classifies the objects of `A`: for every small site
`(D, J)`, the category of the inverse images `(K ⥤ Set) ⥤ Sh(D, J)` is equivalent to the category
of the sheaves on `(D, J)` with values in `A`.

## Main results

* `FPModel A`: a small category equivalent to that of the finitely presentable objects of `A`;
* `sheafEquivLex`: the sheaves with values in `A` are the left exact functors `Kᵒᵖ ⥤ Sh(D, J)`;
* `lfpClassified`: the functors `K ⥤ Set` form the classifying topos of the objects of `A`;
* `groupsClassified`, `commRingsClassified`: the cases of groups and of commutative rings;
* `universalGroup`: the object underlying the universal group is given by `ℤ`.

## References

* Alexander Grothendieck, *Topos theory*, course at SUNY Buffalo, 1973.
-/

@[expose] public section

universe v u

open CategoryTheory Limits Opposite Functor Presheaf

namespace Buffalo.Topos.Classify

open Buffalo.Topos.Part02
open Buffalo.Topos.Exactness (sheaf_isGiraudTopos)

attribute [local instance] Cardinal.fact_isRegular_aleph0

/-! ## Left exact functors on the finitely presentable objects -/

section Lex

variable {A : Type u} [Category.{v} A] {K : Type v} [SmallCategory K] (i : K ⥤ A)

section
variable [HasFiniteColimits K] [PreservesFiniteColimits i]

omit [HasFiniteColimits K] in
/-- The functor `Hom(i(-), a)` is left exact. -/
lemma restrictedYoneda_lex (a : A) : PreservesFiniteLimits ((restrictedYoneda i).obj a) := by
  have h1 : PreservesFiniteLimits i.op := preservesFiniteLimits_op i
  have h2 : PreservesFiniteLimits (yoneda.obj a) := inferInstance
  exact comp_preservesFiniteLimits i.op (yoneda.obj a)

/-- If the objects `i(k)` are finitely presentable, the left exact functors `Kᵒᵖ ⥤ Set` are the
functors `Hom(i(-), a)`. -/
theorem mem_essImage_iff [i.Full] [i.Faithful] [HasFilteredColimitsOfSize.{v, v} A]
    [∀ k, IsFinitelyPresentable.{v} (i.obj k)] (F : Kᵒᵖ ⥤ Type v) :
    (restrictedYoneda i).essImage F ↔ PreservesFiniteLimits F := by
  constructor
  · rintro ⟨a, ⟨e⟩⟩
    have := restrictedYoneda_lex i a
    exact preservesFiniteLimits_of_natIso e
  · intro hF
    obtain ⟨⟨P⟩⟩ := (isIndObject_iff_preservesFiniteLimits F).2 hF
    have : PreservesColimitsOfShape P.I (restrictedYoneda i) := by
      refine ⟨fun {G} => ⟨fun {c} hc => ⟨evaluationJointlyReflectsColimits _ fun k => ?_⟩⟩⟩
      have : PreservesFilteredColimitsOfSize.{v, v} (coyoneda.obj (op (i.obj k.unop))) :=
        isFinitelyPresentable_iff_preservesFilteredColimitsOfSize.1 inferInstance
      have := this.preserves_filtered_colimits P.I
      exact isColimitOfPreserves (coyoneda.obj (op (i.obj k.unop))) hc
    let e : i ⋙ restrictedYoneda i ≅ yoneda := NatIso.ofComponents (fun k =>
      NatIso.ofComponents (fun k' => (FullyFaithful.ofFullyFaithful i).homEquiv.symm.toIso)
        fun f => by
          ext g
          exact i.map_injective (by simp [FullyFaithful.homEquiv]))
        fun f => by
          ext k' g
          exact i.map_injective (by simp [FullyFaithful.homEquiv])
    exact ⟨colimit (P.F ⋙ i), ⟨preservesColimitIso (restrictedYoneda i) (P.F ⋙ i) ≪≫
      HasColimit.isoOfNatIso (Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft P.F e) ≪≫
      (colimit.isColimit _).coconePointUniqueUpToIso P.isColimit⟩⟩

end

variable {D : Type v} [SmallCategory D] (J : GrothendieckTopology D)

/-- The functor `k ↦ Hom(i(k), S)` attached to a sheaf `S` with values in `A`. -/
def homSheaf (S : Sheaf J A) : Kᵒᵖ ⥤ Sheaf J (Type v) where
  obj k := ⟨S.obj ⋙ coyoneda.obj (op (i.obj k.unop)),
    (isSheaf_iff_isSheaf_of_type _ _).2 (S.property _)⟩
  map f := ⟨Functor.whiskerLeft S.obj (coyoneda.map (i.map f.unop).op)⟩
  map_id k := ObjectProperty.hom_ext _ (by
    ext d g
    exact (congrArg (· ≫ g) (i.map_id _)).trans (Category.id_comp g))
  map_comp f g := ObjectProperty.hom_ext _ (by
    ext d h
    exact (congrArg (· ≫ h) (i.map_comp _ _)).trans (Category.assoc _ _ _))

/-- The functor `S ↦ (k ↦ Hom(i(k), S))`. -/
def homSheafFunctor : Sheaf J A ⥤ Kᵒᵖ ⥤ Sheaf J (Type v) where
  obj := homSheaf i J
  map {S S'} α :=
    { app := fun k => ⟨Functor.whiskerRight α.hom (coyoneda.obj (op (i.obj k.unop)))⟩
      naturality := fun k k' f => ObjectProperty.hom_ext _ (by
        ext d g
        exact Category.assoc _ _ _) }
  map_id S := by
    ext k d g
    exact Category.comp_id _
  map_comp α β := by
    ext k d g
    exact (Category.assoc _ _ _).symm

/-- On the underlying presheaves, `homSheafFunctor` is the functor `Hom(i(-), -)`. -/
def homSheafComp : homSheafFunctor i J ⋙
      (Functor.whiskeringRight Kᵒᵖ _ _).obj (sheafToPresheaf J (Type v)) ≅
    sheafToPresheaf J A ⋙ (Functor.whiskeringRight Dᵒᵖ _ _).obj (restrictedYoneda i) ⋙
      (Functor.flipping).inverse := by
  exact Iso.refl _

instance [i.IsDense] : (homSheafFunctor i J).Faithful :=
  Functor.Faithful.of_comp_iso (homSheafComp i J)

instance [i.IsDense] : (homSheafFunctor i J).Full :=
  Functor.Full.of_comp_faithful_iso (homSheafComp i J)

section
variable [HasFiniteColimits K] [PreservesFiniteColimits i]

omit [HasFiniteColimits K] in
lemma homSheaf_lex (S : Sheaf J A) : PreservesFiniteLimits (homSheaf i J S) := by
  have h : PreservesFiniteLimits (homSheaf i J S ⋙ sheafToPresheaf J (Type v)) := by
    refine ⟨fun I _ _ => ⟨fun {G} => ⟨fun {c} hc =>
      ⟨evaluationJointlyReflectsLimits _ fun d => ?_⟩⟩⟩⟩
    have := restrictedYoneda_lex i (S.obj.obj d)
    exact isLimitOfPreserves ((restrictedYoneda i).obj (S.obj.obj d)) hc
  exact ⟨fun I _ _ => have := h.preservesFiniteLimits I
    preservesLimitsOfShape_of_reflects_of_preserves _ (sheafToPresheaf J (Type v))⟩

/-- Every left exact functor `Kᵒᵖ ⥤ Sh(D, J)` comes from a sheaf with values in `A`. -/
theorem mem_essImage_homSheafFunctor [i.Full] [i.Faithful] [i.IsDense]
    [HasFilteredColimitsOfSize.{v, v} A] [∀ k, IsFinitelyPresentable.{v} (i.obj k)]
    (F : Kᵒᵖ ⥤ Sheaf J (Type v)) [PreservesFiniteLimits F] : (homSheafFunctor i J).essImage F := by
  let G : Dᵒᵖ ⥤ Kᵒᵖ ⥤ Type v := (F ⋙ sheafToPresheaf J (Type v)).flip
  have hG : ∀ d, (restrictedYoneda i).essImage (G.obj d) := fun d => by
    rw [mem_essImage_iff]
    have h1 : PreservesFiniteLimits (F ⋙ sheafToPresheaf J (Type v)) :=
      comp_preservesFiniteLimits _ _
    exact comp_preservesFiniteLimits (F ⋙ sheafToPresheaf J (Type v))
      ((evaluation Dᵒᵖ (Type v)).obj d)
  let P : Dᵒᵖ ⥤ A := essImage.liftFunctor G (restrictedYoneda i) hG
  let e : P ⋙ restrictedYoneda i ≅ G := essImage.liftFunctorCompIso G (restrictedYoneda i) hG
  let e' (k : Kᵒᵖ) : P ⋙ coyoneda.obj (op (i.obj k.unop)) ≅ (F.obj k).obj :=
    NatIso.ofComponents (fun d => (e.app d).app k) fun f =>
      congrArg (fun t => t.app k) (e.hom.naturality f)
  have hP : Presheaf.IsSheaf J P := by
    intro a
    rw [← isSheaf_iff_isSheaf_of_type]
    let H : Aᵒᵖ ⥤ Dᵒᵖ ⥤ Type v := coyoneda ⋙ (Functor.whiskeringLeft _ _ _).obj P
    exact ObjectProperty.prop_of_isLimit (Presheaf.IsSheaf J)
      (isLimitOfPreserves H (i.denseAt a).op) fun x =>
        (Presheaf.isSheaf_of_iso_iff (e' (op x.unop.left))).2 (F.obj (op x.unop.left)).property
  refine ⟨⟨P, hP⟩, ⟨NatIso.ofComponents (fun k => ObjectProperty.isoMk _ (e' k)) fun {k k'} f =>
    ObjectProperty.hom_ext _ (NatTrans.ext (funext fun d => ?_))⟩⟩
  exact (e.hom.app d).naturality f

variable (A) in
/-- The left exact functors `Kᵒᵖ ⥤ Sh(D, J)` are the sheaves on `(D, J)` with values in `A`. -/
noncomputable def sheafEquivLex [i.Full] [i.Faithful] [i.IsDense]
    [HasFilteredColimitsOfSize.{v, v} A] [∀ k, IsFinitelyPresentable.{v} (i.obj k)] :
    Sheaf J A ≌
      ObjectProperty.FullSubcategory fun F : Kᵒᵖ ⥤ Sheaf J (Type v) => PreservesFiniteLimits F :=
  let L := ObjectProperty.lift (fun F : Kᵒᵖ ⥤ Sheaf J (Type v) => PreservesFiniteLimits F)
    (homSheafFunctor i J) (homSheaf_lex i J)
  have : L.EssSurj := ⟨fun F => by
    have := F.property
    obtain ⟨S, ⟨h⟩⟩ := mem_essImage_homSheafFunctor i J F.obj
    exact ⟨S, ⟨ObjectProperty.isoMk _ h⟩⟩⟩
  have : L.Full := Functor.Full.of_comp_faithful_iso (F := L) (G := ObjectProperty.ι _)
    (H := homSheafFunctor i J) (Iso.refl _)
  have : L.Faithful := Functor.Faithful.of_comp_iso (F := L) (G := ObjectProperty.ι _)
    (H := homSheafFunctor i J) (Iso.refl _)
  have : L.IsEquivalence := { }
  L.asEquivalence

end

end Lex

/-! ## Locally finitely presentable categories -/

section LFP

variable (A : Type u) [Category.{v} A] [IsLocallyFinitelyPresentable.{v} A]

/-- A small category equivalent to that of the finitely presentable objects of `A`. -/
abbrev FPModel : Type v :=
  SmallModel.{v} (ObjectProperty.isFinitelyPresentable.{v} A).FullSubcategory

/-- The inclusion of the finitely presentable objects. -/
noncomputable def FPModel.incl : FPModel A ⥤ A :=
  (equivSmallModel _).inverse ⋙ (ObjectProperty.isFinitelyPresentable.{v} A).ι

instance : (FPModel.incl A).Full := by unfold FPModel.incl; infer_instance

instance : (FPModel.incl A).Faithful := by unfold FPModel.incl; infer_instance

instance : (FPModel.incl A).IsDense := by unfold FPModel.incl; infer_instance

instance (k : FPModel A) : IsFinitelyPresentable.{v} ((FPModel.incl A).obj k) :=
  ((equivSmallModel _).inverse.obj k).property

instance closedUnderFiniteColimits (I : Type) [SmallCategory I] [FinCategory I] :
    (ObjectProperty.isFinitelyPresentable.{v} A).IsClosedUnderColimitsOfShape I :=
  isClosedUnderColimitsOfShape_isCardinalPresentable A
    (by
      rw [hasCardinalLT_aleph0_iff]
      infer_instance)

instance : HasFiniteColimits (FPModel A) :=
  have : HasFiniteColimits (ObjectProperty.isFinitelyPresentable.{v} A).FullSubcategory :=
    ⟨fun _ _ _ => inferInstance⟩
  ⟨fun _ _ _ => Adjunction.hasColimitsOfShape_of_equivalence (equivSmallModel _).inverse⟩

instance : PreservesFiniteColimits (FPModel.incl A) := by
  have : PreservesFiniteColimits (ObjectProperty.isFinitelyPresentable.{v} A).ι :=
    ⟨fun _ _ _ => inferInstance⟩
  exact comp_preservesFiniteColimits _ _

variable {D : Type v} [SmallCategory D] (J : GrothendieckTopology D)

/-- For a locally finitely presentable category `A`, the topos of the functors `K ⥤ Set`, where `K`
is the category of the finitely presentable objects of `A`, classifies the objects of `A`: for every
small site `(D, J)`, the category of the inverse images `(K ⥤ Set) ⥤ Sh(D, J)` is equivalent to the
category of the sheaves on `(D, J)` with values in `A`. The functors `K ⥤ Set` are written as
presheaves on `Kᵒᵖ`. -/
noncomputable def lfpClassified :
    InvIm ((FPModel A)ᵒᵖᵒᵖ ⥤ Type v) (Sheaf J (Type v)) ≌ Sheaf J A :=
  (presheafClassifiesLex (sheaf_isGiraudTopos J)).trans (sheafEquivLex A (FPModel.incl A) J).symm

end LFP

/-! ## Groups and commutative rings -/

section Examples

/-- An object `G` such that the functor `Hom(G, -)` is faithful and reflects the isomorphisms is a
strong generator. -/
theorem isStrongGenerator_ofObj {A : Type u} [Category.{v} A] (G : A)
    [(coyoneda.obj (op G)).Faithful] [(coyoneda.obj (op G)).ReflectsIsomorphisms] :
    (ObjectProperty.ofObj fun _ : PUnit.{v + 1} => G).IsStrongGenerator := by
  have h0 : ObjectProperty.ofObj (fun _ : PUnit.{v + 1} => G) G := ⟨PUnit.unit⟩
  refine ObjectProperty.isStrongGenerator_iff.2 ⟨fun X Y f g h => ?_, fun X Y f _ h => ?_⟩
  · refine (coyoneda.obj (op G)).map_injective ?_
    ext a
    exact h G h0 a
  · have : IsIso ((coyoneda.obj (op G)).map f) := by
      rw [isIso_iff_bijective]
      exact ⟨fun a b hab => (cancel_mono f).1 hab, h G h0⟩
    exact isIso_of_reflects_iso f (coyoneda.obj (op G))

/-- A category with small colimits is locally finitely presentable if it has an object `G` such that
the functor `Hom(G, -)` is faithful, reflects the isomorphisms and commutes with the filtered
colimits. -/
theorem isLocallyFinitelyPresentable_of_generator {A : Type u} [Category.{v} A]
    [HasColimitsOfSize.{v, v} A] (G : A) [(coyoneda.obj (op G)).Faithful]
    [(coyoneda.obj (op G)).ReflectsIsomorphisms]
    (hG : PreservesFilteredColimitsOfSize.{v, v} (coyoneda.obj (op G))) :
    IsLocallyFinitelyPresentable.{v} A := by
  refine (IsCardinalLocallyPresentable.iff_exists_isStrongGenerator A Cardinal.aleph0.{v}).2
    ⟨ObjectProperty.ofObj fun _ : PUnit.{v + 1} => G, inferInstance, isStrongGenerator_ofObj G, ?_⟩
  rintro _ ⟨_⟩
  exact isFinitelyPresentable_iff_preservesFilteredColimitsOfSize.2 hG

/-- A variant of `isLocallyFinitelyPresentable_of_generator` for a corepresentable functor. -/
theorem isLocallyFinitelyPresentable_of_iso {A : Type u} [Category.{v} A]
    [HasColimitsOfSize.{v, v} A] {G : A} {U : A ⥤ Type v} (e : coyoneda.obj (op G) ≅ U)
    [U.Faithful] [U.ReflectsIsomorphisms] (hU : PreservesFilteredColimitsOfSize.{v, v} U) :
    IsLocallyFinitelyPresentable.{v} A :=
  have : (coyoneda.obj (op G)).Faithful := Functor.Faithful.of_iso e.symm
  have : (coyoneda.obj (op G)).ReflectsIsomorphisms := reflectsIsomorphisms_of_iso e.symm
  isLocallyFinitelyPresentable_of_generator G
    ⟨fun I _ _ =>
      have := hU.preserves_filtered_colimits I
      preservesColimitsOfShape_of_natIso e.symm⟩

/-- For `F ⊣ U`, the functor `U` is corepresented by the free object on one element. -/
def coyonedaFreeIso {A : Type u} [Category.{v} A] {F : Type v ⥤ A} {U : A ⥤ Type v} (adj : F ⊣ U) :
    coyoneda.obj (op (F.obj PUnit.{v + 1})) ≅ U :=
  NatIso.ofComponents (fun R => ((adj.homEquiv PUnit.{v + 1} R).trans
    ⟨fun k => k PUnit.unit, fun x => ↾fun _ => x, fun _ => rfl, fun _ => rfl⟩).toIso) fun f => by
      ext g
      exact ConcreteCategory.congr_hom (adj.homEquiv_naturality_right g f) PUnit.unit

/-- The free product is the coproduct of groups. -/
def coprodCofanIsColimit {ι : Type v} (H : ι → GrpCat.{v}) :
    IsColimit (Cofan.mk (GrpCat.of (Monoid.CoprodI fun i => H i)) fun i =>
      GrpCat.ofHom (Monoid.CoprodI.of (M := fun i => H i) (i := i))) :=
  Cofan.IsColimit.mk _ (fun s => GrpCat.ofHom (Monoid.CoprodI.lift fun i => (s.inj i).hom))
    (fun s i => by
      ext x
      exact Monoid.CoprodI.lift_of _ _)
    fun s m h => by
      refine GrpCat.hom_ext (Monoid.CoprodI.ext_hom _ _ fun i => ?_)
      ext x
      exact (ConcreteCategory.congr_hom (h i) x).trans (Monoid.CoprodI.lift_of _ _).symm

section Coeq

variable {H H' : GrpCat.{v}} (f g : H ⟶ H')

/-- The normal subgroup generated by the elements `f(x) g(x)⁻¹`. -/
abbrev coeqSubgroup : Subgroup H' := Subgroup.normalClosure (Set.range fun x => f x * (g x)⁻¹)

/-- The projection to the quotient. -/
def coeqπ : H' ⟶ GrpCat.of (H' ⧸ coeqSubgroup f g) := GrpCat.ofHom (QuotientGroup.mk' _)

lemma coeq_condition : f ≫ coeqπ f g = g ≫ coeqπ f g := by
  ext x
  refine (QuotientGroup.eq_iff_div_mem).2 ?_
  rw [div_eq_mul_inv]
  exact Subgroup.subset_normalClosure ⟨x, rfl⟩

/-- The quotient is the coequalizer. -/
def coeqIsColimit : IsColimit (Cofork.ofπ (coeqπ f g) (coeq_condition f g)) :=
  Cofork.IsColimit.mk _ (fun s => GrpCat.ofHom (QuotientGroup.lift _ s.π.hom (by
      have : coeqSubgroup f g ≤ s.π.hom.ker := Subgroup.normalClosure_le_normal (by
        rintro _ ⟨x, rfl⟩
        have := ConcreteCategory.congr_hom s.condition x
        change s.π.hom (f x * (g x)⁻¹) = 1
        rw [map_mul, _root_.map_inv, mul_inv_eq_one]
        exact this)
      exact this)))
    (fun s => by ext x; rfl)
    fun s m h => by
      refine GrpCat.hom_ext (QuotientGroup.monoidHom_ext _ ?_)
      exact congrArg GrpCat.Hom.hom h

end Coeq

instance : HasColimitsOfSize.{v, v} GrpCat.{v} :=
  have : HasCoproducts.{v} GrpCat.{v} := hasCoproducts_of_colimit_cofans _ coprodCofanIsColimit
  have (A B : GrpCat.{v}) (a b : A ⟶ B) : HasColimit (parallelPair a b) := ⟨⟨_, coeqIsColimit a b⟩⟩
  have : HasCoequalizers GrpCat.{v} := hasCoequalizers_of_hasColimit_parallelPair _
  has_colimits_of_hasCoequalizers_and_coproducts

instance : IsLocallyFinitelyPresentable.{v} GrpCat.{v} :=
  isLocallyFinitelyPresentable_of_iso GrpCat.coyonedaObjIsoForget inferInstance

instance : IsLocallyFinitelyPresentable.{v} CommRingCat.{v} :=
  isLocallyFinitelyPresentable_of_iso (coyonedaFreeIso CommRingCat.adj) inferInstance

variable {D : Type v} [SmallCategory D] (J : GrothendieckTopology D)

/-- ORG14LNb5gE-131 (0:02:11) [ex] / ORG14LNb5gE-11198 (3:06:38) [ex] The classifying topos of
groups is the category of the covariant functors from the finitely presented groups to `Set`, that
is the topos of the presheaves on the opposite of the category of finitely presented groups: for
every small site `(D, J)`, the inverse images from this topos to `Sh(D, J)` correspond to the
sheaves of groups on `(D, J)`. -/
@[buffalo "ORG14LNb5gE-131", buffalo "ORG14LNb5gE-11198"]
noncomputable def groupsClassified :
    InvIm ((FPModel GrpCat.{v})ᵒᵖᵒᵖ ⥤ Type v) (Sheaf J (Type v)) ≌ Sheaf J GrpCat.{v} :=
  lfpClassified GrpCat.{v} J

/-- The group `ℤ` is finitely presentable. -/
lemma isFinitelyPresentable_int :
    IsFinitelyPresentable.{v} (GrpCat.of (ULift.{v} (Multiplicative ℤ))) :=
  isFinitelyPresentable_iff_preservesFilteredColimitsOfSize.2
    ⟨fun _ _ _ => preservesColimitsOfShape_of_natIso GrpCat.coyonedaObjIsoForget.symm⟩

/-- The group `ℤ`, as an object of the category of finitely presented groups. -/
noncomputable def intModel : FPModel GrpCat.{v} :=
  (equivSmallModel _).functor.obj ⟨_, isFinitelyPresentable_int⟩

/-- The object `intModel` corresponds to `ℤ`. -/
noncomputable def inclIntModel :
    (FPModel.incl GrpCat.{v}).obj intModel ≅ GrpCat.of (ULift.{v} (Multiplicative ℤ)) :=
  let P := ObjectProperty.isFinitelyPresentable.{v} GrpCat.{v}
  let Z : P.FullSubcategory := ⟨_, isFinitelyPresentable_int⟩
  P.ι.mapIso ((equivSmallModel.{v} P.FullSubcategory).unitIso.app Z).symm

/-- ORG14LNb5gE-11198 (3:06:38) [ex] The universal group is given by `ℤ`, seen in the opposite of
the category of finitely presented groups: the left exact functor on this category attached to a
sheaf of groups `S` takes at `ℤ` the value `S`, or rather its underlying sheaf of sets. -/
@[buffalo "ORG14LNb5gE-11198"]
noncomputable def universalGroup (S : Sheaf J GrpCat.{v}) :
    (((sheafEquivLex GrpCat.{v} (FPModel.incl _) J).functor.obj S).obj.obj (op intModel)).obj ≅
      S.obj ⋙ forget GrpCat.{v} :=
  Functor.isoWhiskerLeft S.obj (coyoneda.mapIso inclIntModel.op.symm ≪≫
    GrpCat.coyonedaObjIsoForget)

/-- ORG14LNb5gE-195 (0:03:15) [ex] The classifying topos of commutative rings is that of the
functors from the finitely presented rings to `Set`, that is of the presheaves on the affine schemes
of finite type over `ℤ`. -/
@[buffalo "ORG14LNb5gE-195"]
noncomputable def commRingsClassified :
    InvIm ((FPModel CommRingCat.{v})ᵒᵖᵒᵖ ⥤ Type v) (Sheaf J (Type v)) ≌ Sheaf J CommRingCat.{v} :=
  lfpClassified CommRingCat.{v} J

end Examples

end Buffalo.Topos.Classify
