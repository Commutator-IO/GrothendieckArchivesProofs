/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.ToposFreeProducts
public import Buffalo.CategoryTheory.ToposPresheafPoints
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.FunctorCategory
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Types
public import Mathlib.CategoryTheory.Idempotents.Basic
import Grothendieck.Attr

/-!
# Buffalo, topos theory: points and filtered colimits

## Main results

* `pointsClassified`: the points of a topos classifying a theory are the models of the theory in the
  category of sets;
* `filteredColimits_invIm`: the category of the inverse images `R ⥤ E` admits filtered colimits;
* `essentialPointsEquiv`, `karoubi_determined`: a small category whose idempotents split is the
  category of the essential points of its topos of presheaves, and is determined by it;
* `essential_iff_finite`: the essential points of the topos classifying the objects are the finite
  sets.

## References

* the Buffalo lectures on topos theory (1973), video `ORG14LNb5gE`, 2:36:05–2:39:28 and 5:06:51
-/

@[expose] public section

universe v w w'

open CategoryTheory Limits Opposite

namespace Buffalo.Topos.Classify

open Buffalo.Topos.Part02 Buffalo.Topos.Part03 Buffalo.Topos.Exactness Buffalo.Topos.PresheafPoints

/-- ORG14LNb5gE-9365 (2:36:05) [prop] If the topos `B` classifies a theory `T`, that is if the
inverse images `B ⥤ E` correspond to `T(E)` for every topos `E`, the category of the points of `B`
is equivalent to `T(Set)`, or rather to its opposite with the convention `f_* → g_*` for the arrows
between morphisms of topoi. (Only the equivalence for `E = Set` is used.) -/
@[buffalo "ORG14LNb5gE-9365"]
noncomputable def pointsClassified {B : Type w} [Category.{v} B] {T : Type w'} [Category* T]
    (e : InvIm B (Type v) ≌ T) : TopMor (Type v) B ≌ Tᵒᵖ :=
  (opOpEquivalence _).symm.trans ((topMorEquivalence B (Type v)).trans e).op

/-! ## Filtered colimits -/

section Filtered

variable {E : Type w} [Category.{v} E]

/-- In a topos, the filtered colimits commute with finite limits. -/
theorem hasExactColimits_of_isGiraudTopos (hE : IsGiraudTopos E) (K : Type v) [SmallCategory K]
    [IsFiltered K] :
    haveI := hasColimits_of_isGiraudTopos hE
    HasExactColimitsOfShape K E := by
  have := hasColimits_of_isGiraudTopos hE
  obtain ⟨C, _, N, L, h1, h2, ⟨adj⟩, h3⟩ := isGiraudTopos_iff_exists_presheaf.1 hE
  have h4 : L.IsLeftAdjoint := adj.isLeftAdjoint
  have h5 : N.IsRightAdjoint := adj.isRightAdjoint
  have h6 : HasExactColimitsOfShape K (Type v) := AB5OfSize.ofShape K
  let W : (K ⥤ E) ⥤ (K ⥤ Cᵒᵖ ⥤ Type v) := (Functor.whiskeringRight K _ _).obj N
  let e : (W ⋙ colim) ⋙ L ≅ colim :=
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft W (preservesColimitNatIso L) ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (NatIso.ofComponents
        (fun F => Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft F (asIso adj.counit) ≪≫
          Functor.rightUnitor F) fun {F G} α => by
        ext k
        simp [W] : W ⋙ (Functor.whiskeringRight K _ _).obj L ≅ 𝟭 (K ⥤ E)) colim ≪≫
      Functor.leftUnitor _
  have h7 : PreservesFiniteLimits W :=
    ⟨fun A _ _ => preservesLimitsOfShape_of_evaluation _ _ fun k =>
      have : PreservesLimitsOfShape A ((evaluation K E).obj k) := inferInstance
      inferInstanceAs (PreservesLimitsOfShape A ((evaluation K E).obj k ⋙ N))⟩
  have h8 : PreservesFiniteLimits (W ⋙ colim) := comp_preservesFiniteLimits _ _
  have h9 : PreservesFiniteLimits ((W ⋙ colim) ⋙ L) := comp_preservesFiniteLimits _ _
  exact ⟨preservesFiniteLimits_of_natIso e⟩

/-- A functor out of a topos commuting with small colimits has a right adjoint. -/
theorem isLeftAdjoint_of_cocontinuous {R : Type w'} [Category.{v} R] (hR : IsGiraudTopos R)
    (F : R ⥤ E) [PreservesColimitsOfSize.{v, v} F] : F.IsLeftAdjoint := by
  obtain ⟨C, _, J, ⟨e⟩⟩ := isGiraudTopos_iff_exists_sheaf.1 hR
  have h1 : (e.inverse ⋙ F).IsLeftAdjoint :=
    have : PreservesColimitsOfSize.{v, v} (e.inverse ⋙ F) := comp_preservesColimits _ _
    Exactness.isLeftAdjoint_of_preservesColimits J _
  exact Functor.isLeftAdjoint_of_iso ((Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight e.unitIso.symm F ≪≫ Functor.leftUnitor F :
      e.functor ⋙ e.inverse ⋙ F ≅ F)

/-- ORG14LNb5gE-9433 (2:37:13) [prop] For all topoi `R` and `E`, the category of the inverse images
`R ⥤ E` admits filtered colimits: a filtered colimit of functors commuting with colimits and finite
limits commutes with them, since in `E` filtered colimits commute with finite limits. -/
@[buffalo "ORG14LNb5gE-9433"]
theorem filteredColimits_invIm {R : Type w'} [Category.{v} R] (hR : IsGiraudTopos R)
    (hE : IsGiraudTopos E) (K : Type v) [SmallCategory K] [IsFiltered K] :
    (IsInverseImage R E).IsClosedUnderColimitsOfShape K ∧ HasColimitsOfShape K (InvIm R E) := by
  have := hasColimits_of_isGiraudTopos hE
  have := hasExactColimits_of_isGiraudTopos hE K
  have h1 : (IsInverseImage R E).IsClosedUnderColimitsOfShape K := by
    refine ⟨fun F ⟨p⟩ => ?_⟩
    let D : K ⥤ R ⥤ E := p.diag
    have h2 := fun k => (p.prop_diag_obj k).1
    have h3 := fun k => (p.prop_diag_obj k).2
    let e : D.flip ⋙ colim ≅ F :=
      (colimitIsoFlipCompColim D).symm ≪≫
        (colimit.isColimit D).coconePointUniqueUpToIso p.isColimit
    have h4 : PreservesFiniteLimits D.flip :=
      ⟨fun A _ _ => preservesLimitsOfShape_of_evaluation _ _ fun k =>
        inferInstanceAs (PreservesLimitsOfShape A (D.obj k))⟩
    have h5 : PreservesColimitsOfSize.{v, v} D.flip :=
      ⟨fun {A _} => preservesColimitsOfShape_of_evaluation _ _ fun k =>
        inferInstanceAs (PreservesColimitsOfShape A (D.obj k))⟩
    have h6 : PreservesFiniteLimits (D.flip ⋙ colim) := comp_preservesFiniteLimits _ _
    have h7 : PreservesColimitsOfSize.{v, v} (D.flip ⋙ colim) := comp_preservesColimits _ _
    have h8 : PreservesColimitsOfSize.{v, v} F := preservesColimits_of_natIso e
    exact ⟨preservesFiniteLimits_of_natIso e, isLeftAdjoint_of_cocontinuous hR F⟩
  exact ⟨h1, inferInstance⟩

end Filtered

/-! ## Essential points -/

section Essential

variable {D : Type v} [SmallCategory D]

variable (D) in
/-- The fibre functors of the essential points of `D^`: the functors `D^ ⥤ Set` commuting with small
limits and colimits. -/
def IsEssentialFibre : ObjectProperty ((Dᵒᵖ ⥤ Type v) ⥤ Type v) := fun φ =>
  Nonempty (PreservesColimitsOfSize.{v, v} φ) ∧ Nonempty (PreservesLimitsOfSize.{v, v} φ)

variable (D) in
/-- The functor sending an object `d` to the fibre functor `F ↦ F(d)`. -/
def evalFunctor : Dᵒᵖ ⥤ (IsEssentialFibre D).FullSubcategory :=
  ObjectProperty.lift _ (evaluation Dᵒᵖ (Type v)) fun _ => ⟨⟨inferInstance⟩, ⟨inferInstance⟩⟩

instance [IsIdempotentComplete D] : (evalFunctor D).IsEquivalence where
  faithful := ⟨fun {_ _} _ _ h => Quiver.Hom.unop_inj
    ((evalHomEquiv _ _).injective (congrArg (fun k => k.hom) h))⟩
  full := ⟨fun {_ _} α => by
    obtain ⟨f, hf⟩ := (evalHomEquiv _ _).surjective α.hom
    exact ⟨f.op, by ext1; exact hf⟩⟩
  essSurj := ⟨fun φ => by
    obtain ⟨⟨_⟩, h⟩ := φ.property
    obtain ⟨c, ⟨e⟩⟩ := (essential_iff_eval φ.obj).1 h
    exact ⟨op c, ⟨ObjectProperty.isoMk _ e.symm⟩⟩⟩

variable (D) in
/-- ORG14LNb5gE-18411 (5:06:51) [prop] A small category `D` whose idempotents split is the category
of the essential points of `D^`: the opposite category is equivalent to that of their fibre functors
(a morphism of points `p → q` is a morphism of functors `q^* → p^*`). -/
@[buffalo "ORG14LNb5gE-18411"]
noncomputable def essentialPointsEquiv [IsIdempotentComplete D] :
    Dᵒᵖ ≌ (IsEssentialFibre D).FullSubcategory := (evalFunctor D).asEquivalence

/-- ORG14LNb5gE-18411 (5:06:51) [prop], consequence: a small category whose idempotents split is
determined, up to equivalence, by its category of presheaves. -/
@[buffalo "ORG14LNb5gE-18411"]
theorem karoubi_determined {D' : Type v} [SmallCategory D'] [IsIdempotentComplete D]
    [IsIdempotentComplete D'] : Nonempty ((Dᵒᵖ ⥤ Type v) ≌ (D'ᵒᵖ ⥤ Type v)) ↔
      Nonempty (D ≌ D') := by
  constructor
  · rintro ⟨e⟩
    let G := ((Functor.whiskeringLeft _ _ (Type v)).obj e.functor)
    have h1 : (IsEssentialFibre D).inverseImage G = IsEssentialFibre D' := by
      funext φ
      refine propext ⟨fun ⟨⟨_⟩, ⟨_⟩⟩ => ?_, fun ⟨⟨_⟩, ⟨_⟩⟩ =>
        ⟨⟨comp_preservesColimits e.functor φ⟩, ⟨comp_preservesLimits e.functor φ⟩⟩⟩
      have h2 : PreservesColimitsOfSize.{v, v} (e.functor ⋙ φ) := ‹_›
      have h3 : PreservesLimitsOfSize.{v, v} (e.functor ⋙ φ) := ‹_›
      let i : e.inverse ⋙ e.functor ⋙ φ ≅ φ := (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight e.counitIso φ ≪≫ Functor.leftUnitor φ
      have h4 : PreservesColimitsOfSize.{v, v} (e.inverse ⋙ e.functor ⋙ φ) :=
        comp_preservesColimits _ _
      have h5 : PreservesLimitsOfSize.{v, v} (e.inverse ⋙ e.functor ⋙ φ) :=
        comp_preservesLimits _ _
      exact ⟨⟨preservesColimits_of_natIso i⟩, ⟨preservesLimits_of_natIso i⟩⟩
    let H : (IsEssentialFibre D').FullSubcategory ⥤ (IsEssentialFibre D).FullSubcategory :=
      ObjectProperty.lift _ ((IsEssentialFibre D').ι ⋙ G) fun φ => by
        exact (congrFun h1 φ.obj).mpr φ.property
    have h2 : (H ⋙ (IsEssentialFibre D).ι).FullyFaithful :=
      (ObjectProperty.fullyFaithfulι _).comp (Functor.FullyFaithful.ofFullyFaithful G)
    have h3 := h2.ofCompFaithful
    have h4 : H.IsEquivalence :=
      { full := h3.full
        faithful := h3.faithful
        essSurj := ⟨fun φ => by
          let i : G.obj (e.inverse ⋙ φ.obj) ≅ φ.obj := (Functor.associator _ _ _).symm ≪≫
            Functor.isoWhiskerRight e.unitIso.symm φ.obj ≪≫ Functor.leftUnitor φ.obj
          obtain ⟨⟨_⟩, ⟨_⟩⟩ := φ.property
          exact ⟨⟨e.inverse ⋙ φ.obj, ⟨comp_preservesColimits _ _⟩, ⟨comp_preservesLimits _ _⟩⟩,
            ⟨ObjectProperty.isoMk _ i⟩⟩⟩ }
    exact ⟨((essentialPointsEquiv D).trans
      (H.asEquivalence.symm.trans (essentialPointsEquiv D').symm)).unop⟩
  · rintro ⟨e⟩
    exact ⟨e.op.congrLeft⟩

end Essential

/-- ORG14LNb5gE-9568 (2:39:28) [prop] A point of the topos of presheaves on `J₁`, which classifies
the objects, is essential if and only if the set it corresponds to is finite. -/
@[buffalo "ORG14LNb5gE-9568"]
theorem essential_iff_finite (φ : InvIm (J₁.{v}ᵒᵖ ⥤ Type v) (Type v)) :
    Nonempty (PreservesLimitsOfSize.{v, v} φ.obj) ↔
      Finite (φ.obj.obj (yoneda.obj (J₀.gen PUnit.unit))) := by
  have hφ := φ.property.2
  have hS : IsGiraudTopos (Type v) := by
    let e : Sheaf (⊥ : GrothendieckTopology (Discrete PUnit.{v + 1})) (Type v) ≌ Type v :=
      (sheafBotEquivalence (Type v)).trans
        ((Discrete.opposite PUnit.{v + 1}).congrLeft.trans Functor.equiv)
    exact isGiraudTopos_of_equivalence e (sheaf_isGiraudTopos _)
  -- the value of the evaluation at `c` on the universal object
  have key : ∀ c : J₁.{v}, Nonempty ((ev c).obj (yoneda.obj (J₀.gen PUnit.unit)) ≃ c.unop.Idx) :=
    fun c => ⟨⟨fun f => f.unop.fn (FinFam.elt _), fun s => Quiver.Hom.op ⟨fun _ => s, fun _ => rfl⟩,
      fun f => Quiver.Hom.unop_inj (FinFam.hom_ext' fun t => by
        obtain rfl : t = FinFam.elt _ := Subsingleton.elim _ _
        rfl), fun _ => rfl⟩⟩
  have : IsIdempotentComplete J₁.{v}  :=
    (Idempotents.isIdempotentComplete_iff_hasEqualizer_of_id_and_idempotent _).2
      fun _ _ _ => inferInstance
  rw [essential_iff_eval]
  constructor
  · rintro ⟨c, ⟨e⟩⟩
    obtain ⟨k⟩ := key c
    exact Finite.of_equiv _ (k.symm.trans (e.app _).symm.toEquiv)
  · intro h
    obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (φ.obj.obj (yoneda.obj (J₀.gen PUnit.unit)))
    let c : J₁.{v} := op ⟨n, fun _ => PUnit.unit⟩
    obtain ⟨k⟩ := key c
    let ψ : InvIm (J₁.{v}ᵒᵖ ⥤ Type v) (Type v) := ⟨ev c, inferInstance, inferInstance⟩
    let i : (objectClassified hS).functor.obj φ ≅ (objectClassified hS).functor.obj ψ :=
      (e.trans (Equiv.ulift.symm.trans k.symm)).toIso
    exact ⟨c, ⟨(ObjectProperty.ι _).mapIso ((objectClassified hS).functor.preimageIso i)⟩⟩

end Buffalo.Topos.Classify
