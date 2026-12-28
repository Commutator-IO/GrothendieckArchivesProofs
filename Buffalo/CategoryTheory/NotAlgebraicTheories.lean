/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.ToposClassifiedPoints
public import Buffalo.CategoryTheory.ToposSierpinski
public import Buffalo.CategoryTheory.ToposTorsorsBase
public import Mathlib.CategoryTheory.Idempotents.FunctorCategories
public import Mathlib.CategoryTheory.Functor.OfSequence
import Grothendieck.Attr

/-!
# Buffalo, topos theory: two notions which define no algebraic theory

* A group object acts faithfully on an object: this is not stable under inverse image by the
  morphisms of topoi (`exists_faithful_not_faithful`), so it is not the condition that some arrows,
  constructed from the action compatibly with the inverse images, are invertible
  (`faithful_not_by_inverting`). The example is in the topos of presheaves on `{0 → 1}`.
* An object is locally constant with `n` sheets, `n ≥ 2`: in the category of the models in `Set` of
  the theory represented by a topos the idempotents split, and this fails for the sets with `n`
  elements. So no topos classifies these objects, with all their morphisms
  (`locallyConstant_not_algebraic`). With the isomorphisms only, they are the torsors under the
  symmetric group.

## References

* the Buffalo lectures on topos theory (1973), video `PqCQM3Pcl6Q`, 8:18:46, 8:19:42 and 8:57:03
-/

@[expose] public section

universe v w w'

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite
open scoped MonObj Obj

namespace Buffalo.Topos.Classify

open Buffalo.Topos.Part02 Buffalo.Topos.Exactness

noncomputable section

/-! ## Faithful actions -/

section Faithful

variable {S : Type w} [Category.{v} S] [CartesianMonoidalCategory S] {G : S} [GrpObj G]

/-- The group object `G` acts faithfully on `A`: two sections of `G` which act in the same way on
all the sections of `A`, after any change of base, are equal. In a topos, this means that
`G ⟶ Aut(A)` is a monomorphism. -/
def FaithfulAction (A : ActObj G) : Prop :=
  ∀ ⦃T : S⦄ (s t : T ⟶ G), (∀ ⦃T' : S⦄ (f : T' ⟶ T) (y : T' ⟶ A.A),
    sm A (f ≫ s) y = sm A (f ≫ t) y) → s = t

lemma faithful_transl {Z : S} (h : ∀ ⦃T : S⦄ (s t : T ⟶ G), fst T Z ≫ s = fst T Z ≫ t → s = t) :
    FaithfulAction (transl (G := G) Z) := fun T s t hst => h s t <| by
  have h1 := hst (fst T Z) (lift 1 (snd T Z))
  have h2 := (sm_transl (fst T Z ≫ s) 1 (snd T Z)).symm.trans
    (h1.trans (sm_transl (fst T Z ≫ t) 1 (snd T Z)))
  simpa using congrArg (· ≫ fst G Z) h2

/-- The image by `F` of an action of `G` on `A` is a faithful action of `F(G)` on `F(A)`. -/
def FaithfulImage {X : Type w'} [Category.{v} X] [CartesianMonoidalCategory X] (F : S ⥤ X)
    [F.Monoidal] (A : ActObj G) : Prop := FaithfulAction (mapActObj F A)

lemma not_faithfulImage_transl {X : Type w'} [Category.{v} X] [CartesianMonoidalCategory X]
    (F : S ⥤ X) [F.Monoidal] {Z : S}
    (hZ : ∀ {T Y : X} (_ : T ⟶ F.obj Z) (a b : T ⟶ Y), a = b) {T : S} {t : T ⟶ G}
    (ht : F.map t ≠ F.map 1) : ¬ FaithfulImage F (transl (G := G) Z) := fun h =>
  ht (h _ _ fun _ _ y => hZ (y ≫ F.map (snd G Z)) _ _)

/-- The constant presheaf attached to a group is a group object. -/
abbrev constGrpObj {C : Type v} [SmallCategory C] (A : Type v) [Group A] :
    GrpObj ((Functor.const Cᵒᵖ).obj A) where
  one := { app := fun _ => ↾fun _ => (1 : A) }
  mul := { app := fun _ => ↾fun p : A × A => p.1 * p.2 }
  inv := { app := fun _ => ↾fun a : A => Inv.inv (α := A) a }
  one_mul := NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun x =>
    _root_.one_mul (M := A) (x : _ × A).2)
  mul_one := NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun
    (x : A × PUnit.{v + 1}) => _root_.mul_one (M := A) x.1)
  mul_assoc := NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun x =>
    _root_.mul_assoc (G := A) (x : (A × A) × A).1.1 (x : (A × A) × A).1.2 (x : (A × A) × A).2)
  left_inv := NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun x =>
    inv_mul_cancel (G := A) (x : A))
  right_inv := NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun x =>
    mul_inv_cancel (G := A) (x : A))

/-- The two elements group. -/
abbrev TwoGrp : Type v := ULift.{v} (Multiplicative (ZMod 2))

/-- X -/
abbrev evF : (Δ₁.{v}ᵒᵖ ⥤ Type v) ⥤ Type v := (evaluation _ _).obj (op Set.univ)

instance : (evF.{v}).Monoidal := .ofChosenFiniteProducts _

lemma evF_isInverseImage : IsInverseImage _ _ evF.{v} := ⟨inferInstance, inferInstance⟩

/-- The constant group object on `Δ₁`, with two elements. -/
def cstG : Δ₁.{v}ᵒᵖ ⥤ Type v := (Functor.const Δ₁.{v}ᵒᵖ).obj TwoGrp

instance : GrpObj cstG.{v} := constGrpObj TwoGrp

/-- The action of `cstG` by translations on its product with the nontrivial open subobject of the
terminal object. -/
def cstAct : ActObj cstG.{v} := transl (yoneda.obj (∅ : Δ₁.{v}))

lemma cstAct_faithful : FaithfulAction cstAct.{v} := faithful_transl fun T s t h => by
  refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun x => ?_)
  let m : op U.unop ⟶ op (∅ : Δ₁.{v}) := (homOfLE (Set.empty_subset U.unop)).op
  let a : yoneda.obj (∅ : Δ₁.{v}) ⟶ T := yonedaEquiv.symm (T.map m x)
  have h0 : a ≫ s = a ≫ t := by
    have h3 := congrArg (lift a (𝟙 _) ≫ ·) h
    simpa only [lift_fst_assoc] using h3
  have h3 : s.app (op ∅) (T.map m x) = t.app (op ∅) (T.map m x) := by
    have h4 := congrArg yonedaEquiv h0
    rw [yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply] at h4
    exact h4
  have h1 := NatTrans.naturality_apply s m x
  have h2 := NatTrans.naturality_apply t m x
  exact h1.symm.trans (h3.trans h2)

lemma cstAct_not_faithful : ¬ FaithfulImage evF.{v} cstAct :=
  not_faithfulImage_transl evF (fun {T' Y} y a b => by
    refine ConcreteCategory.hom_ext _ _ fun t => ?_
    have h2 : (Set.univ : Set PUnit.{v + 1}) ⟶ ∅ := y t
    exact absurd (leOfHom h2 (Set.mem_univ PUnit.unit)) (Set.notMem_empty _))
    (T := cstG) (t := { app := fun _ => ↾fun _ => ULift.up (Multiplicative.ofAdd (1 : ZMod 2)) })
    fun h => by
      have h2 : (ULift.up (Multiplicative.ofAdd (1 : ZMod 2)) : TwoGrp.{v}) = 1 :=
        congrArg (fun k => k (ULift.up (Multiplicative.ofAdd (1 : ZMod 2)))) h
      exact absurd (congrArg ULift.down h2) (by decide)

/-- There are a topos `E`, namely the presheaves on `{0 → 1}`, a group object `G` of `E` acting
faithfully on an object `A` of `E`, and a morphism of topoi `Set → E`, whose inverse image does not
send the action of `G` on `A` to a faithful action. -/
theorem exists_faithful_not_faithful :
    ∃ (G : Δ₁.{v}ᵒᵖ ⥤ Type v) (_ : GrpObj G) (A : ActObj G) (F : (Δ₁.{v}ᵒᵖ ⥤ Type v) ⥤ Type v)
      (_ : F.Monoidal), IsInverseImage _ _ F ∧ FaithfulAction A ∧
        ¬ FaithfulImage F A :=
  ⟨cstG, inferInstance, cstAct, evF, inferInstance, evF_isInverseImage, cstAct_faithful,
    cstAct_not_faithful⟩

/-- PqCQM3Pcl6Q-29926 (8:18:46) [cex] “`G` acts faithfully on `A`” cannot be expressed by inverting
arrows, even in a topos. Let `κ` be a family of arrows attached to the actions of the group objects
in the topoi and compatible with the inverse images by the morphisms of topoi (for instance, for a
topos `R` with a universal action, a set of arrows of `R`). Then the faithful actions are not those
for which the arrows of the family are invertible: the latter are stable under inverse image, and
the former are not (`exists_faithful_not_faithful`). -/
@[buffalo "PqCQM3Pcl6Q-29926"]
theorem faithful_not_by_inverting {I : Type*}
    (κ : ∀ (E : Type (v + 1)) [Category.{v} E] [CartesianMonoidalCategory E] (G : E) [GrpObj G],
      ActObj G → I → Arrow E)
    (hκ : ∀ (E E' : Type (v + 1)) [Category.{v} E] [CartesianMonoidalCategory E] [Category.{v} E']
      [CartesianMonoidalCategory E'] (F : E ⥤ E') [F.Monoidal], IsInverseImage _ _ F →
      ∀ (G : E) [GrpObj G] (A : ActObj G) (i : I),
        Nonempty (F.mapArrow.obj (κ E G A i) ≅ κ E' (F.obj G) (mapActObj F A) i)) :
    ¬ ∀ (E : Type (v + 1)) [Category.{v} E] [CartesianMonoidalCategory E], IsGiraudTopos E →
      ∀ (G : E) [GrpObj G] (A : ActObj G), FaithfulAction A ↔ ∀ i, IsIso (κ E G A i).hom := by
  intro H
  obtain ⟨G, _, A, F, _, hF, h1, h2⟩ := exists_faithful_not_faithful.{v}
  have hR : IsGiraudTopos (Δ₁.{v}ᵒᵖ ⥤ Type v) :=
    isGiraudTopos_of_equivalence (sheafBotEquivalence (Type v)) (sheaf_isGiraudTopos _)
  refine h2 ((H (Type v) point_isGiraudTopos (F.obj G) (mapActObj F A)).2 fun i => ?_)
  have h3 : IsIso (κ _ G A i).hom := (H _ hR G A).1 h1 i
  obtain ⟨e⟩ := hκ _ _ F hF G A i
  have h4 : IsIso (F.mapArrow.obj (κ _ G A i)).hom := inferInstanceAs (IsIso (F.map _))
  exact ((MorphismProperty.isomorphisms _).arrow_iso_iff e).1 h4

end Faithful

/-! ## Locally constant objects -/

section LocallyConstant

/-- In a category with sequential colimits, the idempotents split. -/
theorem isIdempotentComplete_of_sequential (D : Type w) [Category.{w'} D]
    [HasColimitsOfShape ℕ D] : IsIdempotentComplete D := by
  refine ⟨fun X p hp => ?_⟩
  let K : ℕ ⥤ D := Functor.ofSequence (X := fun _ => X) fun _ => p
  have hK : ∀ n : ℕ, K.map (homOfLE n.le_succ) = p := fun n =>
    Functor.ofSequence_map_homOfLE_succ _ n
  have h1 : ∀ n, p ≫ colimit.ι K (n + 1) = colimit.ι K n := fun n => by
    have h := colimit.w K (homOfLE n.le_succ)
    rwa [hK] at h
  have h2 : ∀ n, p ≫ colimit.ι K n = colimit.ι K n := fun n => by
    rw [← h1 n, ← Category.assoc, hp]
  have h3 : ∀ n, colimit.ι K n = colimit.ι K 0 := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => rw [← h2, h1, ih]
  let c : Cocone K :=
    { pt := X
      «ι» := NatTrans.ofSequence (fun _ => p) fun n => by
        rw [hK]
        change p ≫ p = p ≫ 𝟙 X
        rw [hp, Category.comp_id] }
  refine ⟨colimit K, colimit.desc K c, colimit.ι K 0, ?_, colimit.ι_desc c 0⟩
  refine colimit.hom_ext fun n => ?_
  rw [colimit.ι_desc_assoc, Category.comp_id, h3 n]
  exact h2 0

/-- In the category of the inverse images `R ⥤ E`, for two topoi `R` and `E`, the idempotents
split. -/
theorem invIm_isIdempotentComplete {R : Type w} [Category.{v} R] (hR : IsGiraudTopos R)
    {E : Type w'} [Category.{v} E] (hE : IsGiraudTopos E) : IsIdempotentComplete (InvIm R E) := by
  have : IsFiltered (AsSmall.{v} ℕ) := IsFiltered.of_equivalence AsSmall.equiv
  have := (filteredColimits_invIm hR hE (AsSmall.{v} ℕ)).2
  have : HasColimitsOfShape ℕ (InvIm R E) :=
    hasColimitsOfShape_of_equivalence AsSmall.equiv.symm
  exact isIdempotentComplete_of_sequential _

/-- The objects of `E` which are locally isomorphic to the constant object with `n` elements: they
become isomorphic to it over some `U` covering the terminal object. -/
def LocallyConst (n : ℕ) (E : Type w) [Category.{v} E] [HasFiniteLimits E]
    [HasFiniteCoproducts E] : ObjectProperty E := fun X =>
  ∃ U : E, Epi (terminal.from U) ∧
    Nonempty ((Over.star U).obj X ≅ (Over.star U).obj (∐ fun _ : Fin n => ⊤_ E))

lemma locallyConst_type_iff (n : ℕ) (X : Type v) :
    LocallyConst n (Type v) X ↔ Nonempty (X ≃ Fin n) := by
  let I : Type v := ∐ fun _ : Fin n => ⊤_ (Type v)
  have e : I ≃ Fin n := (Types.coproductIso fun _ : Fin n => ⊤_ (Type v)).toEquiv.trans
    ((Equiv.sigmaCongrRight fun _ => Types.terminalIso.toEquiv).trans
      (Equiv.sigmaPUnit (Fin n)))
  constructor
  · rintro ⟨U, hU, ⟨i⟩⟩
    obtain ⟨u, -⟩ := (epi_iff_surjective _).1 hU (terminal.from PUnit.{v + 1} PUnit.unit)
    let A : Over U := Over.mk (↾fun _ : PUnit.{v + 1} => u)
    let q : ∀ Y : Type v, Y ≃ (A ⟶ (Over.star U).obj Y) := fun Y =>
      (Equiv.punitArrowEquiv Y).symm.trans
        (TypeCat.homEquiv.symm.trans ((Over.forgetAdjStar U).homEquiv A Y))
    exact ⟨(q X).trans (i.homToEquiv.trans ((q I).symm.trans e))⟩
  · rintro ⟨f⟩
    refine ⟨⊤_ _, ?_, ⟨(Over.star _).mapIso (f.trans e.symm).toIso⟩⟩
    rw [terminal.hom_ext (terminal.from _) (𝟙 (⊤_ (Type v)))]
    infer_instance

/-- PqCQM3Pcl6Q-32223 (8:57:03) [cex] The notion of an object locally isomorphic to the constant
object with `n` elements makes sense in every topos (`LocallyConst`), but for `n ≥ 2` it defines no
algebraic theory: there is no topos `R` representing it, that is such that the category of the
inverse images `R ⥤ E` is equivalent, for every topos `E`, to that of these objects of `E` with all
their morphisms. Already for `E = Set`: the idempotents of `InvIm R E` split, but not those of the
category of the sets with `n` elements. -/
@[buffalo "PqCQM3Pcl6Q-32223"]
theorem locallyConstant_not_algebraic {n : ℕ} (hn : 2 ≤ n) {R : Type w} [Category.{v} R]
    (hR : IsGiraudTopos R) :
    IsEmpty (InvIm R (Type v) ≌ (LocallyConst n (Type v)).FullSubcategory) := by
  refine ⟨fun e => ?_⟩
  have h1 := invIm_isIdempotentComplete hR point_isGiraudTopos.{v}
  have h2 : IsIdempotentComplete (LocallyConst n (Type v)).FullSubcategory :=
    (Idempotents.isIdempotentComplete_iff_of_equivalence e).1 h1
  let X : (LocallyConst n (Type v)).FullSubcategory :=
    ⟨ULift.{v} (Fin n), (locallyConst_type_iff n _).2 ⟨Equiv.ulift⟩⟩
  let z : ULift.{v} (Fin n) := ⟨⟨0, by omega⟩⟩
  let p : X ⟶ X := ObjectProperty.homMk (↾fun _ => z)
  obtain ⟨Y, i, r, hir, hri⟩ := h2.idempotents_split X p (ObjectProperty.hom_ext _ rfl)
  obtain ⟨f⟩ := (locallyConst_type_iff n Y.obj).1 Y.property
  have h3 : ∀ y : Y.obj, r.hom (i.hom y) = y := fun y => congrArg (fun k => k.hom y) hir
  have h4 : ∀ x : ULift.{v} (Fin n), i.hom (r.hom x) = z := fun x =>
    congrArg (fun k => k.hom x) hri
  have h5 : ∀ y y' : Y.obj, y = y' := fun y y' => by
    have h6 := (congrArg r.hom ((h4 (i.hom y)).trans (h4 (i.hom y')).symm))
    rwa [h3, h3, h3, h3] at h6
  have h7 := congrArg f (h5 (f.symm ⟨0, by omega⟩) (f.symm ⟨1, by omega⟩))
  simp at h7

/-- PqCQM3Pcl6Q-29982 (8:19:42) [cex] For `n ≥ 2`, the theory of the objects of a topos which are
locally constant with `n` sheets is not algebraic: no topos `R` represents it. In particular it
cannot be obtained from the theory represented by a topos by inverting a set of arrows, since such
a theory is represented by a topos. -/
@[buffalo "PqCQM3Pcl6Q-29982"]
theorem locallyConstant_not_representable {n : ℕ} (hn : 2 ≤ n) :
    ¬ ∃ (R : Type (v + 1)) (_ : Category.{v} R), IsGiraudTopos R ∧
      ∀ (E : Type (v + 1)) [Category.{v} E] [HasFiniteLimits E] [HasFiniteCoproducts E],
        IsGiraudTopos E → Nonempty (InvIm R E ≌ (LocallyConst n E).FullSubcategory) := by
  rintro ⟨R, _, hR, h⟩
  obtain ⟨e⟩ := h (Type v) point_isGiraudTopos
  exact (locallyConstant_not_algebraic hn hR).false e

end LocallyConstant


end

end Buffalo.Topos.Classify
