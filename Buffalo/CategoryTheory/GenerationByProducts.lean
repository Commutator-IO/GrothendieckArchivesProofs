/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.ToposSketches
public import Buffalo.CategoryTheory.ToposFreeProducts
public import Buffalo.CategoryTheory.ToposObjectSubtopoi
public import Mathlib.CategoryTheory.SingleObj
import Grothendieck.Attr

/-!
# Buffalo, topos theory: the finite products of the base objects need not generate

The kind of structure « an object `X` with an endomorphism `u` » is obtained from the kind of
structure « an object » by adding an arrow. Let `R` be its classifying topos, with the universal
object `U` and its endomorphism `u`. The object `Fix` of the fixed points of `u` is not covered by
the finite powers of `U`: there is no arrow at all from a power of `U` to `Fix`, whereas `Fix` is
not an initial object. Indeed the set of the natural numbers with the successor map has no fixed
point.

So the finite products of the base objects of an algebraic theory do not generate, in general, the
topos which represents it, and after the adjunction of an arrow the objects of the new topos are not
covered by the images of the objects of the old one. (The finite limits of diagrams made of the base
objects and of the arrows which are added do generate.)

## Main results

* `isEmpty_pow_hom_fix`, `not_generated_by_powers`: the powers of `U` do not generate `R`;
* `eq_of_app_univ`: `U` is a base object, that is, the realisations of `R` are objects with an
  additional structure;
* `not_generated_by_images`: the images of the objects of the classifying topos of the objects do
  not generate `R`.

## References

* Alexander Grothendieck, *Topos theory*, course at SUNY Buffalo, 1973.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite Buffalo.Topos.Part02

namespace Buffalo.Topos.Classify.Endo

/-- The category with one object and an arrow generated freely: the functors out of it are the
objects with an endomorphism. -/
abbrev Shape : Type := SingleObj (Multiplicative ℕ)

/-- The functor attached to an object with an endomorphism. -/
def ofEndo {E : Type*} [Category* E] (X : E) (t : X ⟶ X) : Shape ⥤ E :=
  SingleObj.functor (powersHom (End X) (End.of t))

/-- The endomorphism is the value of the functor on the generator. -/
lemma ofEndo_map {E : Type*} [Category* E] (X : E) (t : X ⟶ X) :
    (ofEndo X t).map (X := SingleObj.star _) (Y := SingleObj.star _)
      (Multiplicative.ofAdd 1 : Multiplicative ℕ) = t :=
  congrArg End.asHom (pow_one (End.of t))

/-- The classifying topos of the objects with an endomorphism (`diagramsClassified`). -/
abbrev Top : Type 1 := DiagramTopos Shape

/-- The universal object. -/
noncomputable abbrev univ : Top := (universalDiagram Shape).obj (SingleObj.star _)

/-- The universal endomorphism. -/
noncomputable abbrev univEnd : univ ⟶ univ :=
  (universalDiagram Shape).map (X := SingleObj.star _) (Y := SingleObj.star _)
    (Multiplicative.ofAdd 1 : Multiplicative ℕ)

/-- The object of the fixed points of the universal endomorphism. -/
noncomputable abbrev fix : Top := equalizer univEnd (𝟙 univ)

/-- For every object with an endomorphism of a topos, there is an inverse image functor which sends
the universal one to it. -/
lemma exists_realisation {E : Type 1} [Category.{0} E] (hE : IsGiraudTopos E) (X : E)
    (t : X ⟶ X) : ∃ F : InvIm Top E, ∃ e : F.obj.obj univ ≅ X,
      F.obj.map univEnd ≫ e.hom = e.hom ≫ t := by
  obtain ⟨F, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage
    (F := (diagramsClassified Shape hE).functor) (ofEndo X t)
  exact ⟨F, e.app (SingleObj.star _), (e.hom.naturality _).trans
    (congrArg (e.hom.app (SingleObj.star _) ≫ ·) (ofEndo_map X t))⟩

/-- A point of `fix` is a fixed point. -/
lemma exists_fixed {S : Type} {t : S ⟶ S} (F : InvIm Top Type) (e : F.obj.obj univ ≅ S)
    (he : F.obj.map univEnd ≫ e.hom = e.hom ≫ t) (x : F.obj.obj fix) : ∃ s : S, t s = s := by
  refine ⟨e.hom (F.obj.map (equalizer.ι _ _) x), ?_⟩
  have h : F.obj.map (equalizer.ι univEnd (𝟙 univ)) ≫ F.obj.map univEnd =
      F.obj.map (equalizer.ι univEnd (𝟙 univ)) := by
    rw [← F.obj.map_comp, equalizer.condition, Category.comp_id]
  refine (ConcreteCategory.congr_hom he _).symm.trans ?_
  exact congrArg e.hom (ConcreteCategory.congr_hom h x)

/-- The point of `Top` which corresponds to the natural numbers with the successor map. -/
lemma exists_succ : ∃ F : InvIm Top Type, Nonempty (F.obj.obj univ) ∧ IsEmpty (F.obj.obj fix) := by
  obtain ⟨F, e, he⟩ := exists_realisation point_isGiraudTopos ℕ (↾Nat.succ)
  exact ⟨F, ⟨e.inv 0⟩, ⟨fun x => (exists_fixed F e he x).elim fun s hs => Nat.succ_ne_self s hs⟩⟩

/-- A functor to the sets which commutes with finite products sends a finite product of objects with
nonempty values to a nonempty set. -/
lemma nonempty_of_isLimit {A : Type*} [Category* A] (F : A ⥤ Type) [PreservesFiniteLimits F]
    {ι : Type} [Finite ι] {X : ι → A} {c : Fan X} (hc : IsLimit c)
    (h : ∀ i, Nonempty (F.obj (X i))) : Nonempty (F.obj c.pt) := by
  have := Fintype.ofFinite ι
  have h1 : IsLimit (F.mapCone c) := isLimitOfPreserves F hc
  let s : Cone (Discrete.functor X ⋙ F) :=
    ⟨PUnit, Discrete.natTrans fun i => ↾fun _ => (h i.as).some⟩
  exact ⟨h1.lift s PUnit.unit⟩

/-- There is no arrow from a finite power of the universal object to the object of the fixed
points of its endomorphism. -/
theorem isEmpty_pow_hom_fix (n : ℕ) : IsEmpty ((∏ᶜ fun _ : Fin n => univ) ⟶ fix) := by
  obtain ⟨F, h, h'⟩ := exists_succ
  have := F.property.1
  exact ⟨fun f => h'.false (F.obj.map f
    (nonempty_of_isLimit F.obj (productIsProduct fun _ : Fin n => univ) fun _ => h).some)⟩

/-- The two arrows from `fix` to the sum of two copies of `fix` are distinct: the endomorphism of
the set with one element has a fixed point. -/
lemma inl_ne_inr : (coprod.inl : fix ⟶ fix ⨿ fix) ≠ coprod.inr := by
  intro h
  obtain ⟨F, e, he⟩ := exists_realisation point_isGiraudTopos PUnit (𝟙 PUnit.{1})
  have := F.property.1
  have := F.property.2
  have h1 : F.obj.map univEnd = F.obj.map (𝟙 univ) := by
    rw [F.obj.map_id, ← cancel_mono e.hom, he, Category.comp_id, Category.id_comp]
  have h2 : 𝟙 (F.obj.obj univ) ≫ F.obj.map univEnd = 𝟙 _ ≫ F.obj.map (𝟙 univ) :=
    congrArg (𝟙 _ ≫ ·) h1
  let l : F.obj.obj univ ⟶ F.obj.obj fix :=
    (isLimitForkMapOfIsLimit F.obj _ (equalizerIsEqualizer univEnd (𝟙 univ))).lift
      (Fork.ofι (𝟙 _) h2)
  let x : F.obj.obj fix := l (e.inv PUnit.unit)
  have h3 : IsColimit (F.obj.mapCocone
      (BinaryCofan.mk coprod.inl (coprod.inr : fix ⟶ fix ⨿ fix))) :=
    isColimitOfPreserves F.obj (coprodIsCoprod _ _)
  let c : Cocone (pair fix fix ⋙ F.obj) :=
    { pt := Bool
      ι := { app := fun j => ↾fun _ => WalkingPair.casesOn j.as true false
             naturality := by
              rintro ⟨i⟩ ⟨j⟩ ⟨⟨rfl⟩⟩
              rfl } }
  have h4 := ConcreteCategory.congr_hom (h3.fac c ⟨WalkingPair.left⟩) x
  have h5 := ConcreteCategory.congr_hom (h3.fac c ⟨WalkingPair.right⟩) x
  have h6 : F.obj.map (coprod.inl : fix ⟶ fix ⨿ fix) x =
    F.obj.map (coprod.inr : fix ⟶ fix ⨿ fix) x := by rw [h]
  exact Bool.noConfusion ((h4.symm.trans (congrArg (h3.desc c) h6)).trans h5)

/-- ORG14LNb5gE-7147 (1:59:07) [prop], refuted; the same example refutes one of the implications of
ORG14LNb5gE-3843 (b). Let `Top` be the topos which classifies the objects with an endomorphism, a
kind of structure on one base object. The finite powers of the universal object do not generate
it: there are two distinct arrows with the same source which have the same composites with all the
arrows from the powers of the universal object. -/
@[buffalo "ORG14LNb5gE-7147", buffalo "ORG14LNb5gE-3843"]
theorem not_generated_by_powers : ∃ (Z W : Top) (a b : Z ⟶ W), a ≠ b ∧
    ∀ (n : ℕ) (f : (∏ᶜ fun _ : Fin n => univ) ⟶ Z), f ≫ a = f ≫ b :=
  ⟨fix, fix ⨿ fix, coprod.inl, coprod.inr, inl_ne_inr, fun n f =>
    ((isEmpty_pow_hom_fix n).false f).elim⟩

/-- An object of the topos of the objects without structure whose value at a point is empty is
initial, if the value of the universal object at this point is not empty. -/
lemma isEmpty_of_isEmpty (H : (J₁ᵒᵖ ⥤ Type) ⥤ Type) [PreservesFiniteLimits H]
    (h : Nonempty (H.obj (yoneda.obj (J₀.gen PUnit.unit)))) (A : J₁ᵒᵖ ⥤ Type)
    (hA : IsEmpty (H.obj A)) (c : J₁) : IsEmpty (A.obj (op c)) := by
  refine ⟨fun a => ?_⟩
  have h1 : Nonempty (H.obj (yoneda.obj c)) :=
    nonempty_of_isLimit (yoneda ⋙ H) (J₀.isLimitIncl c) fun _ => h
  exact hA.false (H.map (yonedaEquiv.symm a) h1.some)

/-- ORG14LNb5gE-6683 (1:51:23) [prop], refuted. Let `p` be the inverse image functor, from the topos
`J₁^` which classifies the objects to the topos `Top` which classifies the objects with an
endomorphism, which corresponds to the underlying object. The images by `p` of the objects of `J₁^`
do not generate `Top`: there are two distinct arrows with the same source which have the same
composites with all the arrows from these images. -/
@[buffalo "ORG14LNb5gE-6683"]
theorem not_generated_by_images (p : InvIm (J₁ᵒᵖ ⥤ Type) Top)
    (e : p.obj.obj (yoneda.obj (J₀.gen PUnit.unit)) ≅ univ) :
    ∃ (Z W : Top) (a b : Z ⟶ W), a ≠ b ∧
      ∀ (A : J₁ᵒᵖ ⥤ Type) (f : p.obj.obj A ⟶ Z), f ≫ a = f ≫ b := by
  refine ⟨fix, fix ⨿ fix, coprod.inl, coprod.inr, inl_ne_inr, fun A f => ?_⟩
  obtain ⟨F, h, h'⟩ := exists_succ
  have := F.property.1
  have := p.property.1
  have := p.property.2
  have h1 := isEmpty_of_isEmpty (p.obj ⋙ F.obj) ⟨F.obj.map e.inv h.some⟩ A
    ⟨fun x => h'.false (F.obj.map f x)⟩
  have h2 : IsInitial A := IsInitial.ofUniqueHom
    (fun B => { app := fun c => ↾fun a => ((h1 c.unop).false a).elim
                naturality := fun c d g => ConcreteCategory.hom_ext _ _ fun a =>
                  ((h1 c.unop).false a).elim })
    fun B m => NatTrans.ext (funext fun c => ConcreteCategory.hom_ext _ _ fun a =>
      ((h1 c.unop).false a).elim)
  exact (IsInitial.isInitialObj p.obj A h2).hom_ext _ _

/-- The functor `p` of `not_generated_by_images` exists, and the topos of the objects with an
endomorphism is a topos. -/
theorem exists_underlying : IsGiraudTopos Top ∧ ∃ p : InvIm (J₁ᵒᵖ ⥤ Type) Top,
    Nonempty (p.obj.obj (yoneda.obj (J₀.gen PUnit.unit)) ≅ univ) := by
  have h : IsGiraudTopos Top := Exactness.sheaf_isGiraudTopos _
  obtain ⟨p, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage (F := (objectClassified h).functor) univ
  exact ⟨h, p, ⟨e⟩⟩

/-- The universal object is a base object: for every topos `E`, a morphism between inverse images
`Top ⥤ E` is determined by its component on the universal object. -/
theorem eq_of_app_univ {E : Type 1} [Category.{0} E] (hE : IsGiraudTopos E) {F G : InvIm Top E}
    (a b : F ⟶ G) (h : a.hom.app univ = b.hom.app univ) : a = b :=
  (diagramsClassified Shape hE).functor.map_injective
    (NatTrans.ext (funext fun x => by
      obtain rfl : x = SingleObj.star _ := Subsingleton.elim _ _
      exact h))

end Buffalo.Topos.Classify.Endo
