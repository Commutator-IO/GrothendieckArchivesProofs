/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.BicategoryYoneda
public import Buffalo.CategoryTheory.ToposPart04b
import Grothendieck.Attr

/-!
# Buffalo, topos theory: algebraic theories as pseudofunctors

`D = (D', D'')` is a pair of families of diagram types and `η` a set of exactness properties. We
define the bicategory `CatD D η` of the categories having the limits of type `D'` and the colimits
of type `D''` and satisfying `η`, with the functors commuting with these limits and colimits, and
the algebraic theories relative to `D` as the pseudofunctors `CatD D η → Cat`.

## Main results

* `CatD`, `Theory`, `Representation`: the definitions;
* `yoneda_theory`: if `R` represents `T`, then `Hom(T, T') ≌ T'(R)`;
* `constructionsEquiv`: if `R` represents `T`, the constructions on `T` are the objects of `R`;
* `HasBaseObjects`, `faithful_iff_generates`: theories with base objects;
* `powRepresentation`: `C ↦ C^I` is represented by a `D`-envelope of the discrete category `I`;
* `addArrows`: the theory obtained by adding arrows.

## Implementation notes

The categories of `CatD D η` are small relative to a universe `w` (objects and arrows in `Type w`),
so that the categories `Hom_D(R, C)` and `C` are values of pseudofunctors to the same `Cat.{w, w}`.

## References

* the Buffalo lectures on topos theory (1973), video `PqCQM3Pcl6Q`, 6:44:44–8:20:37
-/

@[expose] public section

universe w

open CategoryTheory Limits Bicategory Pseudofunctor StrongTrans

namespace Buffalo.Topos.Theories

open Buffalo.Topos.Part04 Buffalo.Bicat

/-! ## The bicategory `Cat_D` -/

section CatD

variable (D : DSpec) (η : Set ExactnessProperty)

lemma isDFunctor_id (A : Type*) [Category* A] : IsDFunctor D (𝟭 A) :=
  ⟨fun _ => inferInstance, fun _ => inferInstance⟩

/-- PqCQM3Pcl6Q-24284 (6:44:44) [def] The categories of the class considered: those having the
limits of type `D'` and the colimits of type `D''`, and satisfying the exactness properties of
`η`. -/
structure CatD where
  /-- The underlying category. -/
  carrier : Cat.{w, w}
  /-- The limits, the colimits and the exactness properties. -/
  has : InCatDEta D η carrier

variable {D η}

/-- `Hom_D(A, B)`: the functors commuting with the `D`-limits and the `D`-colimits, with all the
natural transformations. -/
abbrev DFun (A B : CatD.{w} D η) : Type w :=
  ObjectProperty.FullSubcategory fun F : A.carrier ⥤ B.carrier => IsDFunctor D F

/-- PqCQM3Pcl6Q-27374 (7:36:14) [def] The 2-category `Cat_D`. -/
@[buffalo "PqCQM3Pcl6Q-27374"]
instance : Bicategory (CatD.{w} D η) where
  Hom A B := DFun A B
  id A := ⟨𝟭 _, isDFunctor_id D _⟩
  comp F G := ⟨F.obj ⋙ G.obj, F.property.comp D G.property⟩
  homCategory A B := inferInstanceAs (Category (DFun A B))
  whiskerLeft F _ _ α := ObjectProperty.homMk (Functor.whiskerLeft F.obj α.hom)
  whiskerRight α G := ObjectProperty.homMk (Functor.whiskerRight α.hom G.obj)
  associator F G H := ObjectProperty.isoMk _ (Functor.associator F.obj G.obj H.obj)
  leftUnitor F := ObjectProperty.isoMk _ F.obj.leftUnitor
  rightUnitor F := ObjectProperty.isoMk _ F.obj.rightUnitor

/-- PqCQM3Pcl6Q-27374 (7:36:14) [def] An algebraic theory relative to `D`: a pseudofunctor
`C ↦ T(C)` from `Cat_D` to `Cat`, `T(C)` being the category of the realisations of `T` in `C`. -/
@[buffalo "PqCQM3Pcl6Q-27374", buffalo "PqCQM3Pcl6Q-24284"]
abbrev Theory (D : DSpec) (η : Set ExactnessProperty) := CatD.{w} D η ⥤ᵖ Cat.{w, w}

/-- PqCQM3Pcl6Q-27699 (7:41:39) [def] The theories, the morphisms of theories (families of functors
`T(C) → T'(C)` compatible, up to coherent isomorphism, with the transition functors) and the
transformations between these (the modifications) form a 2-category. -/
@[buffalo "PqCQM3Pcl6Q-27699", instance_reducible]
def theoryBicategory (D : DSpec) (η : Set ExactnessProperty) : Bicategory (Theory.{w} D η) :=
  inferInstance

/-! ## Representable theories -/

/-- PqCQM3Pcl6Q-27523 (7:38:43) [def] `R` represents the theory `T`: an equivalence, in the
2-category of theories, between `C ↦ Hom_D(R, C)` and `T`. -/
@[buffalo "PqCQM3Pcl6Q-27523"]
abbrev Representation (T : Theory.{w} D η) (R : CatD.{w} D η) :=
  Bicategory.Equivalence (corep R) T

/-- To represent `T` it is enough to give a morphism of theories which is, for every `C`, an
equivalence of categories `Hom_D(R, C) → T(C)`. -/
noncomputable def Representation.ofPointwise {T : Theory.{w} D η} {R : CatD.{w} D η}
    (α : corep R ⟶ T) (h : ∀ C, (α.app C).toFunctor.IsEquivalence) : Representation T R :=
  ptwEquivalence α h

/-- The components of an equivalence of theories are equivalences of categories. -/
lemma isEquivalence_app {T T' : Theory.{w} D η} (e : Bicategory.Equivalence T T')
    (C : CatD.{w} D η) : (e.hom.app C).toFunctor.IsEquivalence := by
  let u : 𝟭 (T.obj C) ≅ (e.hom.app C).toFunctor ⋙ (e.inv.app C).toFunctor :=
    { hom := (e.unit.hom.as.app C).toNatTrans
      inv := (e.unit.inv.as.app C).toNatTrans
      hom_inv_id := congrArg (fun k => (k.as.app C).toNatTrans) e.unit.hom_inv_id
      inv_hom_id := congrArg (fun k => (k.as.app C).toNatTrans) e.unit.inv_hom_id }
  let c : (e.inv.app C).toFunctor ⋙ (e.hom.app C).toFunctor ≅ 𝟭 (T'.obj C) :=
    { hom := (e.counit.hom.as.app C).toNatTrans
      inv := (e.counit.inv.as.app C).toNatTrans
      hom_inv_id := congrArg (fun k => (k.as.app C).toNatTrans) e.counit.hom_inv_id
      inv_hom_id := congrArg (fun k => (k.as.app C).toNatTrans) e.counit.inv_hom_id }
  exact (CategoryTheory.Equivalence.mk _ _ u c).isEquivalence_functor

section Representation

variable {T : Theory.{w} D η} {R : CatD.{w} D η} (e : Representation T R)

/-- PqCQM3Pcl6Q-27523 (7:38:43) [def] The universal realisation of `T`, in `R`. -/
@[buffalo "PqCQM3Pcl6Q-27523"]
def universal : T.obj R := (evId T R).obj e.hom

/-- The functor `Hom_D(R, C) → T(C)`, `φ ↦ T(φ)(universal)`. -/
def realise (x : T.obj R) (C : CatD.{w} D η) : (R ⟶ C) ⥤ T.obj C :=
  ((ofElt T x).app C).toFunctor

/-- PqCQM3Pcl6Q-27523 (7:38:43) [def] If `R` represents `T`, `φ ↦ T(φ)(u)`, for `u` the universal
realisation, is an equivalence from `Hom_D(R, C)` to `T(C)`. -/
@[buffalo "PqCQM3Pcl6Q-27523"]
theorem universal_isEquivalence (C : CatD.{w} D η) :
    (realise (universal e) C).IsEquivalence := by
  have h := isEquivalence_app e C
  let u : (e.hom.app C).toFunctor ≅ ((ofElt T (universal e)).app C).toFunctor :=
    { hom := ((unitIso e.hom).hom.as.app C).toNatTrans
      inv := ((unitIso e.hom).inv.as.app C).toNatTrans
      hom_inv_id := congrArg (fun k => (k.as.app C).toNatTrans) (unitIso e.hom).hom_inv_id
      inv_hom_id := congrArg (fun k => (k.as.app C).toNatTrans) (unitIso e.hom).inv_hom_id }
  exact @Functor.isEquivalence_of_iso _ _ _ _ _ _ u h

/-- PqCQM3Pcl6Q-27523 (7:38:43) [def] Every realisation of `T` in `C` is the image of the universal
one by a `D`-functor `R → C`, unique up to a unique isomorphism compatible with the
identifications. -/
@[buffalo "PqCQM3Pcl6Q-27523"]
theorem exists_realise (C : CatD.{w} D η) (x : T.obj C) :
    ∃ φ : R ⟶ C, Nonempty ((T.map φ).toFunctor.obj (universal e) ≅ x) ∧
      ∀ (ψ : R ⟶ C) (α : (T.map φ).toFunctor.obj (universal e) ≅
        (T.map ψ).toFunctor.obj (universal e)),
        ∃! β : φ ≅ ψ, (T.map₂ β.hom).toNatTrans.app (universal e) = α.hom := by
  have h := universal_isEquivalence e C
  refine ⟨(realise (universal e) C).objPreimage x,
    ⟨(realise (universal e) C).objObjPreimageIso x⟩, fun ψ α =>
      ⟨(realise (universal e) C).preimageIso α, ?_, fun β hβ => ?_⟩⟩
  · exact (realise (universal e) C).map_preimage α.hom
  · refine Iso.ext ((realise (universal e) C).map_injective ?_)
    exact Eq.trans hβ ((realise (universal e) C).map_preimage α.hom).symm

/-- Composition with an equivalence is an equivalence. -/
noncomputable def precompEquivalence {T T' : Theory.{w} D η} (e : Bicategory.Equivalence T T')
    (S : Theory.{w} D η) : CategoryTheory.Equivalence (T' ⟶ S) (T ⟶ S) :=
  CategoryTheory.Equivalence.mk (precomp S e.hom) (precomp S e.inv)
    (NatIso.ofComponents (fun α => (λ_ α).symm ≪≫ whiskerRightIso e.counit.symm α ≪≫ α_ _ _ _)
      fun {α β} f => by
        change f ≫ (λ_ β).inv ≫ e.counit.inv ▷ β ≫ (α_ _ _ _).hom =
          ((λ_ α).inv ≫ e.counit.inv ▷ α ≫ (α_ _ _ _).hom) ≫ e.inv ◁ e.hom ◁ f
        rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, associator_naturality_right,
          Category.assoc, Category.assoc])
    (NatIso.ofComponents (fun α => (α_ _ _ _).symm ≪≫ whiskerRightIso e.unit.symm α ≪≫ λ_ α)
      fun {α β} f => by
        change e.hom ◁ e.inv ◁ f ≫ (α_ _ _ _).inv ≫ e.unit.inv ▷ β ≫ (λ_ β).hom =
          ((α_ _ _ _).inv ≫ e.unit.inv ▷ α ≫ (λ_ α).hom) ≫ f
        rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc, leftUnitor_naturality,
          Category.assoc, Category.assoc])

/-- PqCQM3Pcl6Q-27813 (7:43:33) [prop] (Yoneda) If `T` is represented by `R`, then
`Hom(T, T') ≌ T'(R)` for every theory `T'`. -/
@[buffalo "PqCQM3Pcl6Q-27813"]
noncomputable def yoneda_theory (T' : Theory.{w} D η) :
    CategoryTheory.Equivalence (T ⟶ T') (T'.obj R) :=
  (precompEquivalence e T').trans (yonedaEquivalence T')

/-- The equivalence sends a morphism of theories `α` to the image by `α` of the universal
realisation. -/
theorem yoneda_theory_obj (T' : Theory.{w} D η) (α : T ⟶ T') :
    (yoneda_theory e T').functor.obj α = (α.app R).toFunctor.obj (universal e) := rfl

end Representation

/-! ## Constructions -/

section Aux

variable {K : Type*} [Category* K] {a b : K}

lemma aux₁ (p : a ⟶ b) : p = 𝟙 _ ≫ p ≫ 𝟙 _ := by simp

lemma aux₂ {K' : Type*} [Category* K'] (F : K ⥤ K') :
    𝟙 (F.obj a) = 𝟙 _ ≫ F.map (𝟙 a) ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ := by simp

lemma aux₃ {K' : Type*} [Category* K'] (F : K ⥤ K') :
    𝟙 (F.obj a) = 𝟙 _ ≫ F.map (𝟙 a) ≫ 𝟙 _ := by simp

end Aux

variable (D η) in
/-- PqCQM3Pcl6Q-27874 (7:44:34) [def] The identity theory `τ(C) = C`. -/
@[buffalo "PqCQM3Pcl6Q-27874"]
def tau : Theory.{w} D η where
  obj C := C.carrier
  map F := F.obj.toCatHom
  map₂ α := α.hom.toCatHom₂
  mapId _ := Iso.refl _
  mapComp _ _ := Iso.refl _
  map₂_whisker_left F _ _ α := cat_ext fun x => aux₁ (α.hom.app (F.obj.obj x))
  map₂_whisker_right α G := cat_ext fun x => aux₁ (G.obj.map (α.hom.app x))
  map₂_associator _ _ H := cat_ext fun _ => aux₂ H.obj
  map₂_left_unitor F := cat_ext fun _ => aux₃ F.obj
  map₂_right_unitor F := cat_ext fun x => aux₁ (𝟙 (F.obj.obj x))

/-- PqCQM3Pcl6Q-27874 (7:44:34) [def] The constructions on the theory `T`: the morphisms of theories
`T → τ`. -/
@[buffalo "PqCQM3Pcl6Q-27874"]
abbrev Construction (T : Theory.{w} D η) := T ⟶ tau D η

/-- PqCQM3Pcl6Q-27874 (7:44:34) [prop] If `T` is represented by `R`, the category of the
constructions on `T` is equivalent to `R`. -/
@[buffalo "PqCQM3Pcl6Q-27874"]
noncomputable def constructionsEquiv {T : Theory.{w} D η} {R : CatD.{w} D η}
    (e : Representation T R) : CategoryTheory.Equivalence (Construction T) R.carrier :=
  yoneda_theory e (tau D η)

/-! ## Base objects -/

variable (D η) in
/-- PqCQM3Pcl6Q-28756 (7:59:16) [def] The theory `τ^I`, `τ^I(C) = C^I`. -/
@[buffalo "PqCQM3Pcl6Q-28756"]
def tauPow (I : Type w) : Theory.{w} D η where
  obj C := Cat.of (I → C.carrier)
  map F := (Functor.pi fun _ : I => F.obj).toCatHom
  map₂ α := NatTrans.toCatHom₂ (NatTrans.pi fun _ : I => α.hom)
  mapId _ := Cat.Hom.isoMk (Iso.refl _)
  mapComp _ _ := Cat.Hom.isoMk (Iso.refl _)
  map₂_whisker_left F _ _ α := cat_ext fun x => funext fun i => aux₁ (α.hom.app (F.obj.obj (x i)))
  map₂_whisker_right α G := cat_ext fun x => funext fun i => aux₁ (G.obj.map (α.hom.app (x i)))
  map₂_associator _ _ H := cat_ext fun _ => funext fun _ => aux₂ H.obj
  map₂_left_unitor F := cat_ext fun _ => funext fun _ => aux₃ F.obj
  map₂_right_unitor F := cat_ext fun x => funext fun i => aux₁ (𝟙 (F.obj.obj (x i)))

/-- A morphism of theories is faithful if its components are faithful functors. -/
def IsFaithful {T T' : Theory.{w} D η} (α : T ⟶ T') : Prop :=
  ∀ C, (α.app C).toFunctor.Faithful

/-- PqCQM3Pcl6Q-28756 (7:59:16) [def] `T` has base objects indexed by `I` if there is a faithful
morphism of theories `T → τ^I`. -/
@[buffalo "PqCQM3Pcl6Q-28756"]
def HasBaseObjects (T : Theory.{w} D η) (I : Type w) : Prop :=
  ∃ α : T ⟶ tauPow D η I, IsFaithful α

/-- The functor `Hom_D(R, C) → C^I`, `φ ↦ (φ(R_i))`. -/
def evalFamily {R : CatD.{w} D η} {I : Type w} (r : I → R.carrier) (C : CatD.{w} D η) :
    (R ⟶ C) ⥤ (I → C.carrier) where
  obj φ i := φ.obj.obj (r i)
  map α i := α.hom.app (r i)

/-- PqCQM3Pcl6Q-29002 (8:03:22) [prop] The family `(R_i)` `D`-generates `R` if, for all `C`, the
functor `Hom_D(R, C) → C^I` is faithful. -/
@[buffalo "PqCQM3Pcl6Q-29002"]
def Generates {R : CatD.{w} D η} {I : Type w} (r : I → R.carrier) : Prop :=
  ∀ C : CatD.{w} D η, (evalFamily r C).Faithful

/-- PqCQM3Pcl6Q-29002 (8:03:22) [prop] If `T` is represented by `R`, the morphisms `T → τ^I`
correspond to the families `(R_i)` of objects of `R`. -/
@[buffalo "PqCQM3Pcl6Q-29002"]
noncomputable def powEquiv {T : Theory.{w} D η} {R : CatD.{w} D η}
    (e : Representation T R) (I : Type w) :
    CategoryTheory.Equivalence (T ⟶ tauPow D η I) (I → R.carrier) :=
  yoneda_theory e (tauPow D η I)

/-- PqCQM3Pcl6Q-29002 (8:03:22) [prop] ... and the morphism `T → τ^I` is faithful if and only if the
corresponding family `D`-generates `R`. -/
@[buffalo "PqCQM3Pcl6Q-29002"]
theorem faithful_iff_generates {T : Theory.{w} D η} {R : CatD.{w} D η} (e : Representation T R)
    {I : Type w} (α : T ⟶ tauPow D η I) :
    IsFaithful α ↔ Generates ((powEquiv e I).functor.obj α) := by
  refine forall_congr' fun C => ?_
  have h := isEquivalence_app e C
  let β : corep R ⟶ tauPow D η I := e.hom ≫ α
  let u : (e.hom.app C).toFunctor ⋙ (α.app C).toFunctor ≅
      evalFamily ((powEquiv e I).functor.obj α) C :=
    { hom := ((unitIso β).hom.as.app C).toNatTrans
      inv := ((unitIso β).inv.as.app C).toNatTrans
      hom_inv_id := congrArg (fun k => (k.as.app C).toNatTrans) (unitIso β).hom_inv_id
      inv_hom_id := congrArg (fun k => (k.as.app C).toNatTrans) (unitIso β).inv_hom_id }
  constructor
  · intro h1
    exact @Functor.Faithful.of_iso _ _ _ _ _ _
      (@Functor.Faithful.comp _ _ _ _ _ _ _ _ h.faithful h1) u
  · intro h1
    have h2 : ((e.hom.app C).toFunctor ⋙ (α.app C).toFunctor).Faithful :=
      @Functor.Faithful.of_iso _ _ _ _ _ _ h1 u.symm
    let v : (e.hom.app C).toFunctor.inv ⋙ (e.hom.app C).toFunctor ⋙ (α.app C).toFunctor ≅
        (α.app C).toFunctor := (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (e.hom.app C).toFunctor.asEquivalence.counitIso _ ≪≫
        Functor.leftUnitor _
    exact @Functor.Faithful.of_iso _ _ _ _ _ _
      (@Functor.Faithful.comp _ _ _ _ _ _ _ _ inferInstance h2) v

/-! ## Two rules -/

/-- PqCQM3Pcl6Q-29464 (8:11:04) [def] Rule 1 (empty structure): the theory `C ↦ C^I` is represented
by a `D`-envelope `E` of the discrete category `I`, that is an object `E` of `Cat_D` with a family
`(j_i)` of objects such that, for all `C`, every functor `I → C` extends to a `D`-functor
`E → C`, with bijectivity on the natural transformations. (The existence of the envelope is an
hypothesis.) -/
@[buffalo "PqCQM3Pcl6Q-29464"]
noncomputable def powRepresentation {I : Type w} {E : CatD.{w} D η} (j : Discrete I ⥤ E.carrier)
    (hj : ∀ C : CatD.{w} D η, IsDEnvelopeFor D j C.carrier) :
    Representation (tauPow D η I) E :=
  Representation.ofPointwise (ofElt (tauPow D η I) fun i => j.obj ⟨i⟩) fun C => by
    let F : (E ⟶ C) ⥤ (I → C.carrier) := evalFamily (fun i => j.obj ⟨i⟩) C
    have h1 : F.Faithful := ⟨fun {φ ψ} a b hab => by
      refine ObjectProperty.hom_ext _ (((hj C).ff φ.obj ψ.obj φ.property ψ.property).1 ?_)
      ext ⟨i⟩
      exact congrFun hab i⟩
    have h2 : F.Full := ⟨fun {φ ψ} k => by
      obtain ⟨t, ht⟩ := ((hj C).ff φ.obj ψ.obj φ.property ψ.property).2
        (Discrete.natTrans fun ⟨i⟩ => k i)
      exact ⟨ObjectProperty.homMk t, funext fun i => NatTrans.congr_app ht ⟨i⟩⟩⟩
    have h3 : F.EssSurj := ⟨fun c => by
      obtain ⟨φ, hφ, ⟨a⟩⟩ := (hj C).ess (Discrete.functor c)
      exact ⟨⟨φ, hφ⟩, ⟨CategoryTheory.Pi.isoMk fun i => a.app ⟨i⟩⟩⟩⟩
    have h4 : F.IsEquivalence := { }
    exact h4

/-- PqCQM3Pcl6Q-30037 (8:20:37) [def] Rule 3 (adding arrows): the objects of `T'(C)`, for `R`
representing `T` and `H` a set with two maps `s, t : H → Ob R`: the `D`-functors `ψ : R → C`
(the realisations of `T`) with, for each `h ∈ H`, an arrow `β(h) : ψ(s(h)) → ψ(t(h))`. -/
@[buffalo "PqCQM3Pcl6Q-30037"]
structure AddArrows {R : CatD.{w} D η} {H : Type w} (s t : H → R.carrier) (C : CatD.{w} D η) :
    Type w where
  /-- The realisation of `T`. -/
  real : R ⟶ C
  /-- The new arrows. -/
  arr (h : H) : real.obj.obj (s h) ⟶ real.obj.obj (t h)

namespace AddArrows

variable {R : CatD.{w} D η} {H : Type w} {s t : H → R.carrier}

/-- The morphisms: those of realisations of `T` compatible with the new arrows. -/
@[ext]
structure Hom {C : CatD.{w} D η} (x y : AddArrows s t C) : Type w where
  /-- The morphism of realisations of `T`. -/
  hom : x.real ⟶ y.real
  /-- The compatibility with the new arrows. -/
  comm (h : H) : x.arr h ≫ hom.hom.app (t h) = hom.hom.app (s h) ≫ y.arr h

instance (C : CatD.{w} D η) : Category (AddArrows s t C) where
  Hom x y := Hom x y
  id x := ⟨𝟙 _, fun h => (Category.comp_id _).trans (Category.id_comp _).symm⟩
  comp {x y z} a b := ⟨a.hom ≫ b.hom, fun h => by
    change x.arr h ≫ a.hom.hom.app _ ≫ b.hom.hom.app _ =
      (a.hom.hom.app _ ≫ b.hom.hom.app _) ≫ z.arr h
    rw [reassoc_of% a.comm, b.comm, Category.assoc]⟩
  id_comp a := Hom.ext (Category.id_comp a.hom)
  comp_id a := Hom.ext (Category.comp_id a.hom)
  assoc a b c := Hom.ext (Category.assoc a.hom b.hom c.hom)

lemma hom_ext {C : CatD.{w} D η} {x y : AddArrows s t C} {a b : x ⟶ y}
    (h : ∀ r, a.hom.hom.app r = b.hom.hom.app r) : a = b :=
  Hom.ext (ObjectProperty.hom_ext _ (NatTrans.ext (funext h)))

/-- The image of a realisation by a `D`-functor. -/
def mapFunctor {C C' : CatD.{w} D η} (F : C ⟶ C') : AddArrows s t C ⥤ AddArrows s t C' where
  obj x := ⟨x.real ≫ F, fun h => F.obj.map (x.arr h)⟩
  map {x y} a := ⟨a.hom ▷ F, fun h => by
    change F.obj.map (x.arr h) ≫ F.obj.map (a.hom.hom.app _) =
      F.obj.map (a.hom.hom.app _) ≫ F.obj.map (y.arr h)
    rw [← Functor.map_comp, ← Functor.map_comp, a.comm]⟩
  map_id x := hom_ext fun r => F.obj.map_id _
  map_comp a b := hom_ext fun r => F.obj.map_comp _ _

end AddArrows

/-- PqCQM3Pcl6Q-30037 (8:20:37) [def] Rule 3 (adding arrows): the theory `T'`. -/
@[buffalo "PqCQM3Pcl6Q-30037"]
def addArrows {R : CatD.{w} D η} {H : Type w} (s t : H → R.carrier) : Theory.{w} D η where
  obj C := Cat.of (AddArrows s t C)
  map F := (AddArrows.mapFunctor F).toCatHom
  map₂ α := NatTrans.toCatHom₂
    { app := fun x => ⟨x.real ◁ α, fun h => α.hom.naturality (x.arr h)⟩
      naturality := fun _ _ a => AddArrows.hom_ext fun r => α.hom.naturality (a.hom.hom.app r) }
  map₂_id _ := cat_ext fun _ => AddArrows.hom_ext fun _ => rfl
  map₂_comp _ _ := cat_ext fun _ => AddArrows.hom_ext fun _ => rfl
  mapId _ := Cat.Hom.isoMk (NatIso.ofComponents (fun x =>
    { hom := ⟨(ρ_ x.real).hom, fun _ => (Category.comp_id _).trans (Category.id_comp _).symm⟩
      inv := ⟨(ρ_ x.real).inv, fun _ => (Category.comp_id _).trans (Category.id_comp _).symm⟩
      hom_inv_id := AddArrows.hom_ext fun _ => Category.comp_id _
      inv_hom_id := AddArrows.hom_ext fun _ => Category.comp_id _ })
    fun _ => AddArrows.hom_ext fun _ => (Category.comp_id _).trans (Category.id_comp _).symm)
  mapComp F G := Cat.Hom.isoMk (NatIso.ofComponents (fun x =>
    { hom := ⟨(α_ x.real F G).inv, fun _ => (Category.comp_id _).trans (Category.id_comp _).symm⟩
      inv := ⟨(α_ x.real F G).hom, fun _ => (Category.comp_id _).trans (Category.id_comp _).symm⟩
      hom_inv_id := AddArrows.hom_ext fun _ => Category.comp_id _
      inv_hom_id := AddArrows.hom_ext fun _ => Category.comp_id _ })
    fun _ => AddArrows.hom_ext fun _ => (Category.comp_id _).trans (Category.id_comp _).symm)
  map₂_whisker_left F _ _ α := cat_ext fun x => AddArrows.hom_ext fun r =>
    aux₁ (α.hom.app (F.obj.obj (x.real.obj.obj r)))
  map₂_whisker_right α G := cat_ext fun x => AddArrows.hom_ext fun r =>
    aux₁ (G.obj.map (α.hom.app (x.real.obj.obj r)))
  map₂_associator _ _ H := cat_ext fun _ => AddArrows.hom_ext fun _ => aux₂ H.obj
  map₂_left_unitor F := cat_ext fun _ => AddArrows.hom_ext fun _ => aux₃ F.obj
  map₂_right_unitor F := cat_ext fun x => AddArrows.hom_ext fun r =>
    aux₁ (𝟙 (F.obj.obj (x.real.obj.obj r)))

end CatD

end Buffalo.Topos.Theories
