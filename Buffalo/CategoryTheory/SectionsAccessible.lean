/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.InsertersAccessible
public import Buffalo.CategoryTheory.TheoryMorphisms
public import Mathlib.CategoryTheory.Bicategory.Grothendieck
import Grothendieck.Attr

/-!
# Buffalo, topos theory: 2-limits of accessible categories

A fibred category over `Jᵒᵖ`, with a cleavage, is a pseudofunctor `F` from `J` to `Cat`: the fibres
are the categories `F(j)`, and an arrow `f : i ⟶ j` of `J` gives the transition functor
`F(f) : F(i) ⥤ F(j)`. A section is a family of objects `x(j)` of `F(j)` and of arrows
`x(j) ⟶ F(f)(x(i))`, compatible with the composition; it is cartesian if these arrows are
isomorphisms. The category of cartesian sections is the 2-limit (pseudo-limit) of `F`.

We prove that if `J` is small, the fibres are accessible and the transition functors are accessible,
the category of sections and that of cartesian sections are accessible: entry 4gynb9uTEE4-4931 of
`docs/buffalo-topos/index.tex`. If moreover the fibres have small limits and the transition functors
commute with them, these categories have small limits and small colimits.

* `Sections F`, `CartesianSections F`: the categories of sections and of cartesian sections;
* `Sections.toFunctor`: a section as a functor with values in the Grothendieck construction of `F`
  (Mathlib's `CoGrothendieck`), which is a section of the projection;
* `sections_isAccessibleCategory`, `cartesianSections_isAccessibleCategory`;
* `cartesianSections_hasLimits`, `cartesianSections_hasColimits`.

## References

* the Buffalo lectures on topos theory (1973), video `4gynb9uTEE4`, 1:22:11
* [Makkai, M. and Paré, R., *Accessible categories: the foundations of categorical model
  theory*][Makkai_Pare_1989], 5.1
-/

@[expose] public section

universe w v u u₁ u₂ u₃

open CategoryTheory Limits Opposite Functor Cardinal Bicategory

namespace Buffalo.Topos.Envelope

noncomputable section

section Sections

variable {J : Type u₁} [Category.{v} J] (F : LocallyDiscrete J ⥤ᵖ Cat.{w, u})

/-- The transition functor `F(i) ⥤ F(j)` of an arrow `f : i ⟶ j`. -/
abbrev transition {i j : J} (f : i ⟶ j) : F.obj ⟨i⟩ ⥤ F.obj ⟨j⟩ := (F.map f.toLoc).toFunctor

/-- A section of the fibred category defined by the pseudofunctor `F`: objects `x(j)` of the fibres
and arrows `x(j) ⟶ F(f)(x(i))` for `f : i ⟶ j`, compatible with the composition. -/
structure Sections where
  /-- The objects. -/
  obj (j : J) : F.obj ⟨j⟩
  /-- The arrows. -/
  hom {i j : J} (f : i ⟶ j) : obj j ⟶ (transition F f).obj (obj i)
  hom_id (j : J) : hom (𝟙 j) = (F.mapId ⟨j⟩).inv.toNatTrans.app (obj j)
  hom_comp {i j k : J} (f : i ⟶ j) (g : j ⟶ k) : hom (f ≫ g) =
    hom g ≫ (transition F g).map (hom f) ≫ (F.mapComp f.toLoc g.toLoc).inv.toNatTrans.app (obj i)

namespace Sections

variable {F}

/-- A morphism of sections. -/
@[ext]
structure Hom (x y : Sections F) where
  /-- The components. -/
  app (j : J) : x.obj j ⟶ y.obj j
  naturality {i j : J} (f : i ⟶ j) :
    app j ≫ y.hom f = x.hom f ≫ (transition F f).map (app i) := by cat_disch

attribute [reassoc] Hom.naturality

@[simps id_app comp_app]
instance : Category (Sections F) where
  Hom := Hom
  id x := { app := fun j => 𝟙 _ }
  comp f g :=
    { app := fun j => f.app j ≫ g.app j
      naturality := fun a => by
        rw [Category.assoc, g.naturality, f.naturality_assoc, Functor.map_comp] }

@[ext]
theorem hom_ext {x y : Sections F} {f g : x ⟶ y} (h : ∀ j, f.app j = g.app j) : f = g :=
  Hom.ext (funext h)

variable (F) in
/-- The section `x` is cartesian if the arrows `x(j) ⟶ F(f)(x(i))` are isomorphisms. -/
def isCartesian : ObjectProperty (Sections F) := fun x => ∀ ⦃i j : J⦄ (f : i ⟶ j), IsIso (x.hom f)

/-- The functor `x ↦ (x(j))`. -/
@[simps]
def forget : Sections F ⥤ ∀ j : J, F.obj ⟨j⟩ where
  obj x := x.obj
  map f := f.app

/-- An isomorphism of sections, from isomorphisms of their components. -/
@[simps]
def mkIso {x y : Sections F} (e : ∀ j, x.obj j ≅ y.obj j) (h : ∀ ⦃i j : J⦄ (f : i ⟶ j),
    (e j).hom ≫ y.hom f = x.hom f ≫ (transition F f).map (e i).hom) : x ≅ y where
  hom := { app := fun j => (e j).hom, naturality := fun f => h f }
  inv :=
    { app := fun j => (e j).inv
      naturality := fun {i j} f => by
        rw [Iso.inv_comp_eq, reassoc_of% (h f), ← Functor.map_comp, Iso.hom_inv_id,
          CategoryTheory.Functor.map_id, Category.comp_id] }
  hom_inv_id := by ext j; exact (e j).hom_inv_id
  inv_hom_id := by ext j; exact (e j).inv_hom_id

end Sections

/-- The 2-limit of the pseudofunctor `F`: the category of cartesian sections. -/
abbrev CartesianSections := (Sections.isCartesian F).FullSubcategory

/-- A section of `F`, for `F` a pseudofunctor on `Iᵒᵖ`, as a functor `I ⥤ ∫ᶜ F`: it is a section of
the projection `∫ᶜ F ⥤ I`. -/
def Sections.toFunctor {I : Type u₁} [Category.{v} I] {F : LocallyDiscrete Iᵒᵖ ⥤ᵖ Cat.{w, u}}
    (x : Sections F) : {s : I ⥤ F.CoGrothendieck // s ⋙ Pseudofunctor.CoGrothendieck.forget F =
      𝟭 I} where
  val :=
    { obj := fun i => ⟨i, x.obj (op i)⟩
      map := fun f => ⟨f, x.hom f.op⟩
      map_id := fun i => by
        refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
        exact (x.hom_id (op i)).trans (Category.comp_id _).symm
      map_comp := fun f g => by
        refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
        exact (x.hom_comp g.op f.op).trans (Category.comp_id _).symm }
  property := rfl

end Sections

/-! ## Functors with values in a product, conditions on natural transformations -/

section Pi

variable {ι : Type w} {A : ι → Type u₁} [∀ i, Category.{w} (A i)] {C : Type u₂} [Category.{w} C]

/-- A cocone in a product is a colimit if its projections are. -/
def isColimitPi {K : Type u₃} [Category.{v} K] {D : K ⥤ ∀ i, A i} {c : Cocone D}
    (h : ∀ i, IsColimit ((Pi.eval A i).mapCocone c)) : IsColimit c where
  desc s i := (h i).desc ((Pi.eval A i).mapCocone s)
  fac s j := funext (fun i => (h i).fac ((Pi.eval A i).mapCocone s) j)
  uniq s m hm := funext (fun i => (h i).uniq ((Pi.eval A i).mapCocone s) (m i)
    (fun j => congrFun (hm j) i))

/-- A cone in a product is a limit if its projections are. -/
def isLimitPi {K : Type u₃} [Category.{v} K] {D : K ⥤ ∀ i, A i} {c : Cone D}
    (h : ∀ i, IsLimit ((Pi.eval A i).mapCone c)) : IsLimit c where
  lift s i := (h i).lift ((Pi.eval A i).mapCone s)
  fac s j := funext (fun i => (h i).fac ((Pi.eval A i).mapCone s) j)
  uniq s m hm := funext (fun i => (h i).uniq ((Pi.eval A i).mapCone s) (m i)
    (fun j => congrFun (hm j) i))

theorem pi'_isAccessible (G : ∀ i, C ⥤ A i) [∀ i, (G i).IsAccessible.{w}] :
    (Functor.pi' G).IsAccessible.{w} := by
  choose κ _ _ using fun i => IsAccessible.exists_cardinal (G i)
  obtain ⟨μ, hμ, hκ⟩ := HasCardinalLT.exists_regular_cardinal_forall (fun i => (κ i).ord.ToType)
  have : Fact μ.IsRegular := ⟨hμ⟩
  have hle (i : ι) : κ i ≤ μ := by
    have := hκ i
    simp only [hasCardinalLT_iff_cardinal_mk_lt, mk_toType, card_ord] at this
    exact this.le
  have h₁ (i : ι) := (G i).isCardinalAccessible_of_le (hle i)
  refine ⟨μ, inferInstance, ⟨fun K _ _ => ⟨fun {D} => ⟨fun {c} hc => ?_⟩⟩⟩⟩
  have h₂ (i : ι) := (G i).preservesColimitsOfShape_of_isCardinalAccessible μ K
  exact ⟨isColimitPi (fun i => isColimitOfPreserves (G i) hc)⟩

theorem pi'_preservesLimitsOfShape (G : ∀ i, C ⥤ A i) (K : Type u₃) [Category.{v} K]
    [∀ i, PreservesLimitsOfShape K (G i)] : PreservesLimitsOfShape K (Functor.pi' G) :=
  ⟨fun {_} => ⟨fun hc => ⟨isLimitPi (fun i => isLimitOfPreserves (G i) hc)⟩⟩⟩

section Colimits

variable {K : Type w} [SmallCategory K] [∀ i, HasColimitsOfShape K (A i)]

instance pi_hasColimitsOfShape : HasColimitsOfShape K (∀ i, A i) :=
  ⟨fun _ => pi.hasColimit_of_hasColimit_comp_eval⟩

instance eval_preservesColimitsOfShape (i : ι) : PreservesColimitsOfShape K (Pi.eval A i) :=
  ⟨fun {_} => preservesColimit_of_preserves_colimit_cocone
    (pi.coconeOfCoconeEvalIsColimit (fun _ => colimit.isColimit _)) (colimit.isColimit _)⟩

end Colimits

section Limits

variable {K : Type w} [SmallCategory K] [∀ i, HasLimitsOfShape K (A i)]

instance pi_hasLimitsOfShape : HasLimitsOfShape K (∀ i, A i) :=
  ⟨fun _ => pi.hasLimit_of_hasLimit_comp_eval⟩

instance eval_preservesLimitsOfShape (i : ι) : PreservesLimitsOfShape K (Pi.eval A i) :=
  ⟨fun {_} => preservesLimit_of_preserves_limit_cone
    (pi.coneOfConeEvalIsLimit (fun _ => limit.isLimit _)) (limit.isLimit _)⟩

end Limits

instance eval_isAccessible [∀ i, IsAccessibleCategory.{w} (A i)] (i : ι) :
    (Pi.eval A i).IsAccessible.{w} := by
  choose κ _ _ using fun i => IsAccessibleCategory.exists_cardinal.{w} (A i)
  obtain ⟨μ, hμ, hκ⟩ := HasCardinalLT.exists_regular_cardinal_forall (fun i => (κ i).ord.ToType)
  have : Fact μ.IsRegular := ⟨hμ⟩
  refine ⟨μ, inferInstance, ⟨fun K _ _ => ?_⟩⟩
  have h₁ (i : ι) : HasColimitsOfShape K (A i) := by
    have hle : κ i ≤ μ := by
      have := hκ i
      simp only [hasCardinalLT_iff_cardinal_mk_lt, mk_toType, card_ord] at this
      exact this.le
    have := IsCardinalFiltered.of_le K hle
    exact HasCardinalFilteredColimits.hasColimitsOfShape (A i) (κ i) K
  infer_instance

end Pi

section Conditions

open FunctorAccessible

variable {A : Type u₁} [Category.{v} A] {B : Type u₂} [Category.{w} B] {G H : A ⥤ B}
  (K : Type u₃) [Category.{u} K]

theorem equalAt_isClosedUnderLimitsOfShape {A : Type u₁} [Category.{w} A] {G H : A ⥤ B}
    (α β : G ⟶ H) [PreservesLimitsOfShape K H] : (equalAt α β).IsClosedUnderLimitsOfShape K where
  limitsOfShape_le := by
    rintro x ⟨p⟩
    refine (isLimitOfPreserves H p.isLimit).hom_ext (fun j => ?_)
    change α.app x ≫ H.map (p.π.app j) = β.app x ≫ H.map (p.π.app j)
    rw [← α.naturality, ← β.naturality, show α.app _ = β.app _ from p.prop_diag_obj j]

theorem isIsoAt_isClosedUnderLimitsOfShape {A : Type u₁} [Category.{w} A] {G H : A ⥤ B}
    (α : G ⟶ H) [PreservesLimitsOfShape K G] [PreservesLimitsOfShape K H] :
    (isIsoAt α).IsClosedUnderLimitsOfShape K where
  limitsOfShape_le := by
    rintro x ⟨p⟩
    have h₁ (j : K) : IsIso (α.app (p.diag.obj j)) := p.prop_diag_obj j
    let e : p.diag ⋙ G ≅ p.diag ⋙ H := NatIso.ofComponents (fun j => asIso (α.app (p.diag.obj j)))
      (fun f => α.naturality _)
    have h := (IsLimit.conePointsIsoOfNatIso (isLimitOfPreserves G p.isLimit)
      (isLimitOfPreserves H p.isLimit) e).isIso_hom
    have h' : α.app x = (IsLimit.conePointsIsoOfNatIso (isLimitOfPreserves G p.isLimit)
        (isLimitOfPreserves H p.isLimit) e).hom := by
      refine (isLimitOfPreserves H p.isLimit).hom_ext (fun j => ?_)
      refine Eq.trans ?_ ((isLimitOfPreserves G
        p.isLimit).conePointsIsoOfNatIso_hom_comp (isLimitOfPreserves H p.isLimit) e j).symm
      exact (α.naturality (p.π.app j)).symm
    change IsIso (α.app x)
    rw [h']
    exact h

end Conditions

/-! ## Sections as pairs of compatible natural transformations on an inserter -/

section Presentation

open FunctorAccessible

variable {J : Type w} [SmallCategory J] (F : LocallyDiscrete J ⥤ᵖ Cat.{w, u})

namespace Sections

/-- The arrows of `J`. -/
abbrev Ar (J : Type w) [SmallCategory J] : Type w := Σ (i j : J), (i ⟶ j)

/-- The relations between the arrows of `J`: an identity, or a composite. -/
inductive Rel (J : Type w) [SmallCategory J] : Type w
  /-- An identity. -/
  | id (j : J)
  /-- A composite. -/
  | comp {i j k : J} (f : i ⟶ j) (g : j ⟶ k)

/-- The arrow underlying a relation. -/
def Rel.ar : Rel J → Ar J
  | id j => ⟨j, j, 𝟙 j⟩
  | comp f g => ⟨_, _, f ≫ g⟩

/-- `x ↦ (x(j))_f` for `f : i ⟶ j`. -/
abbrev tgt : (∀ j : J, F.obj ⟨j⟩) ⥤ ∀ a : Ar J, F.obj ⟨a.2.1⟩ :=
  Functor.pi' (fun a => Pi.eval (fun j : J => F.obj ⟨j⟩) a.2.1)

/-- `x ↦ (F(f)(x(i)))_f` for `f : i ⟶ j`. -/
abbrev src : (∀ j : J, F.obj ⟨j⟩) ⥤ ∀ a : Ar J, F.obj ⟨a.2.1⟩ :=
  Functor.pi' (fun a => Pi.eval (fun j : J => F.obj ⟨j⟩) a.1 ⋙ transition F a.2.2)

/-- The families `x(j)` with arrows `x(j) ⟶ F(f)(x(i))`, without compatibility conditions. -/
abbrev PreSections := Inserter (tgt F) (src F)

/-- `x ↦ (x(j))_r` for the relations `r` between arrows `i ⟶ j`. -/
abbrev relTgt : PreSections F ⥤ ∀ r : Rel J, F.obj ⟨r.ar.2.1⟩ :=
  Functor.pi' (fun r => Inserter.proj _ _ ⋙ Pi.eval (fun j : J => F.obj ⟨j⟩) r.ar.2.1)

/-- `x ↦ (F(f)(x(i)))_r` for the relations `r` between arrows `f : i ⟶ j`. -/
abbrev relSrc : PreSections F ⥤ ∀ r : Rel J, F.obj ⟨r.ar.2.1⟩ :=
  Functor.pi' (fun r => Inserter.proj _ _ ⋙ Pi.eval (fun j : J => F.obj ⟨j⟩) r.ar.1 ⋙
    transition F r.ar.2.2)

theorem preSections_comm {x y : PreSections F} (f : x ⟶ y) (a : Ar J) :
    f.hom a.2.1 ≫ y.hom a = x.hom a ≫ (transition F a.2.2).map (f.hom a.1) :=
  congrFun f.comm a

/-- The first member of the relations: the arrow of index `r.ar`. -/
def relLeft : relTgt F ⟶ relSrc F where
  app x r := x.hom r.ar
  naturality _ _ f := funext (fun r => preSections_comm F f r.ar)

/-- The second member of the relations. -/
def relRight : relTgt F ⟶ relSrc F where
  app x
    | .id j => (F.mapId ⟨j⟩).inv.toNatTrans.app (x.obj j)
    | .comp (i := i) (j := j) (k := k) f g => (x.hom ⟨j, k, g⟩ ≫
        (transition F g).map (x.hom ⟨i, j, f⟩) ≫
          (F.mapComp f.toLoc g.toLoc).inv.toNatTrans.app (x.obj i) :
            x.obj k ⟶ (transition F (f ≫ g)).obj (x.obj i))
  naturality x y f := funext (fun r => by
    cases r with
    | id j => exact (F.mapId ⟨j⟩).inv.toNatTrans.naturality (f.hom j)
    | @comp i j k a b =>
      have h₁ := preSections_comm F f ⟨j, k, b⟩
      have h₂ := ((transition F b).map_comp _ _).symm.trans ((congrArg (transition F b).map
        (preSections_comm F f ⟨i, j, a⟩)).trans ((transition F b).map_comp _ _))
      have h₃ := (F.mapComp a.toLoc b.toLoc).inv.toNatTrans.naturality (f.hom i)
      refine (Category.assoc _ _ _).symm.trans ?_
      refine (congrArg (· ≫ _) h₁).trans ?_
      refine (Category.assoc _ _ _).trans ?_
      refine Eq.trans ?_ ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (Category.assoc _ _ _))).symm
      refine congrArg (_ ≫ ·) ?_
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₂).trans ?_)
      refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
      exact h₃)

/-- A section as a family of objects and arrows satisfying the relations. -/
def toPre : Sections F ⥤ (equalAt (relLeft F) (relRight F)).FullSubcategory :=
  ObjectProperty.lift _
    { obj := fun x => ⟨(fun a => x.hom a.2.2 : (tgt F).obj x.obj ⟶ (src F).obj x.obj)⟩
      map := fun f => { hom := f.app, comm := funext (fun a => f.naturality a.2.2) } }
    (fun x => funext (fun r => by
      cases r with
      | id j => exact x.hom_id j
      | comp f g => exact x.hom_comp f g))

instance : (toPre F).IsEquivalence where
  faithful := ⟨fun h => Hom.ext (congrArg (fun k => k.hom.hom) h)⟩
  full := ⟨fun f => ⟨⟨f.hom.hom, fun {i j} a => congrFun f.hom.comm ⟨i, j, a⟩⟩, rfl⟩⟩
  essSurj := ⟨fun x => ⟨
    { obj := x.obj.obj
      hom := fun {i j} f => x.obj.hom ⟨i, j, f⟩
      hom_id := fun j => congrFun x.property (.id j)
      hom_comp := fun f g => congrFun x.property (.comp f g) }, ⟨Iso.refl _⟩⟩⟩

/-- The arrows `x(j) ⟶ F(f)(x(i))`, as a natural transformation. -/
def τ : forget (F := F) ⋙ tgt F ⟶ forget ⋙ src F where
  app x a := x.hom a.2.2
  naturality _ _ f := funext (fun a => f.naturality a.2.2)

theorem isCartesian_eq : isCartesian F = isIsoAt (τ F) := by
  ext x
  change _ ↔ IsIso ((τ F).app x)
  rw [CategoryTheory.isIso_pi_iff]
  exact ⟨fun h a => h a.2.2, fun h i j f => h ⟨i, j, f⟩⟩

/-! ## The accessibility of the categories of sections -/

section Accessible

variable [∀ j, IsAccessibleCategory.{w} (F.obj ⟨j⟩)]
  [∀ {i j : J} (f : i ⟶ j), (transition F f).IsAccessible.{w}]

instance : (tgt F).IsAccessible.{w} := pi'_isAccessible _

instance : (src F).IsAccessible.{w} := pi'_isAccessible _

theorem toPre_accessible :
    IsAccessibleCategory.{w} (Sections F) ∧ (forget (F := F)).IsAccessible.{w} := by
  obtain ⟨_, _⟩ := inserter_isAccessibleCategory (tgt F) (src F)
  have : (relTgt F).IsAccessible.{w} := pi'_isAccessible _
  have : (relSrc F).IsAccessible.{w} := pi'_isAccessible _
  obtain ⟨_, _⟩ := equalAt_isAccessibleCategory (relLeft F) (relRight F)
  have : (toPre F).IsAccessible.{w} := isAccessible_of_preserves _
  exact ⟨(toPre F).asEquivalence.symm.isAccessibleCategory, inferInstanceAs
    (((toPre F ⋙ ObjectProperty.ι _) ⋙ Inserter.proj _ _).IsAccessible.{w})⟩

end Accessible

section Limits

variable (K : Type w) [SmallCategory K] [∀ j, HasLimitsOfShape K (F.obj ⟨j⟩)]
  [∀ {i j : J} (f : i ⟶ j), PreservesLimitsOfShape K (transition F f)]

instance : PreservesLimitsOfShape K (tgt F) := pi'_preservesLimitsOfShape _ _

instance : PreservesLimitsOfShape K (src F) := pi'_preservesLimitsOfShape _ _

theorem hasLimitsOfShape :
    HasLimitsOfShape K (Sections F) ∧ PreservesLimitsOfShape K (forget (F := F)) := by
  have : PreservesLimitsOfShape K (relSrc F) := pi'_preservesLimitsOfShape _ _
  have := equalAt_isClosedUnderLimitsOfShape K (relLeft F) (relRight F)
  have : HasLimitsOfShape K (equalAt (relLeft F) (relRight F)).FullSubcategory :=
    hasLimitsOfShape_of_hasLimitsOfShape_createsLimitsOfShape (ObjectProperty.ι _)
  exact ⟨Adjunction.hasLimitsOfShape_of_equivalence (toPre F), inferInstanceAs
    (PreservesLimitsOfShape K ((toPre F ⋙ ObjectProperty.ι _) ⋙ Inserter.proj _ _))⟩

theorem cartesian_isClosedUnderLimitsOfShape : (isCartesian F).IsClosedUnderLimitsOfShape K := by
  obtain ⟨_, _⟩ := hasLimitsOfShape F K
  rw [isCartesian_eq]
  exact isIsoAt_isClosedUnderLimitsOfShape K (τ F)

end Limits

end Sections

end Presentation

section Main

open FunctorAccessible

variable {J : Type w} [SmallCategory J] (F : LocallyDiscrete J ⥤ᵖ Cat.{w, u})
  [∀ j, IsAccessibleCategory.{w} (F.obj ⟨j⟩)]
  [∀ {i j : J} (f : i ⟶ j), (transition F f).IsAccessible.{w}]

/-- 4gynb9uTEE4-4931 (1:22:11) [prop] If `F → I` is fibred over `I` small, with accessible fibres
and transition functors, the category of all sections is accessible. (Here `I = Jᵒᵖ`, and the
fibred category is given by a pseudofunctor.) -/
@[buffalo "4gynb9uTEE4-4931"]
theorem sections_isAccessibleCategory : IsAccessibleCategory.{w} (Sections F) :=
  (Sections.toPre_accessible F).1

/-- 4gynb9uTEE4-4931 (1:22:11) [prop] If `F → I` is fibred over `I` small, with accessible fibres
and transition functors, the category of cartesian sections (2-limit) is accessible; and the
functors `x ↦ x(j)` are accessible. This is also ORG14LNb5gE-5791 (1:36:31) [prop]: a 2-limit,
indexed by a small category, of accessible categories with accessible transition functors is
accessible. -/
@[buffalo "4gynb9uTEE4-4931", buffalo "ORG14LNb5gE-5791"]
theorem cartesianSections_isAccessibleCategory : IsAccessibleCategory.{w} (CartesianSections F) ∧
    ∀ j, ((Sections.isCartesian F).ι ⋙ Sections.forget ⋙
      Pi.eval (fun j : J => F.obj ⟨j⟩) j).IsAccessible.{w} := by
  obtain ⟨_, _⟩ := Sections.toPre_accessible F
  have h := isIsoAt_isAccessibleCategory (Sections.τ F)
  rw [← Sections.isCartesian_eq] at h
  obtain ⟨h, _⟩ := h
  exact ⟨h, fun j => inferInstance⟩

variable [∀ j, HasLimitsOfSize.{w, w} (F.obj ⟨j⟩)]
  [∀ {i j : J} (f : i ⟶ j), PreservesLimitsOfSize.{w, w} (transition F f)]

omit [∀ j, IsAccessibleCategory.{w} (F.obj ⟨j⟩)]
  [∀ {i j : J} (f : i ⟶ j), (transition F f).IsAccessible.{w}] in
/-- If the fibres have small limits and the transition functors commute with them, the 2-limit has
small limits, and the functors `x ↦ x(j)` commute with them. -/
theorem cartesianSections_hasLimits : HasLimitsOfSize.{w, w} (CartesianSections F) ∧
    ∀ j, PreservesLimitsOfSize.{w, w} ((Sections.isCartesian F).ι ⋙ Sections.forget ⋙
      Pi.eval (fun j : J => F.obj ⟨j⟩) j) := by
  have h (K : Type w) [SmallCategory K] := Sections.hasLimitsOfShape F K
  have h₁ (K : Type w) [SmallCategory K] := (h K).1
  have h₂ (K : Type w) [SmallCategory K] := (h K).2
  have h₃ (K : Type w) [SmallCategory K] := Sections.cartesian_isClosedUnderLimitsOfShape F K
  exact ⟨⟨fun K _ => hasLimitsOfShape_of_hasLimitsOfShape_createsLimitsOfShape
    (ObjectProperty.ι _)⟩, fun j => ⟨inferInstance⟩⟩

/-- An accessible category with small limits has small colimits. -/
theorem hasColimits_of_isAccessibleCategory {A : Type u₁} [Category.{w} A]
    [IsAccessibleCategory.{w} A] [HasLimitsOfSize.{w, w} A] : HasColimitsOfSize.{w, w} A := by
  obtain ⟨κ, _, _⟩ := IsAccessibleCategory.exists_cardinal.{w} A
  have : (nerve κ A).IsAccessible.{w} := ⟨κ, inferInstance, inferInstance⟩
  have : PreservesLimitsOfSize.{w, w} (nerve κ A) :=
    ⟨fun {K} _ => preservesLimitsOfShape_of_evaluation _ K (fun d => inferInstanceAs
      (PreservesLimitsOfShape K (coyoneda.obj (op ((smallPresentableι κ A).obj d.unop)))))⟩
  have : (nerve κ A).IsRightAdjoint := isRightAdjoint_of_preservesLimits_of_solutionSetCondition _
    (SolutionSetCondition.of_isCardinalAccessible _)
  have : Reflective (nerve κ A) := { L := leftAdjoint _, adj := Adjunction.ofIsRightAdjoint _ }
  exact hasColimits_of_reflective (nerve κ A)

/-- The 2-limit of locally presentable categories along accessible functors commuting with small
limits is locally presentable: it is accessible and has small colimits. -/
theorem cartesianSections_hasColimits : HasColimitsOfSize.{w, w} (CartesianSections F) :=
  have := (cartesianSections_isAccessibleCategory F).1
  have := (cartesianSections_hasLimits F).1
  hasColimits_of_isAccessibleCategory

end Main

end

end Buffalo.Topos.Envelope
