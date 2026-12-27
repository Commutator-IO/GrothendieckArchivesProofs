/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.RelativeLimits
public import Buffalo.CategoryTheory.SectionsAccessible
import Grothendieck.Attr

/-!
# Representable theories and 2-limits

`D` is a class of limits and colimits, `C` a pseudofunctor from the 1-category `J` to categories,
with values in `Cat_D` and transition functors in `Cat_D`; its 2-limit is the category
`CartesianSections C` of its sections with invertible transition arrows.

## Main results

* `Pointwise.limitCone`, `Pointwise.colimitCocone`: the limits and the colimits which exist in each
  `C(j)` and are preserved by the transition functors are computed pointwise in the 2-limit;
* `cartesianSections_hasDLimits`, `isDFunctor_iff_eval`: the 2-limit is in `Cat_D`, and a functor
  with values in the 2-limit is a `D`-functor if and only if its components are;
* `homPseudo`: the pseudofunctor `j ↦ Hom_D(R, C(j))`;
* `representable_commutes`: the theory represented by `R` commutes with the 2-limits:
  `Hom_D(R, 2-lim C) ≌ 2-lim Hom_D(R, C(j))`;
* `faithful_of_eval`, `fullyFaithful_of_eval`, `isEquivalence_of_eval`: the exactness properties
  given by a `D`-functor `H : R ⥤ R'` (the restriction `Hom_D(R', C) ⥤ Hom_D(R, C)` is faithful,
  fully faithful, or an equivalence) are stable under 2-limits.

## References

* the Buffalo lectures on topos theory (1973), video `4gynb9uTEE4`, 2:17:56, 2:26:42
-/

@[expose] public section

universe w t v v₁ v₂ v₃ v₄ u u₁ u₂ u₃ u₄

open CategoryTheory Limits Opposite Functor Bicategory
open Buffalo.Topos.Envelope

namespace Buffalo.RelativeLimits

noncomputable section

variable {J : Type u₁} [Category.{v₁} J] (C : LocallyDiscrete J ⥤ᵖ Cat.{v, u})

/-- The value of a cartesian section at `j`. -/
abbrev eval (j : J) : CartesianSections C ⥤ C.obj ⟨j⟩ where
  obj x := x.obj.obj j
  map f := f.hom.app j
  map_id _ := rfl
  map_comp _ _ := rfl

variable {C}

/-- The transition isomorphism of a cartesian section. -/
abbrev transIso (x : CartesianSections C) {i j : J} (f : i ⟶ j) :
    x.obj.obj j ≅ (transition C f).obj (x.obj.obj i) :=
  have := x.property f
  asIso (x.obj.hom f)

variable (C) in
/-- The arrow `C(g)(C(f)(x)) ⟶ C(f ≫ g)(x)`. -/
def compInv {i j l : J} (f : i ⟶ j) (g : j ⟶ l) (x : C.obj ⟨i⟩) :
    (transition C g).obj ((transition C f).obj x) ⟶ (transition C (f ≫ g)).obj x :=
  (C.mapComp f.toLoc g.toLoc).inv.toNatTrans.app x

variable (C) in
/-- The arrow `x ⟶ C(𝟙)(x)`. -/
def idInv (j : J) (x : C.obj ⟨j⟩) : x ⟶ (transition C (𝟙 j)).obj x :=
  (C.mapId ⟨j⟩).inv.toNatTrans.app x

@[reassoc]
theorem compInv_naturality {i j l : J} (f : i ⟶ j) (g : j ⟶ l) {x y : C.obj ⟨i⟩} (a : x ⟶ y) :
    (transition C g).map ((transition C f).map a) ≫ compInv C f g y =
      compInv C f g x ≫ (transition C (f ≫ g)).map a :=
  (C.mapComp f.toLoc g.toLoc).inv.toNatTrans.naturality a

@[reassoc]
theorem idInv_naturality (j : J) {x y : C.obj ⟨j⟩} (a : x ⟶ y) :
    a ≫ idInv C j y = idInv C j x ≫ (transition C (𝟙 j)).map a :=
  (C.mapId ⟨j⟩).inv.toNatTrans.naturality a

theorem hom_id' (x : Sections C) (j : J) : x.hom (𝟙 j) = idInv C j (x.obj j) := x.hom_id j

theorem hom_comp' (x : Sections C) {i j l : J} (f : i ⟶ j) (g : j ⟶ l) :
    x.hom (f ≫ g) = x.hom g ≫ (transition C g).map (x.hom f) ≫ compInv C f g (x.obj i) :=
  x.hom_comp f g

section Conj

variable (x : Sections C) {X : ∀ j : J, C.obj ⟨j⟩} (a : ∀ j, X j ≅ x.obj j)

/-- The transition arrows transported along isomorphisms of the values. -/
def conj {i j : J} (f : i ⟶ j) : X j ⟶ (transition C f).obj (X i) :=
  (a j).hom ≫ x.hom f ≫ (transition C f).map (a i).inv

theorem conj_id (j : J) : conj x a (𝟙 j) = idInv C j (X j) := by
  rw [conj, hom_id', ← idInv_naturality, Iso.hom_inv_id_assoc]

theorem conj_comp {i j l : J} (f : i ⟶ j) (g : j ⟶ l) :
    conj x a (f ≫ g) = conj x a g ≫ (transition C g).map (conj x a f) ≫ compInv C f g (X i) := by
  simp only [conj, hom_comp', Functor.map_comp, Category.assoc]
  rw [compInv_naturality, ← Functor.map_comp_assoc (transition C g) (a j).inv (a j).hom,
    Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp]

theorem hom_conj {i j : J} (f : i ⟶ j) :
    (a j).hom ≫ x.hom f = conj x a f ≫ (transition C f).map (a i).hom := by
  rw [conj, Category.assoc, Category.assoc, ← Functor.map_comp, Iso.inv_hom_id,
    CategoryTheory.Functor.map_id, Category.comp_id]

end Conj

/-- A morphism of the 2-limit is invertible if its components are. -/
theorem isIso_of_eval {x y : CartesianSections C} (f : x ⟶ y)
    (h : ∀ j, IsIso ((eval C j).map f)) : IsIso f := by
  have (j : J) : IsIso (f.hom.app j) := h j
  have : IsIso ((Sections.isCartesian C).ι.map f) := (Sections.mkIso
    (fun j => asIso (f.hom.app j)) fun _ _ a => f.hom.naturality a).isIso_hom
  exact isIso_of_reflects_iso f (Sections.isCartesian C).ι

/-! ## Pointwise limits and colimits -/

namespace Pointwise

variable {K : Type u₂} [Category.{v₂} K] (G : K ⥤ CartesianSections C)

/-- The transition isomorphisms, as an isomorphism of diagrams. -/
def diagIso {i j : J} (f : i ⟶ j) : G ⋙ eval C j ≅ (G ⋙ eval C i) ⋙ transition C f :=
  NatIso.ofComponents (fun k => transIso (G.obj k) f)
    (fun g => ((G.map g).hom.naturality f))

section Limit

variable (c : ∀ j, Cone (G ⋙ eval C j)) (hc : ∀ j, IsLimit (c j))
  [∀ {i j : J} (f : i ⟶ j), PreservesLimitsOfShape K (transition C f)]

/-- The projections of the limits. -/
def pr (j : J) (k : K) : (c j).pt ⟶ (G.obj k).obj.obj j := (c j).π.app k

variable {G c}

include hc in
theorem pr_hom_ext {i j : J} (f : i ⟶ j) {X : C.obj ⟨j⟩}
    {a b : X ⟶ (transition C f).obj (c i).pt}
    (h : ∀ k, a ≫ (transition C f).map (pr G c i k) = b ≫ (transition C f).map (pr G c i k)) :
    a = b :=
  (isLimitOfPreserves (transition C f) (hc i)).hom_ext h

/-- The transition isomorphism between the limits. -/
def limIso {i j : J} (f : i ⟶ j) : (c j).pt ≅ (transition C f).obj (c i).pt :=
  (hc j).conePointsIsoOfNatIso (isLimitOfPreserves (transition C f) (hc i)) (diagIso G f)

@[reassoc]
theorem limIso_pr {i j : J} (f : i ⟶ j) (k : K) :
    (limIso hc f).hom ≫ (transition C f).map (pr G c i k) =
      pr G c j k ≫ (G.obj k).obj.hom f :=
  (hc j).conePointsIsoOfNatIso_hom_comp (isLimitOfPreserves (transition C f) (hc i))
    (diagIso G f) k

theorem limIso_id (j : J) : (limIso hc (𝟙 j)).hom = idInv C j (c j).pt := by
  refine pr_hom_ext hc (𝟙 j) (fun k => ?_)
  rw [limIso_pr, hom_id', idInv_naturality]

theorem limIso_comp {i j l : J} (f : i ⟶ j) (g : j ⟶ l) : (limIso hc (f ≫ g)).hom =
    (limIso hc g).hom ≫ (transition C g).map (limIso hc f).hom ≫ compInv C f g (c i).pt := by
  refine pr_hom_ext hc (f ≫ g) (fun k => ?_)
  rw [limIso_pr, hom_comp', ← limIso_pr_assoc, ← Functor.map_comp_assoc, ← limIso_pr,
    Functor.map_comp, Category.assoc, Category.assoc, Category.assoc, compInv_naturality]

/-- The section whose values are the limits. -/
def limSection : CartesianSections C where
  obj :=
    { obj := fun j => (c j).pt
      hom := fun f => (limIso hc f).hom
      hom_id := limIso_id hc
      hom_comp := limIso_comp hc }
  property _ _ f := (limIso hc f).isIso_hom

/-- The projections of the pointwise limit. -/
def prHom (k : K) : limSection hc ⟶ G.obj k :=
  ObjectProperty.homMk
    { app := fun j => pr G c j k
      naturality := fun f => (limIso_pr hc f k).symm }

/-- The component of the arrow given by a cone. -/
def liftAt (s : Cone G) (j : J) : s.pt.obj.obj j ⟶ (c j).pt :=
  (hc j).lift ((eval C j).mapCone s)

omit [∀ {i j : J} (f : i ⟶ j), PreservesLimitsOfShape K (transition C f)] in
@[reassoc]
theorem liftAt_pr (s : Cone G) (j : J) (k : K) :
    liftAt hc s j ≫ pr G c j k = (s.π.app k).hom.app j :=
  (hc j).fac ((eval C j).mapCone s) k

theorem liftAt_naturality (s : Cone G) {i j : J} (f : i ⟶ j) :
    liftAt hc s j ≫ (limIso hc f).hom =
      s.pt.obj.hom f ≫ (transition C f).map (liftAt hc s i) := by
  refine pr_hom_ext hc f (fun k => ?_)
  rw [Category.assoc, Category.assoc, limIso_pr, liftAt_pr_assoc, ← Functor.map_comp, liftAt_pr]
  exact (s.π.app k).hom.naturality f

/-- The arrow given by a cone. -/
def liftHom (s : Cone G) : s.pt ⟶ limSection hc :=
  ObjectProperty.homMk
    { app := liftAt hc s
      naturality := fun f => liftAt_naturality hc s f }

variable (G) in
/-- The limits computed pointwise. -/
def limitCone : LimitCone G where
  cone :=
    { pt := limSection hc
      π :=
        { app := prHom hc
          naturality := fun k l g => by
            ext j
            exact (c j).π.naturality g } }
  isLimit :=
    { lift := liftHom hc
      fac := fun s k => by
        ext j
        exact liftAt_pr hc s j k
      uniq := fun s m h => by
        ext j
        exact (hc j).uniq ((eval C j).mapCone s) _ (fun k =>
          congrArg (fun t => t.hom.app j) (h k)) }

/-- The values of a pointwise limit are limits. -/
def evalLimitCone (j : J) : IsLimit ((eval C j).mapCone (limitCone G hc).cone) :=
  (hc j).ofIsoLimit (Cone.ext (Iso.refl _) (fun _ => (Category.id_comp _).symm))

end Limit

section Colimit

variable (c : ∀ j, Cocone (G ⋙ eval C j)) (hc : ∀ j, IsColimit (c j))
  [∀ {i j : J} (f : i ⟶ j), PreservesColimitsOfShape K (transition C f)]

/-- The coprojections of the colimits. -/
def cpr (j : J) (k : K) : (G.obj k).obj.obj j ⟶ (c j).pt := (c j).ι.app k

variable {G c}

include hc in
omit [∀ {i j : J} (f : i ⟶ j), PreservesColimitsOfShape K (transition C f)] in
theorem cpr_hom_ext {j : J} {X : C.obj ⟨j⟩} {a b : (c j).pt ⟶ X}
    (h : ∀ k, cpr G c j k ≫ a = cpr G c j k ≫ b) : a = b :=
  (hc j).hom_ext h

/-- The transition isomorphism between the colimits. -/
def colimIso {i j : J} (f : i ⟶ j) : (c j).pt ≅ (transition C f).obj (c i).pt :=
  (hc j).coconePointsIsoOfNatIso (isColimitOfPreserves (transition C f) (hc i)) (diagIso G f)

@[reassoc]
theorem cpr_colimIso {i j : J} (f : i ⟶ j) (k : K) :
    cpr G c j k ≫ (colimIso hc f).hom =
      (G.obj k).obj.hom f ≫ (transition C f).map (cpr G c i k) :=
  (hc j).comp_coconePointsIsoOfNatIso_hom (isColimitOfPreserves (transition C f) (hc i))
    (diagIso G f) k

theorem colimIso_id (j : J) : (colimIso hc (𝟙 j)).hom = idInv C j (c j).pt := by
  refine cpr_hom_ext hc (fun k => ?_)
  rw [cpr_colimIso, hom_id', idInv_naturality]

theorem colimIso_comp {i j l : J} (f : i ⟶ j) (g : j ⟶ l) : (colimIso hc (f ≫ g)).hom =
    (colimIso hc g).hom ≫ (transition C g).map (colimIso hc f).hom ≫
      compInv C f g (c i).pt := by
  refine cpr_hom_ext hc (fun k => ?_)
  rw [cpr_colimIso, cpr_colimIso_assoc, ← Functor.map_comp_assoc, cpr_colimIso,
    Functor.map_comp_assoc, hom_comp', Category.assoc, Category.assoc, compInv_naturality]

/-- The section whose values are the colimits. -/
def colimSection : CartesianSections C where
  obj :=
    { obj := fun j => (c j).pt
      hom := fun f => (colimIso hc f).hom
      hom_id := colimIso_id hc
      hom_comp := colimIso_comp hc }
  property _ _ f := (colimIso hc f).isIso_hom

/-- The coprojections of the pointwise colimit. -/
def cprHom (k : K) : G.obj k ⟶ colimSection hc :=
  ObjectProperty.homMk
    { app := fun j => cpr G c j k
      naturality := fun f => cpr_colimIso hc f k }

/-- The component of the arrow given by a cocone. -/
def descAt (s : Cocone G) (j : J) : (c j).pt ⟶ s.pt.obj.obj j :=
  (hc j).desc ((eval C j).mapCocone s)

omit [∀ {i j : J} (f : i ⟶ j), PreservesColimitsOfShape K (transition C f)] in
@[reassoc]
theorem cpr_descAt (s : Cocone G) (j : J) (k : K) :
    cpr G c j k ≫ descAt hc s j = (s.ι.app k).hom.app j :=
  (hc j).fac ((eval C j).mapCocone s) k

theorem descAt_naturality (s : Cocone G) {i j : J} (f : i ⟶ j) :
    descAt hc s j ≫ s.pt.obj.hom f =
      (colimIso hc f).hom ≫ (transition C f).map (descAt hc s i) := by
  refine cpr_hom_ext hc (fun k => ?_)
  rw [cpr_descAt_assoc, cpr_colimIso_assoc, ← Functor.map_comp, cpr_descAt]
  exact (s.ι.app k).hom.naturality f

/-- The arrow given by a cocone. -/
def descHom (s : Cocone G) : colimSection hc ⟶ s.pt :=
  ObjectProperty.homMk
    { app := descAt hc s
      naturality := fun f => descAt_naturality hc s f }

variable (G) in
/-- The colimits computed pointwise. -/
def colimitCocone : ColimitCocone G where
  cocone :=
    { pt := colimSection hc
      ι :=
        { app := cprHom hc
          naturality := fun k l g => by
            ext j
            exact (c j).ι.naturality g } }
  isColimit :=
    { desc := descHom hc
      fac := fun s k => by
        ext j
        exact cpr_descAt hc s j k
      uniq := fun s m h => by
        ext j
        exact (hc j).uniq ((eval C j).mapCocone s) _ (fun k =>
          congrArg (fun t => t.hom.app j) (h k)) }

/-- The values of a pointwise colimit are colimits. -/
def evalColimitCocone (j : J) : IsColimit ((eval C j).mapCocone (colimitCocone G hc).cocone) :=
  (hc j).ofIsoColimit (Cocone.ext (Iso.refl _) (fun _ => Category.comp_id _))

end Colimit

end Pointwise

section

variable (K : Type u₂) [Category.{v₂} K]

theorem hasLimitsOfShape_cartesianSections [∀ j, HasLimitsOfShape K (C.obj ⟨j⟩)]
    [∀ {i j : J} (f : i ⟶ j), PreservesLimitsOfShape K (transition C f)] :
    HasLimitsOfShape K (CartesianSections C) :=
  ⟨fun G => ⟨⟨Pointwise.limitCone G fun j => limit.isLimit (G ⋙ eval C j)⟩⟩⟩

theorem hasColimitsOfShape_cartesianSections [∀ j, HasColimitsOfShape K (C.obj ⟨j⟩)]
    [∀ {i j : J} (f : i ⟶ j), PreservesColimitsOfShape K (transition C f)] :
    HasColimitsOfShape K (CartesianSections C) :=
  ⟨fun G => ⟨⟨Pointwise.colimitCocone G fun j => colimit.isColimit (G ⋙ eval C j)⟩⟩⟩

theorem preservesLimitsOfShape_iff_eval {A : Type u₃} [Category.{v₃} A]
    [∀ j, HasLimitsOfShape K (C.obj ⟨j⟩)]
    [∀ {i j : J} (f : i ⟶ j), PreservesLimitsOfShape K (transition C f)]
    (F : A ⥤ CartesianSections C) :
    PreservesLimitsOfShape K F ↔ ∀ j, PreservesLimitsOfShape K (F ⋙ eval C j) := by
  constructor
  · intro _ j
    have : PreservesLimitsOfShape K (eval C j) := ⟨fun {G} =>
      preservesLimit_of_preserves_limit_cone (Pointwise.limitCone G fun j =>
        limit.isLimit (G ⋙ eval C j)).isLimit (Pointwise.evalLimitCone _ j)⟩
    infer_instance
  · intro h
    refine ⟨fun {G} => ⟨fun {c} hc => ⟨?_⟩⟩⟩
    let r := Pointwise.limitCone (G ⋙ F) fun j => limit.isLimit ((G ⋙ F) ⋙ eval C j)
    have : IsIso (r.isLimit.lift (F.mapCone c)) := by
      refine isIso_of_eval _ (fun j => ?_)
      let t : IsLimit ((F ⋙ eval C j).mapCone c) := isLimitOfPreserves _ hc
      let t' := Pointwise.evalLimitCone (G := G ⋙ F) (fun j => limit.isLimit ((G ⋙ F) ⋙ eval C j)) j
      have e : (eval C j).map (r.isLimit.lift (F.mapCone c)) =
          (t.conePointUniqueUpToIso t').hom := by
        refine t'.hom_ext (fun k => ?_)
        refine Eq.trans ?_ (t.conePointUniqueUpToIso_hom_comp t' k).symm
        have h' := congrArg (eval C j).map (r.isLimit.fac (F.mapCone c) k)
        rw [Functor.map_comp] at h'
        exact h'
      rw [e]
      infer_instance
    exact r.isLimit.ofPointIso

theorem preservesColimitsOfShape_iff_eval {A : Type u₃} [Category.{v₃} A]
    [∀ j, HasColimitsOfShape K (C.obj ⟨j⟩)]
    [∀ {i j : J} (f : i ⟶ j), PreservesColimitsOfShape K (transition C f)]
    (F : A ⥤ CartesianSections C) :
    PreservesColimitsOfShape K F ↔ ∀ j, PreservesColimitsOfShape K (F ⋙ eval C j) := by
  constructor
  · intro _ j
    have : PreservesColimitsOfShape K (eval C j) := ⟨fun {G} =>
      preservesColimit_of_preserves_colimit_cocone (Pointwise.colimitCocone G fun j =>
        colimit.isColimit (G ⋙ eval C j)).isColimit (Pointwise.evalColimitCocone _ j)⟩
    infer_instance
  · intro h
    refine ⟨fun {G} => ⟨fun {c} hc => ⟨?_⟩⟩⟩
    let r := Pointwise.colimitCocone (G ⋙ F) fun j => colimit.isColimit ((G ⋙ F) ⋙ eval C j)
    have : IsIso (r.isColimit.desc (F.mapCocone c)) := by
      refine isIso_of_eval _ (fun j => ?_)
      let t : IsColimit ((F ⋙ eval C j).mapCocone c) := isColimitOfPreserves _ hc
      let t' := Pointwise.evalColimitCocone (G := G ⋙ F)
        (fun j => colimit.isColimit ((G ⋙ F) ⋙ eval C j)) j
      have e : (eval C j).map (r.isColimit.desc (F.mapCocone c)) =
          (t'.coconePointUniqueUpToIso t).hom := by
        refine t'.hom_ext (fun k => ?_)
        refine Eq.trans ?_ (t'.comp_coconePointUniqueUpToIso_hom t k).symm
        have h' := congrArg (eval C j).map (r.isColimit.fac (F.mapCocone c) k)
        rw [Functor.map_comp] at h'
        exact h'
      rw [e]
      infer_instance
    exact r.isColimit.ofPointIso

end

/-! ## 2-limits in `Cat_D` -/

section Main

variable (D : ShapeClass.{w, t}) [∀ j, HasDLimits D (C.obj ⟨j⟩)]
  (hC : ∀ {i j : J} (f : i ⟶ j), IsDFunctor D (transition C f))

include hC

/-- The 2-limit of categories of `Cat_D`, along `D`-functors, is in `Cat_D`. -/
theorem cartesianSections_hasDLimits : HasDLimits D (CartesianSections C) where
  hasLimitsOfShape k :=
    have (j : J) : HasLimitsOfShape (D.limShape k) (C.obj ⟨j⟩) := HasDLimits.hasLimitsOfShape k
    have {i j : J} (f : i ⟶ j) := (hC f).1 k
    hasLimitsOfShape_cartesianSections _
  hasColimitsOfShape k :=
    have (j : J) : HasColimitsOfShape (D.colimShape k) (C.obj ⟨j⟩) :=
      HasDLimits.hasColimitsOfShape k
    have {i j : J} (f : i ⟶ j) := (hC f).2 k
    hasColimitsOfShape_cartesianSections _

/-- A functor with values in the 2-limit is a `D`-functor if and only if its components are. -/
theorem isDFunctor_iff_eval {A : Type u₃} [Category.{v₃} A] (F : A ⥤ CartesianSections C) :
    IsDFunctor D F ↔ ∀ j, IsDFunctor D (F ⋙ eval C j) := by
  have hl (k) (j : J) : HasLimitsOfShape (D.limShape k) (C.obj ⟨j⟩) :=
    HasDLimits.hasLimitsOfShape k
  have hc (k) (j : J) : HasColimitsOfShape (D.colimShape k) (C.obj ⟨j⟩) :=
    HasDLimits.hasColimitsOfShape k
  have hl' (k) {i j : J} (f : i ⟶ j) := (hC f).1 k
  have hc' (k) {i j : J} (f : i ⟶ j) := (hC f).2 k
  exact ⟨fun h j => ⟨fun k => (preservesLimitsOfShape_iff_eval _ F).1 (h.1 k) j,
    fun k => (preservesColimitsOfShape_iff_eval _ F).1 (h.2 k) j⟩,
    fun h => ⟨fun k => (preservesLimitsOfShape_iff_eval _ F).2 (fun j => (h j).1 k),
    fun k => (preservesColimitsOfShape_iff_eval _ F).2 (fun j => (h j).2 k)⟩⟩

end Main

/-! ## The pseudofunctor of the `D`-functors with a given source -/

section Hom

variable (D : ShapeClass.{w, t}) (R : Type u₃) [Category.{v₃} R]
  (hC : ∀ {i j : J} (f : i ⟶ j), IsDFunctor D (transition C f))

/-- The transition functor `Hom_D(R, C(i)) ⥤ Hom_D(R, C(j))`. -/
@[simps]
def homMap {i j : J} (f : i ⟶ j) : DFunctor D R (C.obj ⟨i⟩) ⥤ DFunctor D R (C.obj ⟨j⟩) where
  obj G := ⟨G.obj ⋙ transition C f, G.property.comp D (hC f)⟩
  map τ := ObjectProperty.homMk (whiskerRight τ.hom (transition C f))

/-- The unit isomorphism. -/
def homMapId (j : J) : homMap D R hC (𝟙 j) ≅ 𝟭 (DFunctor D R (C.obj ⟨j⟩)) :=
  NatIso.ofComponents (fun G => ObjectProperty.isoMk _
    (isoWhiskerLeft G.obj (Cat.Hom.toNatIso (C.mapId ⟨j⟩)))) (fun τ => by
      ext r
      exact (C.mapId ⟨j⟩).hom.toNatTrans.naturality (τ.hom.app r))

/-- The composition isomorphism. -/
def homMapComp {i j l : J} (f : i ⟶ j) (g : j ⟶ l) :
    homMap D R hC (f ≫ g) ≅ homMap D R hC f ⋙ homMap D R hC g :=
  NatIso.ofComponents (fun G => ObjectProperty.isoMk _
    (isoWhiskerLeft G.obj (Cat.Hom.toNatIso (C.mapComp f.toLoc g.toLoc)))) (fun τ => by
      ext r
      exact (C.mapComp f.toLoc g.toLoc).hom.toNatTrans.naturality (τ.hom.app r))

theorem homMap_eqToHom {i j : J} {f f' : i ⟶ j} (p : f = f') (G : DFunctor D R (C.obj ⟨i⟩))
    (r : R) (h : (homMap D R hC f).toCatHom = (homMap D R hC f').toCatHom)
    (h' : C.map f.toLoc = C.map f'.toLoc) :
    ((eqToHom h).toNatTrans.app G).hom.app r = (eqToHom h').toNatTrans.app (G.obj.obj r) := by
  subst p
  rfl

theorem map₂_eq {i j : J} {f f' : i ⟶ j} (p : f = f') (α : f.toLoc ⟶ f'.toLoc) :
    C.map₂ α = eqToHom (congrArg (fun f => C.map f.toLoc) p) := by
  subst p
  obtain rfl : α = 𝟙 _ := Subsingleton.elim _ _
  exact C.map₂_id _

/-- The pseudofunctor `j ↦ Hom_D(R, C(j))`: the theory represented by `R`, applied to the diagram
`C`. -/
def homPseudo : LocallyDiscrete J ⥤ᵖ Cat.{max u₃ v, max u₃ v₃ u v} :=
  LocallyDiscrete.mkPseudofunctor (fun j => Cat.of (DFunctor D R (C.obj ⟨j⟩)))
    (fun f => (homMap D R hC f).toCatHom) (fun j => Cat.Hom.isoMk (homMapId D R hC j))
    (fun f g => Cat.Hom.isoMk (homMapComp D R hC f g))
    (fun f g h => by
      refine Cat.Hom₂.ext (NatTrans.ext (funext fun G => ObjectProperty.hom_ext _
        (NatTrans.ext (funext fun r => ?_))))
      exact (congrArg (fun t => t.toNatTrans.app (G.obj.obj r))
        ((C.map₂_associator f.toLoc g.toLoc h.toLoc).symm.trans
          (map₂_eq (Category.assoc f g h) _))).trans
          (homMap_eqToHom D R hC (Category.assoc f g h) G r _ _).symm)
    (fun f => by
      refine Cat.Hom₂.ext (NatTrans.ext (funext fun G => ObjectProperty.hom_ext _
        (NatTrans.ext (funext fun r => ?_))))
      exact (congrArg (fun t => t.toNatTrans.app (G.obj.obj r))
        ((C.map₂_left_unitor f.toLoc).symm.trans (map₂_eq (Category.id_comp f) _))).trans
          (homMap_eqToHom D R hC (Category.id_comp f) G r _ _).symm)
    (fun f => by
      refine Cat.Hom₂.ext (NatTrans.ext (funext fun G => ObjectProperty.hom_ext _
        (NatTrans.ext (funext fun r => ?_))))
      exact (congrArg (fun t => t.toNatTrans.app (G.obj.obj r))
        ((C.map₂_right_unitor f.toLoc).symm.trans (map₂_eq (Category.comp_id f) _))).trans
          (homMap_eqToHom D R hC (Category.comp_id f) G r _ _).symm)

variable {D R}

/-- The components of an isomorphism of `D`-functors are isomorphisms. -/
theorem isIso_hom_app {E : Type u₂} [Category.{v₂} E] {X Y : DFunctor D R E} (τ : X ⟶ Y)
    [h : IsIso τ] (r : R) : IsIso (τ.hom.app r) := by
  have : IsIso ((ObjectProperty.ι (fun F : R ⥤ E => IsDFunctor D F)).map τ) := inferInstance
  exact NatIso.isIso_app_of_isIso ((ObjectProperty.ι (fun F : R ⥤ E => IsDFunctor D F)).map τ) r

/-- A transformation of `D`-functors is invertible if its components are. -/
theorem isIso_of_app {E : Type u₂} [Category.{v₂} E] {X Y : DFunctor D R E} (τ : X ⟶ Y)
    (h : ∀ r, IsIso (τ.hom.app r)) : IsIso τ := by
  have : IsIso ((ObjectProperty.ι (fun F : R ⥤ E => IsDFunctor D F)).map τ) :=
    NatIso.isIso_of_isIso_app τ.hom
  exact isIso_of_reflects_iso τ (ObjectProperty.ι _)

/-- A section of `j ↦ Hom_D(R, C(j))`, seen as a functor with values in the sections of `C`. -/
@[simps]
def toLimit (x : CartesianSections (homPseudo D R hC)) : R ⥤ CartesianSections C where
  obj r := ⟨{
    obj := fun j => (x.obj.obj j).obj.obj r
    hom := fun f => (x.obj.hom f).hom.app r
    hom_id := fun j => congrArg (fun t => t.hom.app r) (x.obj.hom_id j)
    hom_comp := fun f g => congrArg (fun t => t.hom.app r) (x.obj.hom_comp f g) }, fun _ _ f =>
      isIso_hom_app (x.obj.hom f) (h := x.property f) r⟩
  map a := ObjectProperty.homMk
    { app := fun j => (x.obj.obj j).obj.map a
      naturality := fun f => (x.obj.hom f).hom.naturality a }
  map_id r := by
    ext j
    exact (x.obj.obj j).obj.map_id r
  map_comp a b := by
    ext j
    exact (x.obj.obj j).obj.map_comp a b

variable [∀ j, HasDLimits D (C.obj ⟨j⟩)]

variable (D R)

/-- The comparison `Hom_D(R, 2-lim C) ⥤ 2-lim Hom_D(R, C(j))`, given by composition with the
functors `2-lim C ⥤ C(j)`. -/
def compare : DFunctor D R (CartesianSections C) ⥤ CartesianSections (homPseudo D R hC) where
  obj G := ⟨{
    obj := fun j => ⟨G.obj ⋙ eval C j, (isDFunctor_iff_eval D hC G.obj).1 G.property j⟩
    hom := fun {i j} f => ObjectProperty.homMk (X := ⟨G.obj ⋙ eval C j,
        (isDFunctor_iff_eval D hC G.obj).1 G.property j⟩)
      (Y := (homMap D R hC f).obj ⟨G.obj ⋙ eval C i,
        (isDFunctor_iff_eval D hC G.obj).1 G.property i⟩)
      { app := fun r => (G.obj.obj r).obj.hom f
        naturality := fun _ _ a => (G.obj.map a).hom.naturality f }
    hom_id := fun j => ObjectProperty.hom_ext _ (NatTrans.ext (funext fun r =>
      (G.obj.obj r).obj.hom_id j))
    hom_comp := fun f g => ObjectProperty.hom_ext _ (NatTrans.ext (funext fun r =>
      (G.obj.obj r).obj.hom_comp f g)) }, fun _ _ f =>
        isIso_of_app _ (fun r => (G.obj.obj r).property f)⟩
  map τ := ObjectProperty.homMk
    { app := fun j => ObjectProperty.homMk (whiskerRight τ.hom (eval C j))
      naturality := fun f => ObjectProperty.hom_ext _ (NatTrans.ext (funext fun r =>
        (τ.hom.app r).hom.naturality f)) }

/-- 4gynb9uTEE4-8276 (2:17:56) [prop] A representable theory `T(C) = Hom_D(R, C)` commutes with the
2-limits: `T(2-lim C) ≌ 2-lim T(C(j))`, for a pseudofunctor `C` on a 1-category with values in
`Cat_D`. -/
@[buffalo "4gynb9uTEE4-8276"]
theorem representable_commutes : (compare D R hC).IsEquivalence where
  faithful := ⟨fun {G G' τ τ'} h => by
    ext r j
    exact congrArg (fun t => ((t.hom.app j).hom).app r) h⟩
  full := ⟨fun {G G'} σ => ⟨ObjectProperty.homMk
    { app := fun r => ObjectProperty.homMk
        { app := fun j => (σ.hom.app j).hom.app r
          naturality := fun f => congrArg (fun t => t.hom.app r) (σ.hom.naturality f) }
      naturality := fun r r' a => by
        ext j
        exact (σ.hom.app j).hom.naturality a }, rfl⟩⟩
  essSurj := ⟨fun x => ⟨⟨toLimit hC x, (isDFunctor_iff_eval D hC _).2 fun j =>
    (x.obj.obj j).property⟩, ⟨ObjectProperty.isoMk _ (Sections.mkIso (fun j =>
      ObjectProperty.isoMk _ (Iso.refl ((x.obj.obj j).obj))) (fun i j f => by
        refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun r => ?_))
        refine (Category.id_comp _).trans ?_
        refine Eq.trans ?_ (congrArg _ ((transition C f).map_id _)).symm
        exact (Category.comp_id _).symm))⟩⟩⟩

end Hom

/-! ## Exactness properties -/

section Exactness

variable (D : ShapeClass.{w, t}) {R : Type u₂} [Category.{v₂} R] {R' : Type u₃} [Category.{v₃} R']
  {H : R ⥤ R'} (hH : IsDFunctor D H)

/-- Restriction `Hom_D(R', C) ⥤ Hom_D(R, C)` along the `D`-functor `H : R ⥤ R'`. The exactness
properties given by `H` require that this functor be faithful, fully faithful, or an
equivalence. -/
@[simps]
def precompD (E : Type u) [Category.{v} E] : DFunctor D R' E ⥤ DFunctor D R E where
  obj G := ⟨H ⋙ G.obj, hH.comp D G.property⟩
  map τ := ObjectProperty.homMk (whiskerLeft H τ.hom)

variable [∀ j, HasDLimits D (C.obj ⟨j⟩)]
  (hC : ∀ {i j : J} (f : i ⟶ j), IsDFunctor D (transition C f))

/-- The component at `j` of a `D`-functor with values in the 2-limit. -/
abbrev comp {A : Type u₄} [Category.{v₄} A] (G : DFunctor D A (CartesianSections C)) (j : J) :
    DFunctor D A (C.obj ⟨j⟩) :=
  ⟨G.obj ⋙ eval C j, (isDFunctor_iff_eval D hC G.obj).1 G.property j⟩

include hC

/-- 4gynb9uTEE4-8802 (2:26:42) [prop] The categories `C` of `Cat_D` such that
`Hom_D(R', C) ⥤ Hom_D(R, C)` is faithful are stable under 2-limits. -/
@[buffalo "4gynb9uTEE4-8802"]
theorem faithful_of_eval (h : ∀ j, (precompD D hH (C.obj ⟨j⟩)).Faithful) :
    (precompD D hH (CartesianSections C)).Faithful := by
  refine ⟨fun {G G' τ τ'} e => ObjectProperty.hom_ext _ (NatTrans.ext (funext fun r =>
    ObjectProperty.hom_ext _ (Sections.hom_ext fun j => ?_)))⟩
  have key := (h j).map_injective (X := comp D hC G j) (Y := comp D hC G' j)
    (a₁ := ObjectProperty.homMk (Functor.whiskerRight τ.hom (eval C j)))
    (a₂ := ObjectProperty.homMk (Functor.whiskerRight τ'.hom (eval C j)))
    (ObjectProperty.hom_ext _ (NatTrans.ext (funext fun r =>
      congrArg (fun t => (t.hom.app r).hom.app j) e)))
  exact congrArg (fun t => t.hom.app r) key

/-- 4gynb9uTEE4-8802 (2:26:42) [prop] The categories `C` of `Cat_D` such that
`Hom_D(R', C) ⥤ Hom_D(R, C)` is fully faithful are stable under 2-limits. -/
@[buffalo "4gynb9uTEE4-8802"]
theorem full_of_eval (h : ∀ j, (precompD D hH (C.obj ⟨j⟩)).Faithful)
    (h' : ∀ j, (precompD D hH (C.obj ⟨j⟩)).Full) :
    (precompD D hH (CartesianSections C)).Full := by
  refine ⟨fun {G G'} σ => ?_⟩
  choose τ hτ using fun j => (h' j).map_surjective (X := comp D hC G j) (Y := comp D hC G' j)
    (ObjectProperty.homMk (Functor.whiskerRight σ.hom (eval C j)))
  have hτ' (j : J) (r : R) : (τ j).hom.app (H.obj r) = (σ.hom.app r).hom.app j :=
    congrArg (fun t => t.hom.app r) (hτ j)
  have nat {i j : J} (f : i ⟶ j) (r : R') : (τ j).hom.app r ≫ (G'.obj.obj r).obj.hom f =
      (G.obj.obj r).obj.hom f ≫ (transition C f).map ((τ i).hom.app r) := by
    let θ (G : DFunctor D R' (CartesianSections C)) :
        comp D hC G j ⟶ (homMap D R' hC f).obj (comp D hC G i) :=
      ((compare D R' hC).obj G).obj.hom f
    have key := (h j).map_injective (a₁ := τ j ≫ θ G') (a₂ := θ G ≫ (homMap D R' hC f).map (τ i))
      (ObjectProperty.hom_ext _ (NatTrans.ext (funext fun r => by
        change (τ j).hom.app (H.obj r) ≫ (G'.obj.obj (H.obj r)).obj.hom f =
          (G.obj.obj (H.obj r)).obj.hom f ≫ (transition C f).map ((τ i).hom.app (H.obj r))
        rw [hτ', hτ']
        exact (σ.hom.app r).hom.naturality f)))
    exact congrArg (fun t => t.hom.app r) key
  refine ⟨ObjectProperty.homMk
    { app := fun r => ObjectProperty.homMk
        { app := fun j => (τ j).hom.app r
          naturality := fun f => nat f r }
      naturality := fun r r' a => ?_ }, ?_⟩
  · ext j
    exact (τ j).hom.naturality a
  · ext r j
    exact hτ' j r

/-- 4gynb9uTEE4-8802 (2:26:42) [prop] The categories `C` of `Cat_D` such that
`Hom_D(R', C) ⥤ Hom_D(R, C)` is an equivalence are stable under 2-limits. -/
@[buffalo "4gynb9uTEE4-8802"]
theorem isEquivalence_of_eval (h : ∀ j, (precompD D hH (C.obj ⟨j⟩)).IsEquivalence) :
    (precompD D hH (CartesianSections C)).IsEquivalence where
  faithful := faithful_of_eval D hH hC fun j => (h j).faithful
  full := full_of_eval D hH hC (fun j => (h j).faithful) fun j => (h j).full
  essSurj := ⟨fun G => by
    let P (j : J) := precompD D hH (C.obj ⟨j⟩)
    let G' (j : J) : DFunctor D R' (C.obj ⟨j⟩) := (P j).objPreimage (comp D hC G j)
    let e (j : J) : (P j).obj (G' j) ≅ comp D hC G j := (P j).objObjPreimageIso _
    let y := ((compare D R hC).obj G).obj
    let y' {i j : J} (f : i ⟶ j) : comp D hC G j ⟶ (homMap D R hC f).obj (comp D hC G i) := y.hom f
    let g {i j : J} (f : i ⟶ j) : (P j).obj (G' j) ⟶ (P j).obj ((homMap D R' hC f).obj (G' i)) :=
      (e j).hom ≫ y' f ≫ (homMap D R hC f).map (e i).inv
    let g' {i j : J} (f : i ⟶ j) : G' j ⟶ (homMap D R' hC f).obj (G' i) := (P j).preimage (g f)
    let a (r : R) (j : J) : (G' j).obj.obj (H.obj r) ≅ (G.obj.obj r).obj.obj j :=
      ((ObjectProperty.ι _).mapIso (e j)).app r
    have hg {i j : J} (f : i ⟶ j) (r : R) :
        (g' f).hom.app (H.obj r) = conj (G.obj.obj r).obj (a r) f :=
      congrArg (fun t => t.hom.app r) ((P j).map_preimage (g f))
    let z : CartesianSections (homPseudo D R' hC) := ⟨{
      obj := G'
      hom := g'
      hom_id := fun j => (P j).map_injective (ObjectProperty.hom_ext _ (NatTrans.ext
        (funext fun r => (hg (𝟙 j) r).trans (conj_id _ _ j))))
      hom_comp := fun {i j l} f g => (P l).map_injective (ObjectProperty.hom_ext _ (NatTrans.ext
        (funext fun r => by
          refine (hg (f ≫ g) r).trans ((conj_comp _ _ f g).trans ?_)
          rw [← hg, ← hg]
          rfl))) },
      fun i j f => by
        have : IsIso (y' f) := ((compare D R hC).obj G).property f
        have : IsIso (g f) := inferInstanceAs
          (IsIso ((e j).hom ≫ y' f ≫ (homMap D R hC f).map (e i).inv))
        have : IsIso ((P j).map (g' f)) := by
          rw [(P j).map_preimage]
          infer_instance
        exact isIso_of_reflects_iso (g' f) (P j)⟩
    refine ⟨⟨toLimit hC z, (isDFunctor_iff_eval D hC _).2 fun j => (G' j).property⟩,
      ⟨ObjectProperty.isoMk _ (NatIso.ofComponents (fun r => ObjectProperty.isoMk _
        (Sections.mkIso (a r) fun i j f => ?_))
          fun {r r'} a => ?_)⟩⟩
    · refine (hom_conj _ (a r) f).trans ?_
      rw [← hg]
      rfl
    · ext j
      exact (e j).hom.hom.naturality a⟩

end Exactness

end

end Buffalo.RelativeLimits
