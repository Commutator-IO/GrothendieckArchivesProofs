/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.OppositeAlgebraic
public import Buffalo.CategoryTheory.TwoLimits
import Grothendieck.Attr

/-!
# The theory represented by a 2-colimit

`D` is a class of limits and colimits, `Ψ` a pseudofunctor from the 1-category `K` to categories,
with values in `Cat_D` and transition functors in `Cat_D`.

## Main results

* `cohomPseudo`: the pseudofunctor `k ↦ Hom_D(Ψ(k), E)` on `Kᵒᵖ`: the diagram of the theories
  represented by the `Ψ(k)`, computed at `E`;
* `IsTwoColimit`: `X`, with a pseudo-cocone `ξ`, is the 2-colimit of `Ψ` in `Cat_D` if
  `Hom_D(X, E) ⥤ 2-lim Hom_D(Ψ(k), E)` is an equivalence for every `E` of `Cat_D`, that is, if it
  represents the 2-limit of the theories;
* `IsBicolimitD.isTwoColimit`: for a strict diagram, the 2-colimits of
  `Buffalo.CategoryTheory.RelativeLimits`, defined by functors on the Grothendieck construction,
  have this property;
* `exists_isTwoColimit_limits`: for the small limits, the 2-colimit of a small diagram of algebraic
  categories exists and is algebraic;
* `amalgamatedSum_isTwoColimit`: the amalgamated sum in `Cat_D` represents the 2-fibre product of
  the theories.

## References

* the Buffalo lectures on topos theory (1973), video `PqCQM3Pcl6Q`, 9:12:18, 9:17:10, 9:21:06, and
  video `4gynb9uTEE4`, 1:57:30
-/

@[expose] public section

universe w t v v₁ v₂ v₃ u u₁ u₂ u₃

open CategoryTheory Limits Opposite Functor Bicategory
open Buffalo.Topos.Envelope

namespace Buffalo.RelativeLimits

noncomputable section

variable (D : ShapeClass.{w, t}) {K : Type u₁} [Category.{v₁} K]
  (Ψ : LocallyDiscrete K ⥤ᵖ Cat.{v, u})
  (hΨ : ∀ {i j : K} (f : i ⟶ j), IsDFunctor D (transition Ψ f))

section Pseudo

variable (E : Type u₂) [Category.{v₂} E]

/-- The transition functor `Hom_D(Ψ(j), E) ⥤ Hom_D(Ψ(i), E)` of `f : i ⟶ j`. -/
@[simps]
def cohomMap {i j : K} (f : i ⟶ j) : DFunctor D (Ψ.obj ⟨j⟩) E ⥤ DFunctor D (Ψ.obj ⟨i⟩) E where
  obj G := ⟨transition Ψ f ⋙ G.obj, (hΨ f).comp D G.property⟩
  map τ := ObjectProperty.homMk (Functor.whiskerLeft (transition Ψ f) τ.hom)

/-- The unit isomorphism. -/
def cohomMapId (j : K) : cohomMap D Ψ hΨ E (𝟙 j) ≅ 𝟭 (DFunctor D (Ψ.obj ⟨j⟩) E) :=
  NatIso.ofComponents (fun G => ObjectProperty.isoMk _
    (isoWhiskerRight (Cat.Hom.toNatIso (Ψ.mapId ⟨j⟩)) G.obj)) (fun τ => by
      ext r
      exact (τ.hom.naturality ((Ψ.mapId ⟨j⟩).hom.toNatTrans.app r)).symm)

/-- The composition isomorphism. -/
def cohomMapComp {i j l : K} (f : i ⟶ j) (g : j ⟶ l) :
    cohomMap D Ψ hΨ E (f ≫ g) ≅ cohomMap D Ψ hΨ E g ⋙ cohomMap D Ψ hΨ E f :=
  NatIso.ofComponents (fun G => ObjectProperty.isoMk _
    (isoWhiskerRight (Cat.Hom.toNatIso (Ψ.mapComp f.toLoc g.toLoc)) G.obj)) (fun τ => by
      ext r
      exact (τ.hom.naturality ((Ψ.mapComp f.toLoc g.toLoc).hom.toNatTrans.app r)).symm)

theorem cohomMap_eqToHom {i j : K} {f f' : i ⟶ j} (p : f = f') (G : DFunctor D (Ψ.obj ⟨j⟩) E)
    (r : Ψ.obj ⟨i⟩) (h : (cohomMap D Ψ hΨ E f).toCatHom = (cohomMap D Ψ hΨ E f').toCatHom)
    (h' : Ψ.map f.toLoc = Ψ.map f'.toLoc) :
    ((eqToHom h).toNatTrans.app G).hom.app r = G.obj.map ((eqToHom h').toNatTrans.app r) := by
  subst p
  exact (G.obj.map_id _).symm

theorem map₂_assoc_inv {a b c d : LocallyDiscrete K} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    Ψ.map₂ (α_ f g h).inv = (Ψ.mapComp f (g ≫ h)).hom ≫ Ψ.map f ◁ (Ψ.mapComp g h).hom ≫
      (α_ (Ψ.map f) (Ψ.map g) (Ψ.map h)).inv ≫ (Ψ.mapComp f g).inv ▷ Ψ.map h ≫
        (Ψ.mapComp (f ≫ g) h).inv := by
  rw [← cancel_epi (Ψ.map₂ (α_ f g h).hom), ← Ψ.map₂_comp, Iso.hom_inv_id, Ψ.map₂_id,
    Ψ.map₂_associator]
  simp

omit [Category.{v₁} K] in
theorem map_comp₄ {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B] (G : A ⥤ B)
    {x y z s o : A} (a : x ⟶ y) (b : y ⟶ z) (c : z ⟶ s) (d : s ⟶ o) :
    G.map a ≫ G.map b ≫ 𝟙 _ ≫ G.map c ≫ G.map d = G.map (a ≫ b ≫ c ≫ d) := by simp

omit [Category.{v₁} K] in
theorem map_comp₂ {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B] (G : A ⥤ B)
    {x y z : A} (a : x ⟶ y) (b : y ⟶ z) :
    G.map a ≫ G.map b ≫ 𝟙 _ = G.map (a ≫ b) := by simp

/-- The associativity, evaluated at an object. -/
theorem assoc_app {a b c d : K} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) (r : Ψ.obj ⟨a⟩)
    (p : f ≫ g ≫ h = (f ≫ g) ≫ h) :
    (Ψ.mapComp f.toLoc (g ≫ h).toLoc).hom.toNatTrans.app r ≫
      (Ψ.mapComp g.toLoc h.toLoc).hom.toNatTrans.app ((transition Ψ f).obj r) ≫
        (transition Ψ h).map ((Ψ.mapComp f.toLoc g.toLoc).inv.toNatTrans.app r) ≫
          (Ψ.mapComp (f ≫ g).toLoc h.toLoc).inv.toNatTrans.app r =
      (eqToHom (congrArg (fun f => Ψ.map f.toLoc) p)).toNatTrans.app r := by
  refine Eq.trans ?_ (congrArg (fun t => t.toNatTrans.app r)
    ((map₂_assoc_inv Ψ f.toLoc g.toLoc h.toLoc).symm.trans (map₂_eq p _)))
  exact (map_comp₄ (𝟭 _) _ _ _ _).symm

theorem comp_id_app {a b : K} (f : a ⟶ b) (r : Ψ.obj ⟨a⟩) (p : f ≫ 𝟙 b = f) :
    (Ψ.mapComp f.toLoc (𝟙 b).toLoc).hom.toNatTrans.app r ≫
      (Ψ.mapId ⟨b⟩).hom.toNatTrans.app ((transition Ψ f).obj r) =
      (eqToHom (congrArg (fun f => Ψ.map f.toLoc) p)).toNatTrans.app r := by
  refine Eq.trans ?_ (congrArg (fun t => t.toNatTrans.app r)
    ((Ψ.map₂_right_unitor f.toLoc).symm.trans (map₂_eq p _)))
  exact (map_comp₂ (𝟭 _) _ _).symm

theorem id_comp_app {a b : K} (f : a ⟶ b) (r : Ψ.obj ⟨a⟩) (p : 𝟙 a ≫ f = f) :
    (Ψ.mapComp (𝟙 a).toLoc f.toLoc).hom.toNatTrans.app r ≫
      (transition Ψ f).map ((Ψ.mapId ⟨a⟩).hom.toNatTrans.app r) =
      (eqToHom (congrArg (fun f => Ψ.map f.toLoc) p)).toNatTrans.app r := by
  refine Eq.trans ?_ (congrArg (fun t => t.toNatTrans.app r)
    ((Ψ.map₂_left_unitor f.toLoc).symm.trans (map₂_eq p _)))
  exact (map_comp₂ (𝟭 _) _ _).symm

/-- The pseudofunctor `k ↦ Hom_D(Ψ(k), E)` on `Kᵒᵖ`: the values at `E` of the theories represented
by the `Ψ(k)`. -/
def cohomPseudo : LocallyDiscrete Kᵒᵖ ⥤ᵖ Cat.{max u v₂, max u v u₂ v₂} :=
  LocallyDiscrete.mkPseudofunctor (fun k => Cat.of (DFunctor D (Ψ.obj ⟨k.unop⟩) E))
    (fun f => (cohomMap D Ψ hΨ E f.unop).toCatHom)
    (fun k => Cat.Hom.isoMk (cohomMapId D Ψ hΨ E k.unop))
    (fun f g => Cat.Hom.isoMk (cohomMapComp D Ψ hΨ E g.unop f.unop))
    (fun {_ _ _ _} f g h => by
      refine Cat.Hom₂.ext (NatTrans.ext (funext fun G => ObjectProperty.hom_ext _
        (NatTrans.ext (funext fun r => ?_))))
      have p : h.unop ≫ g.unop ≫ f.unop = (h.unop ≫ g.unop) ≫ f.unop := (Category.assoc _ _ _).symm
      refine Eq.trans ?_ (cohomMap_eqToHom D Ψ hΨ E p G r _ (congrArg (fun f => Ψ.map f.toLoc)
        p)).symm
      exact (map_comp₄ G.obj _ _ _ _).trans
        (congrArg G.obj.map (assoc_app Ψ h.unop g.unop f.unop r p)))
    (fun f => by
      refine Cat.Hom₂.ext (NatTrans.ext (funext fun G => ObjectProperty.hom_ext _
        (NatTrans.ext (funext fun r => ?_))))
      have p : f.unop ≫ 𝟙 _ = f.unop := Category.comp_id _
      refine Eq.trans ?_ (cohomMap_eqToHom D Ψ hΨ E p G r _ (congrArg (fun f => Ψ.map f.toLoc)
        p)).symm
      exact (map_comp₂ G.obj _ _).trans (congrArg G.obj.map (comp_id_app Ψ f.unop r p)))
    (fun f => by
      refine Cat.Hom₂.ext (NatTrans.ext (funext fun G => ObjectProperty.hom_ext _
        (NatTrans.ext (funext fun r => ?_))))
      have p : 𝟙 _ ≫ f.unop = f.unop := Category.id_comp _
      refine Eq.trans ?_ (cohomMap_eqToHom D Ψ hΨ E p G r _ (congrArg (fun f => Ψ.map f.toLoc)
        p)).symm
      exact (map_comp₂ G.obj _ _).trans (congrArg G.obj.map (id_comp_app Ψ f.unop r p)))

variable {D Ψ hΨ} {E}

theorem hom_id_app (x : Sections (cohomPseudo D Ψ hΨ E)) (j : Kᵒᵖ) (p : Ψ.obj ⟨j.unop⟩) :
    (x.hom (𝟙 j)).hom.app p = (x.obj j).obj.map ((Ψ.mapId ⟨j.unop⟩).inv.toNatTrans.app p) :=
  congrArg (fun t => t.hom.app p) (x.hom_id j)

theorem hom_comp_app (x : Sections (cohomPseudo D Ψ hΨ E)) {i j k : Kᵒᵖ} (f : i ⟶ j) (g : j ⟶ k)
    (p : Ψ.obj ⟨k.unop⟩) : (x.hom (f ≫ g)).hom.app p =
      (x.hom g).hom.app p ≫ (x.hom f).hom.app ((transition Ψ g.unop).obj p) ≫
        (x.obj i).obj.map ((Ψ.mapComp g.unop.toLoc f.unop.toLoc).inv.toNatTrans.app p) :=
  congrArg (fun t => t.hom.app p) (x.hom_comp f g)

/-- A pseudo-cocone with vertex `X`, composed with the `D`-functors `X ⥤ E`: the functor
`Hom_D(X, E) ⥤ 2-lim Hom_D(Ψ(k), E)`. -/
def cocompare {X : Type u₃} [Category.{v₃} X] (ξ : CartesianSections (cohomPseudo D Ψ hΨ X)) :
    DFunctor D X E ⥤ CartesianSections (cohomPseudo D Ψ hΨ E) where
  obj r := ⟨{
    obj := fun k => ⟨(ξ.obj.obj k).obj ⋙ r.obj, (ξ.obj.obj k).property.comp D r.property⟩
    hom := fun {i j} f => ObjectProperty.homMk (X := ⟨(ξ.obj.obj j).obj ⋙ r.obj,
        (ξ.obj.obj j).property.comp D r.property⟩)
      (Y := (cohomMap D Ψ hΨ E f.unop).obj ⟨(ξ.obj.obj i).obj ⋙ r.obj,
        (ξ.obj.obj i).property.comp D r.property⟩) (Functor.whiskerRight (ξ.obj.hom f).hom r.obj)
    hom_id := fun j => ObjectProperty.hom_ext _ (NatTrans.ext (funext fun p =>
      congrArg r.obj.map (hom_id_app ξ.obj j p)))
    hom_comp := fun f g => ObjectProperty.hom_ext _ (NatTrans.ext (funext fun p =>
      (congrArg r.obj.map (hom_comp_app ξ.obj f g p)).trans
        ((r.obj.map_comp _ _).trans (congrArg _ (r.obj.map_comp _ _))))) }, fun i j f =>
      isIso_of_app _ fun p =>
        have := isIso_hom_app (ξ.obj.hom f) (h := ξ.property f) p
        inferInstanceAs (IsIso (r.obj.map ((ξ.obj.hom f).hom.app p)))⟩
  map τ := ObjectProperty.homMk
    { app := fun k => ObjectProperty.homMk (Functor.whiskerLeft (ξ.obj.obj k).obj τ.hom)
      naturality := fun f => ObjectProperty.hom_ext _ (NatTrans.ext (funext fun p =>
        (τ.hom.naturality ((ξ.obj.hom f).hom.app p)).symm)) }

/-- `X`, with the pseudo-cocone `ξ`, is the 2-colimit of `Ψ` in `Cat_D`: for every `E` in `Cat_D`,
the functor `Hom_D(X, E) ⥤ 2-lim Hom_D(Ψ(k), E)` is an equivalence. In other words, `X` represents
the 2-limit of the theories represented by the `Ψ(k)`. -/
structure IsTwoColimit (X : Type u) [Category.{v} X]
    (ξ : CartesianSections (cohomPseudo D Ψ hΨ X)) : Prop where
  hasDLimits : HasDLimits D X
  isEquivalence (E : Type u) [Category.{v} E] [HasDLimits D E] :
    (cocompare (E := E) ξ).IsEquivalence

end Pseudo

/-! ## Strict diagrams -/

section Strict

omit [Category.{v₁} K]

variable {D} {J : Type v} [SmallCategory J] {Φ : J ⥤ Cat.{v, v + 1}}
  (hΦ : ∀ {i j : J} (f : i ⟶ j), IsDFunctor D (Φ.map f).toFunctor)
  {E : Type u} [Category.{v} E]

omit [Category.{v} E] in
theorem mapId_inv_app (i : J) (p : Φ.obj i) (h : (Φ.map (𝟙 i)).toFunctor.obj p = p) :
    (Φ.toPseudofunctor'.mapId ⟨i⟩).inv.toNatTrans.app p = eqToHom h.symm :=
  Cat.eqToHom_app _ _ (Φ.map_id i).symm p

omit [Category.{v} E] in
theorem mapComp_inv_app {i j k : J} (f : i ⟶ j) (g : j ⟶ k) (p : Φ.obj i)
    (h : (Φ.map (f ≫ g)).toFunctor.obj p = (Φ.map g).toFunctor.obj ((Φ.map f).toFunctor.obj p)) :
    (Φ.toPseudofunctor'.mapComp f.toLoc g.toLoc).inv.toNatTrans.app p = eqToHom h.symm :=
  Cat.eqToHom_app _ _ (Φ.map_comp f g).symm p

theorem inv_eq_map {A : Type u₁} [Category.{v₁} A] (G : A ⥤ E) {a b : A} (h : a = b)
    (s : G.obj a ≅ G.obj b) : s.hom = G.map (eqToHom h) ↔ s.inv = G.map (eqToHom h.symm) := by
  subst h
  rw [eqToHom_refl, G.map_id]
  constructor
  · intro h
    rw [Iso.inv_eq_inv s (Iso.refl _) |>.2 h]
    rfl
  · intro h
    rw [Iso.inv_eq_inv s (Iso.refl _) |>.1 h]
    rfl

theorem inv_eq_comp {A : Type u₁} [Category.{v₁} A] (G : A ⥤ E) {a b : A} {c d : E} (h : a = b)
    (s : G.obj a ≅ d) (s₁ : G.obj b ≅ c) (s₂ : c ≅ d) :
    s.hom = G.map (eqToHom h) ≫ s₁.hom ≫ s₂.hom ↔
      s.inv = s₂.inv ≫ s₁.inv ≫ G.map (eqToHom h.symm) := by
  subst h
  rw [eqToHom_refl, G.map_id, Category.id_comp, Category.comp_id]
  exact (Iso.inv_eq_inv s (s₁ ≪≫ s₂)).symm

/-- A pseudo-cocone in the sense of `Diag.PsCocone`, made of `D`-functors, as a section. -/
def toSection (N : (diag Φ).PsCocone E) (hN : ∀ i, IsDFunctor D (N.G i)) :
    CartesianSections (cohomPseudo D Φ.toPseudofunctor' hΦ E) := ⟨{
  obj := fun k => ⟨N.G k.unop, hN k.unop⟩
  hom := fun {i j} f => ObjectProperty.homMk (X := ⟨N.G j.unop, hN j.unop⟩)
    (Y := (cohomMap D Φ.toPseudofunctor' hΦ E f.unop).obj ⟨N.G i.unop, hN i.unop⟩)
    (N.e f.unop).inv
  hom_id := fun j => ObjectProperty.hom_ext _ (NatTrans.ext (funext fun p => by
    have h := N.e_id j.unop p
    rw [diag_mapId_app] at h
    refine ((inv_eq_map (N.G j.unop) _ ((N.e (𝟙 j.unop)).app p)).1 h).trans ?_
    exact congrArg (N.G j.unop).map (mapId_inv_app j.unop p (eqId Φ _ p).symm).symm))
  hom_comp := fun f g => ObjectProperty.hom_ext _ (NatTrans.ext (funext fun p => by
    have h := N.e_comp g.unop f.unop p
    rw [diag_mapComp_app] at h
    refine ((inv_eq_comp (N.G _) _ ((N.e (g.unop ≫ f.unop)).app p) ((N.e f.unop).app _)
      ((N.e g.unop).app p)).1 h).trans ?_
    exact congrArg (fun t => _ ≫ _ ≫ (N.G _).map t)
      (mapComp_inv_app g.unop f.unop p (eqComp Φ _ _ p).symm).symm)) },
  fun i j f => isIso_of_app _ fun p => ((N.e f.unop).symm.app p).isIso_hom⟩

/-- A section, as a pseudo-cocone. -/
def ofSection (x : CartesianSections (cohomPseudo D Φ.toPseudofunctor' hΦ E)) :
    (diag Φ).PsCocone E where
  G i := (x.obj.obj (op i)).obj
  e {i j} f := (NatIso.ofComponents (F := (x.obj.obj (op i)).obj)
    (G := (Φ.map f).toFunctor ⋙ (x.obj.obj (op j)).obj) (fun p : Φ.obj i => @asIso _ _ _ _
    ((x.obj.hom f.op).hom.app p) (isIso_hom_app (x.obj.hom f.op) (h := x.property f.op) p))
    (fun h => (x.obj.hom f.op).hom.naturality h)).symm
  e_id i p := by
    rw [diag_mapId_app]
    refine (inv_eq_map (x.obj.obj (op i)).obj _ (@asIso _ _ _ _ ((x.obj.hom (𝟙 (op i))).hom.app p)
      (isIso_hom_app _ (h := x.property _) p)).symm).2 ?_
    refine (hom_id_app x.obj (op i) p).trans ?_
    exact congrArg (x.obj.obj (op i)).obj.map (mapId_inv_app i p (eqId Φ _ p).symm)
  e_comp {i j k} f g p := by
    rw [diag_mapComp_app]
    refine (inv_eq_comp (x.obj.obj (op k)).obj _ (@asIso _ _ _ _
      ((x.obj.hom (g.op ≫ f.op)).hom.app p) (isIso_hom_app _ (h := x.property _) p)).symm
      (@asIso _ _ _ _ ((x.obj.hom g.op).hom.app ((Φ.map f).toFunctor.obj p))
        (isIso_hom_app _ (h := x.property _) _)).symm
      (@asIso _ _ _ _ ((x.obj.hom f.op).hom.app p)
        (isIso_hom_app _ (h := x.property _) p)).symm).2 ?_
    refine (hom_comp_app x.obj g.op f.op p).trans ?_
    exact congrArg (fun t => _ ≫ _ ≫ (x.obj.obj (op k)).obj.map t) (mapComp_inv_app f g p
      (eqComp Φ _ _ p).symm)

theorem PsCocone.functor_isPseudoCoconeD (N : (diag Φ).PsCocone E)
    (hN : ∀ i, IsDFunctor D (N.G i)) : IsPseudoCoconeD D Φ N.functor := by
  constructor
  · intro x y f hf
    exact IsIso.comp_isIso' ((N.e f.base).symm.app x.fiber).isIso_hom
      (Functor.map_isIso (N.G y.base) f.fiber)
  · intro k
    refine (hN k).of_iso D ?_
    exact NatIso.ofComponents (fun p => Iso.refl _) (fun h =>
      (Category.comp_id _).trans ((functor_map_vert N h).symm.trans (Category.id_comp _).symm))

/-- PqCQM3Pcl6Q-33430 (9:17:10) [prop] For a diagram `Φ` of categories of `Cat_D`, the 2-colimit
`X` of `Φ` in `Cat_D` represents the 2-limit of the theories represented by the `Φ(k)`, computed
objectwise: `Hom_D(X, E) ≌ 2-lim Hom_D(Φ(k), E)`. (The 2-colimit is the one of `IsBicolimitD`,
defined by the pseudo-cocones; the diagram is strict. For a pseudofunctor the statement is the
definition `IsTwoColimit`.) -/
@[buffalo "PqCQM3Pcl6Q-33430"]
theorem IsBicolimitD.isTwoColimit {X : Type (v + 1)} [Category.{v} X] {G : Grothendieck Φ ⥤ X}
    (h : IsBicolimitD D Φ X G) :
    IsTwoColimit X (toSection hΦ (psOf G h.isPseudoCocone.1) h.isPseudoCocone.2) where
  hasDLimits := h.hasDLimits
  isEquivalence E _ _ :=
    { faithful := ⟨fun {r r' τ τ'} e => ObjectProperty.hom_ext _
        ((h.bijective E r.obj r'.obj r.property r'.property).1 (NatTrans.ext (funext fun x =>
          congrArg (fun t => (t.hom.app (op x.base)).hom.app x.fiber) e)))⟩
      full := ⟨fun {r r'} σ => by
        obtain ⟨τ, hτ⟩ := (h.bijective E r.obj r'.obj r.property r'.property).2
          { app := fun x => (σ.hom.app (op x.base)).hom.app x.fiber
            naturality := fun x y a => naturality_of_cc_vert (F := G ⋙ r.obj) (G := G ⋙ r'.obj)
              (fun x => (σ.hom.app (op x.base)).hom.app x.fiber)
              (fun f p => (congrArg (fun t => t.hom.app p) (σ.hom.naturality f.op)).symm)
              (fun {i p q} a => (σ.hom.app (op i)).hom.naturality a) a }
        refine ⟨ObjectProperty.homMk τ, ?_⟩
        exact ObjectProperty.hom_ext _ (Sections.hom_ext fun k => ObjectProperty.hom_ext _
          (NatTrans.ext (funext fun p => congrArg (fun t => t.app ⟨k.unop, p⟩) hτ)))⟩
      essSurj := ⟨fun x => by
        let N := ofSection hΦ x
        obtain ⟨r, hr, ⟨e⟩⟩ := h.exists_lift E N.functor
          (PsCocone.functor_isPseudoCoconeD N fun i => (x.obj.obj (op i)).property)
        refine ⟨⟨r, hr⟩, ⟨ObjectProperty.isoMk _ (Sections.mkIso (fun k => ObjectProperty.isoMk _
          (NatIso.ofComponents (fun p => e.app ⟨k.unop, p⟩) fun {p q} a => ?_)) fun i j f => ?_)⟩⟩
        · refine (e.hom.naturality (vert a)).trans ?_
          exact congrArg (_ ≫ ·) (functor_map_vert N a)
        · refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun p => ?_))
          refine Eq.trans ?_ (e.hom.naturality (cc f.unop p)).symm
          exact congrArg (_ ≫ ·) (functor_map_cc N f.unop p).symm⟩ }

end Strict

/-! ## Small limits -/

section Limits

variable {J : Type v} [SmallCategory J] (Φ : J ⥤ Cat.{v, v + 1})
  (hΦ : ∀ {i j : J} (f : i ⟶ j), IsDFunctor ShapeClass.limits.{v} (Φ.map f).toFunctor)
  (h : ∀ j, IsDAlgebraic ShapeClass.limits.{v} (Φ.obj j))

include h

/-- 4gynb9uTEE4-7050 (1:57:30) [prop] For small limits: the 2-limit of a small diagram of algebraic
theories, represented by the `Φ(j)` and by continuous functors, is represented by the 2-colimit of
the `Φ(j)`, which exists and is algebraic. (Any small diagram is allowed; the base of the result is
not controlled here, whereas the lecture asks for the same base `I`.) -/
@[buffalo "4gynb9uTEE4-7050", buffalo "PqCQM3Pcl6Q-33430"]
theorem exists_isTwoColimit_limits : ∃ (X : Type (v + 1)) (_ : Category.{v} X)
    (ξ : CartesianSections (cohomPseudo ShapeClass.limits.{v} Φ.toPseudofunctor' hΦ X)),
      IsTwoColimit X ξ ∧ IsDAlgebraic ShapeClass.limits.{v} X := by
  have hp (j : J) := (h j).isLocallyPresentable_op
  have {i j : J} (f : i ⟶ j) : (Φ.map f).toFunctor.op.IsLeftAdjoint :=
    ((isDFunctor_op_iff _).1 (hΦ f)).isLeftAdjoint
  have hX := opposite_isBicolimitD Φ
  refine ⟨_, _, _, hX.isTwoColimit hΦ, (isDAlgebraic_limits_iff _).2 ?_⟩
  have := IsBicolimitD.isLocallyPresentable_op hp hΦ hX
  exact ⟨inferInstance, inferInstance⟩

end Limits

/-! ## Amalgamated sums -/

section Amalgamated

variable {D} {I : Type v} (R₀ : Type (v + 1)) [Category.{v} R₀] (R : I → Type (v + 1))
  [∀ α, Category.{v} (R α)] (i : ∀ α, R₀ ⥤ R α)

/-- The diagram of the functors `i α : R₀ ⥤ R α`. -/
abbrev span : WidePushoutShape I ⥤ Cat.{v, v + 1} :=
  WidePushoutShape.wideSpan (Cat.of R₀) (fun α => Cat.of (R α)) fun α => (i α).toCatHom

variable {R₀ R i}

theorem span_isDFunctor (hi : ∀ α, IsDFunctor D (i α)) {a b : WidePushoutShape I} (f : a ⟶ b) :
    IsDFunctor D ((span R₀ R i).map f).toFunctor := by
  rcases f with a | α
  · have : (span R₀ R i).map (WidePushoutShape.Hom.id a) = 𝟙 _ := (span R₀ R i).map_id a
    rw [this]
    exact isDFunctor_id D _
  · exact hi α

/-- PqCQM3Pcl6Q-33666 (9:21:06) [prop] Let the theories represented by the `R α` be given over
`τ^I`, represented by the envelope `R₀` of `I`, by `D`-functors `i α : R₀ ⥤ R α`. Their 2-fibre
product over `τ^I` is represented by the 2-amalgamated sum `X` of the `R α` under `R₀`. (The
2-fibre product is the 2-limit over the diagram of the restrictions
`Hom_D(R α, E) ⥤ Hom_D(R₀, E)`; `R₀` may be any category.) -/
@[buffalo "PqCQM3Pcl6Q-33666"]
theorem amalgamatedSum_isTwoColimit (hi : ∀ α, IsDFunctor D (i α)) {X : Type (v + 1)}
    [Category.{v} X] {G : Grothendieck (span R₀ R i) ⥤ X} (h : IsBicolimitD D (span R₀ R i) X G) :
    IsTwoColimit X (toSection (span_isDFunctor hi) (psOf G h.isPseudoCocone.1)
      h.isPseudoCocone.2) :=
  h.isTwoColimit _

end Amalgamated

end

end Buffalo.RelativeLimits
