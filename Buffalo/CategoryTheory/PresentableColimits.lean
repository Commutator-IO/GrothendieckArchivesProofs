/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.PresentableSteps

/-!
# Buffalo, topos theory: 2-colimits of locally presentable categories

Let `K` be a small category and `i ↦ S i` a pseudofunctor from `K` to the locally presentable
categories and the functors commuting with small colimits. Its 2-colimit in the 2-category of the
cocomplete categories and the cocontinuous functors exists and is locally presentable: it is the
2-limit of the `S i` along the right adjoints of the transition functors. This is entry
4gynb9uTEE4-5320 of `docs/buffalo-topos/index.tex`; the statements in the terms of
`Buffalo/CategoryTheory/RelativeLimits.lean` are in
`Buffalo/CategoryTheory/PresentableBicolimits.lean`.

* `Diag K`: the data of the categories `S i`, the transition functors `T f : S i ⥤ S j` and the
  isomorphisms `T (𝟙 i) ≅ 𝟭`, `T (f ≫ g) ≅ T f ⋙ T g`. (Their coherence is not used.)
* `Diag.Lim`: the category of the families of objects `x i` and of arrows
  `θ f : T f (x i) ⟶ x j`, compatible with the composition, such that the arrow from `x i` to the
  image of `x j` by the right adjoint of `T f` is an isomorphism.
* `Diag.Lim.isLocallyPresentable`: this category is locally presentable.

## References

* the Buffalo lectures on topos theory (1973), video `4gynb9uTEE4`, 1:28:40
* [Makkai, M. and Paré, R., *Accessible categories: the foundations of categorical model
  theory*][Makkai_Pare_1989], 5.1
-/

@[expose] public section

universe w v u u₁ u₂ u₃

open CategoryTheory Limits Opposite Functor Cardinal
open Buffalo.Topos.Envelope Buffalo.Topos.Envelope.FunctorAccessible

namespace Buffalo.RelativeLimits

noncomputable section

/-- The data of a pseudofunctor from `K` to categories: the categories, the transition functors and
the isomorphisms of composition. -/
structure Diag (K : Type v) [SmallCategory K] where
  /-- The categories. -/
  S : K → Type (v + 1)
  /-- The structure of category. -/
  [cat (i : K) : Category.{v} (S i)]
  /-- The transition functors. -/
  T {i j : K} (f : i ⟶ j) : S i ⥤ S j
  /-- The transition functor of an identity. -/
  mapId (i : K) : T (𝟙 i) ≅ 𝟭 (S i)
  /-- The transition functor of a composite. -/
  mapComp {i j k : K} (f : i ⟶ j) (g : j ⟶ k) : T (f ≫ g) ≅ T f ⋙ T g

attribute [instance] Diag.cat

namespace Diag

variable {K : Type v} [SmallCategory K] (d : Diag K) [hT : ∀ {i j : K} (f : i ⟶ j),
  (d.T f).IsLeftAdjoint]

/-- The right adjoint of `T f`. -/
abbrev R {i j : K} (f : i ⟶ j) : d.S j ⥤ d.S i := (d.T f).rightAdjoint

/-- The adjunction between `T f` and `R f`. -/
abbrev adj {i j : K} (f : i ⟶ j) : d.T f ⊣ d.R f := Adjunction.ofIsLeftAdjoint _

open Sections (Ar Rel)

/-- `x ↦ (x i)_f` for `f : i ⟶ j`. -/
abbrev src : (∀ i, d.S i) ⥤ ∀ a : Ar K, d.S a.1 := Functor.pi' (fun a => Pi.eval d.S a.1)

/-- `x ↦ (R f (x j))_f` for `f : i ⟶ j`. -/
abbrev tgt : (∀ i, d.S i) ⥤ ∀ a : Ar K, d.S a.1 :=
  Functor.pi' (fun a => Pi.eval d.S a.2.1 ⋙ d.R a.2.2)

/-- The families of objects `x i` with arrows `x i ⟶ R f (x j)`, without conditions. -/
abbrev Pre := Inserter d.src d.tgt

variable {d} in
/-- The arrow `x i ⟶ R f (x j)`. -/
def Pre.arr (x : d.Pre) {i j : K} (f : i ⟶ j) : x.obj i ⟶ (d.R f).obj (x.obj j) := x.hom ⟨i, j, f⟩

variable {d} in
/-- The arrow `T f (x i) ⟶ x j`. -/
def Pre.θ (x : d.Pre) {i j : K} (f : i ⟶ j) : (d.T f).obj (x.obj i) ⟶ x.obj j :=
  ((d.adj f).homEquiv _ _).symm (x.arr f)

variable {d} in
theorem Pre.homEquiv_θ (x : d.Pre) {i j : K} (f : i ⟶ j) :
    (d.adj f).homEquiv _ _ (x.θ f) = x.arr f := Equiv.apply_symm_apply _ _

variable {d} in
theorem Pre.θ_naturality {x y : d.Pre} (h : x ⟶ y) {i j : K} (f : i ⟶ j) :
    (d.T f).map (h.hom i) ≫ y.θ f = x.θ f ≫ h.hom j := by
  apply ((d.adj f).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right,
    Pre.homEquiv_θ, Pre.homEquiv_θ]
  exact congrFun h.comm ⟨i, j, f⟩

/-- `x ↦ (x i)_r` for the relations `r` between arrows `i ⟶ j`. -/
abbrev relSrc : d.Pre ⥤ ∀ r : Rel K, d.S r.ar.1 :=
  Functor.pi' (fun r => Inserter.proj _ _ ⋙ Pi.eval d.S r.ar.1)

/-- `x ↦ (R f (x j))_r` for the relations `r` between arrows `f : i ⟶ j`. -/
abbrev relTgt : d.Pre ⥤ ∀ r : Rel K, d.S r.ar.1 :=
  Functor.pi' (fun r => Inserter.proj _ _ ⋙ Pi.eval d.S r.ar.2.1 ⋙ d.R r.ar.2.2)

/-- The first member of the relations: the arrow of index `r.ar`. -/
def relLeft : d.relSrc ⟶ d.relTgt where
  app x r := x.hom r.ar
  naturality _ _ f := funext (fun r => congrFun f.comm r.ar)

variable {d} in
/-- The arrow `T f (x i) ⟶ x j` prescribed by a relation. -/
def Pre.rel (x : d.Pre) : ∀ r : Rel K, (d.T r.ar.2.2).obj (x.obj r.ar.1) ⟶ x.obj r.ar.2.1
  | .id i => (d.mapId i).hom.app (x.obj i)
  | .comp f g => (d.mapComp f g).hom.app _ ≫ (d.T g).map (x.θ f) ≫ x.θ g

variable {d} in
theorem Pre.rel_naturality {x y : d.Pre} (h : x ⟶ y) (r : Rel K) :
    (d.T r.ar.2.2).map (h.hom r.ar.1) ≫ y.rel r = x.rel r ≫ h.hom r.ar.2.1 := by
  cases r with
  | id i => exact (d.mapId i).hom.naturality (h.hom i)
  | @comp i j k f g =>
    change (d.T (f ≫ g)).map (h.hom i) ≫ (d.mapComp f g).hom.app _ ≫ (d.T g).map (y.θ f) ≫ y.θ g =
      ((d.mapComp f g).hom.app _ ≫ (d.T g).map (x.θ f) ≫ x.θ g) ≫ h.hom k
    rw [Category.assoc, Category.assoc, ← Pre.θ_naturality h g, ← Category.assoc,
      (d.mapComp f g).hom.naturality, Category.assoc, Functor.comp_map, ← Functor.map_comp_assoc,
      ← Functor.map_comp_assoc, Pre.θ_naturality h f]

/-- The second member of the relations. -/
def relRight : d.relSrc ⟶ d.relTgt where
  app x r := (d.adj r.ar.2.2).homEquiv _ _ (x.rel r)
  naturality x y h := funext (fun r => by
    change h.hom r.ar.1 ≫ (d.adj r.ar.2.2).homEquiv _ _ (y.rel r) =
      (d.adj r.ar.2.2).homEquiv _ _ (x.rel r) ≫ (d.R r.ar.2.2).map (h.hom r.ar.2.1)
    rw [← Adjunction.homEquiv_naturality_left, ← Adjunction.homEquiv_naturality_right,
      Pre.rel_naturality])

/-- The arrows `x i ⟶ R f (x j)`, as a natural transformation. -/
def cart : (equalAt d.relLeft d.relRight).ι ⋙ Inserter.proj _ _ ⋙ d.src ⟶
    (equalAt d.relLeft d.relRight).ι ⋙ Inserter.proj _ _ ⋙ d.tgt :=
  whiskerLeft _ (Inserter.τ _ _)

/-- The 2-limit of the categories `S i` along the right adjoints `R f`. -/
abbrev Lim := (isIsoAt d.cart).FullSubcategory

/-- The object of `Pre` underlying an object of `Lim`. -/
abbrev toPre : d.Lim ⥤ d.Pre := ObjectProperty.ι _ ⋙ ObjectProperty.ι _

/-- The functor `x ↦ x i`. -/
abbrev ev (i : K) : d.Lim ⥤ d.S i := d.toPre ⋙ Inserter.proj _ _ ⋙ Pi.eval d.S i

namespace Lim

variable {d}

/-- The arrow `T f (x i) ⟶ x j`. -/
def θ (x : d.Lim) {i j : K} (f : i ⟶ j) : (d.T f).obj ((d.ev i).obj x) ⟶ (d.ev j).obj x :=
  x.obj.obj.θ f

theorem θ_naturality {x y : d.Lim} (h : x ⟶ y) {i j : K} (f : i ⟶ j) :
    (d.T f).map ((d.ev i).map h) ≫ y.θ f = x.θ f ≫ (d.ev j).map h :=
  Pre.θ_naturality h.hom.hom f

theorem rel_eq (x : d.Lim) (r : Rel K) : x.obj.obj.θ r.ar.2.2 = x.obj.obj.rel r := by
  apply ((d.adj r.ar.2.2).homEquiv _ _).injective
  rw [Pre.homEquiv_θ]
  exact congrFun x.obj.property r

theorem θ_id (x : d.Lim) (i : K) : x.θ (𝟙 i) = (d.mapId i).hom.app _ := rel_eq x (.id i)

theorem θ_comp (x : d.Lim) {i j k : K} (f : i ⟶ j) (g : j ⟶ k) :
    x.θ (f ≫ g) = (d.mapComp f g).hom.app _ ≫ (d.T g).map (x.θ f) ≫ x.θ g :=
  rel_eq x (.comp f g)

theorem isIso_θ (x : d.Lim) {i j : K} (f : i ⟶ j) : IsIso ((d.adj f).homEquiv _ _ (x.θ f)) := by
  have h : IsIso (d.cart.app x.obj) := x.property
  rw [CategoryTheory.isIso_pi_iff] at h
  exact (congrArg IsIso (Pre.homEquiv_θ x.obj.obj f)).mpr (h ⟨i, j, f⟩)

/-- Construction of objects of the 2-limit. -/
def mk (x : ∀ i, d.S i) (θ : ∀ {i j : K} (f : i ⟶ j), (d.T f).obj (x i) ⟶ x j)
    (θ_id : ∀ i, θ (𝟙 i) = (d.mapId i).hom.app _)
    (θ_comp : ∀ {i j k : K} (f : i ⟶ j) (g : j ⟶ k),
      θ (f ≫ g) = (d.mapComp f g).hom.app _ ≫ (d.T g).map (θ f) ≫ θ g)
    (isIso_θ : ∀ {i j : K} (f : i ⟶ j), IsIso ((d.adj f).homEquiv _ _ (θ f))) : d.Lim :=
  ⟨⟨⟨fun a => (d.adj a.2.2).homEquiv _ _ (θ a.2.2)⟩, funext (fun r => by
    refine congrArg ((d.adj r.ar.2.2).homEquiv _ _) ?_
    cases r with
    | id i => exact θ_id i
    | comp f g =>
      refine (θ_comp f g).trans (congrArg (_ ≫ ·) ?_)
      exact (congrArg₂ (fun a b => (d.T g).map a ≫ b) (Equiv.symm_apply_apply _ _)
        (Equiv.symm_apply_apply _ _)).symm)⟩, by
    change IsIso _
    rw [CategoryTheory.isIso_pi_iff]
    exact fun a => isIso_θ a.2.2⟩

theorem mk_θ (x : ∀ i, d.S i) (θ : ∀ {i j : K} (f : i ⟶ j), (d.T f).obj (x i) ⟶ x j)
    (h₁ h₂ h₃) {i j : K} (f : i ⟶ j) : (mk x θ h₁ h₂ h₃).θ f = θ f :=
  Equiv.symm_apply_apply _ _

/-- Construction of arrows of the 2-limit. -/
def homMk {x y : d.Lim} (h : ∀ i, (d.ev i).obj x ⟶ (d.ev i).obj y)
    (w : ∀ {i j : K} (f : i ⟶ j), (d.T f).map (h i) ≫ y.θ f = x.θ f ≫ h j) : x ⟶ y :=
  ⟨⟨{ hom := h, comm := funext (fun a => by
    have := congrArg ((d.adj a.2.2).homEquiv _ _) (w a.2.2)
    rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right] at this
    refine Eq.trans ?_ (this.trans ?_)
    · exact congrArg (h a.1 ≫ ·) (Equiv.apply_symm_apply _ _).symm
    · exact congrArg (· ≫ _) (Equiv.apply_symm_apply _ _)) }⟩⟩

theorem hom_ext {x y : d.Lim} {h h' : x ⟶ y} (H : ∀ i, (d.ev i).map h = (d.ev i).map h') :
    h = h' :=
  ObjectProperty.hom_ext _ (ObjectProperty.hom_ext _ (Inserter.hom_ext (funext H)))

variable (d) [∀ i, IsLocallyPresentable.{v} (d.S i)]

instance {i j : K} (f : i ⟶ j) : (d.R f).IsAccessible.{v} := isAccessible_of_isRightAdjoint _

instance : d.src.IsAccessible.{v} := pi'_isAccessible _

instance : d.tgt.IsAccessible.{v} := pi'_isAccessible _

theorem accessible : IsAccessibleCategory.{v} d.Lim ∧ ∀ i, (d.ev i).IsAccessible.{v} := by
  obtain ⟨_, _⟩ := inserter_isAccessibleCategory d.src d.tgt
  have : d.relSrc.IsAccessible.{v} := pi'_isAccessible _
  have : d.relTgt.IsAccessible.{v} := pi'_isAccessible _
  obtain ⟨_, _⟩ := equalAt_isAccessibleCategory d.relLeft d.relRight
  obtain ⟨h, _⟩ := isIsoAt_isAccessibleCategory d.cart
  exact ⟨h, fun i => inferInstance⟩

instance (i : K) : HasLimitsOfSize.{v, v} (d.S i) := hasLimits_of_isAccessibleCategory _

theorem limits (J : Type v) [SmallCategory J] :
    HasLimitsOfShape J d.Lim ∧ ∀ i, PreservesLimitsOfShape J (d.ev i) := by
  have : PreservesLimitsOfShape J d.src := pi'_preservesLimitsOfShape _ _
  have : PreservesLimitsOfShape J d.tgt := pi'_preservesLimitsOfShape _ _
  have : PreservesLimitsOfShape J d.relTgt := pi'_preservesLimitsOfShape _ _
  have := equalAt_isClosedUnderLimitsOfShape J d.relLeft d.relRight
  have : HasLimitsOfShape J (equalAt d.relLeft d.relRight).FullSubcategory :=
    hasLimitsOfShape_of_hasLimitsOfShape_createsLimitsOfShape (ObjectProperty.ι _)
  have := isIsoAt_isClosedUnderLimitsOfShape J d.cart
  exact ⟨hasLimitsOfShape_of_hasLimitsOfShape_createsLimitsOfShape (ObjectProperty.ι _),
    fun i => inferInstance⟩

/-- The 2-limit of locally presentable categories along right adjoints is locally presentable. -/
instance isLocallyPresentable : IsLocallyPresentable.{v} d.Lim := by
  have := (accessible d).1
  have : HasLimitsOfSize.{v, v} d.Lim := ⟨fun J _ => (limits d J).1⟩
  have := hasColimits_of_isAccessibleCategory (A := d.Lim)
  exact isLocallyPresentable_of

instance (i : K) : (d.ev i).IsRightAdjoint :=
  (isRightAdjoint_iff _).2 ⟨⟨fun {J} _ => (limits d J).2 i⟩, (accessible d).2 i⟩

end Lim

/-! ## Pseudo-cocones -/

/-- A pseudo-cocone with vertex `C`: functors `G i : S i ⥤ C` and isomorphisms
`T f ⋙ G j ≅ G i`, compatible with the composition. -/
structure PsCocone {K : Type v} [SmallCategory K] (d : Diag K) (C : Type u) [Category.{v} C] where
  /-- The functors. -/
  G (i : K) : d.S i ⥤ C
  /-- The isomorphisms. -/
  e {i j : K} (f : i ⟶ j) : d.T f ⋙ G j ≅ G i
  e_id (i : K) (p : d.S i) : (e (𝟙 i)).hom.app p = (G i).map ((d.mapId i).hom.app p)
  e_comp {i j k : K} (f : i ⟶ j) (g : j ⟶ k) (p : d.S i) : (e (f ≫ g)).hom.app p =
    (G k).map ((d.mapComp f g).hom.app p) ≫ (e g).hom.app ((d.T f).obj p) ≫ (e f).hom.app p

namespace PsCocone

variable {d} {C : Type u} [Category.{v} C] (N : d.PsCocone C) [∀ i, (N.G i).IsLeftAdjoint]

/-- The adjunction between `G i` and its right adjoint. -/
abbrev adj (i : K) : N.G i ⊣ (N.G i).rightAdjoint := Adjunction.ofIsLeftAdjoint _

/-- The counit of the adjunction. -/
def cou (i : K) (c : C) : (N.G i).obj ((N.G i).rightAdjoint.obj c) ⟶ c := (N.adj i).counit.app c

omit hT in
theorem homEquiv_cou (i : K) (c : C) : (N.adj i).homEquiv _ _ (N.cou i c) = 𝟙 _ :=
  ((N.adj i).homEquiv_unit _ _ _).trans ((N.adj i).right_triangle_components c)

omit hT in
theorem homEquiv_cou_comp (i : K) {c c' : C} (m : c ⟶ c') :
    (N.adj i).homEquiv _ _ (N.cou i c ≫ m) = (N.G i).rightAdjoint.map m := by
  rw [Adjunction.homEquiv_naturality_right, homEquiv_cou, Category.id_comp]

/-- The arrow `T f (R i c) ⟶ R j c`, for `R i` the right adjoint of `G i`. -/
def θ (c : C) {i j : K} (f : i ⟶ j) :
    (d.T f).obj ((N.G i).rightAdjoint.obj c) ⟶ (N.G j).rightAdjoint.obj c :=
  (N.adj j).homEquiv _ _ ((N.e f).hom.app _ ≫ N.cou i c)

omit hT in
theorem homEquiv_e {c : C} {i j : K} (f : i ⟶ j) {p : d.S i} (m : (N.G i).obj p ⟶ c) :
    (N.adj j).homEquiv _ _ ((N.e f).hom.app p ≫ m) =
      (d.T f).map ((N.adj i).homEquiv _ _ m) ≫ N.θ c f := by
  obtain ⟨m, rfl⟩ := ((N.adj i).homEquiv _ _).symm.surjective m
  rw [Equiv.apply_symm_apply, θ, ← Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_counit]
  exact congrArg _ ((N.e f).hom.naturality_assoc m _).symm

/-- The functor to the 2-limit defined by a pseudo-cocone: `c ↦ (R i c)`. -/
def toLim : C ⥤ d.Lim where
  obj c := Lim.mk (fun i => (N.G i).rightAdjoint.obj c) (fun f => N.θ c f)
    (fun i => by
      rw [θ, N.e_id, Adjunction.homEquiv_naturality_left]
      exact (congrArg (_ ≫ ·) (N.homEquiv_cou i c)).trans (Category.comp_id _))
    (fun f g => by
      rw [θ, N.e_comp, Category.assoc, Category.assoc, Adjunction.homEquiv_naturality_left]
      exact congrArg (_ ≫ ·) (N.homEquiv_e g _))
    (fun {i j} f => by
      let adj₂ : d.T f ⋙ N.G j ⊣ (N.G j).rightAdjoint ⋙ d.R f := (d.adj f).comp (N.adj j)
      have h := homEquiv_conjugate adj₂ (N.adj i) (N.e f).hom (N.cou i c)
      rw [homEquiv_cou, Category.id_comp] at h
      have h₂ : (d.adj f).homEquiv _ _ (N.θ c f) =
          (conjugateEquiv (N.adj i) adj₂ (N.e f).hom).app c := by
        rw [← h, Adjunction.comp_homEquiv]
        rfl
      exact (congrArg IsIso h₂).mpr inferInstance)
  map {c c'} m := Lim.homMk (fun i => (N.G i).rightAdjoint.map m) (fun {i j} f => by
    rw [Lim.mk_θ, Lim.mk_θ]
    refine (congrArg (fun t => (d.T f).map t ≫ N.θ c' f) (N.homEquiv_cou_comp i m)).symm.trans
      ((N.homEquiv_e f _).symm.trans ?_)
    rw [← Category.assoc, Adjunction.homEquiv_naturality_right]
    rfl)
  map_id c := Lim.hom_ext (fun i => (N.G i).rightAdjoint.map_id c)
  map_comp f g := Lim.hom_ext (fun i => (N.G i).rightAdjoint.map_comp f g)

theorem toLim_θ (c : C) {i j : K} (f : i ⟶ j) : (N.toLim.obj c).θ f = N.θ c f :=
  Equiv.symm_apply_apply _ _

omit hT [∀ i, (N.G i).IsLeftAdjoint] in
theorem G_map_e {i j : K} (f : i ⟶ j) {p q : d.S i} (h : p ⟶ q) :
    (N.G j).map ((d.T f).map h) ≫ (N.e f).hom.app q = (N.e f).hom.app p ≫ (N.G i).map h :=
  (N.e f).hom.naturality h

omit [∀ i, (N.G i).IsLeftAdjoint] in
/-- The diagram `i ↦ G i (x i)`, for `x` in the 2-limit. -/
def diagram (x : d.Lim) : K ⥤ C where
  obj i := (N.G i).obj ((d.ev i).obj x)
  map {i j} f := (N.e f).inv.app _ ≫ (N.G j).map (x.θ f)
  map_id i := by
    rw [x.θ_id, ← N.e_id]
    exact (N.e (𝟙 i)).inv_hom_id_app _
  map_comp {i j k} f g := by
    rw [← cancel_epi ((N.e (f ≫ g)).hom.app _), Iso.hom_inv_id_app_assoc, x.θ_comp, N.e_comp,
      Functor.map_comp, Functor.map_comp]
    simp only [Category.assoc]
    rw [Iso.hom_inv_id_app_assoc]
    congr 1
    rw [← Category.assoc ((N.e g).hom.app _), ← G_map_e, Category.assoc, Iso.hom_inv_id_app_assoc]

/-- The arrows `G i (x i) ⟶ c` defined by an arrow from `x` to `(R i c)`. -/
def low {x : d.Lim} {c : C} (t : x ⟶ N.toLim.obj c) (i : K) :
    (N.G i).obj ((d.ev i).obj x) ⟶ c := ((N.adj i).homEquiv _ _).symm ((d.ev i).map t)

theorem homEquiv_low {x : d.Lim} {c : C} (t : x ⟶ N.toLim.obj c) (i : K) :
    (N.adj i).homEquiv _ _ (N.low t i) = (d.ev i).map t := Equiv.apply_symm_apply _ _

theorem diagram_map_iff {x : d.Lim} {c : C} (n : ∀ i, (N.G i).obj ((d.ev i).obj x) ⟶ c) {i j : K}
    (f : i ⟶ j) : (N.diagram x).map f ≫ n j = n i ↔
      (d.T f).map ((N.adj i).homEquiv _ _ (n i)) ≫ N.θ c f =
        x.θ f ≫ (N.adj j).homEquiv _ _ (n j) := by
  rw [← homEquiv_e, ← Adjunction.homEquiv_naturality_left, ((N.adj j).homEquiv _ _).apply_eq_iff_eq]
  refine Iff.trans ?_ eq_comm
  refine Iff.trans (Eq.congr_left (Category.assoc _ _ _)) ?_
  exact ((N.e f).app _).inv_comp_eq

/-- An arrow from `x` to `(R i c)`, as a cocone. -/
def lowCocone {x : d.Lim} {c : C} (t : x ⟶ N.toLim.obj c) : Cocone (N.diagram x) where
  pt := c
  ι :=
    { app := N.low t
      naturality := fun i j f => ((N.diagram_map_iff (N.low t) f).2 (by
        rw [homEquiv_low, homEquiv_low, ← toLim_θ]
        exact Lim.θ_naturality t f)).trans (Category.comp_id _).symm }

/-- The arrow from `x` to `(R i c)` defined by an arrow from the colimit. -/
def raise {x : d.Lim} {c : C} (n : ∀ i, (N.G i).obj ((d.ev i).obj x) ⟶ c)
    (h : ∀ {i j : K} (f : i ⟶ j), (N.diagram x).map f ≫ n j = n i) : x ⟶ N.toLim.obj c :=
  Lim.homMk (fun i => (N.adj i).homEquiv _ _ (n i)) (fun {i j} f => by
    rw [toLim_θ]
    exact (N.diagram_map_iff n f).1 (h f))

variable [HasColimitsOfSize.{v, v} C]

/-- The arrows from the colimit of `i ↦ G i (x i)` to `c` are the arrows from `x` to `(R i c)`. -/
def colimitEquiv (x : d.Lim) (c : C) : (colimit (N.diagram x) ⟶ c) ≃ (x ⟶ N.toLim.obj c) where
  toFun m := N.raise (fun i => colimit.ι (N.diagram x) i ≫ m) (fun _ => colimit.w_assoc _ _ _)
  invFun t := colimit.desc (N.diagram x) (N.lowCocone t)
  left_inv m := colimit.hom_ext (fun i => by
    rw [colimit.ι_desc]
    exact Equiv.symm_apply_apply _ _)
  right_inv t := Lim.hom_ext (fun i => by
    have h : colimit.ι (N.diagram x) i ≫ colimit.desc (N.diagram x) (N.lowCocone t) = N.low t i :=
      colimit.ι_desc _ _
    exact (congrArg ((N.adj i).homEquiv _ _) h).trans (N.homEquiv_low t i))

theorem toLim_isRightAdjoint : N.toLim.IsRightAdjoint := by
  refine isRightAdjoint_of_leftAdjointObjIsDefined_eq_top ?_
  ext x
  simp only [Pi.top_apply, Prop.top_eq_true, iff_true]
  exact ⟨colimit (N.diagram x), ⟨
    { homEquiv := fun {c} => N.colimitEquiv x c
      homEquiv_comp := fun {c c'} g f => Lim.hom_ext (fun i => by
        refine (congrArg ((N.adj i).homEquiv _ _) (Category.assoc _ _ _).symm).trans ?_
        exact (N.adj i).homEquiv_naturality_right _ _) }⟩⟩

end PsCocone

/-! ## The universal pseudo-cocone -/

section Universal

variable [∀ i, IsLocallyPresentable.{v} (d.S i)]

/-- The left adjoint of `x ↦ x i`. -/
abbrev inc (i : K) : d.S i ⥤ d.Lim := (d.ev i).leftAdjoint

/-- `inc i` is left adjoint to `x ↦ x i`. -/
abbrev incAdj (i : K) : d.inc i ⊣ d.ev i := Adjunction.ofIsRightAdjoint _

/-- The isomorphism `x i ≅ R f (x j)`. -/
def evIso {i j : K} (f : i ⟶ j) : d.ev i ≅ d.ev j ⋙ d.R f :=
  NatIso.ofComponents (fun x => @asIso _ _ _ _ ((d.adj f).homEquiv _ _ (x.θ f)) (x.isIso_θ f))
    (fun {x y} h => by
      change (d.ev i).map h ≫ (d.adj f).homEquiv _ _ (y.θ f) =
        (d.adj f).homEquiv _ _ (x.θ f) ≫ (d.R f).map ((d.ev j).map h)
      rw [← Adjunction.homEquiv_naturality_left, ← Adjunction.homEquiv_naturality_right,
        Lim.θ_naturality])

/-- The isomorphism `inc j (T f p) ≅ inc i p`. -/
def incIso {i j : K} (f : i ⟶ j) : d.T f ⋙ d.inc j ≅ d.inc i :=
  (conjugateIsoEquiv (d.incAdj i) ((d.adj f).comp (d.incAdj j))).symm (d.evIso f)

theorem homEquiv_incIso {i j : K} (f : i ⟶ j) {p : d.S i} {x : d.Lim} (m : (d.inc i).obj p ⟶ x) :
    (d.incAdj j).homEquiv _ _ ((d.incIso f).hom.app p ≫ m) =
      (d.T f).map ((d.incAdj i).homEquiv _ _ m) ≫ x.θ f := by
  apply ((d.adj f).homEquiv _ _).injective
  have h := homEquiv_conjugate ((d.adj f).comp (d.incAdj j)) (d.incAdj i) (d.incIso f).hom m
  have h₁ : conjugateEquiv (d.incAdj i) ((d.adj f).comp (d.incAdj j)) (d.incIso f).hom =
      (d.evIso f).hom := Equiv.apply_symm_apply _ _
  rw [Adjunction.comp_homEquiv, h₁] at h
  refine Eq.trans h ?_
  rw [Adjunction.homEquiv_naturality_left]
  rfl

theorem homEquiv_incIso' {i j : K} (f : i ⟶ j) (p : d.S i) :
    (d.incAdj j).homEquiv _ _ ((d.incIso f).hom.app p) =
      (d.T f).map ((d.incAdj i).unit.app p) ≫ Lim.θ _ f := by
  rw [← Category.comp_id ((d.incIso f).hom.app p), homEquiv_incIso, Adjunction.homEquiv_id]

/-- The pseudo-cocone with vertex the 2-limit made of the left adjoints of `x ↦ x i`. -/
def coc : d.PsCocone d.Lim where
  G := d.inc
  e := d.incIso
  e_id i p := by
    apply ((d.incAdj i).homEquiv _ _).injective
    rw [homEquiv_incIso', Lim.θ_id, Adjunction.homEquiv_unit, Adjunction.unit_naturality]
    exact (d.mapId i).hom.naturality _
  e_comp {i j k} f g p := by
    apply ((d.incAdj k).homEquiv _ _).injective
    have h := d.homEquiv_incIso g (p := (d.T f).obj p) ((d.incIso f).hom.app p)
    rw [homEquiv_incIso', Functor.map_comp, Category.assoc] at h
    rw [homEquiv_incIso', Lim.θ_comp, Adjunction.homEquiv_naturality_left]
    exact ((d.mapComp f g).hom.naturality_assoc _ _).trans (congrArg (_ ≫ ·) h.symm)

variable {C : Type u} [Category.{v} C]

variable {d} in
/-- The adjunction between `r ∘ inc i` and `c ↦ (T c) i`. -/
abbrev resAdj {r : d.Lim ⥤ C} {T : C ⥤ d.Lim} (adj : r ⊣ T) (i : K) :
    d.inc i ⋙ r ⊣ T ⋙ d.ev i := (d.incAdj i).comp adj

variable {d} in
theorem homEquiv_map_incIso {r : d.Lim ⥤ C} {T : C ⥤ d.Lim} (adj : r ⊣ T) {i j : K} (f : i ⟶ j)
    {p : d.S i} {c : C} (m : r.obj ((d.inc i).obj p) ⟶ c) :
    (resAdj adj j).homEquiv _ _ (r.map ((d.incIso f).hom.app p) ≫ m) =
      (d.T f).map ((resAdj adj i).homEquiv _ _ m) ≫ (T.obj c).θ f := by
  rw [Adjunction.comp_homEquiv, Adjunction.comp_homEquiv]
  change (d.incAdj j).homEquiv _ _ (adj.homEquiv _ _ _) =
    (d.T f).map ((d.incAdj i).homEquiv _ _ (adj.homEquiv _ _ m)) ≫ _
  rw [adj.homEquiv_naturality_left, homEquiv_incIso]

/-- The universal property of the 2-colimit, existence: every pseudo-cocone of cocontinuous functors
factors through `coc`. -/
theorem exists_lift [HasColimitsOfSize.{v, v} C] (N : d.PsCocone C)
    [∀ i, (N.G i).IsLeftAdjoint] : ∃ r : d.Lim ⥤ C, r.IsLeftAdjoint ∧
      ∃ ζ : ∀ i, d.inc i ⋙ r ≅ N.G i, ∀ {i j : K} (f : i ⟶ j) (p : d.S i),
        r.map ((d.incIso f).hom.app p) ≫ (ζ i).hom.app p =
          (ζ j).hom.app ((d.T f).obj p) ≫ (N.e f).hom.app p := by
  have := N.toLim_isRightAdjoint
  let adj := Adjunction.ofIsRightAdjoint N.toLim
  have hζ (i : K) (p : d.S i) : (resAdj adj i).homEquiv _ _
      (((resAdj adj i).leftAdjointUniq (N.adj i)).hom.app p) = (N.adj i).unit.app p :=
    Adjunction.homEquiv_leftAdjointUniq_hom_app _ _ p
  refine ⟨_, inferInstance, fun i => (resAdj adj i).leftAdjointUniq (N.adj i), fun {i j} f p => ?_⟩
  apply ((resAdj adj j).homEquiv _ _).injective
  refine (homEquiv_map_incIso adj f _).trans ?_
  rw [Adjunction.homEquiv_naturality_right, hζ, hζ, N.toLim_θ]
  have h := N.homEquiv_e f (𝟙 ((N.G i).obj p))
  rw [Category.comp_id, Adjunction.homEquiv_id, Adjunction.homEquiv_unit] at h
  exact h.symm

variable {d} {r r' : d.Lim ⥤ C} [r.IsLeftAdjoint] [r'.IsLeftAdjoint]

/-- The universal property of the 2-colimit, uniqueness of the transformations. -/
theorem hom_ext_of_inc {τ τ' : r ⟶ r'}
    (h : ∀ i (p : d.S i), τ.app ((d.inc i).obj p) = τ'.app ((d.inc i).obj p)) : τ = τ' := by
  apply (conjugateEquiv (Adjunction.ofIsLeftAdjoint r') (Adjunction.ofIsLeftAdjoint r)).injective
  ext c : 2
  refine Lim.hom_ext (fun i => ?_)
  have h₁ : whiskerLeft (d.inc i) τ = whiskerLeft (d.inc i) τ' := by
    ext p
    exact h i p
  have h₂ := congrArg (conjugateEquiv ((d.incAdj i).comp (Adjunction.ofIsLeftAdjoint r'))
    ((d.incAdj i).comp (Adjunction.ofIsLeftAdjoint r))) h₁
  rw [conjugateEquiv_whiskerLeft, conjugateEquiv_whiskerLeft] at h₂
  exact congrArg (fun t => NatTrans.app t c) h₂

/-- The universal property of the 2-colimit, existence of the transformations. -/
theorem exists_hom_of_inc (σ : ∀ i, d.inc i ⋙ r ⟶ d.inc i ⋙ r')
    (hσ : ∀ {i j : K} (f : i ⟶ j) (p : d.S i), r.map ((d.incIso f).hom.app p) ≫ (σ i).app p =
      (σ j).app ((d.T f).obj p) ≫ r'.map ((d.incIso f).hom.app p)) :
    ∃ τ : r ⟶ r', ∀ i, whiskerLeft (d.inc i) τ = σ i := by
  let adj := Adjunction.ofIsLeftAdjoint r
  let adj' := Adjunction.ofIsLeftAdjoint r'
  let t (i : K) := conjugateEquiv (resAdj adj' i) (resAdj adj i) (σ i)
  have ht (c : C) {i j : K} (f : i ⟶ j) : (d.T f).map ((t i).app c) ≫
      (r.rightAdjoint.obj c).θ f = (r'.rightAdjoint.obj c).θ f ≫ (t j).app c := by
    let m : r'.obj ((d.inc i).obj ((d.ev i).obj (r'.rightAdjoint.obj c))) ⟶ c :=
      ((resAdj adj' i).homEquiv _ _).symm (𝟙 _)
    have hm : (resAdj adj' i).homEquiv _ _ m = 𝟙 _ := Equiv.apply_symm_apply _ _
    have h₁ := homEquiv_conjugate (resAdj adj i) (resAdj adj' i) (σ i) m
    rw [hm, Category.id_comp] at h₁
    have h₂ := homEquiv_map_incIso adj f ((σ i).app _ ≫ m)
    have h₃ := homEquiv_map_incIso adj' f m
    rw [hm, CategoryTheory.Functor.map_id, Category.id_comp] at h₃
    have h₄ := homEquiv_conjugate (resAdj adj j) (resAdj adj' j) (σ j)
      (r'.map ((d.incIso f).hom.app _) ≫ m)
    refine (congrArg (fun s => (d.T f).map s ≫ _) h₁).symm.trans (h₂.symm.trans ?_)
    refine Eq.trans ?_ (h₄.trans (congrArg (· ≫ _) h₃))
    refine congrArg ((resAdj adj j).homEquiv _ _) ?_
    rw [← Category.assoc, hσ, Category.assoc]
  let t' : r'.rightAdjoint ⟶ r.rightAdjoint :=
    { app := fun c => Lim.homMk (fun i => (t i).app c) (ht c)
      naturality := fun _ _ f => Lim.hom_ext (fun i => (t i).naturality f) }
  refine ⟨(conjugateEquiv adj' adj).symm t', fun i => ?_⟩
  apply (conjugateEquiv (resAdj adj' i) (resAdj adj i)).injective
  rw [conjugateEquiv_whiskerLeft, Equiv.apply_symm_apply]
  rfl

end Universal

end Diag

end

end Buffalo.RelativeLimits
