/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.Topology.EquivariantEtale
import Grothendieck.Attr

/-!
# Buffalo, topos theory: fibre functors of `Top(X)` and of `Top(X, G)`

## Main results

* `fibreEt x`: the functor sending an étale space to its fibre at `x`; it commutes with colimits
  and finite limits, and is the stalk functor through the equivalence with sheaves
  (`fibreEtIsoStalk`).
* `stalk_preservesFiniteLimits`: the stalk functors on sheaves of sets commute with finite limits.
* `fibre x`: the functor sending an equivariant étale space to its fibre at `x`; it commutes with
  colimits and finite limits, and these functors are jointly conservative.
* `homFibreEquiv`, `autFibre`: for `X` a T₀ space, the isomorphisms `fibre x ≅ fibre y` are the
  `g ∈ G` with `g x = y`.

## References

* the Buffalo lectures on topos theory (1973), video `URU5jgTvjhU`, 4:50:40, 9:40:58, 10:12:36,
  and video `PqCQM3Pcl6Q`, 0:49:07, 0:50:15
-/

@[expose] public section

universe u

open CategoryTheory Limits TopologicalSpace Topology Opposite TypeCat

namespace Buffalo.Topos.Equivariant

open Buffalo.Topos.Part01 Buffalo.Topos.Part02 Buffalo.Topos.Part03 Buffalo.Topos.Etale
  Buffalo.Topos.Exactness

noncomputable section

/-! ## Fibres of étale spaces -/

section Et

variable {X : TopCat.{u}}

/-- The fibre at `x` of an étale space over `X`. -/
def fibreEt (x : X) : Et X ⥤ Type u where
  obj E := {e : E.Tot // E.proj e = x}
  map f := ↾fun e => ⟨Et.fn f e.val, (Et.proj_fn f _).trans e.property⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The fibre of `E` at `x`: the sections over the point of the inverse image of `E`. -/
def fibreEtIso (x : X) : fibreEt x ≅
    pullFunctor (pointMap x) ⋙ secFunctor pt ⋙ ptSections :=
  NatIso.ofComponents (fun E => Equiv.toIso
    { toFun := fun e => Sec.mk (E := (pull (pointMap x) E).obj) (U := ⊤)
        (fun y => pullMk (pointMap x) E y e.val e.property.symm)
        (continuous_pullMk _ _ continuous_subtypeVal continuous_const _) fun _ => rfl
      invFun := fun s =>
        let q := Sec.val (E := (pull (pointMap x) E).obj) (U := ⊤) s PUnit.unit trivial
        ⟨pullSnd (pointMap x) E q, (pull_condition (pointMap x) E q).symm⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => Sec.ext (E := (pull (pointMap x) E).obj) (U := ⊤) fun _ _ =>
        pull_ext rfl rfl }) fun _ => rfl

instance fibreEt_preservesColimits (x : X) : PreservesColimitsOfSize.{u, u} (fibreEt x) := by
  have h1 : PreservesColimitsOfSize.{u, u} (secFunctor X) :=
    (etaleEquivSheaf X).toAdjunction.leftAdjoint_preservesColimits
  have h2 : PreservesColimitsOfSize.{u, u} (TopCat.Sheaf.pullback (Type u) (pointMap x)) :=
    (TopCat.Sheaf.pullbackPushforwardAdjunction _ _).leftAdjoint_preservesColimits
  have h3 : PreservesColimitsOfSize.{u, u} ptSections.{u} :=
    sheafPtEquiv.toAdjunction.leftAdjoint_preservesColimits
  exact preservesColimits_of_natIso
    (Functor.isoWhiskerRight (pullbackNatIso (pointMap x)) ptSections ≪≫ (fibreEtIso x).symm)

instance fibreEt_preservesFiniteLimits (x : X) : PreservesFiniteLimits (fibreEt x) := by
  have h1 : PreservesFiniteLimits (secFunctor X) :=
    ⟨fun _ _ _ => (etaleEquivSheaf X).symm.toAdjunction.rightAdjoint_preservesLimits
      |>.preservesLimitsOfShape⟩
  have h3 : PreservesFiniteLimits ptSections.{u} :=
    ⟨fun _ _ _ => sheafPtEquiv.symm.toAdjunction.rightAdjoint_preservesLimits
      |>.preservesLimitsOfShape⟩
  have h2 := pullback_preservesFiniteLimits (pointMap x)
  have h4 : PreservesFiniteLimits (secFunctor X ⋙ TopCat.Sheaf.pullback (Type u) (pointMap x)) :=
    comp_preservesFiniteLimits _ _
  have h5 : PreservesFiniteLimits
      ((secFunctor X ⋙ TopCat.Sheaf.pullback (Type u) (pointMap x)) ⋙ ptSections) :=
    comp_preservesFiniteLimits _ _
  exact preservesFiniteLimits_of_natIso
    (Functor.isoWhiskerRight (pullbackNatIso (pointMap x)) ptSections ≪≫ (fibreEtIso x).symm)

/-- The values at `x` of the sections of an étale space near `x`. -/
def stalkCocone (E : Et X) (x : X) :
    Cocone ((OpenNhds.inclusion x).op ⋙ ((secFunctor X).obj E).presheaf) where
  pt := (fibreEt x).obj E
  ι := { app := fun U => ↾fun s => ⟨Sec.val (E := E.obj) (U := U.unop.val) s x U.unop.property,
           Sec.proj_val (E := E.obj) (U := U.unop.val) s x U.unop.property⟩
         naturality := fun _ _ _ => rfl }

/-- Evaluation of germs of sections of an étale space. -/
def stalkToFibre (E : Et X) (x : X) :
    TopCat.Presheaf.stalk ((secFunctor X).obj E).presheaf x ⟶ (fibreEt x).obj E :=
  colimit.desc _ (stalkCocone E x)

lemma germ_stalkToFibre (E : Et X) (x : X) (U : Opens X) (hx : x ∈ U) :
    ((secFunctor X).obj E).presheaf.germ U x hx ≫ stalkToFibre E x =
      (stalkCocone E x).ι.app (op (⟨U, hx⟩ : OpenNhds x)) :=
  colimit.ι_desc (stalkCocone E x) (op (⟨U, hx⟩ : OpenNhds x))

lemma stalkToFibre_germ (E : Et X) (x : X) (U : Opens X) (hx : x ∈ U) (s : Sec E.obj U) :
    stalkToFibre E x (((secFunctor X).obj E).presheaf.germ U x hx s) =
      ⟨s.val x hx, s.proj_val x hx⟩ :=
  ConcreteCategory.congr_hom (germ_stalkToFibre E x U hx) s

lemma stalkToFibre_bijective (E : Et X) (x : X) : Function.Bijective (stalkToFibre E x) := by
  constructor
  · intro g g' h
    obtain ⟨U, hU, s, rfl⟩ := ((secFunctor X).obj E).presheaf.exists_germ_eq g
    obtain ⟨V, hV, t, rfl⟩ := ((secFunctor X).obj E).presheaf.exists_germ_eq g'
    have h' : Sec.val (E := E.obj) s x hU = Sec.val (E := E.obj) t x hV :=
      congrArg Subtype.val ((stalkToFibre_germ E x U hU s).symm.trans
        (h.trans (stalkToFibre_germ E x V hV t)))
    obtain ⟨W, hW, hWU, hWV, hst⟩ := sec_eq_near E s t x hU hV h'
    refine TopCat.Presheaf.germ_ext _ W hW (homOfLE hWU) (homOfLE hWV) ?_
    exact Sec.ext (E := E.obj) fun y hy => hst y hy
  · rintro ⟨e, rfl⟩
    obtain ⟨U, hU, s, hs⟩ := exists_sec E e
    exact ⟨_, (stalkToFibre_germ E _ U hU s).trans (Subtype.ext hs)⟩

/-- The stalk at `x` of the sheaf of sections of an étale space is its fibre at `x`. -/
def fibreEtIsoStalk (x : X) :
    secFunctor X ⋙ TopCat.Sheaf.forget (Type u) X ⋙ TopCat.Presheaf.stalkFunctor (Type u) x ≅
      fibreEt x :=
  NatIso.ofComponents (fun E => (Equiv.ofBijective _ (stalkToFibre_bijective E x)).toIso)
    fun {E E'} f => by
      refine TopCat.Presheaf.stalk_hom_ext _ fun U hU => ?_
      ext s
      have h := TopCat.Presheaf.stalkFunctor_map_germ_apply U x hU ((secFunctor X).map f).hom s
      change stalkToFibre E' x ((TopCat.Presheaf.stalkFunctor (Type u) x).map
        ((secFunctor X).map f).hom _) = (fibreEt x).map f (stalkToFibre E x _)
      erw [h, stalkToFibre_germ, stalkToFibre_germ]
      rfl

/-- URU5jgTvjhU-17440 (4:50:40) [prop] The fibre functors `F ↦ F_x` on the sheaves of sets on `X`
commute with finite limits. (With colimits, and jointly conservative:
`Part01.stalk_colimits_conservative`.) -/
@[buffalo "URU5jgTvjhU-17440"]
theorem stalk_preservesFiniteLimits (x : X) : PreservesFiniteLimits
    (TopCat.Sheaf.forget (Type u) X ⋙ TopCat.Presheaf.stalkFunctor (Type u) x) := by
  have h1 : PreservesFiniteLimits (etaleEquivSheaf X).inverse :=
    ⟨fun _ _ _ => (etaleEquivSheaf X).toAdjunction.rightAdjoint_preservesLimits
      |>.preservesLimitsOfShape⟩
  have h2 : PreservesFiniteLimits ((etaleEquivSheaf X).inverse ⋙ fibreEt x) :=
    comp_preservesFiniteLimits _ _
  exact preservesFiniteLimits_of_natIso
    (Functor.isoWhiskerLeft (etaleEquivSheaf X).inverse (fibreEtIsoStalk x).symm ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (etaleEquivSheaf X).counitIso _ ≪≫ Functor.leftUnitor _)

end Et

/-! ## Fibres of equivariant étale spaces -/

section Fibre

variable {X : Type u} [TopologicalSpace X] {G : Type u} [Group G] [MulAction G X]

/-- The fibre at `x` of an equivariant étale space. -/
def fibre (G : Type u) [Group G] [MulAction G X] (x : X) : EquivEtale X G ⥤ Type u where
  obj A := {e : A.E // A.p e = x}
  map f := ↾fun e => ⟨fn f e.val, (p_fn f _).trans e.property⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The fibre at `x` is that of the underlying étale space. -/
def fibreIso (x : X) : forgetAct X G ⋙ fibreEt (X := TopCat.of X) x ≅ fibre G x := Iso.refl _

/-- PqCQM3Pcl6Q-2947 (0:49:07) [prop] For `x ∈ X`, the functor sending an equivariant étale space to
the fibre at `x` of the underlying étale space is a fibre functor on `Top(X, G)`: it commutes with
colimits and with finite limits; and these functors are jointly conservative. -/
@[buffalo "PqCQM3Pcl6Q-2947"]
theorem fibre_exact_conservative [ContinuousConstSMul G X] :
    (∀ x : X, Nonempty (PreservesColimitsOfSize.{u, u} (fibre G x)) ∧
      Nonempty (PreservesFiniteLimits (fibre G x))) ∧
    ∀ {A B : EquivEtale X G} (f : A ⟶ B), (∀ x : X, IsIso ((fibre G x).map f)) → IsIso f := by
  refine ⟨fun x => ⟨⟨?_⟩, ⟨?_⟩⟩, fun {A B} f h => (isIso_iff_bijective f).2 ⟨?_, ?_⟩⟩
  · exact preservesColimits_of_natIso (fibreIso x)
  · have : PreservesFiniteLimits (forgetAct X G) :=
      ⟨fun _ _ _ => (freeAdj X G).rightAdjoint_preservesLimits.preservesLimitsOfShape⟩
    have : PreservesFiniteLimits (forgetAct X G ⋙ fibreEt (X := TopCat.of X) x) :=
      comp_preservesFiniteLimits _ _
    exact preservesFiniteLimits_of_natIso (fibreIso x)
  · intro a a' haa'
    have h1 := ((CategoryTheory.isIso_iff_bijective _).1 (h (A.p a'))).1
    have h2 : A.p a = A.p a' := by rw [← p_fn f, haa', p_fn f]
    have := @h1 ⟨a, h2⟩ ⟨a', rfl⟩ (Subtype.ext haa')
    exact congrArg Subtype.val this
  · intro b
    obtain ⟨a, ha⟩ := ((CategoryTheory.isIso_iff_bijective _).1 (h (B.p b))).2 ⟨b, rfl⟩
    exact ⟨a.val, congrArg Subtype.val ha⟩

/-- URU5jgTvjhU-36756 (10:12:36) [prop] `Sh(X, G)` has enough points: the fibre functors at the
points of `X` form a conservative family. -/
@[buffalo "URU5jgTvjhU-36756"]
theorem fibres_conservative [ContinuousConstSMul G X] {A B : EquivEtale X G} (f : A ⟶ B)
    (h : ∀ x : X, IsIso ((fibre G x).map f)) : IsIso f :=
  fibre_exact_conservative.2 f h

/-! ## Morphisms between fibre functors -/

section Hom

variable [ContinuousConstSMul G X]

/-- The open subset `U` of `X`, as an étale space. -/
def openEt (U : Opens X) : Et (TopCat.of X) :=
  Et.mk (X := TopCat.of X) (Subtype.val : U → X)
    U.isOpen.isOpenEmbedding_subtypeVal.isLocalHomeomorph

/-- The object `G × U` of `Top(X, G)`, over `X` by `(g, u) ↦ g u`. -/
abbrev freeOpen (G : Type u) [Group G] [MulAction G X] [ContinuousConstSMul G X] (U : Opens X) :
    EquivEtale X G := freeObj G (openEt U)

/-- The element `(g, u)` of `G × U`. -/
def fmk (g : G) {U : Opens X} (u : U) : (freeOpen G U).E := (⟨g, u⟩ : FreeTot G (openEt U).Tot)

lemma freeOpen_p (g : G) {U : Opens X} (u : U) : (freeOpen G U).p (fmk g u) = g • u.val := rfl

lemma smul_fmk (h g : G) {U : Opens X} (u : U) : h • fmk g u = fmk (h * g) u := rfl

/-- The morphism `G × U → A` defined by a section of `A` on `U`. -/
def freeSec (A : EquivEtale X G) {U : Opens X} (s : U → A.E) (hs : Continuous s)
    (h : ∀ u, A.p (s u) = u.val) : freeOpen G U ⟶ A :=
  (freeEquiv (openEt U) A).symm (Et.homMk (E := openEt U) (E' := (forgetAct X G).obj A) s hs h)

lemma freeSec_apply (A : EquivEtale X G) {U : Opens X} (s : U → A.E) (hs : Continuous s)
    (h : ∀ u, A.p (s u) = u.val) (g : G) (u : U) : fn (freeSec A s hs h) (fmk g u) = g • s u :=
  rfl

omit [ContinuousConstSMul G X] in
/-- Through each point of an equivariant étale space passes a section on an open subset. -/
lemma exists_section (A : EquivEtale X G) (e : A.E) : ∃ (U : Opens X) (hU : A.p e ∈ U)
    (s : U → A.E), Continuous s ∧ (∀ u, A.p (s u) = u.val) ∧ s ⟨A.p e, hU⟩ = e := by
  obtain ⟨U, hU, s, hs⟩ := exists_sec ((forgetAct X G).obj A) e
  exact ⟨U, hU, fun u => Sec.val (E := ((forgetAct X G).obj A).obj) s u.val u.property,
    Sec.continuous (E := ((forgetAct X G).obj A).obj) s,
    fun u => Sec.proj_val (E := ((forgetAct X G).obj A).obj) s u.val u.property, hs⟩

/-- The element `(1, x)` of the fibre at `x` of `G × X`. -/
def base (G : Type u) [Group G] [MulAction G X] [ContinuousConstSMul G X] {x : X} (U : Opens X)
    (hx : x ∈ U) : (fibre G x).obj (freeOpen G U) := ⟨fmk 1 ⟨x, hx⟩, one_smul G x⟩

/-- The element of `G` attached to a morphism of fibre functors. -/
def homElt {x y : X} (η : fibre G x ⟶ fibre G y) : G :=
  (η.app (freeOpen G ⊤) (base G ⊤ trivial)).val.1

/-- The section `u ↦ (1, u)` of `G × V` on `U ⊆ V`. -/
def incl (G : Type u) [Group G] [MulAction G X] [ContinuousConstSMul G X] {U V : Opens X}
    (h : U ≤ V) : freeOpen G U ⟶ freeOpen G V :=
  freeSec (freeOpen G V) (fun u => fmk 1 ⟨u.val, h u.property⟩)
    ((continuous_sigmaMk (σ := fun _ : G => V) (i := 1)).comp (continuous_inclusion h))
    fun u => one_smul G u.val

lemma incl_apply {U V : Opens X} (h : U ≤ V) (g : G) (u : U) :
    fn (incl G h) (fmk g u) = fmk g ⟨u.val, h u.property⟩ :=
  congrArg (fun a => fmk a _) (mul_one g)

lemma eq_fmk {U : Opens X} (z : (freeOpen G U).E) :
    ∃ (g : G) (u : U), z = fmk g u ∧ (freeOpen G U).p z = g • u.val := ⟨z.1, z.2, rfl, rfl⟩

/-- The value of a morphism of fibre functors on the element `(1, x)` of `G × U`. -/
lemma hom_apply {x y : X} (η : fibre G x ⟶ fibre G y) (U : Opens X) (hx : x ∈ U) :
    ∃ hU : (homElt η)⁻¹ • y ∈ U,
      (η.app (freeOpen G U) (base G U hx)).val = fmk (homElt η) ⟨(homElt η)⁻¹ • y, hU⟩ := by
  have h1 := NatTrans.naturality_apply η (incl G (le_top : U ≤ ⊤)) (base G U hx)
  have h2 : (fibre G x).map (incl G (le_top : U ≤ ⊤)) (base G U hx) = base G ⊤ trivial :=
    Subtype.ext (incl_apply (le_top : U ≤ ⊤) 1 ⟨x, hx⟩)
  rw [h2] at h1
  obtain ⟨g, u, hz, hp⟩ := eq_fmk (η.app (freeOpen G U) (base G U hx)).val
  have h3 : homElt η = g := by
    refine (congrArg (fun z => z.val.1) h1).trans ?_
    change (fn (incl G (le_top : U ≤ ⊤)) (η.app (freeOpen G U) (base G U hx)).val).1 = g
    rw [hz, incl_apply]
    rfl
  have h4 : g • u.val = y := hp.symm.trans (η.app (freeOpen G U) (base G U hx)).property
  have h5 : (homElt η)⁻¹ • y = u.val := by rw [h3, ← h4, inv_smul_smul]
  refine ⟨h5 ▸ u.property, hz.trans ?_⟩
  exact Sigma.ext h3.symm (heq_of_eq (Subtype.ext h5.symm))

/-- The value of a morphism of fibre functors `ε_x → ε_y` on the value at `x` of a section `s`: it
is `g • s (g⁻¹ y)`, where `g` is the element of `G` attached to the morphism. -/
lemma hom_section {x y : X} (η : fibre G x ⟶ fibre G y) (A : EquivEtale X G) {U : Opens X}
    (s : U → A.E) (hs : Continuous s) (h : ∀ u, A.p (s u) = u.val) (hx : x ∈ U) :
    ∃ hU : (homElt η)⁻¹ • y ∈ U,
      (η.app A ⟨s ⟨x, hx⟩, h _⟩).val = homElt η • s ⟨(homElt η)⁻¹ • y, hU⟩ := by
  obtain ⟨hU, h1⟩ := hom_apply η U hx
  refine ⟨hU, ?_⟩
  have h2 := NatTrans.naturality_apply η (freeSec A s hs h) (base G U hx)
  have h3 : (fibre G x).map (freeSec A s hs h) (base G U hx) = ⟨s ⟨x, hx⟩, h _⟩ :=
    Subtype.ext (one_smul G _)
  rw [h3] at h2
  refine (congrArg Subtype.val h2).trans ?_
  exact (congrArg (fn (freeSec A s hs h)) h1).trans (freeSec_apply A s hs h _ _)

lemma homElt_specializes {x y : X} (η : fibre G x ⟶ fibre G y) :
    ((homElt η)⁻¹ • y : X) ⤳ x :=
  specializes_iff_forall_open.2 fun U hU hx => (hom_apply η ⟨U, hU⟩ hx).choose

lemma homElt_inv {x y : X} (η : fibre G x ≅ fibre G y) : homElt η.inv * homElt η.hom = 1 := by
  obtain ⟨_, h1⟩ := hom_apply η.hom ⊤ trivial
  let g := homElt η.hom
  obtain ⟨_, h2⟩ := hom_section η.inv (freeOpen G ⊤) (U := ⊤)
    (fun v => fmk g ⟨g⁻¹ • v.val, trivial⟩)
    ((continuous_sigmaMk (σ := fun _ : G => (⊤ : Opens X)) (i := g)).comp
      (((continuous_const_smul g⁻¹).comp continuous_subtypeVal).subtype_mk _))
    (fun v => smul_inv_smul g v.val) (x := y) (y := x) trivial
  have h3 : η.inv.app _ (η.hom.app _ (base G ⊤ trivial)) = base G ⊤ trivial :=
    ConcreteCategory.congr_hom (η.hom_inv_id_app (freeOpen G ⊤)) (base G ⊤ trivial)
  have h4 : η.hom.app _ (base G ⊤ trivial) = ⟨fmk g ⟨g⁻¹ • y, trivial⟩, smul_inv_smul g y⟩ :=
    Subtype.ext h1
  rw [h4] at h3
  exact (congrArg Sigma.fst h2).symm.trans (congrArg (fun z => z.val.1) h3)

lemma homElt_smul [T0Space X] {x y : X} (η : fibre G x ≅ fibre G y) : homElt η.hom • x = y := by
  have h1 := homElt_specializes η.hom
  have h2 := homElt_specializes η.inv
  rw [eq_inv_of_mul_eq_one_left (homElt_inv η), inv_inv] at h2
  have h3 := h1.map (continuous_const_smul (homElt η.hom))
  rw [smul_inv_smul] at h3
  exact (h2.antisymm h3).eq

omit [ContinuousConstSMul G X] in
variable (G) in
/-- For `g x = y`, the isomorphism `e ↦ g e` of the fibre functors at `x` and at `y`. -/
def transport {x y : X} (g : G) (h : g • x = y) : fibre G x ≅ fibre G y :=
  NatIso.ofComponents (fun A => Equiv.toIso
    { toFun := fun e => ⟨g • e.val, by rw [A.equivariant, e.property, h]⟩
      invFun := fun e => ⟨g⁻¹ • e.val, by rw [A.equivariant, e.property, ← h, inv_smul_smul]⟩
      left_inv := fun e => Subtype.ext (inv_smul_smul g e.val)
      right_inv := fun e => Subtype.ext (smul_inv_smul g e.val) })
    fun {A B} f => by
      ext (e : (fibre G x).obj A)
      exact Subtype.ext (fn_smul f g e.val).symm

lemma transport_homElt [T0Space X] {x y : X} (η : fibre G x ≅ fibre G y) :
    transport G (homElt η.hom) (homElt_smul η) = η := by
  ext A e
  refine Subtype.ext ?_
  obtain ⟨e, rfl⟩ := e
  obtain ⟨U, hU, s, hs, h, he⟩ := exists_section A e
  obtain ⟨hU', h1⟩ := hom_section η.hom A s hs h hU
  have h2 : (homElt η.hom)⁻¹ • y = A.p e :=
    inv_smul_eq_iff.2 (homElt_smul η).symm
  have h3 : (⟨s ⟨A.p e, hU⟩, h _⟩ : (fibre G (A.p e)).obj A) = ⟨e, rfl⟩ := Subtype.ext he
  rw [h3] at h1
  refine Eq.trans ?_ h1.symm
  change _ • e = _
  congr 1
  refine he.symm.trans (congrArg s (Subtype.ext h2.symm))

/-- PqCQM3Pcl6Q-3015 (0:50:15) [prop] For `X` a T₀ space (for instance a sober space), the
isomorphisms between the fibre functors of `Top(X, G)` at `x` and at `y` are the `g ∈ G` with
`g x = y`. In particular they are isomorphic if and only if `x` and `y` are in the same orbit. -/
@[buffalo "PqCQM3Pcl6Q-3015"]
def isoFibreEquiv [T0Space X] (x y : X) : (fibre G x ≅ fibre G y) ≃ {g : G // g • x = y} where
  toFun η := ⟨homElt η.hom, homElt_smul η⟩
  invFun g := transport G g.val g.property
  left_inv η := transport_homElt η
  right_inv g := Subtype.ext (mul_one g.val)

/-- URU5jgTvjhU-34858 (9:40:58) [prop] For `X` a T₀ space, the automorphism group of the point
`F ↦ F_x` of `Sh(X, G)` is the stabilizer `G_x`. -/
@[buffalo "URU5jgTvjhU-34858"]
def autFibreEquiv [T0Space X] (x : X) : MulAction.stabilizer G x ≃* Aut (fibre G x) where
  toFun g := .of (transport G g.val g.property)
  invFun η := ⟨homElt η.asIso.hom, homElt_smul η.asIso⟩
  left_inv g := Subtype.ext (mul_one g.val)
  right_inv η := congrArg Aut.of (transport_homElt η.asIso)
  map_mul' g h := congrArg Aut.of (by
    ext A e
    exact Subtype.ext (mul_smul g.val h.val e.val))

/-- PqCQM3Pcl6Q-3015 (0:50:15) [prop], isomorphism classes: the fibre functors at `x` and `y` are
isomorphic if and only if `x` and `y` lie in the same orbit. -/
@[buffalo "PqCQM3Pcl6Q-3015"]
theorem nonempty_iso_iff [T0Space X] (x y : X) :
    Nonempty (fibre G x ≅ fibre G y) ↔ y ∈ MulAction.orbit G x := by
  rw [(isoFibreEquiv x y).nonempty_congr, MulAction.mem_orbit_iff, nonempty_subtype]

end Hom

end Fibre

end

end Buffalo.Topos.Equivariant
