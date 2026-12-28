/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.ToposPart01c
public import Mathlib.CategoryTheory.Adjunction.Unique
public import Mathlib.Topology.Sheaves.EtaleSpace
import Grothendieck.Attr

/-!
# Buffalo, topos theory: sheaves on a space are the étale spaces over it

The lectures use throughout that a sheaf of sets on `X` is the same thing as an étale space over
`X` (a space with a local homeomorphism to `X`). The first files of the course left the entries
that rest on it unsettled, for want of the equivalence. This file proves it, in the form the other
files need: the sections of an étale space `E → Y`, pushed along a continuous map `f : X → Y`,
represent the maps out of the fibre product `X ×_Y E`.

## Main results

* `Et X`: the category of étale spaces over `X`, a full subcategory of the spaces over `X`.
* `homEquivPush`: for `f : X → Y`, `E` étale over `Y` and any space `E'` over `X`, the maps
  `X ×_Y E → E'` over `X` are the morphisms of sheaves `Γ(E) → f_* Γ(E')`.
* `etaleEquivSheaf`: the functor of sections `Et X ⥤ Sh(X)` is an equivalence.

## Implementation notes

The total spaces live in the universe of the base. The inverse functor is not made explicit: the
functor of sections is shown to be fully faithful, by `homEquivPush` for the identity of `X`, and
essentially surjective, by Mathlib's étale space of the germs of a sheaf.

## References

* the Buffalo lectures on topos theory (1973), video `URU5jgTvjhU`, 0:41:27, 3:54:35, 5:41:31
-/

@[expose] public section

universe u

open CategoryTheory TopologicalSpace Opposite Topology TypeCat

namespace Buffalo.Topos.Etale

open Buffalo.Topos.Part01

noncomputable section

variable {X Y : TopCat.{u}}

/-! ## The category of étale spaces -/

/-- The property of a space over `X` of being étale: its projection is a local homeomorphism. -/
def isEtale (X : TopCat.{u}) : ObjectProperty (Over X) := fun E => IsLocalHomeomorph E.hom.hom

/-- The category of étale spaces over `X`; the maps are the continuous maps over `X`. -/
abbrev Et (X : TopCat.{u}) : Type (u + 1) := (isEtale X).FullSubcategory

namespace Et

/-- An étale space over `X`, from a local homeomorphism `p : E → X`. -/
def mk {E : Type u} [TopologicalSpace E] (p : E → X) (hp : IsLocalHomeomorph p) : Et X :=
  ⟨Over.mk (TopCat.ofHom ⟨p, hp.continuous⟩), hp⟩

/-- The total space. -/
abbrev Tot (E : Et X) : Type u := E.obj.left

/-- The projection of an étale space. -/
abbrev proj (E : Et X) : E.Tot → X := E.obj.hom.hom

lemma isLocalHomeomorph (E : Et X) : IsLocalHomeomorph E.proj := E.property

lemma continuous_proj (E : Et X) : Continuous E.proj := E.isLocalHomeomorph.continuous

/-- The continuous map underlying a morphism of étale spaces. -/
abbrev fn {E E' : Et X} (f : E ⟶ E') : E.Tot → E'.Tot := f.hom.left.hom

lemma continuous_fn {E E' : Et X} (f : E ⟶ E') : Continuous (fn f) := f.hom.left.hom.continuous

lemma proj_fn {E E' : Et X} (f : E ⟶ E') (e : E.Tot) : E'.proj (fn f e) = E.proj e :=
  ConcreteCategory.congr_hom (Over.w f.hom) e

/-- A morphism of étale spaces, from a continuous map over `X`. -/
def homMk {E E' : Et X} (f : E.Tot → E'.Tot) (hf : Continuous f)
    (h : ∀ e, E'.proj (f e) = E.proj e) : E ⟶ E' :=
  ObjectProperty.homMk (Over.homMk (TopCat.ofHom ⟨f, hf⟩) (by ext e; exact h e))

@[simp] lemma fn_homMk {E E' : Et X} (f : E.Tot → E'.Tot) (hf : Continuous f)
    (h : ∀ e, E'.proj (f e) = E.proj e) : fn (homMk f hf h) = f := rfl

lemma hom_ext {E E' : Et X} {f g : E ⟶ E'} (h : ∀ e, fn f e = fn g e) : f = g := by
  apply ObjectProperty.hom_ext
  ext e
  exact h e

@[simp] lemma fn_comp {E E' E'' : Et X} (f : E ⟶ E') (g : E' ⟶ E'') (e : E.Tot) :
    fn (f ≫ g) e = fn g (fn f e) := rfl

@[simp] lemma fn_id (E : Et X) (e : E.Tot) : fn (𝟙 E) e = e := rfl

/-- A morphism of étale spaces is itself a local homeomorphism. -/
lemma isLocalHomeomorph_fn {E E' : Et X} (f : E ⟶ E') : IsLocalHomeomorph (fn f) :=
  .of_comp (by
    have : E'.proj ∘ fn f = E.proj := funext (proj_fn f)
    rw [this]; exact E.isLocalHomeomorph) E'.isLocalHomeomorph (continuous_fn f)

/-- A bijective morphism of étale spaces is an isomorphism. -/
lemma isIso_of_bijective {E E' : Et X} (f : E ⟶ E') (h : Function.Bijective (fn f)) :
    IsIso f := by
  let e := (isLocalHomeomorph_fn f).toHomeomorphOfBijective h
  refine ⟨homMk e.symm e.symm.continuous fun x => ?_, ?_, ?_⟩
  · rw [← proj_fn f]
    exact congrArg E'.proj (e.apply_symm_apply x)
  · exact hom_ext fun x => e.symm_apply_apply x
  · exact hom_ext fun x => e.apply_symm_apply x

lemma isIso_iff_bijective {E E' : Et X} (f : E ⟶ E') :
    IsIso f ↔ Function.Bijective (fn f) := by
  refine ⟨fun h => ⟨fun a b hab => ?_, fun b => ⟨fn (inv f) b, ?_⟩⟩, isIso_of_bijective f⟩
  · rw [← fn_id E a, ← fn_id E b, ← IsIso.hom_inv_id f, fn_comp, fn_comp, hab]
  · rw [← fn_comp, IsIso.inv_hom_id, fn_id]

end Et

/-! ## Sections -/

/-- A continuous section over `U` of a space `E` over `X`. -/
abbrev Sec (E : Over X) (U : Opens X) : Type u := (sectionsOver E).obj (op U)

namespace Sec

/-- The section with given values. -/
def mk {E : Over X} {U : Opens X} (s : U → E.left) (hs : Continuous s)
    (h : ∀ x : U, E.hom.hom (s x) = x) : Sec E U := ⟨s, hs, h⟩

/-- The value of a section. -/
def val {E : Over X} {U : Opens X} (s : Sec E U) (x : X) (hx : x ∈ U) : E.left :=
  Subtype.val s ⟨x, hx⟩

lemma continuous {E : Over X} {U : Opens X} (s : Sec E U) :
    Continuous fun x : U => s.val x x.property := s.property.1

@[simp] lemma proj_val {E : Over X} {U : Opens X} (s : Sec E U) (x : X) (hx : x ∈ U) :
    E.hom.hom (s.val x hx) = x := s.property.2 ⟨x, hx⟩

lemma ext {E : Over X} {U : Opens X} {s t : Sec E U}
    (h : ∀ (x : X) (hx : x ∈ U), s.val x hx = t.val x hx) : s = t :=
  Subtype.ext (funext fun x => h x x.property)

@[simp] lemma val_mk {E : Over X} {U : Opens X} (s : U → E.left) (hs : Continuous s)
    (h : ∀ x : U, E.hom.hom (s x) = x) (x : X) (hx : x ∈ U) :
    (mk s hs h : Sec E U).val x hx = s ⟨x, hx⟩ := rfl

@[simp] lemma val_map {E : Over X} {U V : (Opens X)ᵒᵖ} (i : U ⟶ V) (s : (sectionsOver E).obj U)
    (x : X) (hx : x ∈ V.unop) :
    val (U := V.unop) ((sectionsOver E).map i s) x hx =
      val (U := U.unop) s x (i.unop.le hx) := rfl

@[simp] lemma val_app {E E' : Over X} (f : E ⟶ E') {U : (Opens X)ᵒᵖ} (s : (sectionsOver E).obj U)
    (x : X) (hx : x ∈ U.unop) :
    val (U := U.unop) ((sectionsFunctor.map f).app U s) x hx = f.left.hom (val s x hx) := rfl

end Sec

/-- Through every point of an étale space passes a local section. -/
lemma exists_sec (E : Et X) (e : E.Tot) :
    ∃ (U : Opens X) (hU : E.proj e ∈ U) (s : Sec E.obj U), s.val _ hU = e := by
  let φ := E.isLocalHomeomorph.localInverseAt e
  refine ⟨⟨φ.source, φ.open_source⟩, E.isLocalHomeomorph.apply_self_mem_localInverseAt_source,
    Sec.mk (fun x => φ x) ?_ (fun x => ?_), ?_⟩
  · exact φ.continuousOn.comp_continuous continuous_subtypeVal fun x => x.property
  · exact E.isLocalHomeomorph.apply_localInverseAt_of_mem x.property
  · exact E.isLocalHomeomorph.localInverseAt_apply_self

/-- Two sections of an étale space with the same value at a point agree near it. -/
lemma sec_eq_near (E : Et X) {U V : Opens X} (s : Sec E.obj U) (t : Sec E.obj V) (x : X)
    (hU : x ∈ U) (hV : x ∈ V) (h : s.val x hU = t.val x hV) :
    ∃ W : Opens X, x ∈ W ∧ ∃ (hWU : W ≤ U) (hWV : W ≤ V),
      ∀ (y : X) (hy : y ∈ W), s.val y (hWU hy) = t.val y (hWV hy) := by
  let g₁ : (U ⊓ V : Opens X) → E.Tot := fun y => s.val y y.property.1
  let g₂ : (U ⊓ V : Opens X) → E.Tot := fun y => t.val y y.property.2
  have hg₁ : Continuous g₁ := s.continuous.comp (continuous_inclusion (inf_le_left : U ⊓ V ≤ U))
  have hg₂ : Continuous g₂ := t.continuous.comp (continuous_inclusion (inf_le_right : U ⊓ V ≤ V))
  have ho : IsOpen {y | g₁ y = g₂ y} :=
    E.isLocalHomeomorph.isLocallyInjective.isOpen_eqLocus hg₁ hg₂
      (funext fun y => (s.proj_val _ _).trans (t.proj_val _ _).symm)
  refine ⟨⟨_, (U ⊓ V).isOpen.isOpenMap_subtypeVal _ ho⟩, ⟨⟨x, hU, hV⟩, h, rfl⟩, ?_, ?_, ?_⟩
  · rintro _ ⟨y, -, rfl⟩; exact y.property.1
  · rintro _ ⟨y, -, rfl⟩; exact y.property.2
  · rintro _ ⟨y, hy, rfl⟩; exact hy

/-- The set of values of a section of an étale space is open. -/
lemma isOpen_range_sec (E : Et X) {U : Opens X} (s : Sec E.obj U) :
    IsOpen {e : E.Tot | ∃ h : E.proj e ∈ U, s.val _ h = e} := by
  rw [isOpen_iff_mem_nhds]
  rintro e ⟨hU, he⟩
  obtain ⟨W, hW, hWe, hWi⟩ := E.isLocalHomeomorph.isLocallyInjective e
  have hc : Continuous fun x : U => s.val x x.property := s.continuous
  have h1 : IsOpen ((↑) '' ((fun x : U => s.val x x.property) ⁻¹' W) : Set X) :=
    U.isOpen.isOpenMap_subtypeVal _ (hW.preimage hc)
  refine Filter.mem_of_superset ((hW.inter (h1.preimage E.continuous_proj)).mem_nhds
    ⟨hWe, ⟨⟨_, hU⟩, ?_, rfl⟩⟩) ?_
  · change s.val _ hU ∈ W
    rwa [he]
  · rintro e' ⟨he', ⟨x, hx, hxe⟩⟩
    have hx' : E.proj e' ∈ U := hxe ▸ x.property
    refine ⟨hx', hWi ?_ he' (s.proj_val _ _)⟩
    have : x = ⟨E.proj e', hx'⟩ := Subtype.ext hxe
    subst this
    exact hx

/-! ## Maps out of a fibre product -/

/-- The fibre product `X ×_Y E` of an étale space `E` over `Y`, étale over `X`. -/
def pull (f : X ⟶ Y) (E : Et Y) : Et X :=
  Et.mk (fun q : {q : X × E.Tot // f.hom q.1 = E.proj q.2} => q.val.1)
    (isLocalHomeomorph_pullback f.hom f.hom.continuous E.proj E.isLocalHomeomorph)

/-- A point of the fibre product. -/
def pullMk (f : X ⟶ Y) (E : Et Y) (x : X) (e : E.Tot) (h : f.hom x = E.proj e) :
    (pull f E).Tot := ⟨(x, e), h⟩

/-- The second projection `X ×_Y E → E`. -/
def pullSnd (f : X ⟶ Y) (E : Et Y) (q : (pull f E).Tot) : E.Tot :=
  (Subtype.val (p := fun q : X × E.Tot => f.hom q.1 = E.proj q.2) q).2

lemma continuous_pullSnd (f : X ⟶ Y) (E : Et Y) : Continuous (pullSnd f E) :=
  continuous_snd.comp continuous_subtypeVal

lemma pull_condition (f : X ⟶ Y) (E : Et Y) (q : (pull f E).Tot) :
    f.hom ((pull f E).proj q) = E.proj (pullSnd f E q) :=
  Subtype.property (p := fun q : X × E.Tot => f.hom q.1 = E.proj q.2) q

@[simp] lemma proj_pullMk (f : X ⟶ Y) (E : Et Y) (x : X) (e : E.Tot) (h : f.hom x = E.proj e) :
    (pull f E).proj (pullMk f E x e h) = x := rfl

@[simp] lemma pullSnd_pullMk (f : X ⟶ Y) (E : Et Y) (x : X) (e : E.Tot)
    (h : f.hom x = E.proj e) : pullSnd f E (pullMk f E x e h) = e := rfl

lemma pull_ext {f : X ⟶ Y} {E : Et Y} {q q' : (pull f E).Tot}
    (h₁ : (pull f E).proj q = (pull f E).proj q') (h₂ : pullSnd f E q = pullSnd f E q') :
    q = q' := Subtype.ext (Prod.ext h₁ h₂)

lemma continuous_pullMk {T : Type*} [TopologicalSpace T] (f : X ⟶ Y) (E : Et Y) {a : T → X}
    {b : T → E.Tot} (ha : Continuous a) (hb : Continuous b)
    (h : ∀ t, f.hom (a t) = E.proj (b t)) :
    Continuous fun t => pullMk f E (a t) (b t) (h t) :=
  (ha.prodMk hb).subtype_mk h

section Push

variable (f : X ⟶ Y) (E : Et Y) (E' : Over X)

/-- The section `x ↦ (x, s(f x))` of the fibre product defined by a section `s` of `E`. -/
def pullSec {V : Opens Y} (s : Sec E.obj V) : Sec (pull f E).obj ((Opens.map f).obj V) :=
  Sec.mk (fun x => pullMk f E x (s.val (f.hom x) x.property) (s.proj_val _ _).symm)
    (continuous_pullMk f E continuous_subtypeVal
      (s.continuous.comp ((f.hom.continuous.comp continuous_subtypeVal).subtype_mk
        fun x => x.property)) _) fun _ => rfl

variable {f E E'} in
/-- A morphism `Γ(E) → f_* Γ(E')` only depends, at a point, on the value of the section. -/
lemma push_congr (φ : sectionsOver E.obj ⟶ (TopCat.Presheaf.pushforward _ f).obj (sectionsOver E'))
    {U V : Opens Y} (s : Sec E.obj U) (t : Sec E.obj V) (x : X) (hU : f.hom x ∈ U)
    (hV : f.hom x ∈ V) (h : s.val _ hU = t.val _ hV) :
    Sec.val (U := (Opens.map f).obj U) (φ.app (op U) s) x hU =
      Sec.val (U := (Opens.map f).obj V) (φ.app (op V) t) x hV := by
  obtain ⟨W, hW, hWU, hWV, hst⟩ := sec_eq_near E s t _ hU hV h
  have h1 : (sectionsOver E.obj).map (homOfLE hWU).op s =
      (sectionsOver E.obj).map (homOfLE hWV).op t := Sec.ext fun y hy => hst y hy
  have h2 := congrArg (φ.app (op W)) h1
  rw [NatTrans.naturality_apply, NatTrans.naturality_apply] at h2
  exact congrArg (fun r => Sec.val (U := (Opens.map f).obj W) r x hW) h2

variable {f E E'} in
lemma exists_sec_pull (q : (pull f E).Tot) :
    ∃ (V : Opens Y) (hV : f.hom ((pull f E).proj q) ∈ V) (s : Sec E.obj V),
      s.val _ hV = pullSnd f E q := by
  have h : ∀ y, y = E.proj (pullSnd f E q) →
      ∃ (V : Opens Y) (hV : y ∈ V) (s : Sec E.obj V), s.val _ hV = pullSnd f E q := by
    rintro _ rfl
    exact exists_sec E _
  exact h _ (pull_condition f E q)

variable {f E E'} in
/-- The map `X ×_Y E → E'` defined by a morphism `Γ(E) → f_* Γ(E')`. -/
def pushFn (φ : sectionsOver E.obj ⟶ (TopCat.Presheaf.pushforward _ f).obj (sectionsOver E'))
    (q : (pull f E).Tot) : E'.left :=
  Sec.val (U := (Opens.map f).obj (exists_sec_pull q).choose)
    (φ.app _ (exists_sec_pull q).choose_spec.choose_spec.choose) ((pull f E).proj q)
    (exists_sec_pull q).choose_spec.choose

variable {f E E'} in
lemma pushFn_eq (φ : sectionsOver E.obj ⟶ (TopCat.Presheaf.pushforward _ f).obj (sectionsOver E'))
    (q : (pull f E).Tot) {V : Opens Y} (hV : f.hom ((pull f E).proj q) ∈ V) (s : Sec E.obj V)
    (h : s.val _ hV = pullSnd f E q) :
    pushFn φ q = Sec.val (U := (Opens.map f).obj V) (φ.app (op V) s) ((pull f E).proj q) hV :=
  push_congr φ _ _ _ _ _ ((exists_sec_pull q).choose_spec.choose_spec.choose_spec.trans h.symm)

variable {f E E'} in
lemma continuous_pushFn
    (φ : sectionsOver E.obj ⟶ (TopCat.Presheaf.pushforward _ f).obj (sectionsOver E')) :
    Continuous (pushFn φ) := by
  rw [continuous_iff_continuousAt]
  intro q₀
  obtain ⟨V, hV, s, hs⟩ := exists_sec_pull q₀
  let N : Set (pull f E).Tot := pullSnd f E ⁻¹' {e | ∃ h : E.proj e ∈ V, s.val _ h = e}
  have hN : IsOpen N := (isOpen_range_sec E s).preimage (continuous_pullSnd f E)
  have key : ∀ q ∈ N, ∃ h : f.hom ((pull f E).proj q) ∈ V, s.val _ h = pullSnd f E q := by
    rintro q ⟨h, hh⟩
    refine ⟨(pull_condition f E q).symm ▸ h, ?_⟩
    simpa only [pull_condition f E q] using hh
  have hqN : q₀ ∈ N := by
    have : ∀ y (hy : y ∈ V), y = E.proj (pullSnd f E q₀) → s.val y hy = pullSnd f E q₀ →
        q₀ ∈ N := by
      rintro _ hy rfl h
      exact ⟨hy, h⟩
    exact this _ hV (pull_condition f E q₀) hs
  refine ContinuousOn.continuousAt (s := N) ?_ (hN.mem_nhds hqN)
  rw [continuousOn_iff_continuous_domRestrict]
  have hm : ∀ q : N, (pull f E).proj q ∈ (Opens.map f).obj V := fun q => (key _ q.property).choose
  exact ((Sec.continuous (U := (Opens.map f).obj V) (φ.app (op V) s)).comp
    (((pull f E).continuous_proj.comp continuous_subtypeVal).subtype_mk hm)).congr
    fun q => (pushFn_eq φ q.val _ s (key _ q.property).choose_spec).symm

/-- The morphism `Γ(E) → f_* Γ(E')`, `s ↦ (x ↦ h(x, s(f x)))`, defined by a map
`h : X ×_Y E → E'` over `X`. -/
def pushHom (h : (pull f E).obj ⟶ E') :
    sectionsOver E.obj ⟶ (TopCat.Presheaf.pushforward _ f).obj (sectionsOver E') where
  app V := ↾fun s => (sectionsFunctor.map h).app (op ((Opens.map f).obj V.unop))
    (pullSec f E (V := V.unop) s)
  naturality _ _ _ := rfl

variable {f E E'} in
lemma val_pushHom (h : (pull f E).obj ⟶ E') {V : (Opens Y)ᵒᵖ} (s : (sectionsOver E.obj).obj V)
    (x : X) (hx : f.hom x ∈ V.unop) :
    Sec.val (U := (Opens.map f).obj V.unop) ((pushHom f E E' h).app V s) x hx =
      h.left.hom (pullMk f E x (Sec.val (U := V.unop) s (f.hom x) hx)
        (Sec.proj_val (U := V.unop) s _ _).symm) := rfl

variable {f E E'} in
/-- The map `X ×_Y E → E'` over `X` defined by a morphism `Γ(E) → f_* Γ(E')`. -/
def ofPush (φ : sectionsOver E.obj ⟶ (TopCat.Presheaf.pushforward _ f).obj (sectionsOver E')) :
    (pull f E).obj ⟶ E' :=
  Over.homMk (TopCat.ofHom ⟨pushFn φ, continuous_pushFn φ⟩) (by
    ext q
    exact Sec.proj_val (U := (Opens.map f).obj _) _ _ _)

/-- **Maps out of a fibre product.** For `f : X → Y`, `E` étale over `Y` and `E'` a space over
`X`, the continuous maps `X ×_Y E → E'` over `X` are the morphisms of sheaves `Γ(E) → f_* Γ(E')`:
a map `h` gives `s ↦ (x ↦ h(x, s(f x)))`. -/
def homEquivPush : ((pull f E).obj ⟶ E') ≃
    (sectionsOver E.obj ⟶ (TopCat.Presheaf.pushforward _ f).obj (sectionsOver E')) where
  toFun := pushHom f E E'
  invFun := ofPush
  left_inv h := by
    refine Over.OverMorphism.ext (TopCat.hom_ext (ContinuousMap.ext fun q => ?_))
    obtain ⟨V, hV, s, hs⟩ := exists_sec_pull q
    refine (pushFn_eq (pushHom f E E' h) q hV s hs).trans ?_
    refine (val_pushHom h (V := op V) s _ hV).trans (congrArg h.left.hom (pull_ext rfl ?_))
    exact hs
  right_inv φ := by
    refine NatTrans.ext (funext fun V => ?_)
    ext s
    refine Sec.ext (U := (Opens.map f).obj V.unop) fun x hx => ?_
    exact pushFn_eq φ (pullMk f E x (Sec.val (U := V.unop) s (f.hom x) hx)
      (Sec.proj_val (U := V.unop) s _ _).symm) hx s rfl

end Push

/-! ## The equivalence -/

/-- The sheaf of sections, as a functor from the étale spaces to the sheaves. -/
def secFunctor (X : TopCat.{u}) : Et X ⥤ TopCat.Sheaf (Type u) X where
  obj E := sectionSheaf E.proj
  map f := ⟨sectionsFunctor.map f.hom⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The projection `X ×_X E → E`, for the identity of `X`. -/
def pullId (E : Et X) : E ⟶ pull (𝟙 X) E :=
  Et.homMk (fun e => pullMk (𝟙 X) E (E.proj e) e rfl)
    (continuous_pullMk _ _ E.continuous_proj continuous_id _) fun _ => rfl

instance faithful_secFunctor : (secFunctor X).Faithful where
  map_injective {E E'} a b h := Et.hom_ext fun e => by
    obtain ⟨U, hU, s, hs⟩ := exists_sec E e
    have := congrArg (fun k => Sec.val (U := U) (k.hom.app (op U) s) _ hU) h
    rw [← hs]
    exact this

instance full_secFunctor : (secFunctor X).Full where
  map_surjective {E E'} φ := by
    let h := (homEquivPush (𝟙 X) E E'.obj).symm φ.hom
    refine ⟨pullId E ≫ ⟨h⟩, ?_⟩
    apply Sheaf.hom_ext
    have := (homEquivPush (𝟙 X) E E'.obj).apply_symm_apply φ.hom
    refine Eq.trans (NatTrans.ext (funext fun V => ?_)) this
    ext s
    refine Sec.ext (U := V.unop) fun x hx => ?_
    change h.left.hom (pullMk (𝟙 X) E _ _ _) = h.left.hom (pullMk (𝟙 X) E _ _ _)
    exact congrArg h.left.hom (pull_ext (Sec.proj_val (U := V.unop) s _ _) rfl)

section Germs

variable (F : TopCat.Presheaf (Type u) X)

/-- The section `x ↦ s_x` of the space of germs defined by a section of a presheaf. -/
def germFn {U : Opens X} (s : F.obj (op U)) (x : U) : F.EtaleSpace :=
  ⟨x, F.germ U x x.property s⟩

lemma continuous_germFn {U : Opens X} (s : F.obj (op U)) : Continuous (germFn F s) := by
  refine continuous_generateFrom_iff.2 ?_
  rintro _ ⟨V, t, rfl⟩
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨hV, h⟩
  obtain ⟨W, hW, i₁, i₂, hst⟩ := F.germ_eq _ x.property hV _ _ h
  refine Filter.mem_of_superset ((W.isOpen.preimage continuous_subtypeVal).mem_nhds hW) ?_
  intro y hy
  refine ⟨i₂.le hy, ?_⟩
  change F.germ U y y.property s = F.germ V y (i₂.le hy) t
  rw [← F.germ_res_apply i₁ y hy, hst, F.germ_res_apply]

lemma isOpen_range_germFn {U : Opens X} (s : F.obj (op U)) : IsOpen (Set.range (germFn F s)) := by
  refine isOpen_generateFrom_of_mem ⟨U, s, ?_⟩
  ext g
  constructor
  · rintro ⟨h, hg⟩
    exact ⟨⟨g.base, h⟩, by cases g; exact congrArg (TopCat.Presheaf.EtaleSpace.mk _) hg.symm⟩
  · rintro ⟨y, rfl⟩
    exact ⟨y.property, rfl⟩

lemma exists_germFn (g : F.EtaleSpace) :
    ∃ (U : Opens X) (hU : g.base ∈ U) (s : F.obj (op U)), germFn F s ⟨g.base, hU⟩ = g := by
  obtain ⟨U, hU, s, hs⟩ := F.exists_germ_eq g.germ
  exact ⟨U, hU, s, by cases g; exact congrArg (TopCat.Presheaf.EtaleSpace.mk _) hs⟩

/-- The space of germs of a presheaf is étale over the base. -/
lemma isLocalHomeomorph_germs : IsLocalHomeomorph (TopCat.Presheaf.EtaleSpace.base (F := F)) := by
  refine isLocalHomeomorph_of_isOpenMap (TopCat.Presheaf.EtaleSpace.continuous_base F) ?_ ?_
  · intro W hW
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨g, hg, rfl⟩
    obtain ⟨U, hU, s, hs⟩ := exists_germFn F g
    refine Filter.mem_of_superset ((U.isOpen.isOpenMap_subtypeVal _
      (hW.preimage (continuous_germFn F s))).mem_nhds ⟨⟨g.base, hU⟩, ?_, rfl⟩) ?_
    · change germFn F s _ ∈ W
      rwa [hs]
    · rintro _ ⟨y, hy, rfl⟩
      exact ⟨_, hy, rfl⟩
  · intro g
    obtain ⟨U, hU, s, hs⟩ := exists_germFn F g
    refine ⟨_, isOpen_range_germFn F s, ⟨_, hs⟩, ?_⟩
    rintro _ ⟨y, rfl⟩ _ ⟨z, rfl⟩ h
    exact congrArg _ (Subtype.ext h)

end Germs

/-- The canonical map from a sheaf to the sections of the space of its germs. -/
def toGermSections (F : TopCat.Sheaf (Type u) X) :
    F ⟶ sectionSheaf (TopCat.Presheaf.EtaleSpace.base (F := F.presheaf)) where
  hom :=
    { app U := ↾fun s => ⟨germFn F.presheaf (U := U.unop) s,
        continuous_germFn F.presheaf (U := U.unop) s, fun _ => rfl⟩
      naturality U V i := by
        refine ConcreteCategory.hom_ext _ _ fun s => Subtype.ext (funext fun x => ?_)
        exact congrArg (fun g => (⟨x, g⟩ : F.presheaf.EtaleSpace))
          (F.presheaf.germ_res_apply i.unop x x.property s) }

lemma toGermSections_bijective (F : TopCat.Sheaf (Type u) X) (U : Opens X) :
    Function.Bijective ((toGermSections F).hom.app (op U)) := by
  have hinj : ∀ U, Function.Injective ((toGermSections F).hom.app (op U)) := fun U s t h =>
    TopCat.Presheaf.section_ext F U s t fun x hx => by
      have h1 : germFn F.presheaf s ⟨x, hx⟩ = germFn F.presheaf t ⟨x, hx⟩ :=
        congrFun (congrArg Subtype.val h) ⟨x, hx⟩
      injection h1
  refine ⟨hinj U, TopCat.Presheaf.app_surjective_of_injective_of_locally_surjective
    (toGermSections F) U (fun x _ =>
      TopCat.Presheaf.stalkFunctor_map_injective_of_app_injective hinj x) fun t x hx => ?_⟩
  let E := Et.mk TopCat.Presheaf.EtaleSpace.base (isLocalHomeomorph_germs F.presheaf)
  have ht : ∃ (V : Opens X) (hV : x ∈ V) (s : F.obj.obj (op V)),
      germFn F.presheaf s ⟨x, hV⟩ = Sec.val (E := E.obj) t x hx := by
    obtain ⟨V, hV, s, hs⟩ := exists_germFn F.presheaf (Sec.val (E := E.obj) t x hx)
    have hb : (Sec.val (E := E.obj) t x hx).base = x := Sec.proj_val (E := E.obj) t x hx
    refine ⟨V, hb ▸ hV, s, ?_⟩
    exact Eq.trans (congrArg _ (Subtype.ext hb.symm)) hs
  obtain ⟨V, hV, s, hs⟩ := ht
  obtain ⟨W, hW, hWV, hWU, h⟩ :=
    sec_eq_near E ((toGermSections F).hom.app (op V) s) t x hV hx hs
  refine ⟨W, hW, homOfLE hWU, F.obj.map (homOfLE hWV).op s, ?_⟩
  rw [NatTrans.naturality_apply]
  exact Sec.ext (E := E.obj) h

instance essSurj_secFunctor : (secFunctor X).EssSurj where
  mem_essImage F := by
    have h1 : IsIso (toGermSections F).hom := by
      have (U : (Opens X)ᵒᵖ) : IsIso ((toGermSections F).hom.app U) :=
        (isIso_iff_bijective _).2 (toGermSections_bijective F U.unop)
      exact NatIso.isIso_of_isIso_app _
    have : IsIso ((TopCat.Sheaf.forget (Type u) X).map (toGermSections F)) := h1
    have : IsIso (toGermSections F) :=
      isIso_of_reflects_iso (toGermSections F) (TopCat.Sheaf.forget (Type u) X)
    exact ⟨Et.mk TopCat.Presheaf.EtaleSpace.base (isLocalHomeomorph_germs F.presheaf),
      ⟨(asIso (toGermSections F)).symm⟩⟩

instance isEquivalence_secFunctor : (secFunctor X).IsEquivalence where

/-- **Étale spaces and sheaves.** The functor of sections is an equivalence from the category of
étale spaces over `X` to the category of sheaves of sets on `X`. -/
def etaleEquivSheaf (X : TopCat.{u}) : Et X ≌ TopCat.Sheaf (Type u) X :=
  (secFunctor X).asEquivalence

end

end Buffalo.Topos.Etale
