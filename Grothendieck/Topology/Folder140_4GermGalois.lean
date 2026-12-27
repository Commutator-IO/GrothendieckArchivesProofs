/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.CategoryTheory.Folder140_2MultigaloisPoints
public import Grothendieck.Topology.Folder140_4GermTorsor
import Grothendieck.Attr

/-!
# Folder 140-4, pages 243, 244, 247 and 252: the coverings of a germ as a galoisian category

Page 243 takes a germ `𝒮` whose category of coverings `Rev(𝒮)` is multigaloisian, and a morphism
`T → 𝒮` where `T` is `1`-connected. The inverse image on `T` is a fibre functor, with group
`π₁(𝒮, T)`, (49) and (50). If `𝒮` is `0`-connected, `Rev(𝒮)` is galoisian and equivalent to the
category of the sets with an action of `π₁(𝒮, T)`, (51).

This file proves (51) with another hypothesis: `𝒮` has a universal covering, that is a covering
whose germ is `1`-connected and which is surjective over an element of `Φ`. That the category is
multigaloisian becomes a conclusion.

## Main results

* `fibre_precomp_bijective`, `fibrePrecomp`: (71), page 252: a morphism `T' → T` of germs over `𝒮`,
  with `T` `1`-connected and `T'` `0`-connected, defines an isomorphism of the fibre functors;
* `RevUniv`, `IsUniversal.nonempty_hom`: the groupoid of the universal coverings, page 247, is
  connected;
* `fibre_isEquivalence`: the equivalence (51);
* `isMultigaloisian`: the category of the coverings is multigaloisian, in the sense of folder 140-2.

Not formalised: the case of a germ which is not `0`-connected, where the category would be a product
of categories of this kind; the implication from multigaloisian to the existence of a universal
covering.

The pages were located through the transcription of KokunoYumeto/grothendieck-longue-marche
(edition 18, AI-produced, checked by no person) and read on the Montpellier facsimile; page numbers
are ours (the archivists').

## References

* A. Grothendieck, folder 140-4 (*La Longue Marche à travers la théorie de Galois*), pp. 243, 244,
  247, 252, facsimile; `docs/review/folder-140-inventory.md`
-/

@[expose] public noncomputable section

namespace Grothendieck.Folder140_4Germs

open CategoryTheory Topology Filter Set Opposite

universe u

namespace Cov

open SpaceGerm

variable {𝒮 : SpaceGerm.{u}} {X E E' : Cov 𝒮}

/-! ## The fibre functors -/

/-- The section of value `a` of the constant covering of value `F`. -/
def constSec {𝒯 : SpaceGerm.{u}} (F : Type u) (a : F) :
    Over.mk (𝟙 𝒯) ⟶ toOver.obj ((const 𝒯).obj F) :=
  (unitIso 𝒯).inv ≫ toOver.map ((const 𝒯).map (TypeCat.ofHom fun _ => a))

/-- The morphisms over `𝒯` from a `0`-connected germ to a constant covering are constant. -/
lemma constSec_bijective {𝒯 : SpaceGerm.{u}} (T : Over 𝒯) (hT : ZeroConnected T.left)
    (F : Type u) : Function.Bijective fun a : F => Over.mkIdTerminal.from T ≫ constSec F a := by
  have hne := neBot_of_zeroConnected hT
  have hf := hT.1
  obtain ⟨b, hb⟩ := exists_rep T.hom
  let c : F → Rep T.left ((const 𝒯).obj F).germ := fun a =>
    { dom := b.dom
      toFun := fun x => (b.toFun x, toDisc a)
      continuous_toFun := Continuous.prodMk (X := 𝒯) (Y := Disc F) b.continuous_toFun
        continuous_const
      preimage_mem := fun V ⟨U, hU, hV⟩ => mem_of_superset (b.preimage_mem U hU)
        fun x ⟨h, h'⟩ => ⟨h, hV h'⟩ }
  have hc : ∀ a, (Over.mkIdTerminal.from T ≫ constSec F a).left = (c a).hom := fun a => by
    have h1 : (Over.mkIdTerminal.from T).left = b.hom := by
      rw [hb]
      exact (Category.comp_id _).symm.trans (Over.w (Over.mkIdTerminal.from T))
    change (Over.mkIdTerminal.from T).left ≫ _ = _
    rw [h1]
    exact Rep.hom_eq_iff.2 ⟨b.dom, b.dom_mem, fun x hx =>
      ⟨⟨hx, mem_univ _, mem_univ _⟩, hx, rfl⟩⟩
  constructor
  · intro a a' h
    have h1 : (c a).hom = (c a').hom := by
      rw [← hc, ← hc]
      exact congrArg CommaMorphism.left h
    obtain ⟨W, hW, h1⟩ := Rep.hom_eq_iff.1 h1
    obtain ⟨x, hx⟩ := hne.nonempty_of_mem hW
    exact congrArg Prod.snd (h1 x hx).choose_spec.choose_spec
  · intro k
    obtain ⟨r, hr⟩ : ∃ r : Rep T.left ((const 𝒯).obj F).germ, r.hom = k.left := exists_rep _
    let m := constRepOf (𝒮 := T.left) (E := PUnit.{u + 1}) (F := F) r.dom r.dom_mem
      (fun y => (r.toFun y.1).2)
      ((continuous_snd_constCov 𝒯 F).comp (r.continuous_toFun.comp continuous_fst))
    obtain ⟨g, hg⟩ := (const T.left).map_surjective (X := PUnit.{u + 1}) (Y := F) m.hom
    obtain ⟨W, hW, h⟩ := RevRep.hom_eq_iff.1 hg
    refine ⟨g PUnit.unit, Over.OverMorphism.ext ((hc _).trans ?_)⟩
    have h1 : r.hom ≫ ((const 𝒯).obj F).projHom = b.hom := by
      rw [hr, hb]
      exact Over.w k
    obtain ⟨W', hW', h'⟩ := Rep.hom_eq_iff.1 h1
    rw [← hr]
    refine Rep.hom_eq_iff.2 ⟨_, inter_mem hW hW', fun x hx => ?_⟩
    obtain ⟨⟨p, _⟩, q, e⟩ := h' x hx.2
    obtain ⟨_, _, e'⟩ := h (x, PUnit.unit) hx.1
    exact ⟨q, p, Prod.ext e.symm (congrArg (fun z : T.left × Disc F => z.2) e')⟩

/-- For a `1`-connected germ `𝒯` and a `0`-connected germ `T` over `𝒯`, a section over `T` of a
covering of `𝒯` comes from one section over `𝒯`. -/
lemma section_bijective {𝒯 : SpaceGerm.{u}} (h𝒯 : OneConnected 𝒯) (T : Over 𝒯)
    (hT : ZeroConnected T.left) (A : Cov 𝒯) : Function.Bijective
      fun k : Over.mk (𝟙 𝒯) ⟶ toOver.obj A => Over.mkIdTerminal.from T ≫ k := by
  have h0 : (const 𝒯).IsEquivalence := h𝒯
  obtain ⟨F, ⟨i⟩⟩ := h0.essSurj.mem_essImage A
  have h1 : ∀ T' : Over 𝒯, ZeroConnected T'.left → Function.Bijective
      fun a : F => Over.mkIdTerminal.from T' ≫ constSec F a ≫ toOver.map i.hom := fun T' hT' => by
    have h3 : Function.Bijective fun k : T' ⟶ toOver.obj ((const 𝒯).obj F) =>
        k ≫ (toOver.mapIso i).hom := (Iso.homToEquiv (toOver.mapIso i)).bijective
    have h2 := h3.comp (constSec_bijective T' hT' F)
    have h4 : (fun a : F => Over.mkIdTerminal.from T' ≫ constSec F a ≫ toOver.map i.hom) =
        (fun k : T' ⟶ toOver.obj ((const 𝒯).obj F) => k ≫ (toOver.mapIso i).hom) ∘
          fun a : F => Over.mkIdTerminal.from T' ≫ constSec F a :=
      funext fun a => (Category.assoc _ _ _).symm
    rw [h4]
    exact h2
  have h2 := h1 (Over.mk (𝟙 𝒯)) h𝒯.zeroConnected
  have h3 : Over.mkIdTerminal.from (Over.mk (𝟙 𝒯)) = 𝟙 _ := Over.mkIdTerminal.hom_ext _ _
  simp only [h3, Category.id_comp] at h2
  exact (Function.Bijective.of_comp_iff _ h2).1 (h1 T hT)

/-- Page 252, (71): for a morphism `T' → T` of germs over `𝒮`, with `T` `1`-connected and `T'`
`0`-connected, the fibre functors defined by `T` and `T'` are isomorphic. -/
@[montpellier "140-4, 252"]
theorem fibre_precomp_bijective {T T' : Over 𝒮} (hT : OneConnected T.left)
    (hT' : ZeroConnected T'.left) (j : T' ⟶ T) (A : Cov 𝒮) :
    Function.Bijective fun k : T ⟶ toOver.obj A => j ≫ k := by
  let f := T.hom
  let T₁ : Over T.left := Over.mk j.left
  let i : (Over.map f).obj (Over.mk (𝟙 T.left)) ≅ T := Over.isoMk (Iso.refl _) (by simp [f])
  let i' : (Over.map f).obj T₁ ≅ T' := Over.isoMk (Iso.refl _) (by simp [f, T₁])
  have h1 := (homEquivPb f A T₁).bijective.comp ((section_bijective hT T₁ hT' (pb f A)).comp
    (homEquivPb f A (Over.mk (𝟙 T.left))).symm.bijective)
  have h2 := (Iso.homFromEquiv i').bijective.comp (h1.comp (Iso.homFromEquiv i).symm.bijective)
  convert h2 using 1
  funext k
  have h3 : (homEquivPb f A T₁) (Over.mkIdTerminal.from T₁ ≫
      (homEquivPb f A (Over.mk (𝟙 T.left))).symm (i.hom ≫ k)) =
      (Over.map f).map (Over.mkIdTerminal.from T₁) ≫ i.hom ≫ k := by
    rw [homEquivPb_apply, Functor.map_comp, Category.assoc, ← homEquivPb_apply,
      Equiv.apply_symm_apply]
  change j ≫ k = i'.inv ≫ (homEquivPb f A T₁) (Over.mkIdTerminal.from T₁ ≫
      (homEquivPb f A (Over.mk (𝟙 T.left))).symm (i.hom ≫ k))
  rw [h3, ← Category.assoc, ← Category.assoc]
  congr 1
  ext : 1
  have h4 : (Over.mkIdTerminal.from T₁).left = j.left :=
    (Category.comp_id _).symm.trans (Over.w (Over.mkIdTerminal.from T₁))
  change j.left = (𝟙 _ ≫ (Over.mkIdTerminal.from T₁).left) ≫ 𝟙 _
  rw [Category.comp_id, Category.id_comp, h4]

/-- The isomorphism of the fibre functors defined by a morphism of germs over `𝒮`, (71),
page 252. -/
@[montpellier "140-4, 252"]
def fibrePrecomp {T T' : Over 𝒮} (hT : OneConnected T.left) (hT' : ZeroConnected T'.left)
    (j : T' ⟶ T) : fibre T ≅ fibre T' :=
  NatIso.ofComponents (fun A => (Equiv.ofBijective _
    (fibre_precomp_bijective hT hT' j A)).toIso) fun g => by
      ext k
      exact (Category.assoc j k (toOver.map g)).symm

/-- A `1`-connected germ over `𝒮` has a morphism to every universal covering. -/
lemma IsUniversal.exists_lift (hX : IsUniversal X) {T : Over 𝒮} (hT : OneConnected T.left) :
    Nonempty (T ⟶ toOver.obj X) := by
  have hne := neBot_of_zeroConnected hT.zeroConnected
  have h0 : (const T.left).IsEquivalence := hT
  let P := pb T.hom X
  obtain ⟨F, ⟨i⟩⟩ := h0.essSurj.mem_essImage P
  obtain ⟨g, -⟩ : ∃ g : RevRep P (constCov T.left F), g.hom = i.inv := exists_revRep _
  obtain ⟨t, ht, ht'⟩ := hne.nonempty_of_mem (inter_mem g.W_mem
    ((repOf T.hom).preimage_mem _ (inter_mem hX.2 X.base_mem)))
  obtain ⟨h1, ⟨x, hx⟩, h2⟩ := ht'
  let z : P.E := ⟨(⟨t, h1, h2⟩, x), Subtype.ext hx.symm⟩
  let a : F := (g.toFun ⟨z, ht⟩).2
  let i₀ : (Over.map T.hom).obj (Over.mk (𝟙 T.left)) ≅ T :=
    Over.isoMk (Iso.refl _) (by simp)
  exact ⟨i₀.inv ≫ homEquivPb T.hom X _ (constSec F a ≫ toOver.map i.hom)⟩

/-- Page 247: two universal coverings of `𝒮` are isomorphic. -/
@[montpellier "140-4, 247"]
theorem IsUniversal.nonempty_hom (hX : IsUniversal X) (hE : IsUniversal E) : Nonempty (X ⟶ E) :=
  (hE.exists_lift (T := toOver.obj X) hX.1).map fun f => toOver.preimage f

/-- Every morphism between universal coverings is an isomorphism. -/
lemma IsUniversal.isIso (hX : IsUniversal X) (hE : IsUniversal E) (f : X ⟶ E) : IsIso f := by
  obtain ⟨g⟩ := hE.nonempty_hom hX
  have h1 := isIso_end hX.1 (f ≫ g)
  have h2 := isIso_end hE.1 (g ≫ f)
  have h3 : Mono f := mono_of_mono f g
  have h4 : IsSplitEpi f := ⟨⟨inv (g ≫ f) ≫ g, by rw [Category.assoc, IsIso.inv_hom_id]⟩⟩
  exact isIso_of_mono_of_isSplitEpi f

variable (𝒮) in
/-- The groupoid `Revuniv(𝒮)` of the universal coverings of `𝒮`, page 247. -/
@[montpellier "140-4, 247"]
abbrev RevUniv : Type (u + 1) :=
  ObjectProperty.FullSubcategory (IsUniversal : ObjectProperty (Cov 𝒮))

instance : Groupoid (RevUniv 𝒮) :=
  Groupoid.ofIsIso fun {X Y} f => by
    have := X.property.isIso Y.property f.hom
    exact ⟨ObjectProperty.homMk (inv f.hom), by ext1; simp, by ext1; simp⟩

/-! ## The equivalence (51) -/

section Action

universe v w

variable {𝒞 : Type w} [Category.{v} 𝒞]

/-- A functor to the category of sets, with an action of a group `G`, as a functor to the category
of the sets with an action of `G`. -/
def actBy {F : 𝒞 ⥤ Type u} {G : Type*} [Group G] (κ : G →* Aut F) : 𝒞 ⥤ Action (Type u) G where
  obj E :=
    { V := F.obj E
      ρ :=
        { toFun := fun g => .of ((κ g).asIso.hom.app E)
          map_one' := by
            rw [map_one]
            rfl
          map_mul' := fun g h => by
            rw [map_mul]
            rfl } }
  map f := ⟨F.map f, fun g => ((κ g).asIso.hom.naturality f).symm⟩

end Action

/-- The bijection of `Hom(X, E)` with `Hom_𝒮(T, E)` defined by a morphism `j` from `T` to the
universal covering `X`. -/
def homFibre (hX : IsUniversal X) {T : Over 𝒮} (hT : OneConnected T.left)
    (j : T ⟶ toOver.obj X) (E : Cov 𝒮) : (X ⟶ E) ≃ (fibre T).obj E :=
  (Functor.FullyFaithful.homEquiv (.ofFullyFaithful toOver)).trans
    ((fibrePrecomp hX.1 hT.zeroConnected j).app E).toEquiv

/-- The isomorphism of `Aut(X)` with `π₁(𝒮, T)` defined by a morphism `j` from `T` to the universal
covering `X`. -/
def autEquivPiOne (hX : IsUniversal X) {T : Over 𝒮} (hT : OneConnected T.left)
    (j : T ⟶ toOver.obj X) : Aut X ≃* piOne T :=
  (piOneEquiv X).trans (changeBase (fibrePrecomp hX.1 hT.zeroConnected j))

lemma autEquivPiOne_app (hX : IsUniversal X) {T : Over 𝒮} (hT : OneConnected T.left)
    (j : T ⟶ toOver.obj X) (g : Aut X) (f : X ⟶ E) :
    (autEquivPiOne hX hT j g).asIso.hom.app E (homFibre hX hT j E f) =
      homFibre hX hT j E (g.asIso.inv ≫ f) := by
  let α := fibrePrecomp hX.1 hT.zeroConnected j
  change α.hom.app E ((precomp _ (toOver.mapAut X g)).asIso.hom.app E
    (α.inv.app E (α.hom.app E (toOver.map f)))) = α.hom.app E (toOver.map (g.asIso.inv ≫ f))
  have h1 : α.inv.app E (α.hom.app E (toOver.map f)) = toOver.map f :=
    ConcreteCategory.congr_hom (α.hom_inv_id_app E) (toOver.map f)
  rw [h1, precomp_app, toOver.map_comp]
  rfl

/-- The equivalence (51) for a group `G` isomorphic to `Aut(X)`. -/
lemma actBy_isEquivalence (hX : IsUniversal X) {T : Over 𝒮} (hT : OneConnected T.left)
    (j : T ⟶ toOver.obj X) {G : Type*} [Group G] (e : Aut X ≃* G) (κ : G →* piOne T)
    (hκ : ∀ g, κ (e g) = autEquivPiOne hX hT j g) : (actBy κ).IsEquivalence := by
  let b := homFibre hX hT j
  have hb : ∀ {E E' : Cov 𝒮} (f : X ⟶ E) (h : E ⟶ E'), b E' (f ≫ h) = (fibre T).map h (b E f) :=
    fun f h => by
      change j ≫ toOver.map (f ≫ h) = (j ≫ toOver.map f) ≫ toOver.map h
      rw [toOver.map_comp, Category.assoc]
  have hg : ∀ {E : Cov 𝒮} (g : Aut X) (f : X ⟶ E),
      (((actBy κ).obj E).ρ (e g)).asHom (b E f) = b E (g.asIso.inv ≫ f) := fun {E} g f => by
    change (κ (e g)).asIso.hom.app E (b E f) = _
    rw [hκ]
    exact autEquivPiOne_app hX hT j g f
  have h1 : (actBy κ).Faithful := ⟨fun {E E'} α β h => hom_faithful hX fun f => by
    refine (b E').injective ?_
    rw [hb, hb]
    exact ConcreteCategory.congr_hom (congrArg Action.Hom.hom h) (b E f)⟩
  have h2 : (actBy κ).Full := ⟨fun {E E'} φ => by
    let ψ : (X ⟶ E) → (fibre T).obj E' := fun f => φ.hom (b E f)
    obtain ⟨α, hα⟩ := hom_full hX (fun f => (b E').symm (ψ f)) fun g f => by
      refine (b E').injective (((b E').apply_symm_apply _).trans ?_)
      have h3 := congrArg (fun z : (fibre T).obj E => φ.hom z) (hg g⁻¹ f)
      have h4 := hg g⁻¹ ((b E').symm (ψ f))
      have h5 := ConcreteCategory.congr_hom (φ.comm (e g⁻¹)) (b E f)
      have h6 := congrArg (fun z : (fibre T).obj E' => (((actBy κ).obj E').ρ (e g⁻¹)).asHom z)
        ((b E').apply_symm_apply (ψ f))
      exact h3.symm.trans (h5.trans (h6.symm.trans h4))
    refine ⟨α, Action.Hom.ext ?_⟩
    ext x
    obtain ⟨f, rfl⟩ := (b E).surjective x
    refine (hb f α).symm.trans ?_
    rw [hα]
    exact (b E').apply_symm_apply _⟩
  have h3 : (actBy κ).EssSurj := ⟨fun A => by
    let _ : MulAction (Aut X) A.V :=
      { smul := fun g a => (A.ρ (e g)).asHom a
        one_smul := fun a => by
          change (A.ρ (e 1)).asHom a = a
          rw [map_one, map_one]
          rfl
        mul_smul := fun g h a => by
          change (A.ρ (e (g * h))).asHom a = (A.ρ (e g)).asHom ((A.ρ (e h)).asHom a)
          rw [map_mul, map_mul]
          rfl }
    obtain ⟨E, m, hm⟩ := exists_cov hX A.V
    let i : A ≅ (actBy κ).obj E := Action.mkIso (m.trans (b E)).toIso fun g => by
      obtain ⟨g, rfl⟩ := e.surjective g
      ext a
      change b E (m (g • a)) = (((actBy κ).obj E).ρ (e g)).asHom (b E (m a))
      rw [hg, hm]
    exact ⟨E, ⟨i.symm⟩⟩⟩
  exact {}

/-- Pages 243 and 244, (51): if `𝒮` has a universal covering `X`, then for every `1`-connected germ
`T` over `𝒮`, the category of the coverings of `𝒮` is equivalent by the fibre functor to that of the
sets with an action of `π₁(𝒮, T)`. The page takes for hypotheses that the category is multigaloisian
and that `𝒮` is `0`-connected. -/
@[montpellier "140-4, 243", montpellier "140-4, 244"]
theorem fibre_isEquivalence (hX : IsUniversal X) {T : Over 𝒮} (hT : OneConnected T.left) :
    (actBy (MonoidHom.id (piOne T))).IsEquivalence := by
  obtain ⟨j⟩ := hX.exists_lift hT
  exact actBy_isEquivalence hX hT j (autEquivPiOne hX hT j) _ fun _ => rfl

/-- If `𝒮` has a universal covering `X`, the category of the coverings of `𝒮` is multigaloisian, in
the sense of page 5 of folder 140-2. It is the category of the sets with an action of one group,
`Aut(X)`: page 247 says galoisian. -/
theorem isMultigaloisian (hX : IsUniversal X) :
    Folder140_2Multigalois.IsMultigaloisian.{u} (Cov 𝒮) := by
  let F := actBy (autEquivPiOne hX (T := toOver.obj X) hX.1 (𝟙 _)).toMonoidHom
  have h1 : F.IsEquivalence := actBy_isEquivalence hX (T := toOver.obj X) hX.1 (𝟙 _)
    (MulEquiv.refl (Aut X)) _ fun _ => rfl
  let F' : Cov 𝒮 ⥤ ∀ _ : PUnit.{u + 1}, Action (Type u) (Aut X) := Functor.pi' fun _ => F
  have h2 : F'.IsEquivalence :=
    { faithful := ⟨fun h => F.map_injective (congrFun h PUnit.unit)⟩
      full := ⟨fun f => ⟨F.preimage (f PUnit.unit), funext fun _ => F.map_preimage _⟩⟩
      essSurj := ⟨fun A => ⟨F.objPreimage (A PUnit.unit), ⟨{
        hom := fun _ => (F.objObjPreimageIso (A PUnit.unit)).hom
        inv := fun _ => (F.objObjPreimageIso (A PUnit.unit)).inv
        hom_inv_id := funext fun _ => (F.objObjPreimageIso (A PUnit.unit)).hom_inv_id
        inv_hom_id := funext fun _ => (F.objObjPreimageIso (A PUnit.unit)).inv_hom_id }⟩⟩⟩ }
  exact (Folder140_2Multigalois.prop_1_1 _).2
    ⟨PUnit.{u + 1}, fun _ => Aut X, fun _ => inferInstance, ⟨F'.asEquivalence⟩⟩

end Cov

end Grothendieck.Folder140_4Germs
