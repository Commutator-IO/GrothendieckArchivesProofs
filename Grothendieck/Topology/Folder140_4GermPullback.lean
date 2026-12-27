/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.Topology.Folder140_4GermPiOne
public import TauCeti.Topology.Covering.Pullback
import Grothendieck.Attr

/-!
# Folder 140-4, pages 242 and 243: the inverse image of the coverings of a germ of spaces

Pages 242 and 243 say that the coverings of germs of spaces form a fibred category over that of
germs. For a morphism `𝒯 → 𝒮` with `𝒯` `1`-connected, the composite (49) of the inverse image
`Rev(𝒮) → Rev(𝒯)` with the equivalence of `Rev(𝒯)` and the category of sets is the fibre functor
which defines `π₁(𝒮, 𝒯)` in (50).

## Main results

* `pb f A`: the inverse image of the covering `A` of `𝒮` by `f : 𝒯 ⟶ 𝒮`; `existsUnique_pb`: it is
  the fibre product, as a germ over `𝒯`; `pullback f`: the functor;
* `fibrePage`: the functor (49); `fibreIso`: it is isomorphic to the functor `E ↦ Hom_𝒮(𝒯, E)`,
  `fibre` in `Folder140_4GermPiOne`; `piOneIso`: the two definitions of `π₁(𝒮, 𝒯)` agree;
* `pullback_isEquivalence`: the inverse image by an isomorphism is an equivalence;
  `piOneOfIso`: the group `π₁(𝒮, T)` does not change by an isomorphism `𝒮 ≅ 𝒮′`.

The pages were located through the transcription of KokunoYumeto/grothendieck-longue-marche
(edition 18, AI-produced, checked by no person) and read on the Montpellier facsimile; page numbers
are ours (the archivists').

## References

* A. Grothendieck, folder 140-4 (*La Longue Marche à travers la théorie de Galois*), pp. 242, 243,
  facsimile; `docs/review/folder-140-inventory.md`
-/

@[expose] public noncomputable section

namespace Grothendieck.Folder140_4Germs

open CategoryTheory Topology Filter Set Opposite

universe u

namespace Cov

open SpaceGerm

variable {𝒮 𝒯 : SpaceGerm.{u}}

/-! ## The inverse image of a covering -/

/-- A map in the class `f`. -/
def repOf (f : 𝒯 ⟶ 𝒮) : Rep 𝒯 𝒮 := (exists_rep f).choose

lemma repOf_hom (f : 𝒯 ⟶ 𝒮) : (repOf f).hom = f := (exists_rep f).choose_spec

variable (f : 𝒯 ⟶ 𝒮)

/-- The subset of `T` over which the inverse image is defined. -/
def pbBase (A : Cov 𝒮) : Set 𝒯 :=
  {t | ∃ h : t ∈ (repOf f).dom, (repOf f).toFun ⟨t, h⟩ ∈ A.base}

/-- The map from this subset to the base of the covering. -/
def pbMap (A : Cov 𝒮) (t : pbBase f A) : A.base :=
  ⟨(repOf f).toFun ⟨t, t.property.choose⟩, t.property.choose_spec⟩

lemma continuous_pbMap (A : Cov 𝒮) : Continuous (pbMap f A) :=
  Continuous.subtype_mk ((repOf f).continuous_toFun.comp
    (Continuous.subtype_mk continuous_subtypeVal _)) _

/-- The inverse image of a covering of `𝒮` by a morphism of germs `f : 𝒯 ⟶ 𝒮`. -/
@[montpellier "140-4, 242"]
def pb (A : Cov 𝒮) : Cov 𝒯 where
  base := pbBase f A
  base_mem := (repOf f).preimage_mem _ A.base_mem
  E := Function.Pullback (pbMap f A) A.p
  p := Function.Pullback.fst
  covering := A.covering.pullback_fst (continuous_pbMap f A)

/-- The projection from the inverse image to the covering. -/
def pbSnd (A : Cov 𝒮) : Rep (pb f A).germ A.germ :=
  Rep.ofMap (𝒮 := (pb f A).germ) (𝒯 := A.germ) (fun x => x.val.2)
    (continuous_snd.comp continuous_subtypeVal) <| tendsto_comap_iff.2 fun V hV =>
      ⟨_, (repOf f).preimage_mem V hV, fun x ⟨_, hx⟩ => by
        have h : A.proj x.val.2 = (repOf f).toFun ⟨_, x.val.1.property.choose⟩ :=
          congrArg Subtype.val x.property.symm
        change A.proj x.val.2 ∈ V
        rw [h]
        exact hx⟩

/-- The projection, as a morphism over `𝒮`. -/
def counit (A : Cov 𝒮) : (Over.map f).obj (toOver.obj (pb f A)) ⟶ toOver.obj A :=
  Over.homMk (pbSnd f A).hom <| by
    change (pbSnd f A).hom ≫ A.projHom = (pb f A).projHom ≫ f
    refine Eq.trans ?_ (congrArg (fun g => (pb f A).projHom ≫ g) (repOf_hom f))
    exact Rep.hom_eq_iff.2 ⟨univ, univ_mem, fun x _ =>
      ⟨⟨mem_univ _, mem_univ _⟩, ⟨mem_univ _, x.val.1.property.choose⟩,
        congrArg Subtype.val x.property.symm⟩⟩

/-- The inverse image is the fibre product in the category of germs: a morphism over `𝒮` from a
germ `T′` over `𝒯` to the covering `A` comes from one morphism over `𝒯` from `T′` to the inverse
image. -/
@[montpellier "140-4, 242"]
theorem existsUnique_pb (A : Cov 𝒮) (T' : Over 𝒯) (h : (Over.map f).obj T' ⟶ toOver.obj A) :
    ∃! k : T' ⟶ toOver.obj (pb f A), (Over.map f).map k ≫ counit f A = h := by
  obtain ⟨a, ha⟩ := exists_rep T'.hom
  obtain ⟨b, hb⟩ : ∃ b : Rep T'.left A.germ, b.hom = h.left := exists_rep _
  have h1 : b.hom ≫ A.projHom = a.hom ≫ (repOf f).hom := by
    rw [hb, ha, repOf_hom]
    exact Over.w h
  obtain ⟨W, hW, h2⟩ := Rep.hom_eq_iff.1 h1
  have h3 : ∀ x ∈ W, ∃ (p : x ∈ b.dom) (q : x ∈ a.dom) (r : a.toFun ⟨x, q⟩ ∈ (repOf f).dom),
      A.proj (b.toFun ⟨x, p⟩) = (repOf f).toFun ⟨a.toFun ⟨x, q⟩, r⟩ := fun x hx => by
    obtain ⟨⟨p, _⟩, ⟨q, r⟩, e⟩ := h2 x hx
    exact ⟨p, q, r, e⟩
  have h4 : ∀ x : W, a.toFun ⟨x, (h3 x x.property).choose_spec.choose⟩ ∈ pbBase f A := fun x => by
    refine ⟨(h3 x x.property).choose_spec.choose_spec.choose, ?_⟩
    rw [← (h3 x x.property).choose_spec.choose_spec.choose_spec]
    exact (A.p _).property
  let c : Rep T'.left (pb f A).germ :=
    { dom := W
      toFun := fun x => ⟨(⟨a.toFun ⟨x, (h3 x x.property).choose_spec.choose⟩, h4 x⟩,
        b.toFun ⟨x, (h3 x x.property).choose⟩),
        Subtype.ext (h3 x x.property).choose_spec.choose_spec.choose_spec.symm⟩
      continuous_toFun := Continuous.subtype_mk
        ((Continuous.subtype_mk (a.continuous_toFun.comp
          (Continuous.subtype_mk continuous_subtypeVal _)) _).prodMk
            (b.continuous_toFun.comp (Continuous.subtype_mk continuous_subtypeVal _))) _
      preimage_mem := fun V ⟨U, hU, hV⟩ => mem_of_superset (inter_mem hW (a.preimage_mem U hU))
        fun x ⟨hx, _, hx'⟩ => ⟨hx, hV hx'⟩ }
  have hc : c.hom ≫ (pb f A).projHom = T'.hom := by
    rw [← ha]
    exact Rep.hom_eq_iff.2 ⟨W, hW, fun x hx =>
      ⟨⟨hx, mem_univ _⟩, (h3 x hx).choose_spec.choose, rfl⟩⟩
  have hc' : c.hom ≫ (pbSnd f A).hom = h.left := by
    rw [← hb]
    exact Rep.hom_eq_iff.2 ⟨W, hW, fun x hx => ⟨⟨hx, mem_univ _⟩, (h3 x hx).choose, rfl⟩⟩
  refine ⟨Over.homMk c.hom hc, Over.OverMorphism.ext hc', fun k hk => ?_⟩
  obtain ⟨d, hd⟩ : ∃ d : Rep T'.left (pb f A).germ, d.hom = k.left := exists_rep _
  have h5 : d.hom ≫ (pb f A).projHom = c.hom ≫ (pb f A).projHom := by
    rw [hd, hc]
    exact Over.w k
  have h6 : d.hom ≫ (pbSnd f A).hom = c.hom ≫ (pbSnd f A).hom := by
    rw [hd, hc']
    exact congrArg CommaMorphism.left hk
  obtain ⟨W₁, hW₁, e₁⟩ := Rep.hom_eq_iff.1 h5
  obtain ⟨W₂, hW₂, e₂⟩ := Rep.hom_eq_iff.1 h6
  refine Over.OverMorphism.ext (hd.symm.trans ?_)
  refine Rep.hom_eq_iff.2 ⟨_, inter_mem hW₁ hW₂, fun x hx => ?_⟩
  obtain ⟨⟨p, _⟩, ⟨q, _⟩, e₁⟩ := e₁ x hx.1
  obtain ⟨_, _, e₂⟩ := e₂ x hx.2
  exact ⟨p, q, Subtype.ext (Prod.ext (Subtype.ext e₁) e₂)⟩

/-- The bijection between the morphisms over `𝒯` and over `𝒮`. -/
def homEquivPb (A : Cov 𝒮) (T' : Over 𝒯) :
    (T' ⟶ toOver.obj (pb f A)) ≃ ((Over.map f).obj T' ⟶ toOver.obj A) :=
  Equiv.ofBijective (fun k => (Over.map f).map k ≫ counit f A) <|
    (Function.bijective_iff_existsUnique _).2 (existsUnique_pb f A T')

lemma homEquivPb_apply (A : Cov 𝒮) (T' : Over 𝒯) (k : T' ⟶ toOver.obj (pb f A)) :
    homEquivPb f A T' k = (Over.map f).map k ≫ counit f A := rfl

lemma pb_ext {A : Cov 𝒮} {T' : Over 𝒯} {k k' : T' ⟶ toOver.obj (pb f A)}
    (h : (Over.map f).map k ≫ counit f A = (Over.map f).map k' ≫ counit f A) : k = k' :=
  (homEquivPb f A T').injective h

/-- The morphism of inverse images defined by a morphism of coverings. -/
def pbHom {A B : Cov 𝒮} (g : A ⟶ B) : pb f A ⟶ pb f B :=
  toOver.preimage ((homEquivPb f B _).symm (counit f A ≫ toOver.map g))

lemma pbHom_counit {A B : Cov 𝒮} (g : A ⟶ B) :
    (Over.map f).map (toOver.map (pbHom f g)) ≫ counit f B = counit f A ≫ toOver.map g := by
  rw [pbHom, toOver.map_preimage]
  exact (homEquivPb f B _).apply_symm_apply _

/-- The inverse image of the coverings of germs, pages 242 and 243, as a functor. -/
@[montpellier "140-4, 242", montpellier "140-4, 243"]
def pullback : Cov 𝒮 ⥤ Cov 𝒯 where
  obj := pb f
  map := pbHom f
  map_id A := toOver.map_injective <| pb_ext f <| by
    rw [pbHom_counit, toOver.map_id, toOver.map_id, CategoryTheory.Functor.map_id, Category.id_comp,
      Category.comp_id]
  map_comp g h := toOver.map_injective <| pb_ext f <| by
    rw [pbHom_counit, toOver.map_comp, toOver.map_comp, Functor.map_comp, Category.assoc,
      pbHom_counit, reassoc_of% pbHom_counit f g]

lemma homEquivPb_naturality {A B : Cov 𝒮} (g : A ⟶ B) {T : Over 𝒯}
    (k : T ⟶ toOver.obj (pb f A)) : homEquivPb f B T (k ≫ toOver.map (pbHom f g)) =
      homEquivPb f A T k ≫ toOver.map g := by
  rw [homEquivPb_apply, homEquivPb_apply, Functor.map_comp, Category.assoc, pbHom_counit,
    Category.assoc]

/-! ## The fibre functor -/

/-- For a germ `T` over `𝒯`, the sections over `T` of the coverings of `𝒮` are those of their
inverse images on `𝒯`. -/
def fibreMapIso (T : Over 𝒯) : fibre ((Over.map f).obj T) ≅ pullback f ⋙ fibre T :=
  (NatIso.ofComponents (fun A => (homEquivPb f A T).toIso) fun {A B} g => by
    ext k
    exact homEquivPb_naturality f g k).symm

variable (𝒯) in
/-- The constant covering whose value has one element is isomorphic to the germ itself. -/
def unitIso : toOver.obj ((const 𝒯).obj PUnit.{u + 1}) ≅ Over.mk (𝟙 𝒯) :=
  Over.isoMk
    { hom := ((const 𝒯).obj PUnit.{u + 1}).projHom
      inv := (Rep.ofMap (𝒮 := 𝒯) (𝒯 := ((const 𝒯).obj PUnit.{u + 1}).germ)
        (fun t => (t, toDisc PUnit.unit)) (Continuous.prodMk (Y := Disc PUnit.{u + 1})
          continuous_id continuous_const) (tendsto_comap_iff.2 tendsto_id)).hom
      hom_inv_id := Rep.hom_eq_iff.2 ⟨univ, univ_mem, fun _ _ =>
        ⟨⟨mem_univ _, mem_univ _⟩, mem_univ _, rfl⟩⟩
      inv_hom_id := Rep.hom_eq_iff.2 ⟨univ, univ_mem, fun _ _ =>
        ⟨⟨mem_univ _, mem_univ _⟩, mem_univ _, rfl⟩⟩ }
    (Category.comp_id _)

/-- The sections of a covering of `𝒯` are its morphisms from the constant covering whose value has
one element. -/
def sectionsIso : fibre (Over.mk (𝟙 𝒯)) ≅ coyoneda.obj (op ((const 𝒯).obj PUnit.{u + 1})) :=
  Functor.isoWhiskerLeft toOver (coyoneda.mapIso (unitIso 𝒯).op) ≪≫
    (NatIso.ofComponents (fun _ => Functor.FullyFaithful.homEquiv (.ofFullyFaithful toOver)
      |>.toIso) fun g => by
        ext k
        exact toOver.map_comp k g).symm

/-- The functor (49), page 243: the inverse image of a covering of `𝒮` on the `1`-connected germ
`T`, seen as a set by the equivalence (48). -/
@[montpellier "140-4, 243"]
def fibrePage (T : Over 𝒮) (h : OneConnected T.left) : Cov 𝒮 ⥤ Type u :=
  have : (const T.left).IsEquivalence := h
  pullback T.hom ⋙ (const T.left).inv

/-- For a `1`-connected germ `𝒯`, the set of the sections of a covering of `𝒯` is the set which
corresponds to it by the equivalence (48). -/
def invIso (h : (const 𝒯).IsEquivalence) :
    coyoneda.obj (op ((const 𝒯).obj PUnit.{u + 1})) ≅ (const 𝒯).inv :=
  (NatIso.ofComponents (fun B => ((const 𝒯).asEquivalence.toAdjunction.homEquiv PUnit.{u + 1}
    B).toIso) (fun g => by
      ext k
      exact (const 𝒯).asEquivalence.toAdjunction.homEquiv_naturality_right k g) :
    coyoneda.obj (op ((const 𝒯).obj PUnit.{u + 1})) ≅
      (const 𝒯).inv ⋙ coyoneda.obj (op PUnit.{u + 1})) ≪≫
    Functor.isoWhiskerLeft (const 𝒯).inv Coyoneda.punitIso ≪≫ Functor.rightUnitor _

/-- Page 243: for a `1`-connected germ `T` over `𝒮`, the fibre functor (49) is isomorphic to
`E ↦ Hom_𝒮(T, E)`. -/
@[montpellier "140-4, 243"]
def fibreIso (T : Over 𝒮) (h : OneConnected T.left) : fibre T ≅ fibrePage T h :=
  Functor.isoWhiskerLeft toOver (coyoneda.mapIso (Over.isoMk (Iso.refl _)
    (by simp) : (Over.map T.hom).obj (Over.mk (𝟙 T.left)) ≅ T).op) ≪≫
  fibreMapIso T.hom (Over.mk (𝟙 T.left)) ≪≫
  Functor.isoWhiskerLeft (pullback T.hom) (sectionsIso ≪≫ invIso h)

/-- The group (50), page 243, defined by the functor (49), is `piOne T`. -/
@[montpellier "140-4, 243"]
def piOneIso (T : Over 𝒮) (h : OneConnected T.left) : piOne T ≃* Aut (fibrePage T h) :=
  changeBase (fibreIso T h)

/-! ## The inverse image by an isomorphism -/

section Iso

variable [IsIso f]

lemma isIso_counit (A : Cov 𝒮) : IsIso (counit f A) := by
  let j : (Over.map f).obj ((Over.map (inv f)).obj (toOver.obj A)) ≅ toOver.obj A :=
    Over.isoMk (Iso.refl _) (by simp)
  obtain ⟨k, hk, -⟩ := existsUnique_pb f A _ j.hom
  have h1 : (j.inv ≫ (Over.map f).map k) ≫ counit f A = 𝟙 _ := by
    rw [Category.assoc, hk, j.inv_hom_id]
  refine ⟨j.inv ≫ (Over.map f).map k, ?_, h1⟩
  obtain ⟨m, hm⟩ := (Over.map f).map_surjective (counit f A ≫ j.inv ≫ (Over.map f).map k)
  have h2 : m = 𝟙 _ := pb_ext f <| by
    rw [hm, Category.assoc, h1, Category.comp_id, CategoryTheory.Functor.map_id, Category.id_comp]
  rw [← hm, h2, CategoryTheory.Functor.map_id]

/-- The inverse image by an isomorphism of germs is an equivalence of categories. -/
theorem pullback_isEquivalence : (pullback f).IsEquivalence := by
  have hε := isIso_counit f
  have h1 : (pullback f).Faithful := ⟨fun {A B} g g' h => by
    have h2 : counit f A ≫ toOver.map g = counit f A ≫ toOver.map g' := by
      rw [← pbHom_counit, ← pbHom_counit]
      exact congrArg (fun k => (Over.map f).map (toOver.map k) ≫ counit f B) h
    exact toOver.map_injective ((cancel_epi _).1 h2)⟩
  have h2 : (pullback f).Full := ⟨fun {A B} k => by
    refine ⟨toOver.preimage (inv (counit f A) ≫ (Over.map f).map (toOver.map k) ≫ counit f B), ?_⟩
    refine toOver.map_injective (pb_ext f ((pbHom_counit f _).trans ?_))
    rw [toOver.map_preimage, IsIso.hom_inv_id_assoc]
    rfl⟩
  have h3 : (pullback f).EssSurj := ⟨fun B => by
    have h4 := isIso_counit (inv f) B
    have h5 := hε (pb (inv f) B)
    let j : toOver.obj (pb (inv f) B) ≅
        (Over.map f).obj ((Over.map (inv f)).obj (toOver.obj (pb (inv f) B))) :=
      Over.isoMk (Iso.refl _) (by simp)
    let i : (Over.map f).obj (toOver.obj (pb f (pb (inv f) B))) ≅
        (Over.map f).obj (toOver.obj B) :=
      asIso (counit f _) ≪≫ j ≪≫ (Over.map f).mapIso (asIso (counit (inv f) B))
    exact ⟨pb (inv f) B, ⟨toOver.preimageIso ((Over.map f).preimageIso i)⟩⟩⟩
  exact {}

/-- For an isomorphism of germs `f : 𝒯 ≅ 𝒮` and a germ `T` over `𝒯`, the groups `π₁(𝒮, T)` and
`π₁(𝒯, T)` are isomorphic. -/
def piOneOfIso (T : Over 𝒯) : piOne ((Over.map f).obj T) ≃* piOne T :=
  have := pullback_isEquivalence f
  (changeBase (fibreMapIso f T)).trans
    ((Functor.FullyFaithful.ofFullyFaithful
      ((Functor.whiskeringLeft _ _ (Type u)).obj (pullback f))).autMulEquivOfFullyFaithful
        (fibre T)).symm

end Iso

end Cov

end Grothendieck.Folder140_4Germs
