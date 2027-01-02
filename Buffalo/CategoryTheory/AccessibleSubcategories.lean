/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.FunctorCategoryAccessible
import Grothendieck.Attr

/-!
# Buffalo, topos theory: accessible full subcategories, products of accessible categories

Tools for the accessibility of 2-limits of categories (entry 4gynb9uTEE4-4931 of
`docs/buffalo-topos/index.tex`; the theorem is in `Buffalo.CategoryTheory.SectionsAccessible`).

* `IsOperational κ K`: the class `K` of presheaves on a small category is stable under `κ`-filtered
  colimits and under the subobjects stable under a small family of operations of arity `< κ`. Then
  `K` is an accessible category (`IsOperational.isAccessibleCategory`). This notion is stable under
  small intersections and under inverse images by restriction.
* `pi_isAccessibleCategory`: a small product of accessible categories is accessible.
* `factorsThrough_isAccessibleCategory`: in an accessible category, the objects `x` such that
  every arrow `p ⟶ x` factors through one of a given set of arrows `p ⟶ q`, for a small family of
  presentable objects `p` and `q` presentable, form an accessible category.

These statements are not entries of the index, and are not tagged.

## References

* the Buffalo lectures on topos theory (1973), video `4gynb9uTEE4`, 1:22:11
* [Adámek, J. and Rosický, J., *Locally presentable and accessible
  categories*][Adamek_Rosicky_1994], 2.45 and 4.17 (the proof given here goes through closure
  under operations instead of pure subobjects)
-/

@[expose] public section

universe w v u u₁

open CategoryTheory Limits Opposite Functor Cardinal

namespace Buffalo.Topos.Envelope

noncomputable section

namespace FunctorAccessible

/-! ## Classes of presheaves defined by operations -/

section Operational

variable {D : Type w} [SmallCategory D] {D' : Type w} [SmallCategory D']

/-- The class `K` of presheaves is stable under `κ`-filtered colimits, and under the subobjects
which are stable under a small family of (partial) operations of arity `< κ`. -/
def IsOperational (κ : Cardinal.{w}) (K : ObjectProperty (Dᵒᵖ ⥤ Type w)) : Prop :=
  (∀ (J : Type w) [SmallCategory J] [Fact κ.IsRegular] [IsCardinalFiltered J κ],
    K.IsClosedUnderColimitsOfShape J) ∧
  ∃ (Ω : Type w) (Ar : Ω → Type w) (out : ∀ (G : Dᵒᵖ ⥤ Type w), K G → ∀ ω, (Ar ω → Elt G) →
    Set (Elt G)), (∀ ω, #(Ar ω) < κ) ∧ (∀ G hG ω m, (out G hG ω m).Subsingleton) ∧
    ∀ G hG (H : Subfunctor G), (∀ ω m, (∀ a, (m a).2 ∈ H.obj (m a).1) →
      ∀ y ∈ out G hG ω m, y.2 ∈ H.obj y.1) → K H.toFunctor

theorem IsOperational.isAccessibleCategory {κ : Cardinal.{w}} [Fact κ.IsRegular]
    {K : ObjectProperty (Dᵒᵖ ⥤ Type w)} (h : IsOperational κ K) :
    IsAccessibleCategory.{w} K.FullSubcategory := by
  obtain ⟨hJ, Ω, Ar, out, hAr, hout, hK⟩ := h
  exact isAccessibleCategory_of_operations K (fun J _ _ => hJ J) hAr out hout hK

theorem IsOperational.iInf {κ : Cardinal.{w}} {ι : Type w}
    {K : ι → ObjectProperty (Dᵒᵖ ⥤ Type w)} (h : ∀ i, IsOperational κ (K i)) :
    IsOperational κ (⨅ i, K i) := by
  refine ⟨fun J _ _ _ => ?_, ?_⟩
  · have (i : ι) := (h i).1 J
    infer_instance
  · choose Ω Ar out hAr hout hK using fun i => (h i).2
    have key {G} (hG : (⨅ i, K i) G) (i : ι) : K i G := by
      rw [iInf_apply, iInf_Prop_eq] at hG
      exact hG i
    refine ⟨Σ i, Ω i, fun ω => Ar ω.1 ω.2, fun G hG ω m => out ω.1 G (key hG ω.1) ω.2 m,
      fun ω => hAr _ _, fun G hG ω m => hout _ _ _ _ _, fun G hG H hH => ?_⟩
    rw [iInf_apply, iInf_Prop_eq]
    exact fun i => hK i G (key hG i) H (fun ω m => hH ⟨i, ω⟩ m)

theorem IsOperational.inf {κ : Cardinal.{w}} {K K' : ObjectProperty (Dᵒᵖ ⥤ Type w)}
    (h : IsOperational κ K) (h' : IsOperational κ K') : IsOperational κ (K ⊓ K') := by
  have := IsOperational.iInf (K := fun b : ULift.{w} Bool => cond b.down K K')
    (κ := κ) (by rintro ⟨_ | _⟩ <;> assumption)
  convert this
  ext G
  rw [iInf_apply, iInf_Prop_eq]
  exact ⟨fun h => by rintro ⟨_ | _⟩; exacts [h.2, h.1], fun h => ⟨h ⟨true⟩, h ⟨false⟩⟩⟩

theorem IsOperational.inverseImage {κ : Cardinal.{w}} {K : ObjectProperty (D'ᵒᵖ ⥤ Type w)}
    (h : IsOperational κ K) (f : D' ⥤ D) :
    IsOperational κ (K.inverseImage ((whiskeringLeft _ _ (Type w)).obj f.op)) := by
  refine ⟨fun J _ _ _ => ?_, ?_⟩
  · have := h.1 J
    infer_instance
  · obtain ⟨-, Ω, Ar, out, hAr, hout, hK⟩ := h
    refine ⟨Σ ω, (Ar ω → D'ᵒᵖ), fun ω => Ar ω.1, fun G hG ω m =>
      {z | ∃ x : ∀ a, (f.op ⋙ G).obj (ω.2 a), (∀ a, m a = ⟨f.op.obj (ω.2 a), x a⟩) ∧
        ∃ y ∈ out (f.op ⋙ G) hG ω.1 (fun a => ⟨ω.2 a, x a⟩), z = ⟨f.op.obj y.1, y.2⟩},
      fun ω => hAr _, ?_, fun G hG H hH => ?_⟩
    · rintro G hG ω m _ ⟨x, hx, y, hy, rfl⟩ _ ⟨x', hx', y', hy', rfl⟩
      obtain rfl : x = x' := funext (fun s =>
        eq_of_heq (Sigma.mk.inj_iff.1 ((hx s).symm.trans (hx' s))).2)
      obtain rfl := hout _ _ _ _ hy hy'
      rfl
    · let H' : Subfunctor (f.op ⋙ G) :=
        { obj := fun d => H.obj (f.op.obj d)
          map := fun g => H.map (f.op.map g) }
      exact hK (f.op ⋙ G) hG H' (fun ω m hm y hy => hH ⟨ω, fun a => (m a).1⟩
        (fun a => ⟨f.op.obj (m a).1, (m a).2⟩) hm _ ⟨fun a => (m a).2, fun _ => rfl, y, hy, rfl⟩)

/-- The presheaves whose category of elements is `κ'`-filtered are defined by operations. -/
theorem isOperational_elementsFiltered {κ κ' : Cardinal.{w}} [Fact κ'.IsRegular] (hκ : κ' ≤ κ) :
    IsOperational κ (elementsFiltered (C := D) κ') := by
  refine ⟨fun J _ _ _ => ?_, ?_⟩
  · have := IsCardinalFiltered.of_le J hκ
    infer_instance
  choose y hy using fun (G : Dᵒᵖ ⥤ Type w) (hG : elementsFiltered κ' G)
    (S : SmallCategoryCardinalLT κ') (v : SmallCategoryCardinalLT.categoryFamily κ' S ⥤ D) x hx =>
      exists_isVertex hG (SmallCategoryCardinalLT.hasCardinalLT κ' S) v x hx
  refine ⟨Σ S : SmallCategoryCardinalLT κ', SmallCategoryCardinalLT.categoryFamily κ' S ⥤ D,
    fun ω => SmallCategoryCardinalLT.categoryFamily κ' ω.1,
    fun G hG ω m => {z | ∃ (x : ∀ s, G.obj (op (ω.2.obj s)))
      (hx : IsCompatible G ω.2 x), (∀ s, m s = ⟨op (ω.2.obj s), x s⟩) ∧
        z = ⟨op (y G hG ω.1 ω.2 x hx).1, (y G hG ω.1 ω.2 x hx).2⟩}, fun ω => ?_, ?_, ?_⟩
  · refine lt_of_lt_of_le ?_ hκ
    rw [← hasCardinalLT_iff_cardinal_mk_lt]
    exact (SmallCategoryCardinalLT.hasCardinalLT κ' ω.1).of_injective
      (fun s => Arrow.mk (𝟙 s)) (fun s s' h => congrArg (fun f => f.left) h)
  · rintro G hG ω m _ ⟨x, hx, hm, rfl⟩ _ ⟨x', hx', hm', rfl⟩
    obtain rfl : x = x' := funext (fun s =>
      eq_of_heq (Sigma.mk.inj_iff.1 ((hm s).symm.trans (hm' s))).2)
    rfl
  · intro G hG H h
    refine elementsFiltered_of_exists_isVertex (fun S v x hx => ?_)
    have hx' : IsCompatible G v (fun s => (x s).val) :=
      fun s s' f => congrArg Subtype.val (hx f)
    have hm := h ⟨S, v⟩ (fun s => ⟨op (v.obj s), (x s).val⟩) (fun s => (x s).property)
      _ ⟨fun s => (x s).val, hx', fun _ => rfl, rfl⟩
    obtain ⟨φ, h₁, h₂⟩ := hy G hG S v _ hx'
    exact ⟨⟨_, ⟨_, hm⟩⟩, φ, h₁, fun s => Subtype.ext (h₂ s)⟩

/-- The presheaves `G` such that every element of `G(p ω)` comes from an element of some `G(q)` by
an arrow `v : p ω ⟶ q` in `V ω`. -/
def liftsElements {Ω : Type w} (p : Ω → D) (V : ∀ ω q, (p ω ⟶ q) → Prop) :
    ObjectProperty (Dᵒᵖ ⥤ Type w) :=
  fun G => ∀ (ω : Ω) (x : G.obj (op (p ω))), ∃ (q : D) (v : p ω ⟶ q) (y : G.obj (op q)),
    V ω q v ∧ G.map v.op y = x

theorem isOperational_liftsElements {κ : Cardinal.{w}} (h₀ : ℵ₀ ≤ κ) {Ω : Type w} (p : Ω → D)
    (V : ∀ ω q, (p ω ⟶ q) → Prop) : IsOperational κ (liftsElements p V) := by
  refine ⟨fun J _ _ _ => ⟨?_⟩, ?_⟩
  · rintro G ⟨P⟩ ω x
    have : IsFiltered J := isFiltered_of_isCardinalFiltered J κ
    have hc := isColimitOfPreserves ((evaluation _ (Type w)).obj (op (p ω))) P.isColimit
    obtain ⟨j, x, rfl⟩ := Types.jointly_surjective _ hc x
    obtain ⟨q, v, y, hv, rfl⟩ := P.prop_diag_obj j ω x
    exact ⟨q, v, (P.ι.app j).app _ y, hv, (ConcreteCategory.congr_hom
      ((P.ι.app j).naturality v.op) y).symm⟩
  · choose q v y hv hy using fun (G : Dᵒᵖ ⥤ Type w) (hG : liftsElements p V G) => hG
    refine ⟨Ω, fun _ => PUnit, fun G hG ω m => {z | ∃ x : G.obj (op (p ω)), m ⟨⟩ = ⟨_, x⟩ ∧
      z = ⟨op (q G hG ω x), y G hG ω x⟩}, fun ω => ?_, ?_, ?_⟩
    · rw [mk_punit]
      exact one_lt_aleph0.trans_le h₀
    · rintro G hG ω m _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩
      obtain rfl : x = x' := eq_of_heq (Sigma.mk.inj_iff.1 (hx.symm.trans hx')).2
      rfl
    · rintro G hG H h ω ⟨x, hx⟩
      exact ⟨_, v G hG ω x, ⟨y G hG ω x, h ω (fun _ => ⟨_, x⟩) (fun _ => hx) _ ⟨x, rfl, rfl⟩⟩,
        hv G hG ω x, Subtype.ext (hy G hG ω x)⟩

end Operational

/-! ## Accessible categories as categories of presheaves -/

section Accessible

variable (κ : Cardinal.{w}) [Fact κ.IsRegular] (A : Type u₁) [Category.{w} A]
  [IsCardinalAccessibleCategory A κ]

/-- The embedding of a `κ`-accessible category `A` in the category of presheaves on the small
category of its `κ`-presentable objects. -/
abbrev nerve : A ⥤ (SmallPresentable κ A)ᵒᵖ ⥤ Type w :=
  Presheaf.restrictedYoneda (smallPresentableι κ A)

theorem smallPresentable_isCardinalPresentable (p : SmallPresentable κ A) :
    IsCardinalPresentable ((smallPresentableι κ A).obj p) κ :=
  (smallPresentableι_generator κ A).le_isCardinalPresentable _ (ObjectProperty.ofObj_apply _ p)

instance nerve_isCardinalAccessible : (nerve κ A).IsCardinalAccessible κ :=
  restrictedYoneda_isCardinalAccessible κ _ (smallPresentable_isCardinalPresentable κ A)

instance : (smallPresentableι κ A).IsDense :=
  isDense_of_generator κ _ (smallPresentableι_generator κ A)

variable {A} in
theorem nerve_elementsFiltered (x : A) : elementsFiltered κ ((nerve κ A).obj x) :=
  restrictedYoneda_elementsFiltered κ _ (smallPresentableι_generator κ A) x

theorem exists_nerve_iso (G : (SmallPresentable κ A)ᵒᵖ ⥤ Type w) (hG : elementsFiltered κ G) :
    ∃ x, Nonempty ((nerve κ A).obj x ≅ G) := by
  have := toIndCardOfGenerator_isEquivalence κ _ (smallPresentableι_generator κ A)
  obtain ⟨x, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage
    (toIndCardOfGenerator κ _ (smallPresentableι_generator κ A)) ⟨G, hG⟩
  exact ⟨x, ⟨(elementsFiltered κ).ι.mapIso e⟩⟩

/-- A full subcategory of an accessible category which is stable under `κ`-filtered colimits and
whose image in the category of presheaves is defined by operations is accessible, as is its
inclusion. -/
theorem fullSubcategory_isAccessible_of_isOperational (Q : ObjectProperty A)
    (K : ObjectProperty ((SmallPresentable κ A)ᵒᵖ ⥤ Type w)) [K.IsClosedUnderIsomorphisms]
    (hK : IsOperational κ K) (hQ : ∀ x, Q x ↔ K ((nerve κ A).obj x)) :
    IsAccessibleCategory.{w} Q.FullSubcategory ∧ Q.ι.IsAccessible.{w} := by
  let K' := elementsFiltered κ ⊓ K
  let W : Q.FullSubcategory ⥤ K'.FullSubcategory := K'.lift (Q.ι ⋙ nerve κ A)
    (fun x => ⟨nerve_elementsFiltered κ x.obj, (hQ _).1 x.property⟩)
  have : W.IsEquivalence :=
    { essSurj := ⟨fun G => by
        obtain ⟨x, ⟨e⟩⟩ := exists_nerve_iso κ A G.obj G.property.1
        exact ⟨⟨x, (hQ x).2 (K.prop_of_iso e.symm G.property.2)⟩, ⟨ObjectProperty.isoMk _ e⟩⟩⟩ }
  have := ((isOperational_elementsFiltered le_rfl).inf hK).isAccessibleCategory
  refine ⟨W.asEquivalence.symm.isAccessibleCategory, κ, inferInstance, ⟨fun J _ _ => ?_⟩⟩
  have := hK.1 J
  obtain rfl : Q = K.inverseImage (nerve κ A) := by
    ext x
    exact hQ x
  have := (nerve κ A).preservesColimitsOfShape_of_isCardinalAccessible κ J
  have := HasCardinalFilteredColimits.hasColimitsOfShape A κ J
  infer_instance

variable {A} in
/-- The objects `x` of `A` such that every arrow `p ω ⟶ x` factors through an arrow `p ω ⟶ q`
in `V ω`. -/
def factorsThrough {Ω : Type w} (p : Ω → SmallPresentable κ A)
    (V : ∀ ω q, (p ω ⟶ q) → Prop) : ObjectProperty A :=
  fun x => ∀ (ω : Ω) (ξ : (smallPresentableι κ A).obj (p ω) ⟶ x),
    ∃ (q : SmallPresentable κ A) (v : p ω ⟶ q) (ζ : (smallPresentableι κ A).obj q ⟶ x),
      V ω q v ∧ (smallPresentableι κ A).map v ≫ ζ = ξ

instance {D : Type w} [SmallCategory D] {Ω : Type w} (p : Ω → D) (V : ∀ ω q, (p ω ⟶ q) → Prop) :
    (liftsElements p V).IsClosedUnderIsomorphisms where
  of_iso {G G'} e h ω x := by
    obtain ⟨q, v, y, hv, hy⟩ := h ω (e.inv.app _ x)
    refine ⟨q, v, e.hom.app _ y, hv, ?_⟩
    refine (ConcreteCategory.congr_hom (e.hom.naturality v.op) y).symm.trans ?_
    refine (congrArg (e.hom.app (op (p ω))) hy).trans ?_
    exact ConcreteCategory.congr_hom (e.inv_hom_id_app (op (p ω))) x

/-- In an accessible category, the objects `x` such that every arrow `p ω ⟶ x` factors through an
arrow of `V ω` form an accessible category. -/
theorem factorsThrough_isAccessibleCategory {Ω : Type w} (p : Ω → SmallPresentable κ A)
    (V : ∀ ω q, (p ω ⟶ q) → Prop) :
    IsAccessibleCategory.{w} (factorsThrough κ p V).FullSubcategory ∧
      (factorsThrough κ p V).ι.IsAccessible.{w} :=
  fullSubcategory_isAccessible_of_isOperational κ A _ (liftsElements p V)
    (isOperational_liftsElements (IsRegular.aleph0_le Fact.out) p V) (fun _ => Iff.rfl)

end Accessible

/-! ## Products -/

section Pi

variable {ι : Type w} (κ : ι → Cardinal.{w}) [∀ i, Fact (κ i).IsRegular] (A : ι → Type u₁)
  [∀ i, Category.{w} (A i)] [∀ i, IsCardinalAccessibleCategory (A i) (κ i)]

/-- A morphism of presheaves on a disjoint union, given on each term. -/
def sigmaOpHom {P : ι → Type w} [∀ i, SmallCategory (P i)] {G G' : (Σ i, P i)ᵒᵖ ⥤ Type w}
    (h : ∀ i, (Sigma.incl i).op ⋙ G ⟶ (Sigma.incl i).op ⋙ G') : G ⟶ G' where
  app d := (h d.unop.1).app (op d.unop.2)
  naturality := by
    have key : ∀ (X Y : Σ i, P i) (g : X ⟶ Y), G.map g.op ≫ (h X.1).app (op X.2) =
        (h Y.1).app (op Y.2) ≫ G'.map g.op := by
      rintro _ _ ⟨g⟩
      exact (h _).naturality g.op
    exact fun d d' g => key _ _ g.unop

/-- The presheaf on the disjoint union given by a family of presheaves. -/
def sigmaOpDesc {P : ι → Type w} [∀ i, SmallCategory (P i)] (G : ∀ i, (P i)ᵒᵖ ⥤ Type w) :
    (Σ i, P i)ᵒᵖ ⥤ Type w :=
  (Sigma.desc (fun i => (G i).rightOp)).leftOp

/-- The embedding of a product of accessible categories in a category of presheaves. -/
def piNerve : (∀ i, A i) ⥤ (Σ i, SmallPresentable (κ i) (A i))ᵒᵖ ⥤ Type w where
  obj x := sigmaOpDesc (fun i => (nerve (κ i) (A i)).obj (x i))
  map {x y} f := sigmaOpHom (G := sigmaOpDesc _) (G' := sigmaOpDesc _)
    (fun i => (nerve (κ i) (A i)).map (f i))
  map_id x := by
    ext d a
    exact Category.comp_id (X := (smallPresentableι (κ d.unop.1) (A d.unop.1)).obj d.unop.2) a
  map_comp f g := by
    ext d a
    exact (Category.assoc (W := (smallPresentableι (κ d.unop.1) (A d.unop.1)).obj d.unop.2)
      a _ _).symm

/-- The presheaves on the disjoint union whose restrictions are in `Ind_κᵢ`. -/
def piProperty : ObjectProperty ((Σ i, SmallPresentable (κ i) (A i))ᵒᵖ ⥤ Type w) :=
  ⨅ i, (elementsFiltered (κ i)).inverseImage
    ((whiskeringLeft _ _ (Type w)).obj (Sigma.incl i).op)

theorem piProperty_iff (G) : piProperty κ A G ↔
    ∀ i, elementsFiltered (κ i) ((Sigma.incl i).op ⋙ G) := by
  rw [piProperty, iInf_apply, iInf_Prop_eq]
  rfl

theorem piProperty_piNerve (x : ∀ i, A i) : piProperty κ A ((piNerve κ A).obj x) :=
  (piProperty_iff κ A _).2 (fun i => nerve_elementsFiltered (κ i) (x i))

instance : (piNerve κ A).Faithful where
  map_injective {x y f g} h := by
    funext i
    refine (nerve (κ i) (A i)).map_injective ?_
    ext d a
    exact ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⟨i, d.unop⟩)) a

instance : (piNerve κ A).Full where
  map_surjective {x y} f := by
    refine ⟨fun i => (nerve (κ i) (A i)).preimage
      (whiskerLeft (Sigma.incl i).op f), ?_⟩
    ext d a
    exact ConcreteCategory.congr_hom (NatTrans.congr_app ((nerve (κ d.unop.1)
      (A d.unop.1)).map_preimage _) (op d.unop.2)) a

theorem exists_piNerve_iso (G : (Σ i, SmallPresentable (κ i) (A i))ᵒᵖ ⥤ Type w)
    (hG : piProperty κ A G) : ∃ x, Nonempty ((piNerve κ A).obj x ≅ G) := by
  choose x e using fun i => exists_nerve_iso (κ i) (A i) _ ((piProperty_iff κ A G).1 hG i)
  refine ⟨x, ⟨{
    hom := sigmaOpHom (fun i => (e i).some.hom)
    inv := sigmaOpHom (fun i => (e i).some.inv)
    hom_inv_id := ?_
    inv_hom_id := ?_ }⟩⟩
  · ext d a
    exact ConcreteCategory.congr_hom ((e d.unop.1).some.hom_inv_id_app (op d.unop.2)) a
  · ext d a
    exact ConcreteCategory.congr_hom ((e d.unop.1).some.inv_hom_id_app (op d.unop.2)) a

include κ in
theorem pi_isAccessibleCategory' : IsAccessibleCategory.{w} (∀ i, A i) := by
  let W := (piProperty κ A).lift (piNerve κ A) (piProperty_piNerve κ A)
  have : W.IsEquivalence :=
    { essSurj := ⟨fun G => by
        obtain ⟨x, ⟨e⟩⟩ := exists_piNerve_iso κ A G.obj G.property
        exact ⟨x, ⟨ObjectProperty.isoMk _ e⟩⟩⟩ }
  obtain ⟨μ, hμ, hκ⟩ := HasCardinalLT.exists_regular_cardinal_forall (fun i => (κ i).ord.ToType)
  have : Fact μ.IsRegular := ⟨hμ⟩
  have hle (i : ι) : κ i ≤ μ := by
    have := hκ i
    simp only [hasCardinalLT_iff_cardinal_mk_lt, mk_toType, card_ord] at this
    exact this.le
  have : IsAccessibleCategory.{w} (piProperty κ A).FullSubcategory :=
    (IsOperational.iInf (fun i => (isOperational_elementsFiltered (hle i)).inverseImage
      (Sigma.incl (C := fun i => SmallPresentable (κ i) (A i)) i))).isAccessibleCategory
  exact W.asEquivalence.symm.isAccessibleCategory

end Pi

end FunctorAccessible

open FunctorAccessible in
/-- A small product of accessible categories is accessible. -/
instance pi_isAccessibleCategory {ι : Type w} (A : ι → Type u₁) [∀ i, Category.{w} (A i)]
    [∀ i, IsAccessibleCategory.{w} (A i)] : IsAccessibleCategory.{w} (∀ i, A i) := by
  choose κ _ _ using fun i => IsAccessibleCategory.exists_cardinal.{w} (A i)
  exact pi_isAccessibleCategory' κ A

end

end Buffalo.Topos.Envelope
