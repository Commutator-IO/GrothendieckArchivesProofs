/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
import Grothendieck.Attr

/-!
# Buffalo, topos theory: extension of functors from a dense subcategory

The general tool behind the envelopes ("problem one") of the lectures of 2 and 10 July 1973 and of
the lecture of 11 July 1973: a functor `i : C ⥤ E` and a class `Q` of functors `E ⥤ F` which are
all pointwise left Kan extensions of their restriction along `i`.

* `preservesColimit_of_isPointwise`: a pointwise left Kan extension along `i` commutes with every
  colimit that the functors `Hom(i(X), -)` commute with;
* `isPointwiseAt_of_isColimit`: "being the left Kan extension of its restriction at `X`" is stable
  under such colimits;
* `hasPointwiseAt_of_isColimit`: so is the existence of the pointwise Kan extension;
* `restrict_isEquivalence`: the resulting equivalence `Q ≌ R` between functors on `E` and functors
  on `C`.

These statements are the edition's own tool, not entries of the index: they are not tagged.
-/

@[expose] public section

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

open CategoryTheory Limits Opposite Functor

namespace Buffalo.Topos.Envelope

noncomputable section

section HomDesc

variable {E : Type u₂} [Category.{v₂} E] {J : Type u₄} [Category.{v₄} J] {K : J ⥤ E}
  {c : Cocone K} (hc : IsColimit c) (Z : E) [PreservesColimit K (coyoneda.obj (op Z))]
  {T : Type v₃} (f : ∀ j, (Z ⟶ K.obj j) → T)
  (hf : ∀ (j j' : J) (a : j ⟶ j') (g : Z ⟶ K.obj j), f j' (g ≫ K.map a) = f j g)

/-- The cocone of sets defined by a compatible family of maps on the `Hom(Z, K j)`. -/
def homCocone : Cocone ((K ⋙ coyoneda.obj (op Z)) ⋙ uliftFunctor.{v₃}) where
  pt := ULift.{v₂} T
  ι :=
    { app j := ↾fun g : ULift.{v₃} (Z ⟶ K.obj j) => (⟨f j g.down⟩ : ULift.{v₂} T)
      naturality j j' a := by
        ext g
        exact congrArg ULift.up (hf j j' a g.down) }

/-- An arrow, as an element of the lifted set of arrows. -/
def upHom {X Y : E} (g : X ⟶ Y) : ULift.{v₃} (X ⟶ Y) := ⟨g⟩

/-- If `Hom(Z, -)` commutes with the colimit `c`, a compatible family of maps on the sets
`Hom(Z, K j)` extends to `Hom(Z, c.pt)`. -/
def homDesc (g : Z ⟶ c.pt) : T :=
  ULift.down (((isColimitOfPreserves uliftFunctor.{v₃}
    (isColimitOfPreserves (coyoneda.obj (op Z)) hc)).desc (homCocone Z f hf))
      (upHom g))

theorem homDesc_comp (j : J) (g : Z ⟶ K.obj j) :
    homDesc hc Z f hf (g ≫ c.ι.app j) = f j g :=
  congrArg ULift.down (ConcreteCategory.congr_hom ((isColimitOfPreserves uliftFunctor.{v₃}
    (isColimitOfPreserves (coyoneda.obj (op Z)) hc)).fac (homCocone Z f hf) j)
      (upHom g))

include hc in
theorem exists_hom_comp (g : Z ⟶ c.pt) : ∃ (j : J) (g' : Z ⟶ K.obj j), g' ≫ c.ι.app j = g := by
  obtain ⟨j, y, hy⟩ := Types.jointly_surjective_of_isColimit
    (isColimitOfPreserves (coyoneda.obj (op Z)) hc) g
  exact ⟨j, y, hy⟩

end HomDesc

variable {C : Type u₁} [Category.{v₁} C] {E : Type u₂} [Category.{v₂} E]
  {F : Type u₃} [Category.{v₃} F] (i : C ⥤ E)

/-- A pointwise left Kan extension along `i` commutes with the colimits that all the functors
`Hom(i(X), -)` commute with. -/
theorem preservesColimit_of_isPointwise {A : C ⥤ F} (L : i.LeftExtension A)
    (hL : L.IsPointwiseLeftKanExtension) {J : Type u₄} [Category.{v₄} J] (K : J ⥤ E)
    [∀ X, PreservesColimit K (coyoneda.obj (op (i.obj X)))] : PreservesColimit K L.right where
  preserves {c} hc := by
    have key (s : Cocone (K ⋙ L.right)) (X : C) (j j' : J) (a : j ⟶ j') (g : i.obj X ⟶ K.obj j) :
        L.hom.app X ≫ L.right.map (g ≫ K.map a) ≫ s.ι.app j' =
          L.hom.app X ≫ L.right.map g ≫ s.ι.app j := by
      have := s.w a
      dsimp at this
      rw [L.right.map_comp, Category.assoc, this]
    let d (s : Cocone (K ⋙ L.right)) (X : C) : (i.obj X ⟶ c.pt) → (A.obj X ⟶ s.pt) :=
      homDesc hc (i.obj X) (fun j g => L.hom.app X ≫ L.right.map g ≫ s.ι.app j) (key s X)
    have hd (s : Cocone (K ⋙ L.right)) (X : C) (j : J) (g : i.obj X ⟶ K.obj j) :
        d s X (g ≫ c.ι.app j) = L.hom.app X ≫ L.right.map g ≫ s.ι.app j :=
      homDesc_comp hc (i.obj X) _ (key s X) j g
    let t (s : Cocone (K ⋙ L.right)) : Cocone (CostructuredArrow.proj i c.pt ⋙ A) :=
      { pt := s.pt
        ι :=
          { app g := d s g.left g.hom
            naturality g g' φ := by
              obtain ⟨j, y, hy⟩ := exists_hom_comp hc _ g'.hom
              have h1 : g.hom = (i.map φ.left ≫ y) ≫ c.ι.app j := by
                rw [Category.assoc, hy, CostructuredArrow.w φ]
              have e1 := hd s g'.left j y
              have e2 := hd s g.left j (i.map φ.left ≫ y)
              rw [hy] at e1
              rw [← h1] at e2
              dsimp only [Functor.comp_obj, Functor.comp_map, CostructuredArrow.proj_map,
                Functor.const_obj_obj, Functor.const_obj_map, CostructuredArrow.proj_obj]
              rw [e1, e2, Category.comp_id, L.right.map_comp]
              simp } }
    refine ⟨{ desc := fun s => (hL c.pt).desc (t s)
              fac := fun s j => ?_
              uniq := fun s m hm => ?_ }⟩
    · refine (hL (K.obj j)).hom_ext' (fun X φ => ?_)
      have := (hL c.pt).fac (t s) (CostructuredArrow.mk (φ ≫ c.ι.app j))
      dsimp [t] at this ⊢
      rw [hd] at this
      rw [L.right.map_comp, Category.assoc, Category.assoc] at this
      exact this
    · refine (hL c.pt).hom_ext' (fun X φ => ?_)
      obtain ⟨j, y, rfl⟩ := exists_hom_comp hc _ φ
      have := (hL c.pt).fac (t s) (CostructuredArrow.mk (y ≫ c.ι.app j))
      dsimp [t] at this
      rw [hd] at this
      have hm' := hm j
      dsimp at hm'
      rw [Category.assoc] at this
      rw [this, L.right.map_comp, Category.assoc, hm']

/-- The functor `G : E ⥤ F`, seen as a left extension of its restriction along `i`. -/
abbrev selfExtension (G : E ⥤ F) : i.LeftExtension (i ⋙ G) := LeftExtension.mk G (𝟙 (i ⋙ G))

/-- The property that `G` commutes with the canonical colimit
`X = colim_{(Y, u) ∈ C/X} i(Y)` (when it is one): `G(X) = colim_{C/X} G(i(Y))`. -/
def IsExtendedAt (G : E ⥤ F) : ObjectProperty E := (selfExtension i G).isPointwiseLeftKanExtensionAt

instance (G : E ⥤ F) : (IsExtendedAt i G).IsClosedUnderIsomorphisms :=
  inferInstanceAs (LeftExtension.isPointwiseLeftKanExtensionAt _).IsClosedUnderIsomorphisms

/-- If `i` is fully faithful, every `G` is extended from `C` at the objects of `C`. -/
theorem isExtendedAt_obj [i.Full] [i.Faithful] (G : E ⥤ F) (X : C) :
    IsExtendedAt i G (i.obj X) := by
  refine ⟨{ desc := fun s => s.ι.app (CostructuredArrow.mk (𝟙 (i.obj X)))
            fac := fun s g => ?_, uniq := fun s m hm => ?_ }⟩
  · let φ : g ⟶ CostructuredArrow.mk (𝟙 (i.obj X)) :=
      CostructuredArrow.homMk (i.preimage g.hom) (by simp)
    have := s.w φ
    dsimp [φ] at this ⊢
    rw [← this]
    simp
  · simpa using hm (CostructuredArrow.mk (𝟙 (i.obj X)))

/-- `IsExtendedAt i G` is stable under the colimits that `G` and all the `Hom(i(X), -)` commute
with. -/
theorem isExtendedAt_of_isColimit (G : E ⥤ F) {J : Type u₄} [Category.{v₄} J] (K : J ⥤ E)
    [∀ X, PreservesColimit K (coyoneda.obj (op (i.obj X)))] [PreservesColimit K G]
    {c : Cocone K} (hc : IsColimit c) (h : ∀ j, IsExtendedAt i G (K.obj j)) :
    IsExtendedAt i G c.pt := by
  have h' := fun j => (h j).some
  let r (s : Cocone (CostructuredArrow.proj i c.pt ⋙ i ⋙ G)) (j : J) :
      Cocone (CostructuredArrow.proj i (K.obj j) ⋙ i ⋙ G) :=
    { pt := s.pt
      ι :=
        { app g := s.ι.app (CostructuredArrow.mk (g.hom ≫ c.ι.app j))
          naturality g g' φ :=
            s.ι.naturality (CostructuredArrow.homMk (f := CostructuredArrow.mk (g.hom ≫ c.ι.app j))
              (f' := CostructuredArrow.mk (g'.hom ≫ c.ι.app j)) φ.left (by simp)) } }
  have hr (s : Cocone (CostructuredArrow.proj i c.pt ⋙ i ⋙ G)) (j : J) (X : C)
      (g : i.obj X ⟶ K.obj j) :
      G.map g ≫ (h' j).desc (r s j) = s.ι.app (CostructuredArrow.mk (g ≫ c.ι.app j)) := by
    have := (h' j).fac (r s j) (CostructuredArrow.mk g)
    dsimp at this
    rw [Category.id_comp] at this
    exact this
  let q (s : Cocone (CostructuredArrow.proj i c.pt ⋙ i ⋙ G)) : Cocone (K ⋙ G) :=
    { pt := s.pt
      ι :=
        { app j := (h' j).desc (r s j)
          naturality j j' a := by
            refine (h' j).hom_ext' (fun X φ => ?_)
            have e : (φ ≫ K.map a) ≫ c.ι.app j' = φ ≫ c.ι.app j := by simp
            dsimp
            rw [Category.id_comp, Category.id_comp, Category.comp_id, hr, ← G.map_comp_assoc,
              hr, e] } }
  let hG := isColimitOfPreserves G hc
  refine ⟨{ desc := fun s => hG.desc (q s), fac := fun s g => ?_, uniq := fun s m hm => ?_ }⟩
  · obtain ⟨X, φ, rfl⟩ := CostructuredArrow.mk_surjective g
    obtain ⟨j, y, rfl⟩ := exists_hom_comp hc _ φ
    have := hG.fac (q s) j
    dsimp at this ⊢
    rw [Category.id_comp, G.map_comp, Category.assoc, this]
    exact hr s j _ y
  · refine hG.hom_ext (fun j => (h' j).hom_ext' (fun X φ => ?_))
    have e1 := hG.fac (q s) j
    have e2 := hm (CostructuredArrow.mk (φ ≫ c.ι.app j))
    dsimp at e1 e2 ⊢
    rw [Category.id_comp, G.map_comp, Category.assoc] at e2
    rw [Category.id_comp, Category.id_comp, e1, e2]
    exact (hr s j _ φ).symm

/-- The existence of the pointwise left Kan extension along `i` at `X` is stable under the
colimits that exist in `F` and with which all the `Hom(i(X), -)` commute. -/
theorem hasPointwiseAt_of_isColimit (A : C ⥤ F) {J : Type u₄} [Category.{v₄} J] (K : J ⥤ E)
    [∀ X, PreservesColimit K (coyoneda.obj (op (i.obj X)))] [HasColimitsOfShape J F]
    {c : Cocone K} (hc : IsColimit c)
    (h : ∀ j, i.HasPointwiseLeftKanExtensionAt A (K.obj j)) :
    i.HasPointwiseLeftKanExtensionAt A c.pt := by
  have h₁ : ∀ j, HasColimit (CostructuredArrow.proj i (K.obj j) ⋙ A) := h
  have h₂ (j j' : J) (a : j ⟶ j') : HasColimit (CostructuredArrow.map (S := i) (K.map a) ⋙
      CostructuredArrow.proj i (K.obj j') ⋙ A) := h₁ j
  let k (j j' : J) (a : j ⟶ j') : colimit (CostructuredArrow.proj i (K.obj j) ⋙ A) ⟶
      colimit (CostructuredArrow.proj i (K.obj j') ⋙ A) :=
    colimit.pre (CostructuredArrow.proj i (K.obj j') ⋙ A) (CostructuredArrow.map (K.map a))
  have hk (j j' : J) (a : j ⟶ j') (g : CostructuredArrow i (K.obj j)) :
      colimit.ι (CostructuredArrow.proj i (K.obj j) ⋙ A) g ≫ k j j' a =
        colimit.ι (CostructuredArrow.proj i (K.obj j') ⋙ A)
          (CostructuredArrow.mk (g.hom ≫ K.map a)) :=
    colimit.ι_pre (CostructuredArrow.proj i (K.obj j') ⋙ A) (CostructuredArrow.map (K.map a)) g
  let D : J ⥤ F :=
    { obj j := colimit (CostructuredArrow.proj i (K.obj j) ⋙ A)
      map a := k _ _ a
      map_id j := by
        refine colimit.hom_ext (fun g => ?_)
        obtain ⟨X, φ, rfl⟩ := CostructuredArrow.mk_surjective g
        rw [hk, Category.comp_id]
        dsimp only [CostructuredArrow.mk_hom_eq_self]
        rw [K.map_id, Category.comp_id]
      map_comp {j j' j''} a b := by
        refine colimit.hom_ext (fun g => ?_)
        obtain ⟨X, φ, rfl⟩ := CostructuredArrow.mk_surjective g
        rw [reassoc_of% hk j j' a _, hk, hk]
        dsimp only [CostructuredArrow.mk_hom_eq_self]
        rw [K.map_comp, Category.assoc] }
  let e (j : J) (X : C) (g : i.obj X ⟶ K.obj j) : A.obj X ⟶ colimit D :=
    colimit.ι (CostructuredArrow.proj i (K.obj j) ⋙ A) (CostructuredArrow.mk g) ≫ colimit.ι D j
  have he (X : C) (j j' : J) (a : j ⟶ j') (g : i.obj X ⟶ K.obj j) :
      e j' X (g ≫ K.map a) = e j X g := by
    have := hk j j' a (CostructuredArrow.mk g)
    dsimp only [e]
    rw [← colimit.w D a, ← Category.assoc]
    exact congrArg (· ≫ _) this.symm
  let d (X : C) : (i.obj X ⟶ c.pt) → (A.obj X ⟶ colimit D) :=
    homDesc hc (i.obj X) (fun j g => e j X g) (he X)
  have hd (X : C) (j : J) (g : i.obj X ⟶ K.obj j) : d X (g ≫ c.ι.app j) = e j X g :=
    homDesc_comp hc (i.obj X) _ (he X) j g
  let t : Cocone (CostructuredArrow.proj i c.pt ⋙ A) :=
    { pt := colimit D
      ι :=
        { app g := d g.left g.hom
          naturality g g' φ := by
            obtain ⟨j, y, hy⟩ := exists_hom_comp hc _ g'.hom
            have h1 : g.hom = (i.map φ.left ≫ y) ≫ c.ι.app j := by
              rw [Category.assoc, hy, CostructuredArrow.w φ]
            have e1 := hd g'.left j y
            have e2 := hd g.left j (i.map φ.left ≫ y)
            rw [hy] at e1
            rw [← h1] at e2
            have := colimit.w (CostructuredArrow.proj i (K.obj j) ⋙ A)
              (CostructuredArrow.homMk (f := CostructuredArrow.mk (i.map φ.left ≫ y))
                (f' := CostructuredArrow.mk y) φ.left rfl)
            dsimp only [Functor.comp_obj, Functor.comp_map, CostructuredArrow.proj_map,
              Functor.const_obj_obj, Functor.const_obj_map, CostructuredArrow.proj_obj] at this ⊢
            rw [e1, e2, Category.comp_id]
            dsimp only [e]
            rw [← Category.assoc]
            exact congrArg (· ≫ _) this } }
  let r (s : Cocone (CostructuredArrow.proj i c.pt ⋙ A)) (j : J) :
      Cocone (CostructuredArrow.proj i (K.obj j) ⋙ A) :=
    { pt := s.pt
      ι :=
        { app g := s.ι.app (CostructuredArrow.mk (g.hom ≫ c.ι.app j))
          naturality g g' φ :=
            s.ι.naturality (CostructuredArrow.homMk (f := CostructuredArrow.mk (g.hom ≫ c.ι.app j))
              (f' := CostructuredArrow.mk (g'.hom ≫ c.ι.app j)) φ.left (by simp)) } }
  let q (s : Cocone (CostructuredArrow.proj i c.pt ⋙ A)) : Cocone D :=
    { pt := s.pt
      ι :=
        { app j := colimit.desc _ (r s j)
          naturality j j' a := by
            refine colimit.hom_ext (fun g => ?_)
            have e : (g.hom ≫ K.map a) ≫ c.ι.app j' = g.hom ≫ c.ι.app j := by simp
            have := hk j j' a g
            dsimp [D] at this ⊢
            rw [reassoc_of% this, colimit.ι_desc, Category.comp_id, colimit.ι_desc]
            dsimp [r]
            rw [e] } }
  refine ⟨t, { desc := fun s => colimit.desc D (q s)
               fac := fun s g => ?_
               uniq := fun s m hm => ?_ }⟩
  · obtain ⟨X, φ, rfl⟩ := CostructuredArrow.mk_surjective g
    obtain ⟨j, y, rfl⟩ := exists_hom_comp hc _ φ
    change d _ (y ≫ c.ι.app j) ≫ _ = _
    rw [hd]
    simp [e, q, r]
  · refine colimit.hom_ext (fun j => colimit.hom_ext (fun g => ?_))
    have := hm (CostructuredArrow.mk (g.hom ≫ c.ι.app j))
    change d _ (g.hom ≫ c.ι.app j) ≫ _ = _ at this
    rw [hd] at this
    rw [colimit.ι_desc]
    change _ = colimit.ι _ g ≫ colimit.desc _ (r s j)
    rw [colimit.ι_desc, ← Category.assoc]
    exact this

/-- The restriction along `i`, between a class `Q` of functors on `E` and a class `R` of functors
on `C`. -/
@[simps!]
def restrict (Q : ObjectProperty (E ⥤ F)) (R : ObjectProperty (C ⥤ F)) (h : ∀ G, Q G → R (i ⋙ G)) :
    Q.FullSubcategory ⥤ R.FullSubcategory :=
  R.lift (Q.ι ⋙ (whiskeringLeft C E F).obj i) (fun G => h _ G.property)

/-- If the functors of the class `Q` are extended from `C`, and if every functor of the class `R`
extends to one of `Q`, restriction along `i` is an equivalence `Q ≌ R`. -/
theorem restrict_isEquivalence (Q : ObjectProperty (E ⥤ F)) (R : ObjectProperty (C ⥤ F))
    (h : ∀ G, Q G → R (i ⋙ G)) (h₁ : ∀ G, Q G → ∀ X, IsExtendedAt i G X)
    (h₂ : ∀ A, R A → ∃ G, Q G ∧ Nonempty (i ⋙ G ≅ A)) : (restrict i Q R h).IsEquivalence := by
  have lan (G : Q.FullSubcategory) : G.obj.IsLeftKanExtension (𝟙 (i ⋙ G.obj)) :=
    LeftExtension.IsPointwiseLeftKanExtension.isLeftKanExtension
      (E := selfExtension i G.obj) (fun X => (h₁ _ G.property X).some)
  have e (G G' : Q.FullSubcategory) (β : G.obj ⟶ G'.obj) :
      G.obj.homEquivOfIsLeftKanExtension (𝟙 (i ⋙ G.obj)) G'.obj β = whiskerLeft i β := by
    ext X
    rw [homEquivOfIsLeftKanExtension_apply_app]
    exact Category.id_comp _
  have full : (restrict i Q R h).Full := ⟨fun {G G'} f => by
    obtain ⟨β, hβ⟩ := (G.obj.homEquivOfIsLeftKanExtension (𝟙 (i ⋙ G.obj)) G'.obj).surjective f.hom
    exact ⟨ObjectProperty.homMk β, ObjectProperty.hom_ext _ ((e G G' β).symm.trans hβ)⟩⟩
  have faithful : (restrict i Q R h).Faithful := ⟨fun {G G'} β β' hh => by
    refine ObjectProperty.hom_ext _
      ((G.obj.homEquivOfIsLeftKanExtension (𝟙 (i ⋙ G.obj)) G'.obj).injective ?_)
    rw [e, e]
    exact congrArg (fun t => t.hom) hh⟩
  have ess : (restrict i Q R h).EssSurj := ⟨fun A => by
    obtain ⟨G, hG, ⟨e⟩⟩ := h₂ _ A.property
    exact ⟨⟨G, hG⟩, ⟨R.isoMk e⟩⟩⟩
  exact {}

end

end Buffalo.Topos.Envelope
