/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.AccessibleExtension
public import Buffalo.CategoryTheory.ToposPart06a
import Grothendieck.Attr

/-!
# Buffalo, topos theory: the categories `Ind_π(C)`

For a small category `C` and a regular cardinal `κ` (the lecturer's `π⁺`), `IndCard κ C` is the full
subcategory of the presheaves on `C` which are colimits of representables indexed by an ordered set
dominating `π`, that is, the presheaves satisfying `Buffalo.Topos.Part06.IsIndPi`. We prove:

* `isIndPi_iff`: these are the presheaves whose category of elements is `κ`-filtered;
* `Ind_κ(C)` is `κ`-accessible and is the envelope of `C` under `κ`-filtered colimits;
* its `κ`-presentable objects are the retracts of the objects of `C`;
* every `κ`-accessible category is of this form;
* `Ind_κ(C)` has small colimits if and only if `C` has colimits of cardinality `< κ`, for `C`
  with split idempotents, and then `Ind_κ(C)` consists of the presheaves which transform these
  colimits into limits.

Entries 4gynb9uTEE4-3586, -3791, -18331, -18460, -18911, -22438 and -22638 of
`docs/buffalo-topos/index.tex`.

## References

* the Buffalo lectures on topos theory (1973), video `4gynb9uTEE4`
* [SGA 4], exposé I, 8 and 9
-/

@[expose] public section

universe w v v₁ v₂ v₃ u u₁ u₂ u₃

open CategoryTheory Limits Opposite Functor

namespace Buffalo.Topos.Envelope

open Buffalo.Topos.Part06

noncomputable section

/-! ## Presheaves whose category of elements is `κ`-filtered -/

section Elements

variable {C : Type u} [SmallCategory C] (κ : Cardinal.{u}) [Fact κ.IsRegular]

/-- `Hom(Hom(-, X), P) = P(X)`, as functors of `P` (Yoneda). -/
def yonedaHomIso (X : C) :
    coyoneda.obj (op (yoneda.obj X)) ≅ (evaluation Cᵒᵖ (Type u)).obj (op X) :=
  NatIso.ofComponents (fun _ => Equiv.toIso (yonedaEquiv (X := X)))
    (fun _ => by ext g; exact yonedaEquiv_comp _ _)

theorem yoneda_isCardinalPresentable (X : C) : IsCardinalPresentable (yoneda.obj X) κ where
  preservesColimitOfShape _ _ _ := preservesColimitsOfShape_of_natIso (yonedaHomIso X).symm

/-- The canonical cocone of the representable functors over `P`. -/
@[simps]
def tautCocone (P : Cᵒᵖ ⥤ Type u) : Cocone (CostructuredArrow.proj yoneda P ⋙ yoneda) where
  pt := P
  ι := { app := fun X => X.hom }

/-- It is a colimit cocone. -/
def isColimitTautCocone (P : Cᵒᵖ ⥤ Type u) : IsColimit (tautCocone P) := denseAtYoneda P

/-- The presheaves whose category of elements is `κ`-filtered. -/
def elementsFiltered : ObjectProperty (Cᵒᵖ ⥤ Type u) :=
  fun P => IsCardinalFiltered (CostructuredArrow yoneda P) κ

theorem elementsFiltered_yoneda (X : C) : elementsFiltered κ (yoneda.obj X) := by
  constructor
  intro A _ F _
  exact ⟨{ pt := CostructuredArrow.mk (𝟙 (yoneda.obj X))
           ι := { app := fun a => CostructuredArrow.mkIdTerminal.from (F.obj a)
                  naturality := fun _ _ _ => CostructuredArrow.mkIdTerminal.hom_ext _ _ } }⟩

/-- The presheaves whose category of elements is `κ`-filtered are stable under `κ`-filtered
colimits. -/
theorem elementsFiltered_of_isColimit {J : Type u} [SmallCategory J] [IsCardinalFiltered J κ]
    {F : J ⥤ Cᵒᵖ ⥤ Type u} {c : Cocone F} (hc : IsColimit c)
    (h : ∀ j, elementsFiltered κ (F.obj j)) : elementsFiltered κ c.pt := by
  constructor
  intro K _ D hK
  let D₀ : K ⥤ Cᵒᵖ ⥤ Type u := D ⋙ CostructuredArrow.proj yoneda c.pt ⋙ yoneda
  have : IsCardinalPresentable (colimit D₀) κ := by
    have (k : K) : IsCardinalPresentable (D₀.obj k) κ := yoneda_isCardinalPresentable κ _
    exact isCardinalPresentable_of_isColimit _ (colimit.isColimit D₀) κ hK
  let g : colimit D₀ ⟶ c.pt := colimit.desc D₀
    { pt := c.pt
      ι := { app := fun k => (D.obj k).hom
             naturality := fun k k' f =>
              (CostructuredArrow.w (D.map f)).trans (Category.comp_id _).symm } }
  obtain ⟨j, g', hg'⟩ := IsCardinalPresentable.exists_hom_of_isColimit κ hc g
  let D' : K ⥤ CostructuredArrow yoneda (F.obj j) :=
    { obj := fun k => CostructuredArrow.mk (Y := (D.obj k).left) (colimit.ι D₀ k ≫ g')
      map := fun f => CostructuredArrow.homMk (D.map f).left (by
        have := colimit.w_assoc D₀ f g'
        exact this)
      map_id := fun k => by ext; simp
      map_comp := fun f f' => by ext; simp }
  have : IsCardinalFiltered (CostructuredArrow yoneda (F.obj j)) κ := h j
  let s : Cocone D' := IsCardinalFiltered.cocone (κ := κ) D' hK
  refine ⟨{ pt := CostructuredArrow.mk (s.pt.hom ≫ c.ι.app j)
            ι := { app := fun k => CostructuredArrow.homMk (s.ι.app k).left ?_
                   naturality := fun k k' f => ?_ } }⟩
  · have h₁ := CostructuredArrow.w (s.ι.app k)
    have h₂ : colimit.ι D₀ k ≫ g = (D.obj k).hom := colimit.ι_desc _ _
    dsimp [D'] at h₁ ⊢
    rw [← Category.assoc, h₁, Category.assoc, hg', h₂]
  · ext
    have h₁ : (D.map f).left ≫ (s.ι.app k').left = (s.ι.app k).left :=
      congrArg CommaMorphism.left (s.w f)
    exact h₁.trans (Category.comp_id _).symm

/-- A presheaf belongs to `Ind_π(C)` if and only if its category of elements is `κ`-filtered. -/
theorem isIndPi_iff (P : Cᵒᵖ ⥤ Type u) : IsIndPi κ P ↔ elementsFiltered κ P := by
  constructor
  · rintro ⟨I, _, _, F, ⟨e⟩⟩
    exact elementsFiltered_of_isColimit κ
      (IsColimit.extendIso e.inv (colimit.isColimit (F ⋙ yoneda)))
      (fun i => elementsFiltered_yoneda κ (F.obj i))
  · intro h
    have : IsCardinalFiltered (CostructuredArrow yoneda P) κ := h
    obtain ⟨I, _, _, F, _⟩ :=
      IsCardinalFiltered.exists_cardinal_directed (CostructuredArrow yoneda P) κ
    refine ⟨I, inferInstance, inferInstance, F ⋙ CostructuredArrow.proj yoneda P, ⟨?_⟩⟩
    exact ((Functor.Final.isColimitWhiskerEquiv F _).symm
      (isColimitTautCocone P)).coconePointUniqueUpToIso (colimit.isColimit _)

instance : (elementsFiltered (C := C) κ).IsClosedUnderIsomorphisms where
  of_iso e h := by
    rw [← isIndPi_iff] at h ⊢
    obtain ⟨I, _, _, F, ⟨e'⟩⟩ := h
    exact ⟨I, _, inferInstance, F, ⟨e.symm ≪≫ e'⟩⟩

instance (J : Type u) [SmallCategory J] [IsCardinalFiltered J κ] :
    (elementsFiltered (C := C) κ).IsClosedUnderColimitsOfShape J where
  colimitsOfShape_le := by
    rintro X ⟨p⟩
    exact elementsFiltered_of_isColimit κ p.isColimit p.prop_diag_obj

end Elements

/-! ## The category `Ind_κ(C)` -/

section IndCard

variable (κ : Cardinal.{u}) [Fact κ.IsRegular] (C : Type u) [SmallCategory C]

/-- The category `Ind_κ(C)`. -/
abbrev IndCard := (elementsFiltered (C := C) κ).FullSubcategory

/-- The canonical functor `C ⥤ Ind_κ(C)`. -/
abbrev toIndCard : C ⥤ IndCard κ C :=
  (elementsFiltered κ).lift yoneda (elementsFiltered_yoneda κ)

instance : HasCardinalFilteredColimits.{u} (IndCard κ C) κ where
  hasColimitsOfShape' _ _ _ := hasColimitsOfShape_of_hasColimitsOfShape_createsColimitsOfShape
    (elementsFiltered (C := C) κ).ι

instance : (elementsFiltered (C := C) κ).ι.IsCardinalAccessible κ where
  preservesColimitOfShape _ _ _ := inferInstance

omit [SmallCategory C] in
variable {κ C} in
/-- An object of a full subcategory stable under `κ`-filtered colimits is `κ`-presentable there if
it is in the big category. -/
theorem isCardinalPresentable_of_ι {E : Type u₁} [Category.{v₁} E] (P : ObjectProperty E)
    [P.ι.IsCardinalAccessible κ] (X : P.FullSubcategory) [IsCardinalPresentable X.obj κ] :
    IsCardinalPresentable X κ where
  preservesColimitOfShape J _ _ := by
    have := P.ι.preservesColimitsOfShape_of_isCardinalAccessible κ J
    have := preservesColimitsOfShape_of_isCardinalPresentable X.obj κ J
    exact preservesColimitsOfShape_of_natIso (F := P.ι ⋙ coyoneda.obj (op X.obj))
      (NatIso.ofComponents (fun Y => Equiv.toIso (P.fullyFaithfulι.homEquiv (X := X) (Y := Y)).symm)
        (fun f => by ext g; rfl))

instance (X : C) : IsCardinalPresentable ((toIndCard κ C).obj X) κ :=
  have : IsCardinalPresentable (((toIndCard κ C).obj X).obj) κ := yoneda_isCardinalPresentable κ X
  isCardinalPresentable_of_ι _ _

theorem indCard_isCardinalFilteredGenerator :
    (ObjectProperty.ofObj (toIndCard κ C).obj).IsCardinalFilteredGenerator κ where
  le_isCardinalPresentable := by
    rintro _ ⟨X⟩
    exact inferInstanceAs (IsCardinalPresentable ((toIndCard κ C).obj X) κ)
  exists_colimitsOfShape P := by
    have : IsCardinalFiltered (CostructuredArrow yoneda P.obj) κ := P.property
    refine ⟨CostructuredArrow yoneda P.obj, inferInstance, inferInstance, ⟨?_⟩⟩
    exact
      { diag := CostructuredArrow.proj yoneda P.obj ⋙ toIndCard κ C
        ι := { app := fun f => ObjectProperty.homMk f.hom
               naturality := fun f g φ => by ext1; simp }
        isColimit := isColimitOfReflects (elementsFiltered (C := C) κ).ι
          (isColimitTautCocone P.obj)
        prop_diag_obj := fun f => ObjectProperty.ofObj_apply _ f.left }

/-- `Ind_κ(C)` is `κ`-accessible. -/
instance : IsCardinalAccessibleCategory (IndCard κ C) κ where
  toHasCardinalFilteredGenerator :=
    (indCard_isCardinalFilteredGenerator κ C).hasCardinalFilteredGenerator

/-- 4gynb9uTEE4-18331 (5:05:31) [prop] An object of `Ind_π(C)` is `π`-accessible if and only if it
is a direct summand (retract) of an object of `C`. -/
@[buffalo "4gynb9uTEE4-18331"]
theorem indCard_isCardinalPresentable_iff (P : IndCard κ C) :
    IsCardinalPresentable P κ ↔ ∃ X : C, Nonempty (Retract P ((toIndCard κ C).obj X)) := by
  change isCardinalPresentable _ κ P ↔ _
  rw [(indCard_isCardinalFilteredGenerator κ C).isPresentable_eq_retractClosure,
    ObjectProperty.prop_retractClosure_iff]
  constructor
  · rintro ⟨_, ⟨X⟩, h⟩
    exact ⟨X, h⟩
  · rintro ⟨X, h⟩
    exact ⟨_, ObjectProperty.ofObj_apply _ X, h⟩

/-- The canonical functor from `C` to the category of `κ`-presentable objects of `Ind_κ(C)`. -/
abbrev toIndCardPresentable :
    C ⥤ (isCardinalPresentable (IndCard κ C) κ).FullSubcategory :=
  (isCardinalPresentable (IndCard κ C) κ).lift (toIndCard κ C)
    (fun X => inferInstanceAs (IsCardinalPresentable ((toIndCard κ C).obj X) κ))

/-- 4gynb9uTEE4-18460 (5:07:40) [prop] If `C` is Karoubian and `E = Ind_π(C)`, then `C ≃ E_π`
... -/
@[buffalo "4gynb9uTEE4-18460"]
instance toIndCardPresentable_isEquivalence [IsIdempotentComplete C] :
    (toIndCardPresentable κ C).IsEquivalence where
  essSurj := ⟨fun P => by
    obtain ⟨X, ⟨r⟩⟩ := (indCard_isCardinalPresentable_iff κ C P.obj).1 P.property
    let i := toIndCard κ C
    let p : X ⟶ X := i.preimage (r.r ≫ r.i)
    have hp : i.map p = r.r ≫ r.i := i.map_preimage _
    obtain ⟨Y, a, b, h₁, h₂⟩ := IsIdempotentComplete.idempotents_split X p
      (i.map_injective (by simp [hp]))
    refine ⟨Y, ⟨ObjectProperty.isoMk _
      { hom := i.map a ≫ r.r, inv := r.i ≫ i.map b, hom_inv_id := ?_, inv_hom_id := ?_ }⟩⟩
    · calc (i.map a ≫ r.r) ≫ r.i ≫ i.map b = i.map a ≫ (r.r ≫ r.i) ≫ i.map b := by simp
        _ = i.map (a ≫ (b ≫ a) ≫ b) := by rw [← hp, h₂]; simp
        _ = 𝟙 _ := by rw [Category.assoc, reassoc_of% h₁, h₁, i.map_id]
    · calc (r.i ≫ i.map b) ≫ i.map a ≫ r.r = r.i ≫ i.map (b ≫ a) ≫ r.r := by simp
        _ = 𝟙 _ := by rw [h₂, hp]; simp⟩

end IndCard

/-! ## Every `κ`-accessible category is an `Ind_κ(C)` -/

section Recognition

variable (κ : Cardinal.{u}) [Fact κ.IsRegular] {C : Type u} [SmallCategory C]
  {E : Type u₁} [Category.{u} E] (i : C ⥤ E)

theorem restrictedYoneda_isCardinalAccessible (h : ∀ X, IsCardinalPresentable (i.obj X) κ) :
    (Presheaf.restrictedYoneda i).IsCardinalAccessible κ where
  preservesColimitOfShape J _ _ := by
    refine preservesColimitsOfShape_of_evaluation _ _ (fun X => ?_)
    exact preservesColimitsOfShape_of_isCardinalPresentable (i.obj X.unop) κ J

/-- `Hom(i(-), i(X)) = Hom(-, X)` for `i` fully faithful. -/
def restrictedYonedaIso [i.Full] [i.Faithful] : yoneda ≅ i ⋙ Presheaf.restrictedYoneda i :=
  NatIso.ofComponents (fun X => NatIso.ofComponents (fun Y =>
    Equiv.toIso ((Functor.FullyFaithful.ofFullyFaithful i).homEquiv (X := Y.unop) (Y := X)))
      (fun f => by ext g; exact i.map_comp f.unop g))
    (fun f => by ext Y g; exact i.map_comp g f)

variable [i.Full] [i.Faithful] (h : (ObjectProperty.ofObj i.obj).IsCardinalFilteredGenerator κ)

include h in
theorem restrictedYoneda_elementsFiltered (Y : E) :
    elementsFiltered κ ((Presheaf.restrictedYoneda i).obj Y) := by
  have hi (X : C) : IsCardinalPresentable (i.obj X) κ :=
    h.le_isCardinalPresentable _ (ObjectProperty.ofObj_apply _ X)
  have := restrictedYoneda_isCardinalAccessible κ i hi
  obtain ⟨J, _, _, ⟨p⟩⟩ := h.exists_colimitsOfShape Y
  have := (Presheaf.restrictedYoneda i).preservesColimitsOfShape_of_isCardinalAccessible κ J
  refine elementsFiltered_of_isColimit κ
    (isColimitOfPreserves (Presheaf.restrictedYoneda i) p.isColimit) (fun j => ?_)
  obtain ⟨X, hX⟩ := (ObjectProperty.ofObj_iff _ _).1 (p.prop_diag_obj j)
  exact (elementsFiltered κ).prop_of_iso ((restrictedYonedaIso i).app X ≪≫
    (Presheaf.restrictedYoneda i).mapIso (eqToIso hX)) (elementsFiltered_yoneda κ X)

/-- The functor `E ⥤ Ind_κ(C)`, `Y ↦ Hom(i(-), Y)`. -/
abbrev toIndCardOfGenerator : E ⥤ IndCard κ C :=
  (elementsFiltered κ).lift (Presheaf.restrictedYoneda i) (restrictedYoneda_elementsFiltered κ i h)

include h in
theorem isDense_of_generator : i.IsDense := by
  have hE : IsColimEnvelope i (fun J : FilteredShape κ => (J.val : Type u)) :=
    { full := inferInstance
      faithful := inferInstance
      presentable := fun X J => by
        have := J.property
        have : IsCardinalPresentable (i.obj X) κ :=
          h.le_isCardinalPresentable _ (ObjectProperty.ofObj_apply _ X)
        exact preservesColimitsOfShape_of_isCardinalPresentable _ κ J.val
      generates := fun Y => by
        obtain ⟨J, _, hJ, ⟨p⟩⟩ := h.exists_colimitsOfShape Y
        exact .of_colimitPresentation (a := ⟨Cat.of J, hJ⟩) p.toColimitPresentation
          (fun j => .of_mem _ (p.prop_diag_obj j)) }
  exact hE.isDense

/-- If `E` has `κ`-filtered colimits and every object of `E` is a `κ`-filtered colimit of objects
of a small full subcategory `C` of `κ`-presentable objects, then `E ≃ Ind_κ(C)`. -/
theorem toIndCardOfGenerator_isEquivalence [HasCardinalFilteredColimits.{u} E κ] :
    (toIndCardOfGenerator κ i h).IsEquivalence := by
  have := isDense_of_generator κ i h
  have hi (X : C) : IsCardinalPresentable (i.obj X) κ :=
    h.le_isCardinalPresentable _ (ObjectProperty.ofObj_apply _ X)
  have := restrictedYoneda_isCardinalAccessible κ i hi
  refine { essSurj := ⟨fun P => ?_⟩ }
  have : IsCardinalFiltered (CostructuredArrow yoneda P.obj) κ := P.property
  let J := CostructuredArrow yoneda P.obj
  let D : J ⥤ E := CostructuredArrow.proj yoneda P.obj ⋙ i
  have := HasCardinalFilteredColimits.hasColimitsOfShape E κ J
  have := (Presheaf.restrictedYoneda i).preservesColimitsOfShape_of_isCardinalAccessible κ J
  let e : D ⋙ Presheaf.restrictedYoneda i ≅ CostructuredArrow.proj yoneda P.obj ⋙ yoneda :=
    isoWhiskerLeft (CostructuredArrow.proj yoneda P.obj) (restrictedYonedaIso i).symm
  exact ⟨colimit D, ⟨ObjectProperty.isoMk _
    ((isColimitOfPreserves (Presheaf.restrictedYoneda i)
      (colimit.isColimit D)).coconePointsIsoOfNatIso (isColimitTautCocone P.obj) e)⟩⟩

end Recognition

end

end Buffalo.Topos.Envelope
