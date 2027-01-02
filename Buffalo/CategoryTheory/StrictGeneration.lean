/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.CocontinuousExtension
public import Buffalo.CategoryTheory.ToposPart06b
import Grothendieck.Attr

/-!
# Buffalo, topos theory: strict generation and reflective subcategories of `Ĉ`

A functor `i : C ⥤ E` is strictly generating (Mathlib `Functor.IsDense`) if and only if
`X ↦ Hom(i(-), X)` is a fully faithful functor `E ⥤ Ĉ`, for any `i`, fully faithful or not. We
deduce the converse halves of the entries 4gynb9uTEE4-20626, -21008 and -21139 of
`docs/buffalo-topos/index.tex`, and the statement 4gynb9uTEE4-20819.

## References

* the Buffalo lectures on topos theory (1973), video `4gynb9uTEE4`, 5:43:46–5:52:19
* [SGA 4], exposés I and II
-/

@[expose] public section

universe w v v₁ v₂ v₃ u u₁ u₂ u₃

open CategoryTheory Limits Opposite Functor

namespace Buffalo.Topos.Envelope

noncomputable section

section Dense

variable {C : Type u₁} [Category.{v₁} C] {E : Type u₂} [Category.{v₂} E] (i : C ⥤ E)

/-- If `X ↦ Hom(i(-), X)` is fully faithful, `i` is strictly generating. -/
theorem isDense_of_restrictedYoneda [(Presheaf.restrictedYoneda i).Full]
    [(Presheaf.restrictedYoneda i).Faithful] : i.IsDense where
  isDenseAt X := by
    let r := Presheaf.restrictedYoneda i
    let φ (s : Cocone (CostructuredArrow.proj i X ⋙ i)) : r.obj X ⟶ r.obj s.pt :=
      { app := fun c => ↾fun g => s.ι.app (CostructuredArrow.mk (Y := c.unop) g)
        naturality := fun c d h => by
          ext g
          let f : CostructuredArrow.mk (S := i) (Y := d.unop) (i.map h.unop ≫ g) ⟶
              CostructuredArrow.mk (S := i) (Y := c.unop) g := CostructuredArrow.homMk h.unop rfl
          have := s.w f
          exact this.symm }
    have h (s) (g : CostructuredArrow i X) : g.hom ≫ r.preimage (φ s) = s.ι.app g :=
      ConcreteCategory.congr_hom (NatTrans.congr_app (r.map_preimage (φ s)) (op g.left))
        g.hom
    exact ⟨{ desc := fun s => r.preimage (φ s)
             fac := fun s g => by simpa using h s g
             uniq := fun s m hm => by
              apply r.map_injective
              rw [r.map_preimage]
              ext c g
              have : g ≫ m = s.ι.app (CostructuredArrow.mk (Y := c.unop) g) := by
                simpa using hm (CostructuredArrow.mk (Y := c.unop) g)
              exact this }⟩

/-- 4gynb9uTEE4-20626 (5:43:46) [prop] For any functor `i : C ⥤ E`, the maps
`colim_{(Y, u) ∈ C/X} i(Y) → X` are isomorphisms (`i` is strictly generating) if and only if
`E ⥤ Ĉ`, `X ↦ Hom(i(-), X)`, is fully faithful. -/
@[buffalo "4gynb9uTEE4-20626"]
theorem isDense_iff : i.IsDense ↔
    (Presheaf.restrictedYoneda i).Full ∧ (Presheaf.restrictedYoneda i).Faithful :=
  ⟨fun _ => ⟨inferInstance, inferInstance⟩, fun ⟨_, _⟩ => isDense_of_restrictedYoneda i⟩

/-- If `C ⥤ E` is strictly generating, so is any full subcategory of `E` whose objects are the
images of the objects of `C`. -/
theorem isDense_ofObj [i.IsDense] : (ObjectProperty.ofObj i.obj).ι.IsDense := by
  let P := ObjectProperty.ofObj i.obj
  let q : C ⥤ P.FullSubcategory := P.lift i (fun X => ObjectProperty.ofObj_apply _ X)
  have hf : (Presheaf.restrictedYoneda P.ι).Faithful := ⟨fun {X Y f g} h => by
    apply (Presheaf.restrictedYoneda i).map_injective
    ext c u
    exact ConcreteCategory.congr_hom (NatTrans.congr_app h (op (q.obj c.unop))) u⟩
  have hF : (Presheaf.restrictedYoneda P.ι).Full := ⟨fun {X Y} φ => by
    let ψ : (Presheaf.restrictedYoneda i).obj X ⟶ (Presheaf.restrictedYoneda i).obj Y :=
      whiskerLeft q.op φ
    refine ⟨(Presheaf.restrictedYoneda i).preimage ψ, ?_⟩
    have h := (Presheaf.restrictedYoneda i).map_preimage ψ
    ext ⟨Z, hZ⟩ u
    obtain ⟨c⟩ := hZ
    exact ConcreteCategory.congr_hom (NatTrans.congr_app h (op c)) u⟩
  exact isDense_of_restrictedYoneda P.ι

universe t in
/-- 4gynb9uTEE4-20819 (5:46:59) [prop] (the converse half) Let `i` be fully faithful, and suppose
that `E` has fibre products and that the strictly epimorphic families of `E` are universal (stable
under base change). If every object is the target of a strictly epimorphic family
`i(Y_α) ⟶ X`, then `i` is strictly generating. -/
@[buffalo "4gynb9uTEE4-20819"]
theorem isDense_of_effectiveEpiFamily [i.Full] [i.Faithful] [HasPullbacks E]
    (hU : ∀ {B : E} {ι : Type t} (Z : ι → E) (π : ∀ a, Z a ⟶ B), EffectiveEpiFamily Z π →
      ∀ {B' : E} (f : B' ⟶ B),
        EffectiveEpiFamily (fun a => pullback (π a) f) (fun a => pullback.snd (π a) f))
    (h : ∀ X : E, ∃ (ι : Type t) (Y : ι → C) (e : ∀ a, i.obj (Y a) ⟶ X),
      EffectiveEpiFamily (fun a => i.obj (Y a)) e) : i.IsDense where
  isDenseAt X := by
    -- the arrows `i(W) ⟶ Z` are jointly epimorphic
    have hZ {Z T : E} {a b : Z ⟶ T} (hab : ∀ (W : C) (w : i.obj W ⟶ Z), w ≫ a = w ≫ b) :
        a = b := by
      obtain ⟨ι, Y, e, _⟩ := h Z
      exact EffectiveEpiFamily.hom_ext _ e _ _ (fun α => hab _ _)
    obtain ⟨ι, Y, e, he⟩ := h X
    let σ (s : Cocone (CostructuredArrow.proj i X ⋙ i)) {W : C} (g : i.obj W ⟶ X) :
        i.obj W ⟶ s.pt := s.ι.app (CostructuredArrow.mk g)
    have hσ (s) {W W' : C} (g : i.obj W ⟶ X) (v : i.obj W' ⟶ i.obj W) :
        v ≫ σ s g = σ s (v ≫ g) := by
      obtain ⟨v, rfl⟩ := i.map_surjective v
      let f : CostructuredArrow.mk (S := i) (Y := W') (i.map v ≫ g) ⟶
        CostructuredArrow.mk (S := i) (Y := W) g := CostructuredArrow.homMk v rfl
      exact s.w f
    have hc (s) {Z : E} (α β : ι) (a : Z ⟶ i.obj (Y α)) (b : Z ⟶ i.obj (Y β))
        (hab : a ≫ e α = b ≫ e β) : a ≫ σ s (e α) = b ≫ σ s (e β) :=
      hZ (fun W w => by
        rw [← Category.assoc, ← Category.assoc, hσ, hσ, Category.assoc, Category.assoc, hab])
    let m (s : Cocone (CostructuredArrow.proj i X ⋙ i)) : X ⟶ s.pt :=
      EffectiveEpiFamily.desc _ e (fun α => σ s (e α)) (hc s)
    have hm (s) (α) : e α ≫ m s = σ s (e α) := EffectiveEpiFamily.fac _ e _ _ α
    have hfac (s) {W : C} (g : i.obj W ⟶ X) : g ≫ m s = σ s g := by
      have := hU _ e he g
      refine EffectiveEpiFamily.hom_ext _ (fun α => pullback.snd (e α) g) _ _ (fun α => hZ ?_)
      intro W' w
      have h₁ : (w ≫ pullback.snd (e α) g) ≫ g = (w ≫ pullback.fst (e α) g) ≫ e α := by
        rw [Category.assoc, Category.assoc, pullback.condition]
      calc w ≫ pullback.snd (e α) g ≫ g ≫ m s
          = ((w ≫ pullback.snd (e α) g) ≫ g) ≫ m s := by simp
        _ = (w ≫ pullback.fst (e α) g) ≫ σ s (e α) := by rw [h₁, Category.assoc, hm]
        _ = w ≫ pullback.snd (e α) g ≫ σ s g := by rw [hσ, ← h₁, ← hσ, Category.assoc]
    exact ⟨{ desc := m
             fac := fun s g => Eq.trans (by simp) (hfac s g.hom)
             uniq := fun s m' hm' => EffectiveEpiFamily.hom_ext _ e _ _ (fun α => by
              rw [hm]
              simpa using hm' (CostructuredArrow.mk (e α))) }⟩

end Dense

/-! ## Localization and reflective subcategories -/

/-- If a functor with a right adjoint `R` is a localization, `R` is fully faithful. -/
theorem fullyFaithful_of_isLocalization {A : Type u₁} [Category.{v₁} A] {B : Type u₂}
    [Category.{v₂} B] {L : A ⥤ B} {R : B ⥤ A} (adj : L ⊣ R) (W : MorphismProperty A)
    [L.IsLocalization W] : R.Full ∧ R.Faithful := by
  let s : 𝟭 B ⟶ R ⋙ L := Localization.liftNatTrans L W L (L ⋙ R ⋙ L) (𝟭 B) (R ⋙ L)
    (whiskerRight adj.unit L)
  have hs (X : A) : s.app (L.obj X) = L.map (adj.unit.app X) := by
    simp [s, Localization.liftNatTrans_app, Localization.Lifting.iso]
  have h₁ : s ≫ adj.counit = 𝟙 _ := Localization.natTrans_ext L W (fun X => by simp [hs])
  have h₂ : adj.counit ≫ s = 𝟙 _ := Localization.natTrans_ext L W (fun X => by
    have h := s.naturality (adj.counit.app (L.obj X))
    have h' : s.app (L.obj (R.obj (L.obj X))) = L.map (adj.unit.app (R.obj (L.obj X))) := hs _
    dsimp at h ⊢
    rw [h, h', ← L.map_comp, adj.right_triangle_components]
    exact L.map_id _)
  have : IsIso adj.counit := ⟨s, h₂, h₁⟩
  let h := adj.fullyFaithfulROfIsIsoCounit
  exact ⟨h.full, h.faithful⟩

section Small

variable {C : Type u} [SmallCategory C] {E : Type u₁} [Category.{u} E]

/-- 4gynb9uTEE4-21008 (5:50:08) [prop] If `E` has small colimits and `C` is small, `i : C ⥤ E`
extends to `i_! : Ĉ ⥤ E`, left adjoint to `E ⥤ Ĉ` (`exists_presheaf_extension`), and `i` is strictly
generating if and only if `i_!` makes `E` a category of fractions of `Ĉ`. -/
@[buffalo "4gynb9uTEE4-21008"]
theorem isDense_iff_isLocalization (i : C ⥤ E) {L : (Cᵒᵖ ⥤ Type u) ⥤ E}
    (adj : L ⊣ Presheaf.restrictedYoneda i) :
    i.IsDense ↔ L.IsLocalization ((MorphismProperty.isomorphisms E).inverseImage L) := by
  constructor
  · intro _
    exact adj.isLocalization
  · intro _
    obtain ⟨_, _⟩ := fullyFaithful_of_isLocalization adj
      ((MorphismProperty.isomorphisms E).inverseImage L)
    exact isDense_of_restrictedYoneda i

/-- If `j : E ⥤ Ĉ` has a left adjoint `l`, then `j` is `X ↦ Hom(l(-), X)`. -/
def restrictedYonedaCompIso {j : E ⥤ Cᵒᵖ ⥤ Type u} {l : (Cᵒᵖ ⥤ Type u) ⥤ E} (adj : l ⊣ j) :
    Presheaf.restrictedYoneda (yoneda ⋙ l) ≅ j :=
  NatIso.ofComponents (fun Y => NatIso.ofComponents (fun X =>
    Equiv.toIso ((adj.homEquiv (yoneda.obj X.unop) Y).trans yonedaEquiv))
    (fun {X X'} f => by
      ext g
      change yonedaEquiv (adj.homEquiv _ _ (l.map (yoneda.map f.unop) ≫ g)) =
        (j.obj Y).map f (yonedaEquiv (adj.homEquiv _ _ g))
      rw [adj.homEquiv_naturality_left]
      exact (yonedaEquiv_naturality (F := j.obj Y) _ f.unop).symm))
    (fun {Y Y'} g => by
      ext X h
      change yonedaEquiv (adj.homEquiv _ _ (h ≫ g)) =
        (j.map g).app X (yonedaEquiv (adj.homEquiv _ _ h))
      rw [adj.homEquiv_naturality_right, yonedaEquiv_comp])

/-- If `E` is a reflective full subcategory of `Ĉ`, the functor `C ⥤ E` is strictly generating. -/
theorem isDense_of_reflective {j : E ⥤ Cᵒᵖ ⥤ Type u} [j.Full] [j.Faithful]
    {l : (Cᵒᵖ ⥤ Type u) ⥤ E} (adj : l ⊣ j) : (yoneda ⋙ l).IsDense := by
  have := Functor.Full.of_iso (restrictedYonedaCompIso adj).symm
  have := Functor.Faithful.of_iso (restrictedYonedaCompIso adj).symm
  exact isDense_of_restrictedYoneda _

theorem restrictedYoneda_isRightAdjoint {j : E ⥤ Cᵒᵖ ⥤ Type u} {l : (Cᵒᵖ ⥤ Type u) ⥤ E}
    (adj : l ⊣ j) : (Presheaf.restrictedYoneda (yoneda ⋙ l)).IsRightAdjoint :=
  ⟨l, ⟨adj.ofNatIsoRight (restrictedYonedaCompIso adj).symm⟩⟩

variable (E) in
/-- 4gynb9uTEE4-21139 (5:52:19) [thm] A category `E` (with small `Hom`s) has small colimits and a
small strictly generating full subcategory if and only if it is equivalent to a reflective full
subcategory of some `Ĉ`, `C` small. -/
@[buffalo "4gynb9uTEE4-21139"]
theorem hasColimits_and_dense_iff_reflective :
    (HasColimitsOfSize.{u, u} E ∧ ∃ P : ObjectProperty E, ObjectProperty.Small.{u} P ∧
      P.ι.IsDense) ↔
    ∃ (C : Type u) (_ : SmallCategory C) (j : E ⥤ Cᵒᵖ ⥤ Type u),
      j.Full ∧ j.Faithful ∧ j.IsRightAdjoint := by
  constructor
  · rintro ⟨_, P, hP, _⟩
    have : Small.{u} P.FullSubcategory := inferInstance
    have : EssentiallySmall.{u} P.FullSubcategory := essentiallySmall_of_small_of_locallySmall _
    let i : SmallModel.{u} P.FullSubcategory ⥤ E :=
      (equivSmallModel P.FullSubcategory).inverse ⋙ P.ι
    obtain ⟨L, -, ⟨adj⟩⟩ := exists_presheaf_extension i
    exact ⟨_, _, Presheaf.restrictedYoneda i, inferInstance, inferInstance, ⟨L, ⟨adj⟩⟩⟩
  · rintro ⟨C, _, j, _, _, _⟩
    let _ : Reflective j := ⟨_, Adjunction.ofIsRightAdjoint j⟩
    have := isDense_of_reflective (Adjunction.ofIsRightAdjoint j)
    have h : ObjectProperty.Small.{u} (ObjectProperty.ofObj (yoneda ⋙ j.leftAdjoint).obj) :=
      inferInstance
    exact ⟨hasColimits_of_reflective j, _, h, isDense_ofObj (yoneda ⋙ j.leftAdjoint)⟩

end Small

end

end Buffalo.Topos.Envelope
