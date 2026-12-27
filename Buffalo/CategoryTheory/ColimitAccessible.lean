/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import OpenProblems.Buffalo
public import Mathlib.CategoryTheory.Idempotents.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.WideEqualizers
public import Mathlib.CategoryTheory.Presentable.LocallyPresentable
public import Mathlib.CategoryTheory.SingleObj
import Grothendieck.Attr

/-!
# A colimit of small accessible categories that is not accessible (p:colim)

Grothendieck asked whether a small 2-colimit in `Cat` of accessible categories is accessible
(Buffalo lectures, video `4gynb9uTEE4`, 1:31:03). The edition's note on the open problems
(`docs/buffalo-open/article.tex`, p:colim) answers no: a colimit of small idempotent-complete
categories may contain an idempotent that does not split, while accessible categories split
idempotents. This file proves the negation of the special case stated in
`OpenProblems.Buffalo.ColimitOfSmallAccessibleIsAccessible` (strict colimits of small categories,
in `Cat.{0, 0}`).

The note's example is a pushout of the chain `0 < 1 < 2` and the free monoid on one generator over
a free category; the accessibility of the free monoid is not immediate in Mathlib. The same idea
is carried out here with finite chains only: the wide coequaliser of the three functors
`[1] ⥤ [2]` picking the arrows `0 ≤ 1`, `1 ≤ 2` and `0 ≤ 2` identifies the three objects and the
three arrows, so that the image `t` of `0 ≤ 1` satisfies `t ≫ t = t` (since `0 ≤ 2` is the
composite); `t` does not split, as the functor to the monoid `{1, 0}` of `Fin 2` under
multiplication sending `t` to `0` shows. The diagram is the one of the note with the free monoid
replaced by a second copy of the relations; it is not the note's pushout.

## Main results

* `OpenProblems.Buffalo.ColimitAccessible.isCardinalAccessibleCategory_of_wellFoundedGT`: a
  preorder with no infinite strictly ascending chain (for instance a finite one) is a finitely
  accessible category.
* `OpenProblems.Buffalo.ColimitAccessible.isIdempotentComplete_of_isAccessibleCategory`: an
  accessible category (in universe `0`) splits idempotents, since the one-object category of an
  idempotent monoid is `κ`-filtered for every `κ`.
* `OpenProblems.Buffalo.ColimitAccessible.not_isIdempotentComplete_colimit`: the wide coequaliser
  above is not idempotent complete.
* `OpenProblems.Buffalo.not_colimitOfSmallAccessibleIsAccessible`: **p:colim is false**, in the
  special case stated, in universe `0`.

## References

* the Buffalo lectures (1973), video `4gynb9uTEE4` (1:31:03)
* the edition's note on the open problems, `docs/buffalo-open/article.tex`, p:colim
-/

@[expose] public section

universe u v

open CategoryTheory Limits Cardinal

namespace OpenProblems.Buffalo

namespace ColimitAccessible

attribute [local instance] fact_isRegular_aleph0 IsFiltered.nonempty

/-! ## Preorders without infinite ascending chains are accessible -/

section WellFoundedGT

variable {P : Type u} [Preorder P] [WellFoundedGT P]

/-- A filtered diagram in a preorder with no infinite strictly ascending chain reaches its
greatest value. -/
theorem exists_forall_le_obj {J : Type*} [Category* J] [IsFiltered J] (F : J ⥤ P) :
    ∃ j₀ : J, ∀ j, F.obj j ≤ F.obj j₀ := by
  have hne : (Set.range F.obj).Nonempty := ⟨_, Set.mem_range_self (Classical.arbitrary J)⟩
  have hdir : DirectedOn (· ≤ ·) (Set.range F.obj) := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    exact ⟨_, Set.mem_range_self (IsFiltered.max i j),
      leOfHom (F.map (IsFiltered.leftToMax i j)), leOfHom (F.map (IsFiltered.rightToMax i j))⟩
  obtain ⟨m, hm⟩ := ‹WellFoundedGT P›.exists_maximal _ hne
  obtain ⟨⟨j₀, rfl⟩, h⟩ := hdir.maximal_iff_isGreatest.mp hm
  exact ⟨j₀, fun j => h ⟨j, rfl⟩⟩

/-- Filtered colimits exist in such a preorder: the greatest value is the colimit. -/
theorem hasColimitsOfShape_of_isFiltered (J : Type*) [Category* J] [IsFiltered J] :
    HasColimitsOfShape J P :=
  ⟨fun F => by
    obtain ⟨j₀, h⟩ := exists_forall_le_obj F
    exact ⟨⟨{ pt := F.obj j₀, ι := { app j := homOfLE (h j) } },
      { desc s := s.ι.app j₀ }⟩⟩⟩

/-- Every element of such a preorder is finitely presentable. -/
theorem isCardinalPresentable_of_wellFoundedGT (x : P) : IsCardinalPresentable x ℵ₀ :=
  .mk fun J _ _ F c hc => by
    have := isFiltered_of_isCardinalFiltered J ℵ₀
    obtain ⟨j₀, h⟩ := exists_forall_le_obj F
    refine ⟨fun g => ⟨j₀, homOfLE ((leOfHom g).trans
        (leOfHom (hc.desc ⟨F.obj j₀, { app j := homOfLE (h j) }⟩))), by subsingleton⟩,
      fun j _ _ _ => ⟨j, 𝟙 j, by subsingleton⟩⟩

/-- A preorder with no infinite strictly ascending chain (for instance a finite one) is a
finitely accessible category. -/
instance isCardinalAccessibleCategory_of_wellFoundedGT :
    IsCardinalAccessibleCategory.{u} P ℵ₀ where
  hasColimitsOfShape' J _ _ :=
    have := isFiltered_of_isCardinalFiltered J ℵ₀
    hasColimitsOfShape_of_isFiltered J
  exists_generator := by
    refine ⟨.ofObj (fun X : P => X), inferInstance,
      fun _ _ => isCardinalPresentable_of_wellFoundedGT _, fun Y => ?_⟩
    exact ⟨PUnit.{u + 1}, inferInstance, inferInstance, ⟨
      { diag := (Functor.const _).obj Y
        ι := 𝟙 _
        isColimit.desc s := s.ι.app PUnit.unit
        prop_diag_obj _ := ⟨Y⟩ }⟩⟩

instance isAccessibleCategory_of_wellFoundedGT : IsAccessibleCategory.{u} P :=
  ⟨ℵ₀, fact_isRegular_aleph0, inferInstance⟩

end WellFoundedGT

/-! ## Accessible categories split idempotents -/

/-- The one-object category of the monoid `Fin 2` (under multiplication, with the idempotent `0`)
is `κ`-filtered for every `κ`: every diagram has the cocone whose legs are all `0`. -/
instance isCardinalFiltered_singleObj (κ : Cardinal.{0}) [Fact κ.IsRegular] :
    IsCardinalFiltered (SingleObj (Fin 2)) κ where
  nonempty_cocone F _ := ⟨{
    pt := SingleObj.star _
    ι :=
      { app _ := (0 : Fin 2)
        naturality _ _ f := by
          simp only [Functor.const_obj_obj, Functor.const_obj_map, SingleObj.comp_as_mul,
            SingleObj.id_as_one]
          exact (zero_mul (M₀ := Fin 2) _).trans (mul_zero (M₀ := Fin 2) _).symm } }⟩

/-- A morphism of the one-object category of `Fin 2`, as an element of `Fin 2`. -/
def toFin2 {x y : SingleObj (Fin 2)} (f : x ⟶ y) : Fin 2 := f

/-- The functor from the one-object category of `Fin 2` sending `0` to an idempotent `p`. -/
def idempotentFunctor {C : Type u} [Category.{v} C] {X : C} (p : X ⟶ X) (hp : p ≫ p = p) :
    SingleObj (Fin 2) ⥤ C where
  obj _ := X
  map m := if toFin2 m = 0 then p else 𝟙 X
  map_id x := by
    change (if toFin2 (𝟙 x) = 0 then p else 𝟙 X) = 𝟙 X
    rw [show toFin2 (𝟙 x) = 1 from SingleObj.id_as_one (Fin 2) x]
    rfl
  map_comp f g := by
    have key : ∀ a b : Fin 2, (if b * a = 0 then p else 𝟙 X) =
        (if a = 0 then p else 𝟙 X) ≫ (if b = 0 then p else 𝟙 X) := by
      intro a b
      fin_cases a <;> fin_cases b <;> simp [hp]
    exact key f g

/-- The cocone on `idempotentFunctor p` with vertex `X` and leg `p`. -/
def idempotentCocone {C : Type u} [Category.{v} C] {X : C} (p : X ⟶ X) (hp : p ≫ p = p) :
    Cocone (idempotentFunctor p hp) where
  pt := X
  ι :=
    { app _ := p
      naturality _ _ f := by
        change (if toFin2 f = 0 then p else 𝟙 X) ≫ p = p ≫ 𝟙 X
        split_ifs <;> simp [hp] }

/-- A category with colimits of the shape `SingleObj (Fin 2)` splits idempotents: the colimit of
`idempotentFunctor p` is the image of `p`. -/
theorem isIdempotentComplete_of_hasColimitsOfShape {C : Type u} [Category.{v} C]
    [HasColimitsOfShape (SingleObj (Fin 2)) C] : IsIdempotentComplete C := by
  refine ⟨fun X p hp => ?_⟩
  have hι : p ≫ colimit.ι (idempotentFunctor p hp) (SingleObj.star _) =
      colimit.ι (idempotentFunctor p hp) (SingleObj.star _) :=
    colimit.w (idempotentFunctor p hp) (j := SingleObj.star _) (j' := SingleObj.star _)
      (0 : Fin 2)
  refine ⟨colimit (idempotentFunctor p hp), colimit.desc _ (idempotentCocone p hp),
    colimit.ι (idempotentFunctor p hp) (SingleObj.star _), ?_, colimit.ι_desc _ _⟩
  refine colimit.hom_ext fun j => ?_
  refine (colimit.ι_desc_assoc (idempotentCocone p hp) j _).trans ?_
  rw [Category.comp_id]
  exact hι

/-- An accessible category (with morphisms in universe `0`) splits idempotents. -/
theorem isIdempotentComplete_of_isAccessibleCategory {C : Type u} [Category.{0} C]
    [IsAccessibleCategory.{0} C] : IsIdempotentComplete C := by
  obtain ⟨κ, _, _⟩ := IsAccessibleCategory.exists_cardinal C
  have := HasCardinalFilteredColimits.hasColimitsOfShape' C (SingleObj (Fin 2)) (κ := κ)
  exact isIdempotentComplete_of_hasColimitsOfShape

/-! ## The counterexample -/

/-- The three maps `Fin 2 → Fin 3` with images `{0, 1}`, `{1, 2}` and `{0, 2}`. -/
def segmentMap : Fin 3 → Fin 2 → Fin 3 := ![![0, 1], ![1, 2], ![0, 2]]

/-- The three functors `[1] ⥤ [2]` picking the arrows `0 ≤ 1`, `1 ≤ 2` and `0 ≤ 2`. -/
def segment (j : Fin 3) : Fin 2 ⥤ Fin 3 :=
  Monotone.functor (f := segmentMap j) (by
    fin_cases j <;> (unfold Monotone; decide))

/-- The diagram in `Cat`: the three functors `segment j : [1] ⥤ [2]` as a parallel family. -/
def diagram : WalkingParallelFamily (Fin 3) ⥤ Cat.{0, 0} :=
  parallelFamily (fun j => (segment j).toCatHom)

/-- The two categories of the diagram are finite chains, hence accessible. -/
theorem isAccessibleCategory_diagram_obj (i : WalkingParallelFamily (Fin 3)) :
    IsAccessibleCategory.{0} (diagram.obj i) := by
  cases i
  · exact (inferInstance : IsAccessibleCategory.{0} (Fin 2))
  · exact (inferInstance : IsAccessibleCategory.{0} (Fin 3))

/-- The leg of the colimit cocone at the chain `[2]`. -/
noncomputable abbrev ιTwo : Fin 3 ⥤ (colimit diagram : Cat.{0, 0}) :=
  (colimit.ι diagram WalkingParallelFamily.one).toFunctor

theorem segment_comp_ιTwo (j : Fin 3) :
    segment j ⋙ ιTwo = (colimit.ι diagram WalkingParallelFamily.zero).toFunctor := by
  have := congrArg Cat.Hom.toFunctor (colimit.w diagram (WalkingParallelFamily.Hom.line j))
  simp only [diagram, parallelFamily_map_left] at this
  exact this

/-- The functor `[2] ⥤ SingleObj (Fin 2)` sending every non-identity arrow to `0`. -/
def chainToMonoid : Fin 3 ⥤ SingleObj (Fin 2) where
  obj _ := SingleObj.star _
  map {i j} _ := if i = j then (1 : Fin 2) else (0 : Fin 2)
  map_id _ := by simp [SingleObj.id_as_one]
  map_comp {i j k} f g := by
    have hij := leOfHom f
    have hjk := leOfHom g
    rw [SingleObj.comp_as_mul]
    fin_cases i <;> fin_cases j <;> fin_cases k <;> first | rfl | simp at hij hjk

/-- In a one-object category, `eqToHom` is the unit. -/
theorem singleObj_eqToHom {M : Type*} [Monoid M] {x y : SingleObj M} (h : x = y) :
    eqToHom h = (1 : M) := by
  subst h
  rfl

/-- The cocone on `diagram` with vertex `SingleObj (Fin 2)`. -/
noncomputable def monoidCocone : Cocone diagram :=
  (Cotrident.ofπ (Cat.Hom.ofFunctor (C := Cat.of (Fin 3))
      (D := Cat.of (SingleObj (Fin 2))) chainToMonoid) (by
    intro j₁ j₂
    ext1
    refine CategoryTheory.Functor.ext (fun _ => rfl) fun (x y : Fin 2) (f : x ⟶ y) => ?_
    have key : ∀ (j₁ j₂ : Fin 3) (x y : Fin 2), x ≤ y →
        (if segmentMap j₁ x = segmentMap j₁ y then (1 : Fin 2) else 0) =
        (if segmentMap j₂ x = segmentMap j₂ y then (1 : Fin 2) else 0) := by
      unfold segmentMap
      decide
    simp only [Cat.Hom.comp_toFunctor, Functor.toCatHom_toFunctor, Functor.comp_map,
      eqToHom_refl, Category.id_comp, Category.comp_id]
    dsimp only [chainToMonoid, segment, Monotone.functor_obj]
    exact key j₁ j₂ x y (leOfHom f)): Cotrident _)

/-- An abstract form of the computation in the colimit: three objects identified, three arrows
`e₀₁, e₁₂, e₀₂` with `e₀₁ ≫ e₁₂ = e₀₂` identified, give an idempotent. -/
theorem idempotent_of_identified {Q : Type u} [Category.{v} Q] {x₀ x₁ x₂ : Q}
    (h₀₀ : x₀ = x₀) (h₁₀ : x₁ = x₀) (h₂₁ : x₂ = x₁) (e₀₁ : x₀ ⟶ x₁) (e₁₂ : x₁ ⟶ x₂) (e₀₂ : x₀ ⟶ x₂)
    (hcomp : e₀₁ ≫ e₁₂ = e₀₂) (hb : e₁₂ = eqToHom h₁₀ ≫ e₀₁ ≫ eqToHom h₂₁.symm)
    (hh : e₀₂ = eqToHom h₀₀ ≫ e₀₁ ≫ eqToHom h₂₁.symm) :
    (e₀₁ ≫ eqToHom h₁₀) ≫ (e₀₁ ≫ eqToHom h₁₀) = e₀₁ ≫ eqToHom h₁₀ := by
  subst h₁₀ h₂₁
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at hb hh ⊢
  rw [hb] at hcomp
  exact hcomp.trans hh

/-- The colimit of `diagram` is not idempotent complete: the image `t` of `0 ≤ 1` is idempotent,
and it is sent to the non-invertible idempotent `0` of `Fin 2` by the functor to
`SingleObj (Fin 2)`, so it does not split. -/
theorem not_isIdempotentComplete_colimit :
    ¬ IsIdempotentComplete (colimit diagram : Cat.{0, 0}) := by
  intro hQ
  have ha := segment_comp_ιTwo 0
  have hb := segment_comp_ιTwo 1
  have hh := segment_comp_ιTwo 2
  have h₁₀ : ιTwo.obj 1 = ιTwo.obj 0 :=
    (Functor.congr_obj hb 0).trans (Functor.congr_obj ha 0).symm
  have h₂₁ : ιTwo.obj 2 = ιTwo.obj 1 :=
    (Functor.congr_obj hb 1).trans (Functor.congr_obj ha 1).symm
  let u : (0 : Fin 2) ⟶ 1 := homOfLE (by decide)
  let e₀₁ : ιTwo.obj 0 ⟶ ιTwo.obj 1 := ιTwo.map (homOfLE (by decide))
  let e₁₂ : ιTwo.obj 1 ⟶ ιTwo.obj 2 := ιTwo.map (homOfLE (by decide))
  let e₀₂ : ιTwo.obj 0 ⟶ ιTwo.obj 2 := ιTwo.map (homOfLE (by decide))
  have hcomp : e₀₁ ≫ e₁₂ = e₀₂ := by
    simp only [e₀₁, e₁₂, e₀₂, ← Functor.map_comp]
    rfl
  have hb' : e₁₂ = eqToHom h₁₀ ≫ e₀₁ ≫ eqToHom h₂₁.symm :=
    Functor.congr_hom (hb.trans ha.symm) u
  have hh' : e₀₂ = eqToHom rfl ≫ e₀₁ ≫ eqToHom h₂₁.symm :=
    Functor.congr_hom (hh.trans ha.symm) u
  have hidem := idempotent_of_identified rfl h₁₀ h₂₁ e₀₁ e₁₂ e₀₂ hcomp hb' hh'
  obtain ⟨Y, i, e, hie, hei⟩ := hQ.idempotents_split _ _ hidem
  let Φ : (colimit diagram : Cat.{0, 0}) ⥤ SingleObj (Fin 2) :=
    (colimit.desc diagram monoidCocone).toFunctor
  have hΦ : ιTwo ⋙ Φ = chainToMonoid := by
    have := congrArg Cat.Hom.toFunctor (colimit.ι_desc monoidCocone WalkingParallelFamily.one)
    rw [Cat.Hom.comp_toFunctor] at this
    exact this
  have hΦt : toFin2 (Φ.map (e₀₁ ≫ eqToHom h₁₀)) = 0 := by
    have := Functor.congr_hom hΦ (homOfLE (by decide : (0 : Fin 3) ≤ 1))
    simp only [singleObj_eqToHom] at this
    rw [CategoryTheory.Functor.map_comp, eqToHom_map, singleObj_eqToHom]
    change toFin2 ((ιTwo ⋙ Φ).map (homOfLE (by decide : (0 : Fin 3) ≤ 1)) ≫ (1 : Fin 2)) = 0
    rw [this]
    rfl
  have h₁ : toFin2 (Φ.map e) * toFin2 (Φ.map i) = 1 := by
    have := congrArg Φ.map hie
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id] at this
    exact this
  have h₂ : toFin2 (Φ.map i) * toFin2 (Φ.map e) = 0 := by
    have := congrArg Φ.map hei
    rw [CategoryTheory.Functor.map_comp] at this
    exact (congrArg toFin2 this).trans hΦt
  have key : ∀ a b : Fin 2, a * b = 1 → b * a = 0 → False := by decide
  exact key _ _ h₁ h₂

end ColimitAccessible

open ColimitAccessible in
/-- **p:colim is false** (in the special case stated, strict colimits of small categories, in
universe `0`): the wide coequaliser of the three functors `[1] ⥤ [2]` picking the arrows of the
chain is a small colimit of finite chains, which are accessible, and it has an idempotent that
does not split, so it is not accessible. -/
@[buffalo "4gynb9uTEE4-5463"]
theorem not_colimitOfSmallAccessibleIsAccessible : ¬ ColimitOfSmallAccessibleIsAccessible.{0} :=
  fun h => not_isIdempotentComplete_colimit
    (have := h _ diagram isAccessibleCategory_diagram_obj
     isIdempotentComplete_of_isAccessibleCategory)

end OpenProblems.Buffalo
