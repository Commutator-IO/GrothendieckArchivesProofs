/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.EnvelopeChange
public import Buffalo.CategoryTheory.TheoryOfGroups
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers
public import Mathlib.GroupTheory.Abelianization.Defs
import Grothendieck.Attr

/-!
# Groups with an additional arrow, in the categories of `Cat_D`

Let `D` be a class of limits and colimits which contains the finite products. Under hypothesis (H)
there is a category `R` of `Cat_D` which represents the groups: the `D`-functors `R ⥤ C` are the
groups of `C`, for every `C` in `Cat_D`. An object of `R` is then a construction which
associates to every group of a category of `Cat_D` an object of this category, and which commutes
with the `D`-functors. For two such constructions `a` and `b`, the groups `G` with an additional
arrow `a(G) ⟶ b(G)` are represented by the category obtained from `R` by adjunction of an arrow. We
write out the two examples of the lectures: an arrow `G^ab ⟶ G × G`, where `D` also contains the
coequalisers, and an arrow `G³ ⟶ G⁴`.

A group of `C` is given here by the functor on the opposite of the finitely generated free groups
which it defines (`Buffalo.TheoryOfGroups.Models`, equivalent to `Grp C` by
`Buffalo.TheoryOfGroups.eval_isEquivalence`): the values at the free groups with one, two, three
and four generators are `G`, `G²`, `G³` and `G⁴`.

## Main definitions

* `WithArrow Φ Ψ`: the category of the objects `X` with an arrow `Φ X ⟶ Ψ X`;
* `abelianized`: the coequaliser `G^ab` of the two arrows `xyz` and `yxz` from `G³` to `G`.

## Main results

* `IsArrowAdjunction.isEquivalence`: the `D`-functors on a category obtained by adjunction of an
  arrow are the `D`-functors with an additional arrow;
* `exists_represents_groups`: under (H), the groups are represented in `Cat_D`;
* `exists_represents_groupWithArrow`, `exists_represents_groupWithArrow'`: the two examples.

## References

* the Buffalo lectures on topos theory (1973), video `PqCQM3Pcl6Q`, 9:02:23
-/

@[expose] public section

universe w t v u v₁ v₂ u₁ u₂

open CategoryTheory Limits Functor Opposite

namespace Buffalo.RelativeLimits

noncomputable section

/-! ## Objects with an additional arrow -/

section WithArrow

variable {M : Type u₁} [Category.{v₁} M] {C : Type u} [Category.{v} C]

/-- The objects `X` of `M` with an arrow `Φ X ⟶ Ψ X` of `C`. -/
structure WithArrow (Φ Ψ : M ⥤ C) where
  /-- The object. -/
  obj : M
  /-- The additional arrow. -/
  arrow : Φ.obj obj ⟶ Ψ.obj obj

variable {Φ Ψ : M ⥤ C}

/-- The arrows of `M` compatible with the additional arrows. -/
@[ext]
structure WithArrow.Hom (X Y : WithArrow Φ Ψ) where
  /-- The arrow of `M`. -/
  hom : X.obj ⟶ Y.obj
  /-- The compatibility. -/
  w : Φ.map hom ≫ Y.arrow = X.arrow ≫ Ψ.map hom

instance : Category (WithArrow Φ Ψ) where
  Hom := WithArrow.Hom
  id X := ⟨𝟙 _, by simp⟩
  comp f g := ⟨f.hom ≫ g.hom, by
    rw [Functor.map_comp, Functor.map_comp, Category.assoc, g.w, ← Category.assoc, f.w,
      Category.assoc]⟩
  id_comp _ := WithArrow.Hom.ext (Category.id_comp _)
  comp_id _ := WithArrow.Hom.ext (Category.comp_id _)
  assoc _ _ _ := WithArrow.Hom.ext (Category.assoc _ _ _)

theorem WithArrow.hom_ext {X Y : WithArrow Φ Ψ} {f g : X ⟶ Y} (h : f.hom = g.hom) : f = g :=
  WithArrow.Hom.ext h

/-- An isomorphism of `M` compatible with the additional arrows. -/
def WithArrow.isoMk {X Y : WithArrow Φ Ψ} (e : X.obj ≅ Y.obj)
    (h : Φ.map e.hom ≫ Y.arrow = X.arrow ≫ Ψ.map e.hom) : X ≅ Y where
  hom := ⟨e.hom, h⟩
  inv := ⟨e.inv, by
    rw [← cancel_epi (Φ.map e.hom), ← Category.assoc, ← Φ.map_comp, e.hom_inv_id, ← Category.assoc,
      h, Category.assoc, ← Ψ.map_comp, e.hom_inv_id]
    simp⟩
  hom_inv_id := WithArrow.hom_ext e.hom_inv_id
  inv_hom_id := WithArrow.hom_ext e.inv_hom_id

variable {M' : Type u₂} [Category.{v₂} M'] {Φ' Ψ' : M' ⥤ C}

/-- Change of the category `M`. -/
def WithArrow.map (E : M ⥤ M') (α : Φ ≅ E ⋙ Φ') (β : Ψ ≅ E ⋙ Ψ') :
    WithArrow Φ Ψ ⥤ WithArrow Φ' Ψ' where
  obj X := ⟨E.obj X.obj, α.inv.app _ ≫ X.arrow ≫ β.hom.app _⟩
  map {X Y} f := ⟨E.map f.hom, by
    have h₁ := α.inv.naturality f.hom
    have h₂ := β.hom.naturality f.hom
    dsimp at h₁ h₂ ⊢
    rw [← Category.assoc, h₁, Category.assoc, ← Category.assoc (Φ.map f.hom), f.w, Category.assoc,
      h₂, Category.assoc, Category.assoc]⟩
  map_id X := WithArrow.hom_ext (E.map_id _)
  map_comp f g := WithArrow.hom_ext (E.map_comp _ _)

theorem WithArrow.map_isEquivalence (E : M ⥤ M') [E.IsEquivalence] (α : Φ ≅ E ⋙ Φ')
    (β : Ψ ≅ E ⋙ Ψ') : (WithArrow.map E α β).IsEquivalence where
  faithful := ⟨fun h => WithArrow.hom_ext (E.map_injective (congrArg WithArrow.Hom.hom h))⟩
  full := ⟨fun {X Y} g => by
    obtain ⟨(g : E.obj X.obj ⟶ E.obj Y.obj), w⟩ := g
    obtain ⟨f, rfl⟩ := E.map_surjective g
    refine ⟨⟨f, ?_⟩, rfl⟩
    have h : Φ'.map (E.map f) ≫ α.inv.app Y.obj ≫ Y.arrow ≫ β.hom.app Y.obj =
      (α.inv.app X.obj ≫ X.arrow ≫ β.hom.app X.obj) ≫ Ψ'.map (E.map f) := w
    have h₁ := α.inv.naturality f
    have h₂ := β.hom.naturality f
    dsimp only [Functor.comp_obj, Functor.comp_map] at h₁ h₂
    rw [← Category.assoc, h₁, Category.assoc, Category.assoc, Category.assoc, ← h₂,
      cancel_epi, ← Category.assoc, ← Category.assoc, cancel_mono] at h
    exact h⟩
  essSurj := ⟨fun Y => by
    let e := E.objObjPreimageIso Y.obj
    refine ⟨⟨E.objPreimage Y.obj, α.hom.app _ ≫ Φ'.map e.hom ≫ Y.arrow ≫ Ψ'.map e.inv ≫
      β.inv.app _⟩, ⟨WithArrow.isoMk e ?_⟩⟩
    change _ = (α.inv.app _ ≫ (α.hom.app _ ≫ Φ'.map e.hom ≫ Y.arrow ≫ Ψ'.map e.inv ≫
      β.inv.app _) ≫ β.hom.app _) ≫ Ψ'.map e.hom
    simp [← Ψ'.map_comp]
    rfl⟩

end WithArrow

/-! ## Adjunction of an arrow -/

section Adjunction

variable (D : ShapeClass.{w, t}) {R : Type u} [Category.{v} R]

/-- The value at an object, on the `D`-functors. -/
abbrev evalAt (C : Type u) [Category.{v} C] (a : R) : DFunctor D R C ⥤ C :=
  ObjectProperty.ι _ ⋙ (evaluation R C).obj a

variable {D} {R' : Type u} [Category.{v} R'] {a b : R} {F : R ⥤ R'} {γ : F.obj a ⟶ F.obj b}

/-- A `D`-functor on `R'` gives a `D`-functor on `R` with an additional arrow. -/
def restrictArrow (hF : IsDFunctor D F) (γ : F.obj a ⟶ F.obj b) (C : Type u) [Category.{v} C] :
    DFunctor D R' C ⥤ WithArrow (evalAt D C a) (evalAt D C b) where
  obj r := ⟨⟨F ⋙ r.obj, hF.comp D r.property⟩, r.obj.map γ⟩
  map τ := ⟨ObjectProperty.homMk (whiskerLeft F τ.hom), (τ.hom.naturality γ).symm⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- If `R'` is obtained from `R` by adjunction of an arrow `γ : F a ⟶ F b`, then the `D`-functors
`r : R' ⥤ C` are the `D`-functors `ψ : R ⥤ C` with an arrow `ψ a ⟶ ψ b`. -/
theorem IsArrowAdjunction.isEquivalence
    (h : IsArrowAdjunction D (fun _ : PUnit.{w + 1} => a) (fun _ => b) F fun _ => γ)
    (C : Type u) [Category.{v} C] [HasDLimits D C] :
    (restrictArrow h.isDFunctor γ C).IsEquivalence where
  faithful := ⟨fun {r r' τ τ'} e => ObjectProperty.hom_ext _
    (h.injective C r.obj r'.obj r.property r'.property
      (congrArg (fun f : (restrictArrow h.isDFunctor γ C).obj r ⟶
        (restrictArrow h.isDFunctor γ C).obj r' => f.hom.hom) e))⟩
  full := ⟨fun {r r'} σ => by
    obtain ⟨τ, hτ⟩ := h.surjective C r.obj r'.obj σ.hom.hom r.property r'.property
      fun _ => σ.w.symm
    exact ⟨ObjectProperty.homMk τ, WithArrow.hom_ext (ObjectProperty.hom_ext _ hτ)⟩⟩
  essSurj := ⟨fun X => by
    obtain ⟨r, e, hr, he⟩ := h.exists_lift C X.obj.obj (fun _ => X.arrow) X.obj.property
    exact ⟨⟨r, hr⟩, ⟨WithArrow.isoMk (ObjectProperty.isoMk _ e) (he PUnit.unit).symm⟩⟩⟩

end Adjunction

/-! ## The groups -/

section Groups

open TheoryOfGroups
open scoped commutatorElement

instance : EssentiallySmall.{0} FreeGrpᵒᵖ := by
  have : EssentiallySmall.{0} FreeGrp := by
    rw [essentiallySmall_iff]
    refine ⟨?_, inferInstance⟩
    refine small_of_surjective (f := fun n : ℕ => toSkeleton (F (Fin n))) fun y => ?_
    obtain ⟨b, rfl⟩ := Quotient.mk_surjective y
    obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin b.gen
    let g := FreeGroup.freeGroupCongr e
    exact ⟨n, Quotient.sound ⟨{
      hom := g.symm.toMonoidHom
      inv := g.toMonoidHom
      hom_inv_id := MonoidHom.ext g.apply_symm_apply
      inv_hom_id := MonoidHom.ext g.symm_apply_apply }⟩⟩
  infer_instance

instance (n : ℕ) : HasColimitsOfShape (Discrete (Fin n)) FreeGrp := ⟨fun K => by
  let k (i : Fin n) : FreeGrp := K.obj ⟨i⟩
  let S := Σ i : Fin n, (k i).gen
  have (i : Fin n) : Finite (k i).gen := (k i).finite
  have : Finite S := inferInstanceAs (Finite (Σ i : Fin n, (k i).gen))
  let p (i : Fin n) : k i ⟶ F S := ofGen fun x => FreeGroup.of ⟨i, x⟩
  let v (s : Cocone K) (x : S) : FreeGroup s.pt.gen := toHom (s.ι.app ⟨x.1⟩) (FreeGroup.of x.2)
  refine ⟨⟨⟨⟨F S, Discrete.natTrans fun i => p i.as⟩, ⟨fun s => ofGen (v s), fun s ⟨i⟩ => ?_,
    fun s m hm => hom_ext fun ⟨i, x⟩ => ?_⟩⟩⟩⟩
  · refine hom_ext fun x => ?_
    have h₁ := congrArg (toHom (ofGen (v s))) (toHom_ofGen (fun x => FreeGroup.of (⟨i, x⟩ : S)) x)
    exact h₁.trans (toHom_ofGen (v s) ⟨i, x⟩)
  · have h₁ := congrArg (toHom m) (toHom_ofGen (fun x => FreeGroup.of (⟨i, x⟩ : S)) x)
    have h₂ := congrArg (fun f => toHom f (FreeGroup.of x)) (hm ⟨i⟩)
    exact (h₁.symm.trans h₂).trans (toHom_ofGen (v s) ⟨i, x⟩).symm⟩

instance (n : ℕ) : HasLimitsOfShape (Discrete (Fin n)) FreeGrpᵒᵖ :=
  have : HasColimitsOfShape (Discrete (Fin n))ᵒᵖ FreeGrp :=
    hasColimitsOfShape_of_equivalence (Discrete.opposite (Fin n)).symm
  hasLimitsOfShape_op_of_hasColimitsOfShape

variable {D : ShapeClass.{0, t}} (a : ℕ → D.LimIndex)
  (ha : ∀ n, Nonempty (D.limShape (a n) ≌ Discrete (Fin n)))

/-- The class of the finite products, in `D`. -/
abbrev prods : ShapeClass.{0, 0} := D.sub a (PEmpty.elim : PEmpty.{1} → D.ColimIndex)

include ha

theorem isDFunctor_prods_iff {A : Type u₁} [Category.{v₁} A] {C : Type u₂} [Category.{v₂} C]
    (G : A ⥤ C) : IsDFunctor (prods a) G ↔ PreservesFiniteProducts G := by
  constructor
  · intro h
    exact ⟨fun n => have := h.1 n; preservesLimitsOfShape_of_equiv (ha n).some G⟩
  · intro h
    exact ⟨fun n => preservesLimitsOfShape_of_equiv (ha n).some.symm G, fun k => k.elim⟩

/-- Under (H), if `D` contains the finite products, the theory of groups is represented in `Cat_D`:
there is a category `R` of `Cat_D` and a functor `j` from the opposite of the finitely generated
free groups to `R`, such that the `D`-functors `R ⥤ C` are by restriction the functors
`FreeGrpᵒᵖ ⥤ C` which commute with finite products, that is, the groups of `C`. -/
theorem exists_represents_groups (hH : HypothesisH.{0, t, 0, 1} D) :
    ∃ (R : Type 1) (_ : Category.{0} R) (j : FreeGrpᵒᵖ ⥤ R),
      IsRelativeEnvelope (prods a) D j ∧ IsDAlgebraic D R := by
  have hR : HasDLimits (prods a) FreeGrpᵒᵖ :=
    ⟨fun n => hasLimitsOfShape_of_equivalence (ha n).some.symm, fun k => k.elim⟩
  obtain ⟨R, _, j, hj, h⟩ := exists_isRelativeEnvelope_of_small (R := FreeGrpᵒᵖ) a
    (PEmpty.elim : PEmpty.{1} → D.ColimIndex) hH.hasRules (equivSmallModel.{0} FreeGrpᵒᵖ).symm
  exact ⟨R, _, j, hj, _, _, h⟩

omit ha in
/-- The restriction along the universal group, from the `D`-functors `R ⥤ C` to the groups
of `C`. -/
def toModels (ha : ∀ n, Nonempty (D.limShape (a n) ≌ Discrete (Fin n))) {R : Type 1}
    [Category.{0} R] {j : FreeGrpᵒᵖ ⥤ R} (hj : IsRelativeEnvelope (prods a) D j) (C : Type 1)
    [Category.{0} C] : DFunctor D R C ⥤ Models C where
  obj r := ⟨j ⋙ r.obj, (isDFunctor_prods_iff a ha _).1
    (hj.isDFunctor.comp _ ⟨fun n => r.property.1 (a n), fun k => k.elim⟩)⟩
  map τ := ObjectProperty.homMk (whiskerLeft j τ.hom)
  map_id _ := rfl
  map_comp _ _ := rfl

theorem toModels_isEquivalence {R : Type 1} [Category.{0} R] {j : FreeGrpᵒᵖ ⥤ R}
    (hj : IsRelativeEnvelope (prods a) D j) (C : Type 1) [Category.{0} C] [HasDLimits D C] :
    (toModels a ha hj C).IsEquivalence where
  faithful := ⟨fun {r r' _ _} e => ObjectProperty.hom_ext _
    ((hj.bijective C r.obj r'.obj r.property r'.property).1
      (congrArg (fun f : (toModels a ha hj C).obj r ⟶ (toModels a ha hj C).obj r' => f.hom) e))⟩
  full := ⟨fun {r r'} σ => by
    obtain ⟨τ, hτ⟩ := (hj.bijective C r.obj r'.obj r.property r'.property).2 σ.hom
    exact ⟨ObjectProperty.homMk τ, ObjectProperty.hom_ext _ hτ⟩⟩
  essSurj := ⟨fun P => by
    obtain ⟨r, hr, ⟨e⟩⟩ := hj.exists_lift C P.obj ((isDFunctor_prods_iff a ha _).2 P.property)
    exact ⟨⟨r, hr⟩, ⟨ObjectProperty.isoMk _ e⟩⟩⟩

omit ha in
/-- The power `G^α` of a group `G`, for a finite set `α`. -/
abbrev power (C : Type 1) [Category.{0} C] (α : Type) [Finite α] : Models C ⥤ C :=
  ObjectProperty.ι _ ⋙ (evaluation _ C).obj (op (F α))

omit ha in
/-- The arrow `G^β ⟶ G` defined by a word. -/
def wordHom (C : Type 1) [Category.{0} C] {β : Type} [Finite β] (w : FreeGroup β) :
    power C β ⟶ power C Unit :=
  whiskerLeft _ ((evaluation _ C).map (hat (b := F β) w).op)

omit ha in
/-- The word `xyz`. -/
def xyz : FreeGroup (Fin 3) := .of 0 * .of 1 * .of 2

omit ha in
/-- The word `yxz`. -/
def yxz : FreeGroup (Fin 3) := .of 1 * .of 0 * .of 2

omit ha in
/-- The largest abelian quotient `G^ab`: the coequaliser of the two arrows `xyz` and `yxz` from `G³`
to `G`. For sets see `abelianization_iff`. -/
abbrev abelianized (C : Type 1) [Category.{0} C] [HasCoequalizers C] : Models C ⥤ C :=
  coequalizer (wordHom C xyz) (wordHom C yxz)

omit ha in
/-- For an ordinary group `G`, a map `f : G → Y` coequalises `xyz` and `yxz` if and only if it is
constant on the classes modulo the commutator subgroup: the coequaliser is `G/[G, G]`. -/
theorem abelianization_iff {G : Type*} [Group G] {Y : Type*} (f : G → Y) :
    (∀ x y z : G, f (x * y * z) = f (y * x * z)) ↔
      ∃ g : Group.Abelianization G → Y, ∀ x, f x = g (Group.Abelianization.of x) := by
  constructor
  · intro h
    have key (c : G) (hc : c ∈ commutator G) : ∀ x, f (c * x) = f x := by
      rw [commutator_eq_closure] at hc
      induction hc using Subgroup.closure_induction with
      | mem c hc =>
        obtain ⟨x, y, rfl⟩ := hc
        intro z
        have := h x y (x⁻¹ * y⁻¹ * z)
        rwa [show x * y * (x⁻¹ * y⁻¹ * z) = ⁅x, y⁆ * z by simp [commutatorElement_def, mul_assoc],
          show y * x * (x⁻¹ * y⁻¹ * z) = z by group] at this
      | one => simp
      | mul x y _ _ hx hy => intro z; rw [mul_assoc, hx, hy]
      | inv x _ hx => intro z; rw [← hx, mul_inv_cancel_left]
    refine ⟨Quotient.lift f fun x y hxy => ?_, fun _ => rfl⟩
    have h₁ : x⁻¹ * y ∈ commutator G := QuotientGroup.leftRel_apply.1 hxy
    have h₂ : y * x⁻¹ ∈ commutator G := by
      have := (inferInstance : (commutator G).Normal).conj_mem _ h₁ x
      rwa [show x * (x⁻¹ * y) * x⁻¹ = y * x⁻¹ by group] at this
    have := key _ h₂ x
    rwa [inv_mul_cancel_right, eq_comm] at this
  · rintro ⟨g, hg⟩ x y z
    rw [hg, hg, map_mul, map_mul, map_mul, map_mul, mul_comm (Group.Abelianization.of x)]

/-- A construction on groups given by an object `x` of the category `R` which represents them: its
value at the group defined by `r : R ⥤ C` is `r x`. -/
def IsGivenBy (ha : ∀ n, Nonempty (D.limShape (a n) ≌ Discrete (Fin n))) {R : Type 1}
    [Category.{0} R] {j : FreeGrpᵒᵖ ⥤ R} (hj : IsRelativeEnvelope (prods a) D j) (x : R)
    {C : Type 1} [Category.{0} C] (Φ : Models C ⥤ C) : Prop :=
  Nonempty (evalAt D C x ≅ toModels a ha hj C ⋙ Φ)

theorem isGivenBy_power {R : Type 1} [Category.{0} R] {j : FreeGrpᵒᵖ ⥤ R}
    (hj : IsRelativeEnvelope (prods a) D j) (α : Type) [Finite α] (C : Type 1) [Category.{0} C] :
    IsGivenBy a ha hj (j.obj (op (F α))) (power C α) :=
  ⟨NatIso.ofComponents (fun _ => Iso.refl _) (fun _ =>
    (Category.comp_id _).trans (Category.id_comp _).symm)⟩

theorem isGivenBy_abelianized {R : Type 1} [Category.{0} R] [HasCoequalizers R]
    {j : FreeGrpᵒᵖ ⥤ R} (hj : IsRelativeEnvelope (prods a) D j) (C : Type 1) [Category.{0} C]
    [HasCoequalizers C] {k : D.ColimIndex} (hk : D.colimShape k ≌ WalkingParallelPair) :
    IsGivenBy a ha hj (coequalizer (j.map (hat (b := F (Fin 3)) xyz).op)
      (j.map (hat (b := F (Fin 3)) yxz).op)) (abelianized C) := by
  let E : R ⥤ DFunctor D R C ⥤ C := (ObjectProperty.ι _).flip
  let W := (whiskeringLeft _ _ C).obj (toModels a ha hj C)
  have : PreservesColimitsOfShape WalkingParallelPair E := ⟨fun {K} =>
    preservesColimit_of_evaluation _ _ fun r =>
      have := r.property.2 k
      have : PreservesColimitsOfShape WalkingParallelPair r.obj :=
        preservesColimitsOfShape_of_equiv hk r.obj
      inferInstanceAs (PreservesColimit K r.obj)⟩
  have : PreservesColimitsOfShape WalkingParallelPair W := inferInstance
  have e₁ := PreservesCoequalizer.iso E (j.map (hat (b := F (Fin 3)) xyz).op)
    (j.map (hat (b := F (Fin 3)) yxz).op)
  have e₂ := PreservesCoequalizer.iso W (wordHom C xyz) (wordHom C yxz)
  exact ⟨e₁.symm ≪≫ e₂⟩

/-- The groups with an additional arrow `Φ G ⟶ Ψ G`, for two constructions given by objects of the
category which represents the groups, are represented by the adjunction of an arrow. -/
theorem represents_of_isGivenBy (hH : HypothesisH.{0, t, 0, 1} D) {R : Type 1} [Category.{0} R]
    {j : FreeGrpᵒᵖ ⥤ R} (hj : IsRelativeEnvelope (prods a) D j) (x y : R) :
    ∃ (R' : Type 1) (_ : Category.{0} R') (i : FreeGrpᵒᵖ ⥤ R'), HasDLimits D R' ∧
      ∀ (C : Type 1) [Category.{0} C] [HasDLimits D C] (Φ Ψ : Models C ⥤ C),
        IsGivenBy a ha hj x Φ → IsGivenBy a ha hj y Ψ →
          ∃ K : DFunctor D R' C ⥤ WithArrow Φ Ψ, K.IsEquivalence ∧
            ∀ r, Nonempty ((K.obj r).obj.obj ≅ i ⋙ r.obj) := by
  have := hj.hasDLimits
  obtain ⟨R', _, F, γ, h⟩ := hH.arrowAdjunction R PUnit (fun _ => x) (fun _ => y)
  refine ⟨R', _, j ⋙ F, h.hasDLimits, fun C _ _ Φ Ψ ⟨α⟩ ⟨β⟩ => ?_⟩
  have h₁ := IsArrowAdjunction.isEquivalence (γ := γ PUnit.unit) h C
  have := toModels_isEquivalence a ha hj C
  have h₂ := WithArrow.map_isEquivalence (toModels a ha hj C) α β
  exact ⟨restrictArrow h.isDFunctor (γ PUnit.unit) C ⋙ WithArrow.map _ α β, inferInstance,
    fun r => ⟨Iso.refl _⟩⟩

/-- PqCQM3Pcl6Q-32543 (9:02:23) [ex] The groups `G` with an additional arrow `G^ab ⟶ G × G`. Let `D`
be a class which contains the finite products and the coequalisers, and which satisfies
hypothesis (H). There are a category `R'` of `Cat_D` and a group `i` of `R'` such that, for every
category `C` of `Cat_D`, the `D`-functors `r : R' ⥤ C` are the groups `G` of `C` with an arrow
`G^ab ⟶ G × G`, the group being `r(i)`. (Here the categories of `Cat_D` have their sets of arrows
in `Type` and their class of objects in `Type 1`.) -/
@[buffalo "PqCQM3Pcl6Q-32543"]
theorem exists_represents_groupWithArrow (hH : HypothesisH.{0, t, 0, 1} D) {k : D.ColimIndex}
    (hk : D.colimShape k ≌ WalkingParallelPair) :
    ∃ (R' : Type 1) (_ : Category.{0} R') (i : FreeGrpᵒᵖ ⥤ R'), HasDLimits D R' ∧
      ∀ (C : Type 1) [Category.{0} C] [HasDLimits D C] [HasCoequalizers C],
        ∃ K : DFunctor D R' C ⥤ WithArrow (abelianized C) (power C (Fin 2)), K.IsEquivalence ∧
          ∀ r, Nonempty ((K.obj r).obj.obj ≅ i ⋙ r.obj) := by
  obtain ⟨R, _, j, hj, -⟩ := exists_represents_groups a ha hH
  have : HasCoequalizers R :=
    have := hj.hasDLimits.hasColimitsOfShape k
    hasColimitsOfShape_of_equivalence hk
  obtain ⟨R', _, i, h, h'⟩ := represents_of_isGivenBy a ha hH hj _ _
  exact ⟨R', _, i, h, fun C _ _ _ =>
    h' C _ _ (isGivenBy_abelianized a ha hj C hk) (isGivenBy_power a ha hj (Fin 2) C)⟩

/-- PqCQM3Pcl6Q-32543 (9:02:23) [ex] The groups `G` with an additional arrow `G³ ⟶ G⁴`: under (H),
for a class `D` which contains the finite products, they are represented in `Cat_D`. -/
@[buffalo "PqCQM3Pcl6Q-32543"]
theorem exists_represents_groupWithArrow' (hH : HypothesisH.{0, t, 0, 1} D) :
    ∃ (R' : Type 1) (_ : Category.{0} R') (i : FreeGrpᵒᵖ ⥤ R'), HasDLimits D R' ∧
      ∀ (C : Type 1) [Category.{0} C] [HasDLimits D C],
        ∃ K : DFunctor D R' C ⥤ WithArrow (power C (Fin 3)) (power C (Fin 4)), K.IsEquivalence ∧
          ∀ r, Nonempty ((K.obj r).obj.obj ≅ i ⋙ r.obj) := by
  obtain ⟨R, _, j, hj, -⟩ := exists_represents_groups a ha hH
  obtain ⟨R', _, i, h, h'⟩ := represents_of_isGivenBy a ha hH hj _ _
  exact ⟨R', _, i, h, fun C _ _ =>
    h' C _ _ (isGivenBy_power a ha hj (Fin 3) C) (isGivenBy_power a ha hj (Fin 4) C)⟩

end Groups

end

end Buffalo.RelativeLimits
