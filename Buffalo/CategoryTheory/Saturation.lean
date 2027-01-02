/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.PresentedAlgebraic
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
public import Mathlib.Data.Fintype.Lattice
public import Mathlib.SetTheory.Cardinal.Regular
import Grothendieck.Attr

/-!
# The saturation under limits and colimits, and algebraic categories for a small class `D`

## Main results

* `satur`: the transfinite saturation of a family of objects under the limits and colimits with
  shapes in `D`, and `conditionG_iff_satur`: condition (G) of problem three holds if and only if the
  saturation reaches every object;
* `IsDBasic.essentiallySmall`: for a small class `D`, an algebraic category is essentially small;
  `isDAlgebraic_iff_essentiallySmall`: under hypothesis (H) the algebraic categories are the
  essentially small ones;
* `ordinals_not_isDAlgebraic`: the ordered category of the ordinals has nonempty finite meets and
  finite joins; there is at most one transformation between two functors commuting with them, so
  that restriction to the empty family is faithful; but this category is not algebraic.

## References

* the Buffalo lectures on topos theory (1973), video `PqCQM3Pcl6Q`, 9:55:22, and video
  `4gynb9uTEE4`, 2:06:04, 2:08:14
-/

@[expose] public section

universe w t v u

open CategoryTheory Limits Functor

namespace Buffalo.RelativeLimits

noncomputable section

/-! ## Saturation -/

section Saturation

variable (D : ShapeClass.{w, t}) {I : Type w} {R : Type u} [Category.{v} R]

/-- The objects of `P`, the limits of the diagrams in `P` with shape in `D'` and the colimits of the
diagrams in `P` with shape in `D''`. -/
def saturStep (P : ObjectProperty R) : ObjectProperty R :=
  P ⊔ (⨆ i, P.limitsOfShape (D.limShape i)) ⊔ ⨆ i, P.colimitsOfShape (D.colimShape i)

/-- The transfinite saturation of the image of `i`: the objects isomorphic to some `i x`, then at
each step the limits and colimits with shapes in `D`, and the union at the limit ordinals. -/
def satur (i : I → R) (α : Ordinal.{w}) : ObjectProperty R :=
  Ordinal.limitRecOn (motive := fun _ => ObjectProperty R) α (ObjectProperty.ofObj i).isoClosure
    (fun _ P => saturStep D P) (fun α _ P => ⨆ β : Set.Iio α, P β.val β.property)

variable (i : I → R)

theorem satur_zero : satur D i 0 = (ObjectProperty.ofObj i).isoClosure :=
  Ordinal.limitRecOn_zero _ _ _

theorem satur_add_one (α : Ordinal.{w}) : satur D i (α + 1) = saturStep D (satur D i α) :=
  Ordinal.limitRecOn_add_one _ _ _ _

theorem satur_limit (α : Ordinal.{w}) (h : Order.IsSuccLimit α) :
    satur D i α = ⨆ β : Set.Iio α, satur D i β.val :=
  Ordinal.limitRecOn_limit _ _ _ _ h

theorem satur_mono : Monotone (satur D i) := by
  intro α β
  induction β using Ordinal.limitRecOn with
  | zero => exact fun h => (le_antisymm h bot_le) ▸ le_rfl
  | add_one β ih =>
    intro h
    rcases h.lt_or_eq with h | rfl
    · rw [satur_add_one]
      exact (ih (Order.lt_add_one_iff.1 h)).trans (le_sup_left.trans le_sup_left)
    · exact le_rfl
  | limit β hβ ih =>
    intro h
    rcases h.lt_or_eq with h | rfl
    · rw [satur_limit D i β hβ]
      exact le_iSup (fun γ : Set.Iio β => satur D i γ.val) ⟨α, h⟩
    · exact le_rfl

/-- A replete subcategory which contains the image of `i` and is closed under the limits and
colimits of `D` contains the saturation. -/
theorem satur_le {P : ObjectProperty R} [P.IsClosedUnderIsomorphisms] (hI : ∀ x, P (i x))
    (hlim : ∀ k, P.IsClosedUnderLimitsOfShape (D.limShape k))
    (hcolim : ∀ k, P.IsClosedUnderColimitsOfShape (D.colimShape k)) (α : Ordinal.{w}) :
    satur D i α ≤ P := by
  induction α using Ordinal.limitRecOn with
  | zero =>
    rw [satur_zero, ObjectProperty.isoClosure_le_iff]
    rintro _ ⟨x⟩
    exact hI x
  | add_one β ih =>
    rw [satur_add_one]
    refine sup_le (sup_le ih (iSup_le fun k => ?_)) (iSup_le fun k => ?_)
    · have := hlim k
      exact (ObjectProperty.limitsOfShape_monotone _ ih).trans (P.limitsOfShape_le _)
    · have := hcolim k
      exact (ObjectProperty.colimitsOfShape_monotone _ ih).trans (P.colimitsOfShape_le _)
  | limit β hβ ih =>
    rw [satur_limit D i β hβ]
    exact iSup_le fun γ => ih γ.val γ.property

instance satur_isClosedUnderIsomorphisms (α : Ordinal.{w}) :
    (satur D i α).IsClosedUnderIsomorphisms := by
  induction α using Ordinal.limitRecOn with
  | zero =>
    rw [satur_zero]
    infer_instance
  | add_one β ih =>
    rw [satur_add_one, saturStep]
    infer_instance
  | limit β hβ ih =>
    rw [satur_limit D i β hβ]
    refine ⟨fun {X Y} e hX => ?_⟩
    simp only [iSup_apply, iSup_Prop_eq] at hX ⊢
    obtain ⟨γ, hγ⟩ := hX
    have := ih γ.val γ.property
    exact ⟨γ, (satur D i γ.val).prop_of_iso e hγ⟩

variable {D i}

/-- A limit or a colimit of a diagram at the stage `β` is at the stage `β + 1`. -/
theorem satur_of_bound {β : Ordinal.{w}} {X : R}
    (h : (∃ k, (satur D i β).limitsOfShape (D.limShape k) X) ∨
      ∃ k, (satur D i β).colimitsOfShape (D.colimShape k) X) : satur D i (β + 1) X := by
  rw [satur_add_one]
  rcases h with ⟨k, h⟩ | ⟨k, h⟩
  · refine Or.inl (Or.inr ?_)
    simp only [iSup_apply, iSup_Prop_eq]
    exact ⟨k, h⟩
  · refine Or.inr ?_
    simp only [iSup_apply, iSup_Prop_eq]
    exact ⟨k, h⟩

/-- 4gynb9uTEE4-7564 (2:06:04) [prop] Condition (G) (every strictly full subcategory which contains
the image of `I` and is stable under the limits and colimits of `D` is the whole category) holds if
and only if the transfinite saturation of the image of `I` reaches every object. -/
@[buffalo "4gynb9uTEE4-7564"]
theorem conditionG_iff_satur : ConditionG D i ↔ ∀ X, ∃ α : Ordinal.{w}, satur D i α X := by
  constructor
  · intro h
    refine h (fun X => ∃ α : Ordinal.{w}, satur D i α X) ⟨fun e ⟨α, hX⟩ =>
      ⟨α, (satur D i α).prop_of_iso e hX⟩⟩ (fun x => ⟨0, ?_⟩) (fun k => ⟨fun X ⟨p⟩ => ?_⟩)
      (fun k => ⟨fun X ⟨p⟩ => ?_⟩)
    · rw [satur_zero]
      exact ObjectProperty.le_isoClosure _ _ (ObjectProperty.ofObj_apply _ x)
    · choose f hf using p.prop_diag_obj
      exact ⟨_, satur_of_bound (β := ⨆ j, f j) (.inl ⟨k, ⟨.mk p.toLimitPresentation
        fun j => satur_mono D i (Ordinal.le_iSup f j) _ (hf j)⟩⟩)⟩
    · choose f hf using p.prop_diag_obj
      exact ⟨_, satur_of_bound (β := ⨆ j, f j) (.inr ⟨k, ⟨.mk p.toColimitPresentation
        fun j => satur_mono D i (Ordinal.le_iSup f j) _ (hf j)⟩⟩)⟩
  · intro h P _ hI hlim hcolim X
    obtain ⟨α, hα⟩ := h X
    exact satur_le D i hI hlim hcolim α X hα

/-! ## Small classes -/

variable (D i) in
theorem satur_essentiallySmall [LocallySmall.{w} R] (hD : D.IsSmall) (α : Ordinal.{w}) :
    ObjectProperty.EssentiallySmall.{w} (satur D i α) := by
  have := hD.1
  have := hD.2
  induction α using Ordinal.limitRecOn with
  | zero =>
    rw [satur_zero]
    infer_instance
  | add_one β ih =>
    rw [satur_add_one, saturStep]
    have h₁ (k) : ObjectProperty.EssentiallySmall.{w}
        ((satur D i β).limitsOfShape (D.limShape k)) := by
      obtain ⟨Q, _, _, hQ⟩ := ObjectProperty.EssentiallySmall.exists_small_le.{w} (satur D i β)
      exact .of_le ((ObjectProperty.limitsOfShape_monotone _ hQ).trans_eq
        (ObjectProperty.limitsOfShape_isoClosure _ _))
    have h₂ (k) : ObjectProperty.EssentiallySmall.{w}
        ((satur D i β).colimitsOfShape (D.colimShape k)) := by
      obtain ⟨Q, _, _, hQ⟩ := ObjectProperty.EssentiallySmall.exists_small_le.{w} (satur D i β)
      refine .of_le (Q := (Q.strictColimitsOfShape (D.colimShape k)).isoClosure)
        ((ObjectProperty.colimitsOfShape_monotone _ hQ).trans_eq ?_)
      rw [ObjectProperty.colimitsOfShape_isoClosure,
        ObjectProperty.isoClosure_strictColimitsOfShape]
    infer_instance
  | limit β hβ ih =>
    rw [satur_limit D i β hβ]
    have (γ : Set.Iio β) := ih γ.val γ.property
    infer_instance

/-- For a small class `D`, there is a regular cardinal greater than all the shapes. -/
theorem exists_regular (hD : D.IsSmall) : ∃ κ : Cardinal.{w}, κ.IsRegular ∧
    (∀ k, Cardinal.mk (D.limShape k) < κ) ∧ ∀ k, Cardinal.mk (D.colimShape k) < κ := by
  have := hD.1
  have := hD.2
  let f := fun k => Cardinal.mk (D.limShape k)
  let g := fun k => Cardinal.mk (D.colimShape k)
  refine ⟨Order.succ (max Cardinal.aleph0 (max (⨆ k, f k) (⨆ k, g k))),
    Cardinal.isRegular_succ (le_max_left _ _), fun k => Order.lt_succ_iff.2 ?_,
    fun k => Order.lt_succ_iff.2 ?_⟩
  · exact (le_ciSup (Cardinal.bddAbove_of_small (s := Set.range f)) k).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  · exact (le_ciSup (Cardinal.bddAbove_of_small (s := Set.range g)) k).trans
      ((le_max_right _ _).trans (le_max_right _ _))

/-- For a small class `D`, the saturation stops at a small stage: if (G) holds, some stage is the
whole category. -/
theorem ConditionG.exists_satur (hD : D.IsSmall) (h : ConditionG D i) :
    ∃ α : Ordinal.{w}, ∀ X, satur D i α X := by
  obtain ⟨κ, hκ, h₁, h₂⟩ := exists_regular hD
  have hlim : Order.IsSuccLimit κ.ord := Cardinal.isSuccLimit_ord hκ.aleph0_le
  have mem (X : R) : satur D i κ.ord X ↔ ∃ β < κ.ord, satur D i β X := by
    rw [satur_limit D i _ hlim]
    simp
  refine ⟨κ.ord, h _ inferInstance (fun x => ?_) (fun k => ⟨fun X ⟨p⟩ => ?_⟩)
    (fun k => ⟨fun X ⟨p⟩ => ?_⟩)⟩
  · refine satur_mono D i bot_le _ (?_ : satur D i 0 (i x))
    rw [satur_zero]
    exact ObjectProperty.le_isoClosure _ _ (ObjectProperty.ofObj_apply _ x)
  · choose f hf hf' using fun j => (mem _).1 (p.prop_diag_obj j)
    have hs : ⨆ j, f j < κ.ord := Ordinal.iSup_lt_of_lt_cof (by rw [hκ.cof_ord]; exact h₁ k) hf
    exact (mem X).2 ⟨_, hlim.add_one_lt hs, satur_of_bound (β := ⨆ j, f j) (.inl ⟨k,
      ⟨.mk p.toLimitPresentation fun j => satur_mono D i (Ordinal.le_iSup f j) _ (hf' j)⟩⟩)⟩
  · choose f hf hf' using fun j => (mem _).1 (p.prop_diag_obj j)
    have hs : ⨆ j, f j < κ.ord := Ordinal.iSup_lt_of_lt_cof (by rw [hκ.cof_ord]; exact h₂ k) hf
    exact (mem X).2 ⟨_, hlim.add_one_lt hs, satur_of_bound (β := ⨆ j, f j) (.inr ⟨k,
      ⟨.mk p.toColimitPresentation fun j => satur_mono D i (Ordinal.le_iSup f j) _ (hf' j)⟩⟩)⟩

/-- For a small class `D`, a locally small category satisfying (G) is essentially small. -/
theorem ConditionG.essentiallySmall [LocallySmall.{w} R] (hD : D.IsSmall)
    (h : ConditionG D i) : EssentiallySmall.{w} R := by
  obtain ⟨α, hα⟩ := h.exists_satur hD
  have := satur_essentiallySmall D i hD α
  rw [essentiallySmall_iff_objectPropertyEssentiallySmall_top]
  exact .of_le (Q := satur D i α) fun X _ => hα X

end Saturation

/-- 4gynb9uTEE4-7694 (2:08:14) [prop] If `D'` and `D''` are small and if the problems one and two
are solvable (hypothesis (H)), the algebraic objects of `Cat_D` are exactly the essentially small
ones. The implication from algebraic to essentially small needs no hypothesis (H). -/
@[buffalo "4gynb9uTEE4-7694"]
theorem isDAlgebraic_iff_essentiallySmall {D : ShapeClass.{v, t}} (hD : D.IsSmall)
    (hH : HypothesisH.{v, t, v, u} D) (R : Type u) [Category.{v} R] [HasDLimits D R] :
    IsDAlgebraic D R ↔ EssentiallySmall.{v} R := by
  constructor
  · rintro ⟨I, i, hi⟩
    exact (hi.conditionG D).essentiallySmall hD
  · intro _
    have e := (equivSmallModel.{v} R).symm
    have : HasDLimits D (SmallModel.{v} R) := ⟨fun k =>
      have := HasDLimits.hasLimitsOfShape (D := D) (C := R) k
      Adjunction.hasLimitsOfShape_of_equivalence e.functor, fun k =>
      have := HasDLimits.hasColimitsOfShape (D := D) (C := R) k
      Adjunction.hasColimitsOfShape_of_equivalence e.functor⟩
    exact ⟨_, _, isDBasic_of_small hD hH.hasRules e⟩

/-! ## The ordinals -/

/-- The class of the finite meets and joins: `D'` the nonempty finite categories, `D''` the finite
categories. -/
def ShapeClass.finiteMeetsJoins : ShapeClass.{w, w + 1} where
  LimIndex := Σ (J : Type w) (_ : SmallCategory J), PLift (Finite J ∧ Nonempty J)
  limShape i := i.1
  limCat i := i.2.1
  ColimIndex := Σ (J : Type w) (_ : SmallCategory J), PLift (Finite J)
  colimShape i := i.1
  colimCat i := i.2.1

instance (k : ShapeClass.finiteMeetsJoins.{w}.LimIndex) :
    Finite (ShapeClass.finiteMeetsJoins.{w}.limShape k) :=
  k.2.2.down.1

instance (k : ShapeClass.finiteMeetsJoins.{w}.LimIndex) :
    Nonempty (ShapeClass.finiteMeetsJoins.{w}.limShape k) :=
  k.2.2.down.2

instance (k : ShapeClass.finiteMeetsJoins.{w}.ColimIndex) :
    Finite (ShapeClass.finiteMeetsJoins.{w}.colimShape k) :=
  k.2.2.down

/-- The ordered category of the ordinals of the universe, with small sets of arrows. -/
structure Ordinals : Type (w + 1) where
  /-- The ordinal under an object. -/
  val : Ordinal.{w}

namespace Ordinals

instance : Category.{w} Ordinals.{w} where
  Hom x y := ULift.{w} (PLift (x.val ≤ y.val))
  id x := ⟨⟨le_rfl⟩⟩
  comp f g := ⟨⟨f.down.down.trans g.down.down⟩⟩

theorem le_of_hom {x y : Ordinals.{w}} (f : x ⟶ y) : x.val ≤ y.val :=
  f.down.down

/-- The arrow given by an inequality. -/
def homOf {x y : Ordinals.{w}} (h : x.val ≤ y.val) : x ⟶ y :=
  ⟨⟨h⟩⟩

instance (x y : Ordinals.{w}) : Subsingleton (x ⟶ y) :=
  ⟨fun ⟨⟨_⟩⟩ ⟨⟨_⟩⟩ => rfl⟩

variable {J : Type w} [SmallCategory J] (F : J ⥤ Ordinals.{w})

/-- The least value of a diagram is its limit. -/
def limitConeOfMin (j₀ : J) (h : ∀ j, (F.obj j₀).val ≤ (F.obj j).val) : LimitCone F where
  cone := { pt := F.obj j₀, π := { app := fun j => homOf (h j) } }
  isLimit := { lift := fun s => s.π.app j₀ }

/-- The greatest value of a diagram is its colimit. -/
def colimitCoconeOfMax (j₀ : J) (h : ∀ j, (F.obj j).val ≤ (F.obj j₀).val) : ColimitCocone F where
  cocone := { pt := F.obj j₀, ι := { app := fun j => homOf (h j) } }
  isColimit := { desc := fun s => s.ι.app j₀ }

/-- The colimit of the empty diagram is `0`. -/
def colimitCoconeOfEmpty [IsEmpty J] : ColimitCocone F where
  cocone := { pt := ⟨0⟩, ι := { app := fun j => isEmptyElim j } }
  isColimit := { desc := fun _ => homOf bot_le }

instance hasDLimits : HasDLimits ShapeClass.finiteMeetsJoins.{w} Ordinals.{w} where
  hasLimitsOfShape k := ⟨fun F => by
    obtain ⟨j₀, h⟩ := Finite.exists_min fun j => (F.obj j).val
    exact ⟨⟨limitConeOfMin F j₀ h⟩⟩⟩
  hasColimitsOfShape k := ⟨fun F => by
    rcases isEmpty_or_nonempty (ShapeClass.finiteMeetsJoins.{w}.colimShape k) with _ | _
    · exact ⟨⟨colimitCoconeOfEmpty F⟩⟩
    · obtain ⟨j₀, h⟩ := Finite.exists_max fun j => (F.obj j).val
      exact ⟨⟨colimitCoconeOfMax F j₀ h⟩⟩⟩

theorem eq_of_iso {x y : Ordinals.{w}} (e : x ≅ y) : x = y :=
  congrArg Ordinals.mk (le_antisymm (le_of_hom e.hom) (le_of_hom e.inv))

/-- Between two functors commuting with finite meets there is at most one transformation. -/
theorem subsingleton_hom {C : Type u} [Category.{v} C] (r r' : Ordinals.{w} ⥤ C)
    (h : IsDFunctor ShapeClass.finiteMeetsJoins.{w} r') : Subsingleton (r ⟶ r') := by
  have := h.1 ⟨Discrete (ULift.{w} WalkingPair), inferInstance, ⟨inferInstance, inferInstance⟩⟩
  have : PreservesLimitsOfShape (Discrete (ULift.{w} WalkingPair)) r' := this
  have : PreservesLimitsOfShape (Discrete WalkingPair) r' :=
    preservesLimitsOfShape_of_equiv (Discrete.equivalence Equiv.ulift) r'
  refine ⟨fun a b => NatTrans.ext (funext fun x => ?_)⟩
  have hx : IsLimit (BinaryFan.mk (𝟙 x) (𝟙 x)) :=
    BinaryFan.IsLimit.mk _ (fun f _ => f) (fun _ _ => Subsingleton.elim _ _)
      (fun _ _ => Subsingleton.elim _ _) (fun _ _ _ _ _ => Subsingleton.elim _ _)
  obtain ⟨l, h₁, h₂⟩ := BinaryFan.IsLimit.lift'
    (isLimitMapConeBinaryFanEquiv r' (𝟙 x) (𝟙 x) (isLimitOfPreserves r' hx)) (a.app x) (b.app x)
  rw [← h₁, ← h₂]
  rfl

theorem not_conditionG {I : Type w} (i : I → Ordinals.{w}) :
    ¬ ConditionG ShapeClass.finiteMeetsJoins.{w} i := by
  intro h
  have key := h (fun X => X = ⟨0⟩ ∨ ∃ x, X = i x)
    ⟨fun e hX => eq_of_iso e ▸ hX⟩ (fun x => .inr ⟨x, rfl⟩)
    (fun k => ⟨fun X ⟨p⟩ => by
      obtain ⟨j₀, hj⟩ := Finite.exists_min fun j => (p.diag.obj j).val
      have hX : X = p.diag.obj j₀ :=
        eq_of_iso (p.isLimit.conePointUniqueUpToIso (limitConeOfMin p.diag j₀ hj).isLimit)
      exact hX ▸ p.prop_diag_obj j₀⟩)
    (fun k => ⟨fun X ⟨p⟩ => by
      rcases isEmpty_or_nonempty (ShapeClass.finiteMeetsJoins.{w}.colimShape k) with _ | _
      · exact .inl (eq_of_iso
          (p.isColimit.coconePointUniqueUpToIso (colimitCoconeOfEmpty p.diag).isColimit))
      · obtain ⟨j₀, hj⟩ := Finite.exists_max fun j => (p.diag.obj j).val
        have hX : X = p.diag.obj j₀ := eq_of_iso
          (p.isColimit.coconePointUniqueUpToIso (colimitCoconeOfMax p.diag j₀ hj).isColimit)
        exact hX ▸ p.prop_diag_obj j₀⟩)
    ⟨(⨆ x, (i x).val) + 1⟩
  rcases key with h | ⟨x, h⟩
  · exact (Order.succ_ne_bot (⨆ x, (i x).val)) (congrArg val h)
  · have h' : (⨆ x, (i x).val) + 1 = (i x).val := congrArg val h
    exact absurd (Ordinal.le_iSup (fun x => (i x).val) x) (h' ▸ (lt_add_one _).not_ge)

end Ordinals

/-- PqCQM3Pcl6Q-35722 (9:55:22) [cex] Let `R` be the ordered category of the
ordinals below the first ordinal outside the universe, `D'` the nonempty finite meets and `D''` the
finite joins. Then `R` has these limits and colimits, there is at most one transformation between
two functors commuting with them, so that the empty family satisfies the faithfulness condition;
but `R` is not algebraic, for any small base. (The lecture expects this without proving it; the
proof is by condition (G).) -/
@[buffalo "PqCQM3Pcl6Q-35722"]
theorem ordinals_not_isDAlgebraic :
    HasDLimits ShapeClass.finiteMeetsJoins.{w} Ordinals.{w} ∧
    (∀ (C : Type (w + 1)) [Category.{w} C] (r r' : Ordinals.{w} ⥤ C),
      IsDFunctor ShapeClass.finiteMeetsJoins.{w} r →
      IsDFunctor ShapeClass.finiteMeetsJoins.{w} r' → Subsingleton (r ⟶ r')) ∧
    ¬ IsDAlgebraic ShapeClass.finiteMeetsJoins.{w} Ordinals.{w} :=
  ⟨inferInstance, fun _ _ r r' _ h => Ordinals.subsingleton_hom r r' h,
    fun ⟨_, i, hi⟩ => Ordinals.not_conditionG i (hi.conditionG _)⟩

end

end Buffalo.RelativeLimits
