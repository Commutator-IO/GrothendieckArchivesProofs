/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.TransfiniteFunctors
public import Buffalo.CategoryTheory.ChainStages
import Grothendieck.Attr

/-!
# Problem three for a small class of limits and colimits

Let `D` be a small class of limits and colimits, let `R` be a category of `Cat_D` and `i : I → R` a
small family of objects. We prove that `i` is basic, that is, that `R` is obtained from the envelope
of the set `I` by a transfinite sequence of steps, if and only if condition (G) holds: every
strictly full subcategory of `R` which contains the image of `i` and is stable under the limits and
colimits with shapes in `D` is `R` itself. The set `I` is not enlarged. The free constructions which
are used exist, `D` being small (`hasRules_of_small`); hypothesis (H) is not needed.

It follows that the product of a small family of algebraic theories with bases `I α` is algebraic
with base `∐ I α`, and that the 2-limit of a small connected diagram of algebraic theories with base
`I` is algebraic with base `I`.

The sequence is indexed by a regular cardinal greater than the shapes of `D`. Its steps adjoin
alternately the arrows of `R` between the objects already constructed, and the equalities which
hold in `R`.

## Main results

* `isDBasic_iff_conditionG`: the equivalence above;
* `isDBasic_iff_conditionG_of_isSmall`, `exists_twoSum_isDBasic_of_isSmall`,
  `exists_isTwoColimit_isDBasic_of_isSmall`: the same three statements without hypothesis (H);
* `exists_twoSum_isDBasic`: the product of a small family of algebraic theories;
* `exists_isTwoColimit_isDBasic`: the 2-limit of algebraic theories with a common base.

## References

* the companion article on problem three, `docs/problem-three/article.tex`, §4
* the Buffalo lectures on topos theory (1973), video `4gynb9uTEE4`, 1:57:30, 2:03:54, and video
  `PqCQM3Pcl6Q`, 9:12:18
-/

@[expose] public section

universe w t v u u₁ v₁

open CategoryTheory Limits Functor
open Buffalo.Topos.Envelope

namespace Buffalo.RelativeLimits

noncomputable section

/-! ## Passage to the vertex -/

section Transfer

variable {R : Type u} [Category.{v} R] {X Y Z : Slice R}

theorem Slice.map_func (n : Y ⟶ Z) {x y : Y.cat} (g : x ⟶ y) :
    Z.fn.map ((Slice.func n).map g) = n.iso.hom.app x ≫ Y.fn.map g ≫ n.iso.inv.app y := by
  have h : Z.fn.map ((Slice.func n).map g) ≫ n.iso.hom.app y = n.iso.hom.app x ≫ Y.fn.map g :=
    n.iso.hom.naturality g
  rw [← Category.assoc, ← h, Category.assoc]
  exact ((congrArg (_ ≫ ·) (n.iso.hom_inv_id_app y)).trans (Category.comp_id _)).symm

theorem LiftsArrows.transfer {m : X ⟶ Y} (hm : LiftsArrows m) (n : Y ⟶ Z) (p : X ⟶ Z)
    (hp : m ≫ n = p) (x y : X.cat)
    (h₁ : (Slice.func n).obj ((Slice.func m).obj x) = (Slice.func p).obj x)
    (h₂ : (Slice.func p).obj y = (Slice.func n).obj ((Slice.func m).obj y))
    (u : Z.fn.obj ((Slice.func p).obj x) ⟶ Z.fn.obj ((Slice.func p).obj y)) :
    ∃ g : (Slice.func m).obj x ⟶ (Slice.func m).obj y,
      Z.fn.map ((Slice.func n).map g) = Z.fn.map (eqToHom h₁) ≫ u ≫ Z.fn.map (eqToHom h₂) := by
  subst hp
  let mx := (Slice.func m).obj x
  let my := (Slice.func m).obj y
  let u₀ : Z.fn.obj ((Slice.func n).obj mx) ⟶ Z.fn.obj ((Slice.func n).obj my) := u
  let a : Z.fn.obj ((Slice.func n).obj mx) ≅ Y.fn.obj mx := n.iso.app mx
  let b : Z.fn.obj ((Slice.func n).obj my) ≅ Y.fn.obj my := n.iso.app my
  let a' : Y.fn.obj mx ≅ X.fn.obj x := m.iso.app x
  let b' : Y.fn.obj my ≅ X.fn.obj y := m.iso.app y
  obtain ⟨g, hg⟩ := hm x y (a'.inv ≫ a.inv ≫ u₀ ≫ b.hom ≫ b'.hom)
  refine ⟨g, (Slice.map_func n g).trans ?_⟩
  have h₃ : a.hom ≫ Y.fn.map g ≫ b.inv = u₀ := by
    have hg' : Y.fn.map g = a'.hom ≫ (a'.inv ≫ a.inv ≫ u₀ ≫ b.hom ≫ b'.hom) ≫ b'.inv := hg
    rw [hg']
    simp
  refine h₃.trans ?_
  change u₀ = Z.fn.map (𝟙 _) ≫ u₀ ≫ Z.fn.map (𝟙 _)
  rw [Z.fn.map_id, Z.fn.map_id, Category.id_comp, Category.comp_id]

theorem Identifies.transfer {m : X ⟶ Y} (hm : Identifies m) (p : X ⟶ Z) (x y : X.cat)
    (f g : x ⟶ y) (h : Z.fn.map ((Slice.func p).map f) = Z.fn.map ((Slice.func p).map g)) :
    (Slice.func m).map f = (Slice.func m).map g := by
  refine hm x y f g ?_
  rw [Slice.map_func, Slice.map_func] at h
  let a := p.iso.app x
  let b := p.iso.app y
  have h' : a.hom ≫ X.fn.map f ≫ b.inv = a.hom ≫ X.fn.map g ≫ b.inv := h
  rwa [cancel_epi, cancel_mono] at h'

end Transfer

/-! ## The chain -/

section Chain

variable {J : Type v} [LinearOrder J] {D : ShapeClass.{v, t}} {R : Type (v + 1)} [Category.{v} R]
  {I : Type v}

/-- The conditions on the value at `j`, in terms of the values at the `k < j`. The function `τ`
prescribes the kind of the steps. -/
structure StageCond [OrderBot J] [SuccOrder J] (D : ShapeClass.{v, t}) (i : I → R) (τ : J → Bool)
    (j : J) (F : Set.Iio j ⥤ Slice R) (c : Cocone F) : Prop where
  good : IsGood D c.pt
  isDFunctor (k : Set.Iio j) : IsDFunctor D (Slice.func (c.ι.app k))
  base : j = ⊥ → ∃ b : Discrete I ⥤ c.pt.cat, IsEnvelope D b ∧
    Nonempty (b ⋙ c.pt.fn ≅ Discrete.functor i)
  step (k : Set.Iio j) : Order.succ k.val = j → IsStep D (Slice.func (c.ι.app k)) ∧
    (τ k.val = true → LiftsArrows (c.ι.app k)) ∧ (τ k.val = false → Identifies (c.ι.app k))
  limit : Order.IsSuccLimit j → IsBicolimitD D (F ⋙ Slice.forget) c.pt.cat
    (coconeFunctor (F ⋙ Slice.forget) (Slice.forget.mapCocone c))

variable [OrderBot J] [SuccOrder J] (hD : D.IsSmall)
  [HasDLimits D R] (i : I → R) (τ : J → Bool)

include hD

open TransfiniteFunctors in
theorem exists_stageCond_of_isSmall (j : J) (F : Set.Iio j ⥤ Slice R)
    (h : ∀ k (hk : k < j), StageCond D i τ k (lt (resIio hk F)) (top (resIio hk F))) :
    ∃ c, StageCond D i τ j F c := by
  have hG : HasSmallRules.{t, v, v + 1} D := hasRules_of_small.{v, t, v + 1} hD
  by_cases hj : j = ⊥
  · subst hj
    obtain ⟨S, _, b, hb, hS, -⟩ := exists_isEnvelope.{v, t, v + 1} hD (Discrete I)
    have := hb.hasDLimits
    obtain ⟨r, hr, ⟨e⟩⟩ := hb.exists_lift R (Discrete.functor i)
    refine ⟨⟨⟨Cat.of S, r⟩, ⟨fun k => (not_lt_bot k.property).elim,
      fun k => (not_lt_bot k.property).elim⟩⟩, ⟨‹_›, hr, hS⟩,
      fun k => (not_lt_bot k.property).elim, fun _ => ⟨b, hb, ⟨e⟩⟩,
      fun k => (not_lt_bot k.property).elim, fun hl => (hl.not_isMin isMin_bot).elim⟩
  by_cases hl : Order.IsSuccLimit j
  · obtain ⟨c, h₁, h₂, h₃⟩ := exists_limit_stage_of_isSmall hD F fun k => (h k.val k.property).good
    exact ⟨c, h₁, h₂, fun e => (hj e).elim, fun k hk => by
      have := hl.succ_lt k.property
      exact (this.ne hk).elim, fun _ => h₃⟩
  · obtain ⟨k, hk, rfl⟩ : ∃ k, ¬ IsMax k ∧ Order.succ k = j :=
      Order.not_isSuccPrelimit_iff_succ_eq.1 fun h =>
        hl ⟨fun hm => hj hm.eq_bot, h⟩
    have hk' : k < Order.succ k := Order.lt_succ_of_not_isMax hk
    let k₀ : Set.Iio (Order.succ k) := ⟨k, hk'⟩
    obtain ⟨Y, m, h₁, h₂, h₃, h₄, h₅⟩ : ∃ (Y : Slice R) (m : F.obj k₀ ⟶ Y), IsGood D Y ∧
        IsDFunctor D (Slice.func m) ∧ IsStep D (Slice.func m) ∧
          (τ k = true → LiftsArrows m) ∧ (τ k = false → Identifies m) := by
      cases hτ : τ k with
      | true =>
        obtain ⟨Y, m, h₁, h₂, h₃, h₄⟩ := exists_step_map_of_rules hG (h k hk').good
        exact ⟨Y, m, h₁, h₂, h₃, fun _ => h₄, by simp⟩
      | false =>
        obtain ⟨Y, m, h₁, h₂, h₃, h₄⟩ := exists_step_eq_of_rules hG (h k hk').good
        exact ⟨Y, m, h₁, h₂, h₃, by simp, fun _ => h₄⟩
    have hle (l : Set.Iio (Order.succ k)) : l ≤ k₀ :=
      (Order.lt_succ_iff_of_not_isMax hk).1 l.property
    let c : Cocone F :=
      { pt := Y
        ι :=
          { app := fun l => F.map (homOfLE (hle l)) ≫ m
            naturality := fun l l' f => by
              refine Eq.trans ?_ (Category.comp_id _).symm
              refine (Category.assoc _ _ _).symm.trans ?_
              rw [← F.map_comp]
              rfl } }
    have hc : c.ι.app k₀ = m := (congrArg (· ≫ m) (F.map_id k₀)).trans (Category.id_comp m)
    refine ⟨c, h₁, fun l => ?_, fun e => (hj e).elim, fun l hl => ?_, fun h => (hl h).elim⟩
    · obtain hl | hl := (hle l).lt_or_eq
      · exact ((h k hk').isDFunctor ⟨l.val, hl⟩).comp D h₂
      · subst hl
        rw [hc]
        exact h₂
    · obtain rfl : l = k₀ := Subtype.ext
        ((Order.succ_eq_succ_iff_of_not_isMax (fun h => (h.succ_le.trans_lt
          (lt_of_lt_of_eq l.property hl.symm)).false) hk).1 hl)
      rw [hc]
      exact ⟨h₃, h₄, h₅⟩

/-- The theorem, for an index with the required properties. -/
theorem isDBasic_of_index_of_isSmall [OrderTop J] [WellFoundedLT J] (hJ : Order.IsSuccLimit (⊤ : J))
    (hL : ∀ (k : D.LimIndex) (a : D.limShape k → Set.Iio (⊤ : J)), ∃ m, ∀ j, a j ≤ m)
    (hM : ∀ (k : D.ColimIndex) (a : D.colimShape k → Set.Iio (⊤ : J)), ∃ m, ∀ j, a j ≤ m)
    (hτ : ∀ (b : Bool) (k : J), k < ⊤ → ∃ m, k ≤ m ∧ m < ⊤ ∧ τ m = b) (hi : ConditionG D i) :
    IsDBasic D i := by
  obtain ⟨Φ, hΦ⟩ := TransfiniteFunctors.exists_functor (J := J) (StageCond D i τ)
    (exists_stageCond_of_isSmall hD i τ)
  obtain ⟨b, hb, ⟨e⟩⟩ := (hΦ ⊥).base rfl
  let F : Set.Iio (⊤ : J) ⥤ Slice R := (Set.principalSegIio ⊤).monotone.functor ⋙ Φ
  let c : Cocone F := (Set.principalSegIio ⊤).cocone Φ
  let φ : (Φ.obj ⊤).cat ⥤ R := (Φ.obj ⊤).fn
  let C : Cocone (F ⋙ Slice.forget) := Slice.forget.mapCocone c
  have hs (m : J) (hm : m < ⊤) :=
    (hΦ (Order.succ m)).step ⟨m, Order.lt_succ_of_not_isMax hm.not_isMax⟩ rfl
  have h : ChainData D C φ :=
    { hasDLimits := ‹_›
      hasDLimits_stage := fun k => (hΦ k.val).good.hasDLimits
      isBicolimit := (hΦ ⊤).limit hJ
      isDFunctor := (hΦ ⊤).good.isDFunctor
      exists_map := fun k => by
        obtain ⟨m, hkm, hm, hm'⟩ := hτ true k.val k.property
        refine ⟨⟨m, hm⟩, hkm, ⟨Order.succ m, hJ.succ_lt hm⟩, Order.le_succ m, fun x y u => ?_⟩
        exact ((hs m hm).2.1 hm').transfer (Φ.map (homOfLE le_top)) (Φ.map (homOfLE le_top))
          (Φ.map_comp _ _).symm x y _ _ u
      exists_eq := fun k => by
        obtain ⟨m, hkm, hm, hm'⟩ := hτ false k.val k.property
        refine ⟨⟨m, hm⟩, hkm, ⟨Order.succ m, hJ.succ_lt hm⟩, Order.le_succ m,
          fun x y f g u => ?_⟩
        exact ((hs m hm).2.2 hm').transfer (Φ.map (homOfLE le_top)) x y f g u
      boundL := hL
      boundM := hM }
  let bot : Set.Iio (⊤ : J) := ⟨⊥, hJ.bot_lt⟩
  have e₀ (x : I) : φ.obj ((tot C).obj ⟨bot, b.obj ⟨x⟩⟩) ≅ i x :=
    (Φ.map (homOfLE bot_le : (⊥ : J) ⟶ ⊤)).iso.app (b.obj ⟨x⟩) ≪≫ e.app ⟨x⟩
  have hφ : φ.IsEquivalence := h.isEquivalence hi fun x => ⟨_, ⟨e₀ x⟩⟩
  exact ⟨{
    J := J
    Φ := Φ ⋙ Slice.forget
    hasDLimits := fun j => (hΦ j).good.hasDLimits
    isDFunctor := fun {j j'} f => by
      obtain h | rfl := (leOfHom f).lt_or_eq
      · exact (hΦ j').isDFunctor ⟨j, h⟩
      · obtain rfl : f = 𝟙 _ := Subsingleton.elim _ _
        rw [CategoryTheory.Functor.map_id]
        exact isDFunctor_id D _
    base := b
    isEnvelope := hb
    isStep := fun j hj => ((hΦ (Order.succ j)).step ⟨j, Order.lt_succ_of_not_isMax hj⟩ rfl).1
    isBicolimit := fun j hj => (hΦ j).limit hj
    equiv := φ.asEquivalence
    compat := ⟨isoWhiskerLeft b (Φ.map (homOfLE bot_le)).iso ≪≫ e⟩ }⟩

end Chain

section Chain

variable {J : Type v} [LinearOrder J] {D : ShapeClass.{v, t}} {R : Type (v + 1)} [Category.{v} R]
  {I : Type v} [OrderBot J] [SuccOrder J] (hD : D.IsSmall) (hH : HypothesisH.{v, t, v, v + 1} D)
  [HasDLimits D R] (i : I → R) (τ : J → Bool)

include hD hH

open TransfiniteFunctors in
theorem exists_stageCond (j : J) (F : Set.Iio j ⥤ Slice R)
    (h : ∀ k (hk : k < j), StageCond D i τ k (lt (resIio hk F)) (top (resIio hk F))) :
    ∃ c, StageCond D i τ j F c :=
  have _ := hH
  exists_stageCond_of_isSmall hD i τ j F h

/-- The theorem, for an index with the required properties. -/
theorem isDBasic_of_index [OrderTop J] [WellFoundedLT J] (hJ : Order.IsSuccLimit (⊤ : J))
    (hL : ∀ (k : D.LimIndex) (a : D.limShape k → Set.Iio (⊤ : J)), ∃ m, ∀ j, a j ≤ m)
    (hM : ∀ (k : D.ColimIndex) (a : D.colimShape k → Set.Iio (⊤ : J)), ∃ m, ∀ j, a j ≤ m)
    (hτ : ∀ (b : Bool) (k : J), k < ⊤ → ∃ m, k ≤ m ∧ m < ⊤ ∧ τ m = b) (hi : ConditionG D i) :
    IsDBasic D i :=
  have _ := hH
  isDBasic_of_index_of_isSmall hD i τ hJ hL hM hτ hi

end Chain

/-! ## The index -/

section Index

/-- A family of elements of the index of cardinality less than the regular cardinal is bounded. -/
theorem exists_bound {κ : Cardinal.{v}} (hκ : κ.IsRegular) {S : Type v} (hS : Cardinal.mk S < κ)
    (a : S → Set.Iio (⊤ : WithTop κ.ord.ToType)) : ∃ m, ∀ j, a j ≤ m := by
  let b (j : S) : κ.ord.ToType := (a j).val.untop (a j).property.ne
  have hb (j : S) : ((b j : κ.ord.ToType) : WithTop κ.ord.ToType) = (a j).val :=
    WithTop.coe_untop _ _
  let f (j : S) : Ordinal.{v} := (Ordinal.ToType.toOrd (b j)).val
  have hs : ⨆ j, f j < κ.ord :=
    Ordinal.iSup_lt_of_lt_cof (by rwa [hκ.cof_ord]) fun j => (Ordinal.ToType.toOrd (b j)).property
  refine ⟨⟨(Ordinal.ToType.mk ⟨_, hs⟩ : κ.ord.ToType), WithTop.coe_lt_top _⟩, fun j => ?_⟩
  change (a j).val ≤ _
  rw [← hb j, WithTop.coe_le_coe, ← Ordinal.ToType.mk.symm_apply_le]
  exact Ordinal.le_iSup f j

/-- There is a function to the booleans with both values taken above every element which is not the
last one. -/
theorem exists_alternate {J : Type v} [LinearOrder J] [SuccOrder J] [WellFoundedLT J] [OrderTop J]
    (hJ : Order.IsSuccLimit (⊤ : J)) :
    ∃ τ : J → Bool, ∀ (b : Bool) (k : J), k < ⊤ → ∃ m, k ≤ m ∧ m < ⊤ ∧ τ m = b := by
  let τ (j : J) : Bool := SuccOrder.prelimitRecOn (motive := fun _ => Bool) j
    (fun _ _ x => !x) (fun _ _ _ => true)
  refine ⟨τ, fun b k hk => ?_⟩
  by_cases h : τ k = b
  · exact ⟨k, le_rfl, hk, h⟩
  · refine ⟨Order.succ k, Order.le_succ k, hJ.succ_lt hk, ?_⟩
    have : τ (Order.succ k) = !τ k := SuccOrder.prelimitRecOn_succ_of_not_isMax _ _ hk.not_isMax
    rw [this]
    revert h
    cases τ k <;> cases b <;> simp

end Index

/-- 4gynb9uTEE4-7434 (2:03:54) [q, partial] **Problem three for a small class, without hypothesis
(H).** If the classes `D'` and `D''` are small, a small family `i : I → R` of objects of a category
of `Cat_D` is basic if and only if it satisfies condition (G). The arrows of the categories are in
`Type v` and their objects in `Type (v + 1)`. -/
@[buffalo "4gynb9uTEE4-7434"]
theorem isDBasic_iff_conditionG_of_isSmall {D : ShapeClass.{v, t}} (hD : D.IsSmall)
    {R : Type (v + 1)} [Category.{v} R] [HasDLimits D R]
    {I : Type v} (i : I → R) : IsDBasic D i ↔ ConditionG D i := by
  refine ⟨fun h => h.conditionG D, fun hi => ?_⟩
  obtain ⟨κ, hκ, h₁, h₂⟩ := exists_regular hD
  have hlim : Order.IsSuccLimit κ.ord := Cardinal.isSuccLimit_ord hκ.aleph0_le
  have : Nonempty κ.ord.ToType := Ordinal.nonempty_toType_iff.2 hlim.ne_bot
  have hlt (a : κ.ord.ToType) : ∃ b, a < b := by
    refine ⟨Ordinal.ToType.mk ⟨_, hlim.add_one_lt (Ordinal.ToType.toOrd a).property⟩, ?_⟩
    rw [← Ordinal.ToType.mk.symm_apply_lt]
    exact lt_add_one (Ordinal.ToType.toOrd a).val
  let _ : OrderBot κ.ord.ToType := WellFoundedLT.toOrderBot _
  let _ : SuccOrder (WithTop κ.ord.ToType) := SuccOrder.ofLinearWellFoundedLT _
  have hJ : Order.IsSuccLimit (⊤ : WithTop κ.ord.ToType) := by
    refine ⟨fun h => ?_, fun b hb => ?_⟩
    · exact (WithTop.coe_lt_top (Classical.arbitrary κ.ord.ToType)).not_ge (h le_top)
    · obtain ⟨a, rfl⟩ := WithTop.ne_top_iff_exists.1 hb.lt.ne
      obtain ⟨c, hc⟩ := hlt a
      exact hb.2 (WithTop.coe_lt_coe.2 hc) (WithTop.coe_lt_top c)
  obtain ⟨τ, hτ⟩ := exists_alternate hJ
  exact isDBasic_of_index_of_isSmall hD i τ hJ (fun k a => exists_bound hκ (h₁ k) a)
    (fun k a => exists_bound hκ (h₂ k) a) hτ hi

/-- **Problem three for a small class.** For a small class `D` and under hypothesis (H), a small
family `i : I → R` of objects of a category of `Cat_D` is basic if and only if it satisfies
condition (G). Hypothesis (H) is not used: see `isDBasic_iff_conditionG_of_isSmall`. -/
theorem isDBasic_iff_conditionG {D : ShapeClass.{v, t}} (hD : D.IsSmall)
    (hH : HypothesisH.{v, t, v, v + 1} D) {R : Type (v + 1)} [Category.{v} R] [HasDLimits D R]
    {I : Type v} (i : I → R) : IsDBasic D i ↔ ConditionG D i :=
  have _ := hH
  isDBasic_iff_conditionG_of_isSmall hD i

/-! ## Products and 2-limits of algebraic theories -/

/-- PqCQM3Pcl6Q-33138 (9:12:18) [def] Rule 4: for a small class `D`, the product of a small family
of algebraic theories with bases `i α : I α → R α` is an algebraic theory with base `∐ I α`: it is
represented by the 2-sum `X` of the `R α` in `Cat_D`, and the family of the images in `X` of the
objects of all the bases is basic. This is `exists_twoSum_isDBasic` without hypothesis (H). -/
@[buffalo "PqCQM3Pcl6Q-33138"]
theorem exists_twoSum_isDBasic_of_isSmall {D : ShapeClass.{v, t}} (hD : D.IsSmall)
    {ι : Type v} (R : ι → Type (v + 1))
    [∀ α, Category.{v} (R α)] [hR : ∀ α, HasDLimits D (R α)] {I : ι → Type v}
    (i : ∀ α, I α → R α) (hi : ∀ α, IsDBasic D (i α)) :
    ∃ (X : Type (v + 1)) (_ : Category.{v} X) (G : Grothendieck (famDiagram R) ⥤ X)
      (hG : IsPseudoCoconeD D (famDiagram R) G), HasDLimits D X ∧
        (∀ (C : Type (v + 1)) [Category.{v} C] [HasDLimits D C],
          (famRestrict hG C).IsEquivalence) ∧
            IsDBasic D (fun x : Σ α, I α => (famInc G x.1).obj (i x.1 x.2)) := by
  have (k : Discrete ι) : HasDLimits D ((famDiagram R).obj k) := hR k.as
  have (k : Discrete ι) : EssentiallySmall.{v} ((famDiagram R).obj k) :=
    ((hi k.as).conditionG D).essentiallySmall hD
  obtain ⟨X, _, G, h, -⟩ := exists_isBicolimitD.{v, t, v + 1} hD (famDiagram R)
  have := h.hasDLimits
  have hG := h.conditionG_sigma (fun k => i k.as) fun k => (hi k.as).conditionG
  exact ⟨X, _, G, h.isPseudoCocone, this, fun C _ _ => isTwoSum_isEquivalence h C,
    (isDBasic_iff_conditionG_of_isSmall hD _).2 fun P hP hI =>
      hG P hP fun x => hI ⟨x.1.as, x.2⟩⟩

/-- 4gynb9uTEE4-7050 (1:57:30) [prop] For a small class `D`, let `Φ` be a small connected diagram of
algebraic theories (a filtered one, for instance) with the same base `I`: there are basic families
`i k : I → Φ(k)`, and the transition functors transform `i k` into `i l`, up to isomorphism. Then
the 2-limit of these theories is an algebraic theory with base `I`: it is represented by the
2-colimit `X`, and the family `I → X` is basic, for every `k`. This is
`exists_isTwoColimit_isDBasic` without hypothesis (H). -/
@[buffalo "4gynb9uTEE4-7050"]
theorem exists_isTwoColimit_isDBasic_of_isSmall {D : ShapeClass.{v, t}} (hD : D.IsSmall)
    {K : Type v} [SmallCategory K] [IsConnected K]
    (Φ : K ⥤ Cat.{v, v + 1}) [∀ k, HasDLimits D (Φ.obj k)]
    (hΦ : ∀ {k l : K} (f : k ⟶ l), IsDFunctor D (Φ.map f).toFunctor) {I : Type v}
    (i : ∀ k, I → Φ.obj k) (hi : ∀ k, IsDBasic D (i k))
    (c : ∀ {k l : K} (f : k ⟶ l) (x : I), Nonempty ((Φ.map f).toFunctor.obj (i k x) ≅ i l x)) :
    ∃ (X : Type (v + 1)) (_ : Category.{v} X)
      (ξ : CartesianSections (cohomPseudo D Φ.toPseudofunctor' hΦ X)),
      IsTwoColimit X ξ ∧ ∀ k, IsDBasic D (fun x => (ξ.obj.obj (.op k)).obj.obj (i k x)) := by
  have (k : K) : EssentiallySmall.{v} (Φ.obj k) := ((hi k).conditionG D).essentiallySmall hD
  obtain ⟨X, _, G, h, -⟩ := exists_isBicolimitD.{v, t, v + 1} hD Φ
  have := h.hasDLimits
  exact ⟨X, _, _, h.isTwoColimit hΦ, fun k => (isDBasic_iff_conditionG_of_isSmall hD _).2
    (conditionG_common_base h i (fun k => (hi k).conditionG) c k)⟩

/-- PqCQM3Pcl6Q-33138 (9:12:18) [def] Rule 4: for a small class `D` and under hypothesis (H), the
product of a small family of algebraic theories with bases `i α : I α → R α` is an algebraic theory
with base `∐ I α`: it is represented by the 2-sum `X` of the `R α` in `Cat_D`, and the family of
the images in `X` of the objects of all the bases is basic. -/
@[buffalo "PqCQM3Pcl6Q-33138"]
theorem exists_twoSum_isDBasic {D : ShapeClass.{v, t}} (hD : D.IsSmall)
    (hH : HypothesisH.{v, t, v, v + 1} D) {ι : Type v} (R : ι → Type (v + 1))
    [∀ α, Category.{v} (R α)] [∀ α, HasDLimits D (R α)] {I : ι → Type v} (i : ∀ α, I α → R α)
    (hi : ∀ α, IsDBasic D (i α)) :
    ∃ (X : Type (v + 1)) (_ : Category.{v} X) (G : Grothendieck (famDiagram R) ⥤ X)
      (hG : IsPseudoCoconeD D (famDiagram R) G), HasDLimits D X ∧
        (∀ (C : Type (v + 1)) [Category.{v} C] [HasDLimits D C],
          (famRestrict hG C).IsEquivalence) ∧
            IsDBasic D (fun x : Σ α, I α => (famInc G x.1).obj (i x.1 x.2)) := by
  obtain ⟨X, _, G, hG, h, h', -, h''⟩ := exists_twoSum_of_small hD hH R i hi
  exact ⟨X, _, G, hG, h, h', (isDBasic_iff_conditionG hD hH _).2 h''⟩

/-- 4gynb9uTEE4-7050 (1:57:30) [prop] For a small class `D` and under hypothesis (H), let `Φ` be a
small connected diagram of algebraic theories (a filtered one, for instance) with the same base `I`:
there are basic families `i k : I → Φ(k)`, and the transition functors transform `i k` into `i l`,
up to isomorphism. Then the 2-limit of these theories is an algebraic theory with base `I`: it is
represented by the 2-colimit `X`, and the family `I → X` is basic, for every `k`. That a filtered
2-limit may be taken over `T^I` as well rests on `exists_constant`. -/
@[buffalo "4gynb9uTEE4-7050"]
theorem exists_isTwoColimit_isDBasic {D : ShapeClass.{v, t}} (hD : D.IsSmall)
    (hH : HypothesisH.{v, t, v, v + 1} D) {K : Type v} [SmallCategory K] [IsConnected K]
    (Φ : K ⥤ Cat.{v, v + 1}) [∀ k, HasDLimits D (Φ.obj k)]
    (hΦ : ∀ {k l : K} (f : k ⟶ l), IsDFunctor D (Φ.map f).toFunctor) {I : Type v}
    (i : ∀ k, I → Φ.obj k) (hi : ∀ k, IsDBasic D (i k))
    (c : ∀ {k l : K} (f : k ⟶ l) (x : I), Nonempty ((Φ.map f).toFunctor.obj (i k x) ≅ i l x)) :
    ∃ (X : Type (v + 1)) (_ : Category.{v} X)
      (ξ : CartesianSections (cohomPseudo D Φ.toPseudofunctor' hΦ X)),
      IsTwoColimit X ξ ∧ ∀ k, IsDBasic D (fun x => (ξ.obj.obj (.op k)).obj.obj (i k x)) := by
  obtain ⟨X, _, G, h, -, -⟩ :=
    exists_isBicolimitD_of_small hD hH Φ i fun k => (hi k).conditionG
  have := h.hasDLimits
  exact ⟨X, _, _, h.isTwoColimit hΦ, fun k => (isDBasic_iff_conditionG hD hH _).2
    (conditionG_common_base h i (fun k => (hi k).conditionG) c k)⟩

section Constant

variable {K : Type u₁} [Category.{v₁} K] [IsFiltered K] {C : Type u} [Category.{v} C]
  (H : K ⥤ C)

theorem map_inv_eq_of_filtered (hH : ∀ {k l : K} (f : k ⟶ l), IsIso (H.map f)) {k k₀ l l' : K}
    (f : k ⟶ l) (g : k₀ ⟶ l) (f' : k ⟶ l') (g' : k₀ ⟶ l') :
    H.map f ≫ @CategoryTheory.inv _ _ _ _ (H.map g) (hH g) =
      H.map f' ≫ @CategoryTheory.inv _ _ _ _ (H.map g') (hH g') := by
  have := hH g
  have := hH g'
  obtain ⟨m, a, b, h₁, h₂⟩ := IsFiltered.bowtie f f' g g'
  have := hH a
  have := hH b
  have h₃ : H.map f ≫ H.map a = H.map f' ≫ H.map b := by rw [← H.map_comp, h₁, H.map_comp]
  have h₄ : H.map g ≫ H.map a = H.map g' ≫ H.map b := by rw [← H.map_comp, h₂, H.map_comp]
  have h₅ : CategoryTheory.inv (H.map g) ≫ H.map g' = H.map a ≫ CategoryTheory.inv (H.map b) := by
    rw [IsIso.inv_comp_eq, ← Category.assoc, IsIso.eq_comp_inv, h₄]
  rw [IsIso.eq_comp_inv, Category.assoc, h₅, ← Category.assoc, IsIso.comp_inv_eq, h₃]

/-- A functor on a filtered category which inverts all the arrows is constant, in a unique way: for
a realisation of a filtered system of theories with base `I`, the values at an element of `I` are
the values of one object, so that taking the 2-limit over `T^I` adds nothing. -/
theorem exists_constant (hH : ∀ {k l : K} (f : k ⟶ l), IsIso (H.map f)) :
    ∃ V : C, Nonempty (H ≅ (Functor.const K).obj V) ∧
      ∀ (W : C) (a : H ≅ (Functor.const K).obj V) (b : H ≅ (Functor.const K).obj W),
        ∃! e : V ≅ W, ∀ k, a.hom.app k ≫ e.hom = b.hom.app k := by
  have (k l : K) (f : k ⟶ l) := hH f
  let k₀ : K := (IsFiltered.nonempty (C := K)).some
  refine ⟨H.obj k₀, ⟨NatIso.ofComponents (fun k => asIso (H.map (IsFiltered.leftToMax k k₀)) ≪≫
    (asIso (H.map (IsFiltered.rightToMax k k₀))).symm) fun {k k'} h => ?_⟩, fun W a b => ?_⟩
  · have := map_inv_eq_of_filtered H hH (h ≫ IsFiltered.leftToMax k' k₀)
      (IsFiltered.rightToMax k' k₀) (IsFiltered.leftToMax k k₀) (IsFiltered.rightToMax k k₀)
    rw [H.map_comp, Category.assoc] at this
    simpa using this
  · have h (k l : K) (f : k ⟶ l) : a.inv.app k ≫ b.hom.app k = a.inv.app l ≫ b.hom.app l := by
      have h₁ := a.inv.naturality f
      have h₂ := b.hom.naturality f
      dsimp at h₁ h₂
      rw [Category.id_comp] at h₁
      rw [Category.comp_id] at h₂
      rw [h₁, Category.assoc, h₂]
    have h' (k : K) : a.inv.app k ≫ b.hom.app k = a.inv.app k₀ ≫ b.hom.app k₀ :=
      (h _ _ (IsFiltered.leftToMax k k₀)).trans (h _ _ (IsFiltered.rightToMax k k₀)).symm
    refine ⟨(a.app k₀).symm ≪≫ b.app k₀, fun k => ?_, fun e he => ?_⟩
    · change a.hom.app k ≫ a.inv.app k₀ ≫ b.hom.app k₀ = _
      rw [← h' k, ← Category.assoc, Iso.hom_inv_id_app, Category.id_comp]
    · ext
      change e.hom = a.inv.app k₀ ≫ b.hom.app k₀
      rw [← he k₀, ← Category.assoc, Iso.inv_hom_id_app]
      exact (Category.id_comp _).symm

end Constant

end

end Buffalo.RelativeLimits
