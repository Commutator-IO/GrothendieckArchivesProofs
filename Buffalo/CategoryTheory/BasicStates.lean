/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.ChainStages
public import Buffalo.CategoryTheory.SequenceStates
import Grothendieck.Attr

/-!
# Basic sequences of categories over a category

Let `Good` be a class of categories of `Cat_D` which is stable under the steps of the basic
sequences and under the 2-colimits of small chains (`GoodClass`). Let `R` be a category of `Cat_D`
and `i : I → R` a small family. The basic sequences of good categories over `R`, which start with
the envelope of `I`, are the states of `SequenceStates`: they can be extended by a step, and small
families of tasks can be done one after the other.

## Main results

* `IsBicolimitD.of_reindex`, `IsBicolimitD.reindex`: change of the index of a 2-colimit along an
  isomorphism of linear orders;
* `GoodClass`, `Seq`: the classes of categories and the sequences;
* `Seq.exists_step`, `Seq.exists_all`: one more step, and the tasks;
* `Seq.isDBasic`: if the last category is equivalent to `R`, then `i` is basic.
-/

set_option backward.isDefEq.respectTransparency false

@[expose] public section

universe w t v u u₁ v₁ u₂ v₂

open CategoryTheory Limits Functor

namespace Buffalo.RelativeLimits

noncomputable section

/-! ## Change of index -/

section Reindex

variable {D : ShapeClass.{w, t}} {K : Type u₁} {K' : Type u₂} [LinearOrder K] [LinearOrder K']
  (e : K' ≃o K) (Ψ : K ⥤ Cat.{v, u})

/-- The change of index. -/
abbrev preIso : Grothendieck (e.equivalence.functor ⋙ Ψ) ⥤ Grothendieck Ψ :=
  Grothendieck.pre Ψ e.equivalence.functor

instance : (preIso e Ψ).IsEquivalence :=
  inferInstanceAs (Grothendieck.preEquivalence Ψ e.equivalence).functor.IsEquivalence

variable {e Ψ} {X : Type u} [Category.{v} X]

theorem IsPseudoCoconeD.of_iso {G G' : Grothendieck Ψ ⥤ X} (h : IsPseudoCoconeD D Ψ G)
    (i : G ≅ G') : IsPseudoCoconeD D Ψ G' :=
  ⟨fun f hf => (NatIso.isIso_map_iff i f).1 (h.1 f hf), fun k =>
    (h.2 k).of_iso D (isoWhiskerLeft _ i)⟩

theorem isPseudoCoconeD_reindex_iff {G : Grothendieck Ψ ⥤ X} :
    IsPseudoCoconeD D (e.equivalence.functor ⋙ Ψ) (preIso e Ψ ⋙ G) ↔ IsPseudoCoconeD D Ψ G := by
  have i (k : K') : Grothendieck.ι (e.equivalence.functor ⋙ Ψ) k ⋙ preIso e Ψ ⋙ G ≅
      Grothendieck.ι Ψ (e k) ⋙ G :=
    NatIso.ofComponents (fun _ => Iso.refl _) fun f =>
      (Category.comp_id _).trans (Category.id_comp _).symm
  constructor
  · intro h
    refine ⟨fun {x y} f hf => ?_, fun k => ?_⟩
    · obtain ⟨k, x⟩ := x
      obtain ⟨l, y⟩ := y
      obtain ⟨k, rfl⟩ := e.surjective k
      obtain ⟨l, rfl⟩ := e.surjective l
      let x' : Grothendieck (e.equivalence.functor ⋙ Ψ) := ⟨k, x⟩
      let y' : Grothendieck (e.equivalence.functor ⋙ Ψ) := ⟨l, y⟩
      obtain ⟨g, hg⟩ := (preIso e Ψ).map_surjective (X := x') (Y := y') f
      subst hg
      exact h.1 g hf
    · obtain ⟨k, rfl⟩ := e.surjective k
      exact (h.2 k).of_iso D (i k)
  · intro h
    exact ⟨fun f hf => h.1 _ hf, fun k => (h.2 (e k)).of_iso D (i k).symm⟩

theorem whisker_equivalence_bijective {A : Type u₁} [Category.{v₁} A] {B : Type u₂}
    [Category.{v₂} B] (Q : A ⥤ B) [Q.IsEquivalence] {C : Type u} [Category.{v} C] (r r' : B ⥤ C) :
    Function.Bijective (fun τ : r ⟶ r' => whiskerLeft Q τ) :=
  let W := (whiskeringLeft A B C).obj Q
  ⟨W.map_injective (X := r) (Y := r'), W.map_surjective (X := r) (Y := r')⟩

/-- A 2-colimit after a change of index is a 2-colimit. -/
theorem IsBicolimitD.of_reindex {G : Grothendieck Ψ ⥤ X}
    (h : IsBicolimitD D (e.equivalence.functor ⋙ Ψ) X (preIso e Ψ ⋙ G)) :
    IsBicolimitD D Ψ X G where
  hasDLimits := h.hasDLimits
  isPseudoCocone := isPseudoCoconeD_reindex_iff.1 h.isPseudoCocone
  exists_lift C _ _ G' hG' := by
    obtain ⟨r, hr, ⟨i⟩⟩ := h.exists_lift C (preIso e Ψ ⋙ G') (isPseudoCoconeD_reindex_iff.2 hG')
    let Q := (preIso e Ψ).asEquivalence
    exact ⟨r, hr, ⟨((whiskeringLeft _ _ C).obj (preIso e Ψ)).preimageIso i⟩⟩
  bijective C _ _ r r' hr hr' := by
    have h₁ := h.bijective C r r' hr hr'
    have h₂ := whisker_equivalence_bijective (preIso e Ψ) (G ⋙ r) (G ⋙ r')
    exact (Function.Bijective.of_comp_iff' h₂ _).1 h₁

/-- A 2-colimit is a 2-colimit after a change of index. -/
theorem IsBicolimitD.reindex {G : Grothendieck Ψ ⥤ X} (h : IsBicolimitD D Ψ X G) :
    IsBicolimitD D (e.equivalence.functor ⋙ Ψ) X (preIso e Ψ ⋙ G) where
  hasDLimits := h.hasDLimits
  isPseudoCocone := isPseudoCoconeD_reindex_iff.2 h.isPseudoCocone
  exists_lift C _ _ G' hG' := by
    let Q := (preIso e Ψ).asEquivalence
    let j : preIso e Ψ ⋙ Q.inverse ⋙ G' ≅ G' :=
      isoWhiskerRight Q.unitIso.symm G' ≪≫ leftUnitor G'
    obtain ⟨r, hr, ⟨i⟩⟩ := h.exists_lift C (Q.inverse ⋙ G')
      (isPseudoCoconeD_reindex_iff.1 (hG'.of_iso j.symm))
    exact ⟨r, hr, ⟨isoWhiskerLeft (preIso e Ψ) i ≪≫ j⟩⟩
  bijective C _ _ r r' hr hr' :=
    (whisker_equivalence_bijective (preIso e Ψ) (G ⋙ r) (G ⋙ r')).comp (h.bijective C r r' hr hr')

end Reindex

/-! ## The classes of categories -/

/-- A class of categories of `Cat_D` in which the free constructions of the basic sequences exist:
the envelopes of the small sets, the steps, and the 2-colimits of small well-ordered chains. -/
structure GoodClass (D : ShapeClass.{v, t}) (Good : ∀ (R : Type (v + 1)) [Category.{v} R], Prop) :
    Prop where
  rules : HasRules.{v, t, v, v + 1} D Good
  chain (K : Type v) [LinearOrder K] [OrderBot K] [SuccOrder K] [WellFoundedLT K]
      (Ψ : K ⥤ Cat.{v, v + 1}) : (∀ k, HasDLimits D (Ψ.obj k)) → (∀ k, Good (Ψ.obj k)) →
      (∀ {k l : K} (f : k ⟶ l), IsDFunctor D (Ψ.map f).toFunctor) →
    ∃ (X : Type (v + 1)) (_ : Category.{v} X) (G : Grothendieck Ψ ⥤ X),
      IsBicolimitD D Ψ X G ∧ Good X
  of_equiv {R R' : Type (v + 1)} [Category.{v} R] [Category.{v} R'] : (R ≌ R') → Good R → Good R'

section Seq

variable {D : ShapeClass.{v, t}} {Good : ∀ (R : Type (v + 1)) [Category.{v} R], Prop}
  {R : Type (v + 1)} [Category.{v} R] {I : Type v}

open TransfiniteFunctors

/-- The conditions on the value of a sequence at `j`. -/
structure SeqCond (D : ShapeClass.{v, t}) (Good : ∀ (R : Type (v + 1)) [Category.{v} R], Prop)
    (i : I → R) (j : Ordinal.{v}) (F : Set.Iio j ⥤ Slice R) (c : Cocone F) : Prop where
  hasDLimits : HasDLimits D c.pt.cat
  isDFunctor_fn : IsDFunctor D c.pt.fn
  good : Good c.pt.cat
  isDFunctor (k : Set.Iio j) : IsDFunctor D (Slice.func (c.ι.app k))
  base : j = 0 → ∃ b : Discrete I ⥤ c.pt.cat, IsEnvelope D b ∧
    Nonempty (b ⋙ c.pt.fn ≅ Discrete.functor i)
  step (k : Set.Iio j) : Order.succ k.val = j → IsStep D (Slice.func (c.ι.app k))
  limit : Order.IsSuccLimit j → IsBicolimitD D (F ⋙ Slice.forget) c.pt.cat
    (coconeFunctor (F ⋙ Slice.forget) (Slice.forget.mapCocone c))

/-- The basic sequences of good categories over `R`, starting with the envelope of `I`. -/
abbrev Seq (D : ShapeClass.{v, t}) (Good : ∀ (R : Type (v + 1)) [Category.{v} R], Prop)
    (i : I → R) := State (SeqCond D Good i)

variable {i : I → R}

theorem SeqCond.isDFunctor_map {j : Ordinal.{v}} {F : Set.Iio j ⥤ Slice R}
    (h : ∀ k (hk : k < j), SeqCond D Good i k (lt (resIio hk F)) (top (resIio hk F)))
    {k l : Set.Iio j} (f : k ⟶ l) : IsDFunctor D (Slice.func (F.map f)) := by
  obtain hf | hf := (leOfHom f).lt_or_eq
  · exact (h l.val l.property).isDFunctor ⟨k.val, hf⟩
  · subst hf
    obtain rfl : f = 𝟙 _ := Subsingleton.elim _ _
    rw [F.map_id]
    exact isDFunctor_id D _

/-- The limit stages exist. -/
theorem GoodClass.exists_limit (hG : GoodClass D Good) [HasDLimits D R] (j : Ordinal.{v})
    (F : Set.Iio j ⥤ Slice R) (hj : Order.IsSuccLimit j)
    (h : ∀ k (hk : k < j), SeqCond D Good i k (lt (resIio hk F)) (top (resIio hk F))) :
    ∃ c, SeqCond D Good i j F c := by
  obtain ⟨K, _, ⟨e⟩⟩ : ∃ (K : Type v) (_ : LinearOrder K), Nonempty (K ≃o Set.Iio j) :=
    ⟨Shrink.{v} (Set.Iio j), inferInstance, ⟨(orderIsoShrink.{v} (Set.Iio j)).symm⟩⟩
  have h0 : (0 : Ordinal.{v}) < j := hj.bot_lt
  let : OrderBot K :=
    { bot := e.symm ⟨0, h0⟩
      bot_le := fun a => e.symm_apply_le.2 (bot_le (a := (e a).val)) }
  have : WellFoundedLT K := e.toOrderEmbedding.wellFoundedLT
  let : SuccOrder K := SuccOrder.ofLinearWellFoundedLT K
  let F' : K ⥤ Slice R := e.equivalence.functor ⋙ F
  obtain ⟨X, _, G, hX, hX'⟩ := hG.chain K (F' ⋙ Slice.forget)
    (fun k => (h _ (e k).property).hasDLimits) (fun k => (h _ (e k).property).good)
    fun f => SeqCond.isDFunctor_map h (e.equivalence.functor.map f)
  obtain ⟨c, ⟨h₁, h₂, ⟨q⟩⟩, h₃, h₄⟩ := exists_strict_stage F'
    (fun k => (h _ (e k).property).isDFunctor_fn) hX
  let c' : Cocone F :=
    { pt := c.pt
      ι :=
        { app := fun k => F.map (homOfLE (e.apply_symm_apply k).ge) ≫ c.ι.app (e.symm k)
          naturality := fun k l f => by
            refine Eq.trans ?_ (Category.comp_id _).symm
            have := c.w (homOfLE (e.symm.monotone (leOfHom f)) : e.symm k ⟶ e.symm l)
            rw [← this, ← Category.assoc, ← Category.assoc]
            refine congrArg (· ≫ c.ι.app (e.symm l)) ?_
            exact (F.map_comp f _).symm.trans (F.map_comp (homOfLE (e.apply_symm_apply k).ge)
              (e.equivalence.functor.map (homOfLE (e.symm.monotone (leOfHom f))))) } }
  have hc (k : K) : c'.ι.app (e k) = c.ι.app k := by
    change F.map _ ≫ c.ι.app (e.symm (e k)) = _
    have := c.w (homOfLE (e.symm_apply_apply k).ge : k ⟶ e.symm (e k))
    exact this
  refine ⟨c', h₁, h₂, hG.of_equiv q.symm hX', fun k => ?_, fun e => (h0.ne' e).elim, fun k hk =>
    ((hj.succ_lt k.property).ne hk).elim, fun _ => ?_⟩
  · obtain ⟨k, rfl⟩ := e.surjective k
    rw [hc]
    exact h₃ k
  · refine IsBicolimitD.of_reindex (e := e) ?_
    have : c'.whisker e.equivalence.functor = c := by
      obtain ⟨p, ι⟩ := c
      exact congrArg (Cocone.mk p) (NatTrans.ext (funext hc))
    rw [← this] at h₄
    exact h₄

namespace Seq

variable (s : Seq D Good i)

theorem hasDLimits : HasDLimits D s.pt.cat := (s.cond s.len le_rfl).hasDLimits

theorem isDFunctor_fn : IsDFunctor D s.pt.fn := (s.cond s.len le_rfl).isDFunctor_fn

theorem good : Good s.pt.cat := (s.cond s.len le_rfl).good

theorem isDFunctor_hom {s t : Seq D Good i} (h : s ≤ t) :
    IsDFunctor D (Slice.func (State.hom h)) := by
  obtain ⟨j, hj, rfl⟩ := h
  rw [State.hom_res]
  obtain hj' | rfl := hj.lt_or_eq
  · exact (t.cond t.len le_rfl).isDFunctor ⟨j, hj'⟩
  · have : t.Φ.map (𝟙 (⟨t.len, Set.self_mem_Iic⟩ : Set.Iic t.len)) = 𝟙 _ := t.Φ.map_id _
    exact this ▸ isDFunctor_id D _

/-- One more step. -/
theorem exists_step {Y : Slice R} (m : s.pt ⟶ Y) (h₁ : HasDLimits D Y.cat) (h₂ : IsDFunctor D Y.fn)
    (h₃ : Good Y.cat) (h₄ : IsDFunctor D (Slice.func m)) (h₅ : IsStep D (Slice.func m)) :
    ∃ (t : Seq D Good i) (h : s ≤ t), t.len = Order.succ s.len ∧
      ∀ Q : ∀ Z, (s.pt ⟶ Z) → Prop, Q Y m → Q t.pt (State.hom h) := by
  refine s.exists_succ m ⟨h₁, h₂, h₃, fun k => ?_, fun h => ?_, fun k hk => ?_, fun h => ?_⟩
  · refine IsDFunctor.comp D ?_ h₄
    obtain hk | hk := (s.le_len k).lt_or_eq
    · exact (s.cond s.len le_rfl).isDFunctor ⟨k.val, hk⟩
    · obtain rfl : k = ⟨s.len, Set.mem_Iio.2 (Order.lt_succ _)⟩ := Subtype.ext hk
      have : s.Φ.map (𝟙 (⟨s.len, Set.self_mem_Iic⟩ : Set.Iic s.len)) = 𝟙 _ := s.Φ.map_id _
      exact this ▸ isDFunctor_id D _
  · exact ((Order.lt_succ s.len).not_ge (h ▸ bot_le)).elim
  · obtain rfl : k = ⟨s.len, Set.mem_Iio.2 (Order.lt_succ _)⟩ :=
      Subtype.ext (Order.succ_injective hk)
    rw [State.cocone_app_len]
    exact h₅
  · exact (h.succ_ne _ rfl).elim

/-- **The tasks.** If each of the tasks of a small family can be done by an extension of any
extension of `s`, all of them are done in an extension of `s`. -/
theorem exists_all (hG : GoodClass D Good) [HasDLimits D R] {A : Type v}
    (T : A → ∀ Y : Slice R, (s.pt ⟶ Y) → Prop)
    (mono : ∀ a (t r : Seq D Good i) (h : s ≤ t) (h' : t ≤ r), T a t.pt (State.hom h) →
      T a r.pt (State.hom h ≫ State.hom h'))
    (hT : ∀ a (t : Seq D Good i) (h : s ≤ t), ∃ (r : Seq D Good i) (h' : t ≤ r),
      T a r.pt (State.hom h ≫ State.hom h')) :
    ∃ (t : Seq D Good i) (h : s ≤ t), ∀ a, T a t.pt (State.hom h) := by
  obtain ⟨_, _⟩ := exists_wellFoundedLT A
  refine State.exists_tasks hG.exists_limit s (fun a t h => T a t.pt (State.hom h))
    (fun a t r h h' ht => ?_) fun a t h _ => ?_
  · rw [State.hom_trans h h']
    exact mono a t r h h' ht
  · obtain ⟨r, h', hr⟩ := hT a t h
    refine ⟨r, h', ?_⟩
    rw [State.hom_trans h h']
    exact hr

/-- The sequences exist. -/
theorem exists_start (hG : GoodClass D Good) [HasDLimits D R] (i : I → R) :
    Nonempty (Seq D Good i) := by
  obtain ⟨S, _, b, hS, hb⟩ := hG.rules.envelope I
  obtain ⟨r, hr, ⟨e⟩⟩ := hb.exists_lift R (Discrete.functor i)
  refine ⟨⟨0, (Functor.const _).obj ⟨Cat.of S, r⟩, fun j hj => ?_⟩⟩
  obtain rfl : j = 0 := le_antisymm hj bot_le
  exact ⟨hb.hasDLimits, hr, hS, fun k => (not_lt_bot (a := k.val) k.property).elim,
    fun _ => ⟨b, hb, ⟨e⟩⟩, fun k => (not_lt_bot (a := k.val) k.property).elim,
    fun h => (h.not_isMin isMin_bot).elim⟩

/-- If the last category is equivalent to `R`, then `i` is basic. -/
theorem isDBasic [HasDLimits D R] (h : s.pt.fn.IsEquivalence) : IsDBasic D i := by
  obtain ⟨J, _, ⟨e⟩⟩ : ∃ (J : Type v) (_ : LinearOrder J), Nonempty (J ≃o Set.Iic s.len) :=
    ⟨Shrink.{v} (Set.Iic s.len), inferInstance, ⟨(orderIsoShrink.{v} (Set.Iic s.len)).symm⟩⟩
  let : OrderBot J :=
    { bot := e.symm ⟨0, Set.mem_Iic.2 bot_le⟩
      bot_le := fun a => e.symm_apply_le.2 (bot_le (a := (e a).val)) }
  let : OrderTop J :=
    { top := e.symm ⟨s.len, Set.self_mem_Iic⟩
      le_top := fun a => e.le_symm_apply.2 (e a).property }
  have : WellFoundedLT J := e.toOrderEmbedding.wellFoundedLT
  let : SuccOrder J := SuccOrder.ofLinearWellFoundedLT J
  have hb : (e ⊥).val = 0 := congrArg Subtype.val (e.apply_symm_apply ⟨0, _⟩)
  have ht : e ⊤ = ⟨s.len, Set.self_mem_Iic⟩ := e.apply_symm_apply _
  obtain ⟨b, hb', ⟨i'⟩⟩ := (s.cond (e ⊥).val (e ⊥).property).base hb
  let Φ : J ⥤ Slice R := e.equivalence.functor ⋙ s.Φ
  have hE : (Φ.obj ⊤).fn.IsEquivalence := by
    change (s.Φ.obj (e ⊤)).fn.IsEquivalence
    rw [ht]
    exact h
  have hs (j : J) (hj : ¬ IsMax j) : Order.succ (e j).val = (e (Order.succ j)).val := by
    have h₁ : j ⋖ Order.succ j := Order.covBy_succ_of_not_isMax hj
    refine le_antisymm (Order.succ_le_of_lt (e.lt_iff_lt.2 h₁.lt)) (not_lt.1 fun h₂ => ?_)
    let x : Set.Iic s.len := ⟨Order.succ (e j).val, h₂.le.trans (e (Order.succ j)).property⟩
    have h₃ : j < e.symm x := e.lt_symm_apply.2 (Order.lt_succ (e j).val)
    exact h₁.2 h₃ (e.symm_apply_lt.2 h₂)
  exact ⟨{
    J := J
    Φ := Φ ⋙ Slice.forget
    hasDLimits := fun j => (s.cond (e j).val (e j).property).hasDLimits
    isDFunctor := fun {j j'} f => by
      obtain h | rfl := (leOfHom f).lt_or_eq
      · exact (s.cond (e j').val (e j').property).isDFunctor ⟨(e j).val, e.lt_iff_lt.2 h⟩
      · obtain rfl : f = 𝟙 _ := Subsingleton.elim _ _
        rw [CategoryTheory.Functor.map_id]
        exact isDFunctor_id D _
    base := b
    isEnvelope := hb'
    isStep := fun j hj => (s.cond (e (Order.succ j)).val (e _).property).step
      ⟨(e j).val, e.lt_iff_lt.2 (Order.lt_succ_of_not_isMax hj)⟩ (hs j hj)
    isBicolimit := fun j hj => by
      have hl : Order.IsSuccLimit (e j).val := by
        refine ⟨fun hm => hj.not_isMin ?_, fun a ha => ?_⟩
        · have : e j = e ⊥ := Subtype.ext (hm.eq_bot.trans hb.symm)
          exact e.injective this ▸ isMin_bot
        · let x : Set.Iic s.len := ⟨a, ha.lt.le.trans (e j).property⟩
          refine hj.isSuccPrelimit (e.symm x) ⟨e.symm_apply_lt.2 ha.lt, fun k hk hk' => ?_⟩
          exact ha.2 (e.symm_apply_lt.1 hk) (e.lt_iff_lt.2 hk')
      have he (k : Set.Iio (e j).val) : k.val ∈ Set.Iic s.len :=
        Set.mem_Iic.2 ((Set.mem_Iio.1 k.property).le.trans (Set.mem_Iic.1 (e j).property))
      let E : Set.Iio j ≃o Set.Iio (e j).val :=
        { toFun := fun k => ⟨(e k.val).val, e.lt_iff_lt.2 k.property⟩
          invFun := fun k => ⟨e.symm ⟨k.val, he k⟩, e.symm_apply_lt.2 k.property⟩
          left_inv := fun k => Subtype.ext (e.symm_apply_apply k.val)
          right_inv := fun k => Subtype.ext (by
            have h := congrArg Subtype.val (e.apply_symm_apply ⟨k.val, he k⟩)
            exact h)
          map_rel_iff' := fun {a b} => e.le_iff_le }
      exact ((s.cond (e j).val (e j).property).limit hl).reindex (e := E)
    equiv := (Φ.obj ⊤).fn.asEquivalence
    compat := ⟨isoWhiskerLeft b (Φ.map (homOfLE bot_le)).iso ≪≫ i'⟩ }⟩

end Seq

end Seq

end

end Buffalo.RelativeLimits
