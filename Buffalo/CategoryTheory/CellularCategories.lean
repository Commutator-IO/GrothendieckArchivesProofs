/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.SequenceLifts
public import Buffalo.CategoryTheory.PresentableBicolimits
import Grothendieck.Attr

/-!
# The stages of the basic sequences

The stages of the basic sequences of `Cat_D`, with the image of the base, are the members of an
inductive class: envelopes of small sets, steps, 2-colimits of small ordered diagrams. The
constructions of the companion article on problem three are inductions on this class.

## Main results

* `ConditionG.isIso`: a transformation of `D`-functors which is invertible on a family with
  condition (G) is invertible;
* `Cellular`: the class; `BasicSequence.cellular`, `Seq.exists_base`: the stages belong to it;
* `IsBicolimitD.exists_trans`: a transformation from a 2-colimit is defined by transformations on
  the terms which are compatible on the base only.

## References

* the companion article on problem three, `docs/problem-three/article.tex`, section 4
-/

set_option backward.isDefEq.respectTransparency false

@[expose] public section

universe w' t v v₁ u u₁

open CategoryTheory Limits Functor

namespace Buffalo.RelativeLimits

noncomputable section

section Iso

variable {D : ShapeClass.{v, t}} {I : Type v} {A : Type u} [Category.{v} A] {b : I → A}

/-- **A transformation of `D`-functors which is invertible on a family with condition (G) is
invertible.** -/
theorem ConditionG.isIso (hb : ConditionG D b) {C : Type u₁} [Category.{v₁} C] {F G : A ⥤ C}
    (hF : IsDFunctor D F) (hG : IsDFunctor D G) (α : F ⟶ G) (h : ∀ x, IsIso (α.app (b x))) :
    IsIso α := by
  have : ∀ a, IsIso (α.app a) := by
    let P : ObjectProperty A := fun a => IsIso (α.app a)
    refine hb P ⟨fun {x x'} e hx => (NatTrans.isIso_app_iff_of_iso α e).1 hx⟩ h
      (fun k => ⟨fun x ⟨p⟩ => ?_⟩) (fun k => ⟨fun x ⟨p⟩ => ?_⟩)
    · have := hF.1 k
      have := hG.1 k
      have h₀ : ∀ j, IsIso ((whiskerLeft p.diag α).app j) := p.prop_diag_obj
      have := NatIso.isIso_of_isIso_app (whiskerLeft p.diag α)
      let i := asIso (whiskerLeft p.diag α)
      have h₁ := isLimitOfPreserves F p.isLimit
      have h₂ := isLimitOfPreserves G p.isLimit
      have h₃ : α.app x = (h₁.conePointsIsoOfNatIso h₂ i).hom := h₂.hom_ext fun j => by
        refine Eq.trans ?_ (h₁.conePointsIsoOfNatIso_hom_comp h₂ i j).symm
        exact (α.naturality (p.π.app j)).symm
      change IsIso (α.app x)
      rw [h₃]
      infer_instance
    · have := hF.2 k
      have := hG.2 k
      have h₀ : ∀ j, IsIso ((whiskerLeft p.diag α).app j) := p.prop_diag_obj
      have := NatIso.isIso_of_isIso_app (whiskerLeft p.diag α)
      let i := asIso (whiskerLeft p.diag α)
      have h₁ := isColimitOfPreserves F p.isColimit
      have h₂ := isColimitOfPreserves G p.isColimit
      have h₃ : α.app x = (h₁.coconePointsIsoOfNatIso h₂ i).hom := h₁.hom_ext fun j => by
        refine Eq.trans ?_ (h₁.comp_coconePointsIsoOfNatIso_hom h₂ i j).symm
        exact α.naturality (p.ι.app j)
      change IsIso (α.app x)
      rw [h₃]
      infer_instance
  exact NatIso.isIso_of_isIso_app α

end Iso

section Colim

variable {D : ShapeClass.{v, t}} {I : Type v} {K : Type w'} [SmallCategory K]
  {Ψ : K ⥤ Cat.{v, u}} {X : Type u} [Category.{v} X]

/-- The cocartesian arrow `(k, p) ⟶ (l, Ψ f p)`. -/
abbrev cocart {k l : K} (f : k ⟶ l) (p : Ψ.obj k) :
    (Grothendieck.ι Ψ k).obj p ⟶ (Grothendieck.ι Ψ l).obj ((Ψ.map f).toFunctor.obj p) :=
  (Grothendieck.ιNatTrans f).app p

/-- A transformation on the Grothendieck construction, from its components on the fibres. -/
theorem naturality_of_fibres {C : Type u₁} [Category.{v₁} C] {F G : Grothendieck Ψ ⥤ C}
    (α : ∀ k, Grothendieck.ι Ψ k ⋙ F ⟶ Grothendieck.ι Ψ k ⋙ G)
    (h : ∀ {k l : K} (f : k ⟶ l) (p : Ψ.obj k),
      F.map (cocart f p) ≫ (α l).app _ = (α k).app p ≫ G.map (cocart f p))
    {x y : Grothendieck Ψ} (a : x ⟶ y) :
    F.map a ≫ (α y.base).app y.fiber = (α x.base).app x.fiber ≫ G.map a := by
  have e : cocart a.base x.fiber ≫ (Grothendieck.ι Ψ y.base).map a.fiber = a := by
    refine Grothendieck.ext _ _ (Category.comp_id _) ?_
    change eqToHom _ ≫ eqToHom _ ≫ (Ψ.map (𝟙 _)).toFunctor.map (𝟙 _) ≫ eqToHom _ ≫ a.fiber = _
    exact (eqToHom_trans₃ _ _ _ _ rfl _).trans (Category.id_comp _)
  have h₁ : F.map a = F.map (cocart a.base x.fiber) ≫
      F.map ((Grothendieck.ι Ψ y.base).map a.fiber) :=
    (congrArg F.map e.symm).trans (F.map_comp _ _)
  have h₂ : G.map a = G.map (cocart a.base x.fiber) ≫
      G.map ((Grothendieck.ι Ψ y.base).map a.fiber) :=
    (congrArg G.map e.symm).trans (G.map_comp _ _)
  have h₃ : F.map ((Grothendieck.ι Ψ y.base).map a.fiber) ≫ (α y.base).app y.fiber =
    (α y.base).app _ ≫ G.map ((Grothendieck.ι Ψ y.base).map a.fiber) :=
      (α y.base).naturality a.fiber
  rw [h₁, h₂, Category.assoc, h₃, reassoc_of% h]

theorem cocart_comp_eqToHom {k l : K} (f : k ⟶ l) (p : Ψ.obj k) (q : Ψ.obj l)
    (h : (Ψ.map f).toFunctor.obj p = q) :
    cocart f p ≫ (Grothendieck.ι Ψ l).map (eqToHom h) = ⟨f, eqToHom h⟩ := by
  subst h
  rw [eqToHom_refl, CategoryTheory.Functor.map_id]
  exact Category.comp_id _

/-- The images of a family in the terms of a diagram and in the vertex of a pseudo-cocone, with the
coherent isomorphisms with the vertex. -/
structure ColimBase (G : Grothendieck Ψ ⥤ X) (b : ∀ k, I → Ψ.obj k) (c : I → X) where
  tr {k l : K} (f : k ⟶ l) (x : I) : (Ψ.map f).toFunctor.obj (b k x) = b l x
  /-- The isomorphisms with the vertex. -/
  e (k : K) (x : I) : G.obj ⟨k, b k x⟩ ≅ c x
  compat {k l : K} (f : k ⟶ l) (x : I) :
    G.map (cocart f (b k x)) ≫ G.map ((Grothendieck.ι Ψ l).map (eqToHom (tr f x))) ≫ (e l x).hom =
      (e k x).hom

theorem coconeFunctor_map (c : Cocone Ψ) {x y : Grothendieck Ψ} (a : x ⟶ y) :
    ∃ h, (coconeFunctor Ψ c).map a = eqToHom h ≫ (c.ι.app y.base).toFunctor.map a.fiber :=
  ⟨(congrArg (fun m => m.toFunctor.obj x.fiber) (c.w a.base)).symm,
    by simp [coconeFunctor, constProj, Grothendieck.map]⟩

theorem coconeFunctor_map_ι (c : Cocone Ψ) (k : K) {x y : Ψ.obj k} (a : x ⟶ y) :
    (coconeFunctor Ψ c).map ((Grothendieck.ι Ψ k).map a) = (c.ι.app k).toFunctor.map a := by
  obtain ⟨h, e⟩ := coconeFunctor_map c ((Grothendieck.ι Ψ k).map a)
  rw [e]
  change eqToHom h ≫ (c.ι.app k).toFunctor.map (eqToHom _ ≫ a) = _
  rw [Functor.map_comp, eqToHom_map, eqToHom_trans_assoc]
  exact Category.id_comp _

/-- The strict case. -/
def ColimBase.ofCocone (c : Cocone Ψ) (b : ∀ k, I → Ψ.obj k) (b' : I → c.pt)
    (h : ∀ {k l : K} (f : k ⟶ l) (x : I), (Ψ.map f).toFunctor.obj (b k x) = b l x)
    (h' : ∀ k x, (c.ι.app k).toFunctor.obj (b k x) = b' x) :
    ColimBase (coconeFunctor Ψ c) b b' where
  tr := h
  e k x := eqToIso (h' k x)
  compat {k l} f x := by
    obtain ⟨h₁, h₂⟩ := coconeFunctor_map c
      (⟨f, eqToHom (h f x)⟩ : (⟨k, b k x⟩ : Grothendieck Ψ) ⟶ ⟨l, b l x⟩)
    rw [← Category.assoc, ← Functor.map_comp, cocart_comp_eqToHom, h₂]
    simp only [eqToHom_map]
    simp

/-- **A transformation from a 2-colimit** is defined by transformations on the terms which are
compatible on the base, if the terms satisfy condition (G). -/
theorem IsBicolimitD.exists_trans [Nonempty K] {G : Grothendieck Ψ ⥤ X}
    (h : IsBicolimitD D Ψ X G)
    (hΨ : ∀ {k l : K} (f : k ⟶ l), IsDFunctor D (Ψ.map f).toFunctor) {b : ∀ k, I → Ψ.obj k}
    {c : I → X} (d : ColimBase G b c) (hb : ∀ k, ConditionG D (b k)) {C : Type u} [Category.{v} C]
    [HasDLimits D C] {H H' : X ⥤ C} (hH : IsDFunctor D H) (hH' : IsDFunctor D H')
    (ε : ∀ k, Grothendieck.ι Ψ k ⋙ G ⋙ H ⟶ Grothendieck.ι Ψ k ⋙ G ⋙ H')
    (σ : ∀ x, H.obj (c x) ⟶ H'.obj (c x))
    (hε : ∀ k x, (ε k).app (b k x) ≫ H'.map (d.e k x).hom = H.map (d.e k x).hom ≫ σ x) :
    ∃ τ : H ⟶ H', ∀ x, τ.app (c x) = σ x := by
  let α (y : Grothendieck Ψ) : (G ⋙ H).obj y ⟶ (G ⋙ H').obj y := (ε y.base).app y.fiber
  have h₁ {k l : K} (f : k ⟶ l) : whiskerRight (Grothendieck.ιNatTrans f) (G ⋙ H) ≫
      whiskerLeft (Ψ.map f).toFunctor (ε l) =
        ε k ≫ whiskerRight (Grothendieck.ιNatTrans f) (G ⋙ H') := by
    refine (hb k).whiskerLeft_injective D ((h.isPseudoCocone.2 k).comp D hH)
      ((hΨ f).comp D ((h.isPseudoCocone.2 l).comp D hH')) fun x => ?_
    change H.map (G.map (cocart f (b k x))) ≫ (ε l).app _ =
      (ε k).app (b k x) ≫ H'.map (G.map (cocart f (b k x)))
    have : IsIso (G.map ((Grothendieck.ι Ψ l).map (eqToHom (d.tr f x)))) := inferInstanceAs
      (IsIso ((Grothendieck.ι Ψ l ⋙ G).map (eqToHom (d.tr f x))))
    have h₂ : H.map (G.map ((Grothendieck.ι Ψ l).map (eqToHom (d.tr f x)))) ≫ (ε l).app (b l x) =
      (ε l).app _ ≫ H'.map (G.map ((Grothendieck.ι Ψ l).map (eqToHom (d.tr f x)))) :=
        (ε l).naturality (eqToHom (d.tr f x))
    rw [← cancel_mono (H'.map (G.map ((Grothendieck.ι Ψ l).map (eqToHom (d.tr f x))))),
      ← cancel_mono (H'.map (d.e l x).hom)]
    simp only [Category.assoc]
    have h₃ : (ε k).app (b k x) ≫ H'.map (G.map (cocart f (b k x))) ≫
        H'.map (G.map ((Grothendieck.ι Ψ l).map (eqToHom (d.tr f x)))) ≫ H'.map (d.e l x).hom =
          H.map (d.e k x).hom ≫ σ x := by
      rw [← Functor.map_comp, ← Functor.map_comp, d.compat, hε]
    rw [← reassoc_of% h₂, hε, h₃, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc,
      Category.assoc, d.compat]
  obtain ⟨τ, hτ⟩ := (h.bijective C H H' hH hH').2
    { app := α
      naturality := fun _ _ a => naturality_of_fibres (F := G ⋙ H) (G := G ⋙ H') ε
        (fun f p => congrArg (fun t => NatTrans.app t p) (h₁ f)) a }
  refine ⟨τ, fun x => ?_⟩
  obtain ⟨k⟩ := ‹Nonempty K›
  have h₃ : τ.app (G.obj ⟨k, b k x⟩) = (ε k).app (b k x) :=
    congrArg (fun t => NatTrans.app t (⟨k, b k x⟩ : Grothendieck Ψ)) hτ
  rw [← cancel_epi (H.map (d.e k x).hom), τ.naturality, h₃, hε]

end Colim

/-- The categories obtained from the envelope of the small set `I` by steps and by 2-colimits of
small ordered diagrams, with the image of `I`. The stages of the basic sequences are of this
kind. -/
inductive Cellular (D : ShapeClass.{v, t}) {I : Type v} :
    ∀ {A : Type (v + 1)} [Category.{v} A], (I → A) → Prop
  | envelope {A : Type (v + 1)} [Category.{v} A] (b : Discrete I ⥤ A) :
      IsEnvelope D b → Cellular D fun x => b.obj ⟨x⟩
  | step {A A' : Type (v + 1)} [Category.{v} A] [Category.{v} A'] (b : I → A) (F : A ⥤ A') :
      HasDLimits D A → Cellular D b → IsStep D F → Cellular D fun x => F.obj (b x)
  | colim {K : Type w'} [Preorder K] [Nonempty K] [Small.{v} K] (Ψ : K ⥤ Cat.{v, v + 1})
      {X : Type (v + 1)} [Category.{v} X] (G : Grothendieck Ψ ⥤ X) (b : ∀ k, I → Ψ.obj k)
      (c : I → X) (d : ColimBase G b c) : (∀ k, HasDLimits D (Ψ.obj k)) →
      (∀ {k l : K} (f : k ⟶ l), IsDFunctor D (Ψ.map f).toFunctor) →
      IsBicolimitD D Ψ X G → (∀ k, Cellular D (b k)) → Cellular D c
  | iso {A : Type (v + 1)} [Category.{v} A] (b b' : I → A) (e : ∀ x, b x ≅ b' x) :
      Cellular D b → Cellular D b'

namespace Cellular

variable {D : ShapeClass.{v, t}} {I : Type v} {A : Type (v + 1)} [Category.{v} A] {b : I → A}

theorem hasDLimits (h : Cellular.{w'} D b) : HasDLimits D A := by
  induction h with
  | envelope b h => exact h.hasDLimits
  | step b F _ _ hF =>
    obtain ⟨_, _, h⟩ | ⟨_, _, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ := hF <;> exact h.hasDLimits
  | colim Ψ G b c d _ _ h => exact h.hasDLimits
  | iso b b' e _ ih => exact ih

theorem conditionG (h : Cellular.{w'} D b) : ConditionG D b := by
  induction h with
  | envelope b h => exact h.conditionG D
  | step b F _ hb hF ih =>
    have := (Cellular.step b F ‹_› hb hF).hasDLimits
    exact IsStep.conditionG D ih hF
  | colim Ψ G b c d _ _ h _ ih => exact h.conditionG D b ih d.e
  | iso b b' e _ ih => exact ih.of_iso D e

end Cellular

section Stages

variable {D : ShapeClass.{v, t}} {I : Type v} {R : Type (v + 1)} [Category.{v} R] {i : I → R}

attribute [local instance] BasicSequence.linearOrder BasicSequence.orderBot
  BasicSequence.orderTop BasicSequence.succOrder BasicSequence.wellFoundedLT

/-- The stages of a basic sequence. -/
theorem BasicSequence.cellular (s : BasicSequence D i) (j : s.J) : Cellular.{v} D (s.stage j) := by
  induction j using SuccOrder.limitRecOn with
  | isMin j hj =>
    obtain rfl := hj.eq_bot
    refine .iso _ _ (fun x => eqToIso ?_) (.envelope s.base s.isEnvelope)
    simp [stage]
  | succ j hj ih =>
    exact .iso _ _ (fun x => eqToIso (obj_map_comp_eq _ _ _ _ _))
      (.step _ _ (s.hasDLimits j) ih (s.isStep j hj))
  | isSuccLimit j hj ih =>
    have : Nonempty (Set.Iio j) := ⟨⟨⊥, hj.bot_lt⟩⟩
    refine .colim (K := Set.Iio j)
      (Monotone.functor (f := fun k : Set.Iio j => k.val) (fun _ _ h => h) ⋙ s.Φ) _
      (fun k => s.stage k.val) _ (.ofCocone _ _ _ (fun f x => ?_) fun k x => ?_)
      (fun k => s.hasDLimits k.val) (fun f => s.isDFunctor _) (s.isBicolimit j hj)
      fun k => ih k.val k.property
    all_goals exact obj_map_comp_eq s.Φ _ _ _ _

variable {Good : ∀ (R : Type (v + 1)) [Category.{v} R], Prop}

open TransfiniteFunctors

/-- The family `β` of the last category of `s` is the image of `I`: in every extension `r` of `s`
there are images of `I` in all the terms, compatible with the functors of `r` and with `β`. -/
def Seq.IsBase (s : Seq D Good i) (β : I → s.pt.cat) : Prop :=
  ∀ (r : Seq D Good i) (_ : s ≤ r), ∃ B : ∀ k : Set.Iic r.len, I → (r.Φ.obj k).cat,
    (∀ k, Cellular.{v + 1} D (B k)) ∧
    (∀ {k l : Set.Iic r.len} (f : k ⟶ l) x, (Slice.func (r.Φ.map f)).obj (B k x) = B l x) ∧
    ∀ j (hj : j ≤ r.len) (h : s ≤ r.res j hj) x,
      B ⟨j, hj⟩ x = (Slice.func (State.hom h)).obj (β x)

theorem Seq.IsBase.hom {s r : Seq D Good i} {β : I → s.pt.cat} (hβ : s.IsBase β) (h : s ≤ r) :
    r.IsBase fun x => (Slice.func (State.hom h)).obj (β x) := by
  intro r' h'
  obtain ⟨B, h₁, h₂, h₃⟩ := hβ r' (h.trans h')
  exact ⟨B, h₁, h₂, fun j hj h'' x => (h₃ j hj (h.trans h'') x).trans
    (congrArg (fun m => (Slice.func m).obj (β x)) (State.hom_trans h h''))⟩

theorem Seq.IsBase.cellular {s : Seq D Good i} {β : I → s.pt.cat} (hβ : s.IsBase β) :
    Cellular.{v + 1} D β := by
  obtain ⟨B, h₁, -, h₃⟩ := hβ s le_rfl
  refine .iso _ _ (fun x => eqToIso ((h₃ s.len le_rfl le_rfl x).trans ?_)) (h₁ _)
  exact congrArg (fun m => (Slice.func m).obj (β x)) (State.hom_refl s)

theorem Seq.exists_base (s : Seq D Good i) : ∃ β : I → s.pt.cat, s.IsBase β := by
  obtain ⟨b, hb, -⟩ := (s.cond 0 bot_le).base rfl
  refine ⟨fun x => (Slice.func (s.Φ.map (homOfLE bot_le : (⟨0, Set.mem_Iic.2 bot_le⟩ :
    Set.Iic s.len) ⟶ ⟨s.len, Set.self_mem_Iic⟩))).obj (b.obj ⟨x⟩), ?_⟩
  rintro r ⟨j₀, hj₀, rfl⟩
  have h0 (k : Ordinal.{v}) : 0 ≤ k := bot_le
  let β (k : Set.Iic r.len) (x : I) : (r.Φ.obj k).cat :=
    (Slice.func (r.Φ.map (homOfLE (h0 k.val) :
      (⟨0, Set.mem_Iic.2 bot_le⟩ : Set.Iic r.len) ⟶ k))).obj (b.obj ⟨x⟩)
  have hβ {k l : Set.Iic r.len} (f : k ⟶ l) (x : I) :
      (Slice.func (r.Φ.map f)).obj (β k x) = β l x :=
    congrArg (fun m => (Slice.func m).obj (b.obj ⟨x⟩)) (r.Φ.map_comp (homOfLE (h0 k.val) :
      (⟨0, Set.mem_Iic.2 bot_le⟩ : Set.Iic r.len) ⟶ k) f).symm
  have key (k : Ordinal.{v}) (hk : k ≤ r.len) : Cellular.{v + 1} D (β ⟨k, hk⟩) := by
    induction k using Ordinal.limitRecOn with
    | zero =>
      refine .iso _ _ (fun x => eqToIso ?_) (.envelope b hb)
      exact (congrArg (fun m => (Slice.func m).obj (b.obj ⟨x⟩)) (r.Φ.map_id _)).symm
    | add_one k ih =>
      have hk' : k < Order.succ k := Order.lt_succ k
      refine .iso _ _ (fun x => eqToIso ?_) (.step _ _ (r.cond k (hk'.le.trans hk)).hasDLimits
        (ih (hk'.le.trans hk)) ((r.cond _ hk).step ⟨k, hk'⟩ rfl))
      exact hβ (homOfLE hk'.le : (⟨k, hk'.le.trans hk⟩ : Set.Iic r.len) ⟶ ⟨_, hk⟩) x
    | limit k hk₀ ih =>
      have : Nonempty (Set.Iio k) := ⟨⟨0, hk₀.bot_lt⟩⟩
      have hc := r.cond k hk
      refine .colim _ _ (fun l => β ⟨l.val, (le_of_lt l.property).trans hk⟩) _
        (.ofCocone _ _ _ (fun f x => ?_) fun k x => ?_)
        (fun l => (r.cond l.val ((le_of_lt l.property).trans hk)).hasDLimits)
        (fun f => SeqCond.isDFunctor_map (fun l hl => r.cond l (hl.le.trans hk)) f) (hc.limit hk₀)
        fun l => ih l.val l.property _
      · exact hβ _ x
      · exact hβ _ x
  refine ⟨β, fun k => key k.val k.property, hβ, fun j hj h x => ?_⟩
  obtain ⟨j', hj', h'⟩ := h
  obtain rfl : j' = j₀ := congrArg State.len h'
  have h₁ := State.hom_res (r.res j hj) j' hj'
  refine Eq.trans ?_ (congrArg (fun m => (Slice.func m).obj _) h₁).symm
  exact (hβ (homOfLE hj' : (⟨j', Set.mem_Iic.2 hj₀⟩ : Set.Iic r.len) ⟶ ⟨j, hj⟩) x).symm

end Stages

end

end Buffalo.RelativeLimits
