/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.CellularCategories
import Grothendieck.Attr

/-!
# Extension of transformations over a category

Let `S` be a basic sequence over `R` and `A` a stage of a basic sequence, with its base `b`. A
transformation over `R` between two `D`-functors `T, T' : A → S` need not come from `S`, but if it
is given in `S` on the base, it comes from an extension of `S`.

## Main results

* `Slice.push`: a transformation over `R` between `T` and `T'`, after a morphism over `R`;
* `Slice.push_eq`: a transformation which is over `R` on the base is over `R`;
* `Seq.ext_trans`: the extension of the transformations.

## References

* the companion article on problem three, `docs/problem-three/article.tex`, Theorem 4.2
-/

set_option backward.isDefEq.respectTransparency false

@[expose] public section

universe w' t v u u₁

open CategoryTheory Limits Functor

namespace Buffalo.RelativeLimits

noncomputable section

section Over

variable {D : ShapeClass.{v, t}} {I : Type v} {A : Type u₁} [Category.{v} A] {b : I → A}
  {R : Type u} [Category.{v} R] {Y Z : Slice R} (m : Y ⟶ Z) {T T' : A ⥤ Y.cat}

/-- A transformation over `R` between functors with values in `Y`, seen from `Z`. -/
def Slice.push (τ : T ⋙ Y.fn ⟶ T' ⋙ Y.fn) :
    (T ⋙ Slice.func m) ⋙ Z.fn ⟶ (T' ⋙ Slice.func m) ⋙ Z.fn where
  app a := m.iso.hom.app (T.obj a) ≫ τ.app a ≫ m.iso.inv.app (T'.obj a)
  naturality a a' f := by
    have h₁ : Z.fn.map ((Slice.func m).map (T.map f)) ≫ m.iso.hom.app (T.obj a') =
      m.iso.hom.app (T.obj a) ≫ Y.fn.map (T.map f) := m.iso.hom.naturality (T.map f)
    have h₂ : Y.fn.map (T'.map f) ≫ m.iso.inv.app (T'.obj a') =
      m.iso.inv.app (T'.obj a) ≫ Z.fn.map ((Slice.func m).map (T'.map f)) :=
        m.iso.inv.naturality (T'.map f)
    have h₃ : Y.fn.map (T.map f) ≫ τ.app a' = τ.app a ≫ Y.fn.map (T'.map f) := τ.naturality f
    change Z.fn.map ((Slice.func m).map (T.map f)) ≫ _ =
      _ ≫ Z.fn.map ((Slice.func m).map (T'.map f))
    rw [reassoc_of% h₁, reassoc_of% h₃, h₂]
    simp only [Category.assoc]

theorem Slice.map_eq_push {τ : T ⋙ Y.fn ⟶ T' ⋙ Y.fn} {a : A} {σ : T.obj a ⟶ T'.obj a}
    (h : Y.fn.map σ = τ.app a) :
    Z.fn.map ((Slice.func m).map σ) = (Slice.push m τ).app a :=
  (Slice.map_func m σ).trans (by rw [h]; rfl)

/-- **A transformation which is over `R` on the base is over `R`.** -/
theorem Slice.push_eq (hb : ConditionG D b) (hZ : IsDFunctor D Z.fn)
    (hT : IsDFunctor D (T ⋙ Slice.func m)) (hT' : IsDFunctor D (T' ⋙ Slice.func m))
    {τ : T ⋙ Y.fn ⟶ T' ⋙ Y.fn} {σ : ∀ x, T.obj (b x) ⟶ T'.obj (b x)}
    (h : ∀ x, Y.fn.map (σ x) = τ.app (b x)) (ε : T ⋙ Slice.func m ⟶ T' ⋙ Slice.func m)
    (hε : ∀ x, ε.app (b x) = (Slice.func m).map (σ x)) :
    whiskerRight ε Z.fn = Slice.push m τ :=
  hb.whiskerLeft_injective D (hT.comp D hZ) (hT'.comp D hZ) fun x =>
    (congrArg Z.fn.map (hε x)).trans (Slice.map_eq_push m (h x))

/-- The transformation which is given on the base by `σ` exists after `m`. -/
def Slice.Extends (b : I → A) (σ : ∀ x, T.obj (b x) ⟶ T'.obj (b x)) (Z : Slice R) (m : Y ⟶ Z) :
    Prop :=
  ∃ ε : T ⋙ Slice.func m ⟶ T' ⋙ Slice.func m, ∀ x, ε.app (b x) = (Slice.func m).map (σ x)

variable {m} {σ : ∀ x, T.obj (b x) ⟶ T'.obj (b x)}

theorem Slice.Extends.comp (h : Slice.Extends b σ Z m) {Z' : Slice R} (m' : Z ⟶ Z') :
    Slice.Extends b σ Z' (m ≫ m') := by
  obtain ⟨ε, hε⟩ := h
  exact ⟨whiskerRight ε (Slice.func m'), fun x => congrArg (Slice.func m').map (hε x)⟩

theorem conj_eq {C : Type u} [Category.{v} C] {F F' : A ⥤ C} (τ : F ⟶ F') {a a' : A} (e : a ≅ a')
    {σ : F.obj a' ⟶ F'.obj a'} (h : σ = τ.app a') :
    F.map e.hom ≫ σ ≫ F'.map e.inv = τ.app a := by
  subst h
  rw [← τ.naturality, ← Functor.map_comp_assoc, e.hom_inv_id]
  simp

end Over

namespace Seq

open TransfiniteFunctors

variable {D : ShapeClass.{v, t}} {Good : ∀ (R : Type (v + 1)) [Category.{v} R], Prop}
  {R : Type (v + 1)} [Category.{v} R] {I : Type v} {i : I → R} {I₀ : Type v}
  {A : Type (v + 1)} [Category.{v} A] {b : I₀ → A}

/-- **The extension of transformations.** Let `T, T' : A → S` be `D`-functors to the last category
of a basic sequence over `R`, and `τ` a transformation between their composites with `S → R`. If
`τ` is the image of arrows `σ` of `S` on the base of `A`, the arrows `σ` come from a transformation
in an extension of `S`. It is over `τ` by `Slice.push_eq`. -/
theorem ext_trans (hG : GoodClass D Good) [HasDLimits D R] (hb : Cellular.{w'} D b)
    (s : Seq D Good i) (T T' : A ⥤ s.pt.cat) (hT : IsDFunctor D T) (hT' : IsDFunctor D T')
    (τ : T ⋙ s.pt.fn ⟶ T' ⋙ s.pt.fn) (σ : ∀ x, T.obj (b x) ⟶ T'.obj (b x))
    (h : ∀ x, s.pt.fn.map (σ x) = τ.app (b x)) : s.Ext (Slice.Extends b σ) := by
  induction hb generalizing s with
  | envelope b hb =>
    have := s.hasDLimits
    obtain ⟨ε, hε⟩ := (hb.bijective s.pt.cat T T' hT hT').2 (Discrete.natTrans fun x => σ x.as)
    refine .refl ⟨whiskerRight ε _, fun x => congrArg (Slice.func (𝟙 s.pt)).map ?_⟩
    exact congrArg (fun α => NatTrans.app α ⟨x⟩) hε
  | step b F _ hb hF ih =>
    have hFD : IsDFunctor D F := by
      rcases hF with ⟨_, _, h⟩ | ⟨_, _, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ <;> exact h.isDFunctor
    obtain ⟨t, ht, ε, hε⟩ := ih s (F ⋙ T) (F ⋙ T') (hFD.comp D hT) (hFD.comp D hT')
      (whiskerLeft F τ) σ h
    have := t.hasDLimits
    let m := State.hom ht
    have hm : IsDFunctor D (Slice.func m) := isDFunctor_hom ht
    have key : WhiskerBijective D F t.pt.cat → s.Ext (Slice.Extends (fun x => F.obj (b x)) σ) := by
      intro h'
      obtain ⟨ε', hε'⟩ := (h' (T ⋙ Slice.func m) (T' ⋙ Slice.func m) (hT.comp D hm)
        (hT'.comp D hm)).2 ε
      exact ⟨t, ht, ε', fun x => (congrArg (fun α => NatTrans.app α (b x)) hε').trans (hε x)⟩
    obtain ⟨_, _, h'⟩ | ⟨_, _, _, _, _, h'⟩ | ⟨κ, p, q, γ, h'⟩ := hF
    · exact key (h'.bijective _)
    · exact key (h'.bijective _)
    · have h₁ := Slice.push_eq m hb.conditionG t.isDFunctor_fn (hFD.comp D (hT.comp D hm))
        (hFD.comp D (hT'.comp D hm)) (τ := whiskerLeft F τ) (T := F ⋙ T) (T' := F ⋙ T') h ε hε
      have h₂ (y) : t.pt.fn.map (ε.app y) = (Slice.push m τ).app (F.obj y) :=
        congrArg (fun α => NatTrans.app α y) h₁
      obtain ⟨r, hr, h₃⟩ := t.ext_equalise hG (fun k => (T ⋙ Slice.func m).obj (F.obj (p k)))
        (fun k => (T' ⋙ Slice.func m).obj (F.obj (q k)))
        (fun k => (T ⋙ Slice.func m).map (γ k) ≫ ε.app (q k))
        (fun k => ε.app (p k) ≫ (T' ⋙ Slice.func m).map (γ k)) fun k => by
          rw [Functor.map_comp, Functor.map_comp]
          refine (congrArg _ (h₂ _)).trans (Eq.trans ?_ (congrArg (· ≫ _) (h₂ _)).symm)
          exact (Slice.push m τ).naturality (γ k)
      have := r.hasDLimits
      let m' := State.hom hr
      have hm' : IsDFunctor D (Slice.func m') := isDFunctor_hom hr
      obtain ⟨ε', hε'⟩ := h'.surjective r.pt.cat (T ⋙ Slice.func m ⋙ Slice.func m')
        (T' ⋙ Slice.func m ⋙ Slice.func m') (whiskerRight ε (Slice.func m'))
        (hT.comp D (hm.comp D hm')) (hT'.comp D (hm.comp D hm')) fun k =>
          ((Slice.func m').map_comp _ _).symm.trans ((h₃ k).trans ((Slice.func m').map_comp _ _))
      refine .trans ht ⟨r, hr, ε', fun x => ?_⟩
      exact (congrArg (fun α => NatTrans.app α (b x)) hε').trans
        (congrArg (Slice.func m').map (hε x))
  | @colim K _ _ _ Ψ X _ G b c d hΨ₀ hΨ hX hb ih =>
    let B (k : K) : Ψ.obj k ⥤ X := Grothendieck.ι Ψ k ⋙ G
    let σ' (k : K) (x : I₀) : (B k ⋙ T).obj (b k x) ⟶ (B k ⋙ T').obj (b k x) :=
      T.map (d.e k x).hom ≫ σ x ≫ T'.map (d.e k x).inv
    have hσ (k : K) (x : I₀) : s.pt.fn.map (σ' k x) = τ.app (G.obj ⟨k, b k x⟩) := by
      rw [Functor.map_comp, Functor.map_comp]
      exact conj_eq τ (d.e k x) (h x)
    obtain ⟨t, ht, h'⟩ := s.exists_all hG (A := Shrink.{v} K)
      (fun k => Slice.Extends (b ((equivShrink K).symm k)) (σ' _)) (fun k t r h h' ht => ht.comp _)
      fun k t ht => by
        let k' := (equivShrink K).symm k
        have hm : IsDFunctor D (Slice.func (State.hom ht)) := isDFunctor_hom ht
        obtain ⟨r, hr, ε, hε⟩ := ih k' t (B k' ⋙ T ⋙ Slice.func (State.hom ht))
          (B k' ⋙ T' ⋙ Slice.func (State.hom ht))
          ((hX.isPseudoCocone.2 k').comp D (hT.comp D hm))
          ((hX.isPseudoCocone.2 k').comp D (hT'.comp D hm))
          (whiskerLeft (B k') (Slice.push (State.hom ht) τ))
          (fun x => (Slice.func (State.hom ht)).map (σ' k' x))
          fun x => Slice.map_eq_push (T := T) (T' := T') (State.hom ht) (hσ k' x)
        exact ⟨r, hr, ε, hε⟩
    have := t.hasDLimits
    let m := State.hom ht
    have hm : IsDFunctor D (Slice.func m) := isDFunctor_hom ht
    have h'' (k : K) : Slice.Extends (b k) (σ' k) t.pt m := by
      obtain ⟨k, rfl⟩ := (equivShrink K).symm.surjective k
      exact h' k
    choose ε hε using h''
    obtain ⟨ε', hε'⟩ := hX.exists_trans hΨ d (fun k => (hb k).conditionG) (H := T ⋙ Slice.func m)
      (H' := T' ⋙ Slice.func m) (hT.comp D hm) (hT'.comp D hm) ε
      (fun x => (Slice.func m).map (σ x)) fun k x => by
        rw [hε]
        change (Slice.func m).map _ ≫ (Slice.func m).map (T'.map _) = (Slice.func m).map _ ≫ _
        rw [← Functor.map_comp, ← Functor.map_comp]
        congr 1
        simp only [σ', Category.assoc]
        rw [← Functor.map_comp, Iso.inv_hom_id]
        simp
    exact ⟨t, ht, ε', hε'⟩
  | iso b b' e _ ih =>
    obtain ⟨t, ht, ε, hε⟩ := ih s T T' hT hT' τ
      (fun x => T.map (e x).hom ≫ σ x ≫ T'.map (e x).inv) fun x => by
        rw [Functor.map_comp, Functor.map_comp]
        exact conj_eq τ (e x) (h x)
    refine ⟨t, ht, ε, fun x => ?_⟩
    let m := State.hom ht
    have h₁ := conj_eq ε (e x).symm rfl
    rw [← h₁, hε]
    change (Slice.func m).map _ ≫ (Slice.func m).map _ ≫ (Slice.func m).map _ = _
    rw [← Functor.map_comp, ← Functor.map_comp]
    congr 1
    simp only [Category.assoc, Iso.symm_hom, Iso.symm_inv]
    rw [← Functor.map_comp, ← Functor.map_comp_assoc, Iso.inv_hom_id]
    simp

end Seq

end

end Buffalo.RelativeLimits
