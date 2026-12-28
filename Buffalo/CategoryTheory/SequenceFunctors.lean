/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.SequenceTransformations
import Grothendieck.Attr

/-!
# Lifting functors to the basic sequences over a category

Let `S` be a basic sequence over `R` and `A` a stage of a basic sequence, with its base `b`. A
`D`-functor `A → R` whose values on the base are lifted to `S` is lifted to an extension of `S`.

## Main results

* `IsBicolimitD.exists_glue`: a `D`-functor on a 2-colimit is defined by `D`-functors on the terms
  with transformations which are coherent on the base only;
* `Seq.ext_invert`: arrows of `S` which are invertible in `R` are invertible in an extension;
* `Seq.ext_functor`: the lifting of the functors.

## References

* the companion article on problem three, `docs/problem-three/article.tex`, Theorem 4.2
-/

set_option backward.isDefEq.respectTransparency false

@[expose] public section

universe w' t v u u₁

open CategoryTheory Limits Functor

namespace Buffalo.RelativeLimits

noncomputable section

section Glue

variable {D : ShapeClass.{v, t}} {I : Type v} {K : Type w'} [SmallCategory K]
  {Ψ : K ⥤ Cat.{v, u}} {X : Type u} [Category.{v} X] {G : Grothendieck Ψ ⥤ X}
  {b : ∀ k, I → Ψ.obj k} {c : I → X}

theorem ColimBase.compat_inv (d : ColimBase G b c) {k l : K} (f : k ⟶ l) (x : I) :
    (d.e k x).inv ≫ G.map (cocart f (b k x)) =
      (d.e l x).inv ≫ G.map ((Grothendieck.ι Ψ l).map (eqToHom (d.tr f x).symm)) := by
  rw [Iso.inv_comp_eq, ← d.compat f x]
  have h : (Grothendieck.ι Ψ l ⋙ G).map (eqToHom (d.tr f x)) ≫
      (Grothendieck.ι Ψ l ⋙ G).map (eqToHom (d.tr f x).symm) = 𝟙 _ := by
    rw [← Functor.map_comp, eqToHom_trans, eqToHom_refl, CategoryTheory.Functor.map_id]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  exact ((congrArg (G.map (cocart f (b k x)) ≫ ·) h).trans (Category.comp_id _)).symm

/-- **A `D`-functor on a 2-colimit** is defined by `D`-functors on the terms and transformations
which are coherent on the base, if the terms satisfy condition (G). -/
theorem IsBicolimitD.exists_glue (h : IsBicolimitD D Ψ X G)
    (hΨ : ∀ {k l : K} (f : k ⟶ l), IsDFunctor D (Ψ.map f).toFunctor) (d : ColimBase G b c)
    (hb : ∀ k, ConditionG D (b k)) {C : Type u} [Category.{v} C] [HasDLimits D C]
    (T : ∀ k, Ψ.obj k ⥤ C) (hT : ∀ k, IsDFunctor D (T k)) {y : I → C}
    (r : ∀ k x, (T k).obj (b k x) ≅ y x)
    (θ : ∀ {k l : K} (f : k ⟶ l), T k ⟶ (Ψ.map f).toFunctor ⋙ T l)
    (hθ : ∀ {k l : K} (f : k ⟶ l) x, (θ f).app (b k x) =
      (r k x).hom ≫ (r l x).inv ≫ (T l).map (eqToHom (d.tr f x).symm)) :
    ∃ (U : X ⥤ C) (j : ∀ k, (Grothendieck.ι Ψ k ⋙ G) ⋙ U ≅ T k), IsDFunctor D U ∧
      ∀ {k l : K} (f : k ⟶ l) (p : Ψ.obj k),
        U.map (G.map (cocart f p)) ≫ (j l).hom.app _ = (j k).hom.app p ≫ (θ f).app p := by
  have hD {k l : K} (f : k ⟶ l) : IsDFunctor D ((Ψ.map f).toFunctor ⋙ T l) :=
    (hΨ f).comp D (hT l)
  have hθ' {k l : K} (f : k ⟶ l) (x : I) (p : Ψ.obj k) (hp : p = b k x) : (θ f).app p =
      (T k).map (eqToHom hp) ≫ (r k x).hom ≫ (r l x).inv ≫
        (T l).map (eqToHom (by rw [hp, d.tr f x])) := by
    subst hp
    simp [hθ]
  have hid (k : K) : θ (𝟙 k) = eqToHom (by simp only [CategoryTheory.Functor.map_id]; rfl) := by
    refine (hb k).whiskerLeft_injective D (hT k) (hD _) fun x => ?_
    rw [hθ, eqToHom_app]
    simp [eqToHom_map]
  have hcomp (k l n : K) (f : k ⟶ l) (g : l ⟶ n) : θ (f ≫ g) =
      θ f ≫ whiskerLeft (Ψ.map f).toFunctor (θ g) ≫
        (eqToHom (by simp only [CategoryTheory.Functor.map_comp]; rfl) :
          (Ψ.map f).toFunctor ⋙ (Ψ.map g).toFunctor ⋙ T n ⟶ (Ψ.map (f ≫ g)).toFunctor ⋙ T n) := by
    refine (hb k).whiskerLeft_injective D (hT k) (hD _) fun x => ?_
    simp only [NatTrans.comp_app, whiskerLeft_app, eqToHom_app]
    rw [hθ, hθ, hθ' g x _ (d.tr f x)]
    simp [eqToHom_map]
  have hiso {k l : K} (f : k ⟶ l) : IsIso (θ f) := (hb k).isIso (hT k) (hD f) _ fun x => by
    rw [hθ]
    infer_instance
  let P : Grothendieck Ψ ⥤ C :=
    { obj := fun p => (T p.base).obj p.fiber
      map := fun {p q} a => (θ a.base).app p.fiber ≫ (T q.base).map a.fiber
      map_id := fun p => by simp [hid, eqToHom_map]
      map_comp := fun a a' => by simp [hcomp, eqToHom_map] }
  let i (k : K) : Grothendieck.ι Ψ k ⋙ P ≅ T k :=
    NatIso.ofComponents (fun _ => Iso.refl _) fun {p q} f => by
      refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
      change (θ (𝟙 k)).app p ≫ (T k).map (eqToHom _ ≫ f) = (T k).map f
      rw [hid, eqToHom_app, Functor.map_comp, eqToHom_map]
      simp
  have hP : IsPseudoCoconeD D Ψ P := by
    refine ⟨fun a ha => ?_, fun k => (hT k).of_iso D (i k).symm⟩
    change IsIso ((θ a.base).app _ ≫ (T _).map a.fiber)
    infer_instance
  obtain ⟨U, hU, ⟨j⟩⟩ := h.exists_lift C P hP
  refine ⟨U, fun k => isoWhiskerLeft (Grothendieck.ι Ψ k) j ≪≫ i k, hU, fun {k l} f p => ?_⟩
  have h₁ : U.map (G.map (cocart f p)) ≫ j.hom.app _ = j.hom.app _ ≫ P.map (cocart f p) :=
    j.hom.naturality (cocart f p)
  have h₂ : P.map (cocart f p) = (θ f).app p :=
    (congrArg ((θ f).app p ≫ ·) ((T l).map_id _)).trans (Category.comp_id _)
  change U.map (G.map (cocart f p)) ≫ j.hom.app _ ≫ 𝟙 _ = (j.hom.app _ ≫ 𝟙 _) ≫ _
  rw [reassoc_of% h₁, h₂]
  simp

end Glue

section Lift

variable {D : ShapeClass.{v, t}} {I : Type v} {A : Type u₁} [Category.{v} A]
  {R : Type u} [Category.{v} R] {Y Z : Slice R}

/-- The functor `G : A → R`, whose values on the base are the images of the objects `y`, is lifted
after `m`. -/
def Slice.LiftsTo (D : ShapeClass.{v, t}) (G : A ⥤ R) (b : I → A) (y : I → Y.cat)
    (e : ∀ x, Y.fn.obj (y x) ≅ G.obj (b x)) (Z : Slice R) (m : Y ⟶ Z) : Prop :=
  ∃ (T : A ⥤ Z.cat) (q : T ⋙ Z.fn ⟶ G) (r : ∀ x, T.obj (b x) ≅ (Slice.func m).obj (y x)),
    IsDFunctor D T ∧
      ∀ x, q.app (b x) = Z.fn.map (r x).hom ≫ m.iso.hom.app (y x) ≫ (e x).hom

variable {G : A ⥤ R} {b : I → A} {y : I → Y.cat} {e : ∀ x, Y.fn.obj (y x) ≅ G.obj (b x)}
  {m : Y ⟶ Z}

theorem Slice.isIso_of_lift (hb : ConditionG D b) (hZ : IsDFunctor D Z.fn) (hG : IsDFunctor D G)
    {T : A ⥤ Z.cat} (hT : IsDFunctor D T) (q : T ⋙ Z.fn ⟶ G)
    (r : ∀ x, T.obj (b x) ≅ (Slice.func m).obj (y x))
    (h : ∀ x, q.app (b x) = Z.fn.map (r x).hom ≫ m.iso.hom.app (y x) ≫ (e x).hom) : IsIso q :=
  hb.isIso (hT.comp D hZ) hG q fun x => by
    rw [h]
    infer_instance

theorem Slice.lift_comp {T : A ⥤ Z.cat} {q : T ⋙ Z.fn ⟶ G}
    {r : ∀ x, T.obj (b x) ≅ (Slice.func m).obj (y x)}
    (h : ∀ x, q.app (b x) = Z.fn.map (r x).hom ≫ m.iso.hom.app (y x) ≫ (e x).hom)
    {Z' : Slice R} (m' : Z ⟶ Z') (x : I) :
    (whiskerLeft T m'.iso.hom ≫ q).app (b x) = Z'.fn.map ((Slice.func m').mapIso (r x)).hom ≫
      (m ≫ m').iso.hom.app (y x) ≫ (e x).hom := by
  have h₁ : Z'.fn.map ((Slice.func m').map (r x).hom) ≫ m'.iso.hom.app _ =
    m'.iso.hom.app _ ≫ Z.fn.map (r x).hom := m'.iso.hom.naturality (r x).hom
  change m'.iso.hom.app _ ≫ q.app (b x) = Z'.fn.map ((Slice.func m').map (r x).hom) ≫
    (m'.iso.hom.app _ ≫ m.iso.hom.app (y x)) ≫ (e x).hom
  rw [Category.assoc, reassoc_of% h₁, h]

theorem Slice.LiftsTo.comp (h : Slice.LiftsTo D G b y e Z m) {Z' : Slice R} (m' : Z ⟶ Z')
    (hm : IsDFunctor D (Slice.func m')) : Slice.LiftsTo D G b y e Z' (m ≫ m') := by
  obtain ⟨T, q, r, hT, h⟩ := h
  exact ⟨T ⋙ Slice.func m', _, fun x => (Slice.func m').mapIso (r x), hT.comp D hm,
    Slice.lift_comp h m'⟩

/-- The lifting of a functor on `A'` from the lifting of its restriction along `F`. -/
theorem Slice.LiftsTo.of_comp {A' : Type u₁} [Category.{v} A'] {F : A ⥤ A'} {G' : A' ⥤ R}
    {e : ∀ x, Y.fn.obj (y x) ≅ G'.obj (F.obj (b x))} (T : A ⥤ Z.cat) (q : T ⋙ Z.fn ⟶ F ⋙ G')
    (r : ∀ x, T.obj (b x) ≅ (Slice.func m).obj (y x))
    (h : ∀ x, q.app (b x) = Z.fn.map (r x).hom ≫ m.iso.hom.app (y x) ≫ (e x).hom)
    (T' : A' ⥤ Z.cat) (hT' : IsDFunctor D T') (i : F ⋙ T' ≅ T)
    (hq : ∃ q' : T' ⋙ Z.fn ⟶ G', whiskerLeft F q' = whiskerRight i.hom Z.fn ≫ q) :
    Slice.LiftsTo D G' (fun x => F.obj (b x)) y e Z m := by
  obtain ⟨q', hq'⟩ := hq
  refine ⟨T', q', fun x => i.app (b x) ≪≫ r x, hT', fun x => ?_⟩
  refine (congrArg (fun α => NatTrans.app α (b x)) hq').trans ?_
  change Z.fn.map (i.hom.app (b x)) ≫ q.app (b x) = Z.fn.map (i.hom.app (b x) ≫ (r x).hom) ≫ _
  rw [h, Functor.map_comp, Category.assoc]

end Lift

namespace Seq

open TransfiniteFunctors

variable {D : ShapeClass.{v, t}} {Good : ∀ (R : Type (v + 1)) [Category.{v} R], Prop}
  {R : Type (v + 1)} [Category.{v} R] {I : Type v} {i : I → R}

/-- Arrows which are invertible in `R` are invertible in an extension. -/
theorem ext_invert (hG : GoodClass D Good) [HasDLimits D R] (s : Seq D Good i) {κ : Type v}
    {a b : κ → s.pt.cat} (w : ∀ k, a k ⟶ b k) (hw : ∀ k, IsIso (s.pt.fn.map (w k))) :
    s.Ext fun _ m => ∀ k, IsIso ((Slice.func m).map (w k)) := by
  obtain ⟨t, ht, γ, hγ⟩ := s.ext_adjoin hG b a fun k => inv (s.pt.fn.map (w k))
  let m := State.hom ht
  let w' (k : κ) := (Slice.func m).map (w k)
  have hw' (k : κ) : t.pt.fn.map (w' k) = _ := Slice.map_func (State.hom ht) (w k)
  have h₁ (k : κ) : t.pt.fn.map (w' k ≫ γ k) = t.pt.fn.map (𝟙 _) := by
    rw [Functor.map_comp, hw', hγ, CategoryTheory.Functor.map_id]
    simp only [Category.assoc, Iso.inv_hom_id_app_assoc, IsIso.hom_inv_id_assoc]
    exact Iso.hom_inv_id_app _ _
  have h₂ (k : κ) : t.pt.fn.map (γ k ≫ w' k) = t.pt.fn.map (𝟙 _) := by
    rw [Functor.map_comp, hw', hγ, CategoryTheory.Functor.map_id]
    simp only [Category.assoc, Iso.inv_hom_id_app_assoc, IsIso.inv_hom_id_assoc]
    exact Iso.hom_inv_id_app _ _
  obtain ⟨r, hr, h⟩ := t.ext_equalise hG (κ := κ ⊕ κ)
    (Sum.elim (fun k => (Slice.func m).obj (a k)) fun k => (Slice.func m).obj (b k))
    (Sum.elim (fun k => (Slice.func m).obj (a k)) fun k => (Slice.func m).obj (b k))
    (fun k => Sum.rec (fun k => w' k ≫ γ k) (fun k => γ k ≫ w' k) k)
    (fun k => Sum.rec (fun _ => 𝟙 _) (fun _ => 𝟙 _) k) (by rintro (k | k); exacts [h₁ k, h₂ k])
  let m' := State.hom hr
  exact .trans ht ⟨r, hr, fun k => ⟨(Slice.func m').map (γ k),
    ((Slice.func m').map_comp _ _).symm.trans ((h (.inl k)).trans ((Slice.func m').map_id _)),
    ((Slice.func m').map_comp _ _).symm.trans ((h (.inr k)).trans ((Slice.func m').map_id _))⟩⟩

variable {I₀ : Type v} {A : Type (v + 1)} [Category.{v} A] {b : I₀ → A}

/-- **The lifting of functors.** Let `G : A → R` be a `D`-functor on a stage of a basic sequence. If
its values on the base are the images of objects `y` of the last category of a basic sequence over
`R`, then `G` is lifted to an extension, with the given values on the base. -/
theorem ext_functor (hG : GoodClass D Good) [HasDLimits D R] (hb : Cellular.{w'} D b)
    (s : Seq D Good i) (G : A ⥤ R) (hG' : IsDFunctor D G) (y : I₀ → s.pt.cat)
    (e : ∀ x, s.pt.fn.obj (y x) ≅ G.obj (b x)) : s.Ext (Slice.LiftsTo D G b y e) := by
  induction hb generalizing s with
  | envelope b hb =>
    have := s.hasDLimits
    obtain ⟨T, hT, ⟨j⟩⟩ := hb.exists_lift s.pt.cat (Discrete.functor y)
    obtain ⟨q, hq⟩ := (hb.bijective R (T ⋙ s.pt.fn) G (hT.comp D s.isDFunctor_fn) hG').2
      (whiskerRight j.hom s.pt.fn ≫ Discrete.natTrans fun x => (e x.as).hom)
    refine .refl ⟨T, q, fun x => j.app ⟨x⟩, hT, fun x => ?_⟩
    refine (congrArg (fun α => NatTrans.app α ⟨x⟩) hq).trans ?_
    exact congrArg (s.pt.fn.map (j.hom.app ⟨x⟩) ≫ ·) (Category.id_comp _).symm
  | step b F _ hb hF ih =>
    have hFD : IsDFunctor D F := by
      rcases hF with ⟨_, _, h⟩ | ⟨_, _, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ <;> exact h.isDFunctor
    obtain ⟨t, ht, T, q, r, hT, h⟩ := ih s (F ⋙ G) (hFD.comp D hG') y e
    have hq : IsIso q := Slice.isIso_of_lift hb.conditionG t.isDFunctor_fn (hFD.comp D hG') hT q r h
    have hn {p p' : _} (u : p ⟶ p') : t.pt.fn.map (T.map u) ≫ q.app p' =
      q.app p ≫ G.map (F.map u) := q.naturality u
    have key (t' : Seq D Good i) (ht' : t ≤ t') (T' : _ ⥤ t'.pt.cat) (hT' : IsDFunctor D T')
        (j : F ⋙ T' ≅ T ⋙ Slice.func (State.hom ht')) (hq : ∃ q' : T' ⋙ t'.pt.fn ⟶ G,
          whiskerLeft F q' = whiskerRight j.hom t'.pt.fn ≫
            whiskerLeft T (State.hom ht').iso.hom ≫ q) :
        s.Ext (Slice.LiftsTo D G (fun x => F.obj (b x)) y e) :=
      .trans ht ⟨t', ht', .of_comp _ _ _ (Slice.lift_comp h (State.hom ht')) T' hT' j hq⟩
    obtain ⟨κ, w, h'⟩ | ⟨κ, a, a', f, g, h'⟩ | ⟨κ, a, a', γ, h'⟩ := hF
    · obtain ⟨t', ht', hw⟩ := t.ext_invert hG (fun k => T.map (w k).hom) fun k => by
        have := h'.isIso_map k
        have : IsIso (t.pt.fn.map (T.map (w k).hom) ≫ q.app (w k).right) := by
          rw [hn]
          infer_instance
        exact IsIso.of_isIso_comp_right _ (q.app (w k).right)
      have := t'.hasDLimits
      obtain ⟨T', hT', ⟨j⟩⟩ := h'.exists_lift t'.pt.cat (T ⋙ Slice.func (State.hom ht'))
        (hT.comp D (isDFunctor_hom ht')) hw
      exact key t' ht' T' hT' j
        ((h'.bijective R _ _ (hT'.comp D t'.isDFunctor_fn) hG').2 _)
    · obtain ⟨t', ht', hw⟩ := t.ext_equalise hG _ _ (fun k => T.map (f k)) (fun k => T.map (g k))
        fun k => by rw [← cancel_mono (q.app (a' k)), hn, hn, h'.map_eq]
      have := t'.hasDLimits
      obtain ⟨T', hT', ⟨j⟩⟩ := h'.exists_lift t'.pt.cat (T ⋙ Slice.func (State.hom ht'))
        (hT.comp D (isDFunctor_hom ht')) hw
      exact key t' ht' T' hT' j
        ((h'.bijective R _ _ (hT'.comp D t'.isDFunctor_fn) hG').2 _)
    · obtain ⟨t', ht', β, hβ⟩ := t.ext_adjoin hG (fun k => T.obj (a k)) (fun k => T.obj (a' k))
        fun k => q.app (a k) ≫ G.map (γ k) ≫ inv (q.app (a' k))
      have := t'.hasDLimits
      let m := State.hom ht'
      obtain ⟨T', j, hT', hj⟩ := h'.exists_lift t'.pt.cat (T ⋙ Slice.func m) β
        (hT.comp D (isDFunctor_hom ht'))
      refine key t' ht' T' hT' j (h'.surjective R _ _ _ (hT'.comp D t'.isDFunctor_fn) hG'
        fun k => ?_)
      have h₁ : t'.pt.fn.map (T'.map (γ k)) ≫ t'.pt.fn.map (j.hom.app (a' k)) =
          t'.pt.fn.map (j.hom.app (a k)) ≫ t'.pt.fn.map (β k) := by
        rw [← Functor.map_comp, hj, Functor.map_comp]
      change t'.pt.fn.map (T'.map (γ k)) ≫ t'.pt.fn.map (j.hom.app (a' k)) ≫
        m.iso.hom.app (T.obj (a' k)) ≫ q.app (a' k) = (t'.pt.fn.map (j.hom.app (a k)) ≫
          m.iso.hom.app (T.obj (a k)) ≫ q.app (a k)) ≫ G.map (γ k)
      rw [reassoc_of% h₁, hβ]
      simp only [Category.assoc]
      rw [Iso.inv_hom_id_app_assoc, IsIso.inv_hom_id, Category.comp_id]
  | @colim K _ _ _ Ψ X _ B b c d hΨ₀ hΨ hX hb ih =>
    let E (k : K) : Ψ.obj k ⥤ X := Grothendieck.ι Ψ k ⋙ B
    have hE (k : K) : IsDFunctor D (E k) := hX.isPseudoCocone.2 k
    let e' (k : K) (x : I₀) : s.pt.fn.obj (y x) ≅ (E k ⋙ G).obj (b k x) :=
      e x ≪≫ G.mapIso (d.e k x).symm
    -- the functors on the terms
    obtain ⟨t, ht, h₀⟩ := s.exists_all hG (A := Shrink.{v} K)
      (fun k => Slice.LiftsTo D (E _ ⋙ G) (b ((equivShrink K).symm k)) y (e' _))
      (fun k t r h h' ht => ht.comp _ (isDFunctor_hom h')) fun k t ht => by
        obtain ⟨r, hr, T, q, r', hT, h⟩ := ih ((equivShrink K).symm k) t (E _ ⋙ G)
          ((hE _).comp D hG') (fun x => (Slice.func (State.hom ht)).obj (y x))
          fun x => (State.hom ht).iso.app (y x) ≪≫ e' _ x
        refine ⟨r, hr, T, q, r', hT, fun x => (h x).trans ?_⟩
        exact congrArg (_ ≫ ·) (Category.assoc _ _ _).symm
    have h₀ (k : K) : Slice.LiftsTo D (E k ⋙ G) (b k) y (e' k) t.pt (State.hom ht) := by
      obtain ⟨k, rfl⟩ := (equivShrink K).symm.surjective k
      exact h₀ k
    choose T q r hT hq using h₀
    let m := State.hom ht
    have hqi (k : K) : IsIso (q k) := Slice.isIso_of_lift (hb k).conditionG t.isDFunctor_fn
      ((hE k).comp D hG') (hT k) (q k) (r k) (hq k)
    -- the transformations between them
    let τ {k l : K} (f : k ⟶ l) : T k ⋙ t.pt.fn ⟶ ((Ψ.map f).toFunctor ⋙ T l) ⋙ t.pt.fn :=
      q k ≫ whiskerRight (Grothendieck.ιNatTrans f) (B ⋙ G) ≫
        whiskerLeft (Ψ.map f).toFunctor (inv (q l))
    let σ {k l : K} (f : k ⟶ l) (x : I₀) : (T k).obj (b k x) ⟶
        ((Ψ.map f).toFunctor ⋙ T l).obj (b k x) :=
      (r k x).hom ≫ (r l x).inv ≫ (T l).map (eqToHom (d.tr f x).symm)
    have hτ {k l : K} (f : k ⟶ l) (p) : (τ f).app p ≫ (q l).app _ =
        (q k).app p ≫ G.map (B.map (cocart f p)) := by
      simp [τ]
    have hσ {k l : K} (f : k ⟶ l) (x : I₀) : t.pt.fn.map (σ f x) = (τ f).app (b k x) := by
      have h₁ : t.pt.fn.map ((T l).map (eqToHom (d.tr f x).symm)) ≫ (q l).app _ =
        (q l).app (b l x) ≫ G.map (B.map ((Grothendieck.ι Ψ l).map (eqToHom (d.tr f x).symm))) :=
          (q l).naturality _
      have h₂ := congrArg G.map (d.compat_inv f x)
      rw [Functor.map_comp, Functor.map_comp] at h₂
      rw [← cancel_mono ((q l).app _), hτ, hq, Functor.map_comp, Functor.map_comp]
      simp only [Category.assoc]
      rw [h₁, hq]
      simp only [e', Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc]
      have h₃ : t.pt.fn.map (r l x).inv ≫ t.pt.fn.map (r l x).hom = 𝟙 _ := by
        rw [← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id]
      rw [h₂, reassoc_of% h₃]
    obtain ⟨u, hu, h₁⟩ := t.exists_all hG (A := Σ p : Shrink.{v} K × Shrink.{v} K,
        PLift ((equivShrink K).symm p.1 ≤ (equivShrink K).symm p.2))
      (fun p => Slice.Extends (b _) (σ (homOfLE p.2.down))) (fun k t r h h' ht => ht.comp _)
      fun p u hu => by
        have hm : IsDFunctor D (Slice.func (State.hom hu)) := isDFunctor_hom hu
        exact u.ext_trans hG (hb _) (T _ ⋙ Slice.func (State.hom hu))
          (((Ψ.map (homOfLE p.2.down)).toFunctor ⋙ T _) ⋙ Slice.func (State.hom hu))
          ((hT _).comp D hm) (((hΨ _).comp D (hT _)).comp D hm)
          (Slice.push (State.hom hu) (τ (homOfLE p.2.down)))
          (fun x => (Slice.func (State.hom hu)).map (σ (homOfLE p.2.down) x))
          fun x => Slice.map_eq_push (State.hom hu) (hσ _ x)
    have h₁ {k l : K} (f : k ⟶ l) : Slice.Extends (b k) (σ f) u.pt (State.hom hu) := by
      obtain ⟨k, rfl⟩ := (equivShrink K).symm.surjective k
      obtain ⟨l, rfl⟩ := (equivShrink K).symm.surjective l
      exact h₁ ⟨(k, l), ⟨leOfHom f⟩⟩
    choose θ hθ using @h₁
    let m' := State.hom hu
    have hm' : IsDFunctor D (Slice.func m') := isDFunctor_hom hu
    -- the functor on the 2-colimit
    have := u.hasDLimits
    obtain ⟨U, j, hU, hj⟩ := hX.exists_glue hΨ d (fun k => (hb k).conditionG)
      (fun k => T k ⋙ Slice.func m') (fun k => (hT k).comp D hm')
      (fun k x => (Slice.func m').mapIso (r k x)) (fun f => θ f) fun {k l} f x => by
        rw [hθ]
        change _ = (Slice.func m').map _ ≫ (Slice.func m').map _ ≫ (Slice.func m').map _
        rw [← Functor.map_comp, ← Functor.map_comp]
    let q' (k : K) : (T k ⋙ Slice.func m') ⋙ u.pt.fn ⟶ E k ⋙ G :=
      whiskerLeft (T k) m'.iso.hom ≫ q k
    have hq' {k l : K} (f : k ⟶ l) (p) : u.pt.fn.map ((θ f).app p) ≫ (q' l).app _ =
        (q' k).app p ≫ G.map (B.map (cocart f p)) := by
      have h₂ : u.pt.fn.map ((θ f).app p) = _ := congrArg (fun α => NatTrans.app α p)
        (Slice.push_eq m' (hb k).conditionG u.isDFunctor_fn ((hT k).comp D hm')
          (((hΨ f).comp D (hT l)).comp D hm') (hσ f) (θ f) (hθ f))
      rw [h₂]
      change (m'.iso.hom.app _ ≫ (τ f).app p ≫ m'.iso.inv.app _) ≫ m'.iso.hom.app _ ≫
        (q l).app _ = (m'.iso.hom.app _ ≫ (q k).app p) ≫ _
      simp only [Category.assoc]
      rw [Iso.inv_hom_id_app_assoc, hτ]
    let α (k : K) : Grothendieck.ι Ψ k ⋙ (B ⋙ U ⋙ u.pt.fn) ⟶ Grothendieck.ι Ψ k ⋙ (B ⋙ G) :=
      whiskerRight (j k).hom u.pt.fn ≫ q' k
    obtain ⟨Q, hQ⟩ := (hX.bijective R (U ⋙ u.pt.fn) G (hU.comp D u.isDFunctor_fn) hG').2
      { app := fun a => (α a.base).app a.fiber
        naturality := fun _ _ a => naturality_of_fibres α (fun {k l} f p => by
          change u.pt.fn.map (U.map (B.map (cocart f p))) ≫ u.pt.fn.map ((j l).hom.app _) ≫
            (q' l).app _ = (u.pt.fn.map ((j k).hom.app p) ≫ (q' k).app p) ≫ _
          rw [← Functor.map_comp_assoc, hj, Functor.map_comp_assoc, hq', Category.assoc]
          rfl) a }
    obtain ⟨k⟩ := ‹Nonempty K›
    refine .trans ht ⟨u, hu, U, Q, fun x => (U.mapIso (d.e k x)).symm ≪≫ (j k).app (b k x) ≪≫
      (Slice.func m').mapIso (r k x), hU, fun x => ?_⟩
    have h₂ : u.pt.fn.map (U.map (d.e k x).hom) ≫ Q.app (c x) =
      Q.app (B.obj ⟨k, b k x⟩) ≫ G.map (d.e k x).hom := Q.naturality (d.e k x).hom
    have h₃ : Q.app (B.obj ⟨k, b k x⟩) = u.pt.fn.map ((j k).hom.app (b k x)) ≫
      (q' k).app (b k x) := congrArg (fun β => NatTrans.app β (⟨k, b k x⟩ : Grothendieck Ψ)) hQ
    have h₄ : (q' k).app (b k x) = _ := Slice.lift_comp (hq k) m' x
    rw [← cancel_epi (u.pt.fn.map (U.map (d.e k x).hom)), h₂, h₃, h₄]
    have h₅ : G.map (d.e k x).inv ≫ G.map (d.e k x).hom = 𝟙 _ := by
      rw [← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id]
    have h₆ : u.pt.fn.map (U.map (d.e k x).hom) ≫ u.pt.fn.map (U.map (d.e k x).inv) = 𝟙 _ := by
      rw [← Functor.map_comp, ← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id,
        CategoryTheory.Functor.map_id]
    simp only [e', Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Functor.mapIso_inv,
      Category.assoc, Functor.map_comp, h₅, reassoc_of% h₆, Category.comp_id]
    rfl
  | iso b b' e' _ ih =>
    obtain ⟨t, ht, T, q, r, hT, h⟩ := ih s G hG' y fun x => e x ≪≫ G.mapIso (e' x).symm
    refine ⟨t, ht, T, q, fun x => T.mapIso (e' x).symm ≪≫ r x, hT, fun x => ?_⟩
    have h₁ : t.pt.fn.map (T.map (e' x).inv) ≫ q.app (b x) = q.app (b' x) ≫ G.map (e' x).inv :=
      q.naturality (e' x).inv
    rw [← cancel_mono (G.map (e' x).inv), ← h₁, h]
    simp

end Seq

end

end Buffalo.RelativeLimits
