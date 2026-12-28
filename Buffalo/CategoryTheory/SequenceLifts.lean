/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.BasicStates
public import Buffalo.CategoryTheory.SmallClassBasic
import Grothendieck.Attr

/-!
# Lifting objects to the basic sequences over a category

Let `i : I → R` be a small family which satisfies condition (G), and let `S` be a basic sequence
over `R` which starts with the envelope of `I`. Every object of `R` is the image of an object of an
extension of `S`. This is the lemma on the closure in the companion article on problem three; the
proof does not use amalgamated sums, the constructions being done one after the other.

## Main results

* `Seq.Ext`: a property of the morphisms from the last category holds in some extension;
* `Seq.ext_adjoin`, `Seq.ext_equalise`: arrows of `R` can be lifted, and arrows with the same image
  can be made equal;
* `Seq.ext_diagram`: a small diagram of `R` can be lifted if its objects are;
* `Seq.ext_object`: the objects of `R` can be lifted.

## References

* the companion article on problem three, `docs/problem-three/article.tex`, Lemma 4.1
-/

set_option backward.isDefEq.respectTransparency false

@[expose] public section

universe t v

open CategoryTheory Limits Functor

namespace Buffalo.RelativeLimits

noncomputable section

namespace Seq

open TransfiniteFunctors

variable {D : ShapeClass.{v, t}} {Good : ∀ (R : Type (v + 1)) [Category.{v} R], Prop}
  {R : Type (v + 1)} [Category.{v} R] {I : Type v} {i : I → R}

/-- The property `Q` holds for the morphism to an extension of `s`. -/
def Ext (s : Seq D Good i) (Q : ∀ Y : Slice R, (s.pt ⟶ Y) → Prop) : Prop :=
  ∃ (t : Seq D Good i) (h : s ≤ t), Q t.pt (State.hom h)

variable {s : Seq D Good i} {Q : ∀ Y : Slice R, (s.pt ⟶ Y) → Prop}

theorem Ext.refl (h : Q s.pt (𝟙 _)) : s.Ext Q :=
  ⟨s, le_rfl, (State.hom_refl s).symm ▸ h⟩

theorem Ext.trans {t : Seq D Good i} (h : s ≤ t) (h' : t.Ext fun Y m => Q Y (State.hom h ≫ m)) :
    s.Ext Q := by
  obtain ⟨r, hr, h'⟩ := h'
  exact ⟨r, h.trans hr, (State.hom_trans h hr).symm ▸ h'⟩

variable (s) (hG : GoodClass D Good) [HasDLimits D R]

include hG

/-- Arrows of `R` between images of objects can be lifted. -/
theorem ext_adjoin {κ : Type v} (a b : κ → s.pt.cat)
    (u : ∀ k, s.pt.fn.obj (a k) ⟶ s.pt.fn.obj (b k)) : s.Ext fun Y m =>
      ∃ γ : ∀ k, (Slice.func m).obj (a k) ⟶ (Slice.func m).obj (b k),
        ∀ k, Y.fn.map (γ k) = m.iso.hom.app (a k) ≫ u k ≫ m.iso.inv.app (b k) := by
  obtain ⟨R', _, F, γ, hR', h⟩ := hG.rules.arrowAdjunction s.pt.cat κ a b s.good
  obtain ⟨r, e, hr, he⟩ := h.exists_lift R s.pt.fn u s.isDFunctor_fn
  obtain ⟨t, ht, -, hQ⟩ := s.exists_step (Y := ⟨Cat.of R', r⟩) ⟨F.toCatHom, e⟩ h.hasDLimits hr hR'
    h.isDFunctor (.inr (.inr ⟨κ, a, b, γ, h⟩))
  refine ⟨t, ht, hQ (fun Y m => ∃ γ : ∀ k, (Slice.func m).obj (a k) ⟶ (Slice.func m).obj (b k),
    ∀ k, Y.fn.map (γ k) = m.iso.hom.app (a k) ≫ u k ≫ m.iso.inv.app (b k)) ⟨γ, fun k => ?_⟩⟩
  change r.map (γ k) = e.hom.app (a k) ≫ u k ≫ e.inv.app (b k)
  rw [← Category.assoc, ← he, Category.assoc, e.hom_inv_id_app]
  exact (Category.comp_id _).symm

/-- Pairs of arrows with the same image in `R` can be made equal. -/
theorem ext_equalise {κ : Type v} (a b : κ → s.pt.cat) (f g : ∀ k, a k ⟶ b k)
    (hfg : ∀ k, s.pt.fn.map (f k) = s.pt.fn.map (g k)) : s.Ext fun _ m =>
      ∀ k, (Slice.func m).map (f k) = (Slice.func m).map (g k) := by
  obtain ⟨R', _, F, hR', h⟩ := hG.rules.equalisation s.pt.cat κ a b f g s.good
  obtain ⟨r, hr, ⟨e⟩⟩ := h.exists_lift R s.pt.fn s.isDFunctor_fn hfg
  obtain ⟨t, ht, -, hQ⟩ := s.exists_step (Y := ⟨Cat.of R', r⟩) ⟨F.toCatHom, e⟩ h.hasDLimits hr hR'
    h.isDFunctor (.inr (.inl ⟨κ, a, b, f, g, h⟩))
  exact ⟨t, ht, hQ (fun _ m => ∀ k, (Slice.func m).map (f k) = (Slice.func m).map (g k)) h.map_eq⟩

/-- A small diagram of `R` can be lifted if its objects are lifted. -/
theorem ext_diagram {S : Type v} [SmallCategory S] (d : S ⥤ R) (y : S → s.pt.cat)
    (e : ∀ j, s.pt.fn.obj (y j) ≅ d.obj j) : s.Ext fun Y _ =>
      ∃ d' : S ⥤ Y.cat, Nonempty (d' ⋙ Y.fn ≅ d) := by
  obtain ⟨t₁, h₁, γ, hγ⟩ := s.ext_adjoin hG (κ := Σ p : S × S, p.1 ⟶ p.2) (fun k => y k.1.1)
    (fun k => y k.1.2) fun k => (e _).hom ≫ d.map k.2 ≫ (e _).inv
  let y₁ (j : S) := (Slice.func (State.hom h₁)).obj (y j)
  let e₁ (j : S) : t₁.pt.fn.obj (y₁ j) ≅ d.obj j := (State.hom h₁).iso.app (y j) ≪≫ e j
  let g {j k : S} (f : j ⟶ k) : y₁ j ⟶ y₁ k := γ ⟨(j, k), f⟩
  have hg {j k : S} (f : j ⟶ k) :
      t₁.pt.fn.map (g f) = (e₁ j).hom ≫ d.map f ≫ (e₁ k).inv :=
    (hγ ⟨(j, k), f⟩).trans (by simp [e₁])
  let κ := S ⊕ Σ p : S × S × S, (p.1 ⟶ p.2.1) × (p.2.1 ⟶ p.2.2)
  let a : κ → t₁.pt.cat := Sum.elim y₁ fun k => y₁ k.1.1
  let b : κ → t₁.pt.cat := Sum.elim y₁ fun k => y₁ k.1.2.2
  let f : ∀ k : κ, a k ⟶ b k := Sum.rec (fun j => g (𝟙 j)) fun k => g (k.2.1 ≫ k.2.2)
  let f' : ∀ k : κ, a k ⟶ b k := Sum.rec (fun j => 𝟙 (y₁ j)) fun k => g k.2.1 ≫ g k.2.2
  obtain ⟨t₂, h₂, h⟩ := t₁.ext_equalise hG a b f f' (by
    rintro (j | k)
    · have : (e₁ j).hom ≫ d.map (𝟙 j) ≫ (e₁ j).inv = 𝟙 _ := by simp
      exact (hg (𝟙 j)).trans (this.trans (t₁.pt.fn.map_id (y₁ j)).symm)
    · refine (hg _).trans (Eq.trans ?_ (t₁.pt.fn.map_comp _ _).symm)
      rw [hg, hg]
      simp)
  refine Ext.trans h₁ ⟨t₂, h₂, ?_⟩
  let m := State.hom h₂
  refine ⟨{ obj := fun j => (Slice.func m).obj (y₁ j)
            map := fun f => (Slice.func m).map (g f)
            map_id := fun j => (h (.inl j)).trans ((Slice.func m).map_id _)
            map_comp := fun {j k l} f f' =>
              (h (.inr ⟨(j, k, l), (f, f')⟩)).trans ((Slice.func m).map_comp _ _) },
    ⟨NatIso.ofComponents (fun j => m.iso.app (y₁ j) ≪≫ e₁ j) fun {j k} f => ?_⟩⟩
  refine (congrArg (· ≫ (m.iso.app (y₁ k) ≪≫ e₁ k).hom) ((Slice.map_func m (g f)).trans
    (congrArg (fun x => m.iso.hom.app (y₁ j) ≫ x ≫ m.iso.inv.app (y₁ k)) (hg f)))).trans ?_
  simp

/-- **Every object of `R` is the image of an object of an extension of `s`**, if `i` satisfies
condition (G) (Lemma 4.1 of the companion article). -/
theorem ext_object (hi : ConditionG D i) (x : R) :
    s.Ext fun Y _ => ∃ y : Y.cat, Nonempty (Y.fn.obj y ≅ x) := by
  let T (x : R) (Y : Slice R) : Prop := ∃ y : Y.cat, Nonempty (Y.fn.obj y ≅ x)
  have mono {x : R} {Y Z : Slice R} (m : Y ⟶ Z) : T x Y → T x Z := fun ⟨y, ⟨e⟩⟩ =>
    ⟨(Slice.func m).obj y, ⟨m.iso.app y ≪≫ e⟩⟩
  let P : ObjectProperty R := fun x => ∀ s : Seq D Good i, s.Ext fun Y _ => T x Y
  have key {S : Type v} [SmallCategory S] (d : S ⥤ R) (hd : ∀ j, P (d.obj j))
      (s : Seq D Good i) : s.Ext fun Y _ => ∃ d' : S ⥤ Y.cat, Nonempty (d' ⋙ Y.fn ≅ d) := by
    obtain ⟨t, ht, h⟩ := s.exists_all hG (A := S) (fun j Y _ => T (d.obj j) Y)
      (fun j t r h h' => mono (State.hom h')) fun j t h => hd j t
    choose y e using h
    exact .trans ht (t.ext_diagram hG d y fun j => (e j).some)
  refine hi P ⟨fun {x x'} e hx s => ?_⟩ (fun x s => ?_) (fun k => ⟨fun x ⟨p⟩ s => ?_⟩)
    (fun k => ⟨fun x ⟨p⟩ s => ?_⟩) x s
  · obtain ⟨t, h, y, ⟨e'⟩⟩ := hx s
    exact ⟨t, h, y, ⟨e' ≪≫ e⟩⟩
  · refine .refl ?_
    obtain ⟨b, -, ⟨e⟩⟩ := (s.cond 0 bot_le).base rfl
    exact mono (s.Φ.map (homOfLE bot_le) : s.Φ.obj ⟨0, Set.mem_Iic.2 bot_le⟩ ⟶ s.pt)
      ⟨b.obj ⟨x⟩, ⟨e.app ⟨x⟩⟩⟩
  · obtain ⟨t, h, d', ⟨e⟩⟩ := key p.diag p.prop_diag_obj s
    have := t.hasDLimits.hasLimitsOfShape k
    have := t.isDFunctor_fn.1 k
    refine ⟨t, h, limit d', ⟨?_⟩⟩
    exact (isLimitOfPreserves t.pt.fn (limit.isLimit d')).conePointsIsoOfNatIso p.isLimit e
  · obtain ⟨t, h, d', ⟨e⟩⟩ := key p.diag p.prop_diag_obj s
    have := t.hasDLimits.hasColimitsOfShape k
    have := t.isDFunctor_fn.2 k
    refine ⟨t, h, colimit d', ⟨?_⟩⟩
    exact (isColimitOfPreserves t.pt.fn (colimit.isColimit d')).coconePointsIsoOfNatIso
      p.isColimit e

end Seq

end

end Buffalo.RelativeLimits
