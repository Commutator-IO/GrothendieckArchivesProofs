/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.RelativeLimits
import Grothendieck.Attr

/-!
# From pseudo-cocones to strict cocones

Let `Ψ` be a functor from a linear order `K` to the categories. A pseudo-cocone on `Ψ` with vertex
`X` is a functor from the Grothendieck construction `∫ Ψ` to `X` which inverts the cocartesian
arrows. We prove that `X` can be replaced by an equivalent category for which the pseudo-cocone
comes from a cocone, in the strict sense: the objects of the new category are those of `X` and the
elements of the colimit of the sets of objects.

## Main results

* `exists_strict_cocone`: the statement above.

## References

* used for the Buffalo lectures on topos theory (1973), video `4gynb9uTEE4`, 2:03:54
-/

@[expose] public section

universe v u v₁ u₁

open CategoryTheory Limits Functor

namespace Buffalo.RelativeLimits

noncomputable section

/-! ## Inverting a class of arrows which can be made identities -/

section Abstract

variable {P : Type u₁} [Category.{v₁} P]

/-- A class of arrows stable under composition, containing the identities, with at most one arrow
between two objects, and such that two arrows with the same source can be completed. -/
structure IsThinOre (T : MorphismProperty P) : Prop where
  id (x : P) : T (𝟙 x)
  comp {x y z : P} (f : x ⟶ y) (g : y ⟶ z) : T f → T g → T (f ≫ g)
  thin {x y : P} (f g : x ⟶ y) : T f → T g → f = g
  ore {x y z : P} (f : x ⟶ y) (g : x ⟶ z) : T f → T g →
    ∃ (w : P) (p : y ⟶ w) (q : z ⟶ w), T p ∧ T q

variable {T : MorphismProperty P} (hT : IsThinOre T)

include hT

/-- Two objects are related if they have arrows of `T` to the same object. -/
def rel : Setoid P where
  r x y := ∃ (z : P) (f : x ⟶ z) (g : y ⟶ z), T f ∧ T g
  iseqv :=
    { refl := fun x => ⟨x, 𝟙 x, 𝟙 x, hT.id x, hT.id x⟩
      symm := fun ⟨z, f, g, hf, hg⟩ => ⟨z, g, f, hg, hf⟩
      trans := fun ⟨z, f, g, hf, hg⟩ ⟨z', f', g', hf', hg'⟩ => by
        obtain ⟨w, p, q, hp, hq⟩ := hT.ore g f' hg hf'
        exact ⟨w, f ≫ p, g' ≫ q, hT.comp _ _ hf hp, hT.comp _ _ hg' hq⟩ }

variable {X : Type u} [Category.{v} X] (G : P ⥤ X) (hG : ∀ {x y : P} (f : x ⟶ y), T f →
  IsIso (G.map f))

include hG

theorem exists_transport {x y : P} (h : (rel hT).r x y) : ∃ e : G.obj x ⟶ G.obj y,
    IsIso e ∧ ∀ (z : P) (f : x ⟶ z) (g : y ⟶ z), T f → T g → e ≫ G.map g = G.map f := by
  obtain ⟨z, f, g, hf, hg⟩ := h
  have := hG f hf
  have := hG g hg
  refine ⟨G.map f ≫ inv (G.map g), inferInstance, fun z' f' g' hf' hg' => ?_⟩
  obtain ⟨w, p, q, hp, hq⟩ := hT.ore f f' hf hf'
  have := hG q hq
  have h₁ : f ≫ p = f' ≫ q := hT.thin _ _ (hT.comp _ _ hf hp) (hT.comp _ _ hf' hq)
  have h₂ : g ≫ p = g' ≫ q := hT.thin _ _ (hT.comp _ _ hg hp) (hT.comp _ _ hg' hq)
  rw [← cancel_mono (G.map q), Category.assoc, Category.assoc, ← G.map_comp, ← h₂, G.map_comp,
    IsIso.inv_hom_id_assoc, ← G.map_comp, h₁, G.map_comp]

/-- The canonical arrow from `G x` to the value of `G` at the representative of a class `c`. -/
def kap (x : P) (c : Quotient (rel hT)) (h : Quotient.mk _ x = c) : G.obj x ⟶ G.obj c.out :=
  (exists_transport hT G hG (Quotient.exact (h.trans c.out_eq.symm))).choose

theorem isIso_kap (x : P) (c : Quotient (rel hT)) (h : Quotient.mk _ x = c) :
    IsIso (kap hT G hG x c h) :=
  (exists_transport hT G hG (Quotient.exact (h.trans c.out_eq.symm))).choose_spec.1

theorem kap_map (x : P) (c : Quotient (rel hT)) (h : Quotient.mk _ x = c) (z : P) (f : x ⟶ z)
    (g : c.out ⟶ z) (hf : T f) (hg : T g) : kap hT G hG x c h ≫ G.map g = G.map f :=
  (exists_transport hT G hG (Quotient.exact (h.trans c.out_eq.symm))).choose_spec.2 z f g hf hg

theorem map_kap {x y : P} (f : x ⟶ y) (hf : T f) (c : Quotient (rel hT))
    (h : Quotient.mk _ x = c) (h' : Quotient.mk _ y = c) :
    G.map f ≫ kap hT G hG y c h' = kap hT G hG x c h := by
  obtain ⟨z, g, g', hg, hg'⟩ : (rel hT).r y c.out := Quotient.exact (h'.trans c.out_eq.symm)
  have := hG g' hg'
  rw [← cancel_mono (G.map g'), Category.assoc, kap_map hT G hG y c h' z g g' hg hg',
    kap_map hT G hG x c h z (f ≫ g) g' (hT.comp _ _ hf hg) hg', G.map_comp]

/-- The objects of the new category and their images in `X`. -/
def newObj : X ⊕ Quotient (rel hT) → X
  | .inl x => x
  | .inr c => G.obj c.out

/-- The canonical arrow is an isomorphism. -/
def kapIso (x : P) (c : Quotient (rel hT)) (h : Quotient.mk _ x = c) : G.obj x ≅ G.obj c.out :=
  haveI := isIso_kap hT G hG x c h
  asIso (kap hT G hG x c h)

/-- The new category. -/
abbrev NewCat : Type (max u u₁) := InducedCategory X (newObj hT G)

omit hG in
/-- The object of the new category defined by a class. -/
abbrev cls (c : Quotient (rel hT)) : NewCat hT G := (Sum.inr c : X ⊕ Quotient (rel hT))

omit hG in
/-- An arrow between classes. -/
def clsHom {c c' : Quotient (rel hT)} (f : G.obj c.out ⟶ G.obj c'.out) : cls hT G c ⟶ cls hT G c' :=
  InducedCategory.homMk f

omit hG in
theorem clsHom_comp {c c' c'' : Quotient (rel hT)} (f : G.obj c.out ⟶ G.obj c'.out)
    (g : G.obj c'.out ⟶ G.obj c''.out) : clsHom hT G f ≫ clsHom hT G g = clsHom hT G (f ≫ g) := rfl

/-- The new functor. -/
def newFunctor : P ⥤ NewCat hT G where
  obj x := cls hT G (Quotient.mk _ x)
  map {x y} f :=
    clsHom hT G ((kapIso hT G hG x _ rfl).inv ≫ G.map f ≫ (kapIso hT G hG y _ rfl).hom)
  map_id x := by
    rw [G.map_id, Category.id_comp, Iso.inv_hom_id]
    rfl
  map_comp {x y z} f g := by
    rw [clsHom_comp]
    simp

theorem kap_eq (x : P) (c c' : Quotient (rel hT)) (h : Quotient.mk _ x = c)
    (h' : Quotient.mk _ x = c') (e : cls hT G c = cls hT G c') :
    clsHom hT G ((kapIso hT G hG x c h).inv ≫ (kapIso hT G hG x c' h').hom) = eqToHom e := by
  subst h h'
  rw [Iso.inv_hom_id]
  rfl

/-- A functor which inverts the arrows of `T` is, up to an equivalence of the category of values, a
functor which transforms them into identities. -/
theorem exists_strict : ∃ (X' : Type (max u u₁)) (_ : Category.{v} X') (c : P ⥤ X') (q : X' ⥤ X),
    q.IsEquivalence ∧ Nonempty (c ⋙ q ≅ G) ∧
      ∀ {x y : P} (f : x ⟶ y), T f → ∃ h : c.obj x = c.obj y, c.map f = eqToHom h := by
  let q : NewCat hT G ⥤ X := inducedFunctor _
  have : q.EssSurj := ⟨fun x => ⟨(Sum.inl x : X ⊕ Quotient (rel hT)), ⟨Iso.refl _⟩⟩⟩
  let e (x : P) : (newFunctor hT G hG ⋙ q).obj x ≅ G.obj x := (kapIso hT G hG x _ rfl).symm
  refine ⟨NewCat hT G, inferInstance, newFunctor hT G hG, q, { },
    ⟨NatIso.ofComponents e fun {x y} f => ?_⟩, fun {x y} f hf => ?_⟩
  · change ((kapIso hT G hG x _ rfl).inv ≫ G.map f ≫ (kapIso hT G hG y _ rfl).hom) ≫
      (kapIso hT G hG y _ rfl).inv = (kapIso hT G hG x _ rfl).inv ≫ G.map f
    simp
  · have h : Quotient.mk (rel hT) x = Quotient.mk _ y :=
      Quotient.sound ⟨y, f, 𝟙 y, hf, hT.id y⟩
    have h' : (newFunctor hT G hG).obj x = (newFunctor hT G hG).obj y := congrArg (cls hT G) h
    refine ⟨h', Eq.trans ?_ (kap_eq hT G hG x _ _ rfl h h')⟩
    exact congrArg (fun a => clsHom hT G ((kapIso hT G hG x _ rfl).inv ≫ a))
      (map_kap hT G hG f hf _ h rfl)

end Abstract

/-! ## The Grothendieck construction -/

section Grothendieck

variable {K : Type v} [LinearOrder K] (Ψ : K ⥤ Cat.{v, v + 1})

/-- The arrows `x ⟶ y` of the Grothendieck construction for which `y` is the direct image
of `x`. -/
def transp : MorphismProperty (Grothendieck Ψ) :=
  fun x y f => ∃ h : (Ψ.map f.base).toFunctor.obj x.fiber = y.fiber, f.fiber = eqToHom h

theorem isThinOre_transp : IsThinOre (transp Ψ) where
  id x := ⟨by rw [Grothendieck.id_base, Ψ.map_id]; rfl, rfl⟩
  comp {x y z} f g := by
    rintro ⟨h, hf⟩ ⟨h', hg⟩
    have e : (Ψ.map (f ≫ g).base).toFunctor.obj x.fiber = z.fiber := by
      rw [Grothendieck.comp_base, Ψ.map_comp]
      exact (congrArg _ h).trans h'
    refine ⟨e, ?_⟩
    rw [Grothendieck.comp_fiber, hf, hg, eqToHom_map, eqToHom_trans, eqToHom_trans]
  thin {x y} f g := by
    rintro ⟨h, hf⟩ ⟨h', hg⟩
    refine Grothendieck.ext _ _ (Subsingleton.elim _ _) ?_
    rw [hf, hg, eqToHom_trans]
  ore {x y z} f g := by
    rintro ⟨h, -⟩ ⟨h', -⟩
    let m := max y.base z.base
    have hy : y.base ≤ m := le_max_left _ _
    have hz : z.base ≤ m := le_max_right _ _
    have e {x y : Grothendieck Ψ} (f : x ⟶ y) (h : (Ψ.map f.base).toFunctor.obj x.fiber = y.fiber)
        (hy : y.base ≤ m) (hx : x.base ≤ m) : (Ψ.map (homOfLE hy)).toFunctor.obj y.fiber =
          (Ψ.map (homOfLE hx)).toFunctor.obj x.fiber := by
      rw [← h, show homOfLE hx = f.base ≫ homOfLE hy from Subsingleton.elim _ _, Ψ.map_comp]
      rfl
    have hx : x.base ≤ m := (leOfHom f.base).trans hy
    let w : Grothendieck Ψ := ⟨m, (Ψ.map (homOfLE hx)).toFunctor.obj x.fiber⟩
    let p : y ⟶ w := ⟨homOfLE hy, eqToHom (e f h hy hx)⟩
    let q : z ⟶ w := ⟨homOfLE hz, eqToHom (e g h' hz hx)⟩
    exact ⟨w, p, q, ⟨e f h hy hx, rfl⟩, ⟨e g h' hz hx, rfl⟩⟩

omit [LinearOrder K] in
theorem cat_eqToHom_app {A B : Cat.{v, v + 1}} {F G : A ⟶ B} (h : F = G) (x : A) :
    (eqToHom h).toNatTrans.app x = eqToHom (congrArg (fun F => F.toFunctor.obj x) h) := by
  subst h
  rfl

theorem ιNatTrans_nat {k l : K} (f : k ⟶ l) {x y : Ψ.obj k} (a : x ⟶ y) :
    (Grothendieck.ι Ψ k).map a ≫
      (⟨f, 𝟙 _⟩ : (⟨k, y⟩ : Grothendieck Ψ) ⟶ ⟨l, (Ψ.map f).toFunctor.obj y⟩) =
    (⟨f, 𝟙 _⟩ : (⟨k, x⟩ : Grothendieck Ψ) ⟶ ⟨l, (Ψ.map f).toFunctor.obj x⟩) ≫
      (Grothendieck.ι Ψ l).map ((Ψ.map f).toFunctor.map a) :=
  (Grothendieck.ιNatTrans f).naturality a

theorem factor {x y : Grothendieck Ψ} (f : x ⟶ y) :
    f = (⟨f.base, 𝟙 _⟩ : x ⟶ ⟨y.base, (Ψ.map f.base).toFunctor.obj x.fiber⟩) ≫
      (Grothendieck.ι Ψ y.base).map f.fiber := by
  refine Grothendieck.ext _ _ (Category.comp_id _).symm ?_
  have e : (Ψ.map (𝟙 y.base)).toFunctor.obj ((Ψ.map f.base).toFunctor.obj x.fiber) =
      (Ψ.map f.base).toFunctor.obj x.fiber := by
    rw [Ψ.map_id]
    rfl
  have e' : (Ψ.map (f.base ≫ 𝟙 y.base)).toFunctor.obj x.fiber =
      (Ψ.map (𝟙 y.base)).toFunctor.obj ((Ψ.map f.base).toFunctor.obj x.fiber) := by
    rw [Ψ.map_comp]
    rfl
  have h₁ : (Ψ.map (𝟙 y.base)).toFunctor.map (𝟙 ((Ψ.map f.base).toFunctor.obj x.fiber)) ≫
      eqToHom e ≫ f.fiber = eqToHom e ≫ f.fiber := by
    refine (congrArg (· ≫ eqToHom e ≫ f.fiber) ((Ψ.map (𝟙 y.base)).toFunctor.map_id _)).trans ?_
    exact Category.id_comp _
  refine Eq.trans ?_ (congrArg (fun a => eqToHom e' ≫ a) h₁).symm
  exact (eqToHom_trans_assoc _ _ _).symm

/-- **From pseudo-cocones to strict cocones.** A pseudo-cocone on a functor from a linear order to
the categories is, up to an equivalence of the vertex, a strict cocone. -/
theorem exists_strict_cocone {X : Type (v + 1)} [Category.{v} X] (G : Grothendieck Ψ ⥤ X)
    (hG : ∀ {x y : Grothendieck Ψ} (f : x ⟶ y), IsIso f.fiber → IsIso (G.map f)) :
    ∃ (c : Cocone Ψ) (q : c.pt ⥤ X), q.IsEquivalence ∧ Nonempty (coconeFunctor Ψ c ⋙ q ≅ G) := by
  obtain ⟨X', _, c, q, hq, ⟨e⟩, hc⟩ := exists_strict (isThinOre_transp Ψ) G fun f ⟨h, hf⟩ =>
    hG f (hf ▸ inferInstance)
  let u {k l : K} (f : k ⟶ l) (x : Ψ.obj k) :
    (⟨k, x⟩ : Grothendieck Ψ) ⟶ ⟨l, (Ψ.map f).toFunctor.obj x⟩ := ⟨f, 𝟙 _⟩
  have hu {k l : K} (f : k ⟶ l) (x : Ψ.obj k) := hc (u f x) ⟨rfl, rfl⟩
  have hn {k l : K} (f : k ⟶ l) {x y : Ψ.obj k} (a : x ⟶ y) :
      (Grothendieck.ι Ψ k).map a ≫ u f y =
        u f x ≫ (Grothendieck.ι Ψ l).map ((Ψ.map f).toFunctor.map a) := (ιNatTrans_nat Ψ f a)
  have hs {k l : K} (f : k ⟶ l) :
      (Ψ.map f).toFunctor ⋙ Grothendieck.ι Ψ l ⋙ c = Grothendieck.ι Ψ k ⋙ c := by
    refine CategoryTheory.Functor.ext (fun x => (hu f x).choose.symm) fun x y a => ?_
    have h : c.map ((Grothendieck.ι Ψ k).map a) ≫ eqToHom (hu f y).choose =
        eqToHom (hu f x).choose ≫ c.map ((Grothendieck.ι Ψ l).map ((Ψ.map f).toFunctor.map a)) :=
      (congrArg (c.map ((Grothendieck.ι Ψ k).map a) ≫ ·) (hu f y).choose_spec.symm).trans
        (((c.map_comp _ _).symm.trans ((congrArg c.map (hn f a)).trans (c.map_comp _ _))).trans
          (congrArg (· ≫ c.map ((Grothendieck.ι Ψ l).map ((Ψ.map f).toFunctor.map a)))
            (hu f x).choose_spec))
    exact (eqToHom_comp_iff _ _ _).1 h.symm
  let s : Cocone Ψ :=
    { pt := Cat.of X'
      ι :=
        { app := fun k => (Grothendieck.ι Ψ k ⋙ c).toCatHom
          naturality := fun k l f => Cat.Hom.ext (hs f) } }
  let e' : coconeFunctor Ψ s ≅ c := NatIso.ofComponents (fun x => Iso.refl (c.obj x))
    fun {x y} f => by
      have h₂ : c.map f = eqToHom (hu f.base x.fiber).choose ≫
          c.map ((Grothendieck.ι Ψ y.base).map f.fiber) :=
        ((congrArg c.map (factor Ψ f)).trans (c.map_comp _ _)).trans
          (congrArg (· ≫ c.map ((Grothendieck.ι Ψ y.base).map f.fiber))
            (hu f.base x.fiber).choose_spec)
      refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
      refine Eq.trans ?_ h₂.symm
      exact congrArg (· ≫ c.map ((Grothendieck.ι Ψ y.base).map f.fiber))
        (cat_eqToHom_app (s.ι.naturality f.base).symm x.fiber)
  exact ⟨s, q, hq, ⟨isoWhiskerRight e' q ≪≫ e⟩⟩

end Grothendieck

end

end Buffalo.RelativeLimits
