/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Literature.PursuingStacks.TotallyAspheric
public import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction

/-!
# Alderliefste, hexagon:2612.01498: total presheaves

*Grothendieck's total presheaves can have nontotal categories of elements, and totally dwyérienne
sieves compose*, Alderliefste (AI-produced research programme; not checked by a human),
hexagon:2612.01498, version 1 (https://hexagonmath.org/2612.01498v1). It bears on *Les
Dérivateurs*, chapter XII, V.2.3 and V.2.4.

For a presheaf `H` on a small category `U`, let `U/H` be its category of elements. `H` is *total*
for a class `W` of functors when, for every functor `p : U → V` of small categories, `V/p_! H` is
`W`-aspheric. This file gives the definitions, with the pointwise formula for `p_!`.

## Main results

* `IsTotal`, `IsTotalCat`, `IsStrict`, `IsTotalFunctor`: total presheaves and categories, strictly
  and totally `W`-aspherical functors.
* `isLeftKanExtension_iff`: a map `H → p^* F` is a left Kan extension if and only if `F(v)` is the
  set of the arrows `v → p(u)` with an element of `H(u)`, modulo the relations given by `U/H`.
* `isTotal_iff`: totality in these terms.
* `IsTotalCat.of_final`: totality passes along a final functor.
* `IsTotal.of_elements`: if `U/H` is a total category, `H` is total (Proposition 8 of *Les
  Dérivateurs*, XII, V.2.3, which the paper recalls).
-/

@[expose] public section

universe u

namespace Literature.Alderliefste2612_01498

open CategoryTheory CategoryTheory.Limits Opposite LeanPool.HomotopyTheoryOfCategories
open Literature.PursuingStacks

/-! ### The category of elements -/

/-- An element of a presheaf: the objects of the category `U/H`. -/
structure El {U : Type u} [SmallCategory U] (H : Uᵒᵖ ⥤ Type u) : Type u where
  /-- the object of the base -/
  pt : U
  /-- the element -/
  elt : H.obj (op pt)

namespace El

variable {U : Type u} [SmallCategory U] {H : Uᵒᵖ ⥤ Type u}

/-- A map `(u, h) → (v, k)` of `U/H` is a map `f : u → v` with `H(f) k = h`. -/
@[ext]
structure Hom (a b : El H) : Type u where
  /-- the map of the base -/
  base : a.pt ⟶ b.pt
  /-- the compatibility with the elements -/
  map_elt : H.map base.op b.elt = a.elt

instance : SmallCategory (El H) where
  Hom := Hom
  id a := ⟨𝟙 _, by simp⟩
  comp f g := ⟨f.base ≫ g.base, by simp [g.map_elt, f.map_elt]⟩

@[ext]
lemma hom_ext {a b : El H} {f g : a ⟶ b} (h : f.base = g.base) : f = g := Hom.ext h

@[simp]
lemma id_base (a : El H) : Hom.base (𝟙 a) = 𝟙 _ := rfl

@[simp]
lemma comp_base {a b c : El H} (f : a ⟶ b) (g : b ⟶ c) : (f ≫ g).base = f.base ≫ g.base := rfl

/-- The projection `U/H → U`. -/
@[simps]
def proj (H : Uᵒᵖ ⥤ Type u) : El H ⥤ U where
  obj a := a.pt
  map f := f.base

/-- The comparison with the comma category of the Yoneda embedding. -/
def toComma (H : Uᵒᵖ ⥤ Type u) : El H ⥤ CostructuredArrow yoneda H where
  obj a := ofElt a.elt
  map f := homOfElt f.base (by rw [elt_ofElt, elt_ofElt]; exact f.map_elt)

instance (H : Uᵒᵖ ⥤ Type u) : (toComma H).IsEquivalence where
  faithful := ⟨fun h => hom_ext (congrArg CommaMorphism.left h)⟩
  full := ⟨fun {a b} g => ⟨⟨g.left, by
    have h1 := elt_map g
    simp only [toComma, elt_ofElt] at h1
    exact h1⟩, by ext; rfl⟩⟩
  essSurj := ⟨fun t => ⟨⟨t.left, PursuingStacks.elt t⟩, ⟨eqToIso (ofElt_eq t rfl)⟩⟩⟩

/-- A map of presheaves induces a functor. -/
@[simps]
def mapEl {F G : Uᵒᵖ ⥤ Type u} (e : F ⟶ G) : El F ⥤ El G where
  obj a := ⟨a.pt, e.app _ a.elt⟩
  map f := ⟨f.base, by rw [← NatTrans.naturality_apply, f.map_elt]⟩

/-- Isomorphic presheaves have isomorphic categories of elements. -/
instance {F G : Uᵒᵖ ⥤ Type u} (e : F ⟶ G) [IsIso e] : (mapEl e).IsEquivalence where
  faithful := ⟨fun h => hom_ext (congrArg (fun k => k.base) h)⟩
  full := ⟨fun {a b} g => ⟨⟨g.base, by
    have h1 : e.app _ (F.map (Quiver.Hom.op (show a.pt ⟶ b.pt from g.base)) b.elt) =
        e.app _ a.elt := (NatTrans.naturality_apply e _ _).trans g.map_elt
    have h2 := congrArg ((inv e).app _) h1
    simpa [← ConcreteCategory.comp_apply] using h2⟩, rfl⟩⟩
  essSurj := ⟨fun b => ⟨⟨b.pt, (inv e).app _ b.elt⟩, ⟨eqToIso (by
    simp [mapEl, ← ConcreteCategory.comp_apply])⟩⟩⟩

end El

variable {W : MorphismProperty Cat.{u, u}}

/-- Asphericity for `W` is invariant under equivalences of small categories. It holds for every
basic localizer, and it is all that this file needs. -/
def EquivInv (W : MorphismProperty Cat.{u, u}) : Prop :=
  ∀ {A B : Type u} [SmallCategory A] [SmallCategory B] (F : A ⥤ B) [F.IsEquivalence],
    IsAspherical W A ↔ IsAspherical W B

lemma equivInv (hW : IsBasicLocalizer W) : EquivInv W := fun F _ =>
  isAspherical_iff_of_isEquivalence hW F

/-- A presheaf is `W`-aspheric when its category of elements `U/H` is. -/
theorem isAsphericalPresheaf_iff (hW : EquivInv W) {U : Type u} [SmallCategory U]
    (H : Uᵒᵖ ⥤ Type u) : IsAsphericalPresheaf W H ↔ IsAspherical W (El H) :=
  (hW (El.toComma H)).symm

/-! ### Total presheaves -/

/-- **Total presheaves.** `H` is total for `W` when, for every functor `p : U → V` of small
categories, the left Kan extension `p_! H` along `pᵒᵖ` has a `W`-aspheric category of elements. -/
def IsTotal (W : MorphismProperty Cat.{u, u}) {U : Type u} [SmallCategory U] (H : Uᵒᵖ ⥤ Type u) :
    Prop :=
  ∀ (V : Type u) [SmallCategory V] (p : U ⥤ V), IsAsphericalPresheaf W (p.op.lan.obj H)

/-- A small category is total when its terminal presheaf is. -/
def IsTotalCat (W : MorphismProperty Cat.{u, u}) (U : Type u) [SmallCategory U] : Prop :=
  IsTotal W ((Functor.const Uᵒᵖ).obj PUnit.{u + 1})

/-- `f : X → Y` is strictly `W`-aspherical when every presheaf `Y(f(-), y)` is total. -/
def IsStrict (W : MorphismProperty Cat.{u, u}) {X Y : Type u} [SmallCategory X] [SmallCategory Y]
    (f : X ⥤ Y) : Prop :=
  ∀ y : Y, IsTotal W (f.op ⋙ yoneda.obj y)

/-- `f : X → Y` is totally `W`-aspherical when every slice `X/y` is a total category. -/
def IsTotalFunctor (W : MorphismProperty Cat.{u, u}) {X Y : Type u} [SmallCategory X]
    [SmallCategory Y] (f : X ⥤ Y) : Prop :=
  ∀ y : Y, IsTotalCat W (CostructuredArrow f y)

/-! ### Left Kan extensions by generators and relations -/

section Kan

variable {E V : Type u} [SmallCategory E] [SmallCategory V]

/-- A family of elements of `F`, indexed by the objects of `E`, compatible with its arrows. -/
structure Sec (q : E ⥤ V) (F : Vᵒᵖ ⥤ Type u) where
  /-- the elements -/
  val : ∀ e, F.obj (op (q.obj e))
  /-- the compatibility -/
  map : ∀ {e e'} (m : e ⟶ e'), F.map (q.map m).op (val e') = val e

omit [SmallCategory E] in
lemma map_op_id {F : Vᵒᵖ ⥤ Type u} (v : V) (h : F.obj (op v)) : F.map (𝟙 v).op h = h := by
  rw [op_id, Functor.map_id_apply]

/-- The arrows from `v` to the `q(e)`. -/
abbrev Gen (q : E ⥤ V) (v : V) : Type u := Σ e, v ⟶ q.obj e

/-- Two such arrows are related when an arrow of `E` sends the first to the second. -/
def Step (q : E ⥤ V) (v : V) (x y : Gen q v) : Prop :=
  ∃ m : x.fst ⟶ y.fst, x.snd ≫ q.map m = y.snd

variable {q : E ⥤ V} {F : Vᵒᵖ ⥤ Type u}

/-- The element of `F(v)` given by an arrow `v → q(e)`. -/
def Sec.ev (σ : Sec q F) {v : V} (x : Gen q v) : F.obj (op v) := F.map x.snd.op (σ.val x.fst)

lemma Sec.ev_step (σ : Sec q F) {v : V} {x y : Gen q v} (h : Step q v x y) : σ.ev x = σ.ev y := by
  obtain ⟨m, hm⟩ := h
  rw [Sec.ev, Sec.ev, ← hm, op_comp, Functor.map_comp_apply, σ.map]

lemma Sec.ev_eqvGen (σ : Sec q F) {v : V} {x y : Gen q v} (h : Relation.EqvGen (Step q v) x y) :
    σ.ev x = σ.ev y := by
  induction h with
  | rel _ _ h => exact σ.ev_step h
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- `F(v)` is the set of the arrows `v → q(e)` modulo the relations given by `E`: the pointwise
formula for the left Kan extension. -/
structure IsKan (σ : Sec q F) : Prop where
  /-- every element comes from an arrow `v → q(e)` -/
  surj : ∀ {v} (c : F.obj (op v)), ∃ x : Gen q v, σ.ev x = c
  /-- the relations -/
  conn : ∀ {v} (x y : Gen q v), σ.ev x = σ.ev y → Relation.EqvGen (Step q v) x y

/-- Composition with an arrow `v' → v`. -/
def Gen.pre {v v' : V} (a : v' ⟶ v) (x : Gen q v) : Gen q v' := ⟨x.fst, a ≫ x.snd⟩

lemma Step.pre {v v' : V} (a : v' ⟶ v) {x y : Gen q v} (h : Step q v x y) :
    Step q v' (x.pre a) (y.pre a) := by
  obtain ⟨m, hm⟩ := h
  exact ⟨m, by simp only [Gen.pre, Category.assoc, hm]⟩

/-- The presheaf of the arrows `v → q(e)` modulo the relations. -/
def model (q : E ⥤ V) : Vᵒᵖ ⥤ Type u where
  obj v := Quot (Step q v.unop)
  map a := ↾(Quot.map (Gen.pre a.unop) fun _ _ h => h.pre a.unop)
  map_id v := by
    ext ⟨x⟩
    exact congrArg (Quot.mk _) (by simp [Gen.pre])
  map_comp a b := by
    ext ⟨x⟩
    exact congrArg (Quot.mk _) (by simp [Gen.pre])

/-- Its family of elements. -/
def modelSec (q : E ⥤ V) : Sec q (model q) where
  val e := Quot.mk _ ⟨e, 𝟙 _⟩
  map {e e'} m := (Quot.sound ⟨m, by simp [Gen.pre]⟩).symm

lemma modelSec_ev {v : V} (x : Gen q v) : (modelSec q).ev x = Quot.mk _ x :=
  congrArg (Quot.mk _) (by simp [Gen.pre])

lemma isKan_modelSec (q : E ⥤ V) : IsKan (modelSec q) where
  surj := by
    rintro v ⟨x⟩
    exact ⟨x, modelSec_ev x⟩
  conn x y h := by
    rw [modelSec_ev, modelSec_ev] at h
    exact Quot.eqvGen_exact h

/-- Transport of a family of elements. -/
def Sec.push {G : Vᵒᵖ ⥤ Type u} (σ : Sec q F) (e : F ⟶ G) : Sec q G where
  val x := e.app _ (σ.val x)
  map m := by rw [← NatTrans.naturality_apply, σ.map]

lemma Sec.push_ev {G : Vᵒᵖ ⥤ Type u} (σ : Sec q F) (e : F ⟶ G) {v : V} (x : Gen q v) :
    (σ.push e).ev x = e.app _ (σ.ev x) := (NatTrans.naturality_apply e _ _).symm

lemma IsKan.push {G : Vᵒᵖ ⥤ Type u} {σ : Sec q F} (h : IsKan σ) (e : F ⟶ G) [IsIso e] :
    IsKan (σ.push e) := by
  have h1 (v) (c : F.obj v) : (inv e).app v (e.app v c) = c := by
    simp [← ConcreteCategory.comp_apply]
  have h2 (v) (c : G.obj v) : e.app v ((inv e).app v c) = c := by
    simp [← ConcreteCategory.comp_apply]
  constructor
  · intro v c
    obtain ⟨x, hx⟩ := h.surj ((inv e).app _ c)
    exact ⟨x, by rw [Sec.push_ev, hx, h2]⟩
  · intro v x y hxy
    rw [Sec.push_ev, Sec.push_ev] at hxy
    exact h.conn x y (by rw [← h1 _ (σ.ev x), hxy, h1])

/-- The universal property of the pointwise formula. -/
lemma IsKan.existsUnique {σ : Sec q F} (h : IsKan σ) {G : Vᵒᵖ ⥤ Type u} (τ : Sec q G) :
    ∃! e : F ⟶ G, ∀ x, e.app _ (σ.val x) = τ.val x := by
  choose f hf using fun v (c : F.obj (op v)) => h.surj c
  have key {v} (x : Gen q v) : τ.ev (f v (σ.ev x)) = τ.ev x := τ.ev_eqvGen (h.conn _ _ (hf _ _))
  have hpre {v v' : V} (a : v' ⟶ v) (x : Gen q v) {G : Vᵒᵖ ⥤ Type u} (τ : Sec q G) :
      G.map a.op (τ.ev x) = τ.ev (x.pre a) :=
    (Functor.map_comp_apply G x.snd.op a.op (τ.val x.fst)).symm
  have hid (e : E) {G : Vᵒᵖ ⥤ Type u} (τ : Sec q G) : τ.ev ⟨e, 𝟙 _⟩ = τ.val e := by
    simp [Sec.ev]
  refine ⟨{ app := fun v => ↾fun c => τ.ev (f v.unop c), naturality := fun v v' a => ?_ },
    fun e => ?_, fun e' he' => ?_⟩
  · ext c
    change τ.ev (f v'.unop (F.map a.unop.op c)) = G.map a.unop.op (τ.ev (f v.unop c))
    rw [hpre]
    refine Eq.trans ?_ (key _)
    rw [← hpre, hf]
  · change τ.ev (f _ (σ.val e)) = _
    rw [← hid e σ, key, hid]
  · ext v c
    change e'.app v c = τ.ev (f v.unop c)
    conv_lhs => rw [← hf v.unop c]
    change e'.app (op v.unop) (F.map _ _) = _
    rw [NatTrans.naturality_apply, he']
    rfl

end Kan

section Comparison

variable {U V : Type u} [SmallCategory U] [SmallCategory V] {H : Uᵒᵖ ⥤ Type u} {p : U ⥤ V}
  {F : Vᵒᵖ ⥤ Type u}

/-- A map `H → p^* F` is a family of elements of `F` indexed by the elements of `H`. -/
def secEquiv (H : Uᵒᵖ ⥤ Type u) (p : U ⥤ V) (F : Vᵒᵖ ⥤ Type u) :
    (H ⟶ p.op ⋙ F) ≃ Sec (El.proj H ⋙ p) F where
  toFun α :=
    { val := fun e => α.app _ e.elt
      map := fun {e e'} m =>
        (NatTrans.naturality_apply α m.base.op e'.elt).symm.trans (congrArg _ m.map_elt) }
  invFun σ :=
    { app := fun x => ↾fun h => σ.val ⟨x.unop, h⟩
      naturality := fun x y a => by
        ext h
        exact (σ.map (e := ⟨y.unop, H.map a h⟩) (e' := ⟨x.unop, h⟩) ⟨a.unop, rfl⟩).symm }
  left_inv _ := rfl
  right_inv _ := rfl

/-- **The left Kan extension by the pointwise formula.** -/
theorem isLeftKanExtension_iff (α : H ⟶ p.op ⋙ F) :
    F.IsLeftKanExtension α ↔ IsKan (secEquiv H p F α) := by
  have key {F : Vᵒᵖ ⥤ Type u} (α : H ⟶ p.op ⋙ F) (h : IsKan (secEquiv H p F α)) :
      F.IsLeftKanExtension α := by
    refine ⟨⟨IsInitial.ofUniqueHom (fun G => StructuredArrow.homMk
      (h.existsUnique (secEquiv H p _ G.hom)).choose ?_) fun G m => ?_⟩⟩
    · ext x c
      exact (h.existsUnique (secEquiv H p _ G.hom)).choose_spec.1 ⟨x.unop, c⟩
    · refine StructuredArrow.hom_ext _ _ ?_
      refine (h.existsUnique (secEquiv H p _ G.hom)).choose_spec.2 m.right fun x => ?_
      exact congrArg (fun k : H ⟶ p.op ⋙ G.right => k.app (op x.pt) x.elt)
        (StructuredArrow.w m)
  refine ⟨fun h => ?_, key α⟩
  let q := El.proj H ⋙ p
  let β := (secEquiv H p (model q)).symm (modelSec q)
  have hβ : IsKan (secEquiv H p (model q) β) := by
    rw [Equiv.apply_symm_apply]
    exact isKan_modelSec q
  have h' : (model q).IsLeftKanExtension β := key β hβ
  let e := Functor.descOfIsLeftKanExtension (model q) β F α
  have he : β ≫ Functor.whiskerLeft p.op e = α :=
    Functor.descOfIsLeftKanExtension_fac (model q) β F α
  have : IsIso e := (Functor.isLeftKanExtension_iff_isIso e β α he).1 h
  have h2 : secEquiv H p F α = (secEquiv H p (model q) β).push e := by rw [← he]; rfl
  rw [h2]
  exact hβ.push e

/-- Totality, with the pointwise formula for the left Kan extension. -/
theorem isTotal_iff (hW : EquivInv W) (H : Uᵒᵖ ⥤ Type u) :
    IsTotal W H ↔ ∀ (V : Type u) [SmallCategory V] (p : U ⥤ V) (F : Vᵒᵖ ⥤ Type u)
      (σ : Sec (El.proj H ⋙ p) F), IsKan σ → IsAspherical W (El F) := by
  constructor
  · intro h V _ p F σ hσ
    obtain ⟨α, rfl⟩ := (secEquiv H p F).surjective σ
    have := (isLeftKanExtension_iff α).2 hσ
    have h1 := (isAsphericalPresheaf_iff hW _).1 (h V p)
    let e := Functor.leftKanExtensionUnique (p.op.lan.obj H) (p.op.lanUnit.app H) F α
    exact (hW (El.mapEl e.hom)).1 h1
  · intro h V _ p
    exact (isAsphericalPresheaf_iff hW _).2
      (h V p _ _ ((isLeftKanExtension_iff (p.op.lanUnit.app H)).1 inferInstance))

/-- Restriction of a family of elements along a functor. -/
def Sec.comp {E E' : Type u} [SmallCategory E] [SmallCategory E'] {q : E ⥤ V} (σ : Sec q F)
    (r : E' ⥤ E) : Sec (r ⋙ q) F where
  val e := σ.val (r.obj e)
  map m := σ.map (r.map m)

/-- The pointwise formula does not change along a final functor. -/
lemma IsKan.comp {E E' : Type u} [SmallCategory E] [SmallCategory E'] {q : E ⥤ V} {σ : Sec q F}
    (h : IsKan σ) (r : E' ⥤ E) [r.Final] : IsKan (σ.comp r) := by
  have conn (e : E) : IsConnected (StructuredArrow e r) := Functor.Final.out e
  constructor
  · intro v c
    obtain ⟨x, rfl⟩ := h.surj c
    obtain ⟨t⟩ := (conn x.fst).is_nonempty
    exact ⟨⟨t.right, x.snd ≫ q.map t.hom⟩, (σ.ev_step (x := x)
      (y := ⟨r.obj t.right, x.snd ≫ q.map t.hom⟩) ⟨t.hom, rfl⟩).symm⟩
  · intro v x y hxy
    -- the arrows of `Gen (r ⋙ q) v` under a given arrow of `Gen q v` are all related
    let φ (a : Gen q v) (t : StructuredArrow a.fst r) : Gen (r ⋙ q) v :=
      ⟨t.right, a.snd ≫ q.map t.hom⟩
    have h1 (a : Gen q v) (t t' : StructuredArrow a.fst r) :
        Relation.EqvGen (Step (r ⋙ q) v) (φ a t) (φ a t') := by
      refine equiv_relation (fun t t' => Relation.EqvGen (Step (r ⋙ q) v) (φ a t) (φ a t'))
        ⟨fun _ => .refl _, fun h => h.symm, fun h h' => h.trans _ _ _ h'⟩ (fun {s s'} f => ?_) t t'
      refine .rel _ _ ⟨f.right, ?_⟩
      change (a.snd ≫ q.map s.hom) ≫ q.map (r.map f.right) = a.snd ≫ q.map s'.hom
      rw [Category.assoc, ← q.map_comp, StructuredArrow.w]
    have h2 {a b : Gen q v} (hab : Relation.EqvGen (Step q v) a b) (t : StructuredArrow a.fst r)
        (t' : StructuredArrow b.fst r) :
        Relation.EqvGen (Step (r ⋙ q) v) (φ a t) (φ b t') := by
      induction hab with
      | rel a b hab =>
        obtain ⟨m, hm⟩ := hab
        have h3 : φ b t' = φ a (StructuredArrow.mk (m ≫ t'.hom)) := by
          simp only [φ, StructuredArrow.mk_right, StructuredArrow.mk_hom_eq_self, q.map_comp, ← hm,
            Category.assoc]
        rw [h3]
        exact h1 a _ _
      | refl a => exact h1 a _ _
      | symm a b _ ih => exact (ih t' t).symm
      | trans a b c _ _ ih ih' =>
        obtain ⟨s⟩ := (conn b.fst).is_nonempty
        exact (ih t s).trans _ _ _ (ih' s t')
    have h4 (x : Gen (r ⋙ q) v) : φ ⟨r.obj x.fst, x.snd⟩ (StructuredArrow.mk (𝟙 _)) = x := by
      simp [φ]
    have h5 := h2 (h.conn ⟨r.obj x.fst, x.snd⟩ ⟨r.obj y.fst, y.snd⟩ hxy)
      (StructuredArrow.mk (𝟙 _)) (StructuredArrow.mk (𝟙 _))
    rwa [h4, h4] at h5

/-- `E → E/1`. -/
@[simps]
def toElTerminal (E : Type u) [SmallCategory E] :
    E ⥤ El ((Functor.const Eᵒᵖ).obj PUnit.{u + 1}) where
  obj e := ⟨e, PUnit.unit⟩
  map m := ⟨m, rfl⟩

instance (E : Type u) [SmallCategory E] : (toElTerminal E).IsEquivalence where
  faithful := ⟨fun h => congrArg El.Hom.base h⟩
  full := ⟨fun g => ⟨g.base, rfl⟩⟩
  essSurj := ⟨fun a => ⟨a.pt, ⟨Iso.refl _⟩⟩⟩

/-- Totality of a category, with the pointwise formula. -/
theorem isTotalCat_iff (hW : EquivInv W) (E : Type u) [SmallCategory E] :
    IsTotalCat W E ↔ ∀ (V : Type u) [SmallCategory V] (q : E ⥤ V) (F : Vᵒᵖ ⥤ Type u)
      (σ : Sec q F), IsKan σ → IsAspherical W (El F) := by
  rw [IsTotalCat, isTotal_iff hW]
  constructor
  · intro h V _ q F σ hσ
    let r := El.proj ((Functor.const Eᵒᵖ).obj PUnit.{u + 1})
    have : r.IsEquivalence :=
      { faithful := ⟨fun h => El.hom_ext h⟩
        full := ⟨fun g => ⟨⟨g, rfl⟩, rfl⟩⟩
        essSurj := ⟨fun a => ⟨⟨a, PUnit.unit⟩, ⟨Iso.refl _⟩⟩⟩ }
    exact h V q F (σ.comp r) (hσ.comp r)
  · intro h V _ p F σ hσ
    exact h V p F (σ.comp (toElTerminal E)) (hσ.comp (toElTerminal E))

/-- Totality passes along a final functor; in particular along an equivalence. -/
theorem IsTotalCat.of_final (hW : EquivInv W) {E E' : Type u} [SmallCategory E]
    [SmallCategory E'] (h : IsTotalCat W E') (r : E' ⥤ E) [r.Final] : IsTotalCat W E :=
  (isTotalCat_iff hW E).2 fun V _ q F σ hσ =>
    (isTotalCat_iff hW E').1 h V (r ⋙ q) F (σ.comp r) (hσ.comp r)

/-- **Totality of `U/H` implies totality of `H`** (*Les Dérivateurs*, XII, V.2.3, Proposition 8,
recalled in § 1 of the paper). -/
theorem IsTotal.of_elements (hW : EquivInv W) {U : Type u} [SmallCategory U]
    {H : Uᵒᵖ ⥤ Type u} (h : IsTotalCat W (El H)) : IsTotal W H :=
  (isTotal_iff hW H).2 fun V _ p F σ hσ => (isTotalCat_iff hW _).1 h V (El.proj H ⋙ p) F σ hσ

end Comparison

end Literature.Alderliefste2612_01498
