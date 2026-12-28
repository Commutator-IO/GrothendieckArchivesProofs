/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.CategoryTheory.Sites.Descent.IsStack
import Grothendieck.Attr

/-!
# Buffalo, topos theory: objects of a stack with a local structure

Let `F` be a fibred category over `C`, given as a pseudofunctor, and `T` a kind of structure on
the objects of `F` that is compatible with the restrictions (`Disp`). The objects of `F` with a
structure form a fibred category `T.total`. If `F` is a stack for a topology and the structures
are local for it (`Disp.IsLocal`), then `T.total` is a stack (`Disp.IsLocal.isStack`). This is
used for the examples of stacks of URU5jgTvjhU-27167.

## References

* the Buffalo lectures on topos theory (1973), video `URU5jgTvjhU`, 7:32:47 (18 May 1973)
-/

@[expose] public section

universe w v' u' v u

open CategoryTheory Opposite Bicategory

namespace Buffalo.Topos.Stack

variable {B : Type*} [Category B] (F : Pseudofunctor (LocallyDiscrete B) Cat.{v', u'})

/-- A structure on the objects of a fibred category `F`, compatible with the restrictions, with
the morphisms of `F` that respect it. -/
structure Disp where
  /-- The structures on an object. -/
  Str : ∀ {X : LocallyDiscrete B}, F.obj X → Type w
  /-- The morphisms respecting the structures. -/
  Hom : ∀ {X : LocallyDiscrete B} {M N : F.obj X}, Str M → Str N → (M ⟶ N) → Prop
  id_hom : ∀ {X : LocallyDiscrete B} {M : F.obj X} (s : Str M), Hom s s (𝟙 M)
  comp_hom : ∀ {X : LocallyDiscrete B} {M N P : F.obj X} {s : Str M} {t : Str N} {r : Str P}
    {φ : M ⟶ N} {ψ : N ⟶ P}, Hom s t φ → Hom t r ψ → Hom s r (φ ≫ ψ)
  /-- The restriction of a structure. -/
  pull : ∀ {X Y : LocallyDiscrete B} (f : X ⟶ Y) {M : F.obj X}, Str M →
    Str ((F.map f).toFunctor.obj M)
  pull_hom : ∀ {X Y : LocallyDiscrete B} (f : X ⟶ Y) {M N : F.obj X} {s : Str M} {t : Str N}
    {φ : M ⟶ N}, Hom s t φ → Hom (pull f s) (pull f t) ((F.map f).toFunctor.map φ)
  mapId_hom : ∀ {X : LocallyDiscrete B} {M : F.obj X} (s : Str M),
    Hom (pull (𝟙 X) s) s ((F.mapId X).hom.toNatTrans.app M)
  mapId_inv : ∀ {X : LocallyDiscrete B} {M : F.obj X} (s : Str M),
    Hom s (pull (𝟙 X) s) ((F.mapId X).inv.toNatTrans.app M)
  mapComp_hom : ∀ {X Y Z : LocallyDiscrete B} (f : X ⟶ Y) (g : Y ⟶ Z) {M : F.obj X} (s : Str M),
    Hom (pull (f ≫ g) s) (pull g (pull f s)) ((F.mapComp f g).hom.toNatTrans.app M)
  mapComp_inv : ∀ {X Y Z : LocallyDiscrete B} (f : X ⟶ Y) (g : Y ⟶ Z) {M : F.obj X} (s : Str M),
    Hom (pull g (pull f s)) (pull (f ≫ g) s) ((F.mapComp f g).inv.toNatTrans.app M)

namespace Disp

variable {F} (T : Disp.{w} F)

/-- An object of `F` with a structure. -/
structure Obj (X : LocallyDiscrete B) where
  /-- The underlying object. -/
  M : F.obj X
  /-- The structure. -/
  s : T.Str M

/-- A morphism respecting the structures. -/
@[ext]
structure Mor {X : LocallyDiscrete B} (P Q : T.Obj X) where
  /-- The underlying morphism. -/
  φ : P.M ⟶ Q.M
  h : T.Hom P.s Q.s φ

instance (X : LocallyDiscrete B) : Category (T.Obj X) where
  Hom P Q := T.Mor P Q
  id _ := ⟨𝟙 _, T.id_hom _⟩
  comp a b := ⟨a.φ ≫ b.φ, T.comp_hom a.h b.h⟩
  id_comp a := Mor.ext (Category.id_comp a.φ)
  comp_id a := Mor.ext (Category.comp_id a.φ)
  assoc a b c := Mor.ext (Category.assoc a.φ b.φ c.φ)

lemma map₂_hom {X Y : LocallyDiscrete B} {f g : X ⟶ Y} (η : f ⟶ g) {M : F.obj X} (s : T.Str M) :
    T.Hom (T.pull f s) (T.pull g s) ((F.map₂ η).toNatTrans.app M) := by
  obtain rfl := LocallyDiscrete.eq_of_hom η
  obtain rfl : η = 𝟙 f := Subsingleton.elim _ _
  rw [F.map₂_id]
  exact T.id_hom _

/-- The restriction of the objects with structure. -/
def pullF {X Y : LocallyDiscrete B} (f : X ⟶ Y) : T.Obj X ⥤ T.Obj Y where
  obj P := ⟨(F.map f).toFunctor.obj P.M, T.pull f P.s⟩
  map a := ⟨(F.map f).toFunctor.map a.φ, T.pull_hom f a.h⟩
  map_id P := Mor.ext ((F.map f).toFunctor.map_id P.M)
  map_comp a b := Mor.ext ((F.map f).toFunctor.map_comp a.φ b.φ)

variable {T} in
/-- A morphism of functors whose components respect the structures. -/
def natOf {X Y : LocallyDiscrete B} {G H : T.Obj X ⥤ T.Obj Y} (app : ∀ P, (G.obj P).M ⟶ (H.obj P).M)
    (h : ∀ P, T.Hom (G.obj P).s (H.obj P).s (app P))
    (nat : ∀ {P Q : T.Obj X} (a : P ⟶ Q), (G.map a).φ ≫ app Q = app P ≫ (H.map a).φ) : G ⟶ H where
  app P := ⟨app P, h P⟩
  naturality _ _ a := Mor.ext (nat a)

/-- The fibred category of the objects with structure. -/
def total : Pseudofunctor (LocallyDiscrete B) Cat where
  obj X := Cat.of (T.Obj X)
  map f := (T.pullF f).toCatHom
  map₂ η := (natOf (G := T.pullF _) (H := T.pullF _) (fun P => (F.map₂ η).toNatTrans.app P.M)
    (fun P => T.map₂_hom η P.s) (fun a => (F.map₂ η).toNatTrans.naturality a.φ)).toCatHom₂
  mapId X := Cat.Hom.isoMk
    { hom := natOf (G := T.pullF _) (H := 𝟭 _) (fun P => (F.mapId X).hom.toNatTrans.app P.M)
        (fun P => T.mapId_hom P.s) (fun a => (F.mapId X).hom.toNatTrans.naturality a.φ)
      inv := natOf (G := 𝟭 _) (H := T.pullF _) (fun P => (F.mapId X).inv.toNatTrans.app P.M)
        (fun P => T.mapId_inv P.s) (fun a => (F.mapId X).inv.toNatTrans.naturality a.φ)
      hom_inv_id := NatTrans.ext (funext fun P => Mor.ext
        (congrArg (fun k => k.toNatTrans.app P.M) (F.mapId X).hom_inv_id))
      inv_hom_id := NatTrans.ext (funext fun P => Mor.ext
        (congrArg (fun k => k.toNatTrans.app P.M) (F.mapId X).inv_hom_id)) }
  mapComp f g := Cat.Hom.isoMk
    { hom := natOf (G := T.pullF _) (H := T.pullF _ ⋙ T.pullF _)
        (fun P => (F.mapComp f g).hom.toNatTrans.app P.M)
        (fun P => T.mapComp_hom f g P.s) (fun a => (F.mapComp f g).hom.toNatTrans.naturality a.φ)
      inv := natOf (G := T.pullF _ ⋙ T.pullF _) (H := T.pullF _)
        (fun P => (F.mapComp f g).inv.toNatTrans.app P.M)
        (fun P => T.mapComp_inv f g P.s) (fun a => (F.mapComp f g).inv.toNatTrans.naturality a.φ)
      hom_inv_id := NatTrans.ext (funext fun P => Mor.ext
        (congrArg (fun k => k.toNatTrans.app P.M) (F.mapComp f g).hom_inv_id))
      inv_hom_id := NatTrans.ext (funext fun P => Mor.ext
        (congrArg (fun k => k.toNatTrans.app P.M) (F.mapComp f g).inv_hom_id)) }
  map₂_id f := Cat.Hom₂.ext (NatTrans.ext (funext fun P => Mor.ext
    (congrArg (fun k => k.toNatTrans.app P.M) (F.map₂_id f))))
  map₂_comp η θ := Cat.Hom₂.ext (NatTrans.ext (funext fun P => Mor.ext
    (congrArg (fun k => k.toNatTrans.app P.M) (F.map₂_comp η θ))))
  map₂_whisker_left f _ _ η := Cat.Hom₂.ext (NatTrans.ext (funext fun P => Mor.ext
    (congrArg (fun k => k.toNatTrans.app P.M) (F.map₂_whisker_left f η))))
  map₂_whisker_right η h := Cat.Hom₂.ext (NatTrans.ext (funext fun P => Mor.ext
    (congrArg (fun k => k.toNatTrans.app P.M) (F.map₂_whisker_right η h))))
  map₂_associator f g h := Cat.Hom₂.ext (NatTrans.ext (funext fun P => Mor.ext
    (congrArg (fun k => k.toNatTrans.app P.M) (F.map₂_associator f g h))))
  map₂_left_unitor f := Cat.Hom₂.ext (NatTrans.ext (funext fun P => Mor.ext
    (congrArg (fun k => k.toNatTrans.app P.M) (F.map₂_left_unitor f))))
  map₂_right_unitor f := Cat.Hom₂.ext (NatTrans.ext (funext fun P => Mor.ext
    (congrArg (fun k => k.toNatTrans.app P.M) (F.map₂_right_unitor f))))

lemma total_mapComp'_hom {X Y Z : LocallyDiscrete B} (f : X ⟶ Y) (g : Y ⟶ Z) (fg : X ⟶ Z)
    (h : f ≫ g = fg) (P : T.Obj X) :
    Mor.φ ((T.total.mapComp' f g fg h).hom.toNatTrans.app P) =
      (F.mapComp' f g fg h).hom.toNatTrans.app P.M := by
  subst h
  rw [Pseudofunctor.mapComp'_eq_mapComp, Pseudofunctor.mapComp'_eq_mapComp]
  rfl

lemma total_mapComp'_inv {X Y Z : LocallyDiscrete B} (f : X ⟶ Y) (g : Y ⟶ Z) (fg : X ⟶ Z)
    (h : f ≫ g = fg) (P : T.Obj X) :
    Mor.φ ((T.total.mapComp' f g fg h).inv.toNatTrans.app P) =
      (F.mapComp' f g fg h).inv.toNatTrans.app P.M := by
  subst h
  rw [Pseudofunctor.mapComp'_eq_mapComp, Pseudofunctor.mapComp'_eq_mapComp]
  rfl

end Disp

section Descent

variable {C : Type u} [Category.{v} C] {F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v', u'}}
  (T : Disp.{w} F) {ι : Type*} {S : C} {X : ι → C} (f : ∀ i, X i ⟶ S)

namespace Disp

variable {f} in
/-- The descent datum underlying a descent datum of objects with structure. -/
def forgetDatum (D : T.total.DescentData f) : F.DescentData f where
  obj i := Obj.M (D.obj i)
  hom _ q _ _ a b ha hb := Mor.φ (D.hom q a b ha hb)
  pullHom_hom Y' Y g q q' hq i j a b ha hb ga gb hga hgb := by
    have h := congrArg Mor.φ (D.pullHom_hom g q q' hq a b ha hb ga gb hga hgb)
    refine Eq.trans ?_ h
    exact congrArg₂ (· ≫ ·) (T.total_mapComp'_hom _ _ _ _ _).symm
      (congrArg₂ (· ≫ ·) rfl (T.total_mapComp'_inv _ _ _ _ _).symm)
  hom_self Y q i g hg := congrArg Mor.φ (D.hom_self q g hg)
  hom_comp Y q i j k a b c ha hb hc := congrArg Mor.φ (D.hom_comp q a b c ha hb hc)

/-- The comparison morphism `a^* f_i^* M ⟶ b^* f_j^* M` of an object `M` over `S`. -/
abbrev can (M : F.obj ⟨op S⟩) {Y : C} (q : Y ⟶ S) {i j : ι} (a : Y ⟶ X i) (b : Y ⟶ X j)
    (ha : a ≫ f i = q) (hb : b ≫ f j = q) :
    (F.map a.op.toLoc).toFunctor.obj ((F.map (f i).op.toLoc).toFunctor.obj M) ⟶
      (F.map b.op.toLoc).toFunctor.obj ((F.map (f j).op.toLoc).toFunctor.obj M) :=
  ((F.toDescentData f).obj M).hom q a b ha hb

lemma total_can (P : T.Obj ⟨op S⟩) {Y : C} (q : Y ⟶ S) {i j : ι} (a : Y ⟶ X i) (b : Y ⟶ X j)
    (ha : a ≫ f i = q) (hb : b ≫ f j = q) :
    Mor.φ (((T.total.toDescentData f).obj P).hom q a b ha hb) = can f P.M q a b ha hb :=
  congrArg₂ (· ≫ ·) (T.total_mapComp'_inv _ _ _ _ _) (T.total_mapComp'_hom _ _ _ _ _)

/-- The structures of `T` are local for the topology `J`: they are transported by isomorphisms,
a morphism respects them when it does so locally, and compatible local structures glue. -/
structure IsLocal (J : GrothendieckTopology C) : Prop where
  transport : ∀ {X : LocallyDiscrete Cᵒᵖ} {M N : F.obj X} (e : M ≅ N) (t : T.Str N),
    ∃ s : T.Str M, T.Hom s t e.hom ∧ T.Hom t s e.inv
  hom_local : ∀ {S : C} (R : Sieve S), R ∈ J S → ∀ {M N : F.obj ⟨op S⟩} (s : T.Str M) (t : T.Str N)
    (φ : M ⟶ N), (∀ i : R.arrows.category, T.Hom (T.pull i.obj.hom.op.toLoc s)
      (T.pull i.obj.hom.op.toLoc t) ((F.map i.obj.hom.op.toLoc).toFunctor.map φ)) → T.Hom s t φ
  glue : ∀ {S : C} (R : Sieve S), R ∈ J S → ∀ (M : F.obj ⟨op S⟩)
    (s : ∀ i : R.arrows.category, T.Str ((F.map i.obj.hom.op.toLoc).toFunctor.obj M)),
    (∀ {Y : C} (q : Y ⟶ S) {i j : R.arrows.category} (a : Y ⟶ i.obj.left) (b : Y ⟶ j.obj.left)
      (ha : a ≫ i.obj.hom = q) (hb : b ≫ j.obj.hom = q),
      T.Hom (T.pull a.op.toLoc (s i)) (T.pull b.op.toLoc (s j))
        (can (fun i : R.arrows.category => i.obj.hom) M q a b ha hb)) →
    ∃ s₀ : T.Str M, ∀ i, T.Hom (s i) (T.pull i.obj.hom.op.toLoc s₀) (𝟙 _) ∧
      T.Hom (T.pull i.obj.hom.op.toLoc s₀) (s i) (𝟙 _)

variable {T}

/-- The objects of a stack with a local structure form a stack. -/
theorem IsLocal.isStack {J : GrothendieckTopology C} (hT : T.IsLocal J) [F.IsStack J] :
    T.total.IsStack J := by
  refine .of_isStackFor fun S R hR => (Pseudofunctor.isStackFor_iff _ _).2 ?_
  have hF := (Pseudofunctor.isStackFor_iff _ _).1 (F.isStackFor' R hR)
  let g : ∀ i : R.arrows.category, i.obj.left ⟶ S := fun i => i.obj.hom
  have hF' : (F.toDescentData g).IsEquivalence := hF
  change (T.total.toDescentData g).IsEquivalence
  have h1 : (T.total.toDescentData g).Faithful := ⟨fun {P Q a b} hab => by
    refine Mor.ext ((F.toDescentData g).map_injective ?_)
    refine Pseudofunctor.DescentData.hom_ext fun i => ?_
    exact congrArg (fun k => Mor.φ (k.hom i)) hab⟩
  have h2 : (T.total.toDescentData g).Full := ⟨fun {P Q} ψ => by
    let ψ₀ : (F.toDescentData g).obj P.M ⟶ (F.toDescentData g).obj Q.M :=
      { hom i := Mor.φ (ψ.hom i)
        comm Y q i j a b ha hb := by
          have h := congrArg Mor.φ (ψ.comm q a b ha hb)
          refine (congrArg (_ ≫ ·) (T.total_can g Q q a b ha hb).symm).trans (h.trans ?_)
          exact congrArg (· ≫ _) (T.total_can g P q a b ha hb) }
    obtain ⟨φ, hφ⟩ := (F.toDescentData g).map_surjective ψ₀
    have h3 : ∀ i, (F.map (g i).op.toLoc).toFunctor.map φ = Mor.φ (ψ.hom i) := fun i =>
      congrArg (fun k => k.hom i) hφ
    refine ⟨⟨φ, hT.hom_local R hR _ _ φ fun i => ?_⟩, ?_⟩
    · refine cast (congrArg _ (h3 i).symm) (Mor.h (ψ.hom i))
    · exact Pseudofunctor.DescentData.hom_ext fun i => Mor.ext (h3 i)⟩
  have h4 : (T.total.toDescentData g).EssSurj := ⟨fun D => by
    let D₀ := T.forgetDatum D
    let M := (F.toDescentData g).objPreimage D₀
    let e : (F.toDescentData g).obj M ≅ D₀ := (F.toDescentData g).objObjPreimageIso D₀
    let e' : ∀ i, (F.map (g i).op.toLoc).toFunctor.obj M ≅ D₀.obj i := fun i =>
      { hom := e.hom.hom i
        inv := e.inv.hom i
        hom_inv_id := congrArg (fun k => k.hom i) e.hom_inv_id
        inv_hom_id := congrArg (fun k => k.hom i) e.inv_hom_id }
    choose s hs hs' using fun i => hT.transport (e' i) (Obj.s (D.obj i))
    obtain ⟨s₀, hs₀⟩ := hT.glue R hR M s (by
      intro Y q i j a b ha hb
      have h5 := e.hom.comm q a b ha hb
      have h6 : can g M q a b ha hb = (F.map a.op.toLoc).toFunctor.map (e' i).hom ≫
          D₀.hom q a b ha hb ≫ (F.map b.op.toLoc).toFunctor.map (e' j).inv := by
        refine Eq.trans ?_ ((congrArg (· ≫ _) h5.symm).trans (Category.assoc _ _ _))
        refine Eq.trans ?_ (Category.assoc _ _ _).symm
        refine (Category.comp_id _).symm.trans (congrArg (_ ≫ ·) ?_)
        refine Eq.trans ?_ ((F.map b.op.toLoc).toFunctor.map_comp (e' j).hom (e' j).inv)
        rw [Iso.hom_inv_id]
        exact ((F.map b.op.toLoc).toFunctor.map_id _).symm
      exact cast (congrArg (T.Hom (T.pull a.op.toLoc (s i)) (T.pull b.op.toLoc (s j))) h6.symm)
        (T.comp_hom (T.pull_hom _ (hs i)) (T.comp_hom (Mor.h (D.hom q a b ha hb))
          (T.pull_hom _ (hs' j)))))
    refine ⟨⟨M, s₀⟩, ⟨Pseudofunctor.DescentData.isoMk (fun i =>
      { hom := ⟨(e' i).hom, ?_⟩
        inv := ⟨(e' i).inv, ?_⟩
        hom_inv_id := Mor.ext (e' i).hom_inv_id
        inv_hom_id := Mor.ext (e' i).inv_hom_id }) ?_⟩⟩
    · have := T.comp_hom (hs₀ i).2 (hs i)
      rwa [Category.id_comp] at this
    · have := T.comp_hom (hs' i) (hs₀ i).1
      rwa [Category.comp_id] at this
    · intro Y q i j a b ha hb
      refine Mor.ext ((e.hom.comm q a b ha hb).trans ?_)
      exact congrArg (· ≫ _) (T.total_can g ⟨M, s₀⟩ q a b ha hb).symm⟩
  exact { }

end Disp

end Descent

end Buffalo.Topos.Stack
