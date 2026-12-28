/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.ToposSketches
public import Buffalo.CategoryTheory.ToposFinitelyPresentable
public import Mathlib.CategoryTheory.WithTerminal.Cone
import Grothendieck.Attr

/-!
# Buffalo, topos theory: structures over an object of a topos

Let `B` be a topos, `I` an object of `B` and `K` a small category with finite limits. For a topos
`E`, consider the pairs formed of an inverse image `F` from `B` to `E` and of a left exact functor
from `K` to the category `E/F(I)` (`StrOver`). We show that these pairs are classified by a topos
over `B` (`exists_classifying_strOver`).

For `K` the opposite of the category of the finitely presented rings, the left exact functors
`K ⥤ E/F(I)` are the rings of the topos `E/F(I)`, that is the rings over `F(I)`: so there is a
classifying topos of a ring over `I` (`exists_classifying_ring_over`).

The proof uses a small category `Coll I₀ K`, made of a small full subcategory `C` of `B` containing
`I`, of `K`, and of the arrows from each object of `K` to the objects of `C` through `I`: the pairs
are the functors `Coll I₀ K ⥤ E` which satisfy conditions of finite limits and of colimits.

## References

* the Buffalo lectures on topos theory (1973), video `ORG14LNb5gE`, 4:09:38
-/

@[expose] public section

universe v w w₁

open CategoryTheory Limits Opposite

namespace Buffalo.Topos.Classify

open Buffalo.Topos.Part02 Buffalo.Topos.Exactness

/-! ## The collage -/

section Collage

variable {C : Type v} [SmallCategory C] (I₀ : C) (K : Type v) [SmallCategory K]

/-- The objects of `C` and those of `K`. -/
inductive Coll (I₀ : C) (K : Type v) : Type v
  /-- The objects of `C`. -/
  | inl (c : C) : Coll I₀ K
  /-- The objects of `K`. -/
  | inr (k : K) : Coll I₀ K

variable {I₀ K}

/-- The arrows: those of `C`, those of `K`, and the arrows from an object of `K` to an object of `C`
which are the arrows from `I₀` to this object. -/
def Coll.Hom : Coll I₀ K → Coll I₀ K → Type v
  | .inl c, .inl d => c ⟶ d
  | .inr k, .inr l => k ⟶ l
  | .inr _, .inl d => I₀ ⟶ d
  | .inl _, .inr _ => PEmpty

/-- The composition of the arrows. -/
def Coll.comp : ∀ {X Y Z : Coll I₀ K}, Coll.Hom X Y → Coll.Hom Y Z → Coll.Hom X Z
  | .inl _, .inl _, .inl _, f, g => CategoryStruct.comp (obj := C) f g
  | .inr _, .inr _, .inr _, f, g => CategoryStruct.comp (obj := K) f g
  | .inr _, .inl _, .inl _, f, g => CategoryStruct.comp (obj := C) f g
  | .inr _, .inr _, .inl _, _, g => g
  | .inl _, .inr _, _, f, _ => f.elim
  | .inr _, .inl _, .inr _, _, g => g.elim
  | .inl _, .inl _, .inr _, _, g => g.elim

instance : SmallCategory (Coll I₀ K) where
  Hom := Coll.Hom
  id X := match X with
    | .inl c => 𝟙 c
    | .inr k => 𝟙 k
  comp := Coll.comp
  id_comp {X Y} f := by
    match X, Y, f with
    | .inl _, .inl _, f => exact Category.id_comp (obj := C) f
    | .inr _, .inr _, f => exact Category.id_comp (obj := K) f
    | .inr _, .inl _, f => rfl
  comp_id {X Y} f := by
    match X, Y, f with
    | .inl _, .inl _, f => exact Category.comp_id (obj := C) f
    | .inr _, .inr _, f => exact Category.comp_id (obj := K) f
    | .inr _, .inl _, f => exact Category.comp_id (obj := C) f
  assoc {W X Y Z} f g h := by
    match W, X, Y, Z, f, g, h with
    | .inl _, .inl _, .inl _, .inl _, f, g, h => exact Category.assoc (obj := C) f g h
    | .inr _, .inr _, .inr _, .inr _, f, g, h => exact Category.assoc (obj := K) f g h
    | .inr _, .inl _, .inl _, .inl _, f, g, h => exact Category.assoc (obj := C) f g h
    | .inr _, .inr _, .inl _, .inl _, f, g, h => rfl
    | .inr _, .inr _, .inr _, .inl _, f, g, h => rfl

variable (I₀ K)

/-- The inclusion of `C`. -/
def Coll.inlF : C ⥤ Coll I₀ K where
  obj := .inl
  map f := f

/-- The inclusion of `K`. -/
def Coll.inrF : K ⥤ Coll I₀ K where
  obj := .inr
  map f := f

variable {K} in
/-- The arrow from an object of `K` to `I₀`. -/
def Coll.str (k : K) : (Coll.inrF I₀ K).obj k ⟶ (Coll.inlF I₀ K).obj I₀ := 𝟙 I₀

variable {K} in
lemma Coll.inrF_map_str {k l : K} (f : k ⟶ l) : (Coll.inrF I₀ K).map f ≫ str I₀ l = str I₀ k := rfl

variable {E : Type w} [Category.{v} E]

variable {I₀ K} in
/-- The functor out of the collage given by a functor out of `C`, a functor out of `K` and arrows
to the image of `I₀`. -/
def Coll.desc (F : C ⥤ E) (G : K ⥤ E) (s : ∀ k, G.obj k ⟶ F.obj I₀)
    (hs : ∀ {k l : K} (f : k ⟶ l), G.map f ≫ s l = s k) : Coll I₀ K ⥤ E where
  obj X := match X with
    | .inl c => F.obj c
    | .inr k => G.obj k
  map {X Y} f := match X, Y, f with
    | .inl _, .inl _, f => F.map f
    | .inr _, .inr _, f => G.map f
    | .inr k, .inl _, f => s k ≫ F.map f
  map_id X := match X with
    | .inl c => F.map_id c
    | .inr k => G.map_id k
  map_comp {X Y Z} f g := by
    match X, Y, Z, f, g with
    | .inl _, .inl _, .inl _, f, g => exact F.map_comp f g
    | .inr _, .inr _, .inr _, f, g => exact G.map_comp f g
    | .inr k, .inl _, .inl _, f, g =>
      exact (congrArg (s k ≫ ·) (F.map_comp f g)).trans (Category.assoc _ _ _).symm
    | .inr k, .inr l, .inl _, f, g =>
      exact (congrArg (· ≫ F.map g) (hs f)).symm.trans (Category.assoc _ _ _)

variable {I₀ K} in
lemma Coll.desc_map_str (F : C ⥤ E) (G : K ⥤ E) (s : ∀ k, G.obj k ⟶ F.obj I₀)
    (hs : ∀ {k l : K} (f : k ⟶ l), G.map f ≫ s l = s k) (k : K) :
    (Coll.desc F G s hs).map (Coll.str I₀ k) = s k :=
  (congrArg (s k ≫ ·) (F.map_id I₀)).trans (Category.comp_id _)

variable {I₀ K} in
/-- A natural transformation between functors out of the collage. -/
def Coll.homMk {M N : Coll I₀ K ⥤ E} (a : Coll.inlF I₀ K ⋙ M ⟶ Coll.inlF I₀ K ⋙ N)
    (b : Coll.inrF I₀ K ⋙ M ⟶ Coll.inrF I₀ K ⋙ N)
    (h : ∀ k, M.map (Coll.str I₀ k) ≫ a.app I₀ = b.app k ≫ N.map (Coll.str I₀ k)) : M ⟶ N where
  app X := match X with
    | .inl c => a.app c
    | .inr k => b.app k
  naturality {X Y} f := by
    match X, Y, f with
    | .inl _, .inl _, f => exact a.naturality f
    | .inr _, .inr _, f => exact b.naturality f
    | .inr k, .inl d, f =>
      have h1 : ∀ P : Coll I₀ K ⥤ E, P.map (X := .inr k) (Y := .inl d) f =
          P.map (Coll.str I₀ k) ≫ P.map ((Coll.inlF I₀ K).map f) := fun P => by
        rw [← P.map_comp]
        exact congrArg (P.map (X := .inr k) (Y := .inl d)) (Category.id_comp (obj := C) f).symm
      rw [h1, h1]
      refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (a.naturality f)).trans ?_)
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (h k)).trans ?_)
      exact Category.assoc _ _ _

/-- The functor `K ⥤ E/M(I₀)` attached to a functor `M` out of the collage. -/
def Coll.overF (M : Coll I₀ K ⥤ E) : K ⥤ Over (M.obj (.inl I₀)) where
  obj k := Over.mk (M.map (Coll.str I₀ k))
  map f := Over.homMk (M.map ((Coll.inrF I₀ K).map f)) (M.map_comp _ _).symm
  map_id _ := Over.OverMorphism.ext (M.map_id _)
  map_comp f g := Over.OverMorphism.ext
    (M.map_comp ((Coll.inrF I₀ K).map f) ((Coll.inrF I₀ K).map g))

end Collage

/-! ## The conditions -/

section Conditions

variable {C : Type v} [SmallCategory C] (I₀ : C) (K : Type v) [SmallCategory K]

/-- A diagram of `K`, with `I₀` as a terminal object. -/
def Coll.diag {S : Type} [SmallCategory S] (G : S ⥤ K) : WithTerminal S ⥤ Coll I₀ K :=
  WithTerminal.lift (G ⋙ Coll.inrF I₀ K) (fun s => Coll.str I₀ (G.obj s)) fun _ _ _ => rfl

/-- A cone of `K`, with `I₀` as a terminal object. -/
def Coll.cone {S : Type} [SmallCategory S] {G : S ⥤ K} (c : Cone G) :
    Cone (Coll.diag I₀ K G) where
  pt := .inr c.pt
  π :=
    { app := fun s => match s with
        | .of s => (Coll.inrF I₀ K).map (c.π.app s)
        | .star => Coll.str I₀ c.pt
      naturality := fun s t f => by
        match s, t, f with
        | .of s, .of t, f =>
          exact congrArg (Coll.inrF I₀ K).map (c.π.naturality (WithTerminal.down f))
        | .of s, .star, f => rfl
        | .star, .star, f =>
          exact (Category.id_comp _).trans (Category.comp_id _).symm }

/-- A finite diagram of a category. -/
structure FinDiag (D : Type v) [SmallCategory D] : Type (max 1 v) where
  /-- The shape. -/
  shape : Type
  /-- The arrows of the shape. -/
  [cat : SmallCategory shape]
  /-- The shape is finite. -/
  [fin : FinCategory shape]
  /-- The diagram. -/
  diag : shape ⥤ D

attribute [instance] FinDiag.cat FinDiag.fin

/-- A covering sieve. -/
structure Covering (J : GrothendieckTopology C) : Type (max 1 v) where
  /-- The object which is covered. -/
  pt : C
  /-- The sieve. -/
  sieve : Sieve pt
  /-- It is a covering sieve. -/
  mem : sieve ∈ J pt

variable [HasFiniteLimits C] [HasFiniteLimits K] (J : GrothendieckTopology C)

/-- The conditions: the functor is left exact on `C`, it sends the covering families of `C` to
colimits, and it gives a left exact functor from `K` to the objects over the image of `I₀`. -/
noncomputable def collSketch : Sketch.{max 1 v, v} (Coll I₀ K) where
  Lim := FinDiag C ⊕ FinDiag K
  limShape
    | .inl i => i.shape
    | .inr i => WithTerminal i.shape
  limCat
    | .inl i => i.cat
    | .inr i => inferInstanceAs (SmallCategory (WithTerminal i.shape))
  limFin
    | .inl i => i.fin
    | .inr i => inferInstanceAs (FinCategory (WithTerminal i.shape))
  limDiag
    | .inl i => i.diag ⋙ Coll.inlF I₀ K
    | .inr i => Coll.diag I₀ K i.diag
  limCone
    | .inl i => (Coll.inlF I₀ K).mapCone (limit.cone i.diag)
    | .inr i => Coll.cone I₀ K (limit.cone i.diag)
  Col := Covering J
  colShape i := i.sieve.arrows.category
  colCat _ := inferInstance
  colDiag i := i.sieve.arrows.diagram ⋙ Coll.inlF I₀ K
  colCocone i := (Coll.inlF I₀ K).mapCocone i.sieve.arrows.cocone

variable {E : Type w} [Category.{v} E]

omit [HasFiniteLimits C] [HasFiniteLimits K] in
/-- The cone in `E/M(I₀)` and the cone in `E`. -/
lemma isLimit_coll_iff (M : Coll I₀ K ⥤ E) {S : Type} [SmallCategory S] {G : S ⥤ K} (c : Cone G) :
    Nonempty (IsLimit (M.mapCone (Coll.cone I₀ K c))) ↔
      Nonempty (IsLimit ((Coll.overF I₀ K M).mapCone c)) := by
  let e : Coll.diag I₀ K G ⋙ M ≅ WithTerminal.liftFromOver.obj (G ⋙ Coll.overF I₀ K M) :=
    NatIso.ofComponents (fun s => match s with
      | .of _ => Iso.refl _
      | .star => Iso.refl _) fun {s t} f => by
        match s, t, f with
        | .of s, .of t, f => exact (Category.comp_id _).trans (Category.id_comp _).symm
        | .of s, .star, f => exact (Category.comp_id _).trans (Category.id_comp _).symm
        | .star, .star, f =>
          exact (Category.comp_id _).trans ((M.map_id _).trans (Category.id_comp _).symm)
  have h1 : (Cone.postcompose e.hom).obj (M.mapCone (Coll.cone I₀ K c)) ≅
      WithTerminal.coneEquiv.functor.obj ((Coll.overF I₀ K M).mapCone c) :=
    Cone.ext (Iso.refl _) fun s => match s with
      | .of _ => (Category.comp_id _).trans (Category.id_comp _).symm
      | .star => (Category.comp_id _).trans (Category.id_comp _).symm
  exact ⟨fun h => h.map fun h => WithTerminal.isLimitEquiv
      (((IsLimit.postcomposeHomEquiv e _).symm h).ofIsoLimit h1),
    fun h => h.map fun h => IsLimit.postcomposeHomEquiv e _
      ((WithTerminal.isLimitEquiv.symm h).ofIsoLimit h1.symm)⟩

omit [HasFiniteLimits K] in
/-- A left exact functor which sends the covering families to epimorphic families sends them to
colimits. -/
lemma isColimit_of_lexCont (hE : IsGiraudTopos E) {F : C ⥤ E} (hF : LexCont J E F) {X : C}
    (S : Sieve X) (hS : S ∈ J X) : Nonempty (IsColimit (F.mapCocone S.arrows.cocone)) := by
  have := hF.1
  have := hE.finiteLimits
  have H : ∀ s : Cocone (S.arrows.diagram ⋙ F), ∃ t : F.obj X ⟶ s.pt,
      ∀ j : S.arrows.category,
        F.map j.obj.hom ≫ t = s.ι.app j := fun s =>
    (isGiraudTopos_iff.1 hE).glue (fun j : S.arrows.category => F.map j.obj.hom)
      (fun u v h => hF.2 S hS u v fun Y f hf => h ⟨Over.mk f, hf⟩)
      (fun j => s.ι.app j) fun j k P a b hab => by
        have h1 := isLimitOfHasPullbackOfPreservesLimit F j.obj.hom k.obj.hom
        obtain ⟨l, hl₁, hl₂⟩ := PullbackCone.IsLimit.lift' h1 a b hab
        let p : S.arrows.category := ⟨Over.mk (pullback.fst j.obj.hom k.obj.hom ≫ j.obj.hom),
          S.downward_closed j.property _⟩
        let u : p ⟶ j := ObjectProperty.homMk (Over.homMk (pullback.fst j.obj.hom k.obj.hom) rfl)
        let v : p ⟶ k := ObjectProperty.homMk
          (Over.homMk (pullback.snd j.obj.hom k.obj.hom) pullback.condition.symm)
        have h2 : F.map (pullback.fst j.obj.hom k.obj.hom) ≫ s.ι.app j = s.ι.app p := s.w u
        have h3 : F.map (pullback.snd j.obj.hom k.obj.hom) ≫ s.ι.app k = s.ι.app p := s.w v
        have hl₁' : l ≫ F.map (pullback.fst j.obj.hom k.obj.hom) = a := hl₁
        have hl₂' : l ≫ F.map (pullback.snd j.obj.hom k.obj.hom) = b := hl₂
        rw [← hl₁', ← hl₂', Category.assoc, Category.assoc, h2, h3]
  exact ⟨{ desc := fun s => (H s).choose
           fac := fun s j => (H s).choose_spec j
           uniq := fun s m hm => hF.2 S hS _ _ fun Y f hf =>
             (hm ⟨Over.mk f, hf⟩).trans ((H s).choose_spec ⟨Over.mk f, hf⟩).symm }⟩

/-- The functors which satisfy the conditions. -/
theorem collSketch_isModel_iff (hE : IsGiraudTopos E) (M : Coll I₀ K ⥤ E) :
    (collSketch I₀ K J).IsModel M ↔ LexCont J E (Coll.inlF I₀ K ⋙ M) ∧
      PreservesFiniteLimits (Coll.overF I₀ K M) := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨⟨⟨fun S _ _ => ⟨fun {G} => ?_⟩⟩, fun X S hS Z g h H => ?_⟩,
      ⟨fun S _ _ => ⟨fun {G} => ?_⟩⟩⟩
    · exact preservesLimit_of_preserves_limit_cone (limit.isLimit G)
        (h1 (.inl ⟨S, G⟩)).some
    · have h3 : Nonempty (IsColimit ((Coll.inlF I₀ K ⋙ M).mapCocone S.arrows.cocone)) :=
        h2 ⟨X, S, hS⟩
      exact h3.some.hom_ext fun j => H j.obj.hom j.property
    · exact preservesLimit_of_preserves_limit_cone (limit.isLimit G)
        ((isLimit_coll_iff I₀ K M (limit.cone G)).1 (h1 (.inr ⟨S, G⟩))).some
  · rintro ⟨h1, h2⟩
    have := h1.1
    refine ⟨fun i => ?_, fun i => isColimit_of_lexCont J hE h1 i.sieve i.mem⟩
    match i with
    | .inl i =>
      have h3 : Nonempty (IsLimit ((Coll.inlF I₀ K ⋙ M).mapCone (limit.cone i.diag))) :=
        ⟨isLimitOfPreserves (Coll.inlF I₀ K ⋙ M) (limit.isLimit i.diag)⟩
      exact h3
    | .inr i =>
      have h3 := (isLimit_coll_iff I₀ K M (limit.cone i.diag)).2
        ⟨isLimitOfPreserves (Coll.overF I₀ K M) (limit.isLimit i.diag)⟩
      exact h3

end Conditions

/-! ## The structures over an object -/

section StrOver

variable {B : Type w₁} [Category.{v} B] (I : B) (K : Type v) [SmallCategory K] (E : Type w)
  [Category.{v} E]

/-- The pairs formed of an inverse image `F` from `B` to `E` and of a left exact functor from `K` to
the category `E/F(I)`. -/
structure StrOver where
  /-- The inverse image. -/
  base : InvIm B E
  /-- The functor to the objects over the image of `I`. -/
  str : K ⥤ Over (base.obj.obj I)
  /-- This functor is left exact. -/
  lex : PreservesFiniteLimits str

variable {I K E}

/-- A morphism of pairs: a natural transformation of the inverse images, and a natural
transformation of the functors out of `K` over the image of `I`. -/
@[ext]
structure StrOver.Hom (u v : StrOver I K E) where
  /-- The natural transformation of the inverse images. -/
  base : u.base ⟶ v.base
  /-- The natural transformation of the functors out of `K`. -/
  str : u.str ⋙ Over.forget _ ⟶ v.str ⋙ Over.forget _
  /-- The compatibility over the image of `I`. -/
  comm : ∀ k, str.app k ≫ (v.str.obj k).hom = (u.str.obj k).hom ≫ base.hom.app I

instance : Category (StrOver I K E) where
  Hom := StrOver.Hom
  id _ := ⟨𝟙 _, 𝟙 _, fun _ => (Category.id_comp _).trans (Category.comp_id _).symm⟩
  comp a b := ⟨a.base ≫ b.base, a.str ≫ b.str, fun k =>
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (b.comm k)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (a.comm k)).trans
        (Category.assoc _ _ _))))⟩
  id_comp a := StrOver.Hom.ext (Category.id_comp a.base) (Category.id_comp a.str)
  comp_id a := StrOver.Hom.ext (Category.comp_id a.base) (Category.comp_id a.str)
  assoc a b c := StrOver.Hom.ext (Category.assoc a.base b.base c.base)
    (Category.assoc a.str b.str c.str)

variable (I K E)

/-- The inverse image of a pair. -/
@[simps]
def StrOver.fst : StrOver I K E ⥤ InvIm B E where
  obj u := u.base
  map a := a.base

variable {I} {C : Type v} [SmallCategory C] {i : C ⥤ B} {I₀ : C} (e : i.obj I₀ ≅ I)

variable {K E} in
lemma StrOver.str_compat (u : StrOver I K E) {k l : K} (f : k ⟶ l) :
    (u.str ⋙ Over.forget _).map f ≫ (u.str.obj l).hom ≫ u.base.obj.map e.inv =
      (u.str.obj k).hom ≫ u.base.obj.map e.inv :=
  (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (Over.w (u.str.map f)))

variable {K E} in
/-- The functor out of the collage attached to a pair, on the objects. -/
def StrOver.collObj (u : StrOver I K E) : Coll I₀ K ⥤ E :=
  Coll.desc (i ⋙ u.base.obj) (u.str ⋙ Over.forget _)
    (fun k => (u.str.obj k).hom ≫ u.base.obj.map e.inv)
    (u.str_compat e)

variable {K E} in
lemma StrOver.collObj_map_str (u : StrOver I K E) (k : K) :
    (u.collObj e).map (Coll.str I₀ k) = (u.str.obj k).hom ≫ u.base.obj.map e.inv :=
  Coll.desc_map_str (i ⋙ u.base.obj) (u.str ⋙ Over.forget _) _ (u.str_compat e) k

/-- The functor out of the collage attached to a pair. -/
def StrOver.toColl : StrOver I K E ⥤ (Coll I₀ K ⥤ E) where
  obj u := u.collObj e
  map {u v} a := Coll.homMk (Functor.whiskerLeft i a.base.hom) a.str fun k => by
    refine (congrArg (· ≫ a.base.hom.app (i.obj I₀)) (u.collObj_map_str e k)).trans
      (Eq.trans ?_ (congrArg (a.str.app k ≫ ·) (v.collObj_map_str e k)).symm)
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (a.base.hom.naturality e.inv)).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (a.comm k).symm).trans ?_)
    exact Category.assoc _ _ _
  map_id u := by
    ext X
    match X with
    | .inl c => rfl
    | .inr k => rfl
  map_comp a b := by
    ext X
    match X with
    | .inl c => rfl
    | .inr k => rfl

variable {E} in
/-- The functor from `K` to the objects over the image of `I₀` which is attached to a pair. -/
def StrOver.overIso (u : StrOver I K E) : Coll.overF I₀ K ((StrOver.toColl K E e).obj u) ≅
    u.str ⋙ Over.map (u.base.obj.map e.inv) :=
  NatIso.ofComponents (fun k => Over.isoMk (Iso.refl _)
    ((Category.id_comp _).trans (u.collObj_map_str e k).symm)) fun _ =>
      Over.OverMorphism.ext ((Category.comp_id _).trans (Category.id_comp _).symm)

variable [i.Full] [i.Faithful] [HasFiniteLimits B] (hR : GiraudAxioms B) (hi : Generates i)
  [HasFiniteLimits C] [HasFiniteLimits K]

variable {E} in
include hR hi in
lemma StrOver.isModel (hE : IsGiraudTopos E) (u : StrOver I K E) :
    (collSketch I₀ K (giraudTopology hR hi)).IsModel ((StrOver.toColl K E e).obj u) := by
  refine (collSketch_isModel_iff I₀ K _ hE (u.collObj e)).2
    ⟨restrict_lexCont hR hi E u.base, ?_⟩
  have := u.lex
  have : (Over.map (u.base.obj.map e.inv)).IsEquivalence :=
    (Over.mapIso (u.base.obj.mapIso e.symm)).isEquivalence_functor
  have h5 : PreservesFiniteLimits (Over.map (u.base.obj.map e.inv)) := ⟨fun _ _ _ => inferInstance⟩
  have h6 : PreservesFiniteLimits (u.str ⋙ Over.map (u.base.obj.map e.inv)) :=
    comp_preservesFiniteLimits _ _
  exact @preservesFiniteLimits_of_natIso _ _ _ _ _ _ (u.overIso K e).symm h6

variable {E} in
/-- The functor from the pairs to the functors out of the collage which satisfy the conditions. -/
def StrOver.toModel (hE : IsGiraudTopos E) : StrOver I K E ⥤
    ((collSketch I₀ K (giraudTopology hR hi)).IsModel (E := E)).FullSubcategory :=
  ObjectProperty.lift _ (StrOver.toColl K E e) (StrOver.isModel K e hR hi hE)

variable {E}

lemma StrOver.toModel_faithful (hE : IsGiraudTopos E) :
    (StrOver.toModel K e hR hi hE).Faithful where
  map_injective {u v a b} h := by
    have := restrictTo_isEquivalence hR hi hE
    have h1 : (StrOver.toColl K E e).map a = (StrOver.toColl K E e).map b :=
      congrArg (fun k => k.hom) h
    refine StrOver.Hom.ext ((restrictTo hR hi E).map_injective (ObjectProperty.hom_ext _
      (NatTrans.ext (funext fun c => ?_)))) (NatTrans.ext (funext fun k => ?_))
    · exact congrArg (fun t => NatTrans.app t (.inl c)) h1
    · exact congrArg (fun t => NatTrans.app t (.inr k)) h1

lemma StrOver.toModel_full (hE : IsGiraudTopos E) : (StrOver.toModel K e hR hi hE).Full where
  map_surjective {u v} g := by
    have := restrictTo_isEquivalence hR hi hE
    let g' : (StrOver.toColl K E e).obj u ⟶ (StrOver.toColl K E e).obj v := g.hom
    let a₀ : i ⋙ u.base.obj ⟶ i ⋙ v.base.obj := Functor.whiskerLeft (Coll.inlF I₀ K) g'
    let b : u.str ⋙ Over.forget _ ⟶ v.str ⋙ Over.forget _ :=
      Functor.whiskerLeft (Coll.inrF I₀ K) g'
    obtain ⟨a, ha⟩ := (restrictTo hR hi E).map_surjective
      (X := u.base) (Y := v.base) (ObjectProperty.homMk a₀)
    have ha' : ∀ c, a.hom.app (i.obj c) = a₀.app c := fun c =>
      congrArg (fun t => NatTrans.app t.hom c) ha
    have hc : ∀ k, b.app k ≫ (v.str.obj k).hom = (u.str.obj k).hom ≫ a.hom.app I := fun k => by
      have h1 := ((congrArg (· ≫ a₀.app I₀) (u.collObj_map_str e k)).symm.trans
        (g'.naturality (Coll.str I₀ k))).trans
          (congrArg (b.app k ≫ ·) (v.collObj_map_str e k))
      have h2 : ((u.str.obj k).hom ≫ a.hom.app I) ≫ v.base.obj.map e.inv =
          (b.app k ≫ (v.str.obj k).hom) ≫ v.base.obj.map e.inv := by
        refine ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
          (a.hom.naturality e.inv).symm).trans (Category.assoc _ _ _).symm)).trans ?_
        exact (congrArg (_ ≫ ·) (ha' I₀)).trans (h1.trans (Category.assoc _ _ _).symm)
      exact ((cancel_mono _).1 h2).symm
    refine ⟨⟨a, b, hc⟩, ObjectProperty.hom_ext _ (NatTrans.ext (funext fun X => ?_))⟩
    match X with
    | .inl c => exact ha' c
    | .inr k => rfl

lemma StrOver.toModel_essSurj (hE : IsGiraudTopos E) :
    (StrOver.toModel K e hR hi hE).EssSurj where
  mem_essImage := fun ⟨M, hM⟩ => by
    have := restrictTo_isEquivalence hR hi hE
    obtain ⟨h1, h2⟩ := (collSketch_isModel_iff I₀ K _ hE M).1 hM
    let L : (LexCont (giraudTopology hR hi) E).FullSubcategory := ⟨Coll.inlF I₀ K ⋙ M, h1⟩
    let F : InvIm B E := (restrictTo hR hi E).objPreimage L
    let t : i ⋙ F.obj ≅ Coll.inlF I₀ K ⋙ M :=
      (LexCont (giraudTopology hR hi) E).ι.mapIso ((restrictTo hR hi E).objObjPreimageIso L)
    let r : M.obj (.inl I₀) ≅ F.obj.obj I := (t.app I₀).symm ≪≫ F.obj.mapIso e
    have : (Over.map r.hom).IsEquivalence := (Over.mapIso r).isEquivalence_functor
    let u : StrOver I K E := ⟨F, Coll.overF I₀ K M ⋙ Over.map r.hom, comp_preservesFiniteLimits _ _⟩
    refine ⟨u, ⟨ObjectProperty.isoMk _ (NatIso.ofComponents (fun X => match X with
      | .inl c => t.app c
      | .inr k => Iso.refl _) fun {X Y} f => ?_)⟩⟩
    match X, Y, f with
    | .inl _, .inl _, f => exact t.hom.naturality f
    | .inr k, .inr _, f => exact (Category.comp_id _).trans (Category.id_comp _).symm
    | .inr k, .inl d, f =>
      change (((M.map (Coll.str I₀ k) ≫ t.inv.app I₀ ≫ F.obj.map e.hom) ≫ F.obj.map e.inv) ≫
        F.obj.map (i.map f)) ≫ t.hom.app d = 𝟙 _ ≫ M.map _
      have h3 : t.inv.app I₀ ≫ F.obj.map (i.map f) ≫ t.hom.app d =
          M.map ((Coll.inlF I₀ K).map f) :=
        (congrArg (_ ≫ ·) (t.hom.naturality f)).trans (t.inv_hom_id_app_assoc I₀ _)
      simp only [Category.assoc, Category.id_comp, ← F.obj.map_comp_assoc, e.hom_inv_id]
      rw [h3, ← M.map_comp]
      exact congrArg (M.map (X := .inr k) (Y := .inl d)) (Category.id_comp (obj := C) f)

/-- The pairs are the functors out of the collage which satisfy the conditions. -/
noncomputable def StrOver.modelEquiv (hE : IsGiraudTopos E) : StrOver I K E ≌
    ((collSketch I₀ K (giraudTopology hR hi)).IsModel (E := E)).FullSubcategory :=
  have := StrOver.toModel_faithful K e hR hi hE
  have := StrOver.toModel_full K e hR hi hE
  have := StrOver.toModel_essSurj K e hR hi hE
  have : (StrOver.toModel K e hR hi hE).IsEquivalence := { }
  (StrOver.toModel K e hR hi hE).asEquivalence

end StrOver

/-! ## Small sites which contain a given object -/

section Site

variable {B : Type w₁} [Category.{v} B]

/-- The shapes of the limits which give the finite limits. -/
abbrev lexShape (b : Bool) : Type := bif b then WalkingCospan else Discrete PEmpty

instance (b : Bool) : SmallCategory (lexShape b) := match b with
  | true => inferInstanceAs (SmallCategory WalkingCospan)
  | false => inferInstanceAs (SmallCategory (Discrete PEmpty))

/-- A topos has a small full generating subcategory with finite limits which contains a given
object. -/
theorem exists_small_site (hB : IsGiraudTopos B) (I : B) :
    ∃ (C : Type v) (_ : SmallCategory C) (_ : HasFiniteLimits C) (i : C ⥤ B) (_ : i.Full)
      (_ : i.Faithful) (_ : Generates i) (I₀ : C), Nonempty (i.obj I₀ ≅ I) := by
  have := hB.finiteLimits
  obtain ⟨S, G, hG⟩ := (isGiraudTopos_iff.1 hB).generator
  let P₀ : ObjectProperty B := ObjectProperty.ofObj fun s : Option S => s.elim I G
  let P : ObjectProperty B := P₀.limitsClosure lexShape
  have h0 : ∀ s, P (Option.elim s I G) := fun s =>
    P₀.le_limitsClosure lexShape _ (ObjectProperty.ofObj_apply _ s)
  have : ∀ b, Small.{v} (lexShape b) := fun b => match b with
    | true => inferInstanceAs (Small.{v} WalkingCospan)
    | false => inferInstanceAs (Small.{v} (Discrete PEmpty))
  have : ObjectProperty.EssentiallySmall.{v} P := by
    dsimp only [P]
    infer_instance
  have : P.IsClosedUnderLimitsOfShape WalkingCospan :=
    inferInstanceAs ((P₀.limitsClosure lexShape).IsClosedUnderLimitsOfShape (lexShape true))
  have : P.IsClosedUnderLimitsOfShape (Discrete PEmpty) :=
    inferInstanceAs ((P₀.limitsClosure lexShape).IsClosedUnderLimitsOfShape (lexShape false))
  have h1 : HasPullbacks P.FullSubcategory := inferInstance
  have h2 : HasTerminal P.FullSubcategory := inferInstance
  have h3 : HasFiniteLimits P.FullSubcategory := hasFiniteLimits_of_hasTerminal_and_pullbacks
  let q := equivSmallModel.{v} P.FullSubcategory
  refine ⟨SmallModel.{v} P.FullSubcategory, inferInstance,
    ⟨fun _ _ _ => Adjunction.hasLimitsOfShape_of_equivalence q.inverse⟩, q.inverse ⋙ P.ι,
    inferInstance, inferInstance, fun X Y f g h => ?_, q.functor.obj ⟨I, h0 none⟩,
    ⟨P.ι.mapIso (q.unitIso.app _).symm⟩⟩
  refine hG f g fun s a => ?_
  let e : (q.inverse ⋙ P.ι).obj (q.functor.obj ⟨G s, h0 (some s)⟩) ≅ G s :=
    P.ι.mapIso (q.unitIso.app _).symm
  have h4 := h _ (e.hom ≫ a)
  rw [Category.assoc, Category.assoc] at h4
  exact (cancel_epi e.hom).1 h4

end Site

/-! ## The classification -/

section Classification

variable {B : Type w₁} [Category.{v} B]

/-- ORG14LNb5gE-14978 (4:09:38) [prop], for every kind of structure defined by finite limits. Let
`B` be a topos, `I` an object of `B` and `K` a small category with finite limits. There is a topos
`P`, the sheaves on a small site, with an inverse image `p` from `B` to `P`, such that, for every
topos `E`, the inverse images from `P` to `E` are the pairs formed of an inverse image `F` from `B`
to `E` and of a left exact functor from `K` to `E/F(I)`. The inverse image from `B` to `E` of a pair
is the composite with `p`: this is an equivalence over `B`. -/
@[buffalo "ORG14LNb5gE-14978"]
theorem exists_classifying_strOver (hB : IsGiraudTopos B) (I : B) (K : Type v) [SmallCategory K]
    [HasFiniteLimits K] :
    ∃ (C' : Type v) (_ : SmallCategory C') (J' : GrothendieckTopology C')
      (p : B ⥤ Sheaf J' (Type v)) (hp : IsInverseImage B (Sheaf J' (Type v)) p),
      ∀ {E : Type w} [Category.{v} E], IsGiraudTopos E →
        ∃ e : InvIm (Sheaf J' (Type v)) E ≌ StrOver I K E,
          Nonempty (e.functor ⋙ StrOver.fst I K E ≅ InvIm.precomp hp) := by
  have := hB.finiteLimits
  obtain ⟨C, _, _, i, _, _, hi, I₀, ⟨e⟩⟩ := exists_small_site hB I
  have hR := isGiraudTopos_iff.1 hB
  let S := collSketch I₀ K (giraudTopology hR hi)
  have hP : IsGiraudTopos S.Classifying := sheaf_isGiraudTopos _
  let u := (StrOver.modelEquiv K e hR hi hP).inverse.obj
    ⟨S.universalModel, S.universalModel_isModel⟩
  let t : i ⋙ u.base.obj ≅ Coll.inlF I₀ K ⋙ S.universalModel :=
    Functor.isoWhiskerLeft (Coll.inlF I₀ K) ((S.IsModel (E := S.Classifying)).ι.mapIso
      ((StrOver.modelEquiv K e hR hi hP).counitIso.app
        ⟨S.universalModel, S.universalModel_isModel⟩))
  refine ⟨_, _, _, u.base.obj, u.base.property, fun {E} _ hE => ?_⟩
  let q := StrOver.modelEquiv K e hR hi hE
  refine ⟨(S.classified hE).trans q.symm, ⟨?_⟩⟩
  have := restrictTo_isEquivalence hR hi hE
  refine Functor.fullyFaithfulCancelRight
    (restrictTo hR hi E ⋙ (LexCont (giraudTopology hR hi) E).ι) ?_
  let W := (Functor.whiskeringLeft C (Coll I₀ K) E).obj (Coll.inlF I₀ K)
  let a : ((S.classified hE).functor ⋙ q.inverse) ⋙ q.functor ⋙ (S.IsModel (E := E)).ι ⋙ W ≅
      (S.classified hE).functor ⋙ (S.IsModel (E := E)).ι ⋙ W :=
    Functor.isoWhiskerLeft (S.classified hE).functor
      (Functor.isoWhiskerRight q.counitIso ((S.IsModel (E := E)).ι ⋙ W))
  refine Iso.trans a (NatIso.ofComponents (fun G => (Functor.isoWhiskerRight t G.obj).symm) ?_)
  intro G G' α
  ext c
  exact (α.hom.naturality (t.inv.app c)).symm

/-- ORG14LNb5gE-14978 (4:09:38) [prop], the existence. Let `B` be a topos and `I` an object of `B`.
There is a topos `P` which classifies the rings over `I`: it is given with an inverse image `p` from
`B` to `P`, and, for every topos `E`,

* the inverse images from `P` to `E` are the pairs formed of an inverse image `F` from `B` to `E`
  and of a left exact functor from `Kᵒᵖ` to `E/F(I)`, `K` being the category of the finitely
  presented rings; the inverse image from `B` to `E` of a pair is the composite with `p`;
* for each `F`, these left exact functors are the inverse images from `R` to `E/F(I)`, where `R` is
  the topos of the presheaves on `Kᵒᵖ`, the classifying topos of rings: they are the rings of the
  topos `E/F(I)`, that is the rings over `F(I)`. -/
@[buffalo "ORG14LNb5gE-14978"]
theorem exists_classifying_ring_over (hB : IsGiraudTopos B) (I : B) :
    ∃ (C' : Type v) (_ : SmallCategory C') (J' : GrothendieckTopology C')
      (p : B ⥤ Sheaf J' (Type v)) (hp : IsInverseImage B (Sheaf J' (Type v)) p),
      ∀ {E : Type w} [Category.{v} E], IsGiraudTopos E →
        (∃ e : InvIm (Sheaf J' (Type v)) E ≌ StrOver I (FPModel CommRingCat.{v})ᵒᵖ E,
          Nonempty (e.functor ⋙ StrOver.fst I _ E ≅ InvIm.precomp hp)) ∧
        ∀ F : InvIm B E,
          Nonempty (InvIm ((FPModel CommRingCat.{v})ᵒᵖᵒᵖ ⥤ Type v) (Over (F.obj.obj I)) ≌
            ObjectProperty.FullSubcategory
              fun G : (FPModel CommRingCat.{v})ᵒᵖ ⥤ Over (F.obj.obj I) =>
                PreservesFiniteLimits G) := by
  obtain ⟨C', _, J', p, hp, h⟩ := exists_classifying_strOver.{v, w} hB I
    (FPModel CommRingCat.{v})ᵒᵖ
  exact ⟨C', inferInstance, J', p, hp, fun {E} _ hE =>
    ⟨h hE, fun F => ⟨presheafClassifiesLex (over_isGiraudTopos hE _)⟩⟩⟩

end Classification

end Buffalo.Topos.Classify
