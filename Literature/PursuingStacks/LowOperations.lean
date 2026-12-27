/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Literature.PursuingStacks.CellMatching
public import Literature.PursuingStacks.UniqueDecomposition
public import Mathlib.CategoryTheory.Limits.Types.Pushouts

/-!
# The operations into a shape form an aspheric category

Let `C` be a globular theory with a cellular presentation `P`, and `W` a basic localizer.

* `isAspherical_of_two_sieves`, `isAsphericalPresheaf_of_glue`: a category covered by two aspheric
  sieves with aspheric intersection is aspheric, and the form of this for presheaves.
* `shape_isAspherical`: the category of cells of a globular sum is aspheric.
* `isFreeOver_baseFam`: unique decomposition of the operations of `C`.
* `lowOps_isAspherical`: for every `ρ`, the operations of rank `< ρ` into a shape form a
  `W`-aspheric category.
* `mem_toDiagrams`: for every model `X` of `C`, the functor from the category `El P X` of cells
  of `X` to the category `C/X` of all its diagrams is in `W`.

The last statement plays the part of the cellular resolution of `C/X` in hexagon:2612.06611, § 4,
for the models of a cellularly presented theory; the category `El P X` and the proof, which uses no
topological space, are ours. It is not Theorem 4.3 of that paper.
-/

@[expose] public section

universe u

namespace Literature.PursuingStacks

open CategoryTheory CategoryTheory.Limits Opposite LeanPool.HomotopyTheoryOfCategories

/-! ## Union of two sieves, and gluing of presheaves -/

section Glue

variable {W : MorphismProperty Cat.{u, u}} {A : Type u} [SmallCategory A]

/-- A functor between aspheric categories is in `W`. -/
theorem mem_of_isAspherical (hW : IsBasicLocalizer W) {A B : Type u} [SmallCategory A]
    [SmallCategory B] (F : A ⥤ B) (hA : IsAspherical W A) (hB : IsAspherical W B) :
    W F.toCatHom := by
  have e : F.toCatHom ≫ (Functor.star B).toCatHom = (Functor.star A).toCatHom :=
    congrArg Functor.toCatHom (Functor.punit_ext' _ _)
  exact hW.of_postcomp _ (Functor.star B).toCatHom hB (e.symm ▸ hA)

/-- The poset of two incomparable elements above a least one. -/
abbrev Fork : Type u := ULift.{u} { p : Bool × Bool // p ≠ (true, true) }

instance : OrderBot Fork.{u} where
  bot := ⟨⟨(false, false), by decide⟩⟩
  bot_le := fun ⟨⟨(a, b), _⟩⟩ ↦ ⟨Bool.false_le a, Bool.false_le b⟩

/-- **Union of two sieves.** -/
theorem isAspherical_of_two_sieves (hW : IsBasicLocalizer W) (U V : ObjectProperty A)
    (hU : ∀ {a b : A}, (a ⟶ b) → U b → U a) (hV : ∀ {a b : A}, (a ⟶ b) → V b → V a)
    (hUV : ∀ a, U a ∨ V a) (h₀ : IsAspherical W (U ⊓ V).FullSubcategory)
    (h₁ : IsAspherical W U.FullSubcategory) (h₂ : IsAspherical W V.FullSubcategory) :
    IsAspherical W A := by
  classical
  let S : Fork.{u} → ObjectProperty A := fun k a ↦
    (k.down.val.1 = false → V a) ∧ (k.down.val.2 = false → U a)
  let rk : ∀ a, (⊤ : ObjectProperty A) a → Fork.{u} := fun a _ ↦
    ⟨⟨(!decide (V a), !decide (U a)), by
      rcases hUV a with h | h <;> simp [h]⟩⟩
  have hS : ∀ k a, S k a ↔ ∃ h : (⊤ : ObjectProperty A) a, rk a h ≤ k := by
    rintro ⟨⟨⟨p, q⟩, hpq⟩⟩ a
    have : (∃ h : (⊤ : ObjectProperty A) a, rk a h ≤ ⟨⟨(p, q), hpq⟩⟩) ↔
        (!decide (V a)) ≤ p ∧ (!decide (U a)) ≤ q := ⟨fun h ↦ h.2, fun h ↦ ⟨trivial, h⟩⟩
    rw [this]
    change ((p = false → V a) ∧ (q = false → U a)) ↔ _
    by_cases hVa : V a <;> by_cases hUa : U a <;> cases p <;> cases q <;> simp [hVa, hUa]
  have hm : ∀ {a b : A} (ha : (⊤ : ObjectProperty A) a) (hb : (⊤ : ObjectProperty A) b),
      (a ⟶ b) → rk a ha ≤ rk b hb := by
    intro a b _ _ f
    refine ⟨?_, ?_⟩
    · change (!decide (V a)) ≤ (!decide (V b))
      by_cases h : V b
      · simp [h, hV f h]
      · simp [h, Bool.le_true]
    · change (!decide (U a)) ≤ (!decide (U b))
      by_cases h : U b
      · simp [h, hU f h]
      · simp [h, Bool.le_true]
  have hA : ∀ k, IsAspherical W (S k).FullSubcategory := by
    rintro ⟨⟨⟨p, q⟩, hpq⟩⟩
    have e : ∀ (Q Q' : ObjectProperty A), Q = Q' → IsAspherical W Q.FullSubcategory →
        IsAspherical W Q'.FullSubcategory := by
      rintro Q _ rfl h
      exact h
    cases p <;> cases q
    · refine e (U ⊓ V) _ ?_ h₀
      funext a
      exact propext ⟨fun h ↦ ⟨fun _ ↦ h.2, fun _ ↦ h.1⟩, fun h ↦ ⟨h.2 rfl, h.1 rfl⟩⟩
    · refine e V _ ?_ h₂
      funext a
      exact propext ⟨fun h ↦ ⟨fun _ ↦ h, fun h' ↦ (nomatch h')⟩, fun h ↦ h.1 rfl⟩
    · refine e U _ ?_ h₁
      funext a
      exact propext ⟨fun h ↦ ⟨fun h' ↦ (nomatch h'), fun _ ↦ h⟩, fun h ↦ h.2 rfl⟩
    · exact (hpq rfl).elim
  have key : W (ObjectProperty.ιOfLE (show S ⊥ ≤ ⊤ from le_top)).toCatHom :=
    mem_union hS hW hm (fun k ↦ mem_of_isAspherical hW _ (hA ⊥) (hA k)) le_top
  have ht := (isAspherical_iff_of_mem hW _ key).1 (hA ⊥)
  have : (⊤ : ObjectProperty A).ι.IsEquivalence :=
    { essSurj := ⟨fun a ↦ ⟨⟨a, trivial⟩, ⟨Iso.refl _⟩⟩⟩ }
  exact (isAspherical_iff_of_isEquivalence hW (⊤ : ObjectProperty A).ι).1 ht

theorem elt_mapObj {X Z : Aᵒᵖ ⥤ Type u} (f : X ⟶ Z) (t : CostructuredArrow yoneda X) :
    elt ((CostructuredArrow.map f).obj t) = f.app _ (elt t) :=
  yonedaEquiv_comp t.hom f

/-- The elements of a presheaf in the image of a map. -/
def imageProp {X Z : Aᵒᵖ ⥤ Type u} (f : X ⟶ Z) : ObjectProperty (CostructuredArrow yoneda Z) :=
  fun t ↦ ∃ x, f.app _ x = elt t

/-- The elements of `X`, sent to the elements of `Z` in the image of `f`. -/
def imageLift {X Z : Aᵒᵖ ⥤ Type u} (f : X ⟶ Z) :
    CostructuredArrow yoneda X ⥤ (imageProp f).FullSubcategory :=
  (imageProp f).lift (CostructuredArrow.map f) fun t ↦ ⟨elt t, (elt_mapObj f t).symm⟩

/-- For an injective map, these are the same. -/
theorem imageLift_isEquivalence {X Z : Aᵒᵖ ⥤ Type u} (f : X ⟶ Z)
    (hf : ∀ a, Function.Injective (f.app a)) : (imageLift f).IsEquivalence :=
  { faithful := ⟨fun {s t} g g' h ↦ by
      ext
      exact congrArg (fun k ↦ k.hom.left) h⟩
    full := ⟨fun {s t} g ↦ by
      refine ⟨homOfElt g.hom.left (hf _ ?_), ?_⟩
      · refine (ConcreteCategory.congr_hom (f.naturality g.hom.left.op) (elt t)).trans ?_
        refine Eq.trans ?_ ((elt_map g.hom).trans (elt_mapObj f s))
        exact congrArg (Z.map g.hom.left.op) (elt_mapObj f t).symm
      · ext
        rfl⟩
    essSurj := ⟨by
      rintro ⟨t, x, hx⟩
      have e : elt ((CostructuredArrow.map f).obj (ofElt x)) = elt t :=
        (elt_mapObj f _).trans ((congrArg _ (elt_ofElt x)).trans hx)
      refine ⟨ofElt x, ⟨(imageProp f).isoMk (CostructuredArrow.isoMk (Iso.refl _) ?_)⟩⟩
      apply yonedaEquiv.injective
      refine Eq.trans ?_ e.symm
      exact congrArg yonedaEquiv ((congrArg (· ≫ t.hom) (yoneda.map_id _)).trans
        (Category.id_comp _))⟩ }

theorem imageProp_isAspherical (hW : IsBasicLocalizer W) {X Z : Aᵒᵖ ⥤ Type u} (f : X ⟶ Z)
    (hf : ∀ a, Function.Injective (f.app a)) (hX : IsAsphericalPresheaf W X) :
    IsAspherical W (imageProp f).FullSubcategory := by
  have := imageLift_isEquivalence f hf
  exact (isAspherical_iff_of_isEquivalence hW (imageLift f)).1 hX

theorem imageProp_hom {X Z : Aᵒᵖ ⥤ Type u} (f : X ⟶ Z) {s t : CostructuredArrow yoneda Z}
    (φ : s ⟶ t) : imageProp f t → imageProp f s := by
  rintro ⟨x, hx⟩
  exact ⟨X.map φ.left.op x, (ConcreteCategory.congr_hom (f.naturality φ.left.op) x).trans
    ((congrArg _ hx).trans (elt_map φ))⟩

/-- **Gluing.** A presheaf covered by two aspheric subpresheaves with aspheric intersection is
aspheric. -/
theorem isAsphericalPresheaf_of_glue (hW : IsBasicLocalizer W) {K X Y Z : Aᵒᵖ ⥤ Type u}
    (k : K ⟶ Z) (f : X ⟶ Z) (g : Y ⟶ Z) (hk : ∀ a, Function.Injective (k.app a))
    (hf : ∀ a, Function.Injective (f.app a)) (hg : ∀ a, Function.Injective (g.app a))
    (hc : ∀ a z, (∃ x, f.app a x = z) ∨ ∃ y, g.app a y = z)
    (hi : ∀ a z, (∃ w, k.app a w = z) ↔ (∃ x, f.app a x = z) ∧ ∃ y, g.app a y = z)
    (hK : IsAsphericalPresheaf W K) (hX : IsAsphericalPresheaf W X)
    (hY : IsAsphericalPresheaf W Y) : IsAsphericalPresheaf W Z := by
  refine isAspherical_of_two_sieves hW (imageProp f) (imageProp g)
    (imageProp_hom f) (imageProp_hom g)
    (fun t ↦ hc _ _) ?_ (imageProp_isAspherical hW f hf hX) (imageProp_isAspherical hW g hg hY)
  have e : imageProp k = imageProp f ⊓ imageProp g := by
    funext t
    exact propext (hi _ _)
  exact e ▸ imageProp_isAspherical hW k hk hK

end Glue

namespace Coherators

open OAI.Grothendieck

variable {W : MorphismProperty Cat.{0, 0}} {C : GlobularTheory.{0}} (P : C.CellularPresentation)

/-! ## The cells of a shape -/

section Shapes

theorem disk_isAspherical (hW : IsBasicLocalizer W) (n : ℕ) :
    IsAsphericalPresheaf W (GlobularPresheaf.disk.{0} n) := by
  have e : yoneda.obj (Globe.mk n) ≅ GlobularPresheaf.disk.{0} n :=
    NatIso.ofComponents (fun _ ↦ Equiv.toIso Equiv.ulift.symm) fun _ ↦ rfl
  have : (CostructuredArrow.map (S := yoneda) e.hom).IsEquivalence :=
    (CostructuredArrow.mapIso (S := yoneda) e).isEquivalence_functor
  exact (isAspherical_iff_of_isEquivalence hW
    (CostructuredArrow.map (S := yoneda) e.hom)).1 (isAsphericalPresheaf_yoneda hW _)

theorem face_injective {m n : ℕ} (h : m < n) (side : Bool) (a : Globeᵒᵖ) :
    Function.Injective ((GlobularPresheaf.face.{0} h side).app a) := by
  rintro ⟨f⟩ ⟨g⟩ e
  have e' : (show Globe.Face _ _ from f).comp (.face h side) =
      (show Globe.Face _ _ from g).comp (.face h side) := congrArg ULift.down e
  refine congrArg ULift.up ?_
  change Globe.Face _ _ at f g
  cases f with
  | id =>
    cases g with
    | id => rfl
    | face lt _ => exact (lt_irrefl _ lt).elim
  | face lt s =>
    cases g with
    | id => exact (lt_irrefl _ lt).elim
    | face lt' s' =>
      have e₂ : (Globe.Face.face (lt.trans h) s : Globe.Face _ n) = .face (lt'.trans h) s' := e'
      simp only [Globe.Face.face.injEq] at e₂
      subst e₂
      rfl

/-- **The category of cells of a globular sum is aspheric.** -/
theorem shape_isAspherical (hW : IsBasicLocalizer W) : ∀ S : Shape,
    IsAsphericalPresheaf W S.realize ∧
      ∀ a, Function.Injective ((Table.lastInclusion S.2).app a) := by
  rintro ⟨n, T⟩
  induction T with
  | globe n => exact ⟨disk_isAspherical hW n, fun _ ↦ Function.injective_id⟩
  | @attach l T b h hl hr ih =>
    have hp : ∀ a : Globeᵒᵖ, IsPushout
        ((GlobularPresheaf.face.{0} hl true ≫ T.lastInclusion).app a)
        ((GlobularPresheaf.face.{0} hr false).app a)
        ((pushout.inl (GlobularPresheaf.face hl true ≫ T.lastInclusion)
          (GlobularPresheaf.face hr false)).app a)
        ((pushout.inr (GlobularPresheaf.face hl true ≫ T.lastInclusion)
          (GlobularPresheaf.face hr false)).app a) := fun a ↦
      (IsPushout.of_hasPushout (GlobularPresheaf.face hl true ≫ T.lastInclusion)
        (GlobularPresheaf.face hr false)).map ((evaluation _ _).obj a)
    have hs : ∀ a, Function.Injective
        ((GlobularPresheaf.face.{0} hl true ≫ T.lastInclusion).app a) := fun a ↦
      (ih.2 a).comp (face_injective hl true a)
    have hR : ∀ a, Function.Injective ((pushout.inr (GlobularPresheaf.face hl true ≫
        T.lastInclusion) (GlobularPresheaf.face hr false)).app a) := fun a ↦
      Types.pushoutCocone_inr_injective_of_isColimit (hp a).isColimit (hs a)
    have hL : ∀ a, Function.Injective ((pushout.inl (GlobularPresheaf.face hl true ≫
        T.lastInclusion) (GlobularPresheaf.face hr false)).app a) := fun a ↦
      Types.pushoutCocone_inr_injective_of_isColimit (hp a).flip.isColimit
        (face_injective hr false a)
    refine ⟨?_, hR⟩
    refine isAsphericalPresheaf_of_glue hW
      (GlobularPresheaf.face hr false ≫ pushout.inr _ _) (pushout.inl _ _) (pushout.inr _ _)
      (fun a ↦ (hR a).comp (face_injective hr false a)) hL hR
      (fun a z ↦ Types.eq_or_eq_of_isPushout (hp a) z) (fun a z ↦ ⟨?_, ?_⟩)
      (disk_isAspherical hW b) ih.1 (disk_isAspherical hW h)
    · rintro ⟨w, rfl⟩
      exact ⟨⟨_, ConcreteCategory.congr_hom (hp a).w w⟩, _, rfl⟩
    · rintro ⟨⟨x, hx⟩, y, rfl⟩
      obtain ⟨w, -, hw⟩ := (Types.pushoutCocone_inl_eq_inr_iff_of_isColimit (hp a).isColimit
        (hs a) x y).1 hx
      exact ⟨w, congrArg _ hw⟩

end Shapes

/-! ## The free model on a shape -/

section Rep

/-- The empty model. -/
def emptyModel (C : GlobularTheory.{0}) : C.Model where
  presheaf := (Functor.const _).obj PEmpty
  sums _ _ _ _ _ := (Types.isPullback_iff _ _ _ _).2
    ⟨rfl, fun x : PEmpty ↦ x.elim, fun x : PEmpty ↦ x.elim⟩

/-- The free model on `S`, sent to the expressions in the cells of `S`. -/
noncomputable def repMap (S : Shape) :
    GlobularTheory.Model.freeShape C S ⟶ codeModel P (emptyModel C) (ShapeCell S) :=
  show yoneda.obj (⟨S⟩ : C.Obj) ⟶ (codeModel P (emptyModel C) (ShapeCell S)).presheaf from
    yonedaEquiv.symm (show CodeDiag P (emptyModel C) (ShapeCell S) S from Code.ext)

/-- The maps of globes into `S`, as cells of the free model. -/
noncomputable def repNew (S : Shape) (c : ShapeCell S) :
    Σ n, Diag (GlobularTheory.Model.freeShape C S) (Shape.globe n) := ⟨c.1, C.base c.arrow⟩

/-- The empty model maps to every model. -/
def fromEmpty (X : C.Model) : emptyModel C ⟶ X :=
  show (emptyModel C).presheaf ⟶ X.presheaf from
  { app := fun _ ↦ ↾fun x : PEmpty ↦ x.elim
    naturality := fun _ _ _ ↦ by
      apply ConcreteCategory.hom_ext
      exact fun x : PEmpty ↦ x.elim }

theorem code_rep (S : Shape) (c : ShapeCell S) : code (repMap P S) (repNew S c).2 = .ext c := by
  refine (congrFun (congrFun (congrArg (fun k ↦ k.val.2)
    ((codeAction P (emptyModel C) (ShapeCell S)).map_base c.arrow)) _) (topCell c.1)).trans ?_
  exact congrArg Code.ext (arrow_top c)

theorem oldOrNew_rep (S : Shape) :
    OldOrNew (fromEmpty (GlobularTheory.Model.freeShape C S)) (repNew S) = baseFam S := by
  funext n x
  refine propext ⟨fun h ↦ ?_, ?_⟩
  · cases h with
    | old y => exact (show PEmpty from y).elim
    | new c => exact ⟨c.arrow, rfl⟩
  · rintro ⟨φ, rfl⟩
    have := OldOrNew.new (i := fromEmpty (GlobularTheory.Model.freeShape C S)) (new := repNew S)
      ((topCell n).map φ)
    exact Eq.mp (congrArg (fun φ ↦ OldOrNew (fromEmpty (GlobularTheory.Model.freeShape C S))
      (repNew S) n (C.base φ)) (map_topCell φ)) this

/-- **Unique decomposition of operations**: an operation of `C` which is not a map of globular sums
is in at most one way a generator followed by a diagram of operations. -/
theorem isFreeOver_baseFam (S : Shape) : IsFreeOver P (baseFam (C := C) S) := by
  rw [← oldOrNew_rep]
  refine isFreeOver_of_codes (h := repMap P S) (fun y ↦ (show PEmpty from y).elim)
    (code_rep P S) ?_ ?_
  · intro m n φ x hx
    rw [oldOrNew_rep] at hx ⊢
    obtain ⟨ψ, rfl⟩ := hx
    exact ⟨φ ≫ ψ, (C.base_comp φ ψ).symm⟩
  · intro n x
    rw [oldOrNew_rep]
    exact (reach_iff _).2 (gen_top P _)

theorem code_base {S : Shape} {n : ℕ} (φ : Shape.globe n ⟶ S) :
    code (repMap P S) (show Diag (GlobularTheory.Model.freeShape C S) (Shape.globe n) from
      C.base φ) = .ext ((topCell n).map φ) :=
  (congrArg (fun φ ↦ code (repMap P S) (show Diag (GlobularTheory.Model.freeShape C S)
    (Shape.globe n) from C.base φ)) (map_topCell φ)).symm.trans (code_rep P S ((topCell n).map φ))

include P in
/-- Distinct cells of a shape stay distinct in a cellularly presented theory. -/
theorem base_injective {S : Shape} {n : ℕ} {φ ψ : Shape.globe n ⟶ S}
    (h : C.base φ = C.base ψ) : φ = ψ := by
  have h' := (code_base P φ).symm.trans
    ((congrArg (fun x : Diag (GlobularTheory.Model.freeShape C S) (Shape.globe n) ↦
      code (repMap P S) x) h).trans (code_base P ψ))
  injection h' with h'
  exact arrow_injective h'

/-- The value of a generator is never a map of globular sums. -/
theorem gop_not_base {S : Shape} (g : GenIdx P)
    (y : Diag (GlobularTheory.Model.freeShape C S) (gar P g.2)) :
    ¬ baseFam S _ (GlobularTheory.Model.eval _ (gop P g.2) y) := by
  rintro ⟨φ, hφ⟩
  have h₁ := code_gop_node (repMap P S) g y fun z ↦ (show PEmpty from z).elim
  exact nomatch h₁.symm.trans ((congrArg (code (repMap P S)) hφ).trans (code_base P φ))

theorem cellArrow_elt {S : Shape} {s t : CostructuredArrow yoneda S.realize} (g : s ⟶ t) :
    GlobularTheory.shapeGlobes.map g.left ≫ S.cellArrow (op t.left) (elt t) =
      S.cellArrow (op s.left) (elt s) :=
  (Shape.cellArrow_map S g.left.op (elt t)).symm.trans (congrArg _ (elt_map g))

/-- The cells of `S`, among the operations into `S`. -/
noncomputable def shapeCells (ρ : ℕ∞) (S : Shape) : CostructuredArrow yoneda S.realize ⥤
    (baseProp P ρ (baseFam (C := C) S)).FullSubcategory where
  obj t := ⟨⟨.globe t.left.dim, C.base (S.cellArrow (op t.left) (elt t))⟩, ⟨_, rfl⟩⟩
  map g := ObjectProperty.homMk ⟨C.base (GlobularTheory.shapeGlobes.map g.left), ⟨_, rfl⟩,
    (C.base_comp _ _).symm.trans (congrArg C.base (cellArrow_elt g))⟩
  map_id t := ObjectProperty.hom_ext _ (Subtype.ext
    ((congrArg C.base (GlobularTheory.shapeGlobes.map_id t.left)).trans (C.base_id _)))
  map_comp f g := ObjectProperty.hom_ext _ (Subtype.ext
    ((congrArg C.base (GlobularTheory.shapeGlobes.map_comp f.left g.left)).trans
      (C.base_comp _ _)))

theorem shapeCells_isEquivalence (ρ : ℕ∞) (S : Shape) : (shapeCells P ρ S).IsEquivalence where
  faithful := ⟨fun {s t} f g h ↦ by
    ext
    have h' : C.base (GlobularTheory.shapeGlobes.map f.left) =
        C.base (GlobularTheory.shapeGlobes.map g.left) := congrArg (fun k ↦ k.hom.val) h
    exact uliftYoneda.map_injective (base_injective P h')⟩
  full := ⟨fun {s t} f ↦ by
    obtain ⟨⟨f, ⟨φ, rfl⟩, hf⟩⟩ := f
    obtain ⟨g, rfl⟩ := exists_face φ
    have h' : S.cellArrow (op s.left) (S.realize.map
        (show s.left ⟶ t.left from g).op (elt t)) = S.cellArrow (op s.left) (elt s) :=
      (Shape.cellArrow_map S (show s.left ⟶ t.left from g).op (elt t)).trans
        (base_injective P ((C.base_comp _ _).trans hf))
    exact ⟨homOfElt g (uliftYonedaEquiv.symm.injective h'), rfl⟩⟩
  essSurj := ⟨by
    rintro ⟨⟨t | g, x⟩, hx⟩
    · obtain ⟨φ, rfl⟩ := hx
      have e : ∀ ψ : Shape.globe t ⟶ S, ψ = φ →
          (⟨⟨.globe t, C.base ψ⟩, ⟨ψ, rfl⟩⟩ : (baseProp P ρ (baseFam (C := C) S)).FullSubcategory) =
            ⟨⟨.globe t, C.base φ⟩, ⟨φ, rfl⟩⟩ := by
        rintro _ rfl
        rfl
      refine ⟨ofElt (a := Globe.mk t) ((topCell t).map φ).2, ⟨eqToIso (e _ ?_)⟩⟩
      exact (congrArg (S.cellArrow (op (Globe.mk t))) (elt_ofElt _)).trans (map_topCell φ)
    · exact (gop_not_base P g x hx.2).elim⟩

/-- **The operations of rank `< ρ` into a shape form an aspheric category**, for every basic
localizer. -/
theorem lowOps_isAspherical (hW : IsBasicLocalizer W) (ρ : ℕ∞) :
    ∀ S, IsAspherical W (LowOps P ρ S) := by
  induction ρ using WellFoundedLT.induction with
  | ind ρ ih =>
    intro S
    have := shapeCells_isEquivalence P ρ S
    refine (isAspherical_iff_of_mem hW _ (mem_baseProp_le hW (isFreeOver_baseFam P S)
      fun r hr ↦ ih r hr)).1 ?_
    exact (isAspherical_iff_of_isEquivalence hW (shapeCells P ρ S)).1
      (shape_isAspherical hW S).1

end Rep

/-! ## The cells of a model and its diagrams -/

section Diagrams

variable {P} (X : C.Model)

/-- The category of cells of a model maps to the category of its diagrams. -/
def toDiagrams : El P X ⥤ CostructuredArrow yoneda X.presheaf where
  obj a := ofElt (a := (⟨a.obj.shape⟩ : C.Obj)) a.val
  map {a b} f := homOfElt (s := ofElt (a := (⟨a.obj.shape⟩ : C.Obj)) a.val)
    (t := ofElt (a := (⟨b.obj.shape⟩ : C.Obj)) b.val) f.val
    ((congrArg _ (elt_ofElt _)).trans (f.property.2.trans (elt_ofElt _).symm))
  map_id _ := by
    ext
    rfl
  map_comp _ _ := by
    ext
    rfl

/-- The operations into the shape of a diagram, sent to the slice over it. -/
def diagramSlice (t : CostructuredArrow yoneda X.presheaf) :
    El P (GlobularTheory.Model.freeShape C t.left.shape) ⥤
      CostructuredArrow (toDiagrams (P := P) X) t where
  obj a := CostructuredArrow.mk
    (Y := (⟨a.obj, X.eval (show C.Hom a.obj.shape t.left.shape from a.val) (elt t)⟩ : El P X))
    (homOfElt (s := ofElt (a := (⟨a.obj.shape⟩ : C.Obj)) (X.eval
      (show C.Hom a.obj.shape t.left.shape from a.val) (elt t))) a.val (elt_ofElt _).symm)
  map {a b} f := CostructuredArrow.homMk ⟨f.val, f.property.1,
      (eval_comp X _ _ _).symm.trans (congrArg (fun g ↦ X.eval g (elt t)) f.property.2)⟩ (by
    ext
    exact f.property.2)

theorem diagramSlice_isEquivalence (t : CostructuredArrow yoneda X.presheaf) :
    (diagramSlice (P := P) X t).IsEquivalence where
  faithful := ⟨fun {a b} f g h ↦ Subtype.ext (congrArg (fun k ↦ k.left.val) h)⟩
  full := ⟨fun {a b} g ↦ ⟨⟨g.left.val, g.left.property.1,
    congrArg (fun k ↦ k.left) (CostructuredArrow.w g)⟩, rfl⟩⟩
  essSurj := ⟨by
    rintro ⟨⟨s, x⟩, ⟨⟨⟩⟩, k⟩
    have e : X.eval (show C.Hom s.shape t.left.shape from k.left) (elt t) = x :=
      (elt_map k).trans (elt_ofElt _)
    let i : (⟨s, X.eval (show C.Hom s.shape t.left.shape from k.left) (elt t)⟩ : El P X) ≅ ⟨s, x⟩ :=
      { hom := ⟨C.id _, Ok.id _, (eval_id X _).trans e.symm⟩
        inv := ⟨C.id _, Ok.id _, (eval_id X _).trans e⟩
        hom_inv_id := Subtype.ext (C.id_comp _)
        inv_hom_id := Subtype.ext (C.id_comp _) }
    refine ⟨⟨s, k.left⟩, ⟨CostructuredArrow.isoMk i ?_⟩⟩
    ext
    exact C.id_comp _⟩

/-- **The category of cells of a model computes the category of its diagrams**, for every basic
localizer. -/
theorem mem_toDiagrams (hW : IsBasicLocalizer W) : W (toDiagrams (P := P) X).toCatHom := by
  refine mem_of_isAsphericalFunctor hW _ fun t ↦ ?_
  have := diagramSlice_isEquivalence (P := P) X t
  refine (isAspherical_iff_of_isEquivalence hW (diagramSlice X t)).1 ?_
  have h : ∀ a, reachProp P ⊤ (baseFam (C := C) t.left.shape) a := by
    rintro ⟨s | g, f⟩
    · exact (reach_iff _).2 (gen_top P _)
    · exact ⟨ENat.natCast_lt_top _, (good_reach_iff _).2 (gen_top P _)⟩
  have : (reachProp P ⊤ (baseFam (C := C) t.left.shape)).ι.IsEquivalence :=
    { essSurj := ⟨fun a ↦ ⟨⟨a, h a⟩, ⟨Iso.refl _⟩⟩⟩ }
  exact (isAspherical_iff_of_isEquivalence hW (reachProp P ⊤ (baseFam (C := C)
    t.left.shape)).ι).1 (lowOps_isAspherical P hW ⊤ _)

end Diagrams

end Coherators

end Literature.PursuingStacks
