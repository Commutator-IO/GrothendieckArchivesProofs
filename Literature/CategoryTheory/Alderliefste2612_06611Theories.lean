/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Literature.CategoryTheory.Alderliefste2612_06611WeakEquivalences
public import Literature.PursuingStacks.CanonicalCoherator

/-!
# Alderliefste, hexagon:2612.06611: contractible theories, Theorem 5.5

The paper (AI-produced research programme; not checked by a human) extends its results from
coherators to every contractible theory `T`, cellular or not: a theory is contractible when all
pairs of parallel maps `D_n → S` have fillers. This file proves this extension for theories over
the globular sums, that is, for lean-pool's `GlobularTheory`, and for every basic localizer `W`.
The paper allows more arities; that generality is not treated.

The proof is the paper's. For a presheaf `X` on `B` and a functor `u : A ⥤ B`, the slice of
`A/u^*X ⥤ B/X` over `(b, x)` is `A/u^* B(-, b)` (`restrictSlice_isEquivalence`). For a morphism
`χ : C ⟶ T` from a coherator and `b` a globular sum, `u^* B(-, b)` is a contractible model of `C`.

## Main results

* `restrictElements_mem`: Theorem 5.5 (b), `C/χ^*X ⥤ T/X` is in `W`.
* `asphericModelsFor_of_contractible`: Theorem 5.5 (a), `T/X` is aspheric for `X` contractible.
* `conjectureAFor_of_contractible`: Theorem 6.1 for `T`, given a contractible model with two
  separated sections.
* `conjectureAFor_topTheory`: Example 6.3, the theory of glued disks is a strict test category.
* `presheafWeq_of_exactBoundaryTest`: one direction of Theorem 7.1 for `T`. Weak equivalences are
  expressed by the exact boundary test, which only depends on globular sets; for a coherator the two
  notions agree (`weakEquivalence_iff_exactBoundaryTest`).

## References

* hexagon:2612.06611v1 (https://hexagonmath.org/2612.06611v1), Sections 2, 5, 6 and 7
-/

@[expose] public section

namespace Literature.Alderliefste2612_06611

open CategoryTheory CategoryTheory.Limits Opposite LeanPool.HomotopyTheoryOfCategories
open OAI.Grothendieck OAI.Grothendieck.GlobularTheory.Model
open Literature.PursuingStacks Literature.PursuingStacks.Coherators
open Literature.PursuingStacks.Coherators.Disks

/-! ## Restriction of presheaves and categories of elements -/

section Restriction

variable {A B : Type} [Category.{0} A] [Category.{0} B] (u : A ⥤ B)

/-- For `u : A ⥤ B` and a presheaf `X` on `B`, the functor `A/u^*X ⥤ B/X`. -/
def restrictElements (X : Bᵒᵖ ⥤ Type) :
    CostructuredArrow yoneda (u.op ⋙ X) ⥤ CostructuredArrow yoneda X where
  obj s := CostructuredArrow.mk (Y := u.obj s.left)
    (yonedaEquiv.symm (show X.obj (op (u.obj s.left)) from
      yonedaEquiv (F := u.op ⋙ X) s.hom))
  map {s t} f := CostructuredArrow.homMk (u.map f.left) (by
    refine (yonedaEquiv_symm_map (u.map f.left).op _).symm.trans (congrArg yonedaEquiv.symm ?_)
    refine (yonedaEquiv_naturality t.hom f.left).trans ?_
    exact congrArg yonedaEquiv (CostructuredArrow.w f))
  map_id s := CostructuredArrow.hom_ext _ _ (u.map_id s.left)
  map_comp f g := CostructuredArrow.hom_ext _ _ (u.map_comp f.left g.left)

variable {X : Bᵒᵖ ⥤ Type} (t : CostructuredArrow yoneda X)

theorem restrictElements_condition (s : CostructuredArrow yoneda (u.op ⋙ X))
    (g : u.obj s.left ⟶ t.left) :
    yoneda.map g ≫ t.hom = ((restrictElements u X).obj s).hom ↔
      X.map g.op (yonedaEquiv t.hom) = yonedaEquiv (F := u.op ⋙ X) s.hom := by
  rw [yonedaEquiv_naturality]
  exact Equiv.eq_symm_apply yonedaEquiv

/-- The functors `A/u^*X ⥤ B/X` are natural in `X`. -/
theorem restrictElements_natural {X Y : Bᵒᵖ ⥤ Type} (f : X ⟶ Y) :
    CostructuredArrow.map (S := yoneda) (Functor.whiskerLeft u.op f) ⋙ restrictElements u Y =
      restrictElements u X ⋙ CostructuredArrow.map f := by
  refine CategoryTheory.Functor.ext (fun s ↦ ?_) fun s t g ↦ CostructuredArrow.hom_ext _ _ ?_
  · refine congrArg (CostructuredArrow.mk (S := yoneda) (Y := u.obj s.left)) ?_
    exact yonedaEquiv.injective ((yonedaEquiv.apply_symm_apply _).trans
      (congrArg (f.app _) ((yonedaEquiv (X := u.obj s.left) (F := X)).apply_symm_apply
        (yonedaEquiv (F := u.op ⋙ X) s.hom)).symm))
  · have key : ∀ {P Q : CostructuredArrow yoneda Y} (h : P = Q),
        (eqToHom h).left = eqToHom (congrArg (fun R ↦ R.left) h) := by
      rintro P _ rfl
      rfl
    refine Eq.trans ?_ (congrArg₂ (fun (a : u.obj s.left ⟶ u.obj s.left)
      (b : u.obj t.left ⟶ u.obj t.left) ↦ a ≫ u.map g.left ≫ b) (key _) (key _)).symm
    exact ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The fibre of `A/u^*X ⥤ B/X` over `(b, x)` is the category of elements of `u^* B(-, b)`. -/
def restrictSlice : CostructuredArrow (restrictElements u X) t ⥤
    CostructuredArrow yoneda (u.op ⋙ yoneda.obj t.left) where
  obj k := CostructuredArrow.mk (Y := k.left.left)
    (yonedaEquiv.symm (show (u.op ⋙ yoneda.obj t.left).obj (op k.left.left) from k.hom.left))
  map {k l} f := CostructuredArrow.homMk f.left.left (by
    refine (yonedaEquiv_symm_map f.left.left.op _).symm.trans (congrArg yonedaEquiv.symm ?_)
    exact congrArg (fun m ↦ CostructuredArrow.Hom.left m) (CostructuredArrow.w f))
  map_id _ := rfl
  map_comp _ _ := rfl

theorem restrictSlice_isEquivalence : (restrictSlice u t).IsEquivalence where
  faithful := ⟨fun {_ _ _ _} h ↦ by
    refine CostructuredArrow.hom_ext _ _ (CostructuredArrow.hom_ext _ _ ?_)
    exact congrArg (fun k ↦ k.left) h⟩
  full := ⟨fun {k l} f ↦ by
    let m : k.left.left ⟶ l.left.left := f.left
    let x : u.obj l.left.left ⟶ t.left := l.hom.left
    let y : u.obj k.left.left ⟶ t.left := k.hom.left
    have h : u.map m ≫ x = y := by
      refine (yonedaEquiv (X := k.left.left) (F := u.op ⋙ yoneda.obj t.left)).symm.injective ?_
      exact (yonedaEquiv_symm_map (F := u.op ⋙ yoneda.obj t.left) m.op x).trans
        (CostructuredArrow.w f)
    have hk := (restrictElements_condition u t k.left y).1 (CostructuredArrow.w k.hom)
    have hl := (restrictElements_condition u t l.left x).1 (CostructuredArrow.w l.hom)
    have h' : yoneda.map m ≫ l.left.hom = k.left.hom := by
      refine yonedaEquiv.injective ((yonedaEquiv_naturality l.left.hom m).symm.trans ?_)
      refine Eq.trans ((congrArg ((u.op ⋙ X).map m.op) hl).symm.trans ?_) hk
      rw [← h, op_comp, X.map_comp]
      rfl
    exact ⟨CostructuredArrow.homMk (CostructuredArrow.homMk m h')
      (CostructuredArrow.hom_ext _ _ h), rfl⟩⟩
  essSurj := ⟨fun s ↦ by
    let g : u.obj s.left ⟶ t.left := yonedaEquiv s.hom
    let r : CostructuredArrow yoneda (u.op ⋙ X) := CostructuredArrow.mk (Y := s.left)
      (yonedaEquiv.symm (show (u.op ⋙ X).obj (op s.left) from X.map g.op (yonedaEquiv t.hom)))
    have hr : X.map g.op (yonedaEquiv t.hom) = yonedaEquiv (F := u.op ⋙ X) r.hom :=
      (Equiv.apply_symm_apply (yonedaEquiv (X := s.left) (F := u.op ⋙ X)) _).symm
    let k : CostructuredArrow (restrictElements u X) t := CostructuredArrow.mk (Y := r)
      (CostructuredArrow.homMk g ((restrictElements_condition u t r g).2 hr))
    refine ⟨k, ⟨CostructuredArrow.isoMk (Iso.refl _) ?_⟩⟩
    exact (congrArg (· ≫ _) (yoneda.map_id _)).trans ((Category.id_comp _).trans
      (yonedaEquiv.symm_apply_apply s.hom).symm)⟩

end Restriction

/-! ## Contractible theories -/

theorem exactBoundaryTest_restrictModel {C T : GlobularTheory.{0}} (a : GlobularTheory.Morphism C T)
    {X Y : T.Model} (f : X ⟶ Y) (hf : GlobularSet.ExactBoundaryTest (underlyingMap f)) :
    GlobularSet.ExactBoundaryTest (underlyingMap
      (show restrictModel a X ⟶ restrictModel a Y from
        Functor.whiskerLeft (theoryFunctor a).op f)) := by
  have e : ∀ (Z : T.Model) {m n : ℕ} (k : Globe.mk m ⟶ Globe.mk n) (x : Z.underlying.Cell n),
      (restrictModel a Z).presheaf.map (C.globes.map k).op x =
        Z.presheaf.map (T.globes.map k).op x := fun Z _ _ k x ↦
    congrArg (fun g ↦ Z.presheaf.map (Quiver.Hom.op g) x) (theoryFunctor_arity a _)
  have hs : ∀ (Z : T.Model) n (x : Z.underlying.Cell (n + 1)),
      (restrictModel a Z).underlying.source n x = Z.underlying.source n x := fun Z n x ↦
    e Z (Globe.source n) x
  have ht : ∀ (Z : T.Model) n (x : Z.underlying.Cell (n + 1)),
      (restrictModel a Z).underlying.target n x = Z.underlying.target n x := fun Z n x ↦
    e Z (Globe.target n) x
  refine exactBoundaryTest_of_liftsFrom _ (fun y ↦ ?_) fun n b c hc y ys yt ↦ ?_
  · obtain ⟨x, -, z, zs, zt⟩ := hf 0 PUnit.unit y rfl
    exact ⟨x, z, (hs Y 0 z).trans zs, (ht Y 0 z).trans zt⟩
  · have hc' : X.underlying.Parallel n b c := by
      cases n with
      | zero => trivial
      | succ n =>
        exact ⟨(hs X n b).symm.trans (hc.1.trans (hs X n c)),
          (ht X n b).symm.trans (hc.2.trans (ht X n c))⟩
    obtain ⟨x, xs, xt, z, zs, zt⟩ := liftsFrom_of_exactBoundaryTest hf n b c hc' y
      ((hs Y n y).symm.trans ys) ((ht Y n y).symm.trans yt)
    exact ⟨x, (hs X n x).trans xs, (ht X n x).trans xt, z, (hs Y _ z).trans zs,
      (ht Y _ z).trans zt⟩

section Theories

/-- A globular theory is **contractible** in the sense of the paper (Section 2.3) when its free
models on the globular sums are contractible: all pairs of parallel maps `D_n → S` have fillers,
with no bound on the height of `S`. -/
def IsContractible (T : GlobularTheory.{0}) : Prop :=
  ∀ S, (freeShape T S).underlying.HasFillers

/-- The admissible pairs of a contractible theory have fillers. -/
theorem IsContractible.fills {T : GlobularTheory.{0}} (hT : IsContractible T) :
    Contractible T := fun p ↦ by
  have hp : (freeShape T p.arity).underlying.Parallel p.n p.source p.target := by
    obtain ⟨n, S, h, f, g, hp⟩ := p
    cases n <;> exact hp
  obtain ⟨z, hz⟩ := hT p.arity (p.n + 1) ⟨(p.source, p.target), hp⟩
  have hz := congrArg Subtype.val hz
  exact ⟨z, congrArg Prod.fst hz, congrArg Prod.snd hz⟩

/-- A coherator of lean-pool's convention is contractible in this sense. -/
theorem isContractible_of_isCoherator {T : GlobularTheory.{0}} (hT : T.IsCoherator) :
    IsContractible T := freeShape_hasFillers T hT

variable {W : MorphismProperty Cat.{0, 0}} (hW : IsBasicLocalizer W)
  {C T : GlobularTheory.{0}} (hC : C.IsCoherator) (hT : IsContractible T)

include hW hC hT in
/-- **Theorem 5.5 (b) of the paper**, for a contractible theory `T` over the globular sums, cellular
or not, and a map `χ : C ⟶ T` from a coherator: for every model `X` of
`T`, the functor `C/χ^*X ⥤ T/X` is in `W`. -/
theorem restrictElements_mem (a : GlobularTheory.Morphism C T) (X : T.Model) :
    W (restrictElements (theoryFunctor a) X.presheaf).toCatHom := by
  refine mem_of_isAsphericalFunctor hW _ fun t ↦ ?_
  have := restrictSlice_isEquivalence (theoryFunctor a) t
  refine (isAspherical_iff_of_isEquivalence hW (restrictSlice (theoryFunctor a) t)).2 ?_
  exact isAsphericalPresheaf_of_hasFillers hW hC (restrictModel a (freeShape T t.left.shape))
    (hasFillers_restrictModel a _ (hT _))

include hT in
theorem exists_morphism_from_coherator :
    ∃ C : GlobularTheory.{0}, C.IsCoherator ∧ Nonempty (GlobularTheory.Morphism C T) :=
  ⟨canonicalCoherator, canonicalCoherator_isCoherator,
    exists_morphism_of_contractible canonicalPresentation hT.fills⟩

include hW hT in
/-- **Theorem 5.5 (a) of the paper**, for a contractible theory over the globular sums, cellular
or not: `T/X` is aspheric for every contractible model `X`. -/
theorem asphericModelsFor_of_contractible : AsphericModelsFor W T := by
  obtain ⟨C, hC, ⟨a⟩⟩ := exists_morphism_from_coherator hT
  intro X hX
  exact (isAspherical_iff_of_mem hW _ (restrictElements_mem hW hC hT a X)).1
    (isAsphericalPresheaf_of_hasFillers hW hC _ (hasFillers_restrictModel a X hX))

include hW hT in
/-- **Theorem 7.1 of the paper, one direction**, for a contractible theory over the globular sums:
if a map of models passes the exact boundary test (for a coherator: if it is a weak equivalence),
then `T/X ⥤ T/Y` is in `W`. -/
theorem presheafWeq_of_exactBoundaryTest {X Y : T.Model} (f : X ⟶ Y)
    (hf : GlobularSet.ExactBoundaryTest (underlyingMap f)) :
    presheafWeq T.Obj W (show X.presheaf ⟶ Y.presheaf from f) := by
  obtain ⟨C, hC, ⟨a⟩⟩ := exists_morphism_from_coherator hT
  let f' : restrictModel a X ⟶ restrictModel a Y := Functor.whiskerLeft (theoryFunctor a).op f
  have hf' : GlobularSet.ExactBoundaryTest (underlyingMap f') :=
    exactBoundaryTest_restrictModel a f hf
  have h := presheafWeq_of_weakEquivalence hW hC f' (weakEquivalence_of_exactBoundaryTest hC f' hf')
  have hX := restrictElements_mem hW hC hT a X
  have hY := restrictElements_mem hW hC hT a Y
  have := hW.twoOutOfThree
  have e : (CostructuredArrow.map (S := yoneda) (show (restrictModel a X).presheaf ⟶
      (restrictModel a Y).presheaf from f')).toCatHom ≫
        (restrictElements (theoryFunctor a) Y.presheaf).toCatHom =
      (restrictElements (theoryFunctor a) X.presheaf).toCatHom ≫
        (CostructuredArrow.map (S := yoneda) (show X.presheaf ⟶ Y.presheaf from f)).toCatHom :=
    congrArg Functor.toCatHom (restrictElements_natural (theoryFunctor a) _)
  have h' : W (_ ≫ _) := W.comp_mem _ _ h hY
  exact W.of_precomp _ _ hX (congrArg (fun k ↦ W k) e ▸ h')

include hW hT in
/-- **Theorem 6.1 of the paper** for a contractible theory `T` over the globular sums: if a
contractible model has two constant sections that differ on every shape, then `T` is a strict
`W`-test category. -/
theorem conjectureAFor_of_contractible (I : T.Model) (hI : I.underlying.HasFillers)
    (J : SeparatingInterval T.Obj) (hJ : J.I = I.presheaf) : ConjectureAFor W T := by
  have h := asphericModelsFor_of_contractible hW hT
  refine isStrictTestCategory_of_separatingInterval hW ⟨?_, fun S S' ↦ ?_⟩ J (hJ ▸ h I hI)
  · have : ∀ S, Unique ((pointModel T).presheaf.obj S) := fun _ ↦ inferInstanceAs (Unique PUnit)
    have := isEquivalence_proj (X := (pointModel T).presheaf)
    exact (isAspherical_iff_of_isEquivalence hW (CostructuredArrow.proj yoneda _)).1
      (h _ (hasFillers_pointModel T))
  · exact h _ (hasFillers_prodModel (hT S.shape) (hT S'.shape))

/-- The theory of glued disks is contractible, with no bound on the heights. -/
theorem isContractible_topTheory : IsContractible topTheory := by
  intro S n b
  cases n with
  | zero => exact ⟨topTheory.base (show Shape.globe 0 ⟶ S from
      show GlobularPresheaf.disk 0 ⟶ S.realize from
        GlobularPresheaf.faceLE (Nat.zero_le S.1) false ≫ S.last), rfl⟩
  | succ n =>
    obtain ⟨⟨f, g⟩, hb⟩ := b
    have hp : topTheory.Parallel n f g := by cases n <;> exact hb
    have := contractibleSpace_diskShapes S.snd
    obtain ⟨z, hz₀, hz₁⟩ := exists_fill (Y := diskShapes.obj S) n ((globeIso n).inv ≫ f)
      ((globeIso n).inv ≫ g) (boundary_agree n f g hp)
    refine ⟨show diskShapes.obj (Shape.globe (n + 1)) ⟶ diskShapes.obj S from
      (globeIso (n + 1)).hom ≫ z, Subtype.ext (Prod.ext ?_ ?_)⟩
    · change diskShapes.map (Shape.face (Nat.lt_succ_self n) false) ≫
        (globeIso (n + 1)).hom ≫ z = f
      rw [reassoc_of% (globeIso_face (Nat.lt_succ_self n) false), hz₀]
      exact Iso.hom_inv_id_assoc _ _
    · change diskShapes.map (Shape.face (Nat.lt_succ_self n) true) ≫
        (globeIso (n + 1)).hom ≫ z = g
      rw [reassoc_of% (globeIso_face (Nat.lt_succ_self n) true), hz₁]
      exact Iso.hom_inv_id_assoc _ _

include hW hT in
/-- A contractible theory with a morphism to the theory of glued disks is a strict `W`-test
category. -/
theorem conjectureAFor_of_morphism (a : GlobularTheory.Morphism T topTheory) :
    ConjectureAFor W T :=
  conjectureAFor_of_contractible hW hT (intervalModel a) (hasFillers_intervalModel a) (interval a)
    rfl

include hW in
/-- **Example 6.3 of the paper**: the theory of glued disks, with `Top(|S|, |T|)` as maps `S → T`,
is a strict `W`-test category. -/
theorem conjectureAFor_topTheory : ConjectureAFor W topTheory :=
  conjectureAFor_of_morphism hW isContractible_topTheory (GlobularTheory.Morphism.id _)

end Theories

end Literature.Alderliefste2612_06611
