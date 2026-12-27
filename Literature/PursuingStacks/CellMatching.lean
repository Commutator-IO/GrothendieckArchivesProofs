/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Literature.PursuingStacks.CellCategory

/-!
# The cells of a model, up to a basic localizer

Let `X` be a model of a cellularly presented theory `C`, and `B` a family of cells of `X` over which
the decomposition by generating operations is unique (`IsFreeOver`). `mem_baseProp_le`: in the
category `El P X` of the cells of `X` and of the generators applied to diagrams of `X`, the
inclusion of the part given by `B` in the part reached from `B` by the generators of rank `< ρ` is
in every basic localizer `W`, provided that, for each `r < ρ` and each shape `S`, the category
`LowOps P r S` of the operations of rank `< r` into `S` is `W`-aspheric.

This is a combinatorial statement of ours. It is meant to replace the cellular resolution of
hexagon:2612.06611, § 4, and is not a formalisation of that resolution. The hypotheses
`IsFreeOver` and the asphericity of `LowOps` are assumed here.
-/

@[expose] public section

namespace Literature.PursuingStacks.Coherators

open CategoryTheory CategoryTheory.Limits Opposite OAI.Grothendieck
open LeanPool.HomotopyTheoryOfCategories

variable {W : MorphismProperty Cat.{0, 0}} {C : GlobularTheory.{0}} {P : C.CellularPresentation}
  {X : C.Model} {ρ : ℕ∞} {B : ∀ n, Diag X (Shape.globe n) → Prop}

/-- The operations of rank `< r` into the shape `S`, as a full subcategory of the category of
cells of the free model on `S`. -/
abbrev LowOps (P : C.CellularPresentation) (ρ : ℕ∞) (S : Shape) : Type :=
  (reachProp P ρ (baseFam (C := C) S)).FullSubcategory

namespace FreeCell

/-- The cell of a free cell. -/
abbrev x (i : FreeCell (P := P) ρ B) : El P X := El.cell (X.eval (gop P i.val.1.2) i.val.2)

/-- The generator of a free cell, with its diagram. -/
abbrev e (i : FreeCell (P := P) ρ B) : El P X := El.op i.val.1 i.val.2

/-- An operation of smaller rank gives an object with an arrow to `e i`. -/
theorem ok_of_low (i : FreeCell (P := P) ρ B) (a : El P (GlobularTheory.Model.freeShape C
    (gar P i.val.1.2))) (ha : reachProp P i.val.1.1 (baseFam _) a) :
    Ok a.obj (.gen i.val.1) a.val := by
  obtain ⟨t, f⟩ := a
  cases t with
  | globe n => exact Or.inl ((reach_iff _).1 ha)
  | gen g => exact Or.inl ⟨by exact_mod_cast ha.1, (good_reach_iff _).1 ha.2⟩

/-- The object of the cells of `X` given by an operation into the arity of `i`. -/
abbrev push (i : FreeCell (P := P) ρ B) (a : El P (GlobularTheory.Model.freeShape C
    (gar P i.val.1.2))) : El P X := ⟨a.obj, X.eval (show C.Hom a.obj.shape _ from a.val) i.val.2⟩

theorem push_mem (i : FreeCell (P := P) ρ B) (a : El P (GlobularTheory.Model.freeShape C
    (gar P i.val.1.2))) (ha : reachProp P i.val.1.1 (baseFam _) a) :
    reachProp P ρ B (i.push a) := by
  obtain ⟨t, f⟩ := a
  cases t with
  | globe n => exact (good_reach i.property.1.1.le ((reach_iff _).1 ha) i.property.1.2).top
  | gen g =>
    exact ⟨ha.1.trans i.property.1.1,
      good_reach i.property.1.1.le ((good_reach_iff _).1 ha.2) i.property.1.2⟩

theorem push_ne_x (hB : IsFreeOver P B) (i : FreeCell (P := P) ρ B)
    (a : El P (GlobularTheory.Model.freeShape C (gar P i.val.1.2)))
    (ha : reachProp P i.val.1.1 (baseFam _) a) : i.push a ≠ i.x := by
  obtain ⟨t, f⟩ := a
  cases t with
  | globe n =>
    intro h
    refine i.not_before hB ⟨n, f, (reach_iff _).1 ha, ?_⟩
    have : ∀ a b : El P X, a = b → ∀ n m x y, a = ⟨.globe n, x⟩ → b = ⟨.globe m, y⟩ →
        (⟨m, y⟩ : Σ n, Diag X (Shape.globe n)) = ⟨n, x⟩ := by
      rintro a _ rfl n m x y rfl h
      cases h
      rfl
    exact this _ _ h _ _ _ _ rfl rfl
  | gen g => exact fun h ↦ nomatch congrArg El.obj h

theorem push_ne_e (i : FreeCell (P := P) ρ B)
    (a : El P (GlobularTheory.Model.freeShape C (gar P i.val.1.2)))
    (ha : reachProp P i.val.1.1 (baseFam _) a) : i.push a ≠ i.e := by
  obtain ⟨t, f⟩ := a
  cases t with
  | globe n => exact fun h ↦ nomatch congrArg El.obj h
  | gen g =>
    intro h
    have h' : g = i.val.1 := CellObj.gen.inj (congrArg El.obj h)
    have := ha.1
    rw [h'] at this
    exact lt_irrefl _ this

section Slice

variable (hB : IsFreeOver P B) (i : FreeCell (P := P) ρ B) (D : ObjectProperty (El P X))
  (hD : ∀ a, reachProp P ρ B a → a ≠ i.x → a ≠ i.e → (a ⟶ i.e) → D a)

/-- The arrow of the cells of `X` into `e i` given by an operation of smaller rank. -/
def pushHom (a : El P (GlobularTheory.Model.freeShape C (gar P i.val.1.2)))
    (ha : reachProp P i.val.1.1 (baseFam _) a) : i.push a ⟶ i.e :=
  ⟨a.val, i.ok_of_low a ha, rfl⟩

/-- The operations of smaller rank into the arity of `i`, sent to the slice over `e i`. -/
def pushFunctor : LowOps P i.val.1.1 (gar P i.val.1.2) ⥤ CostructuredArrow D.ι i.e where
  obj a := CostructuredArrow.mk
    (Y := (⟨i.push a.obj, hD _ (i.push_mem _ a.property) (i.push_ne_x hB _ a.property)
      (i.push_ne_e _ a.property) (i.pushHom _ a.property)⟩ : D.FullSubcategory))
    (i.pushHom _ a.property)
  map {a b} f := CostructuredArrow.homMk (ObjectProperty.homMk ⟨f.hom.val, f.hom.property.1,
      (eval_comp X _ _ _).symm.trans (congrArg (fun g ↦ X.eval g i.val.2) f.hom.property.2)⟩)
    (Subtype.ext f.hom.property.2)

theorem pushFunctor_isEquivalence (hDx : ¬ D i.x) (hDe : ¬ D i.e) :
    (i.pushFunctor hB D hD).IsEquivalence where
  faithful := ⟨fun {a b} f g h ↦ by
    have h' := congrArg (fun k ↦ k.left.hom.val) h
    exact ObjectProperty.hom_ext _ (Subtype.ext h')⟩
  full := ⟨fun {a b} g ↦ ⟨ObjectProperty.homMk ⟨g.left.hom.val, g.left.hom.property.1,
    congrArg Subtype.val (CostructuredArrow.w g)⟩, rfl⟩⟩
  essSurj := ⟨by
    rintro ⟨⟨⟨t, x⟩, hx⟩, ⟨⟨⟩⟩, ⟨f, hf'⟩⟩
    have e' : X.eval (show C.Hom t.shape (gar P i.val.1.2) from f) i.val.2 = x := hf'.2
    have hx' : D ⟨t, X.eval (show C.Hom t.shape (gar P i.val.1.2) from f) i.val.2⟩ := e' ▸ hx
    have hf : Ok t (.gen i.val.1) f := hf'.1
    have key : reachProp P i.val.1.1 (baseFam _)
        (⟨t, f⟩ : El P (GlobularTheory.Model.freeShape C (gar P i.val.1.2))) := by
      cases t with
      | globe n =>
        rcases hf with hf | hf
        · exact (reach_iff _).2 hf
        · refine (hDx ?_).elim
          have : ∀ p q : Σ m, C.Hom (Shape.globe m) (gar P i.val.1.2), p = q →
              D ⟨.globe p.1, X.eval p.2 i.val.2⟩ → D ⟨.globe q.1, X.eval q.2 i.val.2⟩ := by
            rintro p q rfl h
            exact h
          exact this _ _ hf hx'
      | gen g =>
        rcases hf with ⟨h, hf⟩ | hf
        · exact ⟨by exact_mod_cast h, (good_reach_iff _).2 hf⟩
        · refine (hDe ?_).elim
          have : ∀ p q : Σ g : GenIdx P, C.Hom (gar P g.2) (gar P i.val.1.2), p = q →
              D ⟨.gen p.1, X.eval p.2 i.val.2⟩ → D ⟨.gen q.1, X.eval q.2 i.val.2⟩ := by
            rintro p q rfl h
            exact h
          have h := this _ _ hf hx'
          exact Eq.mp (congrArg (fun v ↦ D (El.op i.val.1 v)) (eval_id X i.val.2)) h
    let u : i.push ⟨t, f⟩ ⟶ (⟨t, x⟩ : El P X) := ⟨C.id _, Ok.id _, (eval_id X _).trans e'.symm⟩
    let v : (⟨t, x⟩ : El P X) ⟶ i.push ⟨t, f⟩ := ⟨C.id _, Ok.id _, (eval_id X _).trans e'⟩
    exact ⟨⟨⟨t, f⟩, key⟩, ⟨CostructuredArrow.isoMk
      { hom := ObjectProperty.homMk u
        inv := ObjectProperty.homMk v
        hom_inv_id := ObjectProperty.hom_ext _ (Subtype.ext (C.id_comp _))
        inv_hom_id := ObjectProperty.hom_ext _ (Subtype.ext (C.id_comp _)) }
      (Subtype.ext (C.id_comp _))⟩⟩⟩

end Slice

end FreeCell

namespace FreeCell

theorem not_mem (i : FreeCell (P := P) ρ B) {n : ℕ} {x : Diag X (Shape.globe n)} (hx : B n x)
    (h : i.out = ⟨n, x⟩) : False := by
  have : ∀ p q : (Σ n, Diag X (Shape.globe n)), p = q → B q.1 q.2 → B p.1 p.2 := by
    rintro p q rfl h
    exact h
  exact i.property.2 (this _ _ h hx)

theorem x_mem (i : FreeCell (P := P) ρ B) : reachProp P ρ B i.x :=
  Reach.op i.val.1.2 i.val.2 i.property.1.1 i.property.1.2

theorem e_mem (i : FreeCell (P := P) ρ B) : reachProp P ρ B i.e := i.property.1

/-- The face `x i` of `e i`. -/
def toE (i : FreeCell (P := P) ρ B) : i.x ⟶ i.e := ⟨gop P i.val.1.2, Or.inr rfl, rfl⟩

theorem not_base (hB : IsFreeOver P B) (i : FreeCell (P := P) ρ B) :
    ∀ a : El P X, baseProp P ρ B a → (i.x ⟶ a) → False
  | ⟨.globe _, x⟩, h, ⟨_, ⟨φ, hφ⟩, hf⟩ => by
    subst hφ
    exact i.not_mem (hB.face φ h) (congrArg (Sigma.mk _) hf.symm)
  | ⟨.gen g, y⟩, h, ⟨f, hf', hf⟩ => by
    rcases hf' with hf' | hf'
    · exact i.not_mem (hB.low g y h.2 f hf') (congrArg (Sigma.mk _) hf.symm)
    · refine i.not_mem h.2 ((congrArg (fun v : Diag X (Shape.globe (gdim P i.val.1.2 + 1)) ↦
        (⟨_, v⟩ : Σ n, Diag X (Shape.globe n))) hf.symm).trans ?_)
      exact congrArg (fun p : Σ m, C.Hom (Shape.globe m) (gar P g.2) ↦
        (⟨p.1, X.eval p.2 y⟩ : Σ n, Diag X (Shape.globe n))) hf'

theorem before_of_hom (hB : IsFreeOver P B) (i j : FreeCell (P := P) ρ B) (f : i.x ⟶ j.e) :
    i = j ∨ i.Before j := by
  obtain ⟨f, hf' | hf', hf⟩ := f
  · exact Or.inr ⟨_, f, hf', congrArg (Sigma.mk _) hf.symm⟩
  · refine Or.inl (hB.out_injective ((congrArg
      (fun v : Diag X (Shape.globe (gdim P i.val.1.2 + 1)) ↦
        (⟨_, v⟩ : Σ n, Diag X (Shape.globe n))) hf.symm).trans ?_))
    exact congrArg (fun p : Σ m, C.Hom (Shape.globe m) (gar P j.val.1.2) ↦
      (⟨p.1, X.eval p.2 j.val.2⟩ : Σ n, Diag X (Shape.globe n))) hf'

theorem toE_unique (hB : IsFreeOver P B) (i : FreeCell (P := P) ρ B) (f : i.x ⟶ i.e) :
    f = i.toE := by
  obtain ⟨f, hf' | hf', hf⟩ := f
  · exact (i.not_before hB ⟨_, f, hf', congrArg (Sigma.mk _) hf.symm⟩).elim
  · exact Subtype.ext (eq_of_heq (Sigma.mk.inj_iff.1 hf').2)

theorem mem_iff : ∀ a : El P X, reachProp P ρ B a ↔
    baseProp P ρ B a ∨ ∃ i : FreeCell (P := P) ρ B, a = i.x ∨ a = i.e := by
  intro a
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨t, x⟩ := a
    cases t with
    | globe n =>
      have key : ∀ n x, Reach P ρ B n x → baseProp P ρ B (El.cell x) ∨
          ∃ i : FreeCell (P := P) ρ B, El.cell x = i.x ∨ El.cell x = i.e := by
        intro n x h
        cases h with
        | base h => exact Or.inl h
        | op g y hr hy =>
          by_cases hB : B _ (X.eval (gop P g) y)
          · exact Or.inl hB
          · exact Or.inr ⟨⟨⟨⟨_, g⟩, y⟩, ⟨hr, hy⟩, hB⟩, Or.inl rfl⟩
      exact key n x h
    | gen g =>
      by_cases hB : B _ (X.eval (gop P g.2) x)
      · exact Or.inl ⟨h, hB⟩
      · exact Or.inr ⟨⟨⟨g, x⟩, h, hB⟩, Or.inr rfl⟩
  · rintro (h | ⟨i, rfl | rfl⟩)
    · exact baseProp_le ρ B a h
    · exact i.x_mem
    · exact i.e_mem

end FreeCell

/-- The free cells form a well-founded sequence of pairs. -/
def pairedCells (hW : IsBasicLocalizer W) (hB : IsFreeOver P B)
    (hA : ∀ r : ℕ, (r : ℕ∞) < ρ → ∀ S, IsAspherical W (LowOps P r S)) :
    PairedCells W (baseProp P ρ B) (reachProp P ρ B) (FreeCell (P := P) ρ B) where
  x := FreeCell.x
  e := FreeCell.e
  r := FreeCell.Before
  wf := FreeCell.wellFounded_before hB
  mem_iff := FreeCell.mem_iff
  hxP := FreeCell.not_base hB
  heP i a h f := i.not_base hB a h (i.toE ≫ f)
  hxx i j f := i.before_of_hom hB j (f ≫ j.toE)
  hxe i j f := i.before_of_hom hB j f
  hex _ _ f := f.property.1
  hee i j f := i.before_of_hom hB j (i.toE ≫ f)
  subx i := ⟨by
    rintro ⟨_, ⟨φ, rfl⟩, _⟩ ⟨_, ⟨ψ, rfl⟩, _⟩
    exact Subtype.ext (congrArg C.base ((globe_endo φ).trans (globe_endo ψ).symm))⟩
  sube i := ⟨by
    have key : ∀ f : i.e ⟶ i.e, f.val = C.id _ := by
      rintro ⟨f, hf | hf, _⟩
      · exact (lt_irrefl _ hf.1).elim
      · exact eq_of_heq (Sigma.mk.inj_iff.1 hf).2
    exact fun f g ↦ Subtype.ext ((key f).trans (key g).symm)⟩
  φ := FreeCell.toE
  hφ := FreeCell.toE_unique hB
  aspherical := fun i D _ hx he hD ↦ by
    have := i.pushFunctor_isEquivalence hB D hD hx he
    exact (isAspherical_iff_of_isEquivalence hW (i.pushFunctor hB D hD)).1
      (hA _ i.property.1.1 _)

/-- **Attaching the free cells.** -/
theorem mem_baseProp_le (hW : IsBasicLocalizer W) (hB : IsFreeOver P B)
    (hA : ∀ r : ℕ, (r : ℕ∞) < ρ → ∀ S, IsAspherical W (LowOps P r S)) :
    W (ObjectProperty.ιOfLE (baseProp_le (P := P) ρ B)).toCatHom :=
  (pairedCells hW hB hA).mem hW _

end Literature.PursuingStacks.Coherators
