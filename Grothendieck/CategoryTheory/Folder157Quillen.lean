/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty
public import Mathlib.CategoryTheory.MorphismProperty.Limits
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.CategoryTheory.Localization.Predicate
public import Grothendieck.CategoryTheory.Folder157LocalizedEquivalence
public import Grothendieck.CategoryTheory.Folder157AdjointC
import Grothendieck.Attr

/-!
# Folder 157-2, chapter VI: a category with `W` and `Fib` (pp. 145–167)

Issue #414. Checked on the facsimile.

Pp. 145–148 work in `M_{/S}`, for a category `M` with classes `W` and `Fib`, `Fib` stable under
composition and base change, and a factorization of arrows as an arrow of `W` followed by an
arrow of `Fib`. `Fib S` is the full subcategory of the `X → S` in `Fib`, and `Cof₀` the class of
arrows with the left lifting property with respect to `Fib` (« `Cof₀` joue le rôle des
cofibrations triviales »).

Here `E` stands for `M_{/S}`: a category with a final object (`S`) and binary products
(`×_S`), with classes `W` and `Fib` of arrows of `E`; `Fibrant Fib` is `Fib S`.

* `cor_p146`: **Corollaire** of p. 146: for `X → C ⇉ C'` with `C, C'` in `Fib S`, `i ∈ Cof₀` and
  `u₁ i = u₂ i`, `u₁` and `u₂` define the same arrow of `(Fib S) W_S⁻¹`. The page also assumes
  `i ∈ W`; the argument of pp. 146–147 does not use it.
* `lemme_p145`: **Lemme** of p. 145: the lifting `v` exists, and its class in `(Fib S) W_S⁻¹`
  does not depend on the choice.

**Théorème-Scholie 2** (pp. 162–166), for `M_{/S}` with `W` satisfying 1°) (two out of three):
* I in case A) (a functor `C` on `M_{/S}` and `i_X : X → C(X)` in `W`, `C(X)` in `Fib S`):
  for every full subcategory `F` with `Fib S ⊂ F ⊂ M_{/S}`, the inclusion induces an equivalence
  `F W_S⁻¹ ≃ (M_{/S}) W_S⁻¹` (`scholie2_I_A`, from the Théorème-emballage `emballage`).
* I in case B) (`Cof₀ ∩ W`, `Fib` factorizations « à la Quillen »), for `F = Fib S`: the functor
  `γ : M_{/S} → (Fib S) W_S⁻¹` of pp. 145–148 (`gammaB`: `γ(X) = C(X)`, `γ(u)` the class of a
  lifting, well defined by `cor_p146`) induces a quasi-inverse of `(Fib S) W_S⁻¹ → (M_{/S}) W_S⁻¹`,
  through the isomorphisms `i_X` of p. 149 (`scholie2_I_B`). The intermediate `F` of case B) are
  not formalised.
* II: for a localiser `W_S⁰ ⊂ W_S` with 3°) (`W_S⁰` and `W_S` agree on `Fib S`), `i` is right
  adjoint to `ρ` and fully faithful (`scholie2_II`, `scholie2_II_pleinementFidele`), given in
  addition a common retraction `r : C²(X) → C(X)` of `i_{C(X)}` and `C(i_X)`, as the composition
  of paths gives it in case A') (p. 166; see p. 123). The construction of `C` from a path functor
  `Ch` in case A'), and case B), are not formalised.
-/

@[expose] public section

namespace Grothendieck.Folder157

open CategoryTheory Limits

variable {E : Type*} [Category E] [HasTerminal E]

/-- `Fib S`: the objects whose structure arrow is in `Fib`. -/
def Fibrant (Fib : MorphismProperty E) : ObjectProperty E := fun X => Fib (terminal.from X)

variable {Fib W : MorphismProperty E}

lemma fibrant_prod [Fib.IsStableUnderComposition] [Fib.IsStableUnderBaseChange] {X Y : E}
    [HasBinaryProduct X Y] (hX : Fibrant Fib X) (hY : Fibrant Fib Y) :
    Fibrant Fib (X ⨯ Y) := by
  have h : Fib (prod.snd : X ⨯ Y ⟶ Y) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (IsPullback.of_hasBinaryProduct' X Y) hX
  have e : terminal.from (X ⨯ Y) = prod.snd ≫ terminal.from Y := terminal.hom_ext _ _
  unfold Fibrant
  rw [e]
  exact Fib.comp_mem _ _ h hY

lemma fibrant_of_fib [Fib.IsStableUnderComposition] {X Y : E} (f : X ⟶ Y) (hf : Fib f)
    (hY : Fibrant Fib Y) : Fibrant Fib X := by
  have e : terminal.from X = f ≫ terminal.from Y := terminal.hom_ext _ _
  unfold Fibrant
  rw [e]
  exact Fib.comp_mem _ _ hf hY

variable {D : Type*} [Category D] (L : (Fibrant Fib).FullSubcategory ⥤ D)
  [L.IsLocalization (W.inverseImage (Fibrant Fib).ι)]

/-- **Corollaire** of p. 146. -/
@[montpellier "157-2, 146"]
theorem cor_p146 [Fib.IsStableUnderComposition] [Fib.IsStableUnderBaseChange]
    [HasBinaryProducts E]
    (hfact : ∀ {X Y : E} (f : X ⟶ Y), ∃ (Z : E) (j : X ⟶ Z) (q : Z ⟶ Y), j ≫ q = f ∧ W j ∧ Fib q)
    {X : E} {C C' : (Fibrant Fib).FullSubcategory} (i : X ⟶ C.obj) (hi : Fib.llp i)
    (u₁ u₂ : C ⟶ C') (h : i ≫ u₁.hom = i ≫ u₂.hom) : L.map u₁ = L.map u₂ := by
  obtain ⟨Z, j, δ, hjδ, hj, hδ⟩ := hfact (diag C'.obj)
  have hZ : Fibrant Fib Z := fibrant_of_fib δ hδ (fibrant_prod C'.property C'.property)
  let Z' : (Fibrant Fib).FullSubcategory := ⟨Z, hZ⟩
  have sq : CommSq ((i ≫ u₁.hom) ≫ j) i δ (prod.lift u₁.hom u₂.hom) := ⟨by
    rw [Category.assoc, hjδ]
    ext
    · simp
    · simp [h]⟩
  have := hi δ hδ
  let ub := sq.lift
  have hub : ub ≫ δ = prod.lift u₁.hom u₂.hom := sq.fac_right
  let jj : C' ⟶ Z' := ObjectProperty.homMk j
  let p₁ : Z' ⟶ C' := ObjectProperty.homMk (δ ≫ prod.fst)
  let p₂ : Z' ⟶ C' := ObjectProperty.homMk (δ ≫ prod.snd)
  have : IsIso (L.map jj) := Localization.inverts L (W.inverseImage (Fibrant Fib).ι) jj hj
  have hp : L.map p₁ = L.map p₂ := by
    rw [← cancel_epi (L.map jj), ← L.map_comp, ← L.map_comp]
    congr 1
    ext
    change j ≫ δ ≫ prod.fst = j ≫ δ ≫ prod.snd
    rw [← Category.assoc, ← Category.assoc, hjδ]
    simp
  have e₁ : u₁ = (ObjectProperty.homMk ub : C ⟶ Z') ≫ p₁ := by
    ext
    change u₁.hom = ub ≫ δ ≫ prod.fst
    rw [← Category.assoc, hub, prod.lift_fst]
  have e₂ : u₂ = (ObjectProperty.homMk ub : C ⟶ Z') ≫ p₂ := by
    ext
    change u₂.hom = ub ≫ δ ≫ prod.snd
    rw [← Category.assoc, hub, prod.lift_snd]
  rw [e₁, e₂, L.map_comp, L.map_comp, hp]

/-- **Lemme** of p. 145: for `u : X → X'` over `S`, `i : X → C` in `Cof₀` and `i' : X' → C'` with
`C'` in `Fib S`, there is `v : C → C'` with `i v = u i'`; for `C` in `Fib S`, the class of `v` in
`(Fib S) W_S⁻¹` does not depend on the choice. -/
@[montpellier "157-2, 145"]
theorem lemme_p145 [Fib.IsStableUnderComposition] [Fib.IsStableUnderBaseChange]
    [HasBinaryProducts E]
    (hfact : ∀ {X Y : E} (f : X ⟶ Y), ∃ (Z : E) (j : X ⟶ Z) (q : Z ⟶ Y), j ≫ q = f ∧ W j ∧ Fib q)
    {X X' : E} {C C' : (Fibrant Fib).FullSubcategory} (u : X ⟶ X') (i : X ⟶ C.obj)
    (hi : Fib.llp i) (i' : X' ⟶ C'.obj) :
    (∃ v : C.obj ⟶ C'.obj, i ≫ v = u ≫ i') ∧
      ∀ v₁ v₂ : C ⟶ C', i ≫ v₁.hom = u ≫ i' → i ≫ v₂.hom = u ≫ i' → L.map v₁ = L.map v₂ := by
  refine ⟨?_, fun v₁ v₂ h₁ h₂ => cor_p146 L hfact i hi v₁ v₂ (h₁.trans h₂.symm)⟩
  have sq : CommSq (u ≫ i') i (terminal.from C'.obj) (terminal.from C.obj) :=
    ⟨terminal.hom_ext _ _⟩
  have := hi _ C'.property
  exact ⟨sq.lift, sq.fac_left⟩

/-! ### Théorème-Scholie 2, I, case B) (pp. 163–164, with pp. 145–149) -/

section CasB

variable [Fib.IsStableUnderComposition] [Fib.IsStableUnderBaseChange] [HasBinaryProducts E]
  (hB : ∀ {X Y : E} (f : X ⟶ Y),
    ∃ (Z : E) (j : X ⟶ Z) (q : Z ⟶ Y), j ≫ q = f ∧ Fib.llp j ∧ W j ∧ Fib q)

/-- `C(X)`: the middle object of the chosen factorization `X → C(X) → S` of B). -/
noncomputable def objB (X : E) : E := (hB (terminal.from X)).choose

/-- `i_X : X → C(X)`, in `Cof₀ ∩ W`. -/
noncomputable def iB (X : E) : X ⟶ objB hB X := (hB (terminal.from X)).choose_spec.choose

omit [Fib.IsStableUnderComposition] [Fib.IsStableUnderBaseChange] [HasBinaryProducts E] in
lemma iB_llp (X : E) : Fib.llp (iB hB X) :=
  (hB (terminal.from X)).choose_spec.choose_spec.choose_spec.2.1

omit [Fib.IsStableUnderComposition] [Fib.IsStableUnderBaseChange] [HasBinaryProducts E] in
lemma iB_mem (X : E) : W (iB hB X) :=
  (hB (terminal.from X)).choose_spec.choose_spec.choose_spec.2.2.1

omit [Fib.IsStableUnderComposition] [Fib.IsStableUnderBaseChange] [HasBinaryProducts E] in
lemma fibrant_objB (X : E) : Fibrant Fib (objB hB X) := by
  have h := (hB (terminal.from X)).choose_spec.choose_spec.choose_spec.2.2.2
  have e : terminal.from (objB hB X) = (hB (terminal.from X)).choose_spec.choose_spec.choose :=
    terminal.hom_ext _ _
  unfold Fibrant
  rw [e]
  exact h

/-- `C(X)` as an object of `Fib S`. -/
noncomputable abbrev objBF (X : E) : (Fibrant Fib).FullSubcategory := ⟨objB hB X, fibrant_objB hB X⟩

omit [Fib.IsStableUnderComposition] [Fib.IsStableUnderBaseChange] [HasBinaryProducts E] in
lemma exists_relevement {X Y : E} (u : X ⟶ Y) :
    ∃ v : objB hB X ⟶ objB hB Y, iB hB X ≫ v = u ≫ iB hB Y := by
  have sq : CommSq (u ≫ iB hB Y) (iB hB X) (terminal.from (objB hB Y))
      (terminal.from (objB hB X)) := ⟨terminal.hom_ext _ _⟩
  have := iB_llp hB X _ (fibrant_objB hB Y)
  exact ⟨sq.lift, sq.fac_left⟩

/-- A chosen `ū : C(X) → C(Y)` with `ū i_X = i_Y u` (p. 145). -/
noncomputable def relevement {X Y : E} (u : X ⟶ Y) : objB hB X ⟶ objB hB Y :=
  (exists_relevement hB u).choose

omit [Fib.IsStableUnderComposition] [Fib.IsStableUnderBaseChange] [HasBinaryProducts E] in
@[reassoc]
lemma relevement_spec {X Y : E} (u : X ⟶ Y) : iB hB X ≫ relevement hB u = u ≫ iB hB Y :=
  (exists_relevement hB u).choose_spec

include hB in
omit [HasTerminal E] [Fib.IsStableUnderComposition] [Fib.IsStableUnderBaseChange]
  [HasBinaryProducts E] in
lemma hfactB {X Y : E} (f : X ⟶ Y) : ∃ (Z : E) (j : X ⟶ Z) (q : Z ⟶ Y), j ≫ q = f ∧ W j ∧ Fib q :=
  let ⟨Z, j, q, h₁, _, h₃, h₄⟩ := hB f
  ⟨Z, j, q, h₁, h₃, h₄⟩

/-- The functor `γ : M_{/S} → (Fib S) W_S⁻¹` of p. 148: `γ(X) = C(X)`, `γ(u)` the class of `ū`,
independent of the choice by the Corollaire of p. 146. -/
noncomputable def gammaB : E ⥤ D where
  obj X := L.obj (objBF hB X)
  map u := L.map (ObjectProperty.homMk (relevement hB u))
  map_id X := by
    rw [← L.map_id]
    refine cor_p146 L (fun f => hfactB hB f) (iB hB X) (iB_llp hB X) _ _ ?_
    change iB hB X ≫ relevement hB (𝟙 X) = iB hB X ≫ 𝟙 _
    rw [relevement_spec, Category.id_comp, Category.comp_id]
  map_comp {X Y Z} u u' := by
    rw [← L.map_comp]
    refine cor_p146 L (fun f => hfactB hB f) (iB hB X) (iB_llp hB X) _ _ ?_
    change iB hB X ≫ relevement hB (u ≫ u') = iB hB X ≫ relevement hB u ≫ relevement hB u'
    rw [relevement_spec, relevement_spec_assoc, relevement_spec, Category.assoc]

variable [W.HasTwoOutOfThreeProperty]

omit [Fib.IsStableUnderComposition] [Fib.IsStableUnderBaseChange] [HasBinaryProducts E] in
lemma relevement_mem {X Y : E} (u : X ⟶ Y) (hu : W u) :
    W (relevement hB u) := by
  have h : W (iB hB X ≫ relevement hB u) := by
    rw [relevement_spec]
    exact W.comp_mem _ _ hu (iB_mem hB Y)
  exact W.of_precomp _ _ (iB_mem hB X) h

lemma gammaB_inverts : W.IsInvertedBy (gammaB L hB) := fun _ _ u hu =>
  Localization.inverts L (W.inverseImage (Fibrant Fib).ι) _ (relevement_mem hB u hu)

variable {D' : Type*} [Category D'] (L' : E ⥤ D') [L'.IsLocalization W]

/-- `γ̄ : (M_{/S}) W_S⁻¹ → (Fib S) W_S⁻¹`, induced by `γ`. -/
noncomputable def gammaBar : D' ⥤ D := Localization.lift (gammaB L hB) (gammaB_inverts L hB) L'

noncomputable instance : Localization.Lifting L' W (gammaB L hB) (gammaBar L hB L') :=
  Localization.liftingLift _ _ _

/-- `δ : (Fib S) W_S⁻¹ → (M_{/S}) W_S⁻¹`, induced by the inclusion. -/
noncomputable def deltaB : D ⥤ D' :=
  Localization.lift ((Fibrant Fib).ι ⋙ L')
    (show (W.inverseImage (Fibrant Fib).ι).IsInvertedBy _ from
      fun _ _ _ hf => Localization.inverts L' W _ hf) L

noncomputable instance : Localization.Lifting L (W.inverseImage (Fibrant Fib).ι)
    ((Fibrant Fib).ι ⋙ L') (deltaB (W := W) L L') :=
  Localization.liftingLift _ _ _

/-- `γ ⋙ δ ≅ L'`, by `L'(i_X)` (p. 149, « du côté de `M_{/S}` »). -/
noncomputable def isoMS : gammaB L hB ⋙ deltaB (W := W) L L' ≅ L' :=
  NatIso.ofComponents (fun X =>
    (Localization.Lifting.iso L (W.inverseImage (Fibrant Fib).ι) ((Fibrant Fib).ι ⋙ L')
      (deltaB (W := W) L L')).app (objBF hB X) ≪≫
      (Localization.isoOfHom L' W (iB hB X) (iB_mem hB X)).symm) (fun {X Y} u => by
    let e := Localization.Lifting.iso L (W.inverseImage (Fibrant Fib).ι)
      ((Fibrant Fib).ι ⋙ L') (deltaB (W := W) L L')
    let h : objBF hB X ⟶ objBF hB Y := ObjectProperty.homMk (relevement hB u)
    have nat : (deltaB (W := W) L L').map (L.map h) ≫ e.hom.app (objBF hB Y) =
        e.hom.app (objBF hB X) ≫ L'.map (relevement hB u) := e.hom.naturality h
    change (deltaB (W := W) L L').map (L.map h) ≫ e.hom.app (objBF hB Y) ≫
        (Localization.isoOfHom L' W (iB hB Y) (iB_mem hB Y)).inv =
      (e.hom.app (objBF hB X) ≫ (Localization.isoOfHom L' W (iB hB X) (iB_mem hB X)).inv) ≫
        L'.map u
    rw [reassoc_of% nat, Category.assoc]
    congr 1
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, Localization.isoOfHom_hom,
      Localization.isoOfHom_hom, ← L'.map_comp, ← L'.map_comp, relevement_spec])

omit [Fib.IsStableUnderComposition] [Fib.IsStableUnderBaseChange] [HasBinaryProducts E]
  [W.HasTwoOutOfThreeProperty] in
lemma iB_mem' (X : (Fibrant Fib).FullSubcategory) :
    W.inverseImage (Fibrant Fib).ι (ObjectProperty.homMk (iB hB X.obj) : X ⟶ objBF hB X.obj) :=
  iB_mem hB X.obj

/-- `δ ⋙ γ̄`, restricted to `Fib S`, is isomorphic to `L`, by `L(i_X)` (p. 149, « du côté de
`F` »). -/
noncomputable def isoFib : (Fibrant Fib).ι ⋙ gammaB L hB ≅ L :=
  NatIso.ofComponents (fun X =>
    (Localization.isoOfHom L (W.inverseImage (Fibrant Fib).ι)
      (ObjectProperty.homMk (iB hB X.obj) : X ⟶ objBF hB X.obj) (iB_mem' hB X)).symm)
    (fun {X Y} u => by
      change L.map (ObjectProperty.homMk (relevement hB u.hom) :
          objBF hB X.obj ⟶ objBF hB Y.obj) ≫
          (Localization.isoOfHom L (W.inverseImage (Fibrant Fib).ι)
            (ObjectProperty.homMk (iB hB Y.obj) : Y ⟶ objBF hB Y.obj) (iB_mem' hB Y)).inv =
        (Localization.isoOfHom L (W.inverseImage (Fibrant Fib).ι)
          (ObjectProperty.homMk (iB hB X.obj) : X ⟶ objBF hB X.obj) (iB_mem' hB X)).inv ≫
          L.map u
      rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, Localization.isoOfHom_hom,
        Localization.isoOfHom_hom, ← L.map_comp, ← L.map_comp]
      congr 1
      ext
      exact relevement_spec hB u.hom)

/-- **Théorème-Scholie 2**, I, case B) (pp. 163–164): `δ : (Fib S) W_S⁻¹ → (M_{/S}) W_S⁻¹`,
induced by the inclusion, is an equivalence, with quasi-inverse `γ̄` induced by the functor `γ`
of pp. 145–148. -/
@[montpellier "157-2, 163"]
theorem scholie2_I_B :
    Nonempty (deltaB (W := W) L L' ⋙ gammaBar L hB L' ≅ 𝟭 D) ∧
      Nonempty (gammaBar L hB L' ⋙ deltaB (W := W) L L' ≅ 𝟭 D') := by
  refine ⟨⟨?_⟩, ⟨?_⟩⟩
  · have e : L ⋙ deltaB (W := W) L L' ⋙ gammaBar L hB L' ≅ L :=
      (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight (Localization.Lifting.iso L (W.inverseImage (Fibrant Fib).ι)
          ((Fibrant Fib).ι ⋙ L') (deltaB (W := W) L L')) _ ≪≫ Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft (Fibrant Fib).ι
          (Localization.Lifting.iso L' W (gammaB L hB) (gammaBar L hB L')) ≪≫ isoFib L hB
    exact Localization.liftNatIso L (W.inverseImage (Fibrant Fib).ι) _ L _ _ e
  · have e : gammaB L hB ⋙ deltaB (W := W) L L' ≅ L' := isoMS L hB L'
    exact Localization.liftNatIso L' W _ L' _ _ e

end CasB

/-! ### Théorème-Scholie 2 (pp. 162–166) -/

section Scholie2

variable [W.HasTwoOutOfThreeProperty] {C : E ⥤ E} (i : 𝟭 E ⟶ C) (hi : ∀ X, W (i.app X))

omit [HasTerminal E] in
include hi in
/-- `C` sends `W` into `W` (two out of three, `i` being in `W`). -/
lemma map_mem_of_two_out_of_three ⦃X Y : E⦄ (f : X ⟶ Y) (hf : W f) : W (C.map f) := by
  have h : W (i.app X ≫ C.map f) := by
    rw [← i.naturality f]
    exact W.comp_mem _ _ hf (hi Y)
  exact W.of_precomp _ _ (hi X) h

/-- **Théorème-Scholie 2**, I, case A) (p. 163): for `Fib S ⊂ F ⊂ M_{/S}`, the inclusion
`F → M_{/S}` induces an equivalence of the localized categories, with quasi-inverse induced by
`C`. -/
@[montpellier "157-2, 163"]
theorem scholie2_I_A {D' : Type*} [Category D'] (F : ObjectProperty E)
    (hC : ∀ X, Fibrant Fib (C.obj X)) (hF : ∀ X, Fibrant Fib X → F X) (L' : E ⥤ D)
    [L'.IsLocalization W] (LF : F.FullSubcategory ⥤ D') [LF.IsLocalization (W.inverseImage F.ι)] :
    Nonempty ((locIncl W F).localizedFunctor LF L' ⋙
        (locLift F C (fun X => hF _ (hC X)) (map_mem_of_two_out_of_three i hi)).localizedFunctor
          L' LF ≅ 𝟭 D') ∧
      Nonempty ((locLift F C (fun X => hF _ (hC X))
          (map_mem_of_two_out_of_three i hi)).localizedFunctor L' LF ⋙
            (locIncl W F).localizedFunctor LF L' ≅ 𝟭 D) :=
  emballage F C _ _ (Or.inr ⟨i, hi⟩) L' LF

variable {W₀ : MorphismProperty E} (hW₀ : W₀ ≤ W)
  (h3 : ∀ ⦃X Y : E⦄ (f : X ⟶ Y), Fibrant Fib X → Fibrant Fib Y → W f → W₀ f)
  (hC : ∀ X, Fibrant Fib (C.obj X))

include hi h3 hC in
/-- `C` sends `W_S` into `W_S⁰` (by 3°)). -/
lemma map_mem_W₀ ⦃X Y : E⦄ (f : X ⟶ Y) (hf : W f) : W₀ (C.map f) :=
  h3 _ (hC X) (hC Y) (map_mem_of_two_out_of_three i hi f hf)

variable {D₀ : Type*} [Category D₀] (L₀ : E ⥤ D₀) [L₀.IsLocalization W₀] (L' : E ⥤ D)
  [L'.IsLocalization W]

/-- **Théorème-Scholie 2**, II (p. 165): `i` is right adjoint to `ρ`, i.e.
`Hom_{W_S⁰}(X, C(Y)) ≃ Hom_{W_S}(X, Y)`; here with the retraction `r` of case A') (p. 166). -/
@[montpellier "157-2, 165"]
noncomputable def scholie2_II (r : ∀ X, C.obj (C.obj X) ⟶ C.obj X)
    (hr₁ : ∀ X, i.app (C.obj X) ≫ r X = 𝟙 _) (hr₂ : ∀ X, C.map (i.app X) ≫ r X = 𝟙 _) :
    rhoLoc hW₀ L₀ L' ⊣ cBar L₀ L' (map_mem_W₀ i hi h3 hC) :=
  adjonction_p121 hW₀ L₀ L' _ i hi r hr₁ hr₂

include hW₀ in
/-- **Théorème-Scholie 2**, II (p. 165): « le foncteur `i` est pleinement fidèle ». -/
@[montpellier "157-2, 165"]
theorem scholie2_II_pleinementFidele (r : ∀ X, C.obj (C.obj X) ⟶ C.obj X)
    (hr₁ : ∀ X, i.app (C.obj X) ≫ r X = 𝟙 _) (hr₂ : ∀ X, C.map (i.app X) ≫ r X = 𝟙 _) :
    Nonempty (cBar L₀ L' (map_mem_W₀ i hi h3 hC)).FullyFaithful :=
  cBar_pleinementFidele hW₀ L₀ L' _ i hi r hr₁ hr₂

include hi h3 hC in
/-- **Corollaire** of p. 167: for `X` in `M_{/S}` and `Y` in `Fib S`, `ρ` induces a bijection
`Hom_{W_S⁰}(X, Y) ≃ Hom_{W_S}(X, Y)`. -/
@[montpellier "157-2, 167"]
theorem cor_p167 (r : ∀ X, C.obj (C.obj X) ⟶ C.obj X)
    (hr₁ : ∀ X, i.app (C.obj X) ≫ r X = 𝟙 _) (hr₂ : ∀ X, C.map (i.app X) ≫ r X = 𝟙 _)
    (X : E) {Y : E} (hY : Fibrant Fib Y) :
    Function.Bijective ((rhoLoc hW₀ L₀ L').map : (L₀.obj X ⟶ L₀.obj Y) → _) := by
  let adj := scholie2_II i hi hW₀ h3 hC L₀ L' r hr₁ hr₂
  have hu : adj.unit.app (L₀.obj Y) = (uniteP hW₀ L₀ L' _ i).app (L₀.obj Y) := rfl
  have : IsIso (L₀.map (i.app Y)) := Localization.inverts L₀ W₀ _ (h3 _ hY (hC Y) (hi Y))
  have : IsIso (adj.unit.app (L₀.obj Y)) := by
    rw [hu, uniteP_app]
    infer_instance
  have key : ∀ g : L₀.obj X ⟶ L₀.obj Y, (rhoLoc hW₀ L₀ L').map g =
      (adj.homEquiv _ _).symm (g ≫ adj.unit.app (L₀.obj Y)) := fun g => by
    rw [Equiv.eq_symm_apply, Adjunction.homEquiv_unit, Adjunction.unit_naturality]
  refine ⟨fun g₁ g₂ h => ?_, fun g => ?_⟩
  · rw [key, key] at h
    exact (cancel_mono _).1 ((adj.homEquiv _ _).symm.injective h)
  · refine ⟨adj.homEquiv _ _ g ≫ inv (adj.unit.app (L₀.obj Y)), ?_⟩
    rw [key, Category.assoc, IsIso.inv_hom_id, Category.comp_id, Equiv.symm_apply_apply]

end Scholie2

/-! ### Lemme of p. 149 -/

section Lemme149

variable {M : Type*} [Category M] {W Fib : MorphismProperty M}

/-- The cube of p. 150: `f : X → Y` over `S`, its base change `f' : X' → Y'` over `S'` along
`g : S' → S` (both faces `X' → X`, `Y' → Y` cartesian). -/
structure CubeChgt {X Y S S' : M} (p : X ⟶ S) (q : Y ⟶ S) (f : X ⟶ Y) (g : S' ⟶ S) where
  /-- `X_{S'}`. -/
  X' : M
  /-- `Y_{S'}`. -/
  Y' : M
  /-- `X_{S'} → X`. -/
  qX : X' ⟶ X
  /-- `X_{S'} → S'`. -/
  pX : X' ⟶ S'
  /-- `Y_{S'} → Y`. -/
  qY : Y' ⟶ Y
  /-- `Y_{S'} → S'`. -/
  pY : Y' ⟶ S'
  /-- `f_{S'}`. -/
  f' : X' ⟶ Y'
  isPullbackX : IsPullback qX pX p g
  isPullbackY : IsPullback qY pY q g
  wX : f' ≫ qY = qX ≫ f
  wS : f' ≫ pY = pX

variable {X Y S S' : M} {p : X ⟶ S} {q : Y ⟶ S} {f : X ⟶ Y} {g : S' ⟶ S}

/-- The case `g ∈ Fib` of the proof of p. 150. -/
lemma CubeChgt.mem_of_fib [Fib.IsStableUnderBaseChange]
    (hR : ∀ ⦃P X Y Z : M⦄ ⦃fst : P ⟶ X⦄ ⦃snd : P ⟶ Y⦄ ⦃f : X ⟶ Z⦄ ⦃g : Y ⟶ Z⦄,
      IsPullback fst snd f g → Fib f → W g → W fst)
    (hf : f ≫ q = p) (hW : W f) (c : CubeChgt p q f g) (hg : Fib g) : W c.f' := by
  have sq : IsPullback c.f' c.qX c.qY f := by
    refine IsPullback.of_right (h₁₂ := c.pY) (h₂₂ := q) (v₁₃ := g) ?_ c.wX c.isPullbackY.flip
    rw [c.wS, hf]
    exact c.isPullbackX.flip
  have hqY : Fib c.qY := MorphismProperty.IsStableUnderBaseChange.of_isPullback
    c.isPullbackY.flip hg
  exact hR sq hqY hW

/-- The case `g ∈ W` of the proof of p. 151. -/
lemma CubeChgt.mem_of_W [W.IsStableUnderComposition] [W.HasOfPostcompProperty W]
    (hR : ∀ ⦃P X Y Z : M⦄ ⦃fst : P ⟶ X⦄ ⦃snd : P ⟶ Y⦄ ⦃f : X ⟶ Z⦄ ⦃g : Y ⟶ Z⦄,
      IsPullback fst snd f g → Fib f → W g → W fst)
    (hp : Fib p) (hq : Fib q) (hW : W f) (c : CubeChgt p q f g) (hg : W g) : W c.f' := by
  have hqX : W c.qX := hR c.isPullbackX hp hg
  have hqY : W c.qY := hR c.isPullbackY hq hg
  have h : W (c.f' ≫ c.qY) := by
    rw [c.wX]
    exact W.comp_mem _ _ hqX hW
  exact W.of_postcomp _ _ hqY h

/-- **Lemme** of p. 149: if `W` is stable under base change by arrows of `Fib` (« si `f` est dans
`Fib` et `p` dans `W`, alors `q ∈ W` »), then for `p, q ∈ Fib` and `f : X → Y` over `S` in `W`,
every base change `f_{S'} : X_{S'} → Y_{S'}` is in `W`. -/
@[montpellier "157-2, 149"]
theorem lemme_p149 [HasPullbacks M] [W.IsStableUnderComposition] [W.HasOfPostcompProperty W]
    [Fib.IsStableUnderBaseChange]
    (hfact : ∀ {X Y : M} (f : X ⟶ Y), ∃ (Z : M) (j : X ⟶ Z) (q : Z ⟶ Y), j ≫ q = f ∧ W j ∧ Fib q)
    (hR : ∀ ⦃P X Y Z : M⦄ ⦃fst : P ⟶ X⦄ ⦃snd : P ⟶ Y⦄ ⦃f : X ⟶ Z⦄ ⦃g : Y ⟶ Z⦄,
      IsPullback fst snd f g → Fib f → W g → W fst)
    (hp : Fib p) (hq : Fib q) (hf : f ≫ q = p) (hW : W f) (c : CubeChgt p q f g) : W c.f' := by
  obtain ⟨Sb, j, gb, hjg, hj, hgb⟩ := hfact g
  have tX := IsPullback.of_hasPullback p gb
  have tY := IsPullback.of_hasPullback q gb
  let fb : pullback p gb ⟶ pullback q gb :=
    pullback.lift (pullback.fst p gb ≫ f) (pullback.snd p gb)
      (by rw [Category.assoc, hf, pullback.condition])
  let cb : CubeChgt p q f gb :=
    { X' := pullback p gb, Y' := pullback q gb, qX := pullback.fst p gb, pX := pullback.snd p gb
      qY := pullback.fst q gb, pY := pullback.snd q gb, f' := fb, isPullbackX := tX
      isPullbackY := tY, wX := pullback.lift_fst _ _ _, wS := pullback.lift_snd _ _ _ }
  have hfb : W fb := cb.mem_of_fib hR hf hW hgb
  have sX : IsPullback c.qX c.pX p (j ≫ gb) := by
    rw [hjg]
    exact c.isPullbackX
  have sY : IsPullback c.qY c.pY q (j ≫ gb) := by
    rw [hjg]
    exact c.isPullbackY
  let c' : CubeChgt (pullback.snd p gb) (pullback.snd q gb) fb j :=
    { X' := c.X', Y' := c.Y', qX := _, pX := c.pX, qY := _, pY := c.pY, f' := c.f'
      isPullbackX := IsPullback.of_right' sX tX
      isPullbackY := IsPullback.of_right' sY tY
      wX := by
        apply pullback.hom_ext
        · simp only [Category.assoc, IsPullback.lift_fst, fb, pullback.lift_fst]
          rw [← Category.assoc, IsPullback.lift_fst, c.wX]
        · simp only [Category.assoc, IsPullback.lift_snd, fb, pullback.lift_snd]
          rw [← Category.assoc, c.wS]
      wS := c.wS }
  have hpb : Fib (pullback.snd p gb) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback tX hp
  have hqb : Fib (pullback.snd q gb) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback tY hq
  exact c'.mem_of_W hR hpb hqb hfb hj

end Lemme149

end Grothendieck.Folder157
