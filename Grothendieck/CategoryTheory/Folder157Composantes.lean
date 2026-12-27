/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.CategoryTheory.Folder157Localisateur
public import Mathlib.CategoryTheory.FiberedCategory.Fiber
import Grothendieck.Attr

/-!
# Folder 157-2, chapter VI: the Lemme of p. 78 by components, fibres, Hot-fibrations

Issue #414. The **Lemme** of p. 78 (checked on the facsimile; marked, admitted on the page,
margin « ne sert à rien ! »): for `f : X → Y` in `Cat`, `f ∈ W` iff `π₀(f)` is bijective and,
for every connected component `X_i` of `X`, with `Y_i` the corresponding component of `Y`, the
induced `f_i : X_i → Y_i` is in `W`.

Here `W` is a fundamental localiser (`Folder114.LocalisateurFondamental`, LA–LC). The
components are Mathlib's `ConnectedComponents.Component` (full subcategories), and `f_i` is
`fComp f i`.

* `lemme_p78_rec`: if `π₀(f)` is bijective and all `f_i` are in `W`, then `f ∈ W`. The proof is
  LC over the discrete base `π₀(Y)`: the fibre `X_{/c}` over a component `c` of `Y` is
  isomorphic to the component `X_i` with `π₀(f)(i) = c`, and `Y_{/c}` to `Y_c`.
* The direction `f ∈ W ⇒ π₀(f)` bijective is L a), `Folder157.lemme_p78_pi0`.
* The direction `f ∈ W ⇒ f_i ∈ W` is not formalised (`f_i` is a retract of `f` in the category
  of arrows, and LA is not known here to give closure under such retracts).

**Fibres** (Cor. 2, pp. 75–76). `fibreVersTranche p s : X_s → X_{/s}` (Mathlib's strict fibre
`Functor.Fiber`), `fibreMap f pY s : X_s → Y_s`, and `FibresDans W p` (all `X_s → X_{/s}` in
`W`), the property the page invokes (« car `X, Y` propres sur `S` »). With it, Cor. 2 holds as
stated, fibre by fibre (`cor2_p76_fibres`). The definition of « propre » (157-1, HOT-propre) is
not formalised.

**Hot-fibrations.** 157-2 does not define them; 157-1, p. 100 (checked on the facsimile) calls
`f : X → Y` a HOT-fibration if for all `Y'' → Y' → Y` with `Y'', Y'` aspheric, `X'' → X'` is a
Hot-equivalence, adding that `Y''` a point and `Y'` with a final object suffice.
`FibrationTranches W p` keeps the test diagrams `{a} → Y_{/y} → Y`, for which `X' = X_{/y}` and
`X'' = X_{y'}`. It gives `FibresDans` (`FibrationTranches.fibresDans`), the **Lemme** of p. 82
and Cor. 3 (`lemme_p82_fibration`: `Ψ(Y) ∈ Cofibsc_0 S`), and Cor. 2 for `X, Y` in `Fib hot S`
(`cor2_p76_fibration`).
-/

@[expose] public section

namespace Grothendieck.Folder157

open CategoryTheory Function Grothendieck.Folder114

universe u

variable {X Y : Type u} [Category.{u} X] [Category.{u} Y] (f : X ⥤ Y)

/-- `f_i : X_i → Y_i`, the functor induced on a connected component (p. 78). -/
def fComp (i : ConnectedComponents X) :
    i.Component ⥤ (f.mapConnectedComponents i).Component :=
  ObjectProperty.lift _ (i.ι ⋙ f) fun x =>
    (f.mapConnectedComponents_mk x.obj).symm.trans (congrArg _ x.property)

/-- The functor `Y → π₀(Y)` to the discrete category of components. -/
abbrev versPi0 : Y ⥤ Discrete (ConnectedComponents Y) :=
  ConnectedComponents.functorToDiscrete _ id

variable {f}

lemma mem_of_fibre {c : ConnectedComponents Y}
    (a : CostructuredArrow (f ⋙ versPi0) (Discrete.mk c)) :
    Quotient.mk'' (f.obj a.left) = c :=
  Discrete.eq_of_hom a.hom

/-- `X_{/c} → X_i`. -/
def fibreVersComp (hf : Injective f.mapConnectedComponents) {i : ConnectedComponents X} :
    CostructuredArrow (f ⋙ versPi0) (Discrete.mk (f.mapConnectedComponents i)) ⥤ i.Component where
  obj a := ⟨a.left, hf ((f.mapConnectedComponents_mk a.left).trans (mem_of_fibre a))⟩
  map g := ObjectProperty.homMk g.left

/-- `X_i → X_{/c}`. -/
def compVersFibre {i : ConnectedComponents X} :
    i.Component ⥤ CostructuredArrow (f ⋙ versPi0) (Discrete.mk (f.mapConnectedComponents i)) where
  obj x := CostructuredArrow.mk (Y := x.obj)
    (⟨(f.mapConnectedComponents_mk x.obj).symm.trans (congrArg _ x.property)⟩ :
      (f ⋙ versPi0).obj x.obj ⟶ _)
  map g := CostructuredArrow.homMk g.hom (Subsingleton.elim _ _)

/-- `Y_{/c} → Y_c`. -/
def fibreVersCompY (c : ConnectedComponents Y) :
    CostructuredArrow (versPi0 (Y := Y)) (Discrete.mk c) ⥤ c.Component where
  obj a := ⟨a.left, Discrete.eq_of_hom a.hom⟩
  map g := ObjectProperty.homMk g.left

/-- `Y_c → Y_{/c}`. -/
def compVersFibreY (c : ConnectedComponents Y) :
    c.Component ⥤ CostructuredArrow (versPi0 (Y := Y)) (Discrete.mk c) where
  obj y := CostructuredArrow.mk (Y := y.obj) (⟨y.property⟩ : versPi0.obj y.obj ⟶ _)
  map g := CostructuredArrow.homMk g.hom (Subsingleton.elim _ _)

/-- **Lemme** of p. 78, « si »: if `π₀(f)` is bijective and every `f_i` is in `W`, then `f` is
in `W`. -/
@[montpellier "157-2, 78"]
theorem lemme_p78_rec {W : ClasseDeFoncteurs.{u}} (hW : LocalisateurFondamental W)
    (hf : Bijective f.mapConnectedComponents) (hi : ∀ i, W (fComp f i)) : W f := by
  refine hW.theoremeA f versPi0 fun ⟨c⟩ => ?_
  obtain ⟨i, rfl⟩ := hf.2 c
  have hX : W (fibreVersComp hf.1 (i := i)) :=
    hW.retract compVersFibre (fibreVersComp hf.1) rfl (hW.id_mem _)
  have hY : W (fibreVersCompY (f.mapConnectedComponents i)) :=
    hW.retract (compVersFibreY _) (fibreVersCompY _) rfl (hW.id_mem _)
  have hsq : CostructuredArrow.pre f versPi0 ⟨f.mapConnectedComponents i⟩ ⋙
      fibreVersCompY (f.mapConnectedComponents i) = fibreVersComp hf.1 ⋙ fComp f i := rfl
  have h2 : W (fibreVersComp hf.1 ⋙ fComp f i) := hW.comp_mem _ _ hX (hi i)
  rw [← hsq] at h2
  exact hW.of_comp_right _ _ hY h2

/-! ### Corollaire 2 of pp. 75–76, with the fibres -/

open Functor Fiber in
/-- The inclusion `X_s → X_{/s}` of the strict fibre into the category over `s` (p. 76). -/
def fibreVersTranche {X S : Type u} [Category.{u} X] [Category.{u} S] (p : X ⥤ S) (s : S) :
    p.Fiber s ⥤ CostructuredArrow p s where
  obj a := CostructuredArrow.mk (eqToHom a.property : p.obj a.val ⟶ s)
  map {a b} φ := CostructuredArrow.homMk φ.val (by
    have := φ.property
    rw [IsHomLift.fac' p (𝟙 s) φ.val]
    simp)

/-- The property that the argument of Cor. 2 uses of `X` over `S` (« les flèches verticales sont
dans `W`, car `X, Y` propres sur `S` »): all `X_s → X_{/s}` are in `W`. -/
def FibresDans (W : ClasseDeFoncteurs.{u}) {X S : Type u} [Category.{u} X] [Category.{u} S]
    (p : X ⥤ S) : Prop :=
  ∀ s, W (fibreVersTranche p s)

open Functor Fiber in
/-- `f_s : X_s → Y_s` for `f : X → Y` over `S`. -/
def fibreMap {X Y S : Type u} [Category.{u} X] [Category.{u} Y] [Category.{u} S] (f : X ⥤ Y)
    (pY : Y ⥤ S) (s : S) : (f ⋙ pY).Fiber s ⥤ pY.Fiber s :=
  inducedFunctor (F := fiberInclusion ⋙ f) (fiberInclusion_comp_eq_const (p := f ⋙ pY))

/-- **Corollaire 2** (pp. 75–76): for `X, Y` over `S` whose fibre inclusions are in `W`
(`FibresDans`), and `f : X → Y` over `S`, `f_s ∈ W ⟺ f_{/s} ∈ W` for each `s`; so `f` is a
`W`-equivalence fibre by fibre iff the map `f_{/s}` induced by `Ψ(f)` on the fibres (p. 75) is. -/
@[montpellier "157-2, 76"]
theorem cor2_p76_fibres {W : ClasseDeFoncteurs.{u}} (hW : Localisateur W) {X Y S : Type u}
    [Category.{u} X] [Category.{u} Y] [Category.{u} S] (f : X ⥤ Y) (pY : Y ⥤ S)
    (hX : FibresDans W (f ⋙ pY)) (hY : FibresDans W pY) (s : S) :
    W (fibreMap f pY s) ↔ W (CostructuredArrow.pre f pY s) :=
  cor2_p76 hW _ _ _ _ rfl (hX s) (hY s)

/-! ### Hot-fibrations, tested on the `Y_{/y}` (157-1, p. 100), and the Lemme of p. 82 -/

/-- `X_{y'} → X_{/y}`, `x ↦ (x, a)`, for `a : y' → y`: the base change of `X → Y` along
`{a} → Y_{/y}`, followed by `X ×_Y Y_{/y} = X_{/y}`. -/
abbrev fibreVersTrancheAt {X S : Type u} [Category.{u} X] [Category.{u} S] (p : X ⥤ S)
    {y' y : S} (a : y' ⟶ y) : p.Fiber y' ⥤ CostructuredArrow p y :=
  fibreVersTranche p y' ⋙ CostructuredArrow.map a

/-- The definition of HOT-fibrations (157-1, p. 100: « pour tous `Y'' → Y' → Y`, avec `Y''` et
`Y'` asphériques, `X'' → X'` est une Hot-équivalence (suffit même de supposer `Y''` réduit à un
point, `Y'` avec objet final) »), for `W` and tested only on `Y' = Y_{/y}` (final object `id_y`)
and `Y'' = {a}`: all `X_{y'} → X_{/y}` are in `W`. Every `W`-fibration in the page's sense has
this property; that implication (strict base change in `Cat`) is not formalised. -/
def FibrationTranches (W : ClasseDeFoncteurs.{u}) {X S : Type u} [Category.{u} X]
    [Category.{u} S] (p : X ⥤ S) : Prop :=
  ∀ ⦃y' y : S⦄ (a : y' ⟶ y), W (fibreVersTrancheAt p a)

lemma costructuredArrow_map_id {X S : Type u} [Category.{u} X] [Category.{u} S] (p : X ⥤ S)
    (y : S) : CostructuredArrow.map (S := p) (𝟙 y) = 𝟭 _ :=
  CategoryTheory.Functor.ext (fun _ => CostructuredArrow.map_id) (fun _ _ g => by
    ext
    simp)

/-- The fibre inclusions of a fibration (tested on the `Y_{/y}`) are in `W`: this is the
property used by Cor. 2 (« ou `X, Y` dans `Fib hot S` »). -/
theorem FibrationTranches.fibresDans {W : ClasseDeFoncteurs.{u}} {X S : Type u}
    [Category.{u} X] [Category.{u} S] {p : X ⥤ S} (h : FibrationTranches W p) :
    FibresDans W p := fun s => by
  have := h (𝟙 s)
  rwa [fibreVersTrancheAt, costructuredArrow_map_id, Functor.comp_id] at this

/-- **Lemme** of p. 82 (and Cor. 3, margin of p. 76): for `Y` Hot-fibred over `S` (tested on the
`Y_{/y}`), the transition functors `Y_{/s} → Y_{/t}` of `Ψ(Y)` are in `W`, i.e. `Ψ(Y)` is in
`Cofibsc_0 S`. -/
@[montpellier "157-2, 82"]
theorem lemme_p82_fibration {W : ClasseDeFoncteurs.{u}} (hW : Localisateur W) {Y S : Type u}
    [Category.{u} Y] [Category.{u} S] {p : Y ⥤ S} (h : FibrationTranches W p) :
    TransitionsDans W p := fun s _ u =>
  hW.of_comp_left _ _ (h.fibresDans s) (h u)

/-- **Corollaire 2** (pp. 75–76) for `X, Y` in `Fib hot S` (tested on the `Y_{/y}`). -/
@[montpellier "157-2, 76"]
theorem cor2_p76_fibration {W : ClasseDeFoncteurs.{u}} (hW : Localisateur W) {X Y S : Type u}
    [Category.{u} X] [Category.{u} Y] [Category.{u} S] (f : X ⥤ Y) (pY : Y ⥤ S)
    (hX : FibrationTranches W (f ⋙ pY)) (hY : FibrationTranches W pY) :
    (∀ s, W (fibreMap f pY s)) ↔ ∀ s, W (CostructuredArrow.pre f pY s) :=
  forall_congr' fun s => cor2_p76_fibres hW f pY hX.fibresDans hY.fibresDans s

end Grothendieck.Folder157
