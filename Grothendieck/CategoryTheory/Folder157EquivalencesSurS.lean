/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.CategoryTheory.Folder157Composantes
public import Grothendieck.CategoryTheory.Folder157Dualite
public import Mathlib.CategoryTheory.Sigma.Basic
import Grothendieck.Attr

/-!
# Folder 157-2, chapter VI: the four `W`-equivalences over `S` (pp. 96–99)

Issue #414. Checked on the facsimile.

**P. 96.** For `f : X → Y` over `S`, four notions of `W`-equivalence:
a) « grossière »: `f ∈ W`; b) « par fibres »: all `f_s : X_s → Y_s` in `W`; c) « locale sur
`S` »: all `f_{/s} : X_{/s} → Y_{/s}` in `W`; c') « colocale sur `S` »: all
`_{s\}f : _{s\}X → _{s\}Y` in `W` (`EquivGrossiere`, `EquivParFibres`, `EquivLocale`,
`EquivColocale`).

**Proper and smooth functors.** 157-1, pp. 46–47 (checked on the facsimile): `f : X → Y` is
« homotopiquement propre » when the functors `X_y → X_{/y}` are « hotéquivalences costrictes »,
tested with the categories `_{(x,u)\}(X_y)` (equivalently, when the fibres of the induced
functors `_{x\}X → _{f(x)\}Y` are contractile); « homotopiquement lisse » is the dual notion,
with `X_y → _{y\}X`. Here `Propre W p` and `Lisse W p` are these definitions with « contractile »
replaced by `W`-aspherical (157-2 speaks of `W`-propres, `W`-lisses in the margins of
pp. 96–97); the equivalent formulation through `_{x\}X → _{f(x)\}Y` is not formalised.

**Hot-fibred.** `HotFibre W p`: `FibrationTranches W p` (`X_{y'} → X_{/y}`) together with the
dual test diagrams `{y'} → _{y\}Y → Y` (`FibrationCotranches W p`, `X_{y'} → _{y\}X`), from the
definition of 157-1, p. 100.

**Proposition 1** (pp. 96–97), for `W` fundamental (`LocalisateurFondamental`):
* 1) c) ⇒ a) and c') ⇒ a) (`prop1_1_locale`, `prop1_1_colocale`); the first is LC, the
  second its dual (`theoremeA_dual`, through Prop. 2 of p. 100).
* (2 prop) for `X, Y` proper over `S`, b) ⟺ c) (`prop1_2_propre`);
* (2 lisse) for `X, Y` smooth over `S`, b) ⟺ c') (`prop1_2_lisse`);
* (2 fib) for `X, Y` Hot-fibred over `S`, b) ⟺ c) ⟺ c') (`prop1_2_fib`), and with L 5 (p. 98,
  `L5`), a) ⇒ b), so the four notions coincide (`prop1_2_fib_L5`); the page notes « `a ⇒ b`
  seulement moyennant L 5 ».
The statements on base change (« universelle ») are not formalised.

**P. 99.** L 7 a), L 7 b) (`L7a`, `L7b`) and the condition of the Lemme (`ConditionComposantes`).
`L7b_of_conditionComposantes` proves L 7 b) from the condition; the rest of the Lemme is not
formalised.
-/

@[expose] public section

namespace Grothendieck.Folder157

open CategoryTheory Function Grothendieck.Folder114

universe u

variable {W : ClasseDeFoncteurs.{u}}

section Definitions

variable {X Y S : Type u} [Category.{u} X] [Category.{u} Y] [Category.{u} S]

open Functor Fiber in
/-- The inclusion `X_s → _{s\}X` of the strict fibre into the category under `s`. -/
def fibreVersCotranche (p : X ⥤ S) (s : S) : p.Fiber s ⥤ StructuredArrow s p where
  obj a := StructuredArrow.mk (eqToHom a.property.symm : s ⟶ p.obj a.val)
  map {a b} φ := StructuredArrow.homMk φ.val (by
    have := φ.property
    rw [IsHomLift.fac' p (𝟙 s) φ.val]
    simp)

/-- All `X_s → _{s\}X` are in `W`. -/
def CofibresDans (W : ClasseDeFoncteurs.{u}) (p : X ⥤ S) : Prop :=
  ∀ s, W (fibreVersCotranche p s)

/-- `W`-proper (157-1, pp. 46–47, with `W`-aspherical for contractile): the categories
`_{z\}(X_s)` of the functors `X_s → X_{/s}` are `W`-aspherical. -/
@[montpellier "157-1, 47"]
def Propre (W : ClasseDeFoncteurs.{u}) (p : X ⥤ S) : Prop :=
  ∀ (s : S) (z : CostructuredArrow p s), Aspherique W (StructuredArrow z (fibreVersTranche p s))

/-- `W`-smooth, the dual notion: the categories `(X_s)_{/z}` of the functors `X_s → _{s\}X` are
`W`-aspherical. -/
@[montpellier "157-1, 47"]
def Lisse (W : ClasseDeFoncteurs.{u}) (p : X ⥤ S) : Prop :=
  ∀ (s : S) (z : StructuredArrow s p), Aspherique W (CostructuredArrow (fibreVersCotranche p s) z)

/-- The dual test diagrams `{y'} → _{y\}Y → Y` of the definition of HOT-fibrations (157-1,
p. 100): all `X_{y'} → _{y\}X` are in `W`. -/
def FibrationCotranches (W : ClasseDeFoncteurs.{u}) (p : X ⥤ S) : Prop :=
  ∀ ⦃y y' : S⦄ (a : y ⟶ y'), W (fibreVersCotranche p y' ⋙ StructuredArrow.map a)

/-- Hot-fibred over `S`, tested on the `Y_{/y}` and the `_{y\}Y`. -/
def HotFibre (W : ClasseDeFoncteurs.{u}) (p : X ⥤ S) : Prop :=
  FibrationTranches W p ∧ FibrationCotranches W p

variable (W) (f : X ⥤ Y) (pY : Y ⥤ S)

/-- a) « grossière ». -/
def EquivGrossiere : Prop := W f

/-- b) « par fibres ». -/
def EquivParFibres : Prop := ∀ s, W (fibreMap f pY s)

/-- c) « locale sur `S` ». -/
def EquivLocale : Prop := ∀ s, W (CostructuredArrow.pre f pY s)

/-- c') « colocale sur `S` ». -/
def EquivColocale : Prop := ∀ s, W (StructuredArrow.pre s f pY)

end Definitions

section Prop1

variable (hW : LocalisateurFondamental W)
include hW

/-- In a commutative square whose vertical arrows are in `W`, the top arrow is in `W` iff the
bottom one is. -/
theorem carre_iff {A B C D : Type u} [Category.{u} A] [Category.{u} B] [Category.{u} C]
    [Category.{u} D] (a : A ⥤ B) (i : A ⥤ C) (j : B ⥤ D) (b : C ⥤ D) (h : a ⋙ j = i ⋙ b)
    (hi : W i) (hj : W j) : W a ↔ W b := by
  constructor
  · intro ha
    have := hW.comp_mem _ _ ha hj
    rw [h] at this
    exact hW.of_comp_left _ _ hi this
  · intro hb
    have := hW.comp_mem _ _ hi hb
    rw [← h] at this
    exact hW.of_comp_right _ _ hj this

variable {X Y S : Type u} [Category.{u} X] [Category.{u} Y] [Category.{u} S]

/-- A proper functor has its fibre inclusions `X_s → X_{/s}` in `W`. -/
theorem Propre.fibresDans {p : X ⥤ S} (h : Propre W p) : FibresDans W p := fun s => by
  refine theoremeA_dual hW (fibreVersTranche p s) (𝟭 _) fun z => ?_
  have : Limits.HasInitial (StructuredArrow z (𝟭 (CostructuredArrow p s))) :=
    (StructuredArrow.mkIdInitial (T := 𝟭 (CostructuredArrow p s)) (Y := z)).hasInitial
  exact hW.of_comp_right _ (Functor.star _) (aspherique_of_initial hW _) (h s z)

/-- A smooth functor has its fibre inclusions `X_s → _{s\}X` in `W`. -/
theorem Lisse.cofibresDans {p : X ⥤ S} (h : Lisse W p) : CofibresDans W p := fun s => by
  refine hW.theoremeA (fibreVersCotranche p s) (𝟭 _) fun z => ?_
  have : Limits.HasTerminal (CostructuredArrow (𝟭 (StructuredArrow s p)) z) :=
    (CostructuredArrow.mkIdTerminal (S := 𝟭 _) (Y := z)).hasTerminal
  exact hW.of_comp_right _ (Functor.star _) (hW.final _) (h s z)

omit hW [Category.{u} Y] in
lemma structuredArrow_map_id (p : X ⥤ S) (y : S) : StructuredArrow.map (T := p) (𝟙 y) = 𝟭 _ :=
  CategoryTheory.Functor.ext (fun _ => StructuredArrow.map_id) (fun _ _ g => by
    ext
    simp)

omit hW in
/-- A Hot-fibred functor has its fibre inclusions in `W`, on both sides. -/
theorem HotFibre.fibres {p : X ⥤ S} (h : HotFibre W p) : FibresDans W p ∧ CofibresDans W p := by
  refine ⟨h.1.fibresDans, fun s => ?_⟩
  have := h.2 (𝟙 s)
  rwa [structuredArrow_map_id, Functor.comp_id] at this

variable (f : X ⥤ Y) (pY : Y ⥤ S)

/-- **Proposition 1**, 1) (p. 96), « locale »: a `W`-equivalence local over `S` is a
`W`-equivalence (LC). -/
@[montpellier "157-2, 96"]
theorem prop1_1_locale (h : EquivLocale W f pY) : EquivGrossiere W f :=
  hW.theoremeA f pY h

/-- **Proposition 1**, 1) (p. 96), « colocale ». -/
@[montpellier "157-2, 96"]
theorem prop1_1_colocale (h : EquivColocale W f pY) : EquivGrossiere W f :=
  theoremeA_dual hW f pY h

/-- **Proposition 1**, (2 prop) (p. 97): for `X, Y` proper over `S`, « par fibres » ⟺
« locale ». -/
@[montpellier "157-2, 97"]
theorem prop1_2_propre (hX : FibresDans W (f ⋙ pY)) (hY : FibresDans W pY) :
    EquivParFibres W f pY ↔ EquivLocale W f pY :=
  forall_congr' fun s => carre_iff hW _ _ _ _ rfl (hX s) (hY s)

/-- **Proposition 1**, (2 lisse) (p. 97): for `X, Y` smooth over `S`, « par fibres » ⟺
« colocale ». -/
@[montpellier "157-2, 97"]
theorem prop1_2_lisse (hX : CofibresDans W (f ⋙ pY)) (hY : CofibresDans W pY) :
    EquivParFibres W f pY ↔ EquivColocale W f pY :=
  forall_congr' fun s => carre_iff hW _ _ _ _ rfl (hX s) (hY s)

/-- (2 prop) for `X, Y` `W`-proper. -/
theorem prop1_2_propre' (hX : Propre W (f ⋙ pY)) (hY : Propre W pY) :
    EquivParFibres W f pY ↔ EquivLocale W f pY :=
  prop1_2_propre hW f pY (hX.fibresDans hW) (hY.fibresDans hW)

/-- (2 lisse) for `X, Y` `W`-smooth. -/
theorem prop1_2_lisse' (hX : Lisse W (f ⋙ pY)) (hY : Lisse W pY) :
    EquivParFibres W f pY ↔ EquivColocale W f pY :=
  prop1_2_lisse hW f pY (hX.cofibresDans hW) (hY.cofibresDans hW)

/-- **Proposition 1**, (2 fib) (p. 96): for `X, Y` Hot-fibred over `S`, « par fibres »,
« locale » and « colocale » are equivalent, and imply « grossière ». -/
@[montpellier "157-2, 96"]
theorem prop1_2_fib (hX : HotFibre W (f ⋙ pY)) (hY : HotFibre W pY) :
    (EquivParFibres W f pY ↔ EquivLocale W f pY) ∧
      (EquivParFibres W f pY ↔ EquivColocale W f pY) :=
  ⟨prop1_2_propre hW f pY hX.fibres.1 hY.fibres.1,
    prop1_2_lisse hW f pY hX.fibres.2 hY.fibres.2⟩

end Prop1

/-- **L 5** (p. 98): for `X, Y` Hot-fibred over `S`, a `W`-equivalence `f : X → Y` over `S` is a
`W`-equivalence « par fibres ». -/
@[montpellier "157-2, 98"]
def L5 (W : ClasseDeFoncteurs.{u}) : Prop :=
  ∀ ⦃X Y S : Type u⦄ [Category.{u} X] [Category.{u} Y] [Category.{u} S] (f : X ⥤ Y)
    (pY : Y ⥤ S), HotFibre W (f ⋙ pY) → HotFibre W pY → W f → EquivParFibres W f pY

/-- **Proposition 1**, (2 fib) with L 5: the four notions coincide. -/
@[montpellier "157-2, 96"]
theorem prop1_2_fib_L5 (hW : LocalisateurFondamental W) (h5 : L5 W) {X Y S : Type u}
    [Category.{u} X] [Category.{u} Y] [Category.{u} S] (f : X ⥤ Y) (pY : Y ⥤ S)
    (hX : HotFibre W (f ⋙ pY)) (hY : HotFibre W pY) :
    (EquivGrossiere W f ↔ EquivParFibres W f pY) ∧
      (EquivParFibres W f pY ↔ EquivLocale W f pY) ∧
      (EquivParFibres W f pY ↔ EquivColocale W f pY) := by
  obtain ⟨h1, h2⟩ := prop1_2_fib hW f pY hX hY
  exact ⟨⟨h5 f pY hX hY, fun h => prop1_1_locale hW f pY (h1.1 h)⟩, h1, h2⟩

/-! ### P. 99: L 7 and the Lemme -/

/-- **L 7 a)** (p. 99): a sum `∐ f_i : ∐ X_i → ∐ Y_i` is in `W` iff every `f_i` is. -/
@[montpellier "157-2, 99"]
def L7a (W : ClasseDeFoncteurs.{u}) : Prop :=
  ∀ ⦃I : Type u⦄ (C D : I → Type u) [∀ i, Category.{u} (C i)] [∀ i, Category.{u} (D i)]
    (F : ∀ i, C i ⥤ D i), W (Sigma.Functor.sigma F) ↔ ∀ i, W (F i)

/-- **L 7 b)** (p. 99): if `f : X → Y` is in `W` and `Y` is `0`-connected, so is `X`. -/
@[montpellier "157-2, 99"]
def L7b (W : ClasseDeFoncteurs.{u}) : Prop :=
  ∀ ⦃X Y : Type u⦄ [Category.{u} X] [Category.{u} Y] (f : X ⥤ Y), W f → IsConnected Y →
    IsConnected X

/-- The condition of the **Lemme** of p. 99 (the Lemme of p. 78, and d) of p. 100): `f ∈ W` iff
`π₀(f)` is bijective and the `f_i : X_i → Y_i` induced on the components are in `W`. -/
@[montpellier "157-2, 99"]
def ConditionComposantes (W : ClasseDeFoncteurs.{u}) : Prop :=
  ∀ ⦃X Y : Type u⦄ [Category.{u} X] [Category.{u} Y] (f : X ⥤ Y),
    W f ↔ Bijective f.mapConnectedComponents ∧ ∀ i, W (fComp f i)

/-- For `W` fundamental, the condition of the Lemme reduces to L a) (`Loc4`) and its « seulement
si » half `f ∈ W ⇒ f_i ∈ W` (the « si » half is `lemme_p78_rec`). -/
theorem conditionComposantes_iff (hW : LocalisateurFondamental W) :
    ConditionComposantes W ↔
      Loc4 W ∧ ∀ ⦃X Y : Type u⦄ [Category.{u} X] [Category.{u} Y] (f : X ⥤ Y), W f →
        ∀ i, W (fComp f i) := by
  constructor
  · intro h
    exact ⟨fun _ _ _ _ f hf => ((h f).1 hf).1, fun _ _ _ _ f hf => ((h f).1 hf).2⟩
  · rintro ⟨h4, h⟩ X Y _ _ f
    exact ⟨fun hf => ⟨h4 f hf, h f hf⟩, fun ⟨hb, hi⟩ => lemme_p78_rec hW hb hi⟩

/-- The condition of the Lemme gives L 7 b). -/
@[montpellier "157-2, 99"]
theorem L7b_of_conditionComposantes (h : ConditionComposantes W) : L7b W := by
  intro X Y _ _ f hf hY
  have hb : W₀ f := ((h f).1 hf).1
  have hY' : Aspherique W₀ Y := (aspherique_W₀_iff Y).2 hY
  have e : f ⋙ Functor.star Y = Functor.star X := Functor.punit_ext' _ _
  have hX : Aspherique W₀ X := by
    unfold Aspherique
    rw [← e]
    exact W₀_localisateurFondamental.comp_mem _ _ hb hY'
  exact (aspherique_W₀_iff X).1 hX

end Grothendieck.Folder157
