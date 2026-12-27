/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.CategoryTheory.Folder114
public import Grothendieck.CategoryTheory.Folder157PathFactorisation
public import Mathlib.CategoryTheory.Adjunction.Comma
import Grothendieck.Attr

/-!
# Folder 157-2, chapter VI: localisers and the Corollaries of pp. 75–76

Issue #414. Pages are our numbering of folder 157-2 (Montpellier PDF page − 1), checked on
the facsimile.

**The axioms** (pp. 56–57, « je vais rappeler ici celles que j'ai dégagées dans P.S. »), for a
class `W` of functors between small categories:

* L 1 (saturation): a) the identities are in `W`; b) if two of `gf, f, g` are in `W`, so is the
  third; c) if `gf` and `fg` are in `W` (for `f : X → Y`, `g : Y → X`), so are `f` and `g`;
* L 3: if `X` has a final object, `X` is `W`-aspheric (`X → e` is in `W`);
* L 4 (« axiome de localisation »): if `f : X → Y` is `W`-aspheric, i.e. all `X_{/y} → Y_{/y}`
  are in `W`, then `f` is in `W`.

« J'ai supposé tjrs L.1, L3, L4 … c'étaient ces conditions qui définissaient la notion de
"localisateur" (fondamental) dans Cat », and p. 57: « On va supposer ici aussi qu'on ait au moins
L1, L3, L4 ». This is `Localisateur`. The complementary axiom L a) (`f ∈ W ⇒ π₀(f)` bijective)
is `Folder114.Loc4`. The classes of functors, `W`-aspheric categories and `W₀` are those of
`Folder114`.

Relation with `Folder114.LocalisateurFondamental` (LA–LC as Maltsiniotis states them): L 4 is
LC over the base `B` itself, L 3 is LB, and L 1 c) implies the retract axiom of LA
(`Localisateur.retract`); conversely a fundamental localiser satisfying L 1 c) is a
`Localisateur` (`localisateur_of_fondamental`). `W₀` is one (`W₀_localisateur`).

**Results.**

* `Localisateur.mem_of_adjunction`: a functor with a right adjoint is in `W` (the margin of p. 57
  has « les homotopismes … ∈ W »; this is the instance used below).
* p. 74: `i_X : X → Ψ(X)` is in `W` (`factorI_mem`). The page says: « c'est une
  Hot-équivalence, donc ∈ W », using `W_∞ ⊆ W`; here it follows from L 1, L 3, L 4, since
  `i_X` is left adjoint to the projection (`factorAdj`).
* **Corollaire 1** (p. 75): if `f : X → Y` in `Cat_{/S}` is in `W`, so is `Ψ(f)` (`cor1_p75`).
  A map of `Cat_{/S}` is written `f : X → Y` with `X` over `S` by `f ⋙ p_Y`; `Ψ(X)` is the
  category `X̄` of p. 72, and `Ψ(f)` is `Comma.preLeft`.
* **Corollaire 2** (pp. 75–76): its argument, in the commutative square `X_s → Y_s` over
  `X_{/s} → Y_{/s}` with vertical arrows in `W`, `f_s ∈ W ⟺ f_{/s} ∈ W` (`cor2_p76`). That
  the vertical arrows are in `W` (« car `X, Y` propres sur `S` ») is not formalised.

* **Lemme** of p. 82 and Cor. 3 (margin of p. 76): only their reduction, `lemme_p82`: with
  `W_∞ ⊆ W`, transition functors `Y_{/s} → Y_{/t}` in `W_∞` are in `W`. Hot-fibrations and
  perfect functors are not defined here, nor the identification of the fibres of `Ψ(Y)` with
  the `Y_{/s}` (Cor. 2, p. 73).

Not formalised: the Lemme of p. 78, admitted there (« en admettant le », margin « ne sert à
rien ! »), except for its `π₀` part under L a) (`lemme_p78_pi0`).
-/

@[expose] public section

namespace Grothendieck.Folder157

open CategoryTheory Limits Function Grothendieck.Folder114

universe u

/-- `f : X → Y` is `W`-aspheric: all `X_{/y} → Y_{/y}` are in `W` (p. 57, L 4). -/
@[montpellier "157-2, 57"]
def FoncteurAspherique (W : ClasseDeFoncteurs.{u}) {A B : Type u} [Category.{u} A]
    [Category.{u} B] (f : A ⥤ B) : Prop :=
  ∀ b : B, W (CostructuredArrow.pre f (𝟭 B) b)

/-- A *localisateur* in the sense of 157-2, pp. 56–57: axioms L 1, L 3, L 4. -/
@[montpellier "157-2, 56"]
structure Localisateur (W : ClasseDeFoncteurs.{u}) : Prop where
  /-- L 1 a). -/
  id_mem : ∀ (A : Type u) [Category.{u} A], W (𝟭 A)
  /-- L 1 b). -/
  comp_mem : ∀ {A B C : Type u} [Category.{u} A] [Category.{u} B] [Category.{u} C]
    (F : A ⥤ B) (G : B ⥤ C), W F → W G → W (F ⋙ G)
  /-- L 1 b). -/
  of_comp_left : ∀ {A B C : Type u} [Category.{u} A] [Category.{u} B] [Category.{u} C]
    (F : A ⥤ B) (G : B ⥤ C), W F → W (F ⋙ G) → W G
  /-- L 1 b). -/
  of_comp_right : ∀ {A B C : Type u} [Category.{u} A] [Category.{u} B] [Category.{u} C]
    (F : A ⥤ B) (G : B ⥤ C), W G → W (F ⋙ G) → W F
  /-- L 1 c). -/
  inv_mem : ∀ {A B : Type u} [Category.{u} A] [Category.{u} B] (f : A ⥤ B) (g : B ⥤ A),
    W (f ⋙ g) → W (g ⋙ f) → W f ∧ W g
  /-- L 3. -/
  final : ∀ (A : Type u) [Category.{u} A] [HasTerminal A], Aspherique W A
  /-- L 4. -/
  localisation : ∀ {A B : Type u} [Category.{u} A] [Category.{u} B] (f : A ⥤ B),
    FoncteurAspherique W f → W f

namespace Localisateur

variable {W : ClasseDeFoncteurs.{u}} (hW : Localisateur W)
include hW

/-- L 1 c) gives the retract axiom of LA. -/
theorem retract {A B : Type u} [Category.{u} A] [Category.{u} B] (i : A ⥤ B) (r : B ⥤ A)
    (h : i ⋙ r = 𝟭 A) (hri : W (r ⋙ i)) : W r :=
  (hW.inv_mem i r (by rw [h]; exact hW.id_mem A) hri).2

/-- A functor with a right adjoint is in `W`. -/
theorem mem_of_adjunction {A B : Type u} [Category.{u} A] [Category.{u} B] {F : A ⥤ B}
    {G : B ⥤ A} (adj : F ⊣ G) : W F := by
  refine hW.localisation F fun b => ?_
  have : HasTerminal (CostructuredArrow (F ⋙ 𝟭 B) b) :=
    (mkTerminalOfRightAdjoint G adj b).hasTerminal
  have : HasTerminal (CostructuredArrow (𝟭 B) b) :=
    (CostructuredArrow.mkIdTerminal (S := 𝟭 B) (Y := b)).hasTerminal
  exact hW.of_comp_right _ (Functor.star _) (hW.final _) (hW.final _)

end Localisateur

/-- A fundamental localiser (LA–LC) satisfying L 1 c) is a `Localisateur`. -/
theorem localisateur_of_fondamental {W : ClasseDeFoncteurs.{u}} (hW : LocalisateurFondamental W)
    (hc : ∀ {A B : Type u} [Category.{u} A] [Category.{u} B] (f : A ⥤ B) (g : B ⥤ A),
      W (f ⋙ g) → W (g ⋙ f) → W f ∧ W g) : Localisateur W where
  id_mem := hW.id_mem
  comp_mem := hW.comp_mem
  of_comp_left := hW.of_comp_left
  of_comp_right := hW.of_comp_right
  inv_mem := hc
  final A _ := hW.final A
  localisation f h := hW.theoremeA f (𝟭 _) h

/-- `W₀` (bijections on `π₀`) is a `Localisateur`. -/
theorem W₀_localisateur : Localisateur W₀.{u} :=
  localisateur_of_fondamental W₀_localisateurFondamental fun f g hfg hgf => by
    change Bijective (f ⋙ g).mapConnectedComponents at hfg
    change Bijective (g ⋙ f).mapConnectedComponents at hgf
    rw [mapCC_comp] at hfg hgf
    exact ⟨⟨hfg.1.of_comp, hgf.2.of_comp⟩, ⟨hgf.1.of_comp, hfg.2.of_comp⟩⟩

/-- `i_f` is left adjoint to the projection `π_f` (p. 72). -/
def factorAdj {X' : Type u} [Category.{u} X'] {X : Type u} [Category.{u} X] (f : X' ⥤ X) :
    factorI f ⊣ Comma.fst f (𝟭 X) :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun x c =>
        { toFun := fun m => m.left
          invFun := fun g =>
            letI m : CommaMorphism ((factorI f).obj x) c :=
              { left := g, right := f.map g ≫ c.hom, w := (Category.id_comp _).symm }
            m
          left_inv := fun m => Comma.hom_ext _ _ rfl (m.w.trans (Category.id_comp _))
          right_inv := fun _ => rfl }
      homEquiv_naturality_left_symm := fun g h => by
        refine Comma.hom_ext _ _ rfl ?_
        change f.map (g ≫ h) ≫ _ = f.map g ≫ f.map h ≫ _
        rw [f.map_comp, Category.assoc]
      homEquiv_naturality_right := fun _ _ => rfl }

variable {W : ClasseDeFoncteurs.{u}}

/-- p. 74: `i_X : X → Ψ(X)` is in `W`. -/
@[montpellier "157-2, 74"]
theorem factorI_mem (hW : Localisateur W) {X S : Type u} [Category.{u} X] [Category.{u} S]
    (p : X ⥤ S) : W (factorI p) :=
  hW.mem_of_adjunction (factorAdj p)

/-- **Corollaire 1** (p. 75): if `f : X → Y` in `Cat_{/S}` is in `W`, then so is
`Ψ(f) : Ψ(X) → Ψ(Y)`. -/
@[montpellier "157-2, 75"]
theorem cor1_p75 (hW : Localisateur W) {X Y S : Type u} [Category.{u} X] [Category.{u} Y]
    [Category.{u} S] (f : X ⥤ Y) (pY : Y ⥤ S) (hf : W f) :
    W (Comma.preLeft f pY (𝟭 S)) := by
  have h : W (factorI (f ⋙ pY) ⋙ Comma.preLeft f pY (𝟭 S)) :=
    hW.comp_mem f (factorI pY) hf (factorI_mem hW pY)
  exact hW.of_comp_left _ _ (factorI_mem hW _) h

/-- **Corollaire 2** (pp. 75–76), its argument: in a commutative square whose vertical arrows
are in `W`, the top arrow (`f_s`) is in `W` iff the bottom one (`f_{/s}`) is. -/
@[montpellier "157-2, 76"]
theorem cor2_p76 (hW : Localisateur W) {A B C D : Type u} [Category.{u} A] [Category.{u} B]
    [Category.{u} C] [Category.{u} D] (fs : A ⥤ B) (fsl : C ⥤ D) (a : A ⥤ C) (b : B ⥤ D)
    (h : fs ⋙ b = a ⋙ fsl) (ha : W a) (hb : W b) : W fs ↔ W fsl :=
  ⟨fun hfs => hW.of_comp_left a fsl ha (h ▸ hW.comp_mem fs b hfs hb),
    fun hfsl => hW.of_comp_right fs b hb (h.symm ▸ hW.comp_mem a fsl ha hfsl)⟩

/-- The Lemme of p. 78, the part on `π₀`, under L a): `f ∈ W ⇒ π₀(f)` bijective. -/
@[montpellier "157-2, 78"]
theorem lemme_p78_pi0 (hLa : Loc4 W) {X Y : Type u} [Category.{u} X] [Category.{u} Y]
    (f : X ⥤ Y) (hf : W f) : Bijective f.mapConnectedComponents :=
  hLa f hf

/-- The transition functors `X_{/s} → X_{/t}` of `Ψ(X)` (p. 74) are in `W`: for `W` given, this
is what `Ψ(X) ∈ Cofibsc_0 S` asks (p. 82: « il faut prouver … que `Ψ(Y)_s → Ψ(Y)_t` est une
`W`-équivalence. Or cette flèche s'identifie à `Y_{/s} → Y_{/t}` »). -/
def TransitionsDans (W : ClasseDeFoncteurs.{u}) {X S : Type u} [Category.{u} X] [Category.{u} S]
    (p : X ⥤ S) : Prop :=
  ∀ ⦃s t : S⦄ (v : s ⟶ t), W (CostructuredArrow.map (S := p) v)

/-- The argument of the **Lemme** of p. 82 (and of Cor. 3, margin of p. 76): if the
`Y_{/s} → Y_{/t}` are Hot-equivalences, read as: in the minimal fundamental localiser `W_∞`,
then they are in `W` once `W_∞ ⊆ W` (assumed from p. 62 on). That a perfect or Hot-fibred `Y`
has this property is not formalised. -/
@[montpellier "157-2, 82"]
theorem lemme_p82 (hW : Inclus Wmin.{u} W) {Y S : Type u} [Category.{u} Y] [Category.{u} S]
    (p : Y ⥤ S) (hY : TransitionsDans Wmin.{u} p) : TransitionsDans W p :=
  fun _ _ v => hW _ (hY v)

end Grothendieck.Folder157
