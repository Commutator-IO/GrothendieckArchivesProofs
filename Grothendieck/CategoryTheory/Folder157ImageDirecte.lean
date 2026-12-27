/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.CategoryTheory.Folder157EquivalencesSurS
import Grothendieck.Attr

/-!
# Folder 157-2, chapter VI: the direct image `f_! : Cat_{/S'} → Cat_{/S}` (pp. 188–190)

Issue #414. Checked on the facsimile.

For `f : S' → S` in `Cat`, `f_!` regards a category `p : X → S'` over `S'` as the category
`p ⋙ f` over `S`.

**Théorème 1** (p. 190): `f_!` is compatible with the localisers `(W_{S'}^d, W_S^d)`
(`EquivColocale`), « donc dualement » with `(W_{S'}^g, W_S^g)` (`EquivLocale`), and trivially
with `(W_{S'}, W_S)` (`EquivGrossiere`, which does not depend on the base).

The page proves it through the cartesian squares of p. 189 (`_{s\}S' → S'` over `_{s\}S → S`).
Here, for `s` in `S` and `t = (s', s → f(s'))` in `_{s\}S'`, the colocalised category of `_{s\}X`
over `_{s\}S'` at `t` is identified with `_{s'\}X` (`StructuredArrow.preEquivalence`), and LC
dual (`theoremeA_dual`) over `_{s\}S'` concludes.
-/

@[expose] public section

namespace Grothendieck.Folder157

open CategoryTheory Grothendieck.Folder114

universe u

variable {W : ClasseDeFoncteurs.{u}} (hW : LocalisateurFondamental W)
  {X₁ X₂ S' S : Type u} [Category.{u} X₁] [Category.{u} X₂] [Category.{u} S'] [Category.{u} S]
  (u : X₁ ⥤ X₂) (p : X₂ ⥤ S') (f : S' ⥤ S)

include hW

/-- **Théorème 1** (p. 190), `W^d`: a `W`-equivalence colocal over `S'` is colocal over `S`. -/
@[montpellier "157-2, 190"]
theorem theoreme1_colocale (h : EquivColocale W u p) : EquivColocale W u (p ⋙ f) := fun s => by
  refine theoremeA_dual hW (StructuredArrow.pre s u (p ⋙ f)) (StructuredArrow.pre s p f)
    fun t => ?_
  have hi : W (StructuredArrow.preEquivalenceInverse (u ⋙ p) t) :=
    mem_of_isLeftAdjoint hW (StructuredArrow.preEquivalence (u ⋙ p) t).symm.toAdjunction
  have hj : W (StructuredArrow.preEquivalenceInverse p t) :=
    mem_of_isLeftAdjoint hW (StructuredArrow.preEquivalence p t).symm.toAdjunction
  exact (carre_iff hW (StructuredArrow.pre t.right u p)
    (StructuredArrow.preEquivalenceInverse (u ⋙ p) t)
    (StructuredArrow.preEquivalenceInverse p t) _ rfl hi hj).1 (h t.right)

/-- **Théorème 1** (p. 190), `W^g`: « dualement », a `W`-equivalence local over `S'` is local
over `S`. -/
@[montpellier "157-2, 190"]
theorem theoreme1_locale (h : EquivLocale W u p) : EquivLocale W u (p ⋙ f) := fun s => by
  refine hW.theoremeA (CostructuredArrow.pre u (p ⋙ f) s) (CostructuredArrow.pre p f s)
    fun t => ?_
  have hi : W (CostructuredArrow.preEquivalence.inverse (u ⋙ p) t) :=
    mem_of_isLeftAdjoint hW (CostructuredArrow.preEquivalence (u ⋙ p) t).symm.toAdjunction
  have hj : W (CostructuredArrow.preEquivalence.inverse p t) :=
    mem_of_isLeftAdjoint hW (CostructuredArrow.preEquivalence p t).symm.toAdjunction
  exact (carre_iff hW (CostructuredArrow.pre u p t.left)
    (CostructuredArrow.preEquivalence.inverse (u ⋙ p) t)
    (CostructuredArrow.preEquivalence.inverse p t) _ rfl hi hj).1 (h t.left)

end Grothendieck.Folder157
