/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.CategoryTheory.Comma.Basic
import Grothendieck.Attr

/-!
# Folder 157-2, chapter VI: the factorisation of p. 72

Issue #414. Pages are our numbering of folder 157-2 (Montpellier PDF page − 1), checked on
the facsimile.

For `f : X' → X`, p. 72 builds, from the category of arrows `Fl(X)` taken as « catégorie des
chemins », the factorisation `f = f̄ ∘ i_f` through the category `X̄'` of pairs
`(x', u : f(x') → y)`, with `f̄(x', u) = y`, `i_f(x') = (x', id_{f(x')})`, and the projection
`π_f : X̄' → X'`. Here `X̄'` is the comma category `Comma f (𝟭 X)`.

The margin's **NB** (p. 72): `π_f · i_f = id` and there is an arrow `i_f π_f → id`
(`factor_i_comp_pi`, `factorIPi`), « donc `i_f, π_f` sont des homotopismes ». The equality
`f = f̄ ∘ i_f` is `factor_i_comp_bar` (also in Cor. 3, p. 73).

The Hot-equivalence and fibration statements of the Lemme and Corollaires 1–3 (pp. 72–73)
are not formalised: Mathlib has no Hot-equivalences of categories.
-/

@[expose] public section

namespace Grothendieck.Folder157

open CategoryTheory

universe v₁ v₂ u₁ u₂

variable {X' : Type u₁} [Category.{v₁} X'] {X : Type u₂} [Category.{v₂} X] (f : X' ⥤ X)

/-- `i_f : X' → X̄'`, `x' ↦ (x', id_{f(x')})` (p. 72). -/
@[simps]
def factorI : X' ⥤ Comma f (𝟭 X) where
  obj x := ⟨x, f.obj x, 𝟙 _⟩
  map g := ⟨g, f.map g, by simp⟩

/-- `f = f̄ ∘ i_f` (p. 72; Cor. 3, p. 73). -/
@[montpellier "157-2, 72"]
theorem factor_i_comp_bar : factorI f ⋙ Comma.snd f (𝟭 X) = f := rfl

/-- NB of the margin of p. 72: `π_f · i_f = id`. -/
@[montpellier "157-2, 72"]
theorem factor_i_comp_pi : factorI f ⋙ Comma.fst f (𝟭 X) = 𝟭 X' := rfl

/-- NB of the margin of p. 72: the arrow `i_f π_f → id`, at `(x', u)` the pair `(id, u)`. -/
@[montpellier "157-2, 72"]
def factorIPi : Comma.fst f (𝟭 X) ⋙ factorI f ⟶ 𝟭 (Comma f (𝟭 X)) where
  app c :=
    letI m : CommaMorphism ((factorI f).obj c.left) c :=
      { left := 𝟙 c.left, right := c.hom, w := by erw [f.map_id, Category.id_comp] }
    m
  naturality c d g := by
    refine Comma.hom_ext _ _ ?_ ?_
    · change g.left ≫ 𝟙 d.left = 𝟙 c.left ≫ g.left
      rw [Category.comp_id, Category.id_comp]
    · change f.map g.left ≫ d.hom = c.hom ≫ g.right
      exact g.w

end Grothendieck.Folder157
