/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.CategoryTheory.Folder157DerivateursAxioms
public import Mathlib.CategoryTheory.Adjunction.Opposites
public import Mathlib.CategoryTheory.Adjunction.Whiskering
public import Mathlib.CategoryTheory.Adjunction.Unique
public import Mathlib.CategoryTheory.Adjunction.FullyFaithful
public import Mathlib.CategoryTheory.Limits.Final
import Grothendieck.Attr

/-!
# Folder 157-1: first corollaries of the axioms, for `𝔻_ℳ`

Issue #414. Page 43 draws two corollaries from the axioms (g). We prove them for the
prederivator `𝔻_ℳ = ofCategory M` of a category with small limits.

* **Cor. 3** (p. 43): if `Z` has a final object `p : e → Z`, then `f_* ≃ p*` for `f : Z → e`.
  This holds for every `ℳ`: an adjunction `u ⊣ v` of index categories gives `u* ⊣ v*`
  (`ofCategory_adjunction`), and `f ⊣ p` when `p` is a final object, so `f* ⊣ p*`. Any right
  adjoint of `f*` is then isomorphic to `p*` (`ofCategory_cor3`).
* **Cor. 5 (g)** (p. 43): for `f : X → Y` fully faithful, the adjunction morphism
  `f* f_* F → F` is invertible (`ofCategory_cor5`), for any choice of the right adjoint `f_*`.
* **Der 5 (g)** (p. 40): for `α : X' → X` such that every `x\X'` is contractible, the map
  `Γ(X, F) → Γ(X', α* F)` is invertible. For `𝔻_ℳ` with small limits, `Γ(X, F)` is the limit of
  `F : Xᵒᵖ ⥤ ℳ`, and the connectedness of every `x\X'` (`α` final) is enough (`ofCategory_der5`).
* **Cor. 1 (g)** (p. 40): for `X` contractible and `f : X → e`, the adjunction morphism
  `M → f_* f* M` is invertible. For `𝔻_ℳ` connectedness of `X` is enough: then `f*` is fully
  faithful (`ofCategory_star_full`, `ofCategory_star_faithful`) and `ofCategory_cor1` holds for
  any choice of `f_*`.
-/

@[expose] public section

namespace Grothendieck.Folder157

open CategoryTheory Functor Opposite Limits

universe w' w u

namespace Prederivator

variable (M : Type w) [Category.{w'} M]

/-- An adjunction `u ⊣ v` of index categories gives `u* ⊣ v*` on `𝔻_ℳ`. -/
def ofCategoryAdjunction {I J : Type u} [SmallCategory I] [SmallCategory J] {u : I ⥤ J}
    {v : J ⥤ I} (adj : u ⊣ v) :
    (ofCategory M : Prederivator.{max u w', max u w w', u}).map u ⊣ (ofCategory M).map v :=
  Adjunction.whiskerLeft M adj.op

/-- If `z` is a final object of `Z`, then `Z → e` is left adjoint to `p : e → Z` picking `z`. -/
def starAdjunctionOfIsTerminal {Z : Type u} [SmallCategory Z] {z : Z} (hz : IsTerminal z) :
    Functor.star Z ⊣ fromPUnit.{u} z :=
  Adjunction.mkOfUnitCounit
    { unit := { app := fun x => hz.from x, naturality := fun _ _ _ => hz.hom_ext _ _ }
      counit := { app := fun _ => eqToHom (Subsingleton.elim _ _) }
      left_triangle := by ext; exact Subsingleton.elim _ _
      right_triangle := by ext; exact hz.hom_ext _ _ }

/-- **Cor. 3** (p. 43) for `𝔻_ℳ`: if `Z` has a final object `p : e → Z`, every right adjoint
`f_*` of `f*` (`f : Z → e`) is isomorphic to `p*`. -/
@[montpellier "157-1, 43"]
noncomputable def ofCategory_cor3 {Z : Type u} [SmallCategory Z] {z : Z} (hz : IsTerminal z)
    {R : (ofCategory M : Prederivator.{max u w', max u w w', u}).obj Z ⥤
      (ofCategory M : Prederivator.{max u w', max u w w', u}).obj Pt}
    (adj : (ofCategory M : Prederivator.{max u w', max u w w', u}).map (Functor.star Z) ⊣ R) :
    R ≅ (ofCategory M : Prederivator.{max u w', max u w w', u}).map (fromPUnit z) :=
  Adjunction.rightAdjointUniq adj (ofCategoryAdjunction M (starAdjunctionOfIsTerminal hz))

/-- **Cor. 5 (g)** (p. 43) for `𝔻_ℳ`, `ℳ` with small limits: for `f` fully faithful, the
adjunction morphism `f* f_* F → F` is invertible, whatever the right adjoint `f_*`. -/
@[montpellier "157-1, 43"]
theorem ofCategory_cor5 [HasLimitsOfSize.{u, u} M] {X Y : Type u} [SmallCategory X]
    [SmallCategory Y] (f : X ⥤ Y) [f.Full] [f.Faithful]
    {R : (ofCategory M : Prederivator.{max u w', max u w w', u}).obj X ⥤
      (ofCategory M : Prederivator.{max u w', max u w w', u}).obj Y}
    (adj : (ofCategory M : Prederivator.{max u w', max u w w', u}).map f ⊣ R)
    (F : (ofCategory M : Prederivator.{max u w', max u w w', u}).obj X) :
    IsIso (adj.counit.app F) := by
  rw [← Adjunction.rightAdjointUniq_hom_app_counit adj (f.op.ranAdjunction M)]
  have h : IsIso ((f.op.ranAdjunction M).counit.app (F : Xᵒᵖ ⥤ M)) := by
    rw [Functor.ranAdjunction_counit]
    have (x : Xᵒᵖ) : IsIso ((f.op.ranCounit.app F).app x) :=
      (f.op.isPointwiseRightKanExtensionRanCounit F (f.op.obj x)).isIso_hom_app
    exact NatIso.isIso_of_isIso_app _
  exact IsIso.comp_isIso'
    (((ofCategory M).map f).mapIso ((adj.rightAdjointUniq (f.op.ranAdjunction M)).app F)).isIso_hom
    h

/-- **Der 5 (g)** (p. 40) for `𝔻_ℳ`: if every `x\X'` is connected (`α` final), the canonical map
`Γ(X, F) → Γ(X', α* F)`, i.e. `lim F → lim (F ∘ α)`, is invertible. -/
@[montpellier "157-1, 40"]
theorem ofCategory_der5 [HasLimitsOfSize.{u, u} M] {X X' : Type u} [SmallCategory X]
    [SmallCategory X'] (α : X' ⥤ X) [α.Final] (F : Xᵒᵖ ⥤ M) :
    IsIso (limit.pre F α.op) :=
  inferInstance

instance ofCategory_star_faithful {X : Type u} [SmallCategory X] [IsConnected X] :
    ((ofCategory M : Prederivator.{max u w', max u w w', u}).map (Functor.star X)).Faithful where
  map_injective {F G} a b h := by
    obtain ⟨x⟩ := (inferInstance : Nonempty X)
    change (Ptᵒᵖ ⥤ M) at F G
    change F ⟶ G at a b
    refine NatTrans.ext (funext fun ⟨⟨⟨⟩⟩⟩ => ?_)
    exact NatTrans.congr_app h (op x)

instance ofCategory_star_full {X : Type u} [SmallCategory X] [IsConnected X] :
    ((ofCategory M : Prederivator.{max u w', max u w w', u}).map (Functor.star X)).Full where
  map_surjective {F G} τ := by
    obtain ⟨x⟩ := (inferInstance : Nonempty X)
    change (Ptᵒᵖ ⥤ M) at F G
    change (Functor.star X).op ⋙ F ⟶ (Functor.star X).op ⋙ G at τ
    have hc : ∀ y : Xᵒᵖ, τ.app y = τ.app (op x) := fun y =>
      constant_of_preserves_morphisms (J := Xᵒᵖ)
        (α := F.obj (op ⟨⟨⟩⟩) ⟶ G.obj (op ⟨⟨⟩⟩)) (fun z => τ.app z) (fun _ _ f => by
          have := τ.naturality f
          rw [Functor.comp_map, Functor.comp_map] at this
          generalize (Functor.star X).op.map f = g at this
          rw [show g = 𝟙 _ from Subsingleton.elim _ _] at this
          erw [F.map_id, G.map_id, Category.id_comp, Category.comp_id] at this
          exact this.symm) y (op x)
    refine ⟨({ app := fun _ => τ.app (op x), naturality := fun ⟨⟨⟨⟩⟩⟩ ⟨⟨⟨⟩⟩⟩ f => ?_ } : F ⟶ G), ?_⟩
    · rw [Subsingleton.elim f (𝟙 _), F.map_id, G.map_id, Category.id_comp, Category.comp_id]
    · exact NatTrans.ext (funext fun y => (hc y).symm)

/-- **Cor. 1 (g)** (p. 40) for `𝔻_ℳ`: for `X` connected and `f : X → e`, the adjunction
morphism `M → f_* f* M` is invertible, whatever the right adjoint `f_*`. -/
@[montpellier "157-1, 40"]
theorem ofCategory_cor1 {X : Type u} [SmallCategory X] [IsConnected X]
    {R : (ofCategory M : Prederivator.{max u w', max u w w', u}).obj X ⥤
      (ofCategory M : Prederivator.{max u w', max u w w', u}).obj Pt}
    (adj : (ofCategory M : Prederivator.{max u w', max u w w', u}).map (Functor.star X) ⊣ R)
    (N : (ofCategory M : Prederivator.{max u w', max u w w', u}).obj Pt) :
    IsIso (adj.unit.app N) :=
  inferInstance

end Prederivator

end Grothendieck.Folder157
