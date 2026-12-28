/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.AlgebraicGeometry.AGPart09EffectiveDescentStacks
public import StacksFrontier.AlgebraicGeometry.AmpleBridge.BaseChange
public import StacksFrontier.AlgebraicGeometry.Descent.DescentDatumCocycleDiagram
public import StacksFrontier.AlgebraicGeometry.Descent.InvariantQuasiAffineOpen
public import StacksFrontier.AlgebraicGeometry.Descent.SeparatedQuasiFiniteSchemeDescent
public import StacksFrontier.AlgebraicGeometry.MoreMorphisms.IndQuasiAffine.Comp
public import StacksFrontier.AlgebraicGeometry.MoreMorphisms.IndQuasiAffine.FpqcDescent
public import StacksFrontier.AlgebraicGeometry.ProjectiveBundleQuotients.Basic
public import StacksFrontier.AlgebraicGeometry.RelativeAmpleAffineBase.Basic
public import StacksFrontier.AlgebraicGeometry.RelativelyAmple.Separated
public import StacksFrontier.AlgebraicGeometry.RelativeVeryAmple.TensorPower
import Mathlib.AlgebraicGeometry.Morphisms.FlatDescent
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Grothendieck.Attr

/-!
# Buffalo, algebraic geometry, part 09: effective descent in the presence of an ample module

Let `g : S' ⟶ S` be faithfully flat and quasi-compact and let `X'` be a scheme over `S'` with a
descent datum relative to `g`. If `X'` carries an invertible module, ample relative to
`S'`, to which the descent datum lifts, then the descent datum on `X'` is effective.

## Main definitions

* `Buffalo.AG.Part09.IsCocycle`: the cocycle condition for an isomorphism `f₁^*L ≅ f₂^*L`.
* `Buffalo.AG.Part09.action`: the action map `X' ×_S S' ⟶ X'` of a descent datum.
* `Buffalo.AG.Part09.ModuleDatum`: a descent datum on a module compatible with that of `X'`.

## Main results

* `Buffalo.AG.Part09.exists_isTransitionInvariant_isIndQuasiAffineHom`: under these hypotheses
  every point of `X'` has an invariant open neighbourhood that is ind-quasi-affine over `S'`.
* `Buffalo.AG.Part09.prop_18281`: effectivity.

## Implementation notes

The Stacks library gives invariant quasi-affine neighbourhoods over a flat morphism `S₂ ⟶ W` of
affine schemes. Here `W` is an affine open of `S` and `S₂` a disjoint union of affine opens covering
`g⁻¹(W)`; `S₂ ⟶ g⁻¹(W)` need not be quasi-compact, so the neighbourhood found over `S₂` is
brought down along `X' ×_{S'} S₂ ⟶ X'`, which is open, and ind-quasi-affineness is descended for the
fpqc topology. Effectivity then follows from the criterion by invariant open sets
(`Buffalo.AG.Part09.prop_16640`) and from the effectivity of descent for ind-quasi-affine schemes.

## References

* Buffalo lectures, algebraic geometry (1973)
* SGA 1, VIII, 7.8
* [Stacks Project, Tag 0D40](https://stacks.math.columbia.edu/tag/0D40)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat (pullHom)
open Stacks.Ample (IsInvertibleModule)

universe u

namespace Buffalo.AG.Part09

section PullHom

open Bicategory Pseudofunctor Pseudofunctor.LocallyDiscreteOpToCat

variable {C : Type*} [Category* C] {F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat}
  {X X' Y Z : C} {M : F.obj (.mk (op X))} {f₁ f₂ : Y ⟶ X}
  (φ : (F.map f₁.op.toLoc).toFunctor.obj M ⟶ (F.map f₂.op.toLoc).toFunctor.obj M)

/-- The morphism `r₁^*u^*M ⟶ r₂^*u^*M` obtained from `φ : f₁^*M ⟶ f₂^*M` by inverse image along
`m`, when `m ≫ fᵢ = rᵢ ≫ u`. -/
def conjHom (u : X' ⟶ X) (m : Z ⟶ Y) (r₁ r₂ : Z ⟶ X') (h₁ : m ≫ f₁ = r₁ ≫ u)
    (h₂ : m ≫ f₂ = r₂ ≫ u) :
    (F.map r₁.op.toLoc).toFunctor.obj ((F.map u.op.toLoc).toFunctor.obj M) ⟶
      (F.map r₂.op.toLoc).toFunctor.obj ((F.map u.op.toLoc).toFunctor.obj M) :=
  (F.mapComp u.op.toLoc r₁.op.toLoc).inv.toNatTrans.app _ ≫
    pullHom φ m (r₁ ≫ u) (r₂ ≫ u) h₁ h₂ ≫
      (F.mapComp u.op.toLoc r₂.op.toLoc).hom.toNatTrans.app _

/-- The isomorphism `r₁^*u^*M ≅ r₂^*u^*M` obtained from `e : f₁^*M ≅ f₂^*M` by inverse image. -/
def conjIso (e : (F.map f₁.op.toLoc).toFunctor.obj M ≅ (F.map f₂.op.toLoc).toFunctor.obj M)
    (u : X' ⟶ X) (m : Z ⟶ Y) (r₁ r₂ : Z ⟶ X') (h₁ : m ≫ f₁ = r₁ ≫ u) (h₂ : m ≫ f₂ = r₂ ≫ u) :
    (F.map r₁.op.toLoc).toFunctor.obj ((F.map u.op.toLoc).toFunctor.obj M) ≅
      (F.map r₂.op.toLoc).toFunctor.obj ((F.map u.op.toLoc).toFunctor.obj M) :=
  (Cat.Hom.toNatIso (F.mapComp u.op.toLoc r₁.op.toLoc)).symm.app M ≪≫
    ((Cat.Hom.toNatIso (F.mapComp' f₁.op.toLoc m.op.toLoc (r₁ ≫ u).op.toLoc
      (by rw [← h₁]; rfl))).app M ≪≫ (F.map m.op.toLoc).toFunctor.mapIso e ≪≫
    (Cat.Hom.toNatIso (F.mapComp' f₂.op.toLoc m.op.toLoc (r₂ ≫ u).op.toLoc
      (by rw [← h₂]; rfl))).symm.app M) ≪≫
    (Cat.Hom.toNatIso (F.mapComp u.op.toLoc r₂.op.toLoc)).app M

theorem conjIso_hom (e : (F.map f₁.op.toLoc).toFunctor.obj M ≅ (F.map f₂.op.toLoc).toFunctor.obj M)
    (u : X' ⟶ X) (m : Z ⟶ Y) (r₁ r₂ : Z ⟶ X') (h₁ : m ≫ f₁ = r₁ ≫ u) (h₂ : m ≫ f₂ = r₂ ≫ u) :
    (conjIso e u m r₁ r₂ h₁ h₂).hom = conjHom e.hom u m r₁ r₂ h₁ h₂ := rfl

set_option backward.isDefEq.respectTransparency false in
theorem pullHom_conjHom (u : X' ⟶ X) (m : Z ⟶ Y) (r₁ r₂ : Z ⟶ X') (h₁ : m ≫ f₁ = r₁ ≫ u)
    (h₂ : m ≫ f₂ = r₂ ≫ u) {T : C} (s : T ⟶ Z) (t₁ t₂ : T ⟶ X') (e₁ : s ≫ r₁ = t₁)
    (e₂ : s ≫ r₂ = t₂) :
    pullHom (conjHom φ u m r₁ r₂ h₁ h₂) s t₁ t₂ e₁ e₂ =
      (F.mapComp u.op.toLoc t₁.op.toLoc).inv.toNatTrans.app _ ≫
        pullHom φ (s ≫ m) (t₁ ≫ u) (t₂ ≫ u) (by rw [Category.assoc, h₁, reassoc_of% e₁])
          (by rw [Category.assoc, h₂, reassoc_of% e₂]) ≫
          (F.mapComp u.op.toLoc t₂.op.toLoc).hom.toNatTrans.app _ := by
  rw [← pullHom_pullHom φ m (r₁ ≫ u) (r₂ ≫ u) s (t₁ ≫ u) (t₂ ≫ u) h₁ h₂
    (by rw [reassoc_of% e₁]) (by rw [reassoc_of% e₂])]
  dsimp [conjHom, pullHom]
  simp only [Functor.map_comp, Category.assoc, ← mapComp'_eq_mapComp]
  rw [F.mapComp'₀₁₃_inv_comp_mapComp'₀₂₃_hom_app_assoc _ _ _ _ _ _ _ _ (by cat_disch),
    F.mapComp'₀₂₃_inv_comp_mapComp'₀₁₃_hom_app _ _ _ _ _ _ _ _ (by cat_disch)]

theorem comp_iso_comp {D : Type*} [Category* D] {A B P Q E G : D} (a : A ⟶ B) (p : B ⟶ P)
    (e : P ≅ Q) (q : P ⟶ E) (b : E ⟶ G) :
    (a ≫ p ≫ e.hom) ≫ (e.inv ≫ q ≫ b) = a ≫ (p ≫ q) ≫ b := by simp

theorem conjHom_cocycle (u : X' ⟶ X) (m : Z ⟶ Y) (r₁ r₂ : Z ⟶ X') (h₁ : m ≫ f₁ = r₁ ≫ u)
    (h₂ : m ≫ f₂ = r₂ ≫ u) {T : C} (s₁₂ s₂₃ s₁₃ : T ⟶ Z) (t₁ t₂ t₃ : T ⟶ X')
    (h₁₂₁ : s₁₂ ≫ r₁ = t₁) (h₁₂₂ : s₁₂ ≫ r₂ = t₂) (h₂₃₁ : s₂₃ ≫ r₁ = t₂) (h₂₃₂ : s₂₃ ≫ r₂ = t₃)
    (h₁₃₁ : s₁₃ ≫ r₁ = t₁) (h₁₃₂ : s₁₃ ≫ r₂ = t₃)
    (h : ∀ (e₁₂₁ : (s₁₂ ≫ m) ≫ f₁ = t₁ ≫ u) (e₁₂₂ : (s₁₂ ≫ m) ≫ f₂ = t₂ ≫ u)
      (e₂₃₁ : (s₂₃ ≫ m) ≫ f₁ = t₂ ≫ u) (e₂₃₂ : (s₂₃ ≫ m) ≫ f₂ = t₃ ≫ u)
      (e₁₃₁ : (s₁₃ ≫ m) ≫ f₁ = t₁ ≫ u) (e₁₃₂ : (s₁₃ ≫ m) ≫ f₂ = t₃ ≫ u),
      pullHom φ (s₁₂ ≫ m) (t₁ ≫ u) (t₂ ≫ u) e₁₂₁ e₁₂₂ ≫
          pullHom φ (s₂₃ ≫ m) (t₂ ≫ u) (t₃ ≫ u) e₂₃₁ e₂₃₂ =
        pullHom φ (s₁₃ ≫ m) (t₁ ≫ u) (t₃ ≫ u) e₁₃₁ e₁₃₂) :
    pullHom (conjHom φ u m r₁ r₂ h₁ h₂) s₁₂ t₁ t₂ h₁₂₁ h₁₂₂ ≫
        pullHom (conjHom φ u m r₁ r₂ h₁ h₂) s₂₃ t₂ t₃ h₂₃₁ h₂₃₂ =
      pullHom (conjHom φ u m r₁ r₂ h₁ h₂) s₁₃ t₁ t₃ h₁₃₁ h₁₃₂ := by
  rw [pullHom_conjHom, pullHom_conjHom, pullHom_conjHom,
    ← h (by rw [Category.assoc, h₁, reassoc_of% h₁₂₁])
      (by rw [Category.assoc, h₂, reassoc_of% h₁₂₂])
      (by rw [Category.assoc, h₁, reassoc_of% h₂₃₁]) (by rw [Category.assoc, h₂, reassoc_of% h₂₃₂])]
  exact comp_iso_comp _ _ ((Cat.Hom.toNatIso (F.mapComp u.op.toLoc t₂.op.toLoc)).app M) _ _

/-- Inverse image of a descent datum: an isomorphism `f₁^*M ≅ f₂^*M` with the cocycle condition
gives such an isomorphism for `N = u^*M`. -/
theorem exists_conjIso
    (e : (F.map f₁.op.toLoc).toFunctor.obj M ≅ (F.map f₂.op.toLoc).toFunctor.obj M)
    (he : ∀ {T : C} (a₁₂ a₂₃ a₁₃ : T ⟶ Y) (t₁ t₂ t₃ : T ⟶ X)
      (h₁₂₁ : a₁₂ ≫ f₁ = t₁) (h₁₂₂ : a₁₂ ≫ f₂ = t₂) (h₂₃₁ : a₂₃ ≫ f₁ = t₂)
      (h₂₃₂ : a₂₃ ≫ f₂ = t₃) (h₁₃₁ : a₁₃ ≫ f₁ = t₁) (h₁₃₂ : a₁₃ ≫ f₂ = t₃),
      pullHom e.hom a₁₂ t₁ t₂ h₁₂₁ h₁₂₂ ≫ pullHom e.hom a₂₃ t₂ t₃ h₂₃₁ h₂₃₂ =
        pullHom e.hom a₁₃ t₁ t₃ h₁₃₁ h₁₃₂)
    {u : X' ⟶ X} {m : Z ⟶ Y} {r₁ r₂ : Z ⟶ X'} (e₁ : m ≫ f₁ = r₁ ≫ u) (e₂ : m ≫ f₂ = r₂ ≫ u)
    (N : F.obj (.mk (op X'))) (hN : N = (F.map u.op.toLoc).toFunctor.obj M) :
    ∃ κ : (F.map r₁.op.toLoc).toFunctor.obj N ≅ (F.map r₂.op.toLoc).toFunctor.obj N,
      ∀ {T : C} (a₁₂ a₂₃ a₁₃ : T ⟶ Z) (t₁ t₂ t₃ : T ⟶ X')
        (h₁₂₁ : a₁₂ ≫ r₁ = t₁) (h₁₂₂ : a₁₂ ≫ r₂ = t₂) (h₂₃₁ : a₂₃ ≫ r₁ = t₂)
        (h₂₃₂ : a₂₃ ≫ r₂ = t₃) (h₁₃₁ : a₁₃ ≫ r₁ = t₁) (h₁₃₂ : a₁₃ ≫ r₂ = t₃),
        pullHom κ.hom a₁₂ t₁ t₂ h₁₂₁ h₁₂₂ ≫ pullHom κ.hom a₂₃ t₂ t₃ h₂₃₁ h₂₃₂ =
          pullHom κ.hom a₁₃ t₁ t₃ h₁₃₁ h₁₃₂ := by
  subst hN
  refine ⟨conjIso e u m r₁ r₂ e₁ e₂, fun _ _ _ _ _ _ h₁ h₂ h₃ h₄ h₅ h₆ => ?_⟩
  rw [conjIso_hom]
  exact conjHom_cocycle _ _ _ _ _ _ _ _ _ _ _ _ _ h₁ h₂ h₃ h₄ h₅ h₆ fun _ _ _ _ _ _ =>
    he _ _ _ _ _ _ _ _ _ _ _ _

end PullHom

/-- The cocycle condition for an isomorphism `e : f₁^*L ≅ f₂^*L` between the inverse images of a
module `L` on `X` along two morphisms `f₁ f₂ : Y ⟶ X`. A morphism `a : T ⟶ Y` is seen as an arrow
between the points `a ≫ f₁` and `a ≫ f₂` of `X`; the condition is that `a₁₂^*e` followed by `a₂₃^*e`
is `a₁₃^*e` whenever the end points of the three arrows match. -/
def IsCocycle {X Y : Scheme.{u}} {f₁ f₂ : Y ⟶ X} {L : X.Modules}
    (e : (Scheme.Modules.pullback f₁).obj L ≅ (Scheme.Modules.pullback f₂).obj L) : Prop :=
  ∀ {T : Scheme.{u}} (a₁₂ a₂₃ a₁₃ : T ⟶ Y) (t₁ t₂ t₃ : T ⟶ X)
    (h₁₂₁ : a₁₂ ≫ f₁ = t₁) (h₁₂₂ : a₁₂ ≫ f₂ = t₂) (h₂₃₁ : a₂₃ ≫ f₁ = t₂)
    (h₂₃₂ : a₂₃ ≫ f₂ = t₃) (h₁₃₁ : a₁₃ ≫ f₁ = t₁) (h₁₃₂ : a₁₃ ≫ f₂ = t₃),
    pullHom (F := modulePullbackPseudofunctor) e.hom a₁₂ t₁ t₂ h₁₂₁ h₁₂₂ ≫
        pullHom (F := modulePullbackPseudofunctor) e.hom a₂₃ t₂ t₃ h₂₃₁ h₂₃₂ =
      pullHom (F := modulePullbackPseudofunctor) e.hom a₁₃ t₁ t₃ h₁₃₁ h₁₃₂

/-- Inverse image of a descent datum for modules: an isomorphism `f₁^*L ≅ f₂^*L` with the cocycle
condition gives such an isomorphism for `u^*L`, when `m ≫ fᵢ = rᵢ ≫ u`. -/
theorem exists_isCocycle_pullback {X X' Y Z : Scheme.{u}} {f₁ f₂ : Y ⟶ X} {u : X' ⟶ X} {m : Z ⟶ Y}
    {r₁ r₂ : Z ⟶ X'} (e₁ : m ≫ f₁ = r₁ ≫ u) (e₂ : m ≫ f₂ = r₂ ≫ u) {L : X.Modules}
    {e : (Scheme.Modules.pullback f₁).obj L ≅ (Scheme.Modules.pullback f₂).obj L}
    (he : IsCocycle e) :
    ∃ κ : (Scheme.Modules.pullback r₁).obj ((Scheme.Modules.pullback u).obj L) ≅
        (Scheme.Modules.pullback r₂).obj ((Scheme.Modules.pullback u).obj L), IsCocycle κ :=
  exists_conjIso (F := modulePullbackPseudofunctor) e he e₁ e₂ _ rfl

section Action

variable {S S' : Scheme.{u}} {g : S' ⟶ S} (D : DescentDatum g)

/-- The action morphism `X' ×_S S' ⟶ X'` of a descent datum on the scheme `X'` over `S'`: the
gluing isomorphism followed by the projection of `S' ×_S X'`. -/
def action : pullback (D.over.hom ≫ g) g ⟶ D.over.left :=
  D.transitionPullbackIso.hom ≫ pullback.snd g (D.over.hom ≫ g)

@[reassoc]
theorem action_comp_hom : action D ≫ D.over.hom = pullback.snd (D.over.hom ≫ g) g := by
  rw [action, Category.assoc]
  exact D.transitionPullbackIso_hom_comp_pullbackSnd

/-- Acting by the point below does nothing. -/
theorem lift_action_self {T : Scheme.{u}} (x : T ⟶ D.over.left) (v : T ⟶ S')
    (hv : x ≫ D.over.hom = v) :
    pullback.lift x v (by rw [← hv, Category.assoc]) ≫ action D = x := by
  subst hv
  let T' : Over S := Over.mk (x ≫ D.over.hom ≫ g)
  let y : T' ⟶ (Over.map g).obj D.over := Over.homMk x rfl
  let w : T' ⟶ Over.mk g := Over.homMk (x ≫ D.over.hom) (by simp [T'])
  have h := D.act_left_eq_pullbackLift y w (α := x) (β := x ≫ D.over.hom) rfl rfl
    (by rw [Category.assoc])
  have hw : w = y ≫ structureMap g D.over := by
    ext
    rfl
  rw [hw, D.act_self y] at h
  exact h.symm

/-- Acting twice is acting once. -/
theorem action_action {T : Scheme.{u}} {a₁₂ a₂₃ a₁₃ : T ⟶ pullback (D.over.hom ≫ g) g}
    (h₁ : a₁₂ ≫ pullback.fst _ _ = a₂₃ ≫ action D)
    (h₂ : a₁₃ ≫ pullback.fst _ _ = a₂₃ ≫ pullback.fst _ _)
    (h₃ : a₁₂ ≫ pullback.snd _ _ = a₁₃ ≫ pullback.snd _ _) :
    a₁₂ ≫ action D = a₁₃ ≫ action D := by
  have e : pullback.lift (a₂₃ ≫ pullback.fst _ _) (a₂₃ ≫ pullback.snd _ _)
      (by simp only [Category.assoc, pullback.condition]) = a₂₃ := by
    ext <;> simp
  have hα : (pullback.lift (a₂₃ ≫ pullback.fst _ _) (a₂₃ ≫ pullback.snd _ _)
      (by simp only [Category.assoc, pullback.condition]) ≫ D.transitionPullbackIso.hom ≫
        pullback.snd g (D.over.hom ≫ g)) ≫ D.over.hom ≫ g = (a₁₃ ≫ pullback.snd _ _) ≫ g := by
    rw [e, ← h₃]
    change (a₂₃ ≫ action D) ≫ _ = _
    rw [← h₁, Category.assoc, pullback.condition, Category.assoc]
  have h := D.act_act_pullbackLift (a₂₃ ≫ pullback.fst _ _) (a₂₃ ≫ pullback.snd _ _)
    (a₁₃ ≫ pullback.snd _ _) (by simp only [Category.assoc, pullback.condition])
    (by rw [← h₂, Category.assoc, pullback.condition, Category.assoc]) hα
  have e₁₃ : pullback.lift (a₂₃ ≫ pullback.fst _ _) (a₁₃ ≫ pullback.snd _ _)
      (by rw [← h₂, Category.assoc, pullback.condition, Category.assoc]) = a₁₃ := by
    ext <;> simp [h₂]
  rw [e₁₃] at h
  refine Eq.trans (eq_whisker ?_ _) h
  ext
  · rw [pullback.lift_fst, e, h₁]
    rfl
  · rw [pullback.lift_snd, h₃]

/-- An open set is stable under a descent datum if and only if its two inverse images in
`X' ×_S S'` agree. -/
theorem isTransitionInvariant_of_preimage_eq {W : D.over.left.Opens}
    (h : ∀ t, pullback.fst (D.over.hom ≫ g) g t ∈ W ↔ action D t ∈ W) :
    D.IsTransitionInvariant W := by
  ext y
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact (h t).mp ht
  · intro hy
    obtain ⟨t, rfl⟩ := D.transitionPullbackIso.hom.surjective y
    exact ⟨t, (h t).mpr hy, rfl⟩

/-- A descent datum on a module `L` over `X'`, compatible with a descent datum on the scheme `X'`:
an isomorphism between the two inverse images of `L` on `X' ×_S S'`, under the action and under
the projection, which satisfies the cocycle condition. The points of `X' ×_S S'` are seen as the
arrows `(x, s')` from `x · s'` to `x`. -/
structure ModuleDatum (L : D.over.left.Modules) where
  /-- The isomorphism of the two inverse images. -/
  iso : (Scheme.Modules.pullback (action D)).obj L ≅
    (Scheme.Modules.pullback (pullback.fst (D.over.hom ≫ g) g)).obj L
  /-- The cocycle condition. -/
  cocycle : IsCocycle iso

end Action

section Chart

variable {S S' : Scheme.{u}} {g : S' ⟶ S} (D : DescentDatum g) {S₂ : Scheme.{u}} (c : S₂ ⟶ S')

/-- The base change to `S₂` of the scheme underlying a descent datum. -/
abbrev chart : Scheme.{u} := pullback D.over.hom c

/-- The product `X'_{S₂} ×_S S₂`. -/
abbrev chartPair : Scheme.{u} := pullback (pullback.fst D.over.hom c ≫ D.over.hom ≫ g) (c ≫ g)

/-- The projection of `X'_{S₂} ×_S S₂` to `X' ×_S S'`. -/
def chartMap : chartPair D c ⟶ pullback (D.over.hom ≫ g) g :=
  pullback.lift (pullback.fst _ _ ≫ pullback.fst D.over.hom c) (pullback.snd _ _ ≫ c)
    (by rw [Category.assoc, pullback.condition, Category.assoc])

theorem chartMap_fst : chartMap D c ≫ pullback.fst _ _ =
    pullback.fst _ _ ≫ pullback.fst D.over.hom c := pullback.lift_fst _ _ _

theorem chartMap_snd : chartMap D c ≫ pullback.snd _ _ = pullback.snd _ _ ≫ c :=
  pullback.lift_snd _ _ _

/-- The action of `S₂` on `X'_{S₂}`. -/
def chartAction : chartPair D c ⟶ chart D c :=
  pullback.lift (chartMap D c ≫ action D) (pullback.snd _ _)
    (by rw [Category.assoc, action_comp_hom, chartMap_snd])

theorem chartAction_fst : chartAction D c ≫ pullback.fst D.over.hom c =
    chartMap D c ≫ action D := pullback.lift_fst _ _ _

theorem chartAction_snd : chartAction D c ≫ pullback.snd D.over.hom c = pullback.snd _ _ :=
  pullback.lift_snd _ _ _

/-- Two points of `X'_{S₂}` with the same image in `X'` are related by the action of `S₂`. -/
theorem exists_chartPair_of_fst_eq {y y' : chart D c}
    (h : pullback.fst D.over.hom c y = pullback.fst D.over.hom c y') :
    ∃ z : chartPair D c, pullback.fst _ (c ≫ g) z = y ∧ chartAction D c z = y' := by
  let u := pullback.fst D.over.hom c
  obtain ⟨w, hw, hw'⟩ := Scheme.Pullback.exists_preimage_pullback (f := u) (g := u) y y' h
  have hu : (pullback.snd u u ≫ u) ≫ D.over.hom =
      pullback.snd u u ≫ pullback.snd D.over.hom c ≫ c := by
    rw [Category.assoc, pullback.condition]
  let ζ : pullback u u ⟶ chartPair D c :=
    pullback.lift (pullback.fst u u) (pullback.snd u u ≫ pullback.snd D.over.hom c) (by
      have h₁ : pullback.fst u u ≫ u = pullback.snd u u ≫ u := pullback.condition
      have h₂ := eq_whisker hu g
      rw [← h₁] at h₂
      simpa only [Category.assoc] using h₂)
  have hζ : ζ ≫ chartAction D c = pullback.snd u u := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, chartAction_fst, ← Category.assoc]
      have e : ζ ≫ chartMap D c = pullback.lift (pullback.snd u u ≫ u)
          (pullback.snd u u ≫ pullback.snd D.over.hom c ≫ c)
          (by simp only [← hu, Category.assoc]) := by
        refine pullback.hom_ext ?_ ?_
        · rw [Category.assoc, chartMap_fst, pullback.lift_fst, ← Category.assoc,
            pullback.lift_fst]
          exact pullback.condition
        · rw [Category.assoc, chartMap_snd, pullback.lift_snd, ← Category.assoc,
            pullback.lift_snd, Category.assoc]
      rw [e]
      exact lift_action_self D _ _ hu
    · rw [Category.assoc, chartAction_snd, pullback.lift_snd]
  refine ⟨ζ w, ?_, ?_⟩
  · rw [← hw, ← Scheme.Hom.comp_apply, pullback.lift_fst]
  · rw [← hw', ← Scheme.Hom.comp_apply, hζ]

/-- Lifting of points along `X'_{S₂} ×_S S₂ ⟶ X' ×_S S'`. -/
theorem exists_chartPair {y : chart D c} {t : ↥(pullback (D.over.hom ≫ g) g)} {s : S₂}
    (h : pullback.fst D.over.hom c y = pullback.fst (D.over.hom ≫ g) g t)
    (hs : c s = pullback.snd (D.over.hom ≫ g) g t) :
    ∃ z : chartPair D c, pullback.fst _ (c ≫ g) z = y ∧ chartMap D c z = t := by
  let u := pullback.fst D.over.hom c
  let a := pullback.fst (D.over.hom ≫ g) g
  let k := pullback.snd u a ≫ pullback.snd (D.over.hom ≫ g) g
  obtain ⟨w₁, hw₁, hw₁'⟩ := Scheme.Pullback.exists_preimage_pullback (f := u) (g := a) y t h
  obtain ⟨w, hw, hw'⟩ := Scheme.Pullback.exists_preimage_pullback (f := k) (g := c) w₁ s
    (by rw [hs, ← hw₁', ← Scheme.Hom.comp_apply])
  let ζ : pullback k c ⟶ chartPair D c :=
    pullback.lift (pullback.fst k c ≫ pullback.fst u a) (pullback.snd k c) (by
      have h₁ : pullback.fst u a ≫ u = pullback.snd u a ≫ a := pullback.condition
      have h₂ : pullback.fst k c ≫ k = pullback.snd k c ≫ c := pullback.condition
      have h₃ : a ≫ D.over.hom ≫ g = pullback.snd (D.over.hom ≫ g) g ≫ g := pullback.condition
      rw [Category.assoc]
      refine (whisker_eq _ (Category.assoc _ _ _).symm).trans ?_
      refine (whisker_eq _ (eq_whisker h₁ _)).trans ?_
      rw [Category.assoc, h₃, ← Category.assoc (pullback.snd k c), ← h₂]
      simp only [k, Category.assoc])
  have hζ : ζ ≫ chartMap D c = pullback.fst k c ≫ pullback.snd u a := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, chartMap_fst, ← Category.assoc, pullback.lift_fst, Category.assoc,
        Category.assoc]
      exact whisker_eq _ pullback.condition
    · rw [Category.assoc, chartMap_snd, ← Category.assoc, pullback.lift_snd, Category.assoc]
      exact pullback.condition.symm
  refine ⟨ζ w, ?_, ?_⟩
  · rw [← Scheme.Hom.comp_apply, pullback.lift_fst, Scheme.Hom.comp_apply, hw, hw₁]
  · rw [← Scheme.Hom.comp_apply, hζ, Scheme.Hom.comp_apply, hw, hw₁']

/-- Composition of two arrows on the chart. -/
theorem chartAction_chartAction {T : Scheme.{u}} {a₁₂ a₂₃ a₁₃ : T ⟶ chartPair D c}
    (h₁ : a₁₂ ≫ pullback.fst _ (c ≫ g) = a₂₃ ≫ chartAction D c)
    (h₂ : a₁₃ ≫ pullback.fst _ (c ≫ g) = a₂₃ ≫ pullback.fst _ (c ≫ g))
    (h₃ : a₁₂ ≫ pullback.snd _ (c ≫ g) = a₁₃ ≫ pullback.snd _ (c ≫ g)) :
    a₁₂ ≫ chartAction D c = a₁₃ ≫ chartAction D c := by
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, Category.assoc, chartAction_fst, ← Category.assoc, ← Category.assoc]
    refine action_action D (a₂₃ := a₂₃ ≫ chartMap D c) ?_ ?_ ?_
    · rw [Category.assoc, chartMap_fst, ← Category.assoc, h₁, Category.assoc, Category.assoc,
        chartAction_fst]
    · rw [Category.assoc, Category.assoc, chartMap_fst, ← Category.assoc, h₂, Category.assoc]
    · rw [Category.assoc, Category.assoc, chartMap_snd, ← Category.assoc, h₃]
      exact Category.assoc _ _ _
  · rw [Category.assoc, Category.assoc, chartAction_snd, h₃]

end Chart

section Main

/-- A square which becomes cartesian after a monomorphism is cartesian. -/
theorem isPullback_of_mono {C : Type*} [Category* C] {P X Y Z Z' : C} {fst : P ⟶ X} {snd : P ⟶ Y}
    {f : X ⟶ Z} {g : Y ⟶ Z} {f' : X ⟶ Z'} {g' : Y ⟶ Z'} (i : Z ⟶ Z') [Mono i] (hf : f ≫ i = f')
    (hg : g ≫ i = g') (h : IsPullback fst snd f' g') : IsPullback fst snd f g := by
  subst hf hg
  have hw : fst ≫ f = snd ≫ g := by
    rw [← cancel_mono i, Category.assoc, Category.assoc, h.w]
  exact IsPullback.of_isLimit (PullbackCone.isLimitOfFactors _ _ i _ _ rfl rfl _ h.isLimit)

variable {S S' : Scheme.{u}} {g : S' ⟶ S} (D : DescentDatum g)

/-- Every open affine `W` of `S` has an affine scheme `S₂` with a morphism to its inverse image in
`S'` which is flat, surjective and locally of finite presentation. -/
theorem exists_affine_chart [QuasiCompact g] {W : S.Opens} (hW : IsAffineOpen W) :
    ∃ (S₂ : Scheme.{u}) (_ : IsAffine S₂) (c₀ : S₂ ⟶ (g ⁻¹ᵁ W).toScheme),
      Surjective c₀ ∧ Flat c₀ ∧ LocallyOfFinitePresentation c₀ := by
  have : CompactSpace (g ⁻¹ᵁ W) :=
    isCompact_iff_compactSpace.mp (g.isCompact_preimage hW.isCompact)
  have : MorphismProperty.ContainsIdentities (@IsLocalIso : MorphismProperty Scheme.{u}) :=
    MorphismProperty.IsMultiplicative.toContainsIdentities
  obtain ⟨S₂, c₀, h₁, h₂, h₃⟩ :=
    (g ⁻¹ᵁ W).toScheme.exists_hom_isAffine_of_isZariskiLocalAtSource @IsLocalIso
  have : IsZariskiLocalAtSource (@Flat : MorphismProperty Scheme.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource
  have : IsZariskiLocalAtSource (@LocallyOfFinitePresentation : MorphismProperty Scheme.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource
  have : MorphismProperty.ContainsIdentities (@Flat : MorphismProperty Scheme.{u}) :=
    ⟨fun _ => inferInstance⟩
  have : MorphismProperty.ContainsIdentities
      (@LocallyOfFinitePresentation : MorphismProperty Scheme.{u}) := ⟨fun _ => inferInstance⟩
  have hf : (@IsLocalIso : MorphismProperty Scheme.{u}) ≤ @Flat :=
    IsLocalIso.le_of_isZariskiLocalAtSource _
  have hp : (@IsLocalIso : MorphismProperty Scheme.{u}) ≤ @LocallyOfFinitePresentation :=
    IsLocalIso.le_of_isZariskiLocalAtSource _
  exact ⟨S₂, h₃, c₀, h₁, hf _ _ _ h₂, hp _ _ _ h₂⟩

/-- The invariant quasi-affine neighbourhoods of the Stacks library, for a descent datum along a
flat morphism `q : V ⟶ W` of affine schemes given by an action `ρ₁ : X ×_W V ⟶ X`. -/
theorem exists_isQuasiAffine_of_isCocycle {W V X X₂ : Scheme.{u}} [IsAffine W] [IsAffine V]
    (q : V ⟶ W) [Flat q] (π : X ⟶ V) [QuasiSeparatedSpace X] [CompactSpace X₂]
    [QuasiSeparatedSpace X₂] (L : X.Modules) [IsInvertibleModule X L]
    (hL : Stacks.Ample.IsAmple X L) (ρ₁ ρ₂ : X₂ ⟶ X) (k : X₂ ⟶ V)
    (sq : IsPullback ρ₂ k (π ≫ q) q) (hk : ρ₁ ≫ π = k)
    (κ : (Scheme.Modules.pullback ρ₁).obj L ≅ (Scheme.Modules.pullback ρ₂).obj L)
    (hκ : IsCocycle κ) (Δ : X ⟶ X₂) (hΔ₁ : Δ ≫ ρ₁ = 𝟙 X) (hΔ₂ : Δ ≫ ρ₂ = 𝟙 X)
    (hρ : ∀ {T : Scheme.{u}} {a₁₂ a₂₃ a₁₃ : T ⟶ X₂}, a₁₂ ≫ ρ₂ = a₂₃ ≫ ρ₁ →
      a₁₃ ≫ ρ₂ = a₂₃ ≫ ρ₂ → a₁₂ ≫ k = a₁₃ ≫ k → a₁₂ ≫ ρ₁ = a₁₃ ≫ ρ₁) (x : X) :
    ∃ T : X.Opens, x ∈ T ∧ T.toScheme.IsQuasiAffine ∧ ∀ z : X₂, ρ₁ z ∈ T ↔ ρ₂ z ∈ T := by
  obtain ⟨X₃, σ₂₃, k₃, sq₃⟩ : ∃ (X₃ : Scheme.{u}) (σ₂₃ : X₃ ⟶ X₂) (k₃ : X₃ ⟶ V),
      IsPullback σ₂₃ k₃ (ρ₂ ≫ π ≫ q) q := ⟨_, _, _, IsPullback.of_hasPullback _ _⟩
  have hW : ρ₁ ≫ π ≫ q = ρ₂ ≫ π ≫ q := by rw [← Category.assoc, hk, sq.w]
  obtain ⟨σ₁₂, h₁₂, h₁₂'⟩ : ∃ σ : X₃ ⟶ X₂, σ ≫ ρ₂ = σ₂₃ ≫ ρ₁ ∧ σ ≫ k = k₃ :=
    ⟨sq.lift _ _ (by rw [Category.assoc, hW, sq₃.w]), sq.lift_fst _ _ _, sq.lift_snd _ _ _⟩
  obtain ⟨σ₁₃, h₁₃, h₁₃'⟩ : ∃ σ : X₃ ⟶ X₂, σ ≫ ρ₂ = σ₂₃ ≫ ρ₂ ∧ σ ≫ k = k₃ :=
    ⟨sq.lift _ _ (by rw [Category.assoc, sq₃.w]), sq.lift_fst _ _ _, sq.lift_snd _ _ _⟩
  have hact := hρ h₁₂ h₁₃ (h₁₂'.trans h₁₃'.symm)
  obtain ⟨T, hxT, hT, hinv⟩ :=
    Stacks.Descent.InvariantSections.exists_isQuasiAffine_preimage_eq_preimage q π L ρ₁ ρ₂ k sq hW
      κ hL Δ hΔ₁ hΔ₂ σ₁₂ σ₂₃ σ₁₃ k₃ sq₃ _ _ _ hact h₁₂ rfl rfl rfl h₁₃ h₁₂' h₁₃'
      (hκ _ _ _ _ _ _ _ _ _ _ _ _) x
  exact ⟨T, hxT, hT, fun z => iff_of_eq (congrArg (fun U : X₂.Opens => z ∈ U) hinv)⟩

section Affine

variable {W S₂ : Scheme.{u}} [IsAffine W] [IsAffine S₂] (i : W ⟶ S) [Mono i] {c : S₂ ⟶ S'}
  (q : S₂ ⟶ W) (hq : q ≫ i = c ≫ g)

include hq

omit [IsAffine W] [IsAffine S₂] [Mono i] in
theorem fst_comp_eq : pullback.fst D.over.hom c ≫ D.over.hom ≫ g =
    (pullback.snd D.over.hom c ≫ q) ≫ i := by
  rw [Category.assoc, hq, ← Category.assoc, pullback.condition, Category.assoc]

omit [IsAffine W] [IsAffine S₂] in
theorem isPullback_chartPair : IsPullback
    (pullback.fst (pullback.fst D.over.hom c ≫ D.over.hom ≫ g) (c ≫ g))
    (pullback.snd (pullback.fst D.over.hom c ≫ D.over.hom ≫ g) (c ≫ g))
    (pullback.snd D.over.hom c ≫ q) q :=
  isPullback_of_mono i (fst_comp_eq D i q hq).symm hq (IsPullback.of_hasPullback _ _)

omit [IsAffine W] [IsAffine S₂] in
/-- The diagonal of the chart. -/
theorem exists_chartDiagonal : ∃ Δ : chart D c ⟶ chartPair D c,
    Δ ≫ pullback.fst _ (c ≫ g) = 𝟙 _ ∧ Δ ≫ chartAction D c = 𝟙 _ := by
  let u := pullback.fst D.over.hom c
  let π := pullback.snd D.over.hom c
  have hu : u ≫ D.over.hom = π ≫ c := pullback.condition
  have sq := isPullback_chartPair D i q hq
  have h₁ : sq.lift (𝟙 _) π (Category.id_comp _) ≫ pullback.fst _ (c ≫ g) = 𝟙 _ := sq.lift_fst _ _ _
  have h₂ : sq.lift (𝟙 _) π (Category.id_comp _) ≫ pullback.snd _ (c ≫ g) = π := sq.lift_snd _ _ _
  have hm : sq.lift (𝟙 _) π (Category.id_comp _) ≫ chartMap D c = pullback.lift u (π ≫ c)
      (by rw [← hu, Category.assoc]) := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, chartMap_fst, pullback.lift_fst, ← Category.assoc, h₁, Category.id_comp]
    · rw [Category.assoc, chartMap_snd, pullback.lift_snd, ← Category.assoc, h₂]
  refine ⟨_, h₁, pullback.hom_ext ?_ ?_⟩
  · rw [Category.assoc, chartAction_fst, ← Category.assoc, hm, Category.id_comp]
    exact lift_action_self D _ _ hu
  · rw [Category.assoc, chartAction_snd, h₂, Category.id_comp]

omit [IsAffine W] [Mono i] hq in
/-- The module induced on the chart is ample. -/
theorem isAmple_chart (L : D.over.left.Modules) [IsInvertibleModule D.over.left L]
    (hL : Stacks.RelativeAmple.IsRelativelyAmple D.over.hom L)
    [IsInvertibleModule _ ((Scheme.Modules.pullback (pullback.fst D.over.hom c)).obj L)] :
    Stacks.Ample.IsAmple (chart D c)
      ((Scheme.Modules.pullback (pullback.fst D.over.hom c)).obj L) := by
  have h := Stacks.AmpleBridge.isRelativelyAmple_pullbackModule_of_isPullback
    (IsPullback.of_hasPullback D.over.hom c) L hL
  let e := ((Stacks.ProjectiveBundleQuotients.pullbackIso (pullback.fst D.over.hom c)).app L).symm
  have : IsInvertibleModule _
      (Stacks.AmpleLocallyClosed.pullbackModule (pullback.fst D.over.hom c) L) :=
    Stacks.SheafOfModules.Invertible.isInvertible_of_iso _ _ e.symm
  exact (Stacks.RelativeAmpleAffineBase.isRelativelyAmple_iff_isAmple
    (pullback.snd D.over.hom c) _).mp
      ((Stacks.RelativeVeryAmple.isRelativelyAmple_congr _ _ _ e).mp h)

omit [IsAffine W] [IsAffine S₂] [Mono i] hq in
/-- The datum on the module, restricted to the chart. -/
theorem exists_isCocycle_chart (L : D.over.left.Modules) (Φ : ModuleDatum D L) :
    ∃ κ : (Scheme.Modules.pullback (chartAction D c)).obj
        ((Scheme.Modules.pullback (pullback.fst D.over.hom c)).obj L) ≅
      (Scheme.Modules.pullback (pullback.fst _ (c ≫ g))).obj
        ((Scheme.Modules.pullback (pullback.fst D.over.hom c)).obj L), IsCocycle κ :=
  exists_isCocycle_pullback (chartAction_fst D c).symm (chartMap_fst D c) Φ.cocycle

/-- On the chart, every point has a quasi-affine open neighbourhood stable under the action. -/
theorem exists_invariant_chart_aux [Flat q] (L : D.over.left.Modules)
    [IsInvertibleModule D.over.left L]
    [IsInvertibleModule (chart D c) ((Scheme.Modules.pullback (pullback.fst D.over.hom c)).obj L)]
    (hL : Stacks.RelativeAmple.IsRelativelyAmple D.over.hom L)
    [CompactSpace (chartPair D c)] [QuasiSeparatedSpace (chartPair D c)]
    [QuasiSeparatedSpace (chart D c)] (y₀ : chart D c)
    (κ : (Scheme.Modules.pullback (chartAction D c)).obj
        ((Scheme.Modules.pullback (pullback.fst D.over.hom c)).obj L) ≅
      (Scheme.Modules.pullback (pullback.fst _ (c ≫ g))).obj
        ((Scheme.Modules.pullback (pullback.fst D.over.hom c)).obj L)) (hκ : IsCocycle κ) :
    ∃ T₂ : (chart D c).Opens, y₀ ∈ T₂ ∧ T₂.toScheme.IsQuasiAffine ∧
      ∀ z : chartPair D c, chartAction D c z ∈ T₂ ↔ pullback.fst _ (c ≫ g) z ∈ T₂ := by
  have sq := isPullback_chartPair D i q hq
  obtain ⟨Δ, hΔ₁, hΔ₂⟩ := exists_chartDiagonal D i q hq
  have h := exists_isQuasiAffine_of_isCocycle (X := chart D c) (X₂ := chartPair D c) q
    (pullback.snd D.over.hom c) ((Scheme.Modules.pullback (pullback.fst D.over.hom c)).obj L)
  have h := h (isAmple_chart D L hL) (chartAction D c)
  have h := h (pullback.fst _ (c ≫ g)) (pullback.snd _ (c ≫ g)) sq (chartAction_snd D c) κ hκ
  have h := h Δ hΔ₂ hΔ₁ (chartAction_chartAction D c)
  exact h y₀

/-- On the chart, every point has a quasi-affine open neighbourhood stable under the action. -/
theorem exists_invariant_chart [Flat q] (L : D.over.left.Modules) [IsInvertibleModule D.over.left L]
    (hL : Stacks.RelativeAmple.IsRelativelyAmple D.over.hom L) (Φ : ModuleDatum D L)
    (y₀ : chart D c) : ∃ T₂ : (chart D c).Opens, y₀ ∈ T₂ ∧ T₂.toScheme.IsQuasiAffine ∧
      ∀ z : chartPair D c, chartAction D c z ∈ T₂ ↔ pullback.fst _ (c ≫ g) z ∈ T₂ := by
  have hqc : QuasiCompact D.over.hom := hL.1
  have hsep : IsSeparated D.over.hom := Scheme.Modules.IsRelativelyAmple.isSeparated hL
  have sq := isPullback_chartPair D i q hq
  have hL₂ : IsInvertibleModule (chart D c)
      ((Scheme.Modules.pullback (pullback.fst D.over.hom c)).obj L) :=
    Stacks.InvertiblePullback.isInvertibleModule_pullback _ L
  obtain ⟨κ, hκ⟩ := exists_isCocycle_chart D (c := c) L Φ
  have hπqc : CompactSpace (chart D c) :=
    QuasiCompact.compactSpace_of_compactSpace (pullback.snd D.over.hom c)
  have hπqs : QuasiSeparatedSpace (chart D c) :=
    quasiSeparatedSpace_of_quasiSeparated (pullback.snd D.over.hom c)
  have hraff : IsAffineHom (pullback.fst _ (c ≫ g) : chartPair D c ⟶ _) :=
    MorphismProperty.of_isPullback sq.flip inferInstance
  have : CompactSpace (chartPair D c) :=
    QuasiCompact.compactSpace_of_compactSpace (pullback.fst _ (c ≫ g) : chartPair D c ⟶ _)
  have : QuasiSeparatedSpace (chartPair D c) :=
    quasiSeparatedSpace_of_quasiSeparated (pullback.fst _ (c ≫ g) : chartPair D c ⟶ _)
  exact exists_invariant_chart_aux D i q hq L hL y₀ κ hκ

end Affine

/-- Let `X'` be a scheme over `S'` with a descent datum and `L` a module on `X'` which is ample
relative to `S'`, with a compatible descent datum. Then every point of `X'` has a stable open
neighbourhood which is ind-quasi-affine over `S'`. -/
theorem exists_isTransitionInvariant_isIndQuasiAffineHom [Flat g] [QuasiCompact g]
    (L : D.over.left.Modules) [IsInvertibleModule D.over.left L]
    (hL : Stacks.RelativeAmple.IsRelativelyAmple D.over.hom L) (Φ : ModuleDatum D L)
    (x : D.over.left) : ∃ T : D.over.left.Opens, D.IsTransitionInvariant T ∧ x ∈ T ∧
      IsIndQuasiAffineHom (T.ι ≫ D.over.hom) := by
  obtain ⟨W, hW, hxW, -⟩ := AlgebraicGeometry.exists_isAffineOpen_mem_and_subset
    (X := S) (x := (D.over.hom ≫ g) x) (U := ⊤) trivial
  have : IsAffine W := hW
  obtain ⟨S₂, hS₂, c₀, hc₀, hc₀f, hc₀p⟩ := exists_affine_chart (g := g) hW
  obtain ⟨c, hc⟩ : ∃ c : S₂ ⟶ S', c = c₀ ≫ (g ⁻¹ᵁ W).ι := ⟨_, rfl⟩
  obtain ⟨q, hq'⟩ : ∃ q : S₂ ⟶ W, q = c₀ ≫ (g ∣_ W) := ⟨_, rfl⟩
  have hqflat : Flat q := by
    rw [hq']
    infer_instance
  have hcopen : UniversallyOpen c := by
    rw [hc]
    infer_instance
  have hq : q ≫ W.ι = c ≫ g := by simp [hq', hc, morphismRestrict_ι]
  have hrange : ∀ s' : S', g s' ∈ W → ∃ s, c s = s' := fun s' hs' => by
    obtain ⟨s, hs⟩ := c₀.surjective ⟨s', hs'⟩
    exact ⟨s, by simp [hc, hs]⟩
  -- the invariant open of the chart
  obtain ⟨s, hs⟩ := hrange (D.over.hom x) hxW
  obtain ⟨y₀, hy₀, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := D.over.hom) (g := c) x s
    hs.symm
  obtain ⟨T₂, hy₀T, hT₂, hinv⟩ := exists_invariant_chart D W.ι q hq L hL Φ y₀
  -- its image in `X'`
  let T : D.over.left.Opens :=
    ⟨pullback.fst D.over.hom c '' (T₂ : Set (chart D c)),
      (pullback.fst D.over.hom c).isOpenMap _ T₂.isOpen⟩
  have hT : pullback.fst D.over.hom c ⁻¹ᵁ T = T₂ := by
    ext y
    constructor
    · rintro ⟨y', hy', h⟩
      obtain ⟨z, hz, hz'⟩ := exists_chartPair_of_fst_eq D c h
      rw [← hz']
      exact (hinv z).mpr (by rwa [hz])
    · exact fun hy => ⟨y, hy, rfl⟩
  have hTW : ∀ {v}, v ∈ T → (D.over.hom ≫ g) v ∈ W := by
    rintro _ ⟨y, -, rfl⟩
    rw [← Scheme.Hom.comp_apply, fst_comp_eq D W.ι q hq, Scheme.Hom.comp_apply]
    exact ((pullback.snd D.over.hom c ≫ q) y).property
  have hsnd : ∀ t, g (pullback.snd (D.over.hom ≫ g) g t) =
      (D.over.hom ≫ g) (pullback.fst (D.over.hom ≫ g) g t) := fun t => by
    rw [← Scheme.Hom.comp_apply, ← pullback.condition, Scheme.Hom.comp_apply]
  have hact : ∀ t, (D.over.hom ≫ g) (action D t) =
      (D.over.hom ≫ g) (pullback.fst (D.over.hom ≫ g) g t) := fun t => by
    rw [← hsnd, ← Scheme.Hom.comp_apply, ← Category.assoc, action_comp_hom, Scheme.Hom.comp_apply]
  refine ⟨T, isTransitionInvariant_of_preimage_eq D fun t => ?_, ⟨y₀, hy₀T, hy₀⟩, ?_⟩
  · constructor
    · intro ht
      obtain ⟨s, hs⟩ := hrange (pullback.snd (D.over.hom ≫ g) g t) (by
        rw [hsnd]
        exact hTW ht)
      obtain ⟨y, hy, hyt⟩ := id ht
      obtain ⟨z, hz, hz'⟩ := exists_chartPair D c hyt hs
      refine ⟨chartAction D c z, (hinv z).mpr (by rwa [hz]), ?_⟩
      rw [← hz', ← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, chartAction_fst]
    · intro ht
      have hW' : (D.over.hom ≫ g) (pullback.fst (D.over.hom ≫ g) g t) ∈ W := by
        rw [← hact]
        exact hTW ht
      obtain ⟨s, hs⟩ := hrange (pullback.snd (D.over.hom ≫ g) g t) (by rwa [hsnd])
      obtain ⟨s', hs'⟩ := hrange (D.over.hom (pullback.fst (D.over.hom ≫ g) g t)) hW'
      obtain ⟨y, hy, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := D.over.hom) (g := c) _ s'
        hs'.symm
      obtain ⟨z, hz, hz'⟩ := exists_chartPair D c hy hs
      have h₁ : pullback.fst D.over.hom c (chartAction D c z) = action D t := by
        rw [← hz', ← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, chartAction_fst]
      have h₂ : chartAction D c z ∈ T₂ := by
        rw [← hT]
        change pullback.fst D.over.hom c (chartAction D c z) ∈ T
        rwa [h₁]
      exact ⟨y, by rw [← hz]; exact (hinv z).mp h₂, hy⟩
  · have hle : Set.range (T.ι ≫ D.over.hom) ⊆ Set.range (g ⁻¹ᵁ W).ι := by
      rintro _ ⟨v, rfl⟩
      rw [Scheme.Opens.range_ι]
      exact hTW v.property
    obtain ⟨j, hj⟩ : ∃ j : T.toScheme ⟶ (g ⁻¹ᵁ W).toScheme, j ≫ (g ⁻¹ᵁ W).ι = T.ι ≫ D.over.hom :=
      ⟨IsOpenImmersion.lift (g ⁻¹ᵁ W).ι _ hle, IsOpenImmersion.lift_fac _ _ _⟩
    have hsqT := (isPullback_morphismRestrict (pullback.fst D.over.hom c) T).paste_vert
      (IsPullback.of_hasPullback D.over.hom c)
    have hsqj := isPullback_of_mono (g ⁻¹ᵁ W).ι hj hc.symm hsqT
    have hiqa : IsIndQuasiAffine T₂.toScheme := ⟨fun U hU => by
      have : CompactSpace U := isCompact_iff_compactSpace.mp hU
      exact Scheme.IsQuasiAffine.of_isImmersion U.ι⟩
    have hqa : IsIndQuasiAffineHom
        ((pullback.fst D.over.hom c ⁻¹ᵁ T).ι ≫ pullback.snd D.over.hom c) := by
      rw [hT]
      exact isIndQuasiAffineHom_of_isIndQuasiAffine_source _
    have hcov : Presieve.singleton c₀ ∈ Scheme.fpqcPrecoverage (g ⁻¹ᵁ W).toScheme :=
      Scheme.fppfPrecoverage_le_fpqcPrecoverage _
        ((Scheme.singleton_mem_precoverage_iff _ _).mpr ⟨hc₀.surj, hc₀f, hc₀p⟩)
    have hjqa : IsIndQuasiAffineHom j :=
      MorphismProperty.IsLocalAtTarget.of_forall_pullbackSnd (P := @IsIndQuasiAffineHom) hcov (by
        rintro U f' inst ⟨⟩
        rw [← hsqj.isoPullback_inv_snd]
        infer_instance)
    rw [← hj]
    infer_instance

/-- vuys5SNs2eQ-18281 (5:04:41) [prop] Let `g : S' ⟶ S` be faithfully flat and quasi-compact, `X'`
a scheme over `S'` with a descent datum relative to `g`, and `L'` an invertible module on `X'`,
ample relative to `S'`, with a compatible descent datum. Then the descent datum on `X'` is
effective. -/
@[buffalo "vuys5SNs2eQ-18281"]
theorem prop_18281 [Flat g] [Surjective g] [QuasiCompact g]
    (L : D.over.left.Modules) [IsInvertibleModule D.over.left L]
    (hL : Stacks.RelativeAmple.IsRelativelyAmple D.over.hom L) (Φ : ModuleDatum D L) :
    DescentData.IsEffective D := by
  refine (prop_16640 D).1.mp fun v => ?_
  obtain ⟨T, hT, hv, h⟩ := exists_isTransitionInvariant_isIndQuasiAffineHom D L hL Φ v
  exact ⟨T, hT, hv, DescentDatum.isEffective_of_isIndQuasiAffineHom_of_quasiCompact _ h⟩

end Main

end Buffalo.AG.Part09

end
