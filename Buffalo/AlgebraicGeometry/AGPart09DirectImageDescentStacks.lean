/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.AlgebraicGeometry.AGPart09PairDescentStacks
public import Buffalo.AlgebraicGeometry.AGPart08BaseChangeStacks
public import StacksFrontier.AlgebraicGeometry.Descent.FlatBaseChangeComparison
import Grothendieck.Attr

/-!
# Buffalo, algebraic geometry, part 09: descent data on direct images

Let `g : S' ⟶ S` be flat, `f' : X' ⟶ S'` a quasi-compact and quasi-separated morphism with a descent
datum on `X'` relative to `g`, and `L'` a quasi-coherent module on `X'` with a compatible descent
datum. Then the direct image `f'_*L'` has a canonical descent datum relative to `g`.

## Main definitions

* `Buffalo.AG.Part09.LiesOver`: compatibility of a morphism between inverse images of `E` with a
  morphism between inverse images of `L`, for a given `f^*E ⟶ L`.
* `Buffalo.AG.Part09.baseArrow`: the morphism `X' ×_S S' ⟶ S' ×_S S'`.

## Main results

* `Buffalo.AG.Part09.eq_of_liesOver`, `Buffalo.AG.Part09.exists_liesOver`: by flat base change, the
  morphisms `t₁^*f_*L ⟶ t₂^*f_*L` with `t₂` flat are given by the morphisms `x₁^*L ⟶ x₂^*L`.
* `Buffalo.AG.Part09.cocycle_of_liesOver`: the cocycle condition passes from `L` to `E`.
* `Buffalo.AG.Part09.prop_18554_scheme`: the descent datum on the direct image.

## Implementation notes

Flat base change applies only over flat `T ⟶ S'`. The cocycle condition is therefore proved first
over the triple product `S' ×_S S' ×_S S'`, whose projections are flat, and then over every `T` by
inverse image. The formal part is written for an arbitrary pseudofunctor with values in categories.

## References

* Buffalo lectures, algebraic geometry (1973)
* SGA 1, VIII, 7.8
* [Stacks Project, Tag 02KH](https://stacks.math.columbia.edu/tag/02KH)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat (pullHom)
open Buffalo.AG.Part08

universe u

namespace Buffalo.AG.Part09

section DirectImage

open Bicategory Pseudofunctor Pseudofunctor.LocallyDiscreteOpToCat

variable {C : Type*} [Category* C] {F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat}

theorem pullHom_comp {X₁ X₂ X₃ Y Y' : C} {M₁ : F.obj (.mk (op X₁))} {M₂ : F.obj (.mk (op X₂))}
    {M₃ : F.obj (.mk (op X₃))} {f₁ : Y ⟶ X₁} {f₂ : Y ⟶ X₂} {f₃ : Y ⟶ X₃}
    (φ : (F.map f₁.op.toLoc).toFunctor.obj M₁ ⟶ (F.map f₂.op.toLoc).toFunctor.obj M₂)
    (ψ : (F.map f₂.op.toLoc).toFunctor.obj M₂ ⟶ (F.map f₃.op.toLoc).toFunctor.obj M₃)
    (k : Y' ⟶ Y) (g₁ : Y' ⟶ X₁) (g₂ : Y' ⟶ X₂) (g₃ : Y' ⟶ X₃) (h₁ : k ≫ f₁ = g₁)
    (h₂ : k ≫ f₂ = g₂) (h₃ : k ≫ f₃ = g₃) :
    pullHom (φ ≫ ψ) k g₁ g₃ h₁ h₃ = pullHom φ k g₁ g₂ h₁ h₂ ≫ pullHom ψ k g₂ g₃ h₂ h₃ := by
  subst h₁ h₂ h₃
  simp [pullHom, ← reassoc_of% Cat.Hom₂.comp_app]

variable {X S : C} {f : X ⟶ S} {E : F.obj (.mk (op S))} {L : F.obj (.mk (op X))}

/-- For `c : f^*E ⟶ L` and `x : Z ⟶ X`, `y = x ≫ f`, the morphism `y^*E ≅ x^*f^*E ⟶ x^*L`
defined by `c`. -/
def aug (c : (F.map f.op.toLoc).toFunctor.obj E ⟶ L) {Z : C} (x : Z ⟶ X) (y : Z ⟶ S)
    (h : x ≫ f = y) :
    (F.map y.op.toLoc).toFunctor.obj E ⟶ (F.map x.op.toLoc).toFunctor.obj L :=
  (F.mapComp' f.op.toLoc x.op.toLoc y.op.toLoc (by aesop)).hom.toNatTrans.app E ≫
    (F.map x.op.toLoc).toFunctor.map c

theorem pullHom_aug (c : (F.map f.op.toLoc).toFunctor.obj E ⟶ L) {Z Z' : C} (x : Z ⟶ X)
    (y : Z ⟶ S) (h : x ≫ f = y) (k : Z' ⟶ Z) (x' : Z' ⟶ X) (y' : Z' ⟶ S) (hx : k ≫ x = x')
    (hy : k ≫ y = y') : pullHom (aug c x y h) k y' x' hy hx =
      aug c x' y' (by rw [← hx, ← hy, ← h, Category.assoc]) := by
  dsimp [pullHom, aug]
  rw [Functor.map_comp_assoc,
    F.mapComp'₀₂₃_hom_comp_mapComp'_hom_whiskerRight_app_assoc f.op.toLoc x.op.toLoc k.op.toLoc
      y.op.toLoc x'.op.toLoc y'.op.toLoc (by aesop) (by aesop) (by aesop)]
  simp [mapComp'_inv_naturality, ← reassoc_of% Cat.Hom₂.comp_app]

/-- Let `c : f^*E ⟶ L`, and let `m : Z ⟶ T`, `xᵢ : Z ⟶ X`, `tᵢ : T ⟶ S` with `m ≫ tᵢ = xᵢ ≫ f`.
A morphism `ρ : t₁^*E ⟶ t₂^*E` lies over `κ : x₁^*L ⟶ x₂^*L` if the inverse image of `ρ` on `Z` and
`κ` are compatible with the inverse images of `c`. -/
def LiesOver (c : (F.map f.op.toLoc).toFunctor.obj E ⟶ L) {T Z : C} {t₁ t₂ : T ⟶ S}
    {x₁ x₂ : Z ⟶ X} (m : Z ⟶ T) (h₁ : m ≫ t₁ = x₁ ≫ f) (h₂ : m ≫ t₂ = x₂ ≫ f)
    (ρ : (F.map t₁.op.toLoc).toFunctor.obj E ⟶ (F.map t₂.op.toLoc).toFunctor.obj E)
    (κ : (F.map x₁.op.toLoc).toFunctor.obj L ⟶ (F.map x₂.op.toLoc).toFunctor.obj L) : Prop :=
  pullHom ρ m (x₁ ≫ f) (x₂ ≫ f) h₁ h₂ ≫ aug c x₂ (x₂ ≫ f) rfl = aug c x₁ (x₁ ≫ f) rfl ≫ κ

variable {c : (F.map f.op.toLoc).toFunctor.obj E ⟶ L}

theorem LiesOver.comp {T Z : C} {t₁ t₂ t₃ : T ⟶ S} {x₁ x₂ x₃ : Z ⟶ X} {m : Z ⟶ T}
    {h₁ : m ≫ t₁ = x₁ ≫ f} {h₂ : m ≫ t₂ = x₂ ≫ f} {h₃ : m ≫ t₃ = x₃ ≫ f}
    {ρ : (F.map t₁.op.toLoc).toFunctor.obj E ⟶ (F.map t₂.op.toLoc).toFunctor.obj E}
    {ρ' : (F.map t₂.op.toLoc).toFunctor.obj E ⟶ (F.map t₃.op.toLoc).toFunctor.obj E}
    {κ : (F.map x₁.op.toLoc).toFunctor.obj L ⟶ (F.map x₂.op.toLoc).toFunctor.obj L}
    {κ' : (F.map x₂.op.toLoc).toFunctor.obj L ⟶ (F.map x₃.op.toLoc).toFunctor.obj L}
    (h : LiesOver c m h₁ h₂ ρ κ) (h' : LiesOver c m h₂ h₃ ρ' κ') :
    LiesOver c m h₁ h₃ (ρ ≫ ρ') (κ ≫ κ') := by
  unfold LiesOver at *
  rw [pullHom_comp ρ ρ' m _ _ _ h₁ h₂ h₃, Category.assoc, h', ← Category.assoc, h, Category.assoc]

theorem liesOver_id {T Z : C} {t : T ⟶ S} {x : Z ⟶ X} {m : Z ⟶ T} (h : m ≫ t = x ≫ f) :
    LiesOver c m h h (𝟙 _) (𝟙 _) := by
  have : pullHom (𝟙 ((F.map t.op.toLoc).toFunctor.obj E)) m (x ≫ f) (x ≫ f) h h = 𝟙 _ := by
    simp [pullHom, ← Cat.Hom₂.comp_app]
  unfold LiesOver
  rw [this, Category.id_comp, Category.comp_id]

theorem LiesOver.pull {T Z T' Z' : C} {t₁ t₂ : T ⟶ S} {x₁ x₂ : Z ⟶ X} {m : Z ⟶ T}
    {h₁ : m ≫ t₁ = x₁ ≫ f} {h₂ : m ≫ t₂ = x₂ ≫ f}
    {ρ : (F.map t₁.op.toLoc).toFunctor.obj E ⟶ (F.map t₂.op.toLoc).toFunctor.obj E}
    {κ : (F.map x₁.op.toLoc).toFunctor.obj L ⟶ (F.map x₂.op.toLoc).toFunctor.obj L}
    (h : LiesOver c m h₁ h₂ ρ κ) (j : T' ⟶ T) (k : Z' ⟶ Z) (m' : Z' ⟶ T') (hm : m' ≫ j = k ≫ m)
    {t₁' t₂' : T' ⟶ S} {x₁' x₂' : Z' ⟶ X} (ht₁ : j ≫ t₁ = t₁') (ht₂ : j ≫ t₂ = t₂')
    (hx₁ : k ≫ x₁ = x₁') (hx₂ : k ≫ x₂ = x₂') :
    LiesOver c m' (by rw [← ht₁, ← hx₁, reassoc_of% hm, h₁, Category.assoc])
      (by rw [← ht₂, ← hx₂, reassoc_of% hm, h₂, Category.assoc])
      (pullHom ρ j t₁' t₂' ht₁ ht₂) (pullHom κ k x₁' x₂' hx₁ hx₂) := by
  have e := congrArg (fun φ => pullHom φ k (x₁' ≫ f) x₂'
    (by rw [← hx₁, Category.assoc]) hx₂) h
  rw [pullHom_comp _ _ k (x₁' ≫ f) (x₂' ≫ f) x₂' (by rw [← hx₁, Category.assoc])
      (by rw [← hx₂, Category.assoc]) hx₂,
    pullHom_comp _ _ k (x₁' ≫ f) x₁' x₂' (by rw [← hx₁, Category.assoc]) hx₁ hx₂,
    pullHom_aug c x₂ _ rfl k x₂' (x₂' ≫ f) hx₂ (by rw [← hx₂, Category.assoc]),
    pullHom_aug c x₁ _ rfl k x₁' (x₁' ≫ f) hx₁ (by rw [← hx₁, Category.assoc]),
    pullHom_pullHom] at e
  unfold LiesOver
  rw [← e, pullHom_pullHom]
  congr 2


section Transfer

variable {S₀ R S₂ : C} {act pr : R ⟶ X} {π : R ⟶ S₂} {p₁ p₂ : S₂ ⟶ S} {g : S ⟶ S₀}

/-- Descent of the cocycle condition from `L` to `E`, for a pseudofunctor: `R` is the source of the
two morphisms `act`, `pr` to `X`, seen as arrows, and `S₂` is `S ×_{S₀} S`. The hypothesis `hu` is
that a morphism between inverse images of `E` is determined by the morphism over which it lies, for
a class `P` of morphisms `T ⟶ S`. -/
theorem cocycle_of_liesOver [HasPullbacks C] (P : MorphismProperty C) [P.IsStableUnderBaseChange]
    [P.IsStableUnderComposition] (hp₂ : P p₂) (sq : IsPullback pr π f p₂)
    (sqS : IsPullback p₁ p₂ g g) (hact : act ≫ f = π ≫ p₁)
    (hac : ∀ {T : C} {a₁₂ a₂₃ a₁₃ : T ⟶ R}, a₁₂ ≫ pr = a₂₃ ≫ act → a₁₃ ≫ pr = a₂₃ ≫ pr →
      a₁₂ ≫ π ≫ p₁ = a₁₃ ≫ π ≫ p₁ → a₁₂ ≫ act = a₁₃ ≫ act)
    (hu : ∀ {T Z : C} {t₁ t₂ : T ⟶ S} {x₁ x₂ : Z ⟶ X} {m : Z ⟶ T} (h₁ : m ≫ t₁ = x₁ ≫ f)
      (h₂ : m ≫ t₂ = x₂ ≫ f)
      (ρ ρ' : (F.map t₁.op.toLoc).toFunctor.obj E ⟶ (F.map t₂.op.toLoc).toFunctor.obj E)
      (κ : (F.map x₁.op.toLoc).toFunctor.obj L ⟶ (F.map x₂.op.toLoc).toFunctor.obj L),
      IsPullback x₂ m f t₂ → P t₂ → LiesOver c m h₁ h₂ ρ κ → LiesOver c m h₁ h₂ ρ' κ → ρ = ρ')
    {ρ : (F.map p₁.op.toLoc).toFunctor.obj E ⟶ (F.map p₂.op.toLoc).toFunctor.obj E}
    {κ : (F.map act.op.toLoc).toFunctor.obj L ⟶ (F.map pr.op.toLoc).toFunctor.obj L}
    (hκ : ∀ {T : C} (a₁₂ a₂₃ a₁₃ : T ⟶ R) (t₁ t₂ t₃ : T ⟶ X)
      (h₁₂₁ : a₁₂ ≫ act = t₁) (h₁₂₂ : a₁₂ ≫ pr = t₂) (h₂₃₁ : a₂₃ ≫ act = t₂)
      (h₂₃₂ : a₂₃ ≫ pr = t₃) (h₁₃₁ : a₁₃ ≫ act = t₁) (h₁₃₂ : a₁₃ ≫ pr = t₃),
      pullHom κ a₁₂ t₁ t₂ h₁₂₁ h₁₂₂ ≫ pullHom κ a₂₃ t₂ t₃ h₂₃₁ h₂₃₂ =
        pullHom κ a₁₃ t₁ t₃ h₁₃₁ h₁₃₂)
    (h : LiesOver c π hact.symm sq.w.symm ρ κ) {T : C} (b₁₂ b₂₃ b₁₃ : T ⟶ S₂) (t₁ t₂ t₃ : T ⟶ S)
    (h₁₂₁ : b₁₂ ≫ p₁ = t₁) (h₁₂₂ : b₁₂ ≫ p₂ = t₂) (h₂₃₁ : b₂₃ ≫ p₁ = t₂)
    (h₂₃₂ : b₂₃ ≫ p₂ = t₃) (h₁₃₁ : b₁₃ ≫ p₁ = t₁) (h₁₃₂ : b₁₃ ≫ p₂ = t₃) :
    pullHom ρ b₁₂ t₁ t₂ h₁₂₁ h₁₂₂ ≫ pullHom ρ b₂₃ t₂ t₃ h₂₃₁ h₂₃₂ =
      pullHom ρ b₁₃ t₁ t₃ h₁₃₁ h₁₃₂ := by
  -- the case where `t₃` is in the class `P`
  have key : ∀ {T : C} (b₁₂ b₂₃ b₁₃ : T ⟶ S₂) (t₁ t₂ t₃ : T ⟶ S)
      (h₁₂₁ : b₁₂ ≫ p₁ = t₁) (h₁₂₂ : b₁₂ ≫ p₂ = t₂) (h₂₃₁ : b₂₃ ≫ p₁ = t₂)
      (h₂₃₂ : b₂₃ ≫ p₂ = t₃) (h₁₃₁ : b₁₃ ≫ p₁ = t₁) (h₁₃₂ : b₁₃ ≫ p₂ = t₃), P t₃ →
      pullHom ρ b₁₂ t₁ t₂ h₁₂₁ h₁₂₂ ≫ pullHom ρ b₂₃ t₂ t₃ h₂₃₁ h₂₃₂ =
        pullHom ρ b₁₃ t₁ t₃ h₁₃₁ h₁₃₂ := by
    intro T b₁₂ b₂₃ b₁₃ t₁ t₂ t₃ h₁₂₁ h₁₂₂ h₂₃₁ h₂₃₂ h₁₃₁ h₁₃₂ ht
    obtain ⟨Z, x₃, m, sqZ⟩ : ∃ (Z : C) (x : Z ⟶ X) (m : Z ⟶ T), IsPullback x m f t₃ :=
      ⟨_, _, _, IsPullback.of_hasPullback _ _⟩
    obtain ⟨a₂₃, ha₂₃, ha₂₃'⟩ : ∃ a : Z ⟶ R, a ≫ pr = x₃ ∧ a ≫ π = m ≫ b₂₃ :=
      ⟨sq.lift x₃ (m ≫ b₂₃) (by rw [Category.assoc, h₂₃₂, sqZ.w]), sq.lift_fst _ _ _,
        sq.lift_snd _ _ _⟩
    obtain ⟨a₁₃, ha₁₃, ha₁₃'⟩ : ∃ a : Z ⟶ R, a ≫ pr = x₃ ∧ a ≫ π = m ≫ b₁₃ :=
      ⟨sq.lift x₃ (m ≫ b₁₃) (by rw [Category.assoc, h₁₃₂, sqZ.w]), sq.lift_fst _ _ _,
        sq.lift_snd _ _ _⟩
    obtain ⟨a₁₂, ha₁₂, ha₁₂'⟩ : ∃ a : Z ⟶ R, a ≫ pr = a₂₃ ≫ act ∧ a ≫ π = m ≫ b₁₂ :=
      ⟨sq.lift (a₂₃ ≫ act) (m ≫ b₁₂) (by
          rw [Category.assoc, hact, reassoc_of% ha₂₃', h₂₃₁, Category.assoc, h₁₂₂]),
        sq.lift_fst _ _ _, sq.lift_snd _ _ _⟩
    have hx : a₁₂ ≫ act = a₁₃ ≫ act := hac ha₁₂ (ha₁₃.trans ha₂₃.symm) (by
      rw [reassoc_of% ha₁₂', reassoc_of% ha₁₃', h₁₂₁, h₁₃₁])
    have l₁₂ := h.pull b₁₂ a₁₂ m ha₁₂'.symm h₁₂₁ h₁₂₂ hx ha₁₂
    have l₂₃ := h.pull b₂₃ a₂₃ m ha₂₃'.symm h₂₃₁ h₂₃₂ rfl ha₂₃
    have l₁₃ := h.pull b₁₃ a₁₃ m ha₁₃'.symm h₁₃₁ h₁₃₂ rfl ha₁₃
    have l := l₁₂.comp l₂₃
    rw [hκ a₁₂ a₂₃ a₁₃ _ _ _ hx ha₁₂ rfl ha₂₃ rfl ha₁₃] at l
    exact hu _ _ _ _ _ sqZ ht l l₁₃
  -- the general case, by inverse image from `S ×_{S₀} S ×_{S₀} S`
  have hP : P (pullback.snd p₂ p₁ ≫ p₂) :=
    P.comp_mem _ _ (P.pullback_snd _ _ hp₂) hp₂
  have hc : pullback.fst p₂ p₁ ≫ p₂ = pullback.snd p₂ p₁ ≫ p₁ := pullback.condition
  obtain ⟨u₁₃, hu₁, hu₂⟩ : ∃ u : pullback p₂ p₁ ⟶ S₂, u ≫ p₁ = pullback.fst p₂ p₁ ≫ p₁ ∧
      u ≫ p₂ = pullback.snd p₂ p₁ ≫ p₂ :=
    ⟨sqS.lift _ _ (by
        rw [Category.assoc, sqS.w, reassoc_of% hc, sqS.w, Category.assoc]),
      sqS.lift_fst _ _ _, sqS.lift_snd _ _ _⟩
  have e := key (pullback.fst p₂ p₁) (pullback.snd p₂ p₁) u₁₃ _ _ _ rfl hc rfl rfl hu₁ hu₂ hP
  obtain ⟨j, hj₁, hj₂⟩ : ∃ j : T ⟶ pullback p₂ p₁, j ≫ pullback.fst p₂ p₁ = b₁₂ ∧
      j ≫ pullback.snd p₂ p₁ = b₂₃ :=
    ⟨pullback.lift b₁₂ b₂₃ (h₁₂₂.trans h₂₃₁.symm), pullback.lift_fst _ _ _,
      pullback.lift_snd _ _ _⟩
  have hj₃ : j ≫ u₁₃ = b₁₃ := sqS.hom_ext
    (by rw [Category.assoc, hu₁, reassoc_of% hj₁, h₁₂₁, h₁₃₁])
    (by rw [Category.assoc, hu₂, reassoc_of% hj₂, h₂₃₂, h₁₃₂])
  have e' := congrArg (fun φ => pullHom φ j t₁ t₃ (by rw [reassoc_of% hj₁, h₁₂₁])
    (by rw [reassoc_of% hj₂, h₂₃₂])) e
  rw [pullHom_comp _ _ j t₁ t₂ t₃ _ (by rw [reassoc_of% hj₂, h₂₃₁]) _, pullHom_pullHom,
    pullHom_pullHom, pullHom_pullHom] at e'
  subst hj₁ hj₂ hj₃
  exact e'

/-- An idempotent isomorphism is the identity; used for the inverse images on the diagonal. -/
theorem eq_id_of_comp_self {A : Type*} [Category* A] {a : A} (e : a ⟶ a) [IsIso e]
    (h : e ≫ e = e) : e = 𝟙 a := by
  rwa [← cancel_epi e, Category.comp_id]

/-- A morphism on `S ×_{S₀} S` with the cocycle condition, whose inverse image on the diagonal is
the identity, is an isomorphism. -/
theorem isIso_of_cocycle (sqS : IsPullback p₁ p₂ g g)
    {ρ : (F.map p₁.op.toLoc).toFunctor.obj E ⟶ (F.map p₂.op.toLoc).toFunctor.obj E}
    (hρ : ∀ {T : C} (b₁₂ b₂₃ b₁₃ : T ⟶ S₂) (t₁ t₂ t₃ : T ⟶ S)
      (h₁₂₁ : b₁₂ ≫ p₁ = t₁) (h₁₂₂ : b₁₂ ≫ p₂ = t₂) (h₂₃₁ : b₂₃ ≫ p₁ = t₂)
      (h₂₃₂ : b₂₃ ≫ p₂ = t₃) (h₁₃₁ : b₁₃ ≫ p₁ = t₁) (h₁₃₂ : b₁₃ ≫ p₂ = t₃),
      pullHom ρ b₁₂ t₁ t₂ h₁₂₁ h₁₂₂ ≫ pullHom ρ b₂₃ t₂ t₃ h₂₃₁ h₂₃₂ =
        pullHom ρ b₁₃ t₁ t₃ h₁₃₁ h₁₃₂)
    (δ : S ⟶ S₂) (h₁ : δ ≫ p₁ = 𝟙 S) (h₂ : δ ≫ p₂ = 𝟙 S)
    (hδ : pullHom ρ δ (𝟙 S) (𝟙 S) h₁ h₂ = 𝟙 _) : IsIso ρ := by
  obtain ⟨σ, hσ₁, hσ₂⟩ : ∃ σ : S₂ ⟶ S₂, σ ≫ p₁ = p₂ ∧ σ ≫ p₂ = p₁ :=
    ⟨sqS.lift _ _ sqS.w.symm, sqS.lift_fst _ _ _, sqS.lift_snd _ _ _⟩
  have hid : ∀ (t : S₂ ⟶ S) (h₁' : (t ≫ δ) ≫ p₁ = t) (h₂' : (t ≫ δ) ≫ p₂ = t),
      pullHom ρ (t ≫ δ) t t h₁' h₂' = 𝟙 _ := by
    intro t h₁' h₂'
    have e := congrArg (fun φ => pullHom φ t t t (Category.comp_id t) (Category.comp_id t)) hδ
    rw [pullHom_pullHom] at e
    refine e.trans ?_
    simp [pullHom, ← Cat.Hom₂.comp_app]
  have hρ' : pullHom ρ (𝟙 S₂) p₁ p₂ (Category.id_comp _) (Category.id_comp _) = ρ := pullHom_id _
  refine ⟨pullHom ρ σ p₂ p₁ hσ₁ hσ₂, ?_, ?_⟩
  · have e := hρ (𝟙 S₂) σ (p₁ ≫ δ) p₁ p₂ p₁ (Category.id_comp _) (Category.id_comp _) hσ₁ hσ₂
      (by simp [h₁]) (by simp [h₂])
    rwa [hρ', hid] at e
  · have e := hρ σ (𝟙 S₂) (p₂ ≫ δ) p₂ p₁ p₂ hσ₁ hσ₂ (Category.id_comp _) (Category.id_comp _)
      (by simp [h₁]) (by simp [h₂])
    rwa [hρ', hid] at e

/-- A morphism over an isomorphism with the cocycle condition is the identity on the diagonal. -/
theorem pullHom_diagonal_of_liesOver (P : MorphismProperty C) (hP : P (𝟙 S))
    {hw₁ : π ≫ p₁ = act ≫ f} {hw₂ : π ≫ p₂ = pr ≫ f}
    (hu : ∀ {T Z : C} {t₁ t₂ : T ⟶ S} {x₁ x₂ : Z ⟶ X} {m : Z ⟶ T} (h₁ : m ≫ t₁ = x₁ ≫ f)
      (h₂ : m ≫ t₂ = x₂ ≫ f)
      (ρ ρ' : (F.map t₁.op.toLoc).toFunctor.obj E ⟶ (F.map t₂.op.toLoc).toFunctor.obj E)
      (κ : (F.map x₁.op.toLoc).toFunctor.obj L ⟶ (F.map x₂.op.toLoc).toFunctor.obj L),
      IsPullback x₂ m f t₂ → P t₂ → LiesOver c m h₁ h₂ ρ κ → LiesOver c m h₁ h₂ ρ' κ → ρ = ρ')
    {ρ : (F.map p₁.op.toLoc).toFunctor.obj E ⟶ (F.map p₂.op.toLoc).toFunctor.obj E}
    (κ : (F.map act.op.toLoc).toFunctor.obj L ≅ (F.map pr.op.toLoc).toFunctor.obj L)
    (hκ : ∀ {T : C} (a₁₂ a₂₃ a₁₃ : T ⟶ R) (t₁ t₂ t₃ : T ⟶ X)
      (h₁₂₁ : a₁₂ ≫ act = t₁) (h₁₂₂ : a₁₂ ≫ pr = t₂) (h₂₃₁ : a₂₃ ≫ act = t₂)
      (h₂₃₂ : a₂₃ ≫ pr = t₃) (h₁₃₁ : a₁₃ ≫ act = t₁) (h₁₃₂ : a₁₃ ≫ pr = t₃),
      pullHom κ.hom a₁₂ t₁ t₂ h₁₂₁ h₁₂₂ ≫ pullHom κ.hom a₂₃ t₂ t₃ h₂₃₁ h₂₃₂ =
        pullHom κ.hom a₁₃ t₁ t₃ h₁₃₁ h₁₃₂)
    (h : LiesOver c π hw₁ hw₂ ρ κ.hom) (δ : S ⟶ S₂) (h₁ : δ ≫ p₁ = 𝟙 S) (h₂ : δ ≫ p₂ = 𝟙 S)
    (a : X ⟶ R) (ha₁ : a ≫ act = 𝟙 X) (ha₂ : a ≫ pr = 𝟙 X) (ha : a ≫ π = f ≫ δ) :
    pullHom ρ δ (𝟙 S) (𝟙 S) h₁ h₂ = 𝟙 _ := by
  have l := h.pull δ a f ha.symm h₁ h₂ ha₁ ha₂
  have := isIso_pullHom κ a _ _ ha₁ ha₂
  rw [eq_id_of_comp_self (pullHom κ.hom a (𝟙 X) (𝟙 X) ha₁ ha₂) (hκ _ _ _ _ _ _ _ _ _ _ _ _)] at l
  exact hu _ _ _ _ _ IsPullback.of_id_fst hP l (liesOver_id _)

end Transfer

end DirectImage

theorem mapComp'_inv_eq {S Z T : Scheme.{u}} (m : Z ⟶ T) (t : T ⟶ S) (y : Z ⟶ S) (h : m ≫ t = y) :
    (modulePullbackPseudofunctor.mapComp' t.op.toLoc m.op.toLoc y.op.toLoc
      (by rw [← h]; rfl)).inv.toNatTrans = (Scheme.Modules.pullbackComp m t).hom ≫
      (Scheme.Modules.pullbackCongr h).hom := by
  subst h
  change (modulePullbackPseudofunctor.mapComp' t.op.toLoc m.op.toLoc
    (t.op.toLoc ≫ m.op.toLoc) rfl).inv.toNatTrans = _
  rw [Pseudofunctor.mapComp'_eq_mapComp]
  exact (Category.comp_id _).symm

theorem mapComp'_hom_eq {S Z T : Scheme.{u}} (m : Z ⟶ T) (t : T ⟶ S) (y : Z ⟶ S) (h : m ≫ t = y) :
    (modulePullbackPseudofunctor.mapComp' t.op.toLoc m.op.toLoc y.op.toLoc
      (by rw [← h]; rfl)).hom.toNatTrans = (Scheme.Modules.pullbackCongr h).inv ≫
        (Scheme.Modules.pullbackComp m t).inv := by
  subst h
  change (modulePullbackPseudofunctor.mapComp' t.op.toLoc m.op.toLoc
    (t.op.toLoc ≫ m.op.toLoc) rfl).hom.toNatTrans = _
  rw [Pseudofunctor.mapComp'_eq_mapComp]
  exact (Category.id_comp _).symm

/-- The comparison of `m^*t^*` and `x^*f^*` by the pseudofunctor is that of the base change
morphism. -/
theorem mapComp'_square {X S Z T : Scheme.{u}} {f : X ⟶ S} {x : Z ⟶ X} {m : Z ⟶ T} {t : T ⟶ S}
    (w : x ≫ f = m ≫ t) (y : Z ⟶ S) (h₁ : x ≫ f = y) (h₂ : m ≫ t = y) :
    (modulePullbackPseudofunctor.mapComp' t.op.toLoc m.op.toLoc y.op.toLoc
        (by rw [← h₂]; rfl)).inv.toNatTrans ≫
      (modulePullbackPseudofunctor.mapComp' f.op.toLoc x.op.toLoc y.op.toLoc
        (by rw [← h₁]; rfl)).hom.toNatTrans =
      (Stacks.Modules.pullbackSquareIso f m t x w).hom := by
  refine (congrArg₂ (· ≫ ·) (mapComp'_inv_eq m t y h₂) (mapComp'_hom_eq x f y h₁)).trans ?_
  subst h₁
  change ((Scheme.Modules.pullbackComp m t).hom ≫ (Scheme.Modules.pullbackCongr h₂).hom) ≫
    𝟙 _ ≫ (Scheme.Modules.pullbackComp x f).inv = (Scheme.Modules.pullbackComp m t).hom ≫
      (Scheme.Modules.pullbackCongr w.symm).hom ≫ (Scheme.Modules.pullbackComp x f).inv
  rw [Category.id_comp, Category.assoc]
section DirectImage

variable {X S T Z : Scheme.{u}} {f : X ⟶ S} (L : X.Modules)

/-- The morphism `f^*f_*L ⟶ L`, in terms of the pseudofunctor. -/
def counit : (modulePullbackPseudofunctor.map f.op.toLoc).toFunctor.obj
    ((Scheme.Modules.pushforward f).obj L) ⟶ L :=
  (Scheme.Modules.pullbackPushforwardAdjunction f).counit.app L

variable {t₁ t₂ : T ⟶ S} {x₁ x₂ : Z ⟶ X} {m : Z ⟶ T}

theorem isIso_toNatTrans_app {A B : Cat} {G H : A ⟶ B} (e : G ≅ H) (M : A) :
    IsIso (e.hom.toNatTrans.app M) :=
  ((Cat.Hom.toNatIso e).app M).isIso_hom

theorem comp_inv_comp {A : Type*} [Category* A] {a b c : A} (x : a ⟶ c) (y : b ⟶ c) [IsIso y] :
    (x ≫ inv y) ≫ y = x := by
  rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]

theorem comp_eq_of_square {A : Type*} [Category* A] {o₁ o₂ o₃ o₄ o₅ o₆ q : A} {a : o₁ ⟶ o₂}
    {b : o₂ ⟶ o₃} {c : o₃ ⟶ o₄} {d : o₄ ⟶ o₅} {k : o₅ ⟶ o₆} {n : o₃ ⟶ q} {r : q ⟶ o₆}
    {z : o₂ ⟶ o₆} {s : o₃ ⟶ o₅} (e₁ : c ≫ d = s) (e₂ : n ≫ r = s ≫ k) (hz : z = (b ≫ n) ≫ r) :
    (a ≫ b ≫ c) ≫ d ≫ k = a ≫ z := by
  rw [hz, Category.assoc, Category.assoc, Category.assoc, e₂, ← e₁, Category.assoc]

/-- The composite in the definition of `LiesOver`, in terms of the base change morphism. -/
theorem pullHom_comp_aug_counit (h₁ : m ≫ t₁ = x₁ ≫ f) (h₂ : m ≫ t₂ = x₂ ≫ f)
    (ρ : (Scheme.Modules.pullback t₁).obj ((Scheme.Modules.pushforward f).obj L) ⟶
      (Scheme.Modules.pullback t₂).obj ((Scheme.Modules.pushforward f).obj L)) :
    Pseudofunctor.LocallyDiscreteOpToCat.pullHom (F := modulePullbackPseudofunctor) ρ m (x₁ ≫ f)
        (x₂ ≫ f) h₁ h₂ ≫ aug (F := modulePullbackPseudofunctor) (counit L) x₂ (x₂ ≫ f) rfl =
      (modulePullbackPseudofunctor.mapComp' t₁.op.toLoc m.op.toLoc (x₁ ≫ f).op.toLoc
        (by rw [← h₁]; rfl)).hom.toNatTrans.app ((Scheme.Modules.pushforward f).obj L) ≫
        ((Scheme.Modules.pullbackPushforwardAdjunction m).homEquiv _ _).symm
          (ρ ≫ (Stacks.AlgebraicGeometry.AffinePushforward.baseChangeNatTrans h₂.symm).app L) := by
  have e₁ := congrArg (fun α => α.app ((Scheme.Modules.pushforward f).obj L))
    (mapComp'_square h₂.symm (x₂ ≫ f) rfl h₂)
  have e₂ := Stacks.Modules.pullback_map_baseChangeNatTrans_app_comp_counit h₂.symm L
  have e₃ : ((Scheme.Modules.pullbackPushforwardAdjunction m).homEquiv _ _).symm
      (ρ ≫ (Stacks.AlgebraicGeometry.AffinePushforward.baseChangeNatTrans h₂.symm).app L) =
        ((Scheme.Modules.pullback m).map ρ ≫ (Scheme.Modules.pullback m).map
          ((Stacks.AlgebraicGeometry.AffinePushforward.baseChangeNatTrans h₂.symm).app L)) ≫
        (Scheme.Modules.pullbackPushforwardAdjunction m).counit.app _ := by
    rw [Adjunction.homEquiv_counit, Functor.map_comp]
  exact comp_eq_of_square e₁ e₂ e₃

variable [QuasiCompact f] [QuasiSeparated f] [L.IsQuasicoherent]

/-- By flat base change, a morphism `t₁^*f_*L ⟶ t₂^*f_*L` is determined by the morphism over which
it lies, when `t₂` is flat. -/
theorem eq_of_liesOver (h₁ : m ≫ t₁ = x₁ ≫ f) (h₂ : m ≫ t₂ = x₂ ≫ f) (sq : IsPullback x₂ m f t₂)
    (ht : Flat t₂) {ρ ρ' : (Scheme.Modules.pullback t₁).obj ((Scheme.Modules.pushforward f).obj L) ⟶
      (Scheme.Modules.pullback t₂).obj ((Scheme.Modules.pushforward f).obj L)}
    {κ : (Scheme.Modules.pullback x₁).obj L ⟶ (Scheme.Modules.pullback x₂).obj L}
    (h : LiesOver (F := modulePullbackPseudofunctor) (counit L) m h₁ h₂ ρ κ)
    (h' : LiesOver (F := modulePullbackPseudofunctor) (counit L) m h₁ h₂ ρ' κ) : ρ = ρ' := by
  have hb : IsIso ((Stacks.AlgebraicGeometry.AffinePushforward.baseChangeNatTrans h₂.symm).app L) :=
    Stacks.AlgebraicGeometry.FlatBaseChangeCohomology.isIso_baseChangeNatTrans_of_flat sq L
  have e := (pullHom_comp_aug_counit L h₁ h₂ ρ).symm.trans
    ((h.trans h'.symm).trans (pullHom_comp_aug_counit L h₁ h₂ ρ'))
  have := isIso_toNatTrans_app (modulePullbackPseudofunctor.mapComp' t₁.op.toLoc m.op.toLoc
    (x₁ ≫ f).op.toLoc (by rw [← h₁]; rfl)) ((Scheme.Modules.pushforward f).obj L)
  have e' := (cancel_epi _).mp e
  exact (cancel_mono _).mp (((Scheme.Modules.pullbackPushforwardAdjunction m).homEquiv _ _).symm
    |>.injective e')

/-- By flat base change, every morphism `x₁^*L ⟶ x₂^*L` lies under a morphism
`t₁^*f_*L ⟶ t₂^*f_*L`, when `t₂` is flat. -/
theorem exists_liesOver (h₁ : m ≫ t₁ = x₁ ≫ f) (h₂ : m ≫ t₂ = x₂ ≫ f) (sq : IsPullback x₂ m f t₂)
    (ht : Flat t₂) (κ : (Scheme.Modules.pullback x₁).obj L ⟶ (Scheme.Modules.pullback x₂).obj L) :
    ∃ ρ : (Scheme.Modules.pullback t₁).obj ((Scheme.Modules.pushforward f).obj L) ⟶
      (Scheme.Modules.pullback t₂).obj ((Scheme.Modules.pushforward f).obj L),
      LiesOver (F := modulePullbackPseudofunctor) (counit L) m h₁ h₂ ρ κ := by
  have hb : IsIso ((Stacks.AlgebraicGeometry.AffinePushforward.baseChangeNatTrans h₂.symm).app L) :=
    Stacks.AlgebraicGeometry.FlatBaseChangeCohomology.isIso_baseChangeNatTrans_of_flat sq L
  let a := (modulePullbackPseudofunctor.mapComp' t₁.op.toLoc m.op.toLoc (x₁ ≫ f).op.toLoc
    (by rw [← h₁]; rfl)).hom.toNatTrans.app ((Scheme.Modules.pushforward f).obj L)
  let b := aug (F := modulePullbackPseudofunctor) (counit L) x₁ (x₁ ≫ f) rfl ≫ κ
  have ha : IsIso a := isIso_toNatTrans_app _ _
  let β := (Stacks.AlgebraicGeometry.AffinePushforward.baseChangeNatTrans h₂.symm).app L
  let e := (Scheme.Modules.pullbackPushforwardAdjunction m).homEquiv
    ((Scheme.Modules.pullback t₁).obj ((Scheme.Modules.pushforward f).obj L))
    ((Scheme.Modules.pullback x₂).obj L)
  have h : (e (@inv _ _ _ _ a ha ≫ b) ≫ @inv _ _ _ _ β hb) ≫ β = e (@inv _ _ _ _ a ha ≫ b) :=
    comp_inv_comp _ β
  refine ⟨e (@inv _ _ _ _ a ha ≫ b) ≫ @inv _ _ _ _ β hb, ?_⟩
  refine (pullHom_comp_aug_counit L h₁ h₂ _).trans ?_
  refine (congrArg (fun z => a ≫ e.symm z) h).trans ?_
  refine (congrArg (a ≫ ·) (e.symm_apply_apply _)).trans ?_
  exact @IsIso.hom_inv_id_assoc _ _ _ _ a ha _ b

/-- Let `R` be the arrows of a groupoid acting on `X`, with source and target `act`, `pr`, over the
arrows `S₂ = S ×_{S₀} S`, for a flat `g : S ⟶ S₀`. A descent datum `κ : act^*L ≅ pr^*L` on `L`
defines a unique descent datum on `f_*L` under `κ`. -/
theorem existsUnique_isCocycle_directImage {S₀ R S₂ : Scheme.{u}} {act pr : R ⟶ X} {π : R ⟶ S₂}
    {p₁ p₂ : S₂ ⟶ S} {g : S ⟶ S₀} [Flat g] (sq : IsPullback pr π f p₂) (sqS : IsPullback p₁ p₂ g g)
    (hact : π ≫ p₁ = act ≫ f)
    (hac : ∀ {T : Scheme.{u}} {a₁₂ a₂₃ a₁₃ : T ⟶ R}, a₁₂ ≫ pr = a₂₃ ≫ act →
      a₁₃ ≫ pr = a₂₃ ≫ pr → a₁₂ ≫ π ≫ p₁ = a₁₃ ≫ π ≫ p₁ → a₁₂ ≫ act = a₁₃ ≫ act)
    (δ : S ⟶ S₂) (hδ₁ : δ ≫ p₁ = 𝟙 S) (hδ₂ : δ ≫ p₂ = 𝟙 S) (a : X ⟶ R) (ha₁ : a ≫ act = 𝟙 X)
    (ha₂ : a ≫ pr = 𝟙 X) (ha : a ≫ π = f ≫ δ)
    {κ : (Scheme.Modules.pullback act).obj L ≅ (Scheme.Modules.pullback pr).obj L}
    (hκ : IsCocycle κ) :
    ∃! ρ : (Scheme.Modules.pullback p₁).obj ((Scheme.Modules.pushforward f).obj L) ≅
        (Scheme.Modules.pullback p₂).obj ((Scheme.Modules.pushforward f).obj L),
      IsCocycle ρ ∧ LiesOver (F := modulePullbackPseudofunctor) (counit L) π hact sq.w.symm
        ρ.hom κ.hom := by
  have ht : Flat p₂ := MorphismProperty.of_isPullback sqS inferInstance
  obtain ⟨ρ, hρ⟩ := exists_liesOver L hact sq.w.symm sq ht κ.hom
  have hco := fun (T : Scheme.{u}) (b₁₂ b₂₃ b₁₃ : T ⟶ S₂) =>
    cocycle_of_liesOver (F := modulePullbackPseudofunctor) (c := counit L) @Flat ht sq sqS
      hact.symm hac (fun h₁ h₂ _ _ _ hsq ht h h' => eq_of_liesOver L h₁ h₂ hsq ht h h') hκ hρ
      b₁₂ b₂₃ b₁₃
  have hd := pullHom_diagonal_of_liesOver (F := modulePullbackPseudofunctor) (c := counit L) @Flat
    (inferInstanceAs (Flat (𝟙 S)))
    (fun h₁ h₂ _ _ _ hsq ht h h' => eq_of_liesOver L h₁ h₂ hsq ht h h') κ hκ hρ δ hδ₁ hδ₂ a
    ha₁ ha₂ ha
  have hiso : IsIso ρ := isIso_of_cocycle (F := modulePullbackPseudofunctor) sqS
    (fun {T} => hco T) δ hδ₁ hδ₂ hd
  exact ⟨@asIso _ _ _ _ ρ hiso, ⟨fun {T} => hco T, hρ⟩, fun ρ' hρ' =>
    Iso.ext (eq_of_liesOver L _ _ sq ht hρ'.2 hρ)⟩

end DirectImage

section Main

variable {S S' : Scheme.{u}} {g : S' ⟶ S} (D : DescentDatum g)

/-- The morphism `X' ×_S S' ⟶ S' ×_S S'` under the arrows of a descent datum on `X'`: it sends an
arrow from `x₁` to `x₂` to the pair of the images of `x₁` and `x₂`. -/
def baseArrow : pullback (D.over.hom ≫ g) g ⟶ pullback g g :=
  pullback.lift (action D ≫ D.over.hom) (pullback.fst (D.over.hom ≫ g) g ≫ D.over.hom)
    (by rw [action_comp_hom, Category.assoc, pullback.condition])

theorem baseArrow_fst : baseArrow D ≫ pullback.fst g g = action D ≫ D.over.hom :=
  pullback.lift_fst _ _ _

theorem baseArrow_snd : baseArrow D ≫ pullback.snd g g =
    pullback.fst (D.over.hom ≫ g) g ≫ D.over.hom :=
  pullback.lift_snd _ _ _

theorem isPullback_baseArrow : IsPullback (pullback.fst (D.over.hom ≫ g) g) (baseArrow D)
    D.over.hom (pullback.snd g g) := by
  refine (IsPullback.of_right ?_ (baseArrow_snd D) (IsPullback.of_hasPullback g g).flip.flip).flip
  rw [baseArrow_fst, action_comp_hom]
  exact (IsPullback.of_hasPullback (D.over.hom ≫ g) g).flip

/-- vuys5SNs2eQ-18554 (5:09:14) [prop] Let `g : S' ⟶ S` be flat, `X'` a scheme over `S'` with a
descent datum, with `f' : X' ⟶ S'` quasi-compact and quasi-separated, and `L'` a quasi-coherent
module on `X'` with a compatible descent datum. Then `E' = f'_*L'` has a unique descent datum
relative to `g` for which `f'^*E' ⟶ L'` is compatible with the descent data. -/
@[buffalo "vuys5SNs2eQ-18554"]
theorem prop_18554_scheme [Flat g] [QuasiCompact D.over.hom] [QuasiSeparated D.over.hom]
    (L : D.over.left.Modules) [L.IsQuasicoherent] (Φ : ModuleDatum D L) :
    ∃! ρ : (Scheme.Modules.pullback (pullback.fst g g)).obj
          ((Scheme.Modules.pushforward D.over.hom).obj L) ≅
        (Scheme.Modules.pullback (pullback.snd g g)).obj
          ((Scheme.Modules.pushforward D.over.hom).obj L),
      IsCocycle ρ ∧ LiesOver (F := modulePullbackPseudofunctor) (counit L) (baseArrow D)
        (baseArrow_fst D) (baseArrow_snd D) ρ.hom Φ.iso.hom := by
  have h₁ := lift_action_self D (𝟙 _) _ (Category.id_comp _)
  refine existsUnique_isCocycle_directImage L (isPullback_baseArrow D)
    (IsPullback.of_hasPullback g g) (baseArrow_fst D) (fun h₁ h₂ h₃ =>
      action_action D h₁ h₂ (by simpa only [baseArrow_fst, action_comp_hom] using h₃))
    (pullback.lift (𝟙 S') (𝟙 S') rfl) (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
    (pullback.lift (𝟙 _) D.over.hom (by rw [Category.id_comp])) h₁ (pullback.lift_fst _ _ _) ?_
    Φ.cocycle
  ext
  · rw [Category.assoc, baseArrow_fst, reassoc_of% h₁, Category.assoc, pullback.lift_fst,
      Category.comp_id]
  · rw [Category.assoc, baseArrow_snd, pullback.lift_fst_assoc, Category.assoc,
      pullback.lift_snd, Category.id_comp, Category.comp_id]

end Main

end Buffalo.AG.Part09
