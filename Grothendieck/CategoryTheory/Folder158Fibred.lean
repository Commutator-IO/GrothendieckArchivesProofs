/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.CategoryTheory.FiberedCategory.Fibered
public import Mathlib.CategoryTheory.FiberedCategory.Fiber
public import Mathlib.CategoryTheory.Limits.Shapes.Terminal
public import Mathlib.CategoryTheory.Limits.Preorder
import Grothendieck.Attr

/-!
# Folder 158, p. 14: Lemme 1 on limits in a fibred category

Issue #414, step 1. Page 14 states Lemme 1: for `C → B` « fibré » (the next word is
illegible in the transcription) and `I` such that limits of type `I` exist in `B` and in the
fibres `C_b`, they exist in `C` and `C → B` commutes with them.

The modern reading (`158.modern.tex`, §2.3) restates it for an arbitrary fibred category and
calls it correct. For an arbitrary fibred category the conclusion needs one more condition:
the inverse-image functors `f* : C_S → C_R` must commute with limits of type `I`. The
illegible word after « fibré » may be where the page puts such a condition, and nothing here
says the page is wrong. This file proves:

* `lemma1_counterexample`: without that condition the conclusion fails already for `I = ∅`
  (terminal objects): a fibred functor `p : C ⥤ B` between finite posets, `B` and both fibres
  with a terminal object, `C` without one;
* `lemma1_isLimit`: the lemma with the condition, for any fibred category and any `I`: a cone
  over `F : I ⥤ C` lying over a limit cone of `F ⋙ p`, whose inverse images along every
  `g : R ⟶ lim (F ⋙ p)` are limit cones in the fibres (`HasLimitInverseImages`), is a limit
  cone in `C`.

## References

* A. Grothendieck, Folder 158, p. 14 (reading `transcripts/158/158.modern.tex`, §2.3).
-/

@[expose] public section

namespace Grothendieck.Folder158

open CategoryTheory Limits Functor

/-! ## The counterexample -/

/-- Three objects: `z` below everything, `t'` and `t` incomparable. -/
inductive Obj158 : Type
  | z | t' | t
  deriving DecidableEq

namespace Obj158

/-- `x ≤ y` iff `x = z` or `x = y`. -/
def leB : Obj158 → Obj158 → Bool
  | z, _ => true
  | t', t' => true
  | t, t => true
  | _, _ => false

instance : Preorder Obj158 where
  le x y := leB x y = true
  le_refl x := by cases x <;> rfl
  le_trans x y w := by cases x <;> cases y <;> cases w <;> decide

instance (x y : Obj158) : Decidable (x ≤ y) := inferInstanceAs (Decidable (leB x y = true))

/-- The projection: `z, t' ↦ false`, `t ↦ true`. -/
def proj : Obj158 → Bool
  | z => false
  | t' => false
  | t => true

theorem proj_monotone : Monotone proj := by
  intro x y h
  cases x <;> cases y <;> first | exact absurd h (by decide) | decide

end Obj158

open Obj158

/-- The functor `p : C ⥤ B`, `C = {z ≤ t', z ≤ t}`, `B = {false ≤ true}`. -/
def p158 : Obj158 ⥤ Bool := proj_monotone.functor

/-- Between thin categories, `φ` lifts `f` as soon as the ends match. -/
theorem p158_isHomLift {R S : Bool} {a b : Obj158} (f : R ⟶ S) (φ : a ⟶ b)
    (ha : proj a = R) (hb : proj b = S) : p158.IsHomLift f φ :=
  IsHomLift.of_fac p158 f φ ha hb (Subsingleton.elim _ _)

/-- The domain of the cartesian lift of `R ⟶ p a`: `a` itself if it lies over `R`, else `z`. -/
def liftDom (a : Obj158) (R : Bool) : Obj158 := if proj a = R then a else z

theorem proj_liftDom {a : Obj158} {R : Bool} (h : R ≤ proj a) : proj (liftDom a R) = R := by
  revert h
  cases a <;> cases R <;> decide

theorem liftDom_le (a : Obj158) (R : Bool) : liftDom a R ≤ a := by
  cases a <;> cases R <;> decide

theorem le_liftDom {a a' : Obj158} {R : Bool} (hRa : R ≤ proj a) (h : a' ≤ a)
    (hR : proj a' ≤ R) : a' ≤ liftDom a R := by
  revert hRa h hR
  cases a <;> cases a' <;> cases R <;> decide

theorem p158_isFibered : p158.IsFibered := by
  refine IsFibered.of_exists_isStronglyCartesian fun a R f => ?_
  have hb : proj (liftDom a R) = R := proj_liftDom (leOfHom f)
  refine ⟨liftDom a R, homOfLE (liftDom_le a R), ?_⟩
  have := p158_isHomLift f (homOfLE (liftDom_le a R)) hb rfl
  refine ⟨fun {a'} g φ' _ => ?_⟩
  have hab' : a' ≤ liftDom a R := le_liftDom (leOfHom f) (leOfHom φ') (leOfHom g)
  exact ⟨homOfLE hab', ⟨p158_isHomLift g _ rfl hb, Subsingleton.elim _ _⟩,
    fun _ _ => Subsingleton.elim _ _⟩

/-- The terminal object of the fibre over `S`: `t'` over `false`, `t` over `true`. -/
def fibTop : Bool → Obj158
  | false => t'
  | true => t

theorem proj_fibTop (S : Bool) : proj (fibTop S) = S := by cases S <;> rfl

theorem le_fibTop {S : Bool} {y : Obj158} (hy : proj y = S) : y ≤ fibTop S := by
  revert hy
  cases y <;> cases S <;> decide

/-- The fibre over `S` has a terminal object (`t'` over `false`, `t` over `true`). -/
theorem p158_fiber_hasTerminal (S : Bool) : HasTerminal (p158.Fiber S) := by
  have hle : ∀ Y : p158.Fiber S, Y.val ≤ fibTop S := fun Y => le_fibTop Y.property
  have : ∀ Y : p158.Fiber S, p158.IsHomLift (𝟙 S) (homOfLE (hle Y)) := fun Y =>
    p158_isHomLift _ _ Y.property (proj_fibTop S)
  exact IsTerminal.hasTerminal (X := ⟨fibTop S, proj_fibTop S⟩) (IsTerminal.ofUniqueHom
    (fun Y => Fiber.homMk p158 S (homOfLE (hle Y))) fun _ _ => Fiber.hom_ext
      (Subsingleton.elim _ _))

/-- `C` has no terminal object. -/
theorem obj158_not_hasTerminal : ¬ HasTerminal Obj158 := by
  intro h
  have h₁ : t' ≤ ⊤_ Obj158 := leOfHom (terminal.from t')
  have h₂ : t ≤ ⊤_ Obj158 := leOfHom (terminal.from t)
  revert h₁ h₂
  cases ⊤_ Obj158 <;> decide

/-- **Lemme 1 needs the inverse images to commute with the limits** (p. 14): `p158` is a fibred
category, `B = {false ≤ true}` and both fibres have a terminal object (limits of type `I = ∅`),
and `C` has none. The inverse image along `false ≤ true` of the terminal object `t` of the fibre
over `true` is `z`, not terminal in the fibre over `false`. -/
@[montpellier "158, 14"]
theorem lemma1_counterexample :
    p158.IsFibered ∧ HasTerminal Bool ∧ (∀ S, HasTerminal (p158.Fiber S)) ∧
      ¬ HasTerminal Obj158 :=
  ⟨p158_isFibered, inferInstance, p158_fiber_hasTerminal, obj158_not_hasTerminal⟩

/-! ## The lemma when the inverse images commute with the limits -/

section Limit

variable {C B : Type*} [Category* C] [Category* B] (p : C ⥤ B) [p.IsFibered]
  {I : Type*} [Category* I] {F : I ⥤ C}

/-- A cone `τ` over `F : I ⥤ C` lying over a cone `s` of `F ⋙ p` has *limit inverse images* if,
for every `g : R ⟶ s.pt`, the inverse images along `g` of `τ` form a limit cone in the fibre
over `R`: given strongly cartesian `ψ : c ⟶ τ.pt` over `g` and `ψᵢ : cᵢ ⟶ F i` over `g ≫ sᵢ`,
every compatible family `yᵢ : Y ⟶ cᵢ` in the fibre factors uniquely through `c`. With `g = 𝟙`
it says that `τ.pt` is a limit in the fibre over `s.pt` of the inverse images of the `F i`. -/
def HasLimitInverseImages (s : Cone (F ⋙ p)) (τ : Cone F) : Prop :=
  ∀ {R : B} (g : R ⟶ s.pt) {c : C} (ψ : c ⟶ τ.pt) [p.IsStronglyCartesian g ψ]
    (cᵢ : I → C) (ψᵢ : ∀ i, cᵢ i ⟶ F.obj i) [∀ i, p.IsStronglyCartesian (g ≫ s.π.app i) (ψᵢ i)]
    {Y : C} (y : ∀ i, Y ⟶ cᵢ i) [∀ i, p.IsHomLift (𝟙 R) (y i)],
    (∀ {i j : I} (u : i ⟶ j), y i ≫ ψᵢ i ≫ F.map u = y j ≫ ψᵢ j) →
      ∃! t : Y ⟶ c, p.IsHomLift (𝟙 R) t ∧ ∀ i, t ≫ ψ ≫ τ.π.app i = y i ≫ ψᵢ i

/-- **Lemme 1** (p. 14), when the inverse images commute with the limits of type `I`: a cone `τ`
over `F : I ⥤ C` lying over a limit cone `s` of `F ⋙ p` in `B`, whose inverse images are limit
cones in the fibres, is a limit cone in `C`; so `p` takes this limit of `F` to the limit of
`F ⋙ p`. The `I = ∅` case of `lemma1_counterexample` shows that the condition cannot be
dropped. -/
@[montpellier "158, 14"]
noncomputable def lemma1_isLimit (s : Cone (F ⋙ p)) (hs : IsLimit s) (τ : Cone F)
    (hτ : p.obj τ.pt = s.pt) (hτi : ∀ i, p.IsHomLift (s.π.app i) (τ.π.app i))
    (hpres : HasLimitInverseImages p s τ) : IsLimit τ := by
  classical
  refine IsLimit.ofExistsUnique fun σ => ?_
  let R := p.obj σ.pt
  let g : R ⟶ s.pt := hs.lift (p.mapCone σ)
  have hg : ∀ i, g ≫ s.π.app i = p.map (σ.π.app i) := fun i => hs.fac (p.mapCone σ) i
  obtain ⟨c, ψ, hψ⟩ := IsPreFibered.exists_isCartesian p hτ g
  have hψᵢ : ∀ i, ∃ (cᵢ : C) (ψᵢ : cᵢ ⟶ F.obj i), p.IsCartesian (g ≫ s.π.app i) ψᵢ := fun i =>
    IsPreFibered.exists_isCartesian p rfl _
  choose cᵢ ψᵢ hψᵢ using hψᵢ
  have hx : ∀ i, p.IsHomLift (g ≫ s.π.app i) (σ.π.app i) := fun i => by
    rw [hg]
    infer_instance
  let y : ∀ i, σ.pt ⟶ cᵢ i := fun i => IsStronglyCartesian.map p (g ≫ s.π.app i) (ψᵢ i)
    (Category.id_comp _).symm (σ.π.app i)
  have hyl : ∀ i, p.IsHomLift (𝟙 R) (y i) := fun i => IsStronglyCartesian.map_isHomLift p
    (g ≫ s.π.app i) (ψᵢ i) (Category.id_comp _).symm (σ.π.app i)
  have hy : ∀ i, y i ≫ ψᵢ i = σ.π.app i := fun i => IsStronglyCartesian.fac p _ _ _ _
  have hcompat : ∀ {i j : I} (u : i ⟶ j), y i ≫ ψᵢ i ≫ F.map u = y j ≫ ψᵢ j := fun u => by
    rw [← Category.assoc, hy, hy, σ.w u]
  obtain ⟨t, ⟨-, ht⟩, huniq⟩ := hpres g ψ cᵢ ψᵢ y hcompat
  refine ⟨t ≫ ψ, fun i => by rw [Category.assoc, ht, hy], fun l hl => ?_⟩
  -- `l` lies over `g`, by the universal property of `s`
  have hlg : p.IsHomLift g l := by
    refine IsHomLift.of_fac p g l rfl hτ ?_
    refine hs.hom_ext fun i => ?_
    have h1 := IsHomLift.fac' p (s.π.app i) (τ.π.app i)
    rw [hg, ← hl i, Functor.map_comp, h1]
    simp
  let t' := IsStronglyCartesian.map p g ψ (Category.id_comp g).symm l
  have ht'l : p.IsHomLift (𝟙 R) t' :=
    IsStronglyCartesian.map_isHomLift p g ψ (Category.id_comp g).symm l
  have ht' : t' ≫ ψ = l := IsStronglyCartesian.fac p _ _ _ _
  have : t' = t := huniq t' ⟨ht'l, fun i => by rw [← Category.assoc, ht', hl i, hy]⟩
  rw [← ht', this]

end Limit

end Grothendieck.Folder158
