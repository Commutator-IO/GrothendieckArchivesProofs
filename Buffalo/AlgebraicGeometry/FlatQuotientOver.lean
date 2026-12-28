/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected

/-!
# Quotients of schemes by a relation, for the fppf topology

Let `t s : R ⟶ X` be morphisms of schemes over `S`. A morphism `q : X ⟶ Y` over `S` is a *flat
quotient* of `X` by `R` when it is flat, surjective and locally of finite presentation and when
`R` is the fibre product `X ×_Y X`. Then `Y` represents the quotient of `X` by `R` in the category
of sheaves for the fppf topology, and, `q` being quasi-compact, for the fpqc topology.

* `IsFlatQuotient.comp_eq_iff`: two points of `X` have the same image in `Y` when they are
  equivalent;
* `IsFlatQuotient.exists_lift`: a point of `Y` comes locally, for the fppf topology, from a point
  of `X`;
* `IsFlatQuotient.exists_desc`: a morphism with source `X`, equal on equivalent points, factors
  through `Y`, in one way;
* `IsFlatQuotient.exists_action`: if `X = G` is a group and `R` is stable under left translations,
  then `G` acts on the left on `Y`, transitively for the fppf topology, and `q` commutes with
  the translations.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry

universe u

namespace Buffalo

variable {S : Scheme.{u}} {R X Y Z T : Over S}

/-- The morphism `q : X ⟶ Y` is flat, surjective and locally of finite presentation, and `R` is
the fibre product `X ×_Y X`: the scheme `Y` is the quotient of `X` by the relation `R`, in the
sense of sheaves for the fppf topology. -/
structure IsFlatQuotient (t s : R ⟶ X) (q : X ⟶ Y) : Prop where
  flat : Flat q.left
  lfp : LocallyOfFinitePresentation q.left
  surj : Surjective q.left
  isPullback : IsPullback t.left s.left q.left q.left

/-- A flat, surjective and quasi-compact morphism of schemes over `S` is an epimorphism. -/
theorem epi_of_flat (q : X ⟶ Y) [Flat q.left] [Surjective q.left] [QuasiCompact q.left] : Epi q :=
  Over.epi_of_epi_left q

/-- A morphism from `X` equal on the pairs of points which have the same image in `Y` factors
through `Y`, when `X ⟶ Y` is flat, surjective and quasi-compact. -/
theorem exists_desc_of_flat (q : X ⟶ Y) [Flat q.left] [Surjective q.left] [QuasiCompact q.left]
    (f : X ⟶ Z) (hf : ∀ (T : Over S) (a b : T ⟶ X), a ≫ q = b ≫ q → a ≫ f = b ≫ f) :
    ∃ g : Y ⟶ Z, q ≫ g = f := by
  have key : ∀ {W : Scheme.{u}} (g₁ g₂ : W ⟶ X.left), g₁ ≫ q.left = g₂ ≫ q.left →
      g₁ ≫ f.left = g₂ ≫ f.left := by
    intro W g₁ g₂ h
    let a : Over.mk (g₁ ≫ X.hom) ⟶ X := Over.homMk g₁
    let b : Over.mk (g₁ ≫ X.hom) ⟶ X := Over.homMk g₂ (by
      change g₂ ≫ X.hom = g₁ ≫ X.hom
      rw [← Over.w q, reassoc_of% h])
    exact congrArg CommaMorphism.left (hf _ a b (Over.OverMorphism.ext h))
  let g := EffectiveEpi.desc q.left f.left key
  have hg : q.left ≫ g = f.left := EffectiveEpi.fac q.left f.left key
  refine ⟨Over.homMk g ?_, Over.OverMorphism.ext hg⟩
  rw [← cancel_epi q.left, reassoc_of% hg, Over.w, Over.w]

namespace IsFlatQuotient

variable {t s : R ⟶ X} {q : X ⟶ Y}

/-- Two points of `X` have the same image in the quotient when they are equivalent. -/
theorem comp_eq_iff (h : IsFlatQuotient t s q) (a b : T ⟶ X) :
    a ≫ q = b ≫ q ↔ ∃ r : T ⟶ R, r ≫ t = a ∧ r ≫ s = b := by
  constructor
  · intro hab
    have hab' : a.left ≫ q.left = b.left ≫ q.left := congrArg CommaMorphism.left hab
    refine ⟨Over.homMk (h.isPullback.lift _ _ hab') ?_, Over.OverMorphism.ext ?_,
      Over.OverMorphism.ext ?_⟩
    · rw [← Over.w t, h.isPullback.lift_fst_assoc, Over.w]
    · exact h.isPullback.lift_fst _ _ hab'
    · exact h.isPullback.lift_snd _ _ hab'
  · rintro ⟨r, rfl, rfl⟩
    have : t ≫ q = s ≫ q := Over.OverMorphism.ext h.isPullback.w
    rw [Category.assoc, Category.assoc, this]

/-- **Points of the quotient.** A point of `Y` with values in `T` comes from a point of `X` with
values in a scheme `T'` which covers `T` for the fppf topology. -/
theorem exists_lift (h : IsFlatQuotient t s q) (y : T ⟶ Y) :
    ∃ (T' : Over S) (c : T' ⟶ T) (x : T' ⟶ X), x ≫ q = c ≫ y ∧ Flat c.left ∧
      Surjective c.left ∧ LocallyOfFinitePresentation c.left ∧
      (QuasiCompact q.left → QuasiCompact c.left) := by
  have := h.flat
  have := h.lfp
  have := h.surj
  let T' : Over S := Over.mk (pullback.snd q.left y.left ≫ T.hom)
  refine ⟨T', Over.homMk (pullback.snd q.left y.left), Over.homMk (pullback.fst q.left y.left) ?_,
    Over.OverMorphism.ext pullback.condition, ?_, ?_, ?_, fun _ ↦ ?_⟩
  · change _ = pullback.snd q.left y.left ≫ T.hom
    rw [← Over.w q, pullback.condition_assoc, Over.w]
  · exact inferInstanceAs (Flat (pullback.snd q.left y.left))
  · exact inferInstanceAs (Surjective (pullback.snd q.left y.left))
  · exact inferInstanceAs (LocallyOfFinitePresentation (pullback.snd q.left y.left))
  · exact inferInstanceAs (QuasiCompact (pullback.snd q.left y.left))

/-- **The universal property of the quotient.** -/
theorem exists_desc (h : IsFlatQuotient t s q) [QuasiCompact q.left] (f : X ⟶ Z)
    (hf : t ≫ f = s ≫ f) : ∃! g : Y ⟶ Z, q ≫ g = f := by
  have := h.flat
  have := h.surj
  obtain ⟨g, hg⟩ := exists_desc_of_flat q f fun T a b hab ↦ by
    obtain ⟨r, rfl, rfl⟩ := (h.comp_eq_iff a b).1 hab
    rw [Category.assoc, Category.assoc, hf]
  have := epi_of_flat q
  exact ⟨g, hg, fun g' hg' ↦ (cancel_epi q).1 (hg'.trans hg.symm)⟩

/-- Two morphisms with source `T` are equal when they are equal after every change of base by
which a given point of the quotient lifts. -/
theorem hom_ext (h : IsFlatQuotient t s q) [QuasiCompact q.left] (y : T ⟶ Y) {f g : T ⟶ Z}
    (hfg : ∀ (T' : Over S) (c : T' ⟶ T) (x : T' ⟶ X), x ≫ q = c ≫ y → c ≫ f = c ≫ g) : f = g := by
  obtain ⟨T', c, x, hx, h₁, h₂, -, h₃⟩ := h.exists_lift y
  have := h₃ inferInstance
  have := epi_of_flat c
  exact (cancel_epi c).1 (hfg T' c x hx)

/-- **The action on the quotient.** Let `G` be a group scheme over `S` and `q : G ⟶ Y` its
quotient by a relation `R` stable under left translations. There is one morphism `a : G × Y ⟶ Y`
such that `g • q(x) = q(g x)`. It is an action of `G` on the left on `Y`, and it is transitive in
the sense of sheaves for the fppf topology: two points of `Y` are locally conjugate. So `Y` is a
homogeneous space under `G`. -/
theorem exists_action {G : Over S} [GrpObj G] {t s : R ⟶ G} {q : G ⟶ Y}
    (h : IsFlatQuotient t s q) [QuasiCompact q.left]
    (hinv : ∀ (T : Over S) (r : T ⟶ R) (g : T ⟶ G),
      ∃ r' : T ⟶ R, r' ≫ t = g * (r ≫ t) ∧ r' ≫ s = g * (r ≫ s)) :
    ∃ a : G ⊗ Y ⟶ Y,
      (∀ (T : Over S) (g x : T ⟶ G), lift g (x ≫ q) ≫ a = (g * x) ≫ q) ∧
      (∀ (T : Over S) (y : T ⟶ Y), lift (1 : T ⟶ G) y ≫ a = y) ∧
      (∀ (T : Over S) (g g' : T ⟶ G) (y : T ⟶ Y),
        lift g (lift g' y ≫ a) ≫ a = lift (g * g') y ≫ a) ∧
      ∀ (T : Over S) (y y' : T ⟶ Y), ∃ (T' : Over S) (c : T' ⟶ T) (g : T' ⟶ G),
        Flat c.left ∧ Surjective c.left ∧ LocallyOfFinitePresentation c.left ∧
        lift g (c ≫ y) ≫ a = c ≫ y' := by
  have hsq : IsPullback (snd G G) (G ◁ q) q (snd G Y) := by
    refine ⟨⟨by simp⟩, ⟨PullbackCone.IsLimit.mk _ (fun c ↦ lift (c.snd ≫ fst G Y) c.fst)
      (fun c ↦ by simp) (fun c ↦ ?_) fun c m h₁ h₂ ↦ ?_⟩⟩
    · ext1
      · simp
      · simpa using c.condition
    · ext1
      · simpa using congrArg (· ≫ fst G Y) h₂
      · simpa using h₁
  have hsq' := (hsq.map (Over.forget S)).flip
  have := h.flat
  have := h.surj
  have : Flat (G ◁ q).left := MorphismProperty.of_isPullback hsq'.flip h.flat
  have : Surjective (G ◁ q).left := MorphismProperty.of_isPullback hsq'.flip h.surj
  have : QuasiCompact (G ◁ q).left :=
    MorphismProperty.of_isPullback hsq'.flip (inferInstanceAs (QuasiCompact q.left))
  obtain ⟨a, ha⟩ := exists_desc_of_flat (G ◁ q) ((fst G G * snd G G) ≫ q) fun T u v huv ↦ by
    have h₁ : u ≫ fst G G = v ≫ fst G G := by simpa using congrArg (· ≫ fst G Y) huv
    have h₂ : (u ≫ snd G G) ≫ q = (v ≫ snd G G) ≫ q := by simpa using congrArg (· ≫ snd G Y) huv
    obtain ⟨r, hr₁, hr₂⟩ := (h.comp_eq_iff _ _).1 h₂
    obtain ⟨r', hr₁', hr₂'⟩ := hinv T r (u ≫ fst G G)
    rw [← Category.assoc, ← Category.assoc, comp_mul, comp_mul, h.comp_eq_iff]
    exact ⟨r', by rw [hr₁', hr₁], by rw [hr₂', hr₂, h₁]⟩
  have ha' : ∀ (T : Over S) (g x : T ⟶ G), lift g (x ≫ q) ≫ a = (g * x) ≫ q := fun T g x ↦ by
    have : lift g (x ≫ q) = lift g x ≫ G ◁ q := by simp
    rw [this, Category.assoc, ha, ← Category.assoc, comp_mul, lift_fst, lift_snd]
  refine ⟨a, ha', fun T y ↦ ?_, fun T g g' y ↦ ?_, fun T y y' ↦ ?_⟩
  · refine h.hom_ext y fun T' c x hx ↦ ?_
    rw [← Category.assoc, comp_lift, comp_one, ← hx, ha', _root_.one_mul]
  · refine h.hom_ext y fun T' c x hx ↦ ?_
    simp only [← Category.assoc, comp_lift, ← hx, ha', comp_mul, _root_.mul_assoc]
  · obtain ⟨T₁, c₁, x, hx, h₁, h₂, h₃, -⟩ := h.exists_lift y
    obtain ⟨T₂, c₂, x', hx', h₁', h₂', h₃', -⟩ := h.exists_lift (c₁ ≫ y')
    refine ⟨T₂, c₂ ≫ c₁, x' * (c₂ ≫ x)⁻¹, ?_, ?_, ?_, ?_⟩
    · rw [Over.comp_left]; infer_instance
    · rw [Over.comp_left]; infer_instance
    · rw [Over.comp_left]; infer_instance
    · rw [Category.assoc, ← hx, ← Category.assoc, ha', inv_mul_cancel_right, hx', Category.assoc]

end IsFlatQuotient

end Buffalo
