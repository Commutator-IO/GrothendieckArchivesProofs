/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Literature.CategoryTheory.Alderliefste2612_01506OneTotal
public import Mathlib.CategoryTheory.WithTerminal.Basic
public import Mathlib.CategoryTheory.SingleObj
public import Mathlib.Data.ZMod.Defs

/-!
# Alderliefste, hexagon:2612.01498, § 4: the reflection form of the gluing axiom

*Grothendieck's total presheaves can have nontotal categories of elements, and totally dwyérienne
sieves compose*, Alderliefste (AI-produced research programme; not checked by a human),
hexagon:2612.01498, version 1 (https://hexagonmath.org/2612.01498v1). It bears on *Les
Dérivateurs*, chapter XII, V.2.3 and V.2.4.

The axiom W(7 bis) of *Les Dérivateurs*, chapter XII, asks, for a category `A` covered by two
sieves `U` and `V`, that `U ∩ V → U` be in `W` if and only if `V → A` is. `ReflectsGluing` is the
implication from the second to the first. § 4 of the paper gives a counterexample for weak homotopy
equivalences. Only the argument is formalised here, as a conditional statement, and in degrees zero
and one.

## Main results

* `not_reflectsGluing`: for a basic localizer `W`, if a small category `C` is not `W`-aspheric but
  the union `TwoTops C` of two cones on `C` along `C` is, `W` does not satisfy `ReflectsGluing`.
* `not_reflectsGluing_W₀`: `W₀`, the functors bijective on connected components, does not satisfy
  it. According to the paper, this is already observed in *Les Dérivateurs*, chapter XVI.
* `not_reflectsGluing_W₁`: neither does `W₁`, the functors that induce an equivalence of the
  fundamental groupoids. The witness is the group of order two.

## What is not checked

* The statement for weak homotopy equivalences: it needs a small category that is acyclic and not
  weakly contractible (the paper uses a complex of Hatcher), and that the union of two cones on it
  is weakly contractible. Nothing is proved here on the theorem of *Les Dérivateurs* that the paper
  discusses.
* That `W₁` is a basic localizer: only the two-out-of-three property and the case of the categories
  with a final object are used.
-/

@[expose] public section

universe u

namespace Literature.Alderliefste2612_01498

open CategoryTheory CategoryTheory.Limits Opposite LeanPool.HomotopyTheoryOfCategories
open Literature.PursuingStacks

variable {W : MorphismProperty Cat.{u, u}}

/-- **The reflection part of the strong gluing axiom W(7 bis).** For a category `A` covered by two
sieves `U` and `V`: if the inclusion `V → A` is in `W`, so is the inclusion `U ∩ V → U`. The other
implication is the usual gluing condition. -/
def ReflectsGluing (W : MorphismProperty Cat.{u, u}) : Prop :=
  ∀ (A : Type u) [SmallCategory A] (U V : ObjectProperty A),
    (∀ {x y : A}, (x ⟶ y) → U y → U x) → (∀ {x y : A}, (x ⟶ y) → V y → V x) →
      (∀ x, U x ∨ V x) → W V.ι.toCatHom →
        W (ObjectProperty.ιOfLE (inf_le_left : U ⊓ V ≤ U)).toCatHom

section Sieves

variable {A : Type u} [SmallCategory A] {U V : ObjectProperty A}

lemma TwoCones.hasTerminal_left (c : TwoCones U V) : HasTerminal U.FullSubcategory :=
  (IsTerminal.ofUniqueHom (X := ⟨c.s, c.s_mem⟩)
    (fun x => ObjectProperty.homMk (c.toS x.obj x.property))
    fun _ _ => ObjectProperty.hom_ext _ (c.uniqS _ _)).hasTerminal

lemma TwoCones.hasTerminal_right (c : TwoCones U V) : HasTerminal V.FullSubcategory :=
  (IsTerminal.ofUniqueHom (X := ⟨c.t, c.t_mem⟩)
    (fun x => ObjectProperty.homMk (c.toT x.obj x.property))
    fun _ _ => ObjectProperty.hom_ext _ (c.uniqT _ _)).hasTerminal

/-- **The obstruction to reflection.** Let `A` be covered by two sieves with a final object. If `A`
is `W`-aspheric and the intersection is not, `W` does not satisfy the reflection form of gluing. -/
theorem TwoCones.not_reflectsGluing [W.HasTwoOutOfThreeProperty]
    (hT : ∀ (B : Type u) [SmallCategory B] [HasTerminal B], IsAspherical W B)
    (c : TwoCones U V) (hA : IsAspherical W A) (h : ¬ IsAspherical W (U ⊓ V).FullSubcategory) :
    ¬ ReflectsGluing W := by
  intro hW
  have := c.hasTerminal_left
  have := c.hasTerminal_right
  refine h (W.comp_mem _ _ (hW A U V c.downU c.downV c.cover ?_) (hT U.FullSubcategory))
  exact W.of_postcomp V.ι.toCatHom (Functor.star A).toCatHom hA (hT V.FullSubcategory)

end Sieves

section Cones

variable (C : Type u) [SmallCategory C]

/-- The sieve on the added object of `C ∪ {*}` made of the arrows that come from `C`. -/
def coneSieve : Sieve (WithTerminal.star : WithTerminal C) where
  arrows Y _ := ∃ c : C, Y = .of c
  downward_closed := by
    rintro Y Z _ ⟨c, rfl⟩ g
    obtain c' | _ := Z
    · exact ⟨c', rfl⟩
    · exact (WithTerminal.false_of_from_star g).elim

/-- `C` with two added final objects, without arrows between them. -/
abbrev TwoTops : Type u := El (double (coneSieve C))

/-- The objects of `C` are the elements of the sieve `coneSieve C`. -/
def toConeSieve : C ⥤ El (coneSieve C).functor where
  obj c := ⟨.of c, ⟨WithTerminal.homFrom c, c, rfl⟩⟩
  map f := ⟨WithTerminal.incl.map f, Subtype.ext rfl⟩

instance : (toConeSieve C).IsEquivalence where
  faithful := ⟨fun h => WithTerminal.incl.map_injective (congrArg El.Hom.base h)⟩
  full := ⟨fun g => ⟨WithTerminal.down g.base, rfl⟩⟩
  essSurj := ⟨by
    rintro ⟨Y, f, hf⟩
    obtain c | _ := Y
    · exact ⟨c, ⟨eqToIso (congrArg (El.mk (H := (coneSieve C).functor) (WithTerminal.of c))
        (Subtype.ext rfl))⟩⟩
    · obtain ⟨c, hc⟩ := hf
      cases hc⟩

variable {C}

/-- **The conditional form of the counterexample of § 4.** If `C` is not `W`-aspheric, but the union
of two cones on `C` along `C` is, `W` does not satisfy the reflection form of gluing. -/
theorem not_reflectsGluing_of_twoTops [W.HasTwoOutOfThreeProperty] (hW : EquivInv W)
    (hT : ∀ (B : Type u) [SmallCategory B] [HasTerminal B], IsAspherical W B)
    (hC : ¬ IsAspherical W C) (h : IsAspherical W (TwoTops C)) : ¬ ReflectsGluing W :=
  (twoCones (coneSieve C)).not_reflectsGluing hT h fun h' =>
    hC ((hW (toConeSieve C ⋙ interEl (coneSieve C))).2 h')

/-- The same for a basic localizer. -/
theorem not_reflectsGluing (hW : IsBasicLocalizer W) (hC : ¬ IsAspherical W C)
    (h : IsAspherical W (TwoTops C)) : ¬ ReflectsGluing W :=
  have := hW.twoOutOfThree
  not_reflectsGluing_of_twoTops (equivInv hW) (fun B => hW.aspherical_of_hasTerminal B) hC h

end Cones

section Zero

lemma isAspherical_W₀_iff (A : Type u) [SmallCategory A] : IsAspherical W₀ A ↔ IsConnected A := by
  constructor
  · intro h
    obtain ⟨x, -⟩ := h.2 (Quotient.mk'' ⟨PUnit.unit⟩)
    have : Nonempty A := ⟨x.exists_rep.choose⟩
    refine zigzag_isConnected fun a b => ?_
    exact Quotient.exact (h.1 (a₁ := Quotient.mk'' a) (a₂ := Quotient.mk'' b)
      (Quotient.sound (Zigzag.refl _)))
  · intro h
    refine ⟨?_, ?_⟩
    · rintro ⟨a⟩ ⟨b⟩ _
      have := h.toIsPreconnected
      exact Quotient.sound (isPreconnected_zigzag (J := A) a b)
    · rintro ⟨x⟩
      obtain ⟨a⟩ := h.is_nonempty
      exact ⟨Quotient.mk'' a, congrArg _ (Subsingleton.elim (α := Discrete PUnit) _ _)⟩

/-- **Degree zero.** The functors that are bijective on connected components do not satisfy the
reflection form of gluing: two points, and the two cones on them. -/
theorem not_reflectsGluing_W₀ : ¬ ReflectsGluing W₀.{u} := by
  refine not_reflectsGluing (C := Discrete (ULift.{u} Bool)) isBasicLocalizer_W₀ ?_ ?_
  · rw [isAspherical_W₀_iff]
    intro h
    have h2 := constant_of_preserves_morphisms (J := Discrete (ULift.{u} Bool)) (fun x => x.as)
      (fun _ _ f => Discrete.eq_of_hom f)
      (Discrete.mk (ULift.up false)) (Discrete.mk (ULift.up true))
    exact absurd (congrArg ULift.down h2) (by decide)
  · rw [isAspherical_W₀_iff]
    let c := twoCones (coneSieve (Discrete (ULift.{u} Bool)))
    let m : TwoTops (Discrete (ULift.{u} Bool)) :=
      ((interEl _).obj ((toConeSieve _).obj (Discrete.mk (ULift.up true)))).obj
    have hm : (sheet (coneSieve (Discrete (ULift.{u} Bool))) false ⊓ sheet _ true) m :=
      ((interEl _).obj ((toConeSieve _).obj (Discrete.mk (ULift.up true)))).property
    have key (x) : Zigzag x c.s := by
      obtain h | h := c.cover x
      · exact Zigzag.of_hom (c.toS x h)
      · exact ((Zigzag.of_hom (c.toT x h)).trans (Zigzag.of_inv (c.toT m hm.2))).trans
          (Zigzag.of_hom (c.toS m hm.1))
    have : Nonempty (TwoTops (Discrete (ULift.{u} Bool))) := ⟨m⟩
    exact zigzag_isConnected fun x y => (key x).trans (key y).symm

end Zero

section One

instance : (W₁.{u}).HasTwoOutOfThreeProperty where
  comp_mem f g hf hg := by
    have h1 : (FreeGroupoid.map f.toFunctor).IsEquivalence := hf
    have h2 : (FreeGroupoid.map g.toFunctor).IsEquivalence := hg
    change (FreeGroupoid.map (f.toFunctor ⋙ g.toFunctor)).IsEquivalence
    rw [FreeGroupoid.map_comp]
    infer_instance
  of_postcomp f g hg hfg := by
    have h1 : (FreeGroupoid.map g.toFunctor).IsEquivalence := hg
    have h2 : (FreeGroupoid.map (f.toFunctor ⋙ g.toFunctor)).IsEquivalence := hfg
    rw [FreeGroupoid.map_comp] at h2
    exact Functor.isEquivalence_of_comp_right _ (FreeGroupoid.map g.toFunctor)
  of_precomp f g hf hfg := by
    have h1 : (FreeGroupoid.map f.toFunctor).IsEquivalence := hf
    have h2 : (FreeGroupoid.map (f.toFunctor ⋙ g.toFunctor)).IsEquivalence := hfg
    rw [FreeGroupoid.map_comp] at h2
    exact Functor.isEquivalence_of_comp_left (FreeGroupoid.map f.toFunctor) _

lemma isAspherical_W₁_of_hasTerminal (B : Type u) [SmallCategory B] [HasTerminal B] :
    IsAspherical W₁ B :=
  isAspherical_W₁_of fun _ _ φ => ⟨φ.obj (⊤_ B),
    ⟨NatIso.ofComponents (fun x => (Groupoid.isoEquivHom _ _).symm (φ.map (terminal.from x)))
      fun {x y} f => by
        change φ.map f ≫ φ.map _ = φ.map _ ≫ 𝟙 _
        rw [← φ.map_comp, Category.comp_id, terminal.comp_from]⟩⟩

/-- A connected small category whose fundamental groupoid is not trivial shows that `W₁` does not
satisfy the reflection form of gluing. -/
theorem not_reflectsGluing_W₁_of (C : Type u) [SmallCategory C] [IsConnected C]
    (hC : ¬ IsAspherical W₁ C) : ¬ ReflectsGluing W₁.{u} := by
  refine not_reflectsGluing_of_twoTops equivInv_W₁
    (fun B => isAspherical_W₁_of_hasTerminal B) hC ?_
  have := isConnected_of_equivalent (toConeSieve C).asEquivalence
  exact isAspherical_W₁_double _

/-- **Degree one.** The functors that induce an equivalence of the fundamental groupoids do not
satisfy the reflection form of gluing. The witness is the group of order two. -/
theorem not_reflectsGluing_W₁ : ¬ ReflectsGluing W₁.{0} := by
  have : IsConnected (SingleObj (Multiplicative (ZMod 2))) := by
    have : Nonempty (SingleObj (Multiplicative (ZMod 2))) := ⟨SingleObj.star _⟩
    exact zigzag_isConnected fun _ _ => Zigzag.of_hom (1 : Multiplicative (ZMod 2))
  refine not_reflectsGluing_W₁_of (SingleObj (Multiplicative (ZMod 2))) fun h => ?_
  obtain ⟨g, ⟨e⟩⟩ := Alderliefste2612_01506.exists_iso_const h (𝟭 _)
  let x : Multiplicative (ZMod 2) := .ofAdd 1
  have h1 := e.hom.naturality (X := SingleObj.star _) (Y := SingleObj.star _) x
  have h2 := e.hom.naturality (X := SingleObj.star _) (Y := SingleObj.star _)
    (1 : Multiplicative (ZMod 2))
  have h3 := (cancel_mono (e.hom.app (SingleObj.star _))).1 (h1.trans h2.symm)
  exact absurd (show x = 1 from h3) (by decide)

end One

end Literature.Alderliefste2612_01498
