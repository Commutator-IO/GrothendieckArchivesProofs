/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.CategoryTheory.Limits.Comma
public import Mathlib.CategoryTheory.Limits.Types.ColimitTypeFiltered
public import Mathlib.CategoryTheory.Limits.Preserves.Ulift
public import Mathlib.CategoryTheory.Localization.Predicate
public import Mathlib.CategoryTheory.Limits.Opposites
public import Mathlib.CategoryTheory.Limits.Yoneda
public import Mathlib.CategoryTheory.Limits.Preserves.Opposites
public import Mathlib.SetTheory.Ordinal.Family
import Grothendieck.Attr

/-!
# A category of fractions with large sets of arrows

We give a category `E` with small limits, with small sets of arrows, and a saturated class `Σ` of
arrows of `E`, such that some set of arrows of `E[Σ⁻¹]` is not small. So `E[Σ⁻¹]` is not one of the
categories of the lectures. The lecture asserts that this may happen; the example is ours.

The opposite `K` of `E` is the category of the pairs of small sets `(X, Z)` with a map
`Z → X × Λ`, where `Λ` is a class which is not small, here the class of the small ordinals. In `K`
there are the objects `x = (1, ∅)` and, for each `l` in `Λ`, `z l = ({a, b}, 1)`, with the map
`1 → {a, b} × Λ` of value `(b, l)`, and the two arrows `a, b : x ⟶ z l`. The class `Σ` is the class
of the arrows inverted by a functor `Φ` on `E`, with values in the large sets, which commutes with
small limits. All the arrows `a : x ⟶ z l` are in `Σ`, and the fractions defined by the
`b : x ⟶ z l` are pairwise distinct.

## References

* the Buffalo lectures on topos theory (1973), video `4gynb9uTEE4`, 3:35:28
-/

@[expose] public section

universe v u₁ v₁

open CategoryTheory Limits Opposite Functor

namespace Buffalo.LargeFractions

noncomputable section

/-- The class `Λ`. -/
abbrev Λ : Type (v + 1) := Ordinal.{v}

/-- `X ↦ X × Λ`. -/
def legs : Type (v + 1) ⥤ Type (v + 1) where
  obj X := X × Λ.{v}
  map f := TypeCat.ofHom fun a => (f a.1, a.2)

/-- The category of the `(X, Z → X × Λ)`, with `X` and `Z` small; `left` is `Z` and `right` is
`X`. -/
abbrev K : Type (v + 1) := Comma uliftFunctor.{v + 1, v} (uliftFunctor.{v + 1, v} ⋙ legs.{v})

/-- The same, with large sets. -/
abbrev K' : Type (v + 2) := Comma (𝟭 (Type (v + 1))) legs.{v}

/-- The inclusion. -/
def incl : K.{v} ⥤ K'.{v} where
  obj P := ⟨(uliftFunctor.{v + 1, v}).obj P.left, (uliftFunctor.{v + 1, v}).obj P.right, P.hom⟩
  map f := ⟨(uliftFunctor.{v + 1, v}).map f.left, (uliftFunctor.{v + 1, v}).map f.right, f.w⟩

instance : HasColimitsOfSize.{v, v} K.{v} := inferInstance

instance : PreservesColimitsOfSize.{v, v} incl.{v} where
  preservesColimitsOfShape := ⟨⟨fun hc =>
    ⟨Comma.fstSndJointlyReflectColimit
      (isColimitOfPreserves (Comma.fst _ _ ⋙ uliftFunctor.{v + 1, v}) hc)
      (isColimitOfPreserves (Comma.snd _ _ ⋙ uliftFunctor.{v + 1, v}) hc)⟩⟩⟩

/-- The category `E`. -/
abbrev E : Type (v + 1) := K.{v}ᵒᵖ

instance : HasLimitsOfSize.{v, v} E.{v} := inferInstance

/-- The object of `K'` which defines `Φ`: the diagonal of `Λ`. -/
def target : K'.{v} where
  left := Λ.{v}
  right := Λ.{v}
  hom := TypeCat.ofHom fun l => (l, l)

/-- The functor `Φ`: the value at `(X, Z → X × Λ)` is the set of the maps `X → Λ` which are
compatible with the map from `Z`. -/
def Φ : E.{v} ⥤ Type (v + 1) := incl.op ⋙ yoneda.obj target.{v}

instance : PreservesLimitsOfSize.{v, v} Φ.{v} := by
  have := preservesLimitsOfSize_op.{v, v} incl.{v}
  have : PreservesLimitsOfSize.{v, v} (yoneda.obj target.{v}) := ⟨fun {J} _ => inferInstance⟩
  exact ⟨fun {J} _ => inferInstanceAs (PreservesLimitsOfShape J (incl.op ⋙ _))⟩

/-- An element of `Φ` as a map `X → Λ`. -/
def val {P : E.{v}} (u : Φ.obj P) (a : P.unop.right) : Λ.{v} := u.right ⟨a⟩

theorem val_map {P Q : E.{v}} (f : P ⟶ Q) (u : Φ.obj P) (a : Q.unop.right) :
    val (Φ.map f u) a = val u (f.unop.right a) := rfl

theorem left_apply {P : E.{v}} (u : Φ.obj P) (z : ULift P.unop.left) :
    u.left z = (P.unop.hom z).2 := by
  have h := ConcreteCategory.congr_hom u.w z
  exact congrArg Prod.snd h

theorem val_ext {P : E.{v}} {u u' : Φ.obj P} (h : ∀ a, val u a = val u' a) : u = u' := by
  have hr : u.right = u'.right := by
    ext a
    exact h a.down
  refine CommaMorphism.ext ?_ hr
  ext z
  exact (left_apply u z).trans (left_apply u' z).symm

/-- The condition on the elements of `Φ`. -/
theorem val_hom {P : E.{v}} (u : Φ.obj P) (z : P.unop.left) :
    val u (P.unop.hom ⟨z⟩).1.down = (P.unop.hom ⟨z⟩).2 := by
  have h := ConcreteCategory.congr_hom u.w (⟨z⟩ : ULift P.unop.left)
  exact (congrArg Prod.fst h).symm.trans (congrArg Prod.snd h)

/-- The element of `Φ` given by a map. -/
def mk {P : E.{v}} (g : P.unop.right → Λ.{v})
    (hg : ∀ z, g (P.unop.hom ⟨z⟩).1.down = (P.unop.hom ⟨z⟩).2) : Φ.obj P where
  left := TypeCat.ofHom fun z => (P.unop.hom z).2
  right := TypeCat.ofHom fun a => g a.down
  w := by
    ext z
    exact Prod.ext (hg z.down).symm rfl

/-- The object `x`: a point, and nothing else. -/
def x : E.{v} := op ⟨PEmpty, PUnit, TypeCat.ofHom fun z => z.down.elim⟩

/-- The object `z l`. -/
def z (l : Λ.{v}) : E.{v} := op ⟨PUnit, ULift Bool, TypeCat.ofHom fun _ => (⟨⟨true⟩⟩, l)⟩

/-- The arrow `z l ⟶ x` of `E` defined by an element of `{a, b}`, a boolean. -/
def arr (l : Λ.{v}) (e : Bool) : z l ⟶ x.{v} := Quiver.Hom.op
  { left := TypeCat.ofHom PEmpty.elim
    right := TypeCat.ofHom fun _ => ⟨e⟩
    w := by ext z; exact z.down.elim }

/-- The class `Σ`: the arrows inverted by `Φ`. -/
def sat : MorphismProperty E.{v} := (MorphismProperty.isomorphisms _).inverseImage Φ

theorem val_true {l : Λ.{v}} (u : Φ.obj (z l)) : val u (⟨true⟩ : ULift Bool) = l :=
  val_hom u PUnit.unit

theorem arr_mem (l : Λ.{v}) : sat (arr l false) := by
  refine (isIso_iff_bijective _).2 ⟨fun u u' h => val_ext ?_, fun w => ?_⟩
  · rintro ⟨_ | _⟩
    · exact congrArg (fun w => val w PUnit.unit) h
    · exact (val_true u).trans (val_true u').symm
  · refine ⟨mk (P := z l) (fun e => bif e.down then l else val w PUnit.unit) fun _ => rfl,
      val_ext fun _ => rfl⟩

variable {E' : Type u₁} [Category.{v₁} E'] (Q : E.{v} ⥤ E') [Q.IsLocalization sat.{v}]

/-- The fractions `x ⟶ x`. -/
def frac (l : Λ.{v}) : Q.obj x ⟶ Q.obj x :=
  (Localization.isoOfHom Q sat _ (arr_mem l)).inv ≫ Q.map (arr l true)

theorem frac_injective : Function.Injective (frac Q) := by
  intro l l' h
  have hΦ : sat.{v}.IsInvertedBy Φ := fun _ _ _ hf => hf
  let Ψ : E' ⥤ Type (v + 1) := Localization.lift Φ hΦ Q
  let e : Q ⋙ Ψ ≅ Φ := Localization.fac Φ hΦ Q
  let G (m : Λ.{v}) : Φ.obj x ⟶ Φ.obj x := e.inv.app x ≫ Ψ.map (frac Q m) ≫ e.hom.app x
  have hG (m : Λ.{v}) : Φ.map (arr m false) ≫ G m = Φ.map (arr m true) := by
    have h₁ : Q.map (arr m false) ≫ frac Q m = Q.map (arr m true) :=
      Localization.isoOfHom_hom_inv_id_assoc Q sat _ (arr_mem m) _
    have h₂ := e.inv.naturality_assoc (arr m false) (Ψ.map (frac Q m) ≫ e.hom.app x)
    refine h₂.trans ?_
    have h₃ : Ψ.map (Q.map (arr m false)) ≫ Ψ.map (frac Q m) = Ψ.map (Q.map (arr m true)) := by
      rw [← Ψ.map_comp, h₁]
    refine (congrArg (e.inv.app (z m) ≫ ·) ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ e.hom.app x) h₃))).trans ?_
    refine (congrArg (e.inv.app (z m) ≫ ·) (e.hom.naturality (arr m true))).trans ?_
    exact e.inv_hom_id_app_assoc (z m) _
  let w : Φ.obj x.{v} := mk (P := x) (fun _ => 0) fun a => a.elim
  have hw (m : Λ.{v}) : val (G m w) PUnit.unit = m := by
    let u : Φ.obj (z m) := mk (P := z m) (fun e => bif e.down then m else 0) fun _ => rfl
    have hu : Φ.map (arr m false) u = w := val_ext fun _ => rfl
    rw [← hu]
    exact congrArg (fun f => val (f u) PUnit.unit) (hG m)
  have : G l = G l' := by
    change e.inv.app x ≫ Ψ.map (frac Q l) ≫ e.hom.app x = _
    rw [h]
  rw [← hw l, ← hw l', this]

/-- 4gynb9uTEE4-12928 (3:35:28) [cex] There are a category `E` with small limits and small sets of
arrows, and a class `Σ` of arrows of `E`, the arrows inverted by a functor which commutes with small
limits, such that the category of fractions `E[Σ⁻¹]`, in any of its models `E'`, has a set of arrows
which is not small. The example is ours. -/
@[buffalo "4gynb9uTEE4-12928"]
theorem not_small_hom_localization : ¬ Small.{v} (Q.obj x ⟶ Q.obj x) := fun _ =>
  not_small_ordinal.{v, v} (small_of_injective (frac_injective Q))

end

end Buffalo.LargeFractions
