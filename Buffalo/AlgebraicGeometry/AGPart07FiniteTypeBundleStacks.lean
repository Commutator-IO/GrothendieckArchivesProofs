/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import StacksFrontier.AlgebraicGeometry.AmpleBridge.Basic
public import StacksFrontier.AlgebraicGeometry.Morphisms.Projective.Composition
public import StacksFrontier.AlgebraicGeometry.QuasiProjectiveCompactification.Projective
public import StacksFrontier.AlgebraicGeometry.RelativeAmple.VeryAmple
import Grothendieck.Attr

/-!
# Buffalo, algebraic geometry, part 07: immersions into bundles of finite type

Let `Y` be a quasi-compact and quasi-separated scheme and `f : X ⟶ Y` a quasi-compact morphism. The
following are equivalent: `f` is quasi-projective; `X` has an immersion over `Y` into `ℙ(E)` with
`E` quasi-coherent of finite type; `f` is of finite type and `X` has an invertible module which is
very ample relative to `Y`. The projective morphisms, defined as the morphisms which are proper and
quasi-projective, are those with a closed immersion into such a bundle.

The implications which start from an immersion need `f` quasi-compact: a nonquasi-compact open
subscheme of an affine scheme `Y` is immersed into `ℙ(𝒪_Y) = Y` (`cex_26255` and `cex_27481`, in
`AGPart07NotQuasiCompactStacks`).

## Main results

* `Buffalo.AG.Part07.prop_26255_quasiCompact`: immersions into bundles against very ample modules.
* `Buffalo.AG.Part07.prop_27481_quasiProjective`, `prop_27481_projective`.

## References

* the Buffalo lectures on algebraic geometry (1973), video `Oqhr-Gt66es` (7:17:35 and 7:38:01)
* Stacks Project, tags 01VM, 01VW, 07RM, 0BCL
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace Buffalo.AG.Part07

variable {X Y : Scheme.{u}}

/-- `X` has an immersion over `Y` into `ℙ(E)`, for some quasi-coherent module `E` of finite
type. -/
def HasFiniteTypeBundleImmersion (f : X ⟶ Y) : Prop :=
  ∃ (E : Y.Modules) (_ : E.IsQuasicoherent) (_ : E.IsFiniteType)
    (hqc : Stacks.SymGraded.IsQuasicoherentPieces E)
    (i : X ⟶ (Stacks.SymGraded.schemeProjectiveBundle E hqc).scheme),
    IsImmersion i ∧ i ≫ (Stacks.SymGraded.schemeProjectiveBundle E hqc).toBase = f

/-- A morphism with an immersion into a bundle of finite type is locally of finite type. -/
theorem HasFiniteTypeBundleImmersion.locallyOfFiniteType {f : X ⟶ Y}
    (h : HasFiniteTypeBundleImmersion f) : LocallyOfFiniteType f := by
  obtain ⟨E, hE, hft, hqc, i, hi, rfl⟩ := h
  have hp : IsProjective (Stacks.SymGraded.schemeProjectiveBundle E hqc).toBase :=
    ⟨E, hE, hft, hqc, 𝟙 _, inferInstance, Category.id_comp _⟩
  have := hp.isProper
  infer_instance

/-- A morphism with an immersion into a bundle has a relatively very ample invertible module. -/
theorem HasFiniteTypeBundleImmersion.exists_isRelativelyVeryAmple {f : X ⟶ Y}
    (h : HasFiniteTypeBundleImmersion f) :
    ∃ (L : X.Modules) (hL : Stacks.Ample.IsInvertibleModule X L),
      letI : Stacks.Ample.IsInvertibleModule X L := hL
      Stacks.Tag01VMVeryAmple.IsRelativelyVeryAmple f L := by
  obtain ⟨E, hE, hft, hqc, i, hi, hif⟩ := h
  have : Stacks.Ample.IsInvertibleModule (Stacks.SymGraded.schemeProjectiveBundle E hqc).scheme
      (Stacks.Tag01VMVeryAmple.twistOne E) :=
    Stacks.Tag01VMVeryAmple.isInvertibleModule_twistOne E
  have hL : Stacks.Ample.IsInvertibleModule X
      ((Scheme.Modules.pullback i).obj (Stacks.Tag01VMVeryAmple.twistOne E)) :=
    Stacks.InvertiblePullback.isInvertibleModule_pullback i (Stacks.Tag01VMVeryAmple.twistOne E)
  exact ⟨(Scheme.Modules.pullback i).obj (Stacks.Tag01VMVeryAmple.twistOne E), hL,
    Stacks.Tag01VMVeryAmple.isRelativelyVeryAmple_of_immersion f _ E i hi hif (Iso.refl _)⟩

/-- A morphism of finite type with a relatively very ample invertible module is quasi-projective. -/
theorem isQuasiProjective_of_exists_isRelativelyVeryAmple (f : X ⟶ Y) [LocallyOfFiniteType f]
    [QuasiCompact f]
    (h : ∃ (L : X.Modules) (hL : Stacks.Ample.IsInvertibleModule X L),
      letI : Stacks.Ample.IsInvertibleModule X L := hL
      Stacks.Tag01VMVeryAmple.IsRelativelyVeryAmple f L) : IsQuasiProjective f := by
  obtain ⟨L, hL, hv⟩ := h
  have : Stacks.Ample.IsInvertibleModule X L := hL
  exact ⟨⟨inferInstance, inferInstance⟩, L, hL,
    Stacks.RelativeAmple.isRelativelyAmple_of_isRelativelyVeryAmple f L inferInstance hv⟩

/-- A quasi-projective morphism to a quasi-compact and quasi-separated scheme has an immersion into
a bundle of finite type. -/
theorem hasFiniteTypeBundleImmersion_of_isQuasiProjective [CompactSpace Y] [QuasiSeparatedSpace Y]
    (f : X ⟶ Y) (h : IsQuasiProjective f) : HasFiniteTypeBundleImmersion f := by
  obtain ⟨X', j, p, hj, ⟨E, hE, hft, hqc, i, hi, hip⟩, rfl⟩ :=
    Stacks.QuasiProjectiveCompactification.exists_isOpenImmersion_isProjective_of_qcqs f h
  exact ⟨E, hE, hft, hqc, j ≫ i, inferInstance, by rw [Category.assoc, hip]⟩

/-- Oqhr-Gt66es-27481 (7:38:01) [prop] The quasi-projective half: over a quasi-compact and
quasi-separated scheme `Y`, a morphism `f` is quasi-projective if and only if it is quasi-compact
and has an immersion over `Y` into `ℙ(E)` with `E` quasi-coherent of finite type. -/
@[buffalo "Oqhr-Gt66es-27481"]
theorem prop_27481_quasiProjective [CompactSpace Y] [QuasiSeparatedSpace Y] (f : X ⟶ Y) :
    IsQuasiProjective f ↔ QuasiCompact f ∧ HasFiniteTypeBundleImmersion f := by
  refine ⟨fun h => ⟨h.quasiCompact, hasFiniteTypeBundleImmersion_of_isQuasiProjective f h⟩, ?_⟩
  rintro ⟨_, h'⟩
  have := h'.locallyOfFiniteType
  exact isQuasiProjective_of_exists_isRelativelyVeryAmple f h'.exists_isRelativelyVeryAmple

/-- Oqhr-Gt66es-27481 (7:38:01) [prop] The projective half: over a quasi-compact and
quasi-separated scheme `Y`, a morphism `f` is proper and quasi-projective if and only if it has a
closed immersion over `Y` into `ℙ(E)` with `E` quasi-coherent of finite type. -/
@[buffalo "Oqhr-Gt66es-27481"]
theorem prop_27481_projective [CompactSpace Y] [QuasiSeparatedSpace Y] (f : X ⟶ Y) :
    IsQuasiProjective f ∧ IsProper f ↔
      ∃ (E : Y.Modules) (_ : E.IsQuasicoherent) (_ : E.IsFiniteType)
        (hqc : Stacks.SymGraded.IsQuasicoherentPieces E)
        (i : X ⟶ (Stacks.SymGraded.schemeProjectiveBundle E hqc).scheme),
        IsClosedImmersion i ∧ i ≫ (Stacks.SymGraded.schemeProjectiveBundle E hqc).toBase = f :=
  (isProjective_iff_isQuasiProjective_and_isProper f).symm

/-- Oqhr-Gt66es-26255 (7:17:35) [prop] Over a quasi-compact and quasi-separated scheme `Y`, for `f`
quasi-compact: `X` has an immersion over `Y` into `ℙ(E)`, with `E` quasi-coherent of finite type,
if and only if `f` is of finite type and `X` has an invertible module very ample relative to
`Y`. -/
@[buffalo "Oqhr-Gt66es-26255"]
theorem prop_26255_quasiCompact [CompactSpace Y] [QuasiSeparatedSpace Y] (f : X ⟶ Y)
    [QuasiCompact f] :
    HasFiniteTypeBundleImmersion f ↔ LocallyOfFiniteType f ∧
      ∃ (L : X.Modules) (hL : Stacks.Ample.IsInvertibleModule X L),
        letI : Stacks.Ample.IsInvertibleModule X L := hL
        Stacks.Tag01VMVeryAmple.IsRelativelyVeryAmple f L :=
  ⟨fun h => ⟨h.locallyOfFiniteType, h.exists_isRelativelyVeryAmple⟩, fun ⟨_, h'⟩ =>
    hasFiniteTypeBundleImmersion_of_isQuasiProjective f
      (isQuasiProjective_of_exists_isRelativelyVeryAmple f h')⟩

end Buffalo.AG.Part07
