/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.CategoryTheory.Monoidal.Grp
public import Mathlib.CategoryTheory.Filtered.Basic

/-!
# Group schemes over a field: affine extensions and approximation by groups of finite type

The vocabulary needed to state « the main conjecture » of the group-schemes course of the Buffalo
lectures (video `3ULFIl_2Wis`, 5:04:48), proved by Perrin (1976): a connected group scheme over a
field is an extension of a group of finite type by an affine group, the quotient map faithfully
flat and quasi-compact; equivalently a filtered limit of groups of finite type with affine
transition maps. The statements themselves are `OpenProblems.Buffalo.PerrinExtension` and
`OpenProblems.Buffalo.PerrinApproximation`.

A group scheme over `k` is a group object of `Over (Spec k)` for its cartesian monoidal structure
(fibre products over `Spec k`), as in Mathlib (`Mathlib.AlgebraicGeometry.Group`). Mathlib has no
quotients of group schemes (no fppf sheaf quotients); the extension is therefore written through
the quotient map and its kernel: a homomorphism `φ : G ⟶ Q` that is faithfully flat and
quasi-compact is the quotient of `G` by its kernel `G ×_Q Spec k` (fpqc descent), so « `G` is an
extension of `Q` by an affine group » is « there is such a `φ` with `Q` of finite type and
`ker φ` affine ». Nothing is lost: the quotient is recovered from `φ`, and conversely a quotient
map in the fppf sense is such a `φ`.

## Main definitions

* `GroupScheme k`: group schemes over the field `k`.
* `GroupScheme.scheme`, `GroupScheme.structureMap`: the underlying scheme and its map to `Spec k`.
* `GroupScheme.IsOfFiniteType`: of finite type over `k`.
* `GroupScheme.kernel φ`: the kernel `G ×_Q Spec k` of a homomorphism, as a scheme.
* `GroupScheme.IsAffineExtension φ`: `φ` is faithfully flat, quasi-compact, onto a group of finite
  type, with affine kernel.
* `GroupScheme.IsAffineApproximation G`: `G` is the limit, as a scheme, of a cofiltered diagram
  of groups of finite type with affine transition maps, through a cone of homomorphisms.

## Main results

* `GroupScheme.isAffineExtension_id`: a group of finite type is an affine extension of itself,
  its kernel being `Spec k`: both statements are trivial for groups of finite type.

## References

* the Buffalo lectures (1973), group-schemes course, video `3ULFIl_2Wis`, 5:04:48
* D. Perrin, Approximation des schémas en groupes, quasi compacts sur un corps, Bull. Soc. Math.
  France 104 (1976), 323–335
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonObj

universe u

namespace Buffalo.GroupSchemes

variable (k : Type u) [Field k]

/-- Group schemes over the field `k`: group objects of the category of `k`-schemes, for its
cartesian monoidal structure (products are fibre products over `Spec k`). -/
abbrev GroupScheme : Type (u + 1) := Grp (Over (Spec (.of k)))

namespace GroupScheme

variable {k}

/-- The underlying scheme of a group scheme. -/
noncomputable abbrev scheme (G : GroupScheme k) : Scheme.{u} := G.X.left

/-- The structure map `G → Spec k` of a group scheme. -/
noncomputable abbrev structureMap (G : GroupScheme k) : G.scheme ⟶ Spec (.of k) :=
  G.X.hom

/-- The underlying morphism of schemes of a homomorphism of group schemes. -/
noncomputable abbrev homScheme {G Q : GroupScheme k} (φ : G ⟶ Q) : G.scheme ⟶ Q.scheme :=
  φ.hom.hom.left

/-- The unit section `Spec k → G` of a group scheme. -/
noncomputable abbrev unitSection (G : GroupScheme k) : Spec (.of k) ⟶ G.scheme := η[G.X].left

/-- A group scheme is of finite type over `k`: its structure map is locally of finite type and
quasi-compact (an algebraic group, in the broad sense of the lectures). -/
def IsOfFiniteType (G : GroupScheme k) : Prop :=
  LocallyOfFiniteType G.structureMap ∧ QuasiCompact G.structureMap

/-- The kernel of a homomorphism `φ : G ⟶ Q`, as a scheme: the fibre product of `φ` and of the
unit section of `Q`. -/
noncomputable abbrev kernel {G Q : GroupScheme k} (φ : G ⟶ Q) : Scheme.{u} :=
  pullback (homScheme φ) Q.unitSection

/-- `G` is an extension of the group of finite type `Q` by an affine group, through `φ`: the map
`φ` is faithfully flat (flat and surjective) and quasi-compact, `Q` is of finite type over `k`,
and the kernel of `φ` is an affine scheme. -/
def IsAffineExtension {G Q : GroupScheme k} (φ : G ⟶ Q) : Prop :=
  Flat (homScheme φ) ∧ Surjective (homScheme φ) ∧ QuasiCompact (homScheme φ) ∧
    Q.IsOfFiniteType ∧ IsAffine (kernel φ)

/-- `G` is a cofiltered limit of groups of finite type with affine transition maps: there are a
cofiltered small category `I`, a diagram `D : I ⥤ GroupScheme k` of groups of finite type whose
transition maps are affine morphisms of schemes, and a cone of homomorphisms from `G` to `D`
which is a limit cone of schemes (« filtered limit » in the lectures, read on the schemes, that is
a projective limit). -/
def IsAffineApproximation (G : GroupScheme k) : Prop :=
  ∃ (I : Type u) (_ : SmallCategory I) (_ : IsCofiltered I) (D : I ⥤ GroupScheme k)
    (π : (Functor.const I).obj G ⟶ D), (∀ i, (D.obj i).IsOfFiniteType) ∧
    (∀ ⦃i j : I⦄ (f : i ⟶ j), IsAffineHom (homScheme (D.map f))) ∧
    Nonempty (IsLimit ((Grp.forget _ ⋙ Over.forget _).mapCone { pt := G, π := π }))

/-- A group of finite type is an affine extension of itself through the identity: the kernel of
the identity is the fibre product of `𝟙 G` and the unit section, isomorphic to `Spec k`, which is
affine. -/
theorem isAffineExtension_id (G : GroupScheme k) (hG : G.IsOfFiniteType) :
    IsAffineExtension (𝟙 G) := by
  have hid : homScheme (𝟙 G) = 𝟙 G.scheme := rfl
  refine ⟨?_, ?_, ?_, hG, ?_⟩
  · rw [hid]; infer_instance
  · rw [hid]; infer_instance
  · rw [hid]; infer_instance
  · have : IsIso (homScheme (𝟙 G)) := by rw [hid]; infer_instance
    exact .of_isIso (pullback.snd (homScheme (𝟙 G)) G.unitSection)

end GroupScheme

end Buffalo.GroupSchemes
