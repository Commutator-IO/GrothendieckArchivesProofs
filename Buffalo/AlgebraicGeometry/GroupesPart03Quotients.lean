/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.AlgebraicGeometry.FlatQuotientKernel
import Grothendieck.Attr

/-!
# Buffalo, group schemes, part 03: quotients of algebraic groups

Let `G` be a group scheme of finite type over a field `k`.

* `thm_17500`: for every subgroup scheme `H` of `G` the quotient `G/H` exists and is a scheme of
  finite type.
* `prop_17500_kernel`: for a homomorphism `G ⟶ G'` with kernel `K` the quotient `G/K` is a group
  scheme of finite type, and the homomorphism factors through a monomorphism `G/K ⟶ G'`.
* `Buffalo.AG.Part09.thm_25060_quotient`: the same quotient `G/H` as a homogeneous space under `G`.

The quotient `Y` is given by a morphism `q : G ⟶ Y` which is flat, surjective, locally of finite
presentation and quasi-compact, with `G ×_Y G = G × H` (`Buffalo.IsFlatQuotient`). So `q` is a
covering for the fppf and the fpqc topologies, and `Y` represents the quotient sheaf for the one
and for the other. The points `x` and `y` of `G` have the same image when `y = x h`: the points of
`Y` are locally the left cosets `x H`, and `G` acts by left translations.

## References

* the Buffalo lectures on group schemes and on algebraic geometry (1973), video `3ULFIl_2Wis`,
  4:51:40 and 6:57:40 (`docs/buffalo-groupes/index.tex`, `docs/buffalo-ag/index.tex`)
* [Stacks Project](https://stacks.math.columbia.edu), tag 0B88
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj
  AlgebraicGeometry

universe u

namespace Buffalo

variable {k : Type u} [Field k] {G G' H K : Over (Spec (.of k))}

/-- A locally closed subscheme of a scheme of finite type over a field is of finite type. -/
theorem finiteType_of_isImmersion [LocallyOfFiniteType G.hom] [QuasiCompact G.hom] (j : H ⟶ G)
    [IsImmersion j.left] : LocallyOfFiniteType H.hom ∧ QuasiCompact H.hom := by
  have : IsLocallyNoetherian (Spec (.of k)) := isLocallyNoetherian_Spec.mpr inferInstance
  have : IsLocallyNoetherian G.left := LocallyOfFiniteType.isLocallyNoetherian G.hom
  have : CompactSpace G.left := QuasiCompact.compactSpace_of_compactSpace G.hom
  have : IsNoetherian G.left := {}
  have : TopologicalSpace.NoetherianSpace H.left := j.left.isEmbedding.isInducing.noetherianSpace
  refine ⟨?_, (quasiCompact_iff_compactSpace H.hom).2 inferInstance⟩
  rw [← Over.w j]
  infer_instance

theorem mono_of_isImmersion (j : H ⟶ G) [IsImmersion j.left] : Mono j := Over.mono_of_mono_left j

/-- The unit of a group scheme over a field is an immersion. -/
instance isImmersion_one [GrpObj G] : IsImmersion η[G].left := by
  have h : η[G].left ≫ G.hom = 𝟙 _ := Over.w η[G]
  have : IsImmersion (η[G].left ≫ G.hom) := by rw [h]; infer_instance
  exact .of_comp _ G.hom

namespace Groupes.Part03

/-- 3ULFIl_2Wis-17500 (4:51:40) [thm] Let `G` be a group scheme of finite type over a field `k`
and `H` a subgroup scheme, that is a group scheme with a homomorphism `j : H ⟶ G` which is an
immersion. The quotient `Y = G/H` exists: it is a scheme of finite type over `k` with a morphism
`q : G ⟶ Y` which is flat, surjective, quasi-compact and locally of finite presentation, and such
that `(g, h) ↦ (g, g h)` identifies `G × H` with `G ×_Y G`. So `Y` represents the quotient sheaf of
`G` by `H` acting on the right, for the fpqc topology as for the fppf topology; a point of `Y` with
values in `T` lifts to `G` on such a covering of `T`, and two points of `G` have the same image
when they are in the same left coset. If `H` is closed in `G`, then `G/H` is separated. -/
@[buffalo "3ULFIl_2Wis-17500"]
theorem thm_17500 [GrpObj G] [GrpObj H] [LocallyOfFiniteType G.hom] [QuasiCompact G.hom]
    (j : H ⟶ G) [IsMonHom j] [IsImmersion j.left] :
    ∃ (Y : Over (Spec (.of k))) (q : G ⟶ Y), LocallyOfFiniteType Y.hom ∧ QuasiCompact Y.hom ∧
      IsFlatQuotient (fst G H) (cosetMap j) q ∧ QuasiCompact q.left ∧
      (∀ (T : Over (Spec (.of k))) (x y : T ⟶ G),
        x ≫ q = y ≫ q ↔ ∃ h : T ⟶ H, y = x * (h ≫ j)) ∧
      (IsClosedImmersion j.left → IsSeparated Y.hom) := by
  obtain ⟨_, _⟩ := finiteType_of_isImmersion j
  have := mono_of_isImmersion j
  obtain ⟨Y, q, -, h₁, h₂, h₃, hq, h₄, -⟩ := exists_quotient_subgroup j
  have : IsLocallyNoetherian (Spec (.of k)) := isLocallyNoetherian_Spec.mpr inferInstance
  have : IsLocallyNoetherian G.left := LocallyOfFiniteType.isLocallyNoetherian G.hom
  have : CompactSpace G.left := QuasiCompact.compactSpace_of_compactSpace G.hom
  have : IsNoetherian G.left := {}
  exact ⟨Y, q, h₁, h₂, hq, inferInstance, h₄, h₃⟩

/-- 3ULFIl_2Wis-17500 (4:51:40) [prop] Let `f : G ⟶ G'` be a homomorphism of group schemes over a
field, `G` being of finite type, and let `j : K ⟶ G` be its kernel. The quotient `Y = G/K` is a
group scheme of finite type, the projection `q : G ⟶ Y` is a homomorphism and `f = q ≫ i`, where
`i : Y ⟶ G'` is a homomorphism and a monomorphism. No finiteness is assumed on `G'`. -/
@[buffalo "3ULFIl_2Wis-17500"]
theorem prop_17500_kernel [GrpObj G] [GrpObj G'] [GrpObj K] [LocallyOfFiniteType G.hom]
    [QuasiCompact G.hom] (f : G ⟶ G') [IsMonHom f] (j : K ⟶ G) [IsMonHom j]
    (hK : IsPullback j (toUnit K) f η[G']) :
    ∃ (Y : Over (Spec (.of k))) (_ : GrpObj Y) (q : G ⟶ Y) (i : Y ⟶ G'),
      LocallyOfFiniteType Y.hom ∧ QuasiCompact Y.hom ∧ IsFlatQuotient (fst G K) (cosetMap j) q ∧
      IsMonHom q ∧ IsMonHom i ∧ Mono i ∧ q ≫ i = f := by
  have : IsImmersion j.left :=
    MorphismProperty.of_isPullback (hK.map (Over.forget _)).flip (isImmersion_one (G := G'))
  obtain ⟨_, _⟩ := finiteType_of_isImmersion j
  exact exists_quotient_kernel f j hK

end Groupes.Part03

namespace AG.Part09

/-- 3ULFIl_2Wis-25060 (6:57:40) [thm] Let `G` be a group scheme of finite type over a field `k`
and `j : H ⟶ G` a subgroup scheme. The relation defined by `H`, that is `G × H` with the two maps
`(g, h) ↦ g` and `(g, h) ↦ g h`, is flat, and the quotient `Y = G/H`, in the sense of sheaves for
the fppf topology, is a scheme of finite type over `k`. The group `G` acts on `Y` by left
translations, `g • q(x) = q(g x)`, and `Y` is a homogeneous space: two points of `Y` with values in
a scheme `T` are conjugate under `G` on a covering of `T` for the fppf topology. -/
@[buffalo "3ULFIl_2Wis-25060"]
theorem thm_25060_quotient [GrpObj G] [GrpObj H] [LocallyOfFiniteType G.hom] [QuasiCompact G.hom]
    (j : H ⟶ G) [IsMonHom j] [IsImmersion j.left] :
    Flat (fst G H).left ∧ Flat (cosetMap j).left ∧
    ∃ (Y : Over (Spec (.of k))) (q : G ⟶ Y) (a : G ⊗ Y ⟶ Y),
      LocallyOfFiniteType Y.hom ∧ QuasiCompact Y.hom ∧ IsFlatQuotient (fst G H) (cosetMap j) q ∧
      (∀ (T : Over (Spec (.of k))) (g x : T ⟶ G), lift g (x ≫ q) ≫ a = (g * x) ≫ q) ∧
      (∀ (T : Over (Spec (.of k))) (y : T ⟶ Y), lift (1 : T ⟶ G) y ≫ a = y) ∧
      (∀ (T : Over (Spec (.of k))) (g g' : T ⟶ G) (y : T ⟶ Y),
        lift g (lift g' y ≫ a) ≫ a = lift (g * g') y ≫ a) ∧
      ∀ (T : Over (Spec (.of k))) (y y' : T ⟶ Y), ∃ (T' : Over (Spec (.of k))) (c : T' ⟶ T)
        (g : T' ⟶ G), Flat c.left ∧ Surjective c.left ∧ LocallyOfFinitePresentation c.left ∧
        lift g (c ≫ y) ≫ a = c ≫ y' := by
  obtain ⟨_, _⟩ := finiteType_of_isImmersion j
  have := mono_of_isImmersion j
  obtain ⟨Y, q, a, h₁, h₂, -, hq, -, h₃⟩ := exists_quotient_subgroup j
  exact ⟨MorphismProperty.of_isPullback hq.isPullback.flip hq.flat,
    MorphismProperty.of_isPullback hq.isPullback hq.flat, Y, q, a, h₁, h₂, hq, h₃⟩

end AG.Part09

end Buffalo
