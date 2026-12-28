/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.AlgebraicGeometry.GroupesPart03s
public import Buffalo.AlgebraicGeometry.AGPart06IdentityQuotient
import Grothendieck.Attr

/-!
# Buffalo, group schemes, part 03: the quotients by the identity component and its reduction

Let `G` be a group scheme locally of finite type over a perfect field `k`, with identity component
`G⁰`. The group `G⁰` is of finite type and `G⁰_red` is a smooth connected closed subgroup scheme of
it. The quotient `G⁰/G⁰_red` is a scheme of finite type, radicial over `k`: the structural morphism
is universally injective, since `G⁰_red ⟶ G⁰` is surjective. If `G` is of finite type, the quotient
`G/G⁰` is a finite discrete scheme.

## References

* the Buffalo lectures on group schemes (1973), video `3ULFIl_2Wis`, 5:12:25
  (`docs/buffalo-groupes/index.tex`)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj
  AlgebraicGeometry

universe u

namespace Buffalo

variable {k : Type u} [Field k]

/-- **The quotient by a subgroup with the same points.** If `j : H ⟶ G` is surjective, then the
quotient `Y` of `G` by `H` is radicial: `Y ⟶ Spec k` is universally injective. -/
theorem universallyInjective_quotient {G H Y : Over (Spec (.of k))} [GrpObj G] (j : H ⟶ G)
    [Surjective j.left] {q : G ⟶ Y} (hq : IsFlatQuotient (fst G H) (cosetMap j) q)
    [QuasiCompact q.left] : UniversallyInjective Y.hom := by
  rw [UniversallyInjective.iff_diagonal]
  exact hq.prop_diagonal @Surjective (prop_lift_cosetMap @Surjective j inferInstance)

namespace Groupes.Part03

/-- 3ULFIl_2Wis-18745 (5:12:25) [prop] Let `G` be a group scheme locally of finite type over a
perfect field `k`. Then `H = G⁰` is a closed subgroup scheme of `G`, of finite type, `N = G⁰_red` is
a closed subgroup scheme of `G⁰`, smooth and geometrically connected, and the quotient `Y` of `G⁰`
by `G⁰_red`, in the sense of sheaves for the fppf topology, is a scheme of finite type, radicial
over `k`. If `G` is of finite type, then the quotient `Z = G/G⁰` is a scheme of finite type and
unramified over `k`, the space of which is finite and discrete, hence totally disconnected. -/
@[buffalo "3ULFIl_2Wis-18745"]
theorem prop_18745 [PerfectField k] (G : Grp (Over (Spec (.of k)))) [LocallyOfFiniteType G.X.hom] :
    ∃ (H N : ClosedSubgroupScheme G) (j : N.carrier ⟶ H.carrier), j ≫ H.ι = N.ι ∧
      Set.range H.ι.hom.hom.left = connectedComponent (identityPoint k G) ∧
      LocallyOfFiniteType H.carrier.X.hom ∧ QuasiCompact H.carrier.X.hom ∧
      IsClosedImmersion j.hom.hom.left ∧ Surjective j.hom.hom.left ∧
      Smooth N.carrier.X.hom ∧ GeometricallyConnected N.carrier.X.hom ∧
      (∃ (Y : Over (Spec (.of k))) (q : H.carrier.X ⟶ Y),
        IsFlatQuotient (fst H.carrier.X N.carrier.X) (cosetMap j.hom.hom) q ∧
        LocallyOfFiniteType Y.hom ∧ QuasiCompact Y.hom ∧ UniversallyInjective Y.hom) ∧
      (QuasiCompact G.X.hom → ∃ (Z : Over (Spec (.of k))) (q : G.X ⟶ Z),
        IsFlatQuotient (fst G.X H.carrier.X) (cosetMap H.ι.hom.hom) q ∧
        LocallyOfFiniteType Z.hom ∧ QuasiCompact Z.hom ∧ FormallyUnramified Z.hom ∧
        Finite Z.left ∧ DiscreteTopology Z.left) := by
  obtain ⟨H, N, j, h₁, h₂, h₃, -, h₄, h₅, h₆, h₇, -⟩ := identity_reduced_radicial G
  have := H.isClosedImmersion
  have hH₁ : LocallyOfFiniteType H.carrier.X.hom := by
    rw [← Over.w H.ι.hom.hom]
    infer_instance
  have hH₂ : QuasiCompact H.carrier.X.hom := by
    rw [quasiCompact_iff_compactSpace, ← isCompact_univ_iff,
      H.ι.hom.hom.left.isEmbedding.isInducing.isCompact_iff, Set.image_univ, h₂]
    exact (identity_irreducible_compact G).2
  refine ⟨H, N, j, h₁, h₂, hH₁, hH₂, h₆, h₇, h₅ inferInstance, h₄, ?_, fun hG ↦ ?_⟩
  · obtain ⟨Y, q, hY₁, hY₂, hq, _, -⟩ := thm_17500 j.hom.hom
    exact ⟨Y, q, hq, hY₁, hY₂, universallyInjective_quotient j.hom.hom hq⟩
  · have : LocallyOfFinitePresentation H.ι.hom.hom.left :=
      have : IsLocallyNoetherian (Spec (.of k)) := isLocallyNoetherian_Spec.mpr inferInstance
      have : IsLocallyNoetherian G.X.left := LocallyOfFiniteType.isLocallyNoetherian G.X.hom
      LocallyOfFinitePresentation.iff_locallyOfFiniteType.2 inferInstance
    have : IsOpenImmersion H.ι.hom.hom.left := .of_flat_of_mono _
    obtain ⟨Z, q, hZ₁, hZ₂, hq, _, -⟩ := thm_17500 H.ι.hom.hom
    obtain ⟨hZ₃, hZ₄⟩ := isArtinianScheme_quotient_of_isOpenImmersion H.ι.hom.hom hq
    exact ⟨Z, q, hq, hZ₁, hZ₂, hZ₃, inferInstance, inferInstance⟩

end Groupes.Part03

end Buffalo
