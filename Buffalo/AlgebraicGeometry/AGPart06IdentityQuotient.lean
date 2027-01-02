/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.AlgebraicGeometry.AGPart06l
public import Buffalo.AlgebraicGeometry.GroupesPart03Quotients
public import StacksFrontier.AlgebraicGeometry.Morphisms.Unramified.Properties
import Grothendieck.Attr

/-!
# Buffalo, algebraic geometry, part 06: the quotient by the identity component

Let `G` be a group scheme of finite type over a field `k` and `G⁰` the connected component of its
unit, an open and closed subgroup scheme. The quotient `G/G⁰` is a scheme of finite type over `k`.
Its diagonal is an open immersion, for `G⁰` is open in `G`; so `G/G⁰` is unramified over `k`, and it
is an artinian scheme.

## References

* the Buffalo lectures on algebraic geometry (1973), video `Oqhr-Gt66es`, 1:40:32
  (`docs/buffalo-ag/index.tex`)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj
  AlgebraicGeometry

universe u

namespace Buffalo

variable {k : Type u} [Field k]

/-- **The quotient by an open subgroup.** If `H` is an open subgroup scheme of `G`, then the
quotient `Y` of `G` by `H` is unramified over `k`, and it is an artinian scheme. -/
theorem isArtinianScheme_quotient_of_isOpenImmersion {G H Y : Over (Spec (.of k))} [GrpObj G]
    (j : H ⟶ G) [IsOpenImmersion j.left] {q : G ⟶ Y} (hq : IsFlatQuotient (fst G H) (cosetMap j) q)
    [QuasiCompact q.left] [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] :
    FormallyUnramified Y.hom ∧ IsArtinianScheme Y.left := by
  have hd : IsOpenImmersion (pullback.diagonal Y.hom) :=
    hq.prop_diagonal @IsOpenImmersion (prop_lift_cosetMap @IsOpenImmersion j inferInstance)
  have h₁ : FormallyUnramified Y.hom := inferInstance
  have h₂ : Unramified Y.hom := 
    (unramified_iff_locallyOfFiniteType_and_formallyUnramified _).2 ⟨inferInstance, h₁⟩
  have : LocallyQuasiFinite Y.hom := inferInstance
  have : IsLocallyArtinian (Spec (.of k)) := inferInstance
  have : IsLocallyArtinian Y.left := .of_locallyQuasiFinite Y.hom
  have : CompactSpace Y.left := QuasiCompact.compactSpace_of_compactSpace Y.hom
  exact ⟨h₁, {}⟩

namespace AG.Part06

/-- Oqhr-Gt66es-6032 (1:40:32) [prop] Let `G` be a group scheme of finite type over a field `k`.
The connected component `G⁰` of the unit is an open and closed subgroup scheme `H`, and the quotient
`Y = G/G⁰`, in the sense of sheaves for the fppf topology, is an artinian scheme, that is a
noetherian scheme the space of which is finite and discrete. It is moreover of finite type and
unramified over `k`, and separated. -/
@[buffalo "Oqhr-Gt66es-6032"]
theorem prop_6032 {G : Scheme.{u}} (f : G ⟶ Spec (.of k)) [LocallyOfFiniteType f] [QuasiCompact f]
    [GrpObj (Over.mk f)] :
    ∃ (H : Over (Spec (.of k))) (_ : GrpObj H) (j : H ⟶ Over.mk f), IsMonHom j ∧
      IsOpenImmersion j.left ∧ IsClosedImmersion j.left ∧
      Set.range j.left = connectedComponent (identityPoint f) ∧
      ∃ (Y : Over (Spec (.of k))) (q : Over.mk f ⟶ Y),
        IsFlatQuotient (fst (Over.mk f) H) (cosetMap j) q ∧ LocallyOfFiniteType Y.hom ∧
        QuasiCompact Y.hom ∧ IsSeparated Y.hom ∧ FormallyUnramified Y.hom ∧
        IsArtinianScheme Y.left := by
  obtain ⟨-, U, hU, hUc, hg, hj⟩ := prop_6032_field f
  let j : Over.mk (U.ι ≫ f) ⟶ Over.mk f := Over.homMk U.ι
  have hj₁ : IsOpenImmersion j.left := inferInstanceAs (IsOpenImmersion U.ι)
  have hr : Set.range j.left = (U : Set G) := U.range_ι
  have hj₂ : IsClosedImmersion j.left := .of_isPreimmersion _ (by rwa [hr])
  have : LocallyOfFiniteType (Over.mk f).hom := inferInstanceAs (LocallyOfFiniteType f)
  have : QuasiCompact (Over.mk f).hom := inferInstanceAs (QuasiCompact f)
  obtain ⟨Y, q, h₁, h₂, hq, h₃, -, h₄⟩ := Groupes.Part03.thm_17500 j
  exact ⟨_, hg, j, hj, hj₁, hj₂, hr.trans hU, Y, q, hq, h₁, h₂, h₄ hj₂,
    isArtinianScheme_quotient_of_isOpenImmersion j hq⟩

end AG.Part06

end Buffalo
