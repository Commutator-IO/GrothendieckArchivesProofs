/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.ShortExact
public import TauCeti.Algebra.AlgebraicGroup.Solvable.UnipotentRadical.Basic
public import TauCeti.Algebra.AlgebraicGroup.Semisimple.RadicalQuotient
import TauCeti.Algebra.AlgebraicGroup.Connected.AlgebraicallyClosed
import TauCeti.Algebra.AlgebraicGroup.Smooth.GeometricallyReduced
import TauCeti.Algebra.AlgebraicGroup.Torus.AlgebraicallyClosed
import Grothendieck.Attr

/-!
# Buffalo, group schemes, part 03: the radical of a smooth connected affine group

Let `k` be an algebraically closed field and `G` a smooth connected affine group over `k`.

* `G` is an extension of a semisimple group by its radical, which is solvable (`prop_25299`).
* The radical of `G` is an extension of a torus `𝔾_m^r` by a unipotent group (`prop_25487`).

An affine group of finite type is given by its coordinate Hopf algebra `H`, and a closed subgroup by
a Hopf ideal `I` of `H`. A larger subgroup has a smaller ideal. An extension `1 → N → G → Q → 1` is
`TauCeti.CommHopfAlgCat.IsShortExact`: the morphism `G ⟶ Q` is faithfully flat and `N` is its
kernel, as a scheme.

The radical is the largest smooth connected normal solvable closed subgroup. A semisimple group is a
smooth connected group whose radical is trivial. The proofs are those of the Tau Ceti library.

## References

* the Buffalo lectures on affine group schemes (1973), video `3ULFIl_2Wis`, 7:01:39–7:04:47
  (`docs/buffalo-groupes/index.tex`)
-/

@[expose] public section

open CategoryTheory TauCeti

universe u

namespace Buffalo.Groupes.Part03

variable (k : Type u) [Field k] [IsAlgClosed k]

/-- 3ULFIl_2Wis-25299 (7:01:39) [prop] Let `G` be a smooth connected affine group over an
algebraically closed field `k`. There is a closed subgroup `R` of `G`, defined by a Hopf ideal `I`,
which is the radical: it is normal, smooth, connected and solvable, and it contains every closed
subgroup with these four properties. There is an exact sequence `1 → R → G → Q → 1` of affine groups
with `Q` semisimple, that is, `Q` is smooth and connected and its only smooth connected normal
solvable closed subgroup is the trivial one. -/
@[buffalo "3ULFIl_2Wis-25299"]
theorem prop_25299 (G : FiniteTypeCommHopfAlgCat.{u, u} k) [Algebra.Smooth k G]
    [ConnectedSpace (PrimeSpectrum G)] :
    ∃ I : HopfIdeal k G,
      HopfIdeal.IsSolvableRadicalCandidate G I ∧
      (∀ J : HopfIdeal k G, HopfIdeal.IsSolvableRadicalCandidate G J → I ≤ J) ∧
      ∃ (Q : FiniteTypeCommHopfAlgCat.{u, u} k) (p : Q.obj ⟶ G.obj),
        semisimpleCommHopfAlgProperty k Q ∧
        CommHopfAlgCat.IsShortExact p (CommHopfAlgCat.mkQuotient G.obj I) := by
  have hG : geometricallyConnectedCommHopfAlgProperty k G.obj :=
    (geometricallyConnectedCommHopfAlgProperty_iff_connectedSpace k G.obj).mpr inferInstance
  have hred : Algebra.IsGeometricallyReduced k G :=
    (geometricallyReducedCommHopfAlgProperty_of_smooth k G.obj
      ((smoothCommHopfAlgProperty_iff _).mpr inferInstance)).isGeometricallyReduced
  have hR := FiniteTypeCommHopfAlgCat.isNormal_solvableRadicalDefiningIdeal G
  exact ⟨FiniteTypeCommHopfAlgCat.solvableRadicalDefiningIdeal G,
    FiniteTypeCommHopfAlgCat.isSolvableRadicalCandidate_solvableRadicalDefiningIdeal G,
    FiniteTypeCommHopfAlgCat.solvableRadicalDefiningIdeal_le G, _, _,
    FiniteTypeCommHopfAlgCat.semisimple_coinvariants_solvableRadical G hG,
    CommHopfAlgCat.isShortExact_coinvariantsι_mkQuotient hR⟩

/-- A smooth connected solvable affine group `R` over an algebraically closed field `k` is an
extension of a torus `𝔾_m^r` by a smooth connected unipotent group: there is an exact sequence
`1 → U → R → T → 1` of affine groups with these properties. -/
theorem exists_unipotent_extension (R : FiniteTypeCommHopfAlgCat.{u, u} k) [Algebra.Smooth k R]
    (hconnected : geometricallyConnectedCommHopfAlgProperty k R.obj)
    (hsolvable : geometricallySolvablePointsCommHopfAlgProperty k R.obj) :
    ∃ I : HopfIdeal k R,
      HopfIdeal.IsUnipotentRadicalCandidate R I ∧
      ∃ (T : FiniteTypeCommHopfAlgCat.{u, u} k) (p : T.obj ⟶ R.obj),
        splitTorusCommHopfAlgProperty k T ∧
        CommHopfAlgCat.IsShortExact p (CommHopfAlgCat.mkQuotient R.obj I) := by
  have hconn : ConnectedSpace (PrimeSpectrum R) :=
    (geometricallyConnectedCommHopfAlgProperty_iff_connectedSpace k R.obj).mp hconnected
  have hred : Algebra.IsGeometricallyReduced k R :=
    (geometricallyReducedCommHopfAlgProperty_of_smooth k R.obj
      ((smoothCommHopfAlgProperty_iff _).mpr inferInstance)).isGeometricallyReduced
  have : IsReduced R := Algebra.isReduced_of_isGeometricallyReduced k
  let e : k ≃ₐ[k] AlgebraicClosure k := AlgEquiv.ofBijective
    (Algebra.ofId k (AlgebraicClosure k)) IsAlgClosed.algebraMap_bijective_of_isIntegral
  have := (geometricallySolvablePointsCommHopfAlgProperty_iff k R.obj).mp hsolvable
  have : Group.IsSolvable (WithConv (R →ₐ[k] k)) := Group.isSolvable_of_isSolvable_injective
    (f := AlgHom.mapValue e.toAlgHom) (AlgHom.mapValue_injective e.injective)
  have hU := FiniteTypeCommHopfAlgCat.isNormal_unipotentRadicalDefiningIdeal R
  exact ⟨FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal R,
    FiniteTypeCommHopfAlgCat.isUnipotentRadicalCandidate_unipotentRadicalDefiningIdeal R, _, _,
    (FiniteTypeCommHopfAlgCat.torus_coinvariants_unipotentRadical R).split,
    CommHopfAlgCat.isShortExact_coinvariantsι_mkQuotient hU⟩

/-- 3ULFIl_2Wis-25487 (7:04:47) [prop] Over an algebraically closed field `k`, the radical `R` of an
affine group `G` of finite type is an extension of a torus by a unipotent group: there are an
integer `r` and an exact sequence `1 → U → R → 𝔾_m^r → 1` of affine groups with `U` smooth,
connected and unipotent. The radical is the largest smooth connected normal solvable closed
subgroup of `G`, and `𝔾_m^r` has the group algebra of `ℤ^r` as coordinate ring. It is not needed
that `G` be smooth and connected. -/
@[buffalo "3ULFIl_2Wis-25487"]
theorem prop_25487 (G : FiniteTypeCommHopfAlgCat.{u, u} k) :
    ∃ I : HopfIdeal k (FiniteTypeCommHopfAlgCat.solvableRadical G),
      HopfIdeal.IsUnipotentRadicalCandidate (FiniteTypeCommHopfAlgCat.solvableRadical G) I ∧
      ∃ (T : FiniteTypeCommHopfAlgCat.{u, u} k)
        (p : T.obj ⟶ (FiniteTypeCommHopfAlgCat.solvableRadical G).obj),
        (∃ r : ℕ, Nonempty (DiagonalizableGroup.coordinateRing k
          (SplitTorus.characterGroup (ULift.{u} (Fin r))) ≅ T)) ∧
        CommHopfAlgCat.IsShortExact p
          (CommHopfAlgCat.mkQuotient (FiniteTypeCommHopfAlgCat.solvableRadical G).obj I) := by
  have := FiniteTypeCommHopfAlgCat.smooth_solvableRadical G
  obtain ⟨I, hI, T, p, hT, hp⟩ := exists_unipotent_extension k
    (FiniteTypeCommHopfAlgCat.solvableRadical G)
    (FiniteTypeCommHopfAlgCat.geometricallyConnected_solvableRadical G)
    (FiniteTypeCommHopfAlgCat.geometricallySolvable_solvableRadical G)
  exact ⟨I, hI, T, p, (splitTorusCommHopfAlgProperty_iff k T).mp hT, hp⟩

end Buffalo.Groupes.Part03
