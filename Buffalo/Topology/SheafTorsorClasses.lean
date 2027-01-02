/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.Topology.AbelianSheaves
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.SheafH.Basic
import Grothendieck.Attr

/-!
# Buffalo, topos theory: `H¹` with coefficients in a sheaf of groups

For a sheaf of groups `G` on a space `X`, not necessarily commutative, `H¹(X, G)` is the pointed set
of the isomorphism classes of `G`-torsors. If `G` is commutative, it is in bijection with the group
`H¹` of the derived functors. Both facts are taken from Tau Ceti.

## Main results

* `H1Torsors`, `h1Torsors_eq_iff`, `h1Torsors_eq_one_iff`;
* `h1TorsorsEquiv`: the case of a sheaf of commutative groups.

## References

* Alexander Grothendieck, *Topos theory*, course at SUNY Buffalo, 1973.
-/

@[expose] public section

universe u

open CategoryTheory

namespace Buffalo.Topos.Torsor

noncomputable section

variable {X : TopCat.{u}}

/-- URU5jgTvjhU-26844 (7:27:24) [prop] For a sheaf of groups `G` on `X`, not necessarily
commutative, `H¹(X, G)` is the set of the isomorphism classes of `G`-torsors, pointed by the class
of the trivial torsor. (This is the definition; for a sheaf of commutative groups, `h1TorsorsEquiv`
compares it with the cohomology.) -/
@[buffalo "URU5jgTvjhU-26844"]
abbrev H1Torsors (G : TopCat.Sheaf GrpCat.{u} X) : Type (u + 1) := Sheaf.NonabelianH1 G

/-- Two torsors have the same class if and only if they are isomorphic. -/
theorem h1Torsors_eq_iff {G : TopCat.Sheaf GrpCat.{u} X} {P Q : Sheaf.Torsor G} :
    (Sheaf.NonabelianH1.mk P : H1Torsors G) = Sheaf.NonabelianH1.mk Q ↔ Nonempty (P ≅ Q) :=
  Sheaf.NonabelianH1.mk_eq_mk_iff

/-- The class of a torsor is trivial if and only if the torsor has a global section. -/
theorem h1Torsors_eq_one_iff {G : TopCat.Sheaf GrpCat.{u} X} (P : Sheaf.Torsor G) :
    (Sheaf.NonabelianH1.mk P : H1Torsors G) = 1 ↔ P.sheaf.obj.sections.Nonempty :=
  Sheaf.NonabelianH1.mk_eq_one_iff P

/-- URU5jgTvjhU-26844 (7:27:24) [prop] For a sheaf `F` of commutative groups, the set of the
isomorphism classes of `F`-torsors is in bijection with the cohomology group `H¹(X, F)`; the class
of the trivial torsor corresponds to `0`. -/
@[buffalo "URU5jgTvjhU-26844"]
def h1TorsorsEquiv (F : TopCat.Sheaf AddCommGrpCat.{u} X) :
    {e : H1Torsors ((abelianSheafToGrpSheaf _).obj F) ≃ Sheaf.H F 1 // e 1 = 0} :=
  ⟨Sheaf.NonabelianH1.equivSheafH F, Sheaf.NonabelianH1.equivSheafH_one F⟩

end

end Buffalo.Topos.Torsor
