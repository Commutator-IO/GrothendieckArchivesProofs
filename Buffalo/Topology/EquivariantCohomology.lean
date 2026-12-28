/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.ToposAbelianObjects
public import Buffalo.Topology.EquivariantSections
import Grothendieck.Attr

/-!
# Buffalo, topos theory: the equivariant cohomology is the cohomology of `Sh(X, G)`

Let `G` be a discrete group acting on a space `X`. The equivariant cohomology `Hⁿ(X; G, -)` is given
by the right derived functors, on the category of the abelian `G`-sheaves on `X`, of the functor of
the invariant sections. The abelian `G`-sheaves are here the abelian group objects of the topos
`Sh(X, G)` of the étalé spaces over `X` with a compatible action of `G`.

## Main results

* `invariantSections`, `invariantSectionsEquiv`: the functor `A ↦ Γ(X, A)^G`;
* `abelianEquivariant`, `enoughInjectives_equivariant`: the category of the abelian `G`-sheaves is
  abelian and has enough injectives;
* `equivariantCohomology`: the right derived functors of `invariantSections`;
* `equivariantCohomologyIso`: they are the cohomology of the topos `Sh(X, G)`, computed with the
  sheaves of abelian groups on any small full generating subcategory which contains a terminal
  object; `exists_generates_terminal`: there is such a subcategory.

## References

* Alexander Grothendieck, *Topos theory*, course at SUNY Buffalo, 1973.
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj

namespace Buffalo.Topos.Equivariant

open Buffalo.Topos.Part02 Buffalo.Topos.Part03 Buffalo.Topos.Exactness

noncomputable section

variable (X : Type u) [TopologicalSpace X] (G : Type u) [Group G] [MulAction G X]
  [ContinuousConstSMul G X]

lemma giraudAxioms_equivariant : GiraudAxioms (EquivEtale X G) :=
  isGiraudTopos_iff.1 equivariant_isGiraudTopos

/-- The topos `Sh(X, G)` has a small full generating subcategory which contains the terminal
object. -/
theorem exists_generates_terminal : ∃ (S : Type u) (F : S → EquivEtale X G) (s : S),
    Generates (inducedFunctor F) ∧ F s = unitObj X G := by
  obtain ⟨S, F, hF⟩ := exists_generates (giraudAxioms_equivariant X G)
  exact ⟨Option S, fun s => s.elim (unitObj X G) F, none,
    fun A B f g h => hF A B f g fun s k => h (some s) k, rfl⟩

variable [CartesianMonoidalCategory (EquivEtale X G)] [BraidedCategory (EquivEtale X G)]

/-- The functor of the invariant sections, from the abelian `G`-sheaves on `X` to the abelian
groups: the morphisms from the terminal object `X` of `Sh(X, G)`. See `invariantSectionsEquiv`. -/
abbrev invariantSections : CommGrp (EquivEtale X G) ⥤ AddCommGrpCat.{u} :=
  pointsFunctor (unitObj X G)

variable {X G} in
/-- The elements of `invariantSections X G` at `A` are the continuous sections of `A` over `X` which
are invariant under `G`. -/
def invariantSectionsEquiv (A : CommGrp (EquivEtale X G)) : (invariantSections X G).obj A ≃
    {s : X → A.X.E // Continuous s ∧ (∀ x, A.X.p (s x) = x) ∧ ∀ (g : G) x, s (g • x) = g • s x} :=
  Additive.toMul.trans (sectionsEquiv A.X)

variable {X G} in
lemma invariantSectionsEquiv_map {A B : CommGrp (EquivEtale X G)} (f : A ⟶ B)
    (s : (invariantSections X G).obj A) (x : X) :
    (invariantSectionsEquiv B ((invariantSections X G).map f s)).val x =
      fn f.hom.hom.hom ((invariantSectionsEquiv A s).val x) := rfl

/-- The abelian `G`-sheaves on `X` form an abelian category. -/
instance abelianEquivariant : Abelian (CommGrp (EquivEtale X G)) :=
  commGrpAbelian (giraudAxioms_equivariant X G)

/-- The category of the abelian `G`-sheaves on `X` has enough injectives. -/
instance enoughInjectives_equivariant : EnoughInjectives (CommGrp (EquivEtale X G)) :=
  commGrp_enoughInjectives (giraudAxioms_equivariant X G)

/-- URU5jgTvjhU-33954 (9:25:54) [prop] The equivariant cohomology `Hⁿ(X; G, -)`: the right derived
functors of the functor `A ↦ Γ(X, A)^G` on the abelian `G`-sheaves. -/
@[buffalo "URU5jgTvjhU-33954"]
def equivariantCohomology (n : ℕ) : CommGrp (EquivEtale X G) ⥤ AddCommGrpCat.{u} :=
  (invariantSections X G).rightDerived n

/-- URU5jgTvjhU-33954 (9:25:54) [prop] The cohomology of the topos `Sh(X, G)` is the equivariant
cohomology. The topos `Sh(X, G)` is the category of sheaves on any small full generating subcategory
`C`; if `C` contains a terminal object, the cohomology on `C` of the abelian sheaf attached to an
abelian `G`-sheaf `A` is `Hⁿ(X; G, A)`, naturally in `A`. -/
@[buffalo "URU5jgTvjhU-33954"]
def equivariantCohomologyIso {C : Type u} [SmallCategory C] {i : C ⥤ EquivEtale X G} [i.Full]
    [i.Faithful] (hi : Generates i) {T : C} (hT : IsTerminal (i.obj T)) (n : ℕ) :
    equivariantCohomology X G n ≅ abSheaf (giraudAxioms_equivariant X G) hi ⋙
      Sheaf.functorH (giraudTopology (giraudAxioms_equivariant X G) hi) n :=
  Functor.rightDerivedIsoOfNatIso (pointsFunctorIso ((unitIsTerminal X G).uniqueUpToIso hT)) n ≪≫
    rightDerivedPointsIso (giraudAxioms_equivariant X G) hi hT n

end

end Buffalo.Topos.Equivariant
