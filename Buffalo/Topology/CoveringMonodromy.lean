/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.Topology.EquivariantLocalization
public import Mathlib.CategoryTheory.Action.Concrete
public import TauCeti.AlgebraicTopology.UniversalCover.Classification.Pointed.Basic
public import TauCeti.AlgebraicTopology.UniversalCover.Classification.RecoveredSubgroup
public import TauCeti.AlgebraicTopology.SemilocallySimplyConnected.Covering
public import TauCeti.CategoryTheory.Groupoid.SingleObj
public import TauCeti.Topology.Covering.BalancedProduct.Basic
public import TauCeti.Topology.Covering.Monodromy.Full
public import TauCeti.Topology.Covering.Quotient
public import TauCeti.Topology.Homotopy.Monodromy.Basic
import Grothendieck.Attr

/-!
# Buffalo, topos theory: coverings and sets with an action of the fundamental group

Over a path-connected, locally path-connected and semilocally simply connected space `Z`, the
fibre at `z` with its monodromy action is an equivalence from the coverings of `Z` to the
`π₁(Z, z)`-sets, with inverse `E ↦ P ×^G E`. The connected coverings with a point over `z`
correspond to the subgroups of `π₁(Z, z)`. A space which is connected, locally connected and
locally simply connected in the sense that its simply connected open sets form a base satisfies
the three hypotheses.

The functor "monodromy", its full faithfulness, the universal covering and the balanced product are
those of Tau Ceti; the inverse construction is put together here from these pieces.

## Main results

* `fibreFunctor_isEquivalence`, `coveringEquiv`: the coverings of `Z` are the `π₁(Z, z)`-sets.
* `coveringEquiv_inverse`: the inverse is `E ↦ P ×^G E`.
* `coveringEquivBG`: `B_G` is the category of coverings of a space with fundamental group `G`.
* `pointedCovering_iff`, `exists_pointedCovering`: subgroups and pointed connected coverings.
* `coveringsOfCovering`: `B_G/(G/H)` is the category of coverings of the covering defined by `H`.
* `subgroup_covering`: `P/H → Z` has fibre `G/H` and fundamental group `H`.

## References

* Alexander Grothendieck, *Topos theory*, course at SUNY Buffalo, 1973.
-/

@[expose] public section

open CategoryTheory Topology TauCeti
open scoped CategoryTheory

noncomputable section

universe u

namespace Buffalo.Topos.Monodromy

open Buffalo.Topos Buffalo.Topos.Equivariant Buffalo.Topos.Part02

variable {X : TopCat.{u}} (x₀ : X)

/-- The fibre at `x₀` of a covering of `X`, with the monodromy action of `π₁(X, x₀)`. -/
def fibreFunctor : CoveringSpace X ⥤ Action (Type u) (FundamentalGroup X x₀) :=
  CoveringSpace.monodromyFunctor X ⋙
    (Functor.whiskeringLeft _ _ _).obj
      (Groupoid.singleObjFunctor (FundamentalGroupoid.mk x₀)) ⋙
    Action.FunctorCategoryEquivalence.inverse

/-- The underlying set of `fibreFunctor` is the fibre. -/
lemma fibreFunctor_V (p : CoveringSpace X) :
    ((fibreFunctor x₀).obj p).V = (p.proj ⁻¹' {x₀} : Set _) := rfl

/-- The action of `fibreFunctor` is the monodromy. -/
lemma fibreFunctor_ρ (p : CoveringSpace X) (g : FundamentalGroup X x₀)
    (e : (p.proj ⁻¹' {x₀} : Set _)) :
    ((fibreFunctor x₀).obj p).ρ g e = p.isCoveringMap_proj.monodromy g.toPath e := rfl

/-- The action of `G` on the underlying set of an object of `Action (Type u) G`. -/
instance vMulAction {G : Type u} [Group G] (A : Action (Type u) G) : MulAction G A.V :=
  inferInstanceAs (MulAction G (ToType A))

/-- The covering `P ×^G A` attached to a set `A` with an action of `G = π₁(X, x₀)`, where `P` is
the universal covering based at `x₀`. -/
abbrev AssocTot (A : Action (Type u) (FundamentalGroup X x₀)) : Type u :=
  BalancedProduct (FundamentalGroup X x₀) (UniversalCover x₀) A.V

/-- The discrete topology on a set with an action. -/
abbrev discreteTop (A : Action (Type u) (FundamentalGroup X x₀)) : TopologicalSpace A.V := ⊥

/-- The topology of `P ×^G A`, quotient of `P × A` with `A` discrete. -/
instance (A : Action (Type u) (FundamentalGroup X x₀)) : TopologicalSpace (AssocTot x₀ A) :=
  letI := discreteTop x₀ A
  inferInstanceAs (TopologicalSpace (Quotient
    (MulAction.orbitRel (FundamentalGroup X x₀) (UniversalCover x₀ × A.V))))

/-- The projection of `P ×^G A` on `X`. -/
def assocProj (A : Action (Type u) (FundamentalGroup X x₀)) : AssocTot x₀ A → X :=
  BalancedProduct.proj A.V fun g e => UniversalCover.proj_smul g e

variable [PathConnectedSpace X] [LocallyPathConnectedSpace X] [SemilocallySimplyConnectedSpace X]

lemma isCoveringMap_assocProj (A : Action (Type u) (FundamentalGroup X x₀)) :
    IsCoveringMap (assocProj x₀ A) :=
  letI := discreteTop x₀ A
  haveI : DiscreteTopology A.V := ⟨rfl⟩
  BalancedProduct.isCoveringMap_proj A.V _ UniversalCover.isQuotientCoveringMap

/-- `P ×^G A` as a covering of `X`. -/
def assocCover (A : Action (Type u) (FundamentalGroup X x₀)) : CoveringSpace X :=
  CoveringSpace.mk (TopCat.ofHom ⟨assocProj x₀ A, (isCoveringMap_assocProj x₀ A).continuous⟩)
    (isCoveringMap_assocProj x₀ A)

/-- The fibre of `P ×^G A` at `x₀` is `A`, by `a ↦ [z, a]`, `z` the base point of `P`. -/
def assocFibre (A : Action (Type u) (FundamentalGroup X x₀)) :
    A.V ≃ (assocProj x₀ A ⁻¹' {x₀} : Set _) := by
  unfold assocProj
  exact BalancedProduct.fiberEquiv A.V _ (fun h => UniversalCover.proj_eq_iff_mem_orbit.mp h)
    (UniversalCover.basepointLift x₀)

omit [PathConnectedSpace X] [LocallyPathConnectedSpace X] [SemilocallySimplyConnectedSpace X] in
lemma assocFibre_coe (A : Action (Type u) (FundamentalGroup X x₀)) (a : A.V) :
    (assocFibre x₀ A a : AssocTot x₀ A) = BalancedProduct.mk (FundamentalGroup X x₀)
      (UniversalCover.basepointLift x₀ : UniversalCover x₀) a :=
  BalancedProduct.fiberEquiv_apply_coe A.V _
    (fun h => UniversalCover.proj_eq_iff_mem_orbit.mp h) _ a

/-- The identification of the fibre of `P ×^G A` with `A` is equivariant. -/
lemma monodromy_assocFibre (A : Action (Type u) (FundamentalGroup X x₀))
    (g : FundamentalGroup X x₀) (a : A.V) :
    (isCoveringMap_assocProj x₀ A).monodromy g.toPath (assocFibre x₀ A a) =
      assocFibre x₀ A (g • a) := by
  let _ := discreteTop x₀ A
  let ι : C(UniversalCover x₀, AssocTot x₀ A) :=
    ⟨fun e => BalancedProduct.mk (FundamentalGroup X x₀) e a,
      continuous_quotient_mk'.comp (continuous_id.prodMk continuous_const)⟩
  have hcomp : assocProj x₀ A ∘ ι = UniversalCover.proj :=
    funext fun e => BalancedProduct.proj_mk A.V _ e a
  have key := IsCoveringMap.fiberMap_monodromy (UniversalCover.isCoveringMap x₀)
    (isCoveringMap_assocProj x₀ A) ι hcomp g.toPath (UniversalCover.basepointLift x₀)
  have hbase : assocFibre x₀ A a =
      Function.fiberMap ι hcomp x₀ (UniversalCover.basepointLift x₀) := by
    refine Subtype.ext ?_
    rw [Function.fiberMap_apply_coe]
    exact assocFibre_coe x₀ A a
  rw [hbase, ← key]
  refine Subtype.ext ?_
  rw [Function.fiberMap_apply_coe]
  refine Eq.trans ?_ (assocFibre_coe x₀ A (g • a)).symm
  change BalancedProduct.mk (FundamentalGroup X x₀)
      ((UniversalCover.isCoveringMap x₀).monodromy g.toPath (UniversalCover.basepointLift x₀) :
        UniversalCover x₀) a =
    BalancedProduct.mk (FundamentalGroup X x₀)
      (UniversalCover.basepointLift x₀ : UniversalCover x₀) (g • a)
  rw [UniversalCover.monodromy_basepointLift, BalancedProduct.mk_smul_left, inv_inv]

/-- The fibre of `P ×^G A` is `A`, as a set with an action of `G`. -/
def fibreAssocIso (A : Action (Type u) (FundamentalGroup X x₀)) :
    (fibreFunctor x₀).obj (assocCover x₀ A) ≅ A :=
  (Action.mkIso (M := A) (N := (fibreFunctor x₀).obj (assocCover x₀ A))
    (assocFibre x₀ A).toIso fun g => by
      ext a
      exact (monodromy_assocFibre x₀ A g a).symm).symm

/-- PqCQM3Pcl6Q-12232 (3:23:52) [thm], URU5jgTvjhU-26650 (7:24:10) [thm] For a path-connected,
locally path-connected and semilocally simply connected space `X`, taking the fibre at `x₀` with its
monodromy action is an equivalence from the coverings of `X` to the `π₁(X, x₀)`-sets. -/
@[buffalo "PqCQM3Pcl6Q-12232", buffalo "URU5jgTvjhU-26650"]
instance fibreFunctor_isEquivalence : (fibreFunctor x₀).IsEquivalence := by
  have := Groupoid.isEquivalence_singleObjFunctor (C := FundamentalGroupoid X)
    (FundamentalGroupoid.mk x₀) (FundamentalGroupoid.nonempty_hom _)
  have h₁ : (fibreFunctor x₀).Full := by unfold fibreFunctor; infer_instance
  have h₂ : (fibreFunctor x₀).Faithful := by unfold fibreFunctor; infer_instance
  have h₃ : (fibreFunctor x₀).EssSurj := ⟨fun A => ⟨_, ⟨fibreAssocIso x₀ A⟩⟩⟩
  exact {}

/-- The coverings of `X` are the `π₁(X, x₀)`-sets (12232). -/
def coveringEquiv : CoveringSpace X ≌ Action (Type u) (FundamentalGroup X x₀) :=
  (fibreFunctor x₀).asEquivalence

/-- PqCQM3Pcl6Q-12232 (3:23:52) [thm] The inverse of the equivalence sends a `G`-set `A` to
`P ×^G A`, `P` the universal covering based at `x₀`. -/
@[buffalo "PqCQM3Pcl6Q-12232"]
def coveringEquiv_inverse (A : Action (Type u) (FundamentalGroup X x₀)) :
    (coveringEquiv x₀).inverse.obj A ≅ assocCover x₀ A :=
  (coveringEquiv x₀).inverse.mapIso (fibreAssocIso x₀ A).symm ≪≫
    ((coveringEquiv x₀).unitIso.app (assocCover x₀ A)).symm

/-- PqCQM3Pcl6Q-12552 (3:29:12) [prop] The classifying topos `B_G` of a discrete group is the
category of coverings of a space `X` with `π₁(X, x₀) = G`. -/
@[buffalo "PqCQM3Pcl6Q-12552"]
def coveringEquivBG {G : Type u} [Group G] (e : G ≃* FundamentalGroup X x₀) :
    CoveringSpace X ≌ BG G :=
  (coveringEquiv x₀).trans (Action.resEquiv (Type u) e)

/-! ### Subgroups and pointed connected coverings -/

section Subgroups

variable {E F : Type u} [TopologicalSpace E] [TopologicalSpace F]

/-- The subgroup of `π₁(X, x₀)` defined by a covering `p : E → X` with a point `e₀` over `x₀`: the
image of `π₁(E, e₀)`. -/
def coveringSubgroup {p : E → X} (hp : IsCoveringMap p) {e₀ : E} (he : p e₀ = x₀) :
    Subgroup (FundamentalGroup X x₀) :=
  (FundamentalGroup.mapOfEq ⟨p, hp.continuous⟩ he).range

omit [PathConnectedSpace X] [SemilocallySimplyConnectedSpace X] in
/-- PqCQM3Pcl6Q-12618 (3:30:18) [prop] Two connected coverings with a point over `x₀` are isomorphic
as pointed coverings if and only if they define the same subgroup of `π₁(X, x₀)`. -/
@[buffalo "PqCQM3Pcl6Q-12618"]
theorem pointedCovering_iff [PathConnectedSpace E] [PathConnectedSpace F] {p : E → X} {q : F → X}
    (hp : IsCoveringMap p) (hq : IsCoveringMap q) {e₀ : E} {f₀ : F} (he : p e₀ = x₀)
    (hf : q f₀ = x₀) :
    (∃ h : E ≃ₜ F, h e₀ = f₀ ∧ q ∘ h = p) ↔
      coveringSubgroup x₀ hp he = coveringSubgroup x₀ hq hf := by
  have := hp.isLocalHomeomorph.locallyPathConnectedSpace
  have := hq.isLocalHomeomorph.locallyPathConnectedSpace
  exact IsCoveringMap.exists_homeomorph_comp_eq_iff_range_eq hp hq he hf

/-- The covering `P/H → X`, `P` the universal covering and `H` a subgroup of `π₁(X, x₀)`. -/
lemma isCoveringMap_quotient (H : Subgroup (FundamentalGroup X x₀)) :
    IsCoveringMap (UniversalCover.subgroupQuotientProj x₀ H) :=
  (UniversalCover.isQuotientCoveringMap (x₀ := x₀)).isCoveringMap_of_comp
    (UniversalCover.isQuotientCoveringMap_subgroupQuotientMap x₀ H)
    (UniversalCover.subgroupQuotientProj_comp_subgroupQuotientMap x₀ H)

omit [PathConnectedSpace X] in
instance (H : Subgroup (FundamentalGroup X x₀)) :
    PathConnectedSpace (UniversalCover.SubgroupQuotient x₀ H) :=
  (Quotient.mk'_surjective (s := MulAction.orbitRel H _)).pathConnectedSpace
    continuous_quotient_mk'

/-- PqCQM3Pcl6Q-12815 (3:33:35) [prop], PqCQM3Pcl6Q-12618 (3:30:18) [prop] For a subgroup `H` of
`G = π₁(X, x₀)`, let `P` be the universal covering. Then `P/H → X` is a connected covering `X'` with
a point `x'` over `x₀`; the map `π₁(X', x') → π₁(X, x₀)` is injective with image `H`; the fibre at
`x₀` is `G/H`; and `P → P/H` is a principal covering with group `H`. So when `P` is contractible,
that is when `X` is a classifying space of `G`, the covering `X'` is a classifying space of `H`. -/
@[buffalo "PqCQM3Pcl6Q-12815", buffalo "PqCQM3Pcl6Q-12618"]
theorem subgroup_covering (H : Subgroup (FundamentalGroup X x₀)) :
    ∃ (E : Type u) (_ : TopologicalSpace E) (p : E → X) (hp : IsCoveringMap p) (e₀ : E)
      (he : p e₀ = x₀) (π : UniversalCover x₀ → E), PathConnectedSpace E ∧
        Function.Injective (FundamentalGroup.mapOfEq ⟨p, hp.continuous⟩ he) ∧
        coveringSubgroup x₀ hp he = H ∧
        Nonempty ((p ⁻¹' {x₀} : Set E) ≃ FundamentalGroup X x₀ ⧸ H) ∧
        IsQuotientCoveringMap π H ∧ p ∘ π = UniversalCover.proj := by
  have hp := isCoveringMap_quotient x₀ H
  have hr : coveringSubgroup x₀ hp (UniversalCover.subgroupQuotientProj_basepoint x₀ H) = H :=
    UniversalCover.range_mapOfEq_subgroupQuotientProj x₀ H
  refine ⟨UniversalCover.SubgroupQuotient x₀ H, inferInstance,
    UniversalCover.subgroupQuotientProj x₀ H, hp, UniversalCover.SubgroupQuotient.basepoint x₀ H,
    UniversalCover.subgroupQuotientProj_basepoint x₀ H, UniversalCover.subgroupQuotientMap x₀ H,
    inferInstance, ?_, hr, ⟨?_⟩,
    UniversalCover.isQuotientCoveringMap_subgroupQuotientMap x₀ H,
    UniversalCover.subgroupQuotientProj_comp_subgroupQuotientMap x₀ H⟩
  · exact IsCoveringMap.mapOfEq_injective hp _
  · exact (IsCoveringMap.fiberEquivQuotientRange hp
      ⟨_, UniversalCover.subgroupQuotientProj_basepoint x₀ H⟩).trans
      (Subgroup.quotientEquivOfEq hr)

/-- PqCQM3Pcl6Q-12618 (3:30:18) [prop] For a connected covering `p : E → X` with a point `e₀` over
`x₀`, defining the subgroup `H` of `G = π₁(X, x₀)`, the topos `B_G/(G/H)` is equivalent to the
category of coverings of `E`. -/
@[buffalo "PqCQM3Pcl6Q-12618"]
def coveringsOfCovering [PathConnectedSpace E] {p : E → X} (hp : IsCoveringMap p) {e₀ : E}
    (he : p e₀ = x₀) :
    Over (quotAction (coveringSubgroup x₀ hp he)) ≌ CoveringSpace (TopCat.of E) :=
  haveI : LocallyPathConnectedSpace (TopCat.of E) := hp.isLocalHomeomorph.locallyPathConnectedSpace
  haveI : SemilocallySimplyConnectedSpace (TopCat.of E) := hp.semilocallySimplyConnectedSpace
  haveI : PathConnectedSpace (TopCat.of E) := ‹PathConnectedSpace E›
  (BG_over_quotient (coveringSubgroup x₀ hp he)).trans
    (coveringEquivBG (X := TopCat.of E) e₀
      (MonoidHom.ofInjective (IsCoveringMap.mapOfEq_injective hp he)).symm).symm

end Subgroups

end Buffalo.Topos.Monodromy
