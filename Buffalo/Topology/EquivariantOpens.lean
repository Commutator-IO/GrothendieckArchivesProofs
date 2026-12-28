/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.Topology.EquivariantPoints
import Grothendieck.Attr

/-!
# Buffalo, topos theory: the space of points of `Top(X, G)`

## Main results

* `isOpen_iff_pointOpen`: the topology of the set of isomorphism classes of points of `Top(X, G)`,
  whose open sets are given by the subobjects of the final object, is the quotient topology of
  `X/G`;
* `classifying_unique_point`: the topos `B_G` has a single point up to isomorphism, whose group of
  automorphisms is `G`.

## References

* Alexander Grothendieck, *Topos theory*, course at SUNY Buffalo, 1973.
-/

@[expose] public section

open CategoryTheory Limits TopologicalSpace

noncomputable section

universe u

namespace Buffalo.Topos.Equivariant

open Buffalo.Topos.Part03

variable {X : Type u} [TopologicalSpace X] {G : Type u} [Group G] [MulAction G X]
  [ContinuousConstSMul G X]

/-- The set of isomorphism classes of points `φ` of `Top(X, G)` such that `φ(U)` is not empty. For
`U` a subobject of the final object, these are the open sets of the set of isomorphism classes of
points. -/
def pointOpen (U : EquivEtale X G) : Set (Quotient (isoSetoid X G)) :=
  {q | Quotient.liftOn q (fun φ : FibreFunctor X G => Nonempty (φ.functor.obj U))
    fun _ _ h => propext (h.some.app U).toEquiv.nonempty_congr}

lemma mem_pointOpen_pointsEquiv [QuasiSober X] [T0Space X] (U : EquivEtale X G) (x : X) :
    pointsEquiv (Quotient.mk (MulAction.orbitRel G X) x) ∈ pointOpen U ↔ x ∈ Set.range U.p :=
  show Nonempty ((fibre G x).obj U) ↔ _ from
    ⟨fun ⟨e⟩ => ⟨e.val, e.property⟩, fun ⟨e, he⟩ => ⟨⟨e, he⟩⟩⟩

/-- An open subset of `X` stable under `G`, as an equivariant étale space over `X`. -/
def invariantOpen (W : Set X) (hW : IsOpen W) (h : ∀ (g : G), ∀ x ∈ W, g • x ∈ W) :
    EquivEtale X G where
  E := W
  top := inferInstance
  act :=
    { smul := fun g x => ⟨g • x.val, h g x.val x.property⟩
      one_smul := fun x => Subtype.ext (one_smul G x.val)
      mul_smul := fun a b x => Subtype.ext (mul_smul a b x.val) }
  p := Subtype.val
  etale := hW.isOpenEmbedding_subtypeVal.isLocalHomeomorph
  cont g := ((continuous_const_smul g).comp continuous_subtypeVal).subtype_mk _
  equivariant _ _ := rfl

lemma mono_terminal_of_injective (U : EquivEtale X G) (hU : Function.Injective U.p) :
    Mono (terminal.from U) :=
  ⟨fun a b _ => hom_ext fun e => hU ((p_fn a e).trans (p_fn b e).symm)⟩

/-- PqCQM3Pcl6Q-3136 (0:52:16) [rem] For `X` sober, the topology on the set of isomorphism classes
of points of `Top(X, G)`, whose open sets are given by the subobjects of the final object, is the
quotient topology of `X/G`. -/
@[buffalo "PqCQM3Pcl6Q-3136"]
theorem isOpen_iff_pointOpen [QuasiSober X] [T0Space X]
    (S : Set (MulAction.orbitRel.Quotient G X)) :
    IsOpen S ↔ ∃ U : EquivEtale X G, Mono (terminal.from U) ∧
      S = pointsEquiv ⁻¹' pointOpen U := by
  constructor
  · intro hS
    have h (g : G) (x : X) : Quotient.mk (MulAction.orbitRel G X) (g • x) = Quotient.mk _ x :=
      Quotient.sound (MulAction.orbitRel_apply.2 (MulAction.mem_orbit x g))
    refine ⟨invariantOpen (Quotient.mk (MulAction.orbitRel G X) ⁻¹' S)
      (hS.preimage continuous_quotient_mk') (fun g x hx => ?_),
      mono_terminal_of_injective _ Subtype.val_injective, ?_⟩
    · rw [Set.mem_preimage, h]
      exact hx
    · ext ⟨x⟩
      refine Iff.trans ?_ (mem_pointOpen_pointsEquiv _ x).symm
      exact Subtype.range_val.symm ▸ Iff.rfl
  · rintro ⟨U, -, rfl⟩
    refine isOpen_coinduced.2 ?_
    have : Quotient.mk (MulAction.orbitRel G X) ⁻¹' (pointsEquiv ⁻¹' pointOpen U) =
        Set.range U.p := Set.ext fun x => mem_pointOpen_pointsEquiv U x
    exact this ▸ U.etale.isOpenMap.isOpen_range

section Classifying

/-- URU5jgTvjhU-34728 (9:38:48) [ex] The topos `B_G = Top(pt, G)` has a single point up to
isomorphism, and the group of the automorphisms of this point is `G`; hence, if `G ≠ 1`, `B_G` is
not the final topos, whose points have no non-trivial automorphism. -/
@[buffalo "URU5jgTvjhU-34728"]
theorem classifying_unique_point [Unique X] :
    (∀ φ ψ : FibreFunctor X G, Nonempty (φ.functor ≅ ψ.functor)) ∧
      ∀ φ : FibreFunctor X G, Nonempty (Aut φ.functor ≃* G) := by
  have : DiscreteTopology X := Subsingleton.discreteTopology
  have h (φ : FibreFunctor X G) : Nonempty (fibre G (default : X) ≅ φ.functor) := by
    have := φ.finiteLimits
    have := φ.colimits
    obtain ⟨x, hx⟩ := exists_iso_fibre φ.functor
    rwa [Subsingleton.elim x default] at hx
  refine ⟨fun φ ψ => ⟨(h φ).some.symm ≪≫ (h ψ).some⟩, fun φ => ⟨?_⟩⟩
  have h1 : MulAction.stabilizer G (default : X) = ⊤ :=
    eq_top_iff.2 fun g _ => MulAction.mem_stabilizer_iff.2 (Subsingleton.elim _ _)
  exact (h φ).some.symm.conjAut.trans ((autFibreEquiv default).symm.trans
    ((MulEquiv.subgroupCongr h1).trans Subgroup.topEquiv))

end Classifying

end Buffalo.Topos.Equivariant
