/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import Buffalo.AlgebraicGeometry.GroupesPart03eStacks
public import Buffalo.AlgebraicGeometry.GroupesPart03k
import Grothendieck.Attr

/-!
# Buffalo lectures, algebraic groups, part 2: the points of the scheme of connected components

Entry `3ULFIl_2Wis-5148` of `docs/buffalo-groupes/index.tex` (session of 11 July 1973).

## Main definitions

* `ComponentFamily X S'`: the open and closed subsets of `X × S'` whose fibres above `S'` are
  (non-empty and) geometrically connected.

## Main results

* `isIso_of_etale_geometricallyConnected`: an étale morphism `p` is an isomorphism as soon as
  `p ∘ s` is geometrically connected for some surjective `s`.
* `IsEtalePiZero.toFamily_bijective`: `π₀(X/k)(S')` is the set of these subsets.

## References

* the Buffalo lectures on algebraic groups (1973), video `3ULFIl_2Wis`
-/

@[expose] public section

namespace Buffalo.Groupes.Part03

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CartesianMonoidalCategory
  MonoidalCategory Topology Part02 Part02.EtalePi

universe u

/-- An étale morphism `p : V → S` is an isomorphism if there is a surjective morphism `s` to `V`
such that `s ≫ p` is geometrically connected. -/
theorem isIso_of_etale_geometricallyConnected {C V S : Scheme.{u}} (s : C ⟶ V) (p : V ⟶ S)
    [Etale p] [Surjective s] (h : GeometricallyConnected (s ≫ p)) : IsIso p := by
  have hp : Surjective p := by
    have h1 : Surjective (s ≫ p) := by
      refine ⟨fun y ↦ ?_⟩
      have : ConnectedSpace ↥(pullback (s ≫ p) (S.fromSpecResidueField y)) :=
        pullback_of_geometrically h.geometrically_connectedSpace (S.residueField y) _
      obtain ⟨z⟩ := (inferInstance :
        Nonempty ↥(pullback (s ≫ p) (S.fromSpecResidueField y)))
      refine ⟨pullback.fst (s ≫ p) _ z, ?_⟩
      rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply]
      exact (S.range_fromSpecResidueField y).le ⟨_, rfl⟩
    exact .of_comp s p
  have hs : Surjective (pullback.diagonal p) := by
    refine ⟨fun z ↦ ?_⟩
    let M := (pullback p p).residueField z
    let Ω : Type u := AlgebraicClosure M
    let e : Spec (.of Ω) ⟶ pullback p p :=
      Spec.map (CommRingCat.ofHom (algebraMap M Ω)) ≫ (pullback p p).fromSpecResidueField z
    let a := e ≫ pullback.fst p p
    let b := e ≫ pullback.snd p p
    let t := a ≫ p
    have hab : b ≫ p = t := by simp only [t, a, b, Category.assoc, pullback.condition]
    let Y : Over (Spec (.of Ω)) := Over.mk (pullback.snd p t)
    have hY : Etale Y.hom := (inferInstance : Etale (pullback.snd p t))
    have h1 : ConnectedSpace ↥(pullback (s ≫ p) t) :=
      pullback_of_geometrically h.geometrically_connectedSpace Ω t
    have h2 := (isPullback_lift_fst s p (s ≫ p) rfl t).flip
    have h3 := MorphismProperty.of_isPullback (P := @Surjective) h2.flip ‹_›
    have h4 : ConnectedSpace Y.left := @connectedSpace_of_surjective _ _ _ h3 h1
    have h5 : DiscreteTopology Y.left := discrete_of_etale Y
    have h6 : Subsingleton Y.left := PreconnectedSpace.trivial_of_discrete
    let a₁ : sp Ω Ω ⟶ Y := Over.homMk (pullback.lift a (𝟙 _) (Category.id_comp _).symm)
      ((pullback.lift_snd _ _ _).trans (Spec.map_id _).symm)
    let a₂ : sp Ω Ω ⟶ Y := Over.homMk (pullback.lift b (𝟙 _) (hab.trans (Category.id_comp _).symm))
      ((pullback.lift_snd _ _ _).trans (Spec.map_id _).symm)
    obtain ⟨σ, hσ⟩ := (under_eq_iff Y a₁ a₂).mp (Subsingleton.elim _ _)
    have h7 : σ = 1 := AlgEquiv.ext fun x ↦ σ.commutes x
    rw [h7, one_smul] at hσ
    have h8 : a₂.left ≫ pullback.fst p t = a₁.left ≫ pullback.fst p t := by rw [hσ]
    have h9 : b = a := by
      simpa only [a₁, a₂, Over.homMk_left, pullback.lift_fst] using h8
    have h10 : a ≫ pullback.diagonal p = e := by
      ext1
      · rw [Category.assoc, pullback.diagonal_fst, Category.comp_id]
      · rw [Category.assoc, pullback.diagonal_snd, Category.comp_id]
        exact h9.symm
    let o : Spec (.of Ω) := (default : PrimeSpectrum Ω)
    refine ⟨a o, ?_⟩
    rw [← Scheme.Hom.comp_apply, h10, Scheme.Hom.comp_apply]
    exact ((pullback p p).range_fromSpecResidueField z).le ⟨_, rfl⟩
  have h1 : IsIso (pullback.diagonal p) :=
    (isIso_iff_isOpenImmersion_and_surjective _).2 ⟨inferInstance, hs⟩
  have h2 : Mono p := (pullback.isIso_diagonal_iff p).1 h1
  exact (isIso_iff_isOpenImmersion_and_surjective _).2 ⟨IsOpenImmersion.of_flat_of_mono p, hp⟩

variable {k : Type u} [Field k]

/-- The open and closed subsets of `X × S'` whose fibres above `S'` are non-empty and geometrically
connected. (Connected spaces are not empty.) -/
def ComponentFamily (X S' : Over (Spec (.of k))) : Type u :=
  {C : (X ⊗ S').left.Opens // IsClosed (C : Set (X ⊗ S').left) ∧
    GeometricallyConnected (C.ι ≫ (snd X S').left)}

section

variable {X T : Over (Spec (.of k))} (q : X ⟶ T) {S' : Over (Spec (.of k))} (s : S' ⟶ T)

/-- The graph morphism `X ×_T S' → X × S'`. -/
noncomputable def graphι : pullback q.left s.left ⟶ (X ⊗ S').left :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _) (by
    rw [← Over.w q, ← Over.w s, pullback.condition_assoc])

theorem graphι_fst : graphι q s ≫ (fst X S').left = pullback.fst _ _ := pullback.lift_fst _ _ _

theorem graphι_snd : graphι q s ≫ (snd X S').left = pullback.snd _ _ := pullback.lift_snd _ _ _

theorem graphι_isPullback : IsPullback (pullback.fst q.left s.left ≫ q.left) (graphι q s)
    (pullback.diagonal T.hom) (q ⊗ₘ s).left := by
  have h1 : ((q ⊗ₘ s).left ≫ pullback.fst T.hom T.hom) = (fst X S').left ≫ q.left := by
    have := congrArg CommaMorphism.left (tensorHom_fst q s)
    exact this
  have h2 : ((q ⊗ₘ s).left ≫ pullback.snd T.hom T.hom) = (snd X S').left ≫ s.left := by
    have := congrArg CommaMorphism.left (tensorHom_snd q s)
    exact this
  refine ⟨⟨?_⟩, ⟨PullbackCone.IsLimit.mk _ (fun c ↦ pullback.lift (c.snd ≫ (fst X S').left)
    (c.snd ≫ (snd X S').left) ?_) (fun c ↦ ?_) (fun c ↦ ?_) (fun c m h3 h4 ↦ ?_)⟩⟩
  · refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, pullback.diagonal_fst, Category.comp_id, Category.assoc, h1,
        ← Category.assoc, graphι_fst]
    · rw [Category.assoc, pullback.diagonal_snd, Category.comp_id, Category.assoc, h2,
        ← Category.assoc, graphι_snd, pullback.condition]
  · have h5 := c.condition =≫ pullback.fst _ _
    have h6 := c.condition =≫ pullback.snd _ _
    rw [Category.assoc, pullback.diagonal_fst, Category.comp_id, Category.assoc, h1] at h5
    rw [Category.assoc, pullback.diagonal_snd, Category.comp_id, Category.assoc, h2] at h6
    rw [Category.assoc, Category.assoc, ← h5, ← h6]
  · have h5 := c.condition =≫ pullback.fst _ _
    rw [Category.assoc, pullback.diagonal_fst, Category.comp_id, Category.assoc, h1] at h5
    rw [pullback.lift_fst_assoc, Category.assoc, h5]
  · refine pullback.hom_ext ?_ ?_
    · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (graphι_fst q s)).trans
        (pullback.lift_fst _ _ _))
    · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (graphι_snd q s)).trans
        (pullback.lift_snd _ _ _))
  · refine pullback.hom_ext ?_ ?_
    · rw [pullback.lift_fst, ← h4, Category.assoc, graphι_fst]
    · rw [pullback.lift_snd, ← h4, Category.assoc, graphι_snd]

instance graphι_isOpenImmersion [Etale T.hom] : IsOpenImmersion (graphι q s) :=
  MorphismProperty.of_isPullback (graphι_isPullback q s)
    (inferInstance : IsOpenImmersion (pullback.diagonal T.hom))

theorem isClosed_range_graphι [Etale T.hom] : IsClosed (Set.range (graphι q s)) := by
  have h1 : Etale (T ⊗ T).hom :=
    inferInstanceAs (Etale (pullback.fst T.hom T.hom ≫ T.hom))
  have h2 : DiscreteTopology (T ⊗ T).left := discrete_of_etale _
  have h3 : Set.range (graphι q s) =
      (q ⊗ₘ s).left ⁻¹' Set.range (pullback.diagonal T.hom) := by
    refine Set.Subset.antisymm ?_ fun z ⟨t, ht⟩ ↦ ?_
    · rintro _ ⟨z, rfl⟩
      refine ⟨(pullback.fst q.left s.left ≫ q.left) z, ?_⟩
      rw [← Scheme.Hom.comp_apply, (graphι_isPullback q s).w, Scheme.Hom.comp_apply]
    · obtain ⟨w, -, hw⟩ := exists_point_of_isPullback (graphι_isPullback q s) t z ht
      exact ⟨w, hw⟩
  rw [h3]
  exact (isClosed_discrete _).preimage (q ⊗ₘ s).left.continuous

end

section

variable {X T : Over (Spec (.of k))} {q : X ⟶ T}

/-- The subset of `X × S'` attached to a point `s : S' → π₀(X/k)`: the inverse image of the graph
of `s`. -/
noncomputable def IsEtalePiZero.toFamily (hq : IsEtalePiZero q) {S' : Over (Spec (.of k))}
    (s : S' ⟶ T) : ComponentFamily X S' :=
  have := hq.etale
  ⟨(graphι q s).opensRange, by
    rw [Scheme.Hom.coe_opensRange]
    exact isClosed_range_graphι q s, by
    have h1 : (graphι q s).opensRange.ι ≫ (snd X S').left =
        (graphι q s).isoOpensRange.inv ≫ pullback.snd q.left s.left := by
      rw [← graphι_snd, ← Category.assoc, Scheme.Hom.isoOpensRange_inv_comp]
    have h2 : GeometricallyConnected (pullback.snd q.left s.left) :=
      MorphismProperty.of_isPullback (.of_hasPullback q.left s.left) hq.connected
    rw [h1]
    have := MorphismProperty.IsStableUnderBaseChange.respectsIso (P := @GeometricallyConnected)
    exact MorphismProperty.RespectsIso.precomp _ _ _ h2⟩

/-- 3ULFIl_2Wis-5148 (1:25:48) [prop] Let `q : X → π₀(X/k)` be the étale scheme of connected
components. For every `k`-scheme `S'`, the points of `π₀(X/k)` with values in `S'` correspond to the
open and closed subsets of `X × S'` whose fibres above `S'` are non-empty and geometrically
connected. -/
@[buffalo "3ULFIl_2Wis-5148"]
theorem IsEtalePiZero.toFamily_bijective (hq : IsEtalePiZero q) (S' : Over (Spec (.of k))) :
    Function.Bijective fun s : S' ⟶ T ↦ hq.toFamily s := by
  have := hq.etale
  have := hq.connected
  have hqo := hq.universallyOpen
  constructor
  · intro s s' h
    have h1 : (graphι q s).opensRange = (graphι q s').opensRange := congrArg Subtype.val h
    let j := IsOpenImmersion.lift (graphι q s') (graphι q s) (by
      rw [← Scheme.Hom.coe_opensRange, ← Scheme.Hom.coe_opensRange, h1])
    have hj : j ≫ graphι q s' = graphι q s := IsOpenImmersion.lift_fac _ _ _
    have h2 : j ≫ pullback.fst _ _ = pullback.fst q.left s.left := by
      rw [← graphι_fst, ← graphι_fst, reassoc_of% hj]
    have h3 : j ≫ pullback.snd _ _ = pullback.snd q.left s.left := by
      rw [← graphι_snd, ← graphι_snd, reassoc_of% hj]
    have h4 : Flat (pullback.snd q.left s.left) := 
      MorphismProperty.of_isPullback (.of_hasPullback q.left s.left) hq.flat
    have h5 : Surjective (pullback.snd q.left s.left) := by
      have : Surjective q.left := inferInstance
      infer_instance
    have h6 := Flat.epi_of_flat_of_surjective (pullback.snd q.left s.left)
    ext1
    rw [← cancel_epi (pullback.snd q.left s.left), ← pullback.condition]
    conv_rhs => rw [← h3, Category.assoc, ← pullback.condition, reassoc_of% h2]
  · rintro ⟨C, hC, hCc⟩
    let v : (C : Scheme.{u}) ⟶ (T ⊗ S').left := C.ι ≫ (q ▷ S').left
    have hv : UniversallyOpen (q ▷ S').left :=
      MorphismProperty.of_isPullback ((isPullback_whiskerRight q S').map (Over.forget _)) hqo
    let V : (T ⊗ S').left.Opens := ⟨Set.range v, v.isOpenMap.isOpen_range⟩
    let a : (C : Scheme.{u}) ⟶ V := IsOpenImmersion.lift V.ι v (by rw [Scheme.Opens.range_ι]; rfl)
    have ha : a ≫ V.ι = v := IsOpenImmersion.lift_fac _ _ _
    have ha' : Surjective a := ⟨fun ⟨y, x, hx⟩ ↦ ⟨x, V.ι.isEmbedding.injective (by
      rw [← Scheme.Hom.comp_apply, ha, hx]; rfl)⟩⟩
    let p : (V : Scheme.{u}) ⟶ S'.left := V.ι ≫ (snd T S').left
    have hp0 : Etale (snd T S').left := inferInstanceAs (Etale (pullback.snd T.hom S'.hom))
    have hp : Etale p := inferInstance
    have hap : a ≫ p = C.ι ≫ (snd X S').left := by
      rw [reassoc_of% ha, Category.assoc, ← Over.comp_left, whiskerRight_snd]
    have hi : IsIso p := isIso_of_etale_geometricallyConnected a p (by rwa [hap])
    let s : S' ⟶ T := Over.homMk (inv p ≫ V.ι ≫ (fst T S').left) (by
      have h1 : (fst T S').left ≫ T.hom = (T ⊗ S').hom := Over.w _
      have h2 : (snd T S').left ≫ S'.hom = (T ⊗ S').hom := Over.w _
      rw [Category.assoc, Category.assoc, h1, IsIso.inv_comp_eq, Category.assoc, h2])
    have hs : p ≫ s.left = V.ι ≫ (fst T S').left := by simp [s]
    have hCs : (C.ι ≫ (fst X S').left) ≫ q.left = (C.ι ≫ (snd X S').left) ≫ s.left := by
      have h1 : (q ▷ S').left ≫ (fst T S').left = (fst X S').left ≫ q.left :=
        congrArg CommaMorphism.left (whiskerRight_fst q S')
      have h2 : a ≫ p ≫ s.left = (C.ι ≫ (q ▷ S').left) ≫ (fst T S').left :=
        (congrArg (a ≫ ·) hs).trans ((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ (fst T S').left) ha))
      exact ((Category.assoc _ _ _).trans (congrArg (C.ι ≫ ·) h1.symm)).trans
        ((Category.assoc _ _ _).symm.trans (h2.symm.trans
          ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ s.left) hap))))
    let l : (C : Scheme.{u}) ⟶ pullback q.left s.left := pullback.lift _ _ hCs
    have hl : l ≫ graphι q s = C.ι := by
      refine pullback.hom_ext ?_ ?_
      · exact (Category.assoc _ _ _).trans ((congrArg (l ≫ ·) (graphι_fst q s)).trans
          (pullback.lift_fst _ _ _))
      · exact (Category.assoc _ _ _).trans ((congrArg (l ≫ ·) (graphι_snd q s)).trans
          (pullback.lift_snd _ _ _))
    refine ⟨s, Subtype.ext (TopologicalSpace.Opens.ext ?_)⟩
    change ((graphι q s).opensRange : Set (X ⊗ S').left) = (C : Set (X ⊗ S').left)
    rw [Scheme.Hom.coe_opensRange]
    refine Set.Subset.antisymm ?_ fun z hz ↦ ⟨l ⟨z, hz⟩,
      congrArg (fun φ : (C : Scheme.{u}) ⟶ (X ⊗ S').left ↦ φ ⟨z, hz⟩) hl⟩
    rintro _ ⟨z, rfl⟩
    -- the fibre of `X ×_T S' → S'` is connected
    let r := pullback.snd q.left s.left
    have hr : GeometricallyConnected r :=
      MorphismProperty.of_isPullback (.of_hasPullback q.left s.left) hq.connected
    have hf : ConnectedSpace (r.fiber (r z)) :=
      pullback_of_geometrically hr.geometrically_connectedSpace (S'.left.residueField (r z)) _
    let D : Set (r.fiber (r z)) := (r.fiberι (r z) ≫ graphι q s) ⁻¹' C
    have hD : IsClopen D := ⟨hC.preimage (Scheme.Hom.continuous _),
      C.isOpen.preimage (Scheme.Hom.continuous _)⟩
    have hD' : D.Nonempty := by
      have : Surjective (C.ι ≫ (snd X S').left) := by rw [← hap]; infer_instance
      obtain ⟨c, hc⟩ := this.surj (r z)
      have h1 : r (l c) = r z := by
        rw [← hc, ← Scheme.Hom.comp_apply]
        exact congrArg (fun φ : _ ⟶ S'.left ↦ φ c) (pullback.lift_snd _ _ _)
      obtain ⟨w, hw⟩ : l c ∈ Set.range (r.fiberι (r z)) := by
        rw [Scheme.Hom.range_fiberι]
        exact h1
      refine ⟨w, ?_⟩
      rw [Set.mem_preimage, Scheme.Hom.comp_apply, hw, ← Scheme.Hom.comp_apply, hl]
      exact c.property
    obtain ⟨w, hw⟩ : z ∈ Set.range (r.fiberι (r z)) := by
      rw [Scheme.Hom.range_fiberι]
      rfl
    have h2 : w ∈ D := (hD.eq_univ hD').symm ▸ Set.mem_univ w
    rw [Set.mem_preimage, Scheme.Hom.comp_apply, hw] at h2
    exact h2

end

end Buffalo.Groupes.Part03
