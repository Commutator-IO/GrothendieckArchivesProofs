/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import Buffalo.AlgebraicGeometry.GroupesPart03l
import Grothendieck.Attr

/-!
# Buffalo lectures, algebraic groups, part 3: homogeneous spaces

Entries `3ULFIl_2Wis-16103`, `-16295`, `-16552`, `-16614`, `-17079` of
`docs/buffalo-groupes/index.tex` (session of 9 July 1973).

## Main definitions

* `IsHomogeneous G X`: over some extension `K` of `k` there is a `K`-point `x` of `X` such that
  `G_K → X_K`, `g ↦ g x` is surjective.

## Main results

* `isHomogeneous_iff`: the definition does not depend on the extension nor on the point; it means
  that `X` is non-empty and `G` acts transitively on the set `X`.
* `equivariant_tfae`: the equivalence, for an equivariant morphism with transitive source, of
  "generalizing at one point", "universally generalizing" and "some point is above a maximal point".
* `image_mem_irreducibleComponents`: images of irreducible components.
* `orbit_univGen`, `orbit_flat`: orbit maps which reach a maximal point.
* `image_neutral_eq`: `f(G⁰) = H⁰`.

## References

* the Buffalo lectures on algebraic groups (1973), video `3ULFIl_2Wis`
-/

@[expose] public section

namespace Buffalo.Groupes.Part03

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CartesianMonoidalCategory
  MonoidalCategory MonObj Topology Part02.EtalePi

universe u

variable {k : Type u} [Field k]

section Generic

variable {Y : Scheme.{u}}

/-- The generic points of the irreducible components are the points without proper
generalization. -/
theorem mem_genericPoints_iff {y : Y} : y ∈ genericPoints Y ↔ ∀ z, z ⤳ y → z = y := by
  refine ⟨fun h z hz ↦ ?_, fun h ↦ ?_⟩
  · have h1 : closure {z} ⊆ closure {y} :=
      h.2 (isIrreducible_singleton (x := z)).closure hz.closure_subset
    exact (hz.antisymm (specializes_iff_closure_subset.2 h1)).eq
  · have hZ := irreducibleComponent_mem_irreducibleComponents y
    have h2 := hZ.1.isGenericPoint_genericPoint isClosed_irreducibleComponent
    have h3 := h _ (h2.specializes mem_irreducibleComponent)
    rw [h3] at h2
    change closure {y} ∈ irreducibleComponents Y
    rwa [h2.def]

theorem exists_genericPoint_specializes (y : Y) : ∃ z ∈ genericPoints Y, z ⤳ y := by
  have hZ := irreducibleComponent_mem_irreducibleComponents y
  have h2 := hZ.1.isGenericPoint_genericPoint isClosed_irreducibleComponent
  refine ⟨_, ?_, h2.specializes mem_irreducibleComponent⟩
  change closure _ ∈ irreducibleComponents Y
  rwa [h2.def]

theorem exists_genericPoint_of_component {Z : Set Y} (hZ : Z ∈ irreducibleComponents Y) :
    ∃ z ∈ genericPoints Y, closure {z} = Z := by
  have h2 := hZ.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents Z hZ)
  refine ⟨_, ?_, h2⟩
  change closure _ ∈ irreducibleComponents Y
  rwa [h2.def]

end Generic

section Equivariant

variable (G : Over (Spec (.of k))) [GrpObj G] {X Y : Over (Spec (.of k))} [ModObj G X]
  [ModObj G Y]

/-- 3ULFIl_2Wis-16552 (4:35:52) and 3ULFIl_2Wis-16614 (4:36:54) [prop] Let `f : X → Y` be an
equivariant morphism, with `X` non-empty and `G` acting transitively on the set `X`. The following
are equivalent: `f` is generalizing at one point; `f` is universally generalizing; some fibre above
a maximal point of `Y` is non-empty; the closure of the image of some irreducible component of `X`
is an irreducible component of `Y`; this is so for all irreducible components of `X`. -/
@[buffalo "3ULFIl_2Wis-16552"]
theorem equivariant_tfae [Nonempty X.left] (ht : IsTransitive G X) (f : X ⟶ Y) [IsModHom G f] :
    [∃ x, ∀ y, y ⤳ f.left x → ∃ x', x' ⤳ x ∧ f.left x' = y,
      (topologically @GeneralizingMap).universally f.left,
      ∃ y ∈ genericPoints Y.left, y ∈ Set.range f.left,
      ∃ Z ∈ irreducibleComponents X.left,
        closure (f.left '' Z) ∈ irreducibleComponents Y.left,
      ∀ Z ∈ irreducibleComponents X.left,
        closure (f.left '' Z) ∈ irreducibleComponents Y.left].TFAE := by
  have hc : ∀ x : X.left, closure (f.left '' closure {x}) = closure {f.left x} := fun x ↦ by
    rw [closure_image_closure f.left.continuous, Set.image_singleton]
  tfae_have 1 → 3 := by
    rintro ⟨x, hx⟩
    obtain ⟨ω, hω, h⟩ := exists_genericPoint_specializes (f.left x)
    obtain ⟨x', -, h'⟩ := hx ω h
    exact ⟨ω, hω, x', h'⟩
  tfae_have 3 → 2 := by
    rintro ⟨_, hω, x, rfl⟩
    exact (universally_generalizing_iff _).2 fun x' ↦ univGenAt_of_transitive G f ht
      (univGenAt_of_maximal f.left x fun y hy ↦ mem_genericPoints_iff.1 hω y hy) x'
  tfae_have 2 → 1 := by
    intro h
    exact ⟨Classical.arbitrary _, fun y hy ↦
      ((universally_generalizing_iff _).1 h _).exists_specializes hy⟩
  tfae_have 2 → 5 := by
    intro h Z hZ
    obtain ⟨ξ, hξ, rfl⟩ := exists_genericPoint_of_component hZ
    rw [hc]
    refine mem_genericPoints_iff.2 fun y hy ↦ ?_
    obtain ⟨x', hx', rfl⟩ := ((universally_generalizing_iff _).1 h ξ).exists_specializes hy
    rw [mem_genericPoints_iff.1 hξ x' hx']
  tfae_have 5 → 4 := by
    intro h
    obtain ⟨x⟩ := (inferInstance : Nonempty X.left)
    exact ⟨_, irreducibleComponent_mem_irreducibleComponents x,
      h _ (irreducibleComponent_mem_irreducibleComponents x)⟩
  tfae_have 4 → 3 := by
    rintro ⟨Z, hZ, h⟩
    obtain ⟨ξ, hξ, rfl⟩ := exists_genericPoint_of_component hZ
    rw [hc] at h
    exact ⟨_, h, ξ, rfl⟩
  tfae_finish

end Equivariant

section Shear

variable (G : Over (Spec (.of k))) [GrpObj G] {X : Over (Spec (.of k))} [ModObj G X]

/-- Transport of universal generalization along a family of compatible maps. -/
theorem UnivGenAt.transport {P Z W : Over (Spec (.of k))} (φ : Z ⟶ W) (a : P ⊗ Z ⟶ Z)
    (a' : P ⊗ W ⟶ W) (h : a ≫ φ = (P ◁ φ) ≫ a') [Flat a'.left] {z : (P ⊗ Z).left}
    (hz : UnivGenAt φ.left ((snd P Z).left z)) : UnivGenAt φ.left (a.left z) := by
  refine (hz.baseChange (isPullback_whiskerLeft P φ)).descend (v := a'.left) ?_
  rw [← Over.comp_left, h, Over.comp_left]

/-- The action on the first factor of `X × B` is flat. -/
theorem flat_smul_fst (B : Over (Spec (.of k))) :
    Flat (lift ((G ◁ fst X B) ≫ γ[G, X]) (snd G (X ⊗ B) ≫ snd X B)).left := by
  have h : IsPullback (lift ((G ◁ fst X B) ≫ γ[G, X]) (snd G (X ⊗ B) ≫ snd X B)) (G ◁ fst X B)
      (fst X B) (γ[G, X] : G ⊗ X ⟶ X) := by
    refine ⟨⟨by simp⟩, ⟨PullbackCone.IsLimit.mk _
      (fun s ↦ lift (s.snd ≫ fst G X) (lift (s.snd ≫ snd G X) (s.fst ≫ snd X B)))
      (fun s ↦ ?_) (fun s ↦ ?_) (fun s m h1 h2 ↦ ?_)⟩⟩
    · have h1 : lift (s.snd ≫ fst G X) (lift (s.snd ≫ snd G X) (s.fst ≫ snd X B)) ≫
          (G ◁ fst X B) = s.snd := by ext1 <;> simp
      ext1
      · rw [Category.assoc, lift_fst, reassoc_of% h1]
        exact s.condition.symm
      · simp
    · ext1 <;> simp
    · rw [← h1, ← h2]
      ext1
      · simp
      · ext1 <;> simp
  have := (flat_smul G X).1
  exact MorphismProperty.of_isPullback (h.map (Over.forget _)).flip this

/-- The action on the second factor of `B × X` is flat. -/
theorem flat_smul_snd (B : Over (Spec (.of k))) :
    Flat (lift (snd G (B ⊗ X) ≫ fst B X) ((G ◁ snd B X) ≫ γ[G, X])).left := by
  have h : IsPullback (lift (snd G (B ⊗ X) ≫ fst B X) ((G ◁ snd B X) ≫ γ[G, X])) (G ◁ snd B X)
      (snd B X) (γ[G, X] : G ⊗ X ⟶ X) := by
    refine ⟨⟨by simp⟩, ⟨PullbackCone.IsLimit.mk _
      (fun s ↦ lift (s.snd ≫ fst G X) (lift (s.fst ≫ fst B X) (s.snd ≫ snd G X)))
      (fun s ↦ ?_) (fun s ↦ ?_) (fun s m h1 h2 ↦ ?_)⟩⟩
    · have h1 : lift (s.snd ≫ fst G X) (lift (s.fst ≫ fst B X) (s.snd ≫ snd G X)) ≫
          (G ◁ snd B X) = s.snd := by ext1 <;> simp
      ext1
      · simp
      · rw [Category.assoc, lift_snd, reassoc_of% h1]
        exact s.condition.symm
    · ext1 <;> simp
    · rw [← h1, ← h2]
      ext1
      · simp
      · ext1 <;> simp
  have := (flat_smul G X).1
  exact MorphismProperty.of_isPullback (h.map (Over.forget _)).flip this

/-- If `G` acts transitively on the set `X`, the morphism `(g, x) ↦ (g x, x)` is universally
generalizing. -/
theorem leftSMul_univGen (ht : IsTransitive G X) (z : (G ⊗ X).left) :
    UnivGenAt (ModObj.leftSMul G X).left z := by
  have hγ : γ[G, X] = fst G X • snd G X := by simp [Hom.smul_def]
  -- a point above a maximal point
  obtain ⟨ω, hω, -⟩ := exists_genericPoint_specializes ((ModObj.leftSMul G X).left z)
  obtain ⟨z₀, rfl⟩ := ht.surj ω
  have h0 : UnivGenAt (ModObj.leftSMul G X).left z₀ :=
    univGenAt_of_maximal _ _ fun y hy ↦ mem_genericPoints_iff.1 hω y hy
  -- transport to a point with the same second projection as `z`
  obtain ⟨t, ht1, ht2⟩ := exists_smul_point G ht ((snd G X).left z) ((snd G X).left z₀)
  obtain ⟨q, hq1, hq2⟩ := exists_point_of_isPullback
    (isPullback_whiskerLeft G (snd G X)) z₀ t ht2.symm
  let b : G ⊗ (G ⊗ X) ⟶ G ⊗ X :=
    lift ((snd _ _ ≫ fst _ _) * (fst _ _)⁻¹) ((G ◁ snd G X) ≫ γ[G, X])
  have hb : b ≫ ModObj.leftSMul G X = (G ◁ ModObj.leftSMul G X) ≫
      lift (snd G (X ⊗ X) ≫ fst X X) ((G ◁ snd X X) ≫ γ[G, X]) := by
    ext1
    · simp only [b, Category.assoc, ModObj.leftSMul_fst, lift_fst, whiskerLeft_snd_assoc]
      rw [hγ, ModObj.comp_smul, ModObj.comp_smul, ModObj.comp_smul, lift_fst, lift_snd,
        whiskerLeft_fst, whiskerLeft_snd, smul_smul, inv_mul_cancel_right]
    · simp only [b, Category.assoc, ModObj.leftSMul_snd, lift_snd, ← whiskerLeft_comp_assoc]
  have := flat_smul_snd G (X := X) X
  have h1 : UnivGenAt (ModObj.leftSMul G X).left (b.left q) :=
    UnivGenAt.transport (ModObj.leftSMul G X) b _ hb (hq1.symm ▸ h0)
  have h2 : (snd G X).left (b.left q) = (snd G X).left z := by
    rw [← ht1, ← hq2]
    simp only [← Scheme.Hom.comp_apply, ← Over.comp_left, b, lift_snd]
  generalize b.left q = z₁ at h1 h2
  -- transport along left translations
  obtain ⟨p, hp1, hp2⟩ := Scheme.Pullback.exists_preimage_pullback (f := (snd G X).left)
    (g := (snd G X).left) z₁ z h2
  let Q : Over (Spec (.of k)) :=
    Over.mk (pullback.fst (snd G X).left (snd G X).left ≫ (G ⊗ X).hom)
  let p₁ : Q ⟶ G ⊗ X := Over.homMk (pullback.fst _ _)
  let p₂ : Q ⟶ G ⊗ X := Over.homMk (pullback.snd _ _) (by
    have h1 : (snd G X).left ≫ X.hom = (G ⊗ X).hom := Over.w _
    change _ = pullback.fst (snd G X).left (snd G X).left ≫ (G ⊗ X).hom
    rw [← h1, pullback.condition_assoc])
  have hp : p₁ ≫ snd G X = p₂ ≫ snd G X := Over.OverMorphism.ext pullback.condition
  let a : G ⊗ (G ⊗ X) ⟶ G ⊗ X := lift (fst _ _ * (snd _ _ ≫ fst _ _)) (snd _ _ ≫ snd _ _)
  have ha : a ≫ ModObj.leftSMul G X = (G ◁ ModObj.leftSMul G X) ≫
      lift ((G ◁ fst X X) ≫ γ[G, X]) (snd G (X ⊗ X) ≫ snd X X) := by
    ext1
    · simp only [a, Category.assoc, ModObj.leftSMul_fst, lift_fst, ← whiskerLeft_comp_assoc]
      rw [hγ, ModObj.comp_smul, ModObj.comp_smul, lift_fst, lift_snd, whiskerLeft_fst,
        whiskerLeft_snd, ModObj.comp_smul, mul_smul]
    · simp only [a, Category.assoc, ModObj.leftSMul_snd, lift_snd, whiskerLeft_snd_assoc]
  let r : Q ⟶ G ⊗ (G ⊗ X) := lift ((p₂ ≫ fst _ _) * (p₁ ≫ fst _ _)⁻¹) p₁
  have h3 : r ≫ a = p₂ := by
    ext1
    · simp [r, a, comp_mul]
    · simp [r, a, hp]
  have := flat_smul_fst G (X := X) X
  have h4 : UnivGenAt (ModObj.leftSMul G X).left (a.left (r.left p)) := by
    refine UnivGenAt.transport (ModObj.leftSMul G X) a _ ha ?_
    rwa [← Scheme.Hom.comp_apply, ← Over.comp_left, lift_snd,
      show p₁.left p = z₁ from hp1]
  rwa [← Scheme.Hom.comp_apply, ← Over.comp_left, h3, show p₂.left p = z from hp2] at h4

/-- If `G` acts transitively on the set `X`, the orbit maps of all the points of `X`, rational or
not, are universally generalizing. -/
theorem IsTransitive.orbitMap (ht : IsTransitive G X) (x : X.left) :
    (topologically @GeneralizingMap).universally (Part03.orbitMap G x) :=
  orbitMap_univGen G (leftSMul_univGen G ht) x

theorem IsTransitive.generalizing (ht : IsTransitive G X) (x : X.left) :
    GeneralizingMap (Part03.orbitMap G x) :=
  orbitMap_generalizing G (leftSMul_univGen G ht) x

theorem IsTorsor.isTransitive (h : IsTorsor G X) : IsTransitive G X := by
  have := h.2
  have : IsIso (ModObj.leftSMul G X).left :=
    inferInstanceAs (IsIso ((Over.forget _).map (ModObj.leftSMul G X)))
  exact (inferInstance : Surjective (ModObj.leftSMul G X).left)

/-- In a homogeneous space, a point has only one maximal generalization: the irreducible
components are disjoint. -/
theorem IsTransitive.genericPoint_unique (ht : IsTransitive G X) {x ξ ξ' : X.left}
    (hξ : ξ ∈ genericPoints X.left) (hξ' : ξ' ∈ genericPoints X.left) (h : ξ ⤳ x) (h' : ξ' ⤳ x) :
    ξ = ξ' := by
  obtain ⟨p, -, hp⟩ := exists_orbit_generic G x
  obtain ⟨z, hz1, hz2, rfl⟩ := exists_smul_of_specializes G (ht.generalizing G x) h
  obtain ⟨z', hz1', hz2', rfl⟩ := exists_smul_of_specializes G (ht.generalizing G x) h'
  rw [← mem_genericPoints_iff.1 hξ p (hp z hz1 hz2), ← mem_genericPoints_iff.1 hξ' p
    (hp z' hz1' hz2')]

/-- In a homogeneous space, the irreducible components are stable under `G⁰`. -/
theorem IsTransitive.component_stable (ht : IsTransitive G X) {Z : Set X.left}
    (hZ : Z ∈ irreducibleComponents X.left) :
    StableUnderSpecialization Z ∧ StableUnderGeneralization Z := by
  have hc : IsClosed Z := isClosed_of_mem_irreducibleComponents Z hZ
  refine ⟨hc.stableUnderSpecialization, fun x y hyx hx ↦ ?_⟩
  obtain ⟨ξ, hξ, rfl⟩ := exists_genericPoint_of_component hZ
  obtain ⟨ω, hω, hωy⟩ := exists_genericPoint_specializes y
  rw [ht.genericPoint_unique G hξ hω (specializes_iff_mem_closure.2 hx) (hωy.trans hyx)]
  exact hωy.mem_closure

end Shear

section Image

variable (G : Over (Spec (.of k))) [GrpObj G] {X Y : Over (Spec (.of k))} [ModObj G X]
  [ModObj G Y]

/-- The image of a `G⁰`-stable set under an equivariant morphism is `G⁰`-stable. -/
theorem smulSet_image_subset (f : X ⟶ Y) [IsModHom G f] {U : Set G.left} {W : Set X.left}
    (hW : smulSet G U W ⊆ W) : smulSet G U (f.left '' W) ⊆ f.left '' W := by
  rintro _ ⟨z, ⟨hz1, w, hw, hw'⟩, rfl⟩
  obtain ⟨q, hq1, rfl⟩ := exists_point_of_isPullback (isPullback_whiskerLeft G f) w z hw'
  refine ⟨_, hW ⟨q, ⟨?_, ?_⟩, rfl⟩, ?_⟩
  · rwa [Set.mem_preimage, ← Scheme.Hom.comp_apply, ← Over.comp_left, whiskerLeft_fst] at hz1
  · rwa [Set.mem_preimage, hq1]
  · rw [← Scheme.Hom.comp_apply, whiskerLeft_smul_left, Scheme.Hom.comp_apply]

/-- 3ULFIl_2Wis-16614 (4:36:54) [prop] An equivariant morphism between homogeneous spaces maps each
irreducible component of the source onto an irreducible component of the target. (Without
transitivity on the target, only the closure of the image is a component: the inclusion of the
multiplicative group in the affine line.) -/
@[buffalo "3ULFIl_2Wis-16614"]
theorem image_mem_irreducibleComponents (hX : IsTransitive G X) (hY : IsTransitive G Y)
    (f : X ⟶ Y) [IsModHom G f] {Z : Set X.left} (hZ : Z ∈ irreducibleComponents X.left) :
    f.left '' Z ∈ irreducibleComponents Y.left := by
  have hZ' := hX.component_stable G hZ
  obtain ⟨ξ, hξ, rfl⟩ := exists_genericPoint_of_component hZ
  have : Nonempty X.left := ⟨ξ⟩
  -- the image reaches a maximal point
  have h3 : ∃ y ∈ genericPoints Y.left, y ∈ Set.range f.left := by
    obtain ⟨ω, hω, -⟩ := exists_genericPoint_specializes (f.left ξ)
    obtain ⟨z, rfl, hz⟩ := exists_smul_point G hY ω (f.left ξ)
    obtain ⟨q, -, rfl⟩ := exists_point_of_isPullback (isPullback_whiskerLeft G f) ξ z hz.symm
    exact ⟨_, hω, (γ[G, X] : G ⊗ X ⟶ X).left q, by
      rw [← Scheme.Hom.comp_apply, whiskerLeft_smul_left, Scheme.Hom.comp_apply]⟩
  have h5 : closure (f.left '' closure {ξ}) ∈ irreducibleComponents Y.left :=
    (((equivariant_tfae G hX f).out 3 5).1 h3 :) _ hZ
  have h6 := (neutral_stable_iff G (hY.generalizing G) _).1
    (smulSet_image_subset G f (smulSet_neutral_subset G hZ'.1 hZ'.2))
  have h7 : closure (f.left '' closure {ξ}) = f.left '' closure {ξ} := by
    refine Set.Subset.antisymm (fun y hy ↦ ?_) subset_closure
    rw [closure_image_closure f.left.continuous, Set.image_singleton] at hy
    exact h6.1 (specializes_iff_mem_closure.2 hy) ⟨ξ, subset_closure rfl, rfl⟩
  rwa [h7] at h5

end Image

section Homogeneous

variable (G : Over (Spec (.of k))) [GrpObj G]

/-- A field-valued point lifts along a surjective morphism, after an extension of the field. -/
theorem exists_lift_point {A B : Over (Spec (.of k))} (f : A ⟶ B) (hf : Surjective f.left)
    {K : Type u} [Field K] [Algebra k K] (b : sp k K ⟶ B) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra k L) (j : sp k L ⟶ sp k K) (a : sp k L ⟶ A),
      a ≫ f = j ≫ b := by
  obtain ⟨t, ht⟩ := hf.surj (b.left (default : PrimeSpectrum K))
  obtain ⟨q, -, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := f.left) (g := b.left) t _ ht
  let Q : Over (Spec (.of k)) := Over.mk (pullback.fst f.left b.left ≫ A.hom)
  let p₁ : Q ⟶ A := Over.homMk (pullback.fst _ _)
  let p₂ : Q ⟶ sp k K := Over.homMk (pullback.snd _ _) (by
    have h1 : f.left ≫ B.hom = A.hom := Over.w f
    have h2 : b.left ≫ B.hom = (sp k K).hom := Over.w b
    change _ = pullback.fst f.left b.left ≫ A.hom
    rw [← h1, ← h2, pullback.condition_assoc])
  have hp : p₁ ≫ f = p₂ ≫ b := Over.OverMorphism.ext pullback.condition
  obtain ⟨L, _, _, r, -⟩ := exists_residue_point Q q
  exact ⟨L, _, _, r ≫ p₂, r ≫ p₁, by rw [Category.assoc, Category.assoc, hp]⟩

/-- A morphism is surjective if field-valued points lift after an extension of the field. -/
theorem surjective_of_lift {A B : Over (Spec (.of k))} (f : A ⟶ B)
    (h : ∀ (K : Type u) [Field K] [Algebra k K] (b : sp k K ⟶ B),
      ∃ (L : Type u) (_ : Field L) (_ : Algebra k L) (j : sp k L ⟶ sp k K) (a : sp k L ⟶ A),
        a ≫ f = j ≫ b) : Surjective f.left := by
  refine ⟨fun y ↦ ?_⟩
  obtain ⟨K, _, _, b, rfl⟩ := exists_residue_point B y
  obtain ⟨L, _, _, j, a, hj⟩ := h K b
  let o : (sp k L).left := (default : PrimeSpectrum L)
  refine ⟨a.left o, ?_⟩
  rw [← Scheme.Hom.comp_apply, ← Over.comp_left, hj, Over.comp_left, Scheme.Hom.comp_apply]
  exact congrArg _ (Subsingleton.elim (α := PrimeSpectrum K) _ _)

/-- Two extensions of `k` have a common extension. -/
theorem exists_common_field (K L : Type u) [Field K] [Algebra k K] [Field L] [Algebra k L] :
    ∃ (M : Type u) (_ : Field M) (_ : Algebra k M), Nonempty (sp k M ⟶ sp k K) ∧
      Nonempty (sp k M ⟶ sp k L) := by
  obtain ⟨q, -, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := (sp k K).hom)
    (g := (sp k L).hom) (default : PrimeSpectrum K) (default : PrimeSpectrum L)
    (Subsingleton.elim (α := PrimeSpectrum k) _ _)
  obtain ⟨M, _, _, r, -⟩ := exists_residue_point (sp k K ⊗ sp k L) q
  exact ⟨M, _, _, ⟨r ≫ fst _ _⟩, ⟨r ≫ snd _ _⟩⟩

variable (X : Over (Spec (.of k))) [ModObj G X]

variable {X} in
/-- The orbit map `G_K → X_K`, `g ↦ g x`, of a `K`-valued point `x` of `X`. -/
noncomputable def orbitOver {K : Type u} [Field K] [Algebra k K] (x : sp k K ⟶ X) :
    G ⊗ sp k K ⟶ X ⊗ sp k K :=
  lift (fst G (sp k K) • (snd G (sp k K) ≫ x)) (snd G (sp k K))

/-- 3ULFIl_2Wis-16103 (4:28:23) [def] `X` is a homogeneous space under `G` if, over some extension
`K` of the base field, it has a rational point `x` such that the map `G_K → X_K`, `g ↦ g x`, is
surjective. (Then `X` is non-empty.) -/
@[buffalo "3ULFIl_2Wis-16103"]
def IsHomogeneous : Prop :=
  ∃ (K : Type u) (_ : Field K) (_ : Algebra k K) (x : sp k K ⟶ X), Surjective (orbitOver G x).left

/-- 3ULFIl_2Wis-16103 (4:28:23) [def] The definition does not depend on the choices: `X` is a
homogeneous space if and only if it is non-empty and `(g, x) ↦ (g x, x)` is surjective. -/
@[buffalo "3ULFIl_2Wis-16103"]
theorem isHomogeneous_iff : IsHomogeneous G X ↔ Nonempty X.left ∧ IsTransitive G X := by
  refine ⟨?_, fun ⟨⟨x⟩, ht⟩ ↦ ?_⟩
  · rintro ⟨K, _, _, x, hx⟩
    refine ⟨⟨x.left (default : PrimeSpectrum K)⟩, surjective_of_lift _ fun L _ _ b ↦ ?_⟩
    obtain ⟨M, _, _, ⟨i⟩, ⟨j⟩⟩ := exists_common_field (k := k) K L
    obtain ⟨M₁, _, _, j₁, a₁, h₁⟩ := exists_lift_point _ hx (lift (j ≫ b ≫ fst _ _) i)
    obtain ⟨M₂, _, _, j₂, a₂, h₂⟩ := exists_lift_point _ hx (j₁ ≫ lift (j ≫ b ≫ snd _ _) i)
    have e₁ : a₁ ≫ snd _ _ = j₁ ≫ i := by simpa [orbitOver] using h₁ =≫ snd _ _
    have e₂ : a₂ ≫ snd _ _ = j₂ ≫ j₁ ≫ i := by simpa [orbitOver] using h₂ =≫ snd _ _
    have f₁ : (a₁ ≫ fst _ _) • (j₁ ≫ i ≫ x) = j₁ ≫ j ≫ b ≫ fst _ _ := by
      have := h₁ =≫ fst _ _
      simp only [orbitOver, Category.assoc, lift_fst] at this
      rwa [ModObj.comp_smul, reassoc_of% e₁] at this
    have f₂ : (a₂ ≫ fst _ _) • (j₂ ≫ j₁ ≫ i ≫ x) = j₂ ≫ j₁ ≫ j ≫ b ≫ snd _ _ := by
      have := h₂ =≫ fst _ _
      simp only [orbitOver, Category.assoc, lift_fst] at this
      rwa [ModObj.comp_smul, reassoc_of% e₂] at this
    refine ⟨M₂, _, _, j₂ ≫ j₁ ≫ j, lift ((j₂ ≫ a₁ ≫ fst _ _) * (a₂ ≫ fst _ _)⁻¹)
      (j₂ ≫ j₁ ≫ j ≫ b ≫ snd _ _), ?_⟩
    rw [ModObj.lift_leftSMul]
    ext1
    · rw [lift_fst, mul_smul, ← f₂, inv_smul_smul, ← ModObj.comp_smul, f₁]
      simp
    · simp
  · obtain ⟨K, _, _, x', -⟩ := exists_residue_point X x
    refine ⟨K, _, _, x', surjective_of_lift _ fun L _ _ b ↦ ?_⟩
    obtain ⟨M, _, _, j, a, h⟩ := exists_lift_point _ ht (b ≫ (X ◁ x'))
    have h1 : a ≫ snd _ _ = j ≫ b ≫ snd _ _ ≫ x' := by simpa using h =≫ snd _ _
    have h2 : (a ≫ fst _ _) • (a ≫ snd _ _) = j ≫ b ≫ fst _ _ := by
      have := h =≫ fst _ _
      simpa [Hom.smul_def] using this
    refine ⟨M, _, _, j, lift (a ≫ fst _ _) (j ≫ b ≫ snd _ _), ?_⟩
    ext1
    · simp only [orbitOver, Category.assoc, lift_fst]
      rw [ModObj.comp_smul, lift_fst, lift_snd_assoc, ← h2, h1]
      simp
    · simp [orbitOver]

variable {X}

/-- The orbit map `G → X`, `g ↦ g x`, of a rational point `x`. -/
noncomputable def orbit (x : 𝟙_ (Over (Spec (.of k))) ⟶ X) : G ⟶ X := 𝟙 G • (toUnit G ≫ x)

theorem isTransitive_regular : let := ModObj.regular G; IsTransitive G G :=
  let := ModObj.regular G
  (isTorsor_regular G).isTransitive G

theorem isModHom_orbit (x : 𝟙_ (Over (Spec (.of k))) ⟶ X) :
    let := ModObj.regular G; IsModHom G (orbit G x) := by
  let := ModObj.regular G
  refine ⟨?_⟩
  have hγ : γ[G, X] = fst G X • snd G X := by simp [Hom.smul_def]
  have hμ : (γ[G, G] : G ⊗ G ⟶ G) = fst G G * snd G G := by simp [Hom.mul_def]
  change γ[G, G] ≫ orbit G x = (G ◁ orbit G x) ≫ γ[G, X]
  rw [hγ, orbit, ModObj.comp_smul, ModObj.comp_smul, Category.comp_id, whiskerLeft_fst,
    whiskerLeft_snd, ModObj.comp_smul, Category.comp_id, hμ, mul_smul]
  simp

/-- 3ULFIl_2Wis-16295 (4:31:35) [prop] If the map `G → X`, `g ↦ g x`, reaches a maximal point of
`X` (in particular if it is surjective), it is universally generalizing. No finiteness nor
reducedness hypothesis is needed. -/
@[buffalo "3ULFIl_2Wis-16295"]
theorem orbit_univGen (x : 𝟙_ (Over (Spec (.of k))) ⟶ X)
    (h : ∃ y ∈ genericPoints X.left, y ∈ Set.range (orbit G x).left) :
    (topologically @GeneralizingMap).universally (orbit G x).left := by
  let := ModObj.regular G
  have := isModHom_orbit G x
  have : Nonempty G.left := ⟨pt 1⟩
  exact ((equivariant_tfae G (isTransitive_regular G) (orbit G x)).out 3 2).1 h

/-- 3ULFIl_2Wis-16295 (4:31:35) [prop] If `X` is reduced and the map `G → X`, `g ↦ g x`, reaches a
maximal point of `X`, it is flat. -/
@[buffalo "3ULFIl_2Wis-16295"]
theorem orbit_flat [IsReduced X.left] (x : 𝟙_ (Over (Spec (.of k))) ⟶ X)
    (h : ∃ y ∈ genericPoints X.left, y ∈ Set.range (orbit G x).left) :
    Flat (orbit G x).left := by
  let := ModObj.regular G
  have := isModHom_orbit G x
  obtain ⟨_, hy, g, rfl⟩ := h
  exact flat_of_transitive G (orbit G x) (isTransitive_regular G)
    (flatAt_of_maximal _ g fun y h ↦ mem_genericPoints_iff.1 hy y h)

end Homogeneous

section Homomorphism

variable {G H : Over (Spec (.of k))} [GrpObj G] [GrpObj H]

/-- The action of `G` on `H` by left translations through a homomorphism `f : G → H`. -/
noncomputable abbrev actionOfHom (f : G ⟶ H) [IsMonHom f] : ModObj G H where
  smul := (f ≫ 𝟙 H) ▷ H ≫ μ
  one_smul := by
    change η ▷ H ≫ (f ≫ 𝟙 H) ▷ H ≫ μ = _
    rw [← comp_whiskerRight_assoc, Category.comp_id, IsMonHom.one_hom, MonObj.one_mul]
    rfl
  mul_smul := by
    change μ ▷ H ≫ (f ≫ 𝟙 H) ▷ H ≫ μ =
      (α_ G G H).hom ≫ G ◁ ((f ≫ 𝟙 H) ▷ H ≫ μ) ≫ (f ≫ 𝟙 H) ▷ H ≫ μ
    have h1 : (f ≫ 𝟙 H) ▷ H ≫ μ = (fst G H ≫ f) * snd G H := by
      rw [Hom.mul_def, Category.comp_id]
      congr 1
    have h2 : μ[G] = fst G G * snd G G := by simp [Hom.mul_def]
    rw [h1, comp_mul, comp_mul, comp_mul, whiskerRight_fst_assoc, whiskerRight_snd, h2, mul_comp,
      comp_mul, whiskerLeft_fst_assoc, whiskerLeft_snd, comp_mul, comp_mul, _root_.mul_assoc]
    simp

/-- 3ULFIl_2Wis-17079 (4:44:39) [prop] If `f : G → H` is a homomorphism of group schemes over a
field, generalizing at one point, then `f(G⁰) = H⁰`. No finiteness hypothesis is needed. -/
@[buffalo "3ULFIl_2Wis-17079"]
theorem image_neutral_eq (f : G ⟶ H) [IsMonHom f]
    (hf : ∃ x, ∀ y, y ⤳ f.left x → ∃ x', x' ⤳ x ∧ f.left x' = y) :
    f.left '' neutral G = neutral H := by
  let := ModObj.regular G
  let := actionOfHom f
  have hγ : (γ[G, H] : G ⊗ H ⟶ H) = f ▷ H ≫ μ := by
    change (f ≫ 𝟙 H) ▷ H ≫ μ = _
    rw [Category.comp_id]
  have hm : IsModHom G f := by
    refine ⟨?_⟩
    change μ[G] ≫ f = (G ◁ f) ≫ γ[G, H]
    rw [hγ, IsMonHom.mul_hom, tensorHom_def']
    simp
  have : Nonempty G.left := ⟨pt 1⟩
  have h1 := (universally_generalizing_iff _).1
    (((equivariant_tfae G (isTransitive_regular G) f).out 1 2).1 hf)
  -- the orbit maps of `G` on `H` are generalizing
  have h2 : ∀ z, UnivGenAt (ModObj.leftSMul G H).left z := by
    intro z
    let e : H ⊗ H ⟶ H ⊗ H := lift μ (snd H H)
    have he : ModObj.leftSMul G H = f ▷ H ≫ e := by
      ext1
      · simp [e, hγ]
      · simp [e]
    let e' : H ⊗ H ⟶ H ⊗ H := lift (fst H H * (snd H H)⁻¹) (snd H H)
    have h3 : e ≫ e' = 𝟙 _ := by
      have hμ : μ[H] = fst H H * snd H H := by simp [Hom.mul_def]
      ext1
      · simp [e, e', comp_mul, GrpObj.comp_inv, hμ]
      · simp [e, e']
    have h4 : e' ≫ e = 𝟙 _ := by
      have hμ : μ[H] = fst H H * snd H H := by simp [Hom.mul_def]
      ext1
      · simp [e, e', comp_mul, hμ]
      · simp [e, e']
    have : IsIso e := ⟨e', h3, h4⟩
    have : IsIso e.left := inferInstanceAs (IsIso ((Over.forget _).map e))
    have h5 : IsPullback (fst G H).left (f ▷ H).left f.left (fst H H).left :=
      (isPullback_whiskerRight f H).map (Over.forget _)
    have h6 := (h1 ((fst G H).left z)).baseChange h5
    have := h6.descend (f := (ModObj.leftSMul G H).left) (u := 𝟙 _) (v := e.left) (by
      rw [he, Over.comp_left, Category.id_comp])
    exact this
  have h3 := smulSet_image_subset G f (smulSet_neutral_subset G (W := neutral G)
    (fun _ _ h hx ↦ mem_neutral_of_specializes' G h hx)
    (fun _ _ h hx ↦ mem_neutral_of_specializes G h hx))
  obtain ⟨h4, h5⟩ := (neutral_stable_iff G (orbitMap_generalizing G h2) _).1 h3
  have h6 : pt (1 : 𝟙_ (Over (Spec (.of k))) ⟶ H) ∈ f.left '' neutral G :=
    ⟨_, mem_connectedComponent, by rw [← pt_comp, one_comp]⟩
  refine Set.Subset.antisymm ?_ fun y hy ↦ ?_
  · exact (isPreconnected_connectedComponent.image _
      f.left.continuous.continuousOn).subset_connectedComponent h6
  · have h7 := (isIrreducible_neutral H).isGenericPoint_genericPoint isClosed_connectedComponent
    exact h4 (h7.specializes hy) (h5 (h7.specializes mem_connectedComponent) h6)

end Homomorphism

end Buffalo.Groupes.Part03
