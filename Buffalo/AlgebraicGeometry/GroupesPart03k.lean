/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import Buffalo.AlgebraicGeometry.GroupesPart03Stacks
public import Buffalo.AlgebraicGeometry.GroupesPart02n
public import Buffalo.AlgebraicGeometry.GroupesPart03g

/-!
# Buffalo lectures, algebraic groups, part 3: universally generalizing morphisms

Entries `3ULFIl_2Wis-16295` and `-16552` of `docs/buffalo-groupes/index.tex` (session of
9 July 1973).

## Main definitions

* `UnivGenAt f x`: after every base change, generalizations lift along `f` at the points above `x`.
* `IsTransitive G X`: the map `G × X → X × X`, `(g, x) ↦ (g x, x)` is surjective.

## Main results

* `univGenAt_of_maximal`: every morphism is universally generalizing at the points above a maximal
  point of the target.
* `UnivGenAt.descend`, `UnivGenAt.baseChange`: the two transport lemmas.
* `univGenAt_of_transitive`, `isFlatAt_of_transitive`: along an equivariant morphism with transitive
  source, the property at one point implies the property at all points.

## References

* the Buffalo lectures on algebraic groups (1973), video `3ULFIl_2Wis`
-/

@[expose] public section

namespace Buffalo.Groupes.Part03

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CartesianMonoidalCategory
  MonoidalCategory MonObj Topology

universe u

section Points

variable {X Y T X' Y' : Scheme.{u}}

theorem iso_hom_inv_apply (e : X ≅ Y) (y : Y) : e.hom (e.inv y) = y := by
  rw [← Scheme.Hom.comp_apply, e.inv_hom_id]
  rfl

theorem iso_inv_hom_apply (e : X ≅ Y) (x : X) : e.inv (e.hom x) = x :=
  iso_hom_inv_apply e.symm x

/-- Points of a cartesian square: two points with the same image come from the corner. -/
theorem exists_point_of_isPullback {f : X ⟶ Y} {f' : X' ⟶ Y'} {u : X' ⟶ X} {v : Y' ⟶ Y}
    (h : IsPullback u f' f v) (x : X) (y : Y') (hxy : f x = v y) : ∃ z, u z = x ∧ f' z = y := by
  obtain ⟨z, hz1, hz2⟩ := Scheme.Pullback.exists_preimage_pullback x y hxy
  refine ⟨h.isoPullback.inv z, ?_, ?_⟩
  · rw [← hz1, ← h.isoPullback_inv_fst, Scheme.Hom.comp_apply]
  · rw [← hz2, ← h.isoPullback_inv_snd, Scheme.Hom.comp_apply]

/-- The morphism `f` is universally generalizing at `x`: after any base change `T → Y`, the
generalizations of the image of a point above `x` lift to generalizations of that point. -/
def UnivGenAt (f : X ⟶ Y) (x : X) : Prop :=
  ∀ ⦃T : Scheme.{u}⦄ (h : T ⟶ Y) (t : (pullback f h : Scheme.{u})), pullback.fst f h t = x →
    ∀ s : T, s ⤳ pullback.snd f h t → ∃ t', t' ⤳ t ∧ pullback.snd f h t' = s

/-- A morphism is universally generalizing if and only if it is so at every point. -/
theorem universally_generalizing_iff (f : X ⟶ Y) :
    (topologically @GeneralizingMap).universally f ↔ ∀ x, UnivGenAt f x := by
  refine ⟨fun h x T g t _ s hs ↦ h _ _ _ (.flip (.of_hasPullback f g)) hs, ?_⟩
  intro h X' T i₁ i₂ f' hsq t s hs
  let e := hsq.flip.isoPullback
  have h1 : e.hom ≫ pullback.snd f i₂ = f' := hsq.flip.isoPullback_hom_snd
  have h2 : ∀ z, pullback.snd f i₂ (e.hom z) = f' z := fun z ↦ by
    rw [← h1, Scheme.Hom.comp_apply]
  obtain ⟨t', ht', hs'⟩ := h _ i₂ (e.hom t) rfl s (by rwa [h2])
  refine ⟨e.inv t', ?_, ?_⟩
  · have := ht'.map e.inv.continuous
    rwa [iso_inv_hom_apply] at this
  · rw [← h2, iso_hom_inv_apply, hs']

/-- Generalizations lift at a point where the morphism is universally generalizing. -/
theorem UnivGenAt.exists_specializes {f : X ⟶ Y} {x : X} (h : UnivGenAt f x) {y : Y}
    (hy : y ⤳ f x) : ∃ x', x' ⤳ x ∧ f x' = y := by
  obtain ⟨t, ht1, ht2⟩ := Scheme.Pullback.exists_preimage_pullback (f := f) (g := 𝟙 Y) x (f x) rfl
  obtain ⟨t', h1, h2⟩ := h (𝟙 Y) t ht1 y (by rwa [ht2])
  refine ⟨pullback.fst f (𝟙 Y) t', ht1 ▸ h1.map (pullback.fst f (𝟙 Y)).continuous, ?_⟩
  rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply, h2]
  rfl

/-- A flat morphism is universally generalizing. -/
theorem univGenAt_of_flat (f : X ⟶ Y) [Flat f] (x : X) : UnivGenAt f x :=
  fun _ h _ _ _ hs ↦ Flat.generalizingMap (pullback.snd f h) hs

/-- Descent along a commutative square whose lower side is flat: if `f'` is universally
generalizing at `x'` and `u ≫ f = f' ≫ v`, then `f` is universally generalizing at `u x'`. -/
theorem UnivGenAt.descend {f : X ⟶ Y} {f' : X' ⟶ Y'} {u : X' ⟶ X} {v : Y' ⟶ Y}
    (hw : u ≫ f = f' ≫ v) [Flat v] {x' : X'} (h : UnivGenAt f' x') : UnivGenAt f (u x') := by
  intro T g t ht s hs
  let q := pullback.snd v g
  let m : pullback f' (pullback.fst v g) ⟶ pullback f g :=
    pullback.lift (pullback.fst _ _ ≫ u) (pullback.snd _ _ ≫ q) (by
      rw [Category.assoc, hw, pullback.condition_assoc, pullback.condition, Category.assoc])
  have hm1 : m ≫ pullback.fst f g = pullback.fst _ _ ≫ u := pullback.lift_fst _ _ _
  have hm2 : m ≫ pullback.snd f g = pullback.snd _ _ ≫ q := pullback.lift_snd _ _ _
  have hsq : IsPullback m (pullback.fst f' (pullback.fst v g)) (pullback.fst f g) u := by
    have h1 : IsPullback (pullback.snd f' (pullback.fst v g) ≫ q)
        (pullback.fst f' (pullback.fst v g)) g (f' ≫ v) :=
      (IsPullback.of_hasPullback f' (pullback.fst v g)).flip.paste_horiz
        (IsPullback.of_hasPullback v g).flip
    rw [← hw, ← hm2] at h1
    exact IsPullback.of_right h1 hm1 (IsPullback.of_hasPullback f g).flip
  obtain ⟨z', hz1', hz2'⟩ := exists_point_of_isPullback hsq t x' ht
  have h3 : pullback.snd f g t = q (pullback.snd f' (pullback.fst v g) z') := by
    rw [← hz1', ← Scheme.Hom.comp_apply, hm2, Scheme.Hom.comp_apply]
  rw [h3] at hs
  obtain ⟨s', hs', rfl⟩ := Flat.generalizingMap q hs
  obtain ⟨w, hw1, rfl⟩ := h _ z' hz2' s' hs'
  refine ⟨m w, hz1' ▸ hw1.map m.continuous, ?_⟩
  rw [← Scheme.Hom.comp_apply, hm2, Scheme.Hom.comp_apply]

/-- The property is stable under base change. -/
theorem UnivGenAt.baseChange {f : X ⟶ Y} {f' : X' ⟶ Y'} {u : X' ⟶ X} {v : Y' ⟶ Y}
    (hsq : IsPullback u f' f v) {x' : X'} (h : UnivGenAt f (u x')) : UnivGenAt f' x' := by
  intro T g t ht s hs
  have h1 := (IsPullback.of_hasPullback f' g).flip.paste_vert hsq.flip
  let e := h1.flip.isoPullback
  have he1 : e.hom ≫ pullback.fst f (g ≫ v) = pullback.fst f' g ≫ u :=
    h1.flip.isoPullback_hom_fst
  have he2 : e.hom ≫ pullback.snd f (g ≫ v) = pullback.snd f' g := h1.flip.isoPullback_hom_snd
  obtain ⟨t', ht', rfl⟩ := h (g ≫ v) (e.hom t) (by
    rw [← Scheme.Hom.comp_apply, he1, Scheme.Hom.comp_apply, ht]) s (by
    rwa [← Scheme.Hom.comp_apply, he2])
  refine ⟨e.inv t', ?_, ?_⟩
  · have := ht'.map e.inv.continuous
    rwa [iso_inv_hom_apply] at this
  · rw [← he2, Scheme.Hom.comp_apply, iso_hom_inv_apply]

/-- Every morphism is universally generalizing at the points above a maximal point of its
target. -/
theorem univGenAt_of_maximal (f : X ⟶ Y) (x : X) (hx : ∀ y, y ⤳ f x → y = f x) :
    UnivGenAt f x := by
  intro T h t ht s hs
  have h0 : h (pullback.snd f h t) = f x := by
    rw [← ht, ← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, pullback.condition]
  have h1 : h s = f x := hx _ (h0 ▸ hs.map h.continuous)
  let i : h.fiber (f x) ⟶ T := h.fiberι (f x)
  have hi : IsEmbedding i := (h.fiberι (f x)).isEmbedding
  obtain ⟨s', rfl⟩ : s ∈ Set.range i := by rw [h.range_fiberι]; exact h1
  obtain ⟨t₀, ht₀⟩ : pullback.snd f h t ∈ Set.range i := by rw [h.range_fiberι]; exact h0
  rw [← ht₀] at hs
  have hs' : s' ⤳ t₀ := hi.isInducing.specializes_iff.mp hs
  let Yx := Y.fromSpecResidueField (f x)
  let P : Scheme.{u} := pullback (pullback.snd f h) i
  have hfl : Flat (pullback.snd (pullback.snd f h) i) := by
    have h2 : IsPullback (pullback.snd (pullback.snd f h) i) (pullback.fst _ _ ≫ pullback.fst f h)
        (i ≫ h) f :=
      (IsPullback.of_hasPullback (pullback.snd f h) i).flip.paste_vert
        (IsPullback.of_hasPullback f h).flip
    have h3 : i ≫ h = pullback.snd h Yx ≫ Yx := pullback.condition
    rw [h3] at h2
    have h4 : IsPullback (pullback.fst Yx f) (pullback.snd Yx f) Yx f := .of_hasPullback _ _
    have h5 : IsPullback (pullback.snd (pullback.snd f h) i)
        (h4.lift (pullback.snd _ i ≫ pullback.snd h Yx) (pullback.fst _ _ ≫ pullback.fst f h)
          (by rw [Category.assoc]; exact h2.w)) (pullback.snd h Yx) (pullback.fst Yx f) :=
      IsPullback.of_bot (by rw [IsPullback.lift_snd]; exact h2)
        (h4.lift_fst _ _ _).symm h4
    exact MorphismProperty.of_isPullback h5.flip inferInstance
  obtain ⟨z, hz1, hz2⟩ := Scheme.Pullback.exists_preimage_pullback (g := i) t t₀ ht₀.symm
  obtain ⟨z', hz', rfl⟩ := Flat.generalizingMap (pullback.snd (pullback.snd f h) i) (hz2 ▸ hs')
  refine ⟨pullback.fst (pullback.snd f h) i z',
    hz1 ▸ hz'.map (pullback.fst (pullback.snd f h) i).continuous, ?_⟩
  rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply]

end Points

section FlatAt

open TensorProduct in
/-- Flatness descends along a faithfully flat algebra. -/
theorem flat_of_flat_tower (R B C : Type u) [CommRing R] [CommRing B] [CommRing C]
    [Algebra R B] [Algebra B C] [Algebra R C] [IsScalarTower R B C]
    [Module.FaithfullyFlat B C] [Module.Flat R C] : Module.Flat R B := by
  rw [Module.Flat.iff_lTensor_preserves_injective_linearMap]
  intro N P _ _ _ _ f hf
  let g := AlgebraTensorModule.lTensor B B f
  have h : Function.Injective (AlgebraTensorModule.lTensor C C g) := by
    have h' : Function.Injective ((AlgebraTensorModule.cancelBaseChange R B C C P).toLinearMap ∘ₗ
        AlgebraTensorModule.lTensor C C g) := by
      rw [← AlgebraTensorModule.lTensor_comp_cancelBaseChange]
      exact (Module.Flat.lTensor_preserves_injective_linearMap f hf).comp
        (AlgebraTensorModule.cancelBaseChange R B C C N).injective
    rw [LinearMap.coe_comp] at h'
    exact h'.of_comp
  exact (Module.FaithfullyFlat.lTensor_injective_iff_injective B C g).mp h

variable {X Y X' Y' Z : Scheme.{u}}

/-- The morphism `f` is flat at `x`. -/
def FlatAt (f : X ⟶ Y) (x : X) : Prop := (f.stalkMap x).hom.Flat

theorem flatAt_of_flat (f : X ⟶ Y) [Flat f] (x : X) : FlatAt f x := Flat.stalkMap f x

/-- If `a` and `a ≫ b` are flat at `x`, then `b` is flat at `a x`. -/
theorem FlatAt.of_comp (a : X ⟶ Y) (b : Y ⟶ Z) (x : X) (ha : FlatAt a x)
    (hab : FlatAt (a ≫ b) x) : FlatAt b (a x) := by
  have heq : ((a ≫ b).stalkMap x).hom = (a.stalkMap x).hom.comp (b.stalkMap (a x)).hom :=
    congrArg CommRingCat.Hom.hom (Scheme.Hom.stalkMap_comp a b x)
  change ((a ≫ b).stalkMap x).hom.Flat at hab
  rw [heq] at hab
  let C := Z.presheaf.stalk (b (a x))
  let A := Y.presheaf.stalk (a x)
  let M := X.presheaf.stalk x
  let _ : Algebra C A := (b.stalkMap (a x)).hom.toAlgebra
  let _ : Algebra A M := (a.stalkMap x).hom.toAlgebra
  let _ : Algebra C M := ((a.stalkMap x).hom.comp (b.stalkMap (a x)).hom).toAlgebra
  have _ : IsScalarTower C A M := IsScalarTower.of_algebraMap_eq' rfl
  have _ : Module.Flat A M := ha
  have _ : Module.Flat C M := hab
  have _ : IsLocalHom (algebraMap A M) := inferInstanceAs (IsLocalHom (a.stalkMap x).hom)
  have _ : Module.FaithfullyFlat A M := Module.FaithfullyFlat.of_flat_of_isLocalHom
  exact flat_of_flat_tower C A M

/-- The canonical morphism from the spectrum of a local ring of a scheme is flat. -/
theorem flat_fromSpecStalk (X : Scheme.{u}) (x : X) : Flat (X.fromSpecStalk x) := by
  let V : X.Opens := (X.affineCover.f (X.affineCover.idx x)).opensRange
  have hV : IsAffineOpen V := isAffineOpen_opensRange _
  have hx : x ∈ V := Scheme.Hom.mem_opensRange.mpr (X.affineCover.covers x)
  change Flat (Spec.map (X.presheaf.germ V x hx) ≫ hV.fromSpec)
  have h1 : Flat (Spec.map (X.presheaf.germ V x hx)) := by
    rw [Flat.SpecMap_iff]
    let : Algebra Γ(X, V) (X.presheaf.stalk x) := (X.presheaf.germ V x hx).hom.toAlgebra
    have := hV.isLocalization_stalk ⟨x, hx⟩
    exact RingHom.flat_algebraMap_iff.mpr
      (IsLocalization.flat (X.presheaf.stalk x) (hV.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl)
  infer_instance

/-- Flatness at a point is flatness on the spectrum of the local ring. -/
theorem FlatAt.flat_fromSpecStalk_comp {f : X ⟶ Y} {x : X} (h : FlatAt f x) :
    Flat (X.fromSpecStalk x ≫ f) := by
  have h1 : Flat (Spec.map (f.stalkMap x)) := by
    rw [Flat.SpecMap_iff]
    exact h
  have h2 := flat_fromSpecStalk Y (f x)
  rw [← Scheme.SpecMap_stalkMap_fromSpecStalk]
  infer_instance

/-- Flatness at a point is stable under base change. -/
theorem FlatAt.baseChange {f : X ⟶ Y} {f' : X' ⟶ Y'} {u : X' ⟶ X} {v : Y' ⟶ Y}
    (hsq : IsPullback u f' f v) {x' : X'} (h : FlatAt f (u x')) : FlatAt f' x' := by
  let i := X.fromSpecStalk (u x')
  have h1 := h.flat_fromSpecStalk_comp
  have h2 : Flat (pullback.fst u i) :=
    pullback_fst_mem @Flat u i (flat_fromSpecStalk X (u x'))
  have h3 : Flat (pullback.fst u i ≫ f') :=
    MorphismProperty.of_isPullback ((IsPullback.of_hasPullback u i).flip.paste_vert hsq) h1
  obtain ⟨z, hz, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := u) (g := i) x'
    (IsLocalRing.closedPoint (X.presheaf.stalk (u x')))
    (by rw [Scheme.fromSpecStalk_closedPoint])
  rw [← hz]
  exact FlatAt.of_comp _ _ _ (flatAt_of_flat _ _) (flatAt_of_flat _ _)

/-- A morphism to a reduced scheme is flat at the points above a maximal point. -/
theorem flatAt_of_maximal [IsReduced Y] (f : X ⟶ Y) (x : X) (hx : ∀ y, y ⤳ f x → y = f x) :
    FlatAt f x := by
  have h1 : Subsingleton (Spec (Y.presheaf.stalk (f x))) := by
    refine ⟨fun a b ↦ ?_⟩
    have h2 : ∀ a, Y.fromSpecStalk (f x) a = f x := fun a ↦
      hx _ ((Y.range_fromSpecStalk (x := f x)).le ⟨a, rfl⟩)
    exact (Y.fromSpecStalk (f x)).isEmbedding.injective ((h2 a).trans (h2 b).symm)
  have h3 : IsField (Y.presheaf.stalk (f x)) :=
    PrimeSpectrum.subsingleton_iff_isField_of_isReduced.mp h1
  let _ := h3.toField
  let _ : Algebra (Y.presheaf.stalk (f x)) (X.presheaf.stalk x) := (f.stalkMap x).hom.toAlgebra
  exact (inferInstance : Module.Flat (Y.presheaf.stalk (f x)) (X.presheaf.stalk x))

end FlatAt

section Actions

variable {k : Type u} [Field k] (G : Over (Spec (.of k))) [GrpObj G]
  (X : Over (Spec (.of k))) {Y : Over (Spec (.of k))} [ModObj G X] [ModObj G Y]

/-- The automorphism `(g, x) ↦ (g, g x)` of `G × X`. -/
noncomputable def actShear : G ⊗ X ≅ G ⊗ X where
  hom := lift (fst G X) γ[G, X]
  inv := lift (fst G X) ((fst G X)⁻¹ • snd G X)
  hom_inv_id := by
    have h : γ[G, X] = fst G X • snd G X := by simp [Hom.smul_def]
    rw [comp_lift, lift_fst, ModObj.comp_smul, GrpObj.comp_inv, lift_fst, lift_snd, h,
      inv_smul_smul, lift_fst_snd]
  inv_hom_id := by
    have h : γ[G, X] = fst G X • snd G X := by simp [Hom.smul_def]
    rw [comp_lift, lift_fst, h, ModObj.comp_smul, lift_fst, lift_snd, smul_inv_smul, lift_fst_snd]

theorem flat_smul : Flat (γ[G, X] : G ⊗ X ⟶ X).left ∧
    UniversallyOpen (γ[G, X] : G ⊗ X ⟶ X).left := by
  have h1 : (γ[G, X] : G ⊗ X ⟶ X) = (actShear G X).hom ≫ snd G X := by simp [actShear]
  have h2 : Flat (snd G X).left := inferInstanceAs (Flat (pullback.snd G.hom X.hom))
  have h3 : UniversallyOpen G.hom := Part02.universallyOpen_over_field G.hom
  have h4 : UniversallyOpen (snd G X).left :=
    inferInstanceAs (UniversallyOpen (pullback.snd G.hom X.hom))
  have h5 : IsIso (actShear G X).hom.left :=
    inferInstanceAs (IsIso ((Over.forget _).map (actShear G X).hom))
  rw [h1, Over.comp_left]
  exact ⟨inferInstance, inferInstance⟩

omit [GrpObj G] [ModObj G X] [ModObj G Y] in
variable {X} in
/-- The square of `G × f` and `f` is cartesian. -/
theorem isPullback_whiskerLeft (f : X ⟶ Y) :
    IsPullback (snd G X).left (G ◁ f).left f.left (snd G Y).left := by
  have h : IsPullback (snd G X) (G ◁ f) f (snd G Y) := by
    refine ⟨⟨by simp⟩, ⟨PullbackCone.IsLimit.mk _ (fun s ↦ lift (s.snd ≫ fst G Y) s.fst)
      (fun s ↦ by simp) (fun s ↦ ?_) (fun s m h1 h2 ↦ ?_)⟩⟩
    · ext1
      · simp
      · simpa using s.condition
    · ext1
      · simp [← h2]
      · simpa using h1
  exact h.map (Over.forget _)

/-- The square of `f × X` and `f` is cartesian. -/
theorem isPullback_whiskerRight {A B : Over (Spec (.of k))} (f : A ⟶ B)
    (X : Over (Spec (.of k))) : IsPullback (fst A X) (f ▷ X) f (fst B X) := by
  refine ⟨⟨by simp⟩, ⟨PullbackCone.IsLimit.mk _ (fun s ↦ lift s.fst (s.snd ≫ snd B X))
    (fun s ↦ by simp) (fun s ↦ ?_) (fun s m h1 h2 ↦ ?_)⟩⟩
  · ext1
    · simpa using s.condition
    · simp
  · ext1
    · simpa using h1
    · simp [← h2]

/-- The group `G` acts transitively on the set underlying `X`: the morphism `(g, x) ↦ (g x, x)`
is surjective. -/
def IsTransitive : Prop := Surjective (ModObj.leftSMul G X).left

variable {X}

theorem exists_smul_point (h : IsTransitive G X) (x x₀ : X.left) :
    ∃ z : (G ⊗ X).left, (γ[G, X] : G ⊗ X ⟶ X).left z = x ∧ (snd G X).left z = x₀ := by
  obtain ⟨w, hw1, hw2⟩ := Scheme.Pullback.exists_preimage_pullback (f := X.hom) (g := X.hom) x x₀
    (Subsingleton.elim (α := PrimeSpectrum k) _ _)
  obtain ⟨z, hz⟩ := h.surj w
  refine ⟨z, ?_, ?_⟩
  · rw [← ModObj.leftSMul_fst, Over.comp_left, Scheme.Hom.comp_apply, hz]
    exact hw1
  · rw [← ModObj.leftSMul_snd (M := G) (X := X), Over.comp_left, Scheme.Hom.comp_apply, hz]
    exact hw2

theorem whiskerLeft_smul_left (f : X ⟶ Y) [IsModHom G f] :
    (γ[G, X] : G ⊗ X ⟶ X).left ≫ f.left =
      (G ◁ f).left ≫ (γ[G, Y] : G ⊗ Y ⟶ Y).left := by
  rw [← Over.comp_left, ← Over.comp_left]
  exact congrArg (·.left) (IsModHom.smul_hom (A := G) (f := f))

/-- Along an equivariant morphism with transitive source, universal generalization at one point
implies universal generalization. -/
theorem univGenAt_of_transitive (f : X ⟶ Y) [IsModHom G f] (ht : IsTransitive G X) {x₀ : X.left}
    (h : UnivGenAt f.left x₀) (x : X.left) : UnivGenAt f.left x := by
  obtain ⟨z, rfl, rfl⟩ := exists_smul_point G ht x x₀
  have := (flat_smul G Y).1
  exact (h.baseChange (isPullback_whiskerLeft G f)).descend (whiskerLeft_smul_left G f)

/-- Along an equivariant morphism with transitive source, flatness at one point implies
flatness. -/
theorem flat_of_transitive (f : X ⟶ Y) [IsModHom G f] (ht : IsTransitive G X) {x₀ : X.left}
    (h : FlatAt f.left x₀) : Flat f.left := by
  refine Flat.of_stalkMap _ fun x ↦ ?_
  obtain ⟨z, rfl, rfl⟩ := exists_smul_point G ht x x₀
  have h1 := (flat_smul G Y).1
  have h2 := (flat_smul G X).1
  refine FlatAt.of_comp _ _ z (flatAt_of_flat _ _) ?_
  rw [whiskerLeft_smul_left]
  change RingHom.Flat _
  rw [Scheme.Hom.stalkMap_comp]
  exact (Flat.stalkMap (γ[G, Y] : G ⊗ Y ⟶ Y).left _).comp
    (h.baseChange (isPullback_whiskerLeft G f))

end Actions

end Buffalo.Groupes.Part03
