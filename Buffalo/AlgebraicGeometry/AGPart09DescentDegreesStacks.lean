/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.AlgebraicGeometry.Sites.SheafQuasiCompact
public import Mathlib.CategoryTheory.Sites.Closed
public import Mathlib.CategoryTheory.Sites.Descent.Precoverage
public import StacksFrontier.CategoryTheory.Sites.Descent.StackOfComposite
import Grothendieck.Attr

/-!
# Buffalo course, algebraic geometry, part 09: degrees of descent for the fpqc coverings

Let `F` be a fibred category over the schemes, given by its inverse images, that is a pseudofunctor.
A family of morphisms is of descent of degree `0` (resp. `1`, `2`) for `F` if the functor from the
objects over the base to the objects with a descent datum is faithful (resp. fully faithful, an
equivalence). If the open coverings and the faithfully flat quasi-compact morphisms are of descent
of one of these degrees, so are all the fpqc covering families.

The families considered in the hypothesis are not stable under composition. The proof uses that, for
each degree, the sieves with this property after every base change are the covering sieves of a
Grothendieck topology, and that a topology which contains the open coverings and the faithfully flat
morphisms of affine schemes contains the fpqc topology.

## Main results

* `Buffalo.AG.Part09.isPrestack_toGrothendieck`, `Buffalo.AG.Part09.isStack_toGrothendieck`: the
  statement in degrees `1` and `2` for a class of families stable under base change.
* `Buffalo.AG.Part09.prop_22369_degrees`: the entry of the index.

## References

* the Buffalo lectures on algebraic geometry (1973), video `3ULFIl_2Wis` (6:12:49)
-/

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry Opposite

universe w' w v u

namespace Buffalo.AG.Part09

section General

theorem map_eq_iff_of_iso {A B : Type*} [Category A] [Category B] {G H : A ⥤ B} (e : G ≅ H)
    {M N : A} (φ ψ : M ⟶ N) : G.map φ = G.map ψ ↔ H.map φ = H.map ψ := by
  rw [← cancel_mono (e.hom.app N), e.hom.naturality, e.hom.naturality, cancel_epi]

variable {C : Type u} [Category.{v} C] (F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{w', w})

/-- The families of descent of degree `0`: the functor to the descent data is faithful. -/
def IsFaithfulFor {S : C} (R : Presieve S) : Prop :=
  (F.toDescentData fun f : R.category => f.obj.hom).Faithful

variable {F}

theorem isFaithfulFor_iff {S : C} {R : Presieve S} :
    IsFaithfulFor F R ↔ ∀ {M N : F.obj (.mk (op S))} (φ ψ : M ⟶ N),
      (∀ ⦃Y : C⦄ (f : Y ⟶ S), R f →
        (F.map f.op.toLoc).toFunctor.map φ = (F.map f.op.toLoc).toFunctor.map ψ) → φ = ψ := by
  constructor
  · intro h M N φ ψ hφ
    have h : (F.toDescentData fun f : R.category => f.obj.hom).Faithful := h
    refine h.map_injective ?_
    ext i
    exact hφ _ i.property
  · intro h
    refine ⟨fun {M N φ ψ} hφ => h φ ψ fun Y f hf => ?_⟩
    exact congrArg (fun k => k.hom (⟨Over.mk f, hf⟩ : R.category)) hφ

theorem map_comp_eq {S Y Z : C} (f : Y ⟶ S) (g : Z ⟶ Y) {M N : F.obj (.mk (op S))} (φ ψ : M ⟶ N) :
    (F.map (g ≫ f).op.toLoc).toFunctor.map φ = (F.map (g ≫ f).op.toLoc).toFunctor.map ψ ↔
      (F.map g.op.toLoc).toFunctor.map ((F.map f.op.toLoc).toFunctor.map φ) =
        (F.map g.op.toLoc).toFunctor.map ((F.map f.op.toLoc).toFunctor.map ψ) :=
  map_eq_iff_of_iso (Cat.Hom.toNatIso (F.mapComp f.op.toLoc g.op.toLoc)) φ ψ

theorem map_id_eq {S : C} {M N : F.obj (.mk (op S))} (φ ψ : M ⟶ N) :
    (F.map (𝟙 S).op.toLoc).toFunctor.map φ = (F.map (𝟙 S).op.toLoc).toFunctor.map ψ ↔ φ = ψ :=
  map_eq_iff_of_iso (Cat.Hom.toNatIso (F.mapId (.mk (op S)))) φ ψ

variable (F) in
/-- The topology of the sieves which are of descent of degree `0` after every base change. -/
def faithfulTopology : GrothendieckTopology C where
  sieves X := {T | ∀ ⦃Y : C⦄ (f : Y ⟶ X), IsFaithfulFor F (T.pullback f).arrows}
  top_mem' _ _ _ := isFaithfulFor_iff.2 fun φ ψ h => (map_id_eq φ ψ).1 (h (𝟙 _) trivial)
  pullback_stable' _ _ _ f hT _ g := by
    rw [← Sieve.pullback_comp]
    exact hT (g ≫ f)
  transitive' X T hT R hR Y f := by
    refine isFaithfulFor_iff.2 fun φ ψ h => isFaithfulFor_iff.1 (hT f) φ ψ fun Z g hg => ?_
    have h₁ : IsFaithfulFor F ((R.pullback (g ≫ f)).pullback (𝟙 Z)).arrows := by
      exact hR hg (𝟙 Z)
    refine isFaithfulFor_iff.1 h₁ _ _ fun W k hk => (map_comp_eq g k φ ψ).1 (h (k ≫ g) ?_)
    have hk : R ((k ≫ 𝟙 Z) ≫ g ≫ f) := hk
    rw [Category.comp_id] at hk
    change R ((k ≫ g) ≫ f)
    rwa [Category.assoc]

variable [HasPullbacks C] {K : Precoverage C} [K.IsStableUnderBaseChange]

/-- The base change of a family of a class which is stable under base change. -/
theorem exists_generate_eq_pullback {X Y : C} {R : Presieve X} (hR : R ∈ K X) (f : Y ⟶ X) :
    ∃ R' ∈ K Y, Sieve.generate R' = (Sieve.generate R).pullback f := by
  obtain ⟨ι, Z, g, rfl⟩ := R.exists_eq_ofArrows
  refine ⟨Presieve.ofArrows (fun i => pullback (g i) f) fun i => pullback.snd (g i) f,
    K.mem_coverings_of_isPullback g hR f _ (fun i => pullback.fst (g i) f)
      fun i => (IsPullback.of_hasPullback (g i) f).flip, ?_⟩
  rw [Presieve.ofArrows_pullback, Sieve.pullbackArrows_comm]

/-- If the families of a class stable under base change are of descent of degree `0`, so are the
covering sieves of the topology which they generate. -/
theorem isFaithfulFor_of_mem_toGrothendieck
    (hF : ∀ (S : C) (R : Presieve S), R ∈ K S → IsFaithfulFor F R) {S : C} {T : Sieve S}
    (hT : T ∈ K.toGrothendieck S) : IsFaithfulFor F T.arrows := by
  have hK : K.toGrothendieck ≤ faithfulTopology F := by
    refine Precoverage.toGrothendieck_le_iff_le_toPrecoverage.2 fun X R hR => ?_
    rw [GrothendieckTopology.mem_toPrecoverage_iff]
    intro Y f
    obtain ⟨R', hR', h⟩ := exists_generate_eq_pullback hR f
    rw [← h]
    refine isFaithfulFor_iff.2 fun φ ψ hφ => isFaithfulFor_iff.1 (hF Y R' hR') φ ψ ?_
    exact fun Z g hg => hφ g (Sieve.le_generate R' _ _ hg)
  have h := hK S hT (𝟙 S)
  rwa [Sieve.pullback_id] at h

/-- If the families of a class stable under base change are of descent of degree `1`, so are the
covering sieves of the topology which they generate. The class need not be stable under
composition. -/
theorem isPrestack_toGrothendieck
    (hF : ∀ (S : C) (R : Presieve S), R ∈ K S → F.IsPrestackFor R) :
    F.IsPrestack K.toGrothendieck where
  isSheaf {S} M N := by
    rw [isSheaf_iff_isSheaf_of_type, over_toGrothendieck_eq_toGrothendieck_comap_forget,
      Precoverage.isSheaf_toGrothendieck_iff_of_isStableUnderBaseChange]
    intro X R hR
    simp only [Precoverage.mem_comap_iff, Over.forget_obj] at hR
    obtain ⟨R', hR'⟩ := (Sieve.overEquiv _).symm.surjective (Sieve.generate R)
    rw [Presieve.isSheafFor_iff_generate]
    apply Pseudofunctor.IsPrestackFor.isSheafFor'
    simpa [Sieve.overEquiv_generate, ← Sieve.arrows_generate_map_eq_functorPushforward]
      using hF _ _ hR

variable (F) in
/-- The topology of the covering sieves of `J` which are of descent of degree `2` after every base
change. -/
def stackTopology (J : GrothendieckTopology C) [F.IsPrestack J]
    (h : ∀ X : C, F.IsStackFor (⊤ : Sieve X).arrows) : GrothendieckTopology C where
  sieves X := {T | T ∈ J X ∧ ∀ ⦃Y : C⦄ (f : Y ⟶ X), F.IsStackFor (T.pullback f).arrows}
  top_mem' X := ⟨J.top_mem X, fun Y f => by
    rw [Sieve.pullback_top]
    exact h Y⟩
  pullback_stable' _ _ _ f hT := ⟨J.pullback_stable f hT.1, fun _ g => by
    rw [← Sieve.pullback_comp]
    exact hT.2 (g ≫ f)⟩
  transitive' X T hT R hR := by
    refine ⟨J.transitive hT.1 R fun Y f hf => (hR hf).1, fun Y f => ?_⟩
    refine Pseudofunctor.IsStackFor.transitive (J.pullback_stable f hT.1) (hT.2 f)
      (fun Z g hg => ?_) fun Z g hg => ?_
    · rw [← Sieve.pullback_comp]
      exact (hR hg).1
    · rw [← Sieve.pullback_comp]
      have h₁ := (hR hg).2 (𝟙 Z)
      rwa [Sieve.pullback_id] at h₁

/-- If the families of a class stable under base change are of descent of degree `2`, so are the
covering sieves of the topology which they generate. The class need not be stable under
composition. -/
theorem isStack_toGrothendieck [K.HasIsos]
    (hF : ∀ (S : C) (R : Presieve S), R ∈ K S → F.IsStackFor R) :
    F.IsStack K.toGrothendieck := by
  have := isPrestack_toGrothendieck fun S R hR => (hF S R hR).isPrestackFor
  have htop (X : C) : F.IsStackFor (⊤ : Sieve X).arrows := by
    have h₁ := hF X _ (Precoverage.mem_coverings_of_isIso (𝟙 X))
    rw [← F.IsStackFor_generate_iff, Sieve.generate_of_singleton_isSplitEpi] at h₁
    exact h₁
  have hK : K.toGrothendieck ≤ stackTopology F K.toGrothendieck htop := by
    refine Precoverage.toGrothendieck_le_iff_le_toPrecoverage.2 fun X R hR => ?_
    rw [GrothendieckTopology.mem_toPrecoverage_iff]
    refine ⟨Precoverage.generate_mem_toGrothendieck hR, fun Y f => ?_⟩
    obtain ⟨R', hR', h⟩ := exists_generate_eq_pullback hR f
    rw [← h, F.IsStackFor_generate_iff]
    exact hF Y R' hR'
  refine .of_isStackFor fun S T hT => ?_
  have h := (hK S hT).2 (𝟙 S)
  rwa [Sieve.pullback_id] at h

end General

section Fpqc

/-- A topology on the schemes which contains the open coverings and the faithfully flat morphisms of
affine schemes contains the fpqc topology. -/
theorem fpqcTopology_le {J : GrothendieckTopology Scheme.{u}} (h₁ : Scheme.zariskiTopology ≤ J)
    (h₂ : ∀ {R S : CommRingCat.{u}} (φ : R ⟶ S), Flat (Spec.map φ) → Surjective (Spec.map φ) →
      Sieve.generate (Presieve.singleton (Spec.map φ)) ∈ J (Spec R)) :
    Scheme.fpqcTopology ≤ J := by
  apply le_topology_of_closedSieves_isSheaf
  rw [Scheme.fpqcTopology_eq_propQCTopology]
  have : IsZariskiLocalAtSource @Flat :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.Flat)
  refine (isSheaf_type_propQCTopology_iff (P := @Flat) _).2
    ⟨Presieve.isSheaf_of_le _ h₁ (classifier_isSheaf J), fun φ hφ hs => ?_⟩
  rw [Presieve.isSheafFor_iff_generate]
  exact classifier_isSheaf J _ (h₂ φ hφ hs)

/-- The class of families which consists of the open coverings and of the families which generate
the same sieve as one of their members, faithfully flat and quasi-compact. -/
def basicPrecoverage : Precoverage Scheme.{u} where
  coverings S := {R | R ∈ Scheme.zariskiPrecoverage S ∨ ∃ (X : Scheme.{u}) (g : X ⟶ S),
    (Flat g ∧ Surjective g ∧ QuasiCompact g) ∧ R g ∧
      ∀ ⦃Y : Scheme.{u}⦄ (h : Y ⟶ S), R h → ∃ k : Y ⟶ X, k ≫ g = h}

theorem singleton_mem_basicPrecoverage {X S : Scheme.{u}} (g : X ⟶ S) [Flat g] [Surjective g]
    [QuasiCompact g] : Presieve.singleton g ∈ basicPrecoverage S := by
  refine Or.inr ⟨X, g, ⟨‹_›, ‹_›, ‹_›⟩, ⟨⟩, ?_⟩
  rintro _ _ ⟨⟩
  exact ⟨𝟙 X, Category.id_comp g⟩

instance : basicPrecoverage.{u}.HasIsos where
  mem_coverings_of_isIso f _ := singleton_mem_basicPrecoverage f

instance : basicPrecoverage.{u}.IsStableUnderBaseChange where
  mem_coverings_of_isPullback {ι S X} f hR Y g P p₁ p₂ h := by
    rcases hR with hR | ⟨Z, q, ⟨h₁, h₂, h₃⟩, hq, hZ⟩
    · exact Or.inl (Precoverage.mem_coverings_of_isPullback f hR g p₁ p₂ h)
    · obtain ⟨i⟩ := hq
      refine Or.inr ⟨P i, p₁ i, ⟨MorphismProperty.of_isPullback (P := @Flat) (h i).flip h₁,
        MorphismProperty.of_isPullback (P := @Surjective) (h i).flip h₂,
        MorphismProperty.of_isPullback (P := @QuasiCompact) (h i).flip h₃⟩, ⟨i⟩, ?_⟩
      rintro _ _ ⟨j⟩
      obtain ⟨k, hk⟩ := hZ (f j) ⟨j⟩
      exact ⟨(h i).lift (p₁ j) (p₂ j ≫ k) (by rw [Category.assoc, hk, (h j).w]),
        (h i).lift_fst _ _ _⟩

theorem fpqcTopology_le_basic : Scheme.fpqcTopology ≤ basicPrecoverage.{u}.toGrothendieck := by
  refine fpqcTopology_le (Precoverage.toGrothendieck_mono fun S R hR => Or.inl hR) ?_
  intro R S φ _ _
  exact Precoverage.generate_mem_toGrothendieck (singleton_mem_basicPrecoverage (Spec.map φ))

theorem generate_eq_of_mem_basic {X S : Scheme.{u}} {R : Presieve S} {g : X ⟶ S} (hg : R g)
    (h : ∀ ⦃Y : Scheme.{u}⦄ (h : Y ⟶ S), R h → ∃ k : Y ⟶ X, k ≫ g = h) :
    Sieve.generate R = Sieve.generate (Presieve.singleton g) := by
  refine le_antisymm ?_ ?_
  · refine (Sieve.generate_le_iff _ _).2 fun Y f hf => ?_
    obtain ⟨k, rfl⟩ := h f hf
    exact ⟨_, k, g, ⟨⟩, rfl⟩
  · refine (Sieve.generate_le_iff _ _).2 ?_
    rintro _ _ ⟨⟩
    exact Sieve.le_generate _ _ _ hg

/-- 3ULFIl_2Wis-22369 (6:12:49) [prop] Let `F` be a fibred category over the schemes. If the open
coverings and the faithfully flat quasi-compact morphisms are of descent of degree `0` (resp. `1`,
resp. `2`) for `F`, so are the fpqc covering families. The degrees `0`, `1`, `2` mean that the
functor to the descent data is faithful, fully faithful, an equivalence. -/
@[buffalo "3ULFIl_2Wis-22369"]
theorem prop_22369_degrees
    (F : Pseudofunctor (LocallyDiscrete Scheme.{u}ᵒᵖ) Cat.{w', w}) :
    ((∀ (S : Scheme.{u}) (R : Presieve S), R ∈ Scheme.zariskiPrecoverage S → IsFaithfulFor F R) →
      (∀ {S S' : Scheme.{u}} (g : S' ⟶ S) [Flat g] [Surjective g] [QuasiCompact g],
        IsFaithfulFor F (Presieve.singleton g)) →
      ∀ (S : Scheme.{u}) (R : Presieve S), R ∈ Scheme.fpqcPrecoverage S → IsFaithfulFor F R) ∧
    ((∀ (S : Scheme.{u}) (R : Presieve S), R ∈ Scheme.zariskiPrecoverage S → F.IsPrestackFor R) →
      (∀ {S S' : Scheme.{u}} (g : S' ⟶ S) [Flat g] [Surjective g] [QuasiCompact g],
        F.IsPrestackFor (Presieve.singleton g)) →
      ∀ (S : Scheme.{u}) (R : Presieve S), R ∈ Scheme.fpqcPrecoverage S → F.IsPrestackFor R) ∧
    ((∀ (S : Scheme.{u}) (R : Presieve S), R ∈ Scheme.zariskiPrecoverage S → F.IsStackFor R) →
      (∀ {S S' : Scheme.{u}} (g : S' ⟶ S) [Flat g] [Surjective g] [QuasiCompact g],
        F.IsStackFor (Presieve.singleton g)) →
      ∀ (S : Scheme.{u}) (R : Presieve S), R ∈ Scheme.fpqcPrecoverage S → F.IsStackFor R) := by
  have hmem {S : Scheme.{u}} {R : Presieve S} (hR : R ∈ Scheme.fpqcPrecoverage S) :
      Sieve.generate R ∈ basicPrecoverage.toGrothendieck S :=
    fpqcTopology_le_basic S (Precoverage.generate_mem_toGrothendieck hR)
  refine ⟨fun h₁ h₂ S R hR => ?_, fun h₁ h₂ S R hR => ?_, fun h₁ h₂ S R hR => ?_⟩
  · have key := isFaithfulFor_of_mem_toGrothendieck (F := F) (K := basicPrecoverage) (by
      rintro S R (hR | ⟨X, g, ⟨_, _, _⟩, hg, -⟩)
      · exact h₁ S R hR
      · refine isFaithfulFor_iff.2 fun φ ψ h => isFaithfulFor_iff.1 (h₂ g) φ ψ ?_
        rintro _ _ ⟨⟩
        exact h g hg) (hmem hR)
    refine isFaithfulFor_iff.2 fun φ ψ h => isFaithfulFor_iff.1 key φ ψ ?_
    rintro Y _ ⟨Z, k, f, hf, rfl⟩
    exact (map_comp_eq f k φ ψ).2 (congrArg _ (h f hf))
  · have := isPrestack_toGrothendieck (F := F) (K := basicPrecoverage) (by
      rintro S R (hR | ⟨X, g, ⟨_, _, _⟩, hg, hX⟩)
      · exact h₁ S R hR
      · exact (F.isPrestackFor_iff_of_sieve_eq (generate_eq_of_mem_basic hg hX)).2 (h₂ g))
    exact F.isPrestackFor R (hmem hR)
  · have := isStack_toGrothendieck (F := F) (K := basicPrecoverage) (by
      rintro S R (hR | ⟨X, g, ⟨_, _, _⟩, hg, hX⟩)
      · exact h₁ S R hR
      · exact (F.isStackFor_iff_of_sieve_eq (generate_eq_of_mem_basic hg hX)).2 (h₂ g))
    exact F.isStackFor R (hmem hR)

end Fpqc

end Buffalo.AG.Part09
