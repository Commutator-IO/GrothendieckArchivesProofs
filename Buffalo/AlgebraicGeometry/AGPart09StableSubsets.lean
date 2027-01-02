/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.AlgebraicGeometry.AGPart07Generization
public import Buffalo.AlgebraicGeometry.AGPart08RegularCurve
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Grothendieck.Attr

/-!
# Buffalo course, algebraic geometry, part 09: a sheaf which is not representable

A representable functor `F` on the schemes is a sheaf for the fpqc topology, and
`F(A) = lim F(A / m ^ n)` for every complete noetherian local ring `A`. These conditions are not
sufficient. The example given here is the functor which sends a scheme `T` to the set of the subsets
of `T` which are stable under generization and under specialization.

* It is a sheaf, because the flat morphisms lift the generizations.
* If `A` is a local ring, `F(Spec A)` has two elements, `∅` and `Spec A`, and so has every
  `F(Spec A / m ^ n)` for `n ≥ 1`.
* Assume that a scheme `X` represents `F`, and let `U` be the universal subset of `X`. The points of
  `U`, resp. of its complement, are the images of the points of `Spec ℤ` under the morphism
  `Spec ℤ ⟶ X` which corresponds to `Spec ℤ`, resp. to `∅`. The two sets are closed, so that for
  every scheme `T` the elements of `F(T)` are open and closed. This is false if `T` is the spectrum
  of an infinite product of fields.

## Main results

* `Buffalo.AG.Part09.isSheaf_stableSubsets`: the functor is a sheaf for the fpqc topology.
* `Buffalo.AG.Part09.existsUnique_stableSubsets`: the condition on the local rings.
* `Buffalo.AG.Part09.isEmpty_representableBy_stableSubsets`: it is not representable.
* `Buffalo.AG.Part09.cex_23692`: the counterexample of the entry.

## References

* the Buffalo lectures on algebraic geometry (1973), video `3ULFIl_2Wis` (6:34:52)
-/

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry Opposite IsLocalRing

universe u

namespace Buffalo.AG.Part09

/-- The functor which sends a scheme `T` to the set of the subsets of `T` which are stable under
specialization and under generization. -/
def stableSubsets : Scheme.{u}ᵒᵖ ⥤ Type u where
  obj T := {Z : Set T.unop // StableUnderSpecialization Z ∧ StableUnderGeneralization Z}
  map f := ↾fun Z => ⟨f.unop ⁻¹' Z.val, Z.property.1.preimage f.unop.continuous,
    Z.property.2.preimage f.unop.continuous⟩

theorem mem_stableSubsets_map {T T' : Scheme.{u}} (f : T' ⟶ T) (Z : stableSubsets.obj (op T))
    (t : T') : t ∈ (stableSubsets.map f.op Z).val ↔ f t ∈ Z.val :=
  Iff.rfl

/-- The subsets stable under specialization and generization form a sheaf for the fpqc topology. -/
theorem isSheaf_stableSubsets : Presieve.IsSheaf Scheme.fpqcTopology stableSubsets.{u} := by
  rw [Precoverage.isSheaf_toGrothendieck_iff_of_isStableUnderBaseChange]
  intro S R hR
  obtain ⟨E, rfl⟩ := R.exists_eq_preZeroHypercover
  obtain ⟨hs, hf⟩ := (Scheme.ofArrows_mem_precoverage_iff @Flat).1 hR.2
  refine (Presieve.isSheafFor_arrows_iff _ _).2 fun z hz => ?_
  have key {i j : E.I₀} (x : E.X i) (y : E.X j) (h : E.f i x = E.f j y) :
      x ∈ (z i).val ↔ y ∈ (z j).val := by
    obtain ⟨w, rfl, rfl⟩ := Scheme.Pullback.exists_preimage_pullback x y h
    have := congrArg Subtype.val (hz i j _ (pullback.fst _ _) (pullback.snd _ _) pullback.condition)
    exact Set.ext_iff.1 this w
  let Z : Set S := {s | ∃ i, ∃ x : E.X i, x ∈ (z i).val ∧ E.f i x = s}
  have hZ (i : E.I₀) (x : E.X i) : E.f i x ∈ Z ↔ x ∈ (z i).val :=
    ⟨fun ⟨_, y, hy, h⟩ => (key y x h).1 hy, fun h => ⟨i, x, h, rfl⟩⟩
  have hZs : StableUnderSpecialization Z := by
    intro s t hst hs'
    obtain ⟨i, x, rfl⟩ := hs t
    have := hf i
    obtain ⟨y, hy, rfl⟩ := Flat.generalizingMap (E.f i) hst
    exact (hZ i x).2 ((z i).property.1 hy ((hZ i y).1 hs'))
  have hZg : StableUnderGeneralization Z := by
    intro s t hts hs'
    obtain ⟨i, x, rfl⟩ := hs s
    have := hf i
    obtain ⟨y, hy, rfl⟩ := Flat.generalizingMap (E.f i) hts
    exact (hZ i y).2 ((z i).property.2 hy ((hZ i x).1 hs'))
  refine ⟨⟨Z, hZs, hZg⟩, fun i => Subtype.ext (Set.ext fun x => hZ i x), fun W hW => ?_⟩
  refine Subtype.ext (Set.ext fun s => ?_)
  obtain ⟨i, x, rfl⟩ := hs s
  have h₁ : x ∈ (z i).val ↔ E.f i x ∈ W.val := by
    rw [← hW i]
    exact Iff.rfl
  exact h₁.symm.trans (hZ i x).symm

section Local

variable {A : Type u} [CommRing A] [IsLocalRing A]

/-- A stable subset of the spectrum of a local ring is empty or everything. -/
theorem mem_iff_closedPoint_mem (W : stableSubsets.obj (op (Spec (.of A))))
    (p : Spec (.of A)) : p ∈ W.val ↔ (closedPoint A : Spec (.of A)) ∈ W.val := by
  have h : p ⤳ (closedPoint A : Spec (.of A)) := specializes_closedPoint p
  exact ⟨W.property.1 h, W.property.2 h⟩

/-- For a local ring `A` with maximal ideal `m`, the functor of the stable subsets satisfies
`F(A) = lim F(A / m ^ n)`. -/
theorem existsUnique_stableSubsets
    (z : ∀ n : ℕ, stableSubsets.obj (op (Spec (.of (A ⧸ maximalIdeal A ^ n)))))
    (hz : ∀ {a b : ℕ} (h : a ≤ b), stableSubsets.map (thickeningMap A h).op (z b) = z a) :
    ∃! W : stableSubsets.obj (op (Spec (.of A))),
      ∀ n, stableSubsets.map (thickening A n).op W = z n := by
  have hne : Nontrivial (A ⧸ maximalIdeal A ^ 1) := by
    rw [pow_one]
    exact Ideal.Quotient.nontrivial_iff.2 (maximalIdeal.isMaximal A).ne_top
  obtain ⟨w⟩ : Nonempty (Spec (.of (A ⧸ maximalIdeal A ^ 1))) :=
    inferInstanceAs (Nonempty (PrimeSpectrum (A ⧸ maximalIdeal A ^ 1)))
  have h₁ (n : ℕ) (y : Spec (.of (A ⧸ maximalIdeal A ^ n))) :
      y ∈ (z n).val ↔ w ∈ (z 1).val := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have : Subsingleton (A ⧸ maximalIdeal A ^ 0) := by
        rw [pow_zero, Ideal.one_eq_top]
        infer_instance
      exact (IsEmpty.false (α := PrimeSpectrum (A ⧸ maximalIdeal A ^ 0)) y).elim
    · have hy : y = thickeningMap A hn w := by
        apply PrimeSpectrum.comap_injective_of_surjective _
          (Ideal.Quotient.mk_surjective (I := maximalIdeal A ^ n))
        refine (thickening_apply n y).trans ((thickening_apply 1 w).symm.trans ?_)
        have h : thickeningMap A hn ≫ thickening A n = thickening A 1 := by
          rw [thickeningMap, thickening, ← Spec.map_comp]
          rfl
        rw [← h]
        rfl
      rw [hy, ← hz hn]
      exact Iff.rfl
  refine ⟨⟨{_p | w ∈ (z 1).val}, fun _ _ _ h => h, fun _ _ _ h => h⟩,
    fun n => Subtype.ext (Set.ext fun y => (h₁ n y).symm), fun W hW => ?_⟩
  refine Subtype.ext (Set.ext fun p => (mem_iff_closedPoint_mem W p).trans ?_)
  rw [← thickening_apply 1 w]
  exact Set.ext_iff.1 (congrArg Subtype.val (hW 1)) w

end Local

section Representable

variable {X : Scheme.{u}}

/-- A subset of a scheme which is stable under specialization and is the image of a morphism whose
source is a noetherian scheme is closed. -/
theorem isClosed_range_of_stableUnderSpecialization {P : Scheme.{u}} [IsNoetherian P] (a : P ⟶ X)
    (h : StableUnderSpecialization (Set.range a)) : IsClosed (Set.range a) := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro x hx
  obtain ⟨W, hW, hxW⟩ : ∃ W : X.Opens, IsAffineOpen W ∧ x ∈ W := by
    obtain ⟨_, ⟨W, hW, rfl⟩, hxW, -⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ x) isOpen_univ
    exact ⟨W, hW, hxW⟩
  have : IsAffine W := hW
  have : CompactSpace (a ⁻¹ᵁ W).toScheme :=
    isCompact_iff_compactSpace.1 (TopologicalSpace.NoetherianSpace.isCompact _)
  have : QuasiCompact (a ∣_ W) := quasiCompact_of_compactSpace _
  have hι (y : ↥(a ⁻¹ᵁ W)) : W.ι ((a ∣_ W) y) = a ((a ⁻¹ᵁ W).ι y) :=
    congrArg (fun φ : (a ⁻¹ᵁ W).toScheme ⟶ X => φ y) (morphismRestrict_ι a W)
  refine ⟨W.ι '' (closure (Set.range (a ∣_ W)))ᶜ, ?_,
    W.ι.isOpenEmbedding.isOpenMap _ isClosed_closure.isOpen_compl, ?_⟩
  · rintro _ ⟨w, hw, rfl⟩ ⟨p, hp⟩
    have hpW : p ∈ a ⁻¹ᵁ W := by
      change a p ∈ W
      rw [hp]
      exact w.property
    refine hw (subset_closure ⟨⟨p, hpW⟩, W.ι.isOpenEmbedding.injective ?_⟩)
    rw [hι]
    exact hp
  · refine ⟨⟨x, hxW⟩, fun hx' => hx ?_, rfl⟩
    obtain ⟨y, hy⟩ := (Part08.prop_12865_scheme (a ∣_ W) _).1 hx'
    exact h ((specializes_of_eq (hι y).symm).trans (hy.map W.ι.continuous)) ⟨_, rfl⟩

/-- If `X` represents the functor of the stable subsets, the subset which corresponds to a morphism
`f : T ⟶ X` is the inverse image of the universal subset. -/
theorem homEquiv_val (r : stableSubsets.{u}.RepresentableBy X) {T : Scheme.{u}} (f : T ⟶ X) :
    (r.homEquiv f).val = f ⁻¹' (r.homEquiv (𝟙 X)).val := by
  have h := r.homEquiv_comp f (𝟙 X)
  rw [Category.comp_id] at h
  rw [h]
  rfl

/-- If `X` represents the functor of the stable subsets, the points of `X` at which the universal
subset takes a given value are the points of the image of `Spec ℤ`. -/
theorem isClosed_of_representableBy (r : stableSubsets.{u}.RepresentableBy X) (c : Prop) :
    IsClosed {x : X | x ∈ (r.homEquiv (𝟙 X)).val ↔ c} := by
  let P : Scheme.{u} := Spec (.of (ULift.{u} ℤ))
  let F (T : Scheme.{u}) : stableSubsets.obj (op T) :=
    ⟨{_t | c}, fun _ _ _ h => h, fun _ _ _ h => h⟩
  let a : P ⟶ X := r.homEquiv.symm (F P)
  have ha (p : P) : a p ∈ (r.homEquiv (𝟙 X)).val ↔ c := by
    have h := homEquiv_val r a
    rw [Equiv.apply_symm_apply] at h
    exact (Set.ext_iff.1 h p).symm
  have hr : {x : X | x ∈ (r.homEquiv (𝟙 X)).val ↔ c} = Set.range a := by
    ext x
    constructor
    · intro hx
      let q := X.fromSpecResidueField x
      let t : Spec (X.residueField x) ⟶ P := specULiftZIsTerminal.from _
      have hq : q = t ≫ a := by
        apply r.homEquiv.injective
        refine Subtype.ext (Set.ext fun s => ?_)
        rw [homEquiv_val r q, homEquiv_val r (t ≫ a)]
        have hs : q s = x := by
          have : q s ∈ Set.range q := ⟨s, rfl⟩
          rwa [Scheme.range_fromSpecResidueField] at this
        change q s ∈ (r.homEquiv (𝟙 X)).val ↔ (t ≫ a) s ∈ (r.homEquiv (𝟙 X)).val
        rw [hs, Scheme.Hom.comp_apply]
        exact Iff.trans hx (ha _).symm
      have h : x ∈ Set.range q := by
        rw [Scheme.range_fromSpecResidueField]
        rfl
      obtain ⟨s, hs⟩ := h
      refine ⟨t s, ?_⟩
      rw [← Scheme.Hom.comp_apply, ← hq, hs]
    · rintro ⟨p, rfl⟩
      exact ha p
  have hP : IsNoetherianRing (ULift.{u} ℤ) :=
    isNoetherianRing_of_ringEquiv ℤ ULift.ringEquiv.symm
  have : IsNoetherianRing (CommRingCat.of (ULift.{u} ℤ)) := hP
  rw [hr]
  refine isClosed_range_of_stableUnderSpecialization a ?_
  rw [← hr]
  intro x y hxy hx
  exact (Iff.intro ((r.homEquiv (𝟙 X)).property.2 hxy)
    ((r.homEquiv (𝟙 X)).property.1 hxy)).trans hx

/-- If the functor of the stable subsets is representable, the stable subsets of every scheme are
open. -/
theorem isOpen_of_representableBy (r : stableSubsets.{u}.RepresentableBy X) {T : Scheme.{u}}
    (Z : stableSubsets.obj (op T)) : IsOpen Z.val := by
  have h := homEquiv_val r (r.homEquiv.symm Z)
  rw [Equiv.apply_symm_apply] at h
  rw [h]
  refine IsOpen.preimage (r.homEquiv.symm Z).continuous ?_
  rw [← isClosed_compl_iff]
  convert isClosed_of_representableBy r False using 1
  ext x
  exact Iff.of_eq (iff_false _).symm

/-- An infinite product of fields with two elements. -/
abbrev infiniteProduct : Type u := ULift.{u} (ℕ → ZMod 2)

theorem infiniteProduct_mul_sub (a : infiniteProduct.{u}) : a * (1 - a) = 0 := by
  refine ULift.down_injective (funext fun n => ?_)
  change a.down n * (1 - a.down n) = 0
  generalize a.down n = x
  revert x
  decide

/-- The prime ideals of the infinite product are maximal. -/
theorem eq_of_specializes (p q : PrimeSpectrum infiniteProduct.{u}) (h : p ⤳ q) : p = q := by
  have hpq : p.asIdeal ≤ q.asIdeal := (PrimeSpectrum.le_iff_specializes p q).2 h
  refine PrimeSpectrum.ext (le_antisymm hpq fun a ha => ?_)
  have h₀ : a * (1 - a) ∈ p.asIdeal := by
    rw [infiniteProduct_mul_sub]
    exact zero_mem _
  refine (p.isPrime.mem_or_mem h₀).resolve_right fun h₁ => q.isPrime.ne_top ?_
  rw [Ideal.eq_top_iff_one]
  have h₂ := add_mem ha (hpq h₁)
  rwa [add_sub_cancel] at h₂

/-- The infinite product has infinitely many prime ideals. -/
theorem infinite_primeSpectrum : Infinite (PrimeSpectrum infiniteProduct.{u}) := by
  let e (n : ℕ) : infiniteProduct.{u} →+* ZMod 2 :=
    (Pi.evalRingHom (fun _ : ℕ => ZMod 2) n).comp ULift.ringEquiv.toRingHom
  refine Infinite.of_injective (fun n : ℕ => PrimeSpectrum.comap (e n) ⊥) fun n m h => ?_
  by_contra hnm
  let a : infiniteProduct.{u} := ULift.up (Pi.single m 1)
  have h₁ : a ∈ (PrimeSpectrum.comap (e n) ⊥).asIdeal := by
    change (Pi.single m 1 : ℕ → ZMod 2) n = 0
    exact Pi.single_eq_of_ne hnm 1
  have h₂ : a ∈ (PrimeSpectrum.comap (e m) ⊥).asIdeal := by
    have h' : PrimeSpectrum.comap (e n) ⊥ = PrimeSpectrum.comap (e m) ⊥ := h
    rwa [← h']
  have h₃ : (Pi.single m 1 : ℕ → ZMod 2) m = 0 := h₂
  rw [Pi.single_eq_same] at h₃
  exact one_ne_zero h₃

/-- The functor of the stable subsets is not representable by a scheme. -/
theorem isEmpty_representableBy_stableSubsets (X : Scheme.{u}) :
    IsEmpty (stableSubsets.{u}.RepresentableBy X) := by
  refine ⟨fun r => ?_⟩
  have hd : DiscreteTopology (PrimeSpectrum infiniteProduct.{u}) := by
    refine discreteTopology_iff_forall_isOpen.2 fun Z => ?_
    exact isOpen_of_representableBy r (T := Spec (.of infiniteProduct.{u}))
      ⟨Z, fun x y h hx => eq_of_specializes x y h ▸ hx,
        fun x y h hx => (eq_of_specializes y x h).symm ▸ hx⟩
  have : Finite (PrimeSpectrum infiniteProduct.{u}) := finite_of_compact_of_discrete
  exact infinite_primeSpectrum.not_finite this

end Representable

/-- 3ULFIl_2Wis-23692 (6:34:52) [prop] (the conditions are not sufficient) There is a functor `F` on
the schemes which is a sheaf for the fpqc topology, satisfies `F(A) = lim F(A / m ^ n)` for every
complete noetherian local ring `A` with maximal ideal `m`, and is not representable by a scheme. -/
@[buffalo "3ULFIl_2Wis-23692"]
theorem cex_23692 : ∃ F : Scheme.{u}ᵒᵖ ⥤ Type u,
    Presieve.IsSheaf Scheme.fpqcTopology F ∧
    (∀ (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
      [IsAdicComplete (maximalIdeal A) A]
      (z : ∀ n : ℕ, F.obj (op (Spec (.of (A ⧸ maximalIdeal A ^ n))))),
      (∀ {a b : ℕ} (h : a ≤ b), F.map (thickeningMap A h).op (z b) = z a) →
        ∃! w : F.obj (op (Spec (.of A))), ∀ n, F.map (thickening A n).op w = z n) ∧
    ∀ X : Scheme.{u}, IsEmpty (F.RepresentableBy X) :=
  ⟨stableSubsets, isSheaf_stableSubsets, fun _ _ _ _ _ z hz => existsUnique_stableSubsets z hz,
    isEmpty_representableBy_stableSubsets⟩

end Buffalo.AG.Part09
