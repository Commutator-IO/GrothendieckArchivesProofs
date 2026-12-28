/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.AlgebraicGeometry.AGPart08a
public import Mathlib.Algebra.Module.LocalizedModule.Submodule
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Stalk
public import Mathlib.LinearAlgebra.Dimension.Localization
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.RingTheory.AdicCompletion.RingHom
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Localization
import Grothendieck.Attr

/-!
# Buffalo, algebraic geometry: flatness over a regular curve, points with values in local rings

## Main results

* `Buffalo.AG.Part08.prop_584_scheme`: a reduced scheme `X` over an integral scheme `Y` whose local
  rings are Dedekind domains (`Y` regular of dimension at most `1`) is flat if and only if every
  irreducible component of `X` dominates `Y`.
* `Buffalo.AG.Part08.prop_587_scheme`: without `X` reduced, but `X` locally noetherian, `X` is flat
  if and only if every associated point of `X` lies over the generic point of `Y`.
* `Buffalo.AG.Part07.prop_29317_equiv`: the quotients of a finitely generated module over a discrete
  valuation ring which are free of rank `1` correspond to the quotients of dimension `1` of the
  generic fibre.
* `Buffalo.AG.Part09.prop_23692_scheme`: for a complete local ring `A` with maximal ideal `m`, the
  points of a scheme with values in `A` are the compatible systems of points with values in the
  `A / m ^ n`.

## References

* the Buffalo lectures on algebraic geometry (1973)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
open scoped nonZeroDivisors

universe u

namespace Buffalo.AG.Part08

variable {X Y : Scheme.{u}}

/-- A point of an integral scheme is the image of the zero ideal of a local ring if and only if it
is the generic point. -/
theorem fromSpecStalk_eq_genericPoint_iff [IsIntegral Y] (y : Y)
    (p : PrimeSpectrum (Y.presheaf.stalk y)) :
    Y.fromSpecStalk y p = genericPoint Y ↔ p.asIdeal = ⊥ := by
  have hbot : Y.fromSpecStalk y (⊥ : PrimeSpectrum (Y.presheaf.stalk y)) = genericPoint Y := by
    obtain ⟨q, hq⟩ : genericPoint Y ∈ Set.range (Y.fromSpecStalk y) := by
      rw [Scheme.range_fromSpecStalk]
      exact genericPoint_specializes y
    have h : Y.fromSpecStalk y (⊥ : PrimeSpectrum (Y.presheaf.stalk y)) ⤳ genericPoint Y := by
      rw [← hq]
      exact ((PrimeSpectrum.le_iff_specializes _ _).1 bot_le).map (Y.fromSpecStalk y).continuous
    exact (h.antisymm (genericPoint_specializes _)).eq
  constructor
  · intro h
    have := (Y.fromSpecStalk y).isEmbedding.injective (h.trans hbot.symm)
    rw [this]
    rfl
  · intro h
    rw [← hbot]
    exact congrArg _ (PrimeSpectrum.ext h)

/-- For a prime ideal `p` of `𝒪_{X, x}`, the point of `X` defined by `p` lies over the generic point
of `Y` if and only if `p` induces the zero ideal on `𝒪_{Y, f x}`. -/
theorem apply_fromSpecStalk_eq_genericPoint_iff [IsIntegral Y] (f : X ⟶ Y) (x : X)
    (p : PrimeSpectrum (X.presheaf.stalk x)) :
    f (X.fromSpecStalk x p) = genericPoint Y ↔ p.asIdeal.comap (f.stalkMap x).hom = ⊥ := by
  have h := congrArg (fun g : Spec (X.presheaf.stalk x) ⟶ Y => g p)
    (Scheme.SpecMap_stalkMap_fromSpecStalk f (x := x))
  exact (Eq.congr_left h.symm).trans (fromSpecStalk_eq_genericPoint_iff (f x) _)

/-- The generic points of the irreducible components are the points without proper
generization. -/
theorem mem_genericPoints_iff (x : X) : x ∈ genericPoints X ↔ ∀ z : X, z ⤳ x → z = x := by
  constructor
  · intro h z hz
    have hle : closure {x} ⊆ closure {z} := hz.closure_subset
    exact (hz.antisymm (specializes_iff_closure_subset.2
      (h.2 (isIrreducible_singleton.closure) hle))).eq
  · intro h
    refine ⟨isIrreducible_singleton.closure, fun Z hZ hle => ?_⟩
    obtain ⟨z, hz⟩ := QuasiSober.sober hZ.closure isClosed_closure
    have hzx : z ⤳ x := hz.specializes (subset_closure (hle (subset_closure rfl)))
    rw [← h z hzx, hz.def]
    exact subset_closure

/-- Every irreducible component of `X` dominates the integral scheme `Y` if and only if the generic
points of the components of `X` lie over the generic point of `Y`. -/
theorem forall_dense_image_iff [IsIntegral Y] (f : X ⟶ Y) :
    (∀ Z ∈ irreducibleComponents X, Dense (f '' Z)) ↔
      ∀ x ∈ genericPoints X, f x = genericPoint Y := by
  have key (x : X) : Dense (f '' closure {x}) ↔ f x = genericPoint Y := by
    have h : closure (f '' closure {x}) = closure {f x} := by
      rw [closure_image_closure f.continuous, Set.image_singleton]
    rw [dense_iff_closure_eq, h]
    refine ⟨fun h' => ?_, fun h' => by rw [h']; exact genericPoint_spec Y⟩
    exact IsGenericPoint.eq h' (genericPoint_spec Y)
  constructor
  · exact fun h x hx => (key x).1 (h _ hx)
  · intro h Z hZ
    obtain ⟨x, hx⟩ := QuasiSober.sober hZ.1 (isClosed_of_mem_irreducibleComponents Z hZ)
    have hZ' : closure {x} = Z := hx
    subst hZ'
    exact (key x).2 (h x hZ)

/-- vuys5SNs2eQ-584 (0:09:44) [prop] Let `Y` be an integral scheme, regular of dimension at most `1`
(its local rings are Dedekind domains, that is fields or discrete valuation rings), and `X` a
reduced scheme over `Y`. Then `X` is flat over `Y` if and only if every irreducible component of `X`
dominates `Y`. -/
@[buffalo "vuys5SNs2eQ-584"]
theorem prop_584_scheme [IsIntegral Y] [∀ y : Y, IsDedekindDomain (Y.presheaf.stalk y)]
    [IsReduced X] (f : X ⟶ Y) :
    Flat f ↔ ∀ Z ∈ irreducibleComponents X, Dense (f '' Z) := by
  rw [forall_dense_image_iff, Flat.iff_flat_stalkMap]
  have hflat (x : X) : (f.stalkMap x).hom.Flat ↔
      ∀ q ∈ minimalPrimes (X.presheaf.stalk x), q.comap (f.stalkMap x).hom = ⊥ := by
    algebraize [(f.stalkMap x).hom]
    exact prop_584
  simp only [hflat]
  constructor
  · intro h x hx
    rw [← Scheme.fromSpecStalk_closedPoint (x := x), apply_fromSpecStalk_eq_genericPoint_iff]
    refine h x _ ⟨⟨(closedPoint (X.presheaf.stalk x)).isPrime, bot_le⟩, fun r hr hle => ?_⟩
    have hs := (Scheme.range_fromSpecStalk (x := x)).le ⟨⟨r, hr.1⟩, rfl⟩
    have e := ((mem_genericPoints_iff x).1 hx _ hs).trans Scheme.fromSpecStalk_closedPoint.symm
    exact (congrArg PrimeSpectrum.asIdeal ((X.fromSpecStalk x).isEmbedding.injective e)).ge
  · intro h x q hq
    have := hq.1.1
    refine (apply_fromSpecStalk_eq_genericPoint_iff f x ⟨q, this⟩).1
      (h _ ((mem_genericPoints_iff _).2 fun z hz => ?_))
    have hzx : z ∈ Set.range (X.fromSpecStalk x) := by
      rw [Scheme.range_fromSpecStalk]
      exact hz.trans ((Scheme.range_fromSpecStalk (x := x)).le ⟨_, rfl⟩)
    obtain ⟨r, rfl⟩ := hzx
    have hle := (PrimeSpectrum.le_iff_specializes _ _).2
      ((X.fromSpecStalk x).isEmbedding.isInducing.specializes_iff.1 hz)
    exact congrArg _ (PrimeSpectrum.ext (le_antisymm hle (hq.2 ⟨r.isPrime, bot_le⟩ hle)))

/-- A point `x` of a scheme is associated if the maximal ideal of `𝒪_{X, x}` is associated to
`𝒪_{X, x}`. -/
def IsAssociatedPoint (x : X) : Prop :=
  maximalIdeal (X.presheaf.stalk x) ∈
    associatedPrimes (X.presheaf.stalk x) (X.presheaf.stalk x)

open Module.associatedPrimes in
/-- On a locally noetherian scheme, the associated prime ideals of a local ring define associated
points. -/
theorem isAssociatedPoint_fromSpecStalk [IsLocallyNoetherian X] (x : X)
    (p : PrimeSpectrum (X.presheaf.stalk x))
    (hp : p.asIdeal ∈ associatedPrimes (X.presheaf.stalk x) (X.presheaf.stalk x)) :
    IsAssociatedPoint (X.fromSpecStalk x p) := by
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, -⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ x) isOpen_univ
  have hV : IsAffineOpen V := hV
  have : IsNoetherianRing Γ(X, V) := IsLocallyNoetherian.component_noetherian ⟨V, hV⟩
  let q : PrimeSpectrum Γ(X, V) := PrimeSpectrum.comap (X.presheaf.germ V x hxV).hom p
  have hq : q.asIdeal ∈ associatedPrimes Γ(X, V) Γ(X, V) := by
    let _ := TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨x, hxV⟩
    have := hV.isLocalization_stalk ⟨x, hxV⟩
    exact comap_mem_associatedPrimes_of_mem_associatedPrimes_of_isLocalizedModule_of_fg
      (hV.primeIdealOf ⟨x, hxV⟩).asIdeal.primeCompl
      (Algebra.linearMap Γ(X, V) (X.presheaf.stalk x)) p.asIdeal hp
      (IsNoetherian.noetherian _)
  have e : X.fromSpecStalk x p = hV.fromSpec q := by
    rw [← hV.fromSpecStalk_eq_fromSpecStalk hxV]
    rfl
  have hqV : hV.fromSpec q ∈ V := hV.range_fromSpec.le ⟨q, rfl⟩
  rw [e]
  let _ := TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨hV.fromSpec q, hqV⟩
  have hloc : IsLocalization.AtPrime (X.presheaf.stalk (hV.fromSpec q)) q.asIdeal :=
    hV.isLocalization_stalk' q hqV
  refine mem_associatedPrimes_of_comap_mem_associatedPrimes_of_isLocalizedModule
    q.asIdeal.primeCompl (Algebra.linearMap Γ(X, V) (X.presheaf.stalk (hV.fromSpec q))) _ ?_
  have h := IsLocalization.AtPrime.under_maximalIdeal (X.presheaf.stalk (hV.fromSpec q)) q.asIdeal
  exact Eq.mpr (congrArg (· ∈ associatedPrimes Γ(X, V) Γ(X, V)) h) hq

/-- vuys5SNs2eQ-587 (0:09:47) [prop] Let `Y` be an integral scheme, regular of dimension at most
`1`, and `X` a locally noetherian scheme over `Y`. Then `X` is flat over `Y` if and only if every
associated point of `X` lies over the generic point of `Y`. -/
@[buffalo "vuys5SNs2eQ-587"]
theorem prop_587_scheme [IsIntegral Y] [∀ y : Y, IsDedekindDomain (Y.presheaf.stalk y)]
    [IsLocallyNoetherian X] (f : X ⟶ Y) :
    Flat f ↔ ∀ x : X, IsAssociatedPoint x → f x = genericPoint Y := by
  rw [Flat.iff_flat_stalkMap]
  have hflat (x : X) : (f.stalkMap x).hom.Flat ↔
      ∀ q ∈ associatedPrimes (X.presheaf.stalk x) (X.presheaf.stalk x),
        q.comap (f.stalkMap x).hom = ⊥ := by
    algebraize [(f.stalkMap x).hom]
    exact prop_587
  simp only [hflat]
  constructor
  · intro h x hx
    rw [← Scheme.fromSpecStalk_closedPoint (x := x), apply_fromSpecStalk_eq_genericPoint_iff]
    exact h x _ hx
  · intro h x q hq
    have hp : q.IsPrime := IsAssociatedPrime.isPrime hq
    exact (apply_fromSpecStalk_eq_genericPoint_iff f x ⟨q, hp⟩).1
      (h _ (isAssociatedPoint_fromSpecStalk x ⟨q, hp⟩ hq))

end Buffalo.AG.Part08

namespace Buffalo.AG.Part07

section Quotients

variable (A K : Type*) {M V : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Field K]
  [Algebra A K] [IsFractionRing A K] [AddCommGroup M] [Module A M] [Module.Finite A M]
  [AddCommGroup V] [Module A V] [Module K V] [IsScalarTower A K V] (i : M →ₗ[A] V)
  [IsLocalizedModule A⁰ i]

/-- Oqhr-Gt66es-29317 (8:08:37) [prop] Let `A` be a discrete valuation ring with fraction field `K`
and `M` a finitely generated `A`-module, with generic fibre `V = M ⊗ K`. The submodules `N` of `M`
with `M / N` free of rank `1` correspond bijectively to the subspaces `H` of `V` of codimension `1`:
`N` is sent to the subspace it generates, and `H` to its inverse image in `M`. -/
@[buffalo "Oqhr-Gt66es-29317"]
noncomputable def prop_29317_equiv :
    {N : Submodule A M // Module.Free A (M ⧸ N) ∧ Module.finrank A (M ⧸ N) = 1} ≃
      {H : Submodule K V // Module.finrank K (V ⧸ H) = 1} where
  toFun N := ⟨N.val.localized' K A⁰ i, by
    rw [IsLocalization.finrank_eq K A⁰ le_rfl, IsLocalizedModule.finrank_eq A⁰
      (N.val.toLocalizedQuotient' K A⁰ i) le_rfl]
    exact N.property.2⟩
  invFun H := ⟨(H.val.restrictScalars A).comap i, by
    have hN : ((H.val.restrictScalars A).comap i).localized' K A⁰ i = H.val :=
      (Submodule.localized'gi K A⁰ i).l_u_eq _
    have ht : Module.IsTorsionFree A (M ⧸ (H.val.restrictScalars A).comap i) := by
      rw [Module.isTorsionFree_iff_smul_eq_zero]
      intro a x hx
      obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      refine or_iff_not_imp_left.2 fun ha => ?_
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hx
      rw [Submodule.Quotient.mk_eq_zero]
      have hx' : algebraMap A K a • i m ∈ H.val := by
        rw [algebraMap_smul, ← map_smul]
        exact hx
      exact (H.val.smul_mem_iff (by simpa using ha)).1 hx'
    refine ⟨Module.free_of_finite_type_torsion_free', ?_⟩
    rw [← IsLocalizedModule.finrank_eq A⁰
      (((H.val.restrictScalars A).comap i).toLocalizedQuotient' K A⁰ i) le_rfl,
      ← IsLocalization.finrank_eq K A⁰ le_rfl, hN]
    exact H.property⟩
  left_inv N := by
    refine Subtype.ext (le_antisymm (fun m hm => ?_)
      ((Submodule.localized'gi K A⁰ i).gc.le_u_l N.val))
    have := N.property.1
    obtain ⟨n, hn, s, hs⟩ := (Submodule.mem_localized' K A⁰ i N.val (i m)).1 hm
    rw [IsLocalizedModule.mk'_eq_iff, Submonoid.smul_def, ← map_smul] at hs
    obtain ⟨t, ht⟩ := (IsLocalizedModule.eq_iff_exists A⁰ i).1 hs
    have hmem : (t.val * s.val) • m ∈ N.val := by
      rw [mul_smul]
      have := N.val.smul_mem t.val hn
      rwa [← Submonoid.smul_def, ht, Submonoid.smul_def] at this
    rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_smul] at hmem
    rw [← Submodule.Quotient.mk_eq_zero]
    exact (smul_eq_zero.1 hmem).resolve_left
      (mul_ne_zero (nonZeroDivisors.coe_ne_zero t) (nonZeroDivisors.coe_ne_zero s))
  right_inv H := Subtype.ext ((Submodule.localized'gi K A⁰ i).l_u_eq H.val)

end Quotients

end Buffalo.AG.Part07

namespace Buffalo.AG.Part09

section Complete

variable {A : Type u} [CommRing A] [IsLocalRing A] {X : Scheme.{u}}

/-- The inclusion of the `n`-th infinitesimal neighbourhood `Spec A / m ^ n` of the closed point in
`Spec A`. -/
noncomputable def thickening (A : Type u) [CommRing A] [IsLocalRing A] (n : ℕ) :
    Spec (.of (A ⧸ maximalIdeal A ^ n)) ⟶ Spec (.of A) :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (maximalIdeal A ^ n)))

/-- The inclusion of `Spec A / m ^ a` in `Spec A / m ^ b` for `a ≤ b`. -/
noncomputable def thickeningMap (A : Type u) [CommRing A] [IsLocalRing A] {a b : ℕ} (h : a ≤ b) :
    Spec (.of (A ⧸ maximalIdeal A ^ a)) ⟶ Spec (.of (A ⧸ maximalIdeal A ^ b)) :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.factorPow (maximalIdeal A) h))

/-- Every point of `Spec A / m ^ n` lies over the closed point of `Spec A`. -/
theorem thickening_apply (n : ℕ) (z : Spec (.of (A ⧸ maximalIdeal A ^ n))) :
    thickening A n z = closedPoint A := by
  refine PrimeSpectrum.ext (le_antisymm (le_maximalIdeal (thickening A n z).isPrime.ne_top) ?_)
  refine (thickening A n z).isPrime.le_of_pow_le (n := n) fun a ha => ?_
  have key (q : PrimeSpectrum (A ⧸ maximalIdeal A ^ n)) :
      Ideal.Quotient.mk (maximalIdeal A ^ n) a ∈ q.asIdeal := by
    rw [Ideal.Quotient.eq_zero_iff_mem.2 (show a ∈ maximalIdeal A ^ n from ha)]
    exact zero_mem _
  exact key z

/-- 3ULFIl_2Wis-23692 (6:34:52) [prop] For a complete local ring `A` with maximal ideal `m` (for
instance a complete noetherian local ring) and any scheme `X`, a compatible system of points of `X`
with values in the `A / m ^ n` comes from a unique point of `X` with values in `A`: one has
`X(A) = lim X(A / m ^ n)`. -/
@[buffalo "3ULFIl_2Wis-23692"]
theorem prop_23692_scheme [IsAdicComplete (maximalIdeal A) A]
    (f : ∀ n : ℕ, Spec (.of (A ⧸ maximalIdeal A ^ n)) ⟶ X)
    (hf : ∀ {a b : ℕ} (h : a ≤ b), thickeningMap A h ≫ f b = f a) :
    ∃! φ : Spec (.of A) ⟶ X, ∀ n, thickening A n ≫ φ = f n := by
  have hne : Nontrivial (A ⧸ maximalIdeal A ^ 1) := by
    rw [pow_one]
    exact Ideal.Quotient.nontrivial_iff.2 (maximalIdeal.isMaximal A).ne_top
  obtain ⟨w⟩ : Nonempty (Spec (.of (A ⧸ maximalIdeal A ^ 1))) :=
    inferInstanceAs (Nonempty (PrimeSpectrum (A ⧸ maximalIdeal A ^ 1)))
  have hcomp {a b : ℕ} (h : a ≤ b) : thickeningMap A h ≫ thickening A b = thickening A a := by
    rw [thickeningMap, thickening, ← Spec.map_comp]
    rfl
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (f 1 w)) isOpen_univ
  have hU : IsAffineOpen U := hU
  have hr (n : ℕ) : Set.range (f n) ⊆ Set.range hU.fromSpec := by
    rw [hU.range_fromSpec]
    rintro _ ⟨z, rfl⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have : Subsingleton (A ⧸ maximalIdeal A ^ 0) := by
        rw [pow_zero, Ideal.one_eq_top]
        infer_instance
      exact (IsEmpty.false (α := PrimeSpectrum (A ⧸ maximalIdeal A ^ 0)) z).elim
    · have hz : z = thickeningMap A hn w := by
        apply PrimeSpectrum.comap_injective_of_surjective _
          (Ideal.Quotient.mk_surjective (I := maximalIdeal A ^ n))
        refine (thickening_apply n z).trans ?_
        rw [← thickening_apply 1 w, ← hcomp hn]
        rfl
      rw [hz, ← Scheme.Hom.comp_apply, hf hn]
      exact hxU
  let ψ (n : ℕ) : Γ(X, U) →+* A ⧸ maximalIdeal A ^ n :=
    (Spec.preimage (IsOpenImmersion.lift hU.fromSpec (f n) (hr n))).hom
  have hψ (n : ℕ) : Spec.map (CommRingCat.ofHom (ψ n)) ≫ hU.fromSpec = f n := by
    have : CommRingCat.ofHom (ψ n) =
      Spec.preimage (IsOpenImmersion.lift hU.fromSpec (f n) (hr n)) := rfl
    rw [this, Spec.map_preimage, IsOpenImmersion.lift_fac]
  have hψc {a b : ℕ} (h : a ≤ b) :
      (Ideal.Quotient.factorPow (maximalIdeal A) h).comp (ψ b) = ψ a := by
    have : CommRingCat.ofHom (ψ b) ≫
        CommRingCat.ofHom (Ideal.Quotient.factorPow (maximalIdeal A) h) =
        CommRingCat.ofHom (ψ a) := by
      apply Spec.map_injective
      rw [← cancel_mono hU.fromSpec, Spec.map_comp, Category.assoc, hψ, hψ]
      exact hf h
    exact congrArg CommRingCat.Hom.hom this
  let Ψ : Γ(X, U) →+* A := IsAdicComplete.liftRingHom (maximalIdeal A) ψ hψc
  have hΨ (n : ℕ) : thickening A n ≫ Spec.map (CommRingCat.ofHom Ψ) =
      Spec.map (CommRingCat.ofHom (ψ n)) := by
    rw [thickening, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      IsAdicComplete.mk_comp_liftRingHom]
  refine ⟨Spec.map (CommRingCat.ofHom Ψ) ≫ hU.fromSpec, fun n => ?_, fun φ hφ => ?_⟩
  · rw [← Category.assoc, hΨ, hψ]
  · have hc : φ (closedPoint A) ∈ U := by
      rw [← thickening_apply 1 w, ← Scheme.Hom.comp_apply, hφ 1]
      exact hxU
    have hφr : Set.range φ ⊆ Set.range hU.fromSpec := by
      rw [hU.range_fromSpec]
      rintro _ ⟨z, rfl⟩
      exact (Scheme.preimage_eq_top_of_closedPoint_mem φ hc).ge (Set.mem_univ z)
    let χ : Γ(X, U) →+* A := (Spec.preimage (IsOpenImmersion.lift hU.fromSpec φ hφr)).hom
    have hχ : Spec.map (CommRingCat.ofHom χ) ≫ hU.fromSpec = φ := by
      have : CommRingCat.ofHom χ = Spec.preimage (IsOpenImmersion.lift hU.fromSpec φ hφr) := rfl
      rw [this, Spec.map_preimage, IsOpenImmersion.lift_fac]
    have hχΨ : χ = Ψ := by
      refine IsAdicComplete.eq_liftRingHom (maximalIdeal A) ψ hψc χ fun n => ?_
      have : CommRingCat.ofHom χ ≫ CommRingCat.ofHom (Ideal.Quotient.mk (maximalIdeal A ^ n)) =
          CommRingCat.ofHom (ψ n) := by
        apply Spec.map_injective
        rw [← cancel_mono hU.fromSpec, Spec.map_comp, Category.assoc, hχ, hψ]
        exact hφ n
      exact congrArg CommRingCat.Hom.hom this
    rw [← hχ, hχΨ]

end Complete

end Buffalo.AG.Part09
