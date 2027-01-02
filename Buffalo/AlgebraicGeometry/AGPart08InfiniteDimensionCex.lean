/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Noetherian
public import StacksFrontier.RingTheory.NagataInfiniteDimension
public import StacksFrontier.RingTheory.RelativeDimension.QuasiFinite
import Grothendieck.Attr
import StacksFrontier.RingTheory.GRing.FormallySmoothCompletion
import StacksFrontier.RingTheory.RegularLocalRing.Basic

/-!
# Buffalo, algebraic geometry, part 08: the dimension at a point and infinite dimension

Entry `vuys5SNs2eQ-712` of `docs/buffalo-ag/index.tex`. For `Y` regular and `X` Cohen–Macaulay,
locally of finite type over `Y`, the entry characterises the flatness of `f : X ⟶ Y` by the equality
`dim_x X = dim_{f(x)} Y + dim_x X_{f(x)}`. With the dimensions of the local rings this is
`Buffalo.AG.Part08.prop_712_scheme`. With the dimensions of topological spaces at a point (the lower
bound of the dimensions of the open neighbourhoods of the point) the equality is not sufficient if
these dimensions are infinite: let `N` be the regular ring of infinite dimension defined by Nagata,
`X = Spec N`, `Y` the affine line over `X`, and `f` the zero section. All the nonempty open subsets
of `X` and `Y` have infinite dimension, the equality is `∞ = ∞ + 0`, and `f` is not flat.

The chain of prime ideals in `exists_chain` and the argument on the local rings in
`isRegularRing_of_formallySmooth` are adapted from the Stacks development
(`StacksFrontier.RingTheory.NagataInfiniteDimension`, Apache 2.0 license), with an element avoided
by the chain and with formally smooth algebras.

## Main results

* `isRegularRing_nagata`, `isRegularRing_nagata_polynomial`: Nagata's ring and its polynomial ring
  are regular.
* `krullDim_opens`: the nonempty open subsets of the spectrum of Nagata's ring have infinite
  dimension.
* `cex_712`: the counterexample.

## References

* the Buffalo lectures on algebraic geometry (1973), video `vuys5SNs2eQ` (0:11:52)
* Stacks Project, tags 02JC and 0055
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry TopologicalSpace NagataRing

universe u

namespace Buffalo.AG.Part08

namespace InfiniteDimension

variable (k : Type u) [Field k]

attribute [local instance] NagataRing.outsideAlgebra

theorem formallySmooth_outside (i : ℕ) :
    Algebra.FormallySmooth (Outside k i) (MvPolynomial Var k) := by
  let e := (MvPolynomial.renameEquiv k (Equiv.sumCompl fun v : Var ↦ v.1 = i)).symm.trans
    (MvPolynomial.sumAlgEquiv k _ _)
  have he (a : Outside k i) : e (algebraMap (Outside k i) (MvPolynomial Var k) a) =
      MvPolynomial.C a := by
    rw [algebraMap_outside_apply]
    induction a using MvPolynomial.induction_on with
    | C a => simp [e]
    | add a b ha hb => rw [map_add, map_add, ha, hb, map_add]
    | mul_X a v ha =>
      rw [map_mul, map_mul, ha, map_mul, MvPolynomial.rename_X]
      congr 1
      simp [e, Equiv.sumCompl_symm_apply_of_neg (p := fun v : Var ↦ v.1 = i) v.property]
  exact .of_equiv (AlgEquiv.ofCommutes (f := e.toRingEquiv) he).symm

/-- A noetherian and formally smooth algebra over Nagata's ring is a regular ring. -/
theorem isRegularRing_of_formallySmooth (B : Type u) [CommRing B] [Algebra (NagataRing k) B]
    [IsNoetherianRing B] [Algebra.FormallySmooth (NagataRing k) B] : IsRegularRing B := by
  rw [isRegularRing_iff]
  intro Q hQ
  obtain ⟨i, hi⟩ := exists_comap_le_prime (Q.comap (algebraMap (NagataRing k) B))
  have := formallySmooth_outside k i
  let L := Localization.AtPrime Q
  have h1 : Algebra.FormallySmooth (Outside k i) (NagataRing k) := .comp _ (MvPolynomial Var k) _
  let : Algebra (Outside k i) B :=
    ((algebraMap (NagataRing k) B).comp (algebraMap (Outside k i) (NagataRing k))).toAlgebra
  have : IsScalarTower (Outside k i) (NagataRing k) B := .of_algebraMap_eq fun _ ↦ rfl
  have h2 : Algebra.FormallySmooth (Outside k i) B := .comp _ (NagataRing k) _
  have h3 : Algebra.FormallySmooth (Outside k i) L := inferInstance
  have hunit : ∀ a : nonZeroDivisors (Outside k i), IsUnit (algebraMap (Outside k i) L a) := by
    intro a
    rw [IsScalarTower.algebraMap_apply (Outside k i) B L,
      IsLocalization.AtPrime.isUnit_to_map_iff L Q]
    exact fun hmem ↦ rename_notMem_prime (nonZeroDivisors.ne_zero a.property) (hi hmem)
  let : Algebra (FractionRing (Outside k i)) L :=
    (IsLocalization.lift (M := nonZeroDivisors (Outside k i)) (S := FractionRing (Outside k i))
      hunit).toAlgebra
  have : IsScalarTower (Outside k i) (FractionRing (Outside k i)) L :=
    .of_algebraMap_eq fun a ↦ (IsLocalization.lift_eq hunit a).symm
  have h4 : Algebra.FormallySmooth (FractionRing (Outside k i)) L :=
    .localization_base (nonZeroDivisors (Outside k i))
  have h5 : IsNoetherianRing L := IsLocalization.isNoetherianRing Q.primeCompl L inferInstance
  have h6 := isRegularRing_of_formallySmooth_field (FractionRing (Outside k i)) L
  exact IsRegularLocalRing.of_isRegularRing_of_isLocalRing L

theorem isRegularRing_nagata : IsRegularRing (NagataRing k) :=
  isRegularRing_of_formallySmooth k _

theorem isRegularRing_nagata_polynomial : IsRegularRing (Polynomial (NagataRing k)) :=
  isRegularRing_of_formallySmooth k _

theorem exists_chain {a : NagataRing k} (ha : a ≠ 0) (n : ℕ) :
    ∃ (m : ℕ) (_ : n ≤ m) (Q : Fin (m + 1) → PrimeSpectrum (NagataRing k)), StrictMono Q ∧
      ∀ j, a ∉ (Q j).asIdeal := by
  obtain ⟨⟨r, s⟩, rfl⟩ := IsLocalization.mk'_surjective (submonoid k) a
  have hr : r ≠ 0 := by
    rintro rfl
    exact ha (IsLocalization.mk'_zero _)
  obtain ⟨m, hm⟩ := Infinite.exists_notMem_finset (r.vars.image Sigma.fst ∪ Finset.range n)
  rw [Finset.mem_union, not_or, Finset.mem_range, not_lt] at hm
  have hrm : r ∉ prime k m := fun h ↦ hm.1 (mem_image_vars_of_mem_prime hr h)
  let s' : Fin (m + 1) → Set Var := fun j ↦ {v | v.1 = m ∧ v.2.val < j.val}
  have hle (j : Fin (m + 1)) : (Ideal.span (MvPolynomial.X '' s' j) :
      Ideal (MvPolynomial Var k)) ≤ prime k m :=
    Ideal.span_mono (Set.image_mono fun v hv ↦ hv.1)
  let q : Fin (m + 1) → {p : PrimeSpectrum (MvPolynomial Var k) //
      Disjoint (submonoid k : Set (MvPolynomial Var k)) p.asIdeal} := fun j ↦
    ⟨⟨Ideal.span (MvPolynomial.X '' s' j), inferInstance⟩,
      (disjoint_submonoid_prime m).mono_right (hle j)⟩
  have hq : StrictMono q := by
    intro j j' hjj'
    rw [Subtype.mk_lt_mk, ← PrimeSpectrum.asIdeal_lt_asIdeal,
      SetLike.lt_iff_le_and_exists_mem_notMem]
    have hj : j.val < 2 ^ m := (Nat.lt_succ_iff.mp j.isLt).trans_lt m.lt_two_pow_self
    refine ⟨Ideal.span_mono (Set.image_mono fun v hv ↦ ⟨hv.1, hv.2.trans hjj'⟩),
      MvPolynomial.X ⟨m, ⟨j.val, hj⟩⟩, ?_, ?_⟩
    · exact MvPolynomial.X_mem_span_X_image_iff.mpr ⟨rfl, hjj'⟩
    · exact fun h ↦ (lt_irrefl j.val) (MvPolynomial.X_mem_span_X_image_iff.mp h).2
  let e := IsLocalization.primeSpectrumOrderIso (submonoid k) (NagataRing k)
  refine ⟨m, hm.2, fun j ↦ e.symm (q j), (OrderIso.strictMono _).comp hq, fun j h ↦ ?_⟩
  have h1 : algebraMap (MvPolynomial Var k) (NagataRing k) r ∈ (e.symm (q j)).asIdeal := by
    rw [← IsLocalization.mk'_spec (NagataRing k) r s]
    exact Ideal.mul_mem_right _ _ h
  have h2 : r ∈ (e (e.symm (q j))).val.asIdeal := h1
  rw [OrderIso.apply_symm_apply] at h2
  exact hrm (hle j h2)

theorem ringKrullDim_away {a : NagataRing k} (ha : a ≠ 0) :
    ringKrullDim (Localization.Away a) = ⊤ := by
  rw [ringKrullDim, ENat.WithBot.eq_top_iff_forall_ge]
  intro n
  obtain ⟨m, hm, Q, hQ, hQ'⟩ := exists_chain k ha n
  let e := IsLocalization.primeSpectrumOrderIso (Submonoid.powers a) (Localization.Away a)
  let q : Fin (m + 1) → {p : PrimeSpectrum (NagataRing k) //
      Disjoint (Submonoid.powers a : Set (NagataRing k)) p.asIdeal} := fun j ↦
    ⟨Q j, (Ideal.disjoint_powers_iff_notMem _ (Q j).isPrime.isRadical).2 (hQ' j)⟩
  have hq : StrictMono fun j ↦ e.symm (q j) := e.symm.strictMono.comp fun j j' h ↦ hQ h
  exact le_trans (by exact_mod_cast hm)
    (Order.le_krullDim_iff.mpr ⟨⟨m, fun j ↦ e.symm (q j), fun _ ↦ hq Fin.castSucc_lt_succ⟩, rfl⟩)

theorem krullDim_opens (V : Opens (PrimeSpectrum (NagataRing k)))
    (hV : (V : Set (PrimeSpectrum (NagataRing k))).Nonempty) :
    topologicalKrullDim V = ⊤ := by
  obtain ⟨p, hp⟩ := hV
  obtain ⟨_, ⟨a, rfl⟩, hpa, haV⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hp V.isOpen
  have ha : a ≠ 0 := fun h ↦ hpa (h ▸ zero_mem _)
  have h1 := PrimeSpectrum.localization_away_isOpenEmbedding (Localization.Away a) a
  have h2 := PrimeSpectrum.localization_away_comap_range (Localization.Away a) a
  have h3 (z) : PrimeSpectrum.comap (algebraMap (NagataRing k) (Localization.Away a)) z ∈ V :=
    haV (h2.le ⟨z, rfl⟩)
  have h4 := (h1.isInducing.codRestrict h3).topologicalKrullDim_le
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim, ringKrullDim_away k ha] at h4
  exact top_le_iff.1 h4

/-- Nagata's ring as the affine scheme `X`. -/
noncomputable abbrev X : Scheme.{u} := Spec (.of (NagataRing k))

/-- The affine line over `X`. -/
noncomputable abbrev Y : Scheme.{u} := Spec (.of (Polynomial (NagataRing k)))

/-- The zero section. -/
noncomputable def f : X k ⟶ Y k := Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom 0))

theorem isRegularLocalRing_stalk {A : Type u} [CommRing A] (h : IsRegularRing A)
    (x : Spec (.of A)) : IsRegularLocalRing ((Spec (.of A)).presheaf.stalk x) := by
  have := h.isRegularLocalRing_localization (show PrimeSpectrum A from x).asIdeal
  exact .of_ringEquiv (Spec.stalkIso (.of A) x).commRingCatIsoToRingEquiv.symm

theorem dim_X (x : X k) : krullDimAt x = ⊤ := by
  rw [krullDimAt, iInf_eq_top]
  exact fun U ↦ krullDim_opens k ⟨U.val, U.property.1⟩ ⟨x, U.property.2⟩

theorem dim_Y (x : X k) : krullDimAt (f k x) = ⊤ := by
  rw [krullDimAt, iInf_eq_top]
  intro U
  have h1 : IsOpen (f k ⁻¹' U.val) := U.property.1.preimage (f k).continuous
  have h2 := krullDim_opens k ⟨_, h1⟩ ⟨x, U.property.2⟩
  have h3 : Function.LeftInverse
      (Spec.map (CommRingCat.ofHom (Polynomial.C (R := NagataRing k)))) (f k) := fun z ↦ by
    rw [← Scheme.Hom.comp_apply, f, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      show (Polynomial.evalRingHom (0 : NagataRing k)).comp Polynomial.C = RingHom.id _ by
        ext; simp]
    simp
  have h4 : Topology.IsEmbedding (f k) :=
    .of_leftInverse h3 (Scheme.Hom.continuous _) (f k).continuous
  have h5 := ((h4.isInducing.comp Topology.IsInducing.subtypeVal).codRestrict (s := U.val)
    fun z : ↥(⟨_, h1⟩ : Opens (PrimeSpectrum (NagataRing k))) ↦ z.property).topologicalKrullDim_le
  exact top_le_iff.1 (h2.ge.trans h5)

theorem not_flat : ¬ Flat (f k) := by
  intro h
  let := (Polynomial.evalRingHom (0 : NagataRing k)).toAlgebra
  have h1 : Module.Flat (Polynomial (NagataRing k)) (NagataRing k) :=
    (HasRingHomProperty.Spec_iff (P := @Flat)).1 h
  have h2 : IsSMulRegular (NagataRing k) (Polynomial.X : Polynomial (NagataRing k)) :=
    h1.isSMulRegular_of_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero Polynomial.X_ne_zero)
  refine one_ne_zero (h2 (a₁ := (1 : NagataRing k)) (a₂ := 0) ?_)
  change Polynomial.eval 0 Polynomial.X * (1 : NagataRing k) = Polynomial.eval 0 Polynomial.X * 0
  simp

end InfiniteDimension

open InfiniteDimension in
/-- vuys5SNs2eQ-712 (0:11:52) [cex] **The criterion of flatness by the dimensions at the points, in
infinite dimension**: there are regular schemes `X` and `Y` and a morphism `f : X ⟶ Y` of finite
type with `dim_x X = dim_{f(x)} Y + dim_x X_{f(x)}` for every `x`, which is not flat. -/
@[buffalo "vuys5SNs2eQ-712"]
theorem cex_712 : ∃ (X Y : Scheme.{u}) (f : X ⟶ Y), IsNoetherian X ∧ IsNoetherian Y ∧
    (∀ x : X, IsRegularLocalRing (X.presheaf.stalk x) ∧
      Module.IsMaximalCohenMacaulay (X.presheaf.stalk x) (X.presheaf.stalk x)) ∧
    (∀ y : Y, IsRegularLocalRing (Y.presheaf.stalk y)) ∧ LocallyOfFiniteType f ∧
    (∀ x : X, krullDimAt x = krullDimAt (f x) + krullDimAt (f.asFiber x)) ∧ ¬ Flat f := by
  let k := ULift.{u} ℚ
  refine ⟨X k, Y k, f k, inferInstance, inferInstance, fun x ↦ ?_, fun y ↦ ?_, ?_, fun x ↦ ?_,
    not_flat k⟩
  · have := isRegularLocalRing_stalk (isRegularRing_nagata k) x
    refine ⟨this, ?_⟩
    exact (IsRegularLocalRing.isRegular_and_isRegularLocalRing_quotient_and_isMaximalCohenMacaulay
      _).2
  · exact isRegularLocalRing_stalk (isRegularRing_nagata_polynomial k) y
  · refine (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).2 ?_
    exact RingHom.FiniteType.of_surjective _ fun a ↦ ⟨Polynomial.C a, by simp⟩
  · rw [dim_X, dim_Y]
    refine (WithBot.top_add_of_ne_bot ?_).symm
    refine ne_of_gt (lt_of_lt_of_le (WithBot.bot_lt_coe 0) (le_iInf fun U ↦ ?_))
    have : Nonempty U.val := ⟨⟨_, U.property.2⟩⟩
    have : Nonempty (IrreducibleCloseds U.val) :=
      ⟨⟨closure {⟨_, U.property.2⟩}, isIrreducible_singleton.closure, isClosed_closure⟩⟩
    exact Order.krullDim_nonneg

end Buffalo.AG.Part08
