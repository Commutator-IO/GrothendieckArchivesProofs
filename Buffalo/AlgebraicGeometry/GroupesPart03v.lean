/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.AlgebraicGeometry.GroupesPart03u
public import StacksFrontier.RingTheory.GeometricallyNormal.TensorProduct
public import StacksFrontier.RingTheory.GeometricallyNormal.Defs
public import StacksFrontier.RingTheory.IntegrallyClosed.FaithfullyFlatDescent
import Grothendieck.Attr

/-!
# Buffalo, algebraic groups, Part 03 (v): regularity and normality of products of schemes

Entries `3ULFIl_2Wis-9030`, `-9412`, `-10265`, `-10463`, `-10525`, `-10598`, `-12756`, `-12948` and
`-13011` of `docs/buffalo-groupes/index.tex`, for schemes over a field `k`.

## Main results

* `isRegular_pullback_of_perfectField`: over a perfect field, the product of two regular schemes,
  one of them locally essentially of finite type, is regular.
* `isRegular_tfae`, `isRegular_tfae_essFiniteType`: the equivalent forms of geometric regularity.
* `isNormal_pullback_of_perfectField`: over a perfect field, the product of two normal schemes is
  normal, without any finiteness hypothesis.
* `isNormal_tfae`: the equivalent forms of geometric normality.

## References

* the Buffalo lectures on algebraic groups (1973), video `3ULFIl_2Wis`
-/

@[expose] public section

namespace Buffalo.Groupes.Part03

open AlgebraicGeometry CategoryTheory Limits TensorProduct

universe u

variable {k : Type u} [Field k]

/-- `X` is locally essentially of finite type over `k`: its points lie in charts `Spec A` with `A`
essentially of finite type. -/
def LocallyEssFiniteType {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) : Prop :=
  ∀ x : X, ∃ c : Chart f, x ∈ Set.range c.i ∧ Algebra.EssFiniteType k c.A

/-- The structure morphism of the spectrum of a `k`-algebra. -/
noncomputable abbrev str (k A : Type u) [Field k] [CommRing A] [Algebra k A] :
    Spec (.of A) ⟶ Spec (.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k A))

theorem locallyEssFiniteType_str (A : Type u) [CommRing A] [Algebra k A]
    [Algebra.EssFiniteType k A] : LocallyEssFiniteType (str k A) :=
  fun x ↦ ⟨Chart.self A, ⟨x, rfl⟩, ‹_›⟩

theorem isRegularScheme_spec (A : Type u) [CommRing A] [IsRegularRing A] :
    IsRegularScheme (Spec (.of A)) := fun x ↦ by
  let p : PrimeSpectrum A := x
  exact (stalk_iff ringInvariant_regular (𝟙 (Spec (.of A))) p).2
    (IsRegularRing.isRegularLocalRing_localization p.asIdeal)

variable {X Y : Scheme.{u}} {f : X ⟶ Spec (.of k)} {g : Y ⟶ Spec (.of k)}

/-- Regularity of a product from the tensor products of charts. -/
theorem isRegularScheme_pullback (h : ∀ (x : X) (y : Y), ∃ (c : Chart f) (d : Chart g),
    x ∈ Set.range c.i ∧ y ∈ Set.range d.i ∧ IsRegularRing (c.A ⊗[k] d.A)) :
    IsRegularScheme (pullback f g) :=
  stalks_pullback ringInvariant_regular fun x y ↦ by
    obtain ⟨c, d, hc, hd, H⟩ := h x y
    exact ⟨c, d, hc, hd, fun p _ ↦ inferInstance⟩

theorem isRegularRing_of_pullback (h : IsRegularScheme (pullback f g)) (c : Chart f) (d : Chart g)
    [IsNoetherianRing (c.A ⊗[k] d.A)] : IsRegularRing (c.A ⊗[k] d.A) :=
  isRegularRing_iff.2 fun p _ ↦ localizations_tensor ringInvariant_regular h c d p

theorem isRegularRing_of_baseChange {K : Type u} [Field K] [Algebra k K]
    (h : IsRegularScheme (pullback f (str k K))) (c : Chart f) [IsNoetherianRing (c.A ⊗[k] K)] :
    IsRegularRing (c.A ⊗[k] K) := by
  have : IsNoetherianRing (c.A ⊗[k] (Chart.self (k := k) K).A) := ‹_›
  exact isRegularRing_of_pullback h c (Chart.self K)

/-- `X` is geometrically regular over `k` in the sense of the lectures: `X_K` is regular for every
finite purely inseparable extension `K` of `k`. -/
def GeomRegular (f : X ⟶ Spec (.of k)) : Prop :=
  ∀ (K : Type u) [Field K] [Algebra k K] [Module.Finite k K] [IsPurelyInseparable k K],
    IsRegularScheme (pullback f (str k K))

theorem GeomRegular.chart [IsLocallyNoetherian X] (h : GeomRegular f) (c : Chart f) :
    Algebra.IsGeometricallyRegular k c.A := by
  refine isGeometricallyRegular_of_finite k c.A fun K _ _ _ _ ↦ isRegularRing_comm ?_
  have := c.isNoetherianRing
  have : IsNoetherianRing (c.A ⊗[k] K) := Algebra.EssFiniteType.isNoetherianRing c.A _
  exact isRegularRing_of_baseChange (h K) c

/-- The product of a geometrically regular scheme and of a regular scheme locally essentially of
finite type is regular. -/
theorem GeomRegular.pullback [IsLocallyNoetherian X] [IsLocallyNoetherian Y] (h : GeomRegular f)
    (hY : IsRegularScheme Y) (hg : LocallyEssFiniteType g) :
    IsRegularScheme (Limits.pullback f g) := by
  refine isRegularScheme_pullback fun x y ↦ ?_
  obtain ⟨c, hc⟩ := exists_chart f x
  obtain ⟨d, hd, _⟩ := hg y
  have := h.chart c
  have := d.isRegularRing hY
  exact ⟨c, d, hc, hd, isRegularRing_comm (isRegularRing_tensor k d.A c.A)⟩

/-- The product of a geometrically regular scheme locally essentially of finite type and of any
regular scheme is regular. -/
theorem GeomRegular.pullback_of_essFiniteType [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
    (h : GeomRegular f) (hf : LocallyEssFiniteType f) (hY : IsRegularScheme Y) :
    IsRegularScheme (Limits.pullback f g) := by
  refine isRegularScheme_pullback fun x y ↦ ?_
  obtain ⟨c, hc, _⟩ := hf x
  obtain ⟨d, hd⟩ := exists_chart g y
  have := h.chart c
  have := d.isRegularRing hY
  exact ⟨c, d, hc, hd, isRegularRing_comm (isRegularRing_tensor_of_essFiniteType k c.A d.A)⟩

/-- 3ULFIl_2Wis-10463 (2:54:23) [prop] Over a perfect field, regular schemes are geometrically
regular. -/
@[buffalo "3ULFIl_2Wis-10463"]
theorem geomRegular_of_perfectField [PerfectField k] [IsLocallyNoetherian X]
    (hX : IsRegularScheme X) : GeomRegular f := fun K _ _ _ _ ↦ by
  refine isRegularScheme_pullback fun x y ↦ ?_
  obtain ⟨c, hc⟩ := exists_chart f x
  have := c.isRegularRing hX
  have := isGeometricallyRegular_of_perfectField k c.A
  exact ⟨c, Chart.self K, hc, ⟨y, rfl⟩, isRegularRing_comm (isRegularRing_tensor k K c.A)⟩

/-- 3ULFIl_2Wis-10265 (2:51:05) [prop] **Over a perfect field, the product of two regular schemes,
one of them locally essentially of finite type, is regular.** -/
@[buffalo "3ULFIl_2Wis-10265"]
theorem isRegular_pullback_of_perfectField [PerfectField k] [IsLocallyNoetherian X]
    [IsLocallyNoetherian Y] (hX : IsRegularScheme X) (hY : IsRegularScheme Y)
    (h : LocallyEssFiniteType f ∨ LocallyEssFiniteType g) :
    IsRegularScheme (pullback f g) := by
  rcases h with h | h
  · exact (geomRegular_of_perfectField hX).pullback_of_essFiniteType h hY
  · exact (geomRegular_of_perfectField hX).pullback hY h

/-- 3ULFIl_2Wis-9030 (2:30:30) [thm] **Over a perfect field `k`, a regular scheme `X` remains
regular after an extension `K` of `k`**, if `X` is locally essentially of finite type or if `K` is
essentially of finite type (finitely generated). -/
@[buffalo "3ULFIl_2Wis-9030"]
theorem isRegular_baseChange_of_perfectField [PerfectField k] [IsLocallyNoetherian X]
    (hX : IsRegularScheme X) (K : Type u) [Field K] [Algebra k K]
    (h : LocallyEssFiniteType f ∨ Algebra.EssFiniteType k K) :
    IsRegularScheme (pullback f (str k K)) :=
  isRegular_pullback_of_perfectField hX (isRegularScheme_spec K)
    (h.imp_right fun h ↦ @locallyEssFiniteType_str _ _ K _ _ h)

/-- 3ULFIl_2Wis-10598 (2:56:38) [prop] **Geometric regularity without finiteness on `X`.** -/
@[buffalo "3ULFIl_2Wis-10598"]
theorem isRegular_tfae [IsLocallyNoetherian X] (f : X ⟶ Spec (.of k)) : List.TFAE [
    ∀ (Y : Scheme.{u}) (g : Y ⟶ Spec (.of k)) [IsLocallyNoetherian Y], IsRegularScheme Y →
      LocallyEssFiniteType g → IsRegularScheme (pullback f g),
    ∀ (K : Type u) [Field K] [Algebra k K] [Algebra.EssFiniteType k K],
      IsRegularScheme (pullback f (str k K)),
    GeomRegular f] := by
  tfae_have 1 → 2 := fun h K _ _ _ ↦
    h _ (str k K) (isRegularScheme_spec K) (locallyEssFiniteType_str K)
  tfae_have 2 → 3 := fun h K _ _ _ _ ↦ h K
  tfae_have 3 → 1 := fun h Y g _ hY hg ↦ h.pullback hY hg
  tfae_finish

/-- 3ULFIl_2Wis-9412 (2:36:52) [prop] **Geometric regularity for `X` locally essentially of finite
type**, `k₁` a perfect extension of `k`. -/
@[buffalo "3ULFIl_2Wis-9412"]
theorem isRegular_tfae_essFiniteType [IsLocallyNoetherian X] (f : X ⟶ Spec (.of k))
    (hf : LocallyEssFiniteType f) (k₁ : Type u) [Field k₁] [Algebra k k₁] [PerfectField k₁] :
    List.TFAE [
    ∀ (Y : Scheme.{u}) (g : Y ⟶ Spec (.of k)) [IsLocallyNoetherian Y], IsRegularScheme Y →
      IsRegularScheme (pullback f g),
    ∀ (K : Type u) [Field K] [Algebra k K], IsRegularScheme (pullback f (str k K)),
    IsRegularScheme (pullback f (str k k₁)),
    ∀ (K : Type u) [Field K] [Algebra k K] [Module.Finite k K],
      IsRegularScheme (pullback f (str k K)),
    GeomRegular f] := by
  tfae_have 1 → 2 := fun h K _ _ ↦ h _ (str k K) (isRegularScheme_spec K)
  tfae_have 2 → 3 := fun h ↦ h k₁
  tfae_have 3 → 4 := fun h K _ _ _ ↦ by
    refine isRegularScheme_pullback fun x y ↦ ?_
    obtain ⟨c, hc, _⟩ := hf x
    have : IsNoetherianRing (k₁ ⊗[k] c.A) := Algebra.EssFiniteType.isNoetherianRing k₁ _
    have : IsNoetherianRing (c.A ⊗[k] k₁) := isNoetherianRing_of_ringEquiv (k₁ ⊗[k] c.A)
      (Algebra.TensorProduct.comm k k₁ c.A).toRingEquiv
    have := isRegularRing_comm (isRegularRing_of_baseChange h c)
    exact ⟨c, Chart.self K, hc, ⟨y, rfl⟩,
      isRegularRing_comm (isRegularRing_of_perfect_extension k c.A k₁ K)⟩
  tfae_have 4 → 5 := fun h K _ _ _ _ ↦ h K
  tfae_have 5 → 1 := fun h Y g _ hY ↦ h.pullback_of_essFiniteType hf hY
  tfae_finish

/-! ## Normality -/

theorem isNormalScheme_spec {A : Type u} [CommRing A] (h : IsNormalRing A) :
    IsNormalScheme (Spec (.of A)) := fun x ↦ by
  let p : PrimeSpectrum A := x
  exact (stalk_iff ringInvariant_normal (𝟙 (Spec (.of A))) p).2 (h p.asIdeal)

theorem isNormalRing_field (K : Type u) [Field K] : IsNormalRing K := fun p _ ↦ by
  have : p = ⊥ := (Ideal.eq_bot_or_top p).resolve_right (Ideal.IsPrime.ne_top ‹_›)
  have : IsDomain (Localization.AtPrime p) := IsLocalization.isDomain_localization
    p.primeCompl_le_nonZeroDivisors
  exact ⟨this, inferInstance⟩

theorem isNormalRing_of_ringEquiv {A B : Type u} [CommRing A] [CommRing B] (e : A ≃+* B)
    (h : IsNormalRing A) : IsNormalRing B := fun p _ ↦ by
  let q : Ideal A := p.comap e.toRingHom
  have : q.IsPrime := Ideal.IsPrime.comap _
  refine ringInvariant_normal _ _ (IsLocalization.ringEquivOfRingEquiv (M := q.primeCompl)
    (T := p.primeCompl) (Localization.AtPrime q) (Localization.AtPrime p) e ?_) (h q)
  ext b
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ha
  · exact fun hb ↦ ⟨e.symm b, fun h ↦ hb (by simpa [q, Ideal.mem_comap] using h),
      e.apply_symm_apply b⟩

/-- Finite purely inseparable extensions suffice in the definition of geometric normality. -/
theorem isGeometricallyNormal_of_finite {A : Type u} [CommRing A] [Algebra k A]
    (h : ∀ (K : Type u) [Field K] [Algebra k K] [Module.Finite k K] [IsPurelyInseparable k K],
      IsNormalRing (K ⊗[k] A)) : Algebra.IsGeometricallyNormal k A := by
  obtain ⟨p, hp⟩ := ExpChar.exists k
  exact ⟨((Algebra.isNormalRing_tensorProduct_tfae k p A
    (perfectClosure k (AlgebraicClosure k))).out 3 1).1 h⟩

/-- Over a perfect field, normal algebras are geometrically normal. -/
theorem isGeometricallyNormal_of_perfectField [PerfectField k] {A : Type u} [CommRing A]
    [Algebra k A] (h : IsNormalRing A) : Algebra.IsGeometricallyNormal k A := by
  refine isGeometricallyNormal_of_finite fun K _ _ _ _ ↦ ?_
  have hb : Function.Bijective (Algebra.ofId k K) :=
    IsPurelyInseparable.bijective_algebraMap_of_isSeparable k K
  exact isNormalRing_of_ringEquiv ((Algebra.TensorProduct.lid k A).symm.trans
    (Algebra.TensorProduct.congr (AlgEquiv.ofBijective _ hb) AlgEquiv.refl)).toRingEquiv h

/-- 3ULFIl_2Wis-12756 (3:32:36) [prop] **The tensor product of two normal algebras over a perfect
field is normal**, without any noetherian hypothesis. -/
@[buffalo "3ULFIl_2Wis-12756"]
theorem isNormalRing_tensor_of_perfectField [PerfectField k] {A B : Type u} [CommRing A]
    [CommRing B] [Algebra k A] [Algebra k B] (hA : IsNormalRing A) (hB : IsNormalRing B) :
    IsNormalRing (A ⊗[k] B) := by
  have := isGeometricallyNormal_of_perfectField (k := k) hA
  exact Algebra.IsGeometricallyNormal.isNormalRing_tensorProduct_of_isNormalRing k A B hB

/-- Normality of a product from the tensor products of charts. -/
theorem isNormalScheme_pullback (h : ∀ (c : Chart f) (d : Chart g), IsNormalRing (c.A ⊗[k] d.A)) :
    IsNormalScheme (pullback f g) :=
  stalks_pullback ringInvariant_normal fun x y ↦ by
    obtain ⟨c, hc⟩ := exists_chart f x
    obtain ⟨d, hd⟩ := exists_chart g y
    exact ⟨c, d, hc, hd, h c d⟩

theorem Chart.isNormalRing (h : IsNormalScheme X) (c : Chart f) : IsNormalRing c.A :=
  fun p _ ↦ c.localizations ringInvariant_normal h p

/-- 3ULFIl_2Wis-12756 (3:32:36) [prop] **Over a perfect field, the product of two normal schemes is
normal.** -/
@[buffalo "3ULFIl_2Wis-12756"]
theorem isNormal_pullback_of_perfectField [PerfectField k] (hX : IsNormalScheme X)
    (hY : IsNormalScheme Y) : IsNormalScheme (pullback f g) :=
  isNormalScheme_pullback fun c d ↦
    isNormalRing_tensor_of_perfectField (c.isNormalRing hX) (d.isNormalRing hY)

/-- `X` is geometrically normal: `X_K` is normal for every finite purely inseparable extension
`K`. -/
def GeomNormal (f : X ⟶ Spec (.of k)) : Prop :=
  ∀ (K : Type u) [Field K] [Algebra k K] [Module.Finite k K] [IsPurelyInseparable k K],
    IsNormalScheme (pullback f (str k K))

theorem isNormalRing_of_baseChange {K : Type u} [Field K] [Algebra k K]
    (h : IsNormalScheme (pullback f (str k K))) (c : Chart f) : IsNormalRing (K ⊗[k] c.A) :=
  isNormalRing_of_ringEquiv (Algebra.TensorProduct.comm k c.A K).toRingEquiv
    fun p hp ↦ localizations_tensor ringInvariant_normal h c (Chart.self K) (hp := hp) p

theorem GeomNormal.chart (h : GeomNormal f) (c : Chart f) :
    Algebra.IsGeometricallyNormal k c.A :=
  isGeometricallyNormal_of_finite fun K _ _ _ _ ↦ isNormalRing_of_baseChange (h K) c

/-- The product of a geometrically normal scheme and of a normal scheme is normal. -/
theorem GeomNormal.pullback (h : GeomNormal f) (hY : IsNormalScheme Y) :
    IsNormalScheme (Limits.pullback f g) :=
  isNormalScheme_pullback fun c d ↦ by
    have := h.chart c
    exact Algebra.IsGeometricallyNormal.isNormalRing_tensorProduct_of_isNormalRing k c.A d.A
      (d.isNormalRing hY)

/-- Normality descends from `k₁ ⊗ A`, `k₁` a perfect extension of `k`, to `K ⊗ A`. -/
theorem isNormalRing_of_perfect_extension {A : Type u} [CommRing A] [Algebra k A] (k₁ : Type u)
    [Field k₁] [Algebra k k₁] [PerfectField k₁] (h : IsNormalRing (k₁ ⊗[k] A)) (K : Type u)
    [Field K] [Algebra k K] (L : Type u) [Field L] [Algebra k L] [Algebra k₁ L]
    [IsScalarTower k k₁ L] (φ : K →ₐ[k] L) : IsNormalRing (K ⊗[k] A) := by
  let := φ.toRingHom.toAlgebra
  have : IsScalarTower k K L := .of_algebraMap_eq fun x ↦ (φ.commutes x).symm
  have := isGeometricallyNormal_of_perfectField (k := k₁) h
  have h1 : IsNormalRing (L ⊗[k₁] (k₁ ⊗[k] A)) :=
    Algebra.IsGeometricallyNormal.isNormalRing_tensorProduct L
  have h2 : IsNormalRing ((K ⊗[k] A) ⊗[K] L) := isNormalRing_of_ringEquiv
    (((Algebra.TensorProduct.cancelBaseChange k k₁ L L A).toRingEquiv.trans
      (Algebra.TensorProduct.cancelBaseChange k K L L A).symm.toRingEquiv).trans
      (Algebra.TensorProduct.comm K L (K ⊗[k] A)).toRingEquiv) h1
  exact isDomain_and_isIntegrallyClosed_atPrime_of_faithfullyFlat h2

/-- 3ULFIl_2Wis-12948 (3:35:48) [prop] **Geometric normality**, `k₁` a perfect extension of `k`:
`X × Y` is normal for every normal `Y`; `X_K` is normal for every extension `K`; `X_{k₁}` is normal;
`X_K` is normal for every finite purely inseparable `K`. -/
@[buffalo "3ULFIl_2Wis-12948"]
theorem isNormal_tfae (f : X ⟶ Spec (.of k)) (k₁ : Type u) [Field k₁] [Algebra k k₁]
    [PerfectField k₁] : List.TFAE [
    ∀ (Y : Scheme.{u}) (g : Y ⟶ Spec (.of k)), IsNormalScheme Y → IsNormalScheme (pullback f g),
    ∀ (K : Type u) [Field K] [Algebra k K], IsNormalScheme (pullback f (str k K)),
    IsNormalScheme (pullback f (str k k₁)),
    GeomNormal f] := by
  tfae_have 1 → 2 := fun h K _ _ ↦ h _ (str k K) (isNormalScheme_spec (isNormalRing_field K))
  tfae_have 2 → 3 := fun h ↦ h k₁
  tfae_have 3 → 4 := fun h K _ _ _ _ ↦ by
    have : Nontrivial (k₁ ⊗[k] K) := inferInstance
    obtain ⟨m, hm⟩ := Ideal.exists_maximal (k₁ ⊗[k] K)
    let : Field ((k₁ ⊗[k] K) ⧸ m) := Ideal.Quotient.field m
    refine stalks_pullback ringInvariant_normal fun x y ↦ ?_
    obtain ⟨c, hc⟩ := exists_chart f x
    have h1 := isNormalRing_of_perfect_extension k₁ (isNormalRing_of_baseChange h c) K
      ((k₁ ⊗[k] K) ⧸ m) ((Ideal.Quotient.mkₐ k m).comp Algebra.TensorProduct.includeRight)
    exact ⟨c, Chart.self K, hc, ⟨y, rfl⟩,
      isNormalRing_of_ringEquiv (Algebra.TensorProduct.comm k K c.A).toRingEquiv h1⟩
  tfae_have 4 → 1 := fun h Y g hY ↦ h.pullback hY
  tfae_finish

end Buffalo.Groupes.Part03
