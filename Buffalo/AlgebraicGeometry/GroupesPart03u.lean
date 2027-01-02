/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.AlgebraicGeometry.GroupesPart03t
public import StacksFrontier.RingTheory.Regular.RegularRingHom
import Grothendieck.Attr

/-!
# Buffalo, algebraic groups, Part 03 (u): geometric regularity

Entries `3ULFIl_2Wis-9030`, `-9412`, `-9991`, `-10265`, `-10463`, `-10525`, `-10598`, `-11575` and
`-12550` of `docs/buffalo-groupes/index.tex`.

`Algebra.IsGeometricallyRegular k A` is the definition of the Stacks project: `K ⊗ A` is regular for
every finitely generated extension `K` of `k`.

## Main results

* `isRegularRing_tensor`: `A ⊗ R` is regular if `A` is regular, essentially of finite type, and `R`
  is geometrically regular.
* `isRegularRing_tensor_of_essFiniteType`: `R ⊗ A` is regular if `R` is regular and `A` is
  geometrically regular, essentially of finite type.
* `isGeometricallyRegular_tfae`, `isGeometricallyRegular_tfae_essFiniteType`: the equivalent forms.

## References

* the Buffalo lectures on algebraic groups (1973), video `3ULFIl_2Wis`
-/

@[expose] public section

namespace Buffalo.Groupes.Part03

open TensorProduct

universe u

/-- 3ULFIl_2Wis-9991 (2:46:31) [prop] **Flat descent of regularity.** -/
@[buffalo "3ULFIl_2Wis-9991"]
theorem isRegularLocalRing_of_flat_descent (A : Type u) (B : Type u) [CommRing A] [CommRing B]
    [Algebra A B] [IsLocalRing A] [IsNoetherianRing A] [IsRegularLocalRing B]
    [IsLocalHom (algebraMap A B)] [Module.Flat A B] : IsRegularLocalRing A :=
  IsRegularLocalRing.of_flat_of_isLocalHom B

section Field

variable (k : Type u) [Field k]

/-- Finite purely inseparable extensions suffice in the definition of geometric regularity. -/
theorem isGeometricallyRegular_of_finite (A : Type u) [CommRing A] [Algebra k A]
    (h : ∀ (K : Type u) [Field K] [Algebra k K] [Module.Finite k K] [IsPurelyInseparable k K],
      IsRegularRing (K ⊗[k] A)) : Algebra.IsGeometricallyRegular k A :=
  ⟨(Algebra.forall_isRegularRing_tensorProduct_essFiniteType_iff_finite_isPurelyInseparable
    k A).2 h⟩

/-- Over a perfect field, regular algebras are geometrically regular. -/
theorem isGeometricallyRegular_of_perfectField [PerfectField k] (A : Type u) [CommRing A]
    [Algebra k A] [IsRegularRing A] : Algebra.IsGeometricallyRegular k A := by
  refine isGeometricallyRegular_of_finite k A fun K _ _ _ _ ↦ ?_
  have hb : Function.Bijective (Algebra.ofId k K) :=
    IsPurelyInseparable.bijective_algebraMap_of_isSeparable k K
  exact IsRegularRing.of_ringEquiv ((Algebra.TensorProduct.lid k A).symm.trans
    (Algebra.TensorProduct.congr (AlgEquiv.ofBijective _ hb) AlgEquiv.refl)).toRingEquiv

end Field

/-- Regularity at a prime `q` of a flat algebra, from that of the base at the prime under `q` and of
the closed fibre. -/
theorem isRegularLocalRing_of_closedFibre (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
    [IsNoetherianRing S] [Module.Flat R S] [IsRegularRing R] (q : Ideal S) [q.IsPrime]
    (hF : IsRegularLocalRing (Localization.AtPrime q ⧸ Ideal.map
      (algebraMap S (Localization.AtPrime q)) (Ideal.map (algebraMap R S)
        (q.comap (algebraMap R S))))) : IsRegularLocalRing (Localization.AtPrime q) := by
  let p : Ideal R := q.comap (algebraMap R S)
  change IsRegularLocalRing (Localization.AtPrime q ⧸ Ideal.map
      (algebraMap S (Localization.AtPrime q)) (Ideal.map (algebraMap R S) p)) at hF
  have hp : p.IsPrime := Ideal.IsPrime.comap _
  let := (Localization.localRingHom p q (algebraMap R S) rfl).toAlgebra
  have h1 : IsScalarTower R (Localization.AtPrime p) (Localization.AtPrime q) :=
    .of_algebraMap_eq fun r ↦ by
      rw [RingHom.algebraMap_toAlgebra, Localization.localRingHom_to_map,
        ← IsScalarTower.algebraMap_apply]
  have : IsLocalHom (algebraMap (Localization.AtPrime p) (Localization.AtPrime q)) :=
    inferInstanceAs (IsLocalHom (Localization.localRingHom p q (algebraMap R S) rfl))
  rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq R S (Localization.AtPrime q),
    IsScalarTower.algebraMap_eq R (Localization.AtPrime p) (Localization.AtPrime q),
    ← Ideal.map_map, Localization.AtPrime.map_eq_maximalIdeal] at hF
  exact isRegularLocalRing_of_flat_of_regular_closedFibre (Localization.AtPrime p)
    (Localization.AtPrime q) inferInstance hF

/-- **Regularity of the total ring from that of the base and of the fibres**: a flat noetherian
algebra over a regular ring is regular if its fibres are. (The Stacks project library has this
statement as a private lemma; the reduction to the closed fibres is the same.) -/
theorem isRegularRing_of_flat_of_fibers (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
    [IsNoetherianRing S] [Module.Flat R S] [IsRegularRing R]
    (hf : ∀ (p : Ideal R) [p.IsPrime], IsRegularRing (p.Fiber S)) : IsRegularRing S := by
  refine isRegularRing_iff.2 fun q hq ↦ ?_
  let p : Ideal R := q.comap (algebraMap R S)
  have hp : p.IsPrime := Ideal.IsPrime.comap _
  have hqp : q.LiesOver p := ⟨rfl⟩
  let e : S ⊗[R] p.ResidueField ≃ₐ[R] p.Fiber S := Algebra.TensorProduct.comm R S p.ResidueField
  let P := PrimeSpectrum.primesOverOrderIsoFiber R S p ⟨q, hq, hqp⟩
  have hP : P.asIdeal.comap (Algebra.TensorProduct.includeRight
      (R := R) (A := p.ResidueField) (B := S)).toRingHom = q := by
    apply SetLike.ext'
    change (Algebra.TensorProduct.includeRight (R := R) (A := p.ResidueField) (B := S)) ⁻¹'
      (P.asIdeal : Set (p.Fiber S)) = q
    rw [← PrimeSpectrum.coe_primesOverOrderIsoFiber_symm_apply_coe]
    exact congrArg (fun x : p.primesOver S ↦ ((x : Ideal S) : Set S))
      ((PrimeSpectrum.primesOverOrderIsoFiber R S p).symm_apply_apply ⟨q, hq, hqp⟩)
  let q' : Ideal (S ⊗[R] p.ResidueField) := P.asIdeal.comap e.toRingHom
  have hq' : q'.IsPrime := Ideal.IsPrime.comap _
  have hrq : q'.comap (algebraMap S (S ⊗[R] p.ResidueField)) = q := by
    refine Eq.trans ?_ hP
    ext s
    simp [q', e, Ideal.mem_comap]
  have := hf p
  have : IsRegularRing (S ⊗[R] p.ResidueField) := .of_ringEquiv e.symm.toRingEquiv
  have hF : IsRegularLocalRing (Localization.AtPrime q ⧸
      Ideal.map (algebraMap S (Localization.AtPrime q)) (Ideal.map (algebraMap R S) p)) :=
    .of_ringEquiv (fibreAlgEquivAux₂ p q' q hrq).toRingEquiv
  exact isRegularLocalRing_of_closedFibre R S q hF

section Field

variable (k : Type u) [Field k] (A R : Type u) [CommRing A] [CommRing R] [Algebra k A]
  [Algebra k R]

/-- **`A ⊗ R` is regular if `A` is regular and essentially of finite type over `k`, and `R` is
geometrically regular over `k`.** -/
theorem isRegularRing_tensor [IsRegularRing A] [Algebra.EssFiniteType k A]
    [Algebra.IsGeometricallyRegular k R] : IsRegularRing (A ⊗[k] R) := by
  have : IsNoetherianRing R := Algebra.IsGeometricallyRegular.isNoetherianRing (k := k) ‹_›
  have : IsNoetherianRing (R ⊗[k] A) := Algebra.EssFiniteType.isNoetherianRing R (R ⊗[k] A)
  have : IsNoetherianRing (A ⊗[k] R) := isNoetherianRing_of_ringEquiv (R ⊗[k] A)
    (Algebra.TensorProduct.comm k R A).toRingEquiv
  refine isRegularRing_of_flat_of_fibers A (A ⊗[k] R) fun p _ ↦ ?_
  have : Algebra.EssFiniteType k p.ResidueField := .comp k A _
  exact .of_ringEquiv
    (Algebra.TensorProduct.cancelBaseChange k A A p.ResidueField R).symm.toRingEquiv

/-- The map `F ⊗ A → K ⊗ A` for a subextension `F` of `K`. -/
noncomputable def extendField (K : Type u) [Field K] [Algebra k K] (F : IntermediateField k K) :
    F ⊗[k] A →ₐ[k] K ⊗[k] A :=
  Algebra.TensorProduct.map F.val (AlgHom.id k A)

theorem flat_includeRight (F B C : Type u) [Field F] [CommRing B] [CommRing C] [Algebra F B]
    [Algebra F C] :
    (Algebra.TensorProduct.includeRight : B →ₐ[F] C ⊗[F] B).toRingHom.Flat := by
  let : Algebra B (C ⊗[F] B) := Algebra.TensorProduct.rightAlgebra
  exact Module.Flat.of_linearEquiv (Algebra.TensorProduct.commRight F B C).symm.toLinearEquiv

theorem flat_extendField (K : Type u) [Field K] [Algebra k K] (F : IntermediateField k K) :
    (extendField k A K F).toRingHom.Flat := by
  let e := Algebra.TensorProduct.cancelBaseChange k F F K A
  let ι : F ⊗[k] A →+* K ⊗[F] (F ⊗[k] A) := Algebra.TensorProduct.includeRight.toRingHom
  have h1 : ι.Flat := flat_includeRight F (F ⊗[k] A) K
  have h2 : (extendField k A K F).toRingHom = e.toRingEquiv.toRingHom.comp ι := by
    refine RingHom.ext fun x ↦ ?_
    induction x using TensorProduct.inductionOn with
    | tmul a b => simp [extendField, e, ι, Algebra.smul_def]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  rw [h2]
  exact h1.comp (.of_bijective e.bijective)

/-- Finitely many elements of `K ⊗ A` come from `F ⊗ A`, for some finitely generated `F`. -/
theorem exists_fg_subset_range (K : Type u) [Field K] [Algebra k K] (s : Finset (K ⊗[k] A)) :
    ∃ F : IntermediateField k K, F.FG ∧ (s : Set (K ⊗[k] A)) ⊆ Set.range (extendField k A K F) := by
  classical
  have hmono {F F' : IntermediateField k K} (h : F ≤ F') :
      Set.range (extendField k A K F) ⊆ Set.range (extendField k A K F') := by
    rintro _ ⟨x, rfl⟩
    refine ⟨Algebra.TensorProduct.map (IntermediateField.inclusion h) (AlgHom.id k A) x, ?_⟩
    induction x using TensorProduct.inductionOn with
    | tmul a b => rfl
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  have hone (x : K ⊗[k] A) : ∃ F : IntermediateField k K, F.FG ∧
      x ∈ Set.range (extendField k A K F) := by
    induction x using TensorProduct.inductionOn with
    | tmul a b =>
      exact ⟨IntermediateField.adjoin k {a}, ⟨{a}, by simp⟩,
        (⟨a, IntermediateField.mem_adjoin_simple_self k a⟩ : IntermediateField.adjoin k {a}) ⊗ₜ b,
        rfl⟩
    | add x y hx hy =>
      obtain ⟨F, hF, h1⟩ := hx
      obtain ⟨F', hF', h2⟩ := hy
      obtain ⟨a, ha⟩ := hmono (le_sup_left : F ≤ F ⊔ F') h1
      obtain ⟨b, hb⟩ := hmono (le_sup_right : F' ≤ F ⊔ F') h2
      exact ⟨F ⊔ F', IntermediateField.fg_sup hF hF', a + b, by rw [map_add, ha, hb]⟩
  induction s using Finset.induction_on with
  | empty => exact ⟨⊥, IntermediateField.fg_bot, by simp⟩
  | insert x s _ ih =>
    obtain ⟨F, hF, h1⟩ := hone x
    obtain ⟨F', hF', h2⟩ := ih
    refine ⟨F ⊔ F', IntermediateField.fg_sup hF hF', ?_⟩
    rw [Finset.coe_insert, Set.insert_subset_iff]
    exact ⟨hmono le_sup_left h1, h2.trans (hmono le_sup_right)⟩

/-- After an arbitrary extension of the base field, a geometrically regular algebra essentially of
finite type remains regular: a prime of `K ⊗ A` is generated by a prime of `F ⊗ A` for some
finitely generated `F`. -/
theorem isRegularRing_tensor_field [Algebra.EssFiniteType k A] [Algebra.IsGeometricallyRegular k A]
    (K : Type u) [Field K] [Algebra k K] : IsRegularRing (K ⊗[k] A) := by
  have hN : IsNoetherianRing (K ⊗[k] A) := Algebra.EssFiniteType.isNoetherianRing K (K ⊗[k] A)
  refine isRegularRing_iff.2 fun q hq ↦ ?_
  obtain ⟨s, hs⟩ := (isNoetherianRing_iff_ideal_fg _).1 hN q
  obtain ⟨F, hF, hsF⟩ := exists_fg_subset_range k A K s
  have : Algebra.EssFiniteType k F := IntermediateField.essFiniteType_iff.2 hF
  let φ := extendField k A K F
  let := φ.toRingHom.toAlgebra
  have : Module.Flat (F ⊗[k] A) (K ⊗[k] A) := flat_extendField k A K F
  have h1 : Ideal.map (algebraMap (F ⊗[k] A) (K ⊗[k] A))
      (q.comap (algebraMap (F ⊗[k] A) (K ⊗[k] A))) = q := by
    refine le_antisymm Ideal.map_comap_le ?_
    rw [← hs, Ideal.span_le]
    intro x hx
    obtain ⟨y, rfl⟩ := hsF hx
    exact Ideal.mem_map_of_mem _ (Ideal.mem_comap.2 (Ideal.subset_span hx))
  refine isRegularLocalRing_of_closedFibre (F ⊗[k] A) (K ⊗[k] A) q ?_
  rw [h1, Localization.AtPrime.map_eq_maximalIdeal]
  let := Ideal.Quotient.field (IsLocalRing.maximalIdeal (Localization.AtPrime q))
  infer_instance

/-- **`R ⊗ A` is regular if `R` is regular and `A` is geometrically regular and essentially of
finite type over `k`.** -/
theorem isRegularRing_tensor_of_essFiniteType [Algebra.EssFiniteType k A]
    [Algebra.IsGeometricallyRegular k A] [IsRegularRing R] : IsRegularRing (R ⊗[k] A) := by
  have : IsNoetherianRing (R ⊗[k] A) := Algebra.EssFiniteType.isNoetherianRing R (R ⊗[k] A)
  refine isRegularRing_of_flat_of_fibers R (R ⊗[k] A) fun p _ ↦ ?_
  have := isRegularRing_tensor_field k A p.ResidueField
  exact .of_ringEquiv
    (Algebra.TensorProduct.cancelBaseChange k R R p.ResidueField A).symm.toRingEquiv

variable {k A R} in
theorem isRegularRing_comm (h : IsRegularRing (A ⊗[k] R)) : IsRegularRing (R ⊗[k] A) :=
  .of_ringEquiv (Algebra.TensorProduct.comm k A R).toRingEquiv

/-- 3ULFIl_2Wis-10598 (2:56:38) [prop] **Geometric regularity without finiteness on `A`**: `B ⊗ A`
is regular for every regular `B` essentially of finite type, `K ⊗ A` is regular for every finitely
generated extension `K`, and `K ⊗ A` is regular for every finite purely inseparable `K`, are
equivalent. -/
@[buffalo "3ULFIl_2Wis-10598"]
theorem isGeometricallyRegular_tfae : List.TFAE [
    ∀ (B : Type u) [CommRing B] [Algebra k B] [Algebra.EssFiniteType k B] [IsRegularRing B],
      IsRegularRing (B ⊗[k] A),
    ∀ (K : Type u) [Field K] [Algebra k K] [Algebra.EssFiniteType k K], IsRegularRing (K ⊗[k] A),
    ∀ (K : Type u) [Field K] [Algebra k K] [Module.Finite k K] [IsPurelyInseparable k K],
      IsRegularRing (K ⊗[k] A),
    Algebra.IsGeometricallyRegular k A] := by
  tfae_have 1 → 2 := fun h K _ _ _ ↦ h K
  tfae_have 2 ↔ 3 :=
    Algebra.forall_isRegularRing_tensorProduct_essFiniteType_iff_finite_isPurelyInseparable k A
  tfae_have 2 → 4 := fun h ↦ ⟨h⟩
  tfae_have 4 → 1 := fun h B _ _ _ _ ↦ isRegularRing_tensor k B A
  tfae_finish

theorem isRegularRing_of_perfect_extension_aux [Algebra.EssFiniteType k A] (k₁ : Type u) [Field k₁]
    [Algebra k k₁] [PerfectField k₁] [IsRegularRing (k₁ ⊗[k] A)] (K : Type u) [Field K]
    [Algebra k K] (L : Type u) [Field L] [Algebra k L] [Algebra k₁ L] [IsScalarTower k k₁ L]
    [Algebra.EssFiniteType k₁ L] (φ : K →ₐ[k] L) : IsRegularRing (K ⊗[k] A) := by
  let := φ.toRingHom.toAlgebra
  have : IsScalarTower k K L := .of_algebraMap_eq fun x ↦ (φ.commutes x).symm
  have := isGeometricallyRegular_of_perfectField k₁ (k₁ ⊗[k] A)
  have : IsRegularRing (L ⊗[k₁] (k₁ ⊗[k] A)) :=
    Algebra.IsGeometricallyRegular.isRegularRing_tensorProduct L
  have : IsRegularRing (L ⊗[k] A) :=
    .of_ringEquiv (Algebra.TensorProduct.cancelBaseChange k k₁ L L A).toRingEquiv
  have : IsRegularRing (L ⊗[K] (K ⊗[k] A)) :=
    .of_ringEquiv (Algebra.TensorProduct.cancelBaseChange k K L L A).symm.toRingEquiv
  have := isRegularRing_comm this
  exact IsRegularRing.of_faithfullyFlat ((K ⊗[k] A) ⊗[K] L)

/-- A reduced artinian ring is regular. -/
theorem isRegularRing_of_artinian_reduced (B : Type u) [CommRing B] [IsArtinianRing B]
    [IsReduced B] : IsRegularRing B := by
  refine isRegularRing_iff.2 fun p _ ↦ ?_
  have : IsReduced (Localization.AtPrime p) := inferInstance
  let := (IsArtinianRing.isField_of_isReduced_of_isLocalRing (Localization.AtPrime p)).toField
  infer_instance

/-- If `k₁ ⊗ A` is regular for a perfect extension `k₁` of `k`, so is `K ⊗ A` for every finite
extension `K`. -/
theorem isRegularRing_of_perfect_extension [Algebra.EssFiniteType k A] (k₁ : Type u) [Field k₁]
    [Algebra k k₁] [PerfectField k₁] [IsRegularRing (k₁ ⊗[k] A)] (K : Type u) [Field K]
    [Algebra k K] [Module.Finite k K] : IsRegularRing (K ⊗[k] A) := by
  have : Nontrivial (k₁ ⊗[k] K) := inferInstance
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (k₁ ⊗[k] K)
  let : Field ((k₁ ⊗[k] K) ⧸ m) := Ideal.Quotient.field m
  exact isRegularRing_of_perfect_extension_aux k A k₁ K ((k₁ ⊗[k] K) ⧸ m)
    ((Ideal.Quotient.mkₐ k m).comp Algebra.TensorProduct.includeRight)

/-- 3ULFIl_2Wis-9412 (2:36:52) [prop] **Geometric regularity for `A` essentially of finite type**,
`k₁` a perfect extension of `k`: `R ⊗ A` is regular for every regular `R`; `K ⊗ A` is regular for
every extension `K`; `k₁ ⊗ A` is regular; `K ⊗ A` is regular for every finite extension `K`. -/
@[buffalo "3ULFIl_2Wis-9412"]
theorem isGeometricallyRegular_tfae_essFiniteType [Algebra.EssFiniteType k A] (k₁ : Type u)
    [Field k₁] [Algebra k k₁] [PerfectField k₁] : List.TFAE [
    ∀ (R : Type u) [CommRing R] [Algebra k R] [IsRegularRing R], IsRegularRing (R ⊗[k] A),
    ∀ (K : Type u) [Field K] [Algebra k K], IsRegularRing (K ⊗[k] A),
    IsRegularRing (k₁ ⊗[k] A),
    ∀ (K : Type u) [Field K] [Algebra k K] [Module.Finite k K], IsRegularRing (K ⊗[k] A),
    Algebra.IsGeometricallyRegular k A] := by
  tfae_have 1 → 2 := fun h K _ _ ↦ h K
  tfae_have 2 → 3 := fun h ↦ h k₁
  tfae_have 3 → 4 := fun h K _ _ _ ↦ isRegularRing_of_perfect_extension k A k₁ K
  tfae_have 4 → 5 := fun h ↦
    isGeometricallyRegular_of_finite k A fun K _ _ _ _ ↦ h K
  tfae_have 5 → 1 := fun h R _ _ _ ↦ isRegularRing_tensor_of_essFiniteType k A R
  tfae_finish

/-- 3ULFIl_2Wis-10525 (2:55:25) [prop] The tensor product of two geometrically regular algebras, one
of them essentially of finite type, is geometrically regular. -/
@[buffalo "3ULFIl_2Wis-10525"]
theorem isGeometricallyRegular_tensor [Algebra.EssFiniteType k A]
    [Algebra.IsGeometricallyRegular k A] [Algebra.IsGeometricallyRegular k R] :
    Algebra.IsGeometricallyRegular k (A ⊗[k] R) := by
  refine ⟨fun K _ _ _ ↦ ?_⟩
  have : IsRegularRing (K ⊗[k] A) := Algebra.IsGeometricallyRegular.isRegularRing_tensorProduct K
  have : Algebra.EssFiniteType k (K ⊗[k] A) := .comp k K _
  have := isRegularRing_tensor k (K ⊗[k] A) R
  exact .of_ringEquiv (Algebra.TensorProduct.assoc k k k K A R).toRingEquiv

/-- 3ULFIl_2Wis-12550 (3:29:10) [prop] **A finitely generated extension of `k` is geometrically
regular iff it is separable, iff it is geometrically reduced.** -/
@[buffalo "3ULFIl_2Wis-12550"]
theorem field_tfae (K : Type u) [Field K] [Algebra k K] [Algebra.EssFiniteType k K] : List.TFAE [
    Algebra.IsGeometricallyRegular k K, Algebra.IsTranscendentalSeparable k K,
    Algebra.IsGeometricallyReduced k K] := by
  obtain ⟨p, hp⟩ := ExpChar.exists k
  tfae_have 1 → 3 := fun h ↦ Algebra.isGeometricallyReduced_of_isGeometricallyRegular k K
  tfae_have 2 ↔ 3 := (Algebra.isTranscendentalSeparable_tfae k K p).out 1 4
  tfae_have 3 → 1 := fun h ↦ by
    refine isGeometricallyRegular_of_finite k K fun F _ _ _ _ ↦ ?_
    have h1 : IsReduced (F ⊗[k] K) := inferInstance
    have : Module.Finite K (K ⊗[k] F) := inferInstance
    have : IsArtinianRing (K ⊗[k] F) := .of_finite K _
    have : IsReduced (K ⊗[k] F) :=
      isReduced_of_injective _ (Algebra.TensorProduct.comm k K F).injective
    exact isRegularRing_comm (isRegularRing_of_artinian_reduced _)
  tfae_finish

/-- 3ULFIl_2Wis-10463 (2:54:23) [prop] **Every regular `k`-algebra is geometrically regular iff `k`
is perfect.** -/
@[buffalo "3ULFIl_2Wis-10463"]
theorem perfectField_iff_forall_isGeometricallyRegular : PerfectField k ↔
    ∀ (B : Type u) [CommRing B] [Algebra k B] [IsRegularRing B],
      Algebra.IsGeometricallyRegular k B := by
  refine ⟨fun _ B _ _ _ ↦ isGeometricallyRegular_of_perfectField k B, fun h ↦ ⟨fun {f} hf ↦ ?_⟩⟩
  have : Fact (Irreducible f) := ⟨hf⟩
  have : Module.Finite k (AdjoinRoot f) := (AdjoinRoot.powerBasis hf.ne_zero).finite
  have h1 : Algebra.IsTranscendentalSeparable k (AdjoinRoot f) :=
    ((field_tfae k (AdjoinRoot f)).out 1 2).1 (h (AdjoinRoot f))
  have h2 : Algebra.IsSeparable k (AdjoinRoot f) :=
    (Algebra.isSeparable_iff_isTranscendentalSeparable_and_isAlgebraic k _).2 ⟨h1, inferInstance⟩
  have h3 := h2.isSeparable k (AdjoinRoot.root f)
  rw [IsSeparable, AdjoinRoot.minpoly_root hf.ne_zero] at h3
  exact h3.of_mul_left

/-- 3ULFIl_2Wis-11575 (3:12:55) [prop] **A finitely generated extension `K` of `k` is separable iff
it is a finite separable extension of a purely transcendental extension of `k`.** -/
@[buffalo "3ULFIl_2Wis-11575"]
theorem separable_iff_finite_over_transcendental (K : Type u) [Field K] [Algebra k K]
    [Algebra.EssFiniteType k K] : Algebra.IsTranscendentalSeparable k K ↔
      ∃ s : Set K, IsTranscendenceBasis k ((↑) : s → K) ∧ s.Finite ∧
        Module.Finite (IntermediateField.adjoin k s) K ∧
        Algebra.IsSeparable (IntermediateField.adjoin k s) K := by
  constructor
  · intro h
    have : Algebra.EssFiniteType k (⊤ : IntermediateField k K) :=
      (Algebra.EssFiniteType.iff_of_algEquiv IntermediateField.topEquiv).2 ‹_›
    have : Algebra.IsSeparablyGenerated k K :=
      IntermediateField.topEquiv.isSeparablyGenerated (K := (⊤ : IntermediateField k K))
    obtain ⟨s, hs, hsep⟩ := this.isSeparable
    obtain ⟨t, ht, hsep'⟩ :=
      exists_isTranscendenceBasis_and_isSeparable_of_isSeparable_adjoin_of_essFiniteType
        (L := K) hs hsep
    have : Algebra.EssFiniteType (IntermediateField.adjoin k (t : Set K)) K := .of_comp k _ K
    exact ⟨t, ht, t.finite_toSet, Algebra.finite_of_essFiniteType_of_isAlgebraic, hsep'⟩
  · rintro ⟨s, hs, -, -, hsep⟩
    refine ⟨fun L _ ↦ ?_⟩
    obtain ⟨t, ht, hsep'⟩ :=
      exists_isTranscendenceBasis_and_isSeparable_of_isSeparable_adjoin_of_essFiniteType
        (L := L) hs hsep
    exact ⟨t, ht, hsep'⟩

end Field

end Buffalo.Groupes.Part03
