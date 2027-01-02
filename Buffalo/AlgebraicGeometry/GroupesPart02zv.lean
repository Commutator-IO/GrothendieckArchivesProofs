/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.AlgebraicGeometry.GroupesPart02zt
public import Buffalo.AlgebraicGeometry.GroupesPart02zu
public import Mathlib.AlgebraicGeometry.Group.Affine
public import Mathlib.AlgebraicGeometry.Group.Smooth
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.Filtration
public import Mathlib.RingTheory.Jacobson.Ring
public import Mathlib.RingTheory.Nilpotent.GeometricallyReduced
import Grothendieck.Attr

/-!
# Buffalo, algebraic groups, Part 02 (zv): groups over a field of characteristic `0`

Entries `_lTf_L0yvrU-8899`, `3ULFIl_2Wis-19004` and `3ULFIl_2Wis-19065` of
`docs/buffalo-groupes/index.tex`: Cartier's theorem for affine groups.

## Main results

* `nilradical_le_pow`: in characteristic `0`, the nilpotent functions on an affine monoid with
  finitely generated augmentation ideal `I` lie in every power of `I`.
* `isReduced_of_charZero`: an affine group of finite type over a field of characteristic `0` is
  reduced (P. Cartier).
* `counit_bijective_of_radicial`: over a field of characteristic `0`, an affine group whose
  underlying space is a point is trivial.

## References

* the Buffalo lectures on algebraic groups (1973), videos `_lTf_L0yvrU` and `3ULFIl_2Wis`
-/

@[expose] public section

namespace Buffalo.Groupes.Part02

open TensorProduct LinearMap WithConv Coalgebra

universe u

/-- A derivation of a commutative `ℚ`-algebra preserves the nilpotent elements. -/
theorem isNilpotent_of_leibniz {A : Type*} [CommRing A] [Algebra ℚ A] (D : A →+ A)
    (hD : ∀ a b, D (a * b) = a * D b + b * D a) {y : A} (hy : IsNilpotent y) :
    IsNilpotent (D y) := by
  have hpow (z : A) (n : ℕ) : D (z ^ (n + 1)) = ((n + 1 : ℕ) : A) * z ^ n * D z := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, hD, ih]; push_cast; ring
  have hQ (n : ℕ) (a : A) (h : ((n + 1 : ℕ) : A) * a = 0) : a = 0 := by
    have hu : IsUnit ((n + 1 : ℕ) : A) := by
      have := (IsUnit.mk0 ((n + 1 : ℕ) : ℚ) (by positivity)).map (algebraMap ℚ A)
      rwa [map_natCast] at this
    exact (hu.mul_right_eq_zero).1 h
  obtain ⟨n, hn⟩ := hy
  have key (j : ℕ) (hj : j ≤ n) : y ^ (n - j) * D y ^ (2 * j) = 0 := by
    induction j with
    | zero => simpa using hn
    | succ j ih =>
      have h1 := ih (by omega)
      obtain ⟨m, hm⟩ : ∃ m, n - j = m + 1 := ⟨n - j - 1, by omega⟩
      have hm' : n - (j + 1) = m := by omega
      rw [hm] at h1
      have h2 := congrArg D h1
      rw [hD, map_zero, hpow] at h2
      rw [hm']
      apply hQ m
      have h3 : y ^ (m + 1) * D (D y ^ (2 * j)) * D y = 0 := by
        rcases j with _ | j
        · have h0 : D 1 = 0 := by simpa using hD 1 1
          simp [h0]
        · have : 2 * (j + 1) = 2 * j + 1 + 1 := by ring
          rw [this] at h1 ⊢
          rw [hpow]
          linear_combination (((2 * j + 1 + 1 : ℕ) : A) * D (D y)) * h1
      linear_combination D y * h2 - h3
  exact ⟨2 * n, by simpa using key n le_rfl⟩

section Cartier

variable {k : Type u} [Field k] {A : Type u} [CommRing A]

/-- In characteristic `0`, the nilpotent functions lie in every power of the augmentation ideal. -/
theorem nilradical_le_pow [Bialgebra k A] [CharZero k] (hI : (augIdeal k A).FG) (m : ℕ) {y : A}
    (hy : IsNilpotent y) : y ∈ augIdeal k A ^ m := by
  obtain ⟨n, x, X, hx, hX, h⟩ := exists_dual_generators k A hI
  let _ : Algebra ℚ A := ((algebraMap k A).comp (algebraMap ℚ k)).toAlgebra
  induction m generalizing y with
  | zero => simp
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hpos
    · rw [zero_add, pow_one, RingHom.mem_ker]
      exact (hy.map (Bialgebra.counitAlgHom k A)).eq_zero
    have h1 := euler hx hX h m (ih hy)
    have h2 : ∑ i, x i * rightOp (X i).ofConv y ∈ augIdeal k A ^ (m + 1) := by
      refine Ideal.sum_mem _ fun i _ ↦ ?_
      rw [pow_succ']
      exact Ideal.mul_mem_mul (hx i) (ih (isNilpotent_of_leibniz
        (rightOp (X i).ofConv).toAddMonoidHom (fun a b ↦ rightOp_mul (hX i) a b) hy))
    have h3 := sub_mem h2 h1
    rw [sub_sub_cancel] at h3
    have h4 := Ideal.mul_mem_left _ (algebraMap k A (m : k)⁻¹) h3
    rwa [← mul_assoc, ← map_natCast (algebraMap k A) m, ← map_mul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.2 hpos.ne'), map_one, one_mul] at h4

/-- `u ↦ (id ⊗ u) Δ` is compatible with the products. -/
theorem rightOp_conv [Bialgebra k A] (u v : WithConv (A →ₗ[k] k)) (a : A) :
    rightOp u.ofConv (rightOp v.ofConv a) = rightOp (u * v).ofConv a := by
  refine Module.forall_dual_apply_eq_zero_iff k _ |>.1 (fun w ↦ ?_) |> sub_eq_zero.1
  have h1 := conv_eq_rightOp (toConv w * u) v a
  rw [mul_assoc, conv_eq_rightOp, conv_eq_rightOp (toConv w) u] at h1
  rw [map_sub, sub_eq_zero]
  exact h1.symm

theorem rightOp_one [Bialgebra k A] (a : A) :
    rightOp (1 : WithConv (A →ₗ[k] k)).ofConv a = a := by
  refine Module.forall_dual_apply_eq_zero_iff k _ |>.1 (fun w ↦ ?_) |> sub_eq_zero.1
  have h1 := conv_eq_rightOp (toConv w) 1 a
  rw [mul_one] at h1
  rw [map_sub, sub_eq_zero]
  exact h1.symm

/-- The translation by a point `g` of `G`, an endomorphism of the algebra of functions. -/
noncomputable def translate [Bialgebra k A] (g : A →ₐ[k] k) : A →ₐ[k] A :=
  (Algebra.TensorProduct.lift (AlgHom.id k A) ((Algebra.ofId k A).comp g)
    fun _ _ ↦ Commute.all _ _).comp
    (Bialgebra.comulAlgHom k A)

theorem translate_eq [Bialgebra k A] (g : A →ₐ[k] k) (a : A) :
    translate g a = rightOp g.toLinearMap a := by
  change Algebra.TensorProduct.lift (AlgHom.id k A) ((Algebra.ofId k A).comp g)
    (fun _ _ ↦ Commute.all _ _) (comul a) =
    TensorProduct.rid k A (g.toLinearMap.lTensor A (comul a))
  induction comul (R := k) a using TensorProduct.inductionOn with
  | tmul x y => simp [Algebra.ofId_apply, Algebra.smul_def, mul_comm]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- _lTf_L0yvrU-8899 [prop] Cartier's theorem over an algebraically closed field. -/
theorem isReduced_of_isAlgClosed [HopfAlgebra k A] [CharZero k] [IsAlgClosed k]
    [Algebra.FiniteType k A] : IsReduced A := by
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  refine ⟨fun y hy ↦ ?_⟩
  by_contra hne
  let J : Ideal A := (Submodule.span A {y}).annihilator
  have hJ : J ≠ ⊤ := by
    intro h
    have : (1 : A) ∈ J := h ▸ Submodule.mem_top
    rw [Submodule.mem_annihilator_span_singleton, one_smul] at this
    exact hne this
  obtain ⟨m, hm, hJm⟩ := Ideal.exists_le_maximal J hJ
  obtain ⟨g, hg⟩ : ∃ g : A →ₐ[k] k, RingHom.ker g.toRingHom = m := by
    let _ : Field (A ⧸ m) := Ideal.Quotient.field m
    have : Module.Finite k (A ⧸ m) := finite_of_finite_type_of_isJacobsonRing k (A ⧸ m)
    let e : k ≃ₐ[k] A ⧸ m := AlgEquiv.ofBijective (Algebra.ofId k (A ⧸ m))
      IsAlgClosed.algebraMap_bijective_of_isIntegral
    refine ⟨e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ k m), ?_⟩
    ext a
    simp only [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AlgHom.comp_apply]
    exact (EmbeddingLike.map_eq_zero_iff (f := e.symm)).trans Ideal.Quotient.eq_zero_iff_mem
  let g' : A →ₐ[k] k := g.comp (HopfAlgebra.antipodeAlgHom k A)
  have hgg : (toConv g'.toLinearMap * toConv g.toLinearMap : WithConv (A →ₗ[k] k)) = 1 := by
    have := LinearMap.algHom_comp_convMul_distrib g (toConv (HopfAlgebra.antipode k (A := A)))
      (toConv LinearMap.id)
    rw [LinearMap.antipode_mul_id, LinearMap.algHom_comp_convOne] at this
    exact (WithConv.ofConv_injective this).symm
  have hgg' : (toConv g.toLinearMap * toConv g'.toLinearMap : WithConv (A →ₗ[k] k)) = 1 := by
    have := LinearMap.algHom_comp_convMul_distrib g (toConv LinearMap.id)
      (toConv (HopfAlgebra.antipode k (A := A)))
    rw [LinearMap.id_mul_antipode, LinearMap.algHom_comp_convOne] at this
    exact (WithConv.ofConv_injective this).symm
  have hback : translate g' (translate g y) = y := by
    rw [translate_eq, translate_eq]
    exact (rightOp_conv (toConv g'.toLinearMap) (toConv g.toLinearMap) y).trans
      (by rw [hgg, rightOp_one])
  have hmap : (augIdeal k A).map (translate g').toRingHom ≤ m := by
    rw [Ideal.map_le_iff_le_comap]
    intro b hb
    rw [← hg, Ideal.mem_comap, RingHom.mem_ker]
    change g (translate g' b) = 0
    rw [translate_eq]
    have := conv_eq_rightOp (toConv g.toLinearMap) (toConv g'.toLinearMap) b
    rw [hgg'] at this
    exact this.symm.trans hb
  have hpow (n : ℕ) : y ∈ m ^ n := by
    have h1 := nilradical_le_pow (k := k) (IsNoetherian.noetherian _) n (hy.map (translate g))
    have h2 := Ideal.mem_map_of_mem (translate g').toRingHom h1
    rw [Ideal.map_pow] at h2
    have h3 := Ideal.pow_right_mono hmap n h2
    rwa [← hback]
  have h1 : y ∈ (⨅ i : ℕ, m ^ i • ⊤ : Submodule A A) := by
    simpa [Submodule.mem_iInf] using hpow
  obtain ⟨r, hr⟩ := (Ideal.mem_iInf_smul_pow_eq_bot_iff m y).1 h1
  have h2 : (1 - r : A) ∈ J := by
    rw [Submodule.mem_annihilator_span_singleton, sub_smul, one_smul, hr, sub_self]
  exact hm.ne_top ((Ideal.eq_top_iff_one m).2 (by simpa using add_mem (hJm h2) r.property))

/-- _lTf_L0yvrU-8899 [prop] Cartier's theorem: an affine group of finite type over a field of
characteristic `0` is reduced. -/
@[buffalo "3ULFIl_2Wis-19065"]
theorem isReduced_of_charZero (k : Type u) [Field k] [CharZero k] (A : Type u) [CommRing A]
    [HopfAlgebra k A] [Algebra.FiniteType k A] : IsReduced A := by
  let K := AlgebraicClosure k
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have : IsReduced (K ⊗[k] A) := isReduced_of_isAlgClosed (k := K)
  exact isReduced_of_injective (Algebra.TensorProduct.includeRight : A →ₐ[k] K ⊗[k] A)
    (Algebra.TensorProduct.includeRight_injective (algebraMap k K).injective)

/-- 3ULFIl_2Wis-19004 (5:16:44) [prop] In characteristic `0`, a radicial affine group is trivial (no
finiteness hypothesis): if the space of `Spec A` is a point then `ε : A → k` is bijective. -/
@[buffalo "3ULFIl_2Wis-19004", buffalo "_lTf_L0yvrU-8899"]
theorem counit_bijective_of_radicial [HopfAlgebra k A] [CharZero k]
    [Subsingleton (PrimeSpectrum A)] :
    Function.Bijective (Bialgebra.counitAlgHom k A) := by
  have hmax : (augIdeal k A).IsPrime := RingHom.ker_isPrime _
  refine ⟨(injective_iff_map_eq_zero _).2 fun a ha ↦ ?_,
    fun c ↦ ⟨algebraMap k A c, AlgHom.commutes _ c⟩⟩
  have hnil : IsNilpotent a := by
    rw [← mem_nilradical, nilradical_eq_sInf, Submodule.mem_sInf]
    intro P hP
    have h : augIdeal k A = P := congrArg PrimeSpectrum.asIdeal
      (Subsingleton.elim (⟨augIdeal k A, hmax⟩ : PrimeSpectrum A) ⟨P, hP⟩)
    exact h ▸ ha
  obtain ⟨B, hB⟩ := FinHopfSub.exists_mem (k := k) a
  have : Algebra.FiniteType k B.val := B.val.fg_iff_finiteType.1 B.property.1
  have := isReduced_of_charZero k B.val
  obtain ⟨n, hn⟩ := hnil
  have h0 : (⟨a, hB⟩ : B.val) = 0 := IsReduced.eq_zero _ ⟨n, Subtype.ext hn⟩
  exact congrArg Subtype.val h0

open CategoryTheory AlgebraicGeometry in
/-- A scheme whose space is a point is affine. -/
theorem isAffine_of_subsingleton (X : Scheme.{u}) [Subsingleton X] [Nonempty X] : IsAffine X := by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨U, hU, hx, -⟩ := exists_isAffineOpen_mem_and_subset (X := X) (U := ⊤) (x := x) trivial
  have : U = ⊤ := by ext y; simpa [Subsingleton.elim y x] using hx
  subst this
  have : IsAffine (⊤ : X.Opens).toScheme := hU
  exact .of_isIso X.topIso.inv

open CategoryTheory AlgebraicGeometry in
/-- The functions on an affine group scheme form a Hopf algebra, whose unit is the structure
morphism (Mathlib). -/
theorem exists_hopfAlgebra (R : CommRingCat.{u}) (G : Scheme.{u}) [G.Over (Spec R)]
    [GrpObj (G.asOver (Spec R))] [IsAffine G] : ∃ h : HopfAlgebra R Γ(G, ⊤),
      G.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom (@algebraMap R Γ(G, ⊤) _ _ h.toAlgebra)) =
        G ↘ Spec R :=
  ⟨inferInstance, comp_over G.isoSpec.hom (Spec R)⟩

open CategoryTheory AlgebraicGeometry in
/-- _lTf_L0yvrU-8899 (2:28:19) and 3ULFIl_2Wis-19004 (5:16:44) [prop] Over a field of
characteristic `0`, a radicial group scheme, i.e. one whose space is reduced to the neutral
element, is trivial. Such a scheme is affine, and no finiteness is needed. -/
@[buffalo "_lTf_L0yvrU-8899", buffalo "3ULFIl_2Wis-19004"]
theorem isIso_of_radicial (k : Type u) [Field k] [CharZero k] (G : Scheme.{u})
    [G.Over (Spec (.of k))] [GrpObj (G.asOver (Spec (.of k)))] [Subsingleton G] :
    IsIso (G ↘ Spec (.of k)) := by
  have : Nonempty G :=
    ⟨(MonObj.one (X := G.asOver (Spec (.of k)))).left (IsLocalRing.closedPoint k)⟩
  have := isAffine_of_subsingleton G
  have : Subsingleton (PrimeSpectrum Γ(G, ⊤)) := G.isoSpec.inv.homeomorph.injective.subsingleton
  let A := Γ(G, ⊤)
  obtain ⟨h, h2⟩ := exists_hopfAlgebra (.of k) G
  let _ : HopfAlgebra k A := h
  have hε : Function.Bijective (Bialgebra.counitAlgHom k A) := counit_bijective_of_radicial
  have hb : Function.Bijective (algebraMap k A) := by
    refine ⟨(algebraMap k A).injective, fun a ↦ ⟨Bialgebra.counitAlgHom k A a, hε.1 ?_⟩⟩
    exact AlgHom.commutes _ _
  have h1 : IsIso (CommRingCat.ofHom (algebraMap k A)) :=
    (ConcreteCategory.isIso_iff_bijective _).2 hb
  have h3 : IsIso (G.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap k A))) := inferInstance
  exact h2 ▸ h3

open CategoryTheory AlgebraicGeometry Limits in
/-- 3ULFIl_2Wis-19065 (5:17:45) [prop] In characteristic `0`, an affine group scheme of finite type
over a field is smooth. -/
@[buffalo "3ULFIl_2Wis-19065"]
theorem smooth_of_charZero (k : Type u) [Field k] [CharZero k] (G : Scheme.{u})
    [G.Over (Spec (.of k))] [GrpObj (G.asOver (Spec (.of k)))] [IsAffine G]
    [LocallyOfFiniteType (G ↘ Spec (.of k))] : Smooth (G ↘ Spec (.of k)) := by
  obtain ⟨h, h2⟩ := exists_hopfAlgebra (.of k) G
  let _ : HopfAlgebra k Γ(G, ⊤) := h
  have hft : Algebra.FiniteType k Γ(G, ⊤) := by
    have h3 : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap k Γ(G, ⊤)))) := by
      rw [(Iso.eq_inv_comp _).2 h2]
      infer_instance
    exact RingHom.finiteType_algebraMap.1
      ((HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).1 h3)
  have hred : GeometricallyReduced (Spec.map (CommRingCat.ofHom (algebraMap k Γ(G, ⊤)))) := by
    refine ⟨geometrically_iff_of_commRing_of_isClosedUnderIsomorphisms.2 fun K _ _ ↦ ?_⟩
    have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
    have : IsReduced (K ⊗[k] Γ(G, ⊤)) := isReduced_of_charZero K _
    have h4 : AlgebraicGeometry.IsReduced (Spec (.of (K ⊗[k] Γ(G, ⊤)))) := inferInstance
    exact isReduced_of_isOpenImmersion ((pullbackSymmetry _ _).hom ≫
      (pullbackSpecIso k K Γ(G, ⊤)).hom)
  have : GeometricallyReduced (G ↘ Spec (.of k)) := by
    rw [← h2]
    have : MorphismProperty.RespectsIso @GeometricallyReduced := .of_respects_arrow_iso _
      fun f g e h ↦
      (MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @GeometricallyReduced)
        (IsPullback.of_horiz_isIso ⟨e.inv.w⟩) h)
    exact (MorphismProperty.cancel_left_of_respectsIso (P := @GeometricallyReduced) _ _).2 hred
  let _ : GrpObj (Over.mk (G ↘ Spec (.of k))) :=
    inferInstanceAs (GrpObj (G.asOver (Spec (.of k))))
  exact smooth_of_grpObj (G ↘ Spec (.of k))

end Cartier

end Buffalo.Groupes.Part02
