/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.AlgebraicGeometry.GroupesPart03UnipCore
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.HopfAlgebra.Basic
public import Mathlib.RingTheory.Localization.Module
public import TauCeti.Algebra.AlgebraicGroup.Hopf.LeftTranslation
public import TauCeti.RingTheory.FiniteType.PointSeparation

/-!
# Buffalo, algebraic groups, Part 03: unipotent groups, the additive relations

Let `j : B → A` be an injective morphism of commutative Hopf algebras over an algebraically closed
field `k`, and let `c` be an element of `A` with `Δc - c ⊗ 1 - 1 ⊗ c` in `B ⊗ B`. This file proves
the following two points of the plan given in `GroupesPart03UnipCore.lean`.

* `mem_range_of_mul`: if `v c = w` with `v ≠ 0` and `w` in `B`, then `c` is in `B`. The ideal of
  the `v` in `B` with `v c ∈ B` is stable under the translations by the points of `Spec A`, which
  are dense in `Spec B`; so its set of zeros is empty.
* `exists_additive_relation`: in characteristic `p`, if `c` is algebraic over `B`, there is a
  relation `c ^ (p ^ m) + ∑_(i < m) γ_i c ^ (p ^ i) ∈ B` with `γ_i` in `k`.
* `mem_range_of_isAlgebraic`: in characteristic zero, if `c` is algebraic over `B`, it is in `B`.
-/

@[expose] public section

namespace Buffalo.Groupes.Part03.UnipCore

open TensorProduct Coalgebra Polynomial TauCeti

universe u

section Points

variable {k : Type u} [Field k]

/-- The evaluation of the second factor at a point. -/
noncomputable def evR {R : Type u} [CommRing R] [Algebra k R] (h : R →ₐ[k] k) :
    R ⊗[k] R →ₐ[k] R :=
  Algebra.TensorProduct.lift (AlgHom.id k R) ((Algebra.ofId k R).comp h)
    fun _ _ ↦ Commute.all _ _

/-- The evaluation of the first factor at a point. -/
noncomputable def evL {R : Type u} [CommRing R] [Algebra k R] (h : R →ₐ[k] k) :
    R ⊗[k] R →ₐ[k] R :=
  Algebra.TensorProduct.lift ((Algebra.ofId k R).comp h) (AlgHom.id k R)
    fun _ _ ↦ Commute.all _ _

section

variable {R : Type u} [CommRing R] [Algebra k R] (h : R →ₐ[k] k)

theorem evR_tmul (x y : R) : evR h (x ⊗ₜ y) = x * algebraMap k R (h y) := rfl

theorem evL_tmul (x y : R) : evL h (x ⊗ₜ y) = algebraMap k R (h x) * y := rfl

theorem apply_evR (z h : R →ₐ[k] k) (t : R ⊗[k] R) : z (evR h t) = h (evL z t) := by
  induction t with
  | tmul x y => rw [evR_tmul, evL_tmul, map_mul, map_mul, AlgHom.commutes, AlgHom.commutes]; rfl
  | add x y hx hy => simp only [map_add, hx, hy]

end

variable {A B : Type u} [CommRing A] [HopfAlgebra k A] [CommRing B] [HopfAlgebra k B]

/-- The morphism `B ⊗ B → A ⊗ A`. -/
noncomputable def sq (j : B →ₐc[k] A) : B ⊗[k] B →ₐ[k] A ⊗[k] A :=
  Algebra.TensorProduct.map (j : B →ₐ[k] A) (j : B →ₐ[k] A)

theorem sq_tmul (j : B →ₐc[k] A) (x y : B) : sq j (x ⊗ₜ y) = j x ⊗ₜ j y := rfl

theorem sq_comul (j : B →ₐc[k] A) (b : B) :
    sq j (Bialgebra.comulAlgHom k B b) = Bialgebra.comulAlgHom k A (j b) :=
  CoalgHomClass.map_comp_comul_apply j b

theorem evR_sq (j : B →ₐc[k] A) (h : A →ₐ[k] k) (t : B ⊗[k] B) :
    evR h (sq j t) = j (evR (h.comp (j : B →ₐ[k] A)) t) := by
  induction t with
  | tmul x y =>
    rw [sq_tmul, evR_tmul, evR_tmul, map_mul]
    congr 1
    exact (AlgHomClass.commutes j _).symm
  | add x y hx hy => simp only [map_add, hx, hy]

theorem evL_comul_injective (z : B →ₐ[k] k) :
    Function.Injective fun x ↦ evL z (Bialgebra.comulAlgHom k B x) := by
  have : (fun x ↦ evL z (Bialgebra.comulAlgHom k B x)) =
      HopfAlgebra.leftTranslationAlgEquiv (WithConv.toConv z) := by
    funext x
    rw [HopfAlgebra.leftTranslationAlgEquiv_apply]
    change evL z (comul x) = _
    induction comul (R := k) x with
    | tmul x y => simp [evL_tmul, Algebra.smul_def]
    | add x y hx hy => simp only [map_add, hx, hy]
  rw [this]
  exact AlgEquiv.injective _

variable [IsAlgClosed k] [IsDomain A] [Algebra.FiniteType k A] [Algebra.FiniteType k B]
  (j : B →ₐc[k] A) (hj : Function.Injective j)

include hj in
/-- The elements of `A` which are quotients of elements of `B`, and additive modulo `B ⊗ B`, are
in `B`. -/
theorem mem_range_of_mul {c : A} {φ : B ⊗[k] B}
    (hφ : defect (Bialgebra.comulAlgHom k A) c = sq j φ) {v w : B} (hv : v ≠ 0)
    (h : j v * c = j w) : ∃ b, j b = c := by
  let D : Ideal B :=
    { carrier := {u | ∃ w, j u * c = j w}
      add_mem' := by
        rintro a b ⟨x, hx⟩ ⟨y, hy⟩
        exact ⟨x + y, by rw [map_add, add_mul, hx, hy, map_add]⟩
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := by
        rintro a b ⟨x, hx⟩
        exact ⟨a * x, by rw [smul_eq_mul, map_mul, mul_assoc, hx, map_mul]⟩ }
  by_cases h1 : (1 : B) ∈ D.radical
  · obtain ⟨b, hb⟩ : (1 : B) ∈ D := by
      obtain ⟨n, hn⟩ := h1
      rwa [one_pow] at hn
    exact ⟨b, by rw [← hb, map_one, one_mul]⟩
  obtain ⟨z, hz, -⟩ := exists_algHom_apply_ne_zero_of_notMem_radical (k := k) (K := k) D h1
  refine absurd ?_ hv
  apply evL_comul_injective z
  change evL z _ = evL z _
  rw [map_zero, map_zero]
  apply hj
  rw [map_zero]
  by_contra hne
  obtain ⟨h', hh⟩ := exists_algHom_apply_ne_zero_of_ne_zero (k := k) (K := k) hne
  refine hh ?_
  change (h'.comp (j : B →ₐ[k] A)) (evL z _) = 0
  rw [← apply_evR]
  refine hz ⟨evR (h'.comp (j : B →ₐ[k] A)) (Bialgebra.comulAlgHom k B w) -
    evR (h'.comp (j : B →ₐ[k] A)) (Bialgebra.comulAlgHom k B v) *
      (algebraMap k B (h' c) + evR (h'.comp (j : B →ₐ[k] A)) φ), ?_⟩
  have h2 := congrArg (fun x ↦ evR h' (Bialgebra.comulAlgHom k A x)) h
  have h3 : Bialgebra.comulAlgHom k A c = c ⊗ₜ 1 + 1 ⊗ₜ c + sq j φ := by
    rw [← hφ, defect_apply]; ring
  simp only [map_mul, h3, map_add, ← sq_comul, evR_sq, evR_tmul, map_one, mul_one, one_mul] at h2
  rw [map_sub, map_mul, map_add, ← h2,
    show j (algebraMap k B (h' c)) = algebraMap k A (h' c) from AlgHomClass.commutes j _]
  ring

end Points

section Independence

variable {k : Type u} [Field k] {A B : Type u} [CommRing A] [HopfAlgebra k A] [CommRing B]
  [HopfAlgebra k B] (j : B →ₐc[k] A) (hj : Function.Injective j)

/-- The morphism `B ⊗ A → A ⊗ A`. -/
noncomputable def sqR : B ⊗[k] A →ₐ[k] A ⊗[k] A :=
  Algebra.TensorProduct.map (j : B →ₐ[k] A) (AlgHom.id k A)

/-- The morphism `B ⊗ B → B ⊗ A`. -/
noncomputable def sqL : B ⊗[k] B →ₐ[k] B ⊗[k] A :=
  Algebra.TensorProduct.map (AlgHom.id k B) (j : B →ₐ[k] A)

theorem sqR_sqL (t : B ⊗[k] B) : sqR j (sqL j t) = sq j t := by
  induction t with
  | tmul x y => rfl
  | add x y hx hy => simp only [map_add, hx, hy]

include hj in
theorem sqL_injective : Function.Injective (sqL j) :=
  Module.Flat.lTensor_preserves_injective_linearMap (M := B) (j : B →ₐ[k] A).toLinearMap hj

include hj in
theorem sq_injective : Function.Injective (sq j) := by
  have h : Function.Injective (sqR j) :=
    Module.Flat.rTensor_preserves_injective_linearMap (M := A) (j : B →ₐ[k] A).toLinearMap hj
  intro x y hxy
  rw [← sqR_sqL, ← sqR_sqL] at hxy
  exact sqL_injective j hj (h hxy)

/-- A family of `A` independent over `B` gives a family of `A ⊗ A` independent over `B ⊗ A`. -/
theorem eq_zero_of_sum_eq_zero {ι : Type*} [Fintype ι] (e : ι → A)
    (he : ∀ u : ι → B, ∑ i, j (u i) * e i = 0 → u = 0) (t : ι → B ⊗[k] A)
    (h : ∑ i, sqR j (t i) * (e i ⊗ₜ 1) = 0) (i : ι) : t i = 0 := by
  classical
  let E : (ι → B) →ₗ[k] A :=
    { toFun := fun u ↦ ∑ i, j (u i) * e i
      map_add' := fun u v ↦ by
        simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun a u ↦ by
        simp only [Pi.smul_apply, map_smul, smul_mul_assoc, Finset.smul_sum, RingHom.id_apply] }
  have hE : Function.Injective (E.rTensor A) :=
    Module.Flat.rTensor_preserves_injective_linearMap E
      ((injective_iff_map_eq_zero E).2 fun u hu ↦ he u hu)
  have h1 (l : ι) (s : B ⊗[k] A) :
      E.rTensor A ((LinearMap.single k (fun _ : ι ↦ B) l).rTensor A s) =
        sqR j s * (e l ⊗ₜ 1) := by
    induction s with
    | tmul x y =>
      rw [LinearMap.rTensor_tmul, LinearMap.rTensor_tmul]
      change (∑ i, j ((Pi.single l x : ι → B) i) * e i) ⊗ₜ y = (j x ⊗ₜ y) * (e l ⊗ₜ 1)
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, Finset.sum_eq_single l]
      · rw [Pi.single_eq_same]
      · intro b _ hb
        rw [Pi.single_eq_of_ne hb, map_zero, zero_mul]
      · exact fun h ↦ absurd (Finset.mem_univ l) h
    | add x y hx hy => simp only [map_add, hx, hy, add_mul]
  have h2 : ∑ l, (LinearMap.single k (fun _ : ι ↦ B) l).rTensor A (t l) = 0 := by
    apply hE
    rw [map_sum, map_zero, ← h]
    exact Finset.sum_congr rfl fun l _ ↦ h1 l _
  have h3 := congrArg ((LinearMap.proj (R := k) (φ := fun _ : ι ↦ B) i).rTensor A) h2
  rw [map_sum, map_zero, Finset.sum_eq_single i] at h3
  · rwa [← LinearMap.comp_apply, ← LinearMap.rTensor_comp, LinearMap.proj_comp_single_same,
      LinearMap.rTensor_id, LinearMap.id_apply] at h3
  · intro b _ hb
    rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp,
      LinearMap.proj_comp_single_ne _ _ _ _ hb.symm, LinearMap.rTensor_zero, LinearMap.zero_apply]
  · exact fun h ↦ absurd (Finset.mem_univ i) h

/-- Elimination of a term between two relations. -/
theorem sum_elimination {R : Type*} [CommRing R] (s : Finset ℕ) (X Y C D : ℕ → R) (x y W W' : R)
    (h1 : ∑ i ∈ s, X i * (C i + D i) = W) (h2 : ∑ i ∈ s, Y i * C i = W') :
    y * (∑ i ∈ s, X i * D i - W) + x * W' + ∑ i ∈ s, (y * X i - x * Y i) * C i = 0 := by
  rw [← h1, ← h2]
  simp only [mul_add, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_assoc,
    ← Finset.mul_sum]
  ring

include hj in
/-- The powers of an algebraic element are dependent. -/
theorem exists_relation [IsDomain A] {c : A} {P : B[X]} (hP : P ≠ 0)
    (hc : P.eval₂ (j : B →+* A) c = 0) (e : ℕ → ℕ) :
    ∃ (m : ℕ) (v : ℕ → B), v m ≠ 0 ∧ ∑ i ∈ Finset.range (m + 1), j (v i) * c ^ e i = 0 := by
  classical
  algebraize [(j : B →+* A)]
  have : IsDomain B := hj.isDomain (j : B →+* A)
  have hinj : Function.Injective (algebraMap B A) := hj
  have : FaithfulSMul B A := (faithfulSMul_iff_algebraMap_injective B A).2 hinj
  let K := FractionRing B
  let F := FractionRing A
  let _ : Algebra K F := FractionRing.liftAlgebra B F
  have hint : IsAlgebraic K (algebraMap A F c) := by
    have h1 : IsAlgebraic B c := ⟨P, hP, hc⟩
    exact (h1.algebraMap (A := F)).extendScalars (IsFractionRing.injective B K)
  have hfin : FiniteDimensional K (IntermediateField.adjoin K {algebraMap A F c}) :=
    IntermediateField.adjoin.finiteDimensional hint.isIntegral
  have hdep : ¬ LinearIndependent B fun i : ℕ ↦ algebraMap A F c ^ e i := by
    rw [LinearIndependent.iff_fractionRing (R := B) (K := K)]
    intro h
    let g : ℕ → IntermediateField.adjoin K {algebraMap A F c} := fun i ↦
      ⟨algebraMap A F c, IntermediateField.mem_adjoin_simple_self K _⟩ ^ e i
    have h2 : LinearIndependent K g :=
      LinearIndependent.of_comp (IntermediateField.val _).toLinearMap h
    exact not_finite_iff_infinite.2 inferInstance h2.finite
  rw [not_linearIndependent_iff] at hdep
  obtain ⟨s, g, hg, i, his, hi⟩ := hdep
  let T := s.filter fun i ↦ g i ≠ 0
  have hT : T.Nonempty := ⟨i, Finset.mem_filter.2 ⟨his, hi⟩⟩
  let v : ℕ → B := fun i ↦ if i ∈ T then g i else 0
  have hv1 {i : ℕ} (hi : i ∈ T) : v i = g i := ite_eq_left hi
  have hv0 {i : ℕ} (hi : i ∉ T) : v i = 0 := ite_eq_right hi
  refine ⟨T.max' hT, v, ?_, ?_⟩
  · rw [hv1 (T.max'_mem hT)]
    exact (Finset.mem_filter.1 (T.max'_mem hT)).2
  · apply IsFractionRing.injective A F
    have hsub : T ⊆ Finset.range (T.max' hT + 1) := fun i hi ↦
      Finset.mem_range.2 (Nat.lt_succ_of_le (T.le_max' i hi))
    rw [← Finset.sum_subset hsub fun i _ hi ↦ by rw [hv0 hi, map_zero, zero_mul],
      map_sum, map_zero, ← hg,
      ← Finset.sum_subset (Finset.filter_subset (fun i ↦ g i ≠ 0) s) fun i hi hi' ↦ by
        rw [not_not.1 fun h ↦ hi' (Finset.mem_filter.2 ⟨hi, h⟩), zero_smul]]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [hv1 hi, map_mul, map_pow, Algebra.smul_def, IsScalarTower.algebraMap_apply B A F]
    rfl

include hj in
/-- The elements `v'` with `(v ⊗ 1) Δv' = Δv (v' ⊗ 1)` are the multiples of `v`. -/
theorem eq_smul_of_comul [IsAlgClosed k] [Algebra.FiniteType k B] [IsReduced B] {v : B}
    (hv : v ≠ 0) : ∃ z : B →ₐ[k] k, ∀ v' : B, sqL j ((v ⊗ₜ 1) * Bialgebra.comulAlgHom k B v' -
      Bialgebra.comulAlgHom k B v * (v' ⊗ₜ 1)) = 0 → v' = ((z v)⁻¹ * z v') • v := by
  obtain ⟨z, hz⟩ := exists_algHom_apply_ne_zero_of_ne_zero (k := k) (K := k) hv
  refine ⟨z, fun v' h ↦ ?_⟩
  have h1 := sub_eq_zero.1 ((injective_iff_map_eq_zero (sqL j)).1 (sqL_injective j hj) _ h)
  have h2 := congrArg (evL z) h1
  rw [map_mul, map_mul, evL_tmul, evL_tmul, mul_one, mul_one, mul_comm (evL z _),
    ← Algebra.smul_def, ← Algebra.smul_def, ← map_smul, ← map_smul, ← map_smul,
    ← map_smul] at h2
  have h3 : z v • v' = z v' • v := evL_comul_injective z h2
  rw [mul_smul, ← h3, inv_smul_smul₀ hz]

include hj in
/-- **The additive relation**: in characteristic `p`, an element of `A` which is additive modulo
`B ⊗ B` and algebraic over `B` satisfies an additive relation with constant coefficients. -/
theorem exists_additive_relation [IsAlgClosed k] [IsDomain A] [Algebra.FiniteType k A]
    [Algebra.FiniteType k B] [IsDomain (B ⊗[k] B)] (p : ℕ) [Fact p.Prime] [CharP k p] {c : A}
    {φ : B ⊗[k] B} (hφ : defect (Bialgebra.comulAlgHom k A) c = sq j φ) {P : B[X]} (hP : P ≠ 0)
    (hc : P.eval₂ (j : B →+* A) c = 0) :
    ∃ (m : ℕ) (γ : ℕ → k) (b : B), c ^ p ^ m + ∑ i ∈ Finset.range m, γ i • c ^ p ^ i = j b := by
  classical
  have : IsDomain B := hj.isDomain (j : B →+* A)
  have hex : ∃ (m : ℕ) (v : ℕ → B) (w : B), v m ≠ 0 ∧
      ∑ i ∈ Finset.range (m + 1), j (v i) * c ^ p ^ i = j w := by
    obtain ⟨m, v, h1, h2⟩ := exists_relation j hj hP hc fun i ↦ p ^ i
    exact ⟨m, v, 0, h1, by rw [h2, map_zero]⟩
  obtain ⟨v, w, hv, hw⟩ := Nat.find_spec hex
  have hmin := fun m' (h : m' < Nat.find hex) ↦ Nat.find_min hex h
  generalize Nat.find hex = m at v w hv hw hmin
  -- the minimality gives the independence
  let e : Option (Fin m) → A := fun o ↦ o.elim 1 fun i ↦ c ^ p ^ (i : ℕ)
  have he : ∀ u : Option (Fin m) → B, ∑ i, j (u i) * e i = 0 → u = 0 := by
    intro u hu
    rw [Fintype.sum_option] at hu
    let v' : ℕ → B := fun i ↦ if h : i < m then u (some ⟨i, h⟩) else 0
    have hv' (i : Fin m) : v' i = u (some i) := dite_eq_left i.isLt
    have hsum : ∑ i ∈ Finset.range m, j (v' i) * c ^ p ^ i = j (- u none) := by
      rw [Finset.sum_range fun i ↦ j (v' i) * c ^ p ^ i, map_neg, eq_neg_iff_add_eq_zero, add_comm,
        ← hu]
      congr 1
      · exact (mul_one _).symm
      · exact Finset.sum_congr rfl fun i _ ↦ by rw [hv']; rfl
    have h0 : ∀ n ≤ m, (∀ i < n, v' i = 0) ∨ ∃ l < n, v' l ≠ 0 ∧ ∀ i < n, l < i → v' i = 0 := by
      intro n
      induction n with
      | zero => exact fun _ ↦ Or.inl fun i hi ↦ absurd hi (Nat.not_lt_zero i)
      | succ n ih =>
        intro hn
        by_cases hn0 : v' n = 0
        · rcases ih (by lia) with h | ⟨l, hl, hl0, h⟩
          · refine Or.inl fun i hi ↦ ?_
            rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h' | rfl
            exacts [h i h', hn0]
          · refine Or.inr ⟨l, by lia, hl0, fun i hi hli ↦ ?_⟩
            rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h' | rfl
            exacts [h i h' hli, hn0]
        · exact Or.inr ⟨n, by lia, hn0, fun i hi hni ↦ by lia⟩
    have hz : ∀ i < m, v' i = 0 := by
      refine (h0 m le_rfl).resolve_right ?_
      rintro ⟨l, hl, hl0, h⟩
      refine hmin l hl ⟨v', - u none, hl0, ?_⟩
      rw [← hsum]
      refine Finset.sum_subset (fun i hi ↦ ?_) fun i hi hi' ↦ ?_
      · exact Finset.mem_range.2 (by have := Finset.mem_range.1 hi; lia)
      · rw [h i (Finset.mem_range.1 hi) (by have := mt Finset.mem_range.2 hi'; lia), map_zero,
          zero_mul]
    funext o
    cases o with
    | none =>
      rw [Finset.sum_eq_zero fun i hi ↦ by
        rw [hz i (Finset.mem_range.1 hi), map_zero, zero_mul]] at hsum
      have := hj (hsum.symm.trans (map_zero j).symm)
      rwa [neg_eq_zero] at this
    | some i => rw [← hv', hz i i.isLt]; rfl
  have hΔ (i : ℕ) : Bialgebra.comulAlgHom k A (c ^ p ^ i) =
      (c ^ p ^ i) ⊗ₜ 1 + 1 ⊗ₜ (c ^ p ^ i) + sq j (φ ^ p ^ i) := by
    rw [map_pow (sq j), ← hφ, ← defect_pow, defect_apply]
    ring
  let Δ := Bialgebra.comulAlgHom k B
  have h1 : ∑ i ∈ Finset.range (m + 1), sqR j (sqL j (Δ (v i))) *
      ((c ^ p ^ i) ⊗ₜ 1 + sqR j (1 ⊗ₜ (c ^ p ^ i) + sqL j (φ ^ p ^ i))) =
        sqR j (sqL j (Δ w)) := by
    have := congrArg (Bialgebra.comulAlgHom k A) hw
    rw [map_sum, ← sq_comul] at this
    rw [sqR_sqL, ← this]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_mul, ← sq_comul, hΔ, map_add, sqR_sqL, sqR_sqL, add_assoc]
    congr 3
    change j 1 ⊗ₜ _ = _
    rw [map_one]
    rfl
  have h2 : ∑ i ∈ Finset.range (m + 1), sqR j (sqL j (v i ⊗ₜ 1)) * ((c ^ p ^ i) ⊗ₜ 1) =
      sqR j (sqL j (w ⊗ₜ 1)) := by
    rw [sqR_sqL, sq_tmul, ← hw, sum_tmul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sqR_sqL, sq_tmul, Algebra.TensorProduct.tmul_mul_tmul, map_one, mul_one]
  let t : Option (Fin m) → B ⊗[k] A := fun o ↦ o.elim
    (sqL j (v m ⊗ₜ 1) * (∑ i ∈ Finset.range (m + 1), sqL j (Δ (v i)) *
      (1 ⊗ₜ (c ^ p ^ i) + sqL j (φ ^ p ^ i)) - sqL j (Δ w)) + sqL j (Δ (v m)) * sqL j (w ⊗ₜ 1))
    fun i ↦ sqL j ((v m ⊗ₜ 1) * Δ (v i) - Δ (v m) * (v i ⊗ₜ 1))
  have h3 : ∑ i, sqR j (t i) * (e i ⊗ₜ 1) = 0 := by
    have h4 : ∑ i : Fin m, sqR j (t (some i)) * (e (some i) ⊗ₜ[k] (1 : A)) =
        ∑ i ∈ Finset.range (m + 1), (sqR j (sqL j (v m ⊗ₜ 1)) * sqR j (sqL j (Δ (v i))) -
          sqR j (sqL j (Δ (v m))) * sqR j (sqL j (v i ⊗ₜ 1))) * ((c ^ p ^ i) ⊗ₜ 1) := by
      rw [Finset.sum_range_succ, mul_comm (sqR j (sqL j (v m ⊗ₜ 1))), sub_self, zero_mul, add_zero,
        Finset.sum_range]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [t, e, Option.elim, map_sub, map_mul]
    rw [Fintype.sum_option, h4, ← sum_elimination (Finset.range (m + 1)) _ _ _ _ _ _ _ _ h1 h2]
    congr 1
    simp only [t, e, Option.elim, map_sub, map_mul, map_add (sqR j), map_sum (sqR j),
      ← Algebra.TensorProduct.one_def, mul_one]
  obtain ⟨z, hz⟩ := eq_smul_of_comul j hj hv
  have h5 (i : ℕ) (hi : i < m) : v i = ((z (v m))⁻¹ * z (v i)) • v m :=
    hz _ (eq_zero_of_sum_eq_zero j e he t h3 (some ⟨i, hi⟩))
  let γ : ℕ → k := fun i ↦ (z (v m))⁻¹ * z (v i)
  refine ⟨m, γ, ?_⟩
  obtain ⟨b, hb⟩ := mem_range_of_mul j hj (c := c ^ p ^ m + ∑ i ∈ Finset.range m, γ i • c ^ p ^ i)
    (φ := φ ^ p ^ m + ∑ i ∈ Finset.range m, γ i • φ ^ p ^ i) (v := v m) (w := w) (by
      rw [map_add, defect_sum, defect_pow, hφ, map_add, map_sum, map_pow]
      simp only [map_smul, map_pow]) hv (by
      rw [← hw, Finset.sum_range_succ, mul_add, add_comm, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [h5 i (Finset.mem_range.1 hi), map_smul, mul_smul_comm, smul_mul_assoc])
  exact ⟨b, hb.symm⟩

/-- The evaluation of the first factor of `B ⊗ A` at a point of `B`. -/
noncomputable def evB (z : B →ₐ[k] k) : B ⊗[k] A →ₐ[k] A :=
  Algebra.TensorProduct.lift ((Algebra.ofId k A).comp z) (AlgHom.id k A) fun _ _ ↦ Commute.all _ _

theorem evB_tmul (z : B →ₐ[k] k) (x : B) (y : A) :
    evB z (x ⊗ₜ y) = algebraMap k A (z x) * y := rfl

theorem evB_sqL (z : B →ₐ[k] k) (t : B ⊗[k] B) : evB z (sqL j t) = j (evL z t) := by
  induction t with
  | tmul x y =>
    change evB z (x ⊗ₜ j y) = _
    rw [evB_tmul, evL_tmul, map_mul]
    congr 1
    exact (AlgHomClass.commutes j _).symm
  | add x y hx hy => simp only [map_add, hx, hy]

include hj in
/-- **The characteristic zero case**: an element of `A` which is additive modulo `B ⊗ B` and
algebraic over `B` is in `B`. -/
theorem mem_range_of_isAlgebraic [IsAlgClosed k] [IsDomain A] [Algebra.FiniteType k A]
    [Algebra.FiniteType k B] [CharZero k] {c : A} {φ : B ⊗[k] B}
    (hφ : defect (Bialgebra.comulAlgHom k A) c = sq j φ) {P : B[X]} (hP : P ≠ 0)
    (hc : P.eval₂ (j : B →+* A) c = 0) : ∃ b, j b = c := by
  classical
  have : IsDomain B := hj.isDomain (j : B →+* A)
  have hex : ∃ (n : ℕ) (P : B[X]), P ≠ 0 ∧ P.eval₂ (j : B →+* A) c = 0 ∧ P.natDegree = n :=
    ⟨_, P, hP, hc, rfl⟩
  obtain ⟨P, hP, hc, hn⟩ := Nat.find_spec hex
  have hmin := fun m' (h : m' < Nat.find hex) ↦ Nat.find_min hex h
  generalize Nat.find hex = n at P hP hc hn hmin
  have hj0 : Function.Injective (j : B →+* A) := hj
  obtain _ | m := n
  · rw [eq_C_of_natDegree_eq_zero hn, eval₂_C] at hc
    refine absurd ?_ hP
    rw [eq_C_of_natDegree_eq_zero hn, hj0 (hc.trans (map_zero _).symm), C_0]
  have hv : P.coeff (m + 1) ≠ 0 := by
    rw [← hn]
    exact leadingCoeff_ne_zero.2 hP
  have he : ∀ u : Fin (m + 1) → B, ∑ i, j (u i) * c ^ (i : ℕ) = 0 → u = 0 := by
    intro u hu
    let Q : B[X] := ∑ i : Fin (m + 1), C (u i) * X ^ (i : ℕ)
    have hQ : Q = 0 := by
      by_contra hQ
      refine hmin Q.natDegree ?_ ⟨Q, hQ, ?_, rfl⟩
      · refine Nat.lt_succ_of_le (natDegree_sum_le_of_forall_le _ _ fun i _ ↦ ?_)
        exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt_succ i.isLt)
      · rw [eval₂_finsetSum, ← hu]
        exact Finset.sum_congr rfl fun i _ ↦ by simp
    funext i
    have := congrArg (fun q : B[X] ↦ q.coeff i) hQ
    simpa [Q, finsetSum_coeff, coeff_X_pow, Fin.val_inj] using this
  let Δ := Bialgebra.comulAlgHom k B
  have hw : ∑ i ∈ Finset.range (m + 2), j (P.coeff i) * c ^ i = 0 := by
    rw [← hc, eval₂_eq_sum_range, hn]
    rfl
  let ρ : B ⊗[k] A := 1 ⊗ₜ c + sqL j φ
  have hΔ : Bialgebra.comulAlgHom k A c = c ⊗ₜ 1 + sqR j ρ := by
    rw [map_add, sqR_sqL, ← hφ, defect_apply]
    change _ = _ + (j 1 ⊗ₜ c + _)
    rw [map_one]
    ring
  let D : ℕ → B ⊗[k] A := fun l ↦ ∑ i ∈ Finset.range (m + 2),
    sqL j (Δ (P.coeff i)) * (ρ ^ (i - l) * (i.choose l : B ⊗[k] A))
  have h1 : ∑ l ∈ Finset.range (m + 2), sqR j (D l) * ((c ^ l) ⊗ₜ 1 + 0) = 0 := by
    have := congrArg (Bialgebra.comulAlgHom k A) hw
    rw [map_sum, map_zero] at this
    refine Eq.trans ?_ this
    simp only [D, map_sum, Finset.sum_mul, add_zero]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' := Finset.mem_range.1 hi
    rw [map_mul, map_pow, ← sq_comul, hΔ, add_pow, Finset.mul_sum]
    symm
    refine Finset.sum_subset_zero_on_sdiff (Finset.range_mono (by lia)) (fun l hl ↦ ?_)
      fun l _ ↦ ?_
    · rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hl
      rw [Nat.choose_eq_zero_of_lt (by lia), Nat.cast_zero, mul_zero, mul_zero, map_zero, zero_mul]
    · rw [map_mul, map_mul, map_pow, map_natCast, sqR_sqL, Algebra.TensorProduct.tmul_pow, one_pow]
      ring
  have h2 : ∑ i ∈ Finset.range (m + 2), sqR j (sqL j (P.coeff i ⊗ₜ 1)) * ((c ^ i) ⊗ₜ 1) = 0 := by
    have := congrArg (fun x ↦ x ⊗ₜ[k] (1 : A)) hw
    simp only [sum_tmul, zero_tmul] at this
    rw [← this]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sqR_sqL, sq_tmul, Algebra.TensorProduct.tmul_mul_tmul, map_one, mul_one]
  have hD1 : D (m + 1) = sqL j (Δ (P.coeff (m + 1))) := by
    simp only [D]
    rw [Finset.sum_range_succ, Finset.sum_eq_zero fun i hi ↦ by
      rw [Nat.choose_eq_zero_of_lt (Finset.mem_range.1 hi), Nat.cast_zero, mul_zero, mul_zero]]
    simp
  have hD0 : D m = sqL j (Δ (P.coeff m)) +
      sqL j (Δ (P.coeff (m + 1))) * (ρ * ((m + 1 : ℕ) : B ⊗[k] A)) := by
    simp only [D]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_eq_zero fun i hi ↦ by
      rw [Nat.choose_eq_zero_of_lt (Finset.mem_range.1 hi), Nat.cast_zero, mul_zero, mul_zero]]
    simp
  let t : Fin (m + 1) → B ⊗[k] A := fun l ↦
    sqL j (P.coeff (m + 1) ⊗ₜ 1) * D l - D (m + 1) * sqL j (P.coeff l ⊗ₜ 1)
  have h3 : ∑ l, sqR j (t l) * ((c ^ (l : ℕ)) ⊗ₜ 1) = 0 := by
    have := sum_elimination (Finset.range (m + 2)) _ _ _ (fun _ ↦ 0) (sqR j (D (m + 1)))
      (sqR j (sqL j (P.coeff (m + 1) ⊗ₜ 1))) _ _ h1 h2
    simp only [mul_zero, Finset.sum_const_zero, sub_zero, zero_add] at this
    rw [Finset.sum_range_succ, mul_comm (sqR j (D (m + 1))), sub_self, zero_mul, add_zero,
      Finset.sum_range] at this
    rw [← this]
    exact Finset.sum_congr rfl fun i _ ↦ by simp only [t, map_sub, map_mul]
  have h4 := eq_zero_of_sum_eq_zero j (fun l : Fin (m + 1) ↦ c ^ (l : ℕ)) he t h3
    ⟨m, Nat.lt_succ_self m⟩
  obtain ⟨z, hz⟩ := exists_algHom_apply_ne_zero_of_ne_zero (k := k) (K := k) hv
  have h5 := congrArg (evB z) h4
  simp only [t, hD0, hD1, ρ, map_sub, map_mul, map_add, map_zero, evB_sqL, evB_tmul, evL_tmul,
    map_one, one_mul, mul_one, map_natCast] at h5
  have hA (a : k) : algebraMap k A a = j (algebraMap k B a) := (AlgHomClass.commutes j a).symm
  have hne : evL z (Δ (P.coeff (m + 1))) ≠ 0 := fun h ↦
    hv (evL_comul_injective z (h.trans (by simp)))
  have hne' : algebraMap k B (z (P.coeff (m + 1)) * ((m + 1 : ℕ) : k)) ≠ 0 := by
    rw [Ne, FaithfulSMul.algebraMap_eq_zero_iff]
    exact mul_ne_zero hz (Nat.cast_ne_zero.2 m.succ_ne_zero)
  refine mem_range_of_mul j hj hφ (v := algebraMap k B (z (P.coeff (m + 1)) * ((m + 1 : ℕ) : k)) *
      evL z (Δ (P.coeff (m + 1))))
    (w := evL z (Δ (P.coeff (m + 1))) * algebraMap k B (z (P.coeff m)) -
      algebraMap k B (z (P.coeff (m + 1))) * evL z (Δ (P.coeff m)) -
      algebraMap k B (z (P.coeff (m + 1)) * ((m + 1 : ℕ) : k)) *
        evL z (Δ (P.coeff (m + 1))) * evL z φ) (mul_ne_zero hne' hne) ?_
  simp only [map_sub, map_mul, map_natCast]
  linear_combination h5

end Independence

end Buffalo.Groupes.Part03.UnipCore
