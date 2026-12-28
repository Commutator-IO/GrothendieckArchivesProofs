/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import TauCeti.AlgebraicGeometry.Blowup.AwayFromCenter
import Grothendieck.Attr

/-!
# Buffalo, algebraic geometry, part 06: the blow-up of a point of the plane

The blow-up `π : B ⟶ 𝐀²` of the origin of the affine plane over a field: `B` is covered by two
affine planes, on which `π` is `(x, t) ↦ (x, x t)` and `(t, y) ↦ (t y, y)`; `π` is proper, an
isomorphism outside the origin, and not an open immersion.

## References

* the Buffalo lectures on algebraic geometry (1973), 25 June 1973, video `Oqhr-Gt66es`, 2:00:16
  (`docs/buffalo-ag/index.tex`)
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry MvPolynomial TauCeti.AlgebraicGeometry TauCeti.Localization
  reesAlgebra

universe u

namespace Buffalo.AG.Part06

noncomputable section

variable (k : Type u) [Field k]

/-- The coordinate ring of the affine plane. -/
abbrev planeRing : Type u := MvPolynomial (Fin 2) k

/-- The ideal of the origin. -/
abbrev originIdeal : Ideal (planeRing k) := Ideal.span (Set.range X)

theorem X_mem_originIdeal (i : Fin 2) : (X i : planeRing k) ∈ originIdeal k :=
  Ideal.subset_span ⟨i, rfl⟩

/-- The ring `k[x, y]_{X_i}`. -/
abbrev planeAway (i : Fin 2) : Type u := Localization.Away (X i : planeRing k)

/-- The homomorphism `k[X₀, X₁] → k[x, y]_{X_i}` that sends `X_i` to `X_i` and the other variable
`X_j` to `X_j / X_i`. -/
def chartHom (i : Fin 2) : planeRing k →ₐ[k] planeAway k i :=
  aeval fun l => if l = i then algebraMap (planeRing k) _ (X i) else divBy (X l : planeRing k) (X i)

variable {k}

theorem chartHom_self (i : Fin 2) :
    chartHom k i (X i) = algebraMap (planeRing k) _ (X i) := by
  rw [chartHom, aeval_X, ite_eq_left rfl]

theorem chartHom_of_ne {i j : Fin 2} (h : j ≠ i) :
    chartHom k i (X j) = divBy (X j : planeRing k) (X i) := by
  rw [chartHom, aeval_X, ite_eq_right h]

/-- `X_i X_j ↦ X_j`. -/
theorem chartHom_mul {i j : Fin 2} (h : j ≠ i) :
    chartHom k i (X i * X j) = algebraMap (planeRing k) _ (X j) := by
  rw [map_mul, chartHom_self, chartHom_of_ne h, algebraMap_mul_divBy]

variable (k) in
/-- The blow-up in coordinates: `X_i ↦ X_i` and `X_j ↦ X_i X_j`. -/
def planeHom (i : Fin 2) : planeRing k →ₐ[k] planeRing k :=
  aeval fun l => if l = i then X i else X i * X l

/-- `chartHom` is `planeHom` followed by the localization, up to `planeHom`. -/
theorem chartHom_planeHom (i : Fin 2) (p : planeRing k) :
    chartHom k i (planeHom k i p) = algebraMap (planeRing k) _ p := by
  suffices h : (chartHom k i).comp (planeHom k i) = IsScalarTower.toAlgHom k (planeRing k) _ from
    DFunLike.congr_fun h p
  refine MvPolynomial.algHom_ext fun l => ?_
  change chartHom k i (planeHom k i (X l)) = algebraMap (planeRing k) _ (X l)
  rw [planeHom, aeval_X]
  split_ifs with h
  · rw [h, chartHom_self]
  · exact chartHom_mul h

theorem chartHom_injective (i : Fin 2) : Function.Injective (chartHom k i) := by
  let S := planeAway k i
  let ρ₀ : planeRing k →+* S := (algebraMap (planeRing k) S).comp (planeHom k i).toRingHom
  have hρX : ρ₀ (X i) = algebraMap (planeRing k) S (X i) := by
    change algebraMap (planeRing k) S (planeHom k i (X i)) = _
    rw [planeHom, aeval_X, ite_eq_left rfl]
  have hu : IsUnit (algebraMap (planeRing k) S (X i)) :=
    IsLocalization.Away.algebraMap_isUnit (S := S) (X i : planeRing k)
  let ρ : S →+* S := IsLocalization.Away.lift (X i : planeRing k) (g := ρ₀) (hρX ▸ hu)
  have hρ : ∀ p, ρ (algebraMap (planeRing k) S p) = ρ₀ p := fun p =>
    IsLocalization.Away.lift_eq (X i : planeRing k) _ p
  have key : ρ.comp (chartHom k i).toRingHom = algebraMap (planeRing k) S := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) fun l => ?_
    · change ρ (chartHom k i (algebraMap k (planeRing k) c)) = _
      rw [AlgHom.commutes, IsScalarTower.algebraMap_apply k (planeRing k) S, hρ]
      change algebraMap (planeRing k) S (planeHom k i (algebraMap k (planeRing k) c)) = _
      rw [AlgHom.commutes]
      rfl
    · change ρ (chartHom k i (X l)) = _
      by_cases h : l = i
      · rw [h, chartHom_self, hρ, hρX]
      · refine hu.mul_left_cancel ?_
        refine Eq.trans (congrArg (· * _) ((hρ (X i)).trans hρX).symm) ?_
        have e1 : algebraMap (planeRing k) S (X i) * chartHom k i (X l) =
            algebraMap (planeRing k) S (X l) := by
          rw [← chartHom_self, ← map_mul, chartHom_mul h]
        refine (map_mul ρ _ _).symm.trans ?_
        rw [e1, hρ, ← map_mul]
        change algebraMap (planeRing k) S (planeHom k i (X l)) = _
        rw [planeHom, aeval_X, ite_eq_right h]
  have hinj : Function.Injective (algebraMap (planeRing k) S) :=
    IsLocalization.injective _ (powers_le_nonZeroDivisors_of_noZeroDivisors (X_ne_zero i))
  intro p q hpq
  apply hinj
  rw [← key]
  exact congrArg ρ hpq

/-- The image of `chartHom` is the affine blow-up algebra `k[x, y][𝔪 / X_i]`. -/
theorem mem_affineBlowup_iff_range (i : Fin 2) (z : planeAway k i) :
    z ∈ (originIdeal k).affineBlowup (X i) (planeAway k i) ↔ ∃ p, chartHom k i p = z := by
  constructor
  · intro hz
    let B : Subalgebra (planeRing k) (planeAway k i) :=
      { (chartHom k i).range.toSubsemiring with
        algebraMap_mem' := fun p => ⟨_, chartHom_planeHom i p⟩ }
    suffices h : (originIdeal k).affineBlowup (X i) (planeAway k i) ≤ B from h hz
    rw [Ideal.affineBlowup_eq_adjoin_of_span_eq rfl]
    refine Algebra.adjoin_le ?_
    rintro _ ⟨_, ⟨l, rfl⟩, rfl⟩
    by_cases h : l = i
    · subst h
      refine ⟨1, (map_one _).trans ?_⟩
      have h1 := divBy_mul_cancel_left (S := planeAway k l) (1 : planeRing k) (X l)
      rw [mul_one, map_one] at h1
      exact h1.symm
    · exact ⟨X l, chartHom_of_ne h⟩
  · rintro ⟨p, rfl⟩
    induction p using MvPolynomial.induction_on with
    | C c =>
      have h1 : chartHom k i (C c) = algebraMap (planeRing k) _ (C c) :=
        ((chartHom k i).commutes c).trans (IsScalarTower.algebraMap_apply k (planeRing k) _ c)
      rw [h1]
      exact Subalgebra.algebraMap_mem _ _
    | add p q hp hq =>
      rw [map_add]
      exact add_mem hp hq
    | mul_X p l hp =>
      rw [map_mul]
      refine mul_mem hp ?_
      by_cases h : l = i
      · rw [h, chartHom_self]
        exact Subalgebra.algebraMap_mem _ _
      · rw [chartHom_of_ne h]
        exact Ideal.divBy_mem_affineBlowup (X_mem_originIdeal k l)

variable (k) in
/-- The ring of the chart `X_i ≠ 0` of the blow-up is a ring of polynomials in two variables. -/
def chartEquiv (i : Fin 2) :
    planeRing k ≃+* (originIdeal k).affineBlowup (X i) (planeAway k i) :=
  RingEquiv.ofBijective
    ((chartHom k i).toRingHom.codRestrict ((originIdeal k).affineBlowup (X i) (planeAway k i))
      fun p => (mem_affineBlowup_iff_range i _).2 ⟨p, rfl⟩)
    ⟨fun _ _ h => chartHom_injective i (congrArg Subtype.val h), fun z => by
      obtain ⟨p, hp⟩ := (mem_affineBlowup_iff_range i _).1 z.property
      exact ⟨p, Subtype.ext hp⟩⟩

theorem chartEquiv_symm_algebraMap (i : Fin 2) (p : planeRing k) :
    (chartEquiv k i).symm (algebraMap (planeRing k) _ p) = planeHom k i p := by
  rw [RingEquiv.symm_apply_eq]
  exact Subtype.ext (chartHom_planeHom i p).symm

variable (k)

/-- The blow-up of the origin of the affine plane. -/
abbrev planeBlowup : Scheme.{u} := Proj (grade (originIdeal k))

/-- The morphism from the blow-up to the plane. -/
def planeBlowupHom : planeBlowup k ⟶ Spec (.of (planeRing k)) :=
  Proj.toSpecZero (grade (originIdeal k)) ≫
    Spec.map (gradeZeroEquiv (originIdeal k)).toCommRingCatIso.hom

/-- The two charts `𝐀² ⟶ B` of the blow-up. -/
def planeBlowupChart (i : Fin 2) : Spec (.of (planeRing k)) ⟶ planeBlowup k :=
  Spec.map (chartEquiv k i).symm.toCommRingCatIso.hom ≫
    affineBlowupι (planeAway k i) (X_mem_originIdeal k i)

instance (i : Fin 2) : IsOpenImmersion (planeBlowupChart k i) :=
  IsOpenImmersion.comp _ _

theorem planeBlowupChart_comp (i : Fin 2) : planeBlowupChart k i ≫ planeBlowupHom k =
    Spec.map (CommRingCat.ofHom (planeHom k i).toRingHom) := by
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (Spec.map (chartEquiv k i).symm.toCommRingCatIso.hom ≫ ·)
    (affineBlowupι_toSpecZero (planeAway k i) (X_mem_originIdeal k i))).trans ?_
  rw [← Spec.map_comp]
  refine congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun p => ?_))
  exact chartEquiv_symm_algebraMap i p

theorem iSup_planeBlowupChart : ⨆ i, (planeBlowupChart k i).opensRange = ⊤ := by
  refine Eq.trans ?_ (iSup_opensRange_affineBlowupι (I := originIdeal k)
    (s := fun i : Fin 2 => (X i : planeRing k)) rfl)
  exact iSup_congr fun i => Scheme.Hom.opensRange_comp_of_isIso _ _

/-- The complement of the origin. -/
def puncturedPlane : (Spec (.of (planeRing k))).Opens :=
  ⟨(PrimeSpectrum.zeroLocus (originIdeal k : Set (planeRing k)))ᶜ,
    (PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl⟩

/-- The point of the chart of `X₀` on the exceptional fibre with coordinate `X₁ / X₀ = c`. -/
def exceptionalPoint (c : k) : Spec (.of k) ⟶ planeBlowup k :=
  Spec.map (CommRingCat.ofHom (aeval (R := k) ![0, c]).toRingHom) ≫ planeBlowupChart k 0

/-- The points `exceptionalPoint k c` all lie over the origin. -/
theorem exceptionalPoint_comp (c : k) : exceptionalPoint k c ≫ planeBlowupHom k =
    Spec.map (CommRingCat.ofHom (aeval (R := k) (0 : Fin 2 → k)).toRingHom) := by
  rw [exceptionalPoint, Category.assoc, planeBlowupChart_comp, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp]
  refine congrArg (fun φ => Spec.map (CommRingCat.ofHom φ)) ?_
  suffices h : (aeval (R := k) ![0, c]).comp (planeHom k 0) = aeval (R := k) (0 : Fin 2 → k) from
    congrArg AlgHom.toRingHom h
  refine MvPolynomial.algHom_ext fun l => ?_
  change aeval (R := k) ![0, c] (planeHom k 0 (X l)) = _
  rw [planeHom, aeval_X, aeval_X]
  split_ifs
  · rw [aeval_X]
    rfl
  · rw [map_mul, aeval_X]
    exact zero_mul _

theorem exceptionalPoint_injective : Function.Injective (exceptionalPoint k) := by
  intro c d h
  have h1 := Spec.map_injective ((cancel_mono (planeBlowupChart k 0)).1 h)
  have h2 := ConcreteCategory.congr_hom h1 (X 1 : planeRing k)
  have h3 : ∀ c : k, aeval (R := k) ![0, c] (X 1 : planeRing k) = c := fun c => aeval_X _ _
  exact (h3 c).symm.trans (h2.trans (h3 d))

/-- Oqhr-Gt66es-7216 (2:00:16) [ex] The blow-up `π : B ⟶ 𝐀²` of the origin of the affine plane over
a field `k` (`B = Proj ⨁ 𝔪ⁿ`). It is proper, and an isomorphism over the complement of the origin,
so it is birational. `B` is covered by two open subschemes isomorphic to `𝐀²`, on which `π` is
`(x, t) ↦ (x, x t)` and `(t, y) ↦ (t y, y)`: the exceptional fibre is the union of the two lines
`x = 0`, with coordinate `t`, and `y = 0`, with coordinate `1 / t`. All the points
`exceptionalPoint k c`, `c ∈ k`, are over the origin, and `π` is not an open immersion. (The
isomorphism of the exceptional fibre with `ℙ¹` is not stated.) -/
@[buffalo "Oqhr-Gt66es-7216"]
theorem ex_7216 :
    IsProper (planeBlowupHom k) ∧ IsIso (planeBlowupHom k ∣_ puncturedPlane k) ∧
      (∀ i, IsOpenImmersion (planeBlowupChart k i) ∧ planeBlowupChart k i ≫ planeBlowupHom k =
        Spec.map (CommRingCat.ofHom (planeHom k i).toRingHom)) ∧
      ⨆ i, (planeBlowupChart k i).opensRange = ⊤ ∧
      ¬ IsOpenImmersion (planeBlowupHom k) := by
  refine ⟨isProper_toSpecZero_reesAlgebra (Submodule.fg_span (Set.finite_range _)),
    isIso_morphismRestrict_toSpecZero_reesAlgebra_of_disjoint_zeroLocus disjoint_compl_left,
    fun i => ⟨inferInstance, planeBlowupChart_comp k i⟩, iSup_planeBlowupChart k, fun h => ?_⟩
  have h1 : exceptionalPoint k 0 = exceptionalPoint k 1 := by
    rw [← cancel_mono (planeBlowupHom k), exceptionalPoint_comp, exceptionalPoint_comp]
  exact zero_ne_one (exceptionalPoint_injective k h1)

end

end Buffalo.AG.Part06
