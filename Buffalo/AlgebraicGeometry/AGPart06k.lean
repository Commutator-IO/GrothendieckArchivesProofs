/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.AlgebraicGeometry.AGPart04i
public import Buffalo.AlgebraicGeometry.AGPart06i
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
import Grothendieck.Attr

/-!
# Buffalo, algebraic geometry, part 06: the exceptional fibre of the blow-up of the plane

Let `B` be the blow-up of the origin of the affine plane over a field (`Buffalo.AG.Part06`). The
two coordinates define a morphism from `B` to the projective line, and its restriction to the fibre
of `B` over the origin is an isomorphism.

## References

* the Buffalo lectures on algebraic geometry (1973), 25 June 1973, video `Oqhr-Gt66es`, 2:00:16
  (`docs/buffalo-ag/index.tex`)
-/

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry MvPolynomial TauCeti.AlgebraicGeometry
  TauCeti.Localization reesAlgebra HomogeneousLocalization

universe u

namespace Buffalo.AG.Part06

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra

open Buffalo.AG.Part04 (gr X_mem_gr projSpace projSpaceStr constAway val_constAway irrelevant_le)

variable {k : Type u} [Field k]

/-! ### Homogeneous polynomials -/

/-- Scaling the values of the variables by `r` multiplies the value of a homogeneous polynomial of
degree `n` by `r ^ n`. -/
theorem aeval_mul_of_mem {B : Type*} [CommRing B] [Algebra k B] {p : planeRing k} {n : ℕ}
    (hp : p.IsHomogeneous n) (r : B) (v : Fin 2 → B) :
    aeval (fun i => r * v i) p = r ^ n * aeval v p := by
  simp only [aeval_def, eval₂_eq, Finset.mul_sum, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [hp.degree_eq_sum_deg_support hd, mul_left_comm]

variable (k) in
/-- The homomorphism of graded rings `k[X₀, X₁] → ⨁ 𝔪ⁿ tⁿ`, `X_i ↦ X_i t`. -/
def toRees : planeRing k →ₐ[k] reesAlgebra (originIdeal k) :=
  aeval fun i => monomialDegreeOne (X_mem_originIdeal k i)

theorem toRees_X (i : Fin 2) :
    toRees k (X i) = monomialDegreeOne (X_mem_originIdeal k i) :=
  aeval_X _ _

/-- `toRees` sends a homogeneous polynomial `p` of degree `n` to `p tⁿ`. -/
theorem coe_toRees {p : planeRing k} {n : ℕ} (hp : p.IsHomogeneous n) :
    (toRees k p : Polynomial (planeRing k)) = Polynomial.monomial n p := by
  have h1 : ((reesAlgebra (originIdeal k)).val.restrictScalars k).comp (toRees k) =
      aeval fun i => (Polynomial.X * Polynomial.C (X i) : Polynomial (planeRing k)) := by
    refine MvPolynomial.algHom_ext fun i => ?_
    change (toRees k (X i) : Polynomial (planeRing k)) = _
    rw [toRees_X, coe_monomialDegreeOne, aeval_X, Polynomial.X_mul_C,
      Polynomial.C_mul_X_eq_monomial]
  have h2 : (aeval fun i => (Polynomial.C (X i) : Polynomial (planeRing k))) =
      (IsScalarTower.toAlgHom k (planeRing k) (Polynomial (planeRing k))) := by
    refine MvPolynomial.algHom_ext fun i => ?_
    rw [aeval_X]
    rfl
  refine (DFunLike.congr_fun h1 p).trans ?_
  rw [aeval_mul_of_mem hp, h2]
  change Polynomial.X ^ n * Polynomial.C p = _
  rw [Polynomial.X_pow_mul_C, Polynomial.C_mul_X_pow_eq_monomial]

variable (k) in
/-- `toRees` as a homomorphism of graded rings. -/
def gradedToRees : gr k 1 →+*ᵍ grade (originIdeal k) where
  toRingHom := (toRees k).toRingHom
  map_mem {n p} hp := by
    refine mem_grade_iff_monomial_coeff.2 ?_
    change Polynomial.monomial n ((toRees k p : Polynomial (planeRing k)).coeff n) =
      (toRees k p : Polynomial (planeRing k))
    rw [coe_toRees hp, Polynomial.coeff_monomial_same]

theorem gradedToRees_X (i : Fin 2) :
    gradedToRees k (X i) = monomialDegreeOne (X_mem_originIdeal k i) :=
  toRees_X i

private theorem X_mem_irrelevant (i : Fin 2) :
    (X i : planeRing k) ∈ (HomogeneousIdeal.irrelevant (gr k 1)).toIdeal :=
  (HomogeneousIdeal.mem_irrelevant_iff (gr k 1) _).2
    ((GradedRing.proj_apply (gr k 1) 0 _).trans
      (DirectSum.decompose_of_mem_ne (gr k 1) (X_mem_gr i) one_ne_zero))

private theorem monomialDegreeOne_mem_map (i : Fin 2) :
    monomialDegreeOne (X_mem_originIdeal k i) ∈
      (HomogeneousIdeal.irrelevant (gr k 1)).toIdeal.map (gradedToRees k).toRingHom := by
  have h := Ideal.mem_map_of_mem (gradedToRees k).toRingHom (X_mem_irrelevant (k := k) i)
  rwa [GradedRingHom.coe_toRingHom, gradedToRees_X] at h

theorem irrelevant_le_map_gradedToRees : HomogeneousIdeal.irrelevant (grade (originIdeal k)) ≤
    (HomogeneousIdeal.irrelevant (gr k 1)).map (gradedToRees k) := by
  refine toIdeal_le_toIdeal_iff.1 ?_
  rw [irrelevant_eq_span_monomialDegreeOne (I := originIdeal k)
    (s := fun i : Fin 2 => (X i : planeRing k)) rfl]
  refine Ideal.span_le.2 ?_
  rintro _ ⟨i, rfl⟩
  exact monomialDegreeOne_mem_map i

variable (k) in
/-- The morphism from the blow-up to the projective line, `(x, y) ↦ (x : y)` outside the
exceptional fibre. -/
def blowupToLine : planeBlowup k ⟶ projSpace k 1 :=
  Proj.map (gradedToRees k) irrelevant_le_map_gradedToRees

/-! ### The morphism to the line in the charts -/

section General

variable {A C σ τ : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  [CommRing C] [SetLike τ C] [AddSubgroupClass τ C] {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜]
  [GradedRing ℬ] (f : 𝒜 →+*ᵍ ℬ) {s : A} {a : C}

/-- The homomorphism `𝒜_(s) → ℬ_(a)`, for `a = f s`. -/
def awayMapOfEq (h : f s = a) : Away 𝒜 s →+* Away ℬ a :=
  HomogeneousLocalization.map f (by rintro _ ⟨n, rfl⟩; exact ⟨n, by simp [h]⟩)

theorem awayMapOfEq_mk (h : f s = a) {i : ℕ} (hs : s ∈ 𝒜 i) (ha : a ∈ ℬ i) (n : ℕ) (x : A)
    (hx : x ∈ 𝒜 (n • i)) :
    awayMapOfEq f h (Away.mk 𝒜 hs n x hx) = Away.mk ℬ ha n (f x) (Graded.map_mem f hx) := by
  subst h
  exact Away.map_mk f s hs n x hx

theorem awayι_comp_map_of_eq (hf : HomogeneousIdeal.irrelevant ℬ ≤
    (HomogeneousIdeal.irrelevant 𝒜).map f) (h : f s = a) {i : ℕ} (hi : 0 < i) (hs : s ∈ 𝒜 i)
    (ha : a ∈ ℬ i) : Proj.awayι ℬ a ha hi ≫ Proj.map f hf =
      Spec.map (CommRingCat.ofHom (awayMapOfEq f h)) ≫ Proj.awayι 𝒜 s hs hi := by
  subst h
  exact Proj.awayι_comp_map f hf hi s hs

end General

variable (k) in
/-- The homomorphism `X_i ↦ 1`, `X_j ↦ X_j`. -/
def dehom (i : Fin 2) : planeRing k →ₐ[k] planeRing k :=
  aeval fun l => if l = i then 1 else X l

theorem mul_chartHom_dehom {i : Fin 2} {p : planeRing k} {n : ℕ} (hp : p.IsHomogeneous n) :
    algebraMap (planeRing k) (planeAway k i) (X i) ^ n * chartHom k i (dehom k i p) =
      algebraMap (planeRing k) (planeAway k i) p := by
  have h1 : (chartHom k i).comp (dehom k i) =
      aeval fun l => divBy (S := planeAway k i) (X l : planeRing k) (X i) := by
    refine MvPolynomial.algHom_ext fun l => ?_
    change chartHom k i (dehom k i (X l)) = _
    rw [dehom, aeval_X, aeval_X]
    split_ifs with h
    · rw [h, divBy_self, map_one]
    · exact chartHom_of_ne h
  have h2 : (aeval fun l => algebraMap (planeRing k) (planeAway k i) (X l)) =
      IsScalarTower.toAlgHom k (planeRing k) (planeAway k i) := by
    refine MvPolynomial.algHom_ext fun l => ?_
    rw [aeval_X]
    rfl
  refine (congrArg (_ * ·) (DFunLike.congr_fun h1 p)).trans ?_
  rw [← aeval_mul_of_mem hp]
  simp_rw [algebraMap_mul_divBy]
  exact DFunLike.congr_fun h2 p

variable (k) in
/-- The homomorphism of rings `k[X₀, X₁]_(X_i) → k[X₀, X₁]` that corresponds to `blowupToLine` in
the charts: `X_j / X_i ↦ X_j`. -/
def lineChart (i : Fin 2) : Away (gr k 1) (X i) →+* planeRing k :=
  (chartEquiv k i).symm.toRingHom.comp
    ((awayEquivAffineBlowup (planeAway k i) (X_mem_originIdeal k i)).toRingEquiv.toRingHom.comp
      (awayMapOfEq (gradedToRees k) (gradedToRees_X i)))

theorem lineChart_mk (i : Fin 2) (n : ℕ) (p : planeRing k) (hp : p ∈ gr k 1 (n • 1)) :
    lineChart k i (Away.mk (gr k 1) (X_mem_gr i) n p hp) = dehom k i p := by
  have hp' : p.IsHomogeneous n := by simpa using hp
  apply chartHom_injective i
  let w := awayEquivAffineBlowup (planeAway k i) (X_mem_originIdeal k i)
    (awayMapOfEq (gradedToRees k) (gradedToRees_X i)
      (Away.mk (gr k 1) (X_mem_gr i) n p hp))
  have h1 : chartHom k i ((chartEquiv k i).symm w) = (w : planeAway k i) :=
    congrArg Subtype.val ((chartEquiv k i).apply_symm_apply w)
  refine h1.trans ?_
  have hu : IsUnit (algebraMap (planeRing k) (planeAway k i) (X i) ^ n) :=
    (IsLocalization.Away.algebraMap_isUnit (S := planeAway k i) (X i : planeRing k)).pow n
  refine hu.mul_left_cancel ?_
  rw [mul_chartHom_dehom hp']
  change _ * ((awayEquivAffineBlowup (planeAway k i) (X_mem_originIdeal k i)
    (awayMapOfEq (gradedToRees k) (gradedToRees_X i)
      (Away.mk (gr k 1) (X_mem_gr i) n p hp)) : _) : planeAway k i) = _
  rw [awayMapOfEq_mk (gradedToRees k) (gradedToRees_X i) (X_mem_gr i)
    (monomialDegreeOne_mem_grade (X_mem_originIdeal k i)),
    algebraMap_pow_mul_awayEquivAffineBlowup_mk]
  refine congrArg (algebraMap (planeRing k) (planeAway k i)) ?_
  change (toRees k p : Polynomial (planeRing k)).coeff n = p
  rw [coe_toRees hp', Polynomial.coeff_monomial_same]

theorem planeBlowupChart_blowupToLine (i : Fin 2) :
    planeBlowupChart k i ≫ blowupToLine k =
      Spec.map (CommRingCat.ofHom (lineChart k i)) ≫
        Proj.awayι (gr k 1) (X i) (X_mem_gr i) one_pos := by
  rw [planeBlowupChart, affineBlowupι_def, blowupToLine, Category.assoc, Category.assoc,
    awayι_comp_map_of_eq (gradedToRees k) irrelevant_le_map_gradedToRees (gradedToRees_X i)
      one_pos (X_mem_gr i), ← Spec.map_comp_assoc, ← Spec.map_comp_assoc]
  rfl

theorem blowupToLine_preimage (i : Fin 2) :
    blowupToLine k ⁻¹ᵁ (Proj.awayι (gr k 1) (X i) (X_mem_gr i) one_pos).opensRange =
      (planeBlowupChart k i).opensRange := by
  rw [Proj.opensRange_awayι]
  refine (Proj.map_preimage_basicOpen (gradedToRees k) irrelevant_le_map_gradedToRees _).trans ?_
  rw [gradedToRees_X]
  refine (opensRange_affineBlowupι (planeAway k i) (X_mem_originIdeal k i)).symm.trans ?_
  exact (Scheme.Hom.opensRange_comp_of_isIso _ _).symm

theorem isPullback_chart (i : Fin 2) :
    IsPullback (planeBlowupChart k i) (Spec.map (CommRingCat.ofHom (lineChart k i)))
      (blowupToLine k) (Proj.awayι (gr k 1) (X i) (X_mem_gr i) one_pos) :=
  (IsOpenImmersion.isPullback _ _ _ _ (planeBlowupChart_blowupToLine i)
    (blowupToLine_preimage i)).flip

/-! ### The fibre over the origin in the charts -/

/-- The fraction `X_l / X_i` on the projective line. -/
def lineFrac (i l : Fin 2) : Away (gr k 1) (X i) :=
  Away.mk (gr k 1) (X_mem_gr i) 1 (X l) (X_mem_gr l)

variable (k) in
/-- The homomorphism `X_i ↦ 0`, `X_j ↦ X_j / X_i`. -/
def fibreHom (i : Fin 2) : planeRing k →+* Away (gr k 1) (X i) :=
  eval₂Hom (constAway (X i)) fun l => if l = i then 0 else lineFrac i l

theorem fibreHom_C (i : Fin 2) (c : k) : fibreHom k i (C c) = constAway (X i) c :=
  eval₂Hom_C _ _ _

theorem fibreHom_X (i l : Fin 2) :
    fibreHom k i (X l) = if l = i then 0 else lineFrac i l :=
  eval₂Hom_X' _ _ _

theorem lineChart_constAway (i : Fin 2) (c : k) : lineChart k i (constAway (X i) c) = C c := by
  have h0 : (C c : planeRing k) ∈ gr k 1 (0 • 1) := by
    rw [zero_smul]
    exact isHomogeneous_C _ c
  have h1 : constAway (X i) c = Away.mk (gr k 1) (X_mem_gr i) 0 (C c) h0 := by
    apply HomogeneousLocalization.val_injective
    rw [val_constAway, Away.val_mk]
    refine (Localization.mk_one_eq_algebraMap _).symm.trans ?_
    exact congrArg (Localization.mk _) (Subtype.ext (pow_zero _).symm)
  rw [h1, lineChart_mk]
  exact (dehom k i).commutes c

theorem lineChart_lineFrac {i l : Fin 2} (h : l ≠ i) : lineChart k i (lineFrac i l) = X l := by
  rw [lineFrac, lineChart_mk, dehom, aeval_X, ite_eq_right h]

/-- `fibreHom (dehom p) = p / X_iⁿ`, for `p` homogeneous of degree `n`. -/
theorem fibreHom_lineChart (i : Fin 2) (x : Away (gr k 1) (X i)) :
    fibreHom k i (lineChart k i x) = x := by
  obtain ⟨n, p, hp, rfl⟩ := Away.mk_surjective (gr k 1) (X_mem_gr i) x
  have hp' : p.IsHomogeneous n := by simpa using hp
  rw [lineChart_mk]
  apply HomogeneousLocalization.val_injective
  let ν : Away (gr k 1) (X i) →+* planeAway k i :=
    algebraMap (Away (gr k 1) (X i)) (Localization.Away (X i : planeRing k))
  have h1 : (ν.comp (fibreHom k i)).comp (dehom k i).toRingHom =
      (aeval (R := k) fun l => divBy (S := planeAway k i) (X l : planeRing k) (X i)).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) fun l => ?_
    · change (fibreHom k i (dehom k i (C c))).val = aeval _ (C c)
      rw [show dehom k i (C c) = C c from (dehom k i).commutes c, fibreHom_C, val_constAway,
        aeval_C]
      rfl
    · change (fibreHom k i (dehom k i (X l))).val = aeval _ (X l)
      rw [dehom, aeval_X, aeval_X]
      split_ifs with h
      · rw [h, map_one, HomogeneousLocalization.val_one, divBy_self]
      · rw [fibreHom_X, ite_eq_right h, lineFrac, Away.val_mk, divBy_def, Localization.mk_eq_mk']
        exact congrArg (IsLocalization.mk' _ _) (Subtype.ext (pow_one _))
  refine (DFunLike.congr_fun h1 p).trans ?_
  have hu : IsUnit (algebraMap (planeRing k) (planeAway k i) (X i) ^ n) :=
    (IsLocalization.Away.algebraMap_isUnit (S := planeAway k i) (X i : planeRing k)).pow n
  refine hu.mul_left_cancel ?_
  change _ * aeval (R := k) _ p = _
  rw [← aeval_mul_of_mem hp']
  simp_rw [algebraMap_mul_divBy]
  have h2 : (aeval fun l => algebraMap (planeRing k) (planeAway k i) (X l)) =
      IsScalarTower.toAlgHom k (planeRing k) (planeAway k i) := by
    refine MvPolynomial.algHom_ext fun l => ?_
    rw [aeval_X]
    rfl
  refine (DFunLike.congr_fun h2 p).trans ?_
  rw [Away.val_mk, Localization.mk_eq_mk', ← map_pow]
  exact (IsLocalization.mk'_spec' (Localization.Away (X i : planeRing k)) p
    (⟨X i ^ n, n, rfl⟩ : Submonoid.powers (X i : planeRing k))).symm

variable (k) in
/-- The evaluation at the origin. -/
def originHom : planeRing k →+* k := (aeval (R := k) (0 : Fin 2 → k)).toRingHom

theorem originHom_X (l : Fin 2) : originHom k (X l) = 0 := aeval_X _ _

theorem originHom_C (c : k) : originHom k (C c) = c := aeval_C _ _

theorem planeHom_C (i : Fin 2) (c : k) : planeHom k i (C c) = C c := (planeHom k i).commutes c

theorem planeHom_X_self (i : Fin 2) : planeHom k i (X i) = X i := by
  rw [planeHom, aeval_X, ite_eq_left rfl]

theorem fibreHom_comp_planeHom (i : Fin 2) :
    (fibreHom k i).comp (planeHom k i).toRingHom = (constAway (X i)).comp (originHom k) := by
  refine MvPolynomial.ringHom_ext (fun c => ?_) fun l => ?_
  · change fibreHom k i (planeHom k i (C c)) = constAway (X i) (originHom k (C c))
    rw [planeHom_C, fibreHom_C, originHom_C]
  · change fibreHom k i (planeHom k i (X l)) = constAway (X i) (originHom k (X l))
    have h : fibreHom k i (X i) = 0 := by rw [fibreHom_X, ite_eq_left rfl]
    rw [originHom_X, map_zero, planeHom, aeval_X]
    split_ifs
    · exact h
    · rw [map_mul, h, zero_mul]

/-- The fibre over the origin of the chart `X_i ≠ 0` of the blow-up is the chart `X_i ≠ 0` of the
projective line. -/
theorem isPushout_fibre (i : Fin 2) :
    IsPushout (CommRingCat.ofHom (planeHom k i).toRingHom) (CommRingCat.ofHom (originHom k))
      (CommRingCat.ofHom (fibreHom k i))
      (CommRingCat.ofHom (constAway (X i) : k →+* Away (gr k 1) (X i))) := by
  have w : CommRingCat.ofHom (planeHom k i).toRingHom ≫ CommRingCat.ofHom (fibreHom k i) =
      CommRingCat.ofHom (originHom k) ≫
        CommRingCat.ofHom (constAway (X i) : k →+* Away (gr k 1) (X i)) := by
    rw [← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, fibreHom_comp_planeHom]
  have hw : ∀ (s : PushoutCocone (CommRingCat.ofHom (planeHom k i).toRingHom)
      (CommRingCat.ofHom (originHom k))) (p : planeRing k),
      s.inl.hom (planeHom k i p) = s.inr.hom (originHom k p) := fun s p =>
    ConcreteCategory.congr_hom s.condition p
  have hC : ∀ (s : PushoutCocone (CommRingCat.ofHom (planeHom k i).toRingHom)
      (CommRingCat.ofHom (originHom k))) (c : k), s.inl.hom (C c) = s.inr.hom c := fun s c => by
    rw [← planeHom_C i c, hw, originHom_C]
  refine ⟨⟨w⟩, ⟨PushoutCocone.IsColimit.mk w
    (fun s => CommRingCat.ofHom (s.inl.hom.comp (lineChart k i))) (fun s => ?_) (fun s => ?_)
    fun s m h1 _ => ?_⟩⟩
  · refine CommRingCat.hom_ext (MvPolynomial.ringHom_ext (fun c => ?_) fun l => ?_)
    · change s.inl.hom (lineChart k i (fibreHom k i (C c))) = s.inl.hom (C c)
      rw [fibreHom_C, lineChart_constAway]
    · change s.inl.hom (lineChart k i (fibreHom k i (X l))) = s.inl.hom (X l)
      rw [fibreHom_X]
      split_ifs with h
      · have h2 : s.inl.hom (X i) = 0 := by
          have h3 := hw s (X i)
          rwa [planeHom_X_self, originHom_X, map_zero] at h3
        rw [h, h2, map_zero, map_zero]
      · rw [lineChart_lineFrac h]
  · refine CommRingCat.hom_ext (RingHom.ext fun c => ?_)
    change s.inl.hom (lineChart k i (constAway (X i) c)) = s.inr.hom c
    rw [lineChart_constAway, hC]
  · refine CommRingCat.hom_ext (RingHom.ext fun x => ?_)
    change m.hom x = s.inl.hom (lineChart k i x)
    rw [← h1]
    exact congrArg m.hom (fibreHom_lineChart i x).symm

/-! ### The exceptional fibre -/

variable (k)

/-- The origin of the plane. -/
def planeOrigin : Spec (.of k) ⟶ Spec (.of (planeRing k)) :=
  Spec.map (CommRingCat.ofHom (originHom k))

/-- The exceptional fibre: the fibre of the blow-up over the origin. -/
abbrev exceptionalFibre : Scheme.{u} := pullback (planeBlowupHom k) (planeOrigin k)

/-- The morphism from the exceptional fibre to the projective line. -/
def fibreToLine : exceptionalFibre k ⟶ projSpace k 1 :=
  pullback.fst (planeBlowupHom k) (planeOrigin k) ≫ blowupToLine k

/-- The chart `X_i ≠ 0` of the projective line, as an open subscheme of the exceptional fibre. -/
def fibreChart (i : Fin 2) : Spec (.of (Away (gr k 1) (X i : planeRing k))) ⟶ exceptionalFibre k :=
  pullback.lift (Spec.map (CommRingCat.ofHom (fibreHom k i)) ≫ planeBlowupChart k i)
    (Spec.map (CommRingCat.ofHom (constAway (X i)))) (by
      rw [Category.assoc, planeBlowupChart_comp]
      exact (isPullback_SpecMap_of_isPushout _ _ _ _ (isPushout_fibre i)).w)

theorem isPullback_fibreChart (i : Fin 2) :
    IsPullback (fibreChart k i) (𝟙 _) (fibreToLine k)
      (Proj.awayι (gr k 1) (X i) (X_mem_gr i) one_pos) := by
  have h1 : IsPullback (fibreChart k i) (Spec.map (CommRingCat.ofHom (fibreHom k i)))
      (pullback.fst (planeBlowupHom k) (planeOrigin k)) (planeBlowupChart k i) := by
    refine IsPullback.of_right (h₁₂ := pullback.snd (planeBlowupHom k) (planeOrigin k))
      (h₂₂ := planeBlowupHom k) (v₁₃ := planeOrigin k) ?_ (pullback.lift_fst _ _ _)
      (IsPullback.of_hasPullback _ _).flip
    rw [planeBlowupChart_comp, fibreChart, pullback.lift_snd]
    exact (isPullback_SpecMap_of_isPushout _ _ _ _ (isPushout_fibre i)).flip
  have h2 := h1.paste_vert (isPullback_chart i)
  have h3 : Spec.map (CommRingCat.ofHom (fibreHom k i)) ≫
      Spec.map (CommRingCat.ofHom (lineChart k i)) = 𝟙 _ := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← Spec.map_id]
    exact congrArg (fun φ => Spec.map (CommRingCat.ofHom φ)) (RingHom.ext (fibreHom_lineChart i))
  rw [h3] at h2
  exact h2

/-- The charts of the projective line. -/
def lineCover : (projSpace k 1).AffineOpenCover :=
  Proj.affineOpenCoverOfIrrelevantLESpan (gr k 1) (fun i : Fin 2 => X i)
    (m := fun _ => 1) X_mem_gr (fun _ => one_pos) irrelevant_le

instance isIso_fibreToLine : IsIso (fibreToLine k) := by
  refine IsZariskiLocalAtTarget.of_openCover (P := MorphismProperty.isomorphisms Scheme)
    (lineCover k).openCover fun (i : Fin 2) => ?_
  have h := isPullback_fibreChart k i
  have h1 : h.isoPullback.hom ≫ pullback.snd (fibreToLine k)
      (Proj.awayι (gr k 1) (X i) (X_mem_gr i) one_pos) = 𝟙 _ := h.isoPullback_hom_snd
  have h2 : IsIso (pullback.snd (fibreToLine k)
      (Proj.awayι (gr k 1) (X i) (X_mem_gr i) one_pos)) := by
    rw [← Iso.eq_inv_comp, Category.comp_id] at h1
    rw [h1]
    infer_instance
  exact h2

theorem fibreToLine_comp :
    fibreToLine k ≫ projSpaceStr k 1 = pullback.snd (planeBlowupHom k) (planeOrigin k) := by
  rw [← IsIso.eq_inv_comp]
  refine (lineCover k).openCover.hom_ext _ _ fun (i : Fin 2) => ?_
  change Proj.awayι (gr k 1) (X i) (X_mem_gr i) one_pos ≫ _ =
    Proj.awayι (gr k 1) (X i) (X_mem_gr i) one_pos ≫ _
  have h1 : Proj.awayι (gr k 1) (X i) (X_mem_gr i) one_pos ≫ inv (fibreToLine k) =
      fibreChart k i := by
    rw [IsIso.comp_inv_eq, (isPullback_fibreChart k i).w, Category.id_comp]
  rw [reassoc_of% h1, fibreChart, pullback.lift_snd, projSpaceStr, Proj.awayι_toSpecZero_assoc,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  rfl

/-- Oqhr-Gt66es-7216 (2:00:16) [ex] The blow-up `π : B ⟶ 𝐀²` of the origin of the affine plane over
a field `k`: its exceptional fibre, that is the fibre `B ×_{𝐀²} Spec k` over the origin, is
isomorphic to the projective line over `k`. The isomorphism is the restriction of the morphism
`B ⟶ ℙ¹` given by the two coordinates. (With `ex_7216`: `π` is proper, and an isomorphism over the
complement of the origin.) -/
@[buffalo "Oqhr-Gt66es-7216"]
theorem ex_7216_exceptional :
    IsIso (pullback.fst (planeBlowupHom k) (planeOrigin k) ≫ blowupToLine k) ∧
      (pullback.fst (planeBlowupHom k) (planeOrigin k) ≫ blowupToLine k) ≫ projSpaceStr k 1 =
        pullback.snd (planeBlowupHom k) (planeOrigin k) :=
  ⟨isIso_fibreToLine k, fibreToLine_comp k⟩

end

end Buffalo.AG.Part06
