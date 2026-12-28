/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.AlgebraicGeometry.AGPart06b
import Grothendieck.Attr

/-!
# Buffalo, algebraic geometry, part 06: singular plane curves, endomorphisms, epimorphisms

The normalizations of the node and of the cusp, on the coordinate rings `k[x, y]/(y² - w(x))`, and
the non-normality of the local rings at the singular points; surjective endomorphisms of algebras
of finite type; epimorphisms of schemes are not stable under base change; the diagonal of a
morphism locally of finite type is locally of finite presentation; the presentation of
`k(x^{1/p}) ⊗_k k(x^{1/p})`.

## References

* the Buffalo lectures on algebraic geometry (1973), 25 June 1973, video `Oqhr-Gt66es`,
  2:01:20–4:44:08 (`docs/buffalo-ag/index.tex`)
-/

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Topology TensorProduct Polynomial

universe u

namespace Buffalo.AG.Part06

noncomputable section

/-! ### Plane curves `y² = w(x)` -/

section Curves

variable {k : Type u} [Field k]

/-- The coordinate ring `k[x, y]/(y² - w(x))`, as `k[x][y]/(y² - w)`. -/
abbrev CurveRing (w : k[X]) : Type u := AdjoinRoot (X ^ 2 - C w : k[X][X])

/-- The function `x` on the curve. -/
def curveX (w : k[X]) : CurveRing w := AdjoinRoot.of _ X

/-- The function `y` on the curve. -/
def curveY (w : k[X]) : CurveRing w := AdjoinRoot.root _

theorem curveY_sq (w : k[X]) : curveY w ^ 2 = AdjoinRoot.of _ w := by
  have h := AdjoinRoot.eval₂_root (X ^ 2 - C w : k[X][X])
  rw [eval₂_sub, eval₂_X_pow, eval₂_C, sub_eq_zero] at h
  exact h

variable {w u v : k[X]} (h : v ^ 2 = w.comp u)

/-- The parametrization `x = u(t)`, `y = v(t)` of the curve `y² = w(x)`. -/
def curveParam (h : v ^ 2 = w.comp u) : CurveRing w →+* k[X] :=
  AdjoinRoot.lift (compRingHom u) v (by
    rw [eval₂_sub, eval₂_X_pow, eval₂_C, coe_compRingHom_apply, h, sub_self])

@[simp]
theorem curveParam_of (a : k[X]) : curveParam h (AdjoinRoot.of _ a) = a.comp u := by
  simp [curveParam]

@[simp]
theorem curveParam_x : curveParam h (curveX w) = u := by
  simp [curveX]

@[simp]
theorem curveParam_y : curveParam h (curveY w) = v := by
  simp [curveParam, curveY]

/-- Every function on the curve is of the form `a(x) + b(x) y`. -/
theorem exists_eq_add_mul_y (z : CurveRing w) :
    ∃ a b : k[X], z = AdjoinRoot.of _ a + AdjoinRoot.of _ b * curveY w := by
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective z
  have hm : (X ^ 2 - C w : k[X][X]).Monic := monic_X_pow_sub_C w two_ne_zero
  have hd : (p %ₘ (X ^ 2 - C w)).natDegree ≤ 1 := by
    have h1 : (X ^ 2 - C w : k[X][X]).natDegree = 2 := natDegree_X_pow_sub_C _
    have := natDegree_modByMonic_lt p hm (by
      intro h2
      rw [h2, natDegree_one] at h1
      exact absurd h1 (by norm_num))
    omega
  obtain ⟨b, a, hba⟩ := exists_eq_X_add_C_of_natDegree_le_one hd
  refine ⟨a, b, ?_⟩
  have h1 : AdjoinRoot.mk (X ^ 2 - C w : k[X][X]) p =
      AdjoinRoot.mk _ (p %ₘ (X ^ 2 - C w)) := by
    conv_lhs => rw [← modByMonic_add_div p (X ^ 2 - C w : k[X][X])]
    rw [map_add, map_mul, AdjoinRoot.mk_self, zero_mul, add_zero]
  rw [h1, hba, map_add, map_mul, AdjoinRoot.mk_C, AdjoinRoot.mk_C, AdjoinRoot.mk_X, add_comm]
  rfl

theorem curveParam_add_mul (a b : k[X]) :
    curveParam h (AdjoinRoot.of _ a + AdjoinRoot.of _ b * curveY w) = a.comp u + b.comp u * v := by
  rw [map_add, map_mul, curveParam_of, curveParam_of, curveParam_y]

/-- If `u` is of degree `2` and `v` of degree `3`, the parametrization is dominant: the coordinate
ring is a subring of `k[t]`. -/
theorem curveParam_injective (hu : u.natDegree = 2) (hv : v.natDegree = 3) :
    Function.Injective (curveParam h) := by
  have hc : ∀ a : k[X], a.comp u = 0 → a = 0 := by
    intro a ha
    by_contra h0
    have h1 : (a.comp u).natDegree = a.natDegree * 2 := by rw [natDegree_comp, hu]
    rw [ha, natDegree_zero] at h1
    have h2 : a.natDegree = 0 := by omega
    rw [eq_C_of_natDegree_eq_zero h2, C_comp, C_eq_zero] at ha
    rw [eq_C_of_natDegree_eq_zero h2, ha, C_0] at h0
    exact h0 rfl
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨a, b, rfl⟩ := exists_eq_add_mul_y z
  rw [curveParam_add_mul] at hz
  have hb : b = 0 := by
    by_contra hb
    have hbu : b.comp u ≠ 0 := fun h1 => hb (hc b h1)
    have hv0 : v ≠ 0 := by
      rintro rfl
      simp at hv
    have h1 : (a.comp u).natDegree = (b.comp u * v).natDegree := by
      rw [eq_neg_of_add_eq_zero_left hz, natDegree_neg]
    rw [natDegree_mul hbu hv0, natDegree_comp, natDegree_comp, hu, hv] at h1
    omega
  subst hb
  rw [Polynomial.zero_comp, zero_mul, add_zero] at hz
  rw [hc a hz, map_zero, zero_mul, add_zero]

/-- If `t` is integral over the coordinate ring, the parametrization is a finite morphism. -/
theorem curveParam_finite (ht : (curveParam h).IsIntegralElem X) : (curveParam h).Finite := by
  have hC : ∀ a : k, curveParam h (AdjoinRoot.of _ (C a)) = C a := by simp
  refine RingHom.IsIntegral.to_finite ?_ ?_
  · intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => exact hp.add _ hq
    | monomial n a =>
      rw [← C_mul_X_pow_eq_monomial, ← hC a]
      refine RingHom.IsIntegralElem.mul _ (RingHom.isIntegralElem_map _) ?_
      induction n with
      | zero =>
        rw [pow_zero, ← map_one (curveParam h)]
        exact RingHom.isIntegralElem_map _
      | succ n ih =>
        have e : (X : k[X]) ^ (n + 1) = X ^ n * X := pow_succ _ _
        exact e.symm ▸ ih.mul _ ht
  · have h1 : ((curveParam h).comp ((AdjoinRoot.of _).comp C)).FiniteType := by
      have h2 : (curveParam h).comp ((AdjoinRoot.of _).comp C) = algebraMap k k[X] :=
        RingHom.ext hC
      rw [h2]
      exact RingHom.finiteType_algebraMap.2 inferInstance
    exact h1.of_comp_finiteType

/-- Let `t x = y` and let `p` be a prime ideal of the coordinate ring such that `t` is not a
fraction `a/s` with `s ∉ p`. If `x² ∣ y²`, the local ring at `p` is not integrally closed. -/
theorem not_isIntegrallyClosed_localization (hinj : Function.Injective (curveParam h))
    (hu : u ≠ 0) (htx : X * u = v) (p : Ideal (CurveRing w)) [p.IsPrime]
    (hdvd : curveX w ^ 2 ∣ curveY w ^ 2)
    (hp : ∀ s ∉ p, ∀ a, curveParam h s * X ≠ curveParam h a) :
    ¬ IsIntegrallyClosed (Localization.AtPrime p) := by
  intro hc
  have : IsDomain (CurveRing w) := hinj.isDomain _
  have : IsDomain (Localization.AtPrime p) := inferInstance
  have h1 : algebraMap _ (Localization.AtPrime p) (curveX w) ^ 2 ∣
      algebraMap _ (Localization.AtPrime p) (curveY w) ^ 2 := by
    rw [← map_pow, ← map_pow]
    exact map_dvd _ hdvd
  obtain ⟨c, hc⟩ := (IsIntegrallyClosed.pow_dvd_pow_iff two_ne_zero).1 h1
  obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq p.primeCompl c
  have h2 : curveY w * s = curveX w * a := by
    apply IsLocalization.injective (Localization.AtPrime p) p.primeCompl_le_nonZeroDivisors
    rw [map_mul, map_mul, hc, mul_assoc, IsLocalization.mk'_spec]
  have h3 := congrArg (curveParam h) h2
  rw [map_mul, map_mul, curveParam_x, curveParam_y] at h3
  refine hp s s.property a (mul_left_cancel₀ hu ?_)
  linear_combination h3 + curveParam h s * htx

/-- The equation of the nodal cubic `y² = x²(x + 1)`, `x = t² - 1`, `y = t(t² - 1)`. -/
theorem node_eq : (X * (X ^ 2 - 1) : k[X]) ^ 2 = (X ^ 2 * (X + 1) : k[X]).comp (X ^ 2 - 1) := by
  simp only [mul_comp, pow_comp, X_comp, add_comp, one_comp]
  ring

/-- The equation of the cuspidal cubic `y² = x³`, `x = t²`, `y = t³`. -/
theorem cusp_eq : (X ^ 3 : k[X]) ^ 2 = (X ^ 3 : k[X]).comp (X ^ 2) := by
  simp only [pow_comp, X_comp]
  ring

/-- Oqhr-Gt66es-7280 (2:01:20) [ex] The normalization of the nodal cubic `y² = x²(x + 1)`
(characteristic `≠ 2`): the homomorphism `R = k[x, y]/(y² - x²(x + 1)) → k[t]`, `x ↦ t² - 1`,
`y ↦ t(t² - 1)`, is injective, finite (hence with finite fibres) and birational (`t x = y`),
`k[t]` is integrally closed, and the local ring of `R` at the double point `x = y = 0` is not
integrally closed; so the morphism is not an isomorphism. -/
@[buffalo "Oqhr-Gt66es-7280"]
theorem ex_7280_normalization (h2 : (2 : k) ≠ 0) :
    Function.Injective (curveParam (node_eq (k := k))) ∧ (curveParam (node_eq (k := k))).Finite ∧
    X * curveParam (node_eq (k := k)) (curveX _) = curveParam node_eq (curveY _) ∧
    IsIntegrallyClosed k[X] ∧ ¬ Function.Surjective (curveParam (node_eq (k := k))) ∧
    ∀ (p : Ideal (CurveRing (X ^ 2 * (X + 1) : k[X]))) [p.IsPrime],
      curveX _ ∈ p → curveY _ ∈ p → ¬ IsIntegrallyClosed (Localization.AtPrime p) := by
  have hu : (X ^ 2 - 1 : k[X]).natDegree = 2 := by
    have h0 := natDegree_X_pow_sub_C (n := 2) (1 : k)
    rwa [C_1] at h0
  have hu0 : (X ^ 2 - 1 : k[X]) ≠ 0 := fun h0 => by
    rw [h0] at hu
    simp at hu
  have hinj := curveParam_injective (node_eq (k := k)) hu (by
    rw [natDegree_mul X_ne_zero hu0, natDegree_X, hu])
  have hev : ∀ r, (curveParam (node_eq (k := k)) r).eval 1 =
      (curveParam (node_eq (k := k)) r).eval (-1) := by
    intro r
    obtain ⟨a, b, rfl⟩ := exists_eq_add_mul_y r
    rw [curveParam_add_mul]
    simp [eval_comp]
  refine ⟨hinj, curveParam_finite _ ?_, by simp, inferInstance, fun hs => ?_, fun p _ hx hy => ?_⟩
  · refine ⟨X ^ 2 - C (curveX _ + 1), monic_X_pow_sub_C _ two_ne_zero, ?_⟩
    simp
  · obtain ⟨r, hr⟩ := hs X
    have := hev r
    rw [hr, eval_X, eval_X] at this
    exact h2 (by linear_combination this)
  · refine not_isIntegrallyClosed_localization _ hinj hu0 rfl p ?_ fun s hs a hsa => hs ?_
    · exact ⟨AdjoinRoot.of _ (X + 1), (curveY_sq _).trans
        ((map_mul _ _ _).trans (congrArg (· * _) (map_pow _ _ _)))⟩
    · -- `s` vanishes at the double point
      have h3 : (curveParam (node_eq (k := k)) s).eval 1 = 0 := by
        have e1 := congrArg (eval 1) hsa
        have e2 := congrArg (eval (-1)) hsa
        rw [eval_mul, eval_X, mul_one] at e1
        rw [eval_mul, eval_X, ← hev, ← hev] at e2
        have : (2 : k) * (curveParam (node_eq (k := k)) s).eval 1 = 0 := by
          linear_combination e1 - e2
        exact (mul_eq_zero.1 this).resolve_left h2
      obtain ⟨c, b, rfl⟩ := exists_eq_add_mul_y s
      rw [curveParam_add_mul] at h3
      simp only [eval_add, eval_comp, eval_sub, eval_pow, eval_X, one_pow, eval_one, sub_self,
        eval_mul, mul_zero, add_zero] at h3
      have h4 : (X : k[X]) ∣ c := X_dvd_iff.2 (by rwa [coeff_zero_eq_eval_zero])
      obtain ⟨c', rfl⟩ := h4
      refine p.add_mem ?_ (p.mul_mem_left _ hy)
      exact (congrArg (· ∈ p) (map_mul (AdjoinRoot.of _) X c')).mpr (p.mul_mem_right _ hx)

/-- Oqhr-Gt66es-7347 (2:02:27) [ex] The normalization of the cuspidal cubic `y² = x³`: the
homomorphism `R = k[x, y]/(y² - x³) → k[t]`, `x ↦ t²`, `y ↦ t³`, is injective, finite and
birational (`t x = y`), `k[t]` is integrally closed, and the local ring of `R` at the cusp
`x = y = 0` is not integrally closed; so the morphism is not an isomorphism (it is bijective on
points, `ex_7347`). -/
@[buffalo "Oqhr-Gt66es-7347"]
theorem ex_7347_normalization :
    Function.Injective (curveParam (cusp_eq (k := k))) ∧ (curveParam (cusp_eq (k := k))).Finite ∧
    X * curveParam (cusp_eq (k := k)) (curveX _) = curveParam cusp_eq (curveY _) ∧
    IsIntegrallyClosed k[X] ∧ ¬ Function.Surjective (curveParam (cusp_eq (k := k))) ∧
    ∀ (p : Ideal (CurveRing (X ^ 3 : k[X]))) [p.IsPrime],
      curveX _ ∈ p → curveY _ ∈ p → ¬ IsIntegrallyClosed (Localization.AtPrime p) := by
  have hinj := curveParam_injective (cusp_eq (k := k)) (natDegree_X_pow 2) (natDegree_X_pow 3)
  have hco : ∀ r, (curveParam (cusp_eq (k := k)) r).coeff 1 = 0 := by
    intro r
    obtain ⟨a, b, rfl⟩ := exists_eq_add_mul_y r
    rw [curveParam_add_mul, coeff_add, coeff_mul_X_pow', ite_eq_right (by norm_num), add_zero,
      ← expand_eq_comp_X_pow, coeff_expand two_pos, ite_eq_right (by norm_num)]
  refine ⟨hinj, curveParam_finite _ ?_, ?_, inferInstance, fun hs => ?_, fun p _ hx hy => ?_⟩
  · refine ⟨X ^ 2 - C (curveX _), monic_X_pow_sub_C _ two_ne_zero, ?_⟩
    simp
  · rw [curveParam_x, curveParam_y]
    ring
  · obtain ⟨r, hr⟩ := hs X
    have := hco r
    rw [hr, coeff_X_one] at this
    exact one_ne_zero this
  · refine not_isIntegrallyClosed_localization _ hinj (pow_ne_zero 2 X_ne_zero) (by ring) p ?_
      fun s hs a hsa => hs ?_
    · exact ⟨curveX _, (curveY_sq _).trans ((map_pow _ _ _).trans (pow_succ (curveX _) 2))⟩
    · have h3 : (curveParam (cusp_eq (k := k)) s).coeff 0 = 0 := by
        have := congrArg (fun q => q.coeff 1) hsa
        rwa [coeff_mul_X, hco a] at this
      obtain ⟨c, b, rfl⟩ := exists_eq_add_mul_y s
      rw [curveParam_add_mul] at h3
      simp only [coeff_zero_eq_eval_zero, eval_add, eval_comp, eval_pow, eval_X, eval_mul] at h3
      norm_num at h3
      have h4 : (X : k[X]) ∣ c := X_dvd_iff.2 (by rwa [coeff_zero_eq_eval_zero])
      obtain ⟨c', rfl⟩ := h4
      refine p.add_mem ?_ (p.mul_mem_left _ hy)
      rw [map_mul]
      exact p.mul_mem_right _ hx

end Curves

/-! ### Surjective endomorphisms -/

/-- Oqhr-Gt66es-9207 (2:33:27) [prop] A surjective endomorphism of an algebra of finite type (in
particular of finite presentation) over a commutative ring is an isomorphism. The algebra is the
union of finitely generated subrings on which the endomorphism is surjective, and these are
noetherian. -/
@[buffalo "Oqhr-Gt66es-9207"]
theorem prop_9207_finiteType {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [Algebra.FiniteType R A] (φ : A →ₐ[R] A) (hφ : Function.Surjective φ) :
    Function.Bijective φ := by
  classical
  refine ⟨(injective_iff_map_eq_zero φ).2 fun a ha => ?_, hφ⟩
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := R) (A := A)
  let S : Finset R → Subring A := fun t => Subring.closure (algebraMap R A '' t ∪ s)
  have hmono : ∀ {t t' : Finset R}, t ⊆ t' → S t ≤ S t' := fun h =>
    Subring.closure_mono (Set.union_subset_union_left _ (Set.image_mono (Finset.coe_subset.2 h)))
  have key : ∀ b : A, ∃ t : Finset R, b ∈ S t := by
    intro b
    have hb : b ∈ Algebra.adjoin R (s : Set A) := hs ▸ Algebra.mem_top
    induction hb using Algebra.adjoin_induction with
    | mem x hx => exact ⟨∅, Subring.subset_closure (Or.inr hx)⟩
    | algebraMap r => exact ⟨{r}, Subring.subset_closure (Or.inl ⟨r, by simp, rfl⟩)⟩
    | add x y _ _ hx hy =>
      obtain ⟨t, ht⟩ := hx
      obtain ⟨t', ht'⟩ := hy
      exact ⟨t ∪ t', (S _).add_mem (hmono Finset.subset_union_left ht)
        (hmono Finset.subset_union_right ht')⟩
    | mul x y _ _ hx hy =>
      obtain ⟨t, ht⟩ := hx
      obtain ⟨t', ht'⟩ := hy
      exact ⟨t ∪ t', (S _).mul_mem (hmono Finset.subset_union_left ht)
        (hmono Finset.subset_union_right ht')⟩
  choose t ht using key
  choose ψ hψ using hφ
  let T : Finset R := t a ∪ (s.biUnion fun x => t (φ x)) ∪ s.biUnion fun x => t (ψ x)
  have hT₁ : S (t a) ≤ S T := hmono fun r hr => by simp [T, hr]
  have hT₂ : ∀ x ∈ s, S (t (φ x)) ≤ S T := fun x hx => hmono fun r hr => by
    simp only [T, Finset.mem_union, Finset.mem_biUnion]
    exact Or.inl (Or.inr ⟨x, hx, hr⟩)
  have hT₃ : ∀ x ∈ s, S (t (ψ x)) ≤ S T := fun x hx => hmono fun r hr => by
    simp only [T, Finset.mem_union, Finset.mem_biUnion]
    exact Or.inr ⟨x, hx, hr⟩
  have hmap : ∀ x ∈ S T, φ x ∈ S T := by
    have h1 : S T ≤ (S T).comap φ.toRingHom := by
      refine Subring.closure_le.2 ?_
      rintro _ (⟨r, hr, rfl⟩ | hx)
      · change φ (algebraMap R A r) ∈ S T
        rw [φ.commutes]
        exact Subring.subset_closure (Or.inl ⟨r, hr, rfl⟩)
      · exact hT₂ _ hx (ht _)
    exact h1
  let φ₀ : S T →+* S T := φ.toRingHom.restrict _ _ hmap
  have hsurj : Function.Surjective φ₀ := by
    have h1 : S T ≤ (S T).map φ.toRingHom := by
      refine Subring.closure_le.2 ?_
      rintro _ (⟨r, hr, rfl⟩ | hx)
      · exact ⟨algebraMap R A r, Subring.subset_closure (Or.inl ⟨r, hr, rfl⟩), φ.commutes r⟩
      · exact ⟨ψ _, hT₃ _ hx (ht _), hψ _⟩
    rintro ⟨y, hy⟩
    obtain ⟨x, hx, hxy⟩ := h1 hy
    exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
  have hN : IsNoetherianRing (S T) :=
    is_noetherian_subring_closure _ ((T.finite_toSet.image _).union s.finite_toSet)
  have h1 := (prop_9207 φ₀ hsurj).1 (a₁ := ⟨a, hT₁ (ht a)⟩) (a₂ := 0)
    (Subtype.ext (ha.trans (map_zero φ).symm))
  exact congrArg Subtype.val h1

/-! ### Diagonals -/

/-- If `f ≫ g` is locally of finite presentation and `g` locally of finite type, `f` is locally of
finite presentation. -/
theorem locallyOfFinitePresentation_of_comp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    [LocallyOfFiniteType g] (h : LocallyOfFinitePresentation (f ≫ g)) :
    LocallyOfFinitePresentation f := by
  rw [HasRingHomProperty.iff_exists_appLE (P := @LocallyOfFinitePresentation)
    (RingHom.finitePresentation_stableUnderComposition.stableUnderCompositionWithLocalizationAway
      RingHom.finitePresentation_holdsForLocalizationAway).1]
  intro x
  obtain ⟨W, hW, hxW, -⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top (g (f x)))
  obtain ⟨U, hU, hxU, hUW⟩ := exists_isAffineOpen_mem_and_subset
    (show f x ∈ g ⁻¹ᵁ W from hxW)
  obtain ⟨V, hV, hxV, hVU⟩ := exists_isAffineOpen_mem_and_subset
    (show x ∈ f ⁻¹ᵁ U from hxU)
  refine ⟨⟨U, hU⟩, ⟨V, hV⟩, hxV, hVU, ?_⟩
  have h1 := HasRingHomProperty.appLE (P := @LocallyOfFinitePresentation) (f ≫ g) h ⟨W, hW⟩
    ⟨V, hV⟩ (hVU.trans (f.preimage_mono hUW))
  rw [← Scheme.Hom.appLE_comp_appLE f g W U V hUW hVU] at h1
  exact RingHom.FinitePresentation.of_comp_finiteType _ h1
    (HasRingHomProperty.appLE (P := @LocallyOfFiniteType) g inferInstance ⟨W, hW⟩ ⟨U, hU⟩ hUW)

/-- Oqhr-Gt66es-12611 (3:30:11) [prop] If `f : X ⟶ S` is locally of finite type, its diagonal
`X ⟶ X ×_S X` is locally of finite presentation. -/
@[buffalo "Oqhr-Gt66es-12611"]
theorem prop_12611_scheme {X S : Scheme.{u}} (f : X ⟶ S) [LocallyOfFiniteType f] :
    LocallyOfFinitePresentation (pullback.diagonal f) := by
  refine locallyOfFinitePresentation_of_comp _ (pullback.fst f f) ?_
  rw [pullback.diagonal_fst]
  infer_instance

/-! ### Epimorphisms -/

/-- A surjective morphism `f : X ⟶ Y` such that `𝒪_Y → f_* 𝒪_X` is injective is an epimorphism of
schemes. -/
theorem epi_of_surjective_of_app_injective {X Y : Scheme.{u}} (f : X ⟶ Y) [Surjective f]
    (hf : ∀ U : Y.Opens, Function.Injective (f.app U)) : Epi f := by
  refine ⟨fun {Z} g h e => ?_⟩
  have hb : g.base = h.base := by
    ext y
    obtain ⟨x, rfl⟩ := f.surjective y
    exact congrArg (fun k => k x) e
  refine Scheme.Hom.ext hb fun U => ?_
  have h1 : (g.app U ≫ Y.presheaf.map
      (eqToHom congr((Opens.map $hb.symm).obj U)).op) ≫ f.app (h ⁻¹ᵁ U) =
        h.app U ≫ f.app (h ⁻¹ᵁ U) := by
    rw [Category.assoc, f.naturality, ← Category.assoc, ← Scheme.Hom.comp_app,
      ← Scheme.Hom.comp_app, Scheme.Hom.congr_app e.symm U]
    rfl
  ext s
  exact hf _ (ConcreteCategory.congr_hom h1 s)

theorem app_injective_of_ker_eq_bot {X Y : Scheme.{u}} (f : X ⟶ Y) [QuasiCompact f]
    (hf : f.ker = ⊥) (U : Y.Opens) : Function.Injective (f.app U) := by
  refine (injective_iff_map_eq_zero (f.app U).hom).2 fun s hs => ?_
  refine TopCat.Presheaf.section_ext Y.sheaf U s 0 fun y hy => ?_
  obtain ⟨V, hV, hyV, hVU⟩ := exists_isAffineOpen_mem_and_subset hy
  have h1 : Y.presheaf.map (homOfLE hVU).op s = 0 := by
    have h2 : Y.presheaf.map (homOfLE hVU).op s ∈ f.ker.ideal ⟨V, hV⟩ := by
      rw [f.ker_apply]
      have h3 := ConcreteCategory.congr_hom (f.naturality (homOfLE hVU).op) s
      refine h3.trans ?_
      change X.presheaf.map _ (f.app U s) = 0
      rw [show f.app U s = 0 from hs, map_zero]
    rw [hf] at h2
    exact h2
  change Y.presheaf.germ U y hy s = Y.presheaf.germ U y hy 0
  refine (Y.presheaf.germ_res_apply (homOfLE hVU) y hyV s).symm.trans ?_
  refine (congrArg (Y.presheaf.germ V y hyV) h1).trans ?_
  exact (map_zero (Y.presheaf.germ V y hyV).hom).trans (map_zero (Y.presheaf.germ U y hy).hom).symm

/-- The ring `ℤ[1/2] × 𝔽₂`. -/
abbrev TwoPieces : Type := Localization.Away (2 : ℤ) × ZMod 2

/-- The morphism `Spec (ℤ[1/2] × 𝔽₂) ⟶ Spec ℤ`. -/
abbrev twoPieces : Spec (.of TwoPieces) ⟶ Spec (.of ℤ) :=
  Spec.map (CommRingCat.ofHom (Int.castRingHom TwoPieces))

instance : Surjective twoPieces := by
  refine ⟨fun p => ?_⟩
  change ∃ q : PrimeSpectrum TwoPieces, PrimeSpectrum.comap (Int.castRingHom TwoPieces) q = p
  by_cases h : (2 : ℤ) ∈ p.asIdeal
  · let q : PrimeSpectrum (ZMod 2) := ⊥
    refine ⟨PrimeSpectrum.comap (RingHom.snd _ _) q, ?_⟩
    apply PrimeSpectrum.ext
    have hm : (RingHom.ker (Int.castRingHom (ZMod 2))).IsMaximal :=
      RingHom.ker_isMaximal_of_surjective _ (ZMod.intCast_surjective)
    have h1 : RingHom.ker (Int.castRingHom (ZMod 2)) ≤ p.asIdeal := by
      rw [ZMod.ker_intCastRingHom, Ideal.span_singleton_le_iff_mem]
      exact h
    rw [← hm.eq_of_le p.isPrime.ne_top h1]
    ext n
    simp [q, RingHom.mem_ker]
  · have h1 : p ∈ Set.range (PrimeSpectrum.comap (algebraMap ℤ (Localization.Away (2 : ℤ)))) := by
      rw [PrimeSpectrum.localization_away_comap_range _ (2 : ℤ)]
      exact h
    obtain ⟨q, rfl⟩ := h1
    refine ⟨PrimeSpectrum.comap (RingHom.fst _ _) q, ?_⟩
    rw [← PrimeSpectrum.comap_comp_apply]
    congr 1
    exact Subsingleton.elim _ _

theorem ker_twoPieces : twoPieces.ker = ⊥ := by
  have hinj : Function.Injective (Int.castRingHom TwoPieces) := by
    refine (injective_iff_map_eq_zero _).2 fun n hn => ?_
    have h1 : algebraMap ℤ (Localization.Away (2 : ℤ)) n = 0 := by
      have := congrArg Prod.fst hn
      simpa using this
    refine IsLocalization.injective (Localization.Away (2 : ℤ))
      (powers_le_nonZeroDivisors_of_noZeroDivisors (two_ne_zero' ℤ)) ?_
    rw [h1, map_zero]
  have h1 : RingHom.ker twoPieces.appTop.hom = ⊥ := by
    rw [← RingHom.injective_iff_ker_eq_bot]
    have h2 := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (Int.castRingHom TwoPieces))
    intro a b hab
    apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of ℤ)).hom).1
    apply hinj
    apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of TwoPieces)).inv).1
    have h3 := fun c => ConcreteCategory.congr_hom h2 ((Scheme.ΓSpecIso (.of ℤ)).hom c)
    have h4 : ∀ c, (Scheme.ΓSpecIso (.of ℤ)).inv ((Scheme.ΓSpecIso (.of ℤ)).hom c) = c := fun c =>
      Iso.hom_inv_id_apply _ c
    refine (h3 a).trans (Eq.trans ?_ (h3 b).symm)
    change twoPieces.appTop _ = twoPieces.appTop _
    exact (congrArg twoPieces.appTop (h4 a)).trans (hab.trans
      (congrArg twoPieces.appTop (h4 b)).symm)
  rw [Scheme.ker_of_isAffine, h1]
  ext U : 2
  simp

/-- Oqhr-Gt66es-11246 (3:07:26) [prop] Epimorphisms of schemes are not stable under base change:
`Spec (ℤ[1/2] × 𝔽₂) ⟶ Spec ℤ` is an epimorphism of schemes, but not its base change to
`Spec ℤ/4`. (Stability under composition: `prop_11246`.) -/
@[buffalo "Oqhr-Gt66es-11246"]
theorem prop_11246_not_baseChange :
    Epi twoPieces ∧
      ¬ Epi (pullback.snd twoPieces (Spec.map (CommRingCat.ofHom (Int.castRingHom (ZMod 4))))) := by
  refine ⟨epi_of_surjective_of_app_injective _
    (app_injective_of_ker_eq_bot _ ker_twoPieces), fun hepi => ?_⟩
  set i := Spec.map (CommRingCat.ofHom (Int.castRingHom (ZMod 4)))
  let P := pullback twoPieces i
  let β : TwoPieces →+* Γ(P, ⊤) :=
    ((Scheme.ΓSpecIso (.of TwoPieces)).inv ≫ (pullback.fst twoPieces i).appTop).hom
  let γ : ZMod 4 →+* Γ(P, ⊤) :=
    ((Scheme.ΓSpecIso (.of (ZMod 4))).inv ≫ (pullback.snd twoPieces i).appTop).hom
  have h4 : (4 : Γ(P, ⊤)) = 0 := by
    have : γ 4 = 0 := by rw [show (4 : ZMod 4) = 0 from rfl, map_zero]
    exact (map_ofNat γ 4).symm.trans this
  have h2 : (2 : Γ(P, ⊤)) = 0 := by
    let e : TwoPieces := (IsLocalization.Away.invSelf (2 : ℤ), 0)
    have he : (2 : TwoPieces) = 4 * e := by
      refine Prod.ext ?_ ?_
      · have h1 := IsLocalization.Away.mul_invSelf (S := Localization.Away (2 : ℤ)) (2 : ℤ)
        rw [map_ofNat] at h1
        change (2 : Localization.Away (2 : ℤ)) = 4 * IsLocalization.Away.invSelf (2 : ℤ)
        linear_combination -2 * h1
      · decide
    have := congrArg β he
    rw [map_mul, map_ofNat, map_ofNat, h4, zero_mul] at this
    exact this
  let f₀ : ℤ[X] →+* ZMod 4 := eval₂RingHom (Int.castRingHom _) 0
  let f₂ : ℤ[X] →+* ZMod 4 := eval₂RingHom (Int.castRingHom _) 2
  have hne : f₀ ≠ f₂ := by
    intro h
    have := congrArg (fun φ => φ X) h
    simp only [f₀, f₂, coe_eval₂RingHom, eval₂_X] at this
    exact absurd this (by decide)
  apply hne
  have h5 : γ.comp f₀ = γ.comp f₂ := by
    refine Polynomial.ringHom_ext' (Subsingleton.elim _ _) ?_
    simp only [f₀, f₂, RingHom.comp_apply, coe_eval₂RingHom, eval₂_X, map_zero, map_ofNat, h2]
  have h6 : Spec.map (CommRingCat.ofHom f₀) = Spec.map (CommRingCat.ofHom f₂) := by
    rw [← cancel_epi (pullback.snd twoPieces i)]
    refine ext_of_isAffine ?_
    rw [← cancel_epi (Scheme.ΓSpecIso (.of ℤ[X])).inv, Scheme.Hom.comp_appTop,
      Scheme.Hom.comp_appTop, ← Scheme.ΓSpecIso_inv_naturality_assoc,
      ← Scheme.ΓSpecIso_inv_naturality_assoc]
    exact CommRingCat.hom_ext h5
  exact congrArg CommRingCat.Hom.hom (Spec.map_injective h6)

/-! ### Purely inseparable extensions -/

/-- Oqhr-Gt66es-17048 (4:44:08) [cex] Let `k` be a field of characteristic `p`, `x ∈ k` and
`k' = k[t]/(t^p - x)`, `α` the class of `t`, `α^p = x`. Then `k' ⊗_k k' ≃ k'[t]/(t - α)^p`,
`1 ⊗ α ↦ t`. (It is not reduced if `x` is not a `p`-th power.) -/
@[buffalo "Oqhr-Gt66es-17048"]
theorem cex_17048_presentation {k : Type u} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] (x : k) :
    ∃ e : AdjoinRoot (X ^ p - C x) ⊗[k] AdjoinRoot (X ^ p - C x) ≃ₐ[AdjoinRoot (X ^ p - C x)]
      AdjoinRoot ((X - C (AdjoinRoot.root (X ^ p - C x))) ^ p),
      e (1 ⊗ₜ AdjoinRoot.root _) = AdjoinRoot.root _ := by
  let B := AdjoinRoot (X ^ p - C x)
  let α : B := AdjoinRoot.root _
  let Q := AdjoinRoot ((X - C α) ^ p)
  have hnt : Nontrivial B := AdjoinRoot.nontrivial _ (by
    rw [degree_X_pow_sub_C (Fact.out : p.Prime).pos]
    exact_mod_cast (Fact.out : p.Prime).ne_zero)
  have : CharP B p := charP_of_injective_algebraMap (algebraMap k B).injective p
  have hα : α ^ p = algebraMap k B x := by
    have h1 := AdjoinRoot.eval₂_root (X ^ p - C x)
    rwa [eval₂_sub, eval₂_X_pow, eval₂_C, sub_eq_zero] at h1
  have hq : (X - C α) ^ p = X ^ p - C (algebraMap k B x) := by
    rw [sub_pow_char, ← C_pow, hα]
  have hroot : (AdjoinRoot.root ((X - C α) ^ p) : Q) ^ p = algebraMap k Q x := by
    have h1 := AdjoinRoot.eval₂_root ((X - C α) ^ p)
    have h2 := (congrArg (eval₂ (AdjoinRoot.of ((X - C α) ^ p))
      (AdjoinRoot.root ((X - C α) ^ p))) hq).symm.trans h1
    rw [eval₂_sub, eval₂_X_pow, eval₂_C, sub_eq_zero] at h2
    exact h2
  let f₂ : B →ₐ[k] Q := AdjoinRoot.liftAlgHom _ (Algebra.ofId k Q) (AdjoinRoot.root _) (by
    rw [eval₂_sub, eval₂_X_pow, eval₂_C, sub_eq_zero]
    exact hroot)
  have hf₂ : f₂ α = AdjoinRoot.root _ := AdjoinRoot.liftAlgHom_root _ _ _ _
  let f : B ⊗[k] B →ₐ[B] Q := Algebra.TensorProduct.lift (Algebra.ofId B Q) f₂
    fun _ _ => Commute.all _ _
  let g : Q →ₐ[B] B ⊗[k] B := AdjoinRoot.liftAlgHom _ (Algebra.ofId B _) (1 ⊗ₜ α) (by
    rw [hq, eval₂_sub, eval₂_X_pow, eval₂_C, sub_eq_zero, Algebra.TensorProduct.tmul_pow, one_pow,
      hα, Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul]
    rfl)
  have hg : g (AdjoinRoot.root _) = 1 ⊗ₜ α := AdjoinRoot.liftAlgHom_root _ _ _ _
  have hf : f (1 ⊗ₜ α) = AdjoinRoot.root _ := by
    rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul, hf₂]
  refine ⟨AlgEquiv.ofAlgHom f g ?_ ?_, hf⟩
  · refine AdjoinRoot.algHom_ext ?_
    rw [AlgHom.comp_apply, hg, hf]
    rfl
  · refine Algebra.TensorProduct.ext (Subsingleton.elim _ _) (AdjoinRoot.algHom_ext ?_)
    change g (f (1 ⊗ₜ α)) = 1 ⊗ₜ α
    rw [hf, hg]

end

end Buffalo.AG.Part06
