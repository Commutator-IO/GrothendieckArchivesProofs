/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.RingTheory.Folder84Triple
import Grothendieck.Attr

/-!
# Folder 84: quasi-quadratic algebras, and a construction without étaleness (pages 109, 120)

Page 109 calls *quasi-quadratic* a commutative algebra `A` over `k` with two maps `t, n : A → k`
that satisfy five conditions; page 107 also lists `n(xy) = n(x)n(y)`, which is not among the five.

## Main results

* `QuasiQuad`: the structure of page 109 (conditions 1° to 5°).
* `QuasiQuad.n_mul`: if `k → A` is injective, `n` is multiplicative.
* `norm_not_multiplicative`: in general it is not: `k = ℤ/4`, `A = 𝔽₂[e, f]/(e², f²)`,
  `t(a + be + cf + def) = 2a`, `n(a + be + cf + def) = a + 2d`; then `n(ef) = 2` and
  `n(e) = n(f) = 0`. The page does not state the multiplicativity: this is not a difference with it.
* `page120_nonetale_fails`: page 120 proposes (« J'ai envie de vérifier que ») to attach to any
  three double covers `Xᵢ` of `X` and any section `ε` of `X₁ ∧ X₂ ∧ X₃`, « sans condition étale »,
  a biquadratic structure on the inverse image `𝒳 = π⁻¹(ε)` with respect to the `Xᵢ`. This is not
  possible in general, even if `k → A` is injective: for `k = ℚ`, `A₁ = A₂ = ℚ[x]/(x² − 1)`,
  `A₃ = ℚ[z]/(z²)`, the algebra `B` of `X₁ ∧ X₂ ∧ X₃` is `ℚ[𝒰]/(𝒰²)` and `𝒰` is sent to `4xyz`;
  for the section `𝒰 ↦ 0` the element `z` is `0` in `A`, and there is no `A₃`-linear `T : A → A₃`
  with `T(1) = 2`, nor a map `N : A → A₃` with `N(ax) = a²N(x)` for `a ∈ A₃` and `N(1) = 1`.

## Sources

The two examples are those of Book IV, Propositions 5.22 and 6.4, of the text aiXiv 261217.000002,
produced by an AI and checked by no person; the proofs here are ours.

## References

* A. Grothendieck, folder 84, pp. 107, 109, 110, 120
-/

@[expose] public section

namespace Grothendieck.Folder84QuasiQuadratic

/-- **Page 109.** A quasi-quadratic structure on the commutative `k`-algebra `A`: conditions
1° to 5° (`x̄ = t(x)·1 − x`). -/
structure QuasiQuad (k A : Type*) [CommRing k] [CommRing A] [Algebra k A] where
  /-- The trace. -/
  t : A →ₗ[k] k
  /-- The norm. -/
  n : A → k
  /-- 1° -/
  t_one : t 1 = 2
  /-- 2° `x ↦ x̄` is multiplicative. -/
  bar_mul : ∀ x y, algebraMap k A (t (x * y)) - x * y =
    (algebraMap k A (t x) - x) * (algebraMap k A (t y) - y)
  /-- 3° -/
  n_smul : ∀ (l : k) x, n (l • x) = l ^ 2 * n x
  /-- 3° -/
  n_add : ∀ x y, n (x + y) = n x + n y + t (x * (algebraMap k A (t y) - y))
  /-- 4° -/
  n_one : n 1 = 1
  /-- 5° -/
  n_bar : ∀ x, algebraMap k A (n x) = x * (algebraMap k A (t x) - x)

/-- If `k → A` is injective, the norm of a quasi-quadratic algebra is multiplicative
(condition (b) of page 107). -/
@[montpellier "84, 107"]
theorem QuasiQuad.n_mul {k A : Type*} [CommRing k] [CommRing A] [Algebra k A] (Q : QuasiQuad k A)
    (h : Function.Injective (algebraMap k A)) (x y : A) : Q.n (x * y) = Q.n x * Q.n y := by
  refine h ?_
  rw [map_mul, Q.n_bar, Q.n_bar, Q.n_bar, Q.bar_mul]
  ring

/-! ## The five conditions do not imply that the norm is multiplicative -/

/-- `𝔽₂[e, f]/(e², f²)`, as dual numbers over dual numbers. -/
abbrev A4 := DualNumber (DualNumber (ZMod 2))

instance : Fintype A4 := inferInstanceAs (Fintype ((ZMod 2 × ZMod 2) × ZMod 2 × ZMod 2))

instance : DecidableEq A4 := inferInstanceAs (DecidableEq ((ZMod 2 × ZMod 2) × ZMod 2 × ZMod 2))

/-- `𝔽₂[e, f]/(e², f²)` as an algebra over `ℤ/4`. -/
@[instance_reducible]
def alg4 : Algebra (ZMod 4) A4 :=
  ((algebraMap (ZMod 2) A4).comp (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2))).toAlgebra

/-- The coordinate `a` of `a + be + cf + def`. -/
def co1 (x : A4) : ZMod 2 := x.fst.fst

/-- The coordinate `d` of `a + be + cf + def`. -/
def coef (x : A4) : ZMod 2 := x.snd.snd

/-- `t(a + be + cf + def) = 2a`. -/
def t4 (x : A4) : ZMod 4 := 2 * (co1 x).val

/-- `n(a + be + cf + def) = a + 2d`. -/
def n4 (x : A4) : ZMod 4 := (co1 x).val + 2 * (coef x).val

/-- The structure map `ℤ/4 → A`. -/
def s4 (l : ZMod 4) : A4 := TrivSqZeroExt.inl (TrivSqZeroExt.inl (l.val : ZMod 2))

/-- There is a quasi-quadratic algebra whose norm is not multiplicative. -/
theorem norm_not_multiplicative : ∃ (_ : Algebra (ZMod 4) A4) (Q : QuasiQuad (ZMod 4) A4),
    ∃ x y, Q.n (x * y) ≠ Q.n x * Q.n y := by
  let _ := alg4
  have hs : ∀ l : ZMod 4, algebraMap (ZMod 4) A4 l = s4 l := by decide +kernel
  have hsm : ∀ (l : ZMod 4) (x : A4), l • x = s4 l * x := fun l x => by
    rw [Algebra.smul_def, hs]
  let T : A4 →ₗ[ZMod 4] ZMod 4 :=
    { toFun := t4
      map_add' := by decide +kernel
      map_smul' := fun l x => by
        rw [hsm]
        revert l x
        decide +kernel }
  have h2 : ∀ x y, s4 (t4 (x * y)) - x * y = (s4 (t4 x) - x) * (s4 (t4 y) - y) := by
    decide +kernel
  have h3 : ∀ (l : ZMod 4) (x : A4), n4 (s4 l * x) = l ^ 2 * n4 x := by decide +kernel
  have h3' : ∀ x y, n4 (x + y) = n4 x + n4 y + t4 (x * (s4 (t4 y) - y)) := by decide +kernel
  have h5 : ∀ x, s4 (n4 x) = x * (s4 (t4 x) - x) := by decide +kernel
  refine ⟨alg4,
    { t := T
      n := n4
      t_one := (by decide +kernel : t4 1 = 2)
      bar_mul := fun x y => by
        rw [hs, hs, hs]
        exact h2 x y
      n_smul := fun l x => by
        rw [hsm]
        exact h3 l x
      n_add := fun x y => by
        rw [hs]
        exact h3' x y
      n_one := by decide +kernel
      n_bar := fun x => by
        rw [hs, hs]
        exact h5 x }, ?_⟩
  change ∃ x y, n4 (x * y) ≠ n4 x * n4 y
  decide +kernel

/-! ## Page 120: three double covers and a section, without étaleness -/

open Folder84Conjugation Folder84Triple

/-- `A₁ ⊗ A₂ ⊗ A₃` for `A₁ = A₂ = ℚ[x]/(x² − 1)`, `A₃ = ℚ[z]/(z²)`. -/
abbrev BT := T3 (0 : ℚ) (-1) 0 (-1) 0 0

/-- The image `4xyz` in `A₁ ⊗ A₂ ⊗ A₃` of the generator `𝒰` of the algebra of `X₁ ∧ X₂ ∧ X₃`. -/
noncomputable def imU : BT := tripleMap (0 : ℚ) (-1) 0 (-1) 0 0 (U _ _)

/-- The algebra of `π⁻¹(ε)`, for the section `ε : 𝒰 ↦ 0`. -/
abbrev AE := BT ⧸ Ideal.span {imU}

/-- `α₃ : A₃ → A`. -/
noncomputable def al3 : QAlg (0 : ℚ) 0 →ₐ[ℚ] AE :=
  (Ideal.Quotient.mkₐ ℚ _).comp Algebra.TensorProduct.includeRight

/-- `𝒰 ↦ 0` is a section: the algebra of `X₁ ∧ X₂ ∧ X₃` is `ℚ[𝒰]/(𝒰²)`. -/
theorem section_zero : ∃ ε : B3 (0 : ℚ) (-1) 0 (-1) 0 0 →ₐ[ℚ] ℚ, ε (U _ _) = 0 := by
  refine ⟨AdjoinRoot.liftAlgHom _ (Algebra.ofId ℚ ℚ) 0 ?_, AdjoinRoot.liftAlgHom_root _ _ _ _⟩
  change (qpoly _ _).eval₂ (algebraMap ℚ ℚ) 0 = 0
  rw [qpoly_eval₂]
  norm_num

theorem imU_eq : imU = mk4 (0 : ℚ) (-1) 0 (-1) 0 0 0 4 ⊗ₜ[ℚ] U 0 0 := by
  have h3 : mk4 (0 : ℚ) (-1) 0 (-1) 0 0 0 0 = 0 := by
    rw [mk4]
    simp only [zero_smul, add_zero]
  have h := tripleMap_coords (b₁ := (0 : ℚ)) (c₁ := -1) (b₂ := 0) (c₂ := -1) (b₃ := 0) (c₃ := 0) 0 1
  rw [map_zero, map_one, zero_add, one_mul] at h
  rw [imU, h, mk8]
  simp only [mul_zero, h3, TensorProduct.zero_tmul, zero_add, one_mul]

/-- The element `z` of `A₃` is `0` in `A`. -/
theorem al3_U : al3 (U 0 0) = 0 := by
  refine Ideal.Quotient.eq_zero_iff_mem.2 ?_
  have h1 : mk4 (0 : ℚ) (-1) 0 (-1) 0 0 0 (1 / 4) * mk4 (0 : ℚ) (-1) 0 (-1) 0 0 0 4 = 1 := by
    rw [mk4_mul, Algebra.TensorProduct.one_def, mk4]
    norm_num
  have h2 : (Algebra.TensorProduct.includeRight (U 0 0) : BT) =
      mk4 (0 : ℚ) (-1) 0 (-1) 0 0 0 (1 / 4) ⊗ₜ[ℚ] 1 * imU := by
    rw [imU_eq, Algebra.TensorProduct.tmul_mul_tmul, h1, one_mul]
    rfl
  change (Algebra.TensorProduct.includeRight (U 0 0) : BT) ∈ _
  rw [h2]
  exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)

/-- `k → A` is injective. -/
theorem scalar_injective : Function.Injective (algebraMap ℚ AE) := by
  have h1 : (0 : ℚ) ≠ 1 := zero_ne_one
  have : Nontrivial AE := by
    refine Ideal.Quotient.nontrivial_iff.2 fun h => ?_
    -- the point `x = y = 1`, `z = 0`
    let pt (c x : ℚ) (hx : x ^ 2 + 0 * x + c = 0) : QAlg (0 : ℚ) c →ₐ[ℚ] ℚ :=
      AdjoinRoot.liftAlgHom _ (Algebra.ofId ℚ ℚ) x (by
        change (qpoly _ _).eval₂ (algebraMap ℚ ℚ) x = 0
        rw [qpoly_eval₂]
        exact hx)
    let f : BT →ₐ[ℚ] ℚ := Algebra.TensorProduct.lift
      (Algebra.TensorProduct.lift (pt (-1) 1 (by norm_num)) (pt (-1) 1 (by norm_num))
        fun _ _ => Commute.all _ _) (pt 0 0 (by norm_num)) fun _ _ => Commute.all _ _
    have hz : pt 0 0 (by norm_num) (U 0 0) = 0 := AdjoinRoot.liftAlgHom_root _ _ _ _
    have h3 : f imU = 0 := by
      rw [imU_eq, Algebra.TensorProduct.lift_tmul, hz]
      exact mul_zero _
    have h4 : Ideal.span {imU} ≤ RingHom.ker f.toRingHom := by
      rw [Ideal.span_singleton_le_iff_mem]
      exact h3
    rw [h, top_le_iff, Ideal.eq_top_iff_one, RingHom.mem_ker, map_one] at h4
    exact h1 h4.symm
  exact (algebraMap ℚ AE).injective

/-- **Page 120.** The page proposes to verify that three double covers `Xᵢ` of `X` and a section
`ε` of `X₁ ∧ X₂ ∧ X₃` give, without a condition of étaleness, a biquadratic structure on `π⁻¹(ε)`
with respect to the `Xᵢ`; by p. 110 this contains a quasi-quadratic structure of its algebra `A`
over each `Aᵢ`. Here `k → A` is injective, and `A` has over `A₃` neither a trace (condition 1°
of p. 109) nor a norm (conditions 3° and 4°). -/
@[montpellier "84, 120"]
theorem page120_nonetale_fails : Function.Injective (algebraMap ℚ AE) ∧
    (¬ ∃ T : AE → QAlg (0 : ℚ) 0, (∀ a x, T (al3 a * x) = a * T x) ∧ T 1 = 2) ∧
    ¬ ∃ N : AE → QAlg (0 : ℚ) 0, (∀ a x, N (al3 a * x) = a ^ 2 * N x) ∧ N 1 = 1 := by
  have key (l m : ℚ) (h : algebraMap ℚ (QAlg (0 : ℚ) 0) l + algebraMap ℚ _ m * U 0 0 = 0) :
      m = 0 := (coords_zero h).2
  refine ⟨scalar_injective, ?_, ?_⟩
  · rintro ⟨T, hT, h1⟩
    have e1 := hT (U 0 0) 1
    have e2 := hT 0 1
    rw [al3_U, zero_mul] at e1
    rw [map_zero, zero_mul, zero_mul] at e2
    rw [e2, h1] at e1
    refine two_ne_zero (key 0 2 ?_)
    rw [map_zero, zero_add, map_ofNat, mul_comm]
    exact e1.symm
  · rintro ⟨N, hN, h1⟩
    have e1 := hN (1 + U 0 0) 1
    rw [map_add, al3_U, add_zero, map_one, one_mul, h1, mul_one] at e1
    have h0 := root_sq (0 : ℚ) 0
    rw [map_zero, zero_mul, add_zero, add_zero] at h0
    refine two_ne_zero (key 0 2 ?_)
    rw [map_zero, zero_add, map_ofNat]
    linear_combination -e1 - h0

end Grothendieck.Folder84QuasiQuadratic
