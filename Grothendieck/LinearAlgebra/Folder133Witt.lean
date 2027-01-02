/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
import Grothendieck.Attr

/-!
# Folder 133: Witt groups and quadratic forms (pages 3–7)

Folder 133 of the Montpellier archive (« Groupes de Witt et formes quadratiques, groupes
formels »; transcription `transcripts/133/batch-01.fr.tex`, second transcription Book II, scan =
page + 1, modernised reading `transcripts/133/133.modern.tex`, section II). Pages 5–8, « Groupes
de Witt et variantes », work over a locally ringed topos `S`; what is proved here is the algebra
of a module over a commutative ring, the affine case.

A quadratic module is `Q : QuadraticForm R M`; it is *strictly non-degenerate* (the page's word)
when its polar form `b(x, y) = Q(x + y) - Q x - Q y`, seen as `M → M^∨`, is bijective. The
hyperbolic module `E ⊕ Ě` with `q(x, x') = ⟨x, x'⟩` of page 6 is Mathlib's
`QuadraticForm.dualProd R E` on `Module.Dual R E × E` (the two factors in the other order).

## Main results

* `sw_identity` (p. 3): `(1 + y)(1 + y + α) = 1 + α + y(y + α)` in characteristic 2.
* `even_finrank_of_two_eq_zero` (p. 5): over a field where `2 = 0`, a quadratic space whose polar
  form is non-degenerate has even dimension (« les modules quadratiques str. non dég. sont de rang
  pair »), through `det_eq_zero_of_alternating`: an alternating square matrix of odd size has
  determinant `0`, over any commutative ring.
* `hyperbolicOfBilinLift`: if `Q` is strictly non-degenerate and `Q y = β y y` for a bilinear
  form `β`, then `(M, Q) ⊕ (M, -Q)` is isometric to `M^∨ ⊕ M` with `(f, x) ↦ f x`.
* `nonempty_isometryEquiv_dualProd_of_invertible_two` (p. 6, the NB): with `2` invertible,
  `(M, q) ⊕ (M, -q) ≃ E ⊕ Ě` with `E = M`. His argument is followed (the diagonal and the
  antidiagonal); Mathlib had only the isometry `QuadraticForm.toDualProd`, with a TODO for the
  equivalence.
* `nonempty_isometryEquiv_dualProd_of_projective` (p. 7, « Laborde dixit »): without condition
  on `2`, for `M` projective (finitely generated projective modules are the locally free modules
  of finite type over an affine scheme). The proof is the modernised reading's: a bilinear lift
  `β` of `q` exists on a projective module, and the graph of `g` with `b(x, g y) = -β(y, x)` is a
  Lagrangian complement of the diagonal.
* `finrank_dualProd` (p. 7): the hyperbolic module has even rank, so the rank of `WG(S)` passes to
  `W(S)` only modulo 2.

## Not formalised

`WG(S)` and `W(S)` themselves (Grothendieck groups of quadratic modules on a topos), the
pre-λ-ring structure and the λ-ring question of p. 5, the counterexample on `B_{O(n)}` of p. 7
(stated by him without proof), the Stiefel–Whitney class of p. 8 (no étale cohomology in
Mathlib). The case of a topos, or of a non-affine scheme, is not covered by the affine statements
here.
-/

@[expose] public section

namespace Grothendieck.Folder133

open QuadraticMap

/-! ### Page 3 -/

/-- **Page 3.** `(1 + y)(1 + y + α) = 1 + α + y(y + α)` when `2 = 0`: the product of the two
« roots » `1 + y` and `1 + y + α` of the Stiefel–Whitney polynomial of `E = L + L⁻¹`. -/
@[montpellier "133, 3"]
theorem sw_identity {A : Type*} [CommRing A] (h2 : (2 : A) = 0) (y α : A) :
    (1 + y) * (1 + y + α) = 1 + α + y * (y + α) := by
  linear_combination y * h2

/-! ### Page 5: even rank when `2 = 0` -/

section Alternating

variable {n : ℕ}

/-- The generic alternating matrix of size `n`, over `ℤ[X_{ij}]`. -/
noncomputable def genericAlt (n : ℕ) : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) ℤ) :=
  fun i j => if i < j then MvPolynomial.X (i, j) else if j < i then -MvPolynomial.X (j, i) else 0

theorem genericAlt_transpose : (genericAlt n).transpose = -genericAlt n := by
  ext i j
  simp only [Matrix.transpose_apply, genericAlt, Matrix.neg_apply]
  rcases lt_trichotomy i j with h | rfl | h
  · simp [h, not_lt.mpr h.le]
  · simp
  · simp [h, not_lt.mpr h.le]

theorem det_genericAlt (hn : Odd n) : (genericAlt n).det = 0 := by
  have h := congrArg Matrix.det (genericAlt_transpose (n := n))
  rw [Matrix.det_transpose, Matrix.det_neg, Fintype.card_fin, hn.neg_one_pow, neg_one_mul] at h
  have h2 : (2 : MvPolynomial (Fin n × Fin n) ℤ) * (genericAlt n).det = 0 := by
    linear_combination h
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

/-- An alternating matrix (`A i i = 0`, `A j i = -A i j`) of odd size has determinant `0`, over
any commutative ring: it is the image of the generic one, whose determinant vanishes because
`det A = det Aᵀ = det (-A) = -det A` in `ℤ[X_{ij}]`, which has no `2`-torsion. -/
theorem det_eq_zero_of_alternating {R : Type*} [CommRing R] (hn : Odd n)
    (A : Matrix (Fin n) (Fin n) R) (hdiag : ∀ i, A i i = 0) (hskew : ∀ i j, A j i = -A i j) :
    A.det = 0 := by
  let φ : MvPolynomial (Fin n × Fin n) ℤ →+* R :=
    MvPolynomial.eval₂Hom (Int.castRingHom R) fun p => A p.1 p.2
  have hA : A = φ.mapMatrix (genericAlt n) := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, genericAlt]
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h, φ]
    · simp [hdiag]
    · simp [h, not_lt.mpr h.le, φ, hskew j i]
  rw [hA, ← RingHom.map_det, det_genericAlt hn, map_zero]

/-- **Page 5.** Over a field where `2 = 0`, a quadratic space whose polar form is non-degenerate
(« strictement non dégénéré ») has even dimension: the polar form is alternating there. -/
@[montpellier "133, 5"]
theorem even_finrank_of_two_eq_zero {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (h2 : (2 : K) = 0) (Q : QuadraticForm K V)
    (hQ : Function.Injective Q.polarBilin) : Even (Module.finrank K V) := by
  by_contra hodd
  rw [Nat.not_even_iff_odd] at hodd
  let b := Module.finBasis K V
  have hsep : (Q.polarBilin).SeparatingLeft := fun x hx =>
    hQ (by ext y; simpa using hx y)
  rw [LinearMap.separatingLeft_iff_det_ne_zero b] at hsep
  refine hsep (det_eq_zero_of_alternating hodd _ (fun i => ?_) (fun i j => ?_))
  · rw [LinearMap.toMatrix₂_apply, polarBilin_apply_apply, polar_self, nsmul_eq_mul,
      Nat.cast_ofNat, h2, zero_mul]
  · rw [LinearMap.toMatrix₂_apply, LinearMap.toMatrix₂_apply, polarBilin_apply_apply,
      polarBilin_apply_apply, polar_comm]
    linear_combination (polar Q (b i) (b j)) * h2

end Alternating

/-! ### Pages 6 and 7: `(M, q) ⊕ (M, -q)` is hyperbolic -/

section Hyperbolic

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The polar form of a strictly non-degenerate `Q`, as an isomorphism `M ≃ M^∨`. -/
noncomputable def polarEquiv (Q : QuadraticForm R M) (hQ : Function.Bijective Q.polarBilin) :
    M ≃ₗ[R] Module.Dual R M :=
  LinearEquiv.ofBijective Q.polarBilin hQ

theorem polarEquiv_apply (Q : QuadraticForm R M) (hQ : Function.Bijective Q.polarBilin)
    (y x : M) : polarEquiv Q hQ y x = polar Q y x := rfl

/-- `g : M → M` with `b(g y, x) = -β(y, x)`; its graph `{(y + g y, g y)}` is the Lagrangian
complement of the diagonal. -/
noncomputable def lagMap (Q : QuadraticForm R M) (hQ : Function.Bijective Q.polarBilin)
    (β : LinearMap.BilinMap R M R) : M →ₗ[R] M :=
  (polarEquiv Q hQ).symm.toLinearMap ∘ₗ (-β)

theorem polar_lagMap (Q : QuadraticForm R M) (hQ : Function.Bijective Q.polarBilin)
    (β : LinearMap.BilinMap R M R) (y x : M) : polar Q (lagMap Q hQ β y) x = -β y x := by
  rw [← polarEquiv_apply Q hQ, lagMap, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.apply_symm_apply]
  rfl

theorem quadratic_add (Q : QuadraticForm R M) (a c : M) :
    Q (a + c) = Q a + Q c + polar Q a c := by
  simp only [polar]; ring

/-- If `Q` is strictly non-degenerate and `Q y = β y y` for a bilinear form `β`, then
`M^∨ ⊕ M` with `(f, x) ↦ f x` is isometric to `(M, Q) ⊕ (M, -Q)`: `(f, x)` goes to
`(x + y + g y, x + g y)`, where `b(y, -) = f` and `b(x, g y) = -β(y, x)`. The diagonal and the
graph of `g` are the two Lagrangians. -/
noncomputable def hyperbolicOfBilinLift (Q : QuadraticForm R M)
    (hQ : Function.Bijective Q.polarBilin) (β : LinearMap.BilinMap R M R)
    (hβ : ∀ y, β y y = Q y) :
    (QuadraticForm.dualProd R M).IsometryEquiv (Q.prod (-Q)) where
  toFun p := (p.2 + (polarEquiv Q hQ).symm p.1 + lagMap Q hQ β ((polarEquiv Q hQ).symm p.1),
    p.2 + lagMap Q hQ β ((polarEquiv Q hQ).symm p.1))
  invFun q := (polarEquiv Q hQ (q.1 - q.2), q.2 - lagMap Q hQ β (q.1 - q.2))
  map_add' p p' := by
    refine Prod.ext ?_ ?_ <;> simp only [Prod.fst_add, Prod.snd_add, map_add] <;> abel
  map_smul' c p := by
    refine Prod.ext ?_ ?_ <;> simp only [Prod.smul_fst, Prod.smul_snd, map_smul,
      RingHom.id_apply, smul_add]
  left_inv p := by
    refine Prod.ext ?_ ?_
    · simp only [add_sub_add_right_eq_sub, add_sub_cancel_left, LinearEquiv.apply_symm_apply]
    · simp only [add_sub_add_right_eq_sub, add_sub_cancel_left, add_sub_cancel_right]
  right_inv q := by
    refine Prod.ext ?_ ?_
    · simp only [LinearEquiv.symm_apply_apply]
      abel
    · simp only [LinearEquiv.symm_apply_apply, sub_add_cancel]
  map_app' p := by
    obtain ⟨f, x⟩ := p
    have hf : f = polarEquiv Q hQ ((polarEquiv Q hQ).symm f) := by
      rw [LinearEquiv.apply_symm_apply]
    set y := (polarEquiv Q hQ).symm f
    set gy := lagMap Q hQ β y
    change Q (x + y + gy) + (-Q) (x + gy) = f x
    rw [_root_.neg_apply, show x + y + gy = (x + gy) + y by abel, quadratic_add,
      polar_add_left, polar_lagMap, hβ, hf, polarEquiv_apply, polar_comm Q x y]
    ring

/-- **Page 6, NB.** With `2` invertible, `(M, q) ⊕ (M, -q)` is isomorphic to `E ⊕ Ě` with
`q(x, x') = ⟨x, x'⟩`, `E = M`, for every strictly non-degenerate `(M, q)`. -/
@[montpellier "133, 6"]
theorem nonempty_isometryEquiv_dualProd_of_invertible_two [Invertible (2 : R)]
    (Q : QuadraticForm R M) (hQ : Function.Bijective Q.polarBilin) :
    Nonempty ((Q.prod (-Q)).IsometryEquiv (QuadraticForm.dualProd R M)) :=
  ⟨(hyperbolicOfBilinLift Q hQ Q.associated fun y => associated_eq_self_apply R Q y).symm⟩

/-- On a projective module, every quadratic form `Q` is `y ↦ β y y` for a bilinear form `β`:
lift `Q ∘ π` on the free module `M →₀ R` (Mathlib) and restrict along a section of `π`. -/
theorem exists_bilin_lift_of_projective [Module.Projective R M] (Q : QuadraticForm R M) :
    ∃ β : LinearMap.BilinMap R M R, ∀ y, β y y = Q y := by
  obtain ⟨s, hs⟩ := Module.projective_def'.mp (inferInstance : Module.Projective R M)
  let π : (M →₀ R) →ₗ[R] M := Finsupp.linearCombination R id
  obtain ⟨βF, hβF⟩ := LinearMap.BilinMap.toQuadraticMap_surjective (Q.comp π)
  refine ⟨βF.compl₁₂ s s, fun y => ?_⟩
  have h1 := congrArg (fun q : QuadraticForm R (M →₀ R) => q (s y)) hβF
  simp only [LinearMap.BilinMap.toQuadraticMap_apply, QuadraticMap.comp_apply] at h1
  have h2 : π (s y) = y := congrArg (fun f : M →ₗ[R] M => f y) hs
  simp only [LinearMap.compl₁₂_apply, h1, h2]

/-- **Page 7, « Laborde dixit ».** Without any condition on `2`, over an affine base (`M`
projective, e.g. finitely generated projective = locally free of finite type), `(M, q) ⊕ (M, -q)`
is isomorphic to `E ⊕ Ě`, `E = M`, for every strictly non-degenerate `(M, q)`. -/
@[montpellier "133, 7"]
theorem nonempty_isometryEquiv_dualProd_of_projective [Module.Projective R M]
    (Q : QuadraticForm R M) (hQ : Function.Bijective Q.polarBilin) :
    Nonempty ((Q.prod (-Q)).IsometryEquiv (QuadraticForm.dualProd R M)) :=
  let ⟨β, hβ⟩ := exists_bilin_lift_of_projective Q
  ⟨(hyperbolicOfBilinLift Q hQ β hβ).symm⟩

/-- **Page 7.** The hyperbolic module `E ⊕ Ě` has even rank `2 rk E`: the rank of `WG(S)` does
not pass to `W(S)` except modulo `2`. -/
@[montpellier "133, 7"]
theorem finrank_dualProd {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] : Module.finrank K (Module.Dual K V × V) = 2 * Module.finrank K V := by
  rw [Module.finrank_prod, Subspace.dual_finrank_eq, two_mul]

end Hyperbolic

end Grothendieck.Folder133
