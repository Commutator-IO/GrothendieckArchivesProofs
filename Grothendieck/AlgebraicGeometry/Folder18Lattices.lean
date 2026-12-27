/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Data.Finsupp.Encodable
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import Mathlib.Topology.Algebra.MvPolynomial
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.Baire.Lemmas
public import Grothendieck.AlgebraicGeometry.Folder18Coboundary
import Grothendieck.Attr

/-!
# Folder 18, pages 10–58: torsors, the residue `2iπ`, generic points, lattices at the places

Statements of folder 18 (transcriptions `transcripts/18/batch-01.fr.tex`, `batch-03.fr.tex`,
second transcription Book II, modernised reading `transcripts/18/18.modern.tex`) whose algebraic
or analytic core Mathlib reaches. The geometry (motives, fibre functors, the lattices
`M^ℤ_v`) stays outside and is taken as hypotheses.

## Main results

* `cycle_relations` (p. 10): for `α : T_B → T_DR`, `β : T_DR → T_Hdg`, `γ : T_Hdg → T_B`,
  the three relations `βα = γ⁻¹`, `γβ = α⁻¹`, `αγ = β⁻¹` are equivalent.
* `residue_eq_two_pi_I` (p. 16): `λ = ∫_C dz/z = 2iπ` on a circle around the point.
* `exists_algebraicIndependent_mem_open` (lemma of p. 48): in a complete nontrivially normed field
  of characteristic `0` (`ℚ_ℓ`, `ℝ`, `ℂ`), every nonempty open subset of `K^σ`, `σ` finite,
  contains a point with coordinates algebraically independent over `ℚ`, i.e. generic over `ℚ`
  (Baire). `exists_generic_matrix`, `exists_generic_padic`: the same for matrices, which is the
  lemma of p. 48 for `G = GL_n` (see « Hypotheses »).
* `smul_eq_smul_iff` (p. 54): `g L = g' L` iff `g⁻¹ g'` stabilises `L`: `g` is determined modulo
  the stabiliser (`G(ℤ̂)` on the page).
* `twistedSMul`, `twistedSMul_one`, `twistedSMul_mul`, `twistedSMul_mul_left` (p. 58): a
  cocycle in the sense of p. 56 twists the Galois action on `G(k)`, `σ ⋆ x = ^σx φ(σ)`, into an
  action compatible with left multiplication: the principal homogeneous space `P_{v,k}`.

## Hypotheses

The lemma of p. 48 is stated for `G` affine connected over `ℚ`; it is proved here for `G` an
open subscheme of affine space, which covers `GL_n` (used on pp. 46–48). For an adelic coset
`U·a` of an open subgroup `U` of `GL_n(ℚ̂)`, each component `U_ℓ a_ℓ` (or `GL_n(ℤ_ℓ) a_ℓ`) is a
nonempty open subset of `M_n(ℚ_ℓ)`, and the components are chosen independently. General `G` is
not done (it would need dimension theory, missing from Mathlib in this form).

## References

* A. Grothendieck, folder 18, pp. 10, 16, 48, 54, 58
-/

@[expose] public section

open Complex Real MvPolynomial Set Metric

namespace Grothendieck.Folder18

universe u

/-! ### Page 10: the three comparison isomorphisms -/

/-- **Page 10.** For `α : T_B ⊗ ℂ ≃ T_DR ⊗ ℂ`, `β : T_DR ⊗ ℂ ≃ T_Hdg ⊗ ℂ` and
`γ : T_Hdg ⊗ ℂ ≃ T_B ⊗ ℂ`, the relations `βα = γ⁻¹`, `γβ = α⁻¹` and `αγ = β⁻¹` are equivalent
(each says that the triangle commutes). -/
@[montpellier "18, 10"]
theorem cycle_relations {A B C : Type u} (α : A ≃ B) (β : B ≃ C) (γ : C ≃ A) :
    (α.trans β = γ.symm ↔ β.trans γ = α.symm) ∧ (β.trans γ = α.symm ↔ γ.trans α = β.symm) := by
  have key : ∀ {A B C : Type u} (α : A ≃ B) (β : B ≃ C) (γ : C ≃ A),
      α.trans β = γ.symm → β.trans γ = α.symm := by
    intro A B C α β γ h
    ext b
    have := congrArg (fun e => e (α.symm b)) h
    simp only [Equiv.trans_apply, Equiv.apply_symm_apply] at this
    simp [this]
  exact ⟨⟨key α β γ, fun h => key γ α β (key β γ α h)⟩,
    ⟨key β γ α, fun h => key α β γ (key γ α β h)⟩⟩

/-! ### Page 16: the residue `2iπ` -/

/-- **Page 16.** `λ = ∫_C dz/z = 2iπ`, `C` a circle around the point (Mathlib's
`circleIntegral.integral_sub_inv_of_mem_ball`). -/
@[montpellier "18, 16"]
theorem residue_eq_two_pi_I {r : ℝ} (hr : 0 < r) : (∮ z in C(0, r), z⁻¹) = 2 * π * I := by
  simpa using circleIntegral.integral_sub_inv_of_mem_ball (c := 0) (w := 0) (R := r)
    (mem_ball_self hr)

/-! ### Page 48: generic points in an open set (Baire) -/

section Generic

variable {K : Type*} [NontriviallyNormedField K] [CompleteSpace K] [CharZero K]

omit [CompleteSpace K] [CharZero K] in
/-- The zero set of a nonzero polynomial has empty interior in `K^σ`. -/
theorem interior_zeroSet_eq_empty {σ : Type*} [Finite σ] {p : MvPolynomial σ K} (hp : p ≠ 0) :
    interior {x : σ → K | eval x p = 0} = ∅ := by
  cases nonempty_fintype σ
  rw [eq_empty_iff_forall_notMem]
  intro x hx
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  apply hp
  refine funext_set (fun i => ball (x i) ε)
    (fun i => infinite_of_mem_nhds (x i) (ball_mem_nhds _ hε)) fun y hy => ?_
  rw [map_zero]
  have : y ∈ ball x ε := by
    rw [ball_pi x hε]
    exact hy
  exact hball this

/-- **The lemma of page 48, for an open subset of affine space.** In a complete nontrivially
normed field of characteristic `0`, every nonempty open subset of `K^σ` (`σ` finite) contains a
point whose coordinates are algebraically independent over `ℚ`. -/
@[montpellier "18, 48"]
theorem exists_algebraicIndependent_mem_open {σ : Type*} [Finite σ] {O : Set (σ → K)}
    (hO : IsOpen O) (hne : O.Nonempty) : ∃ x ∈ O, AlgebraicIndependent ℚ x := by
  have : Countable (MvPolynomial σ ℚ) :=
    (AddMonoidAlgebra.coeff_injective (R := ℚ) (M := σ →₀ ℕ)).countable
  let Z : {p : MvPolynomial σ ℚ // p ≠ 0} → Set (σ → K) :=
    fun p => {x | eval x (map (algebraMap ℚ K) p.val) = 0}
  have hZc : ∀ p, IsClosed (Z p) := fun p =>
    isClosed_eq (MvPolynomial.continuous_eval _) continuous_const
  have hZi : ∀ p, interior (Z p) = ∅ := fun p =>
    interior_zeroSet_eq_empty fun h => p.property
      (map_injective _ (algebraMap ℚ K).injective (by rw [h, map_zero]))
  have hdense : Dense (⋂ p, (Z p)ᶜ) :=
    dense_iInter_of_isOpen (fun p => (hZc p).isOpen_compl)
      fun p => interior_eq_empty_iff_dense_compl.mp (hZi p)
  obtain ⟨x, hxO, hx⟩ := hdense.inter_open_nonempty O hO hne
  refine ⟨x, hxO, algebraicIndependent_iff.mpr fun p hp => ?_⟩
  by_contra h0
  have := mem_iInter.mp hx ⟨p, h0⟩
  apply this
  change eval x (map (algebraMap ℚ K) p) = 0
  rw [eval_map, ← aeval_def]
  exact hp

/-- **The lemma of page 48, for `GL_n`.** Every nonempty open set of `n × n` matrices over `K`
(for instance one component `U_ℓ a_ℓ` of a coset of an open subgroup of `GL_n(ℚ̂)`) contains a
matrix whose entries are algebraically independent over `ℚ`: a generic point of `GL_n` over `ℚ`. -/
@[montpellier "18, 48"]
theorem exists_generic_matrix {n : ℕ} {O : Set (Matrix (Fin n) (Fin n) K)} (hO : IsOpen O)
    (hne : O.Nonempty) :
    ∃ A ∈ O, AlgebraicIndependent ℚ (fun ij : Fin n × Fin n => A ij.1 ij.2) := by
  let c : (Fin n × Fin n → K) → Matrix (Fin n) (Fin n) K := fun y => Matrix.of fun i j => y (i, j)
  have hc : Continuous c := continuous_pi fun i => continuous_pi fun j => continuous_apply (i, j)
  obtain ⟨A, hA⟩ := hne
  obtain ⟨y, hy, hind⟩ := exists_algebraicIndependent_mem_open (hO.preimage hc)
    ⟨fun ij => A ij.1 ij.2, hA⟩
  exact ⟨c y, hy, hind⟩

end Generic

/-- **The lemma of page 48 at a prime `ℓ`, for `GL_n`.** -/
@[montpellier "18, 48"]
theorem exists_generic_padic (ℓ : ℕ) [Fact ℓ.Prime] {n : ℕ}
    {O : Set (Matrix (Fin n) (Fin n) ℚ_[ℓ])} (hO : IsOpen O) (hne : O.Nonempty) :
    ∃ A ∈ O, AlgebraicIndependent ℚ (fun ij : Fin n × Fin n => A ij.1 ij.2) :=
  exists_generic_matrix hO hne

/-! ### Page 54: `g` is determined modulo the stabiliser -/

/-- **Page 54.** If `M^ℤ_w = g M^ℤ_v`, then `g` is determined modulo right multiplication by the
stabiliser of `M^ℤ_v` (`G(ℤ̂)` on the page): `g L = g' L` iff `g⁻¹ g'` stabilises `L`. -/
@[montpellier "18, 54"]
theorem smul_eq_smul_iff {G X : Type*} [Group G] [MulAction G X] (g g' : G) (L : X) :
    g • L = g' • L ↔ g⁻¹ * g' ∈ MulAction.stabilizer G L := by
  rw [MulAction.mem_stabilizer_iff, mul_smul, inv_smul_eq_iff, eq_comm]

/-! ### Page 58: the principal homogeneous space of the cocycle -/

section Twist

variable {G A : Type*} [Monoid G] [Group A] [MulDistribMulAction G A]

/-- The Galois action on `G(k)` twisted by `φ`: `σ ⋆ x = ^σx · φ(σ)`. -/
def twistedSMul (φ : G → A) (σ : G) (x : A) : A := σ • x * φ σ

/-- A cocycle in the sense of p. 56 is normalised. -/
theorem IsCocycle.map_one {φ : G → A} (hφ : IsCocycle φ) : φ 1 = 1 := by
  have := hφ 1 1
  rw [one_mul, one_smul, left_eq_mul] at this
  exact this

/-- **Page 58.** The twisted action is unital. -/
@[montpellier "18, 58"]
theorem twistedSMul_one {φ : G → A} (hφ : IsCocycle φ) (x : A) : twistedSMul φ 1 x = x := by
  rw [twistedSMul, one_smul, hφ.map_one, mul_one]

/-- **Page 58.** « `φ` est un 1-cocycle … Il correspond à un fibré principal homogène » : the
twisted operation is an action, `(τσ) ⋆ x = τ ⋆ (σ ⋆ x)`. -/
@[montpellier "18, 58"]
theorem twistedSMul_mul {φ : G → A} (hφ : IsCocycle φ) (τ σ : G) (x : A) :
    twistedSMul φ (τ * σ) x = twistedSMul φ τ (twistedSMul φ σ x) := by
  simp only [twistedSMul, hφ τ σ, mul_smul, smul_mul', mul_assoc]

/-- **Page 58.** The twisted action is compatible with left multiplication by `G(k)` with its
Galois action: `σ ⋆ (g x) = ^σg · (σ ⋆ x)`; so `G(k)` with `⋆` is a principal homogeneous space
under `G(k)` with compatible Galois operations. -/
@[montpellier "18, 58"]
theorem twistedSMul_mul_left (φ : G → A) (σ : G) (g x : A) :
    twistedSMul φ σ (g * x) = σ • g * twistedSMul φ σ x := by
  simp only [twistedSMul, smul_mul', mul_assoc]

end Twist

end Grothendieck.Folder18
