/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
import Grothendieck.Attr

/-!
# Folder 12: the algebra behind the category of motives and its positive forms

Issue #235, step 9 (register `docs/registers/theorie-des-motifs/chapter-3-category-of-motives.md`
of the edition, rows 12.12, 12.54, 12.63, 12.106–12.108, 12.113, 12.114, 12.116–12.118). The
category of motives is assumed throughout folder 12; the statements below are the algebraic
steps the pages take inside it, each proved for the linear algebra it reduces to. What is
assumed of motives (an endomorphism algebra, a semisimple action, a form) is a hypothesis.

## Main results

* `no_ringHom_quaternion` (p. 6, 12.12): Hamilton's quaternions over `ℚ`, the endomorphism algebra
  of a supersingular elliptic curve over `𝔽̄₂` up to isogeny, have no ring map to `M₂(ℚ)`: the
  core of « contre-exemple de Serre » (no fibre functor over `ℚ` in characteristic `p`).
* `commutant_commutant` (p. 55, 12.54): for `V` finite-dimensional and semisimple over `A`, the
  maps commuting with the commutant of `A` are the actions of elements of `A`; with the
  enveloping algebra of `Π` equal to the commutant of `𝒰ⁱ ⊗ ℚ_ℓ`, the commutant of `Π` is
  `𝒰ⁱ ⊗ ℚ_ℓ` (« le deuxième énoncé + injectivité … entraîne tout », the first statement).
* `finrank_ker_eq_finrank_coker_dual`, `finrank_coker_eq_finrank_ker_dual` (p. 68, 12.63):
  invariants and coinvariants of `F` on `V` and of `F*` on `V*` have the same dimensions in the
  crossed pairs `(H⁰, H¹)`, `(H¹, H⁰)`.
* `toKaroubi_full_faithful`, `restriction_isEquivalence` (pp. 143–145, 12.106): Mathlib's
  Karoubi envelope is the page's `𝓜^#`.
* `isIdempotentElem_symmetriser` (p. 148, 12.108): the symmetriser of `ℚ[𝔖ₙ]` is idempotent.
* `exists_regular`, `page_one_forty_six` (p. 146, 12.107): in a semisimple ring, every `u` has
  `v` with `vu = π`, `uv = ϖ` idempotents and `πv = v`, `uπ = u`, `ϖu = u`, `vϖ = v`.
* `injective_iff_surjective_flip`, `injective_iff_surjective_self` (p. 156, 12.113): `M → N*`
  mono iff `N → M*` epi; for `M = N` mono iff epi (the « ? » answered yes).
* `adj_add`, `adj_mul`, `adj_one`, `adj_adj`, `adj_change` (p. 157, 12.114): the relations of
  the transpose relative to nondegenerate forms of the same type, and the change of forms.
* `sign_eq_pow` and `isSemisimpleRing_of_trace_pos` (p. 158, 12.116): `εᵢεⱼ = ε_{i+j}` forces
  `εᵢ = ε₁ⁱ`; a finite-dimensional `ℚ`-algebra with `Tr(u'u) > 0` for `u ≠ 0` is semisimple.
* `nonneg_quadratic_of_trace` (p. 162, 12.117): over `ℝ`, `Tr(u u' A) ≥ 0` for every `u` forces
  the symmetric `A` into the positive cone.
* `trace_adj_comp` (p. 164, 12.118): `Tr(μuλ')'(μuλ') = Tr u'u`.

## Not formalised

The category of motives, its tensor structure, Künneth projectors, the Tate object, the level
decomposition of p. 154, the positivity axioms of p. 160 themselves (conjectural: Weil's
positivity, the standard conjecture of Hodge type), and the passage from these linear statements to
the category.

## References

* A. Grothendieck, folder 12, pp. 6, 55, 68, 143–166 (our transcription
  `transcripts/12/batch-01`, `03`, `04`, `08`, `09`; second transcription, Book II).
* U. Jannsen, *Motives, numerical equivalence, and semi-simplicity*, Invent. Math. 107 (1992),
  for the semisimplicity of `𝓜^#` (p. 146).
-/

@[expose] public section

namespace Grothendieck.Folder12

open Function Quaternion

/-! ## Page 6: Serre's counterexample -/

/-- Page 6, the algebraic core of « contre-exemple de Serre »: a fibre functor over `ℚ` would
make the endomorphism algebra of `h¹` of a supersingular elliptic curve act on `ℚ²`; over
`𝔽̄₂` that algebra is Hamilton's `ℍ[ℚ]` (Deuring; not formalised), and there is no ring map
`ℍ[ℚ] → M₂(ℚ)`. -/
@[montpellier "12, 6"]
theorem no_ringHom_quaternion : IsEmpty (ℍ[ℚ] →+* Matrix (Fin 2) (Fin 2) ℚ) := by
  refine ⟨fun f => ?_⟩
  have hinj : Injective f := f.injective
  let g := f.toRatAlgHom.toLinearMap
  have hsurj : Surjective g := by
    rw [← LinearMap.injective_iff_surjective_of_finrank_eq_finrank]
    · exact hinj
    · simp [Quaternion.finrank_eq_four, Module.finrank_matrix]
  obtain ⟨q, hq⟩ := hsurj !![0, 1; 0, 0]
  have hq' : f q = !![0, 1; 0, 0] := hq
  have h2 : f (q * q) = 0 := by
    rw [map_mul, hq']
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hqq : q * q = 0 := hinj (by simpa using h2)
  rw [mul_self_eq_zero.mp hqq, map_zero] at hq'
  have := congrFun (congrFun hq' 0) 1
  simp at this

/-! ## Page 55: the double commutant -/

/-- Page 55: for `V` finite-dimensional over `K` and semisimple over `A` (`A = 𝒰ⁱ ⊗ ℚ_ℓ`,
semisimple « via Hodge »), a `K`-linear map commuting with every `A`-linear endomorphism of `V`
(the commutant of `A`, which is the enveloping algebra of `Π` by the second statement) is the
action of an element of `A`: the commutant of `Π` is `A`. The converse is immediate. -/
@[montpellier "12, 55"]
theorem commutant_commutant {K A V : Type*} [Field K] [Ring A] [Algebra K A] [AddCommGroup V]
    [Module K V] [Module A V] [IsScalarTower K A V] [FiniteDimensional K V]
    [IsSemisimpleModule A V] (f : V →ₗ[K] V) (hf : ∀ g : V →ₗ[A] V, ∀ v, f (g v) = g (f v)) :
    ∃ a : A, ∀ v, f v = a • v := by
  let f' : V →ₗ[Module.End A V] V :=
    { toFun := f
      map_add' := f.map_add
      map_smul' := fun g v => hf g v }
  have : Module.Finite (Module.End A V) V := Module.Finite.of_restrictScalars_finite K _ V
  obtain ⟨a, ha⟩ := Module.Finite.toModuleEnd_moduleEnd_surjective (R := A) (M := V) f'
  exact ⟨a, fun v => (LinearMap.congr_fun ha v).symm⟩

/-! ## Page 68: duality over `Ẑ` -/

section Duality

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

omit [FiniteDimensional K V] in
/-- `(F − 1)* = F* − 1`. -/
theorem dualMap_sub_one (F : V →ₗ[K] V) : (F - 1).dualMap = F.dualMap - 1 := by
  ext ξ v
  simp [LinearMap.dualMap_apply]

/-- Page 68: `H⁰(Ẑ, V) = Ker(F − 1)` and `H¹(Ẑ, V*) = Coker(F* − 1)` have the same dimension
(with `φ = F − 1`, `φ* = F* − 1`). -/
@[montpellier "12, 68"]
theorem finrank_ker_eq_finrank_coker_dual (φ : V →ₗ[K] V) :
    Module.finrank K (LinearMap.ker φ) =
      Module.finrank K (Module.Dual K V ⧸ LinearMap.range φ.dualMap) := by
  have h1 := Submodule.finrank_quotient_add_finrank (LinearMap.range φ.dualMap)
  have h2 := LinearMap.finrank_range_dualMap_eq_finrank_range φ
  have h3 := LinearMap.finrank_range_add_finrank_ker φ
  have h4 : Module.finrank K (Module.Dual K V) = Module.finrank K V := Subspace.dual_finrank_eq
  omega

/-- Page 68: `H¹(Ẑ, V) = Coker(F − 1)` and `H⁰(Ẑ, V*) = Ker(F* − 1)` have the same dimension. -/
@[montpellier "12, 68"]
theorem finrank_coker_eq_finrank_ker_dual (φ : V →ₗ[K] V) :
    Module.finrank K (V ⧸ LinearMap.range φ) =
      Module.finrank K (LinearMap.ker φ.dualMap) := by
  have h1 := Submodule.finrank_quotient_add_finrank (LinearMap.range φ)
  have h2 := LinearMap.finrank_range_dualMap_eq_finrank_range φ
  have h3 := LinearMap.finrank_range_add_finrank_ker φ.dualMap
  have h4 : Module.finrank K (Module.Dual K V) = Module.finrank K V := Subspace.dual_finrank_eq
  omega

end Duality

/-! ## Pages 143–145: the pseudo-abelian envelope -/

section Karoubi

open CategoryTheory Idempotents

/-- Pages 144–145: `X ↦ (X, id)`, `𝒱 → 𝓜^#`, is fully faithful (Mathlib's `toKaroubi`; a
morphism `(X, π) → (X', π')` there is an `f` with `π' f = f = f π`, which is the page's
« `π' f = f π` modulo the `f` with `f π = π' f = 0` »). -/
@[montpellier "12, 145"]
theorem toKaroubi_full_faithful (C : Type*) [Category C] :
    (toKaroubi C).Full ∧ (toKaroubi C).Faithful :=
  ⟨inferInstance, inferInstance⟩

/-- Page 145: for a target in which projectors have images, `T ↦ T ∘ h^#` is an equivalence
from functors on `𝓜^#` to functors on `𝒱`, with quasi-inverse `H ↦ (X, π) ↦ Im H(π)` (stated
here for all functors; the page restricts to additive ones). -/
@[montpellier "12, 145"]
theorem restriction_isEquivalence (C D : Type*) [Category C] [Category D]
    [IsIdempotentComplete D] :
    ((Functor.whiskeringLeft C (Karoubi C) D).obj (toKaroubi C)).IsEquivalence :=
  inferInstance

end Karoubi

/-! ## Page 148: `Sⁿ` as the image of an idempotent of `ℚ[𝔖ₙ]` -/

/-- Page 148: in characteristic `0` the symmetriser `(1/n!) Σ_σ σ` of `ℚ[𝔖ₙ]` is idempotent, so
`Sⁿ(M)` is the image of a projector of `M^{⊗n}` in the pseudo-abelian `𝓜` (the card is
invertible in `ℚ`; the instance is a parameter of `GroupAlgebra.average`). -/
@[montpellier "12, 148"]
theorem isIdempotentElem_symmetriser (n : ℕ)
    [Invertible (Fintype.card (Equiv.Perm (Fin n)) : ℚ)] :
    IsIdempotentElem (GroupAlgebra.average ℚ (Equiv.Perm (Fin n))) := by
  unfold IsIdempotentElem
  conv_lhs => enter [1]; rw [GroupAlgebra.average]
  rw [Algebra.smul_mul_assoc, Finset.sum_mul]
  simp only [MonoidAlgebra.of_apply, GroupAlgebra.mul_average_left, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  rw [← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, invOf_mul_self, one_smul]

/-! ## Page 146: von Neumann regularity of a semisimple ring -/

/-- In a semisimple ring every `u` has `v` with `uvu = u` and `vuv = v`. -/
theorem exists_regular {R : Type*} [Ring R] [IsSemisimpleRing R] (u : R) :
    ∃ v : R, u * v * u = u ∧ v * u * v = v := by
  obtain ⟨J, hJ⟩ := exists_isCompl (Submodule.span R {u})
  have h1 : (1 : R) ∈ Submodule.span R {u} ⊔ J := by rw [hJ.sup_eq_top]; trivial
  obtain ⟨e, he, f, hf, hef⟩ := Submodule.mem_sup.mp h1
  obtain ⟨w, rfl⟩ := Submodule.mem_span_singleton.mp he
  have huf : u * f ∈ Submodule.span R {u} ⊓ J := by
    refine ⟨?_, J.smul_mem u hf⟩
    have hf' : f = 1 - w * u := by rw [← hef, smul_eq_mul]; abel
    have : u * f = u - (u * w) • u := by
      rw [smul_eq_mul, hf']; noncomm_ring
    rw [this]
    exact Submodule.sub_mem _ (Submodule.mem_span_singleton_self u)
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self u))
  rw [hJ.inf_eq_bot, Submodule.mem_bot] at huf
  have hreg : u * w * u = u := by
    have : u = u * (w • u) + u * f := by rw [← mul_add, hef, mul_one]
    rw [huf, add_zero, smul_eq_mul] at this
    rw [mul_assoc]; exact this.symm
  refine ⟨w * u * w, ?_, ?_⟩
  · calc u * (w * u * w) * u = (u * w * u) * w * u := by noncomm_ring
      _ = u := by rw [hreg, hreg]
  · have e1 : w * u * w * u = w * u := by
      rw [show w * u * w * u = w * (u * w * u) by noncomm_ring, hreg]
    calc w * u * w * u * (w * u * w) = (w * u * w * u) * w * u * w := by noncomm_ring
      _ = w * u * w * u * w := by conv_lhs => rw [e1]
      _ = w * u * w := by conv_lhs => rw [e1]

/-- Page 146: in a semisimple ring `U`, for every `u` there is `v` with `vu = π`, `uv = ϖ`
idempotents, `πv = v`, `uπ = u`, `ϖu = u`, `vϖ = v`, and the complementary idempotents
`π' = 1 − π`, `ϖ' = 1 − ϖ` satisfy `uπ' = 0`, `ϖ'u = 0`. -/
@[montpellier "12, 146"]
theorem page_one_forty_six {R : Type*} [Ring R] [IsSemisimpleRing R] (u : R) :
    ∃ v : R, IsIdempotentElem (v * u) ∧ IsIdempotentElem (u * v) ∧
      (v * u) * v = v ∧ u * (v * u) = u ∧ (u * v) * u = u ∧ v * (u * v) = v ∧
      u * (1 - v * u) = 0 ∧ (1 - u * v) * u = 0 := by
  obtain ⟨v, h1, h2⟩ := exists_regular u
  have a1 : u * (v * u) = u := by rw [← mul_assoc, h1]
  have a2 : (u * v) * u = u := h1
  have a3 : (v * u) * v = v := h2
  have a4 : v * (u * v) = v := by rw [← mul_assoc, h2]
  refine ⟨v, ?_, ?_, a3, a1, a2, a4, ?_, ?_⟩
  · unfold IsIdempotentElem; rw [mul_assoc, a1]
  · unfold IsIdempotentElem; rw [← mul_assoc, a2]
  · rw [mul_sub, mul_one, a1, sub_self]
  · rw [sub_mul, one_mul, a2, sub_self]

/-! ## Page 156: forms, mono and epi -/

section Forms

variable {K M N : Type*} [Field K] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  [FiniteDimensional K M] [FiniteDimensional K N]

omit [FiniteDimensional K M] in
/-- Page 156: for a bilinear form `B : M × N → K`, `M → N*` is a monomorphism iff `N → M*` is an
epimorphism. -/
@[montpellier "12, 156"]
theorem injective_iff_surjective_flip (B : M →ₗ[K] N →ₗ[K] K) :
    Injective B ↔ Surjective B.flip := by
  have h : B.flip = B.dualMap ∘ₗ (Module.evalEquiv K N).toLinearMap := by
    ext n m; rfl
  rw [h, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, EquivLike.surjective_comp,
    LinearMap.dualMap_surjective_iff]

/-- Page 156, the « ? »: for `M = N`, `M → M*` is a monomorphism iff it is an epimorphism; so
nondegeneracy in the first and in the second variable agree. -/
@[montpellier "12, 156"]
theorem injective_iff_surjective_self (B : M →ₗ[K] M →ₗ[K] K) :
    Injective B ↔ Surjective B :=
  LinearMap.injective_iff_surjective_of_finrank_eq_finrank Subspace.dual_finrank_eq.symm

end Forms

/-! ## Page 157: the involutions -/

section Involutions

open Matrix

variable {K : Type*} [Field K] {l m n : Type*} [Fintype l] [Fintype m] [Fintype n]

/-- The transpose `u' = α̃⁻¹ ∘ ᵗu ∘ β̃` of `u : M → N` relative to forms with Gram matrices
`α` on `M` and `β` on `N` (p. 157). -/
noncomputable def adj [DecidableEq m] (α : Matrix m m K) (β : Matrix n n K) (u : Matrix n m K) :
    Matrix m n K :=
  α⁻¹ * uᵀ * β

/-- Page 157: `(u ± v)' = u' ± v'`. -/
@[montpellier "12, 157"]
theorem adj_add [DecidableEq m] (α : Matrix m m K) (β : Matrix n n K) (u v : Matrix n m K) :
    adj α β (u + v) = adj α β u + adj α β v := by
  simp [adj, transpose_add, Matrix.mul_add, Matrix.add_mul]

/-- Page 157: `(uv)' = v'u'`. -/
@[montpellier "12, 157"]
theorem adj_mul [DecidableEq l] [DecidableEq m] (γ : Matrix l l K) (α : Matrix m m K)
    (β : Matrix n n K) (hα : IsUnit α.det) (u : Matrix n m K) (v : Matrix m l K) :
    adj γ β (u * v) = adj γ α v * adj α β u := by
  simp only [adj, transpose_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc α, mul_nonsing_inv _ hα, Matrix.one_mul]

/-- Page 157: `1' = 1`. -/
@[montpellier "12, 157"]
theorem adj_one [DecidableEq m] (α : Matrix m m K) (hα : IsUnit α.det) : adj α α 1 = 1 := by
  simp [adj, nonsing_inv_mul _ hα]

/-- Page 157: `u'' = u` when `α` and `β` are both symmetric or both alternating
(`αᵀ = εα`, `βᵀ = εβ`, `ε² = 1`). -/
@[montpellier "12, 157"]
theorem adj_adj [DecidableEq m] [DecidableEq n] (α : Matrix m m K) (β : Matrix n n K)
    (hα : IsUnit α.det) (hβ : IsUnit β.det)
    (ε : K) (hε : ε * ε = 1) (hαt : αᵀ = ε • α) (hβt : βᵀ = ε • β) (u : Matrix n m K) :
    adj β α (adj α β u) = u := by
  have hinv : (αᵀ)⁻¹ = ε • α⁻¹ := by
    refine Matrix.inv_eq_left_inv ?_
    rw [hαt, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hε, one_smul, nonsing_inv_mul _ hα]
  simp only [adj, transpose_mul, transpose_transpose, transpose_nonsing_inv, hβt, hinv]
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, hε, one_smul, Matrix.mul_assoc]
  rw [nonsing_inv_mul _ hα, Matrix.mul_one, ← Matrix.mul_assoc, nonsing_inv_mul _ hβ,
    Matrix.one_mul]

/-- Page 157: replacing `α̃` by `α̃ ∘ A` and `β̃` by `β̃ ∘ B` changes the transpose into
`u'' = A⁻¹ u' B`. -/
@[montpellier "12, 157"]
theorem adj_change [DecidableEq m] (α : Matrix m m K) (β : Matrix n n K) (A : Matrix m m K)
    (B : Matrix n n K)
    (u : Matrix n m K) : adj (α * A) (β * B) u = A⁻¹ * adj α β u * B := by
  simp only [adj, Matrix.mul_inv_rev, Matrix.mul_assoc]

end Involutions

/-! ## Page 158: the sign and Riemann algebras -/

/-- Page 158: signs with `εᵢεⱼ = ε_{i+j}` and `ε₀ = 1` are `εᵢ = ε₁ⁱ`. -/
@[montpellier "12, 158"]
theorem sign_eq_pow (ε : ℕ → ℤˣ) (h0 : ε 0 = 1) (h : ∀ i j, ε (i + j) = ε i * ε j) (i : ℕ) :
    ε i = ε 1 ^ i := by
  induction i with
  | zero => simp [h0]
  | succ i ih => rw [h, ih, pow_succ]

/-- Page 158: a finite-dimensional `ℚ`-algebra with a map `u ↦ u'` such that `Tr(u'u) > 0` for
`u ≠ 0` (trace of left multiplication) is semisimple: « algèbres de Riemann, et par suite
semi-simples ».

The trace here is that of left multiplication on `A` and `σ` is any map, not assumed an
involution; the page's positivity (p. 160 (iii)) is a trace on `hⁱ`, a faithful representation.
The same proof works there (a nilpotent `x'x` has trace `0` in any representation), but that
version is not the one stated. -/
@[montpellier "12, 158"]
theorem isSemisimpleRing_of_trace_pos {A : Type*} [Ring A] [Algebra ℚ A] [FiniteDimensional ℚ A]
    (σ : A → A) (hpos : ∀ u : A, u ≠ 0 → 0 < LinearMap.trace ℚ A (LinearMap.mulLeft ℚ (σ u * u))) :
    IsSemisimpleRing A := by
  have : IsArtinianRing A := IsArtinianRing.of_finite ℚ A
  rw [IsArtinianRing.isSemisimpleRing_iff_jacobson, eq_bot_iff]
  intro x hx
  rw [Submodule.mem_bot]
  by_contra hne
  obtain ⟨n, hn⟩ := IsArtinianRing.isNilpotent_jacobson A
  have hmem : σ x * x ∈ Ring.jacobson A := (Ring.jacobson A).smul_mem (σ x) hx
  have hnil : IsNilpotent (σ x * x) := by
    refine ⟨n, ?_⟩
    have := Ideal.pow_mem_pow hmem n
    rw [hn, Ideal.zero_eq_bot, Submodule.mem_bot] at this
    exact this
  have hnilL : IsNilpotent (LinearMap.mulLeft ℚ (σ x * x)) := by
    obtain ⟨k, hk⟩ := hnil
    exact ⟨k, by rw [LinearMap.pow_mulLeft, hk, LinearMap.mulLeft_zero_eq_zero]⟩
  have h0 := (LinearMap.isNilpotent_trace_of_isNilpotent hnilL).eq_zero
  have := hpos x hne
  rw [h0] at this
  exact lt_irrefl _ this

/-! ## Page 162: the positive cone -/

open Matrix in
/-- Page 162: over `ℝ`, with the transpose as the involution of `End(hⁱ(X)) ⊗ ℝ`, if
`Tr(u u' A) ≥ 0` for every `u` and `A` is self-adjoint, then `A` is in the positive cone:
`vᵀ A v ≥ 0` for every `v`. The hypothesis `Aᵀ = A` (the page's self-adjoint `A`) is not used
by the proof: `Tr(v vᵀ A) = vᵀ A v` for any `A`. -/
@[montpellier "12, 162"]
theorem nonneg_quadratic_of_trace {n : Type*} [Fintype n] (A : Matrix n n ℝ)
    (hA : Aᵀ = A) (h : ∀ u : Matrix n n ℝ, 0 ≤ (u * uᵀ * A).trace) (v : n → ℝ) :
    0 ≤ v ⬝ᵥ (A *ᵥ v) := by
  classical
  rcases isEmpty_or_nonempty n with hn | ⟨⟨j0⟩⟩
  · simp [dotProduct]
  let u : Matrix n n ℝ := Matrix.of fun i j => if j = j0 then v i else 0
  have huu : u * uᵀ = vecMulVec v v := by
    ext i k
    simp [u, Matrix.mul_apply, vecMulVec_apply]
  have := h u
  rw [huu] at this
  convert this using 1
  simp only [dotProduct, mulVec, Matrix.trace, Matrix.diag, Matrix.mul_apply, vecMulVec_apply,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  have hki : A k i = A i k := by
    have := congrFun (congrFun hA i) k
    rwa [transpose_apply] at this
  rw [hki]; ring

/-! ## Page 164: forms induced on an effective motive -/

open Matrix in
/-- Page 164: for `λ : M → hⁱ(X)`, `μ : M → hⁱ(Y)` with the induced forms `φ₀ = ᵗλ φ λ`,
`ψ₀ = ᵗμ ψ μ` (`φ` symmetric and invertible, `φ₀` invertible), and `u ∈ End(M)`,
`Tr (μuλ')'(μuλ') = Tr u'u`, the transposes taken relative to the forms. -/
@[montpellier "12, 164"]
theorem trace_adj_comp {K : Type*} [Field K] {m h h' : Type*} [Fintype m] [Fintype h]
    [Fintype h'] [DecidableEq m] [DecidableEq h] (φ : Matrix h h K)
    (ψ : Matrix h' h' K) (hφ : IsUnit φ.det) (hφs : φᵀ = φ) (lam : Matrix h m K)
    (mu : Matrix h' m K) (hφ₀ : IsUnit (lamᵀ * φ * lam).det) (u : Matrix m m K) :
    (adj φ ψ (mu * u * adj (lamᵀ * φ * lam) φ lam) *
        (mu * u * adj (lamᵀ * φ * lam) φ lam)).trace =
      (adj (lamᵀ * φ * lam) (muᵀ * ψ * mu) u * u).trace := by
  set φ₀ := lamᵀ * φ * lam with hφ₀def
  have hφ₀s : φ₀ᵀ = φ₀ := by
    rw [hφ₀def, transpose_mul, transpose_mul, transpose_transpose, hφs, Matrix.mul_assoc]
  have hinvt : (φ₀⁻¹)ᵀ = φ₀⁻¹ := by rw [transpose_nonsing_inv, hφ₀s]
  have key : adj φ ψ (mu * u * adj φ₀ φ lam) * (mu * u * adj φ₀ φ lam) =
      lam * (φ₀⁻¹ * uᵀ * (muᵀ * ψ * mu) * u * φ₀⁻¹) * (lamᵀ * φ) := by
    simp only [adj, transpose_mul, transpose_transpose, hφs, hinvt, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc φ⁻¹ φ, nonsing_inv_mul _ hφ, Matrix.one_mul]
  rw [key]
  calc (lam * (φ₀⁻¹ * uᵀ * (muᵀ * ψ * mu) * u * φ₀⁻¹) * (lamᵀ * φ)).trace
      = ((lamᵀ * φ) * (lam * (φ₀⁻¹ * uᵀ * (muᵀ * ψ * mu) * u * φ₀⁻¹))).trace :=
        Matrix.trace_mul_comm _ _
    _ = (φ₀ * (φ₀⁻¹ * uᵀ * (muᵀ * ψ * mu) * u * φ₀⁻¹)).trace := by
        rw [hφ₀def]; simp only [Matrix.mul_assoc]
    _ = ((uᵀ * (muᵀ * ψ * mu) * u) * φ₀⁻¹).trace := by
        simp only [← Matrix.mul_assoc, mul_nonsing_inv _ hφ₀, Matrix.one_mul]
    _ = (adj φ₀ (muᵀ * ψ * mu) u * u).trace := by
        rw [Matrix.trace_mul_comm]; simp only [adj, Matrix.mul_assoc]

end Grothendieck.Folder12
