/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
import Grothendieck.Attr

/-!
# Folder 84: the conjugation of a quadratic algebra, and loose statements of the folder

Folder 84 of the Montpellier archive (« [Formes quadratiques] »; transcription
`transcripts/84/batch-*.fr.tex`, second transcription Book IV of an independent edition,
scan = page + 1, modernised reading `transcripts/84/84.modern.tex`). This file completes
`Grothendieck/RingTheory/Folder84.lean` on statements that file leaves out. It is standalone: the
free quadratic algebra `R[U]/(U² + bU + c)` is set up again here (`qpoly`, `QAlg`), with the same
definitions as in `Folder84.lean`.

## Main results

* Pages 17, 18, 22, in coordinates (`E = 𝒪²`, `u = [[a, b], [c, d]]`): `Qu_eq_det`
  (`Q_u(x) = x ∧ u(x)`), `Qu_eq_zero_iff` (`Q_u = 0` iff `u` scalar), `Qu_eq_iff` (the `u_a`),
  `disc_u_eq_neg` (the box `δ(u) = −δ(Q_u)`), `uQ_spec` (`Tr u_Q = β`, `N u_Q = αγ`).

* Pages 34, 35, 38: **the uniqueness of the conjugation.**
  `exists_root_iff` (p. 34): `U ↦ ū + α` (`ū = −b − U`) defines an algebra endomorphism iff
  `2α = 0` and `α(α − b) = 0`; `inducesNegId_iff`: every algebra endomorphism inducing `−id` on
  `A/𝒪·1` is of that form. The **Corollary of p. 35**, as written (the canonical involution is the
  only automorphism inducing `−id` on `A/𝒪·1` when `A` is étale at the points of characteristic
  `2`), is false: `cor35_counterexample` (`𝔽₂[U]/(U² + U) ≃ 𝔽₂ × 𝔽₂`, étale, where the identity
  also induces `−id = id`). The facsimile was viewed: the Corollary ends at
  « $A/\underline{O}.1_A$ »;
  the second transcription adds a clause « qui ne soit l'identité au voisinage d'aucun point »
  that is not on the sheet (the Proposition just above carries such a clause, partly inserted).
  Corrected forms: `eq_conj_of_two_regular` (`2` a non-zero-divisor: unique, pp. 5 and 34) and
  `eq_conj_of_local` (local ring, `b` a unit, which is étaleness at the closed point when it has
  residue characteristic `2`: an endomorphism inducing `−id` and different from the identity is
  the conjugation, the proof of pp. 34 and 38). `nb38` is the NB of p. 38 (`A = 𝒪[u]/(u²)`);
  `conj_mul_conj` the box of p. 39 in his reduction to `E = A`.
* Page 41: `norm_one_mul_inv` (on elements of norm `1`, `u ↦ u ū⁻¹` is `u ↦ u²`).
* Page 54, margin: `oub_margin_int` (`(𝒪, 16)` and `(𝒪, 4)` are not isomorphic over `ℤ`);
  `oub_iso_of_two_unit`: they are when `2` is invertible (the « même si 2 inv. » of the page is a
  reading to check, see the register).
* Pages 56–57: `root_add_iff_char2` (in characteristic `2` the roots of `x² + Tx + N` form a torsor
  under the kernel of `u ↦ u² + Tu`).
* Page 63: `box63_slip`, the boxed `c = c₁δ₂ + c₂δ₁ + 4c₁c₁` (both transcriptions) is not the
  same as its own right side `b₂²c₁ + b₁²c₂ − 4c₁c₂`; `box63_corrected` with `4c₁c₂`.
* Page 91: `disc_prod_isUnit_iff`, « $X_1 \wedge X_2$ est étale ssi $X_1$ et $X_2$ le sont »
  (facsimile viewed; our transcription reads « ssi $X_1 \star X_2$ l'est », to revise).
* Pages 98–102 and 171: `prodMap`, the algebra map `A → A₁ ⊗ A₂`, `𝒰 ↦ 2U₁U₂ + b₁U₂ + b₂U₁`;
  `prodMap_not_injective`, the exception of the margin of p. 171 (« injectif sauf si car. 2 et
  $b_1 = b_2 = 0$ »): over `𝔽₂` with `b₁ = b₂ = 0` the map kills `𝒰`. A faithfully flat map is
  injective, so this is also where « $X_1 \times X_2 \to X_1 \wedge X_2$ est fid. plat, sauf … »
  of p. 91 needs its exception.
* Pages 107 and 109: `conj_mul_iff`, condition (2) of a quasi-quadratic algebra.
* Pages 113–114: `norms_page114`, `n₁(N₁(x)) = x₀x₁x₂x₃` and `N₁N₂N₃ = x²·x₀x₁x₂x₃`.
* Page 119: the Lemma with b) as written (`k → Γ(X_J, 𝒪) ≃ k^J` injective, always true) is
  false, `lemma119_literal_false`; with b) on the ring of `𝒳`, as his proof uses it,
  `lemma119_corrected` (closed subschemes of `X_J` as families of ideals).

What Mathlib lacks for the rest of the folder: quadratic algebras over a scheme or a ringed topos,
similarity structures and `Quad(E)`, Azumaya algebras with reduced norm, norms of invertible
modules along finite locally free morphisms, torsors under group schemes (`μ₂`, `𝒰_A`, `G_T`),
fpqc sheaves. Proving these statements says only that they hold as stated; whether they stand in
the literature is another question.
-/

@[expose] public section

namespace Grothendieck.Folder84Conjugation

open Polynomial

section Conjugation

variable {R : Type*} [CommRing R]

/-- The polynomial `U² + bU + c`. -/
noncomputable def qpoly (b c : R) : R[X] := X ^ 2 + C b * X + C c

lemma qpoly_monic (b c : R) : (qpoly b c).Monic := by
  unfold qpoly; monicity!

lemma qpoly_natDegree [Nontrivial R] (b c : R) : (qpoly b c).natDegree = 2 := by
  unfold qpoly; compute_degree!

lemma qpoly_eval₂ {S : Type*} [CommRing S] (f : R →+* S) (x : S) (b c : R) :
    (qpoly b c).eval₂ f x = x ^ 2 + f b * x + f c := by
  simp [qpoly]

/-- The quadratic algebra `R[U]/(U² + bU + c)`. -/
abbrev QAlg (b c : R) := AdjoinRoot (qpoly b c)

/-- The generator `U` of `QAlg b c`. -/
noncomputable abbrev U (b c : R) : QAlg b c := AdjoinRoot.root (qpoly b c)

lemma root_sq (b c : R) :
    U b c ^ 2 + algebraMap R (QAlg b c) b * U b c + algebraMap R (QAlg b c) c = 0 := by
  have : AdjoinRoot.mk (qpoly b c) (X ^ 2 + C b * X + C c) = 0 := AdjoinRoot.mk_self
  simpa using this

/-- `(1, U)` is free in `R[U]/(U² + bU + c)`. -/
lemma coords_zero {b c a e : R}
    (h : algebraMap R (QAlg b c) a + algebraMap R (QAlg b c) e * U b c = 0) :
    a = 0 ∧ e = 0 := by
  have hm : AdjoinRoot.mk (qpoly b c) (C e * X + C a) = 0 := by
    rw [← h]; simp [add_comm]
  rw [AdjoinRoot.mk_eq_zero] at hm
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  by_cases hp : C e * X + C a = 0
  · exact ⟨by simpa using congrArg (·.coeff 0) hp,
      by simpa using congrArg (·.coeff 1) hp⟩
  · refine absurd hm ((qpoly_monic b c).not_dvd_of_natDegree_lt hp ?_)
    rw [qpoly_natDegree]
    exact lt_of_le_of_lt natDegree_linear_le (by norm_num)

/-- The computation of page 34: `y = ū + α = (α − b) − U` satisfies
`y² + by + c = α(α − b) − 2αU`. -/
lemma conj_poly (b c α : R) :
    (algebraMap R (QAlg b c) (α - b) - U b c) ^ 2
        + algebraMap R (QAlg b c) b * (algebraMap R (QAlg b c) (α - b) - U b c)
        + algebraMap R (QAlg b c) c
      = algebraMap R (QAlg b c) (α * (α - b)) + algebraMap R (QAlg b c) (-(2 * α)) * U b c := by
  have r := root_sq b c
  simp only [map_mul, map_sub, map_neg, map_ofNat]
  linear_combination r

/-- **Page 34.** `ū + α` (with `ū = −b − U`) is a root of `U² + bU + c` iff
`2α = 0` and `α(α − b) = 0` (« en termes de α, les conditions s'écrivent »). -/
@[montpellier "84, 34"]
theorem conj_root_iff (b c α : R) :
    (algebraMap R (QAlg b c) (α - b) - U b c) ^ 2
        + algebraMap R (QAlg b c) b * (algebraMap R (QAlg b c) (α - b) - U b c)
        + algebraMap R (QAlg b c) c = 0 ↔
      2 * α = 0 ∧ α * (α - b) = 0 := by
  rw [conj_poly]
  constructor
  · intro h
    obtain ⟨h0, h1⟩ := coords_zero h
    exact ⟨by linear_combination -h1, h0⟩
  · rintro ⟨h1, h0⟩
    rw [h0, show -(2 * α) = 0 by linear_combination -h1]
    simp only [map_zero, zero_mul, add_zero]

/-- The canonical involution `σ : U ↦ ū = −b − U` (page 36: `σ(u) = Tr(u) − u`). -/
noncomputable def conj (b c : R) : QAlg b c →ₐ[R] QAlg b c :=
  AdjoinRoot.liftAlgHom _ (Algebra.ofId R _) (algebraMap R (QAlg b c) (0 - b) - U b c) (by
    change (qpoly b c).eval₂ (algebraMap R (QAlg b c)) _ = 0
    rw [qpoly_eval₂]
    exact (conj_root_iff b c 0).2 ⟨by ring, by ring⟩)

lemma conj_U (b c : R) : conj b c (U b c) = algebraMap R (QAlg b c) (0 - b) - U b c :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

lemma conj_conj (b c : R) (y : QAlg b c) : conj b c (conj b c y) = y := by
  have h : (conj b c).comp (conj b c) = AlgHom.id R _ := by
    apply AdjoinRoot.algHom_ext
    rw [AlgHom.comp_apply, conj_U, map_sub, AlgHom.commutes, conj_U, AlgHom.id_apply]
    ring
  exact AlgHom.congr_fun h y

/-- **The box of page 39**, after his reduction to `E = A`, `D = 𝒪·1`: `σ μ_u σ⁻¹ = μ_ū`,
that is `\overline{u x̄} = ū x`. -/
@[montpellier "84, 39"]
theorem conj_mul_conj (b c : R) (u x : QAlg b c) :
    conj b c (u * conj b c x) = conj b c u * x := by
  rw [map_mul, conj_conj]

/-- An endomorphism *induces `−id` on `A/𝒪·1`*: `θ(U) = −U + a` for some `a ∈ 𝒪`. -/
def InducesNegId {b c : R} (φ : QAlg b c →ₐ[R] QAlg b c) : Prop :=
  ∃ a : R, φ (U b c) = -U b c + algebraMap R (QAlg b c) a

lemma inducesNegId_conj (b c : R) : InducesNegId (conj b c) :=
  ⟨-b, by rw [conj_U, zero_sub]; ring⟩

/-- **Page 34, the endomorphisms inducing `−id` on `A/𝒪·1`.** Every algebra endomorphism `θ`
with `θ(U) ≡ −U` mod `𝒪` is `U ↦ ū + α` with `2α = 0` and `α(α − b) = 0`. -/
@[montpellier "84, 34"]
theorem inducesNegId_iff {b c : R} (φ : QAlg b c →ₐ[R] QAlg b c) :
    InducesNegId φ ↔ ∃ α : R, 2 * α = 0 ∧ α * (α - b) = 0 ∧
      φ (U b c) = algebraMap R (QAlg b c) (α - b) - U b c := by
  constructor
  · rintro ⟨a, ha⟩
    have h := congrArg φ (root_sq b c)
    simp only [map_add, map_mul, map_pow, AlgHom.commutes, map_zero, ha] at h
    have hr : (algebraMap R (QAlg b c) (a + b - b) - U b c) ^ 2
        + algebraMap R (QAlg b c) b * (algebraMap R (QAlg b c) (a + b - b) - U b c)
        + algebraMap R (QAlg b c) c = 0 := by
      rw [add_sub_cancel_right]; linear_combination h
    obtain ⟨h1, h0⟩ := (conj_root_iff b c (a + b)).1 hr
    exact ⟨a + b, h1, h0, by rw [ha, add_sub_cancel_right]; ring⟩
  · rintro ⟨α, -, -, h⟩
    exact ⟨α - b, by rw [h]; ring⟩

/-- **Page 34, existence.** There is an algebra endomorphism with `U ↦ ū + α` iff
`2α = 0` and `α(α − b) = 0`. -/
@[montpellier "84, 34"]
theorem exists_root_iff (b c α : R) :
    (∃ φ : QAlg b c →ₐ[R] QAlg b c, φ (U b c) = algebraMap R (QAlg b c) (α - b) - U b c) ↔
      2 * α = 0 ∧ α * (α - b) = 0 := by
  constructor
  · rintro ⟨φ, hφ⟩
    have h := congrArg φ (root_sq b c)
    simp only [map_add, map_mul, map_pow, AlgHom.commutes, map_zero, hφ] at h
    exact (conj_root_iff b c α).1 h
  · intro h
    refine ⟨AdjoinRoot.liftAlgHom _ (Algebra.ofId R _)
      (algebraMap R (QAlg b c) (α - b) - U b c) ?_, AdjoinRoot.liftAlgHom_root _ _ _ _⟩
    change (qpoly b c).eval₂ (algebraMap R (QAlg b c)) _ = 0
    rw [qpoly_eval₂]
    exact (conj_root_iff b c α).2 h

/-- **Page 5 (« $\alpha = 0$ si $2$ inv. ») and page 34 off `X₀`.** If `2` is a
non-zero-divisor, the conjugation is the only algebra endomorphism inducing `−id` on `A/𝒪·1`,
with no étaleness hypothesis. -/
@[montpellier "84, 5, 34"]
theorem eq_conj_of_two_regular (h2 : ∀ x : R, 2 * x = 0 → x = 0) {b c : R}
    {φ : QAlg b c →ₐ[R] QAlg b c} (hφ : InducesNegId φ) : φ = conj b c := by
  obtain ⟨α, h1, -, hU⟩ := (inducesNegId_iff φ).1 hφ
  apply AdjoinRoot.algHom_ext
  rw [hU, conj_U, h2 α h1]

/-- **The Corollary of page 35, as written, is false.** Over `𝔽₂`, `A = 𝔽₂[U]/(U² + U)`
(`𝔽₂ × 𝔽₂`) is étale (`δ = 1`), the canonical involution and the identity both induce
`−id = id` on `A/𝔽₂`, and they differ. -/
@[montpellier "84, 35"]
theorem cor35_counterexample :
    IsUnit ((1 : ZMod 2) ^ 2 - 4 * 0) ∧
      InducesNegId (AlgHom.id (ZMod 2) (QAlg (1 : ZMod 2) 0)) ∧
      InducesNegId (conj (1 : ZMod 2) 0) ∧
      AlgHom.id (ZMod 2) (QAlg (1 : ZMod 2) 0) ≠ conj 1 0 := by
  have h2 : (2 : QAlg (1 : ZMod 2) 0) = 0 := by
    rw [← map_ofNat (algebraMap (ZMod 2) (QAlg (1 : ZMod 2) 0)) 2,
      show (OfNat.ofNat 2 : ZMod 2) = 0 from rfl, map_zero]
  refine ⟨by rw [show ((1 : ZMod 2) ^ 2 - 4 * 0) = 1 by decide]; exact isUnit_one,
    ⟨0, ?_⟩, inducesNegId_conj _ _, ?_⟩
  · rw [AlgHom.id_apply, map_zero, add_zero]
    linear_combination U (1 : ZMod 2) 0 * h2
  · intro h
    have e := congrArg (fun f => f (U (1 : ZMod 2) 0)) h
    simp only [AlgHom.id_apply, conj_U] at e
    have hz : algebraMap (ZMod 2) (QAlg (1 : ZMod 2) 0) (-(0 - 1))
        + algebraMap (ZMod 2) (QAlg (1 : ZMod 2) 0) 2 * U (1 : ZMod 2) 0 = 0 := by
      simp only [map_neg, map_ofNat]
      linear_combination e
    exact absurd (coords_zero hz).1 (by decide)

/-- **The Corollary of page 35, corrected (the proof of pages 34 and 38).** Over a local ring,
with `b` a unit (étaleness at the closed point when its residue characteristic is `2`), an
algebra endomorphism that induces `−id` on `A/𝒪·1` and is not the identity is the conjugation.
The identity occurs only when `2 = 0`. -/
@[montpellier "84, 34, 38"]
theorem eq_conj_of_local [IsLocalRing R] {b c : R} (hb : IsUnit b)
    {φ : QAlg b c →ₐ[R] QAlg b c} (hφ : InducesNegId φ) (hne : φ ≠ AlgHom.id R _) :
    φ = conj b c := by
  obtain ⟨α, h1, h0, hU⟩ := (inducesNegId_iff φ).1 hφ
  by_cases hα : IsUnit α
  · exfalso
    apply hne
    have hαb : α - b = 0 := hα.mul_right_eq_zero.1 h0
    have h2 : (2 : R) = 0 := by
      have : 2 * b = 0 := by rw [← sub_eq_zero.1 hαb]; exact h1
      exact hb.mul_left_eq_zero.1 this
    have h2A : (2 : QAlg b c) = 0 := by
      rw [← map_ofNat (algebraMap R (QAlg b c)) 2, h2, map_zero]
    apply AdjoinRoot.algHom_ext
    rw [hU, hαb, AlgHom.id_apply, map_zero]
    linear_combination -(U b c) * h2A
  · have hαb : IsUnit (α - b) := by
      by_contra h
      have hn : α + -(α - b) ∈ nonunits R :=
        IsLocalRing.nonunits_add hα (fun hu => h (by simpa using hu.neg))
      exact hn (by rw [show α + -(α - b) = b by ring]; exact hb)
    have hα0 : α = 0 := hαb.mul_left_eq_zero.1 h0
    apply AdjoinRoot.algHom_ext
    rw [hU, conj_U, hα0]

/-- **The NB of page 38**, `A = 𝒪[u]/(u²)`: `u ↦ λu + α` is a root of `u² = 0` iff
`2λα = 0` and `α² = 0` (for `λ` a unit, `2α = 0` and `α² = 0`). -/
@[montpellier "84, 38"]
theorem nb38 (l α : R) :
    (algebraMap R (QAlg (0 : R) 0) l * U 0 0 + algebraMap R (QAlg (0 : R) 0) α) ^ 2 = 0 ↔
      2 * l * α = 0 ∧ α ^ 2 = 0 := by
  have r := root_sq (0 : R) 0
  have key : (algebraMap R (QAlg (0 : R) 0) l * U 0 0 + algebraMap R (QAlg (0 : R) 0) α) ^ 2
      = algebraMap R (QAlg (0 : R) 0) (α ^ 2)
        + algebraMap R (QAlg (0 : R) 0) (2 * l * α) * U 0 0 := by
    simp only [map_zero, map_mul, map_pow, map_ofNat] at r ⊢
    linear_combination (algebraMap R (QAlg (0 : R) 0) l) ^ 2 * r
  rw [key]
  constructor
  · intro h
    obtain ⟨h0, h1⟩ := coords_zero h
    exact ⟨h1, h0⟩
  · rintro ⟨h1, h0⟩
    rw [h1, h0]
    simp only [map_zero, zero_mul, add_zero]

end Conjugation

section Rank2

variable {R : Type*} [CommRing R]

/-- The form `Q_u(λ, μ) = cλ² + (d − a)λμ − bμ²` of the NB of page 17, for
`u = [[a, b], [c, d]]` acting on `E = 𝒪²`. -/
def Qu (a b c d l m : R) : R := c * l ^ 2 + (d - a) * l * m - b * m ^ 2

/-- **Page 17.** `Q_u(x) = x ∧ u(x)`, the determinant of `(x, u x)`: the sign of his coordinates
(the box writes `u(x) ∧ x`, « il faut vérifier le signe »). -/
@[montpellier "84, 17"]
theorem Qu_eq_det (a b c d l m : R) :
    Qu a b c d l m = Matrix.det !![l, a * l + b * m; m, c * l + d * m] := by
  rw [Matrix.det_fin_two_of]
  unfold Qu
  ring

/-- **Page 17.** `Q_u = 0` iff `u` is a scalar. -/
@[montpellier "84, 17"]
theorem Qu_eq_zero_iff (a b c d : R) :
    (∀ l m, Qu a b c d l m = 0) ↔ b = 0 ∧ c = 0 ∧ d = a := by
  constructor
  · intro h
    have h1 := h 1 0
    have h2 := h 0 1
    have h3 := h 1 1
    unfold Qu at h1 h2 h3
    exact ⟨by linear_combination -h2, by linear_combination h1,
      by linear_combination h3 - h1 - h2⟩
  · rintro ⟨rfl, rfl, rfl⟩ l m
    unfold Qu
    ring

/-- **Page 17.** The `u` with `Q_u = Q`, `Q = αλ² + βλμ + γμ²`, are the
`u_a = [[a, −γ], [α, a + β]]`. -/
@[montpellier "84, 17"]
theorem Qu_eq_iff (a b c d α β γ : R) :
    (∀ l m, Qu a b c d l m = α * l ^ 2 + β * l * m + γ * m ^ 2) ↔
      b = -γ ∧ c = α ∧ d = a + β := by
  constructor
  · intro h
    have h1 := h 1 0
    have h2 := h 0 1
    have h3 := h 1 1
    unfold Qu at h1 h2 h3
    exact ⟨by linear_combination -h2, by linear_combination h1,
      by linear_combination h3 - h1 - h2⟩
  · rintro ⟨rfl, rfl, rfl⟩ l m
    unfold Qu
    ring

/-- **The box of page 18**: `δ(u) = (Tr u)² − 4N(u) = −δ(Q_u)`, where `δ(Q)` is the determinant
of the polar form, `[[2α, β], [β, 2γ]]` for `Q = αλ² + βλμ + γμ²` (« attention au signe »). -/
@[montpellier "84, 18"]
theorem disc_u_eq_neg (a b c d : R) :
    Matrix.trace !![a, b; c, d] ^ 2 - 4 * Matrix.det !![a, b; c, d]
      = -Matrix.det !![2 * c, d - a; d - a, 2 * -b] := by
  rw [Matrix.trace_fin_two_of, Matrix.det_fin_two_of, Matrix.det_fin_two_of]
  ring

/-- **Page 22 (2.6).** `u_Q = [[0, −γ], [α, β]]` has trace `β` and determinant `αγ`, and
`Q_{u_Q} = Q`. -/
@[montpellier "84, 22"]
theorem uQ_spec (α β γ : R) :
    Matrix.trace !![0, -γ; α, β] = β ∧ Matrix.det !![0, -γ; α, β] = α * γ ∧
      ∀ l m, Qu 0 (-γ) α β l m = α * l ^ 2 + β * l * m + γ * m ^ 2 := by
  refine ⟨by rw [Matrix.trace_fin_two_of]; ring, by rw [Matrix.det_fin_two_of]; ring,
    fun l m => ?_⟩
  unfold Qu
  ring

end Rank2

section Loose

/-- **Page 41.** On the elements of norm `1` (`u ū = 1`), `u ↦ u ū⁻¹` is `u ↦ u²`. -/
@[montpellier "84, 41"]
theorem norm_one_mul_inv {A : Type*} [CommRing A] {u ub w : A} (hN : u * ub = 1)
    (hw : w * ub = 1) : u * w = u ^ 2 := by
  linear_combination u * (-w * hN + u * hw)

/-- **Page 54, margin.** Over `ℤ`, `(𝒪, 16θθ')` and `(𝒪, 4θθ')` with `θ = θ' = 1` are not
isomorphic: an isomorphism is a unit `u` with `u² · 4 = 16`. -/
@[montpellier "84, 54"]
theorem oub_margin_int : ¬ ∃ u : ℤˣ, (u : ℤ) ^ 2 * 4 = 16 := by
  rintro ⟨u, hu⟩
  rcases Int.units_eq_one_or u with h | h <;> rw [h] at hu <;> norm_num at hu

/-- When `2` is invertible, `(L, 4θ)` and `(L, 16θ)` are isomorphic, by multiplication by `2`. -/
theorem oub_iso_of_two_unit {R : Type*} [CommRing R] (h : IsUnit (2 : R)) (θ : R) :
    ∃ u : Rˣ, (u : R) ^ 2 * (4 * θ) = 16 * θ :=
  ⟨h.unit, by rw [IsUnit.unit_spec]; ring⟩

/-- **Pages 56 and 57, in characteristic `2`.** If `x` is a root of `Q = x² + Tx + N`, then
`x + u` is a root iff `u² + Tu = 0`: the roots form a torsor under the kernel `G_T` of
`f_T(u) = u² + Tu` (with `L = 𝒪`). -/
@[montpellier "84, 56, 57"]
theorem root_add_iff_char2 {A : Type*} [CommRing A] (h2 : (2 : A) = 0) {T N x : A}
    (hx : x ^ 2 + T * x + N = 0) (u : A) :
    (x + u) ^ 2 + T * (x + u) + N = 0 ↔ u ^ 2 + T * u = 0 := by
  constructor
  · intro h; linear_combination h - hx - x * u * h2
  · intro h; linear_combination h + hx + x * u * h2

/-- **The box of page 63, as written** (« $4c_1c_1$ », both transcriptions):
`c₁δ₂ + c₂δ₁ + 4c₁c₁` is not `b₂²c₁ + b₁²c₂ − 4c₁c₂` (`c₁ = 1`, the rest `0`). -/
@[montpellier "84, 63"]
theorem box63_slip : ¬ ∀ b₁ c₁ b₂ c₂ : ℤ,
    c₁ * (b₂ ^ 2 - 4 * c₂) + c₂ * (b₁ ^ 2 - 4 * c₁) + 4 * c₁ * c₁
      = b₂ ^ 2 * c₁ + b₁ ^ 2 * c₂ - 4 * c₁ * c₂ := fun h => by
  have := h 0 1 0 0
  norm_num at this

/-- The box of page 63 with `4c₁c₂`, as the computation above it gives. -/
theorem box63_corrected {R : Type*} [CommRing R] (b₁ c₁ b₂ c₂ : R) :
    c₁ * (b₂ ^ 2 - 4 * c₂) + c₂ * (b₁ ^ 2 - 4 * c₁) + 4 * c₁ * c₂
      = b₂ ^ 2 * c₁ + b₁ ^ 2 * c₂ - 4 * c₁ * c₂ := by
  ring

/-- **Page 91** (« $X_1 \wedge X_2$ est étale ssi $X_1$ et $X_2$ le sont »): the discriminant
`δ = (b₁b₂)² − 4c` of the product is a unit iff `δ₁` and `δ₂` are. -/
@[montpellier "84, 91"]
theorem disc_prod_isUnit_iff {R : Type*} [CommRing R] (b₁ c₁ b₂ c₂ : R) :
    IsUnit ((b₁ * b₂) ^ 2 - 4 * (c₁ * b₂ ^ 2 + c₂ * b₁ ^ 2 - 4 * c₁ * c₂)) ↔
      IsUnit (b₁ ^ 2 - 4 * c₁) ∧ IsUnit (b₂ ^ 2 - 4 * c₂) := by
  rw [show (b₁ * b₂) ^ 2 - 4 * (c₁ * b₂ ^ 2 + c₂ * b₁ ^ 2 - 4 * c₁ * c₂)
      = (b₁ ^ 2 - 4 * c₁) * (b₂ ^ 2 - 4 * c₂) by ring]
  exact IsUnit.mul_iff

/-- **Pages 107 and 109, condition (2).** With `x̄ = τ(x) − x`, `σ` is multiplicative at `x, y`
iff `2xy = (τ(xy) − τ(x)τ(y)) + τ(y)x + τ(x)y`. -/
@[montpellier "84, 107, 109"]
theorem conj_mul_iff {A : Type*} [CommRing A] (τ : A → A) (x y : A) :
    τ (x * y) - x * y = (τ x - x) * (τ y - y) ↔
      2 * x * y = (τ (x * y) - τ x * τ y) + τ y * x + τ x * y := by
  constructor <;> intro h <;> linear_combination -h

/-- **Pages 113 and 114.** For commuting involutive ring automorphisms `σ₁`, `σ₂` of `A`,
`σ₃ = σ₁σ₂`, `xᵢ = σᵢ(x)` and `Nᵢ(x) = x xᵢ`: `N₁(x) · σ₂(N₁(x)) = x₀x₁x₂x₃` and
`N₁(x)N₂(x)N₃(x) = x² · x₀x₁x₂x₃`. -/
@[montpellier "84, 114"]
theorem norms_page114 {A : Type*} [CommRing A] (σ₁ σ₂ : A →+* A)
    (hc : ∀ y, σ₂ (σ₁ y) = σ₁ (σ₂ y)) (x : A) :
    x * σ₁ x * σ₂ (x * σ₁ x) = x * σ₁ x * σ₂ x * σ₁ (σ₂ x) ∧
      (x * σ₁ x) * (x * σ₂ x) * (x * σ₁ (σ₂ x))
        = x ^ 2 * (x * σ₁ x * σ₂ x * σ₁ (σ₂ x)) := by
  refine ⟨?_, by ring⟩
  rw [map_mul, hc]
  ring

/-- The Lemma of page 119 with b) as written: `Γ` transitive on `J`, `𝒳 ⊂ X_J` closed and
stable (a family of ideals `I j` of `k`, invariant), and `k → Γ(X_J, 𝒪) ≃ k^J` injective;
conclusion `𝒳 = X_J`. -/
def Lemma119Literal (k Γ J : Type*) [CommRing k] [Group Γ] [MulAction Γ J] : Prop :=
  MulAction.IsPretransitive Γ J → ∀ I : J → Ideal k, (∀ (g : Γ) (j : J), I (g • j) = I j) →
    Function.Injective (algebraMap k (J → k)) → ∀ j, I j = ⊥

/-- **The Lemma of page 119, as written, is false**: b) on `X_J` always holds (`J` non-empty),
and the empty subscheme (`I j = 𝒪` for all `j`) is stable. -/
@[montpellier "84, 119"]
theorem lemma119_literal_false : ¬ Lemma119Literal ℤ ℤˣ ℤˣ := by
  intro h
  have hinj : Function.Injective (algebraMap ℤ (ℤˣ → ℤ)) := fun a a' e => by
    simpa using congrFun e 1
  have := h inferInstance (fun _ => ⊤) (fun _ _ => rfl) hinj 1
  exact top_ne_bot this

/-- The Lemma of page 119 with b) on the ring of `𝒳`, `k → ∏ k/I j` injective, as his proof
(p. 120) uses it: then `𝒳 = X_J`. -/
theorem lemma119_corrected {k Γ J : Type*} [CommRing k] [Group Γ] [MulAction Γ J]
    [MulAction.IsPretransitive Γ J] (I : J → Ideal k) (hI : ∀ (g : Γ) (j : J), I (g • j) = I j)
    (hinj : ∀ a : k, (∀ j, a ∈ I j) → a = 0) (j : J) : I j = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun a ha => hinj a fun j' => ?_
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq Γ j j'
  rwa [hI]

end Loose

section Product

variable {R : Type*} [CommRing R]

open TensorProduct

/-- The element `i(𝒰) = 2U₁U₂ + b₁U₂ + b₂U₁` of `A₁ ⊗ A₂`. -/
noncomputable def iU (b₁ c₁ b₂ c₂ : R) : QAlg b₁ c₁ ⊗[R] QAlg b₂ c₂ :=
  2 * Algebra.TensorProduct.includeLeft (S := R) (U b₁ c₁)
      * Algebra.TensorProduct.includeRight (U b₂ c₂)
    + algebraMap R _ b₁ * Algebra.TensorProduct.includeRight (U b₂ c₂)
    + algebraMap R _ b₂ * Algebra.TensorProduct.includeLeft (S := R) (U b₁ c₁)

/-- **Pages 98 to 102**: the algebra map `A = R[𝒰]/(𝒰² + b𝒰 + c) → A₁ ⊗ A₂`,
`𝒰 ↦ 2U₁U₂ + b₁U₂ + b₂U₁`, `b = b₁b₂`, `c = c₁b₂² + c₂b₁² − 4c₁c₂`. -/
noncomputable def prodMap (b₁ c₁ b₂ c₂ : R) :
    QAlg (b₁ * b₂) (c₁ * b₂ ^ 2 + c₂ * b₁ ^ 2 - 4 * c₁ * c₂) →ₐ[R]
      QAlg b₁ c₁ ⊗[R] QAlg b₂ c₂ :=
  AdjoinRoot.liftAlgHom _ (Algebra.ofId R _) (iU b₁ c₁ b₂ c₂) (by
    change (qpoly _ _).eval₂ (algebraMap R (QAlg b₁ c₁ ⊗[R] QAlg b₂ c₂)) _ = 0
    rw [qpoly_eval₂]
    have h₁ := congrArg (Algebra.TensorProduct.includeLeft (R := R) (S := R)
      (A := QAlg b₁ c₁) (B := QAlg b₂ c₂)) (root_sq b₁ c₁)
    have h₂ := congrArg (Algebra.TensorProduct.includeRight (R := R)
      (A := QAlg b₁ c₁) (B := QAlg b₂ c₂)) (root_sq b₂ c₂)
    simp only [map_add, map_mul, map_pow, AlgHom.commutes, map_zero] at h₁ h₂
    simp only [iU, map_add, map_mul, map_sub, map_pow, map_ofNat]
    set u₁ := Algebra.TensorProduct.includeLeft (R := R) (S := R)
      (A := QAlg b₁ c₁) (B := QAlg b₂ c₂) (U b₁ c₁)
    set u₂ := Algebra.TensorProduct.includeRight (R := R)
      (A := QAlg b₁ c₁) (B := QAlg b₂ c₂) (U b₂ c₂)
    set B₁ := algebraMap R (QAlg b₁ c₁ ⊗[R] QAlg b₂ c₂) b₁
    set B₂ := algebraMap R (QAlg b₁ c₁ ⊗[R] QAlg b₂ c₂) b₂
    set C₁ := algebraMap R (QAlg b₁ c₁ ⊗[R] QAlg b₂ c₂) c₁
    set C₂ := algebraMap R (QAlg b₁ c₁ ⊗[R] QAlg b₂ c₂) c₂
    linear_combination (B₂ ^ 2 + 4 * (u₂ ^ 2 + B₂ * u₂ + C₂) - 4 * C₂) * h₁
      + (B₁ ^ 2 - 4 * C₁) * h₂)

lemma prodMap_U (b₁ c₁ b₂ c₂ : R) :
    prodMap b₁ c₁ b₂ c₂ (U _ _) = iU b₁ c₁ b₂ c₂ :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

/-- **The margin of page 171** (« injectif sauf si car. 2 et $b_1 = b_2 = 0$ »): over `𝔽₂`
with `b₁ = b₂ = 0`, `A → A₁ ⊗ A₂` sends `𝒰 ≠ 0` to `0`. -/
@[montpellier "84, 171"]
theorem prodMap_not_injective : ¬ Function.Injective (prodMap (0 : ZMod 2) 0 0 0) := by
  intro h
  have h2 : (2 : QAlg (0 : ZMod 2) 0 ⊗[ZMod 2] QAlg (0 : ZMod 2) 0) = 0 := by
    rw [← map_ofNat (algebraMap (ZMod 2) (QAlg (0 : ZMod 2) 0 ⊗[ZMod 2] QAlg (0 : ZMod 2) 0)) 2,
      show (OfNat.ofNat 2 : ZMod 2) = 0 from rfl, map_zero]
  have e : prodMap (0 : ZMod 2) 0 0 0 (U _ _) = prodMap (0 : ZMod 2) 0 0 0 0 := by
    rw [map_zero, prodMap_U, iU, h2, map_zero]
    simp only [zero_mul, add_zero]
  have hU := h e
  have hz : algebraMap (ZMod 2) (QAlg ((0 : ZMod 2) * 0) (0 * 0 ^ 2 + 0 * 0 ^ 2 - 4 * 0 * 0)) 0
      + algebraMap (ZMod 2) _ 1 * U _ _ = 0 := by
    simp only [hU, map_zero, mul_zero, zero_add]
  exact absurd (coords_zero hz).2 (by decide)

end Product

end Grothendieck.Folder84Conjugation
