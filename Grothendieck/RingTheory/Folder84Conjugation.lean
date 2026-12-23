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
  of p. 91 needs its exception. The margin itself: `prodMap_injective_iff_field` (over a field,
  injective unless `2 = 0` and `b₁ = b₂ = 0`), from `prodMap_injective_iff` (over any ring,
  injective iff no `μ ≠ 0` is killed by `2`, `b₁`, `b₂`; the image of `λ + μ𝒰` has coordinates
  `(λ, μb₂, μb₁, 2μ)`, `prodMap_coords`).
* Page 104, Proposition 1), in coordinates (`Aᵢ` free on `(1, Uᵢ)`, a nonzero ring): the trace
  `relTrace : A₁ ⊗ A₂ → A`, given on the basis, with `i(Tr ξ) = ξ + ξ̄`, `ξ̄ = (σ₁ ⊗ σ₂)(ξ)`
  (`relTrace_spec`), unique when `i` is injective (`relTrace_unique`), and the margin
  `Tr(i(η)) = 2η` (`relTrace_prodMap`); the trace is `A`-linear, `Tr(i(η)ξ) = ηTr(ξ)`
  (`relTrace_prodMap_mul`); the NB of the margin, `Tr(ξ̄) = Tr(ξ)` (`relTrace_barT`) and
  `Tr((σ₁ ⊗ id)ξ) = Tr((id ⊗ σ₂)ξ) = Tr(ξ)‾` (`relTrace_sig1`, `relTrace_sig2`). His construction
  from the extension is not formalised.
* Pages 104–106, Proposition 2), in coordinates: the norm `relNorm = N_{A₁⊗A₂/A}`, a quadratic
  map `A₁ ⊗ A₂ → A` with a) `N(x₁ ⊗ x₂) = N_{A₁}(x₁)N_{A₂}(x₂)` (`relNorm_tmul`) and
  b) `φ_N(ξ, η) = Tr(ξη̄)` (`polar_relNorm`), the only one (`relNorm_unique`); then
  `i(N(ξ)) = ξξ̄` (`prodMap_relNorm`), `N(σ₁ξ) = N(σ₂ξ) = N(ξ)‾` (`relNorm_sig1`,
  `relNorm_sig2`), `N(ξ̄) = N(ξ)` (`relNorm_barT`), the margin `N(i(η)) = η²`
  (`relNorm_prodMap`), and the two transitivity formulas `N_{A/𝒪} ∘ N_{A₁⊗A₂/A} = N_{A₁⊗A₂/𝒪}`
  (`norm_relNorm`) and `Tr_{A/𝒪} ∘ Tr_{A₁⊗A₂/A} = Tr_{A₁⊗A₂/𝒪}` (`trace_relTrace`). The page
  defines `N` by a) and b); here it is written in coordinates and a), b) are proved. Over a
  ring where `A → A₁ ⊗ A₂` is not injective (p. 171), the page's « défini universellement »
  is the uniqueness statement.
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

/-! ### Coordinates in `A₁ ⊗ A₂`: the injectivity of page 171, the trace of page 104 -/

section ProductCoords

variable {R : Type*} [CommRing R]

open TensorProduct

/-- The basis `(1, U)` of `R[U]/(U² + bU + c)`, over a nonzero ring. -/
noncomputable def qBasis [Nontrivial R] (b c : R) : Module.Basis (Fin 2) R (QAlg b c) :=
  (AdjoinRoot.powerBasis' (qpoly_monic b c)).basis.reindex (finCongr (qpoly_natDegree b c))

lemma qBasis_apply [Nontrivial R] (b c : R) (i : Fin 2) : qBasis b c i = U b c ^ (i : ℕ) := by
  rw [qBasis, Module.Basis.reindex_apply, PowerBasis.coe_basis, AdjoinRoot.powerBasis'_gen]
  rfl

lemma qBasis_zero [Nontrivial R] (b c : R) : qBasis b c 0 = 1 := by
  rw [qBasis_apply, Fin.val_zero, pow_zero]

lemma qBasis_one [Nontrivial R] (b c : R) : qBasis b c 1 = U b c := by
  rw [qBasis_apply, Fin.val_one, pow_one]

lemma qBasis_repr_one [Nontrivial R] (b c : R) : (qBasis b c).repr 1 = Finsupp.single 0 1 := by
  rw [← qBasis_zero b c, Module.Basis.repr_self]

lemma qBasis_repr_U [Nontrivial R] (b c : R) :
    (qBasis b c).repr (U b c) = Finsupp.single 1 1 := by
  rw [← qBasis_one b c, Module.Basis.repr_self]

/-- Every element of `R[U]/(U² + bU + c)` is `λ + μU`. -/
lemma exists_coords (b c : R) (x : QAlg b c) :
    ∃ l m : R, x = algebraMap R (QAlg b c) l + algebraMap R (QAlg b c) m * U b c := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · have := Module.subsingleton R (QAlg b c)
    exact ⟨0, 0, Subsingleton.elim _ _⟩
  refine ⟨(qBasis b c).repr x 0, (qBasis b c).repr x 1, ?_⟩
  conv_lhs => rw [← (qBasis b c).sum_repr x]
  rw [Fin.sum_univ_two, qBasis_zero, qBasis_one, Algebra.smul_def, Algebra.smul_def, mul_one]

/-- `i(𝒰) = 2 U₁ ⊗ U₂ + b₁ (1 ⊗ U₂) + b₂ (U₁ ⊗ 1)`. -/
lemma iU_eq (b₁ c₁ b₂ c₂ : R) :
    iU b₁ c₁ b₂ c₂ = (2 : R) • (U b₁ c₁ ⊗ₜ[R] U b₂ c₂)
      + b₁ • ((1 : QAlg b₁ c₁) ⊗ₜ[R] U b₂ c₂) + b₂ • (U b₁ c₁ ⊗ₜ[R] (1 : QAlg b₂ c₂)) := by
  rw [iU, Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
    mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
    Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
    smul_mul_assoc, one_mul, one_mul, two_mul, two_smul]

/-- The image of `λ + μ𝒰` in `A₁ ⊗ A₂` has coordinates `(λ, μb₂, μb₁, 2μ)` on
`(1 ⊗ 1, U₁ ⊗ 1, 1 ⊗ U₂, U₁ ⊗ U₂)` (page 171). -/
lemma prodMap_coords (b₁ c₁ b₂ c₂ l m : R) :
    prodMap b₁ c₁ b₂ c₂ (algebraMap R _ l + algebraMap R _ m * U _ _) =
      l • ((1 : QAlg b₁ c₁) ⊗ₜ[R] (1 : QAlg b₂ c₂)) + (m * b₂) • (U b₁ c₁ ⊗ₜ[R] 1)
        + (m * b₁) • ((1 : QAlg b₁ c₁) ⊗ₜ[R] U b₂ c₂) + (2 * m) • (U b₁ c₁ ⊗ₜ[R] U b₂ c₂) := by
  rw [map_add, map_mul, AlgHom.commutes, AlgHom.commutes, prodMap_U,
    Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
    iU_eq, Algebra.TensorProduct.one_def]
  module

/-- **The margin of page 171** over any ring: `A → A₁ ⊗ A₂` is injective iff no `μ ≠ 0` is
killed by `2`, `b₁` and `b₂`. -/
@[montpellier "84, 171"]
theorem prodMap_injective_iff (b₁ c₁ b₂ c₂ : R) :
    Function.Injective (prodMap b₁ c₁ b₂ c₂) ↔
      ∀ μ : R, 2 * μ = 0 → b₁ * μ = 0 → b₂ * μ = 0 → μ = 0 := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · have := Module.subsingleton R (QAlg (b₁ * b₂) (c₁ * b₂ ^ 2 + c₂ * b₁ ^ 2 - 4 * c₁ * c₂))
    exact ⟨fun _ _ _ _ _ => Subsingleton.elim _ _, fun _ => Function.injective_of_subsingleton _⟩
  have key : ∀ l m : R, prodMap b₁ c₁ b₂ c₂ (algebraMap R _ l + algebraMap R _ m * U _ _) = 0 →
      l = 0 ∧ m * b₂ = 0 ∧ m * b₁ = 0 ∧ 2 * m = 0 := by
    intro l m h
    rw [prodMap_coords] at h
    have c := fun k => congrArg (fun z => ((qBasis b₁ c₁).tensorProduct (qBasis b₂ c₂)).repr z k) h
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [qBasis_repr_one, qBasis_repr_U, Finsupp.single_apply] using c (0, 0)
    · simpa [qBasis_repr_one, qBasis_repr_U, Finsupp.single_apply] using c (1, 0)
    · simpa [qBasis_repr_one, qBasis_repr_U, Finsupp.single_apply] using c (0, 1)
    · simpa [qBasis_repr_one, qBasis_repr_U, Finsupp.single_apply] using c (1, 1)
  constructor
  · intro hinj μ h2 h1 hb2
    have h0 : prodMap b₁ c₁ b₂ c₂ (algebraMap R _ 0 + algebraMap R _ μ * U _ _) =
        prodMap b₁ c₁ b₂ c₂ 0 := by
      rw [prodMap_coords, map_zero, mul_comm μ b₂, mul_comm μ b₁, hb2, h1, h2, zero_smul,
        zero_smul, zero_smul, zero_smul, add_zero, add_zero, add_zero]
    exact (coords_zero (hinj h0)).2
  · intro h
    refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    obtain ⟨l, m, rfl⟩ := exists_coords _ _ x
    obtain ⟨hl, hm2, hm1, h2⟩ := key l m hx
    have hm : m = 0 := h m h2 (by rw [mul_comm]; exact hm1) (by rw [mul_comm]; exact hm2)
    rw [hl, hm, map_zero, zero_mul, add_zero]

/-- **The margin of page 171** (« injectif sauf si car. 2 et $b_1 = b_2 = 0$ »), over a field:
`A → A₁ ⊗ A₂` is injective unless the characteristic is `2` and `b₁ = b₂ = 0`. -/
@[montpellier "84, 171"]
theorem prodMap_injective_iff_field {K : Type*} [Field K] (b₁ c₁ b₂ c₂ : K) :
    Function.Injective (prodMap b₁ c₁ b₂ c₂) ↔ ¬ ((2 : K) = 0 ∧ b₁ = 0 ∧ b₂ = 0) := by
  rw [prodMap_injective_iff]
  constructor
  · rintro h ⟨h2, h1, hb⟩
    exact one_ne_zero (h 1 (by rw [h2, zero_mul]) (by rw [h1, zero_mul]) (by rw [hb, zero_mul]))
  · intro h μ e2 e1 eb
    by_contra hμ
    exact h ⟨(mul_eq_zero.1 e2).resolve_right hμ, (mul_eq_zero.1 e1).resolve_right hμ,
      (mul_eq_zero.1 eb).resolve_right hμ⟩

/-- The relative trace `Tr_{A₁⊗A₂/A}` of page 104, in coordinates: `1 ⊗ 1 ↦ 2`,
`1 ⊗ U₂ ↦ −b₂`, `U₁ ⊗ 1 ↦ −b₁`, `U₁ ⊗ U₂ ↦ 𝒰 + b₁b₂`. The page defines it from the
construction of `A` as an extension; here it is given on the basis and characterised by
`relTrace_spec`. -/
noncomputable def relTrace [Nontrivial R] (b₁ c₁ b₂ c₂ : R) :
    QAlg b₁ c₁ ⊗[R] QAlg b₂ c₂ →ₗ[R]
      QAlg (b₁ * b₂) (c₁ * b₂ ^ 2 + c₂ * b₁ ^ 2 - 4 * c₁ * c₂) :=
  ((qBasis b₁ c₁).tensorProduct (qBasis b₂ c₂)).constr R fun k =>
    ![![2, -algebraMap R _ b₂], ![-algebraMap R _ b₁, U _ _ + algebraMap R _ (b₁ * b₂)]] k.1 k.2

/-- The conjugation `ξ ↦ ξ̄ = (σ₁ ⊗ σ₂)(ξ)` of `A₁ ⊗ A₂`. -/
noncomputable def barT (b₁ c₁ b₂ c₂ : R) :
    QAlg b₁ c₁ ⊗[R] QAlg b₂ c₂ →ₐ[R] QAlg b₁ c₁ ⊗[R] QAlg b₂ c₂ :=
  Algebra.TensorProduct.map (conj b₁ c₁) (conj b₂ c₂)

/-- **Page 104, Proposition 1)**, in coordinates: `i(Tr_{A₁⊗A₂/A} ξ) = ξ + ξ̄`,
`ξ̄ = (σ₁ ⊗ σ₂)(ξ)`. -/
@[montpellier "84, 104"]
theorem relTrace_spec [Nontrivial R] (b₁ c₁ b₂ c₂ : R) (ξ : QAlg b₁ c₁ ⊗[R] QAlg b₂ c₂) :
    prodMap b₁ c₁ b₂ c₂ (relTrace b₁ c₁ b₂ c₂ ξ) = ξ + barT b₁ c₁ b₂ c₂ ξ := by
  have h00 : prodMap b₁ c₁ b₂ c₂ 2 = qBasis b₁ c₁ 0 ⊗ₜ[R] qBasis b₂ c₂ 0
      + conj b₁ c₁ (qBasis b₁ c₁ 0) ⊗ₜ[R] conj b₂ c₂ (qBasis b₂ c₂ 0) := by
    rw [qBasis_zero, qBasis_zero, map_ofNat, map_one, map_one, ← Algebra.TensorProduct.one_def,
      one_add_one_eq_two]
  have h01 : prodMap b₁ c₁ b₂ c₂ (-algebraMap R _ b₂) = qBasis b₁ c₁ 0 ⊗ₜ[R] qBasis b₂ c₂ 1
      + conj b₁ c₁ (qBasis b₁ c₁ 0) ⊗ₜ[R] conj b₂ c₂ (qBasis b₂ c₂ 1) := by
    rw [qBasis_zero, qBasis_one, map_neg, AlgHom.commutes, map_one, conj_U, tmul_sub,
      Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, tmul_smul,
      ← Algebra.TensorProduct.one_def, zero_sub, neg_smul]
    abel
  have h10 : prodMap b₁ c₁ b₂ c₂ (-algebraMap R _ b₁) = qBasis b₁ c₁ 1 ⊗ₜ[R] qBasis b₂ c₂ 0
      + conj b₁ c₁ (qBasis b₁ c₁ 1) ⊗ₜ[R] conj b₂ c₂ (qBasis b₂ c₂ 0) := by
    rw [qBasis_zero, qBasis_one, map_neg, AlgHom.commutes, map_one, conj_U, sub_tmul,
      Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, ← smul_tmul',
      ← Algebra.TensorProduct.one_def, zero_sub, neg_smul]
    abel
  have h11 : prodMap b₁ c₁ b₂ c₂ (U _ _ + algebraMap R _ (b₁ * b₂))
      = qBasis b₁ c₁ 1 ⊗ₜ[R] qBasis b₂ c₂ 1
      + conj b₁ c₁ (qBasis b₁ c₁ 1) ⊗ₜ[R] conj b₂ c₂ (qBasis b₂ c₂ 1) := by
    rw [qBasis_one, qBasis_one, map_add, prodMap_U, AlgHom.commutes, iU_eq, conj_U, conj_U,
      sub_tmul, tmul_sub, tmul_sub]
    simp only [Algebra.algebraMap_eq_smul_one, ← smul_tmul', tmul_smul,
      Algebra.TensorProduct.one_def]
    module
  suffices h : (prodMap b₁ c₁ b₂ c₂).toLinearMap ∘ₗ relTrace b₁ c₁ b₂ c₂ =
      LinearMap.id + (barT b₁ c₁ b₂ c₂).toLinearMap from
    congrArg (fun f => f ξ) h
  refine ((qBasis b₁ c₁).tensorProduct (qBasis b₂ c₂)).ext fun k => ?_
  rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, relTrace, Module.Basis.constr_basis,
    LinearMap.add_apply, LinearMap.id_apply, AlgHom.toLinearMap_apply]
  rcases k with ⟨i, j⟩
  rw [Module.Basis.tensorProduct_apply, barT, Algebra.TensorProduct.map_tmul]
  fin_cases i <;> fin_cases j
  exacts [h00, h01, h10, h11]

/-- **Page 104, Proposition 1)**: when `A → A₁ ⊗ A₂` is injective (page 171), the relation
`i(T ξ) = ξ + ξ̄` determines the trace. -/
@[montpellier "84, 104"]
theorem relTrace_unique [Nontrivial R] (b₁ c₁ b₂ c₂ : R)
    (hinj : Function.Injective (prodMap b₁ c₁ b₂ c₂))
    (T : QAlg b₁ c₁ ⊗[R] QAlg b₂ c₂ →ₗ[R]
      QAlg (b₁ * b₂) (c₁ * b₂ ^ 2 + c₂ * b₁ ^ 2 - 4 * c₁ * c₂))
    (hT : ∀ ξ, prodMap b₁ c₁ b₂ c₂ (T ξ) = ξ + barT b₁ c₁ b₂ c₂ ξ) :
    T = relTrace b₁ c₁ b₂ c₂ :=
  LinearMap.ext fun ξ => hinj (by rw [hT, relTrace_spec])

/-- **The margin of page 104**: `Tr_{A₁⊗A₂/A}(i(η)) = 2η`. -/
@[montpellier "84, 104"]
theorem relTrace_prodMap [Nontrivial R] (b₁ c₁ b₂ c₂ : R)
    (η : QAlg (b₁ * b₂) (c₁ * b₂ ^ 2 + c₂ * b₁ ^ 2 - 4 * c₁ * c₂)) :
    relTrace b₁ c₁ b₂ c₂ (prodMap b₁ c₁ b₂ c₂ η) = 2 * η := by
  obtain ⟨l, m, rfl⟩ := exists_coords _ _ η
  have e : prodMap b₁ c₁ b₂ c₂ (algebraMap R _ l + algebraMap R _ m * U _ _) =
      l • (qBasis b₁ c₁).tensorProduct (qBasis b₂ c₂) (0, 0)
        + (m * b₂) • (qBasis b₁ c₁).tensorProduct (qBasis b₂ c₂) (1, 0)
        + (m * b₁) • (qBasis b₁ c₁).tensorProduct (qBasis b₂ c₂) (0, 1)
        + (2 * m) • (qBasis b₁ c₁).tensorProduct (qBasis b₂ c₂) (1, 1) := by
    rw [prodMap_coords, Module.Basis.tensorProduct_apply, Module.Basis.tensorProduct_apply,
      Module.Basis.tensorProduct_apply, Module.Basis.tensorProduct_apply, qBasis_zero,
      qBasis_zero, qBasis_one, qBasis_one]
  rw [e, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul, relTrace,
    Module.Basis.constr_basis, Module.Basis.constr_basis, Module.Basis.constr_basis,
    Module.Basis.constr_basis]
  change l • (2 : QAlg (b₁ * b₂) (c₁ * b₂ ^ 2 + c₂ * b₁ ^ 2 - 4 * c₁ * c₂))
      + (m * b₂) • (-algebraMap R _ b₁) + (m * b₁) • (-algebraMap R _ b₂)
      + (2 * m) • (U _ _ + algebraMap R _ (b₁ * b₂)) = _
  simp only [Algebra.smul_def, map_mul, map_ofNat]
  ring

end ProductCoords

/-! ### The norm `N_{A₁⊗A₂/A}` of page 105, in coordinates -/

section RelNorm

variable {R : Type*} [CommRing R]

open TensorProduct

/-- `A = R[𝒰]/(𝒰² + b𝒰 + c)`, `b = b₁b₂`, `c = c₁b₂² + c₂b₁² − 4c₁c₂` (page 103). -/
abbrev QProd (b₁ c₁ b₂ c₂ : R) := QAlg (b₁ * b₂) (c₁ * b₂ ^ 2 + c₂ * b₁ ^ 2 - 4 * c₁ * c₂)

/-- `A₁ ⊗ A₂`. -/
abbrev QTens (b₁ c₁ b₂ c₂ : R) := QAlg b₁ c₁ ⊗[R] QAlg b₂ c₂

/-- `p + qU₁ + rU₂ + sU₁U₂` in `A₁ ⊗ A₂`. -/
noncomputable def mk4 (b₁ c₁ b₂ c₂ p q r s : R) : QTens b₁ c₁ b₂ c₂ :=
  p • ((1 : QAlg b₁ c₁) ⊗ₜ[R] (1 : QAlg b₂ c₂)) + q • (U b₁ c₁ ⊗ₜ[R] (1 : QAlg b₂ c₂))
    + r • ((1 : QAlg b₁ c₁) ⊗ₜ[R] U b₂ c₂) + s • (U b₁ c₁ ⊗ₜ[R] U b₂ c₂)

/-- `U₁ = U₁ ⊗ 1`. -/
noncomputable def u1 (b₁ c₁ b₂ c₂ : R) : QTens b₁ c₁ b₂ c₂ := U b₁ c₁ ⊗ₜ[R] (1 : QAlg b₂ c₂)

/-- `U₂ = 1 ⊗ U₂`. -/
noncomputable def u2 (b₁ c₁ b₂ c₂ : R) : QTens b₁ c₁ b₂ c₂ := (1 : QAlg b₁ c₁) ⊗ₜ[R] U b₂ c₂

lemma u1_sq (b₁ c₁ b₂ c₂ : R) :
    u1 b₁ c₁ b₂ c₂ ^ 2 + algebraMap R (QTens b₁ c₁ b₂ c₂) b₁ * u1 b₁ c₁ b₂ c₂
      + algebraMap R (QTens b₁ c₁ b₂ c₂) c₁ = 0 := by
  have h := congrArg (Algebra.TensorProduct.includeLeft (R := R) (S := R)
    (A := QAlg b₁ c₁) (B := QAlg b₂ c₂)) (root_sq b₁ c₁)
  simp only [map_add, map_mul, map_pow, AlgHom.commutes, map_zero] at h
  rwa [u1, ← Algebra.TensorProduct.includeLeft_apply (S := R)]

lemma u2_sq (b₁ c₁ b₂ c₂ : R) :
    u2 b₁ c₁ b₂ c₂ ^ 2 + algebraMap R (QTens b₁ c₁ b₂ c₂) b₂ * u2 b₁ c₁ b₂ c₂
      + algebraMap R (QTens b₁ c₁ b₂ c₂) c₂ = 0 := by
  have h := congrArg (Algebra.TensorProduct.includeRight (R := R)
    (A := QAlg b₁ c₁) (B := QAlg b₂ c₂)) (root_sq b₂ c₂)
  simp only [map_add, map_mul, map_pow, AlgHom.commutes, map_zero] at h
  rwa [u2, ← Algebra.TensorProduct.includeRight_apply]

lemma mk4_eq (b₁ c₁ b₂ c₂ p q r s : R) :
    mk4 b₁ c₁ b₂ c₂ p q r s = algebraMap R _ p + algebraMap R _ q * u1 b₁ c₁ b₂ c₂
      + algebraMap R _ r * u2 b₁ c₁ b₂ c₂
      + algebraMap R _ s * (u1 b₁ c₁ b₂ c₂ * u2 b₁ c₁ b₂ c₂) := by
  rw [mk4, u1, u2, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
    ← Algebra.TensorProduct.one_def]
  simp only [Algebra.smul_def, mul_one]

lemma mk4_add (b₁ c₁ b₂ c₂ p q r s p' q' r' s' : R) :
    mk4 b₁ c₁ b₂ c₂ p q r s + mk4 b₁ c₁ b₂ c₂ p' q' r' s'
      = mk4 b₁ c₁ b₂ c₂ (p + p') (q + q') (r + r') (s + s') := by
  simp only [mk4]
  module

/-- The product in `A₁ ⊗ A₂`, in coordinates. -/
lemma mk4_mul (b₁ c₁ b₂ c₂ p q r s P Q R' S : R) :
    mk4 b₁ c₁ b₂ c₂ p q r s * mk4 b₁ c₁ b₂ c₂ P Q R' S = mk4 b₁ c₁ b₂ c₂
      (P * p - Q * c₁ * q - R' * c₂ * r + S * c₁ * c₂ * s)
      (P * q - Q * b₁ * q + Q * p - R' * c₂ * s + S * b₁ * c₂ * s - S * c₂ * r)
      (P * r - Q * c₁ * s - R' * b₂ * r + R' * p + S * b₂ * c₁ * s - S * c₁ * q)
      (P * s - Q * b₁ * s + Q * r - R' * b₂ * s + R' * q + S * b₁ * b₂ * s - S * b₁ * q
        - S * b₂ * r + S * p) := by
  have h₁ := u1_sq b₁ c₁ b₂ c₂
  have h₂ := u2_sq b₁ c₁ b₂ c₂
  rw [mk4_eq, mk4_eq, mk4_eq]
  set x := u1 b₁ c₁ b₂ c₂
  set y := u2 b₁ c₁ b₂ c₂
  simp only [map_add, map_sub, map_mul]
  set f := algebraMap R (QTens b₁ c₁ b₂ c₂)
  linear_combination (f q + f s * y) * (f Q + f S * y) * h₁
    + (f r * f R' - f s * f S * f c₁
      + (f r * f S + f s * f R' - f s * f S * f b₁) * x) * h₂

lemma barT_u1 (b₁ c₁ b₂ c₂ : R) :
    barT b₁ c₁ b₂ c₂ (u1 b₁ c₁ b₂ c₂) = algebraMap R _ (0 - b₁) - u1 b₁ c₁ b₂ c₂ := by
  rw [u1, barT, Algebra.TensorProduct.map_tmul, conj_U, map_one, sub_tmul,
    ← Algebra.TensorProduct.algebraMap_apply (S := R)]

lemma barT_u2 (b₁ c₁ b₂ c₂ : R) :
    barT b₁ c₁ b₂ c₂ (u2 b₁ c₁ b₂ c₂) = algebraMap R _ (0 - b₂) - u2 b₁ c₁ b₂ c₂ := by
  rw [u2, barT, Algebra.TensorProduct.map_tmul, conj_U, map_one, tmul_sub,
    ← Algebra.TensorProduct.algebraMap_apply']

/-- The conjugation `ξ ↦ ξ̄` in coordinates. -/
lemma barT_mk4 (b₁ c₁ b₂ c₂ p q r s : R) :
    barT b₁ c₁ b₂ c₂ (mk4 b₁ c₁ b₂ c₂ p q r s) = mk4 b₁ c₁ b₂ c₂
      (p - b₁ * q - b₂ * r + b₁ * b₂ * s) (b₂ * s - q) (b₁ * s - r) s := by
  rw [mk4_eq, mk4_eq]
  simp only [map_add, map_mul, AlgHom.commutes, barT_u1, barT_u2, map_sub, map_zero]
  ring

/-- `σ₁ = σ_{A₁} ⊗ id_{A₂}` (page 105). -/
noncomputable def sig1 (b₁ c₁ b₂ c₂ : R) : QTens b₁ c₁ b₂ c₂ →ₐ[R] QTens b₁ c₁ b₂ c₂ :=
  Algebra.TensorProduct.map (conj b₁ c₁) (AlgHom.id R _)

/-- `σ₂ = id_{A₁} ⊗ σ_{A₂}` (page 105). -/
noncomputable def sig2 (b₁ c₁ b₂ c₂ : R) : QTens b₁ c₁ b₂ c₂ →ₐ[R] QTens b₁ c₁ b₂ c₂ :=
  Algebra.TensorProduct.map (AlgHom.id R _) (conj b₂ c₂)

lemma sig1_mk4 (b₁ c₁ b₂ c₂ p q r s : R) :
    sig1 b₁ c₁ b₂ c₂ (mk4 b₁ c₁ b₂ c₂ p q r s)
      = mk4 b₁ c₁ b₂ c₂ (p - b₁ * q) (-q) (r - b₁ * s) (-s) := by
  have e1 : sig1 b₁ c₁ b₂ c₂ (u1 b₁ c₁ b₂ c₂) = algebraMap R _ (0 - b₁) - u1 b₁ c₁ b₂ c₂ := by
    rw [u1, sig1, Algebra.TensorProduct.map_tmul, conj_U, AlgHom.id_apply, sub_tmul,
      ← Algebra.TensorProduct.algebraMap_apply (S := R)]
  have e2 : sig1 b₁ c₁ b₂ c₂ (u2 b₁ c₁ b₂ c₂) = u2 b₁ c₁ b₂ c₂ := by
    rw [u2, sig1, Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply]
  rw [mk4_eq, mk4_eq]
  simp only [map_add, map_mul, AlgHom.commutes, e1, e2, map_sub, map_zero, map_neg]
  ring

lemma sig2_mk4 (b₁ c₁ b₂ c₂ p q r s : R) :
    sig2 b₁ c₁ b₂ c₂ (mk4 b₁ c₁ b₂ c₂ p q r s)
      = mk4 b₁ c₁ b₂ c₂ (p - b₂ * r) (q - b₂ * s) (-r) (-s) := by
  have e1 : sig2 b₁ c₁ b₂ c₂ (u1 b₁ c₁ b₂ c₂) = u1 b₁ c₁ b₂ c₂ := by
    rw [u1, sig2, Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply]
  have e2 : sig2 b₁ c₁ b₂ c₂ (u2 b₁ c₁ b₂ c₂) = algebraMap R _ (0 - b₂) - u2 b₁ c₁ b₂ c₂ := by
    rw [u2, sig2, Algebra.TensorProduct.map_tmul, conj_U, AlgHom.id_apply, tmul_sub,
      ← Algebra.TensorProduct.algebraMap_apply']
  rw [mk4_eq, mk4_eq]
  simp only [map_add, map_mul, AlgHom.commutes, e1, e2, map_sub, map_zero, map_neg]
  ring

/-- The image of `λ + μ𝒰` under `i : A → A₁ ⊗ A₂` (page 103). -/
lemma prodMap_mk4 (b₁ c₁ b₂ c₂ l m : R) :
    prodMap b₁ c₁ b₂ c₂ (algebraMap R _ l + algebraMap R _ m * U _ _)
      = mk4 b₁ c₁ b₂ c₂ l (m * b₂) (m * b₁) (2 * m) := by
  rw [prodMap_coords, mk4]

/-- The product in `A = R[𝒰]/(𝒰² + b𝒰 + c)`, in coordinates. -/
lemma qalg_mul (b c l m l' m' : R) :
    (algebraMap R (QAlg b c) l + algebraMap R _ m * U b c)
        * (algebraMap R _ l' + algebraMap R _ m' * U b c)
      = algebraMap R _ (l * l' - c * m * m') + algebraMap R _ (l * m' + m * l' - b * m * m')
        * U b c := by
  have h := root_sq b c
  simp only [map_add, map_sub, map_mul]
  linear_combination algebraMap R (QAlg b c) m * algebraMap R _ m' * h

lemma qalg_conj (b c l m : R) :
    conj b c (algebraMap R (QAlg b c) l + algebraMap R _ m * U b c)
      = algebraMap R _ (l - b * m) + algebraMap R _ (-m) * U b c := by
  rw [map_add, map_mul, AlgHom.commutes, AlgHom.commutes, conj_U]
  simp only [map_sub, map_mul, map_neg, map_zero]
  ring

lemma qalg_ext {b c l m l' m' : R} (hl : l = l') (hm : m = m') :
    algebraMap R (QAlg b c) l + algebraMap R _ m * U b c
      = algebraMap R _ l' + algebraMap R _ m' * U b c := by
  rw [hl, hm]

lemma mk4_ext {b₁ c₁ b₂ c₂ p q r s p' q' r' s' : R} (hp : p = p') (hq : q = q') (hr : r = r')
    (hs : s = s') : mk4 b₁ c₁ b₂ c₂ p q r s = mk4 b₁ c₁ b₂ c₂ p' q' r' s' := by
  rw [hp, hq, hr, hs]

variable [Nontrivial R]

/-- The basis `(1 ⊗ 1, 1 ⊗ U₂, U₁ ⊗ 1, U₁ ⊗ U₂)` of `A₁ ⊗ A₂`, indexed by `Fin 2 × Fin 2`. -/
noncomputable def tBasis (b₁ c₁ b₂ c₂ : R) : Module.Basis (Fin 2 × Fin 2) R (QTens b₁ c₁ b₂ c₂) :=
  (qBasis b₁ c₁).tensorProduct (qBasis b₂ c₂)

lemma mk4_basis (b₁ c₁ b₂ c₂ p q r s : R) :
    mk4 b₁ c₁ b₂ c₂ p q r s = p • tBasis b₁ c₁ b₂ c₂ (0, 0) + q • tBasis b₁ c₁ b₂ c₂ (1, 0)
      + r • tBasis b₁ c₁ b₂ c₂ (0, 1) + s • tBasis b₁ c₁ b₂ c₂ (1, 1) := by
  simp only [tBasis, Module.Basis.tensorProduct_apply, qBasis_zero, qBasis_one, mk4]

lemma exists_mk4 (b₁ c₁ b₂ c₂ : R) (ξ : QTens b₁ c₁ b₂ c₂) :
    ∃ p q r s : R, ξ = mk4 b₁ c₁ b₂ c₂ p q r s := by
  set e := tBasis b₁ c₁ b₂ c₂
  refine ⟨e.repr ξ (0, 0), e.repr ξ (1, 0), e.repr ξ (0, 1), e.repr ξ (1, 1), ?_⟩
  conv_lhs => rw [← e.sum_repr ξ]
  rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, mk4_basis]
  abel

lemma repr_mk4 (b₁ c₁ b₂ c₂ p q r s : R) (k : Fin 2 × Fin 2) :
    (tBasis b₁ c₁ b₂ c₂).repr (mk4 b₁ c₁ b₂ c₂ p q r s) k = ![![p, r], ![q, s]] k.1 k.2 := by
  rw [mk4_basis]
  rcases k with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> simp

/-- `Tr_{A₁⊗A₂/A}` in coordinates. -/
lemma relTrace_mk4 (b₁ c₁ b₂ c₂ p q r s : R) :
    relTrace b₁ c₁ b₂ c₂ (mk4 b₁ c₁ b₂ c₂ p q r s)
      = algebraMap R _ (2 * p - b₁ * q - b₂ * r + b₁ * b₂ * s) + algebraMap R _ s * U _ _ := by
  rw [mk4_basis, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul, relTrace]
  simp only [tBasis, Module.Basis.constr_basis]
  change p • (2 : QProd b₁ c₁ b₂ c₂) + q • (-algebraMap R _ b₁) + r • (-algebraMap R _ b₂)
      + s • (U _ _ + algebraMap R _ (b₁ * b₂)) = _
  simp only [Algebra.smul_def, map_mul, map_sub, map_add, map_ofNat]
  ring

/-- The bilinear map `B` with `N(ξ) = B(ξ, ξ)`: on coordinates `(p, q, r, s)` and
`(p', q', r', s')`, the value `ℓ + m𝒰` below. -/
noncomputable def relNormBilin (b₁ c₁ b₂ c₂ : R) :
    LinearMap.BilinMap R (QTens b₁ c₁ b₂ c₂) (QProd b₁ c₁ b₂ c₂) :=
  LinearMap.mk₂ R (fun ξ η =>
    let x := (tBasis b₁ c₁ b₂ c₂).repr ξ
    let y := (tBasis b₁ c₁ b₂ c₂).repr η
    algebraMap R _ (x (0, 0) * y (0, 0) - b₁ * x (0, 0) * y (1, 0) + c₁ * x (1, 0) * y (1, 0)
      + c₂ * x (0, 1) * y (0, 1) - b₁ * c₂ * x (0, 1) * y (1, 1)
      + c₁ * c₂ * x (1, 1) * y (1, 1) - b₂ * x (0, 0) * y (0, 1)
      + b₁ * b₂ * x (0, 0) * y (1, 1) - b₂ * c₁ * x (1, 0) * y (1, 1))
    + algebraMap R _ (x (0, 0) * y (1, 1) - x (1, 0) * y (0, 1)) * U _ _)
    (fun _ _ _ => by
      simp only [map_add, Finsupp.coe_add, Pi.add_apply, map_sub, map_mul]
      ring)
    (fun _ _ _ => by
      simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
      rw [Algebra.smul_def]
      simp only [map_add, map_sub, map_mul]
      ring)
    (fun _ _ _ => by
      simp only [map_add, Finsupp.coe_add, Pi.add_apply, map_sub, map_mul]
      ring)
    (fun _ _ _ => by
      simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
      rw [Algebra.smul_def]
      simp only [map_add, map_sub, map_mul]
      ring)

/-- **Page 104, 2)**: the norm `N = N_{A₁⊗A₂/A}`, a quadratic map `A₁ ⊗ A₂ → A`. The page
defines it by a) and b) (`relNorm_tmul`, `polar_relNorm`, `relNorm_unique`); here it is given
in coordinates. -/
noncomputable def relNorm (b₁ c₁ b₂ c₂ : R) :
    QuadraticMap R (QTens b₁ c₁ b₂ c₂) (QProd b₁ c₁ b₂ c₂) :=
  (relNormBilin b₁ c₁ b₂ c₂).toQuadraticMap

/-- `N_{A₁⊗A₂/A}` in coordinates. -/
lemma relNorm_mk4 (b₁ c₁ b₂ c₂ p q r s : R) :
    relNorm b₁ c₁ b₂ c₂ (mk4 b₁ c₁ b₂ c₂ p q r s)
      = algebraMap R _ (p ^ 2 - b₁ * p * q + c₁ * q ^ 2 + c₂ * (r ^ 2 - b₁ * r * s + c₁ * s ^ 2)
          - b₂ * (p * r - b₁ * p * s + c₁ * q * s))
        + algebraMap R _ (p * s - q * r) * U _ _ := by
  rw [relNorm, LinearMap.BilinMap.toQuadraticMap_apply, relNormBilin, LinearMap.mk₂_apply]
  simp only [repr_mk4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  exact qalg_ext (by ring) rfl

lemma qrepr (b c l m : R) (i : Fin 2) :
    (qBasis b c).repr (algebraMap R (QAlg b c) l + algebraMap R _ m * U b c) i = ![l, m] i := by
  rw [show algebraMap R (QAlg b c) l + algebraMap R _ m * U b c
      = l • qBasis b c 0 + m • qBasis b c 1 by
    rw [qBasis_zero, qBasis_one, Algebra.smul_def, Algebra.smul_def, mul_one]]
  fin_cases i <;> simp

omit [Nontrivial R] in
lemma qalg_mul_U (b c l m : R) :
    (algebraMap R (QAlg b c) l + algebraMap R _ m * U b c) * U b c
      = algebraMap R _ (-(c * m)) + algebraMap R _ (l - b * m) * U b c := by
  have h := root_sq b c
  simp only [map_neg, map_mul, map_sub]
  linear_combination algebraMap R (QAlg b c) m * h

/-- `N_{A/𝒪}(λ + μU) = λ² − bλμ + cμ²`. -/
lemma algebraNorm_coords (b c l m : R) :
    Algebra.norm R (algebraMap R (QAlg b c) l + algebraMap R _ m * U b c)
      = l ^ 2 - b * l * m + c * m ^ 2 := by
  rw [Algebra.norm_eq_matrix_det (qBasis b c), Matrix.det_fin_two]
  simp only [Algebra.leftMulMatrix_eq_repr_mul, qBasis_zero, qBasis_one, mul_one, qalg_mul_U,
    qrepr, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

/-- `Tr_{A/𝒪}(λ + μU) = 2λ − bμ`. -/
lemma algebraTrace_coords (b c l m : R) :
    Algebra.trace R (QAlg b c) (algebraMap R (QAlg b c) l + algebraMap R _ m * U b c)
      = 2 * l - b * m := by
  rw [Algebra.trace_eq_matrix_trace (qBasis b c), Matrix.trace_fin_two]
  simp only [Algebra.leftMulMatrix_eq_repr_mul, qBasis_zero, qBasis_one, mul_one, qalg_mul_U,
    qrepr, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

omit [Nontrivial R] in
lemma tmul_coords (b₁ c₁ b₂ c₂ l₁ m₁ l₂ m₂ : R) :
    (algebraMap R (QAlg b₁ c₁) l₁ + algebraMap R _ m₁ * U b₁ c₁)
        ⊗ₜ[R] (algebraMap R (QAlg b₂ c₂) l₂ + algebraMap R _ m₂ * U b₂ c₂)
      = mk4 b₁ c₁ b₂ c₂ (l₁ * l₂) (m₁ * l₂) (l₁ * m₂) (m₁ * m₂) := by
  rw [← Algebra.smul_def, ← Algebra.smul_def, Algebra.algebraMap_eq_smul_one,
    Algebra.algebraMap_eq_smul_one]
  simp only [add_tmul, tmul_add, ← smul_tmul', tmul_smul, mk4]
  module

/-- **Page 104, 2) a)** (continued on page 105): `N(x₁ ⊗ x₂) = N_{A₁}(x₁) N_{A₂}(x₂)`. -/
@[montpellier "84, 104, 105"]
theorem relNorm_tmul (b₁ c₁ b₂ c₂ : R) (x₁ : QAlg b₁ c₁) (x₂ : QAlg b₂ c₂) :
    relNorm b₁ c₁ b₂ c₂ (x₁ ⊗ₜ[R] x₂)
      = algebraMap R _ (Algebra.norm R x₁ * Algebra.norm R x₂) := by
  obtain ⟨l₁, m₁, rfl⟩ := exists_coords _ _ x₁
  obtain ⟨l₂, m₂, rfl⟩ := exists_coords _ _ x₂
  rw [tmul_coords, relNorm_mk4, algebraNorm_coords, algebraNorm_coords,
    show l₁ * l₂ * (m₁ * m₂) - m₁ * l₂ * (l₁ * m₂) = 0 by ring, map_zero, zero_mul, add_zero]
  exact congrArg _ (by ring)

/-- **Page 105, 2) b)**: `φ_N(ξ, η) = Tr_{A₁⊗A₂/A}(ξ η̄)`, i.e.
`N(ξ + η) = N(ξ) + N(η) + Tr(ξ η̄)`. -/
@[montpellier "84, 105"]
theorem polar_relNorm (b₁ c₁ b₂ c₂ : R) (ξ η : QTens b₁ c₁ b₂ c₂) :
    QuadraticMap.polar (relNorm b₁ c₁ b₂ c₂) ξ η
      = relTrace b₁ c₁ b₂ c₂ (ξ * barT b₁ c₁ b₂ c₂ η) := by
  obtain ⟨p, q, r, s, rfl⟩ := exists_mk4 _ _ _ _ ξ
  obtain ⟨p', q', r', s', rfl⟩ := exists_mk4 _ _ _ _ η
  rw [QuadraticMap.polar, mk4_add, relNorm_mk4, relNorm_mk4, relNorm_mk4, barT_mk4, mk4_mul,
    relTrace_mk4]
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]
  ring

lemma add_of_polar (b₁ c₁ b₂ c₂ : R) (Q : QuadraticMap R (QTens b₁ c₁ b₂ c₂) (QProd b₁ c₁ b₂ c₂))
    (hQ : ∀ ξ η, QuadraticMap.polar Q ξ η = relTrace b₁ c₁ b₂ c₂ (ξ * barT b₁ c₁ b₂ c₂ η))
    (ξ η : QTens b₁ c₁ b₂ c₂) :
    Q (ξ + η) = Q ξ + Q η + relTrace b₁ c₁ b₂ c₂ (ξ * barT b₁ c₁ b₂ c₂ η) := by
  rw [← hQ, QuadraticMap.polar]
  ring

/-- **Pages 104–105, 2)**, uniqueness: a quadratic map `A₁ ⊗ A₂ → A` with a) and b) is
`N_{A₁⊗A₂/A}` (« une application quadratique unique »). -/
@[montpellier "84, 104, 105"]
theorem relNorm_unique (b₁ c₁ b₂ c₂ : R)
    (N : QuadraticMap R (QTens b₁ c₁ b₂ c₂) (QProd b₁ c₁ b₂ c₂))
    (ha : ∀ (x₁ : QAlg b₁ c₁) (x₂ : QAlg b₂ c₂),
      N (x₁ ⊗ₜ[R] x₂) = algebraMap R _ (Algebra.norm R x₁ * Algebra.norm R x₂))
    (hb : ∀ ξ η, QuadraticMap.polar N ξ η = relTrace b₁ c₁ b₂ c₂ (ξ * barT b₁ c₁ b₂ c₂ η)) :
    N = relNorm b₁ c₁ b₂ c₂ := by
  refine QuadraticMap.ext fun ξ => ?_
  obtain ⟨p, q, r, s, rfl⟩ := exists_mk4 _ _ _ _ ξ
  simp only [mk4, add_of_polar _ _ _ _ N hb, add_of_polar _ _ _ _ _ (polar_relNorm _ _ _ _),
    QuadraticMap.map_smul, ha, relNorm_tmul]

/-- **Page 105**: `i(N(ξ)) = ξ ξ̄`. -/
@[montpellier "84, 105"]
theorem prodMap_relNorm (b₁ c₁ b₂ c₂ : R) (ξ : QTens b₁ c₁ b₂ c₂) :
    prodMap b₁ c₁ b₂ c₂ (relNorm b₁ c₁ b₂ c₂ ξ) = ξ * barT b₁ c₁ b₂ c₂ ξ := by
  obtain ⟨p, q, r, s, rfl⟩ := exists_mk4 _ _ _ _ ξ
  rw [relNorm_mk4, prodMap_mk4, barT_mk4, mk4_mul]
  exact mk4_ext (by ring) (by ring) (by ring) (by ring)

/-- **Page 105**: `N((σ_{A₁} ⊗ id_{A₂})(ξ)) = N(ξ)‾`. -/
@[montpellier "84, 105"]
theorem relNorm_sig1 (b₁ c₁ b₂ c₂ : R) (ξ : QTens b₁ c₁ b₂ c₂) :
    relNorm b₁ c₁ b₂ c₂ (sig1 b₁ c₁ b₂ c₂ ξ) = conj _ _ (relNorm b₁ c₁ b₂ c₂ ξ) := by
  obtain ⟨p, q, r, s, rfl⟩ := exists_mk4 _ _ _ _ ξ
  rw [sig1_mk4, relNorm_mk4, relNorm_mk4, qalg_conj]
  exact qalg_ext (by ring) (by ring)

/-- **Page 105**: `N((id_{A₁} ⊗ σ_{A₂})(ξ)) = N(ξ)‾`. -/
@[montpellier "84, 105"]
theorem relNorm_sig2 (b₁ c₁ b₂ c₂ : R) (ξ : QTens b₁ c₁ b₂ c₂) :
    relNorm b₁ c₁ b₂ c₂ (sig2 b₁ c₁ b₂ c₂ ξ) = conj _ _ (relNorm b₁ c₁ b₂ c₂ ξ) := by
  obtain ⟨p, q, r, s, rfl⟩ := exists_mk4 _ _ _ _ ξ
  rw [sig2_mk4, relNorm_mk4, relNorm_mk4, qalg_conj]
  exact qalg_ext (by ring) (by ring)

/-- **Page 105**: `N(ξ̄) = N(ξ)`. -/
@[montpellier "84, 105"]
theorem relNorm_barT (b₁ c₁ b₂ c₂ : R) (ξ : QTens b₁ c₁ b₂ c₂) :
    relNorm b₁ c₁ b₂ c₂ (barT b₁ c₁ b₂ c₂ ξ) = relNorm b₁ c₁ b₂ c₂ ξ := by
  obtain ⟨p, q, r, s, rfl⟩ := exists_mk4 _ _ _ _ ξ
  rw [barT_mk4, relNorm_mk4, relNorm_mk4]
  exact qalg_ext (by ring) (by ring)

/-- **The margin of page 105**: `N_{A₁⊗A₂/A}(i(η)) = η²`. -/
@[montpellier "84, 105"]
theorem relNorm_prodMap (b₁ c₁ b₂ c₂ : R) (η : QProd b₁ c₁ b₂ c₂) :
    relNorm b₁ c₁ b₂ c₂ (prodMap b₁ c₁ b₂ c₂ η) = η ^ 2 := by
  obtain ⟨l, m, rfl⟩ := exists_coords _ _ η
  rw [prodMap_mk4, relNorm_mk4,
    pow_two (algebraMap R (QProd b₁ c₁ b₂ c₂) l + algebraMap R _ m * U _ _), qalg_mul]
  exact qalg_ext (by ring) (by ring)

/-- **Page 104**: the trace `A₁ ⊗ A₂ → A` is a homomorphism of `A`-modules,
`Tr(i(η) ξ) = η Tr(ξ)`. -/
@[montpellier "84, 104"]
theorem relTrace_prodMap_mul (b₁ c₁ b₂ c₂ : R) (η : QProd b₁ c₁ b₂ c₂)
    (ξ : QTens b₁ c₁ b₂ c₂) :
    relTrace b₁ c₁ b₂ c₂ (prodMap b₁ c₁ b₂ c₂ η * ξ) = η * relTrace b₁ c₁ b₂ c₂ ξ := by
  obtain ⟨l, m, rfl⟩ := exists_coords _ _ η
  obtain ⟨p, q, r, s, rfl⟩ := exists_mk4 _ _ _ _ ξ
  rw [prodMap_mk4, mk4_mul, relTrace_mk4, relTrace_mk4, qalg_mul]
  exact qalg_ext (by ring) (by ring)

/-- **The margin of page 104**: `Tr(ξ̄) = Tr(ξ)`. -/
@[montpellier "84, 104"]
theorem relTrace_barT (b₁ c₁ b₂ c₂ : R) (ξ : QTens b₁ c₁ b₂ c₂) :
    relTrace b₁ c₁ b₂ c₂ (barT b₁ c₁ b₂ c₂ ξ) = relTrace b₁ c₁ b₂ c₂ ξ := by
  obtain ⟨p, q, r, s, rfl⟩ := exists_mk4 _ _ _ _ ξ
  rw [barT_mk4, relTrace_mk4, relTrace_mk4]
  exact qalg_ext (by ring) rfl

/-- **The NB in the margin of page 104**: `Tr((σ_{A₁} ⊗ id_{A₂})(ξ)) = Tr(ξ)‾` (read on the
facsimile; the NB is partly struck and our transcription has `Tr(ξ̄)` on the right). -/
@[montpellier "84, 104"]
theorem relTrace_sig1 (b₁ c₁ b₂ c₂ : R) (ξ : QTens b₁ c₁ b₂ c₂) :
    relTrace b₁ c₁ b₂ c₂ (sig1 b₁ c₁ b₂ c₂ ξ) = conj _ _ (relTrace b₁ c₁ b₂ c₂ ξ) := by
  obtain ⟨p, q, r, s, rfl⟩ := exists_mk4 _ _ _ _ ξ
  rw [sig1_mk4, relTrace_mk4, relTrace_mk4, qalg_conj]
  exact qalg_ext (by ring) (by ring)

/-- **The NB in the margin of page 104**, its first formula (partly illegible):
`Tr((id_{A₁} ⊗ σ_{A₂})(ξ)) = Tr(ξ)‾`. -/
@[montpellier "84, 104"]
theorem relTrace_sig2 (b₁ c₁ b₂ c₂ : R) (ξ : QTens b₁ c₁ b₂ c₂) :
    relTrace b₁ c₁ b₂ c₂ (sig2 b₁ c₁ b₂ c₂ ξ) = conj _ _ (relTrace b₁ c₁ b₂ c₂ ξ) := by
  obtain ⟨p, q, r, s, rfl⟩ := exists_mk4 _ _ _ _ ξ
  rw [sig2_mk4, relTrace_mk4, relTrace_mk4, qalg_conj]
  exact qalg_ext (by ring) (by ring)

lemma tBasis_00 (b₁ c₁ b₂ c₂ : R) : tBasis b₁ c₁ b₂ c₂ (0, 0) = mk4 b₁ c₁ b₂ c₂ 1 0 0 0 := by
  rw [mk4_basis, one_smul, zero_smul, zero_smul, zero_smul, add_zero, add_zero, add_zero]

lemma tBasis_10 (b₁ c₁ b₂ c₂ : R) : tBasis b₁ c₁ b₂ c₂ (1, 0) = mk4 b₁ c₁ b₂ c₂ 0 1 0 0 := by
  rw [mk4_basis, one_smul, zero_smul, zero_smul, zero_smul, add_zero, add_zero, zero_add]

lemma tBasis_01 (b₁ c₁ b₂ c₂ : R) : tBasis b₁ c₁ b₂ c₂ (0, 1) = mk4 b₁ c₁ b₂ c₂ 0 0 1 0 := by
  rw [mk4_basis, one_smul, zero_smul, zero_smul, zero_smul, add_zero, zero_add, zero_add]

lemma tBasis_11 (b₁ c₁ b₂ c₂ : R) : tBasis b₁ c₁ b₂ c₂ (1, 1) = mk4 b₁ c₁ b₂ c₂ 0 0 0 1 := by
  rw [mk4_basis, one_smul, zero_smul, zero_smul, zero_smul, zero_add, zero_add, zero_add]

/-- **Page 105**, « la formule plus bénigne »:
`Tr_{A/𝒪}(Tr_{A₁⊗A₂/A}(ξ)) = Tr_{A₁⊗A₂/𝒪}(ξ)`. -/
@[montpellier "84, 105"]
theorem trace_relTrace (b₁ c₁ b₂ c₂ : R) (ξ : QTens b₁ c₁ b₂ c₂) :
    Algebra.trace R (QProd b₁ c₁ b₂ c₂) (relTrace b₁ c₁ b₂ c₂ ξ)
      = Algebra.trace R (QTens b₁ c₁ b₂ c₂) ξ := by
  obtain ⟨p, q, r, s, rfl⟩ := exists_mk4 _ _ _ _ ξ
  rw [relTrace_mk4, algebraTrace_coords, Algebra.trace_eq_matrix_trace (tBasis b₁ c₁ b₂ c₂),
    Matrix.trace, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Matrix.diag, Algebra.leftMulMatrix_eq_repr_mul, tBasis_00, tBasis_10, tBasis_01,
    tBasis_11, mk4_mul, repr_mk4, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  ring


omit [Nontrivial R] in
/-- The determinant of a `4 × 4` matrix. -/
lemma det_fin_four' (A : Matrix (Fin 4) (Fin 4) R) :
    A.det =
      A 0 0 * A 1 1 * A 2 2 * A 3 3 - A 0 0 * A 1 1 * A 2 3 * A 3 2
      - A 0 0 * A 1 2 * A 2 1 * A 3 3 + A 0 0 * A 1 2 * A 2 3 * A 3 1
      + A 0 0 * A 1 3 * A 2 1 * A 3 2 - A 0 0 * A 1 3 * A 2 2 * A 3 1
      - A 0 1 * A 1 0 * A 2 2 * A 3 3 + A 0 1 * A 1 0 * A 2 3 * A 3 2
      + A 0 1 * A 1 2 * A 2 0 * A 3 3 - A 0 1 * A 1 2 * A 2 3 * A 3 0
      - A 0 1 * A 1 3 * A 2 0 * A 3 2 + A 0 1 * A 1 3 * A 2 2 * A 3 0
      + A 0 2 * A 1 0 * A 2 1 * A 3 3 - A 0 2 * A 1 0 * A 2 3 * A 3 1
      - A 0 2 * A 1 1 * A 2 0 * A 3 3 + A 0 2 * A 1 1 * A 2 3 * A 3 0
      + A 0 2 * A 1 3 * A 2 0 * A 3 1 - A 0 2 * A 1 3 * A 2 1 * A 3 0
      - A 0 3 * A 1 0 * A 2 1 * A 3 2 + A 0 3 * A 1 0 * A 2 2 * A 3 1
      + A 0 3 * A 1 1 * A 2 0 * A 3 2 - A 0 3 * A 1 1 * A 2 2 * A 3 0
      - A 0 3 * A 1 2 * A 2 0 * A 3 1 + A 0 3 * A 1 2 * A 2 1 * A 3 0 := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.zero_mod, pow_zero, one_mul,
    Fin.succAbove_zero, Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, Fin.reduceSucc, Nat.one_mod, pow_one, neg_mul, Fin.succAbove,
    Fin.castSucc_zero, zero_lt_one, ↓reduceIte, Fin.castSucc_one, lt_self_iff_false,
    Fin.reduceCastSucc, Fin.lt_one_iff, Fin.reduceEq, Fin.reduceLT, Nat.mod_succ]
  ring

/-- The order `(1, U₁, U₂, U₁U₂)` of the basis `tBasis`. -/
noncomputable def tOrder : Fin 4 ≃ Fin 2 × Fin 2 :=
  Equiv.ofBijective ![(0, 0), (1, 0), (0, 1), (1, 1)] (by decide)

/-- **Page 105**: `N_{A/𝒪}(N_{A₁⊗A₂/A}(ξ)) = N_{A₁⊗A₂/𝒪}(ξ)`. His proof (pp. 105–106) goes
through `N_{A₁⊗A₂/𝒪}(ξ) = ξ₀ξ₁ξ₂ξ₃`; here it is a determinant. -/
@[montpellier "84, 105"]
theorem norm_relNorm (b₁ c₁ b₂ c₂ : R) (ξ : QTens b₁ c₁ b₂ c₂) :
    Algebra.norm R (relNorm b₁ c₁ b₂ c₂ ξ) = Algebra.norm R ξ := by
  obtain ⟨p, q, r, s, rfl⟩ := exists_mk4 _ _ _ _ ξ
  rw [relNorm_mk4, algebraNorm_coords, Algebra.norm_eq_matrix_det (tBasis b₁ c₁ b₂ c₂),
    ← Matrix.det_submatrix_equiv_self tOrder, det_fin_four']
  simp only [tOrder, Fin.isValue, Equiv.coe_ofBijective, Matrix.submatrix_apply,
    Matrix.cons_val_zero, Algebra.leftMulMatrix_eq_repr_mul, tBasis_00, mk4_mul, one_mul,
    zero_mul, sub_zero, add_zero, repr_mk4, Matrix.cons_val', Matrix.cons_val_fin_one,
    Matrix.cons_val_one, tBasis_10, zero_sub, Matrix.cons_val, tBasis_01, sub_self, tBasis_11,
    zero_add, mul_neg, neg_mul, neg_neg, sub_neg_eq_add]
  ring

end RelNorm

end Grothendieck.Folder84Conjugation

