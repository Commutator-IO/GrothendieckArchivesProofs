/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import Grothendieck.AlgebraicGeometry.Folder83
import Grothendieck.Attr

/-!
# Folder 83: identities in `M₂(k)` and in rank-4 algebras, statement by statement

Folder 83 of the Montpellier archive (« Icosaèdres, bi-icosaèdres et algèbres d'Azumaya de
rang 4 », 1982–1986). This file takes the statements of the runs « Azumaya rang 4 » (I), (II)
and (I bis) (pages 75–120 and 182–218) that are identities between traces and determinants,
and checks each one as it is written on the page, in `M₂(k)` over a commutative ring `k` (an
Azumaya algebra of rank 4 is locally `M₂`), or in an abstract algebra with the hypotheses the
page gives. Where the page is wrong, the false form is refuted by an explicit example and the
corrected form is proved under another name. Page numbers are those of our transcription
(`transcripts/83/batch-*.fr.tex` in the edition); the second transcription has scan = page + 1.

Notation of the pages: for `u, v`, `b = Tr u`, `c = det u`, `b' = Tr v`, `c' = det v`,
`t = Tr uv`, `δ = b² − 4c`, `δ' = b'² − 4c'`, `Q = t² − bb't + b²c' + b'²c − 4cc'`
(`Grothendieck.Folder83.Q`). For three elements `x, y, z` (page 183) `b, b', b''` are the
traces, `c, c', c''` the determinants, `t = Tr yz`, `t' = Tr zx`, `t'' = Tr xy`,
`τ = Tr xyz`, `τ' = Tr zyx`.

## Main results

* `polarise` (page 81, (6')) in any algebra with Hamilton–Cayley and (3), and
  `trace_sq_of_hc`, `det_add_of_sq_trace` (the remark of page 80, with the symmetry of
  `Tr(uv)` that its argument uses);
* `rho_identity`, `rho_line_two`, `rho_char_two`, `rho_sub_two` (pages 86–89, formula (11));
* `trace_conj_mul` and `root_of_Q_eq` (pages 88–90, 121–122: `τ ∈ {t, bb' − t}`);
* `isUnit_two_mul_sub_of_Q_eq_zero` (page 91, (14));
* `traceForm_page_ne` (page 92: the corner `t² − cc'` is wrong, `t² − 2cc'` is
  `Grothendieck.Folder83.traceForm_eq`), `disc_trace_B` (page 94: `−2Q`);
* `exists_of_two_unit`, `two_eq_zero_obstruction` (page 95);
* `trace_E12_mul_eq_zero_iff`, `not_commute_of_trace_eq_zero` (page 96);
* `disc_phi_two`, `disc_psi_two`, `discs_ne_rank_two`, `disc_psi_three` (pages 101–102: the two
  discriminants differ by the sign `(−1)^(rk B − 1)`, equal only in rank 3);
* `det_coords_eq_neg_Q`, `det_comm_eq_neg_Q`, `trace_comm_mul_eq_Q`,
  `mem_span_iff_Q_eq_zero` (pages 104–109: in `M₂(k)`, `1, u, v, uv` is a basis iff `Q` is
  a unit, and `uv ∈ k + ku + kv` iff `Q = 0` over any commutative ring);
* `rho_example` (page 115), `Q_idempotents`, `Q_of_nilpotent`, `realise_*` (pages 123–125);
* `tau_add`, `tau_sub`, `tau_mul`, `tau_mul_page_false`, `delta_sq_gram` (pages 183–188);
* `sigma_edge` (page 204), `trace_pow_succ_succ` (page 196);
* `delta_*`, `fricke_delta`, `fricke_corrected`, `delta_relation_defect`,
  `page77_relation_of_commute`, `page77_relation_noncomm`, `page77_relation_false`,
  `no_commutator_polynomial`, `no_delta_inv_polynomial` (page 77: the relation that the margin
  restricts to commuting `x, y` holds for them; it fails in general and holds for some pairs that
  do not commute);
* `lambda_retraction`, `lambda_section_of_retraction`, `lambda_pairing` (pages 171–175);
* `cube_det`, `cube_block_det` (page 218: the determinant is `512`, not `728`).
* `cr_relations` (pages 42–45, for the classical cross-ratio of four points of a line);
  `rhoQ_relations`, `rhoQ_page43_boxed_fails` (pages 40–45: with `u` and `ρ` computed from
  their definitions for four lines of `F²`, (5), (8) and (9) hold, and the boxed (7) holds for
  `ρ⁻¹`, not for `ρ`; the margin of page 43 asks for a check).

## Not formalised here

The geometric statements (dominance of page 85, the conic of pages 110–119, the stabiliser of
pages 113–114, the torsors of pages 126–136), whose coordinate cores are in
`Grothendieck.Folder83`. The cross-ratios of pages 38–45 in a general abelian category (`End V_i`
not commutative), beyond the case `V = F²`, `V_i = F`.

## References

* A. Grothendieck, Folder 83 of the Montpellier archive, pages 75–218.
-/

@[expose] public section

namespace Grothendieck.Folder83Rank4

open Matrix

/-! ## Abstract algebras with Hamilton–Cayley (pages 80–81) -/

section Abstract

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A]

/-- Page 81, (6'): polarising Hamilton–Cayley `x² − Tr(x)x + det(x) = 0` with the polarisation
(3) `det(u + v) = det u + det v + Tr u Tr v − Tr(uv)` gives
`uv + vu = Tr(v)u + Tr(u)v + (Tr(uv) − Tr u Tr v)1`. -/
@[montpellier "83, 81"]
theorem polarise (T : A →ₗ[k] k) (N : A → k)
    (hc : ∀ x : A, x * x - T x • x + algebraMap k A (N x) = 0)
    (h3 : ∀ x y : A, N (x + y) = N x + N y + (T x * T y - T (x * y))) (u v : A) :
    u * v + v * u = T v • u + T u • v + algebraMap k A (T (u * v) - T u * T v) := by
  have e : u * v + v * u - (T v • u + T u • v + algebraMap k A (T (u * v) - T u * T v)) =
      ((u + v) * (u + v) - T (u + v) • (u + v) + algebraMap k A (N (u + v))) -
        (u * u - T u • u + algebraMap k A (N u)) - (v * v - T v • v + algebraMap k A (N v)) := by
    rw [h3]
    simp only [add_mul, mul_add, map_add, add_smul, smul_add, map_sub, map_mul]
    abel
  rw [← sub_eq_zero, e, hc, hc, hc]
  abel

/-- Page 80, relation (4): from Hamilton–Cayley and `Tr 1 = 2`,
`(Tr u)² − Tr(u²) = 2 det u`. -/
@[montpellier "83, 80"]
theorem trace_sq_of_hc (T : A →ₗ[k] k) (N : A → k)
    (hc : ∀ x : A, x * x - T x • x + algebraMap k A (N x) = 0)
    (hT1 : T 1 = 2) (u : A) : T u ^ 2 - T (u * u) = 2 * N u := by
  have h := congrArg T (hc u)
  rw [map_add, map_sub, map_smul, Algebra.algebraMap_eq_smul_one, map_smul, hT1, map_zero,
    smul_eq_mul, smul_eq_mul] at h
  linear_combination -h

/-- The remark of page 80: when `2` is invertible, (1) and (2) give (3). The argument of the
page (two symmetric bilinear forms that agree on the diagonal agree) uses the symmetry
`Tr(uv) = Tr(vu)`, which is a hypothesis here. -/
@[montpellier "83, 80"]
theorem det_add_of_sq_trace (T : A →ₗ[k] k) (N : A → k)
    (hc : ∀ x : A, x * x - T x • x + algebraMap k A (N x) = 0)
    (hT1 : T 1 = 2) (hsym : ∀ x y : A, T (x * y) = T (y * x)) (h2 : IsUnit (2 : k))
    (u v : A) : N (u + v) = N u + N v + (T u * T v - T (u * v)) := by
  have huv := trace_sq_of_hc T N hc hT1 (u + v)
  have hu := trace_sq_of_hc T N hc hT1 u
  have hv := trace_sq_of_hc T N hc hT1 v
  have hs := hsym v u
  simp only [add_mul, mul_add, map_add] at huv
  have key : (2 : k) * (N (u + v) - (N u + N v + (T u * T v - T (u * v)))) = 0 := by
    linear_combination -huv + hu + hv - hs
  exact sub_eq_zero.1 ((h2.mul_right_eq_zero).1 key)

end Abstract

/-! ## Two elements of `M₂(k)` -/

section TwoByTwo

variable {k : Type*} [CommRing k]

/-- The quantity `Q` of a pair of `2 × 2` matrices: `Q(Tr u, det u, Tr v, det v, Tr uv)`. -/
def Quv (u v : Matrix (Fin 2) (Fin 2) k) : k :=
  Folder83.Q u.trace u.det v.trace v.det (u * v).trace

/-- Page 80, (3), in `M₂(k)`: `det(u + v) = det u + det v + Tr u Tr v − Tr(uv)`. -/
@[montpellier "83, 80"]
theorem det_add_fin_two (u v : Matrix (Fin 2) (Fin 2) k) :
    (u + v).det = u.det + v.det + (u.trace * v.trace - (u * v).trace) := by
  simp [det_fin_two, trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]; ring

/-- Pages 88–90 and 121–122: `Tr(u'v) = bb' − Tr(uv)` for the conjugate `u' = Tr(u)1 − u`. -/
@[montpellier "83, 90, 122"]
theorem trace_conj_mul (u v : Matrix (Fin 2) (Fin 2) k) :
    ((u.trace • (1 : Matrix (Fin 2) (Fin 2) k) - u) * v).trace = u.trace * v.trace -
      (u * v).trace := by
  simp only [sub_mul, smul_mul_assoc, one_mul, trace_sub, trace_smul, smul_eq_mul]

/-- Pages 88 and 121: on a domain, a second root `τ` with `Q(τ) = Q(t)` is `t` or `bb' − t`. -/
@[montpellier "83, 88, 121"]
theorem root_of_Q_eq {F : Type*} [CommRing F] [IsDomain F] (b c b' c' t τ : F)
    (h : Folder83.Q b c b' c' τ = Folder83.Q b c b' c' t) : τ = t ∨ τ = b * b' - t := by
  have : (τ - t) * (τ - (b * b' - t)) = 0 := by
    unfold Folder83.Q at h; linear_combination h
  rcases mul_eq_zero.1 this with h1 | h1
  · exact Or.inl (sub_eq_zero.1 h1)
  · exact Or.inr (sub_eq_zero.1 h1)

/-- Pages 86–87, the identity behind (11): `(2t − bb')² − δδ' = 4Q`. -/
@[montpellier "83, 87"]
theorem rho_identity (b c b' c' t : k) :
    (2 * t - b * b') ^ 2 - (b ^ 2 - 4 * c) * (b' ^ 2 - 4 * c') = 4 * Folder83.Q b c b' c' t := by
  unfold Folder83.Q; ring

/-- Page 87, the two lines of (11) agree:
`2((2t − bb')² + δδ')/((2t − bb')² − δδ') = (2t² − 2bb't + b²b'² − 2(b²c' + b'²c) + 8cc')/Q`. -/
@[montpellier "83, 87"]
theorem rho_line_two {F : Type*} [Field F] (b c b' c' t : F) (h2 : (2 : F) ≠ 0)
    (hQ : Folder83.Q b c b' c' t ≠ 0) :
    2 * ((2 * t - b * b') ^ 2 + (b ^ 2 - 4 * c) * (b' ^ 2 - 4 * c')) /
        ((2 * t - b * b') ^ 2 - (b ^ 2 - 4 * c) * (b' ^ 2 - 4 * c')) =
      (2 * t ^ 2 - 2 * b * b' * t + (b ^ 2 * b' ^ 2 - 2 * (b ^ 2 * c' + b' ^ 2 * c) + 8 * c * c'))
        / Folder83.Q b c b' c' t := by
  rw [rho_identity]
  have h4 : (4 : F) * Folder83.Q b c b' c' t ≠ 0 := by
    have : (4 : F) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero (mul_ne_zero h2 h2) hQ
  rw [div_eq_div_iff h4 hQ]
  unfold Folder83.Q; ring

/-- Page 87, (**) and (11'): `ρ₀ = ρ − 2 = δδ'/Q`. -/
@[montpellier "83, 87, 89"]
theorem rho_sub_two {F : Type*} [Field F] (b c b' c' t : F)
    (hQ : Folder83.Q b c b' c' t ≠ 0) :
    (2 * t ^ 2 - 2 * b * b' * t + (b ^ 2 * b' ^ 2 - 2 * (b ^ 2 * c' + b' ^ 2 * c) + 8 * c * c'))
        / Folder83.Q b c b' c' t - 2 =
      (b ^ 2 - 4 * c) * (b' ^ 2 - 4 * c') / Folder83.Q b c b' c' t := by
  rw [div_sub' hQ, div_left_inj₀ hQ]
  unfold Folder83.Q; ring

/-- Page 87: in characteristic `2` the numerator of (11) is `(bb')²` and its denominator
`t² − bb't + b²c' + b'²c`. -/
@[montpellier "83, 87"]
theorem rho_char_two (b c b' c' t : k) (h2 : (2 : k) = 0) :
    2 * t ^ 2 - 2 * b * b' * t + (b ^ 2 * b' ^ 2 - 2 * (b ^ 2 * c' + b' ^ 2 * c) + 8 * c * c')
        = (b * b') ^ 2 ∧
      Folder83.Q b c b' c' t = t ^ 2 - b * b' * t + (b ^ 2 * c' + b' ^ 2 * c) := by
  have h4 : (4 : k) = 0 := by linear_combination 2 * h2
  have h8 : (8 : k) = 0 := by linear_combination 4 * h2
  constructor
  · linear_combination (t ^ 2 - b * b' * t - (b ^ 2 * c' + b' ^ 2 * c)) * h2 + c * c' * h8
  · unfold Folder83.Q; linear_combination (-c * c') * h4

/-- Page 91, (14): if `t` is a root of `Q` and `δδ'` is a unit, then `2t − bb'` is a unit
(the two roots `t`, `bb' − t` are distinct everywhere). -/
@[montpellier "83, 91"]
theorem isUnit_two_mul_sub_of_Q_eq_zero (b c b' c' t : k) (hQ : Folder83.Q b c b' c' t = 0)
    (hδ : IsUnit ((b ^ 2 - 4 * c) * (b' ^ 2 - 4 * c'))) : IsUnit (2 * t - b * b') := by
  have h : (2 * t - b * b') ^ 2 = (b ^ 2 - 4 * c) * (b' ^ 2 - 4 * c') := by
    have := rho_identity b c b' c' t
    rw [hQ, mul_zero] at this; linear_combination this
  rw [← h] at hδ
  simpa using hδ

/-- Page 92: the bottom-right entry of the matrix of `Tr(αβ)` is `Tr((uv)²) = t² − 2cc'`
(`Grothendieck.Folder83.traceForm_eq`), not `t² − cc'` as written: for `c = c' = 1`, `t = 0`
over `ℚ` it is `−2`, not `−1`. -/
@[montpellier "83, 92"]
theorem traceForm_page_ne :
    Folder83.traceForm (0 : ℚ) 1 0 1 0 3 3 ≠ (0 : ℚ) ^ 2 - 1 * 1 := by
  rw [Folder83.traceForm_eq]; norm_num

/-- Page 94: the discriminant of `φ(x, y) = Tr(xy)` on `k1 + ku + kv` in the basis `1, u, v`
is `−2Q`. -/
@[montpellier "83, 94"]
theorem disc_trace_B (b c b' c' t : k) :
    !![2, b, b'; b, b ^ 2 - 2 * c, t; b', t, b' ^ 2 - 2 * c'].det =
      -2 * Folder83.Q b c b' c' t := by
  rw [det_fin_three]
  simp only [Fin.isValue, of_apply, cons_val', cons_val_zero, cons_val_fin_one, cons_val_one,
    cons_val, neg_mul]
  unfold Folder83.Q; ring

/-- Page 95: if `2` is invertible and `b² = 0`, there are `α`, `β` with `β` a unit, `α² = 0`
and `β(2α + b) = 0`. -/
@[montpellier "83, 95"]
theorem exists_of_two_unit (b : k) (h2 : IsUnit (2 : k)) (hb : b ^ 2 = 0) :
    ∃ α β : k, IsUnit β ∧ α ^ 2 = 0 ∧ β * (2 * α + b) = 0 := by
  obtain ⟨w, hw⟩ := h2
  refine ⟨-(w⁻¹ : kˣ) * b, 1, isUnit_one, ?_, ?_⟩
  · rw [neg_mul, neg_sq, mul_pow, hb, mul_zero]
  · have : (2 : k) * (w⁻¹ : kˣ) = 1 := by rw [← hw]; simp
    linear_combination (-b) * this

/-- Page 95: « faux si `2.1_k = 0` »: then such `α`, `β` force `b = 0`. -/
@[montpellier "83, 95"]
theorem two_eq_zero_obstruction (b α β : k) (h2 : (2 : k) = 0) (hβ : IsUnit β)
    (h : β * (2 * α + b) = 0) : b = 0 := by
  rw [h2, zero_mul, zero_add] at h
  exact (hβ.mul_right_eq_zero).1 h

/-- Page 95: and it does happen, `b = ε` in `𝔽₂[ε]`: `b² = 0`, `b ≠ 0`, `2 = 0`. -/
@[montpellier "83, 95"]
theorem two_eq_zero_example :
    (DualNumber.eps : DualNumber (ZMod 2)) ^ 2 = 0 ∧
      (DualNumber.eps : DualNumber (ZMod 2)) ≠ 0 ∧ (2 : DualNumber (ZMod 2)) = 0 := by
  refine ⟨by simp [sq], fun h => ?_, ?_⟩
  · have := congrArg TrivSqZeroExt.snd h
    simp at this
  · have h : (2 : ZMod 2) = 0 := rfl
    have h' := congrArg (algebraMap (ZMod 2) (DualNumber (ZMod 2))) h
    rwa [map_ofNat, map_zero] at h'

/-- The matrix `E₁₂`. -/
def e12 : Matrix (Fin 2) (Fin 2) k := !![0, 1; 0, 0]

/-- Page 96, for `u = E₁₂`: `Tr(ux) = 0` iff `x` stabilises the line `Im u = k e₁` (that is,
`x` is in the Borel subalgebra `B_u`). -/
@[montpellier "83, 96"]
theorem trace_E12_mul_eq_zero_iff (x : Matrix (Fin 2) (Fin 2) k) :
    (e12 * x).trace = 0 ↔ x 1 0 = 0 := by
  simp [e12, trace_fin_two, vecMul, dotProduct, Fin.sum_univ_two]

/-- Page 96: the gloss « i.e. `[x, u] = 0` » is wrong: `x = E₁₁` has `Tr(E₁₂x) = 0` and does
not commute with `E₁₂`. -/
@[montpellier "83, 96"]
theorem not_commute_of_trace_eq_zero [Nontrivial k] :
    (e12 * !![(1 : k), 0; 0, 0]).trace = 0 ∧
      !![(1 : k), 0; 0, 0] * e12 ≠ e12 * !![(1 : k), 0; 0, 0] := by
  refine ⟨by simp [e12, trace_fin_two], fun h => ?_⟩
  have := congrFun (congrFun h 0) 1
  simp [e12] at this

end TwoByTwo

/-! ## The two discriminants on a submodule containing `1` (pages 101–102, 107) -/

section Discriminants

variable {k : Type*} [CommRing k]

/-- Pages 101 and 117: in rank 2, the Gram matrix of `φ(x, y) = Tr(xy)` on `1, u` is
`[[2, b], [b, b² − 2c]]`, of determinant `δ = b² − 4c`. -/
@[montpellier "83, 117"]
theorem disc_phi_two (b c : k) : !![2, b; b, b ^ 2 - 2 * c].det = b ^ 2 - 4 * c := by
  rw [det_fin_two_of]; ring

/-- Page 101: in rank 2, the Gram matrix of `ψ(x, y) = Tr x Tr y − Tr(xy)` on `1, u` is
`[[2, b], [b, 2c]]`, of determinant `4c − b² = −δ`. -/
@[montpellier "83, 101"]
theorem disc_psi_two (b c : k) : !![2, b; b, 2 * c].det = -(b ^ 2 - 4 * c) := by
  rw [det_fin_two_of]; ring

/-- Pages 101–102: « les deux formes ont même discriminant sur `B` » for `B ∋ 1` of any rank
is false in rank 2: for `u = diag(1, 0)` (`b = 1`, `c = 0`) the discriminants are `1` and
`−1`. They differ by the sign `(−1)^(rk B − 1)`; on `V ⊂ A^♮` the two forms are opposite
(`psi_eq_neg_phi`), not equal. -/
@[montpellier "83, 101–102"]
theorem discs_ne_rank_two :
    (!![2, 1; 1, 1 ^ 2 - 2 * 0] : Matrix (Fin 2) (Fin 2) ℚ).det ≠ !![2, 1; 1, 2 * 0].det := by
  rw [disc_phi_two, disc_psi_two]; norm_num

/-- Pages 102 and 107, rank 3: on `1, u, v` the Gram matrix of `ψ` is the polar matrix of
`det|_B`; its determinant is `−2Q`, the same as that of `φ` (`disc_trace_B`). This is the case
the page uses. -/
@[montpellier "83, 102, 107"]
theorem disc_psi_three (b c b' c' t : k) :
    !![2, b, b'; b, 2 * c, b * b' - t; b', b * b' - t, 2 * c'].det =
      -2 * Folder83.Q b c b' c' t := by
  rw [det_fin_three]
  simp only [Fin.isValue, of_apply, cons_val', cons_val_zero, cons_val_fin_one, cons_val_one,
    cons_val, neg_mul]
  unfold Folder83.Q; ring

/-- Page 102: on trace-zero elements the two forms are opposite: `ψ(u, ξ) = −φ(u, ξ)` when
`Tr ξ = 0`; hence `B^⊥(φ) = B^⊥(ψ)` for `B ∋ 1`. -/
@[montpellier "83, 102"]
theorem psi_eq_neg_phi (u ξ : Matrix (Fin 2) (Fin 2) k) (hξ : ξ.trace = 0) :
    u.trace * ξ.trace - (u * ξ).trace = -(u * ξ).trace := by
  rw [hξ, mul_zero, zero_sub]

end Discriminants

/-! ## Rank-3 submodules of `M₂(k)` (pages 104–109) -/

section RankThree

variable {k : Type*} [CommRing k]

/-- The coordinates of a `2 × 2` matrix in the basis `E₁₁, E₁₂, E₂₁, E₂₂`. -/
def coords (x : Matrix (Fin 2) (Fin 2) k) : Fin 4 → k := ![x 0 0, x 0 1, x 1 0, x 1 1]

/-- The `4 × 4` matrix whose columns are the coordinates of `a, b, c, d`. -/
def C4 (a b c d : Matrix (Fin 2) (Fin 2) k) : Matrix (Fin 4) (Fin 4) k :=
  Matrix.of fun i j => coords (![a, b, c, d] j) i

/-- Pages 98 and 109, in coordinates: the determinant of `1, u, v, uv` in the basis of
elementary matrices is `−Q`. Hence `1, u, v, uv` is a basis of `M₂(k)` iff `Q` is a unit,
over any commutative ring (condition (v) of the Corollary of page 109). -/
@[montpellier "83, 98, 109"]
theorem det_coords_eq_neg_Q (u v : Matrix (Fin 2) (Fin 2) k) :
    (C4 1 u v (u * v)).det = -Quv u v := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, Matrix.submatrix, Fin.succAbove, C4, coords,
    Quv, Folder83.Q, trace_fin_two, det_fin_two, Matrix.mul_apply]
  ring

/-- Page 109, (v) ⟺ (ii): `1, u, v, uv` is a basis of `M₂(k)` iff `Q` is a unit. -/
@[montpellier "83, 109"]
theorem isUnit_det_coords_iff (u v : Matrix (Fin 2) (Fin 2) k) :
    IsUnit (C4 1 u v (u * v)).det ↔ IsUnit (Quv u v) := by
  rw [det_coords_eq_neg_Q, IsUnit.neg_iff]

/-- Page 105, `δ_B = det|_D` in coordinates: the commutator `[u, v]` is orthogonal to
`1, u, v` for `φ`, and `det [u, v] = −Q`. -/
@[montpellier "83, 105"]
theorem det_comm_eq_neg_Q (u v : Matrix (Fin 2) (Fin 2) k) :
    (u * v - v * u).det = -Quv u v := by
  simp [det_fin_two, Quv, Folder83.Q, trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- The commutator is orthogonal to `1`, `u` and `v` for the trace form. -/
theorem trace_comm_orth (u v : Matrix (Fin 2) (Fin 2) k) :
    (u * v - v * u).trace = 0 ∧ (u * (u * v - v * u)).trace = 0 ∧
      (v * (u * v - v * u)).trace = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Pages 98 and 104: `Tr([u, v] uv) = Q`, the generator of the discriminant ideal of the
quaternion ring with basis `1, u, v, uv`. -/
@[montpellier "83, 98, 104"]
theorem trace_comm_mul_eq_Q (u v : Matrix (Fin 2) (Fin 2) k) :
    ((u * v - v * u) * (u * v)).trace = Quv u v := by
  simp [trace_fin_two, Quv, Folder83.Q, det_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  ring

omit [CommRing k] in
lemma coords_injective : Function.Injective (coords : Matrix (Fin 2) (Fin 2) k → Fin 4 → k) := by
  intro x y h
  ext i j
  fin_cases i <;> fin_cases j
  · exact congrFun h 0
  · exact congrFun h 1
  · exact congrFun h 2
  · exact congrFun h 3

lemma coords_add (x y : Matrix (Fin 2) (Fin 2) k) : coords (x + y) = coords x + coords y := by
  ext i; fin_cases i <;> simp [coords]

lemma coords_smul (a : k) (x : Matrix (Fin 2) (Fin 2) k) : coords (a • x) = a • coords x := by
  ext i; fin_cases i <;> simp [coords]

lemma C4_mulVec (a b c d : Matrix (Fin 2) (Fin 2) k) (y : Fin 4 → k) :
    C4 a b c d *ᵥ y = coords (y 0 • a + y 1 • b + y 2 • c + y 3 • d) := by
  ext i
  simp only [coords_add, coords_smul]
  fin_cases i <;> simp [C4, coords, mulVec, dotProduct, Fin.sum_univ_four] <;> ring

lemma C4_last (a b c d d' : Matrix (Fin 2) (Fin 2) k) (y : Fin 4 → k)
    (hy : C4 a b c d' *ᵥ y = coords d) :
    C4 a b c d = C4 a b c d' * !![1, 0, 0, y 0; 0, 1, 0, y 1; 0, 0, 1, y 2; 0, 0, 0, y 3] := by
  ext i j
  fin_cases j
  · simp [C4, Matrix.mul_apply, Fin.sum_univ_four]
  · simp [C4, Matrix.mul_apply, Fin.sum_univ_four]
  · simp [C4, Matrix.mul_apply, Fin.sum_univ_four]
  · have hi := congrFun hy i
    simpa [C4, Matrix.mul_apply, Fin.sum_univ_four, mulVec, dotProduct, mul_comm] using hi.symm

lemma det_last (y0 y1 y2 y3 : k) :
    (!![1, 0, 0, y0; 0, 1, 0, y1; 0, 0, 1, y2; 0, 0, 0, y3] : Matrix (Fin 4) (Fin 4) k).det
      = y3 := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, Matrix.submatrix, Fin.succAbove]

/-- Pages 104–108, (ii) ⟺ (iii) over any commutative ring, settling the doubt of page 106 for
the implication (iii) ⟹ (ii) (« je ne suis pas si sûr que c'est vrai, sauf sur un corps (ou
un anneau réduit) »): if `1, u, v` extend to a basis `1, u, v, w` of `M₂(k)` (so that
`B = k1 + ku + kv` is a direct summand of rank 3), then `B` is a subalgebra, i.e.
`uv ∈ B`, iff `Q = 0`. No reducedness is needed. -/
@[montpellier "83, 104–108"]
theorem mem_span_iff_Q_eq_zero (u v w : Matrix (Fin 2) (Fin 2) k)
    (hw : IsUnit (C4 1 u v w).det) :
    (∃ a b c : k, u * v = a • 1 + b • u + c • v) ↔ Quv u v = 0 := by
  obtain ⟨y, hCy⟩ : ∃ y, C4 1 u v w *ᵥ y = coords (u * v) :=
    ⟨(C4 1 u v w)⁻¹ *ᵥ coords (u * v), by rw [mulVec_mulVec, mul_nonsing_inv _ hw, one_mulVec]⟩
  have hdet : (C4 1 u v (u * v)).det = (C4 1 u v w).det * y 3 := by
    have e2 := congrArg Matrix.det (C4_last 1 u v (u * v) w y hCy)
    rw [det_mul, det_last] at e2
    exact e2
  have hQ : Quv u v = -((C4 1 u v w).det * y 3) := by
    rw [← hdet, det_coords_eq_neg_Q, neg_neg]
  have hinj : ∀ a b : Fin 4 → k, C4 1 u v w *ᵥ a = C4 1 u v w *ᵥ b → a = b := by
    intro a b h
    have h' := congrArg (fun z => (C4 1 u v w)⁻¹ *ᵥ z) h
    simp only [mulVec_mulVec, nonsing_inv_mul _ hw, one_mulVec] at h'
    exact h'
  constructor
  · rintro ⟨a, b, c, h⟩
    have h4 : C4 1 u v w *ᵥ ![a, b, c, 0] = coords (u * v) := by
      rw [C4_mulVec, h]; simp
    have hy' : y = ![a, b, c, 0] := hinj _ _ (hCy.trans h4.symm)
    rw [hQ, hy']; simp
  · intro h0
    have hy3 : y 3 = 0 := by
      rw [hQ, neg_eq_zero] at h0
      exact (hw.mul_right_eq_zero).1 h0
    refine ⟨y 0, y 1, y 2, coords_injective ?_⟩
    rw [← hCy, C4_mulVec, hy3, zero_smul, add_zero]

end RankThree

/-! ## The example of page 115 and the three type cases of pages 123–125 -/

section Realisation

variable {k : Type*} [CommRing k]

/-- Page 115: for `H'` given by `{0, ∞}` (`v = diag(1, 0)`) and `H` by `Z² − bZ + c`
(`u` the companion matrix), `Q = c`, so `ρ₀ = δ/c` and `ρ = b²/c − 2`. -/
@[montpellier "83, 115"]
theorem rho_example {F : Type*} [Field F] (b c : F) (hc : c ≠ 0) :
    Quv !![0, -c; 1, b] !![(1 : F), 0; 0, 0] = c ∧
      (b ^ 2 - 4 * c) * ((1 : F) ^ 2 - 4 * 0) / c + 2 = b ^ 2 / c - 2 := by
  refine ⟨?_, ?_⟩
  · simp [Quv, Folder83.Q, trace_fin_two, det_fin_two]
  · field_simp; ring

/-- Page 123, case 1°): for two idempotents (`b = b' = 1`, `c = c' = 0`), `Q = t(t − 1)`. -/
@[montpellier "83, 123"]
theorem Q_idempotents (t : k) : Folder83.Q 1 0 1 0 t = t * (t - 1) := by
  unfold Folder83.Q; ring

/-- Page 123, cases 2°) and 3°): as soon as `v² = 0` (`b' = c' = 0`), `Q = t²`, whatever
`u`. -/
@[montpellier "83, 97, 123"]
theorem Q_of_nilpotent (b c t : k) : Folder83.Q b c 0 0 t = t ^ 2 := by
  unfold Folder83.Q; ring

/-- Page 124: for rank-one endomorphisms `u = x' ⊗ x`, `v = y' ⊗ y` (`u(z) = ⟨z, x'⟩x`),
`Tr(uv) = ⟨x, y'⟩⟨y, x'⟩`. -/
@[montpellier "83, 124"]
theorem trace_rank_one (x x' y y' : Fin 2 → k) :
    (vecMulVec x x' * vecMulVec y y').trace = (x' ⬝ᵥ y) * (y' ⬝ᵥ x) := by
  simp [vecMulVec, trace_fin_two, Matrix.mul_apply, dotProduct, Fin.sum_univ_two]; ring

/-- Pages 124–125, 1°): for every `t` there are idempotents `u`, `v` of rank one with
`Tr(uv) = t` (over any commutative ring). -/
@[montpellier "83, 124–125"]
theorem realise_projectors (t : k) :
    let u : Matrix (Fin 2) (Fin 2) k := !![1, 0; 0, 0]
    let v : Matrix (Fin 2) (Fin 2) k := !![t, 1 - t; t, 1 - t]
    u * u = u ∧ v * v = v ∧ v.trace = 1 ∧ v.det = 0 ∧ (u * v).trace = t := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp
  · ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
  · simp [trace_fin_two]
  · simp [det_fin_two]; ring
  · simp [trace_fin_two]

/-- Pages 124–125, 2°): over a field, for every `t` there are an idempotent `u = E₁₁` and a
non-zero `v` with `v² = 0` and `Tr(uv) = t`. -/
@[montpellier "83, 124–125"]
theorem realise_projector_nilpotent {F : Type*} [Field F] (t : F) :
    ∃ v : Matrix (Fin 2) (Fin 2) F, v * v = 0 ∧ v ≠ 0 ∧ (!![1, 0; 0, 0] * v).trace = t := by
  by_cases ht : t = 0
  · refine ⟨!![0, 0; 1, 0], ?_, fun h => ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp
    · simpa using congrFun (congrFun h 1) 0
    · simp [trace_fin_two, ht]
  · refine ⟨!![t, -t; t, -t], ?_, fun h => ht ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp
    · simpa using congrFun (congrFun h 0) 0
    · simp [trace_fin_two]

/-- Pages 124–125, 3°): over a field, for every `t` there are non-zero `u = E₁₂`, `v` with
`u² = v² = 0` and `Tr(uv) = t`. -/
@[montpellier "83, 124–125"]
theorem realise_nilpotents {F : Type*} [Field F] (t : F) :
    ∃ v : Matrix (Fin 2) (Fin 2) F, v * v = 0 ∧ v ≠ 0 ∧ (!![0, 1; 0, 0] * v).trace = t := by
  by_cases ht : t = 0
  · refine ⟨!![0, 1; 0, 0], ?_, fun h => ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp
    · simpa using congrFun (congrFun h 0) 1
    · simp [trace_fin_two, ht]
  · refine ⟨!![0, 0; t, 0], ?_, fun h => ht ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp
    · simpa using congrFun (congrFun h 1) 0
    · simp [trace_fin_two]

end Realisation

/-! ## Three and four matrices: the station (I bis) (pages 182–204) -/

section Traces

variable {k : Type*} [CommRing k]

/-- The polynomial `Π` boxed on page 188, as written. -/
def piPage (b b' b'' c c' c'' t t' t'' : k) : k :=
  t * t' * t'' + (c * t ^ 2 + c' * t' ^ 2 + c'' * t'' ^ 2) +
    (b ^ 2 * c' * c'' + b' ^ 2 * c'' * c + b'' ^ 2 * c * c') -
    (b' * b'' * c * t + b'' * b * c' * t' + b * b' * c'' * t'')

/-- Page 183: `τ + τ' = Σ = bt + b't' + b''t'' − bb'b''`. -/
@[montpellier "83, 183, 188"]
theorem tau_add (x y z : Matrix (Fin 2) (Fin 2) k) :
    (x * y * z).trace + (z * y * x).trace =
      x.trace * (y * z).trace + y.trace * (z * x).trace + z.trace * (x * y).trace -
        x.trace * y.trace * z.trace := by
  simp [trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]; ring

/-- Pages 184–188: `τ − τ' = Tr([x, y]z)` is, up to the sign fixed by the orientation, the
determinant of `1, x, y, z` in the basis of elementary matrices:
`τ − τ' = −det(1, x, y, z)`. -/
@[montpellier "83, 184–188"]
theorem tau_sub (x y z : Matrix (Fin 2) (Fin 2) k) :
    (x * y * z).trace - (z * y * x).trace = -(C4 1 x y z).det := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, Matrix.submatrix, Fin.succAbove, C4, coords,
    trace_fin_two, Matrix.mul_apply]
  ring

/-- Page 188, corrected: `ττ' = Π − 4cc'c''`. The polynomial boxed on the page lacks the term
`−4cc'c''` (both transcriptions agree); see `tau_mul_page_false`. -/
@[montpellier "83, 188"]
theorem tau_mul (x y z : Matrix (Fin 2) (Fin 2) k) :
    (x * y * z).trace * (z * y * x).trace =
      piPage x.trace y.trace z.trace x.det y.det z.det (y * z).trace (z * x).trace
        (x * y).trace - 4 * x.det * y.det * z.det := by
  simp [piPage, trace_fin_two, det_fin_two, Matrix.mul_apply, Fin.sum_univ_two]; ring

/-- Page 188 as written is false: for `x = y = z = 1` in `M₂(ℚ)`, `ττ' = 4` but the boxed `Π`
is `8`. -/
@[montpellier "83, 188"]
theorem tau_mul_page_false :
    let x : Matrix (Fin 2) (Fin 2) ℚ := 1
    (x * x * x).trace * (x * x * x).trace ≠
      piPage x.trace x.trace x.trace x.det x.det x.det (x * x).trace (x * x).trace
        (x * x).trace := by
  simp [piPage]; norm_num

/-- Page 187: `Δ² = (τ − τ')²` is the Gram determinant of `ψ(a, b) = Tr a Tr b − Tr(ab)` on
`1, x, y, z`. -/
@[montpellier "83, 187"]
theorem delta_sq_gram (x y z : Matrix (Fin 2) (Fin 2) k) :
    ((x * y * z).trace - (z * y * x).trace) ^ 2 =
      !![2, x.trace, y.trace, z.trace;
        x.trace, 2 * x.det, x.trace * y.trace - (x * y).trace,
          x.trace * z.trace - (z * x).trace;
        y.trace, x.trace * y.trace - (x * y).trace, 2 * y.det,
          y.trace * z.trace - (y * z).trace;
        z.trace, x.trace * z.trace - (z * x).trace, y.trace * z.trace - (y * z).trace,
          2 * z.det].det := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, Matrix.submatrix, Fin.succAbove,
    trace_fin_two, det_fin_two, Matrix.mul_apply]
  ring

/-- Page 204: the relation `(R_a)`, `Tr(XᵢXⱼXₖXₗ) + Tr(XⱼXᵢXₖXₗ) = σ_a`, which is (6') applied to
`XᵢXⱼ + XⱼXᵢ`. -/
@[montpellier "83, 204"]
theorem sigma_edge (xi xj xk xl : Matrix (Fin 2) (Fin 2) k) :
    (xi * xj * xk * xl).trace + (xj * xi * xk * xl).trace =
      (xk * xl).trace * (xi * xj).trace + xi.trace * (xj * xk * xl).trace +
        xj.trace * (xk * xl * xi).trace - xi.trace * xj.trace * (xk * xl).trace := by
  simp [trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]; ring

/-- Hamilton–Cayley in `M₂(k)`: `u² = Tr(u)u − det(u)1`. -/
theorem sq_eq (u : Matrix (Fin 2) (Fin 2) k) : u * u = u.trace • u - u.det • 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [trace_fin_two, det_fin_two, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Page 196: `Tr(uⁿ)` is a polynomial in `Tr u` and `det u`, through
`Tr(uⁿ⁺²) = Tr u Tr(uⁿ⁺¹) − det u Tr(uⁿ)`. -/
@[montpellier "83, 196"]
theorem trace_pow_succ_succ (u : Matrix (Fin 2) (Fin 2) k) (n : ℕ) :
    (u ^ (n + 2)).trace = u.trace * (u ^ (n + 1)).trace - u.det * (u ^ n).trace := by
  rw [pow_add, pow_two, sq_eq, mul_sub, mul_smul_comm, mul_smul_comm, mul_one, trace_sub,
    trace_smul, trace_smul, pow_succ, smul_eq_mul, smul_eq_mul]

end Traces

/-! ## The function `δ` on `A^*/k^*` (pages 75–77) -/

section Delta

variable {F : Type*} [Field F]

/-- Page 77: `δ(x̄) = (b² − 4c)/c` with `b = Tr x`, `c = det x`. -/
def delta (x : Matrix (Fin 2) (Fin 2) F) : F := (x.trace ^ 2 - 4 * x.det) / x.det

/-- Page 77: `δ` is defined on `A^*/k^*`: `δ(λx) = δ(x)`. -/
@[montpellier "83, 77"]
theorem delta_smul (a : F) (ha : a ≠ 0) (x : Matrix (Fin 2) (Fin 2) F) :
    delta (a • x) = delta x := by
  by_cases hx : x.det = 0
  · simp [delta, hx]
  · simp only [delta, trace_smul, det_smul, Fintype.card_fin, smul_eq_mul]
    field_simp

/-- Page 77: `δ(xy) = δ(yx)`. -/
@[montpellier "83, 77"]
theorem delta_mul_comm (x y : Matrix (Fin 2) (Fin 2) F) : delta (x * y) = delta (y * x) := by
  simp only [delta, trace_mul_comm x y, det_mul, mul_comm x.det]

/-- Page 77: `δ(1) = 0`. -/
@[montpellier "83, 77"]
theorem delta_one : delta (1 : Matrix (Fin 2) (Fin 2) F) = 0 := by
  simp [delta]; norm_num

/-- Page 77: `δ(x⁻¹) = δ(x)`. -/
@[montpellier "83, 77"]
theorem delta_inv (x : Matrix (Fin 2) (Fin 2) F) : delta x⁻¹ = delta x := by
  by_cases hx : x.det = 0
  · simp [delta, inv_def, hx]
  · rw [inv_def, Ring.inverse_eq_inv', delta_smul _ (inv_ne_zero hx)]
    simp [delta, adjugate_fin_two, trace_fin_two, det_fin_two]
    ring

/-- Page 77: `δ(x²) = δ(x)² + 4δ(x)`. -/
@[montpellier "83, 77"]
theorem delta_sq (x : Matrix (Fin 2) (Fin 2) F) (hx : x.det ≠ 0) :
    delta (x * x) = delta x ^ 2 + 4 * delta x := by
  have htr : (x * x).trace = x.trace ^ 2 - 2 * x.det := by
    rw [sq_eq, trace_sub, trace_smul, trace_smul, trace_one]; simp; ring
  simp only [delta, htr, det_mul]
  field_simp; ring

/-- Page 77, corrected: with `x' = Tr(x)1 − x` and `κ = Tr(xyx⁻¹y⁻¹) = Tr(xyx'y')/(det x det y)`,
the exact relation is `δ(xy) + δ(xy⁻¹) = δxδy + 2(δx + δy) + 2(κ − 2)`; multiplied by
`det x det y` it is the polynomial identity below. The page's relation (without `2(κ − 2)`),
marked « si `x, y` commutent seulement ??? — À vérifier ! », holds exactly when `κ = 2`. -/
theorem fricke_corrected {k : Type*} [CommRing k] (x y : Matrix (Fin 2) (Fin 2) k) :
    let x' := x.trace • (1 : Matrix (Fin 2) (Fin 2) k) - x
    let y' := y.trace • (1 : Matrix (Fin 2) (Fin 2) k) - y
    (x * y).trace ^ 2 + (x * y').trace ^ 2 =
      x.trace ^ 2 * y.trace ^ 2 - 2 * x.trace ^ 2 * y.det - 2 * y.trace ^ 2 * x.det +
        2 * (x * y * x' * y').trace + 4 * x.det * y.det := by
  simp [trace_fin_two, det_fin_two, Matrix.mul_apply, Fin.sum_univ_two]; ring

/-- Page 77, corrected, in terms of `δ`: for `x`, `y` invertible,
`δ(xy) + δ(xy⁻¹) = δxδy + 2(δx + δy) + 2(κ − 2)` with `κ = Tr(xyx⁻¹y⁻¹)`. -/
theorem delta_relation_defect (x y : Matrix (Fin 2) (Fin 2) F) (hx : x.det ≠ 0)
    (hy : y.det ≠ 0) :
    delta (x * y) + delta (x * y⁻¹) =
      delta x * delta y + 2 * (delta x + delta y) + 2 * ((x * y * x⁻¹ * y⁻¹).trace - 2) := by
  have hx' := hx
  have hy' := hy
  rw [det_fin_two] at hx' hy'
  have hx'' : x 0 0 * x 1 1 - x 1 0 * x 0 1 ≠ 0 := by rwa [mul_comm (x 1 0)]
  have hy'' : y 0 0 * y 1 1 - y 1 0 * y 0 1 ≠ 0 := by rwa [mul_comm (y 1 0)]
  simp only [delta, inv_def, Ring.inverse_eq_inv', adjugate_fin_two, det_mul, det_smul,
    det_fin_two, trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one, smul_eq_mul, Fintype.card_fin]
  field_simp
  ring

/-- Page 77: `δ(xy) + δ(xy⁻¹) = δ(x)δ(y) + 2(δ(x) + δ(y))` holds when `x`, `y` commute, the case
to which the margin (« si `x, y` commutent seulement ??? — À vérifier ! ») restricts it. -/
@[montpellier "83, 77"]
theorem page77_relation_of_commute (x y : Matrix (Fin 2) (Fin 2) F) (hx : x.det ≠ 0)
    (hy : y.det ≠ 0) (hxy : Commute x y) :
    delta (x * y) + delta (x * y⁻¹) = delta x * delta y + 2 * (delta x + delta y) := by
  have h1 : x * y * x⁻¹ * y⁻¹ = 1 := by
    rw [hxy.eq, Matrix.mul_assoc y, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hx),
      Matrix.mul_one, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hy)]
  rw [delta_relation_defect x y hx hy, h1, trace_one, Fintype.card_fin]
  norm_num

/-- Page 77: the « seulement » of the margin is too strong: `x = [[1, 1], [0, 1]]` and
`y = diag(2, 1)` do not commute, and the relation holds for them (`κ = 2`). -/
@[montpellier "83, 77"]
theorem page77_relation_noncomm :
    let x : Matrix (Fin 2) (Fin 2) ℚ := !![1, 1; 0, 1]
    let y : Matrix (Fin 2) (Fin 2) ℚ := !![2, 0; 0, 1]
    let yi : Matrix (Fin 2) (Fin 2) ℚ := !![1 / 2, 0; 0, 1]
    y * yi = 1 ∧ ¬ Commute x y ∧
      delta (x * y) + delta (x * yi) = delta x * delta y + 2 * (delta x + delta y) := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num
  · intro h
    have := congrFun (congrFun h.eq 0) 1
    norm_num [Matrix.mul_apply, Fin.sum_univ_two] at this
  · norm_num [delta, trace_fin_two, det_fin_two]

/-- Page 77: the relation `δ(xy) + δ(xy⁻¹) = δ(x)δ(y) + 2(δ(x) + δ(y))`, taken for all `x, y`,
fails for `x = [[1, 1], [0, 1]]`, `y = [[1, 0], [1, 1]]` (`y⁻¹ = [[1, 0], [−1, 1]]`): the left
side is `5 + (−3) = 2`, the right side `0`. The page doubts this general form (its margin
restricts the relation to commuting `x, y`); the example confirms the doubt. -/
@[montpellier "83, 77"]
theorem page77_relation_false :
    let x : Matrix (Fin 2) (Fin 2) ℚ := !![1, 1; 0, 1]
    let y : Matrix (Fin 2) (Fin 2) ℚ := !![1, 0; 1, 1]
    let yi : Matrix (Fin 2) (Fin 2) ℚ := !![1, 0; -1, 1]
    y * yi = 1 ∧ delta (x * y) + delta (x * yi) ≠ delta x * delta y + 2 * (delta x + delta y) := by
  refine ⟨?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp
  · simp [delta, trace_fin_two, det_fin_two]; norm_num

/-- Page 77: there is no polynomial `P` with `(x*y)² − P(δx, δy, δ(xy)) (x*y) + 1 = 0` for the
commutator `x*y = xyx⁻¹y⁻¹`: for `x = [[1, 1], [0, 1]]` and `y = [[1, 0], [s, 1]]`, `s = 1` and
`s = −5`, the three values of `δ` are `0, 0, 5` in both cases, while the equation forces `P = 3`
and `P = 27`. -/
@[montpellier "83, 77"]
theorem no_commutator_polynomial :
    ¬ ∃ P : MvPolynomial (Fin 3) ℚ, ∀ x xi y yi : Matrix (Fin 2) (Fin 2) ℚ,
      x * xi = 1 → y * yi = 1 →
        (x * y * xi * yi) * (x * y * xi * yi) -
            MvPolynomial.eval ![delta x, delta y, delta (x * y)] P • (x * y * xi * yi) + 1 = 0 := by
  rintro ⟨P, hP⟩
  have h1 := congrFun (congrFun (hP !![1, 1; 0, 1] !![1, -1; 0, 1] !![1, 0; 1, 1]
    !![1, 0; -1, 1] (by ext i j; fin_cases i <;> fin_cases j <;> simp)
    (by ext i j; fin_cases i <;> fin_cases j <;> simp)) 0) 1
  have h2 := congrFun (congrFun (hP !![1, 1; 0, 1] !![1, -1; 0, 1] !![1, 0; -5, 1]
    !![1, 0; 5, 1] (by ext i j; fin_cases i <;> fin_cases j <;> simp)
    (by ext i j; fin_cases i <;> fin_cases j <;> simp)) 0) 1
  have e : (![delta !![(1 : ℚ), 1; 0, 1], delta !![(1 : ℚ), 0; -5, 1],
      delta (!![(1 : ℚ), 1; 0, 1] * !![1, 0; -5, 1])] : Fin 3 → ℚ) =
      ![delta !![(1 : ℚ), 1; 0, 1], delta !![(1 : ℚ), 0; 1, 1],
        delta (!![(1 : ℚ), 1; 0, 1] * !![1, 0; 1, 1])] := by
    ext i; fin_cases i <;> norm_num [delta, trace_fin_two, det_fin_two]
  rw [e] at h2
  simp at h1 h2
  linarith

/-- Page 77: `δ(xⁿyᵐ)` is not a polynomial in `δx, δy, δ(xy)` for `(n, m) = (1, −1)`: with the
same two pairs, `δ(xy⁻¹)` is `−3` and `45`. -/
@[montpellier "83, 77"]
theorem no_delta_inv_polynomial :
    ¬ ∃ P : MvPolynomial (Fin 3) ℚ, ∀ x y yi : Matrix (Fin 2) (Fin 2) ℚ,
      y * yi = 1 → delta (x * yi) = MvPolynomial.eval ![delta x, delta y, delta (x * y)] P := by
  rintro ⟨P, hP⟩
  have h1 := hP !![1, 1; 0, 1] !![1, 0; 1, 1] !![1, 0; -1, 1]
    (by ext i j; fin_cases i <;> fin_cases j <;> simp)
  have h2 := hP !![1, 1; 0, 1] !![1, 0; -5, 1] !![1, 0; 5, 1]
    (by ext i j; fin_cases i <;> fin_cases j <;> simp)
  have e : (![delta !![(1 : ℚ), 1; 0, 1], delta !![(1 : ℚ), 0; -5, 1],
      delta (!![(1 : ℚ), 1; 0, 1] * !![1, 0; -5, 1])] : Fin 3 → ℚ) =
      ![delta !![(1 : ℚ), 1; 0, 1], delta !![(1 : ℚ), 0; 1, 1],
        delta (!![(1 : ℚ), 1; 0, 1] * !![1, 0; 1, 1])] := by
    ext i; fin_cases i <;> norm_num [delta, trace_fin_two, det_fin_two]
  rw [e, ← h1] at h2
  simp [delta, trace_fin_two, det_fin_two] at h2
  norm_num at h2

end Delta

/-! ## The determinant of page 218 -/

/-- The `3 × 3` block of page 218. -/
def cubeBlock : Matrix (Fin 3) (Fin 3) ℚ := !![-1, 2, 2; 2, -1, 2; 2, 2, -1]

/-- Page 218: the `3 × 3` block has determinant `27`, as the page finds. -/
@[montpellier "83, 218"]
theorem cubeBlock_det : cubeBlock.det = 27 := by
  rw [cubeBlock, det_fin_three]; norm_num

/-- Page 218: the `6 × 6` determinant `det [[M, 1], [1, M]]` is `det(M² − 1) = 2⁹ = 512`, not
`det [[27, 1], [1, 27]] = 728` as computed on the page by treating the blocks as scalars. The
conclusion of the page (non-zero, prime to `3`) holds. -/
@[montpellier "83, 218"]
theorem cube_det : (Matrix.fromBlocks cubeBlock 1 1 cubeBlock).det = 512 := by
  have hM : cubeBlock * ((9 : ℚ)⁻¹ • cubeBlock) = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [cubeBlock, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  let _ : Invertible cubeBlock := invertibleOfRightInverse _ _ hM
  rw [det_fromBlocks₂₂, Matrix.one_mul, Matrix.mul_one, invOf_eq_right_inv hM,
    show cubeBlock - (9 : ℚ)⁻¹ • cubeBlock = (8 / 9 : ℚ) • cubeBlock by
      rw [show (8 / 9 : ℚ) = 1 - 9⁻¹ by norm_num, sub_smul, one_smul],
    det_smul, cubeBlock_det]
  norm_num


/-! ## The cross-ratio in the commutative case (pages 42–45) -/

section CrossRatio

variable {F : Type*} [Field F]

/-- The cross-ratio of four points of the affine line. -/
def cr (a b c d : F) : F := (c - a) * (d - b) / ((c - b) * (d - a))

/-- Pages 42–45, relations (5), (8) and (9) in the model of four distinct points of the line:
`ρ_{jikl} = ρ_{ijlk} = ρ_{ijkl}⁻¹`, `ρ_{ikjl} = 1 − ρ_{ijkl}`, and the invariance under double
transpositions (`ρ_{jilk} = ρ_{klij} = ρ_{ijkl}`), so that `𝔖₄` acts through `𝔖₃`. The general
relation (7) for an abelian category (« Faire vérification ») is not formalised. -/
@[montpellier "83, 42–45"]
theorem cr_relations (a b c d : F) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c)
    (hbd : b ≠ d) (hcd : c ≠ d) :
    cr b a c d = (cr a b c d)⁻¹ ∧ cr a b d c = (cr a b c d)⁻¹ ∧ cr a c b d = 1 - cr a b c d ∧
      cr b a d c = cr a b c d ∧ cr c d a b = cr a b c d := by
  have h1 : c - a ≠ 0 := sub_ne_zero.2 hac.symm
  have h2 : d - b ≠ 0 := sub_ne_zero.2 hbd.symm
  have h3 : c - b ≠ 0 := sub_ne_zero.2 hbc.symm
  have h4 : d - a ≠ 0 := sub_ne_zero.2 had.symm
  have h5 : b - a ≠ 0 := sub_ne_zero.2 hab.symm
  have h6 : d - c ≠ 0 := sub_ne_zero.2 hcd.symm
  have h7 : b - c ≠ 0 := sub_ne_zero.2 hbc
  have h8 : a - c ≠ 0 := sub_ne_zero.2 hac
  have h9 : b - d ≠ 0 := sub_ne_zero.2 hbd
  have h10 : a - b ≠ 0 := sub_ne_zero.2 hab
  have h11 : a - d ≠ 0 := sub_ne_zero.2 had
  have h12 : c - d ≠ 0 := sub_ne_zero.2 hcd
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [cr] <;> field_simp <;> ring

/-! ### The `u` and `ρ` of pages 40–42 for four lines of a plane

A quadralité with `V = F²` and `V_i = F`: four linear forms `φ_i = ⟨a_i, ·⟩`, any two of them
independent (`V → V_i × V_j` is an isomorphism). Here `u` and `ρ` are computed from their
definitions rather than identified with a cross-ratio of points. -/

/-- The linear form `x ↦ a₁x₁ + a₂x₂` on `F²`: the arrow `φ_i : V → V_i` for `a = a_i`. -/
def lf (a x : F × F) : F := a.1 * x.1 + a.2 * x.2

/-- `(−a₂, a₁)`, which spans the kernel of `lf a` when `a ≠ 0`. -/
def kerGen (a : F × F) : F × F := (-a.2, a.1)

/-- Page 40, (1): `u_{(i,j)(k,l)} : V_i ≃ V_j`, the isomorphism of (a) for the three arrows
`φ_i, φ_j, φ_k` (« abstraction de `φ_{i₄}` »): `y ↦ φ_j(x)` for the `x` with `φ_k(x) = 0` and
`φ_i(x) = y`, i.e. multiplication by `φ_j(x)/φ_i(x)` for `x` spanning `Ker φ_k`. The sign set by
the convention `Σ xᵢ = 0` of (a) is left out; it cancels in `ρ`. -/
def uQ (a b c : F × F) : F := lf b (kerGen c) / lf a (kerGen c)

/-- Page 42, (4): `ρ_{ijkl} = u_{ijlk}⁻¹ u_{ijkl} ∈ Aut V_i = F^*`. -/
def rhoQ (a b c d : F × F) : F := uQ a b c / uQ a b d

/-- Pages 42–45, relations (5), (8) (first line) and (9) for the `ρ` of (4), and (7) for `ρ⁻¹`:
`ρ_{ijlk} = ρ_{jikl} = ρ_{ijkl}⁻¹`, `ρ_{jilk} = ρ_{klij} = ρ_{ijkl}`, and
`ρ_{ikjl}⁻¹ = 1 − ρ_{ijkl}⁻¹`. -/
@[montpellier "83, 42–45"]
theorem rhoQ_relations (a b c d : F × F) (hab : lf a (kerGen b) ≠ 0) (hac : lf a (kerGen c) ≠ 0)
    (had : lf a (kerGen d) ≠ 0) (hbc : lf b (kerGen c) ≠ 0) (hbd : lf b (kerGen d) ≠ 0)
    (hcd : lf c (kerGen d) ≠ 0) :
    rhoQ a b d c = (rhoQ a b c d)⁻¹ ∧ rhoQ b a c d = (rhoQ a b c d)⁻¹ ∧
      rhoQ b a d c = rhoQ a b c d ∧ rhoQ c d a b = rhoQ a b c d ∧
      (rhoQ a c b d)⁻¹ = 1 - (rhoQ a b c d)⁻¹ := by
  have h5 : (rhoQ a c b d)⁻¹ = 1 - (rhoQ a b c d)⁻¹ := by
    have hP : lf a (kerGen b) * lf c (kerGen d) - lf a (kerGen c) * lf b (kerGen d) +
        lf a (kerGen d) * lf b (kerGen c) = 0 := by
      simp only [lf, kerGen]
      ring
    have hcb : lf c (kerGen b) = -lf b (kerGen c) := by
      simp only [lf, kerGen]
      ring
    simp only [rhoQ, inv_div, uQ]
    rw [hcb]
    field_simp
    linear_combination -hP
  have anti : ∀ x y : F × F, lf x (kerGen y) = -lf y (kerGen x) := fun x y => by
    simp only [lf, kerGen]
    ring
  have hba := anti b a ▸ neg_ne_zero.2 hab
  have hca := anti c a ▸ neg_ne_zero.2 hac
  have hda := anti d a ▸ neg_ne_zero.2 had
  have hcb := anti c b ▸ neg_ne_zero.2 hbc
  have hdb := anti d b ▸ neg_ne_zero.2 hbd
  have hdc := anti d c ▸ neg_ne_zero.2 hcd
  simp only [lf, kerGen] at *
  refine ⟨?_, ?_, ?_, ?_, h5⟩ <;> (simp only [rhoQ, uQ, lf, kerGen]; field_simp)
  ring

/-- Page 43, (7) boxed: with the definitions of pages 40 and 42, the boxed (7) holds for `ρ⁻¹`
(`rhoQ_relations`), not for `ρ`; the margin asks for a check (« Faire vérification »). For the
lines `φ = x₁, x₂, x₁ + x₂, x₁ + 2x₂` of `ℚ²`, `ρ_{ijkl} = ρ_{ikjl} = 2`, so
`ρ_{ikjl} ≠ 1 − ρ_{ijkl}`. The classical cross-ratio `cr` (`cr_relations`) corresponds to `ρ⁻¹`.
The name is kept; `rhoQ_page43_boxed_fails` is the same statement. -/
@[montpellier "83, 43"]
theorem rhoQ_page43_false :
    rhoQ ((1, 0) : ℚ × ℚ) (1, 1) (0, 1) (1, 2) ≠
      1 - rhoQ ((1, 0) : ℚ × ℚ) (0, 1) (1, 1) (1, 2) := by
  norm_num [rhoQ, uQ, lf, kerGen]

/-- Page 43: with the definitions of pages 40 and 42, the boxed (7) holds for `ρ⁻¹`, not for
`ρ`; the margin asks for a check. Same statement as `rhoQ_page43_false`. -/
@[montpellier "83, 43"]
theorem rhoQ_page43_boxed_fails :
    rhoQ ((1, 0) : ℚ × ℚ) (1, 1) (0, 1) (1, 2) ≠
      1 - rhoQ ((1, 0) : ℚ × ℚ) (0, 1) (1, 1) (1, 2) :=
  rhoQ_page43_false

end CrossRatio

/-! ## Nilpotents `x ⊗ x` and the oriented triangles (pages 59–73) -/

section Nilpotents

variable {k : Type*} [CommRing k]

/-- `x ∧ y` for `x, y ∈ k²` (the symplectic form `e = e₁ ∧ e₂`). -/
def wedge (x y : Fin 2 → k) : k := x 0 * y 1 - x 1 * y 0

/-- `φ^e(x) = x ⊗ x : z ↦ (x ∧ z) x`, a nilpotent of `M₂(k)` (pages 59, 64–66). -/
def phi (x : Fin 2 → k) : Matrix (Fin 2) (Fin 2) k :=
  !![-(x 0 * x 1), x 0 ^ 2; -(x 1 ^ 2), x 0 * x 1]

theorem phi_mulVec (x z : Fin 2 → k) : phi x *ᵥ z = wedge x z • x := by
  ext i; fin_cases i <;> simp [phi, wedge, mulVec, dotProduct, Fin.sum_univ_two] <;> ring

/-- Pages 59 and 65: `φ(x)` has trace `0` and square `0`, and `φ(λx) = λ²φ(x)`
(the homothety `λ` on vectors becomes `λ²` on nilpotents, page 60). -/
@[montpellier "83, 59–60, 65–66"]
theorem phi_basic (x : Fin 2 → k) (a : k) :
    (phi x).trace = 0 ∧ (phi x).det = 0 ∧ phi x * phi x = 0 ∧ phi (a • x) = a ^ 2 • phi x := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [phi, trace_fin_two]
  · simp [phi, det_fin_two]; ring
  · ext i j; fin_cases i <;> fin_cases j <;> simp [phi] <;> ring
  · ext i j; fin_cases i <;> fin_cases j <;> simp [phi] <;> ring

/-- Pages 60 and 67 (boxed): `Θ φ(x) adj(Θ) = φ(Θx)`, i.e. `Θ φ(x) Θ⁻¹ = (det Θ)⁻¹ φ(Θx)` for
`Θ` invertible: the realisation is compatible with `SL(E)`, not with `GL(E)`. The page writes
the factor `det Θ`, with its convention `φ^{λe} = λφ^e` (page 64); in the explicit model
`(x ∧ z)/e` the factor is `(det Θ)⁻¹`. -/
@[montpellier "83, 60, 67"]
theorem phi_conj (g : Matrix (Fin 2) (Fin 2) k) (x : Fin 2 → k) :
    g * phi x * adjugate g = phi (g *ᵥ x) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [phi, adjugate_fin_two, Matrix.mul_apply, mulVec, dotProduct, Fin.sum_univ_two] <;> ring

/-- Page 73: `Tr(φ(x)φ(y)) = −(x ∧ y)²`. -/
@[montpellier "83, 73"]
theorem trace_phi_mul (x y : Fin 2 → k) : (phi x * phi y).trace = -(wedge x y) ^ 2 := by
  simp [phi, wedge, trace_fin_two]; ring

/-- Page 73 (boxed), on a domain: `x ∧ y = ±e` iff `Tr(uv) = −1` for `u = φ(x)`, `v = φ(y)`. -/
@[montpellier "83, 73"]
theorem trace_phi_mul_eq_neg_one_iff {F : Type*} [CommRing F] [IsDomain F] (x y : Fin 2 → F) :
    (phi x * phi y).trace = -1 ↔ wedge x y = 1 ∨ wedge x y = -1 := by
  rw [trace_phi_mul, neg_inj, sq, mul_self_eq_one_iff]

/-- Page 73: the translation `T_λ(ȳ) = y + λx` of the star of `x̄` is induced by the
transvection `1 + λφ(x)`: `(1 + λφ(x))y = y + λ(x ∧ y)x`, which is `y + λx` when `x ∧ y = 1`. -/
@[montpellier "83, 73"]
theorem transvection_phi (x y : Fin 2 → k) (a : k) :
    (1 + a • phi x) *ᵥ y = y + (a * wedge x y) • x := by
  ext i; fin_cases i <;> simp [phi, wedge, mulVec, dotProduct, Fin.sum_univ_two] <;> ring

/-- Page 71, on a domain: `φ(x) = φ(y)` iff `y = ±x`. -/
@[montpellier "83, 71"]
theorem phi_eq_phi_iff {F : Type*} [CommRing F] [IsDomain F] (x y : Fin 2 → F) :
    phi x = phi y ↔ y = x ∨ y = -x := by
  constructor
  · intro h
    have e00 := congrFun (congrFun h 0) 1
    have e11 := congrFun (congrFun h 1) 0
    have e01 := congrFun (congrFun h 1) 1
    simp only [phi, of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one,
      Fin.isValue, neg_inj] at e00 e11 e01
    have h0 : (y 0 - x 0) * (y 0 + x 0) = 0 := by linear_combination -e00
    have h1 : (y 1 - x 1) * (y 1 + x 1) = 0 := by linear_combination -e11
    rcases mul_eq_zero.1 h0 with a | a <;> rcases mul_eq_zero.1 h1 with b | b
    · left; ext i; fin_cases i
      · simp; linear_combination a
      · simp; linear_combination b
    · have key : 2 * (x 0 * x 1) = 0 := by linear_combination e01 + x 0 * b + y 1 * a
      rcases mul_eq_zero.1 key with h2 | h2
      · left; ext i; fin_cases i
        · simp; linear_combination a
        · simp; linear_combination b - x 1 * h2
      · rcases mul_eq_zero.1 h2 with h3 | h3
        · right; ext i; fin_cases i
          · simp; linear_combination a + 2 * h3
          · simp; linear_combination b
        · left; ext i; fin_cases i
          · simp; linear_combination a
          · simp; linear_combination b - 2 * h3
    · have key : 2 * (x 0 * x 1) = 0 := by linear_combination e01 + y 1 * a - x 0 * b
      rcases mul_eq_zero.1 key with h2 | h2
      · left; ext i; fin_cases i
        · simp; linear_combination a - x 0 * h2
        · simp; linear_combination b
      · rcases mul_eq_zero.1 h2 with h3 | h3
        · left; ext i; fin_cases i
          · simp; linear_combination a - 2 * h3
          · simp; linear_combination b
        · right; ext i; fin_cases i
          · simp; linear_combination a
          · simp; linear_combination b + 2 * h3
    · right; ext i; fin_cases i
      · simp; linear_combination a
      · simp; linear_combination b
  · rintro (h | h) <;> subst h
    · rfl
    · ext i j; fin_cases i <;> fin_cases j <;> simp [phi]

/-- The rotation `r` of the triangle `e₁, e₂, −e₁ − e₂` (pages 69–70): `r e₁ = e₂`,
`r e₂ = −e₁ − e₂`. -/
def rot : Matrix (Fin 2) (Fin 2) k := !![0, -1; 1, -1]

/-- Pages 69–70, for the triangle `x = e₁`, `y = e₂`, `z = −e₁ − e₂` (`x ∧ y = y ∧ z = z ∧ x = e`;
every such triangle is the image of this one under `SL(E)`): `r` is the unique matrix with
`rx = y`, `ry = z`; then `rz = x`, `r³ = 1`, `det r = 1` and `Tr r = −1`. -/
@[montpellier "83, 69"]
theorem rot_spec :
    (rot : Matrix (Fin 2) (Fin 2) k) *ᵥ ![1, 0] = ![0, 1] ∧ rot *ᵥ ![0, 1] = ![-1, -1] ∧
      rot *ᵥ ![-1, -1] = ![1, 0] ∧ (rot : Matrix (Fin 2) (Fin 2) k) ^ 3 = 1 ∧
      (rot : Matrix (Fin 2) (Fin 2) k).det = 1 ∧ (rot : Matrix (Fin 2) (Fin 2) k).trace = -1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i; fin_cases i <;> simp [rot]
  · ext i; fin_cases i <;> simp [rot]
  · ext i; fin_cases i <;> simp [rot]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [rot, pow_succ, Matrix.mul_apply]
  · simp [rot, det_fin_two]
  · simp [rot, trace_fin_two]

/-- Page 69: the uniqueness of `r`. -/
theorem rot_unique (ρ : Matrix (Fin 2) (Fin 2) k) (h1 : ρ *ᵥ ![1, 0] = ![0, 1])
    (h2 : ρ *ᵥ ![0, 1] = ![-1, -1]) : ρ = rot := by
  ext i j
  fin_cases i <;> fin_cases j
  · simpa [mulVec, dotProduct, rot] using congrFun h1 0
  · simpa [mulVec, dotProduct, rot] using congrFun h2 0
  · simpa [mulVec, dotProduct, rot] using congrFun h1 1
  · simpa [mulVec, dotProduct, rot] using congrFun h2 1

/-- Pages 69–70, corrected: `τ = φ(x) + φ(y) + φ(z) = −(1 + 2r)`, i.e. `1 − 2ρ` for
`ρ = −r⁻¹`, which has trace `1` and order `6`, not `3`. -/
@[montpellier "83, 69–70"]
theorem tau_triangle :
    phi ![1, 0] + phi ![0, 1] + phi ![-1, -1] =
      -(1 + (2 : k) • (rot : Matrix (Fin 2) (Fin 2) k)) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [phi, rot] <;> norm_num

/-- Pages 69–70: « `det ρ = 1`, `Tr ρ = 1` » together with « `ρ³ = 1` » force `2 = 0`. -/
@[montpellier "83, 69–70"]
theorem two_eq_zero_of_trace_one (ρ : Matrix (Fin 2) (Fin 2) k) (hd : ρ.det = 1)
    (ht : ρ.trace = 1) (h3 : ρ ^ 3 = 1) : (2 : k) = 0 := by
  have hsq := sq_eq ρ
  rw [hd, ht, one_smul, one_smul] at hsq
  have : ρ ^ 3 = -1 := by
    rw [pow_succ, pow_two, hsq, sub_mul, one_mul, hsq]; abel
  rw [h3] at this
  have h00 := congrFun (congrFun this 0) 0
  simp at h00
  linear_combination h00

/-- Page 69: for the cyclic `r` (`rx = y`, `ry = z`) the trace is `−1`, not `1` as written,
over any ring where `2 ≠ 0`. -/
@[montpellier "83, 69"]
theorem rot_trace_ne_one (h2 : (2 : k) ≠ 0) : (rot : Matrix (Fin 2) (Fin 2) k).trace ≠ 1 := by
  rw [rot_spec.2.2.2.2.2]
  intro h; apply h2; linear_combination -h

/-- Page 70 (boxed): there is no `ρ` with `det ρ = 1`, `ρ³ = 1` and `u + v + w = 1 − 2ρ` for the
triangle `u = φ(e₁)`, `v = φ(e₂)`, `w = φ(−e₁ − e₂)` of `M₂(ℚ)`: taking traces gives
`Tr ρ = 1`, and then `2 = 0`. -/
@[montpellier "83, 70"]
theorem no_rho_page70 :
    ¬ ∃ ρ : Matrix (Fin 2) (Fin 2) ℚ, ρ.det = 1 ∧ ρ ^ 3 = 1 ∧
      phi ![1, 0] + phi ![0, 1] + phi ![-1, -1] = 1 - (2 : ℚ) • ρ := by
  rintro ⟨ρ, hd, h3, h⟩
  have ht := congrArg Matrix.trace h
  have h0 : (phi ![(1 : ℚ), 0] + phi ![0, 1] + phi ![-1, -1]).trace = 0 := by
    simp [phi, trace_fin_two]
  rw [h0, trace_sub, trace_one, trace_smul, Fintype.card_fin] at ht
  have : ρ.trace = 1 := by simp at ht; linarith
  have := two_eq_zero_of_trace_one ρ hd this h3
  norm_num at this

end Nilpotents

/-! ## Affine spaces with involution (pages 149–176) -/

section Involutions

variable {k E : Type*} [CommRing k] [AddCommGroup E] [Module k E]

/-- Pages 149–150: the involution `x ↦ ε(x)t − x` defined by `t` with `ε(t) = 2`. -/
def sigma (ε : E →ₗ[k] k) (t : E) (x : E) : E := ε x • t - x

/-- Pages 149–150: if `ε(t) = 2`, `σ = ε(·)t − id` is an involution compatible with `ε`, equal
to `−id` on `ker ε`; if `2 = 0` it is the translation by `t` on `ε⁻¹(1)`. -/
@[montpellier "83, 149–150"]
theorem sigma_spec (ε : E →ₗ[k] k) (t : E) (ht : ε t = 2) (x α : E) (hα : ε α = 0) :
    sigma ε t (sigma ε t x) = x ∧ ε (sigma ε t x) = ε x ∧ sigma ε t α = -α ∧
      ((2 : k) = 0 → ε x = 1 → sigma ε t x = x + t) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [sigma, map_sub, map_smul, ht, smul_eq_mul]
    rw [show ε x * 2 - ε x = ε x by ring]; abel
  · simp only [sigma, map_sub, map_smul, ht, smul_eq_mul]; ring
  · simp [sigma, hα]
  · intro h2 h1
    have : x + x = 0 := by rw [← two_smul k x, h2, zero_smul]
    simp only [sigma, h1, one_smul]
    rw [sub_eq_add_neg, neg_eq_of_add_eq_zero_right this, add_comm]

/-- Page 151: the coordinate formula of a `(σ₁, σ₂)`-bilinear map,
`f(x₁ + α₁, x₂ + α₂) = f(x₁, x₂) + f⁰(α₁, τ₂) + f⁰(τ₁, α₂) − 2f⁰(α₁, α₂)` with
`τᵢ = σᵢxᵢ − xᵢ` (the page writes `α₁` for `α₂` in the third term). -/
@[montpellier "83, 151"]
theorem sigma_bilinear {E' B : Type*} [AddCommGroup E'] [Module k E'] [AddCommGroup B]
    [Module k B] (ε₁ : E →ₗ[k] k) (t₁ : E) (ε₂ : E' →ₗ[k] k) (t₂ : E')
    (f : E → E' → B) (f0 : E →ₗ[k] E' →ₗ[k] B)
    (h1 : ∀ x₁ x₂ α₁, ε₁ α₁ = 0 → f (x₁ + α₁) x₂ = f x₁ x₂ + f0 α₁ (sigma ε₂ t₂ x₂ - x₂))
    (h2 : ∀ x₁ x₂ α₂, ε₂ α₂ = 0 → f x₁ (x₂ + α₂) = f x₁ x₂ + f0 (sigma ε₁ t₁ x₁ - x₁) α₂)
    (x₁ α₁ : E) (x₂ α₂ : E') (hα₁ : ε₁ α₁ = 0) (hα₂ : ε₂ α₂ = 0) :
    f (x₁ + α₁) (x₂ + α₂) = f x₁ x₂ + f0 α₁ (sigma ε₂ t₂ x₂ - x₂) +
      f0 (sigma ε₁ t₁ x₁ - x₁) α₂ - (2 : k) • f0 α₁ α₂ := by
  rw [h1 _ _ _ hα₁, h2 _ _ _ hα₂]
  have : sigma ε₂ t₂ (x₂ + α₂) - (x₂ + α₂) = (sigma ε₂ t₂ x₂ - x₂) - (2 : k) • α₂ := by
    simp only [sigma, map_add, hα₂, add_zero, two_smul]; abel
  rw [this, LinearMap.map_sub (f0 α₁), LinearMap.map_smul (f0 α₁)]
  abel

/-- Page 153: the product `x₁ * x₂ = σ₁x₁ ⊗ x₂ + x₁ ⊗ σ₂x₂` in `E₁ ⊗ E₂`. -/
def star {E' : Type*} [AddCommGroup E'] [Module k E'] (ε₁ : E →ₗ[k] k) (t₁ : E)
    (ε₂ : E' →ₗ[k] k) (t₂ : E') (x₁ : E) (x₂ : E') : TensorProduct k E E' :=
  sigma ε₁ t₁ x₁ ⊗ₜ x₂ + x₁ ⊗ₜ sigma ε₂ t₂ x₂

/-- Page 153: on `εᵢ = 1`, `x₁ * x₂ = t₁ ⊗ x₂ + x₁ ⊗ t₂ − 2x₁ ⊗ x₂`, and
`σ₁x₁ * x₂ = x₁ * σ₂x₂ = t₁ ⊗ t₂ − x₁ * x₂`: the two induced involutions agree. -/
@[montpellier "83, 153"]
theorem star_spec {E' : Type*} [AddCommGroup E'] [Module k E'] (ε₁ : E →ₗ[k] k) (t₁ : E)
    (ε₂ : E' →ₗ[k] k) (t₂ : E') (ht₁ : ε₁ t₁ = 2) (ht₂ : ε₂ t₂ = 2) (x₁ : E) (x₂ : E')
    (h₁ : ε₁ x₁ = 1) (h₂ : ε₂ x₂ = 1) :
    star ε₁ t₁ ε₂ t₂ x₁ x₂ = t₁ ⊗ₜ x₂ + x₁ ⊗ₜ t₂ - (2 : k) • (x₁ ⊗ₜ[k] x₂) ∧
      star ε₁ t₁ ε₂ t₂ (sigma ε₁ t₁ x₁) x₂ = t₁ ⊗ₜ t₂ - star ε₁ t₁ ε₂ t₂ x₁ x₂ ∧
      star ε₁ t₁ ε₂ t₂ x₁ (sigma ε₂ t₂ x₂) = t₁ ⊗ₜ t₂ - star ε₁ t₁ ε₂ t₂ x₁ x₂ := by
  have hσ1 : sigma ε₁ t₁ x₁ = t₁ - x₁ := by simp [sigma, h₁]
  have hσ2 : sigma ε₂ t₂ x₂ = t₂ - x₂ := by simp [sigma, h₂]
  have hσσ1 : sigma ε₁ t₁ (t₁ - x₁) = x₁ := by
    simp only [sigma, map_sub, ht₁, h₁]
    rw [show (2 : k) - 1 = 1 by ring, one_smul]; abel
  have hσσ2 : sigma ε₂ t₂ (t₂ - x₂) = x₂ := by
    simp only [sigma, map_sub, ht₂, h₂]
    rw [show (2 : k) - 1 = 1 by ring, one_smul]; abel
  simp only [star, hσ1, hσ2, hσσ1, hσσ2, TensorProduct.sub_tmul, TensorProduct.tmul_sub,
    two_smul]
  refine ⟨?_, ?_, ?_⟩ <;> abel

/-- Pages 168–170: in coordinates, `q_{c₁} ⊗ q_{c₂} = q_c` with `c = b₂²c₁ + b₁²c₂ − 4c₁c₂` (the
constant term of `Q`), and then `δ(q₁ ⊗ q₂) = δ(q₁)δ(q₂)` and
`(q₁ + α) ⊗ q₂ = q₁ ⊗ q₂ + αδ(q₂)`. -/
@[montpellier "83, 168–170"]
theorem quadratic_product (b₁ b₂ c₁ c₂ α : k) :
    (b₁ * b₂) ^ 2 - 4 * (b₂ ^ 2 * c₁ + b₁ ^ 2 * c₂ - 4 * c₁ * c₂) =
        (b₁ ^ 2 - 4 * c₁) * (b₂ ^ 2 - 4 * c₂) ∧
      b₂ ^ 2 * (c₁ + α) + b₁ ^ 2 * c₂ - 4 * (c₁ + α) * c₂ =
        b₂ ^ 2 * c₁ + b₁ ^ 2 * c₂ - 4 * c₁ * c₂ + α * (b₂ ^ 2 - 4 * c₂) := by
  constructor <;> ring

/-- Pages 171–174: a `λ`-section `π` (`επ = λ`) gives the `λ`-retraction
`u(x) = λx − πε(x)` into `E° = ker ε`, equal to `λ` on `E°`. The converse is
`lambda_section_of_retraction`. -/
@[montpellier "83, 171–174"]
theorem lambda_retraction {F' : Type*} [AddCommGroup F'] [Module k F'] (ε : E →ₗ[k] F')
    (π : F' →ₗ[k] E) (l : k) (h : ∀ y, ε (π y) = l • y) (x α : E) (hα : ε α = 0) :
    ε (l • x - π (ε x)) = 0 ∧ l • α - π (ε α) = l • α := by
  refine ⟨?_, ?_⟩
  · rw [map_sub, map_smul, h, sub_self]
  · rw [hα, map_zero, sub_zero]

/-- Page 174, the converse of `lambda_retraction` (« On récupère `π` par `u` »): if `ε` is onto,
a `λ`-retraction `u` (`εu = 0`, `u = λ` on `E° = ker ε`) is `x ↦ λx − πε(x)` for a `λ`-section
`π`, which is unique. -/
@[montpellier "83, 174"]
theorem lambda_section_of_retraction {F' : Type*} [AddCommGroup F'] [Module k F']
    (ε : E →ₗ[k] F') (hε : Function.Surjective ε) (u : E →ₗ[k] E) (l : k)
    (hu : ∀ x, ε (u x) = 0) (hl : ∀ α, ε α = 0 → u α = l • α) :
    ∃! π : F' →ₗ[k] E, (∀ y, ε (π y) = l • y) ∧ ∀ x, u x = l • x - π (ε x) := by
  have hg : LinearMap.ker ε ≤ LinearMap.ker (l • LinearMap.id - u) := fun α hα => by
    rw [LinearMap.mem_ker] at hα ⊢
    simp [hl α hα]
  let π : F' →ₗ[k] E := (LinearMap.ker ε).liftQ _ hg ∘ₗ
    (ε.quotKerEquivOfSurjective hε).symm.toLinearMap
  have hπ : ∀ x, π (ε x) = l • x - u x := fun x => by
    have : (ε.quotKerEquivOfSurjective hε).symm (ε x) = Submodule.Quotient.mk x := by
      rw [LinearEquiv.symm_apply_eq]; rfl
    simp [π, this]
  refine ⟨π, ⟨fun y => ?_, fun x => by rw [hπ]; abel⟩, ?_⟩
  · obtain ⟨x, rfl⟩ := hε y
    rw [hπ, map_sub, map_smul, hu, sub_zero]
  · rintro π' ⟨-, h'⟩
    ext y
    obtain ⟨x, rfl⟩ := hε y
    rw [hπ, h' x]; abel

/-- Page 175, for two factors: a `λ`-pairing `(f, f°)`, i.e.
`f(x₁ + α₁, x₂) = f(x₁, x₂) + f°(α₁, u₂(x₂))` for `α₁ ∈ E₁° = ker ε₁`, satisfies
`f(α₁, α₂) = λf°(α₁, α₂)` on `E₁° × E₂°` (`u₂ = λ` on `E₂°`). The form `f°` is given on
`E₁ × E₂` and used only on `E₁° × E₂`. -/
@[montpellier "83, 175"]
theorem lambda_pairing {E' B F₁ : Type*} [AddCommGroup E'] [Module k E'] [AddCommGroup B]
    [Module k B] [AddCommGroup F₁] [Module k F₁] (ε₁ : E →ₗ[k] F₁)
    (f f0 : E →ₗ[k] E' →ₗ[k] B) (u₂ : E' → E') (l : k)
    (h1 : ∀ x₁ x₂ α₁, ε₁ α₁ = 0 → f (x₁ + α₁) x₂ = f x₁ x₂ + f0 α₁ (u₂ x₂))
    (α₁ : E) (hα₁ : ε₁ α₁ = 0) (α₂ : E') (hu : u₂ α₂ = l • α₂) : f α₁ α₂ = l • f0 α₁ α₂ := by
  have := h1 0 α₂ α₁ hα₁
  rw [zero_add, map_zero, LinearMap.zero_apply, zero_add, hu, map_smul] at this
  exact this

end Involutions

end Grothendieck.Folder83Rank4
