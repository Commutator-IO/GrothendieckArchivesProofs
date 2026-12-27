/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import Grothendieck.LinearAlgebra.Folder140_3LoopGroup
import Grothendieck.Attr

/-!
# Folder 140-3, pages 388–467: the group `ℳ_{ρ,σ}` and its centre

Section IX defines `S𝒢*_{ρ,σ}(0)·SG`, a semidirect product, denoted `ℳ_{ρ,σ}`. Page 398 embeds it
in `G × T_ρ × N'_σ`, and section XI studies its subgroups `ℳ(0)`, `ℳ[0]`, `ℳ°`, `ℳ⁺`, its radical
`ℛ_{ρ,σ}` and its centre.

## Setting

As in `Folder140_3LoopGroup`: `ρ = (0 u; v w)`, `σ = (0 −u; −v u−w)` over a commutative ring `R`,
and the ambient group `P` of the `(U, a, b, ε)`. The pages have group schemes; here are the groups
of points with values in `R`, for every `R`. `ℳ_{ρ,σ}` is defined by the equations of pages 398 and
467, and the semidirect product of the pages is a theorem, `M_isSemidirect`. `ℳ°` is defined as the
kernel of `(ε₂, ε₃)`, (145) of page 450; its connectedness is not discussed. Dimensions, flatness
and representability are not formalised.

## Results

* `M_isSemidirect`, `M0_isSemidirect`, `M_inf_B0`, `part0_M` (pages 392, 400, 416, 463, 465);
* `mem_M_iff`, `M_injOn` (page 467): the Proposition and its Corollaire;
* the Théorème of page 400: `range_signs_M`, `signs_surjective_M` for (20), `mem_ker_theta` and
  `ker_theta_central` for (21), `range_theta` and `theta_surjective` for (22), `mem_M₁_plus` for
  (23) and (24);
* `center_M₁`: the Proposition of page 424, the centre of `ℳ°` is `ℛ°`;
* `mem_Rr_inf`, `SRr_inf`, `mem_SRr`, `SRr_sup`, `mem_Rr_sup` (pages 432 to 435): `ℳ⁺` is the direct
  product `Sℛ × SG`, and `ℛ × SG → ℳ` has the kernel `μ₂`;
* `mem_Rr_iff` (page 442): `ℛ ≃ S'T_ρ × SN'_σ × 𝔾_m`;
* `center_M` (page 445): the centre of `ℳ` is `S'T_ρ × μ₂ × 𝔾_m`;
* `mem_T_rZ`, `mem_SN_sZ`, `mem_Rr_int`, `Rr₁_int`, `center_M_int` (pages 406, 445, 446): the
  integral points in the modular case.

As for (23) and (25) of pages 374 and 375, the epimorphisms of the pages need not be surjective on
the points with values in `R`; the images are given.

## Where the pages differ from the computation

* Page 385, (29): it is written that `α`, `α'` are in `T_ρ` and `β`, `β'` in `N'_σ`. These are
  properties of `a`, `a'` and `b`, `b'`, where `α = ua⁻¹`, `β = ub⁻¹`.
* Page 393, (45) and (47), page 394, (49): the factor `T_σ` of (45) is `N'_σ`, see (1) of page
  395; and the first factor of the semidirect products (47) and (49) is the subgroup denoted `(0)`,
  as in (46) and (48).
* Page 397 foresees that the kernel `J` of `ℳ → PG` is commutative. `J = ℛ_{ρ,σ}` contains `SN'_σ`,
  which is not commutative in general; `ℛ°_{ρ,σ}` is commutative.
* Page 398, (14): the letters `I` and `J` are interchanged with respect to (10) and (11) of page
  397, where `I = Ker Θ` and `J = Ker(ℳ → PG)`. The group with the third variable `λ`, `det y = λ²`,
  is `J`, and the group given by `det y = 1`, `(det x)² = 1` is `I` (`mem_SRr`).
* Page 399, (17): `J°`, the group of the `(x, y, λ)` with `det x = det y = λ²`, is said to be
  isomorphic to `T_ρ ×_{𝔾_m} T_σ`. The projection has the kernel `μ₂`, as (74) of page 424 and (77)
  of page 426 say (`mem_Rr₁`).
* Page 400, (20): the second sign of the homomorphism to `μ₂ × μ₂` is written `ε (= det b)`. It is
  `ε = ε_σ(b)`, while `det b = μ`; the same page writes `𝒢*(0)` for `S𝒢*(0)`.
* Page 400, (21): `ST_ρ × ST_σ` is said to be central in the whole of `ℳ`. It is central in `ℳ°`
  (`ker_theta_central`) and not in `ℳ` (`not_central`), as page 418 says. The bottom of page 422 has
  the same slip.
* Pages 402 and 419, (53): in the modular case `σ` is written `(0 1; −1 0)`. By (7) of page 412 with
  `v = −1`, and by page 378, it is `(0 −1; 1 0)`; with the other sign `−σ⁻¹ρ` is not unipotent.
* Page 404: an entry `B/D` is given the value `μD`; since `1/D = μ`, it is `μB`.
* Page 406: the dihedral group `D₄ = N'_σ(ℤ)` is said to be of order 4; it is of order 8, being
  `{1, τ}·T_σ(ℤ)` with `T_σ(ℤ)` cyclic of order 4.
* Page 407, (43) and (44): the factor `ℤ/4` before `D₄` is `ℤ/6`, as in (42) of page 406, (45) of
  page 407 and (56) of page 420.
* Page 414, (17): `ℳ(0)` is said to be defined by `u = 1`; the condition is `u ∈ T₀`, as in the next
  formula.
* Page 424, (72): `j(μ)` is written `(μ 1; 0 1)`, in `SG`. It is `(μ 0; 0 1)`, of determinant `μ`,
  in `G`; the other is not a homomorphism.
* Page 431, (95): the vertex at the bottom, between `Sℛ°` and `ℳ°`, is written `Sℛ`; it is `ℛ°`, as
  in (94) above it and in the cube of page 432.
* Page 440, (117): the quotient of `ℳ°` by `ℛ°` is written `SG`; it is `PG`, as in (116).
* Page 443, margin: the common value of `(det λa)²` and `(det λb)²` is written `λ²`; it is `λ⁴`.
* Page 448, (137), and page 449, (139): the target of `i_ρ` is written `T_σ` for `T_ρ`, and the
  source of `Θ_ρ j_ρ` is written `S'T_σ` for `S'T_ρ`.
* Page 468: the end of the proof uses `ℛ_{ρ,σ} ≃ S'T_ρ × SN'_σ`. It is `Sℛ_{ρ,σ}` (`mem_SRr`); `ℛ`
  has the factor `𝔾_m` in addition (`mem_Rr_iff`). The proof is not affected.

The pages were located through the transcription of KokunoYumeto/grothendieck-longue-marche
(edition 18, AI-produced, checked by no person) and read on the Montpellier facsimile; page
numbers are ours (the archivists').
-/

@[expose] public section

namespace Grothendieck.Folder140_3.MGroup

open Matrix LoopParam LoopGroup

variable {R : Type*} [CommRing R]

/-! ## The group -/

/-- `ℳ_{ρ,σ}`: the `(U, a, b, ε)` in `G × T_ρ × N'_σ`, with `ε = ε_σ(b)`, such that
`det U = det b` and `(det b)² = (det a)²`; (13) of page 398, (22) of page 467. -/
@[montpellier "140-3, 398", montpellier "140-3, 467"]
def M (r s : G R) : Subgroup (P R) :=
  (⊤ : Subgroup (G R)).prod ((T r).prod (N s)) ⊓ (dU.eqLocus dB ⊓ (dB ^ 2).eqLocus (dA ^ 2))

/-- `SG`, embedded in `ℳ_{ρ,σ}` by `f ↦ (f, 1, 1, 1)`: the group `𝔖̃⁺_{ρ,σ}` of page 401. -/
@[montpellier "140-3, 416"]
def SGi : Subgroup (P R) := (GeneralLinearGroup.det (n := Fin 2) (R := R)).ker.prod ⊥

lemma mem_M {r s : G R} {x : P R} : x ∈ M r s ↔ (x.2.1 ∈ T r ∧ x.2.2 ∈ N s) ∧
    x.1.det = x.2.2.1.det ∧ x.2.2.1.det ^ 2 = x.2.1.det ^ 2 :=
  and_congr_left fun _ => ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩

lemma mem_SGi {x : P R} : x ∈ SGi ↔ x.1.det = 1 ∧ x.2 = 1 := Iff.rfl

lemma SGi_le (r s : G R) : SGi ≤ M r s := by
  rintro ⟨g, y⟩ ⟨h, hy⟩
  obtain rfl : y = 1 := hy
  have h : g.det = 1 := h
  exact mem_M.2 ⟨⟨one_mem _, one_mem _⟩, h.trans (map_one _).symm, rfl⟩

/-- The Proposition of page 467: the image of (19) is given by the equations (20),
`μ = det U = det b = ε' det a`, with `ε = ε_σ(b)` and `ε'² = 1`. -/
@[montpellier "140-3, 467"]
theorem mem_M_iff (r s : G R) (x : P R) (m e e' : Rˣ) :
    (x ∈ M r s ∧ dU x = m ∧ eE x = e ∧ (dB / dA : P R →* Rˣ) x = e') ↔
      (x.2.1 ∈ T r ∧ (x.2.2.1, e) ∈ N s ∧ x.2.2.2 = e) ∧
        m = x.1.det ∧ m = x.2.2.1.det ∧ m = e' * x.2.1.det ∧ e' ^ 2 = 1 := by
  rw [mem_M]
  change _ ∧ x.1.det = m ∧ x.2.2.2 = e ∧ x.2.2.1.det / x.2.1.det = e' ↔ _
  constructor
  · rintro ⟨⟨⟨ha, hb⟩, h1, h2⟩, rfl, rfl, rfl⟩
    exact ⟨⟨ha, hb, rfl⟩, rfl, h1, by rw [div_mul_cancel, h1], by
      rw [div_pow, h2, div_self']⟩
  · rintro ⟨⟨ha, hb, rfl⟩, rfl, h1, h2, h3⟩
    refine ⟨⟨⟨ha, hb⟩, h1, by rw [← h1, h2, mul_pow, h3, one_mul]⟩, rfl, rfl, ?_⟩
    rw [← h1, h2, mul_div_cancel_right]

lemma scal_injective : Function.Injective (scal : Rˣ → G R) := fun c d h => Units.ext (by
  simpa [scal, algebraMap_matrix_apply] using congrArg (fun g : G R => g.val 0 0) h)

/-- The Corollaire of page 467: (21), `x ↦ (U, a, b)`, is a monomorphism on `ℳ_{ρ,σ}`. -/
@[montpellier "140-3, 467"]
theorem M_injOn (r s : G R) :
    Set.InjOn (fun x : P R => (x.1, x.2.1, x.2.2.1)) (M r s : Set (P R)) := by
  intro x hx y hy h
  have h : (x.1, x.2.1, x.2.2.1) = (y.1, y.2.1, y.2.2.1) := h
  obtain ⟨h1, h'⟩ := Prod.mk.inj h
  obtain ⟨h2, h3⟩ := Prod.mk.inj h'
  have e1 := (mem_M.1 hx).1.2.2
  rw [h3, (mem_M.1 hy).1.2.2] at e1
  exact Prod.ext h1 (Prod.ext h2 (Prod.ext h3 (scal_injective (mul_right_cancel e1)).symm))

/-- (14) of page 465: `ℳ[0] = Θ⁻¹(B'₀)`; it is the group `S𝒢*_{ρ,σ}` of page 372. -/
@[montpellier "140-3, 465"]
theorem M_inf_B0 (r s : G R) : M r s ⊓ B0.prod ⊤ = SGstar r s := by
  ext x
  exact ⟨fun h => ⟨⟨h.2.1, h.1.1.2⟩, h.1.2⟩, fun h => ⟨⟨⟨trivial, h.1.2⟩, h.2⟩, h.1.1, trivial⟩⟩

/-- (8) of page 463: `ℳ(0) = Θ⁻¹(T₀)`; it is the group `S𝒢*_{ρ,σ}(0)` of page 373. -/
@[montpellier "140-3, 463"]
theorem part0_M (r s : G R) : part0 (M r s) = part0 (SGstar r s) := by
  rw [← M_inf_B0]
  ext x
  exact ⟨fun h => ⟨⟨h.1, T0_le h.2.1, trivial⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩

/-- A subgroup `K` of `P` that contains `SG` is the semidirect product of its part (0),
`K ∩ Θ⁻¹(T₀)`, by `SG`. -/
theorem isSemidirect_SG {K : Subgroup (P R)} (h1 : SGi ≤ K) :
    IsSemidirect K (part0 K) SGi where
  normal := by
    rintro x - y ⟨hl, hy⟩
    have hl : y.1.det = 1 := hl
    have hy : y.2 = 1 := hy
    refine ⟨?_, ?_⟩
    · change (x.1 * y.1 * x.1⁻¹).det = 1
      rw [map_mul, map_mul, hl, mul_one, map_inv, mul_inv_cancel]
    · change x.2 * y.2 * x.2⁻¹ = 1
      rw [hy, mul_one, mul_inv_cancel]
  inf_eq := by
    rw [eq_bot_iff]
    rintro x ⟨⟨-, h, -⟩, h1, h2⟩
    exact Prod.ext (T0_ext h (one_mem _) (Eq.trans h1 (map_one _).symm)) h2
  sup_eq := by
    refine le_antisymm (sup_le inf_le_left h1) fun x hx => ?_
    have hL : (((bor x.1.det 0)⁻¹ * x.1, 1) : P R) ∈ SGi :=
      ⟨by change GeneralLinearGroup.det _ = 1; rw [map_mul, map_inv, det_bor, inv_mul_cancel],
        rfl⟩
    have e : x = (bor x.1.det 0, x.2) * ((bor x.1.det 0)⁻¹ * x.1, 1) :=
      Prod.ext (mul_inv_cancel_left _ _).symm (mul_one _).symm
    have h3 : ((bor x.1.det 0, x.2) : P R) ∈ K := by
      rw [e] at hx
      exact (Subgroup.mul_mem_cancel_right _ (h1 hL)).1 hx
    rw [e]
    exact mul_mem (Subgroup.mem_sup_left ⟨h3, ⟨_, rfl⟩, trivial⟩) (Subgroup.mem_sup_right hL)

/-- (44) of page 392, (19) of page 400, (32) of page 416: `ℳ_{ρ,σ}` is the semidirect product of
`S𝒢*_{ρ,σ}(0)` by `SG`. The pages define `ℳ_{ρ,σ}` so. -/
@[montpellier "140-3, 392", montpellier "140-3, 400", montpellier "140-3, 416"]
theorem M_isSemidirect (r s : G R) : IsSemidirect (M r s) (part0 (SGstar r s)) SGi :=
  part0_M r s ▸ isSemidirect_SG (SGi_le r s)

/-- (16) of page 465: `ℳ[0]` is the semidirect product of `ℳ(0)` by `L₀`, and `L₀` is the
intersection of `ℳ[0]` with `SG`. -/
@[montpellier "140-3, 465"]
theorem M0_isSemidirect (r s : G R) : IsSemidirect (M r s ⊓ B0.prod ⊤) (part0 (M r s)) Lam0 ∧
    M r s ⊓ B0.prod ⊤ ⊓ SGi = Lam0 := by
  rw [M_inf_B0, part0_M]
  refine ⟨(eq_22 r s).1, le_antisymm ?_ (le_inf (Lam0_le_SGstar r s) ?_)⟩
  · rintro x ⟨hx, h1, h2⟩
    obtain ⟨m, l, hm⟩ := hx.1.1
    have h1 : x.1.det = 1 := h1
    rw [hm, det_bor] at h1
    exact ⟨⟨l, by rw [hm, h1]⟩, h2⟩
  · rintro x ⟨⟨l, hl⟩, h⟩
    exact ⟨by change x.1.det = 1; rw [hl, det_bor], h⟩

/-! ## The neutral component and the Théorème of page 400 -/

/-- `ℳ°_{ρ,σ}`, the kernel of `(ε₂, ε₃) : ℳ_{ρ,σ} → μ₂ × μ₂`, (145) of page 450. The pages call it
the neutral component; that is not discussed here. -/
@[montpellier "140-3, 450"]
def M₁ (r s : G R) : Subgroup (P R) := M r s ⊓ signs.ker

/-- (16) of page 399: `ℳ°_{ρ,σ}` is the group of the `(U, a, b)` in `G × T_ρ × T_σ` such that
`det U = det a = det b`. -/
@[montpellier "140-3, 399"]
theorem mem_M₁ {r s : G R} {x : P R} : x ∈ M₁ r s ↔ x.2.1 ∈ T r ∧ x.2.2.1 ∈ T s ∧ x.2.2.2 = 1 ∧
    x.1.det = x.2.2.1.det ∧ x.2.1.det = x.2.2.1.det := by
  have hs : x ∈ signs.ker ↔ x.2.2.2 = 1 ∧ x.2.2.1.det / x.2.1.det = 1 := Prod.ext_iff
  change x ∈ M r s ∧ x ∈ signs.ker ↔ _
  rw [mem_M, hs]
  constructor
  · rintro ⟨⟨⟨ha, hb⟩, h1, -⟩, h3, h4⟩
    refine ⟨ha, mem_N_one.1 ?_, h3, h1, (div_eq_one.1 h4).symm⟩
    rw [← h3]
    exact hb
  · rintro ⟨ha, hb, h3, h1, h2⟩
    refine ⟨⟨⟨ha, ?_⟩, h1, by rw [h2]⟩, h3, by rw [h2, div_self']⟩
    rw [show x.2.2 = (x.2.2.1, 1) from Prod.ext rfl h3]
    exact mem_N_one.2 hb

lemma SGi_le_M₁ (r s : G R) : SGi ≤ M₁ r s := by
  rintro ⟨g, y⟩ ⟨h, hy⟩
  obtain rfl : y = 1 := hy
  have h : g.det = 1 := h
  exact mem_M₁.2 ⟨one_mem _, one_mem _, rfl, h.trans (map_one _).symm, rfl⟩

/-- (39) of page 418: `ℳ°_{ρ,σ}` is the semidirect product of `ℳ°(0)` by `SG`. -/
@[montpellier "140-3, 399", montpellier "140-3, 418"]
theorem M₁_isSemidirect (r s : G R) : IsSemidirect (M₁ r s) (part0 (M₁ r s)) SGi :=
  isSemidirect_SG (SGi_le_M₁ r s)

/-- `ℳ_{ρ,σ}` and `ℳ(0)` have the same image by a homomorphism trivial on `SG`. -/
lemma map_part0 {H : Type*} [Group H] {K : Subgroup (P R)} (h1 : SGi ≤ K) (f : P R →* H)
    (hf : SGi ≤ f.ker) : (part0 K).map f = K.map f := by
  conv_rhs => rw [← (isSemidirect_SG h1).sup_eq, Subgroup.map_sup,
    (Subgroup.map_eq_bot_iff _).2 hf, sup_bot_eq]

lemma SGi_le_ker_signs : (SGi : Subgroup (P R)) ≤ signs.ker := by
  rintro ⟨g, y⟩ ⟨-, hy⟩
  obtain rfl : y = 1 := hy
  exact Prod.ext rfl (div_self' _)

/-- (20) of page 400, on the points with values in `R`: the image of `ℳ_{ρ,σ} → μ₂ × μ₂` is the set
of the `(ε, ε')` such that `εε'` is of the form `det b/det a`, with `a` in `T_ρ`, `b` in `T_σ`. The
kernel is `ℳ°_{ρ,σ}` by definition. -/
@[montpellier "140-3, 400"]
theorem range_signs_M (u v : Rˣ) (w : R) (hs : (sigma u v w).val.trace = 0) (e e' : Rˣ) :
    (e, e') ∈ (M (rho u v w) (sigma u v w)).map signs ↔
      e ^ 2 = 1 ∧ e' ^ 2 = 1 ∧ ∃ a ∈ T (rho u v w), ∃ b ∈ T (sigma u v w),
        e * e' = b.det / a.det := by
  rw [← map_part0 (SGi_le _ _) _ SGi_le_ker_signs, part0_M]
  exact range_signs u v w hs e e'

/-- (20) of page 400: `ℳ_{ρ,σ} → μ₂ × μ₂` is surjective on the points with values in `R` if the
square roots of 1 in `R` are squares. -/
@[montpellier "140-3, 400"]
theorem signs_surjective_M (u v : Rˣ) (w : R) (hs : (sigma u v w).val.trace = 0)
    (hR : ∀ c : Rˣ, c ^ 2 = 1 → IsSquare c) {e e' : Rˣ} (he : e ^ 2 = 1) (he' : e' ^ 2 = 1) :
    (e, e') ∈ (M (rho u v w) (sigma u v w)).map signs := by
  rw [← map_part0 (SGi_le _ _) _ SGi_le_ker_signs, part0_M]
  exact signs_surjective u v w hs hR he he'

/-- The centraliser of `ρ` is commutative. -/
lemma T_comm (u v : Rˣ) (w : R) {g h : G R} (hg : g ∈ T (rho u v w)) (hh : h ∈ T (rho u v w)) :
    g * h = h * g := by
  have key {k : G R} (hk : k ∈ T (rho u v w)) : k.val 0 1 * v = u * k.val 1 0 ∧
      k.val 0 0 * u + k.val 0 1 * w = u * k.val 1 1 := by
    have e1 := congrArg Units.val (Subgroup.mem_centralizer_singleton_iff.1 hk)
    change k.val * !![0, (u : R); v, w] = !![0, (u : R); v, w] * k.val at e1
    have a0 := congrFun (congrFun e1 0) 0
    have a1 := congrFun (congrFun e1 0) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero,
      cons_val_one, cons_val_fin_one, mul_zero, zero_mul, zero_add] at a0 a1
    exact ⟨a0, a1⟩
  obtain ⟨g0, g1⟩ := key hg
  obtain ⟨h0, h1⟩ := key hh
  have k : g.val 0 1 * h.val 1 0 = g.val 1 0 * h.val 0 1 :=
    u.isUnit.mul_left_cancel (by linear_combination h.val 0 1 * g0 - g.val 0 1 * h0)
  refine Units.ext ?_
  ext i j
  refine u.isUnit.mul_left_cancel ?_
  fin_cases i <;> fin_cases j <;>
    simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one,
      Fin.isValue]
  · linear_combination h.val 0 1 * g0 - g.val 0 1 * h0
  · linear_combination h.val 0 1 * g1 - g.val 0 1 * h1
  · linear_combination g.val 1 0 * h1 - h.val 1 0 * g1 + w * k
  · linear_combination g.val 0 1 * h0 - h.val 0 1 * g0

/-- (21) of page 400: `ST_ρ × ST_σ` is the kernel of `Θ` in `ℳ°_{ρ,σ}`. -/
@[montpellier "140-3, 400"]
theorem mem_ker_theta (r s : G R) (x : P R) : x ∈ M₁ r s ⊓ theta.ker ↔
    x.1 = 1 ∧ (x.2.1 ∈ T r ∧ x.2.1.det = 1) ∧ (x.2.2.1 ∈ T s ∧ x.2.2.1.det = 1) ∧
      x.2.2.2 = 1 := by
  change x ∈ M₁ r s ∧ x.1 = 1 ↔ _
  rw [mem_M₁]
  constructor
  · rintro ⟨⟨ha, hb, he, h1, h2⟩, h⟩
    rw [h, map_one] at h1
    exact ⟨h, ⟨ha, h2.trans h1.symm⟩, ⟨hb, h1.symm⟩, he⟩
  · rintro ⟨h, ⟨ha, h1⟩, ⟨hb, h2⟩, he⟩
    exact ⟨⟨ha, hb, he, by rw [h, h2, map_one], h1.trans h2.symm⟩, h⟩

/-- Pages 418 and 422, and the Théorème of page 400 with the correction of the header: `ST_ρ × ST_σ`
is central in `ℳ°_{ρ,σ}`. -/
@[montpellier "140-3, 400", montpellier "140-3, 418"]
theorem ker_theta_central (u v : Rˣ) (w : R) {x y : P R}
    (hx : x ∈ M₁ (rho u v w) (sigma u v w) ⊓ theta.ker)
    (hy : y ∈ M₁ (rho u v w) (sigma u v w)) : x * y = y * x := by
  obtain ⟨hx, h⟩ := hx
  have h : x.1 = 1 := h
  have hx := mem_M₁.1 hx
  have hy := mem_M₁.1 hy
  refine Prod.ext ?_ (Prod.ext (T_comm u v w hx.1 hy.1)
    (Prod.ext (T_comm _ _ _ hx.2.1 hy.2.1) (mul_comm _ _)))
  change x.1 * y.1 = y.1 * x.1
  rw [h, one_mul, mul_one]

/-- (22) of page 400, on the points with values in `R`: the image of `Θ : ℳ°_{ρ,σ} → G`. -/
@[montpellier "140-3, 400"]
theorem range_theta (r s : G R) (g : G R) : g ∈ (M₁ r s).map theta ↔
    (∃ a ∈ T r, a.det = g.det) ∧ ∃ b ∈ T s, b.det = g.det := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨ha, hb, -, h1, h2⟩ := mem_M₁.1 hx
    exact ⟨⟨_, ha, h2.trans h1.symm⟩, _, hb, h1.symm⟩
  · rintro ⟨⟨a, ha, h1⟩, b, hb, h2⟩
    exact ⟨(g, a, b, 1), mem_M₁.2 ⟨ha, hb, rfl, h2.symm, h1.trans h2.symm⟩, rfl⟩

/-- (22) of page 400: `Θ : ℳ°_{ρ,σ} → G` is surjective on the points with values in `R` if the units
of `R` are squares. -/
@[montpellier "140-3, 400"]
theorem theta_surjective (r s : G R) (hR : ∀ c : Rˣ, IsSquare c) (g : G R) :
    g ∈ (M₁ r s).map theta := by
  obtain ⟨c, hc⟩ := hR g.det
  have h : (scal c : G R).det = g.det := by rw [det_scal, sq, hc]
  exact (range_theta r s g).2 ⟨⟨_, scal_mem r c, h⟩, _, scal_mem s c, h⟩

/-- (23) and (24) of page 400, (145) of page 450: the kernel `ℳ°⁺_{ρ,σ}` of `χ = det Θ` on
`ℳ°_{ρ,σ}` is `ST_ρ × ST_σ × SG`. -/
@[montpellier "140-3, 400", montpellier "140-3, 450"]
theorem mem_M₁_plus (r s : G R) (x : P R) : x ∈ M₁ r s ⊓ dU.ker ↔
    x.1.det = 1 ∧ (x.2.1 ∈ T r ∧ x.2.1.det = 1) ∧ (x.2.2.1 ∈ T s ∧ x.2.2.1.det = 1) ∧
      x.2.2.2 = 1 := by
  change x ∈ M₁ r s ∧ x.1.det = 1 ↔ _
  rw [mem_M₁]
  constructor
  · rintro ⟨⟨ha, hb, he, h1, h2⟩, h⟩
    rw [h] at h1
    exact ⟨h, ⟨ha, h2.trans h1.symm⟩, ⟨hb, h1.symm⟩, he⟩
  · rintro ⟨h, ⟨ha, h1⟩, ⟨hb, h2⟩, he⟩
    exact ⟨⟨ha, hb, he, h.trans h2.symm, h1.trans h2.symm⟩, h⟩

/-- (144) of page 450: `det b = χ` and `det a = ε₃χ` on `ℳ_{ρ,σ}`. -/
@[montpellier "140-3, 450"]
theorem eq_144 {r s : G R} {x : P R} (hx : x ∈ M r s) :
    dB x = dU x ∧ dA x = (dB / dA : P R →* Rˣ) x * dU x := by
  obtain ⟨-, h1, h2⟩ := mem_M.1 hx
  refine ⟨h1.symm, ?_⟩
  change x.2.1.det = x.2.2.1.det / x.2.1.det * x.1.det
  rw [h1, div_mul_eq_mul_div, ← sq, h2, sq, mul_div_cancel_right]

/-! ## The subgroups `ℛ_{ρ,σ}` and `Sℛ_{ρ,σ}` -/

/-- `ℛ_{ρ,σ}`, the kernel of `ℳ_{ρ,σ} → PG`, that is the group of the `(U, a, b)` such that `U` is
a scalar. The kernel of `G → PG` is taken to be the group of the scalars. -/
@[montpellier "140-3, 433"]
def Rr (r s : G R) : Subgroup (P R) := M r s ⊓ (scal : Rˣ →* G R).range.prod ⊤

/-- `ℛ°_{ρ,σ}`, the kernel of `ℳ°_{ρ,σ} → PG`. -/
@[montpellier "140-3, 424", montpellier "140-3, 433"]
def Rr₁ (r s : G R) : Subgroup (P R) := M₁ r s ⊓ (scal : Rˣ →* G R).range.prod ⊤

/-- `Sℛ_{ρ,σ}`, the kernel of `Θ : ℳ_{ρ,σ} → G`. -/
@[montpellier "140-3, 433"]
def SRr (r s : G R) : Subgroup (P R) := M r s ⊓ theta.ker

/-- (74) of page 424: `ℛ°_{ρ,σ}` is the fibre product of `T_ρ ×_{𝔾_m} T_σ` and `𝔾_m` over `𝔾_m`,
by `λ ↦ λ²`. -/
@[montpellier "140-3, 424"]
theorem mem_Rr₁ (r s : G R) (x : P R) : x ∈ Rr₁ r s ↔ ∃ c : Rˣ, x.1 = scal c ∧
    x.2.1 ∈ T r ∧ x.2.2.1 ∈ T s ∧ x.2.2.2 = 1 ∧ x.2.1.det = c ^ 2 ∧ x.2.2.1.det = c ^ 2 := by
  constructor
  · rintro ⟨hx, ⟨c, hc⟩, -⟩
    obtain ⟨ha, hb, he, h1, h2⟩ := mem_M₁.1 hx
    have hc : x.1 = scal c := hc.symm
    rw [hc, det_scal] at h1
    exact ⟨c, hc, ha, hb, he, h2.trans h1.symm, h1.symm⟩
  · rintro ⟨c, hc, ha, hb, he, h1, h2⟩
    exact ⟨mem_M₁.2 ⟨ha, hb, he, by rw [hc, det_scal, h2], h1.trans h2.symm⟩, ⟨c, hc.symm⟩,
      trivial⟩

/-- `ℛ_{ρ,σ}` commutes with `SG`, page 435. -/
@[montpellier "140-3, 435"]
theorem Rr_comm {r s : G R} {x y : P R} (hx : x ∈ Rr r s) (hy : y ∈ SGi) : x * y = y * x := by
  obtain ⟨-, ⟨c, hc⟩, -⟩ := hx
  have hy : y.2 = 1 := hy.2
  refine Prod.ext ?_ ?_
  · change x.1 * y.1 = y.1 * x.1
    rw [← hc]
    exact scal_comm c _
  · change x.2 * y.2 = y.2 * x.2
    rw [hy, one_mul, mul_one]

/-- (97) of page 432, page 433: `ℛ_{ρ,σ} ∩ SG = μ₂`. -/
@[montpellier "140-3, 425", montpellier "140-3, 432", montpellier "140-3, 433"]
theorem mem_Rr_inf (r s : G R) (x : P R) :
    x ∈ Rr r s ⊓ SGi ↔ ∃ c : Rˣ, c ^ 2 = 1 ∧ x = (scal c, 1) := by
  constructor
  · rintro ⟨⟨-, ⟨c, hc⟩, -⟩, h1, h2⟩
    have h1 : x.1.det = 1 := h1
    rw [← hc] at h1
    exact ⟨c, (det_scal c).symm.trans h1, Prod.ext hc.symm h2⟩
  · rintro ⟨c, hc, rfl⟩
    have h : ((scal c, 1) : P R) ∈ SGi := ⟨(det_scal c).trans hc, rfl⟩
    exact ⟨⟨SGi_le r s h, ⟨c, rfl⟩, trivial⟩, h⟩

/-- (97) of page 432, page 433: `Sℛ_{ρ,σ} ∩ SG = {1}`. -/
@[montpellier "140-3, 432", montpellier "140-3, 433"]
theorem SRr_inf (r s : G R) : SRr r s ⊓ SGi = ⊥ :=
  eq_bot_iff.2 fun _ hx => Prod.ext hx.1.2 hx.2.2

/-- (98) of page 433: `Sℛ_{ρ,σ}` is `S'T_ρ × SN'_σ`, where `S'T_ρ` is the group of the `a` such that
`(det a)² = 1`, and `SN'_σ` the group of the `b` such that `det b = 1`. -/
@[montpellier "140-3, 433"]
theorem mem_SRr (r s : G R) (x : P R) : x ∈ SRr r s ↔
    x.1 = 1 ∧ (x.2.1 ∈ T r ∧ x.2.1.det ^ 2 = 1) ∧ (x.2.2 ∈ N s ∧ x.2.2.1.det = 1) := by
  change x ∈ M r s ∧ x.1 = 1 ↔ _
  rw [mem_M]
  constructor
  · rintro ⟨⟨⟨ha, hb⟩, h1, h2⟩, h⟩
    rw [h, map_one] at h1
    exact ⟨h, ⟨ha, by rw [← h2, ← h1, one_pow]⟩, hb, h1.symm⟩
  · rintro ⟨h, ⟨ha, h1⟩, hb, h2⟩
    exact ⟨⟨⟨ha, hb⟩, by rw [h, h2, map_one], by rw [h1, h2, one_pow]⟩, h⟩

/-- (99) of page 434: `ℳ⁺_{ρ,σ}`, the kernel of `χ`, is the direct product of `Sℛ_{ρ,σ}` by `SG`:
these subgroups generate it, their intersection is trivial (`SRr_inf`) and they commute
(`SRr_comm`). -/
@[montpellier "140-3, 434"]
theorem SRr_sup (r s : G R) : SRr r s ⊔ SGi = M r s ⊓ dU.ker := by
  refine le_antisymm (sup_le (fun x hx => ⟨hx.1, ?_⟩) fun x hx => ⟨SGi_le r s hx, hx.1⟩) ?_
  · have h : x.1 = 1 := hx.2
    change x.1.det = 1
    rw [h, map_one]
  · rintro x ⟨hx, h⟩
    have h : x.1.det = 1 := h
    have hL : ((x.1, 1) : P R) ∈ SGi := ⟨h, rfl⟩
    have e : x = (1, x.2) * (x.1, 1) := Prod.ext (one_mul _).symm (mul_one _).symm
    have h3 : ((1, x.2) : P R) ∈ M r s := by
      rw [e] at hx
      exact (Subgroup.mul_mem_cancel_right _ (SGi_le r s hL)).1 hx
    rw [e]
    exact mul_mem (Subgroup.mem_sup_left ⟨h3, rfl⟩) (Subgroup.mem_sup_right hL)

lemma SRr_le (r s : G R) : SRr r s ≤ Rr r s := fun _ hx =>
  ⟨hx.1, ⟨1, (map_one _).trans (Eq.symm hx.2)⟩, trivial⟩

/-- `Sℛ_{ρ,σ}` commutes with `SG`. -/
@[montpellier "140-3, 434"]
theorem SRr_comm {r s : G R} {x y : P R} (hx : x ∈ SRr r s) (hy : y ∈ SGi) : x * y = y * x :=
  Rr_comm (SRr_le r s hx) hy

/-- (101) and (102) of pages 434 and 435, on the points with values in `R`: the image of
`ℛ_{ρ,σ} × SG → ℳ_{ρ,σ}` is the set of the elements `x` such that `χ(x) = det Θ(x)` is a square. So
the map is surjective after the adjunction of a square root. -/
@[montpellier "140-3, 434", montpellier "140-3, 435"]
theorem mem_Rr_sup (r s : G R) (x : P R) :
    x ∈ Rr r s ⊔ SGi ↔ x ∈ M r s ∧ IsSquare x.1.det := by
  constructor
  · intro hx
    refine ⟨sup_le inf_le_left (SGi_le r s) hx, ?_⟩
    have h : Rr r s ⊔ SGi ≤ (powMonoidHom 2 : Rˣ →* Rˣ).range.comap dU := by
      refine sup_le ?_ ?_
      · rintro y ⟨-, ⟨c, hc⟩, -⟩
        have hc : scal c = y.1 := hc
        exact ⟨c, (det_scal c).symm.trans (congrArg GeneralLinearGroup.det hc)⟩
      · rintro y ⟨hy, -⟩
        exact ⟨1, (one_pow 2).trans (Eq.symm hy)⟩
    obtain ⟨c, hc⟩ := h hx
    exact ⟨c, (Eq.symm hc).trans (sq c)⟩
  · rintro ⟨hx, c, hc⟩
    have hL : (((scal c)⁻¹ * x.1, 1) : P R) ∈ SGi :=
      ⟨by change GeneralLinearGroup.det _ = 1
          rw [map_mul, map_inv, det_scal, hc, sq, inv_mul_cancel], rfl⟩
    have e : x = (scal c, x.2) * ((scal c)⁻¹ * x.1, 1) :=
      Prod.ext (mul_inv_cancel_left _ _).symm (mul_one _).symm
    have h3 : ((scal c, x.2) : P R) ∈ M r s := by
      rw [e] at hx
      exact (Subgroup.mul_mem_cancel_right _ (SGi_le r s hL)).1 hx
    rw [e]
    exact mul_mem (Subgroup.mem_sup_left ⟨h3, ⟨c, rfl⟩, trivial⟩) (Subgroup.mem_sup_right hL)

/-- (118) and (119) of page 441: `i_R : 𝔾_m → ℛ°_{ρ,σ}`, `λ ↦ (λ, λ, λ)`. -/
@[montpellier "140-3, 441"]
def iR : Rˣ →* P R := scal.prod (scal.prod (scal.prod 1))

lemma iR_mem (r s : G R) (c : Rˣ) : iR c ∈ Rr₁ r s :=
  (mem_Rr₁ r s _).2 ⟨c, rfl, scal_mem r c, scal_mem s c, rfl, det_scal c, det_scal c⟩

/-- (123) of page 442 and (124) of page 443: `ℛ_{ρ,σ} ≃ S'T_ρ × SN'_σ × 𝔾_m`, `(a, b, λ)` giving
`(λ, λa, λb)`; that is, every element of `ℛ_{ρ,σ}` is in one and only one way the product of
`i_R(λ)` and of an element of `Sℛ_{ρ,σ}`. The two factors commute (`iR_comm`). -/
@[montpellier "140-3, 442", montpellier "140-3, 443"]
theorem mem_Rr_iff (r s : G R) (x : P R) :
    x ∈ Rr r s ↔ ∃! y : Rˣ × P R, y.2 ∈ SRr r s ∧ x = iR y.1 * y.2 := by
  constructor
  · rintro ⟨hx, ⟨c, hc⟩, -⟩
    have hi : iR c ∈ M r s := (iR_mem r s c).1.1
    have hx : x ∈ M r s := hx
    have hm : (iR c)⁻¹ * x ∈ M r s := mul_mem (inv_mem hi) hx
    refine ⟨(c, (iR c)⁻¹ * x), ⟨⟨hm, ?_⟩,
      (mul_inv_cancel_left _ _).symm⟩, ?_⟩
    · change (scal c)⁻¹ * x.1 = 1
      rw [← hc]
      exact inv_mul_cancel _
    · rintro ⟨d, y⟩ ⟨⟨-, hy⟩, rfl⟩
      have hy : y.1 = 1 := hy
      have h : scal c = scal d * y.1 := hc
      obtain rfl := scal_injective (h.trans (by rw [hy, mul_one]))
      exact Prod.ext rfl (inv_mul_cancel_left _ _).symm
  · rintro ⟨⟨c, y⟩, ⟨hy, rfl⟩, -⟩
    refine ⟨mul_mem (iR_mem r s c).1.1 hy.1, ⟨c, ?_⟩, trivial⟩
    have h : y.1 = 1 := hy.2
    change scal c = scal c * y.1
    rw [h, mul_one]

/-- `i_R(λ)` commutes with all the `(U, a, b, ε)`. -/
theorem iR_comm (c : Rˣ) (x : P R) : iR c * x = x * iR c :=
  Prod.ext (scal_comm c _) (Prod.ext (scal_comm c _) (Prod.ext (scal_comm c _) (mul_comm _ _)))

/-! ## The centres -/

/-- A matrix that commutes with `(1 1; 0 1)` and `(1 0; 1 1)` is a scalar. -/
lemma scal_of_comm {g : G R} (h1 : g * bor 1 1 = bor 1 1 * g) (h2 : g * eps1 1 = eps1 1 * g) :
    ∃ c : Rˣ, g = scal c := by
  have e1 := congrArg Units.val h1
  have e2 := congrArg Units.val h2
  change g.val * !![((1 : Rˣ) : R), 1; 0, 1] = !![((1 : Rˣ) : R), 1; 0, 1] * g.val at e1
  change g.val * !![(1 : R), 0; 1, 1] = !![(1 : R), 0; 1, 1] * g.val at e2
  have a0 := congrFun (congrFun e1 0) 0
  have a1 := congrFun (congrFun e1 0) 1
  have b0 := congrFun (congrFun e2 0) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero, cons_val_one,
    cons_val_fin_one, mul_zero, zero_mul, add_zero, Units.val_one, mul_one, one_mul] at a0 a1 b0
  have hc : g.val 1 0 = 0 := by linear_combination -a0
  have hb : g.val 0 1 = 0 := by linear_combination b0
  have hd : g.val 0 0 = g.val 1 1 := by linear_combination a1
  have hu : IsUnit (g.val 0 0) := by
    have h := g.det.isUnit
    rw [GeneralLinearGroup.val_det_apply, det_fin_two, hb, zero_mul, sub_zero] at h
    exact isUnit_of_mul_isUnit_left h
  refine ⟨hu.unit, Units.ext ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [scal, algebraMap_matrix_apply, hb, hc, hd]

lemma det_eps1 (n : R) : (eps1 n).det = 1 := Units.ext (by simp [eps1])

/-- An element of `P` that commutes with `SG` has a scalar first component. -/
lemma scal_of_comm_SGi {x : P R} (h : ∀ y ∈ SGi, x * y = y * x) : ∃ c : Rˣ, x.1 = scal c :=
  scal_of_comm (congrArg Prod.fst (h (bor 1 1, 1) ⟨det_bor _ _, rfl⟩))
    (congrArg Prod.fst (h (eps1 1, 1) ⟨det_eps1 _, rfl⟩))

/-- The Proposition of page 424: `ℛ°_{ρ,σ}` is the centre of `ℳ°_{ρ,σ}`. The statement is for the
points with values in any `R`; hence it holds for the functors. -/
@[montpellier "140-3, 424", montpellier "140-3, 425"]
theorem center_M₁ (u v : Rˣ) (w : R) (x : P R) :
    (x ∈ M₁ (rho u v w) (sigma u v w) ∧
      ∀ y ∈ M₁ (rho u v w) (sigma u v w), x * y = y * x) ↔
    x ∈ Rr₁ (rho u v w) (sigma u v w) := by
  constructor
  · rintro ⟨hx, h⟩
    obtain ⟨c, hc⟩ := scal_of_comm_SGi fun y hy => h y (SGi_le_M₁ _ _ hy)
    exact ⟨hx, ⟨c, hc.symm⟩, trivial⟩
  · rintro ⟨hx, ⟨c, hc⟩, -⟩
    refine ⟨hx, fun y hy => ?_⟩
    have hx := mem_M₁.1 hx
    have hy := mem_M₁.1 hy
    refine Prod.ext ?_ (Prod.ext (T_comm u v w hx.1 hy.1)
      (Prod.ext (T_comm _ _ _ hx.2.1 hy.2.1) (mul_comm _ _)))
    change x.1 * y.1 = y.1 * x.1
    rw [← hc]
    exact scal_comm c _

/-- (128) of page 445: the centre of `ℳ_{ρ,σ}` is `S'T_ρ × μ₂ × 𝔾_m`, `(a, ε, λ)` giving
`(λ, λa, λε)`, if `Tr σ = 0` and if 2 is not a zero divisor in `R`. The last hypothesis is ours: the
page has group schemes, and does not discuss it. -/
@[montpellier "140-3, 445"]
theorem center_M (u v : Rˣ) (w : R) (hs : (sigma u v w).val.trace = 0)
    (h2 : ∀ t : R, 2 * t = 0 → t = 0) (x : P R) :
    (x ∈ M (rho u v w) (sigma u v w) ∧
      ∀ y ∈ M (rho u v w) (sigma u v w), x * y = y * x) ↔
    ∃! y : G R × Rˣ × Rˣ, (y.1 ∈ T (rho u v w) ∧ y.1.det ^ 2 = 1) ∧ y.2.1 ^ 2 = 1 ∧
      x = (scal y.2.2, scal y.2.2 * y.1, scal (y.2.2 * y.2.1), 1) := by
  constructor
  · rintro ⟨hx, h⟩
    obtain ⟨c, hc⟩ := scal_of_comm_SGi fun y hy => h y (SGi_le _ _ hy)
    obtain ⟨⟨ha, hb⟩, h1, h3⟩ := mem_M.1 hx
    have hw : (u : R) - w = 0 := by rwa [sigma, trace_rho] at hs
    -- `b` commutes with `diag(−1, 1)` and with `σ`
    have k1 : x.2.2.1 * bor (-1) 0 = bor (-1) 0 * x.2.2.1 :=
      congrArg (fun z : P R => z.2.2.1) (h (bor (-1) 0, 1, bor (-1) 0, -1)
        (mem_M.2 ⟨⟨one_mem _, neg_one_mem u v w hs⟩, rfl, by
          rw [det_bor, map_one, one_pow, neg_one_sq]⟩))
    have dr : (rho u v w).det = -(u * v) := Units.ext (det_rho u v w)
    have ds : (sigma u v w).det = -(u * v) := by
      rw [sigma, show (rho (-u) (-v) (u - w) : G R).det = -(-u * -v) from Units.ext (det_rho _ _ _),
        neg_mul_neg]
    have k2 : x.2.2.1 * sigma u v w = sigma u v w * x.2.2.1 :=
      congrArg (fun z : P R => z.2.2.1) (h (sigma u v w, rho u v w, sigma u v w, 1)
        (mem_M.2 ⟨⟨Subgroup.mem_centralizer_singleton_iff.2 rfl,
          mem_N_one.2 (Subgroup.mem_centralizer_singleton_iff.2 rfl)⟩, rfl, by
          rw [dr, ds]⟩))
    have e1 := congrArg Units.val k1
    have e2 := congrArg Units.val k2
    set b : G R := x.2.2.1 with hbdef
    change b.val * !![((-1 : Rˣ) : R), 0; 0, 1] = !![((-1 : Rˣ) : R), 0; 0, 1] * b.val at e1
    change b.val * !![0, ((-u : Rˣ) : R); ((-v : Rˣ) : R), u - w] =
      !![0, ((-u : Rˣ) : R); ((-v : Rˣ) : R), u - w] * b.val at e2
    have a01 := congrFun (congrFun e1 0) 1
    have a10 := congrFun (congrFun e1 1) 0
    have b01 := congrFun (congrFun e2 0) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero,
      cons_val_one, cons_val_fin_one, mul_zero, zero_mul, add_zero, zero_add, Units.val_neg,
      Units.val_one, mul_one, one_mul] at a01 a10 b01
    have q0 : b.val 0 1 = 0 := h2 _ (by linear_combination a01)
    have r0 : b.val 1 0 = 0 := h2 _ (by linear_combination -a10)
    have ps : b.val 0 0 = b.val 1 1 :=
      u.isUnit.mul_left_cancel (by linear_combination -b01 + (u - w) * q0)
    have hu : IsUnit (b.val 0 0) := by
      have h := b.det.isUnit
      rw [GeneralLinearGroup.val_det_apply, det_fin_two, q0, zero_mul, sub_zero] at h
      exact isUnit_of_mul_isUnit_left h
    obtain ⟨d, hd⟩ : ∃ d : Rˣ, b = scal d := by
      refine ⟨hu.unit, Units.ext ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp [scal, algebraMap_matrix_apply, q0, r0, ps]
    have hdc : d ^ 2 = c ^ 2 := by rw [← det_scal, ← hd, ← h1, hc, det_scal]
    have he : x.2.2.2 = 1 := by
      have := hb.2
      change b * sigma u v w * b⁻¹ = _ at this
      rw [k2, mul_inv_cancel_right] at this
      exact scal_injective (mul_right_cancel (b := sigma u v w)
        (by rw [← this, map_one, one_mul]))
    refine ⟨((scal c)⁻¹ * x.2.1, c⁻¹ * d, c), ⟨⟨mul_mem (inv_mem (scal_mem _ c)) ha, ?_⟩, ?_, ?_⟩,
      ?_⟩
    · change ((scal c)⁻¹ * x.2.1).det ^ 2 = 1
      rw [map_mul, map_inv, det_scal, mul_pow, ← h3, hd, det_scal, hdc, ← mul_pow,
        inv_mul_cancel, one_pow]
    · change (c⁻¹ * d) ^ 2 = 1
      rw [mul_pow, hdc, ← mul_pow, inv_mul_cancel, one_pow]
    · change x = (scal c, scal c * ((scal c)⁻¹ * x.2.1), scal (c * (c⁻¹ * d)), 1)
      rw [mul_inv_cancel_left, mul_inv_cancel_left, ← hd]
      exact Prod.ext hc (Prod.ext rfl (Prod.ext rfl he))
    · rintro ⟨a', m, c'⟩ ⟨-, -, hx'⟩
      have i1 : x.1 = scal c' := congrArg Prod.fst hx'
      obtain rfl : c = c' := scal_injective (hc.symm.trans i1)
      have i2 : x.2.1 = scal c * a' := congrArg (fun z : P R => z.2.1) hx'
      have i3 : b = scal (c * m) := congrArg (fun z : P R => z.2.2.1) hx'
      refine Prod.ext (by rw [i2, inv_mul_cancel_left]) (Prod.ext ?_ rfl)
      change m = c⁻¹ * d
      rw [scal_injective (hd.symm.trans i3), inv_mul_cancel_left]
  · rintro ⟨⟨a, m, c⟩, ⟨⟨ha, h1⟩, hm, rfl⟩, -⟩
    have hc : scal (c * m) ∈ T (sigma u v w) := scal_mem _ _
    refine ⟨mem_M.2 ⟨⟨mul_mem (scal_mem _ c) ha, mem_N_one.2 hc⟩, ?_, ?_⟩, fun y hy => ?_⟩
    · change (scal c).det = (scal (c * m)).det
      rw [det_scal, det_scal, mul_pow, hm, mul_one]
    · change (scal (c * m)).det ^ 2 = (scal c * a).det ^ 2
      have h1 : a.det ^ 2 = 1 := h1
      rw [map_mul GeneralLinearGroup.det (scal c) a, mul_pow, h1, det_scal, det_scal, mul_pow, hm,
        mul_one, mul_one]
    · exact Prod.ext (scal_comm c _) (Prod.ext
        (T_comm u v w (mul_mem (scal_mem _ c) ha) (mem_M.1 hy).1.1)
        (Prod.ext (scal_comm _ _) (mul_comm _ _)))

/-! ## Integral points in the modular case -/

/-- Page 418 against page 400: in the modular case over `ℤ` (`u = 1`, `v = −1`, `w = 1`), the
element `(1, 1, σ)` of `ST_ρ × ST_σ` does not commute with the element `(τ, 1, τ)` of `ℳ_{ρ,σ}`,
where `τ = diag(−1, 1)`. So `ST_ρ × ST_σ` is not central in `ℳ_{ρ,σ}`. -/
@[montpellier "140-3, 418"]
theorem not_central : ∃ x ∈ M₁ (rho 1 (-1) (1 : ℤ)) (sigma 1 (-1) 1) ⊓ theta.ker,
    ∃ y ∈ M (rho 1 (-1) (1 : ℤ)) (sigma 1 (-1) 1), x * y ≠ y * x := by
  have hs : (sigma 1 (-1) (1 : ℤ)).val.trace = 0 := by rw [sigma, trace_rho]; simp
  refine ⟨(1, 1, sigma 1 (-1) 1, 1), (mem_ker_theta _ _ _).2 ⟨rfl, ⟨one_mem _, map_one _⟩,
    ⟨Subgroup.mem_centralizer_singleton_iff.2 rfl, ?_⟩, rfl⟩,
    (bor (-1) 0, 1, bor (-1) 0, -1),
    mem_M.2 ⟨⟨one_mem _, neg_one_mem 1 (-1) 1 hs⟩, rfl, by
      rw [det_bor, map_one, one_pow, neg_one_sq]⟩, fun h => ?_⟩
  · exact Units.ext ((det_rho _ _ _).trans (by simp))
  · have := congrArg (fun z : P ℤ => z.2.2.1.val 0 1) h
    change (!![0, ((-1 : ℤˣ) : ℤ); ((- -1 : ℤˣ) : ℤ), ((1 : ℤˣ) : ℤ) - 1] *
      !![((-1 : ℤˣ) : ℤ), 0; 0, 1]) 0 1 = (!![((-1 : ℤˣ) : ℤ), 0; 0, 1] *
      !![0, ((-1 : ℤˣ) : ℤ); ((- -1 : ℤˣ) : ℤ), ((1 : ℤˣ) : ℤ) - 1]) 0 1 at this
    simp [Matrix.mul_apply] at this

/-- `ρ = (0 1; −1 1)`, in the modular case. -/
abbrev rZ : G ℤ := rho 1 (-1) 1

/-- `σ = (0 −1; 1 0)`, in the modular case. -/
abbrev sZ : G ℤ := sigma 1 (-1) 1

lemma rZ_pow (k : Fin 6) : (rZ ^ (k : ℕ)).val = (!![0, 1; -1, 1] : Matrix _ _ ℤ) ^ (k : ℕ) := by
  rw [Units.val_pow_eq_pow_val]
  simp [rho]

lemma sZ_pow (k : Fin 4) : (sZ ^ (k : ℕ)).val = (!![0, -1; 1, 0] : Matrix _ _ ℤ) ^ (k : ℕ) := by
  rw [Units.val_pow_eq_pow_val]
  simp [sigma, rho]

/-- (40) of page 406: `T_ρ(ℤ)` is the cyclic group of order 6 generated by `ρ`. -/
@[montpellier "140-3, 406"]
theorem mem_T_rZ (a : G ℤ) : a ∈ T rZ ↔ ∃! k : Fin 6, a = rZ ^ (k : ℕ) := by
  constructor
  · intro ha
    have e1 := congrArg Units.val (Subgroup.mem_centralizer_singleton_iff.1 ha)
    change a.val * !![0, 1; -1, 1] = !![0, 1; -1, 1] * a.val at e1
    have a0 := congrFun (congrFun e1 0) 0
    have a1 := congrFun (congrFun e1 0) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero,
      cons_val_one, cons_val_fin_one, mul_zero, zero_mul, zero_add, mul_one, one_mul,
      mul_neg] at a0 a1
    have hd : a.val.det = 1 ∨ a.val.det = -1 := Int.isUnit_iff.1 a.det.isUnit
    rw [det_fin_two, ← a0, ← a1] at hd
    have hv : a.val = !![a.val 0 0, a.val 0 1; -a.val 0 1, a.val 0 0 + a.val 0 1] := by
      ext i j
      fin_cases i <;> fin_cases j
      exacts [rfl, rfl, a0.symm, a1.symm]
    generalize a.val 0 0 = p at hd hv
    generalize a.val 0 1 = q at hd hv
    have hd : p ^ 2 + p * q + q ^ 2 = 1 := by
      rcases hd with h | h
      · linear_combination h
      · nlinarith [sq_nonneg (p + q), sq_nonneg p, sq_nonneg q]
    have hp : -1 ≤ p ∧ p ≤ 1 := by
      constructor <;> nlinarith [sq_nonneg (p + 2 * q)]
    have hq : -1 ≤ q ∧ q ≤ 1 := by
      constructor <;> nlinarith [sq_nonneg (q + 2 * p)]
    obtain ⟨k, hk⟩ : ∃ k : Fin 6, a = rZ ^ (k : ℕ) := by
      suffices h : ∃ k : Fin 6, !![p, q; -q, p + q] = (!![0, 1; -1, 1] : Matrix _ _ ℤ) ^ (k : ℕ) by
        obtain ⟨k, hk⟩ := h
        exact ⟨k, Units.ext (hv.trans (hk.trans (rZ_pow k).symm))⟩
      clear hv
      obtain ⟨p1, p2⟩ := hp
      obtain ⟨q1, q2⟩ := hq
      interval_cases p <;> interval_cases q <;> first | omega | decide +kernel
    refine ⟨k, hk, fun l hl => ?_⟩
    have h := (rZ_pow l).symm.trans ((congrArg Units.val (hl.symm.trans hk)).trans (rZ_pow k))
    clear hk hl
    revert k l
    decide +kernel
  · rintro ⟨k, rfl, -⟩
    exact pow_mem (Subgroup.mem_centralizer_singleton_iff.2 rfl) _

/-- (40) of page 406 and (130) of page 445: `SN'_σ(ℤ)` is `T_σ(ℤ)`, the cyclic group of order 4
generated by `σ`. -/
@[montpellier "140-3, 406", montpellier "140-3, 445"]
theorem mem_SN_sZ (b : G ℤ) (e : ℤˣ) :
    ((b, e) ∈ N sZ ∧ b.det = 1) ↔ e = 1 ∧ ∃! k : Fin 4, b = sZ ^ (k : ℕ) := by
  constructor
  · rintro ⟨⟨-, hb⟩, hd⟩
    have e1 : (b * sZ).val = (scal e * sZ * b).val := congrArg _ (mul_inv_eq_iff_eq_mul.1 hb)
    rw [mul_assoc, scal_val] at e1
    change b.val * !![0, -1; 1, 0] = (e : ℤ) • (!![0, -1; 1, 0] * b.val) at e1
    have a0 := congrFun (congrFun e1 0) 0
    have a1 := congrFun (congrFun e1 0) 1
    simp only [Matrix.mul_apply, Matrix.smul_apply, Fin.sum_univ_two, of_apply, cons_val',
      cons_val_zero, cons_val_one, cons_val_fin_one, mul_zero, zero_mul, zero_add, add_zero,
      mul_one, smul_eq_mul, mul_neg, neg_mul, one_mul] at a0 a1
    have hd : b.val.det = 1 := congrArg Units.val hd
    rw [det_fin_two] at hd
    obtain rfl | rfl := Int.units_eq_one_or e
    · rw [Units.val_one, one_mul] at a0 a1
      have hv : b.val = !![b.val 0 0, b.val 0 1; -b.val 0 1, b.val 0 0] := by
        ext i j
        fin_cases i <;> fin_cases j
        exacts [rfl, rfl, by change b.val 1 0 = -b.val 0 1; linear_combination a0,
          by change b.val 1 1 = b.val 0 0; linear_combination a1]
      have h10 : b.val 1 0 = -b.val 0 1 := by linear_combination a0
      have h11 : b.val 1 1 = b.val 0 0 := by linear_combination a1
      rw [h10, h11] at hd
      generalize b.val 0 0 = p at hd hv
      generalize b.val 0 1 = q at hd hv
      have hp : -1 ≤ p ∧ p ≤ 1 := by constructor <;> nlinarith [sq_nonneg q]
      have hq : -1 ≤ q ∧ q ≤ 1 := by constructor <;> nlinarith [sq_nonneg p]
      refine ⟨rfl, ?_⟩
      obtain ⟨k, hk⟩ : ∃ k : Fin 4, b = sZ ^ (k : ℕ) := by
        suffices h : ∃ k : Fin 4, !![p, q; -q, p] = (!![0, -1; 1, 0] : Matrix _ _ ℤ) ^ (k : ℕ) by
          obtain ⟨k, hk⟩ := h
          exact ⟨k, Units.ext (hv.trans (hk.trans (sZ_pow k).symm))⟩
        clear hv
        obtain ⟨p1, p2⟩ := hp
        obtain ⟨q1, q2⟩ := hq
        interval_cases p <;> interval_cases q <;> first | omega | decide +kernel
      refine ⟨k, hk, fun l hl => ?_⟩
      have h := (sZ_pow l).symm.trans ((congrArg Units.val (hl.symm.trans hk)).trans (sZ_pow k))
      clear hk hl
      revert k l
      decide +kernel
    · rw [Units.val_neg, Units.val_one] at a0 a1
      have h10 : b.val 1 0 = b.val 0 1 := by linear_combination -a0
      have h11 : b.val 1 1 = -b.val 0 0 := by linear_combination -a1
      rw [h10, h11] at hd
      nlinarith [sq_nonneg (b.val 0 0), sq_nonneg (b.val 0 1)]
  · rintro ⟨rfl, k, rfl, -⟩
    refine ⟨mem_N_one.2 (pow_mem (Subgroup.mem_centralizer_singleton_iff.2 rfl) _), ?_⟩
    rw [map_pow, show sZ.det = 1 from Units.ext ((det_rho _ _ _).trans (by simp)), one_pow]

lemma det_rZ : rZ.det = 1 := Units.ext ((det_rho _ _ _).trans (by simp))

lemma det_sZ : sZ.det = 1 := Units.ext ((det_rho _ _ _).trans (by simp))

/-- (130) of page 445 and (132) to (134) of pages 445 and 446: in the modular case, `ℛ_{ρ,σ}(ℤ)` is
`ℤ/6 × ℤ/4 × {±1}`, of order 48, `(k, l, λ)` giving `(λ, λρᵏ, λσˡ)`. -/
@[montpellier "140-3, 445"]
theorem mem_Rr_int (x : P ℤ) : x ∈ Rr rZ sZ ↔ ∃! y : Fin 6 × Fin 4 × ℤˣ,
    x = iR y.2.2 * (1, rZ ^ (y.1 : ℕ), sZ ^ (y.2.1 : ℕ), 1) := by
  constructor
  · intro hx
    obtain ⟨⟨c, z⟩, ⟨hz, rfl⟩, -⟩ := (mem_Rr_iff _ _ _).1 hx
    obtain ⟨h1, ⟨ha, -⟩, hb, hd⟩ := (mem_SRr _ _ _).1 hz
    obtain ⟨k, hk, hk'⟩ := (mem_T_rZ _).1 ha
    obtain ⟨he, l, hl, hl'⟩ := (mem_SN_sZ _ _).1 ⟨hb, hd⟩
    refine ⟨(k, l, c), ?_, ?_⟩
    · exact congrArg (iR c * ·) (Prod.ext h1 (Prod.ext hk (Prod.ext hl he)))
    · rintro ⟨k', l', c'⟩ h
      have h1' : scal c * z.1 = scal c' * 1 := congrArg Prod.fst h
      have h1 : z.1 = 1 := h1
      rw [h1] at h1'
      obtain rfl := scal_injective (mul_right_cancel h1')
      have h := mul_left_cancel h
      rw [hk' k' (congrArg (fun t : P ℤ => t.2.1) h),
        hl' l' (congrArg (fun t : P ℤ => t.2.2.1) h)]
  · rintro ⟨⟨k, l, c⟩, rfl, -⟩
    have h1 : iR c ∈ Rr rZ sZ := ⟨(iR_mem rZ sZ c).1.1, (iR_mem rZ sZ c).2⟩
    exact mul_mem h1 (SRr_le _ _ ((mem_SRr _ _ _).2 ⟨rfl,
      ⟨pow_mem (Subgroup.mem_centralizer_singleton_iff.2 rfl) _, by
        change (rZ ^ (k : ℕ)).det ^ 2 = 1
        rw [map_pow, det_rZ, one_pow, one_pow]⟩,
      mem_N_one.2 (pow_mem (Subgroup.mem_centralizer_singleton_iff.2 rfl) _), by
        change (sZ ^ (l : ℕ)).det = 1
        rw [map_pow, det_sZ, one_pow]⟩))

/-- Page 446: in the modular case `ℛ°_{ρ,σ}` and `ℛ_{ρ,σ}`, which is larger, have the same integral
points. -/
@[montpellier "140-3, 446"]
theorem Rr₁_int : Rr₁ rZ sZ = Rr rZ sZ := by
  refine le_antisymm (fun x hx => ⟨hx.1.1, hx.2⟩) fun x hx => ?_
  obtain ⟨⟨k, l, c⟩, rfl, -⟩ := (mem_Rr_int x).1 hx
  refine mul_mem (iR_mem _ _ c) ((mem_Rr₁ _ _ _).2 ⟨1, (map_one _).symm,
    pow_mem (Subgroup.mem_centralizer_singleton_iff.2 rfl) _,
    pow_mem (Subgroup.mem_centralizer_singleton_iff.2 rfl) _, rfl, ?_, ?_⟩)
  · change (rZ ^ (k : ℕ)).det = 1 ^ 2
    rw [map_pow, det_rZ, one_pow, one_pow]
  · change (sZ ^ (l : ℕ)).det = 1 ^ 2
    rw [map_pow, det_sZ, one_pow, one_pow]

/-- (131) of page 445 and (134) of page 446: in the modular case, the centre of the group
`ℳ_{ρ,σ}(ℤ)` is `ℤ/6 × {±1} × {±1}`, of order 24, `(k, ε, λ)` giving `(λ, λρᵏ, λε)`. With
`mem_Rr_int`, it is of index 2 in the centre `ℛ°_{ρ,σ}(ℤ)` of `ℳ°_{ρ,σ}(ℤ)`. -/
@[montpellier "140-3, 445", montpellier "140-3, 446"]
theorem center_M_int (x : P ℤ) :
    (x ∈ M rZ sZ ∧ ∀ y ∈ M rZ sZ, x * y = y * x) ↔ ∃! y : Fin 6 × ℤˣ × ℤˣ,
      x = (scal y.2.2, scal y.2.2 * rZ ^ (y.1 : ℕ), scal (y.2.2 * y.2.1), 1) := by
  have hs : (sigma 1 (-1) (1 : ℤ)).val.trace = 0 := by rw [sigma, trace_rho]; simp
  rw [center_M 1 (-1) 1 hs fun t ht => by omega]
  constructor
  · rintro ⟨⟨a, m, c⟩, ⟨⟨ha, -⟩, -, rfl⟩, -⟩
    obtain ⟨k, hk, hk'⟩ := (mem_T_rZ _).1 ha
    have hk : a = rZ ^ (k : ℕ) := hk
    refine ⟨(k, m, c), by rw [hk], ?_⟩
    rintro ⟨k', m', c'⟩ h
    obtain ⟨h1, h⟩ := Prod.mk.inj h
    obtain ⟨h2, h⟩ := Prod.mk.inj h
    obtain ⟨h3, -⟩ := Prod.mk.inj h
    obtain rfl := scal_injective h1
    exact Prod.ext (hk' k' (mul_left_cancel h2))
      (Prod.ext (mul_left_cancel (scal_injective h3)).symm rfl)
  · rintro ⟨⟨k, m, c⟩, rfl, -⟩
    refine ⟨(rZ ^ (k : ℕ), m, c), ⟨⟨pow_mem (Subgroup.mem_centralizer_singleton_iff.2 rfl) _, ?_⟩,
      Int.units_sq m, rfl⟩, ?_⟩
    · change (rZ ^ (k : ℕ)).det ^ 2 = 1
      rw [map_pow, det_rZ, one_pow, one_pow]
    · rintro ⟨a', m', c'⟩ ⟨-, -, h⟩
      obtain ⟨h1, h⟩ := Prod.mk.inj h
      obtain ⟨h2, h⟩ := Prod.mk.inj h
      obtain ⟨h3, -⟩ := Prod.mk.inj h
      obtain rfl := scal_injective h1
      exact Prod.ext (mul_left_cancel h2).symm
        (Prod.ext (mul_left_cancel (scal_injective h3)).symm rfl)

end Grothendieck.Folder140_3.MGroup
