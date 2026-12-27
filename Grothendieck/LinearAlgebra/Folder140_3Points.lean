/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import Grothendieck.LinearAlgebra.Folder140_3MGroup
import Grothendieck.Attr

/-!
# Folder 140-3, pages 475 and 476: the subgroups `ℳ_{ρ,σ}(σ)` and `ℳ_{ρ,σ}(ρ)`

`ℳ_{ρ,σ}` is the group of the `(U, a, b)` in `G × T_ρ × N'_σ` with `det U = det b = ± det a`, see
`Folder140_3MGroup`; here it is the group of points with values in a commutative ring `R`, for every
`R`. The pages take the subgroup `U = b`, which is a section of `ℳ_{ρ,σ} → 𝒯_{ρ,σ}`, and the
subgroup `U = a`, which is a section over the part `𝒯'_{ρ,σ}` given by `det a = det b`.

## Results

* `Ms_isSemidirect` (44) and `Mr_isSemidirect` (45), (47): the two sections, as semidirect products
  with the kernel `SG`;
* `rho_smul`, `rho_smul_infty`, `rho_smul_three` (52): in the modular case, `ρ` acts on the
  projective line by `q ↦ 1/(1 − q)`, of order 3; `rho_orbit` and `rho_fixed` (ours) give its orbits
  on the points of (49) and (50);
* `conj_rho_three`: the conjugation by `ρ`, which (51) uses to define the subgroups `ℳ_{ρ,σ}(q)`,
  is of order 3 as well, so that (51) is not contradictory; `conj_rho_Mr` (ours): it fixes
  `ℳ_{ρ,σ}(ρ)`, as `ρ` fixes the point `−j̄` attached to it.

(50) and (51) are definitions, and page 477 only names a choice. Pages 478 to 493 were consulted in
the transcription only, and nothing is tagged there: 478 to 485 are a retrospective of pages 367 to
474 and of homomorphisms from the group `ℳ^∼_{0,3}`, which is not constructed; 486 to 493 are a
programme.

Kokuno's edition 18 was used to find the statements, which were read on the Montpellier facsimile.
-/

@[expose] public section

namespace Grothendieck.Folder140_3.MGroup

open Matrix LoopParam LoopGroup

section Sections

variable {R : Type*} [CommRing R]

/-- (44): `ℳ_{ρ,σ}(σ)`, the subgroup of `ℳ_{ρ,σ}` defined by `U = b`. -/
@[montpellier "140-3, 475"]
def Ms (r s : G R) : Subgroup (P R) :=
  M r s ⊓ (MonoidHom.fst (G R) (G R × G R × Rˣ)).eqLocus
    ((MonoidHom.fst _ _).comp ((MonoidHom.snd _ _).comp (MonoidHom.snd _ _)))

/-- (45): `ℳ_{ρ,σ}(ρ)`, the subgroup of `ℳ_{ρ,σ}` defined by `U = a`. -/
@[montpellier "140-3, 475"]
def Mr (r s : G R) : Subgroup (P R) :=
  M r s ⊓ (MonoidHom.fst (G R) (G R × G R × Rˣ)).eqLocus
    ((MonoidHom.fst _ _).comp (MonoidHom.snd _ _))

lemma mem_Ms {r s : G R} {x : P R} : x ∈ Ms r s ↔ x ∈ M r s ∧ x.1 = x.2.2.1 := Iff.rfl

lemma mem_Mr {r s : G R} {x : P R} : x ∈ Mr r s ↔ x ∈ M r s ∧ x.1 = x.2.1 := Iff.rfl

/-- A tool: a subgroup `H` of `K` that has one and only one element over each element of the image
of `K` in `T_ρ × N'_σ` is a complement of `SG`. -/
lemma isSemidirect_of {K H : Subgroup (P R)} (h1 : SGi ≤ K) (h2 : H ≤ K)
    (h3 : ∀ x ∈ H, x.2 = 1 → x.1 = 1) (h4 : ∀ x ∈ K, ∃ g, (g, x.2) ∈ H ∧ g.det = x.1.det) :
    IsSemidirect K H SGi where
  normal := (isSemidirect_SG h1).normal
  inf_eq := eq_bot_iff.2 fun x hx => Prod.ext (h3 x hx.1 hx.2.2) hx.2.2
  sup_eq := by
    refine le_antisymm (sup_le h2 h1) fun x hx => ?_
    obtain ⟨g, hg, hd⟩ := h4 x hx
    have e : x = (g, x.2) * (g⁻¹ * x.1, 1) :=
      Prod.ext (mul_inv_cancel_left _ _).symm (mul_one _).symm
    have hL : ((g⁻¹ * x.1, 1) : P R) ∈ SGi := by
      refine mem_SGi.2 ⟨?_, rfl⟩
      change (g⁻¹ * x.1).det = 1
      rw [map_mul, map_inv, hd, inv_mul_cancel]
    rw [e]
    exact mul_mem (Subgroup.mem_sup_left hg) (Subgroup.mem_sup_right hL)

/-- (44) of page 475: `ℳ_{ρ,σ}(σ)` is a section of `ℳ_{ρ,σ}` over `𝒯_{ρ,σ}`: the group `ℳ_{ρ,σ}` is
the semidirect product of `ℳ_{ρ,σ}(σ)` by the kernel `SG`. -/
@[montpellier "140-3, 475"]
theorem Ms_isSemidirect (r s : G R) : IsSemidirect (M r s) (Ms r s) SGi := by
  refine isSemidirect_of (SGi_le r s) inf_le_left (fun x hx h => ?_) fun x hx => ?_
  · rw [(mem_Ms.1 hx).2, h]
    rfl
  · obtain ⟨h1, h2, h3⟩ := mem_M.1 hx
    exact ⟨x.2.2.1, mem_Ms.2 ⟨mem_M.2 ⟨h1, rfl, h3⟩, rfl⟩, h2.symm⟩

/-- (45) to (47) of page 475: `ℳ_{ρ,σ}(ρ)` is a section over the subgroup `𝒯'_{ρ,σ}` of `𝒯_{ρ,σ}`
defined by `det a = det b`, the kernel of `ε₃`: the inverse image of `𝒯'_{ρ,σ}` in `ℳ_{ρ,σ}` is the
semidirect product of `ℳ_{ρ,σ}(ρ)` by `SG`. -/
@[montpellier "140-3, 475"]
theorem Mr_isSemidirect (r s : G R) :
    IsSemidirect (M r s ⊓ (dB / dA : P R →* Rˣ).ker) (Mr r s) SGi := by
  refine isSemidirect_of (fun x hx => ⟨SGi_le r s hx, ?_⟩) (fun x hx => ⟨hx.1, ?_⟩)
    (fun x hx h => ?_) fun x hx => ?_
  · change x.2.2.1.det / x.2.1.det = 1
    rw [(mem_SGi.1 hx).2]
    exact div_self' _
  · obtain ⟨h, h'⟩ := mem_Mr.1 hx
    change x.2.2.1.det / x.2.1.det = 1
    rw [← (mem_M.1 h).2.1, h', div_self']
  · rw [(mem_Mr.1 hx).2, h]
    rfl
  · obtain ⟨h1, h2, h3⟩ := mem_M.1 hx.1
    have h4 : x.2.2.1.det = x.2.1.det := div_eq_one.1 hx.2
    exact ⟨x.2.1, mem_Mr.2 ⟨mem_M.2 ⟨h1, h4.symm, h3⟩, rfl⟩, (h2.trans h4).symm⟩

/-- `ρ`, as an element of the subgroup `SG` of `ℳ_{ρ,σ}`, normalises `ℳ_{ρ,σ}(ρ)`, and even
centralises it. On the page, `ρ̇` fixes the point `−j̄` that corresponds to this subgroup. This
remark is ours. -/
theorem conj_rho_Mr {r s : G R} {x : P R} (hx : x ∈ Mr r s) : (r, 1) * x * (r, 1)⁻¹ = x := by
  obtain ⟨h, h'⟩ := mem_Mr.1 hx
  have h1 := Subgroup.mem_centralizer_singleton_iff.1 (mem_M.1 h).1.1
  refine mul_inv_eq_iff_eq_mul.2 (Prod.ext ?_ ((one_mul _).trans (mul_one _).symm))
  change r * x.1 = x.1 * r
  rw [h', h1]

/-- In the modular case, the conjugation by `ρ` in `ℳ_{ρ,σ}` is of order 3, as `ρ³ = −1` is central;
so (51) of page 476, which defines the subgroups `ℳ_{ρ,σ}(q)` by this conjugation along the orbits
of `ρ̇`, of three elements, is coherent. The page says only that `ρ̇` is of order 3. -/
theorem conj_rho_three (x : P R) :
    (rho 1 (-1) 1, 1) ^ 3 * x * ((rho 1 (-1) 1, 1) ^ 3)⁻¹ = x := by
  refine mul_inv_eq_iff_eq_mul.2 (Prod.ext ?_ ?_)
  · have h : (rho 1 (-1) (1 : R)) ^ 3 = -1 := Units.ext (by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [rho, pow_succ, Matrix.mul_apply])
    change (rho 1 (-1) (1 : R)) ^ 3 * x.1 = x.1 * (rho 1 (-1) (1 : R)) ^ 3
    rw [h, neg_one_mul, mul_neg_one]
  · change (1 : G R × G R × Rˣ) ^ 3 * x.2 = x.2 * (1 : G R × G R × Rˣ) ^ 3
    rw [one_pow, one_mul, mul_one]

end Sections

/-! ## The homography `ρ̇` of page 476 -/

section Homography

variable {K : Type*} [Field K] [DecidableEq K]

/-- (52) of page 476: in the modular case, `ρ = (0 1; −1 1)` acts on the projective line by
`q ↦ 1/(1 − q)`. -/
@[montpellier "140-3, 476"]
theorem rho_smul (q : K) : rho 1 (-1) (1 : K) • (q : OnePoint K) =
    if q = 1 then OnePoint.infty else (((1 - q)⁻¹ : K) : OnePoint K) := by
  rw [OnePoint.smul_some_eq_ite]
  have h : (1 - q = 0) = (q = 1) := propext (sub_eq_zero.trans eq_comm)
  simp [rho, neg_add_eq_sub, h]

/-- (52): the value at infinity. -/
@[montpellier "140-3, 476"]
theorem rho_smul_infty :
    rho 1 (-1) (1 : K) • (OnePoint.infty : OnePoint K) = ((0 : K) : OnePoint K) := by
  rw [OnePoint.smul_infty_eq_ite]
  simp [rho]

/-- Page 476: the third iterate of `ρ̇` is the identity. -/
@[montpellier "140-3, 476"]
theorem rho_smul_three (q : OnePoint K) :
    rho 1 (-1) (1 : K) • rho 1 (-1) (1 : K) • rho 1 (-1) (1 : K) • q = q := by
  have h0 : rho 1 (-1) (1 : K) • ((0 : K) : OnePoint K) = ((1 : K) : OnePoint K) := by
    rw [rho_smul, ite_eq_right zero_ne_one, sub_zero, inv_one]
  have h1 : rho 1 (-1) (1 : K) • ((1 : K) : OnePoint K) = OnePoint.infty := by
    rw [rho_smul, ite_eq_left rfl]
  induction q using OnePoint.rec with
  | infty => rw [rho_smul_infty, h0, h1]
  | coe q =>
    by_cases hq : q = 1
    · rw [hq, h1, rho_smul_infty, h0]
    by_cases hq0 : q = 0
    · rw [hq0, h0, h1, rho_smul_infty]
    have h2 : 1 - q ≠ 0 := sub_ne_zero.2 (Ne.symm hq)
    have h3 : (1 - q)⁻¹ ≠ 1 := fun h => hq0 (by
      rw [inv_eq_one] at h
      linear_combination -h)
    have h4 : 1 - (1 - q)⁻¹ = -q / (1 - q) := by
      field_simp
      ring
    have h5 : (1 - (1 - q)⁻¹)⁻¹ ≠ 1 := fun h => by
      rw [inv_eq_one, sub_eq_self] at h
      exact inv_ne_zero h2 h
    rw [rho_smul, ite_eq_right hq, rho_smul, ite_eq_right h3, rho_smul, ite_eq_right h5, h4]
    congr 1
    field_simp
    ring

/-- The orbits of `ρ̇` on the two sets of three points in (50) of page 476, `{0, 1, ∞}` and
`{1/2, 2, −1}`, the second one when `2` is not zero. The page gives the two sets, not the orbits. -/
theorem rho_orbit (h : (2 : K) ≠ 0) :
    rho 1 (-1) (1 : K) • ((0 : K) : OnePoint K) = ((1 : K) : OnePoint K) ∧
    rho 1 (-1) (1 : K) • ((1 : K) : OnePoint K) = OnePoint.infty ∧
    rho 1 (-1) (1 : K) • ((2⁻¹ : K) : OnePoint K) = ((2 : K) : OnePoint K) ∧
    rho 1 (-1) (1 : K) • ((2 : K) : OnePoint K) = ((-1 : K) : OnePoint K) ∧
    rho 1 (-1) (1 : K) • ((-1 : K) : OnePoint K) = ((2⁻¹ : K) : OnePoint K) := by
  have h1 : (2⁻¹ : K) ≠ 1 := fun e => one_ne_zero (α := K) (by
    rw [inv_eq_one] at e
    linear_combination e)
  have h2 : (2 : K) ≠ 1 := fun e => one_ne_zero (α := K) (by linear_combination e)
  have h3 : (-1 : K) ≠ 1 := fun e => h (by linear_combination -e)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [rho_smul, ite_eq_right zero_ne_one, sub_zero, inv_one]
  · rw [rho_smul, ite_eq_left rfl]
  · rw [rho_smul, ite_eq_right h1]
    congr 1
    field_simp
    ring
  · rw [rho_smul, ite_eq_right h2]
    congr 1
    rw [show (1 : K) - 2 = -1 by ring, inv_neg_one]
  · rw [rho_smul, ite_eq_right h3]
    congr 1
    rw [show (1 : K) - -1 = 2 by ring]

/-- The points fixed by `ρ̇` are the roots of `q² − q + 1`, that is, `−j` and `−j̄`; the page
attaches `ℳ_{ρ,σ}(ρ)` to the point `−j̄` in (49). This remark is ours. -/
theorem rho_fixed (q : K) :
    rho 1 (-1) (1 : K) • (q : OnePoint K) = q ↔ q ^ 2 - q + 1 = 0 := by
  rw [rho_smul]
  split_ifs with hq
  · refine ⟨fun h => (OnePoint.infty_ne_coe q h).elim, fun h => ?_⟩
    rw [hq] at h
    exact (one_ne_zero (α := K) (by linear_combination h)).elim
  · have h2 : 1 - q ≠ 0 := sub_ne_zero.2 (Ne.symm hq)
    rw [OnePoint.coe_eq_coe, inv_eq_one_div, div_eq_iff h2]
    constructor <;> intro h <;> linear_combination h

end Homography

end Grothendieck.Folder140_3.MGroup
