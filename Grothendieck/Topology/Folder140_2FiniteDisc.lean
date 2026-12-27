/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.Topology.Folder140_2AntiInvolutionsDisc
public import Grothendieck.Topology.Folder140_2FiniteLinear
import Grothendieck.Attr

/-!
# The finite groups of conformal operations on the disc (folder 140-2, pages 140–143)

The « Lemme fondamental » of page 140 is about a finite group of homeomorphisms of a space `D`
homeomorphic to the plane. The page first treats, on pages 142 and 143, the case of a group which
leaves a conformal structure invariant, where `D` is the unit disc or `ℂ` and the operations are
holomorphic or antiholomorphic. This file proves the lemma for the disc, `lemme_fondamental_disc`.
The case of `ℂ` is in `Folder140_2FinitePlane`.

The reduction of the general case to this one (pages 144 to 147) is not proved here. It needs an
invariant conformal structure, and the page leaves open one step of it, the lemma of pages 145 and
146 on the homeomorphisms of finite order of `ℂ` which commute with `z ↦ z + 1`.

The proof. The page invokes the maximal compact subgroups. We find the fixed point directly. For
`z`, `w` in the disc let `K(z, w) = |1 - z̄w|²/((1 - |z|²)(1 - |w|²))`; it is invariant under the
holomorphic and the antiholomorphic automorphisms. The sum of the `K(g0, w)` for `g` in `Γ` is a
function of `w`, invariant under `Γ`, which takes its least value at exactly one point. This point
is fixed by `Γ`; an automorphism brings it to `0`, and the operations become `z ↦ ζz` or `z ↦ ζz̄`.

## References

* A. Grothendieck, folder 140-2 (*La Longue Marche à travers la théorie de Galois*),
  pp. 140–147, facsimile
-/

@[expose] public noncomputable section

namespace Grothendieck.Folder140_2FiniteDisc

open Complex Metric Set TauCeti Function Folder140_2AntiInvolutions
open scoped ComplexConjugate UnitDisc

/-! ### Holomorphic and antiholomorphic maps of the disc -/

/-- `f : 𝔻 → 𝔻` is holomorphic: it is the restriction to the disc of a function which is
holomorphic there. -/
def IsHolD (f : 𝔻 → 𝔻) : Prop :=
  ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (ball 0 1) ∧ ∀ z : 𝔻, (f z : ℂ) = F z

theorem isAntiholD_iff {f : 𝔻 → 𝔻} : IsAntiholD f ↔ IsHolD fun z => star (f z) := Iff.rfl

theorem IsHolD.id : IsHolD id := ⟨_, differentiableOn_id, fun _ => rfl⟩

theorem IsHolD.comp {f g : 𝔻 → 𝔻} (hf : IsHolD f) (hg : IsHolD g) : IsHolD (f ∘ g) := by
  obtain ⟨F, hF, hFf⟩ := hf
  obtain ⟨G, hG, hGg⟩ := hg
  refine ⟨F ∘ G, hF.comp hG fun z hz => ?_, fun z => ?_⟩
  · have h1 := hGg (.mk z (mem_ball_zero_iff.1 hz))
    rw [UnitDisc.coe_mk] at h1
    rw [← h1]
    exact mem_ball_zero_iff.2 (UnitDisc.norm_lt_one _)
  · rw [comp_apply, comp_apply, hFf, hGg]

theorem IsHolD.star_star {f : 𝔻 → 𝔻} (hf : IsHolD f) : IsHolD fun z => star (f (star z)) := by
  obtain ⟨F, hF, hFf⟩ := hf
  refine ⟨fun z => conj (F (conj z)), fun z hz => ?_, fun z => ?_⟩
  · have hz' : conj z ∈ ball (0 : ℂ) 1 := by simpa using hz
    have h1 := (hF.differentiableAt (isOpen_ball.mem_nhds hz')).conj_conj
    rw [conj_conj] at h1
    exact h1.differentiableWithinAt
  · rw [UnitDisc.coe_star, hFf, UnitDisc.coe_star]

theorem anti_comp_anti {f g : 𝔻 → 𝔻} (hf : IsAntiholD f) (hg : IsAntiholD g) : IsHolD (f ∘ g) := by
  have h1 := (isAntiholD_iff.1 hf).star_star.comp (isAntiholD_iff.1 hg)
  simpa only [comp_def, _root_.star_star] using h1

theorem anti_comp_hol {f g : 𝔻 → 𝔻} (hf : IsAntiholD f) (hg : IsHolD g) : IsAntiholD (f ∘ g) :=
  (isAntiholD_iff.1 hf).comp hg

/-- The holomorphic and the antiholomorphic maps of the disc compose as expected. -/
theorem parityD : Parity IsHolD IsAntiholD where
  id := .id
  hol_hol _ _ := .comp
  anti_anti _ _ := anti_comp_anti
  anti_hol _ _ := anti_comp_hol

/-- A holomorphic permutation of the disc with a holomorphic inverse is in the group of
automorphisms. -/
theorem mem_of_isHolD {e : Equiv.Perm 𝔻} (h : IsHolD e) (h' : IsHolD e.symm) :
    e ∈ unitDiscAut := by
  obtain ⟨F, hF, hFe⟩ := h
  obtain ⟨G, hG, hGe⟩ := h'
  obtain ⟨u, a, -, hu⟩ := exists_forall_unitDisc_eq_unitDiscStandardAutomorphismEquiv hF hG
    (mapsTo_ball_of_forall_unitDisc_coe_eq (e := e) hFe)
    (mapsTo_ball_of_forall_unitDisc_coe_eq (e := e.symm) hGe)
    (fun z hz => by
      have h1 := hGe (e (.mk z (mem_ball_zero_iff.1 hz)))
      rw [Equiv.symm_apply_apply, hFe] at h1
      exact h1.symm)
    (fun z hz => by
      have h1 := hFe (e.symm (.mk z (mem_ball_zero_iff.1 hz)))
      rw [Equiv.apply_symm_apply, hGe] at h1
      exact h1.symm)
  exact mem_unitDiscAut_iff.2 ⟨u, a, Equiv.ext fun z =>
    UnitDisc.coe_injective ((hFe z).trans (hu z))⟩

/-! ### The invariant kernel -/

/-- `K(z, w) = |1 - z̄w|²/((1 - |z|²)(1 - |w|²))`, the square of the hyperbolic cosine of half the
distance of `z` and `w`. -/
def kern (z w : ℂ) : ℝ := normSq (1 - conj z * w) / ((1 - normSq z) * (1 - normSq w))

theorem kern_conj (z w : ℂ) : kern (conj z) (conj w) = kern z w := by
  rw [kern, kern, normSq_conj, normSq_conj, ← normSq_conj]
  simp

theorem one_sub_ne {a z : 𝔻} : 1 - conj (a : ℂ) * z ≠ 0 := fun h => by
  have h1 : ‖conj (a : ℂ) * z‖ = 1 := by rw [← sub_eq_zero.1 h, norm_one]
  rw [norm_mul, RCLike.norm_conj] at h1
  nlinarith [a.norm_lt_one, z.norm_lt_one, norm_nonneg (a : ℂ), norm_nonneg (z : ℂ)]

theorem kern_std (u : Circle) (a z w : 𝔻) :
    kern (unitDiscStandardAutomorphismEquiv u a z) (unitDiscStandardAutomorphismEquiv u a w) =
      kern z w := by
  have hu : conj (u : ℂ) * u = 1 := by rw [← normSq_eq_conj_mul_self, Circle.normSq_coe, ofReal_one]
  have hk : ∀ z w : 𝔻, 1 - conj (unitDiscStandardAutomorphismEquiv u a z : ℂ) *
      unitDiscStandardAutomorphismEquiv u a w =
      (1 - conj (a : ℂ) * a) * (1 - conj (z : ℂ) * w) /
        (conj (1 - conj (a : ℂ) * z) * (1 - conj (a : ℂ) * w)) := fun z w => by
    have h1 : 1 - conj (a : ℂ) * w ≠ 0 := one_sub_ne
    have h2 : conj (1 - conj (a : ℂ) * z) ≠ 0 := (map_ne_zero _).2 one_sub_ne
    rw [map_sub, map_mul, map_one, conj_conj] at h2 ⊢
    rw [coe_unitDiscStandardAutomorphismEquiv_apply, coe_unitDiscStandardAutomorphismEquiv_apply,
      eq_div_iff (mul_ne_zero h2 h1)]
    simp only [map_sub, map_mul, map_div₀, map_one, conj_conj]
    have h3 : 1 - conj (z : ℂ) * a ≠ 0 := by rwa [mul_comm]
    field_simp
    linear_combination (-(conj (z : ℂ) - conj (a : ℂ)) * (w - a)) * hu
  have hr : ∀ x : 𝔻, 1 - normSq (x : ℂ) ≠ 0 := fun x => by linarith [x.normSq_lt_one]
  have hs : ∀ z : 𝔻, 1 - normSq (unitDiscStandardAutomorphismEquiv u a z : ℂ) =
      (1 - normSq (a : ℂ)) * (1 - normSq (z : ℂ)) / normSq (1 - conj (a : ℂ) * z) := fun z => by
    have h1 := hk z z
    rw [← normSq_eq_conj_mul_self, ← normSq_eq_conj_mul_self, ← normSq_eq_conj_mul_self,
      ← normSq_eq_conj_mul_self] at h1
    exact_mod_cast h1
  have hq : ∀ z : 𝔻, normSq (1 - conj (a : ℂ) * z) ≠ 0 := fun z => normSq_eq_zero.not.2 one_sub_ne
  have h3 : normSq (1 - conj (a : ℂ) * a) = (1 - normSq (a : ℂ)) ^ 2 := by
    rw [← normSq_eq_conj_mul_self, sq, ← ofReal_one, ← ofReal_sub, normSq_ofReal]
  rw [kern, kern, hk, hs, hs, normSq_div, normSq_mul, normSq_mul, normSq_conj, h3]
  have := hr a
  have := hr z
  have := hr w
  have h4 := hq z
  have h5 := hq w
  generalize normSq (1 - conj (a : ℂ) * z) = A at *
  generalize normSq (1 - conj (a : ℂ) * w) = B at *
  field_simp

/-- The sum of the `K(zᵢ, w)`, for a finite nonempty family of points `zᵢ`, takes one of its
values at exactly one point `w` of the disc (it is its least value). -/
theorem exists_barycentre {ι : Type*} [Fintype ι] [Nonempty ι] (z : ι → 𝔻) :
    ∃ (m : ℝ) (w₀ : 𝔻), ∀ w : 𝔻, ∑ i, kern (z i) w = m ↔ w = w₀ := by
  let c (i : ι) : ℝ := 1 / (1 - normSq (z i : ℂ))
  have hc : ∀ i, 0 < c i := fun i => one_div_pos.2 (by linarith [(z i).normSq_lt_one])
  have hc1 : ∀ i, c i * (1 - normSq (z i : ℂ)) = 1 := fun i =>
    one_div_mul_cancel (by linarith [(z i).normSq_lt_one])
  set P := ∑ i, c i with hP
  set R := ∑ i, c i * normSq (z i : ℂ) with hR
  set Q : ℂ := ∑ i, (c i : ℂ) * z i with hQ
  have hR0 : 0 ≤ R := Finset.sum_nonneg fun i _ => mul_nonneg (hc i).le (normSq_nonneg _)
  have hPR : 0 < P - R := by
    rw [hP, hR, ← Finset.sum_sub_distrib]
    refine Finset.sum_pos (fun i _ => ?_) Finset.univ_nonempty
    linarith [hc1 i]
  have hsum : ∀ w : 𝔻, (∑ i, kern (z i) w) * (1 - normSq (w : ℂ)) =
      P - 2 * (conj Q * w).re + R * normSq (w : ℂ) := fun w => by
    have hw : 1 - normSq (w : ℂ) ≠ 0 := by linarith [w.normSq_lt_one]
    have h1 : (conj Q * w).re = ∑ i, c i * (conj (z i : ℂ) * w).re := by
      rw [hQ, map_sum, Finset.sum_mul, re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, conj_ofReal, mul_assoc, re_ofReal_mul]
    rw [h1, hP, hR, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h2 : normSq (1 - conj (z i : ℂ) * w) =
        1 - 2 * (conj (z i : ℂ) * w).re + normSq (z i : ℂ) * normSq (w : ℂ) := by
      rw [normSq_sub, normSq_mul, normSq_conj, map_one, one_mul, conj_re]
      ring
    have hz : 1 - normSq (z i : ℂ) ≠ 0 := by linarith [(z i).normSq_lt_one]
    rw [kern, h2]
    simp only [c]
    field_simp
  have hQP : 2 * ‖Q‖ < P + R := by
    have h1 : ‖Q‖ ≤ ∑ i, c i * ‖(z i : ℂ)‖ := (norm_sum_le _ _).trans (Finset.sum_le_sum
      fun i _ => by rw [norm_mul, norm_real, Real.norm_of_nonneg (hc i).le])
    refine (mul_le_mul_of_nonneg_left h1 two_pos.le).trans_lt ?_
    rw [hP, hR, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => ?_
    have h2 := (z i).norm_lt_one
    rw [normSq_eq_norm_sq]
    nlinarith [mul_pos (hc i) (pow_pos (sub_pos.2 h2) 2)]
  have hdisc : 0 < (P + R) ^ 2 - 4 * normSq Q := by
    rw [normSq_eq_norm_sq]
    nlinarith [norm_nonneg Q]
  set s := √((P + R) ^ 2 - 4 * normSq Q) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 hdisc
  have hs2 : s ^ 2 = (P + R) ^ 2 - 4 * normSq Q := Real.sq_sqrt hdisc.le
  set m := (P - R + s) / 2 with hm
  have hRm : 0 < R + m := by linarith
  have hmQ : (R + m) * (P - m) = normSq Q := by
    rw [hm]
    linear_combination (-1 / 4 : ℝ) * hs2
  have hn0 : ‖(((R + m)⁻¹ : ℝ) : ℂ) * Q‖ < 1 := by
    have h1 : normSq ((((R + m)⁻¹ : ℝ) : ℂ) * Q) = (P - m) / (R + m) := by
      rw [normSq_mul, normSq_ofReal, ← hmQ]
      field_simp
    have h2 : normSq ((((R + m)⁻¹ : ℝ) : ℂ) * Q) < 1 := by
      rw [h1, div_lt_one hRm]
      linarith
    rw [normSq_eq_norm_sq] at h2
    exact (sq_lt_one_iff₀ (norm_nonneg _)).1 h2
  refine ⟨m, .mk _ hn0, fun w => ?_⟩
  have hw : 0 < 1 - normSq (w : ℂ) := by linarith [w.normSq_lt_one]
  have h1 : ((∑ i, kern (z i) w) - m) * (1 - normSq (w : ℂ)) =
      (R + m) * normSq (w - (((R + m)⁻¹ : ℝ) : ℂ) * Q) := by
    have h2 : (w * conj ((((R + m)⁻¹ : ℝ) : ℂ) * Q)).re = (R + m)⁻¹ * (conj Q * w).re := by
      rw [map_mul, conj_ofReal, ← re_ofReal_mul]
      congr 1
      ring
    rw [sub_mul, hsum, normSq_sub, h2, normSq_mul, normSq_ofReal, ← hmQ]
    field_simp
    ring
  rw [← UnitDisc.coe_inj, UnitDisc.coe_mk, ← sub_eq_zero,
    ← mul_left_inj' hw.ne', zero_mul, h1, mul_eq_zero_iff_left hRm.ne', normSq_eq_zero,
    sub_eq_zero]

/-! ### The finite groups -/

section Group

variable {Γ : Type*} [Group Γ] [Finite Γ] [MulAction Γ 𝔻]
  (H : ∀ g : Γ, IsHolD (g • ·) ∨ IsAntiholD (g • ·))

/-- An operation, as a permutation of the disc. -/
theorem mem_or (g : Γ) :
    (IsHolD (g • ·) → MulAction.toPerm g ∈ unitDiscAut) ∧
    (IsAntiholD (g • ·) → starD.toEquiv * MulAction.toPerm g ∈ unitDiscAut) := by
  have h1 := inv_of_parity parityD g
  refine ⟨fun h => mem_of_isHolD h (h1.1 h), fun h => mem_of_isHolD h ?_⟩
  have h2 := (isAntiholD_iff.1 (h1.2 h)).star_star
  change IsHolD fun z => g⁻¹ • star z
  simpa only [_root_.star_star] using h2

include H in
theorem kern_smul (g : Γ) (z w : 𝔻) : kern (g • z : 𝔻) (g • w : 𝔻) = kern z w := by
  rcases H g with h | h
  · obtain ⟨u, a, hu⟩ := mem_unitDiscAut_iff.1 ((mem_or g).1 h)
    have h1 : ∀ z, g • z = unitDiscStandardAutomorphismEquiv u a z := fun z => by rw [← hu]; rfl
    rw [h1, h1, kern_std]
  · obtain ⟨u, a, hu⟩ := mem_unitDiscAut_iff.1 ((mem_or g).2 h)
    have h1 : ∀ z, star (g • z) = unitDiscStandardAutomorphismEquiv u a z := fun z => by
      rw [← hu]
      rfl
    rw [← kern_conj, ← UnitDisc.coe_star, ← UnitDisc.coe_star, h1, h1, kern_std]

include H in
/-- A finite group of holomorphic and antiholomorphic operations on the disc has a fixed point. -/
theorem exists_fixed_disc : ∃ w : 𝔻, ∀ g : Γ, g • w = w := by
  have : Fintype Γ := Fintype.ofFinite Γ
  obtain ⟨m, w, hw⟩ := exists_barycentre fun g : Γ => g • (0 : 𝔻)
  refine ⟨w, fun g => (hw _).1 ?_⟩
  rw [← (hw w).2 rfl, ← Equiv.sum_comp (Equiv.mulLeft g)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Equiv.coe_mulLeft, mul_smul, kern_smul H]

/-- The homeomorphism `z ↦ (1 - |z|²)^{-1/2} z` of the disc on `ℂ`, which commutes with the
rotations and with the conjugation, page 143. -/
def discHomeo : 𝔻 ≃ₜ ℂ := (Homeomorph.unitBall (E := ℂ)).symm

theorem discHomeo_apply (z : 𝔻) : discHomeo z = ((√(1 - ‖(z : ℂ)‖ ^ 2))⁻¹ : ℝ) * (z : ℂ) := by
  rw [← real_smul]
  exact Homeomorph.unitBall_symm_apply z

theorem discHomeo_smul (u : Circle) (z : 𝔻) : discHomeo (u • z) = u * discHomeo z := by
  rw [discHomeo_apply, discHomeo_apply, UnitDisc.coe_circle_smul, norm_mul, Circle.norm_coe,
    one_mul]
  ring

theorem discHomeo_star (z : 𝔻) : discHomeo (star z) = conj (discHomeo z) := by
  rw [discHomeo_apply, discHomeo_apply, UnitDisc.coe_star, map_mul, conj_ofReal, RCLike.norm_conj]

include H in
/-- **Page 142**: a finite group of holomorphic and antiholomorphic operations on the disc is
conjugate, by a holomorphic automorphism, to a group of maps `z ↦ ζz` and `z ↦ ζz̄`, `|ζ| = 1`. The
page says it for the compact groups. -/
@[montpellier "140-2, 142"]
theorem exists_linear_disc : ∃ φ : 𝔻 ≃ₜ ℂ, ∀ g : Γ,
    (IsHolD (g • ·) → ∃ ζ, IsRot φ g ζ) ∧ (IsAntiholD (g • ·) → ∃ ζ, IsRefl φ g ζ) := by
  obtain ⟨w, hw⟩ := exists_fixed_disc H
  set E := unitDiscStandardAutomorphismEquiv 1 w with hE
  have hE0 : E w = 0 := unitDiscStandardAutomorphismEquiv_self _ _
  have hEm : E ∈ unitDiscAut := unitDiscStandardAutomorphismEquiv_mem_unitDiscAut _ _
  have hEs : starD.toEquiv * E * starD.toEquiv ∈ unitDiscAut := by
    have h1 : starD.toEquiv * E * starD.toEquiv =
        unitDiscStandardAutomorphismEquiv 1 (star w) := by
      refine Equiv.ext fun z => UnitDisc.coe_injective ?_
      change conj ((E (star z) : 𝔻) : ℂ) = _
      rw [hE, coe_unitDiscStandardAutomorphismEquiv_apply,
        coe_unitDiscStandardAutomorphismEquiv_apply]
      simp
    exact h1 ▸ unitDiscStandardAutomorphismEquiv_mem_unitDiscAut _ _
  -- an automorphism which fixes `0` is a rotation
  have hrot : ∀ e ∈ unitDiscAut, e 0 = 0 → ∃ u : Circle, ∀ z, e z = u • z := fun e he h0 => by
    obtain ⟨u, a, rfl⟩ := mem_unitDiscAut_iff.1 he
    have h4 : a = 0 := (unitDiscStandardAutomorphismEquiv u a).injective
      ((unitDiscStandardAutomorphismEquiv_self u a).trans h0.symm)
    subst h4
    exact ⟨u, fun z => by rw [unitDiscStandardAutomorphismEquiv_zero]; rfl⟩
  have hE1 : ∀ z, (unitDiscStandardAutomorphismHomeomorph 1 w).trans discHomeo z =
      discHomeo (E z) := fun z => by
    rw [Homeomorph.trans_apply, unitDiscStandardAutomorphismHomeomorph_apply]
  refine ⟨(unitDiscStandardAutomorphismHomeomorph 1 w).trans discHomeo, fun g => ⟨fun h => ?_,
    fun h => ?_⟩⟩
  · obtain ⟨u, hu⟩ := hrot (E * MulAction.toPerm g * E⁻¹)
      (mul_mem (mul_mem hEm ((mem_or g).1 h)) (inv_mem hEm)) (by
        change E (g • E.symm 0) = 0
        rw [← hE0, Equiv.symm_apply_apply, hw])
    refine ⟨u, Circle.norm_coe u, fun z => ?_⟩
    have h1 : E (g • z) = u • E z := by
      rw [← hu]
      change _ = E (g • E.symm (E z))
      rw [Equiv.symm_apply_apply]
    rw [hE1, hE1, h1, discHomeo_smul]
  · obtain ⟨u, hu⟩ := hrot ((starD.toEquiv * E * starD.toEquiv) *
        (starD.toEquiv * MulAction.toPerm g) * E⁻¹)
      (mul_mem (mul_mem hEs ((mem_or g).2 h)) (inv_mem hEm)) (by
        change star (E (star (star (g • E.symm 0)))) = 0
        rw [← hE0, Equiv.symm_apply_apply, _root_.star_star, hw, hE0, UnitDisc.star_zero])
    refine ⟨conj (u : ℂ), by rw [RCLike.norm_conj, Circle.norm_coe], fun z => ?_⟩
    have h1 : star (E (g • z)) = u • E z := by
      rw [← hu]
      change _ = star (E (star (star (g • E.symm (E z)))))
      rw [Equiv.symm_apply_apply, _root_.star_star]
    rw [hE1, hE1, ← _root_.star_star (E (g • z)), h1, discHomeo_star, discHomeo_smul, map_mul]

include H in
/-- **Pages 140–141**, « Lemme fondamental », for the disc and a finite group `Γ` which operates
faithfully by holomorphic or antiholomorphic maps, one of them other than `1` being holomorphic.
Let `Γ₀` be the subgroup of the holomorphic operations. a) `Γ` has exactly one fixed point; b) `Γ₀`
is cyclic, and `Γ` is dihedral if `Γ ≠ Γ₀`; and there is a homeomorphism `ψ : 𝔻 ≃ ℂ` which
transforms `Γ₀` into the group of the `z ↦ ζz`, `ζⁿ = 1`, `n` the order of `Γ₀`, and the other
operations, if there are any, into the maps `z ↦ ζz̄`, `ζⁿ = 1`. -/
@[montpellier "140-2, 141"]
theorem lemme_fondamental_disc [FaithfulSMul Γ 𝔻] (h1 : ∃ g : Γ, g ≠ 1 ∧ IsHolD (g • ·)) :
    (∃! x : 𝔻, ∀ g : Γ, g • x = x) ∧ ∃ Γ₀ : Subgroup Γ, (∀ g, g ∈ Γ₀ ↔ IsHolD (g • ·)) ∧
      IsCyclic Γ₀ ∧ (Γ₀ ≠ ⊤ → Nonempty (Γ ≃* DihedralGroup (Nat.card Γ₀))) ∧
      ∃ ψ : 𝔻 ≃ₜ ℂ, (∀ ζ : ℂ, (∃ g : Γ, IsRot ψ g ζ) ↔ ζ ^ Nat.card Γ₀ = 1) ∧
        (Γ₀ = ⊤ → ∀ g : Γ, ∃ ζ, IsRot ψ g ζ) ∧
        (Γ₀ ≠ ⊤ → ∀ ζ : ℂ, (∃ g : Γ, IsRefl ψ g ζ) ↔ ζ ^ Nat.card Γ₀ = 1) := by
  obtain ⟨φ, hφ⟩ := exists_linear_disc H
  have h2 : ∀ g, g ∈ rot φ Γ ↔ IsHolD (g • ·) := fun g => ⟨fun ⟨ζ, hζ⟩ => (H g).resolve_right
    fun h => not_isRot_of_isRefl hζ ((hφ g).2 h).choose_spec, (hφ g).1⟩
  obtain ⟨g, hg1, hg⟩ := h1
  obtain ⟨h3, h4, h5, ψ, hψ, h6, h7⟩ := linear (φ := φ)
    (fun g => (H g).elim (fun h => ((hφ g).1 h).imp fun _ => Or.inl)
      fun h => ((hφ g).2 h).imp fun _ => Or.inr)
    (fun h => hg1 ((Subgroup.eq_bot_iff_forall _).1 h g ((h2 g).2 hg)))
  exact ⟨h3, rot φ Γ, h2, h4, h5, ψ, fun ζ => by rw [← exists_isRot_iff]; simp only [hψ], h6, h7⟩

end Group

end Grothendieck.Folder140_2FiniteDisc
