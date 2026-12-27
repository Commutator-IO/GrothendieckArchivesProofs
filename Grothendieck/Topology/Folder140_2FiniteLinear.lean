/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.RingTheory.IntegralDomain
public import Mathlib.RingTheory.RootsOfUnity.Basic
public import Mathlib.Topology.Algebra.ConstMulAction
import Grothendieck.Attr

/-!
# The finite groups of rotations and reflections (folder 140-2, pages 141 and 143)

The « Lemme fondamental » of pages 140 and 141 says that a finite group `Γ` which operates
faithfully on a space `D` homeomorphic to the plane, and which contains an operation other than
`1` preserving the orientation, has exactly one fixed point, that the subgroup `Γ°` of the
operations preserving the orientation is cyclic, that `Γ` is dihedral if it is not `Γ°`, and that
`Γ` becomes, by a homeomorphism `D ≃ ℂ`, the group of the `z ↦ ζz`, `ζⁿ = 1`, or the group of the
`z ↦ ζz` and `z ↦ ζz̄`.

This file is the last step, page 143: a finite subgroup of the group `O(2, ℝ)` of the maps
`z ↦ ζz` and `z ↦ ζz̄`, `|ζ| = 1`, « est de l'un des types explicités ». The space `D` is given with
a homeomorphism `φ : D ≃ ℂ` by which each operation is of one of these two forms.

* `linear`: all the conclusions of the « Lemme fondamental » in this case.

## References

* A. Grothendieck, folder 140-2 (*La Longue Marche à travers la théorie de Galois*),
  pp. 140–143, facsimile
-/

@[expose] public noncomputable section

namespace Grothendieck.Folder140_2FiniteDisc

open Function
open scoped ComplexConjugate

/-! ### Two kinds of operations -/

/-- Two kinds of maps `X → X`, which compose as the holomorphic maps `H` and the antiholomorphic
maps `A`. -/
structure Parity {X : Type*} (H A : (X → X) → Prop) : Prop where
  id : H id
  hol_hol : ∀ f g, H f → H g → H (f ∘ g)
  anti_anti : ∀ f g, A f → A g → H (f ∘ g)
  anti_hol : ∀ f g, A f → H g → A (f ∘ g)

/-- In a finite group of maps of two kinds `H` and `A`, composed as the holomorphic and the
antiholomorphic ones, `g` and `g⁻¹` are of the same kind. -/
theorem inv_of_parity {Γ X : Type*} [Group Γ] [Finite Γ] [MulAction Γ X] {H A : (X → X) → Prop}
    (P : Parity H A) (g : Γ) :
    (H (g • ·) → H (g⁻¹ • ·)) ∧ (A (g • ·) → A (g⁻¹ • ·)) := by
  have hc : ∀ a b : Γ, ((a * b) • · : X → X) = (a • ·) ∘ (b • ·) := fun a b =>
    funext fun x => mul_smul a b x
  have hp : ∀ a : Γ, H (a • ·) → ∀ n : ℕ, H (a ^ n • ·) := fun a ha n => by
    induction n with
    | zero =>
      rw [show ((a ^ 0) • · : X → X) = id from funext fun x => by rw [pow_zero, one_smul, id]]
      exact P.id
    | succ n ih => rw [pow_succ, hc]; exact P.hol_hol _ _ ih ha
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (orderOf_pos g).ne'
  have h2 : g⁻¹ = g ^ k := by
    rw [inv_eq_iff_mul_eq_one, ← pow_succ', ← Nat.succ_eq_add_one, ← hk, pow_orderOf_eq_one]
  constructor
  · intro h
    rw [h2]
    exact hp g h k
  · intro h
    have h3 : g⁻¹ = g * (g ^ 2) ^ k := by
      rw [inv_eq_iff_mul_eq_one, ← mul_assoc, ← sq, ← pow_succ', ← pow_mul, mul_comm, pow_mul,
        ← Nat.succ_eq_add_one, ← hk, pow_orderOf_eq_one, one_pow]
    rw [h3, hc]
    refine P.anti_hol _ _ h (hp _ ?_ k)
    rw [sq, hc]
    exact P.anti_anti _ _ h h

variable {Γ D : Type*} [Group Γ] [MulAction Γ D]

/-! ### Rotations and reflections -/

section Maps

variable [TopologicalSpace D] (φ : D ≃ₜ ℂ)

/-- In the coordinate `φ`, the operation of `g` is the rotation `z ↦ ζz`. -/
def IsRot (g : Γ) (ζ : ℂ) : Prop := ‖ζ‖ = 1 ∧ ∀ x : D, φ (g • x) = ζ * φ x

/-- In the coordinate `φ`, the operation of `g` is the reflection `z ↦ ζz̄`. -/
def IsRefl (g : Γ) (ζ : ℂ) : Prop := ‖ζ‖ = 1 ∧ ∀ x : D, φ (g • x) = ζ * conj (φ x)

variable {φ}

theorem IsRot.eq {g : Γ} {ζ ξ : ℂ} (h : IsRot φ g ζ) (h' : IsRot φ g ξ) : ζ = ξ := by
  have h1 := (h.2 (φ.symm 1)).symm.trans (h'.2 (φ.symm 1))
  simpa using h1

theorem norm_mul_conj {ζ : ℂ} (h : ‖ζ‖ = 1) : ζ * conj ζ = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, h]
  simp

theorem not_isRot_of_isRefl {g : Γ} {ζ ξ : ℂ} (h : IsRot φ g ζ) (h' : IsRefl φ g ξ) : False := by
  have h1 := (h.2 (φ.symm 1)).symm.trans (h'.2 (φ.symm 1))
  have h2 := (h.2 (φ.symm Complex.I)).symm.trans (h'.2 (φ.symm Complex.I))
  simp only [Homeomorph.apply_symm_apply, map_one, mul_one, Complex.conj_I] at h1 h2
  subst h1
  have h3 : ζ * (2 * Complex.I) = 0 := by linear_combination h2
  have h4 : ζ = 0 := by simpa using h3
  simp [h4, IsRot] at h

theorem IsRot.mul {g k : Γ} {ζ ξ : ℂ} (h : IsRot φ g ζ) (h' : IsRot φ k ξ) :
    IsRot φ (g * k) (ζ * ξ) :=
  ⟨by rw [norm_mul, h.1, h'.1, one_mul], fun x => by rw [mul_smul, h.2, h'.2, mul_assoc]⟩

theorem IsRot.one : IsRot φ (1 : Γ) 1 := ⟨norm_one, fun x => by rw [one_smul, one_mul]⟩

theorem IsRot.inv {g : Γ} {ζ : ℂ} (h : IsRot φ g ζ) : IsRot φ g⁻¹ (conj ζ) :=
  ⟨by rw [RCLike.norm_conj, h.1], fun x => by
    have h1 := h.2 (g⁻¹ • x)
    rw [smul_inv_smul] at h1
    rw [h1, ← mul_assoc, mul_comm (conj ζ), norm_mul_conj h.1, one_mul]⟩

theorem IsRefl.mul_rot {g k : Γ} {ζ ξ : ℂ} (h : IsRefl φ g ζ) (h' : IsRot φ k ξ) :
    IsRefl φ (g * k) (ζ * conj ξ) :=
  ⟨by rw [norm_mul, RCLike.norm_conj, h.1, h'.1, one_mul], fun x => by
    rw [mul_smul, h.2, h'.2, map_mul, mul_assoc]⟩

theorem IsRot.mul_refl {g k : Γ} {ζ ξ : ℂ} (h : IsRot φ g ζ) (h' : IsRefl φ k ξ) :
    IsRefl φ (g * k) (ζ * ξ) :=
  ⟨by rw [norm_mul, h.1, h'.1, one_mul], fun x => by rw [mul_smul, h.2, h'.2, mul_assoc]⟩

theorem IsRefl.mul {g k : Γ} {ζ ξ : ℂ} (h : IsRefl φ g ζ) (h' : IsRefl φ k ξ) :
    IsRot φ (g * k) (ζ * conj ξ) :=
  ⟨by rw [norm_mul, RCLike.norm_conj, h.1, h'.1, one_mul], fun x => by
    rw [mul_smul, h.2, h'.2, map_mul, Complex.conj_conj, mul_assoc]⟩

/-- An operation is determined by its form. -/
theorem IsRot.elt_eq [FaithfulSMul Γ D] {g k : Γ} {ζ : ℂ} (h : IsRot φ g ζ) (h' : IsRot φ k ζ) :
    g = k :=
  eq_of_smul_eq_smul (α := D) fun x => φ.injective ((h.2 x).trans (h'.2 x).symm)

theorem IsRefl.elt_eq [FaithfulSMul Γ D] {g k : Γ} {ζ : ℂ} (h : IsRefl φ g ζ)
    (h' : IsRefl φ k ζ) : g = k :=
  eq_of_smul_eq_smul (α := D) fun x => φ.injective ((h.2 x).trans (h'.2 x).symm)

theorem IsRot.pow {g : Γ} {ζ : ℂ} (h : IsRot φ g ζ) (n : ℕ) : IsRot φ (g ^ n) (ζ ^ n) := by
  induction n with
  | zero => simpa using IsRot.one (φ := φ)
  | succ n ih => simpa only [pow_succ] using ih.mul h

variable (φ) in
/-- The subgroup `Γ°` of the operations which are rotations. -/
def rot (Γ : Type*) [Group Γ] [MulAction Γ D] : Subgroup Γ where
  carrier := {g | ∃ ζ, IsRot φ g ζ}
  one_mem' := ⟨1, .one⟩
  mul_mem' := fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, h.mul h'⟩
  inv_mem' := fun ⟨_, h⟩ => ⟨_, h.inv⟩

variable (φ) in
/-- The coefficient `ζ` of a rotation, as a character of `Γ°`. -/
def coeff (Γ : Type*) [Group Γ] [MulAction Γ D] : rot φ Γ →* ℂ where
  toFun g := g.property.choose
  map_one' := (1 : rot φ Γ).property.choose_spec.eq .one
  map_mul' g k := (g * k).property.choose_spec.eq
    (g.property.choose_spec.mul k.property.choose_spec)

theorem coeff_spec (g : rot φ Γ) : IsRot φ g.val (coeff φ Γ g) := g.property.choose_spec

theorem coeff_injective [FaithfulSMul Γ D] : Injective (coeff φ Γ) := fun g k h =>
  Subtype.ext ((coeff_spec g).elt_eq (h ▸ coeff_spec k))

end Maps

/-! ### The dihedral groups -/

/-- A group with a cyclic subgroup `R` of order `n`, whose elements outside of `R` are the `ra`,
`a ∈ R`, for one `r ∉ R` with `r² = 1` and `rar = a⁻¹`, is the dihedral group with `2n`
elements. -/
theorem nonempty_dihedral (R : Subgroup Γ) [IsCyclic R] {r : Γ} (hr : r ∉ R) (h2 : r * r = 1)
    (hi : ∀ a ∈ R, a * r = r * a⁻¹) (ho : ∀ g ∉ R, r * g ∈ R) :
    Nonempty (DihedralGroup (Nat.card R) ≃* Γ) := by
  let e : Multiplicative (ZMod (Nat.card R)) ≃* R := zmodCyclicMulEquiv inferInstance
  let E (i : ZMod (Nat.card R)) : Γ := e (.ofAdd i)
  have hE : ∀ i, E i ∈ R := fun i => (e (.ofAdd i)).property
  have hadd : ∀ i j, E (i + j) = E i * E j := fun i j => by simp [E]
  have hsub : ∀ i j, E (j - i) = (E i)⁻¹ * E j := fun i j => by
    rw [eq_inv_mul_iff_mul_eq, ← hadd, add_sub_cancel]
  have hinj : Injective E := fun i j h => Multiplicative.ofAdd.injective
    (e.injective (Subtype.ext h))
  let f : DihedralGroup (Nat.card R) →* Γ := MonoidHom.mk' (fun
    | .r i => E i
    | .sr i => r * E i) (by
    rintro (i | i) (j | j)
    · exact hadd i j
    · change r * E (j - i) = E i * (r * E j)
      rw [← mul_assoc, hi _ (hE i), mul_assoc, hsub]
    · change r * E (i + j) = r * E i * E j
      rw [hadd, mul_assoc]
    · change E (j - i) = r * E i * (r * E j)
      rw [mul_assoc, ← mul_assoc (E i), hi _ (hE i), ← mul_assoc, ← mul_assoc, h2, one_mul,
        hsub])
  refine ⟨MulEquiv.ofBijective f ⟨?_, fun g => ?_⟩⟩
  · rintro (i | i) (j | j) h
    · exact congrArg _ (hinj h)
    · refine (hr ?_).elim
      have h3 : E i = r * E j := h
      rw [eq_mul_inv_of_mul_eq h3.symm]
      exact mul_mem (hE i) (inv_mem (hE j))
    · refine (hr ?_).elim
      have h3 : r * E i = E j := h
      rw [eq_mul_inv_of_mul_eq h3]
      exact mul_mem (hE j) (inv_mem (hE i))
    · exact congrArg _ (hinj (mul_left_cancel h))
  · by_cases hg : g ∈ R
    · obtain ⟨i, hi'⟩ := e.surjective ⟨g, hg⟩
      exact ⟨.r i.toAdd, congrArg Subtype.val hi'⟩
    · obtain ⟨i, hi'⟩ := e.surjective ⟨r * g, ho g hg⟩
      refine ⟨.sr i.toAdd, ?_⟩
      change r * (e i : Γ) = g
      rw [hi', ← mul_assoc, h2, one_mul]

/-! ### The finite groups of rotations and reflections -/

section Finite

variable [TopologicalSpace D] {φ : D ≃ₜ ℂ} [Finite Γ] [FaithfulSMul Γ D]

/-- The rotations of a finite group are the `z ↦ ζz` with `ζⁿ = 1`, `n` their number. -/
theorem exists_isRot_iff (ζ : ℂ) :
    (∃ g : Γ, IsRot φ g ζ) ↔ ζ ^ Nat.card (rot φ Γ) = 1 := by
  set n := Nat.card (rot φ Γ) with hn
  have hn0 : NeZero n := ⟨Nat.card_pos.ne'⟩
  have h1 : ∀ g : rot φ Γ, coeff φ Γ g ^ n = 1 := fun g => by
    rw [← map_pow, pow_card_eq_one', map_one]
  constructor
  · rintro ⟨g, hg⟩
    rw [← (coeff_spec ⟨g, ζ, hg⟩).eq hg]
    exact h1 _
  · intro h
    let F (g : rot φ Γ) : rootsOfUnity n ℂ := rootsOfUnity.mkOfPowEq _ (h1 g)
    have hF : Injective F := fun g k hgk => coeff_injective (φ := φ) (by
      simpa [F] using congrArg (fun u : rootsOfUnity n ℂ => ((u : ℂˣ) : ℂ)) hgk)
    have hF' : Bijective F := (Nat.bijective_iff_injective_and_card F).2
      ⟨hF, le_antisymm (Nat.card_le_card_of_injective F hF) (card_rootsOfUnity ℂ n)⟩
    obtain ⟨g, hg⟩ := hF'.surjective (rootsOfUnity.mkOfPowEq ζ h)
    refine ⟨g, ?_⟩
    have h2 : coeff φ Γ g = ζ := by
      simpa [F] using congrArg (fun u : rootsOfUnity n ℂ => ((u : ℂˣ) : ℂ)) hg
    exact h2 ▸ coeff_spec g

/-- **Pages 141 and 143**, the « Lemme fondamental » for a finite group of rotations `z ↦ ζz` and
of reflections `z ↦ ζz̄` with `Γ° ≠ 1`: a) there is exactly one fixed point; b) `Γ°` is cyclic, and
`Γ` is dihedral if it is not `Γ°`; and there is a homeomorphism `ψ : D ≃ ℂ` which transforms `Γ`
into the group of the `z ↦ ζz`, `ζⁿ = 1`, or into the group of the `z ↦ ζz` and `z ↦ ζz̄`. -/
@[montpellier "140-2, 141"]
theorem linear (H : ∀ g : Γ, ∃ ζ, IsRot φ g ζ ∨ IsRefl φ g ζ) (h1 : rot φ Γ ≠ ⊥) :
    (∃! x : D, ∀ g : Γ, g • x = x) ∧ IsCyclic (rot φ Γ) ∧
    (rot φ Γ ≠ ⊤ → Nonempty (Γ ≃* DihedralGroup (Nat.card (rot φ Γ)))) ∧
    ∃ ψ : D ≃ₜ ℂ, (∀ (g : Γ) (ζ : ℂ), IsRot ψ g ζ ↔ IsRot φ g ζ) ∧
      (rot φ Γ = ⊤ → ∀ g : Γ, ∃ ζ, IsRot ψ g ζ) ∧
      (rot φ Γ ≠ ⊤ → ∀ ζ : ℂ, (∃ g : Γ, IsRefl ψ g ζ) ↔ ζ ^ Nat.card (rot φ Γ) = 1) := by
  have hc : IsCyclic (rot φ Γ) :=
    isCyclic_of_injective_ringHom (coeff φ Γ) coeff_injective
  have hrefl : ∀ g ∉ rot φ Γ, ∃ ζ, IsRefl φ g ζ := fun g hg => by
    obtain ⟨ζ, hζ | hζ⟩ := H g
    · exact (hg ⟨ζ, hζ⟩).elim
    · exact ⟨ζ, hζ⟩
  have hnot : ∀ {g : Γ} {ζ : ℂ}, IsRefl φ g ζ → g ∉ rot φ Γ :=
    fun h ⟨_, h'⟩ => not_isRot_of_isRefl h' h
  refine ⟨?_, hc, fun htop => ?_, ?_⟩
  · refine ⟨φ.symm 0, fun g => φ.injective ?_, fun x hx => ?_⟩
    · obtain ⟨ζ, hζ | hζ⟩ := H g <;> simp [hζ.2]
    · obtain ⟨⟨g, ζ, hζ⟩, hg1⟩ := Subgroup.ne_bot_iff_exists_ne_one.1 h1
      have h2 := hζ.2 x
      rw [hx] at h2
      have h3 : (1 - ζ) * φ x = 0 := by linear_combination h2
      rcases mul_eq_zero.1 h3 with h4 | h4
      · refine (hg1 (Subtype.ext (hζ.elt_eq (φ := φ) (k := 1) ?_))).elim
        rw [← sub_eq_zero.1 h4]
        exact .one
      · rw [← h4, φ.symm_apply_apply]
  · obtain ⟨r, hr⟩ : ∃ r, r ∉ rot φ Γ := by
      by_contra h
      exact htop (eq_top_iff.2 fun g _ => by_contra fun hg => h ⟨g, hg⟩)
    obtain ⟨c, hrc⟩ := hrefl r hr
    refine (nonempty_dihedral (rot φ Γ) hr ?_ ?_ fun g hg => ?_).map MulEquiv.symm
    · refine IsRot.elt_eq (φ := φ) (hrc.mul hrc) ?_
      rw [norm_mul_conj hrc.1]
      exact .one
    · rintro a ⟨ζ, hζ⟩
      refine (hζ.mul_refl hrc).elt_eq ?_
      have h3 := hrc.mul_rot hζ.inv
      rwa [Complex.conj_conj, mul_comm] at h3
    · obtain ⟨ζ, hζ⟩ := hrefl g hg
      exact ⟨_, hrc.mul hζ⟩
  · by_cases htop : rot φ Γ = ⊤
    · refine ⟨φ, fun _ _ => Iff.rfl, fun _ g => ?_, fun h => (h htop).elim⟩
      exact (htop ▸ Subgroup.mem_top g : g ∈ rot φ Γ)
    obtain ⟨r, hr⟩ : ∃ r, r ∉ rot φ Γ := by
      by_contra h
      exact htop (eq_top_iff.2 fun g _ => by_contra fun hg => h ⟨g, hg⟩)
    obtain ⟨c, hrc⟩ := hrefl r hr
    obtain ⟨w, hw⟩ := IsAlgClosed.isSquare c
    have hw1 : ‖w‖ = 1 := by
      have h3 := hrc.1
      rw [hw, norm_mul] at h3
      nlinarith [norm_nonneg w]
    have hw0 : conj w ≠ 0 := fun h => by simp [(map_eq_zero _).1 h] at hw1
    have hww := norm_mul_conj hw1
    let ψ : D ≃ₜ ℂ := φ.trans (Homeomorph.mulLeft₀ (conj w) hw0)
    have hψ : ∀ x, ψ x = conj w * φ x := fun _ => rfl
    have hψ' : ∀ x, φ x = w * ψ x := fun x => by rw [hψ, ← mul_assoc, hww, one_mul]
    have hrot : ∀ (g : Γ) (ζ : ℂ), IsRot ψ g ζ ↔ IsRot φ g ζ := fun g ζ => by
      refine and_congr_right fun _ => forall_congr' fun x => ?_
      rw [hψ, hψ]
      refine ⟨fun h => mul_left_cancel₀ hw0 (h.trans (by ring)), fun h => ?_⟩
      rw [h]
      ring
    have hr1 : IsRefl ψ r 1 := ⟨norm_one, fun x => by
      rw [hψ, hrc.2, hψ', map_mul, hw, one_mul]
      linear_combination (w * conj w + 1) * conj (ψ x) * hww⟩
    refine ⟨ψ, hrot, fun h => (htop h).elim, fun _ ζ => ?_⟩
    rw [← exists_isRot_iff ζ]
    constructor
    · rintro ⟨g, hg⟩
      have h3 := hg.mul hr1
      rw [map_one, mul_one] at h3
      exact ⟨_, (hrot _ _).1 h3⟩
    · rintro ⟨g, hg⟩
      have h3 := ((hrot _ _).2 hg).mul_refl hr1
      rw [mul_one] at h3
      exact ⟨_, h3⟩

end Finite

end Grothendieck.Folder140_2FiniteDisc
