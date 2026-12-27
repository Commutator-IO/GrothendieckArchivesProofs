/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.Topology.Folder140_2AntiInvolutionsSphere
public import Grothendieck.Topology.Folder140_2FiniteLinear
import Grothendieck.Attr

/-!
# The finite groups of conformal operations on the plane (folder 140-2, pages 140–143)

The « Lemme fondamental » of page 140 for a finite group of holomorphic and antiholomorphic maps of
`ℂ`; see `Folder140_2FiniteDisc` for the disc and for what is not proved. As page 143 says, these
operations are the `z ↦ az + b` and the `z ↦ az̄ + b`; the mean of the points `g0`, `g` in `Γ`, is a
fixed point of the group.

## References

* A. Grothendieck, folder 140-2 (*La Longue Marche à travers la théorie de Galois*),
  pp. 140–143, facsimile
-/

@[expose] public noncomputable section

namespace Grothendieck.Folder140_2FiniteDisc

open Complex Function Folder140_2AntiInvolutions
open scoped ComplexConjugate

/-- `f : ℂ → ℂ` is antiholomorphic: `z ↦ conj (f z)` is holomorphic. -/
def IsAntiholP (f : ℂ → ℂ) : Prop := Differentiable ℂ fun z => conj (f z)

theorem conj_conj_comp {f : ℂ → ℂ} (h : Differentiable ℂ f) :
    Differentiable ℂ fun z => conj (f (conj z)) := fun z => by
  have h1 := (h (conj z)).conj_conj
  rw [conj_conj] at h1
  exact h1.congr_of_eventuallyEq (.of_forall fun w => by simp)

/-- The holomorphic and the antiholomorphic maps of the plane compose as expected. -/
theorem parityP : Parity (fun f : ℂ → ℂ => Differentiable ℂ f) IsAntiholP where
  id := differentiable_id
  hol_hol _ _ := .comp
  anti_anti f g hf hg := by
    have h1 := (conj_conj_comp hf).comp hg
    simpa only [comp_def, conj_conj] using h1
  anti_hol f g hf hg := Differentiable.comp (f := g) (g := fun z => conj (f z)) hf hg

variable {Γ : Type*} [Group Γ] [Finite Γ] [MulAction Γ ℂ]
  (H : ∀ g : Γ, Differentiable ℂ (g • · : ℂ → ℂ) ∨ IsAntiholP (g • ·))

/-- **Page 143**: the holomorphic operations are the `z ↦ az + b`, the antiholomorphic ones are the
`z ↦ az̄ + b`. -/
@[montpellier "140-2, 143"]
theorem affine_or (g : Γ) :
    (Differentiable ℂ (g • · : ℂ → ℂ) → ∃ a b : ℂ, ∀ z : ℂ, g • z = a * z + b) ∧
    (IsAntiholP (g • ·) → ∃ a b : ℂ, ∀ z : ℂ, g • z = a * conj z + b) := by
  have h1 := inv_of_parity parityP g
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨a, b, -, hab⟩ := affine_of_entire h (h1.1 h) (fun z => inv_smul_smul g z)
      fun z => smul_inv_smul g z
    exact ⟨a, b, hab⟩
  · have h2 := conj_conj_comp (h1.2 h)
    simp only [conj_conj] at h2
    obtain ⟨a, b, -, hab⟩ := affine_of_entire h h2 (fun z => by simp) fun z => by simp
    exact ⟨conj a, conj b, fun z => by rw [← map_mul, ← map_add, ← hab, conj_conj]⟩

include H in
/-- A finite group of holomorphic and antiholomorphic operations on `ℂ` has a fixed point, the mean
of the points of an orbit. -/
theorem exists_fixed_plane : ∃ w : ℂ, ∀ g : Γ, g • w = w := by
  have : Fintype Γ := Fintype.ofFinite Γ
  have hn : (Fintype.card Γ : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  refine ⟨(∑ k : Γ, k • (0 : ℂ)) / Fintype.card Γ, fun g => ?_⟩
  have h1 : ∑ k : Γ, k • (0 : ℂ) = ∑ k : Γ, g • k • (0 : ℂ) := by
    rw [← Equiv.sum_comp (Equiv.mulLeft g)]
    exact Finset.sum_congr rfl fun k _ => mul_smul g k 0
  rcases H g with h | h
  · obtain ⟨a, b, hab⟩ := (affine_or g).1 h
    rw [hab, eq_div_iff hn, add_mul, mul_assoc, div_mul_cancel₀ _ hn]
    conv_rhs => rw [h1]
    simp only [hab]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_comm b]
  · obtain ⟨a, b, hab⟩ := (affine_or g).2 h
    rw [hab, eq_div_iff hn, add_mul, mul_assoc, map_div₀, map_natCast, div_mul_cancel₀ _ hn]
    conv_rhs => rw [h1]
    simp only [hab]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_comm b, map_sum]

include H in
/-- **Page 143**: a finite group of holomorphic and antiholomorphic operations on `ℂ` is conjugate,
by a translation, to a group of maps `z ↦ ζz` and `z ↦ ζz̄`, `|ζ| = 1`. The page says it for the
compact groups. -/
@[montpellier "140-2, 143"]
theorem exists_linear_plane : ∃ φ : ℂ ≃ₜ ℂ, ∀ g : Γ,
    (Differentiable ℂ (g • · : ℂ → ℂ) → ∃ ζ, IsRot φ g ζ) ∧
    (IsAntiholP (g • ·) → ∃ ζ, IsRefl φ g ζ) := by
  obtain ⟨w, hw⟩ := exists_fixed_plane H
  let φ : ℂ ≃ₜ ℂ := Homeomorph.addRight (-w)
  have hφ : ∀ z, φ z = z - w := fun z => (sub_eq_add_neg z w).symm
  have hnorm : ∀ (g : Γ) (a : ℂ), (∀ z, ‖φ (g • z)‖ = ‖a‖ * ‖φ z‖) → ‖a‖ = 1 := fun g a h => by
    have h1 : ∀ n : ℕ, ‖φ (g ^ n • (w + 1))‖ = ‖a‖ ^ n := fun n => by
      induction n with
      | zero => simp [hφ]
      | succ n ih => rw [pow_succ', mul_smul, h, ih, pow_succ']
    have h2 := h1 (orderOf g)
    rw [pow_orderOf_eq_one, one_smul, hφ, add_sub_cancel_left, norm_one] at h2
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg a) (orderOf_pos g).ne').1 h2.symm
  refine ⟨φ, fun g => ⟨fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨a, b, hab⟩ := (affine_or g).1 h
    have h1 : ∀ z, φ (g • z) = a * φ z := fun z => by
      rw [hφ, hφ, ← hw g, hab, hab]
      have h2 := hw g
      rw [hab] at h2
      linear_combination a * h2
    exact ⟨a, hnorm g a fun z => by rw [h1, norm_mul], h1⟩
  · obtain ⟨a, b, hab⟩ := (affine_or g).2 h
    have h1 : ∀ z, φ (g • z) = a * conj (φ z) := fun z => by
      have h2 := hw g
      rw [hab] at h2
      rw [hφ, hφ, hab, map_sub]
      linear_combination h2
    exact ⟨a, hnorm g a fun z => by rw [h1, norm_mul, RCLike.norm_conj], h1⟩

include H in
/-- **Pages 140–141**, « Lemme fondamental », for `ℂ` and a finite group `Γ` which operates
faithfully by holomorphic or antiholomorphic maps, one of them other than `1` being holomorphic; see
`lemme_fondamental_disc`. -/
@[montpellier "140-2, 141"]
theorem lemme_fondamental_plane [FaithfulSMul Γ ℂ]
    (h1 : ∃ g : Γ, g ≠ 1 ∧ Differentiable ℂ (g • · : ℂ → ℂ)) :
    (∃! x : ℂ, ∀ g : Γ, g • x = x) ∧
    ∃ Γ₀ : Subgroup Γ, (∀ g, g ∈ Γ₀ ↔ Differentiable ℂ (g • · : ℂ → ℂ)) ∧
      IsCyclic Γ₀ ∧ (Γ₀ ≠ ⊤ → Nonempty (Γ ≃* DihedralGroup (Nat.card Γ₀))) ∧
      ∃ ψ : ℂ ≃ₜ ℂ, (∀ ζ : ℂ, (∃ g : Γ, IsRot ψ g ζ) ↔ ζ ^ Nat.card Γ₀ = 1) ∧
        (Γ₀ = ⊤ → ∀ g : Γ, ∃ ζ, IsRot ψ g ζ) ∧
        (Γ₀ ≠ ⊤ → ∀ ζ : ℂ, (∃ g : Γ, IsRefl ψ g ζ) ↔ ζ ^ Nat.card Γ₀ = 1) := by
  obtain ⟨φ, hφ⟩ := exists_linear_plane H
  have h2 : ∀ g, g ∈ rot φ Γ ↔ Differentiable ℂ (g • · : ℂ → ℂ) := fun g =>
    ⟨fun ⟨ζ, hζ⟩ => (H g).resolve_right
      fun h => not_isRot_of_isRefl hζ ((hφ g).2 h).choose_spec, (hφ g).1⟩
  obtain ⟨g, hg1, hg⟩ := h1
  obtain ⟨h3, h4, h5, ψ, hψ, h6, h7⟩ := linear (φ := φ)
    (fun g => (H g).elim (fun h => ((hφ g).1 h).imp fun _ => Or.inl)
      fun h => ((hφ g).2 h).imp fun _ => Or.inr)
    (fun h => hg1 ((Subgroup.eq_bot_iff_forall _).1 h g ((h2 g).2 hg)))
  exact ⟨h3, rot φ Γ, h2, h4, h5, ψ, fun ζ => by rw [← exists_isRot_iff]; simp only [hψ], h6, h7⟩

end Grothendieck.Folder140_2FiniteDisc
