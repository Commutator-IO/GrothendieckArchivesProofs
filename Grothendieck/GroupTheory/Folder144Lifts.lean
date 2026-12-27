/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.GroupTheory.Folder144Formulary
import Grothendieck.Attr

/-!
# Folder 144, page 32: conjugates of the lifts of `τ'`, and an action on a free group

The page follows the presentations of `SL(2, ℤ)~` and `GL(2, ℤ)~` of p. 31, which are those of
folder 140-4, pp. 227–236; the groups and the elements `ρ̃`, `σ̃`, `τ̃'` are here those of
`Folder140_4Covering` (`GLt`, `rT`, `sT`, `tT`), over the matrices `ρ`, `σ_∞⁻¹`, `τ'_∞` of p. 29.

* `rT_conj_tT`: `ρ̃³(τ̃'_∞) = ω̃₀⁻¹(τ̃'_∞) = ℓ'₀⁻¹τ̃'_∞`, where `ℓ'₀ = σ̃⁴`.
* `bijOn_lifts_tau'`, `bijOn_lifts_tau`: `n ↦ ρ̃ⁿ(τ̃'_∞)` is a bijection from `ℤ` to the set of the
  lifts of `τ'_∞, τ'₀, τ'₁`; the same for `τ_∞, τ₀, τ₁`.
* `gamF i`, `rhoF`, `sigF`, `epsF₀`, `epsF₁`: the automorphisms of the free group on `ũ, ṽ` given in
  the second part of the page. The page writes `Γ̃_∞(ṽ) = ũ(ṽ)`; whether this is the conjugate
  `ũṽũ⁻¹` or the product `ũṽ` is not said. Here it is the conjugate, as everywhere else in these
  notes, and the other formulas of the page then follow from `ρ̃ = Γ̃₀Γ̃₁`, `σ̃ = Γ̃_∞Γ̃₀`,
  `ε̃₀ = σ̃ρ̃`, `ε̃₁ = ρ̃σ̃` (p. 31): `rhoF_apply`, `sigF_apply`, `epsF₀_apply`, `epsF₁_apply`. With
  the product one would have `Γ̃_∞ = Γ̃₁`.
* `actF`: these formulas define an action of `GL(2, ℤ)~`; `sigF_pow_four`: `ℓ'₀` acts by the inner
  automorphism of the commutator `[ũ, ṽ]`. The page does not state these two facts.

## References

* A. Grothendieck, folder 144, pp. 31, 32, transcription `transcripts/144/batch-02.fr.tex`. The
  facsimile was read for p. 32.
-/

@[expose] public noncomputable section

namespace Grothendieck.Folder144

open Folder140_1Modular Folder140_4Covering

/-! ### Conjugates of a lift by the powers of `ρ̃` -/

section Lifts

lemma w0_eq : w0 = (rT ^ 3)⁻¹ := by rw [relations_20.1, inv_inv]

lemma commute_w0_rT : Commute w0 rT := by
  rw [w0_eq]
  exact ((Commute.refl rT).pow_left 3).inv_left

/-- P. 32: `ρ̃³(τ̃'_∞) = ω̃₀⁻¹(τ̃'_∞) = ℓ'₀⁻¹τ̃'_∞`, where `ℓ'₀ = σ̃⁴ = ω̃₀²`. -/
@[montpellier "144, 32"]
theorem rT_conj_tT : rT ^ 3 * tT * (rT ^ 3)⁻¹ = w0⁻¹ * tT * w0 ∧
    w0⁻¹ * tT * w0 = (sT ^ 4)⁻¹ * tT := by
  refine ⟨by rw [relations_20.1, inv_inv], ?_⟩
  have h : tT * w0 = w0⁻¹ * tT := by rw [← tT_w0, inv_mul_cancel_right]
  rw [mul_assoc, h, ← mul_assoc, ← mul_inv_rev, show 4 = 2 + 2 from rfl, pow_add]
  rfl

variable {t : GLt}

lemma conj_pow_three (h : t * w0 * t⁻¹ = w0⁻¹) (m : ℤ) :
    rT ^ (3 * m) * t * (rT ^ (3 * m))⁻¹ = (w0 ^ 2) ^ (-m) * t := by
  have h1 : rT ^ (3 * m) = w0 ^ (-m) := by
    rw [zpow_mul, w0_eq, inv_zpow', neg_neg]
    rfl
  have h2 : t * w0 ^ m = w0 ^ (-m) * t := by
    rw [zpow_neg, ← inv_zpow, ← h, conj_zpow, inv_mul_cancel_right]
  rw [h1, ← zpow_neg, neg_neg, mul_assoc, h2, ← mul_assoc, ← zpow_add, ← zpow_natCast, ← zpow_mul]
  congr 2
  push_cast
  ring

lemma conj_injective (h : t * w0 * t⁻¹ = w0⁻¹) :
    Function.Injective fun n : ℤ => rT ^ n * t * (rT ^ n)⁻¹ := by
  intro n m hnm
  have h1 : rT ^ (n - m) * t * (rT ^ (n - m))⁻¹ = t := by
    have h2 := congrArg (fun g => (rT ^ m)⁻¹ * g * rT ^ m) hnm
    simp only [mul_assoc, inv_mul_cancel, mul_one, inv_mul_cancel_left] at h2
    rw [sub_eq_neg_add, zpow_add, mul_inv_rev, zpow_neg, inv_inv]
    simpa only [mul_assoc] using h2
  have h3 : Commute (rT ^ (n - m)) t := mul_inv_eq_iff_eq_mul.1 h1
  have h4 := conj_pow_three h (n - m)
  rw [mul_comm, zpow_mul, mul_inv_eq_iff_eq_mul.2 (h3.zpow_left 3).eq, eq_comm, mul_eq_right,
    ← zpow_natCast, ← zpow_mul] at h4
  have h5 := w0_zpow_injective (h4.trans (zpow_zero w0).symm)
  push_cast at h5
  omega

lemma mem_range_conj (h : t * w0 * t⁻¹ = w0⁻¹) (p : GLt) (k : ℤ)
    (hp : proj p = proj (rT ^ k * t * (rT ^ k)⁻¹)) :
    p ∈ Set.range fun n : ℤ => rT ^ n * t * (rT ^ n)⁻¹ := by
  have h1 : p * (rT ^ k * t * (rT ^ k)⁻¹)⁻¹ ∈ proj.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hp, mul_inv_cancel]
  rw [ker_proj] at h1
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 h1
  refine ⟨k + 3 * -m, ?_⟩
  have h2 := conj_pow_three h (-m)
  rw [neg_neg] at h2
  have h3 : Commute (rT ^ k) ((w0 ^ 2) ^ m) :=
    ((commute_w0_rT.pow_left 2).zpow_left m).symm.zpow_left k
  change rT ^ (k + 3 * -m) * t * (rT ^ (k + 3 * -m))⁻¹ = p
  calc _ = rT ^ k * (rT ^ (3 * -m) * t * (rT ^ (3 * -m))⁻¹) * (rT ^ k)⁻¹ := by
        rw [zpow_add, mul_inv_rev]
        simp only [mul_assoc]
    _ = (w0 ^ 2) ^ m * (rT ^ k * t * (rT ^ k)⁻¹) := by
        rw [h2, ← mul_assoc, h3.eq]
        simp only [mul_assoc]
    _ = p := by rw [hm, inv_mul_cancel_right]

lemma proj_rT : proj rT = rho := Units.ext rfl

/-- Given three matrices `a i` permuted cyclically by `ρ`, the conjugates by the powers of `ρ̃` of a
lift of `a 2` are the lifts of the `a i`, each obtained once. -/
theorem bijOn_lifts {a : Fin 3 → GL (Fin 2) ℤ} (ha : ∀ i, rho * a i * rho⁻¹ = a (i + 1))
    (h : t * w0 * t⁻¹ = w0⁻¹) (ht : proj t = a 2) :
    Set.BijOn (fun n : ℤ => rT ^ n * t * (rT ^ n)⁻¹) Set.univ {p | ∃ i, proj p = a i} := by
  have h0 : rho * proj t * rho⁻¹ = a 0 := ht ▸ ha 2
  have hstep : ∀ n : ℕ, ∃ i, rho ^ n * proj t * (rho ^ n)⁻¹ = a i := by
    intro n
    induction n with
    | zero => exact ⟨2, by simpa using ht⟩
    | succ n ih =>
      obtain ⟨i, hi⟩ := ih
      refine ⟨i + 1, ?_⟩
      rw [← ha, ← hi, pow_succ', mul_inv_rev]
      simp only [mul_assoc]
  refine ⟨fun n _ => ?_, (conj_injective h).injOn, fun p ⟨i, hi⟩ => ?_⟩
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, rho ^ n = rho ^ k := by
      refine ⟨(n % 6).toNat, ?_⟩
      rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))]
      conv_lhs => rw [← Int.emod_add_mul_ediv n 6, zpow_add, zpow_mul]
      rw [show rho ^ (6 : ℤ) = 1 from rho_relations.2.2.2.1, one_zpow, mul_one]
    obtain ⟨i, hi⟩ := hstep k
    refine ⟨i, ?_⟩
    rw [map_mul, map_mul, map_inv, map_zpow, proj_rT, hk, hi]
  · rw [Set.image_univ]
    have h1 : rho * a 0 * rho⁻¹ = a 1 := ha 0
    fin_cases i
    · refine mem_range_conj h p 1 (hi.trans ?_)
      rw [zpow_one, map_mul, map_mul, map_inv, proj_rT]
      exact h0.symm
    · refine mem_range_conj h p 2 (hi.trans ?_)
      rw [map_mul, map_mul, map_inv, map_zpow, proj_rT]
      refine h1.symm.trans ?_
      rw [← h0, zpow_two, mul_inv_rev]
      simp only [mul_assoc]
    · refine mem_range_conj h p 0 (hi.trans ?_)
      rw [zpow_zero, one_mul, inv_one, mul_one]
      exact ht.symm

/-- P. 32: the family of the `ρ̃ⁿ(τ̃'_∞)`, `n ∈ ℤ`, runs through the lifts of `τ'_∞, τ'₀, τ'₁`,
each being obtained once. -/
@[montpellier "144, 32"]
theorem bijOn_lifts_tau' : Set.BijOn (fun n : ℤ => rT ^ n * tT * (rT ^ n)⁻¹) Set.univ
    {p | ∃ i, proj p = tau' i} :=
  bijOn_lifts (fun i => (tau'_relations i).2.1) tT_w0 (Units.ext rfl)

/-- P. 32: the same for `τ_∞, τ₀, τ₁`, the lift of `τ_∞` being `σ̃τ̃'_∞`. -/
@[montpellier "144, 32"]
theorem bijOn_lifts_tau : Set.BijOn (fun n : ℤ => rT ^ n * (sT * tT) * (rT ^ n)⁻¹) Set.univ
    {p | ∃ i, proj p = tau i} := by
  refine bijOn_lifts (fun i => (tau_relations i).2.1) ?_ (Units.ext (by decide +kernel))
  rw [mul_inv_rev, show sT * tT * w0 * (tT⁻¹ * sT⁻¹) = sT * (tT * w0 * tT⁻¹) * sT⁻¹ by
    simp only [mul_assoc], tT_w0]
  change sT * (sT ^ 2)⁻¹ * sT⁻¹ = (sT ^ 2)⁻¹
  group

end Lifts

/-! ### The automorphisms of the free group on `ũ`, `ṽ` -/

/-- The free group on `ũ`, `ṽ`. -/
abbrev F₂ : Type := FreeGroup (Fin 2)

/-- `ũ`. -/
def uF : F₂ := .of 0

/-- `ṽ`. -/
def vF : F₂ := .of 1

/-- An involutive automorphism of the free group given by the images of `ũ` and `ṽ`. -/
def involF (a b : F₂) (ha : FreeGroup.lift ![a, b] a = uF) (hb : FreeGroup.lift ![a, b] b = vF) :
    MulAut F₂ :=
  have h : (FreeGroup.lift ![a, b]).comp (FreeGroup.lift ![a, b]) = MonoidHom.id F₂ := by
    refine FreeGroup.ext_hom _ _ fun i => ?_
    fin_cases i
    · change FreeGroup.lift ![a, b] (FreeGroup.lift ![a, b] (.of 0)) = .of 0
      rw [FreeGroup.lift_apply_of]
      exact ha
    · change FreeGroup.lift ![a, b] (FreeGroup.lift ![a, b] (.of 1)) = .of 1
      rw [FreeGroup.lift_apply_of]
      exact hb
  MonoidHom.toMulEquiv _ _ h h

/-- P. 32: `Γ̃₀(ũ) = ṽ`, `Γ̃₀(ṽ) = ũ`; `Γ̃₁(ũ) = ũ⁻¹`, `Γ̃₁(ṽ) = ũṽ`; `Γ̃_∞(ũ) = ũ⁻¹`,
`Γ̃_∞(ṽ) = ũṽũ⁻¹`. -/
@[montpellier "144, 32"]
def gamF : Fin 3 → MulAut F₂ :=
  ![involF vF uF (by decide) (by decide), involF uF⁻¹ (uF * vF) (by decide) (by decide),
    involF uF⁻¹ (uF * vF * uF⁻¹) (by decide) (by decide)]

/-- `ρ̃ = Γ̃₀Γ̃₁`. -/
def rhoF : MulAut F₂ := gamF 0 * gamF 1

/-- `σ̃ = Γ̃_∞Γ̃₀`. -/
def sigF : MulAut F₂ := gamF 2 * gamF 0

/-- `ε̃₀ = σ̃ρ̃` (p. 31). -/
def epsF₀ : MulAut F₂ := sigF * rhoF

/-- `ε̃₁ = ρ̃σ̃` (p. 31). -/
def epsF₁ : MulAut F₂ := rhoF * sigF

lemma autF_ext {f g : MulAut F₂} (hu : f uF = g uF) (hv : f vF = g vF) : f = g := by
  have h : f.toMonoidHom = g.toMonoidHom := by
    refine FreeGroup.ext_hom _ _ fun i => ?_
    fin_cases i
    · exact hu
    · exact hv
  exact MulEquiv.ext fun x => DFunLike.congr_fun h x

/-- P. 32: `ρ̃(ũ) = ṽ⁻¹`, `ρ̃(ṽ) = ṽũ`. -/
@[montpellier "144, 32"]
theorem rhoF_apply : rhoF uF = vF⁻¹ ∧ rhoF vF = vF * uF := by decide

/-- P. 32: `σ̃(ũ) = ũṽũ⁻¹`, `σ̃(ṽ) = ũ⁻¹`. -/
@[montpellier "144, 32"]
theorem sigF_apply : sigF uF = uF * vF * uF⁻¹ ∧ sigF vF = uF⁻¹ := by decide

/-- P. 32: `ε̃₀(ũ) = ũ`, `ε̃₀(ṽ) = ṽũ⁻¹`. -/
@[montpellier "144, 32"]
theorem epsF₀_apply : epsF₀ uF = uF ∧ epsF₀ vF = vF * uF⁻¹ := by decide

/-- P. 32: `ε̃₁(ũ) = ũṽ`, `ε̃₁(ṽ) = ṽ`. -/
@[montpellier "144, 32"]
theorem epsF₁_apply : epsF₁ uF = uF * vF ∧ epsF₁ vF = vF := by decide

/-- The relations of p. 31 for these automorphisms: `Γ̃_i² = 1`, `ρ̃³σ̃² = 1`,
`ε̃₀ε̃₁ε̃₀ = ε̃₁ε̃₀ε̃₁`, `Γ̃₀(ε̃₀) = ε̃₁⁻¹`. -/
theorem autF_relations : (∀ i, gamF i ^ 2 = 1) ∧ rhoF ^ 3 * sigF ^ 2 = 1 ∧
    epsF₀ * epsF₁ * epsF₀ = epsF₁ * epsF₀ * epsF₁ ∧ gamF 0 * epsF₀ * gamF 0 = epsF₁⁻¹ := by
  refine ⟨fun i => ?_, autF_ext (by decide) (by decide), autF_ext (by decide) (by decide),
    autF_ext (by decide) (by decide)⟩
  fin_cases i <;> exact autF_ext (by decide) (by decide)

/-- `ℓ'₀ = σ̃⁴` acts by the inner automorphism of the commutator `[ũ, ṽ] = ũṽũ⁻¹ṽ⁻¹`. -/
theorem sigF_pow_four : sigF ^ 4 = MulAut.conj (uF * vF * uF⁻¹ * vF⁻¹) :=
  autF_ext (by decide) (by decide)

/-- The action of `GL(2, ℤ)~` on the free group on `ũ`, `ṽ` defined by the formulas of p. 32. -/
def actF : GLt →* MulAut F₂ :=
  (PresentedGroup.toGroup (rels := rels34) (f := gamF) (by
    obtain ⟨h1, h2, -⟩ := autF_relations
    rintro _ (rfl | rfl | rfl | rfl)
    · simpa using h1 0
    · simpa using h1 1
    · simpa using h1 2
    · simpa [rhoF, sigF] using h2)).comp glPresentation34.symm.toMonoidHom

/-- The generators act by the automorphisms of the page. -/
theorem actF_apply : actF tT = gamF 0 ∧ actF rT = rhoF ∧ actF sT = sigF := by
  obtain ⟨h0, h1, h2⟩ := glPresentation34_apply
  have k : ∀ i, actF (glPresentation34 (PresentedGroup.of i)) = gamF i := by
    intro i
    rw [actF, MonoidHom.comp_apply]
    refine (congrArg _ (glPresentation34.symm_apply_apply _)).trans ?_
    exact PresentedGroup.toGroup.of ..
  have e0 : actF tT = gamF 0 := h0 ▸ k 0
  have e1 : actF (tT * rT) = gamF 1 := h1 ▸ k 1
  have e2 : actF (sT * tT) = gamF 2 := h2 ▸ k 2
  have s : gamF 0 * gamF 0 = 1 := by rw [← sq, autF_relations.1]
  rw [map_mul, e0] at e1 e2
  refine ⟨e0, ?_, ?_⟩
  · rw [rhoF, ← e1, ← mul_assoc, s, one_mul]
  · rw [sigF, ← e2, mul_assoc, s, mul_one]

end Grothendieck.Folder144
