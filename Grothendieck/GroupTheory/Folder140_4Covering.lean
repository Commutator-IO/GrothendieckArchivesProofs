/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.GroupTheory.Folder140_1Extensions
import Grothendieck.Attr

/-!
# Folder 140-4, pages 227 to 236: `SL(2, ℤ)~`, `GL(2, ℤ)~` and their presentations

The group `GL(2, ℤ)` acts on the circle of the half-lines of `ℝ² = ℂ`; `GL(2, ℤ)~` is the group of
the pairs of a matrix and a lift of its action to the universal covering `ℝ` of the circle,
`t ↦ exp(2iπt)`, and `SL(2, ℤ)~` the inverse image of `SL(2, ℤ)`. This is the definition of the
folder, (4) of page 225, applied on page 228 to the real matrices of determinant `±1` and
restricted on page 230 to `GL(2, ℤ)`; here it is written for integral matrices only, without the
topology of the real group.

By (29) and (30) of page 235, `ρ = r₀r₁ = (0, 1; −1, 1)` and `σ = r_∞r₀ = (0, −1; 1, 0)`, inverse
to `rhoZ` and `sigmaZ` of `Folder140_1Modular`, and `τ′ = r₀ = (0, 1; 1, 0)`. The lifts are
`σ̃ : t ↦ t + 1/4`, `ω₀ = σ̃² : t ↦ t + 1/2`, `τ̃′ : t ↦ 1/4 − t`, and the lift `ρ̃` of `ρ` with
`ρ̃³ = ω₀⁻¹`.

## Main results

* `ker_proj`, `proj_surjective`: the extension `1 → ℤω₀² → GL(2, ℤ)~ → GL(2, ℤ) → 1` (page 230);
* `relations_20` (page 231), `relations_24` (page 233): the relations between `ρ̃`, `σ̃`, `τ̃′`;
* `eq_of_relations_20`, `torsor_17` (page 231): `ρ̃` and `σ̃` are determined by (20), and the
  systems of lifts with (17), `ρ̃³ = σ̃⁻²`, are a torsor under `ℤ`;
* `slPresentation25` (page 233): `SL(2, ℤ)~ = ⟨ρ̃, σ̃ ∣ ρ̃³σ̃² = 1⟩`;
* `glPresentation28` (page 234): `GL(2, ℤ)~ = ⟨ρ̃, σ̃, τ̃′ ∣ τ̃′² = ρ̃³σ̃² = 1, τ̃′(ρ̃) = ρ̃⁻¹,
  τ̃′(σ̃) = σ̃⁻¹⟩`;
* `glAmalg`, `glAmalg_apply`, `factor_injective` (page 235): `GL(2, ℤ)~ ≃ D_{ρ̃} *_{D_{ω₀}} D_{σ̃}`,
  a sum of infinite dihedral groups;
* `glPresentation34`, `glPresentation34_apply`, `proj_generators` (pages 235, 236): the
  presentation by the involutions `r̃₀, r̃₁, r̃_∞`, `r̃₀² = r̃₁² = r̃_∞² = (r̃₀r̃₁)³(r̃_∞r̃₀)² = 1`.

## Not in this file

The group `SL(2, ℝ)~`, its topology and its simple connectedness (page 228) are in
`Folder140_4RealCovering`; the inverse images of the finite subgroups (pages 229 and 230), and the
comparison of the groups of this file with the inverse images of `GL(2, ℤ)` and `SL(2, ℤ)`, in
`Folder140_4RealExtensions`. The special Teichmüller group of type `(1, 1)`, which page 238
identifies with `GL(2, ℤ)~`, is not formalised.

The pages were located through the transcription of KokunoYumeto/grothendieck-longue-marche
(edition 18, AI-produced, checked by no person) and read on the Montpellier facsimile; page numbers
are ours (the archivists').

## References

* A. Grothendieck, cote 140-4, pp. 225, 227, 228, 230–236, 238;
  `docs/review/folder-140-inventory.md`
-/

@[expose] public noncomputable section

namespace Grothendieck.Folder140_4Covering

open Folder140_1Modular Folder140_1Extensions
open Matrix (SpecialLinearGroup)
open scoped MatrixGroups

/-! ## The lifts of the action on the circle -/

/-- The covering `t ↦ exp(2iπt)` of the circle, (11) of page 228. -/
@[montpellier "140-4, 228"]
def e (t : ℝ) : ℂ := Complex.exp (2 * Real.pi * t * Complex.I)

lemma e_add (s t : ℝ) : e (s + t) = e s * e t := by
  rw [e, e, e, ← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma norm_e (t : ℝ) : ‖e t‖ = 1 := by
  rw [e, show (2 * Real.pi * t * Complex.I : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

lemma continuous_e : Continuous e := by
  unfold e
  fun_prop

lemma e_ne_zero (t : ℝ) : e t ≠ 0 := Complex.exp_ne_zero _

lemma e_half : e (1 / 2) = -1 := by
  rw [e, show (2 * Real.pi * ((1 / 2 : ℝ) : ℂ) * Complex.I : ℂ) = Real.pi * Complex.I by
    push_cast; ring]
  exact Complex.exp_pi_mul_I

lemma e_quarter : e (1 / 4) = Complex.I := by
  rw [e, show (2 * Real.pi * ((1 / 4 : ℝ) : ℂ) * Complex.I : ℂ) = Real.pi / 2 * Complex.I by
    push_cast; ring]
  exact Complex.exp_pi_div_two_mul_I

lemma e_eq_iff (s t : ℝ) : e s = e t ↔ ∃ n : ℤ, s = t + n := by
  rw [e, e, Complex.exp_eq_exp_iff_exists_int]
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
  refine exists_congr fun n => ⟨fun h => ?_, fun h => ?_⟩
  · have h2 : (2 * Real.pi * Complex.I : ℂ) * s = 2 * Real.pi * Complex.I * (t + n) := by
      linear_combination h
    exact_mod_cast mul_left_cancel₀ hpi h2
  · rw [h]
    push_cast
    ring

/-- The linear action of a matrix on `ℂ ≃ ℝ²`. -/
def lin (A : Matrix (Fin 2) (Fin 2) ℤ) (z : ℂ) : ℂ :=
  ⟨A 0 0 * z.re + A 0 1 * z.im, A 1 0 * z.re + A 1 1 * z.im⟩

lemma lin_one (z : ℂ) : lin 1 z = z := by simp [lin]

lemma lin_neg_one (z : ℂ) : lin (-1) z = -z := by simp [lin, Complex.ext_iff]

lemma lin_mul (A B : Matrix (Fin 2) (Fin 2) ℤ) (z : ℂ) : lin (A * B) z = lin A (lin B z) := by
  apply Complex.ext <;> simp only [lin, Matrix.mul_apply, Fin.sum_univ_two] <;> push_cast <;> ring

lemma lin_smul (A : Matrix (Fin 2) (Fin 2) ℤ) (c : ℝ) (z : ℂ) :
    lin A (c * z) = c * lin A z := by
  apply Complex.ext <;>
    simp only [lin, Complex.re_ofReal_mul, Complex.im_ofReal_mul] <;> ring

/-- `f` is a lift to `ℝ` of the action of the matrix `A` on the circle of the half-lines, that is
`A(exp 2iπt) ∈ ℝ₊* exp 2iπf(t)`: (10)–(12) of pages 227 and 228. -/
@[montpellier "140-4, 227, 228"]
def IsLift (A : Matrix (Fin 2) (Fin 2) ℤ) (f : ℝ → ℝ) : Prop :=
  ∀ t, ∃ c : ℝ, 0 < c ∧ lin A (e t) = c * e (f t)

lemma IsLift.comp {A B : Matrix (Fin 2) (Fin 2) ℤ} {f g : ℝ → ℝ} (hA : IsLift A f)
    (hB : IsLift B g) : IsLift (A * B) (f ∘ g) := by
  intro t
  obtain ⟨c, hc, h⟩ := hB t
  obtain ⟨d, hd, h'⟩ := hA (g t)
  refine ⟨c * d, mul_pos hc hd, ?_⟩
  rw [lin_mul, h, lin_smul, h', Function.comp_apply]
  push_cast
  ring

lemma ofReal_mul_e_inj {c : ℝ} (hc : 0 < c) {s t : ℝ} (h : e s = c * e t) : e s = e t := by
  have h2 := congrArg norm h
  rw [norm_mul, norm_e, norm_e, mul_one, Complex.norm_real, Real.norm_of_nonneg hc.le] at h2
  rw [h, ← h2, Complex.ofReal_one, one_mul]

lemma isLift_one_iff (f : ℝ → ℝ) : IsLift 1 f ↔ ∀ t, ∃ n : ℤ, f t = t + n := by
  refine forall_congr' fun t => ?_
  rw [lin_one, ← e_eq_iff]
  constructor
  · rintro ⟨c, hc, h⟩
    exact (ofReal_mul_e_inj hc h).symm
  · intro h
    exact ⟨1, one_pos, by rw [h, Complex.ofReal_one, one_mul]⟩

/-- A continuous lift of the identity is a translation by an integer. -/
lemma lift_one {f : ℝ → ℝ} (hf : Continuous f) (h : IsLift 1 f) : ∃ n : ℤ, ∀ t, f t = t + n := by
  choose n hn using (isLift_one_iff f).1 h
  have hc : Continuous n := by
    rw [Int.isClosedEmbedding_coe_real.isEmbedding.continuous_iff]
    have : (fun k : ℤ => (k : ℝ)) ∘ n = fun t => f t - t := by
      ext t
      simp [hn t]
    rw [this]
    exact hf.sub continuous_id
  exact ⟨n 0, fun t => by rw [hn t, hc.isConst_of_preconnectedSpace t 0]⟩

/-! ## The group `GL(2, ℤ)~` -/

/-- `GL(2, ℤ)~`, the inverse image of `GL(2, ℤ)` in the group of the pairs of a matrix and a lift
of its action on the circle to the universal covering `ℝ`. -/
@[montpellier "140-4, 230"]
def GLt : Subgroup (GL (Fin 2) ℤ × (ℝ ≃ₜ ℝ)) where
  carrier := {p | IsLift p.1 p.2}
  one_mem' := (isLift_one_iff _).2 fun t => ⟨0, by simp⟩
  mul_mem' := fun ha hb => ha.comp hb
  inv_mem' := by
    rintro ⟨u, f⟩ h t
    obtain ⟨c, hc, h'⟩ := h (f.symm t)
    refine ⟨c⁻¹, inv_pos.2 hc, ?_⟩
    rw [Homeomorph.apply_symm_apply] at h'
    have h2 : lin (u⁻¹ : GL (Fin 2) ℤ) (lin u (e (f.symm t))) = e (f.symm t) := by
      rw [← lin_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, lin_one]
    rw [h', lin_smul] at h2
    change lin (u⁻¹ : GL (Fin 2) ℤ) (e t) = _ * e (f.symm t)
    rw [← h2, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hc.ne', Complex.ofReal_one,
      one_mul]

/-- The projection `GL(2, ℤ)~ → GL(2, ℤ)`. -/
@[montpellier "140-4, 230"]
def proj : GLt →* GL (Fin 2) ℤ := (MonoidHom.fst _ _).comp GLt.subtype

/-- `SL(2, ℤ)~`, the inverse image of `SL(2, ℤ)`; page 228 has the real group, (14), and page 231
the group `SL(2, ℤ)~`. -/
@[montpellier "140-4, 228, 231"]
def SLt : Subgroup GLt := (Matrix.GeneralLinearGroup.det.comp proj).ker

lemma glt_ext {p q : GLt} (h1 : proj p = proj q) (h2 : ∀ t, p.val.2 t = q.val.2 t) : p = q :=
  Subtype.ext (Prod.ext h1 (Homeomorph.ext h2))

/-- `σ = r_∞r₀`, by (29) and (30) of page 235. -/
def sGL : GL (Fin 2) ℤ := ⟨!![0, -1; 1, 0], !![0, 1; -1, 0], by decide, by decide⟩

/-- `ρ = r₀r₁`, by (29) and (30) of page 235. -/
def rGL : GL (Fin 2) ℤ := ⟨!![0, 1; -1, 1], !![1, -1; 1, 0], by decide, by decide⟩

/-- `τ′ = r₀`, (29) of page 235. -/
def tGL : GL (Fin 2) ℤ := ⟨!![0, 1; 1, 0], !![0, 1; 1, 0], by decide, by decide⟩

/-- `σ̃`, the lift `t ↦ t + 1/4` of `σ`. -/
def sT : GLt := ⟨(sGL, Homeomorph.addRight (1 / 4)), fun t => ⟨1, one_pos, by
  change lin !![0, -1; 1, 0] (e t) = _ * e (t + 1 / 4)
  rw [e_add, e_quarter]
  simp [lin, Complex.ext_iff]⟩⟩

/-- `τ̃′`, the lift `t ↦ 1/4 − t` of `τ′`, of order 2. In (23) of page 232 the constant is written
over and seems to be `1/8`, which is the fixed point of this lift. -/
def tT : GLt := ⟨(tGL, Homeomorph.subLeft (1 / 4)), fun t => ⟨1, one_pos, by
  change lin !![0, 1; 1, 0] (e t) = _ * e (1 / 4 - t)
  have h : e (-t) = (starRingEnd ℂ) (e t) := by
    rw [e, e, ← Complex.exp_conj]
    congr 1
    rw [show (2 * Real.pi * t * Complex.I : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I by
      push_cast; ring, map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring
  rw [sub_eq_add_neg, e_add, e_quarter, h]
  simp [lin, Complex.ext_iff]⟩⟩

/-! ### The lift of `ρ` -/

/-- The variation of the argument under `ρ`. -/
def theta (t : ℝ) : ℝ := (lin !![0, 1; -1, 1] (e t) * (starRingEnd ℂ) (e t)).arg

lemma theta_im (t : ℝ) : (lin !![0, 1; -1, 1] (e t) * (starRingEnd ℂ) (e t)).im < 0 := by
  have h : (e t).re * (e t).re + (e t).im * (e t).im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, norm_e, one_pow]
  simp [lin]
  nlinarith [sq_nonneg ((e t).re - (e t).im)]

lemma continuous_theta : Continuous theta := by
  rw [continuous_iff_continuousAt]
  intro t
  have hs : lin !![0, 1; -1, 1] (e t) * (starRingEnd ℂ) (e t) ∈ Complex.slitPlane :=
    .inr (theta_im t).ne
  refine (Complex.continuousAt_arg hs).comp (f := fun t =>
    lin !![0, 1; -1, 1] (e t) * (starRingEnd ℂ) (e t)) (Continuous.continuousAt ?_)
  refine Continuous.mul ?_ (Complex.continuous_conj.comp continuous_e)
  have h : lin !![0, 1; -1, 1] = fun z : ℂ => (z.im : ℂ) + (-z.re + z.im : ℝ) * Complex.I := by
    ext z
    simp [lin, Complex.ext_iff]
  rw [h]
  have hc := continuous_e
  fun_prop

lemma theta_neg (t : ℝ) : theta t < 0 := Complex.arg_neg_iff.2 (theta_im t)

lemma neg_pi_lt_theta (t : ℝ) : -Real.pi < theta t := Complex.neg_pi_lt_arg _

/-- The function `ρ̃`, before it is known to be a homeomorphism. -/
def rFun (t : ℝ) : ℝ := t + theta t / (2 * Real.pi)

lemma continuous_rFun : Continuous rFun := by
  have := continuous_theta
  unfold rFun
  fun_prop

lemma isLift_rFun : IsLift !![0, 1; -1, 1] rFun := by
  intro t
  set v := lin !![0, 1; -1, 1] (e t) * (starRingEnd ℂ) (e t) with hv
  have hv0 : v ≠ 0 := fun h => (theta_im t).ne (by rw [← hv, h]; rfl)
  refine ⟨‖v‖, norm_pos_iff.2 hv0, ?_⟩
  have h1 : e (theta t / (2 * Real.pi)) = Complex.exp (theta t * Complex.I) := by
    rw [e]
    congr 1
    have : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    push_cast
    field_simp
  have h2 : (starRingEnd ℂ) (e t) * e t = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_e]
    simp
  rw [rFun, add_comm, e_add, h1, ← mul_assoc, theta, ← hv, Complex.norm_mul_exp_arg_mul_I, hv,
    mul_assoc, h2, mul_one]

lemma rFun_three (t : ℝ) : rFun (rFun (rFun t)) = t - 1 / 2 := by
  have h := (isLift_rFun.comp (isLift_rFun.comp isLift_rFun)) t
  rw [show (!![0, 1; -1, 1] * (!![0, 1; -1, 1] * !![0, 1; -1, 1]) :
    Matrix (Fin 2) (Fin 2) ℤ) = -1 by decide, lin_neg_one] at h
  obtain ⟨c, hc, h⟩ := h
  have h1 : -e t = e (t - 1 / 2) := by
    have h3 := e_add (t - 1 / 2) (1 / 2)
    rw [sub_add_cancel, e_half] at h3
    rw [h3]
    ring
  rw [h1] at h
  obtain ⟨n, hn⟩ := (e_eq_iff _ _).1 (ofReal_mul_e_inj hc h)
  simp only [Function.comp_apply] at hn
  have hpi := Real.pi_pos
  have bound : ∀ s, rFun s < s ∧ s - 1 / 2 < rFun s := by
    intro s
    have h1 := theta_neg s
    have h2 := neg_pi_lt_theta s
    constructor
    · have : theta s / (2 * Real.pi) < 0 := div_neg_of_neg_of_pos h1 (by positivity)
      rw [rFun]
      linarith
    · have : -(1 / 2) < theta s / (2 * Real.pi) := by
        rw [lt_div_iff₀ (by positivity)]
        linarith
      rw [rFun]
      linarith
  have b1 := bound t
  have b2 := bound (rFun t)
  have b3 := bound (rFun (rFun t))
  have hn1 : (n : ℝ) < 1 := by linarith [b1.1, b1.2, b2.1, b2.2, b3.1, b3.2]
  have hn2 : (-1 : ℝ) < n := by linarith [b1.1, b1.2, b2.1, b2.2, b3.1, b3.2]
  have : n = 0 := by
    have h1 : n < 1 := by exact_mod_cast hn1
    have h2 : -1 < n := by exact_mod_cast hn2
    omega
  rw [this] at hn
  simpa using hn.symm

lemma rFun_sub_half (t : ℝ) : rFun (t - 1 / 2) = rFun t - 1 / 2 := by
  rw [← rFun_three, rFun_three (rFun t)]

/-- `ρ̃` as a homeomorphism of `ℝ`. -/
def rHomeo : ℝ ≃ₜ ℝ where
  toFun := rFun
  invFun t := rFun (rFun (t + 1 / 2))
  left_inv t := by
    have h := rFun_sub_half (t + 1 / 2)
    rw [add_sub_cancel_right] at h
    change rFun (rFun (rFun t + 1 / 2)) = t
    rw [h, sub_add_cancel, rFun_three, add_sub_cancel_right]
  right_inv t := by
    change rFun (rFun (rFun (t + 1 / 2))) = t
    rw [rFun_three, add_sub_cancel_right]
  continuous_toFun := continuous_rFun
  continuous_invFun := continuous_rFun.comp (continuous_rFun.comp (by fun_prop))

/-- `ρ̃`, the lift of `ρ` with `ρ̃³ = ω₀⁻¹`. -/
def rT : GLt := ⟨(rGL, rHomeo), isLift_rFun⟩

/-- `ω₀`, the lift `t ↦ t + 1/2` of `−1`. -/
def w0 : GLt := sT ^ 2

lemma w0_apply (t : ℝ) : w0.val.2 t = t + 1 / 2 := by
  change (t + 1 / 4) + 1 / 4 = _
  ring

/-- (20) of page 231: `ρ̃³ = ω₀⁻¹`, `σ̃² = ω₀`, for the lifts `rT` and `sT`; the second relation is
here the definition of `ω₀`. By `eq_of_relations_20` these relations determine the lifts. -/
@[montpellier "140-4, 231"]
theorem relations_20 : rT ^ 3 = w0⁻¹ ∧ sT ^ 2 = w0 := by
  refine ⟨eq_inv_of_mul_eq_one_left (glt_ext ?_ fun t => ?_), rfl⟩
  · exact Units.ext (by decide)
  · change rFun (rFun (rFun (w0.val.2 t))) = t
    rw [rFun_three, w0_apply, add_sub_cancel_right]

lemma w0_zpow_apply (k : ℤ) (t : ℝ) : (w0 ^ k).val.2 t = t + k / 2 := by
  have h : ∀ (k : ℕ) (t : ℝ), (w0 ^ k).val.2 t = t + k / 2 := by
    intro k
    induction k with
    | zero => intro t; simp
    | succ k ih =>
      intro t
      rw [pow_succ]
      change (w0 ^ k).val.2 (w0.val.2 t) = _
      rw [ih, w0_apply]
      push_cast
      ring
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · rw [zpow_natCast, h]
    push_cast
    ring
  · rw [zpow_neg, zpow_natCast]
    change (w0 ^ m).val.2.symm t = _
    rw [Homeomorph.symm_apply_eq, h]
    push_cast
    ring

lemma w0_zpow_injective : Function.Injective fun k : ℤ => w0 ^ k := by
  intro k l h
  have h2 := congrArg (fun p : GLt => p.val.2 0) h
  simp only [w0_zpow_apply] at h2
  have h3 : (k : ℝ) = l := by linarith
  exact_mod_cast h3

/-- The kernel of `GL(2, ℤ)~ → GL(2, ℤ)` is generated by `ω₀² : t ↦ t + 1`, (16) of page 230; it is
infinite cyclic by `w0_zpow_injective`. -/
@[montpellier "140-4, 230"]
theorem ker_proj : proj.ker = Subgroup.zpowers (w0 ^ 2) := by
  apply le_antisymm
  · rintro ⟨⟨u, f⟩, hp⟩ (h : u = 1)
    subst h
    obtain ⟨n, hn⟩ := lift_one f.continuous hp
    refine Subgroup.mem_zpowers_iff.2 ⟨n, glt_ext ?_ fun t => ?_⟩
    · rw [map_zpow, map_pow, show proj w0 ^ 2 = 1 from Units.ext (by decide), one_zpow]
      rfl
    · rw [← zpow_natCast, ← zpow_mul, w0_zpow_apply]
      change _ = f t
      rw [hn]
      push_cast
      ring
  · rw [Subgroup.zpowers_le]
    exact Units.ext (by decide)

/-! ### The lifts of `ρ` and `σ` -/

/-- Two elements of `GL(2, ℤ)~` over the same matrix differ by a power of `ω₀′ = ω₀²`. -/
lemma exists_eq_mul_zpow {a b : GLt} (h : proj a = proj b) : ∃ k : ℤ, a = b * w0 ^ (2 * k) := by
  have h1 : b⁻¹ * a ∈ proj.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, h, inv_mul_cancel]
  rw [ker_proj] at h1
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 h1
  exact ⟨k, by rw [zpow_mul, zpow_ofNat, hk, mul_inv_cancel_left]⟩

lemma commute_w0 : Commute rT w0 ∧ Commute sT w0 := by
  constructor
  · rw [← inv_inv w0, ← relations_20.1]
    exact ((Commute.refl rT).pow_right 3).inv_right
  · exact (Commute.refl sT).pow_right 2

lemma lift_pow (k : ℤ) : (rT * w0 ^ (2 * k)) ^ 3 = w0 ^ (6 * k - 1) ∧
    (sT * w0 ^ (2 * k)) ^ 2 = w0 ^ (4 * k + 1) := by
  constructor
  · rw [(commute_w0.1.zpow_right _).mul_pow, relations_20.1, ← zpow_natCast, ← zpow_mul,
      ← zpow_neg_one, ← zpow_add]
    congr 1
    push_cast
    ring
  · rw [(commute_w0.2.zpow_right _).mul_pow, relations_20.2, ← zpow_natCast (w0 ^ (2 * k)),
      ← zpow_mul]
    nth_rewrite 1 [← zpow_one w0]
    rw [← zpow_add]
    congr 1
    push_cast
    ring

/-- Page 231: the lifts `ρ̃` of `ρ` and `σ̃` of `σ` are determined by the relations (20). -/
@[montpellier "140-4, 231"]
theorem eq_of_relations_20 {a b : GLt} (ha : proj a = rGL) (hb : proj b = sGL)
    (h : a ^ 3 = w0⁻¹ ∧ b ^ 2 = w0) : a = rT ∧ b = sT := by
  obtain ⟨k, rfl⟩ := exists_eq_mul_zpow (b := rT) ha
  obtain ⟨l, rfl⟩ := exists_eq_mul_zpow (b := sT) hb
  obtain ⟨h1, h2⟩ := h
  rw [(lift_pow k).1, ← zpow_neg_one] at h1
  rw [(lift_pow l).2] at h2
  have h3 : 6 * k - 1 = -1 := w0_zpow_injective h1
  have h4 : 4 * l + 1 = 1 := w0_zpow_injective (h2.trans (zpow_one w0).symm)
  rw [show k = 0 by omega, show l = 0 by omega]
  simp

/-- Page 231, Corollaire: the systems of lifts of `ρ` and `σ` with (17), `ρ̃³ = σ̃⁻²`, are a torsor
under `ℤ`, by `(ρ̃, σ̃) ↦ (ρ̃ω₀′²ⁿ, σ̃ω₀′⁻³ⁿ)`, `ω₀′ = ω₀²`. In (18) the page has the exponent `3n`
for `σ̃`; see `torsor_18_fails`. -/
@[montpellier "140-4, 231"]
theorem torsor_17 {a b : GLt} (ha : proj a = rGL) (hb : proj b = sGL) :
    a ^ 3 = (b ^ 2)⁻¹ ↔
      ∃! n : ℤ, a = rT * (w0 ^ 2) ^ (2 * n) ∧ b = sT * (w0 ^ 2) ^ (-3 * n) := by
  have hw : ∀ m : ℤ, (w0 ^ 2) ^ m = w0 ^ (2 * m) := fun m => by rw [zpow_mul, zpow_ofNat]
  simp only [hw]
  constructor
  · intro h
    obtain ⟨k, rfl⟩ := exists_eq_mul_zpow (b := rT) ha
    obtain ⟨l, rfl⟩ := exists_eq_mul_zpow (b := sT) hb
    rw [(lift_pow k).1, (lift_pow l).2, ← zpow_neg] at h
    have h1 : 6 * k - 1 = -(4 * l + 1) := w0_zpow_injective h
    refine ⟨-l - k, ⟨by congr 2; omega, by congr 2; omega⟩, ?_⟩
    rintro m ⟨h2, -⟩
    have h3 : 2 * k = 2 * (2 * m) := w0_zpow_injective (mul_left_cancel h2)
    omega
  · rintro ⟨n, ⟨rfl, rfl⟩, -⟩
    rw [(lift_pow _).1, (lift_pow _).2, ← zpow_neg]
    congr 1
    ring

/-- With (17) of page 231, `ρ̃³ = σ̃⁻²`, the operation (18) as written there,
`(ρ̃, σ̃) ↦ (ρ̃ω₀′²ⁿ, σ̃ω₀′³ⁿ)`, does not keep the relation, unless `n = 0`; with `−3n` it does
(`torsor_17`). -/
@[montpellier "140-4, 231"]
theorem torsor_18_fails {n : ℤ} (hn : n ≠ 0) :
    (rT * (w0 ^ 2) ^ (2 * n)) ^ 3 ≠ ((sT * (w0 ^ 2) ^ (3 * n)) ^ 2)⁻¹ := by
  have hw : ∀ m : ℤ, (w0 ^ 2) ^ m = w0 ^ (2 * m) := fun m => by rw [zpow_mul, zpow_ofNat]
  rw [hw, hw, (lift_pow _).1, (lift_pow _).2, ← zpow_neg]
  intro h
  have h1 : 6 * (2 * n) - 1 = -(4 * (3 * n) + 1) := w0_zpow_injective h
  omega

/-! ## The presentation of `SL(2, ℤ)~` -/

/-- The relator `ρ̃³σ̃²` of (25), page 233. -/
def rels25 : Set (FreeGroup Bool) := {.of false ^ 3 * .of true ^ 2}

/-- The homomorphism from `⟨ρ̃, σ̃ ∣ ρ̃³σ̃² = 1⟩` given by `x`, `y` with `x³y² = 1`. -/
def hom25 {G : Type*} [Group G] (x y : G) (h : x ^ 3 * y ^ 2 = 1) :
    PresentedGroup rels25 →* G := presHom rels25 x y (by rintro _ rfl; simpa using h)

@[simp] lemma hom25_false {G : Type*} [Group G] (x y : G) (h : x ^ 3 * y ^ 2 = 1) :
    hom25 x y h (PresentedGroup.of false) = x := presHom_false ..

@[simp] lemma hom25_true {G : Type*} [Group G] (x y : G) (h : x ^ 3 * y ^ 2 = 1) :
    hom25 x y h (PresentedGroup.of true) = y := presHom_true ..

lemma rel25 : (PresentedGroup.of false : PresentedGroup rels25) ^ 3 *
    PresentedGroup.of true ^ 2 = 1 := by
  have h := pres_rel (R := rels25) rfl
  rw [map_mul, map_pow, map_pow] at h
  exact h

lemma rT_sT : rT ^ 3 * sT ^ 2 = 1 := by
  rw [relations_20.1, relations_20.2, inv_mul_cancel]

/-- The homomorphism from the presented group to `GL(2, ℤ)~`. -/
def phi : PresentedGroup rels25 →* GLt := hom25 rT sT rT_sT

/-- The homomorphism from the presented group to `SL(2, ℤ)`; `ρ` and `σ` are here the inverses of
the matrices `TS`, `S⁻¹` of `Folder140_1Modular`. -/
def psi : PresentedGroup rels25 →* SL(2, ℤ) :=
  hom25 rhoZ⁻¹ sigmaZ⁻¹ (by
    rw [inv_pow, inv_pow, rhoZ_pow_three, sigmaZ_sq]
    simp)

lemma proj_phi : proj.comp phi = SpecialLinearGroup.toGL.comp psi := by
  refine hom_ext_of_closure (closure_of_bool _) ?_ ?_
  · simp only [MonoidHom.comp_apply, phi, psi, hom25_false]
    exact Units.ext (by decide)
  · simp only [MonoidHom.comp_apply, phi, psi, hom25_true]
    exact Units.ext (by decide)

lemma psi_surjective : Function.Surjective psi := by
  rw [← MonoidHom.range_eq_top, eq_top_iff, ← closure_rhoZ_sigmaZ, Subgroup.closure_le]
  rintro x (rfl | rfl)
  · exact ⟨(PresentedGroup.of false)⁻¹, by simp [psi]⟩
  · exact ⟨(PresentedGroup.of true)⁻¹, by simp [psi]⟩

/-- The argument of pages 233 and 234: the kernel of the map to `SL(2, ℤ)/{±1}` is generated by
`ω₀`, on which `phi` is injective. -/
lemma phi_injective : Function.Injective phi := by
  rw [injective_iff_map_eq_one]
  intro x hx
  have h1 : psi x = 1 := SpecialLinearGroup.toGL_injective (by
    have h := DFunLike.congr_fun proj_phi x
    rw [MonoidHom.comp_apply, hx, map_one] at h
    rw [map_one]
    exact h.symm)
  have hcl : Subgroup.closure {(PresentedGroup.of false : PresentedGroup rels25)⁻¹,
      PresentedGroup.of true} = ⊤ := by
    rw [eq_top_iff, ← closure_of_bool, Subgroup.closure_le]
    rintro y (rfl | rfl)
    · exact (Subgroup.inv_mem_iff _).1 (Subgroup.subset_closure (Set.mem_insert _ _))
    · exact Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
  have hrel : (PresentedGroup.of false : PresentedGroup rels25)⁻¹ ^ 3 =
      PresentedGroup.of true ^ 2 := by
    rw [inv_pow]
    exact inv_eq_of_mul_eq_one_right rel25
  have hs : Folder140_4.sigma⁻¹ = Folder140_4.sigma :=
    inv_eq_of_mul_eq_one_left (by rw [← sq, Folder140_4.sigma_sq])
  have h := mem_zpowers_of_map_eq_one hcl hrel (toS03.comp psi) (by simp [psi])
    (by simp [psi, hs]) (x := x) (by rw [MonoidHom.comp_apply, h1, map_one])
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 h
  rw [map_zpow, map_pow, phi, hom25_true, relations_20.2] at hx
  rw [w0_zpow_injective (hx.trans (zpow_zero w0).symm), zpow_zero]

lemma phi_range : phi.range = SLt := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    change Matrix.GeneralLinearGroup.det ((proj.comp phi) x) = 1
    rw [proj_phi]
    exact SpecialLinearGroup.coeToGL_det _
  · intro p hp
    have hd : proj p ∈ Matrix.GeneralLinearGroup.det.ker := hp
    rw [← SpecialLinearGroup.range_toGL_eq_ker_det] at hd
    obtain ⟨g, hg⟩ := hd
    obtain ⟨x, rfl⟩ := psi_surjective g
    have h : p * (phi x)⁻¹ ∈ proj.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, ← hg, mul_inv_eq_one]
      exact (DFunLike.congr_fun proj_phi x).symm
    rw [ker_proj] at h
    have hw : w0 ∈ phi.range := ⟨PresentedGroup.of true ^ 2, by
      rw [map_pow, phi, hom25_true, relations_20.2]⟩
    have h2 := (Subgroup.zpowers_le.2 (pow_mem hw 2)) h
    simpa using mul_mem h2 (⟨x, rfl⟩ : phi x ∈ phi.range)

/-- (25) of page 233: `SL(2, ℤ)~ = ⟨ρ̃, σ̃ ∣ ρ̃³σ̃² = 1⟩`. -/
@[montpellier "140-4, 233"]
def slPresentation25 : PresentedGroup rels25 ≃* SLt :=
  (MonoidHom.ofInjective phi_injective).trans (MulEquiv.subgroupCongr phi_range)

/-- `slPresentation25` sends the generators to `ρ̃` and `σ̃`. -/
theorem slPresentation25_apply :
    (slPresentation25 (PresentedGroup.of false) : GLt) = rT ∧
      (slPresentation25 (PresentedGroup.of true) : GLt) = sT :=
  ⟨hom25_false _ _ rT_sT, hom25_true _ _ rT_sT⟩

/-! ## The presentations of `GL(2, ℤ)~` -/

lemma tT_sq : tT ^ 2 = 1 := by
  rw [sq]
  refine glt_ext (Units.ext (by decide)) fun t => ?_
  change (1 / 4 : ℝ) - (1 / 4 - t) = t
  ring

lemma tT_w0 : tT * w0 * tT⁻¹ = w0⁻¹ := by
  rw [inv_eq_of_mul_eq_one_left ((sq tT).symm.trans tT_sq), eq_inv_iff_mul_eq_one]
  refine glt_ext (Units.ext (by decide)) fun t => ?_
  change (1 / 4 : ℝ) - ((1 / 4 - w0.val.2 t)  + 1 / 4 + 1 / 4) = t
  rw [w0_apply]
  ring

/-- (24) of page 233: `τ̃′(ρ̃) = ρ̃⁻¹`, `τ̃′(σ̃) = σ̃⁻¹`. As on the page, the formulas hold in
`SL(2, ℤ)` and the lifts are fixed by the relations (20). -/
@[montpellier "140-4, 233"]
theorem relations_24 : tT * rT * tT⁻¹ = rT⁻¹ ∧ tT * sT * tT⁻¹ = sT⁻¹ := by
  constructor
  · have h : tT * rT * tT⁻¹ * rT ∈ proj.ker := Units.ext (by decide)
    rw [ker_proj] at h
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 h
    have h1 : tT * rT * tT⁻¹ = (w0 ^ 2) ^ n * rT⁻¹ := by rw [hn, mul_inv_cancel_right]
    have hr : w0⁻¹ = rT ^ 3 := relations_20.1.symm
    have hc : Commute ((w0 ^ 2) ^ n) rT⁻¹ := by
      have h0 : Commute w0 rT⁻¹ := by
        rw [← inv_inv w0, hr]
        exact (((Commute.refl rT).pow_left 3).inv_left).inv_right
      exact (h0.pow_left 2).zpow_left n
    have h2 := congrArg (· ^ 3) h1
    simp only [conj_pow, hc.mul_pow] at h2
    rw [relations_20.1, inv_pow, relations_20.1, inv_inv] at h2
    have h3 : tT * w0⁻¹ * tT⁻¹ = w0 := by
      rw [← conj_inv, tT_w0, inv_inv]
    rw [h3] at h2
    have h4 : w0 ^ (2 * n * 3) = w0 ^ (0 : ℤ) := by
      have h5 : ((w0 ^ 2) ^ n) ^ 3 = 1 := (mul_eq_right.1 h2.symm)
      rw [zpow_zero, ← h5, zpow_mul, zpow_mul]
      rfl
    have h5 : n = 0 := by
      have := w0_zpow_injective h4
      omega
    rw [h1, h5, zpow_zero, one_mul]
  · rw [inv_eq_of_mul_eq_one_left ((sq tT).symm.trans tT_sq), eq_inv_iff_mul_eq_one]
    refine glt_ext (Units.ext (by decide)) fun t => ?_
    change (1 / 4 : ℝ) - ((1 / 4 - (t + 1 / 4)) + 1 / 4) = t
    ring

/-- The relators of (28), page 234: `τ̃′²`, `ρ̃³σ̃²`, `τ̃′ρ̃τ̃′⁻¹ρ̃`, `τ̃′σ̃τ̃′⁻¹σ̃`; the generators
`0`, `1`, `2` are `ρ̃`, `σ̃`, `τ̃′`. -/
def rels28 : Set (FreeGroup (Fin 3)) :=
  {.of 2 ^ 2, .of 0 ^ 3 * .of 1 ^ 2, .of 2 * .of 0 * (.of 2)⁻¹ * .of 0,
    .of 2 * .of 1 * (.of 2)⁻¹ * .of 1}

/-- The homomorphism given by three elements satisfying the relations (28). -/
def hom28 {G : Type*} [Group G] (x y z : G) (h1 : z ^ 2 = 1) (h2 : x ^ 3 * y ^ 2 = 1)
    (h3 : z * x * z⁻¹ = x⁻¹) (h4 : z * y * z⁻¹ = y⁻¹) : PresentedGroup rels28 →* G :=
  PresentedGroup.toGroup (f := ![x, y, z]) (by
    rintro _ (rfl | rfl | rfl | rfl)
    · simpa using h1
    · simpa using h2
    · simp [h3]
    · simp [h4])

section

variable {G : Type*} [Group G] (x y z : G) (h1 : z ^ 2 = 1) (h2 : x ^ 3 * y ^ 2 = 1)
  (h3 : z * x * z⁻¹ = x⁻¹) (h4 : z * y * z⁻¹ = y⁻¹)

@[simp] lemma hom28_0 : hom28 x y z h1 h2 h3 h4 (PresentedGroup.of 0) = x :=
  PresentedGroup.toGroup.of ..

@[simp] lemma hom28_1 : hom28 x y z h1 h2 h3 h4 (PresentedGroup.of 1) = y :=
  PresentedGroup.toGroup.of ..

@[simp] lemma hom28_2 : hom28 x y z h1 h2 h3 h4 (PresentedGroup.of 2) = z :=
  PresentedGroup.toGroup.of ..

end

lemma rel28 : (PresentedGroup.of 2 : PresentedGroup rels28) ^ 2 = 1 ∧
    (PresentedGroup.of 0 : PresentedGroup rels28) ^ 3 * PresentedGroup.of 1 ^ 2 = 1 ∧
    (PresentedGroup.of 2 : PresentedGroup rels28) * PresentedGroup.of 0 *
      (PresentedGroup.of 2)⁻¹ = (PresentedGroup.of 0)⁻¹ ∧
    (PresentedGroup.of 2 : PresentedGroup rels28) * PresentedGroup.of 1 *
      (PresentedGroup.of 2)⁻¹ = (PresentedGroup.of 1)⁻¹ := by
  have k : ∀ x ∈ rels28, PresentedGroup.mk rels28 x = 1 := fun x hx =>
    PresentedGroup.mk_eq_one_iff.2 (Subgroup.subset_normalClosure hx)
  refine ⟨?_, ?_, eq_inv_of_mul_eq_one_left ?_, eq_inv_of_mul_eq_one_left ?_⟩
  · exact k (.of 2 ^ 2) (by simp [rels28])
  · exact k (.of 0 ^ 3 * .of 1 ^ 2) (by simp [rels28])
  · exact k (.of 2 * .of 0 * (.of 2)⁻¹ * .of 0) (by simp [rels28])
  · exact k (.of 2 * .of 1 * (.of 2)⁻¹ * .of 1) (by simp [rels28])

/-- The homomorphism from the group (28) to `GL(2, ℤ)~`. -/
def phi28 : PresentedGroup rels28 →* GLt :=
  hom28 rT sT tT tT_sq rT_sT relations_24.1 relations_24.2

/-- The homomorphism from the group (25) to the group (28). -/
def j25 : PresentedGroup rels25 →* PresentedGroup rels28 :=
  hom25 (PresentedGroup.of 0) (PresentedGroup.of 1) rel28.2.1

lemma phi28_j25 (x : PresentedGroup rels25) : phi28 (j25 x) = phi x := by
  have h : phi28.comp j25 = phi :=
    hom_ext_of_closure (closure_of_bool _) (by simp [phi28, j25, phi]) (by simp [phi28, j25, phi])
  exact DFunLike.congr_fun h x

/-- The automorphism of the group (25) that inverts the generators. -/
def inv25 : PresentedGroup rels25 →* PresentedGroup rels25 :=
  hom25 (PresentedGroup.of false)⁻¹ (PresentedGroup.of true)⁻¹ (by
    rw [inv_pow, inv_pow, inv_eq_of_mul_eq_one_right rel25, mul_inv_cancel])

lemma t_mul_j25 (x : PresentedGroup rels25) :
    PresentedGroup.of 2 * j25 x = j25 (inv25 x) * PresentedGroup.of 2 := by
  have h : (MulAut.conj (PresentedGroup.of 2 : PresentedGroup rels28)).toMonoidHom.comp j25 =
      j25.comp inv25 := by
    refine hom_ext_of_closure (closure_of_bool _) ?_ ?_
    · simp only [MonoidHom.comp_apply, j25, inv25, hom25_false, map_inv]
      exact rel28.2.2.1
    · simp only [MonoidHom.comp_apply, j25, inv25, hom25_true, map_inv]
      exact rel28.2.2.2
  exact mul_inv_eq_iff_eq_mul.1 (DFunLike.congr_fun h x)

lemma exists_j25 (x : PresentedGroup rels28) :
    ∃ y, x = j25 y ∨ x = j25 y * PresentedGroup.of 2 := by
  have ht : (PresentedGroup.of 2 : PresentedGroup rels28) * PresentedGroup.of 2 = 1 := by
    rw [← sq, rel28.1]
  let P : PresentedGroup rels28 → Prop := fun x => ∃ y, x = j25 y ∨ x = j25 y * PresentedGroup.of 2
  have hj : ∀ a x, P x → P (j25 a * x) := by
    rintro a x ⟨y, rfl | rfl⟩
    · exact ⟨a * y, .inl (map_mul _ _ _).symm⟩
    · exact ⟨a * y, .inr (by rw [map_mul, mul_assoc])⟩
  have h2 : ∀ x, P x → P (PresentedGroup.of 2 * x) := by
    rintro x ⟨y, rfl | rfl⟩
    · exact ⟨inv25 y, .inr (t_mul_j25 y)⟩
    · exact ⟨inv25 y, .inl (by rw [← mul_assoc, t_mul_j25, mul_assoc, ht, mul_one])⟩
  have e0 : (PresentedGroup.of 0 : PresentedGroup rels28) = j25 (PresentedGroup.of false) :=
    (hom25_false ..).symm
  have e1 : (PresentedGroup.of 1 : PresentedGroup rels28) = j25 (PresentedGroup.of true) :=
    (hom25_true ..).symm
  have hx : x ∈ Subgroup.closure (Set.range PresentedGroup.of) :=
    PresentedGroup.closure_range_of rels28 ▸ trivial
  change P x
  induction hx using Subgroup.closure_induction_left with
  | one => exact ⟨1, .inl (map_one _).symm⟩
  | mul_left g hg z _ ih =>
    obtain ⟨i, rfl⟩ := hg
    fin_cases i
    · exact e0 ▸ hj _ _ ih
    · exact e1 ▸ hj _ _ ih
    · exact h2 _ ih
  | inv_mul_cancel g hg z _ ih =>
    obtain ⟨i, rfl⟩ := hg
    fin_cases i
    · change P ((PresentedGroup.of 0)⁻¹ * z)
      rw [e0, ← map_inv]
      exact hj _ _ ih
    · change P ((PresentedGroup.of 1)⁻¹ * z)
      rw [e1, ← map_inv]
      exact hj _ _ ih
    · change P ((PresentedGroup.of 2)⁻¹ * z)
      rw [inv_eq_of_mul_eq_one_left ht]
      exact h2 _ ih

lemma det_phi (y : PresentedGroup rels25) :
    Matrix.GeneralLinearGroup.det (proj (phi y)) = 1 := by
  have h : phi y ∈ SLt := phi_range ▸ ⟨y, rfl⟩
  exact h

lemma det_tT : Matrix.GeneralLinearGroup.det (proj tT) = -1 := by decide

lemma phi28_bijective : Function.Bijective phi28 := by
  constructor
  · rw [injective_iff_map_eq_one]
    intro x hx
    obtain ⟨y, rfl | rfl⟩ := exists_j25 x
    · rw [phi28_j25] at hx
      rw [phi_injective (hx.trans (map_one phi).symm), map_one]
    · rw [map_mul, phi28_j25, phi28, hom28_2] at hx
      have h := congrArg (fun p => Matrix.GeneralLinearGroup.det (proj p)) hx
      simp only [map_mul, det_phi, det_tT, map_one, one_mul] at h
      exact absurd h (by decide)
  · intro p
    have hr : ∀ p ∈ SLt, ∃ x, phi28 x = p := by
      intro p hp
      rw [← phi_range] at hp
      obtain ⟨y, rfl⟩ := hp
      exact ⟨j25 y, phi28_j25 y⟩
    rcases Int.units_eq_one_or (Matrix.GeneralLinearGroup.det (proj p)) with h | h
    · exact hr p h
    · obtain ⟨x, hx⟩ := hr (p * tT) (by
        change Matrix.GeneralLinearGroup.det (proj (p * tT)) = 1
        rw [map_mul, map_mul, h, det_tT]
        decide)
      refine ⟨x * PresentedGroup.of 2, ?_⟩
      rw [map_mul, hx, phi28, hom28_2, mul_assoc, ← sq, tT_sq, mul_one]

/-- (28) of page 234, Corollaire 1: `GL(2, ℤ)~ = ⟨ρ̃, σ̃, τ̃′ ∣ τ̃′² = ρ̃³σ̃² = 1,
τ̃′(ρ̃) = ρ̃⁻¹, τ̃′(σ̃) = σ̃⁻¹⟩`. -/
@[montpellier "140-4, 234"]
def glPresentation28 : PresentedGroup rels28 ≃* GLt := MulEquiv.ofBijective phi28 phi28_bijective

/-- `glPresentation28` sends the generators to `ρ̃`, `σ̃` and `τ̃′`. -/
theorem glPresentation28_apply : glPresentation28 (PresentedGroup.of 0) = rT ∧
    glPresentation28 (PresentedGroup.of 1) = sT ∧ glPresentation28 (PresentedGroup.of 2) = tT :=
  ⟨hom28_0 _ _ _ tT_sq rT_sT relations_24.1 relations_24.2,
    hom28_1 _ _ _ tT_sq rT_sT relations_24.1 relations_24.2,
    hom28_2 _ _ _ tT_sq rT_sT relations_24.1 relations_24.2⟩

/-- `GL(2, ℤ)~ → GL(2, ℤ)` is surjective: with `ker_proj`, the extension (16) of page 230. -/
@[montpellier "140-4, 230"]
theorem proj_surjective : Function.Surjective proj := by
  have hr : ∀ u ∈ (Matrix.GeneralLinearGroup.det (n := Fin 2) (R := ℤ)).ker,
      ∃ p, proj p = u := by
    intro u hu
    rw [← SpecialLinearGroup.range_toGL_eq_ker_det] at hu
    obtain ⟨g, rfl⟩ := hu
    obtain ⟨x, rfl⟩ := psi_surjective g
    exact ⟨phi x, DFunLike.congr_fun proj_phi x⟩
  intro u
  rcases Int.units_eq_one_or (Matrix.GeneralLinearGroup.det u) with h | h
  · exact hr u h
  · obtain ⟨p, hp⟩ := hr (u * proj tT) (by
      rw [MonoidHom.mem_ker, map_mul, h, det_tT]
      decide)
    refine ⟨p * tT, ?_⟩
    rw [map_mul, hp, mul_assoc, ← map_mul, ← sq, tT_sq, map_one, mul_one]

/-! ### Three involutive generators -/

/-- The relators of (34), page 236: `r̃₀²`, `r̃₁²`, `r̃_∞²`, `(r̃₀r̃₁)³(r̃_∞r̃₀)²`; the generators
`0`, `1`, `2` are `r̃₀`, `r̃₁`, `r̃_∞`. -/
def rels34 : Set (FreeGroup (Fin 3)) :=
  {.of 0 ^ 2, .of 1 ^ 2, .of 2 ^ 2, (.of 0 * .of 1) ^ 3 * (.of 2 * .of 0) ^ 2}

lemma rel34 : (∀ i, (PresentedGroup.of i : PresentedGroup rels34) * PresentedGroup.of i = 1) ∧
    ((PresentedGroup.of 0 : PresentedGroup rels34) * PresentedGroup.of 1) ^ 3 *
      (PresentedGroup.of 2 * PresentedGroup.of 0) ^ 2 = 1 := by
  have k : ∀ x ∈ rels34, PresentedGroup.mk rels34 x = 1 := fun x hx =>
    PresentedGroup.mk_eq_one_iff.2 (Subgroup.subset_normalClosure hx)
  refine ⟨fun i => ?_, k ((.of 0 * .of 1) ^ 3 * (.of 2 * .of 0) ^ 2) (by simp [rels34])⟩
  rw [← sq]
  fin_cases i
  · exact k (.of 0 ^ 2) (by simp [rels34])
  · exact k (.of 1 ^ 2) (by simp [rels34])
  · exact k (.of 2 ^ 2) (by simp [rels34])

lemma inv34 (i : Fin 3) :
    (PresentedGroup.of i : PresentedGroup rels34)⁻¹ = PresentedGroup.of i :=
  inv_eq_of_mul_eq_one_left (rel34.1 i)

/-- From (28) to (34): `ρ̃ = r̃₀r̃₁`, `σ̃ = r̃_∞r̃₀`, `τ̃′ = r̃₀`. -/
def to34 : PresentedGroup rels28 →* PresentedGroup rels34 :=
  hom28 (PresentedGroup.of 0 * PresentedGroup.of 1) (PresentedGroup.of 2 * PresentedGroup.of 0)
    (PresentedGroup.of 0) (by rw [sq, rel34.1]) rel34.2
    (by rw [mul_inv_rev, inv34, inv34, ← mul_assoc, rel34.1, one_mul])
    (by rw [mul_inv_rev, inv34, inv34, mul_assoc, mul_assoc, rel34.1, mul_one])

lemma t28_sq : (PresentedGroup.of 2 : PresentedGroup rels28) * PresentedGroup.of 2 = 1 := by
  rw [← sq, rel28.1]

lemma t28_inv : (PresentedGroup.of 2 : PresentedGroup rels28)⁻¹ = PresentedGroup.of 2 :=
  inv_eq_of_mul_eq_one_left t28_sq

/-- From (34) to (28), by (33) of page 235: `r̃₀ = τ̃′`, `r̃₁ = r̃₀ρ̃`, `r̃_∞ = σ̃r̃₀`. -/
def of34 : PresentedGroup rels34 →* PresentedGroup rels28 :=
  PresentedGroup.toGroup (f := ![PresentedGroup.of 2, PresentedGroup.of 2 * PresentedGroup.of 0,
    PresentedGroup.of 1 * PresentedGroup.of 2]) (by
      have h1 := rel28.2.2.1
      have h2 := rel28.2.2.2
      rw [t28_inv] at h1 h2
      rintro _ (rfl | rfl | rfl | rfl)
      · simpa using rel28.1
      · change (FreeGroup.lift _ (FreeGroup.of 1 ^ 2) : PresentedGroup rels28) = 1
        rw [map_pow, FreeGroup.lift_apply_of, sq]
        change PresentedGroup.of 2 * PresentedGroup.of 0 *
          (PresentedGroup.of 2 * PresentedGroup.of 0) = (1 : PresentedGroup rels28)
        rw [← mul_assoc, h1, inv_mul_cancel]
      · change (FreeGroup.lift _ (FreeGroup.of 2 ^ 2) : PresentedGroup rels28) = 1
        rw [map_pow, FreeGroup.lift_apply_of, sq]
        change PresentedGroup.of 1 * PresentedGroup.of 2 *
          (PresentedGroup.of 1 * PresentedGroup.of 2) = (1 : PresentedGroup rels28)
        rw [mul_assoc, ← mul_assoc (PresentedGroup.of 2), h2, mul_inv_cancel]
      · rw [map_mul, map_pow, map_pow, map_mul, map_mul, FreeGroup.lift_apply_of,
          FreeGroup.lift_apply_of, FreeGroup.lift_apply_of]
        change (PresentedGroup.of 2 * (PresentedGroup.of 2 * PresentedGroup.of 0)) ^ 3 *
          (PresentedGroup.of 1 * PresentedGroup.of 2 * PresentedGroup.of 2) ^ 2 =
            (1 : PresentedGroup rels28)
        rw [← mul_assoc, t28_sq, one_mul, mul_assoc, t28_sq, mul_one, rel28.2.1])

lemma of34_apply : of34 (PresentedGroup.of 0) = PresentedGroup.of 2 ∧
    of34 (PresentedGroup.of 1) = PresentedGroup.of 2 * PresentedGroup.of 0 ∧
    of34 (PresentedGroup.of 2) = PresentedGroup.of 1 * PresentedGroup.of 2 :=
  ⟨PresentedGroup.toGroup.of .., PresentedGroup.toGroup.of .., PresentedGroup.toGroup.of ..⟩

/-- The equivalence of the presentations (28) and (34). -/
def equiv34 : PresentedGroup rels34 ≃* PresentedGroup rels28 :=
  MonoidHom.toMulEquiv of34 to34
    (by
      refine PresentedGroup.ext fun i => ?_
      fin_cases i
      · change to34 (of34 (PresentedGroup.of 0)) = PresentedGroup.of 0
        rw [of34_apply.1, to34, hom28_2]
      · change to34 (of34 (PresentedGroup.of 1)) = PresentedGroup.of 1
        rw [of34_apply.2.1, map_mul, to34, hom28_2, hom28_0, ← mul_assoc, rel34.1, one_mul]
      · change to34 (of34 (PresentedGroup.of 2)) = PresentedGroup.of 2
        rw [of34_apply.2.2, map_mul, to34, hom28_1, hom28_2, mul_assoc, rel34.1, mul_one])
    (by
      refine PresentedGroup.ext fun i => ?_
      fin_cases i
      · change of34 (to34 (PresentedGroup.of 0)) = PresentedGroup.of 0
        rw [to34, hom28_0, map_mul, of34_apply.1, of34_apply.2.1, ← mul_assoc, t28_sq, one_mul]
      · change of34 (to34 (PresentedGroup.of 1)) = PresentedGroup.of 1
        rw [to34, hom28_1, map_mul, of34_apply.1, of34_apply.2.2, mul_assoc, t28_sq, mul_one]
      · change of34 (to34 (PresentedGroup.of 2)) = PresentedGroup.of 2
        rw [to34, hom28_2, of34_apply.1])

/-- (34) of page 236, Corollaire 2: `GL(2, ℤ)~ = ⟨r̃₀, r̃₁, r̃_∞ ∣ r̃₀² = r̃₁² = r̃_∞² = 1,
(r̃₀r̃₁)³(r̃_∞r̃₀)² = 1⟩`. -/
@[montpellier "140-4, 236"]
def glPresentation34 : PresentedGroup rels34 ≃* GLt := equiv34.trans glPresentation28

/-- The generators of `glPresentation34` are those of (33), page 235. -/
@[montpellier "140-4, 235"]
theorem glPresentation34_apply : glPresentation34 (PresentedGroup.of 0) = tT ∧
    glPresentation34 (PresentedGroup.of 1) = tT * rT ∧
    glPresentation34 (PresentedGroup.of 2) = sT * tT := by
  obtain ⟨h0, h1, h2⟩ := glPresentation28_apply
  refine ⟨?_, ?_, ?_⟩
  · change glPresentation28 (of34 (PresentedGroup.of 0)) = tT
    rw [of34_apply.1, h2]
  · change glPresentation28 (of34 (PresentedGroup.of 1)) = tT * rT
    rw [of34_apply.2.1, map_mul, h2, h0]
  · change glPresentation28 (of34 (PresentedGroup.of 2)) = sT * tT
    rw [of34_apply.2.2, map_mul, h1, h2]

/-- They lie over the matrices `r₀`, `r₁`, `r_∞` of (29), page 235. -/
@[montpellier "140-4, 235"]
theorem proj_generators :
    (proj (glPresentation34 (PresentedGroup.of 0))).val = !![0, 1; 1, 0] ∧
    (proj (glPresentation34 (PresentedGroup.of 1))).val = !![-1, 1; 0, 1] ∧
    (proj (glPresentation34 (PresentedGroup.of 2))).val = !![-1, 0; 0, 1] := by
  obtain ⟨h0, h1, h2⟩ := glPresentation34_apply
  rw [h0, h1, h2]
  exact ⟨rfl, by decide, by decide⟩

/-! ### The amalgamated sum -/

/-- The infinite dihedral group `D_∞`. -/
abbrev Dinf : Type := DihedralGroup 0

/-- The homomorphism from `D_∞` given by `y² = 1`, `yxy⁻¹ = x⁻¹`. -/
def infHom {G : Type*} [Group G] (x y : G) (hy : y ^ 2 = 1) (h : y * x * y⁻¹ = x⁻¹) :
    Dinf →* G := dihHom 0 x y (pow_zero x) hy h

lemma infHom_r {G : Type*} [Group G] (x y : G) (hy : y ^ 2 = 1) (h : y * x * y⁻¹ = x⁻¹) :
    infHom x y hy h (.r 1) = x := dihHom_r 0 x y (pow_zero x) hy h

lemma infHom_sr {G : Type*} [Group G] (x y : G) (hy : y ^ 2 = 1) (h : y * x * y⁻¹ = x⁻¹) :
    infHom x y hy h (.sr 0) = y := dihHom_sr 0 x y (pow_zero x) hy h

lemma inf_hom_ext {G : Type*} [Group G] {f g : Dinf →* G} (hr : f (.r 1) = g (.r 1))
    (hs : f (.sr 0) = g (.sr 0)) : f = g := by
  have h : ∀ k : ℤ, f (.r k) = g (.r k) := by
    intro k
    have e : (DihedralGroup.r k : Dinf) = .r 1 ^ k := by
      rw [DihedralGroup.r_one_zpow]
      rfl
    rw [e, map_zpow, map_zpow, hr]
  refine MonoidHom.ext fun x => ?_
  rcases x with k | k
  · exact h k
  · have e : (DihedralGroup.sr k : Dinf) = .sr 0 * .r k := by
      rw [DihedralGroup.sr_mul_r, zero_add]
    rw [e, map_mul, map_mul, hs, h k]

/-- The inclusions (31) of page 235, `D_{ω₀} → D_{ρ̃}`, `ω₀ ↦ ρ̃⁻³`, and `D_{ω₀} → D_{σ̃}`,
`ω₀ ↦ σ̃²`, both sending `τ̃′` to `τ̃′`. -/
@[montpellier "140-4, 235"]
def incl (i : Bool) : Dinf →* Dinf :=
  infHom (cond i (.r 2) (.r (-3))) (.sr 0) (by decide) (by cases i <;> decide)

/-- The amalgamated sum `D_{ρ̃} *_{D_{ω₀}} D_{σ̃}`. -/
abbrev AmalgD : Type := Monoid.PushoutI (G := fun _ : Bool => Dinf) incl

/-- The homomorphism from the amalgamated sum to the group (28). -/
def amalgTo28 : AmalgD →* PresentedGroup rels28 :=
  Monoid.PushoutI.lift (φ := incl)
    (fun i => match i with
      | false => infHom (PresentedGroup.of 0) (PresentedGroup.of 2) rel28.1 rel28.2.2.1
      | true => infHom (PresentedGroup.of 1) (PresentedGroup.of 2) rel28.1 rel28.2.2.2)
    (infHom (PresentedGroup.of 1 ^ 2) (PresentedGroup.of 2) rel28.1 (by
      rw [← conj_pow, rel28.2.2.2, inv_pow]))
    (by
      have hr : ∀ (k : ℤ), (DihedralGroup.r k : Dinf) = .r 1 ^ k := by
        intro k
        rw [DihedralGroup.r_one_zpow]
        rfl
      rintro (_ | _)
      · refine inf_hom_ext ?_ ?_
        · rw [MonoidHom.comp_apply, incl, infHom_r, infHom_r]
          change infHom _ _ _ _ (.r (-3 : ℤ)) = _
          rw [hr, map_zpow, infHom_r, zpow_neg]
          exact inv_eq_of_mul_eq_one_right rel28.2.1
        · rw [MonoidHom.comp_apply, incl, infHom_sr, infHom_sr, infHom_sr]
      · refine inf_hom_ext ?_ ?_
        · rw [MonoidHom.comp_apply, incl, infHom_r, infHom_r]
          change infHom _ _ _ _ (.r (2 : ℤ)) = _
          rw [hr, map_zpow, infHom_r]
          rfl
        · rw [MonoidHom.comp_apply, incl, infHom_sr, infHom_sr, infHom_sr])

/-- The class of an element of `D_{ρ̃}` (`false`) or `D_{σ̃}` (`true`) in the sum. -/
def inAmalg (i : Bool) : Dinf →* AmalgD := Monoid.PushoutI.of (φ := incl) i

lemma inAmalg_sr (i : Bool) :
    inAmalg i (.sr 0) = Monoid.PushoutI.base (G := fun _ : Bool => Dinf) incl (.sr 0) := by
  rw [← Monoid.PushoutI.of_apply_eq_base incl i, incl, infHom_sr]
  rfl

lemma inAmalg_r : inAmalg false (.r 1) ^ 3 * inAmalg true (.r 1) ^ 2 = 1 := by
  have h1 := Monoid.PushoutI.of_apply_eq_base (G := fun _ : Bool => Dinf) incl false (.r 1)
  have h2 := Monoid.PushoutI.of_apply_eq_base (G := fun _ : Bool => Dinf) incl true (.r 1)
  rw [incl, infHom_r] at h1 h2
  change inAmalg false (.r (-3)) = _ at h1
  change inAmalg true (.r 2) = _ at h2
  have e1 : (DihedralGroup.r (-3) : Dinf) = (.r 1 ^ 3)⁻¹ := by decide
  have e2 : (DihedralGroup.r 2 : Dinf) = .r 1 ^ 2 := by decide
  rw [e1, map_inv, map_pow] at h1
  rw [e2, map_pow, ← h1] at h2
  rw [h2, mul_inv_cancel]

/-- The homomorphism from the group (28) to the amalgamated sum. -/
def amalgOf28 : PresentedGroup rels28 →* AmalgD :=
  hom28 (inAmalg false (.r 1)) (inAmalg true (.r 1)) (inAmalg false (.sr 0))
    (by rw [← map_pow, show (DihedralGroup.sr 0 : Dinf) ^ 2 = 1 by decide, map_one])
    inAmalg_r
    (by
      rw [← map_mul, ← map_inv, ← map_mul, ← map_inv]
      congr 1)
    (by
      rw [inAmalg_sr, ← inAmalg_sr true, ← map_mul, ← map_inv, ← map_mul, ← map_inv]
      congr 1)

/-- (32) of page 235: `GL(2, ℤ)~ ≃ D_{ρ̃} *_{D_{ω₀}} D_{σ̃}`. -/
@[montpellier "140-4, 235"]
def glAmalg : AmalgD ≃* GLt :=
  (MonoidHom.toMulEquiv amalgTo28 amalgOf28
    (by
      refine Monoid.PushoutI.hom_ext_nonempty fun i => ?_
      cases i
      · refine inf_hom_ext ?_ ?_
        · change amalgOf28 (amalgTo28 (inAmalg false (.r 1))) = inAmalg false (.r 1)
          rw [inAmalg, amalgTo28, Monoid.PushoutI.lift_of, infHom_r, amalgOf28, hom28_0]
          rfl
        · change amalgOf28 (amalgTo28 (inAmalg false (.sr 0))) = inAmalg false (.sr 0)
          rw [inAmalg, amalgTo28, Monoid.PushoutI.lift_of, infHom_sr, amalgOf28, hom28_2]
          rfl
      · refine inf_hom_ext ?_ ?_
        · change amalgOf28 (amalgTo28 (inAmalg true (.r 1))) = inAmalg true (.r 1)
          rw [inAmalg, amalgTo28, Monoid.PushoutI.lift_of, infHom_r, amalgOf28, hom28_1]
          rfl
        · change amalgOf28 (amalgTo28 (inAmalg true (.sr 0))) = inAmalg true (.sr 0)
          rw [inAmalg, amalgTo28, Monoid.PushoutI.lift_of, infHom_sr, amalgOf28, hom28_2,
            inAmalg_sr]
          exact (inAmalg_sr true).symm)
    (by
      refine PresentedGroup.ext fun i => ?_
      fin_cases i
      · change amalgTo28 (amalgOf28 (PresentedGroup.of 0)) = PresentedGroup.of 0
        rw [amalgOf28, hom28_0, inAmalg, amalgTo28, Monoid.PushoutI.lift_of, infHom_r]
      · change amalgTo28 (amalgOf28 (PresentedGroup.of 1)) = PresentedGroup.of 1
        rw [amalgOf28, hom28_1, inAmalg, amalgTo28, Monoid.PushoutI.lift_of, infHom_r]
      · change amalgTo28 (amalgOf28 (PresentedGroup.of 2)) = PresentedGroup.of 2
        rw [amalgOf28, hom28_2, inAmalg, amalgTo28, Monoid.PushoutI.lift_of, infHom_sr])).trans
    glPresentation28

/-- The images in `GL(2, ℤ)~` of the generators of the two factors of (32): `ρ̃` and `σ̃` for the
rotations, `τ̃′` for the reflections. -/
@[montpellier "140-4, 235"]
theorem glAmalg_apply :
    glAmalg (inAmalg false (.r 1)) = rT ∧ glAmalg (inAmalg true (.r 1)) = sT ∧
      ∀ i, glAmalg (inAmalg i (.sr 0)) = tT := by
  obtain ⟨h0, h1, h2⟩ := glPresentation28_apply
  refine ⟨?_, ?_, ?_⟩
  · change glPresentation28 (amalgTo28 (inAmalg false (.r 1))) = rT
    rw [inAmalg, amalgTo28, Monoid.PushoutI.lift_of, infHom_r, h0]
  · change glPresentation28 (amalgTo28 (inAmalg true (.r 1))) = sT
    rw [inAmalg, amalgTo28, Monoid.PushoutI.lift_of, infHom_r, h1]
  · intro i
    change glPresentation28 (amalgTo28 (inAmalg i (.sr 0))) = tT
    cases i <;> rw [inAmalg, amalgTo28, Monoid.PushoutI.lift_of, infHom_sr, h2]

lemma incl_injective (i : Bool) : Function.Injective (incl i) := by
  rw [injective_iff_map_eq_one]
  have hr : ∀ k : ℤ, incl i (.r k) =
      .r (show ZMod 0 from (cond i 2 (-3) : ℤ) * k) := by
    intro k
    have e : (DihedralGroup.r k : Dinf) = .r 1 ^ k := by
      rw [DihedralGroup.r_one_zpow]
      rfl
    rw [e, map_zpow, incl, infHom_r]
    cases i <;> exact DihedralGroup.r_zpow _ k
  rintro (k | k) hx
  · have h := (hr k).symm.trans hx
    rw [DihedralGroup.one_def] at h
    have h2 : (cond i 2 (-3) : ℤ) * (show ℤ from k) = 0 := DihedralGroup.r.inj h
    have h0 : (cond i 2 (-3) : ℤ) ≠ 0 := by cases i <;> decide
    have h3 : (show ℤ from k) = 0 := (mul_eq_zero.1 h2).resolve_left h0
    exact congrArg DihedralGroup.r h3
  · have e : (DihedralGroup.sr k : Dinf) = .sr 0 * .r k := by
      rw [DihedralGroup.sr_mul_r, zero_add]
    have hs : incl i (.sr 0) = .sr 0 := infHom_sr ..
    rw [e, map_mul, hr k, hs, DihedralGroup.sr_mul_r, DihedralGroup.one_def] at hx
    cases hx

/-- Page 235: `ρ̃`, `τ̃′` generate in `GL(2, ℤ)~` a group isomorphic to `D_∞`, and so do `σ̃`,
`τ̃′`: the homomorphisms from the factors of (32), whose values on the generators are given by
`glAmalg_apply`, are injective. -/
@[montpellier "140-4, 235"]
theorem factor_injective (i : Bool) :
    Function.Injective (glAmalg.toMonoidHom.comp (inAmalg i)) :=
  glAmalg.injective.comp (Monoid.PushoutI.of_injective incl_injective i)

end Grothendieck.Folder140_4Covering
