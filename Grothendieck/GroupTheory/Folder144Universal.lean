/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.GroupTheory.Folder83Braids
public import Grothendieck.GroupTheory.Folder144CentralLifts
import Grothendieck.Attr

/-!
# Folder 144, pages 31, 157 and 174: the groups `SL(2, ℤ)~` and `GL(2, ℤ)~`

P. 31 describes a central extension `SL(2, ℤ)~` of `SL(2, ℤ)` by `ℤ` and the corresponding extension
`GL(2, ℤ)~` of `GL(2, ℤ)`, by presentations. We take the first presentation of each as definition
(`SLt`, `GLt`); on the page these groups are defined beforehand, and that the presentations describe
them is not discussed here.

* `equivBraid`: `⟨ρ̃, σ̃ ∣ ρ̃³σ̃² = 1⟩ ≃ ⟨ε̃₀, ε̃₁ ∣ ε̃₀ε̃₁ε̃₀ = ε̃₁ε̃₀ε̃₁⟩`, the braid group `B₃`.
* `slProj_surjective`, `ker_slProj`, `ell_central`, `kSL_injective`: the exact sequence
  `1 → ℤ → SL(2, ℤ)~ → SL(2, ℤ) → 1`, central, with `ℓ'₀ = ρ̃⁻⁶ = σ̃⁴`.
* `glProj_surjective`, `ker_glProj`, `kGL_injective`, `conj_ellG`, `ellG_not_central`: the exact
  sequence `1 → ℤ → GL(2, ℤ)~ → GL(2, ℤ) → 1`, which is not central.
* `conj_kGL`: `GL(2, ℤ)` acts on `ℤ` by the determinant.
* `equivGLEps`, `equivGLR`: the two other presentations of `GL(2, ℤ)~`.
* `toGExt_injective` (p. 174, (3)): the homomorphism `ρ̃ ↦ ρ₀ z(-2)`, `σ̃ ↦ σ₀ z(3)` of `SL(2, ℤ)~`
  to `GL(2, R) · R` is injective when `R` has characteristic `0`; on the page `R = Ẑ`.
* `formulary`: the formulas for `ε̃ᵢ`, `ℓ̃ᵢ`, `σ̃ᵢ` at the end of p. 31.
* `pres157SL`, `pres157SLeps`, `pres157GL`, `pres157GLr`, `pres157GLeps` (p. 157): the two
  presentations of `SL(2, ℤ)` and the three of `GL(2, ℤ)`.

The injectivity, the exactness and the proofs are ours: the page writes the sequences and the
presentations.

## References

* A. Grothendieck, folder 144, pp. 31, 157, 174, transcription `transcripts/144/batch-02.fr.tex`,
  `batch-08.fr.tex` and `batch-09.fr.tex`. The facsimile was read for pp. 31 and 157; the letters
  written `ε₀`, `ε₁` here for p. 157 are `ξ₀`, `ξ₁` in the transcription.
-/

@[expose] public noncomputable section

namespace Grothendieck.Folder144

open Folder140_1Modular Folder140_1Extensions Folder83Braids
open scoped MatrixGroups

/-! ### `SL(2, ℤ)~` -/

/-- The relator of `ρ̃³σ̃² = 1`; the generators `false` and `true` are `ρ̃` and `σ̃`. -/
def relsSLt : Set (FreeGroup Bool) := {.of false ^ 3 * .of true ^ 2}

/-- P. 31: `SL(2, ℤ)~ = ⟨ρ̃, σ̃ ∣ ρ̃³σ̃² = 1⟩`. -/
@[montpellier "144, 31"]
abbrev SLt : Type := PresentedGroup relsSLt

/-- `ρ̃`. -/
def rt : SLt := PresentedGroup.of false

/-- `σ̃`. -/
def st : SLt := PresentedGroup.of true

lemma rt_st : rt ^ 3 * st ^ 2 = 1 :=
  PresentedGroup.mk_eq_one_iff.2 (Subgroup.subset_normalClosure
    (show (.of false ^ 3 * .of true ^ 2 : FreeGroup Bool) ∈ relsSLt from rfl))

/-- The homomorphism from `SL(2, ℤ)~` given by the images of `ρ̃` and `σ̃`. -/
def sltHom {G : Type*} [Group G] (x y : G) (h : x ^ 3 * y ^ 2 = 1) : SLt →* G :=
  presHom relsSLt x y (by rintro _ rfl; simpa using h)

@[simp] lemma sltHom_rt {G : Type*} [Group G] (x y : G) (h : x ^ 3 * y ^ 2 = 1) :
    sltHom x y h rt = x := presHom_false ..

@[simp] lemma sltHom_st {G : Type*} [Group G] (x y : G) (h : x ^ 3 * y ^ 2 = 1) :
    sltHom x y h st = y := presHom_true ..

lemma slt_ext {G : Type*} [Group G] {f g : SLt →* G} (h : f rt = g rt) (h' : f st = g st) :
    f = g := PresentedGroup.ext fun b => by cases b <;> assumption

lemma closure_rt_st : Subgroup.closure {rt, st} = ⊤ := closure_of_bool relsSLt

/-- P. 31: `ω̃₀ = ρ̃⁻³ = σ̃²`. -/
def om : SLt := st ^ 2

/-- P. 31: `ℓ'₀ = ω̃₀²`. -/
def ell : SLt := om ^ 2

/-- P. 31: `ρ̃⁻³ = σ̃² = ω̃₀`, `ρ̃⁶ = ℓ'₀⁻¹`, `σ̃⁴ = ℓ'₀`, `ω̃₀² = ℓ'₀`. -/
@[montpellier "144, 31"]
theorem om_eq : rt⁻¹ ^ 3 = om ∧ st ^ 2 = om ∧ rt ^ 6 = ell⁻¹ ∧ st ^ 4 = ell ∧ om ^ 2 = ell := by
  have h : rt ^ 3 = om⁻¹ := eq_inv_of_mul_eq_one_left rt_st
  refine ⟨by rw [inv_pow, h, inv_inv], rfl, ?_, by rw [ell, om, ← pow_mul], rfl⟩
  rw [show 6 = 3 * 2 from rfl, pow_mul, h, inv_pow, ell]

theorem om_central (x : SLt) : Commute om x := by
  have hx : x ∈ Subgroup.closure {rt, st} := closure_rt_st ▸ trivial
  induction hx using Subgroup.closure_induction with
  | mem y hy =>
    rcases hy with rfl | rfl
    · rw [← om_eq.1]
      exact ((Commute.refl rt).inv_left).pow_left 3
    · exact (Commute.refl st).pow_left 2
  | one => exact Commute.one_right _
  | mul y y' _ _ h h' => exact h.mul_right h'
  | inv y _ h => exact h.inv_right

/-- P. 31: `ℓ'₀` is central in `SL(2, ℤ)~`. -/
@[montpellier "144, 31"]
theorem ell_central (x : SLt) : Commute ell x := (om_central x).pow_left 2

/-- The homomorphism `SL(2, ℤ)~ → SL(2, ℤ)`; the `ρ` of p. 29 is the inverse of the `rhoZ` of
`Folder140_1Modular`. -/
def slProj : SLt →* SL(2, ℤ) := sltHom rhoZ⁻¹ sigmaZ (by decide +kernel)

/-- `ρ̃` and `σ̃` are above the matrices `ρ` and `σ` of p. 29. -/
theorem slProj_apply : (slProj rt : GL (Fin 2) ℤ) = rho ∧
    (slProj st : GL (Fin 2) ℤ) = sig 2 := by
  rw [slProj, sltHom_rt, sltHom_st]
  decide +kernel

@[montpellier "144, 31"]
theorem slProj_surjective : Function.Surjective slProj := by
  rw [← MonoidHom.range_eq_top, eq_top_iff, ← closure_rhoZ_sigmaZ, Subgroup.closure_le]
  rintro _ (rfl | rfl)
  · exact ⟨rt⁻¹, by rw [map_inv, slProj, sltHom_rt, inv_inv]⟩
  · exact ⟨st, sltHom_st ..⟩

instance : (Subgroup.zpowers ell).Normal :=
  Subgroup.normal_of_le_center (Subgroup.zpowers_le.2 (Subgroup.mem_center_iff.2 fun x =>
    (ell_central x).symm))

/-- P. 31: the kernel of `SL(2, ℤ)~ → SL(2, ℤ)` is generated by `ℓ'₀`. -/
@[montpellier "144, 31"]
theorem ker_slProj : slProj.ker = Subgroup.zpowers ell := by
  apply le_antisymm
  · let q := QuotientGroup.mk' (Subgroup.zpowers ell)
    have h1 : q ell = 1 := (QuotientGroup.eq_one_iff _).2 (Subgroup.mem_zpowers ell)
    have h2 : (q rt)⁻¹ ^ 3 = q st ^ 2 := by
      rw [← map_inv, ← map_pow, ← map_pow, om_eq.1, om_eq.2.1]
    have h3 : (q rt)⁻¹ ^ 6 = 1 := by
      rw [inv_pow, ← map_pow, om_eq.2.2.1, map_inv, h1, inv_one, inv_one]
    have h4 : (slLift _ _ h2 h3).comp slProj = q := by
      refine slt_ext ?_ ?_
      · rw [MonoidHom.comp_apply, slProj, sltHom_rt, map_inv, (slLift_rhoZ ..).1, inv_inv]
      · rw [MonoidHom.comp_apply, slProj, sltHom_st, (slLift_rhoZ ..).2]
    intro x hx
    rw [← QuotientGroup.eq_one_iff (N := Subgroup.zpowers ell)]
    change q x = 1
    rw [← h4, MonoidHom.comp_apply, MonoidHom.mem_ker.1 hx, map_one]
  · rw [Subgroup.zpowers_le, MonoidHom.mem_ker, ← om_eq.2.2.2.1, map_pow, slProj, sltHom_st]
    decide +kernel

/-! ### The homomorphism to `GL(2, R) · R` -/

section GExt

variable (R : Type*) [CommRing R]

/-- P. 174, (3): the homomorphism `SL(2, ℤ)~ → GL(2, R) · R`, `ρ̃ ↦ ρ₀ z(-2)`, `σ̃ ↦ σ₀ z(3)`; on
the page `R = Ẑ`. -/
@[montpellier "144, 174"]
def toGExt : SLt →* GExt R :=
  let ι : GL (Fin 2) ℤ →* GL (Fin 2) R := Matrix.GeneralLinearGroup.map (Int.castRingHom R)
  sltHom (lift (ι rho) * z (-2)) (lift (ι (sig 2)) * z 3) (by
    have h := lift_relations (R := R)
    rw [h.2.1, ← h.1, inv_pow, mul_inv_cancel])

/-- P. 174, (3): `ω̃₀ ↦ ω₀ z(6)` and `ℓ'₀ ↦ z(12)`. -/
@[montpellier "144, 174"]
theorem toGExt_om : toGExt R om =
      lift (Matrix.GeneralLinearGroup.map (Int.castRingHom R) omega) * z 6 ∧
    toGExt R ell = z 12 := by
  have h := lift_relations (R := R)
  have h1 : toGExt R om =
      lift (Matrix.GeneralLinearGroup.map (Int.castRingHom R) omega) * z 6 := by
    rw [om, map_pow, toGExt, sltHom_st, h.2.1]
  exact ⟨h1, by rw [ell, map_pow, h1, h.2.2.1]⟩

theorem right_toGExt (x : SLt) : (toGExt R x).right =
    Matrix.GeneralLinearGroup.map (Int.castRingHom R) (slProj x : GL (Fin 2) ℤ) := by
  have h : (SemidirectProduct.rightHom).comp (toGExt R) =
      (Matrix.GeneralLinearGroup.map (Int.castRingHom R)).comp
        (Matrix.SpecialLinearGroup.toGL.comp slProj) := by
    refine slt_ext ?_ ?_
    · simp only [MonoidHom.comp_apply, toGExt, sltHom_rt]
      rw [← slProj_apply.1]
      simp [lift, z]
    · simp only [MonoidHom.comp_apply, toGExt, sltHom_st]
      rw [← slProj_apply.2]
      simp [lift, z]
  exact DFunLike.congr_fun h x

theorem z_pow (c : R) (n : ℤ) : z c ^ n = z (n * c) := by
  refine gext ?_ ?_
  · change SemidirectProduct.rightHom _ = _
    rw [map_zpow]
    simp [z]
  · rw [(zpow_of (dt_z c) n).2, height_z, height_z]

theorem ell_zpow_eq_one [CharZero R] {n : ℤ} (h : toGExt R (ell ^ n) = 1) : n = 0 := by
  rw [map_zpow, (toGExt_om R).2, z_pow, ← z_zero, z_injective.eq_iff] at h
  have : ((n * 12 : ℤ) : R) = 0 := by exact_mod_cast h
  rw [Int.cast_eq_zero] at this
  lia

/-- P. 174, (3): the homomorphism `SL(2, ℤ)~ → GL(2, R) · R` is injective if `R` has characteristic
`0`. The page does not say so. -/
theorem toGExt_injective [CharZero R] : Function.Injective (toGExt R) := by
  rw [injective_iff_map_eq_one]
  intro x hx
  have h1 : slProj x = 1 := by
    have h2 := right_toGExt R x
    rw [hx] at h2
    ext i j
    have h3 := congrArg (fun g : GL (Fin 2) R => g.val i j) h2.symm
    change ((slProj x i j : ℤ) : R) = (1 : Matrix (Fin 2) (Fin 2) R) i j at h3
    rw [Matrix.one_apply] at h3
    change slProj x i j = (1 : Matrix (Fin 2) (Fin 2) ℤ) i j
    rw [Matrix.one_apply]
    split_ifs at h3 ⊢
    · exact_mod_cast h3
    · exact_mod_cast h3
  rw [← MonoidHom.mem_ker, ker_slProj] at h1
  obtain ⟨n, rfl⟩ := h1
  change ell ^ n = 1
  rw [ell_zpow_eq_one R hx, zpow_zero]

end GExt

/-- P. 31: the homomorphism `k : ℤ → SL(2, ℤ)~`, `k(1) = ℓ'₀`. -/
@[montpellier "144, 31"]
def kSL : Multiplicative ℤ →* SLt := zpowersHom _ ell

theorem kSL_injective : Function.Injective kSL := by
  rw [injective_iff_map_eq_one]
  intro n hn
  exact ell_zpow_eq_one ℚ (n := n.toAdd) (by
    rw [show ell ^ n.toAdd = kSL n from rfl, hn, map_one])

/-! ### The braid group -/

/-- P. 31: `ε̃₀ = σ̃ρ̃`. -/
def e0t : SLt := st * rt

/-- P. 31: `ε̃₁ = ρ̃σ̃`. -/
def e1t : SLt := rt * st

/-- P. 31: `ε̃₁ = ρ̃(ε̃₀) = σ̃⁻¹(ε̃₀) = σ̃(ε̃₀)`, `ε̃₁ε̃₀ = ρ̃⁻¹` and
`σ̃ = ε̃₁ε̃₀ε̃₁ = ε̃₀ε̃₁ε̃₀`. -/
@[montpellier "144, 31"]
theorem eps_relations : rt * e0t * rt⁻¹ = e1t ∧ st⁻¹ * e0t * st = e1t ∧ st * e0t * st⁻¹ = e1t ∧
    e1t * e0t = rt⁻¹ ∧ e1t * e0t * e1t = st ∧ e0t * e1t * e0t = st := by
  have h : e1t * e0t = rt⁻¹ := by
    rw [eq_inv_iff_mul_eq_one]
    have h1 := (om_central rt).eq
    calc e1t * e0t * rt = rt * om * rt * rt := by simp only [e1t, e0t, om, sq, mul_assoc]
      _ = om * (rt * rt * rt) := by rw [← h1]; simp only [mul_assoc]
      _ = om * om⁻¹ := by
        rw [show om⁻¹ = rt ^ 3 from (eq_inv_of_mul_eq_one_left rt_st).symm, pow_succ, sq]
      _ = 1 := mul_inv_cancel om
  refine ⟨by rw [e0t, e1t]; group, by rw [e0t, e1t]; group, ?_, h, ?_, ?_⟩
  · rw [mul_inv_eq_iff_eq_mul]
    calc st * e0t = om * rt := by rw [e0t, om, sq, mul_assoc]
      _ = rt * om := (om_central rt).eq
      _ = e1t * st := by rw [e1t, om, sq, mul_assoc]
  · rw [h, e1t, inv_mul_cancel_left]
  · rw [mul_assoc, h, e0t, mul_inv_cancel_right]

/-- The homomorphism `B₃ → SL(2, ℤ)~` given by `ε̃₀` and `ε̃₁`. -/
def ofB3 : B3 →* SLt :=
  PresentedGroup.toGroup (f := ![e0t, e1t]) (by
    rintro _ rfl
    simp only [braidRel, map_mul, map_inv, FreeGroup.lift_apply_of, Matrix.cons_val]
    rw [eps_relations.2.2.2.2.1, eps_relations.2.2.2.2.2, mul_inv_cancel])

lemma ofB3_b0 : ofB3 b0 = e0t := PresentedGroup.toGroup.of ..

lemma ofB3_b1 : ofB3 b1 = e1t := PresentedGroup.toGroup.of ..

lemma braid_rel_rt : (b1 * b0)⁻¹ ^ 3 * (b0 * b1 * b0) ^ 2 = 1 := by
  have h1 : (b1 * b0) ^ 3 = (b0 * b1 * b0) ^ 2 := by
    calc (b1 * b0) ^ 3 = (b1 * b0 * b1) * (b0 * b1 * b0) := by
          rw [pow_succ, sq]
          simp only [mul_assoc]
      _ = (b0 * b1 * b0) ^ 2 := by rw [← b_braid, sq]
  rw [inv_pow, h1, inv_mul_cancel]

/-- The homomorphism `SL(2, ℤ)~ → B₃`, `ρ̃ ↦ (ε̃₁ε̃₀)⁻¹`, `σ̃ ↦ ε̃₀ε̃₁ε̃₀`. -/
def toB3 : SLt →* B3 := sltHom (b1 * b0)⁻¹ (b0 * b1 * b0) braid_rel_rt

/-- P. 31: the second presentation of `SL(2, ℤ)~`, by `ε̃₀` and `ε̃₁`: the braid group. -/
@[montpellier "144, 31"]
def equivBraid : B3 ≃* SLt :=
  MonoidHom.toMulEquiv ofB3 toB3
    (by
      have h0 : toB3 (ofB3 b0) = b0 := by
        rw [ofB3_b0, toB3, e0t, map_mul, sltHom_rt, sltHom_st]
        group
      have h1 : toB3 (ofB3 b1) = b1 := by
        rw [ofB3_b1, toB3, e1t, map_mul, sltHom_rt, sltHom_st, b_braid]
        group
      refine PresentedGroup.ext fun i => ?_
      fin_cases i
      exacts [h0, h1])
    (by
      refine slt_ext ?_ ?_
      · rw [MonoidHom.comp_apply, toB3, sltHom_rt, map_inv, map_mul, ofB3_b0, ofB3_b1,
          eps_relations.2.2.2.1, inv_inv]
        rfl
      · rw [MonoidHom.comp_apply, toB3, sltHom_st, map_mul, map_mul, ofB3_b0, ofB3_b1]
        exact eps_relations.2.2.2.2.2)

theorem equivBraid_apply : equivBraid b0 = e0t ∧ equivBraid b1 = e1t := ⟨ofB3_b0, ofB3_b1⟩

/-! ### The formulas of p. 31 -/

/-- P. 31: `ε̃ᵢ`, with `ε̃₀ = σ̃ρ̃` and `ρ̃(ε̃ᵢ) = ε̃ᵢ₊₁`; the index `∞` is written `2`. -/
def et (i : Fin 3) : SLt := rt ^ (i : ℕ) * e0t * (rt ^ (i : ℕ))⁻¹

/-- P. 31: `σ̃ᵢ`, with `σ̃_∞ = σ̃` and `ρ̃(σ̃ᵢ) = σ̃ᵢ₊₁`. -/
def sti (i : Fin 3) : SLt := rt ^ (i + 1 : ℕ) * st * (rt ^ (i + 1 : ℕ))⁻¹

/-- P. 31: `ℓ̃ᵢ = ε̃ᵢ²`. -/
def lt (i : Fin 3) : SLt := et i ^ 2

/-- P. 31: `λ̃ᵢ = ω̃₀⁻¹ℓ̃ᵢ`. -/
def lamt (i : Fin 3) : SLt := om⁻¹ * lt i

/-- The homomorphism `SL(2, ℤ)~ → ℤ`, `ρ̃ ↦ -2`, `σ̃ ↦ 3`. -/
def dg : SLt →* Multiplicative ℤ := sltHom (.ofAdd (-2)) (.ofAdd 3) (by decide)

/-- Two elements of `SL(2, ℤ)~` with the same images in `SL(2, ℤ)` and in `ℤ` are equal. -/
theorem slt_eq {x y : SLt} (h : slProj x = slProj y) (h' : dg x = dg y) : x = y := by
  have h1 : x * y⁻¹ ∈ slProj.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, h, mul_inv_cancel]
  rw [ker_slProj] at h1
  obtain ⟨n, hn⟩ := h1
  change ell ^ n = x * y⁻¹ at hn
  have h2 := congrArg dg hn
  rw [map_mul, map_inv, h', mul_inv_cancel, map_zpow, ← om_eq.2.2.2.1, map_pow, dg, sltHom_st] at h2
  have h3 : n * (4 * 3) = 0 := h2
  obtain rfl : n = 0 := by lia
  rwa [zpow_zero, eq_comm, mul_inv_eq_one] at hn

/-- P. 31: the formulas at the bottom of the page, for `i` in `{0, 1, ∞}` in this cyclic order. They
are checked in `SL(2, ℤ)` and in `ℤ`, by `slt_eq`. -/
@[montpellier "144, 31"]
theorem formulary (i : Fin 3) :
    rt * et i * rt⁻¹ = et (i + 1) ∧ rt * lt i * rt⁻¹ = lt (i + 1) ∧
      rt * sti i * rt⁻¹ = sti (i + 1) ∧ sti (i + 1) = lt (i - 1) * et (i + 1) ∧
      sti i ^ 2 = om ∧ sti i ^ 4 = ell ∧ et i = sti (i - 1) * rt ∧ et i = rt * sti (i + 1) ∧
      sti i * sti (i + 1) = om * rt * lt i ∧ sti i * sti (i + 1) = om * lt (i + 1) * rt ∧
      sti i * rt * (sti i)⁻¹ = rt⁻¹ * lamt (i - 1) ∧
      rt⁻¹ * lamt (i - 1) = om⁻¹ * rt⁻¹ * lt (i - 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> refine slt_eq ?_ ?_ <;>
    simp only [lamt, lt, et, sti, e0t, om, ell, slProj, dg, map_mul, map_inv, map_pow, sltHom_rt,
      sltHom_st] <;> revert i <;> decide +kernel

/-- P. 31: `ℓ̃_∞ℓ̃₁ℓ̃₀ = ω̃₀`, `λ̃_∞λ̃₁λ̃₀ = ω̃₀⁻² = ℓ'₀⁻¹`, `λ̃₀⁻¹λ̃₁⁻¹λ̃_∞⁻¹ = ℓ'₀`, and
`σ̃_∞ = σ̃`. -/
@[montpellier "144, 31"]
theorem formulary_prod : lt 2 * lt 1 * lt 0 = om ∧ lamt 2 * lamt 1 * lamt 0 = om⁻¹ ^ 2 ∧
    om⁻¹ ^ 2 = ell⁻¹ ∧ (lamt 0)⁻¹ * (lamt 1)⁻¹ * (lamt 2)⁻¹ = ell ∧ sti 2 = st := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> refine slt_eq ?_ ?_ <;>
    simp only [lamt, lt, et, sti, e0t, om, ell, slProj, dg, map_mul, map_inv, map_pow, sltHom_rt,
      sltHom_st] <;> decide +kernel

/-! ### `GL(2, ℤ)~` -/

/-- The relators of `r̃₀² = ρ̃³σ̃² = 1`, `r̃₀(ρ̃) = ρ̃⁻¹`, `r̃₀(σ̃) = σ̃⁻¹`; the generators `0`,
`1`, `2` are `ρ̃`, `σ̃`, `r̃₀ = τ̃'`. -/
def relsGLt : Set (FreeGroup (Fin 3)) :=
  {.of 2 ^ 2, .of 0 ^ 3 * .of 1 ^ 2, .of 2 * .of 0 * (.of 2)⁻¹ * .of 0,
    .of 2 * .of 1 * (.of 2)⁻¹ * .of 1}

/-- P. 31: `GL(2, ℤ)~`, by the generators `ρ̃`, `σ̃`, `r̃₀`. -/
@[montpellier "144, 31"]
abbrev GLt : Type := PresentedGroup relsGLt

section GLtHom

variable {G : Type*} [Group G] (x y t : G)

/-- The homomorphism from `GL(2, ℤ)~` given by the images of `ρ̃`, `σ̃` and `r̃₀`. -/
def gltHom (h1 : t ^ 2 = 1) (h2 : x ^ 3 * y ^ 2 = 1) (h3 : t * x * t⁻¹ = x⁻¹)
    (h4 : t * y * t⁻¹ = y⁻¹) : GLt →* G :=
  PresentedGroup.toGroup (f := ![x, y, t]) (by
    rintro _ (rfl | rfl | rfl | rfl)
    · simpa using h1
    · simpa using h2
    · simp [h3]
    · simp [h4])

variable {x y t} (h1 : t ^ 2 = 1) (h2 : x ^ 3 * y ^ 2 = 1) (h3 : t * x * t⁻¹ = x⁻¹)
    (h4 : t * y * t⁻¹ = y⁻¹)

lemma gltHom_0 : gltHom x y t h1 h2 h3 h4 (PresentedGroup.of 0) = x := PresentedGroup.toGroup.of ..

lemma gltHom_1 : gltHom x y t h1 h2 h3 h4 (PresentedGroup.of 1) = y := PresentedGroup.toGroup.of ..

lemma gltHom_2 : gltHom x y t h1 h2 h3 h4 (PresentedGroup.of 2) = t := PresentedGroup.toGroup.of ..

end GLtHom

/-- `ρ̃` in `GL(2, ℤ)~`. -/
def rg : GLt := PresentedGroup.of 0

/-- `σ̃` in `GL(2, ℤ)~`. -/
def sg : GLt := PresentedGroup.of 1

/-- `r̃₀ = τ̃'`. -/
def tg : GLt := PresentedGroup.of 2

lemma glt_relations : tg ^ 2 = 1 ∧ rg ^ 3 * sg ^ 2 = 1 ∧ tg * rg * tg⁻¹ = rg⁻¹ ∧
    tg * sg * tg⁻¹ = sg⁻¹ := by
  have k : ∀ x ∈ relsGLt, PresentedGroup.mk relsGLt x = 1 := fun x hx =>
    PresentedGroup.mk_eq_one_iff.2 (Subgroup.subset_normalClosure hx)
  exact ⟨k (.of 2 ^ 2) (by simp [relsGLt]), k (.of 0 ^ 3 * .of 1 ^ 2) (by simp [relsGLt]),
    eq_inv_of_mul_eq_one_left (k (.of 2 * .of 0 * (.of 2)⁻¹ * .of 0) (by simp [relsGLt])),
    eq_inv_of_mul_eq_one_left (k (.of 2 * .of 1 * (.of 2)⁻¹ * .of 1) (by simp [relsGLt]))⟩

lemma glt_ext {G : Type*} [Group G] {f g : GLt →* G} (h0 : f rg = g rg) (h1 : f sg = g sg)
    (h2 : f tg = g tg) : f = g := PresentedGroup.ext fun i => by
  fin_cases i
  exacts [h0, h1, h2]

/-- The homomorphism `SL(2, ℤ)~ → GL(2, ℤ)~`. -/
def inclT : SLt →* GLt := sltHom rg sg glt_relations.2.1

/-- P. 31: `ℓ'₀` in `GL(2, ℤ)~`. -/
def ellG : GLt := inclT ell

/-- P. 31: `τ̃'(ω̃₀) = ω̃₀⁻¹` and `τ̃'(ℓ'₀) = ℓ'₀⁻¹`. -/
@[montpellier "144, 31"]
theorem conj_ellG : tg * inclT om * tg⁻¹ = (inclT om)⁻¹ ∧ tg * ellG * tg⁻¹ = ellG⁻¹ := by
  have h : tg * inclT om * tg⁻¹ = (inclT om)⁻¹ := by
    rw [om, map_pow, inclT, sltHom_st, ← conj_pow, glt_relations.2.2.2, inv_pow]
  exact ⟨h, by rw [ellG, ell, map_pow, ← conj_pow, h, inv_pow]⟩

/-- The homomorphism `GL(2, ℤ)~ → GL(2, ℤ)`, above the matrices `ρ`, `σ_∞`, `τ'_∞` of p. 29. -/
def glProj : GLt →* GL (Fin 2) ℤ :=
  gltHom rho (sig 2) (tau' 2) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

lemma glProj_apply : glProj rg = rho ∧ glProj sg = sig 2 ∧ glProj tg = tau' 2 := by
  unfold glProj
  exact ⟨gltHom_0 .., gltHom_1 .., gltHom_2 ..⟩

/-- P. 31: `GL(2, ℤ)~ → GL(2, ℤ)` is surjective. -/
@[montpellier "144, 31"]
theorem glProj_surjective : Function.Surjective glProj := by
  rw [← MonoidHom.range_eq_top, eq_top_iff]
  have h : (⊤ : Subgroup (GL (Fin 2) ℤ)) = (presGL.toMonoidHom).range :=
    (MonoidHom.range_eq_top.2 presGL.surjective).symm
  rw [h, MonoidHom.range_eq_map, ← PresentedGroup.closure_range_of, MonoidHom.map_closure,
    Subgroup.closure_le]
  rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
  obtain ⟨h0, h1, h2⟩ := glProj_apply
  obtain ⟨k0, k1, k2⟩ := presGL_apply
  fin_cases i
  exacts [⟨rg, h0.trans k0.symm⟩, ⟨sg, h1.trans k1.symm⟩, ⟨tg, h2.trans k2.symm⟩]

lemma mem_normalizer_zpowers {G : Type*} [Group G] {l g : G}
    (h : g * l * g⁻¹ = l ∨ g * l * g⁻¹ = l⁻¹) : g ∈ Subgroup.normalizer (Subgroup.zpowers l) := by
  have h' : g⁻¹ * l * g = l ∨ g⁻¹ * l * g = l⁻¹ := by
    rcases h with h | h
    · left
      nth_rw 1 [← h]
      group
    · right
      have : l = g⁻¹ * l⁻¹ * g := by
        rw [← h]
        group
      rw [eq_inv_iff_mul_eq_one]
      nth_rw 2 [this]
      group
  have key : ∀ {a : G}, (a * l * a⁻¹ = l ∨ a * l * a⁻¹ = l⁻¹) → ∀ x ∈ Subgroup.zpowers l,
      a * x * a⁻¹ ∈ Subgroup.zpowers l := by
    rintro a ha _ ⟨n, rfl⟩
    change a * l ^ n * a⁻¹ ∈ _
    rw [← conj_zpow]
    rcases ha with ha | ha <;> rw [ha]
    · exact ⟨n, rfl⟩
    · exact ⟨-n, by simp⟩
  rw [Subgroup.mem_normalizer_iff]
  refine fun x => ⟨key h x, fun hx => ?_⟩
  have := key (a := g⁻¹) (by rwa [inv_inv]) _ hx
  have e : g⁻¹ * (g * x * g⁻¹) * g⁻¹⁻¹ = x := by group
  rwa [e] at this

instance : (Subgroup.zpowers ellG).Normal := by
  rw [← Subgroup.normalizer_eq_top_iff, eq_top_iff, ← PresentedGroup.closure_range_of,
    Subgroup.closure_le]
  rintro _ ⟨i, rfl⟩
  have h : ∀ x, inclT x * ellG * (inclT x)⁻¹ = ellG := fun x => by
    rw [ellG, ← map_mul, ← map_inv, ← map_mul, ← (ell_central x).eq, mul_inv_cancel_right]
  fin_cases i
  · exact mem_normalizer_zpowers (.inl (by
      have h1 := h rt
      rw [inclT, sltHom_rt] at h1
      exact h1))
  · exact mem_normalizer_zpowers (.inl (by
      have h1 := h st
      rw [inclT, sltHom_st] at h1
      exact h1))
  · exact mem_normalizer_zpowers (.inr conj_ellG.2)

/-- P. 31: the kernel of `GL(2, ℤ)~ → GL(2, ℤ)` is generated by `ℓ'₀`. -/
@[montpellier "144, 31"]
theorem ker_glProj : glProj.ker = Subgroup.zpowers ellG := by
  obtain ⟨r1, r2, r3, r4⟩ := glt_relations
  obtain ⟨p0, p1, p2⟩ := glProj_apply
  apply le_antisymm
  · let q := QuotientGroup.mk' (Subgroup.zpowers ellG)
    have h1 : q ellG = 1 := (QuotientGroup.eq_one_iff _).2 (Subgroup.mem_zpowers ellG)
    have h2 : ellG = rg⁻¹ ^ 3 * rg⁻¹ ^ 3 := by
      rw [ellG, ← om_eq.2.2.2.2, sq, ← om_eq.1, map_mul, map_pow, map_inv, inclT, sltHom_rt]
    have h3 : q rg ^ 3 * q rg ^ 3 = 1 := by
      have h1' := (congrArg q h2).symm.trans h1
      rwa [map_mul, map_pow, map_inv, inv_pow, ← mul_inv_rev, inv_eq_one] at h1'
    have h4 : q rg ^ 3 = q sg ^ 2 := by
      have h5 : q rg ^ 3 * q sg ^ 2 = 1 := by rw [← map_pow, ← map_pow, ← map_mul, r2, map_one]
      exact mul_left_cancel (h3.trans h5.symm)
    have h5 : q tg * q rg * (q tg)⁻¹ = (q rg)⁻¹ := by
      rw [← map_mul, ← map_inv, ← map_mul, r3, map_inv]
    have h6 : q tg * q sg * (q tg)⁻¹ = (q sg)⁻¹ := by
      rw [← map_mul, ← map_inv, ← map_mul, r4, map_inv]
    have h7 : q tg ^ 2 = 1 := by rw [← map_pow, r1, map_one]
    let f := homGL _ _ _ h3 h4 h5 h6 h7
    have h8 : (f.comp presGL.symm.toMonoidHom).comp glProj = q := by
      obtain ⟨k0, k1, k2⟩ := presGL_apply
      refine glt_ext ?_ ?_ ?_
      · change f (presGL.symm (glProj rg)) = _
        rw [p0, ← k0, presGL.symm_apply_apply]
        exact homGL_0 ..
      · change f (presGL.symm (glProj sg)) = _
        rw [p1, ← k1, presGL.symm_apply_apply]
        exact homGL_1 ..
      · change f (presGL.symm (glProj tg)) = _
        rw [p2, ← k2, presGL.symm_apply_apply]
        exact homGL_2 ..
    intro x hx
    rw [← QuotientGroup.eq_one_iff (N := Subgroup.zpowers ellG)]
    change q x = 1
    rw [← h8, MonoidHom.comp_apply, MonoidHom.mem_ker.1 hx, map_one]
  · rw [Subgroup.zpowers_le, MonoidHom.mem_ker, ellG, ← om_eq.2.2.2.1, map_pow, inclT, sltHom_st,
      map_pow, p1]
    decide +kernel

/-- The homomorphism `GL(2, ℤ)~ → GL(2, ℤ) · ℤ` which extends the one of p. 174, (3), with
`r̃₀ ↦ r₀`. -/
@[montpellier "144, 174"]
def glToGExt : GLt →* GExt ℤ :=
  let ι : GL (Fin 2) ℤ →* GL (Fin 2) ℤ := Matrix.GeneralLinearGroup.map (Int.castRingHom ℤ)
  gltHom (lift (ι rho) * z (-2)) (lift (ι (sig 2)) * z 3) (lift (ι (tau' 2)))
    (by
      have h : tau' 2 ^ 2 = 1 := (tau'_relations 2).1
      have h' : ∀ g : GL (Fin 2) ℤ, (lift g : GExt ℤ) = SemidirectProduct.inr g := fun _ => rfl
      rw [h', ← map_pow, ← map_pow, h, map_one, map_one])
    (by
      have h := lift_relations (R := ℤ)
      rw [h.2.1, ← h.1, inv_pow, mul_inv_cancel])
    (lift_relations (R := ℤ)).2.2.2.1 (lift_relations (R := ℤ)).2.2.2.2.1

theorem glToGExt_comp : glToGExt.comp inclT = toGExt ℤ := by
  unfold glToGExt
  refine slt_ext ?_ ?_
  · rw [MonoidHom.comp_apply, inclT, sltHom_rt, toGExt, sltHom_rt]
    exact gltHom_0 ..
  · rw [MonoidHom.comp_apply, inclT, sltHom_st, toGExt, sltHom_st]
    exact gltHom_1 ..

/-- P. 31: `SL(2, ℤ)~` is a subgroup of `GL(2, ℤ)~`. -/
theorem inclT_injective : Function.Injective inclT := by
  have h := toGExt_injective ℤ
  rw [← glToGExt_comp] at h
  exact Function.Injective.of_comp h

/-- P. 31: the homomorphism `k : ℤ → GL(2, ℤ)~`, `k(1) = ℓ'₀`. -/
@[montpellier "144, 31"]
def kGL : Multiplicative ℤ →* GLt := inclT.comp kSL

@[montpellier "144, 31"]
theorem kGL_injective : Function.Injective kGL := inclT_injective.comp kSL_injective

/-- P. 31: the image of `k` is the kernel of `GL(2, ℤ)~ → GL(2, ℤ)`. -/
@[montpellier "144, 31"]
theorem range_kGL : kGL.range = glProj.ker := by
  rw [ker_glProj]
  ext x
  constructor
  · rintro ⟨n, rfl⟩
    exact ⟨n.toAdd, (map_zpow inclT ell n.toAdd).symm⟩
  · rintro ⟨n, rfl⟩
    exact ⟨.ofAdd n, map_zpow inclT ell n⟩

/-- P. 31: `k(ℤ)` is not central in `GL(2, ℤ)~`. -/
@[montpellier "144, 31"]
theorem ellG_not_central : ellG ∉ Subgroup.center GLt := by
  intro h
  have h1 := conj_ellG.2
  rw [Subgroup.mem_center_iff.1 h tg, mul_inv_cancel_right, eq_inv_iff_mul_eq_one, ← sq] at h1
  have h2 : kGL (.ofAdd 2) = 1 := (map_zpow inclT ell 2).trans h1
  have h3 := kGL_injective (h2.trans (map_one kGL).symm)
  exact absurd h3 (by decide)

/-- P. 31: `GL(2, ℤ)` acts on `ℤ` through the determinant: `x k(n) x⁻¹ = k(det(u) n)` if `x` is
above `u`. -/
@[montpellier "144, 31"]
theorem conj_kGL (x : GLt) (n : ℤ) : x * kGL (.ofAdd n) * x⁻¹ =
    kGL (.ofAdd ((Matrix.GeneralLinearGroup.det (glProj x) : ℤˣ) * n)) := by
  have hk : ∀ m : ℤ, kGL (.ofAdd m) = ellG ^ m := fun m => map_zpow inclT ell m
  have key : x * ellG * x⁻¹ = ellG ^ ((Matrix.GeneralLinearGroup.det (glProj x) : ℤˣ) : ℤ) := by
    have hx : x ∈ Subgroup.closure (Set.range (PresentedGroup.of (rels := relsGLt))) :=
      PresentedGroup.closure_range_of relsGLt ▸ trivial
    induction hx using Subgroup.closure_induction with
    | mem y hy =>
      have h : ∀ x, inclT x * ellG * (inclT x)⁻¹ = ellG ^ (1 : ℤ) := fun x => by
        rw [ellG, ← map_mul, ← map_inv, ← map_mul, ← (ell_central x).eq, mul_inv_cancel_right,
          zpow_one]
      obtain ⟨p0, p1, p2⟩ := glProj_apply
      have h0 : rg * ellG * rg⁻¹ =
          ellG ^ ((Matrix.GeneralLinearGroup.det (glProj rg) : ℤˣ) : ℤ) := by
        have h1 := h rt
        rw [inclT, sltHom_rt] at h1
        rw [h1, p0, show Matrix.GeneralLinearGroup.det rho = 1 by decide +kernel, Units.val_one]
      have h1 : sg * ellG * sg⁻¹ =
          ellG ^ ((Matrix.GeneralLinearGroup.det (glProj sg) : ℤˣ) : ℤ) := by
        have h1 := h st
        rw [inclT, sltHom_st] at h1
        rw [h1, p1, show Matrix.GeneralLinearGroup.det (sig 2) = 1 by decide +kernel,
          Units.val_one]
      have h2 : tg * ellG * tg⁻¹ =
          ellG ^ ((Matrix.GeneralLinearGroup.det (glProj tg) : ℤˣ) : ℤ) := by
        rw [conj_ellG.2, p2, show Matrix.GeneralLinearGroup.det (tau' 2) = -1 by decide +kernel,
          Units.val_neg, Units.val_one, zpow_neg_one]
      obtain ⟨i, rfl⟩ := hy
      fin_cases i
      exacts [h0, h1, h2]
    | one => simp
    | mul a b _ _ ha hb =>
      rw [map_mul, map_mul, Units.val_mul, mul_comm (_ : ℤ), zpow_mul', ← ha, conj_zpow, ← hb]
      group
    | inv a _ ha =>
      have hd : ((Matrix.GeneralLinearGroup.det (glProj a) : ℤˣ) : ℤ) *
          (Matrix.GeneralLinearGroup.det (glProj a) : ℤˣ) = 1 := by
        rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
      rw [map_inv, map_inv, Int.units_inv_eq_self]
      generalize ((Matrix.GeneralLinearGroup.det (glProj a) : ℤˣ) : ℤ) = d at *
      have h1 : a * ellG ^ d * a⁻¹ = ellG := by
        rw [← conj_zpow, ha, ← zpow_mul, hd, zpow_one]
      nth_rw 1 [← h1]
      group
  rw [hk, hk, ← conj_zpow, key, zpow_mul]

/-! ### The other presentations of `GL(2, ℤ)~` -/

/-- The relators of `r̃₀² = 1`, `ε̃₀ε̃₁ε̃₀ = ε̃₁ε̃₀ε̃₁`, `r̃₀(ε̃₀) = ε̃₁⁻¹`, `r̃₀(ε̃₁) = ε̃₀⁻¹`; the
generators `0`, `1`, `2` are `ε̃₀`, `ε̃₁`, `r̃₀`. -/
def relsEps : Set (FreeGroup (Fin 3)) :=
  {.of 2 ^ 2, .of 0 * .of 1 * .of 0 * (.of 1 * .of 0 * .of 1)⁻¹,
    .of 2 * .of 0 * (.of 2)⁻¹ * .of 1, .of 2 * .of 1 * (.of 2)⁻¹ * .of 0}

/-- The relators of `r̃₀² = r̃₁² = r̃_∞² = (r̃₁r̃₀)³(r̃₀r̃_∞)² = 1`; the generators `0`, `1`, `2`
are `r̃₀`, `r̃₁`, `r̃_∞`. -/
def relsR : Set (FreeGroup (Fin 3)) :=
  {.of 0 ^ 2, .of 1 ^ 2, .of 2 ^ 2, (.of 1 * .of 0) ^ 3 * (.of 0 * .of 2) ^ 2}

section Words

variable {G : Type*} [Group G]

lemma words_eps {a b t : G} (h : a * b * a = b * a * b) (h1 : t * a * t⁻¹ = b⁻¹)
    (h2 : t * b * t⁻¹ = a⁻¹) : (b * a)⁻¹ ^ 3 * (a * b * a) ^ 2 = 1 ∧
      t * (b * a)⁻¹ * t⁻¹ = (b * a)⁻¹⁻¹ ∧ t * (a * b * a) * t⁻¹ = (a * b * a)⁻¹ := by
  refine ⟨?_, ?_, ?_⟩
  · have h3 : (b * a) ^ 3 = (a * b * a) ^ 2 := by
      calc (b * a) ^ 3 = (b * a * b) * (a * b * a) := by
            rw [pow_succ, sq]
            simp only [mul_assoc]
        _ = (a * b * a) ^ 2 := by rw [← h, sq]
    rw [inv_pow, h3, inv_mul_cancel]
  · rw [← conj_inv, ← conj_mul, h1, h2]
    group
  · rw [← conj_mul, ← conj_mul, h1, h2]
    rw [h]
    group

lemma words_rho {x y t : G} (h1 : t ^ 2 = 1) (h2 : x ^ 3 * y ^ 2 = 1) (h3 : t * x * t⁻¹ = x⁻¹)
    (h4 : t * y * t⁻¹ = y⁻¹) : (t * x) ^ 2 = 1 ∧ (y * t) ^ 2 = 1 ∧
      (t * x * t) ^ 3 * (t * (y * t)) ^ 2 = 1 := by
  have ht : t⁻¹ = t := inv_eq_of_mul_eq_one_left (by rw [← sq, h1])
  rw [ht] at h3 h4
  refine ⟨?_, ?_, ?_⟩
  · rw [sq, ← mul_assoc, h3, inv_mul_cancel]
  · rw [sq, mul_assoc, ← mul_assoc t, h4, mul_inv_cancel]
  · rw [h3, ← mul_assoc, h4, inv_pow, inv_pow, ← mul_inv_rev, inv_eq_one,
      ← mul_eq_one_iff_eq_inv.2 (mul_eq_one_iff_eq_inv.1 h2)]
    exact (mul_eq_one_comm.1 h2).trans h2.symm

lemma words_r {a b c : G} (h0 : a ^ 2 = 1) (h1 : b ^ 2 = 1) (h2 : c ^ 2 = 1)
    (h3 : (b * a) ^ 3 * (a * c) ^ 2 = 1) : (a * b) ^ 3 * (c * a) ^ 2 = 1 ∧
      a * (a * b) * a⁻¹ = (a * b)⁻¹ ∧ a * (c * a) * a⁻¹ = (c * a)⁻¹ := by
  have k0 : a⁻¹ = a := inv_eq_of_mul_eq_one_left (by rw [← sq, h0])
  have k1 : b⁻¹ = b := inv_eq_of_mul_eq_one_left (by rw [← sq, h1])
  have k2 : c⁻¹ = c := inv_eq_of_mul_eq_one_left (by rw [← sq, h2])
  refine ⟨?_, ?_, ?_⟩
  · have e1 : a * b = (b * a)⁻¹ := by rw [mul_inv_rev, k0, k1]
    have e2 : c * a = (a * c)⁻¹ := by rw [mul_inv_rev, k0, k2]
    rw [e1, e2, inv_pow, inv_pow, ← mul_inv_rev, inv_eq_one]
    exact mul_eq_one_comm.1 h3
  · rw [mul_inv_rev, k0, k1, ← mul_assoc, ← sq, h0, one_mul]
  · rw [mul_inv_rev, k0, k2, mul_assoc, mul_assoc, ← sq, h0, mul_one]

end Words

lemma relEps : (PresentedGroup.of 2 : PresentedGroup relsEps) ^ 2 = 1 ∧
    (PresentedGroup.of 0 : PresentedGroup relsEps) * PresentedGroup.of 1 * PresentedGroup.of 0 =
      PresentedGroup.of 1 * PresentedGroup.of 0 * PresentedGroup.of 1 ∧
    (PresentedGroup.of 2 : PresentedGroup relsEps) * PresentedGroup.of 0 *
      (PresentedGroup.of 2)⁻¹ = (PresentedGroup.of 1)⁻¹ ∧
    (PresentedGroup.of 2 : PresentedGroup relsEps) * PresentedGroup.of 1 *
      (PresentedGroup.of 2)⁻¹ = (PresentedGroup.of 0)⁻¹ := by
  have k : ∀ x ∈ relsEps, PresentedGroup.mk relsEps x = 1 := fun x hx =>
    PresentedGroup.mk_eq_one_iff.2 (Subgroup.subset_normalClosure hx)
  exact ⟨k (.of 2 ^ 2) (by simp [relsEps]),
    mul_inv_eq_one.1 (k (.of 0 * .of 1 * .of 0 * (.of 1 * .of 0 * .of 1)⁻¹) (by simp [relsEps])),
    eq_inv_of_mul_eq_one_left (k (.of 2 * .of 0 * (.of 2)⁻¹ * .of 1) (by simp [relsEps])),
    eq_inv_of_mul_eq_one_left (k (.of 2 * .of 1 * (.of 2)⁻¹ * .of 0) (by simp [relsEps]))⟩

/-- `ε̃₀ ↦ σ̃ρ̃`, `ε̃₁ ↦ ρ̃σ̃`, `r̃₀ ↦ r̃₀`. -/
def ofEps : PresentedGroup relsEps →* GLt :=
  PresentedGroup.toGroup (f := ![sg * rg, rg * sg, tg]) (by
    obtain ⟨r1, r2, r3, r4⟩ := glt_relations
    have h : sg * rg * (rg * sg) * (sg * rg) = rg * sg * (sg * rg) * (rg * sg) := by
      have h1 := congrArg inclT
        (eps_relations.2.2.2.2.2.trans eps_relations.2.2.2.2.1.symm)
      simp only [e0t, e1t, map_mul, inclT, sltHom_rt, sltHom_st] at h1
      exact h1
    rintro _ (rfl | rfl | rfl | rfl)
    · simpa using r1
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of, Matrix.cons_val]
      rw [h, mul_inv_cancel]
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of, Matrix.cons_val]
      rw [← conj_mul, r3, r4]
      group
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of, Matrix.cons_val]
      rw [← conj_mul, r3, r4]
      group)

lemma ofEps_apply : ofEps (PresentedGroup.of 0) = sg * rg ∧
    ofEps (PresentedGroup.of 1) = rg * sg ∧ ofEps (PresentedGroup.of 2) = tg :=
  ⟨PresentedGroup.toGroup.of .., PresentedGroup.toGroup.of .., PresentedGroup.toGroup.of ..⟩

/-- `ρ̃ ↦ (ε̃₁ε̃₀)⁻¹`, `σ̃ ↦ ε̃₀ε̃₁ε̃₀`, `r̃₀ ↦ r̃₀`. -/
def toEps : GLt →* PresentedGroup relsEps :=
  have h := words_eps relEps.2.1 relEps.2.2.1 relEps.2.2.2
  gltHom _ _ _ relEps.1 h.1 h.2.1 h.2.2

lemma toEps_apply :
    toEps rg = (PresentedGroup.of 1 * PresentedGroup.of 0)⁻¹ ∧
      toEps sg = PresentedGroup.of 0 * PresentedGroup.of 1 * PresentedGroup.of 0 ∧
      toEps tg = PresentedGroup.of 2 := by
  unfold toEps
  exact ⟨gltHom_0 .., gltHom_1 .., gltHom_2 ..⟩

/-- P. 31: the second presentation of `GL(2, ℤ)~`, by `ε̃₀`, `ε̃₁`, `r̃₀`. -/
@[montpellier "144, 31"]
def equivGLEps : PresentedGroup relsEps ≃* GLt :=
  MonoidHom.toMulEquiv ofEps toEps
    (by
      obtain ⟨a0, a1, a2⟩ := ofEps_apply
      obtain ⟨b0, b1, b2⟩ := toEps_apply
      have h0 : toEps (ofEps (PresentedGroup.of 0)) = PresentedGroup.of 0 := by
        rw [a0, map_mul, b0, b1]
        group
      have h1 : toEps (ofEps (PresentedGroup.of 1)) = PresentedGroup.of 1 := by
        rw [a1, map_mul, b0, b1, relEps.2.1]
        group
      have h2 : toEps (ofEps (PresentedGroup.of 2)) = PresentedGroup.of 2 := by rw [a2, b2]
      refine PresentedGroup.ext fun i => ?_
      fin_cases i
      exacts [h0, h1, h2])
    (by
      obtain ⟨a0, a1, a2⟩ := ofEps_apply
      obtain ⟨b0, b1, b2⟩ := toEps_apply
      have k1 := congrArg inclT eps_relations.2.2.2.1
      have k2 := congrArg inclT eps_relations.2.2.2.2.2
      simp only [e0t, e1t, map_mul, map_inv, inclT, sltHom_rt, sltHom_st] at k1 k2
      refine glt_ext ?_ ?_ ?_
      · rw [MonoidHom.comp_apply, b0, map_inv, map_mul, a0, a1, k1, inv_inv]
        rfl
      · rw [MonoidHom.comp_apply, b1, map_mul, map_mul, a0, a1, k2]
        rfl
      · rw [MonoidHom.comp_apply, b2, a2]
        rfl)

lemma relR : (PresentedGroup.of 0 : PresentedGroup relsR) ^ 2 = 1 ∧
    (PresentedGroup.of 1 : PresentedGroup relsR) ^ 2 = 1 ∧
    (PresentedGroup.of 2 : PresentedGroup relsR) ^ 2 = 1 ∧
    ((PresentedGroup.of 1 : PresentedGroup relsR) * PresentedGroup.of 0) ^ 3 *
      (PresentedGroup.of 0 * PresentedGroup.of 2) ^ 2 = 1 := by
  have k : ∀ x ∈ relsR, PresentedGroup.mk relsR x = 1 := fun x hx =>
    PresentedGroup.mk_eq_one_iff.2 (Subgroup.subset_normalClosure hx)
  exact ⟨k (.of 0 ^ 2) (by simp [relsR]), k (.of 1 ^ 2) (by simp [relsR]),
    k (.of 2 ^ 2) (by simp [relsR]),
    k ((.of 1 * .of 0) ^ 3 * (.of 0 * .of 2) ^ 2) (by simp [relsR])⟩

/-- `r̃₁ ↦ r̃₀ρ̃`, `r̃_∞ ↦ σ̃r̃₀`. -/
def ofR : PresentedGroup relsR →* GLt :=
  PresentedGroup.toGroup (f := ![tg, tg * rg, sg * tg]) (by
    obtain ⟨r1, r2, r3, r4⟩ := glt_relations
    obtain ⟨h1, h2, h3⟩ := words_rho r1 r2 r3 r4
    rintro _ (rfl | rfl | rfl | rfl)
    · simpa using r1
    · simpa using h1
    · simpa using h2
    · simpa using h3)

lemma ofR_apply : ofR (PresentedGroup.of 0) = tg ∧ ofR (PresentedGroup.of 1) = tg * rg ∧
    ofR (PresentedGroup.of 2) = sg * tg :=
  ⟨PresentedGroup.toGroup.of .., PresentedGroup.toGroup.of .., PresentedGroup.toGroup.of ..⟩

/-- `ρ̃ ↦ r̃₀r̃₁`, `σ̃ ↦ r̃_∞r̃₀`. -/
def toR : GLt →* PresentedGroup relsR :=
  have h := words_r relR.1 relR.2.1 relR.2.2.1 relR.2.2.2
  gltHom _ _ _ relR.1 h.1 h.2.1 h.2.2

lemma toR_apply : toR rg = PresentedGroup.of 0 * PresentedGroup.of 1 ∧
    toR sg = PresentedGroup.of 2 * PresentedGroup.of 0 ∧ toR tg = PresentedGroup.of 0 := by
  unfold toR
  exact ⟨gltHom_0 .., gltHom_1 .., gltHom_2 ..⟩

/-- P. 31: the third presentation of `GL(2, ℤ)~`, by `r̃₀`, `r̃₁`, `r̃_∞`. The page does not say
which elements these are; here `r̃₁ = r̃₀ρ̃` and `r̃_∞ = σ̃r̃₀`, as in the last formulas of p. 30.
The exponent of `r̃₀r̃_∞` is overwritten; `2` agrees with these elements. -/
@[montpellier "144, 31"]
def equivGLR : PresentedGroup relsR ≃* GLt :=
  MonoidHom.toMulEquiv ofR toR
    (by
      obtain ⟨a0, a1, a2⟩ := ofR_apply
      obtain ⟨b0, b1, b2⟩ := toR_apply
      have h0 : toR (ofR (PresentedGroup.of 0)) = PresentedGroup.of 0 := by rw [a0, b2]
      have h1 : toR (ofR (PresentedGroup.of 1)) = PresentedGroup.of 1 := by
        rw [a1, map_mul, b0, b2, ← mul_assoc, ← sq, relR.1, one_mul]
      have h2 : toR (ofR (PresentedGroup.of 2)) = PresentedGroup.of 2 := by
        rw [a2, map_mul, b1, b2, mul_assoc, ← sq, relR.1, mul_one]
      refine PresentedGroup.ext fun i => ?_
      fin_cases i
      exacts [h0, h1, h2])
    (by
      obtain ⟨a0, a1, a2⟩ := ofR_apply
      obtain ⟨b0, b1, b2⟩ := toR_apply
      have ht := glt_relations.1
      refine glt_ext ?_ ?_ ?_
      · rw [MonoidHom.comp_apply, b0, map_mul, a0, a1, ← mul_assoc, ← sq, ht, one_mul]
        rfl
      · rw [MonoidHom.comp_apply, b1, map_mul, a0, a2, mul_assoc, ← sq, ht, mul_one]
        rfl
      · rw [MonoidHom.comp_apply, b2, a0]
        rfl)

/-! ### Page 157 -/

/-- Two presentations on the same generators, each family of relators being trivial in the group of
the other, define the same group. -/
def presCongr {α : Type*} {A B : Set (FreeGroup α)} (h : ∀ x ∈ A, PresentedGroup.mk B x = 1)
    (h' : ∀ x ∈ B, PresentedGroup.mk A x = 1) : PresentedGroup A ≃* PresentedGroup B :=
  have e : ∀ C : Set (FreeGroup α), FreeGroup.lift (PresentedGroup.of (rels := C)) =
      PresentedGroup.mk C := fun _ => FreeGroup.ext_hom _ _ fun _ => FreeGroup.lift_apply_of
  MonoidHom.toMulEquiv
    (PresentedGroup.toGroup (f := PresentedGroup.of) fun x hx => by rw [e B]; exact h x hx)
    (PresentedGroup.toGroup (f := PresentedGroup.of) fun x hx => by rw [e A]; exact h' x hx)
    (PresentedGroup.ext fun a => by
      rw [MonoidHom.comp_apply, PresentedGroup.toGroup.of, PresentedGroup.toGroup.of]
      rfl)
    (PresentedGroup.ext fun a => by
      rw [MonoidHom.comp_apply, PresentedGroup.toGroup.of, PresentedGroup.toGroup.of]
      rfl)

lemma mk_rel {α : Type*} {A : Set (FreeGroup α)} {x : FreeGroup α} (h : x ∈ A) :
    PresentedGroup.mk A x = 1 := PresentedGroup.mk_eq_one_iff.2 (Subgroup.subset_normalClosure h)

/-- The relators of `ρ³ = σ²`, `σ⁴ = 1`; the generators `false`, `true` are `ρ`, `σ`. -/
def rels157SL : Set (FreeGroup Bool) := {.of false ^ 3 * (.of true ^ 2)⁻¹, .of true ^ 4}

lemma four_iff_six {G : Type*} [Group G] {x y : G} (h : x ^ 3 = y ^ 2) :
    y ^ 4 = 1 ↔ x ^ 3 * x ^ 3 = 1 := by
  rw [h, ← pow_add]

/-- P. 157: `SL(2, ℤ) = ⟨ρ, σ ∣ ρ³ = σ², σ⁴ (= ρ⁶) = 1⟩`. -/
@[montpellier "144, 157"]
def pres157SL : PresentedGroup rels157SL ≃* SL(2, ℤ) :=
  (presCongr (A := rels157SL) (B := relsSL)
    (by
      have h2 := mk_rel (A := relsSL) (x := .of false ^ 3 * (.of true ^ 2)⁻¹) (by simp [relsSL])
      have h1 := mk_rel (A := relsSL) (x := .of false ^ 3 * .of false ^ 3) (by simp [relsSL])
      rintro _ (rfl | rfl)
      · exact h2
      · simp only [map_mul, map_inv, map_pow, mul_inv_eq_one] at h1 h2 ⊢
        exact (four_iff_six h2).2 h1)
    (by
      have h2 := mk_rel (A := rels157SL) (x := .of false ^ 3 * (.of true ^ 2)⁻¹)
        (by simp [rels157SL])
      have h1 := mk_rel (A := rels157SL) (x := .of true ^ 4) (by simp [rels157SL])
      rintro _ (rfl | rfl)
      · simp only [map_mul, map_inv, map_pow, mul_inv_eq_one] at h1 h2 ⊢
        exact (four_iff_six h2).1 h1
      · exact h2)).trans presSL

/-- The relators of `ρ³ = σ²`, `σ⁴ = 1`, `r₀² = 1`, `r₀(ρ) = ρ⁻¹`, `r₀(σ) = σ⁻¹`; the generators
`0`, `1`, `2` are `ρ`, `σ`, `r₀`. -/
def rels157GL : Set (FreeGroup (Fin 3)) :=
  {.of 0 ^ 3 * (.of 1 ^ 2)⁻¹, .of 1 ^ 4, .of 2 ^ 2, .of 2 * .of 0 * (.of 2)⁻¹ * .of 0,
    .of 2 * .of 1 * (.of 2)⁻¹ * .of 1}

/-- P. 157: `GL(2, ℤ)` by the generators `ρ`, `σ`, `r₀`. -/
@[montpellier "144, 157"]
def pres157GL : PresentedGroup rels157GL ≃* GL (Fin 2) ℤ :=
  (presCongr (A := rels157GL) (B := relsGL)
    (by
      have h2 := mk_rel (A := relsGL) (x := .of 0 ^ 3 * (.of 1 ^ 2)⁻¹) (by simp [relsGL])
      have h1 := mk_rel (A := relsGL) (x := .of 0 ^ 3 * .of 0 ^ 3) (by simp [relsGL])
      rintro _ (rfl | rfl | rfl | rfl | rfl)
      · exact h2
      · simp only [map_mul, map_inv, map_pow, mul_inv_eq_one] at h1 h2 ⊢
        exact (four_iff_six h2).2 h1
      all_goals exact mk_rel (by simp [relsGL]))
    (by
      have h2 := mk_rel (A := rels157GL) (x := .of 0 ^ 3 * (.of 1 ^ 2)⁻¹) (by simp [rels157GL])
      have h1 := mk_rel (A := rels157GL) (x := .of 1 ^ 4) (by simp [rels157GL])
      rintro _ (rfl | rfl | rfl | rfl | rfl)
      · simp only [map_mul, map_inv, map_pow, mul_inv_eq_one] at h1 h2 ⊢
        exact (four_iff_six h2).1 h1
      · exact h2
      all_goals exact mk_rel (by simp [rels157GL]))).trans presGL

/-- The relators of `r₀² = r₁² = r_∞² = 1`, `(r₀r_∞)² = (r₁r₀)³`, `(r₀r_∞)⁴ = 1`; the generators
`0`, `1`, `2` are `r₀`, `r₁`, `r_∞`. -/
def rels157R : Set (FreeGroup (Fin 3)) :=
  {.of 0 ^ 2, .of 1 ^ 2, .of 2 ^ 2, (.of 0 * .of 2) ^ 2 * ((.of 1 * .of 0) ^ 3)⁻¹,
    (.of 0 * .of 2) ^ 4}

/-- P. 157: `GL(2, ℤ)` by the generators `r₀`, `r₁`, `r_∞`. -/
@[montpellier "144, 157"]
def pres157GLr : PresentedGroup rels157R ≃* GL (Fin 2) ℤ :=
  (presCongr (A := rels157R) (B := relsGam)
    (by
      have h2 := mk_rel (A := relsGam) (x := (.of 0 * .of 2) ^ 2 * ((.of 1 * .of 0) ^ 3)⁻¹)
        (by simp [relsGam])
      have h1 := mk_rel (A := relsGam) (x := (.of 1 * .of 0) ^ 3 * (.of 1 * .of 0) ^ 3)
        (by simp [relsGam])
      rintro _ (rfl | rfl | rfl | rfl | rfl)
      · exact mk_rel (by simp [relsGam])
      · exact mk_rel (by simp [relsGam])
      · exact mk_rel (by simp [relsGam])
      · exact h2
      simp only [map_mul, map_inv, map_pow, mul_inv_eq_one] at h1 h2 ⊢
      exact (four_iff_six h2.symm).2 h1)
    (by
      have h2 := mk_rel (A := rels157R) (x := (.of 0 * .of 2) ^ 2 * ((.of 1 * .of 0) ^ 3)⁻¹)
        (by simp [rels157R])
      have h1 := mk_rel (A := rels157R) (x := (.of 0 * .of 2) ^ 4) (by simp [rels157R])
      rintro _ (rfl | rfl | rfl | rfl | rfl)
      · exact mk_rel (by simp [rels157R])
      · exact mk_rel (by simp [rels157R])
      · exact mk_rel (by simp [rels157R])
      · exact h2
      simp only [map_mul, map_inv, map_pow, mul_inv_eq_one] at h1 h2 ⊢
      exact (four_iff_six h2.symm).1 h1)).trans presGam

/-- The relators of `ε₀ε₁ε₀ = ε₁ε₀ε₁`, `(ε₁ε₀)⁶ = 1`. -/
def rels157E : Set (FreeGroup (Fin 2)) := {braidRel, (.of 1 * .of 0) ^ 6}

lemma rel157E : (PresentedGroup.of 0 : PresentedGroup rels157E) * PresentedGroup.of 1 *
      PresentedGroup.of 0 = PresentedGroup.of 1 * PresentedGroup.of 0 * PresentedGroup.of 1 ∧
    ((PresentedGroup.of 1 : PresentedGroup rels157E) * PresentedGroup.of 0) ^ 6 = 1 :=
  ⟨mul_inv_eq_one.1 (mk_rel (A := rels157E) (x := braidRel) (by simp [rels157E])),
    mk_rel (A := rels157E) (x := (.of 1 * .of 0) ^ 6) (by simp [rels157E])⟩

lemma cube_eq_sq {G : Type*} [Group G] {a b : G} (h : a * b * a = b * a * b) :
    (b * a) ^ 3 = (a * b * a) ^ 2 := by
  calc (b * a) ^ 3 = (b * a * b) * (a * b * a) := by
        rw [pow_succ, sq]
        simp only [mul_assoc]
    _ = (a * b * a) ^ 2 := by rw [← h, sq]

/-- `ε₀ ↦ σρ`, `ε₁ ↦ ρσ`. -/
def of157E : PresentedGroup rels157E →* SL(2, ℤ) :=
  PresentedGroup.toGroup (f := ![slProj e0t, slProj e1t]) (by
    obtain ⟨-, -, -, h1, h2, h3⟩ := eps_relations
    rintro _ (rfl | rfl)
    · simp only [braidRel, map_mul, map_inv, FreeGroup.lift_apply_of, Matrix.cons_val]
      rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, h2, h3, mul_inv_cancel]
    · simp only [map_mul, map_pow, FreeGroup.lift_apply_of, Matrix.cons_val]
      rw [← map_mul, h1, map_inv, slProj, sltHom_rt]
      decide +kernel)

lemma of157E_apply : of157E (PresentedGroup.of 0) = slProj e0t ∧
    of157E (PresentedGroup.of 1) = slProj e1t :=
  ⟨PresentedGroup.toGroup.of .., PresentedGroup.toGroup.of ..⟩

/-- P. 157: `SL(2, ℤ) = ⟨ε₀, ε₁ ∣ ε₀ε₁ε₀ = ε₁ε₀ε₁, (ε₁ε₀)⁶ = 1⟩`. -/
@[montpellier "144, 157"]
def pres157SLeps : PresentedGroup rels157E ≃* SL(2, ℤ) :=
  MonoidHom.toMulEquiv of157E (slLift _ _ (cube_eq_sq rel157E.1) rel157E.2)
    (by
      obtain ⟨a0, a1⟩ := of157E_apply
      obtain ⟨b0, b1⟩ := slLift_rhoZ _ _ (cube_eq_sq rel157E.1) rel157E.2
      have h0 : slLift _ _ (cube_eq_sq rel157E.1) rel157E.2 (of157E (PresentedGroup.of 0)) =
          PresentedGroup.of 0 := by
        rw [a0, e0t, slProj, map_mul, sltHom_rt, sltHom_st, map_mul, map_inv, b0, b1]
        group
      have h1 : slLift _ _ (cube_eq_sq rel157E.1) rel157E.2 (of157E (PresentedGroup.of 1)) =
          PresentedGroup.of 1 := by
        rw [a1, e1t, slProj, map_mul, sltHom_rt, sltHom_st, map_mul, map_inv, b0, b1, rel157E.1]
        group
      refine PresentedGroup.ext fun i => ?_
      fin_cases i
      exacts [h0, h1])
    (by
      obtain ⟨a0, a1⟩ := of157E_apply
      obtain ⟨b0, b1⟩ := slLift_rhoZ _ _ (cube_eq_sq rel157E.1) rel157E.2
      obtain ⟨-, -, -, h1, -, h3⟩ := eps_relations
      refine hom_ext_of_closure closure_rhoZ_sigmaZ ?_ ?_
      · rw [MonoidHom.comp_apply, b0, map_mul, a0, a1, ← map_mul, h1, map_inv, slProj, sltHom_rt,
          inv_inv]
        rfl
      · rw [MonoidHom.comp_apply, b1, map_mul, map_mul, a0, a1, ← map_mul, ← map_mul, h3, slProj,
          sltHom_st]
        rfl)

/-- The relators of `r₀² = 1`, `r₀(ε₀) = ε₁⁻¹`, `r₀(ε₁) = ε₀⁻¹`, `ε₀ε₁ε₀ = ε₁ε₀ε₁`, `(ε₁ε₀)⁶ = 1`;
the generators `0`, `1`, `2` are `ε₀`, `ε₁`, `r₀`. -/
def rels157GE : Set (FreeGroup (Fin 3)) := insert ((.of 1 * .of 0) ^ 6) relsEps

lemma rel157GE : (PresentedGroup.of 2 : PresentedGroup rels157GE) ^ 2 = 1 ∧
    (PresentedGroup.of 0 : PresentedGroup rels157GE) * PresentedGroup.of 1 * PresentedGroup.of 0 =
      PresentedGroup.of 1 * PresentedGroup.of 0 * PresentedGroup.of 1 ∧
    (PresentedGroup.of 2 : PresentedGroup rels157GE) * PresentedGroup.of 0 *
      (PresentedGroup.of 2)⁻¹ = (PresentedGroup.of 1)⁻¹ ∧
    (PresentedGroup.of 2 : PresentedGroup rels157GE) * PresentedGroup.of 1 *
      (PresentedGroup.of 2)⁻¹ = (PresentedGroup.of 0)⁻¹ ∧
    ((PresentedGroup.of 1 : PresentedGroup rels157GE) * PresentedGroup.of 0) ^ 6 = 1 := by
  have k : ∀ x ∈ rels157GE, PresentedGroup.mk rels157GE x = 1 := fun x hx => mk_rel hx
  exact ⟨k (.of 2 ^ 2) (by simp [rels157GE, relsEps]),
    mul_inv_eq_one.1 (k (.of 0 * .of 1 * .of 0 * (.of 1 * .of 0 * .of 1)⁻¹)
      (by simp [rels157GE, relsEps])),
    eq_inv_of_mul_eq_one_left (k (.of 2 * .of 0 * (.of 2)⁻¹ * .of 1)
      (by simp [rels157GE, relsEps])),
    eq_inv_of_mul_eq_one_left (k (.of 2 * .of 1 * (.of 2)⁻¹ * .of 0)
      (by simp [rels157GE, relsEps])),
    k ((.of 1 * .of 0) ^ 6) (by simp [rels157GE])⟩

lemma lift_glProj_ofEps : FreeGroup.lift (fun i => glProj (ofEps (PresentedGroup.of i))) =
    (glProj.comp ofEps).comp (PresentedGroup.mk relsEps) :=
  FreeGroup.ext_hom _ _ fun _ => FreeGroup.lift_apply_of

/-- `ε₀ ↦ σρ`, `ε₁ ↦ ρσ`, `r₀ ↦ r₀ = τ'`. -/
def of157GE : PresentedGroup rels157GE →* GL (Fin 2) ℤ :=
  PresentedGroup.toGroup (f := fun i => glProj (ofEps (PresentedGroup.of i))) (by
    obtain ⟨a0, a1, -⟩ := ofEps_apply
    obtain ⟨p0, p1, -⟩ := glProj_apply
    rintro x (rfl | hx)
    · simp only [map_mul, map_pow, FreeGroup.lift_apply_of]
      rw [a0, a1, map_mul, map_mul, p0, p1]
      decide +kernel
    · rw [lift_glProj_ofEps, MonoidHom.comp_apply, mk_rel hx, map_one])

lemma of157GE_of (i : Fin 3) : of157GE (PresentedGroup.of i) =
    glProj (ofEps (PresentedGroup.of i)) := PresentedGroup.toGroup.of ..

/-- `ρ ↦ (ε₁ε₀)⁻¹`, `σ ↦ ε₀ε₁ε₀`, `τ' ↦ r₀`, in the presentation of p. 30. -/
def to157GE : PresentedGroup relsGL →* PresentedGroup rels157GE :=
  have h := words_eps rel157GE.2.1 rel157GE.2.2.1 rel157GE.2.2.2.1
  have h1 : ((PresentedGroup.of 1 : PresentedGroup rels157GE) * PresentedGroup.of 0)⁻¹ ^ 3 *
      (PresentedGroup.of 1 * PresentedGroup.of 0)⁻¹ ^ 3 = 1 := by
    rw [← pow_add, inv_pow, inv_eq_one]
    exact rel157GE.2.2.2.2
  homGL _ _ _ h1 (mul_left_cancel (h1.trans h.1.symm)) h.2.1 h.2.2 rel157GE.1

lemma to157GE_apply :
    to157GE (PresentedGroup.of 0) = (PresentedGroup.of 1 * PresentedGroup.of 0)⁻¹ ∧
      to157GE (PresentedGroup.of 1) =
        PresentedGroup.of 0 * PresentedGroup.of 1 * PresentedGroup.of 0 ∧
      to157GE (PresentedGroup.of 2) = PresentedGroup.of 2 := by
  unfold to157GE
  exact ⟨homGL_0 .., homGL_1 .., homGL_2 ..⟩

/-- P. 157: `GL(2, ℤ)` by the generators `r₀`, `ε₀`, `ε₁`. -/
@[montpellier "144, 157"]
def pres157GLeps : PresentedGroup rels157GE ≃* GL (Fin 2) ℤ :=
  MonoidHom.toMulEquiv of157GE (to157GE.comp presGL.symm.toMonoidHom)
    (by
      obtain ⟨a0, a1, a2⟩ := ofEps_apply
      obtain ⟨p0, p1, p2⟩ := glProj_apply
      obtain ⟨b0, b1, b2⟩ := to157GE_apply
      obtain ⟨c0, c1, c2⟩ := presGL_apply
      have h0 : to157GE (presGL.symm (of157GE (PresentedGroup.of 0))) = PresentedGroup.of 0 := by
        rw [of157GE_of, a0, map_mul, p0, p1, ← c0, ← c1, ← map_mul, presGL.symm_apply_apply,
          map_mul, b0, b1]
        group
      have h1 : to157GE (presGL.symm (of157GE (PresentedGroup.of 1))) = PresentedGroup.of 1 := by
        rw [of157GE_of, a1, map_mul, p0, p1, ← c0, ← c1, ← map_mul, presGL.symm_apply_apply,
          map_mul, b0, b1, rel157GE.2.1]
        group
      have h2 : to157GE (presGL.symm (of157GE (PresentedGroup.of 2))) = PresentedGroup.of 2 := by
        rw [of157GE_of, a2, p2, ← c2, presGL.symm_apply_apply, b2]
      refine PresentedGroup.ext fun i => ?_
      fin_cases i
      exacts [h0, h1, h2])
    (by
      obtain ⟨a0, a1, a2⟩ := ofEps_apply
      obtain ⟨p0, p1, p2⟩ := glProj_apply
      obtain ⟨b0, b1, b2⟩ := to157GE_apply
      obtain ⟨c0, c1, c2⟩ := presGL_apply
      have h : of157GE.comp to157GE = presGL.toMonoidHom := by
        have h0 : of157GE (to157GE (PresentedGroup.of 0)) = presGL (PresentedGroup.of 0) := by
          rw [b0, c0, map_inv, map_mul, of157GE_of, of157GE_of, a0, a1, map_mul, map_mul, p0, p1]
          decide +kernel
        have h1 : of157GE (to157GE (PresentedGroup.of 1)) = presGL (PresentedGroup.of 1) := by
          rw [b1, c1, map_mul, map_mul, of157GE_of, of157GE_of, a0, a1, map_mul, map_mul, p0, p1]
          decide +kernel
        have h2 : of157GE (to157GE (PresentedGroup.of 2)) = presGL (PresentedGroup.of 2) := by
          rw [b2, c2, of157GE_of, a2, p2]
        refine PresentedGroup.ext fun i => ?_
        fin_cases i
        exacts [h0, h1, h2]
      refine MonoidHom.ext fun g => ?_
      exact (DFunLike.congr_fun h (presGL.symm g)).trans (presGL.apply_symm_apply g))

end Grothendieck.Folder144
