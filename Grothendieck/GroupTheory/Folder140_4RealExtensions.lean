/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.GroupTheory.Folder140_4RealCovering
import Grothendieck.Attr

/-!
# Folder 140-4, pages 227 to 231: the extensions of `GL(2, ℝ)^{±1}`, `GL(2, ℤ)`, and the
inverse images of the finite subgroups

`Folder140_4RealCovering` has the group `SL(2, ℝ)~` (`SLRt`) of the pairs of a matrix and a lift of
its action on the circle, its topology and the Proposition of page 228. Here:

* `kerEquivG`, `projG_surjective`: the extension (13) of page 228,
  `1 → ℤ → GL(2, ℝ)^{±1}~ → GL(2, ℝ)^{±1} → 1`, for `GL(2, ℝ)^{±1} = {det u ∈ {±1}}`, (8) of
  page 227; `range_inclSG`: it induces (14) above `SL(2, ℝ)`;
* `glEquiv`, `slEquiv`: the groups `GL(2, ℤ)~` and `SL(2, ℤ)~` of `Folder140_4Covering` are the
  inverse images of `GL(2, ℤ)` and `SL(2, ℤ)`, which is their definition on page 230;
* `cor1`, `cor1_equiv` (page 229, Cor. 1, and page 230): the inverse image in `SL(2, ℝ)~` of a
  finite subgroup of order `n` is infinite cyclic, with a unique generator `ω` such that
  `ωⁿ = ω₀′`;
* `center_eq` (page 229, margin): the centre of `SL(2, ℝ)~` is `ω₀^ℤ`, `ω₀² = ω₀′`;
* `cor2` (page 229, Cor. 2): `g ∈ GL(2, ℝ)⁻¹` acts by `ω₀ ↦ ω₀⁻¹`, `ω₀′ ↦ ω₀′⁻¹`;
* `comap_Lrho`, `comap_Lsigma` (page 230): the inverse images of `L_ρ ≃ ℤ/6`, `L_σ ≃ ℤ/4` in
  `GL(2, ℤ)~` are infinite cyclic;
* `existsUnique_18`, `existsUnique_20` (page 231): the pairs `(ρ̃, σ̃)` with `ρ̃³ = σ̃⁻²` are a
  torsor under `ℤ`, and (20) determines one pair.

Page 229 takes `F` cyclic in Cor. 1 and conjugates it into the circle. The proof here takes the
least positive value at `0` of the lifts, needs no conjugation, and gives the statement for every
finite subgroup.

The exponents of (18), page 231, are `2n` and `3n` on the page, where (17) reads `ρ̃³ = σ̃⁻²`; with
this sign of (17) they are `2n` and `−3n` (`IsPair17.act`, `p231_18_exponent_fails`).

The pages were read on the Montpellier facsimile; page numbers are ours (the archivists').

## References

* A. Grothendieck, cote 140-4, pp. 227–231; `docs/review/folder-140-inventory.md`
-/

@[expose] public noncomputable section

namespace Grothendieck.Folder140_4RealCovering

open Folder140_4Covering
open scoped MatrixGroups

/-! ## The lift determines the matrix -/

lemma cov_surjective : Function.Surjective cov := fun z =>
  ⟨(z : ℂ).arg / (2 * Real.pi), by
    rw [cov_eq_exp, mul_div_cancel₀ _ Real.two_pi_pos.ne', Circle.exp_arg]⟩

/-- A matrix which acts trivially on the half-lines is a positive scalar. -/
lemma eq_smul_one_of_isLiftR_id {A : Matrix (Fin 2) (Fin 2) ℝ} (h : IsLiftR A id) :
    ∃ k : ℝ, 0 < k ∧ A = k • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  have key : ∀ z : ℂ, z ≠ 0 → ∃ k : ℝ, 0 < k ∧ linR A z = k * z := by
    intro z hz
    obtain ⟨t, ht⟩ := cov_surjective (unitOf z hz)
    obtain ⟨c, hc, h1⟩ := (cov_eq_unitOf_iff hz t).1 ht
    obtain ⟨k, hk, h2⟩ := h t
    refine ⟨k, hk, ?_⟩
    rw [h1, linR_smul, h2, id_eq]
    ring
  obtain ⟨k, hk, h1⟩ := key 1 one_ne_zero
  obtain ⟨l, -, h2⟩ := key Complex.I Complex.I_ne_zero
  obtain ⟨m, -, h3⟩ := key (1 + Complex.I) (by simp [Complex.ext_iff])
  simp only [linR, Complex.ext_iff, Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.one_re,
    Complex.one_im, Complex.I_re, Complex.I_im, Complex.add_re, Complex.add_im, mul_one, mul_zero,
    add_zero, zero_add, Complex.ofReal_re, Complex.ofReal_im] at h1 h2 h3
  refine ⟨k, hk, ?_⟩
  have h4 : A 1 1 = k := by linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h1.1, h1.2, h2.1, h4]

lemma eq_one_of_isLiftR_id {A : Matrix (Fin 2) (Fin 2) ℝ} (h : IsLiftR A id)
    (hA : A.det = 1 ∨ A.det = -1) : A = 1 := by
  obtain ⟨k, hk, rfl⟩ := eq_smul_one_of_isLiftR_id h
  rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin] at hA
  have h1 : k = 1 := by
    rcases hA with h | h
    · nlinarith
    · nlinarith
  rw [h1, one_smul]

lemma lift_injective {p q : SLRt} (h : ∀ t, lift p t = lift q t) : p = q := by
  refine (inv_mul_eq_one.1 ?_).symm
  have h1 : lift (q⁻¹ * p) = Homeomorph.refl ℝ := by
    ext t
    rw [lift_mul, h, ← lift_mul, inv_mul_cancel]
    rfl
  have h2 := isLiftR_lift (q⁻¹ * p)
  rw [h1] at h2
  refine slrt_ext (t₀ := 0) (Subtype.ext ?_) (by rw [h1]; rfl)
  exact eq_one_of_isLiftR_id h2 (.inl (projR (q⁻¹ * p)).det_coe)

/-! ## The centre of `SL(2, ℝ)~` -/

/-- `ω₀`, the translation by `1/2`, a lift of `−1`: page 229, margin. -/
@[montpellier "140-4, 229"]
def omegaR : SLRt := rotLift (.ofAdd (1 / 2))

lemma lift_omegaR (t : ℝ) : lift omegaR t = t + 1 / 2 := rfl

/-- `ω₀² = ω₀′`, page 229, margin. -/
@[montpellier "140-4, 229"]
lemma omegaR_sq : omegaR ^ 2 = omegaR' := by
  rw [omegaR, omegaR', ← map_pow, ← ofAdd_nsmul]
  norm_num

lemma projR_omegaR : projR omegaR = -1 := by
  apply Subtype.ext
  change (iwM (cov (1 / 2)) 0 0).val = -1
  have h : (cov (1 / 2) : ℂ) = -1 := e_half
  generalize cov (1 / 2) = z at h ⊢
  ext i j
  fin_cases i <;> fin_cases j <;> simp [iwM, h]

lemma omegaR_comm (p : SLRt) : p * omegaR = omegaR * p :=
  lift_injective fun t => by
    rw [lift_mul, lift_mul, lift_omegaR, lift_omegaR, lift_add_half]

/-- The centre of `SL(2, ℝ)~` is `ω₀^ℤ`: page 229. -/
@[montpellier "140-4, 229"]
theorem center_eq : Subgroup.center SLRt = Subgroup.zpowers omegaR := by
  apply le_antisymm
  · intro p hp
    have h1 : projR p ∈ Subgroup.center SL(2, ℝ) := by
      rw [Subgroup.mem_center_iff] at hp ⊢
      intro u
      obtain ⟨q, rfl⟩ := projR_surjective u
      rw [← map_mul, hp, map_mul]
    obtain ⟨r, hr, h2⟩ := Matrix.SpecialLinearGroup.mem_center_iff.1 h1
    rw [Fintype.card_fin] at hr
    rcases mul_self_eq_one_iff.1 ((sq r).symm.trans hr) with rfl | rfl
    · obtain ⟨n, hn⟩ := exists_of_mem_ker (p := p) (Subtype.ext (by
        rw [← h2, map_one]
        rfl))
      rw [hn, ← omegaR_sq]
      exact Subgroup.zpow_mem _ (Subgroup.pow_mem _ (Subgroup.mem_zpowers _) 2) n
    · obtain ⟨n, hn⟩ := exists_of_mem_ker (p := p * omegaR) (by
        rw [map_mul, projR_omegaR, mul_neg_one, neg_eq_iff_eq_neg]
        apply Subtype.ext
        rw [← h2, map_neg, map_one]
        rfl)
      rw [eq_mul_inv_of_mul_eq hn, ← omegaR_sq]
      exact Subgroup.mul_mem _ (Subgroup.zpow_mem _ (Subgroup.pow_mem _
        (Subgroup.mem_zpowers _) 2) n) (Subgroup.inv_mem _ (Subgroup.mem_zpowers _))
  · rw [Subgroup.zpowers_le, Subgroup.mem_center_iff]
    exact omegaR_comm

/-! ## Cor. 1: the inverse images of the finite subgroups -/

section Finite

variable {F : Subgroup SL(2, ℝ)}

lemma lift_pow (p : SLRt) (k : ℕ) (t : ℝ) : lift (p ^ k) t = (lift p)^[k] t := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih => rw [pow_succ, lift_mul, ih, Function.iterate_succ_apply]

/-- `SL(2, ℝ)~` is torsion-free. -/
lemma eq_one_of_pow_eq_one {p : SLRt} {k : ℕ} (hk : 0 < k) (h : p ^ k = 1) : p = 1 := by
  refine lift_injective fun t => ?_
  rw [lift_one']
  have h1 : (lift p)^[k] t = t := by rw [← lift_pow, h, lift_one']
  rcases lt_trichotomy (lift p t) t with h2 | h2 | h2
  · have h3 := (strictMono_lift p).strictAnti_iterate_of_map_lt h2 hk
    simp only [Function.iterate_zero, id_eq, h1, lt_irrefl] at h3
  · exact h2
  · have h3 := (strictMono_lift p).strictMono_iterate_of_lt_map h2 hk
    simp only [Function.iterate_zero, id_eq, h1, lt_irrefl] at h3

lemma exists_pow_card [Finite F] {p : SLRt} (hp : projR p ∈ F) :
    ∃ m : ℤ, p ^ Nat.card F = omegaR' ^ m := by
  refine exists_of_mem_ker ?_
  rw [map_pow]
  exact congrArg Subtype.val (pow_card_eq_one' (x := (⟨projR p, hp⟩ : F)))

/-- The inverse image of a finite subgroup acts freely on `ℝ`. -/
lemma eq_one_of_lift_zero [Finite F] {p : SLRt} (hp : projR p ∈ F) (h : lift p 0 = 0) :
    p = 1 := by
  obtain ⟨m, hm⟩ := exists_pow_card hp
  refine eq_one_of_pow_eq_one (Nat.card_pos (α := F)) ?_
  have h1 : lift (p ^ Nat.card F) 0 = 0 := by rw [lift_pow, Function.iterate_fixed h]
  rw [hm, lift_omegaR'_zpow, zero_add] at h1
  rw [hm, Int.cast_eq_zero.1 h1, zpow_zero]

/-- The values at `0` of the powers of an element with a positive value are increasing. -/
lemma strictMono_zpow {w : SLRt} (hw : 0 < lift w 0) :
    StrictMono fun k : ℤ => lift (w ^ k) 0 := by
  refine strictMono_int_of_lt_succ fun k => ?_
  rw [zpow_add_one, lift_mul]
  exact strictMono_lift (w ^ k) hw

lemma exists_generator (F : Subgroup SL(2, ℝ)) [Finite F] :
    ∃ w : SLRt, 0 < lift w 0 ∧ F.comap projR = Subgroup.zpowers w := by
  let T : Set SLRt := {p | projR p ∈ F ∧ 0 < lift p 0 ∧ lift p 0 ≤ 1}
  have hT : T.Finite := by
    refine Set.Finite.of_finite_image ((Set.toFinite (F : Set SL(2, ℝ))).subset
      (Set.image_subset_iff.2 fun p hp => hp.1)) fun p hp q hq h => ?_
    obtain ⟨m, hm⟩ := exists_of_mem_ker (p := p * q⁻¹) (by rw [map_mul, map_inv, h,
      mul_inv_cancel])
    have h1 : p = omegaR' ^ m * q := (eq_mul_inv_iff_mul_eq.1 hm.symm).symm
    have h2 : lift p 0 = lift q 0 + m := by rw [h1, lift_mul, lift_omegaR'_zpow]
    have h3 : (m : ℝ) < 1 := by linarith [hp.2.2, hq.2.1]
    have h4 : (-1 : ℝ) < m := by linarith [hp.2.1, hq.2.2]
    have h5 : m = 0 := by
      have : m < 1 := by exact_mod_cast h3
      have : -1 < m := by exact_mod_cast h4
      omega
    rw [h1, h5, zpow_zero, one_mul]
  have hne : T.Nonempty := by
    refine ⟨omegaR', ?_, ?_⟩
    · rw [← zpow_one omegaR', projR_omegaR'_zpow]
      exact F.one_mem
    · rw [← zpow_one omegaR', lift_omegaR'_zpow]
      simp
  obtain ⟨w, hwT, hmin⟩ := Set.exists_min_image T (fun p => lift p 0) hT hne
  have hw : 0 < lift w 0 := hwT.2.1
  refine ⟨w, hw, le_antisymm (fun p hp => ?_) ((Subgroup.zpowers_le).2 hwT.1)⟩
  have hp : projR p ∈ F := hp
  have hmono := strictMono_zpow hw
  obtain ⟨m, hm⟩ := exists_pow_card hwT.1
  have hn : (0 : ℤ) < Nat.card F := by exact_mod_cast Nat.card_pos (α := F)
  have hv : ∀ j : ℤ, lift (w ^ ((Nat.card F : ℤ) * j)) 0 = m * j := by
    intro j
    rw [zpow_mul, zpow_natCast, hm, ← zpow_mul, lift_omegaR'_zpow, zero_add, Int.cast_mul]
  have hm1 : (1 : ℝ) ≤ m := by
    have h1 := hmono hn
    have h2 := hv 1
    simp only [mul_one, zpow_zero, lift_one', Int.cast_one] at h1 h2
    rw [h2] at h1
    exact_mod_cast h1
  obtain ⟨k, hk, hk2⟩ := Int.exists_greatest_of_bdd (P := fun k => lift (w ^ k) 0 ≤ lift p 0)
    (by
      refine ⟨(Nat.card F : ℤ) * (⌈|lift p 0|⌉ + 1), fun z hz => ?_⟩
      refine (hmono.lt_iff_lt.1 (hz.trans_lt ?_)).le
      rw [hv]
      have h1 := Int.le_ceil |lift p 0|
      have h2 := le_abs_self (lift p 0)
      have h3 := abs_nonneg (lift p 0)
      push_cast
      nlinarith)
    (by
      refine ⟨(Nat.card F : ℤ) * (-⌈|lift p 0|⌉), ?_⟩
      rw [hv]
      have h1 := Int.le_ceil |lift p 0|
      have h2 := neg_abs_le (lift p 0)
      have h3 := abs_nonneg (lift p 0)
      push_cast
      nlinarith)
  have hg : lift (w ^ k) (lift ((w ^ k)⁻¹ * p) 0) = lift p 0 := by
    rw [← lift_mul, mul_inv_cancel_left]
  have hgF : projR ((w ^ k)⁻¹ * p) ∈ F := by
    rw [map_mul, map_inv, map_zpow]
    exact F.mul_mem (F.inv_mem (F.zpow_mem hwT.1 k)) hp
  have h0 : 0 ≤ lift ((w ^ k)⁻¹ * p) 0 := by
    rw [← (strictMono_lift (w ^ k)).le_iff_le, hg]
    exact hk
  have h1 : lift ((w ^ k)⁻¹ * p) 0 < lift w 0 := by
    by_contra! h
    have h2 := (strictMono_lift (w ^ k)).monotone h
    rw [hg, ← lift_mul, ← zpow_add_one] at h2
    have := hk2 _ h2
    omega
  have h2 : lift ((w ^ k)⁻¹ * p) 0 = 0 := by
    by_contra h
    exact absurd (hmin _ ⟨hgF, lt_of_le_of_ne h0 (Ne.symm h), h1.le.trans hwT.2.2⟩)
      (not_le.2 h1)
  exact Subgroup.mem_zpowers_iff.2 ⟨k, inv_mul_eq_one.1 (eq_one_of_lift_zero hgF h2)⟩

/-- Cor. 1 of page 229: the inverse image in `SL(2, ℝ)~` of a finite subgroup of order `n` of
`SL(2, ℝ)` is generated by a unique `ω` with `ωⁿ = ω₀′`. The page states it for a cyclic subgroup,
which every finite subgroup of `SL(2, ℝ)` is, as the theorem shows. -/
@[montpellier "140-4, 229"]
theorem cor1 (F : Subgroup SL(2, ℝ)) [Finite F] :
    ∃! w : SLRt, w ^ Nat.card F = omegaR' ∧ F.comap projR = Subgroup.zpowers w := by
  obtain ⟨w, hw, hF⟩ := exists_generator F
  have hinj : Function.Injective fun k : ℤ => w ^ k := fun a b h =>
    (strictMono_zpow hw).injective (congrArg (fun p => lift p 0) h)
  have hwF : projR w ∈ F := by
    have : w ∈ F.comap projR := hF ▸ Subgroup.mem_zpowers w
    exact this
  have hn : 0 < Nat.card F := Nat.card_pos
  have hF2 : F = Subgroup.zpowers (projR w) := by
    rw [← MonoidHom.map_zpowers, ← hF, Subgroup.map_comap_eq_self_of_surjective projR_surjective]
  have hord : orderOf (projR w) = Nat.card F := by rw [← Nat.card_zpowers, ← hF2]
  obtain ⟨m, hm⟩ := exists_pow_card hwF
  obtain ⟨j, hj⟩ : omegaR' ∈ Subgroup.zpowers w := by
    rw [← hF, Subgroup.mem_comap, ← zpow_one omegaR', projR_omegaR'_zpow]
    exact F.one_mem
  have hj : w ^ j = omegaR' := hj
  have h1 : (Nat.card F : ℤ) = j * m := hinj (by
    change w ^ (Nat.card F : ℤ) = w ^ (j * m)
    rw [zpow_natCast, hm, zpow_mul, hj])
  have h2 : (Nat.card F : ℤ) ∣ j := by
    rw [← hord, orderOf_dvd_iff_zpow_eq_one, ← map_zpow, hj, ← zpow_one omegaR',
      projR_omegaR'_zpow]
  have hj0 : 0 < j := by
    rw [← (strictMono_zpow hw).lt_iff_lt]
    change lift (w ^ (0 : ℤ)) 0 < lift (w ^ j) 0
    rw [hj, ← zpow_one omegaR', lift_omegaR'_zpow, zpow_zero, lift_one']
    simp
  have h3 : j = Nat.card F := by
    have h4 : 0 < m := by
      by_contra! h
      nlinarith
    exact le_antisymm (by nlinarith) (Int.le_of_dvd hj0 h2)
  rw [h3, zpow_natCast] at hj
  refine ⟨w, ⟨hj, hF⟩, fun v hv => ?_⟩
  obtain ⟨i, hi⟩ : v ∈ Subgroup.zpowers w := by
    rw [← hF, hv.2]
    exact Subgroup.mem_zpowers v
  have hi : w ^ i = v := hi
  have h5 : i * Nat.card F = Nat.card F := hinj (by
    change w ^ (i * (Nat.card F : ℤ)) = w ^ (Nat.card F : ℤ)
    rw [zpow_mul, hi, zpow_natCast, zpow_natCast, hv.1, hj])
  have h6 : i = 1 := by
    have : (Nat.card F : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
    exact mul_right_cancel₀ this (by rw [h5, one_mul])
  rw [← hi, h6, zpow_one]

end Finite

lemma zpowers_equiv {G : Type*} [Group G] {g : G} (h : Function.Injective fun k : ℤ => g ^ k) :
    Nonempty (Subgroup.zpowers g ≃* Multiplicative ℤ) :=
  ⟨((MonoidHom.ofInjective (f := zpowersHom G g) fun a b hab =>
    Multiplicative.toAdd.injective (h hab)).trans (MulEquiv.subgroupCongr (by
      ext x
      exact Iff.rfl))).symm⟩

/-- Pages 229 (Cor. 1) and 230 (« Corollaire »): the inverse image in `SL(2, ℝ)~` of a finite
subgroup of `SL(2, ℝ)` is isomorphic to `ℤ`. -/
@[montpellier "140-4, 229, 230"]
theorem cor1_equiv (F : Subgroup SL(2, ℝ)) [Finite F] :
    Nonempty (F.comap projR ≃* Multiplicative ℤ) := by
  obtain ⟨w, hw, hF⟩ := exists_generator F
  rw [hF]
  exact zpowers_equiv fun a b h =>
    (strictMono_zpow hw).injective (congrArg (fun p => lift p 0) h)

/-! ## The extension (13) of `GL(2, ℝ)^{±1}` -/

/-- `GL(2, ℝ)^{±1}`, the matrices of determinant `±1`: (8) of page 227. -/
@[montpellier "140-4, 227"]
def GLpm : Subgroup (GL (Fin 2) ℝ) where
  carrier := {u | (u : Matrix (Fin 2) (Fin 2) ℝ).det = 1 ∨
    (u : Matrix (Fin 2) (Fin 2) ℝ).det = -1}
  one_mem' := .inl (by simp)
  mul_mem' := by
    rintro u v (hu | hu) (hv | hv) <;> simp [hu, hv]
  inv_mem' := by
    intro u hu
    have h : (u : Matrix (Fin 2) (Fin 2) ℝ).det *
        ((u⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det = 1 := by
      rw [← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one]
    rcases hu with hu | hu
    · exact .inl (by rwa [hu, one_mul] at h)
    · exact .inr (by rw [hu] at h; linarith)

/-- The matrix of an element of `GL(2, ℝ)^{±1}`. -/
def mat (u : GLpm) : Matrix (Fin 2) (Fin 2) ℝ := ((u : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)

lemma mat_injective : Function.Injective mat := fun _ _ h => Subtype.ext (Units.ext h)

lemma mat_one : mat 1 = 1 := rfl

lemma mat_mul (u v : GLpm) : mat (u * v) = mat u * mat v := rfl

lemma det_mat (u : GLpm) : (mat u).det = 1 ∨ (mat u).det = -1 := u.property

lemma det_mat_ne (u : GLpm) : (mat u).det ≠ 0 := by
  rcases det_mat u with h | h <;> rw [h] <;> norm_num

/-- `GL(2, ℝ)^{±1}~`, the group of the pairs of a matrix of determinant `±1` and a lift of its
action on the circle to `ℝ`. -/
@[montpellier "140-4, 228"]
def GLRt : Subgroup (GLpm × (ℝ ≃ₜ ℝ)) where
  carrier := {p | IsLiftR (mat p.1) p.2}
  one_mem' := (isLiftR_one _).2 ((isLift_one_iff _).2 fun t => ⟨0, by simp⟩)
  mul_mem' := fun ha hb => ha.comp hb
  inv_mem' := fun {p} h => IsLiftR.symm (A := mat p.1) (B := mat p.1⁻¹)
    (by rw [← mat_mul, inv_mul_cancel, mat_one]) h

/-- The projection of (13), page 228. -/
@[montpellier "140-4, 228"]
def projG : GLRt →* GLpm := (MonoidHom.fst _ _).comp GLRt.subtype

/-- The lift of an element of `GL(2, ℝ)^{±1}~`. -/
def liftG (p : GLRt) : ℝ ≃ₜ ℝ := p.val.2

lemma isLiftR_liftG (p : GLRt) : IsLiftR (mat (projG p)) (liftG p) := p.property

lemma liftG_mul (p q : GLRt) (t : ℝ) : liftG (p * q) t = liftG p (liftG q t) := rfl

lemma liftG_injective {p q : GLRt} (h : ∀ t, liftG p t = liftG q t) : p = q := by
  refine (inv_mul_eq_one.1 ?_).symm
  have h1 : liftG (q⁻¹ * p) = Homeomorph.refl ℝ := by
    ext t
    rw [liftG_mul, h, ← liftG_mul, inv_mul_cancel]
    rfl
  have h2 := isLiftR_liftG (q⁻¹ * p)
  rw [h1] at h2
  exact Subtype.ext (Prod.ext (mat_injective (eq_one_of_isLiftR_id h2 (det_mat _))) h1)

/-- The projection of (13), page 228, is surjective. -/
@[montpellier "140-4, 228"]
theorem projG_surjective : Function.Surjective projG := by
  intro u
  obtain ⟨s, hs⟩ := cov_surjective
    (unitOf (linR (mat u) (e 0)) (linR_ne_zero (det_mat_ne u) (e_ne_zero 0)))
  obtain ⟨f, -, hf⟩ := exists_homeo_lift (det_mat_ne u) ((cov_eq_unitOf_iff _ _).1 hs)
  exact ⟨⟨(u, f), hf⟩, rfl⟩

/-- The inclusion of `SL(2, ℝ)~` in `GL(2, ℝ)^{±1}~`. -/
def inclSG : SLRt →* GLRt where
  toFun p := ⟨(⟨Matrix.SpecialLinearGroup.toGL (projR p), .inl (projR p).det_coe⟩, lift p),
    isLiftR_lift p⟩
  map_one' := liftG_injective fun _ => rfl
  map_mul' _ _ := liftG_injective fun _ => rfl

lemma liftG_inclSG (p : SLRt) (t : ℝ) : liftG (inclSG p) t = lift p t := rfl

lemma mat_projG_inclSG (p : SLRt) :
    mat (projG (inclSG p)) = (projR p : Matrix (Fin 2) (Fin 2) ℝ) := rfl

lemma inclSG_injective : Function.Injective inclSG := fun _ _ h =>
  lift_injective fun t => congrArg (fun r => liftG r t) h

/-- (13) induces (14), page 228: `SL(2, ℝ)~` is the inverse image of `SL(2, ℝ)`. -/
@[montpellier "140-4, 228"]
theorem range_inclSG (p : GLRt) : p ∈ inclSG.range ↔ (mat (projG p)).det = 1 := by
  constructor
  · rintro ⟨q, rfl⟩
    exact (projR q).det_coe
  · intro h
    exact ⟨⟨(⟨mat (projG p), h⟩, liftG p), isLiftR_liftG p⟩, liftG_injective fun _ => rfl⟩

lemma map_ker_projR : projR.ker.map inclSG = projG.ker := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    refine mat_injective ?_
    rw [mat_projG_inclSG, show projR q = 1 from hq]
    rfl
  · intro hp
    have hp : projG p = 1 := hp
    obtain ⟨q, rfl⟩ := (range_inclSG p).2 (by rw [hp, mat_one, Matrix.det_one])
    refine ⟨q, Subtype.ext ?_, rfl⟩
    rw [← mat_projG_inclSG, hp]
    rfl

/-- The kernel of (13), page 228, is `ℤ`, the same as that of (14). -/
@[montpellier "140-4, 228"]
def kerEquivG : Multiplicative ℤ ≃* projG.ker :=
  (kerEquiv.trans (projR.ker.equivMapOfInjective inclSG inclSG_injective)).trans
    (MulEquiv.subgroupCongr map_ker_projR)

lemma liftG_kerEquivG (n : Multiplicative ℤ) (t : ℝ) :
    liftG (kerEquivG n : GLRt) t = t + n.toAdd := lift_kerEquiv n t

/-! ### Cor. 2 -/

/-- The lifts of the matrices of determinant `−1` anticommute with `ω₀`. -/
lemma liftG_add_half (p : GLRt) (hp : (mat (projG p)).det = -1) (t : ℝ) :
    liftG p (t + 1 / 2) = liftG p t - 1 / 2 := by
  have hD : IsLiftR !![1, 0; 0, -1] (Homeomorph.neg ℝ) := by
    intro s
    refine ⟨1, one_pos, ?_⟩
    have h : e (-s) = (starRingEnd ℂ) (e s) := by
      rw [e, e, ← Complex.exp_conj]
      congr 1
      rw [show (2 * Real.pi * s * Complex.I : ℂ) = ((2 * Real.pi * s : ℝ) : ℂ) * Complex.I by
        push_cast; ring, map_mul, Complex.conj_ofReal, Complex.conj_I]
      push_cast
      ring
    change _ = _ * e (-s)
    rw [h]
    simp [linR, Complex.ext_iff]
  let q : SLRt := ⟨(⟨mat (projG p) * !![1, 0; 0, -1], by
    rw [Matrix.det_mul, hp, Matrix.det_fin_two_of]
    norm_num⟩, liftG p * Homeomorph.neg ℝ), (isLiftR_liftG p).comp hD⟩
  have hq : ∀ s, lift q s = liftG p (-s) := fun _ => rfl
  have h := lift_add_half q (-t - 1 / 2)
  rw [sub_add_cancel, hq, hq, neg_neg, neg_sub, sub_neg_eq_add, add_comm (1 / 2) t] at h
  linarith

/-- Cor. 2 of page 229: an element `g` of determinant `−1` acts on the centre `ω₀^ℤ` of
`SL(2, ℝ)~` by `ω₀ ↦ ω₀⁻¹`, `ω₀′ ↦ ω₀′⁻¹`. The action is by conjugation by any lift of `g`. -/
@[montpellier "140-4, 229"]
theorem cor2 (p : GLRt) (hp : (mat (projG p)).det = -1) :
    p * inclSG omegaR * p⁻¹ = (inclSG omegaR)⁻¹ ∧
      p * inclSG omegaR' * p⁻¹ = (inclSG omegaR')⁻¹ := by
  have h : p * inclSG omegaR * p⁻¹ = (inclSG omegaR)⁻¹ := by
    rw [eq_inv_iff_mul_eq_one]
    refine liftG_injective fun t => ?_
    rw [liftG_mul, liftG_mul, liftG_mul, liftG_inclSG, liftG_inclSG, lift_omegaR, lift_omegaR,
      liftG_add_half p hp, ← liftG_mul, mul_inv_cancel]
    exact add_sub_cancel_right t (1 / 2)
  refine ⟨h, ?_⟩
  rw [← omegaR_sq, map_pow, ← inv_pow, ← h, conj_pow]

/-! ## `SL(2, ℤ)~` and `GL(2, ℤ)~` as inverse images -/

/-- The inclusion of `GL(2, ℤ)` in `GL(2, ℝ)^{±1}`. -/
def glZ : GL (Fin 2) ℤ →* GLpm :=
  MonoidHom.codRestrict (Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ)) GLpm fun u => by
    have h : (((Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ)) u : GL (Fin 2) ℝ) :
        Matrix (Fin 2) (Fin 2) ℝ).det = ((u : Matrix (Fin 2) (Fin 2) ℤ).det : ℝ) :=
      ((Int.castRingHom ℝ).map_det _).symm
    have h2 := Int.isUnit_iff.1 (u.isUnit.map Matrix.detMonoidHom)
    refine h2.imp (fun h3 => ?_) fun h3 => ?_
    · rw [h, show (u : Matrix (Fin 2) (Fin 2) ℤ).det = 1 from h3, Int.cast_one]
    · rw [h, show (u : Matrix (Fin 2) (Fin 2) ℤ).det = -1 from h3, Int.cast_neg, Int.cast_one]

lemma mat_glZ (u : GL (Fin 2) ℤ) :
    mat (glZ u) = (u : Matrix (Fin 2) (Fin 2) ℤ).map (fun n : ℤ => (n : ℝ)) := rfl

/-- The inclusion of the group `GL(2, ℤ)~` of `Folder140_4Covering` in `GL(2, ℝ)^{±1}~`. -/
def inclZ : GLt →* GLRt where
  toFun p := ⟨(glZ (proj p), p.val.2), (isLiftR_map _ _).2 p.property⟩
  map_one' := liftG_injective fun _ => rfl
  map_mul' _ _ := liftG_injective fun _ => rfl

lemma projG_inclZ (p : GLt) : projG (inclZ p) = glZ (proj p) := rfl

lemma liftG_inclZ (p : GLt) (t : ℝ) : liftG (inclZ p) t = p.val.2 t := rfl

lemma glZ_injective : Function.Injective glZ := fun _ _ h =>
  Units.ext (Matrix.map_injective Int.cast_injective (congrArg mat h))

lemma inclZ_injective : Function.Injective inclZ := fun _ _ h =>
  glt_ext (glZ_injective (congrArg projG h)) fun t => congrArg (fun r => liftG r t) h

lemma range_inclZ : inclZ.range = glZ.range.comap projG := by
  ext p
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨proj q, rfl⟩
  · rintro ⟨u, hu⟩
    refine ⟨⟨(u, liftG p), (isLiftR_map _ _).1 ?_⟩, liftG_injective fun _ => rfl⟩
    rw [← mat_glZ, hu]
    exact isLiftR_liftG p

/-- Page 230: `GL(2, ℤ)~` is the inverse image of `GL(2, ℤ)` in `GL(2, ℝ)^{±1}~`. -/
@[montpellier "140-4, 230"]
def glEquiv : GLt ≃* glZ.range.comap projG :=
  (MonoidHom.ofInjective inclZ_injective).trans (MulEquiv.subgroupCongr range_inclZ)

lemma coe_glEquiv (p : GLt) : (glEquiv p : GLRt) = inclZ p := rfl

/-- The inclusion of `SL(2, ℤ)` in `SL(2, ℝ)`. -/
def slZ : SL(2, ℤ) →* SL(2, ℝ) := Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)

/-- The inclusion of the group `SL(2, ℤ)~` of `Folder140_4Covering` in `SL(2, ℝ)~`. -/
def inclSZ : SLt →* SLRt where
  toFun p := ⟨(slZ ⟨proj (p : GLt), congrArg Units.val (show _ = 1 from p.property)⟩,
    (p : GLt).val.2), (isLiftR_map _ _).2 (p : GLt).property⟩
  map_one' := lift_injective fun _ => rfl
  map_mul' _ _ := lift_injective fun _ => rfl

lemma inclSG_inclSZ (p : SLt) : inclSG (inclSZ p) = inclZ p := liftG_injective fun _ => rfl

lemma inclSZ_injective : Function.Injective inclSZ := fun p q h =>
  Subtype.ext (inclZ_injective (by rw [← inclSG_inclSZ, h, inclSG_inclSZ]))

lemma range_inclSZ : inclSZ.range = slZ.range.comap projR := by
  ext p
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨_, rfl⟩
  · rintro ⟨u, hu⟩
    have h : IsLift (u : Matrix (Fin 2) (Fin 2) ℤ) (lift p) := (isLiftR_map _ _).1 (by
      have h := isLiftR_lift p
      rw [← hu] at h
      exact h)
    exact ⟨⟨⟨(Matrix.SpecialLinearGroup.toGL u, lift p), h⟩,
      Matrix.SpecialLinearGroup.coeToGL_det u⟩, lift_injective fun _ => rfl⟩

/-- `SL(2, ℤ)~`, used from page 231 on, is the inverse image of `SL(2, ℤ)` in `SL(2, ℝ)~`. -/
@[montpellier "140-4, 230, 231"]
def slEquiv : SLt ≃* slZ.range.comap projR :=
  (MonoidHom.ofInjective inclSZ_injective).trans (MulEquiv.subgroupCongr range_inclSZ)

lemma coe_slEquiv (p : SLt) : (slEquiv p : SLRt) = inclSZ p := rfl

/-! ## Pages 230 and 231: the lifts of `ρ` and `σ` -/

/-- `ω₀′ = ω₀²` in `GL(2, ℤ)~`. -/
def om : GLt := w0 ^ 2

lemma om_zpow_injective : Function.Injective fun k : ℤ => om ^ k := by
  intro a b h
  have h2 : w0 ^ (2 * a) = w0 ^ (2 * b) := by
    rw [zpow_mul, zpow_mul]
    exact h
  have := w0_zpow_injective h2
  omega

lemma exists_of_proj_eq {p q : GLt} (h : proj p = proj q) : ∃ n : ℤ, p = q * om ^ n := by
  have h2 : q⁻¹ * p ∈ proj.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, h, inv_mul_cancel]
  rw [ker_proj] at h2
  obtain ⟨n, hn⟩ := h2
  exact ⟨n, (inv_mul_eq_iff_eq_mul.1 hn.symm)⟩

lemma proj_om_zpow (n : ℤ) : proj (om ^ n) = 1 := by
  have h : om ∈ proj.ker := ker_proj ▸ Subgroup.mem_zpowers _
  rw [map_zpow, show proj om = 1 from h, one_zpow]

lemma w0_eq_rT : w0 = (rT ^ 3)⁻¹ := by rw [relations_20.1, inv_inv]

lemma om_eq_rT : om = rT ^ (-6 : ℤ) := by
  rw [om, w0_eq_rT, inv_pow, ← pow_mul, zpow_neg]
  rfl

lemma om_eq_sT : om = sT ^ (4 : ℤ) := by
  rw [om, w0, ← pow_mul]
  rfl

lemma comm_rT : Commute rT om := by
  rw [om_eq_rT]
  exact (Commute.refl rT).zpow_right _

lemma comm_sT : Commute sT om := by
  rw [om_eq_sT]
  exact (Commute.refl sT).zpow_right _

lemma comap_zpowers {p : GLt} {k : ℤ} (h : om = p ^ k) :
    (Subgroup.zpowers (proj p)).comap proj = Subgroup.zpowers p := by
  apply le_antisymm
  · rintro q ⟨j, hj⟩
    have hj : proj p ^ j = proj q := hj
    obtain ⟨n, hn⟩ := exists_of_proj_eq (p := q) (q := p ^ j) (by rw [map_zpow, hj])
    rw [hn, h, ← zpow_mul, ← zpow_add]
    exact Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) _
  · rw [Subgroup.zpowers_le]
    exact Subgroup.mem_zpowers _

lemma zpow_injective_of_om {p : GLt} {k : ℤ} (h : om = p ^ k) :
    Function.Injective fun j : ℤ => p ^ j := by
  intro a b hab
  have hab : p ^ a = p ^ b := hab
  refine om_zpow_injective ?_
  change om ^ a = om ^ b
  rw [h, zpow_comm, hab, zpow_comm]

/-- Page 230: the inverse image in `GL(2, ℤ)~` of the group `L_ρ ≃ ℤ/6` generated by `ρ` is
infinite cyclic, generated by `ρ̃`. -/
@[montpellier "140-4, 230"]
theorem comap_Lrho : Nat.card (Subgroup.zpowers rGL) = 6 ∧
    (Subgroup.zpowers rGL).comap proj = Subgroup.zpowers rT ∧
    Nonempty ((Subgroup.zpowers rGL).comap proj ≃* Multiplicative ℤ) := by
  have h : (Subgroup.zpowers rGL).comap proj = Subgroup.zpowers rT := comap_zpowers om_eq_rT
  refine ⟨?_, h, h ▸ zpowers_equiv (zpow_injective_of_om om_eq_rT)⟩
  rw [Nat.card_zpowers, orderOf_eq_iff (by norm_num)]
  refine ⟨Units.ext (by decide), fun m hm hm0 h => ?_⟩
  have h := congrArg Units.val h
  revert h
  interval_cases m <;> decide

/-- Page 230: the inverse image in `GL(2, ℤ)~` of the group `L_σ ≃ ℤ/4` generated by `σ` is
infinite cyclic, generated by `σ̃`. -/
@[montpellier "140-4, 230"]
theorem comap_Lsigma : Nat.card (Subgroup.zpowers sGL) = 4 ∧
    (Subgroup.zpowers sGL).comap proj = Subgroup.zpowers sT ∧
    Nonempty ((Subgroup.zpowers sGL).comap proj ≃* Multiplicative ℤ) := by
  have h : (Subgroup.zpowers sGL).comap proj = Subgroup.zpowers sT := comap_zpowers om_eq_sT
  refine ⟨?_, h, h ▸ zpowers_equiv (zpow_injective_of_om om_eq_sT)⟩
  rw [Nat.card_zpowers, orderOf_eq_iff (by norm_num)]
  refine ⟨Units.ext (by decide), fun m hm hm0 h => ?_⟩
  have h := congrArg Units.val h
  revert h
  interval_cases m <;> decide

/-- `(p, q)` is a pair of lifts of `(ρ, σ)` with `p³ = q⁻²`: (17) of page 231. The lifts are in
`SL(2, ℤ)~`, since `ρ` and `σ` are in `SL(2, ℤ)`. -/
@[montpellier "140-4, 231"]
def IsPair17 (p q : GLt) : Prop := proj p = rGL ∧ proj q = sGL ∧ p ^ 3 = (q ^ 2)⁻¹

/-- Corollaire of page 231: there are lifts `ρ̃`, `σ̃` with (17). -/
@[montpellier "140-4, 231"]
lemma isPair17 : IsPair17 rT sT :=
  ⟨rfl, rfl, by rw [relations_20.1, relations_20.2]⟩

lemma relation_shift (a b : ℤ) :
    (rT * om ^ a) ^ 3 = ((sT * om ^ b) ^ 2)⁻¹ ↔ 3 * a = -(2 * b) := by
  rw [(comm_rT.zpow_right a).mul_pow, (comm_sT.zpow_right b).mul_pow, mul_inv_rev,
    relations_20.1, relations_20.2, ← zpow_natCast (om ^ a), ← zpow_natCast (om ^ b), ← zpow_mul,
    ← zpow_mul, ← zpow_neg]
  have hc : Commute w0⁻¹ (om ^ (a * (3 : ℕ))) :=
    (((Commute.refl w0).pow_right 2).zpow_right _).inv_left
  rw [hc.eq, mul_left_inj]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := om_zpow_injective h
    push_cast at this
    linarith
  · congr 1
    push_cast
    linarith

lemma IsPair17.exists {p q : GLt} (h : IsPair17 p q) :
    ∃ n : ℤ, p = rT * om ^ (2 * n) ∧ q = sT * om ^ (-(3 * n)) := by
  obtain ⟨a, rfl⟩ := exists_of_proj_eq (p := p) (q := rT) h.1
  obtain ⟨b, rfl⟩ := exists_of_proj_eq (p := q) (q := sT) h.2.1
  have h2 := (relation_shift a b).1 h.2.2
  obtain ⟨n, hn⟩ : (2 : ℤ) ∣ a := by omega
  refine ⟨n, by rw [hn], ?_⟩
  rw [show b = -(3 * n) by omega]

/-- The operation (18) of page 231, with the sign that (17) requires. -/
@[montpellier "140-4, 231"]
lemma IsPair17.act {p q : GLt} (h : IsPair17 p q) (n : ℤ) :
    IsPair17 (p * om ^ (2 * n)) (q * om ^ (-(3 * n))) := by
  obtain ⟨m, rfl, rfl⟩ := h.exists
  refine ⟨?_, ?_, ?_⟩
  · rw [map_mul, h.1, proj_om_zpow, mul_one]
  · rw [map_mul, h.2.1, proj_om_zpow, mul_one]
  · rw [mul_assoc, mul_assoc, ← zpow_add, ← zpow_add, relation_shift]
    ring

/-- Page 231: the set of the pairs `(ρ̃, σ̃)` with (17) is a torsor under `ℤ`, by the operation (18)
`(ρ̃, σ̃) ↦ (ρ̃ω₀′²ⁿ, σ̃ω₀′⁻³ⁿ)`. The page has `3n` for the second exponent, see
`p231_18_exponent_fails`. -/
@[montpellier "140-4, 231"]
theorem existsUnique_18 {p q p' q' : GLt} (h : IsPair17 p q) (h' : IsPair17 p' q') :
    ∃! n : ℤ, p' = p * om ^ (2 * n) ∧ q' = q * om ^ (-(3 * n)) := by
  obtain ⟨a, rfl, rfl⟩ := h.exists
  obtain ⟨b, rfl, rfl⟩ := h'.exists
  refine ⟨b - a, ⟨?_, ?_⟩, fun n hn => ?_⟩
  · rw [mul_assoc, ← zpow_add]
    ring_nf
  · rw [mul_assoc, ← zpow_add]
    ring_nf
  · have h1 := hn.1
    rw [mul_assoc, ← zpow_add, mul_right_inj] at h1
    have := om_zpow_injective h1
    omega

/-- With the exponents `2n` and `3n` written in (18), page 231, the relation `ρ̃³ = σ̃⁻²` of (17) is
not kept for `n ≠ 0`; these exponents are those which keep `ρ̃³ = σ̃²`. -/
theorem p231_18_exponent_fails {p q : GLt} (h : IsPair17 p q) {n : ℤ} (hn : n ≠ 0) :
    ¬ IsPair17 (p * om ^ (2 * n)) (q * om ^ (3 * n)) := by
  obtain ⟨m, rfl, rfl⟩ := h.exists
  rintro ⟨-, -, h2⟩
  rw [mul_assoc, mul_assoc, ← zpow_add, ← zpow_add, relation_shift] at h2
  omega

/-- Page 231: the lifts `ρ̃`, `σ̃` with (20), `ρ̃³ = ω₀⁻¹` and `σ̃² = ω₀`, are unique. -/
@[montpellier "140-4, 231"]
theorem existsUnique_20 : ∃! x : GLt × GLt,
    proj x.1 = rGL ∧ proj x.2 = sGL ∧ x.1 ^ 3 = w0⁻¹ ∧ x.2 ^ 2 = w0 := by
  refine ⟨(rT, sT), ⟨rfl, rfl, relations_20⟩, ?_⟩
  rintro ⟨p, q⟩ ⟨h1, h2, h3, h4⟩
  simp only at h1 h2 h3 h4
  obtain ⟨n, rfl, rfl⟩ := IsPair17.exists ⟨h1, h2, by rw [h3, h4]⟩
  rw [(comm_sT.zpow_right _).mul_pow, relations_20.2, mul_eq_left, ← zpow_natCast, ← zpow_mul]
    at h4
  have h5 : om ^ (-(3 * n) * ((2 : ℕ) : ℤ)) = om ^ (0 : ℤ) := by rw [h4, zpow_zero]
  have h6 := om_zpow_injective h5
  have h7 : n = 0 := by
    push_cast at h6
    omega
  simp [h7]

end Grothendieck.Folder140_4RealCovering
