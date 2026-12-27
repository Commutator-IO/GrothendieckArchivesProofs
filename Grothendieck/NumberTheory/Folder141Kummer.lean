/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
import Grothendieck.Attr

/-!
# Folder 141, page 1: `K^*/K^{*n} ≃ ℤ/n` over a complete discretely valued field

`V` is a complete discrete valuation ring with algebraically closed residue field `k` of
characteristic zero, and `K` its field of fractions; the page writes `K^*/K^{*n} ≃ ℤ/nℤ`, « par la
valuation ». `kummerEquiv` is this isomorphism. It is proved for every `n ≥ 1` that is not zero in
`k`, which contains the case of the page, and also the integers prime to the characteristic of `k`,
which the foot of the page considers.

* `exists_pow_eq`: a unit of `V` is an `n`-th power (Hensel's lemma, Mathlib's);
* `ord`: the normalised valuation `K^* → ℤ`, `ord_surjective`, `exists_unit_of_ord`;
* `kummerEquiv`, `kummerEquiv_mk`.

Not formalised: that the finite extensions of `K` are cyclic, and `Gal(K̄/K) = lim μ_n(k) ≃ Ẑ`,
with its variant prime to `p`.

## References

* A. Grothendieck, cote 141, p. 1; `transcripts/141/batch-01.fr.tex`;
  `docs/review/folder-140-inventory.md`
-/

@[expose] public section

namespace Grothendieck.Folder141.Kummer

open IsDedekindDomain Polynomial

variable (V K : Type*) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [Field K]
  [Algebra V K] [IsFractionRing V K]

variable {V} in
/-- Hensel: in a complete discrete valuation ring with algebraically closed residue field, a unit
is an `n`-th power if `n` is not zero in the residue field. -/
@[montpellier "141, 1"]
theorem exists_pow_eq [IsAdicComplete (IsLocalRing.maximalIdeal V) V]
    [IsAlgClosed (IsLocalRing.ResidueField V)] {n : ℕ}
    (hn : (n : IsLocalRing.ResidueField V) ≠ 0) (u : Vˣ) : ∃ w : Vˣ, w ^ n = u := by
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact hn Nat.cast_zero
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (IsLocalRing.residue V u.val)
    (Nat.pos_of_ne_zero hn0)
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective z
  have hu : IsLocalRing.residue V u.val ≠ 0 :=
    (IsLocalRing.residue_ne_zero_iff_isUnit _).2 u.isUnit
  have ha : IsLocalRing.residue V a ≠ 0 := by
    intro h
    rw [h, zero_pow hn0] at hz
    exact hu hz.symm
  obtain ⟨b, hb, -⟩ := HenselianRing.is_henselian (I := IsLocalRing.maximalIdeal V)
    (X ^ n - C u.val) (monic_X_pow_sub_C _ hn0) a
    (by
      rw [eval_sub, eval_pow, eval_X, eval_C, ← IsLocalRing.residue_eq_zero_iff, map_sub, map_pow,
        hz, sub_self])
    (by
      change IsUnit (IsLocalRing.residue V _)
      rw [isUnit_iff_ne_zero]
      simp only [derivative_sub, derivative_X_pow, derivative_C, sub_zero, eval_mul, eval_natCast,
        eval_pow, eval_X, map_mul, map_natCast, map_pow]
      exact mul_ne_zero hn (pow_ne_zero _ ha))
  have hb' : b ^ n = u.val := by
    rw [IsRoot.def, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hb
    exact hb
  have hbu : IsUnit b := (isUnit_pow_iff hn0).1 (hb' ▸ u.isUnit)
  exact ⟨hbu.unit, Units.ext hb'⟩

/-- The normalised valuation `K^* → ℤ`, written multiplicatively. -/
@[montpellier "141, 1"]
noncomputable def ord : Kˣ →* Multiplicative ℤ :=
  (invMonoidHom.comp WithZero.unitsWithZeroEquiv.toMonoidHom).comp
    (Units.map ((IsDiscreteValuationRing.maximalIdeal V).valuation K : K →* _))

variable {K} in
lemma coe_ord (x : Kˣ) : ((ord V K x)⁻¹ : WithZero (Multiplicative ℤ)) =
    (IsDiscreteValuationRing.maximalIdeal V).valuation K x.val := by
  rw [ord, MonoidHom.comp_apply, MonoidHom.comp_apply, invMonoidHom_apply, WithZero.coe_inv,
    inv_inv]
  exact WithZero.coe_unitsWithZeroEquiv_eq_units_val _

/-- The valuation is surjective: it is `1` on a uniformiser. -/
@[montpellier "141, 1"]
theorem ord_surjective : Function.Surjective (ord V K) := by
  obtain ⟨p, hp⟩ := (IsDiscreteValuationRing.maximalIdeal V).valuation_exists_uniformizer K
  have hp0 : p ≠ 0 := by
    rintro rfl
    rw [map_zero] at hp
    exact WithZero.exp_ne_zero hp.symm
  have h : ord V K (Units.mk0 p hp0) = .ofAdd 1 := by
    have h1 := (coe_ord V (Units.mk0 p hp0)).trans hp
    rw [← WithZero.coe_inv] at h1
    have h2 : (ord V K (Units.mk0 p hp0))⁻¹ = .ofAdd (-1) := WithZero.coe_injective h1
    rw [inv_eq_iff_eq_inv] at h2
    exact h2
  intro k
  refine ⟨Units.mk0 p hp0 ^ k.toAdd, ?_⟩
  rw [map_zpow, h, ← ofAdd_zsmul, zsmul_one]
  rfl

variable {K} in
/-- An element of valuation zero is a unit of `V`. -/
lemma exists_unit_of_ord {x : Kˣ} (h : ord V K x = 1) :
    ∃ u : Vˣ, Units.map (algebraMap V K : V →* K) u = x := by
  have h1 := coe_ord V x
  rw [h, WithZero.coe_one, inv_one] at h1
  obtain ⟨u, hu⟩ := IsDiscreteValuationRing.associated_of_valuation_eq (A := V) (1 : K) x.val
    (by rw [map_one, ← h1])
  refine ⟨u, Units.ext ?_⟩
  rw [← hu, Units.smul_def, Algebra.smul_def, mul_one]
  rfl

/-- `K^* → ℤ/n`, the valuation modulo `n`. -/
@[montpellier "141, 1"]
noncomputable def ordMod (n : ℕ) : Kˣ →* Multiplicative (ZMod n) :=
  (AddMonoidHom.toMultiplicative (Int.castAddHom (ZMod n))).comp (ord V K)

variable {K} in
lemma ordMod_eq_one_iff [IsAdicComplete (IsLocalRing.maximalIdeal V) V]
    [IsAlgClosed (IsLocalRing.ResidueField V)] {n : ℕ}
    (hn : (n : IsLocalRing.ResidueField V) ≠ 0) (x : Kˣ) :
    ordMod V K n x = 1 ↔ ∃ y : Kˣ, y ^ n = x := by
  constructor
  · intro h
    have h1 : (((ord V K x).toAdd : ℤ) : ZMod n) = 0 := h
    obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).1 h1
    obtain ⟨y, hy⟩ := ord_surjective V K (.ofAdd k)
    obtain ⟨u, hu⟩ := exists_unit_of_ord V (x := x * (y ^ n)⁻¹) (by
      rw [map_mul, map_inv, map_pow, hy, mul_inv_eq_one, ← ofAdd_nsmul, nsmul_eq_mul]
      exact congrArg Multiplicative.ofAdd hk)
    obtain ⟨w, rfl⟩ := exists_pow_eq hn u
    refine ⟨Units.map (algebraMap V K : V →* K) w * y, ?_⟩
    rw [mul_pow, ← map_pow, hu, inv_mul_cancel_right]
  · rintro ⟨y, rfl⟩
    rw [map_pow]
    change Multiplicative.ofAdd (n • ((ord V K y).toAdd : ZMod n)) = 1
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    rfl

/-- **Page 1.** `K^*/K^{*n} ≃ ℤ/n` by the valuation, for `K` the field of fractions of a complete
discrete valuation ring with algebraically closed residue field, in which `n` is not zero. -/
@[montpellier "141, 1"]
noncomputable def kummerEquiv [IsAdicComplete (IsLocalRing.maximalIdeal V) V]
    [IsAlgClosed (IsLocalRing.ResidueField V)] (n : ℕ)
    (hn : (n : IsLocalRing.ResidueField V) ≠ 0) :
    Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range ≃* Multiplicative (ZMod n) :=
  (QuotientGroup.quotientMulEquivOfEq
    (Subgroup.ext fun x => (ordMod_eq_one_iff V hn x).symm)).trans
    (QuotientGroup.quotientKerEquivOfSurjective (ordMod V K n) fun a => by
      obtain ⟨k, hk⟩ := ZMod.intCast_surjective a.toAdd
      obtain ⟨y, hy⟩ := ord_surjective V K (.ofAdd k)
      refine ⟨y, ?_⟩
      rw [ordMod, MonoidHom.comp_apply, hy]
      exact congrArg Multiplicative.ofAdd hk)

/-- The isomorphism of page 1 is given by the valuation modulo `n`. -/
@[montpellier "141, 1"]
theorem kummerEquiv_mk [IsAdicComplete (IsLocalRing.maximalIdeal V) V]
    [IsAlgClosed (IsLocalRing.ResidueField V)] (n : ℕ)
    (hn : (n : IsLocalRing.ResidueField V) ≠ 0) (x : Kˣ) :
    kummerEquiv V K n hn (QuotientGroup.mk x) = ordMod V K n x := rfl

end Grothendieck.Folder141.Kummer
