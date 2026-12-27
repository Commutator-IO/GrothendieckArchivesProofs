/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import Grothendieck.GroupTheory.Folder140_3QuotPiZero
public import Grothendieck.GroupTheory.Folder140_3SectionGroup
public import Grothendieck.GroupTheory.Folder140_3ZSubgroup

/-!
# Folder 140-3, pages 617 to 645: examples of the data used for `ℳ`

The files `Folder140_3ZSubgroup` and `Folder140_3SectionGroup` prove statements of the pages on a
group `ℳ` that is not constructed, from a list of hypotheses. This file, which is ours and follows
no page, gives finite groups that satisfy these hypotheses, so that they are known to be consistent.

* `univ`: a `SectionGroup.Univ` on the group `K` of order 48, the semi-direct product of the
  dicyclic group of order 12, that is `𝔊⁺/Π₀`, by `{±1} × {±1}`, where `(e₂, e₃)` acts by `Θ` when
  `e₂ = −1`. There `Π₀` is 1. It gives a `ZSubgroup.StarDatum`, `star`, where `ε₂` and the signature
  take both values;
* `sec`: a `ZSubgroup.SecDatum` on `𝔖₄ × 𝔖₃`, where `Π₀` is the group of order 4 of `𝔖₄`, and `ε₃`
  takes both values.

In `univ` the elements `ρ` and `τ(ρ)` are equal, so that the hypothesis of `Univ.toSec` does not
hold; hence the second example. No example is given of a `Univ` where it holds. None of these groups
is `ℳ`, nor claimed to be a quotient of it.
-/

@[expose] public section

namespace Grothendieck.Folder140_3.SectionExample

open QuotPiZero (thetaD quotEquiv sgD)

/-! ## An example of `Univ` -/

/-- The action of `(e₂, e₃)`: by `Θ` if `e₂ = −1`. -/
def phi : ℤˣ × ℤˣ →* MulAut (QuaternionGroup 3) :=
  MonoidHom.mk' (fun e => if e.1 = 1 then 1 else thetaD) fun e e' => by
    have h : ∀ (a b : ℤˣ) (x : QuaternionGroup 3), (if a * b = 1 then 1 else thetaD : MulAut _) x =
      (if a = 1 then 1 else thetaD : MulAut _) ((if b = 1 then 1 else thetaD : MulAut _) x) := by
      decide
    exact MulEquiv.ext (h e.1 e'.1)

/-- A group of order 48. -/
abbrev K : Type := QuaternionGroup 3 ⋊[phi] (ℤˣ × ℤˣ)

/-- The subgroup `𝔊⁺^` of `K`. -/
def GK : Subgroup K := SemidirectProduct.rightHom.ker

instance : GK.Normal := MonoidHom.normal_ker _

lemma inl_mem (x : QuaternionGroup 3) : (SemidirectProduct.inl x : K) ∈ GK :=
  SemidirectProduct.rightHom_inl x

lemma eq_inl {x : K} (hx : x ∈ GK) : x = SemidirectProduct.inl x.left :=
  SemidirectProduct.ext rfl hx

lemma conj_inr (e : ℤˣ × ℤˣ) (x : QuaternionGroup 3) :
    (SemidirectProduct.inr e : K) * SemidirectProduct.inl x * (SemidirectProduct.inr e)⁻¹ =
      SemidirectProduct.inl (phi e x) := by
  rw [← map_inv, SemidirectProduct.inl_aut]

/-- The homomorphism `GK → 𝔊⁺/Π₀`. -/
noncomputable def prK : GK →* QuotPiZero.Q := MonoidHom.mk' (fun x => quotEquiv x.val.left)
  fun x y => by
    have h : x.val.right = 1 := x.property
    change quotEquiv (x.val * y.val).left = _
    rw [SemidirectProduct.mul_left, h, map_one, MulAut.one_apply, map_mul]

/-- An example of the data of `Folder140_3SectionGroup`. -/
noncomputable def univ : SectionGroup.Univ K where
  G := GK
  G_normal := MonoidHom.normal_ker _
  S := SemidirectProduct.inr.range
  S_inf := by
    rw [eq_bot_iff]
    rintro _ ⟨⟨e, rfl⟩, h⟩
    have h : e = 1 := h
    rw [h, map_one]
    exact one_mem _
  exists_eq m := ⟨_, inl_mem m.left, _, ⟨m.right, rfl⟩,
    (SemidirectProduct.inl_left_mul_inr_right m).symm⟩
  pr := prK
  r := ⟨SemidirectProduct.inl (.a 1), inl_mem _⟩
  s := ⟨SemidirectProduct.inl (.xa 0), inl_mem _⟩
  pr_r := QuotPiZero.quotEquiv_a
  pr_s := QuotPiZero.quotEquiv_xa
  r_cube := Subtype.ext (by
    change (SemidirectProduct.inl _ : K) ^ 3 = (SemidirectProduct.inl _) ^ 2
    rw [← map_pow, ← map_pow]
    exact congrArg _ (by decide))
  s_four := Subtype.ext (by
    change (SemidirectProduct.inl _ : K) ^ 4 = 1
    rw [← map_pow, ← map_one SemidirectProduct.inl]
    exact congrArg _ (by decide))
  z_central m := by
    change (SemidirectProduct.inl _ : K) ^ 2 * m = m * (SemidirectProduct.inl _) ^ 2
    have h : ∀ (y : QuaternionGroup 3) (e : ℤˣ × ℤˣ),
        .xa 0 ^ 2 * y = y * phi e (.xa 0 ^ 2) := by decide
    rw [← map_pow]
    refine SemidirectProduct.ext ?_ ?_
    · rw [SemidirectProduct.mul_left, SemidirectProduct.mul_left, SemidirectProduct.right_inl,
        map_one, MulAut.one_apply]
      exact h _ _
    · rw [SemidirectProduct.mul_right, SemidirectProduct.mul_right, SemidirectProduct.right_inl,
        one_mul, mul_one]
  e2 := (MonoidHom.fst _ _).comp SemidirectProduct.rightHom
  e3 := (MonoidHom.snd _ _).comp SemidirectProduct.rightHom
  e2_G g hg := congrArg Prod.fst (hg : g.right = 1)
  e3_G g hg := congrArg Prod.snd (hg : g.right = 1)
  act := by
    rintro _ ⟨e, rfl⟩ ⟨x, hx⟩
    have h1 : ((MulAut.conjNormal (SemidirectProduct.inr e : K) (⟨x, hx⟩ : GK) : GK) : K) =
        SemidirectProduct.inl (phi e x.left) := by
      rw [MulAut.conjNormal_apply, ← conj_inr, ← eq_inl hx]
    change quotEquiv
      ((MulAut.conjNormal (SemidirectProduct.inr e : K) (⟨x, hx⟩ : GK) : GK) : K).left =
      if e.1 = 1 then quotEquiv x.left else QuotPiZero.theta (quotEquiv x.left)
    rw [h1, SemidirectProduct.left_inl]
    by_cases h : e.1 = 1
    · rw [ite_eq_left h]
      have : phi e = 1 := ite_eq_left h
      rw [this, MulAut.one_apply]
    · rw [ite_eq_right h]
      have : phi e = thetaD := ite_eq_right h
      rw [this]
      change _ = quotEquiv (thetaD (quotEquiv.symm (quotEquiv x.left)))
      rw [MulEquiv.symm_apply_apply]
  eq_a := by
    rintro _ ⟨e, rfl⟩
    refine ⟨1, map_one _, ?_⟩
    have h : ∀ e : ℤˣ × ℤˣ, phi e (.a 1) =
        if e.2 = 1 then .a 1 else (.xa 0)⁻¹ * (.a 1)⁻¹ * .xa 0 := by decide
    change (SemidirectProduct.inr e : K) * SemidirectProduct.inl (.a 1) * _ = 1 *
      (if e.2 = 1 then (SemidirectProduct.inl (.a 1) : K) else (SemidirectProduct.inl (.xa 0))⁻¹ *
        (SemidirectProduct.inl (.a 1))⁻¹ * SemidirectProduct.inl (.xa 0)) * 1⁻¹
    rw [conj_inr, h, one_mul, inv_one, mul_one, apply_ite SemidirectProduct.inl, map_mul, map_mul,
      map_inv, map_inv]
  eq_b := by
    rintro _ ⟨e, rfl⟩
    refine ⟨1, map_one _, ?_⟩
    have h : ∀ e : ℤˣ × ℤˣ, phi e (.xa 0) = .xa 0 ^ ((e.1 : ℤˣ) : ℤ) := by decide
    change (SemidirectProduct.inr e : K) * SemidirectProduct.inl (.xa 0) * _ = 1 *
      (SemidirectProduct.inl (.xa 0) : K) ^ ((e.1 : ℤˣ) : ℤ) * 1⁻¹
    rw [conj_inr, h, one_mul, inv_one, mul_one, map_zpow]
  centr_r := by
    rintro ⟨x, hx⟩ h
    have h1 : x * SemidirectProduct.inl (.a 1) = SemidirectProduct.inl (.a 1) * x :=
      congrArg Subtype.val h
    rw [eq_inl hx, ← map_mul, ← map_mul] at h1
    have h2 : ∀ y : QuaternionGroup 3, y * .a 1 = .a 1 * y → ∃ k : Fin 6, .a 1 ^ (k : ℕ) = y := by
      decide
    obtain ⟨k, hk⟩ := h2 _ (SemidirectProduct.inl_injective h1)
    refine ⟨(k : ℕ), Subtype.ext ?_⟩
    change (SemidirectProduct.inl (.a 1) : K) ^ ((k : ℕ) : ℤ) = x
    rw [zpow_natCast, ← map_pow, hk, ← eq_inl hx]
  centr_s := by
    rintro ⟨x, hx⟩ h
    have h1 : x * SemidirectProduct.inl (.xa 0) = SemidirectProduct.inl (.xa 0) * x :=
      congrArg Subtype.val h
    rw [eq_inl hx, ← map_mul, ← map_mul] at h1
    have h2 : ∀ y : QuaternionGroup 3, y * .xa 0 = .xa 0 * y →
        ∃ k : Fin 4, .xa 0 ^ (k : ℕ) = y := by decide
    obtain ⟨k, hk⟩ := h2 _ (SemidirectProduct.inl_injective h1)
    refine ⟨(k : ℕ), Subtype.ext ?_⟩
    change (SemidirectProduct.inl (.xa 0) : K) ^ ((k : ℕ) : ℤ) = x
    rw [zpow_natCast, ← map_pow, hk, ← eq_inl hx]
  t := SemidirectProduct.inr (-1, -1)
  t_mem := ⟨_, rfl⟩
  t_sq := by
    rw [← map_mul, ← map_one SemidirectProduct.inr]
    exact congrArg _ (by decide)
  t_s := by
    change (SemidirectProduct.inr _ : K) * SemidirectProduct.inl (.xa 0) * _ =
      (SemidirectProduct.inl (.xa 0))⁻¹
    rw [conj_inr, ← map_inv]
    exact congrArg _ (by decide)
  t_r := by
    change (SemidirectProduct.inr _ : K) * SemidirectProduct.inl (.a 1) * _ =
      (SemidirectProduct.inl (.xa 0))⁻¹ * (SemidirectProduct.inl (.a 1))⁻¹ *
        SemidirectProduct.inl (.xa 0)
    rw [conj_inr, ← map_inv, ← map_inv, ← map_mul, ← map_mul]
    exact congrArg _ (by decide)
  e2_t := rfl
  e3_t := rfl
  exists_sign := ⟨SemidirectProduct.inr (-1, 1), ⟨_, rfl⟩, rfl, rfl⟩

/-- The data of `StarDatum` are consistent. -/
noncomputable def star : ZSubgroup.StarDatum K := univ.toStar

/-- In `star`, `ε₂` and the signature take the value `−1`. -/
theorem star_signs : (∃ u, star.e2 u = -1) ∧ ∃ x, star.sg x = -1 := by
  refine ⟨⟨⟨univ.t, univ.S_le_M0 univ.t_mem⟩, univ.e2_t⟩, univ.s, ?_⟩
  change QuotPiZero.sg (univ.pr univ.s) = -1
  rw [univ.pr_s, QuotPiZero.sg_r_s.2]

/-! ## An example of `SecDatum` -/

open Equiv (Perm swap)

/-- The invariant subgroup of order 4 of `𝔖₄`. -/
def V4 : Subgroup (Perm (Fin 4)) where
  carrier := {p | p = 1 ∨ p = swap 0 1 * swap 2 3 ∨ p = swap 0 2 * swap 1 3 ∨
    p = swap 0 3 * swap 1 2}
  one_mem' := .inl rfl
  mul_mem' := by
    rintro _ _ (rfl | rfl | rfl | rfl) (rfl | rfl | rfl | rfl) <;>
      simp only [Set.mem_ofPred_eq] <;> decide
  inv_mem' := by
    rintro _ (rfl | rfl | rfl | rfl) <;> simp only [Set.mem_ofPred_eq] <;> decide

instance : DecidablePred (· ∈ V4) := fun p => inferInstanceAs (Decidable
  (p = 1 ∨ p = swap 0 1 * swap 2 3 ∨ p = swap 0 2 * swap 1 3 ∨ p = swap 0 3 * swap 1 2))

/-- A cycle of order 3 in `𝔖₄`. -/
def c4 : Perm (Fin 4) := swap 0 1 * swap 1 2

/-- A cycle of order 3 in `𝔖₃`. -/
def c3 : Perm (Fin 3) := swap 0 1 * swap 1 2

/-- The subgroup `{1, (0 1)}` of `𝔖₃`. -/
def T3 : Subgroup (Perm (Fin 3)) := Subgroup.zpowers (swap 0 1)

lemma mem_T3 {p : Perm (Fin 3)} (hp : p ∈ T3) : p = 1 ∨ p = swap 0 1 := by
  obtain ⟨k, rfl⟩ := hp
  have h2 : (swap 0 1 : Perm (Fin 3)) ^ (2 : ℤ) = 1 := by decide
  rcases Int.even_or_odd' k with ⟨n, rfl | rfl⟩
  · refine .inl ?_
    change (swap 0 1 : Perm (Fin 3)) ^ (2 * n) = 1
    rw [zpow_mul, h2, one_zpow]
  · refine .inr ?_
    change (swap 0 1 : Perm (Fin 3)) ^ (2 * n + 1) = swap 0 1
    rw [zpow_add_one, zpow_mul, h2, one_zpow, one_mul]

lemma sign_eq_one : ∀ p : Perm (Fin 3), Perm.sign p = 1 → p = 1 ∨ p = c3 ∨ p = c3⁻¹ := by decide

/-- The data of `SecDatum` are consistent. -/
def sec : ZSubgroup.SecDatum (Perm (Fin 4) × Perm (Fin 3)) where
  X := (Subgroup.prod ⊤ Perm.sign.ker)
  X_normal := inferInstance
  P := V4.prod Perm.sign.ker
  P0 := V4.prod ⊥
  P0_le_X := Subgroup.prod_mono le_top bot_le
  M0 := V4.prod T3
  P0_le := Subgroup.prod_mono le_rfl bot_le
  inf_eq := by
    refine le_antisymm ?_ (le_inf (Subgroup.prod_mono le_rfl bot_le)
      (Subgroup.prod_mono le_top bot_le))
    rintro ⟨x, y⟩ ⟨⟨h1, h2⟩, -, h3⟩
    refine ⟨h1, ?_⟩
    rcases mem_T3 h2 with rfl | rfl
    · exact one_mem _
    · have h3 : Perm.sign (swap 0 1 : Perm (Fin 3)) = 1 := h3
      exact absurd h3 (by decide)
  r := (c4, c3)
  r' := (c4, c3⁻¹)
  e3 := Perm.sign.comp (MonoidHom.snd _ _)
  e3_X x hx := hx.2
  trivial_mod := by
    rintro ⟨x, y⟩ ⟨h1, -⟩
    have h : ∀ x ∈ V4, x * c4 * x⁻¹ * c4⁻¹ ∈ V4 := by decide
    refine ⟨h x h1, ?_⟩
    change Perm.sign (y * c3 * y⁻¹ * c3⁻¹) = 1
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, mul_right_comm (Perm.sign y),
      mul_inv_cancel, one_mul, mul_inv_cancel]
  r_sq h := by
    have h : c4 ^ 2 ∈ V4 := h.1
    exact absurd h (by decide)
  not_conj := by
    rintro ⟨x, y⟩ ⟨-, h⟩ e
    have e : y * c3⁻¹ * y⁻¹ = c3 := congrArg Prod.snd e
    have : ∀ y : Perm (Fin 3), Perm.sign y = 1 → y * c3⁻¹ * y⁻¹ ≠ c3 := by decide
    exact this y h e
  centr := by
    rintro ⟨x, y⟩ ⟨h1, h2⟩ e
    have h2 : y = 1 := h2
    have e : x * c4 = c4 * x := congrArg Prod.fst e
    have : ∀ x ∈ V4, x * c4 = c4 * x → x = 1 := by decide
    exact Prod.ext (this x h1 e) h2
  eq_38 := by
    rintro ⟨x, y⟩ ⟨h1, h2⟩
    refine ⟨(x, 1), ⟨h1, one_mem _⟩, ?_⟩
    change _ = _ * (if Perm.sign y = 1 then _ else _) * _
    rcases mem_T3 h2 with rfl | rfl
    · rw [ite_eq_left (map_one _)]
    · rw [ite_eq_right (by decide)]
      exact Prod.ext rfl
        (show swap 0 1 * c3 * (swap 0 1)⁻¹ = 1 * c3⁻¹ * 1⁻¹ by decide)

/-- In `sec`, `ε₃` takes the value `−1` on `ℳ^!_0`. -/
theorem sec_sign : ∃ u ∈ sec.M0, sec.e3 u = -1 :=
  ⟨(1, swap 0 1), ⟨one_mem _, Subgroup.mem_zpowers _⟩, by decide⟩

end Grothendieck.Folder140_3.SectionExample
