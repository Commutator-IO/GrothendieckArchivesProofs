/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import Grothendieck.GroupTheory.Folder140_3Epsilon
import Grothendieck.Attr

/-!
# Folder 140-3, pages 609, 610, 618 and 627–632: two lifting problems over `ℚ`

HEADER
-/

@[expose] public section

namespace Grothendieck.Folder140_3.Lifting

open LacetFrame

section Kummer

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [CharZero L] {i θ : L}

omit [CharZero L] in
lemma pow_four {i : L} (hi : i ^ 2 = -1) : i ^ 4 = 1 := by
  rw [show 4 = 2 * 2 from rfl, pow_mul, hi, neg_one_sq]

/-- `k ↦ i^k`, for `k` modulo 4. -/
noncomputable def pw (hi : i ^ 2 = -1) : AddChar (ZMod 4) L := AddChar.zmodChar 4 (pow_four hi)

omit [CharZero L] in
lemma pw_apply (hi : i ^ 2 = -1) (k : ZMod 4) : pw hi k = i ^ k.val := AddChar.zmodChar_apply _ _

lemma pw_injective (hi : i ^ 2 = -1) : Function.Injective (pw hi) := by
  have h : ∀ k : ZMod 4, pw hi k = 1 → k = 0 := by
    intro k hk
    have h2 : (i ^ 2) ^ k.val = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, ← pw_apply hi, hk, one_pow]
    have h3 : i ≠ 1 := by
      rintro rfl
      rw [one_pow] at hi
      exact absurd hi (by norm_num)
    have h4 : i ^ 2 ≠ 1 := by
      rw [hi]
      norm_num
    rw [pw_apply] at hk
    revert h2 hk
    rw [hi]
    fin_cases k
    · exact fun _ _ => rfl
    · intro hk
      exact absurd ((pow_one i).symm.trans hk) h3
    · intro hk
      exact absurd hk h4
    · intro _ h2
      have h5 : (-1 : L) ^ 3 = 1 := h2
      norm_num at h5
  intro a b hab
  refine sub_eq_zero.1 (h _ ?_)
  rw [AddChar.map_sub_eq_div, hab, div_self]
  rw [pw_apply]
  refine pow_ne_zero _ ?_
  rintro rfl
  rw [zero_pow two_ne_zero] at hi
  exact absurd hi (by norm_num)

lemma theta_ne (hθ : θ ^ 4 = 3) : θ ≠ 0 := by
  rintro rfl
  rw [zero_pow four_ne_zero] at hθ
  exact absurd hθ (by norm_num)

lemma i_ne_neg (hi : i ^ 2 = -1) : i ≠ -i := by
  intro h
  have h1 : i = 0 := by linear_combination h / 2
  rw [h1, zero_pow two_ne_zero] at hi
  exact absurd hi (by norm_num)

omit [CharZero L] in
lemma map_i (hi : i ^ 2 = -1) (g : L ≃ₐ[K] L) : g i = i ∨ g i = -i := by
  have h : (g i) ^ 2 = i ^ 2 := by rw [← map_pow, hi, map_neg, map_one]
  exact sq_eq_sq_iff_eq_or_eq_neg.1 h

omit [CharZero L] in
lemma exists_pw (hi : i ^ 2 = -1) (hθ : θ ^ 4 = 3) (g : L ≃ₐ[K] L) :
    ∃ k : ZMod 4, g θ = pw hi k * θ := by
  have h : (g θ ^ 2) ^ 2 = (θ ^ 2) ^ 2 := by
    rw [← pow_mul, ← pow_mul, ← map_pow, show 2 * 2 = 4 from rfl, hθ, map_ofNat]
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h with h | h
  · rcases sq_eq_sq_iff_eq_or_eq_neg.1 h with h | h
    · exact ⟨0, by rw [AddChar.map_zero_eq_one, one_mul, h]⟩
    · refine ⟨2, ?_⟩
      rw [pw_apply, h]
      change -θ = i ^ 2 * θ
      rw [hi, neg_one_mul]
  · have h' : g θ ^ 2 = (i * θ) ^ 2 := by rw [h, mul_pow, hi, neg_one_mul]
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h' with h | h
    · refine ⟨1, ?_⟩
      rw [pw_apply, h]
      change i * θ = i ^ 1 * θ
      rw [pow_one]
    · refine ⟨3, ?_⟩
      rw [pw_apply, h]
      change -(i * θ) = i ^ 3 * θ
      linear_combination -i * θ * hi

/-- The class `k` modulo 4 such that `g(θ) = i^k θ`. -/
noncomputable def kum (hi : i ^ 2 = -1) (hθ : θ ^ 4 = 3) (g : L ≃ₐ[K] L) : ZMod 4 :=
  (exists_pw hi hθ g).choose

omit [CharZero L] in
lemma kum_spec (hi : i ^ 2 = -1) (hθ : θ ^ 4 = 3) (g : L ≃ₐ[K] L) :
    g θ = pw hi (kum hi hθ g) * θ := (exists_pw hi hθ g).choose_spec

lemma kum_eq (hi : i ^ 2 = -1) (hθ : θ ^ 4 = 3) {g : L ≃ₐ[K] L} {k : ZMod 4}
    (h : g θ = pw hi k * θ) : kum hi hθ g = k := by
  rw [kum_spec hi hθ] at h
  exact pw_injective hi (mul_right_cancel₀ (theta_ne hθ) h)

omit [CharZero L] in
lemma map_pw_of_eq (hi : i ^ 2 = -1) {g : L ≃ₐ[K] L} (h : g i = i) (k : ZMod 4) :
    g (pw hi k) = pw hi k := by
  rw [pw_apply, map_pow, h]

omit [CharZero L] in
lemma map_pw_of_neg (hi : i ^ 2 = -1) {g : L ≃ₐ[K] L} (h : g i = -i) (k : ZMod 4) :
    g (pw hi k) = pw hi (-k) := by
  have h1 : pw hi (-k) * pw hi k = 1 := by
    rw [← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]
  have h2 : g (pw hi k) * pw hi k = 1 := by
    have : -i * i = 1 := by linear_combination -hi
    rw [pw_apply, map_pow, h, ← mul_pow, this, one_pow]
  exact mul_right_cancel₀ (right_ne_zero_of_mul_eq_one h1) (h2.trans h1.symm)

/-- The homomorphism of the group of automorphisms of `L` in the dihedral group of order 8 given by
the action on `i` and on `θ`, a fourth root of 3. -/
noncomputable def toD (hi : i ^ 2 = -1) (hθ : θ ^ 4 = 3) : (L ≃ₐ[K] L) →* DihedralGroup 4 :=
  open Classical in
  MonoidHom.mk' (fun g => if g i = i then .r (kum hi hθ g) else .sr (-kum hi hθ g)) (by
    have hne := (i_ne_neg hi).symm
    intro g h
    have e1 : (g * h) i = g (h i) := rfl
    have e2 : (g * h) θ = g (pw hi (kum hi hθ h)) * (pw hi (kum hi hθ g) * θ) := by
      rw [← kum_spec, ← map_mul, ← kum_spec]
      rfl
    rcases map_i hi g with hg | hg <;> rcases map_i hi h with hh | hh
    · rw [map_pw_of_eq hi hg, ← mul_assoc, ← AddChar.map_add_eq_mul] at e2
      rw [hh, hg] at e1
      simp only [e1, hg, hh, ite_true, kum_eq hi hθ e2, DihedralGroup.r_mul_r, add_comm]
    · rw [map_pw_of_eq hi hg, ← mul_assoc, ← AddChar.map_add_eq_mul] at e2
      rw [hh, map_neg, hg] at e1
      simp only [e1, hg, hh, ite_true, hne, ite_false, kum_eq hi hθ e2, DihedralGroup.r_mul_sr,
        neg_add, sub_eq_add_neg]
    · rw [map_pw_of_neg hi hg, ← mul_assoc, ← AddChar.map_add_eq_mul] at e2
      rw [hh, hg] at e1
      simp only [e1, hg, hh, ite_true, hne, ite_false, kum_eq hi hθ e2, DihedralGroup.sr_mul_r,
        neg_add_rev, neg_neg]
    · rw [map_pw_of_neg hi hg, ← mul_assoc, ← AddChar.map_add_eq_mul] at e2
      rw [hh, map_neg, hg, neg_neg] at e1
      simp only [e1, hg, hh, ite_true, hne, ite_false, kum_eq hi hθ e2, DihedralGroup.sr_mul_sr,
        sub_neg_eq_add])

lemma toD_of_eq (hi : i ^ 2 = -1) (hθ : θ ^ 4 = 3) {g : L ≃ₐ[K] L} (h : g i = i) :
    toD hi hθ g = .r (kum hi hθ g) := ite_eq_left h

lemma toD_of_neg (hi : i ^ 2 = -1) (hθ : θ ^ 4 = 3) {g : L ≃ₐ[K] L} (h : g i = -i) :
    toD hi hθ g = .sr (-kum hi hθ g) := ite_eq_right (h ▸ (i_ne_neg hi).symm)

omit [CharZero L] in
lemma pw_mul_self (hi : i ^ 2 = -1) (k : ZMod 4) : pw hi k * pw hi k = (-1) ^ k.val := by
  rw [pw_apply, ← mul_pow, ← pow_two, hi]

omit [CharZero L] in
/-- The element `s = iθ²` has square `−3`: it is `√−3`. -/
lemma sq_s (hi : i ^ 2 = -1) (hθ : θ ^ 4 = 3) : (i * θ ^ 2) ^ 2 = -3 := by
  rw [mul_pow, hi, ← pow_mul, hθ, neg_one_mul]

/-- For any `LacetFrame`, the homomorphism `(ε₃, ε₂)` of the group of automorphisms of `L` in
`{±1} × {±1}`, given by the action on `√−3` and on `i`, lifts to `ℰ` when `L` contains a fourth
root `θ` of 3. The lifting is trivial exactly on the automorphisms that fix `i` and `θ`. -/
@[montpellier "140-3, 610"]
theorem exists_lift (hi : i ^ 2 = -1) (hθ : θ ^ 4 = 3) {M : Type*} [Group M] (F : LacetFrame M) :
    ∃ f : (L ≃ₐ[K] L) →* F.Eps, ∀ g, (F.eps₃ (f g) = 1 ↔ g (i * θ ^ 2) = i * θ ^ 2) ∧
      (F.eps₂ (f g) = 1 ↔ g i = i) ∧ (f g = 1 ↔ g i = i ∧ g θ = θ) := by
  refine ⟨F.epsEquiv.symm.toMonoidHom.comp (toD hi hθ), fun g => ?_⟩
  have hs : i * θ ^ 2 ≠ 0 := by
    intro h
    have := sq_s hi hθ
    rw [h, zero_pow two_ne_zero] at this
    exact absurd this (by norm_num)
  have hs' : -(i * θ ^ 2) ≠ i * θ ^ 2 := by
    intro h
    exact hs (by linear_combination -h / 2)
  have e0 : F.epsEquiv ((F.epsEquiv.symm.toMonoidHom.comp (toD hi hθ)) g) = toD hi hθ g :=
    F.epsEquiv.apply_symm_apply _
  have e3 : F.eps₃ ((F.epsEquiv.symm.toMonoidHom.comp (toD hi hθ)) g) = d₃ (toD hi hθ g) := by
    rw [F.eps₃_eq, e0]
  have e2 : F.eps₂ ((F.epsEquiv.symm.toMonoidHom.comp (toD hi hθ)) g) = d₂ (toD hi hθ g) := by
    rw [F.eps₂_eq, e0]
  have e1 : (F.epsEquiv.symm.toMonoidHom.comp (toD hi hθ)) g = 1 ↔ toD hi hθ g = 1 := by
    rw [← map_eq_one_iff F.epsEquiv F.epsEquiv.injective, e0]
  have ek : g (i * θ ^ 2) = g i * (-1) ^ (kum hi hθ g).val * θ ^ 2 := by
    rw [map_mul, map_pow, kum_spec hi hθ, mul_pow, pow_two (pw hi _), pw_mul_self, mul_assoc]
  have ek0 : g θ = θ ↔ kum hi hθ g = 0 := by
    refine ⟨fun h => kum_eq hi hθ (by rw [h, AddChar.map_zero_eq_one, one_mul]), fun h => ?_⟩
    rw [kum_spec hi hθ, h, AddChar.map_zero_eq_one, one_mul]
  rw [e3, e2, e1, ek, ek0]
  have hL : (-1 : L) ^ (kum hi hθ g).val =
      (((-1 : ℤˣ) ^ (kum hi hθ g).val : ℤˣ) : ℤ) := by push_cast; rfl
  have hr (k : ZMod 4) : d₃ (.r k) = (-1) ^ k.val := rfl
  have hsr : ∀ k : ZMod 4, d₃ (.sr (-k)) = -(-1) ^ k.val := by decide
  have hn : (-1 : ℤˣ) ≠ 1 := by decide
  have h2r (k : ZMod 4) : d₂ (.r k) = 1 := rfl
  have h2s (k : ZMod 4) : d₂ (.sr k) = -1 := rfl
  have h1r (k : ZMod 4) : DihedralGroup.r k = (1 : DihedralGroup 4) ↔ k = 0 := by
    rw [DihedralGroup.one_def, DihedralGroup.r.injEq]
  have h1s (k : ZMod 4) : DihedralGroup.sr k ≠ (1 : DihedralGroup 4) := by
    rw [DihedralGroup.one_def]
    exact fun h => nomatch h
  rcases map_i hi g with hg | hg
  · rw [toD_of_eq hi hθ hg, hg, hL, hr, h2r, h1r]
    refine ⟨?_, by simp, by simp⟩
    rcases Int.units_eq_one_or ((-1) ^ (kum hi hθ g).val) with h | h <;> rw [h]
    · simp
    · simpa [hn] using hs'
  · rw [toD_of_neg hi hθ hg, hg, hL, hsr, h2s]
    refine ⟨?_, iff_of_false hn (i_ne_neg hi).symm,
      iff_of_false (h1s _) fun h => (i_ne_neg hi).symm h.1⟩
    rcases Int.units_eq_one_or ((-1) ^ (kum hi hθ g).val) with h | h <;> rw [h]
    · simpa [hn] using hs'
    · simp

end Kummer

end Grothendieck.Folder140_3.Lifting
