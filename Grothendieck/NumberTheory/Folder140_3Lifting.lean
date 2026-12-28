/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import Grothendieck.GroupTheory.Folder140_3Epsilon
public import Grothendieck.GroupTheory.Folder140_3QuotPiZero
import Grothendieck.Attr

/-!
# Folder 140-3, pages 610 and 627–631: two lifting problems over `ℚ`

The pages ask whether certain homomorphisms of `Γ_ℚ` lift to an extension by `μ = {±1}`:

* page 610: `(ε₃, ε₂) : Γ_ℚ → {±1} × {±1}`, the characters of `ℚ(√−3)` and `ℚ(i)`, to the
  dihedral group `ℰ` of order 8 of page 593 (`Folder140_3Epsilon`);
* page 630: the character `ε₃` of `ℚ(√−3)`, from `{1, σ̇} ⊂ 𝔊₃` to its inverse image `ℤ/4` in
  `𝔊⁺/Π₀` (`Folder140_3QuotPiZero`).

## Main results

* `exists_lift`, `exists_lift_rat`: the first lifting exists. It is given by the field
  `ℚ(i, ⁴√3)` of the roots of `x⁴ − 3`, and it is continuous (`isOpen_ker`);
* `not_exists_lift`, `not_exists_lift_rat`: the second does not exist, as page 630 says. The proof,
  ours, is by the complex conjugation; the margin of the page argues with `ℤ₃^*`;
* `exists_lift_quarter`: over a field that contains `i`, the second lifting exists;
  `not_exists_lift_sqrt3`: it does not over `ℚ(√3)`;
* `curve`, `curve_j`, `fix_roots_iff` (ours): the curve `y² = x³ + 1` over `ℚ` has invariant 0, and
  an automorphism fixes its three points of order 2 if and only if it fixes `√−3`.

## Differences with the pages

* Page 610, under the reserve of an error, finds that the obstruction, the product of the
  characters of `ℚ(√−3)` and of `ℚ(√3)`, is not 0 over `ℚ`, nor over `ℚ(i)`. It is 0, by
  `exists_lift_rat`: in general the product of the characters of `ℚ(√a)` and `ℚ(√−a)` is 0. (The
  page writes that these characters are in `H²(ℚ, μ₂)`; they are in `H¹`.)
* Pages 618, 619 and 625 rely on this for the extension `γ~_{ρ,σ}` of `γ_{ρ,σ}` by `μ`, said not to
  be trivial. What precedes shows only that the extension deduced over `Γ_ℚ` is trivial. Nothing is
  decided here for `γ_{ρ,σ}` itself.
* Page 631 says that the obstruction of page 630 vanishes over `ℚ(√3)`. That field is real, so
  the argument of the complex conjugation applies and the obstruction is not 0
  (`not_exists_lift_sqrt3`); it is 0 over `ℚ(i)`.
* Page 631 concludes that the point of `M'_{1,1}` over `ℚ` with image `{−j, −j̄}` in `U_{0,3}` does
  not lift to `M_{1,1}`. The curve `curve` has invariant 0, and its field of the points of order 2
  is `ℚ(√−3)`; so its class modulo symmetry is, by the description of page 630, the point in
  question. A reason may be that the group `𝔊⁺/Π₀` of (28) is taken constant over `ℚ`, while
  page 579 finds that `Γ_ℚ` acts on it, by `Θ` when `ε₂ = −1`. The page itself, page 627, found the
  conclusion that no curve over `ℚ` has invariant 0 absurd. The schemes `M_{1,1}`, `M'_{1,1}` are
  not formalised, and this last point is a remark, not a theorem.

The pages were located through the transcription of KokunoYumeto/grothendieck-longue-marche
(edition 18, AI-produced, checked by no person) and read on the Montpellier facsimile; page
numbers are ours (the archivists').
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

/-- If the ground field contains `i`, the character of `√−3` lifts to the cyclic group of order 4
generated by `σ` in `𝔊⁺/Π₀`. -/
theorem exists_lift_quarter {i₀ : K} (hi : (algebraMap K L i₀) ^ 2 = -1) (hθ : θ ^ 4 = 3) :
    ∃ f : (L ≃ₐ[K] L) →* QuotPiZero.Q,
      ∀ g, QuotPiZero.sg (f g) = 1 ↔ g (algebraMap K L i₀ * θ ^ 2) = algebraMap K L i₀ * θ ^ 2 := by
  have hfix (g : L ≃ₐ[K] L) (k : ZMod 4) : g (pw hi k) = pw hi k := by
    rw [pw_apply, ← map_pow, AlgEquiv.commutes]
  have h4 : QuotPiZero.sQ ^ 4 = 1 := QuotPiZero.eq_31.2.1
  refine ⟨MonoidHom.mk' (fun g => QuotPiZero.sQ ^ (kum hi hθ g).val) fun g h => ?_, fun g => ?_⟩
  · have h1 : kum hi hθ (g * h) = kum hi hθ g + kum hi hθ h := by
      refine kum_eq hi hθ ?_
      rw [AlgEquiv.mul_apply, kum_spec hi hθ h, map_mul, hfix, kum_spec hi hθ g,
        AddChar.map_add_eq_mul]
      ring
    rw [h1, ZMod.val_add, ← pow_add]
    exact (pow_eq_pow_mod _ h4).symm
  · have hs : algebraMap K L i₀ * θ ^ 2 ≠ 0 := by
      intro h
      have := sq_s hi hθ
      rw [h, zero_pow two_ne_zero] at this
      exact absurd this (by norm_num)
    have ek : g (algebraMap K L i₀ * θ ^ 2) =
        (-1) ^ (kum hi hθ g).val * (algebraMap K L i₀ * θ ^ 2) := by
      rw [map_mul, map_pow, AlgEquiv.commutes, kum_spec hi hθ, mul_pow, pow_two (pw hi _),
        pw_mul_self]
      ring
    rw [ek, MonoidHom.mk'_apply, map_pow, QuotPiZero.sg_r_s.2]
    rcases neg_one_pow_eq_or ℤˣ (kum hi hθ g).val with h | h
    · have h' : (-1 : L) ^ (kum hi hθ g).val = 1 := by
        have := congrArg (fun u : ℤˣ => ((u : ℤ) : L)) h
        push_cast at this
        exact this
      rw [h, h', one_mul]
      exact iff_of_true rfl rfl
    · have h' : (-1 : L) ^ (kum hi hθ g).val = -1 := by
        have := congrArg (fun u : ℤˣ => ((u : ℤ) : L)) h
        push_cast at this
        exact this
      rw [h, h']
      refine iff_of_false (by decide) fun h1 => hs ?_
      linear_combination -h1 / 2

end Kummer

/-! ## The second lifting problem -/

/-- A character `χ` with values in `{±1}`, equal to `−1` on an element of order 2, does not lift to
`𝔊⁺/Π₀` along `sg`. -/
theorem not_exists_lift {H : Type*} [Group H] (χ : H →* ℤˣ) {c : H} (hc : c ^ 2 = 1)
    (hχ : χ c = -1) : ¬ ∃ f : H →* QuotPiZero.Q, ∀ g, QuotPiZero.sg (f g) = χ g := by
  rintro ⟨f, hf⟩
  obtain ⟨h1, h2⟩ := QuotPiZero.sq_of_sg ((hf c).trans hχ)
  rw [← map_pow, hc, map_one] at h1
  exact h2 h1.symm

section Rat

/-- An algebraic closure of `ℚ`. -/
abbrev Qb : Type := AlgebraicClosure ℚ

/-- `Γ_ℚ`. -/
abbrev GammaQ : Type := Qb ≃ₐ[ℚ] Qb

/-- There is an element of order 2 of `Γ_ℚ`, a complex conjugation, that sends every square root of
`−1` and of `−3` on its opposite, and fixes the square roots of 3. -/
theorem exists_conj : ∃ c : GammaQ, c ^ 2 = 1 ∧ (∀ x, x ^ 2 = -1 → c x = -x) ∧
    (∀ x, x ^ 2 = -3 → c x = -x) ∧ ∀ x, x ^ 2 = 3 → c x = x := by
  let _ : Algebra Qb ℂ := (IsAlgClosed.lift (R := ℚ) (S := Qb) (M := ℂ)).toRingHom.toAlgebra
  have : IsScalarTower ℚ Qb ℂ := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  let c : GammaQ := (Complex.conjAe.restrictScalars ℚ).restrictNormal Qb
  have hc (x : Qb) : algebraMap Qb ℂ (c x) = (starRingEnd ℂ) (algebraMap Qb ℂ x) :=
    AlgEquiv.restrictNormal_commutes _ _ _
  have hinj := (algebraMap Qb ℂ).injective
  have neg (r : ℝ) (hr : 0 < r) (z : ℂ) (hz : z ^ 2 = ((-r : ℝ) : ℂ)) :
      (starRingEnd ℂ) z = -z := by
    have h1 : z.re * z.re - z.im * z.im = -r := by
      have := congrArg Complex.re hz
      rwa [pow_two, Complex.mul_re, Complex.ofReal_re] at this
    have h2 : z.re * z.im + z.im * z.re = 0 := by
      have := congrArg Complex.im hz
      rwa [pow_two, Complex.mul_im, Complex.ofReal_im] at this
    have h3 : z.re = 0 := by
      rcases mul_eq_zero.1 (show z.re * z.im = 0 by linarith) with h | h
      · exact h
      · rw [h] at h1
        nlinarith [mul_self_nonneg z.re]
    refine Complex.ext ?_ ?_
    · rw [Complex.conj_re, Complex.neg_re, h3, neg_zero]
    · rw [Complex.conj_im, Complex.neg_im]
  refine ⟨c, ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · ext x
    refine hinj ?_
    rw [pow_two, AlgEquiv.mul_apply, hc, hc, Complex.conj_conj]
    rfl
  · refine hinj ?_
    rw [hc, map_neg]
    refine neg 1 one_pos _ ?_
    rw [← map_pow, hx, map_neg, map_one]
    push_cast
    rfl
  · refine hinj ?_
    rw [hc, map_neg]
    refine neg 3 three_pos _ ?_
    rw [← map_pow, hx, map_neg, map_ofNat]
    push_cast
    rfl
  · refine hinj ?_
    rw [hc]
    have hz : (algebraMap Qb ℂ x) ^ 2 = 3 := by rw [← map_pow, hx, map_ofNat]
    have h1 : (algebraMap Qb ℂ x) ^ 2 = ((√3 : ℝ) : ℂ) ^ 2 := by
      rw [hz, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
      push_cast
      rfl
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h1 with h | h <;> rw [h]
    · exact Complex.conj_ofReal _
    · rw [map_neg, Complex.conj_ofReal]

/-- Page 630: the character `ε₃` of `Γ_ℚ` that gives the action on `√−3` does not lift to
`ℤ/4 ⊂ 𝔊⁺/Π₀`; it does not lift to `𝔊⁺/Π₀` along the signature. -/
@[montpellier "140-3, 630"]
theorem not_exists_lift_rat {s : Qb} (hs : s ^ 2 = -3) :
    ¬ ∃ f : GammaQ →* QuotPiZero.Q, ∀ g, QuotPiZero.sg (f g) = 1 ↔ g s = s := by
  rintro ⟨f, hf⟩
  obtain ⟨c, h1, -, h3, -⟩ := exists_conj
  refine not_exists_lift (QuotPiZero.sg.comp f) h1 ?_ ⟨f, fun _ => rfl⟩
  refine (Int.units_eq_one_or _).resolve_left fun h => ?_
  have h4 := (hf c).1 h
  rw [h3 s hs] at h4
  have h5 : s = 0 := by linear_combination -h4 / 2
  rw [h5, zero_pow two_ne_zero] at hs
  exact absurd hs (by norm_num)

/-- The same over `ℚ(√3)`: the character does not lift on the subgroup of the elements that fix a
square root `t` of 3. Page 631 supposes the contrary, in passing. -/
theorem not_exists_lift_sqrt3 {s t : Qb} (hs : s ^ 2 = -3) (ht : t ^ 2 = 3) :
    ¬ ∃ f : MulAction.stabilizer GammaQ t →* QuotPiZero.Q,
      ∀ g, QuotPiZero.sg (f g) = 1 ↔ g.val s = s := by
  rintro ⟨f, hf⟩
  obtain ⟨c, h1, -, h3, h4⟩ := exists_conj
  let c' : MulAction.stabilizer GammaQ t := ⟨c, h4 t ht⟩
  refine not_exists_lift (QuotPiZero.sg.comp f) (c := c') (Subtype.ext h1) ?_ ⟨f, fun _ => rfl⟩
  refine (Int.units_eq_one_or _).resolve_left fun h => ?_
  have h4 : c s = s := (hf c').1 h
  rw [h3 s hs] at h4
  have h5 : s = 0 := by linear_combination -h4 / 2
  rw [h5, zero_pow two_ne_zero] at hs
  exact absurd hs (by norm_num)

/-- The kernel of a homomorphism of `Γ_ℚ` that is trivial exactly on the automorphisms that fix two
given numbers is open. -/
theorem isOpen_ker {E : Type*} [Group E] {i θ : Qb} (f : GammaQ →* E)
    (hf : ∀ g, f g = 1 ↔ g i = i ∧ g θ = θ) : IsOpen (f.ker : Set GammaQ) := by
  have hfin : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {i, θ}) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have h : f.ker = (IntermediateField.adjoin ℚ {i, θ}).fixingSubgroup := by
    ext g
    rw [MonoidHom.mem_ker, hf, IntermediateField.mem_fixingSubgroup_iff]
    constructor
    · rintro ⟨h1, h2⟩
      have : IntermediateField.adjoin ℚ {i, θ} ≤
          IntermediateField.fixedField (Subgroup.zpowers g) := by
        rw [IntermediateField.adjoin_le_iff]
        have key (x : Qb) (hx : g x = x) :
            x ∈ IntermediateField.fixedField (Subgroup.zpowers g) := by
          rw [IntermediateField.mem_fixedField_iff]
          intro k hk
          have : Subgroup.zpowers g ≤ MulAction.stabilizer GammaQ x :=
            Subgroup.zpowers_le.2 hx
          exact this hk
        rintro x (rfl | rfl)
        exacts [key _ h1, key _ h2]
      exact fun x hx => (IntermediateField.mem_fixedField_iff _ _).1 (this hx) g
        (Subgroup.mem_zpowers g)
    · intro h1
      exact ⟨h1 _ (IntermediateField.subset_adjoin _ _ (.inl rfl)),
        h1 _ (IntermediateField.subset_adjoin _ _ (.inr rfl))⟩
  rw [h]
  exact IntermediateField.fixingSubgroup_isOpen _

/-- Page 610, the problem of lifting for `Γ_ℚ`: `(ε₃, ε₂)` lifts to a homomorphism of `Γ_ℚ` in `ℰ`,
with open kernel. The page thinks that it does not. Here `i² = −1`, `s² = −3`. -/
@[montpellier "140-3, 610"]
theorem exists_lift_rat {M : Type*} [Group M] (F : LacetFrame M) {i s : Qb} (hi : i ^ 2 = -1)
    (hs : s ^ 2 = -3) : ∃ f : GammaQ →* F.Eps, IsOpen (f.ker : Set GammaQ) ∧
      ∀ g, (F.eps₃ (f g) = 1 ↔ g s = s) ∧ (F.eps₂ (f g) = 1 ↔ g i = i) := by
  obtain ⟨θ, hθ⟩ := IsAlgClosed.exists_pow_nat_eq (3 : Qb) (show 0 < 4 by norm_num)
  obtain ⟨f, hf⟩ := exists_lift (K := ℚ) hi hθ F
  refine ⟨f, isOpen_ker f fun g => (hf g).2.2, fun g => ⟨(hf g).1.trans ?_, (hf g).2.1⟩⟩
  have h1 : s ^ 2 = (i * θ ^ 2) ^ 2 := by rw [hs, sq_s hi hθ]
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h1 with h | h <;> rw [h]
  rw [map_neg, neg_inj]

/-! ## A curve over `ℚ` of invariant 0 -/

/-- The curve `y² = x³ + 1`. -/
def curve : WeierstrassCurve ℚ := ⟨0, 0, 0, 0, 1⟩

/-- `curve` is an elliptic curve. -/
instance : curve.IsElliptic := ⟨by
  have : curve.Δ = -432 := by
    norm_num [curve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  rw [this]
  exact isUnit_iff_ne_zero.2 (by norm_num)⟩

/-- The invariant of `curve` is 0. -/
theorem curve_j : curve.j = 0 := by
  have : curve.c₄ = 0 := by
    norm_num [curve, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
  rw [WeierstrassCurve.j, this]
  ring

/-- The abscissas of the points of order 2 of `y² = x³ + 1` are the roots of `x³ + 1`. An element of
`Γ_ℚ` fixes all of them if and only if it fixes `√−3`. -/
theorem fix_roots_iff {s : Qb} (hs : s ^ 2 = -3) (g : GammaQ) :
    (∀ x : Qb, x ^ 3 + 1 = 0 → g x = x) ↔ g s = s := by
  constructor
  · intro h
    have h1 := h ((1 + s) / 2) (by linear_combination (s + 3) / 8 * hs)
    rw [map_div₀, map_add, map_one, map_ofNat] at h1
    linear_combination 2 * h1
  · intro h x hx
    have h1 : (x + 1) * ((2 * x - 1 - s) * (2 * x - 1 + s)) = 0 := by
      linear_combination 4 * hx - (x + 1) * hs
    rcases mul_eq_zero.1 h1 with h2 | h2
    · rw [show x = -1 by linear_combination h2, map_neg, map_one]
    · rcases mul_eq_zero.1 h2 with h3 | h3
      · rw [show x = (1 + s) / 2 by linear_combination h3 / 2, map_div₀, map_add, map_one,
          map_ofNat, h]
      · rw [show x = (1 - s) / 2 by linear_combination h3 / 2, map_div₀, map_sub, map_one,
          map_ofNat, h]

end Rat

end Grothendieck.Folder140_3.Lifting
