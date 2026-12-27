/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
import Grothendieck.Attr

/-!
# Folder 140-4, page 148: the torsors under `𝒥⁰ = 𝔾_m^{0,1,∞}/𝔾_m` with an action of `𝔖₃`

The page states that, over any base `S`, a torsor under `𝔖₃ · 𝒥⁰` has one and only one section
invariant under `𝔖₃`, and that there is one and only one morphism `ψ : U_{0,3} → 𝒥⁰` compatible
with `𝔖₃` and inducing the identity of `𝒥⁰` on the generalised jacobian. Here is the statement on
the sections: `𝔾_m(S)` is any commutative group `A`, `J A = A³/A`, and a torsor is a set on which
`J A` acts simply transitively (so it is a torsor with a section), with a compatible action of
`𝔖₃`.

* `existsUnique_invariant`: there is one and only one invariant element (Proposition);
* `eq_of_equivariant`: two maps `X → J A` compatible with `𝔖₃` which differ by a translation are
  equal (the uniqueness in Corollaire 1: on the page, two morphisms `U_{0,3} → 𝒥⁰` inducing the
  same homomorphism `𝒥⁰ → 𝒥⁰` differ by a translation);
* `U1`, `perm_mem_U1`, `uEquiv`: (312) over a field `F`, the points of `U_{0,3}` as the classes of
  the `(x₀, x₁, x_∞)` with `x₀ + x₁ + x_∞ = 0`, a subset of `J Fˣ` stable under `𝔖₃`.

The passage to a scheme `S` is not formalised: a torsor has a section locally, `𝒥⁰(S)` is `J
𝔾_m(S)` locally, and the invariant sections glue by the uniqueness. Nor are the generalised
jacobian and Corollaire 3 (forms of `ℙ¹` over `S`).

The page was located through the transcription of KokunoYumeto/grothendieck-longue-marche (edition
18, AI-produced, checked by no person) and read on the Montpellier facsimile; the page number is
ours (the archivists').

## References

* A. Grothendieck, cote 140-4, p. 148; `docs/review/folder-140-inventory.md`
-/

@[expose] public section

namespace Grothendieck.Folder140_4Trivialisation

open Equiv

variable {A : Type*} [CommGroup A]

variable (A) in
/-- The diagonal `A ⊂ A³`; the indices `0`, `1`, `2` stand for `0`, `1`, `∞`. -/
def diag : Subgroup (Fin 3 → A) where
  carrier := {x | ∃ a, ∀ i, x i = a}
  one_mem' := ⟨1, fun _ => rfl⟩
  mul_mem' := by
    rintro x y ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨a * b, fun i => by rw [Pi.mul_apply, ha, hb]⟩
  inv_mem' := by
    rintro x ⟨a, ha⟩
    exact ⟨a⁻¹, fun i => by rw [Pi.inv_apply, ha]⟩

variable (A) in
/-- `𝒥⁰ = 𝔾_m^{0,1,∞}/𝔾_m`, on the points: `A³/A`. -/
@[montpellier "140-4, 148"]
abbrev J : Type _ := (Fin 3 → A) ⧸ diag A

/-- The class of `(x₀, x₁, x_∞)`. -/
def cl (x : Fin 3 → A) : J A := QuotientGroup.mk x

lemma cl_surjective (j : J A) : ∃ x, cl x = j := QuotientGroup.mk_surjective j

lemma cl_mul (x y : Fin 3 → A) : cl (x * y) = cl x * cl y := rfl

lemma cl_eq_one_iff {x : Fin 3 → A} : cl x = 1 ↔ ∃ a, ∀ i, x i = a :=
  QuotientGroup.eq_one_iff x

lemma cl_eq_iff {x y : Fin 3 → A} : cl x = cl y ↔ ∃ a, ∀ i, x i = a * y i := by
  rw [← div_eq_one]
  change cl (x / y) = 1 ↔ _
  rw [cl_eq_one_iff]
  exact exists_congr fun a => forall_congr' fun i => div_eq_iff_eq_mul

/-- The permutation of the coordinates of `A³`. -/
def permFun (s : Perm (Fin 3)) : (Fin 3 → A) →* (Fin 3 → A) where
  toFun x i := x (s⁻¹ i)
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The action of `𝔖₃` on `𝒥⁰`. -/
@[montpellier "140-4, 148"]
def perm (s : Perm (Fin 3)) : J A →* J A :=
  QuotientGroup.map _ _ (permFun s) (by
    rintro x ⟨a, ha⟩
    exact ⟨a, fun i => ha _⟩)

lemma perm_cl (s : Perm (Fin 3)) (x : Fin 3 → A) : perm s (cl x) = cl fun i => x (s⁻¹ i) := rfl

lemma perm_one (j : J A) : perm 1 j = j := by
  obtain ⟨x, rfl⟩ := cl_surjective j
  rfl

lemma perm_mul (s t : Perm (Fin 3)) (j : J A) : perm (s * t) j = perm s (perm t j) := by
  obtain ⟨x, rfl⟩ := cl_surjective j
  simp only [perm_cl, mul_inv_rev, Perm.mul_apply]

/-- The cycle `0 ↦ 1 ↦ ∞ ↦ 0`. -/
def cyc : Perm (Fin 3) := finRotate 3

/-- The transposition of `0` and `1`. -/
def tr : Perm (Fin 3) := swap 0 1

lemma exists_word (s : Perm (Fin 3)) : ∃ i j : Fin 3, s = cyc ^ (i : ℕ) * tr ^ (j : ℕ) := by
  revert s
  decide

lemma cyc_tr : cyc * (tr * cyc) = tr := by decide

lemma perm_cyc (x : Fin 3 → A) : perm cyc (cl x) = cl ![x 2, x 0, x 1] := by
  rw [perm_cl]
  congr 1
  ext i
  fin_cases i <;> rfl

lemma perm_tr (x : Fin 3 → A) : perm tr (cl x) = cl ![x 1, x 0, x 2] := by
  rw [perm_cl]
  congr 1
  ext i
  fin_cases i <;> rfl

/-- A class invariant under the cycle is of order dividing `3`. -/
lemma pow_three_of_cyc {j : J A} (h : perm cyc j = j) : j ^ 3 = 1 := by
  obtain ⟨x, rfl⟩ := cl_surjective j
  rw [perm_cyc, cl_eq_iff] at h
  obtain ⟨a, ha⟩ := h
  have h0 : x 2 = a * x 0 := ha 0
  have h1 : x 0 = a * x 1 := ha 1
  have h2 : x 1 = a * x 2 := ha 2
  have h3 : a ^ 3 = 1 := by
    have : a ^ 3 * x 0 = x 0 := by
      calc a ^ 3 * x 0 = a * (a * (a * x 0)) := by
            rw [pow_succ, pow_two, mul_assoc, mul_assoc]
        _ = x 0 := by rw [← h0, ← h2, ← h1]
    exact mul_eq_right.1 this
  change cl (x ^ 3) = 1
  refine cl_eq_one_iff.2 ⟨x 0 ^ 3, fun i => ?_⟩
  rw [Pi.pow_apply]
  fin_cases i
  · rfl
  · change x 1 ^ 3 = x 0 ^ 3
    rw [h1, mul_pow, h3, one_mul]
  · change x 2 ^ 3 = x 0 ^ 3
    rw [h0, mul_pow, h3, one_mul]

/-- The only element of `𝒥⁰` invariant under `𝔖₃` is `1`. -/
theorem eq_one_of_invariant {j : J A} (h : ∀ s, perm s j = j) : j = 1 := by
  obtain ⟨x, rfl⟩ := cl_surjective j
  have h1 := h tr
  rw [perm_tr, cl_eq_iff] at h1
  obtain ⟨a, ha⟩ := h1
  have ha1 : a = 1 := by
    have h2 : x 2 = a * x 2 := ha 2
    exact mul_eq_right.1 h2.symm
  have h01 : x 1 = x 0 := by simpa [ha1] using ha 0
  have h2 := h cyc
  rw [perm_cyc, cl_eq_iff] at h2
  obtain ⟨b, hb⟩ := h2
  have hb1 : b = 1 := by
    have h3 : x 0 = b * x 1 := hb 1
    rw [h01] at h3
    exact mul_eq_right.1 h3.symm
  have h02 : x 2 = x 0 := by simpa [hb1] using hb 0
  refine cl_eq_one_iff.2 ⟨x 0, fun i => ?_⟩
  fin_cases i
  exacts [rfl, h01, h02]

section Torsor

variable {P : Type*} [MulAction (J A) P]

/-- **Page 148, Proposition**, on the sections of a torsor that has a section: a set `P` on which
`𝒥⁰` acts simply transitively and `𝔖₃` compatibly has one and only one element invariant under
`𝔖₃`. -/
@[montpellier "140-4, 148"]
theorem existsUnique_invariant [Nonempty P] (hP : ∀ p q : P, ∃! j : J A, j • p = q)
    (T : Perm (Fin 3) →* Perm P) (hT : ∀ s (j : J A) p, T s (j • p) = perm s j • T s p) :
    ∃! p : P, ∀ s, T s p = p := by
  have free : ∀ (j : J A) (p : P), j • p = p → j = 1 := fun j p h =>
    (hP p p).unique h (one_smul _ p)
  obtain ⟨p₀⟩ := ‹Nonempty P›
  have hTT : ∀ s t p, T s (T t p) = T (s * t) p := fun s t p => by rw [map_mul, Perm.mul_apply]
  -- an element invariant under the cycle
  obtain ⟨p₁, h₁⟩ : ∃ p₁, T cyc p₁ = p₁ := by
    obtain ⟨j, hj, -⟩ := hP p₀ (T cyc p₀)
    obtain ⟨k, hk, -⟩ := hP p₀ (T tr p₀)
    have e : perm cyc (perm tr j) * perm cyc k * j * k⁻¹ = 1 := by
      apply free _ (k • p₀)
      have h : T cyc (T tr (T cyc p₀)) = T tr p₀ := by rw [hTT tr, hTT, cyc_tr]
      rw [← hj, hT, ← hk, hT, hT, ← hj] at h
      rw [mul_smul, inv_smul_smul, mul_smul, mul_smul]
      exact h
    obtain ⟨x, rfl⟩ := cl_surjective j
    obtain ⟨y, rfl⟩ := cl_surjective k
    rw [perm_tr, perm_cyc, perm_cyc, mul_inv_eq_one, ← cl_mul, ← cl_mul, cl_eq_iff] at e
    obtain ⟨a, ha⟩ := e
    have e0 : x 2 * y 2 * x 0 = a * y 0 := ha 0
    have e1 : x 1 * y 0 * x 1 = a * y 1 := ha 1
    have e2 : x 0 * y 1 * x 2 = a * y 2 := ha 2
    -- the product of the coordinates is a cube
    have hN : (x 0 * x 1 * x 2) ^ 2 = a ^ 3 := by
      have : (x 0 * x 1 * x 2) ^ 2 * (y 0 * y 1 * y 2) = a ^ 3 * (y 0 * y 1 * y 2) := by
        calc _ = (x 2 * y 2 * x 0) * (x 1 * y 0 * x 1) * (x 0 * y 1 * x 2) := by
              simp only [pow_two]
              ac_rfl
          _ = _ := by
              rw [e0, e1, e2, pow_succ, pow_two]
              ac_rfl
      exact mul_right_cancel this
    obtain ⟨b, hb⟩ : ∃ b, x 0 * x 1 * x 2 = b ^ 3 := by
      refine ⟨x 0 * x 1 * x 2 * a⁻¹, ?_⟩
      rw [mul_pow, inv_pow, ← hN, pow_succ, mul_comm _ (x 0 * x 1 * x 2), mul_inv_cancel_right]
    refine ⟨cl ![1, x 1 * b⁻¹, x 1 * x 2 * (b⁻¹ * b⁻¹)] • p₀, ?_⟩
    rw [hT, ← hj, ← mul_smul, perm_cyc, ← cl_mul]
    congr 1
    refine cl_eq_iff.2 ⟨b, fun i => ?_⟩
    fin_cases i
    · change x 1 * x 2 * (b⁻¹ * b⁻¹) * x 0 = b * 1
      calc _ = x 0 * x 1 * x 2 * (b⁻¹ * b⁻¹) := by ac_rfl
        _ = _ := by rw [hb, pow_succ, pow_two]; group
    · change 1 * x 1 = b * (x 1 * b⁻¹)
      rw [mul_comm (x 1), mul_inv_cancel_left, one_mul]
    · change x 1 * b⁻¹ * x 2 = b * (x 1 * x 2 * (b⁻¹ * b⁻¹))
      calc _ = x 1 * x 2 * b⁻¹ := by ac_rfl
        _ = b * b⁻¹ * (x 1 * x 2 * b⁻¹) := by rw [mul_inv_cancel, one_mul]
        _ = _ := by ac_rfl
  obtain ⟨w, hw, -⟩ := hP p₁ (T tr p₁)
  have w1 : perm cyc w = w := by
    have h : T cyc (T tr p₁) = T tr p₁ := by
      conv_lhs => rw [← h₁, hTT tr, hTT, cyc_tr]
    rw [← hw, hT, h₁] at h
    exact (hP p₁ (w • p₁)).unique h rfl
  have w2 : perm tr w * w = 1 := by
    apply free _ p₁
    rw [mul_smul, hw, ← hT, hw, hTT, show tr * tr = 1 by decide, map_one, Perm.one_apply]
  have w3 : w ^ 3 = 1 := pow_three_of_cyc w1
  have hc : T cyc (w ^ 2 • p₁) = w ^ 2 • p₁ := by rw [hT, map_pow, w1, h₁]
  have ht : T tr (w ^ 2 • p₁) = w ^ 2 • p₁ := by
    rw [hT, map_pow, mul_eq_one_iff_eq_inv.1 w2, ← hw, ← mul_smul]
    congr 1
    rw [inv_pow, inv_mul_eq_iff_eq_mul, ← pow_add]
    exact (((pow_succ w 3).trans (by rw [w3, one_mul])).symm)
  have hpow : ∀ (s : Perm (Fin 3)) (q : P), T s q = q → ∀ n : ℕ, T (s ^ n) q = q := by
    intro s q h n
    induction n with
    | zero => rw [pow_zero, map_one, Perm.one_apply]
    | succ n ih => rw [pow_succ, ← hTT, h, ih]
  refine ⟨w ^ 2 • p₁, fun s => ?_, fun q hq => ?_⟩
  · obtain ⟨i, j, rfl⟩ := exists_word s
    rw [← hTT, hpow _ _ ht, hpow _ _ hc]
  · obtain ⟨j, hj, -⟩ := hP (w ^ 2 • p₁) q
    have hj1 : j = 1 := eq_one_of_invariant fun s => by
      obtain ⟨i, i', rfl⟩ := exists_word s
      have hs : T (cyc ^ (i : ℕ) * tr ^ (i' : ℕ)) (w ^ 2 • p₁) = w ^ 2 • p₁ := by
        rw [← hTT, hpow _ _ ht, hpow _ _ hc]
      have h := hq (cyc ^ (i : ℕ) * tr ^ (i' : ℕ))
      rw [← hj, hT, hs] at h
      exact (hP (w ^ 2 • p₁) (j • w ^ 2 • p₁)).unique h rfl
    rw [← hj, hj1, one_smul]

end Torsor

/-- **Page 148, Corollaire 1**, the uniqueness: two maps to `𝒥⁰` compatible with `𝔖₃` that differ
by a translation are equal. -/
@[montpellier "140-4, 148"]
theorem eq_of_equivariant {X : Type*} [Nonempty X] (T : Perm (Fin 3) → X → X) (f g : X → J A)
    (hf : ∀ s x, f (T s x) = perm s (f x)) (hg : ∀ s x, g (T s x) = perm s (g x)) (j : J A)
    (h : ∀ x, g x = j * f x) : f = g := by
  obtain ⟨x⟩ := ‹Nonempty X›
  have hj : j = 1 := eq_one_of_invariant fun s => by
    have h1 := h (T s x)
    rw [hg, hf, h, map_mul] at h1
    exact mul_right_cancel h1
  funext y
  rw [h, hj, one_mul]

section Field

variable (F : Type*) [Field F]

/-- (312): the classes of the `(x₀, x₁, x_∞)` in `(Fˣ)³` with `x₀ + x₁ + x_∞ = 0`. -/
@[montpellier "140-4, 148"]
def U1 : Set (J Fˣ) := {j | ∃ x, cl x = j ∧ (x 0 + x 1 + x 2 : F) = 0}

variable {F}

lemma cl_mem_U1 {x : Fin 3 → Fˣ} : cl x ∈ U1 F ↔ (x 0 + x 1 + x 2 : F) = 0 := by
  constructor
  · rintro ⟨y, hy, h⟩
    obtain ⟨a, ha⟩ := cl_eq_iff.1 hy.symm
    rw [ha 0, ha 1, ha 2, Units.val_mul, Units.val_mul, Units.val_mul, ← mul_add, ← mul_add, h,
      mul_zero]
  · exact fun h => ⟨x, rfl, h⟩

/-- `U₁ ⊂ 𝒥⁰` is stable under `𝔖₃`: its inclusion is a map compatible with `𝔖₃`. -/
@[montpellier "140-4, 148"]
theorem perm_mem_U1 (s : Perm (Fin 3)) {j : J Fˣ} (h : j ∈ U1 F) : perm s j ∈ U1 F := by
  obtain ⟨x, rfl, hx⟩ := h
  rw [perm_cl, cl_mem_U1]
  have h1 := Equiv.sum_comp s⁻¹ fun i => (x i : F)
  rw [Fin.sum_univ_three, Fin.sum_univ_three] at h1
  exact h1.trans hx

/-- (312): `U_{0,3} ≃ U₁`, on the points over a field; `t = −x₀/x_∞` is `0`, `1`, `∞` when `x₀`,
`x₁`, `x_∞` vanishes. The inverse is `t ↦ (−t, t − 1, 1)`. -/
@[montpellier "140-4, 148"]
noncomputable def uEquiv : {t : F // t ≠ 0 ∧ t ≠ 1} ≃ U1 F :=
  Equiv.ofBijective (fun t => ⟨cl ![-Units.mk0 t.val t.property.1,
      Units.mk0 (t.val - 1) (sub_ne_zero.2 t.property.2), 1], cl_mem_U1.2 (by
        change (-t.val + (t.val - 1) + 1 : F) = 0
        ring)⟩) (by
    constructor
    · rintro ⟨t, ht⟩ ⟨t', ht'⟩ h
      obtain ⟨a, ha⟩ := cl_eq_iff.1 (congrArg Subtype.val h)
      have h2 : (1 : Fˣ) = a * 1 := ha 2
      have h0 : -Units.mk0 t ht.1 = a * -Units.mk0 t' ht'.1 := ha 0
      rw [mul_one] at h2
      rw [← h2, one_mul, neg_inj] at h0
      exact Subtype.ext (congrArg Units.val h0)
    · rintro ⟨_, x, rfl, hx⟩
      have h2 : (x 2 : F) ≠ 0 := (x 2).ne_zero
      refine ⟨⟨-(x 0 / x 2 : F), neg_ne_zero.2 (div_ne_zero (x 0).ne_zero h2), fun h => ?_⟩, ?_⟩
      · have h3 : (x 0 : F) = -x 2 := by
          field_simp at h
          linear_combination -h
        have h4 : (x 1 : F) = 0 := by linear_combination hx - h3
        exact (x 1).ne_zero h4
      · refine Subtype.ext (cl_eq_iff.2 ⟨(x 2)⁻¹, fun i => Units.ext ?_⟩)
        fin_cases i
        · change -(-(x 0 / x 2 : F)) = ((x 2)⁻¹ : Fˣ) * x 0
          rw [Units.val_inv_eq_inv_val]
          ring
        · change -(x 0 / x 2 : F) - 1 = ((x 2)⁻¹ : Fˣ) * x 1
          rw [Units.val_inv_eq_inv_val]
          field_simp
          linear_combination -hx
        · change (1 : F) = ((x 2)⁻¹ : Fˣ) * x 2
          rw [Units.val_inv_eq_inv_val, inv_mul_cancel₀ h2])

end Field

end Grothendieck.Folder140_4Trivialisation
