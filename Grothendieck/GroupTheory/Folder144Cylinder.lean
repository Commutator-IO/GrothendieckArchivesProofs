/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.GroupTheory.Torsion
public import Mathlib.Algebra.Group.MinimalAxioms
import Grothendieck.Attr

/-!
# Folder 144, pages 143 to 149: the group of the affine twists of a cylinder

The cylinder is `X = 𝕌 × 𝕀`, `𝕀 = [-1, 1]`, with universal covering `X~ = ℝ × 𝕀`. The formulas are
written here on `𝕌 × ℝ` and `ℝ × ℝ`; they multiply the second coordinate by a sign, so they preserve
`𝕌 × 𝕀` and `ℝ × 𝕀`, and every equality of actions below is asked only for `s` in `𝕀`, or for
`s = ±1`.

* `Twist A B`: the semidirect product `(μ × μ) · (A × B)`, `μ = {±1}`, the two signs acting by
  symmetry on the two factors; `(ε, ε').f_{a,b}` is `⟨ε, ε', a, b⟩`. With `A = B = ℚ` it is the
  group `G~` of (30), with `B = μ_∞` the group `G` of (29).
* `smul_strip`, `smul_cyl`: the actions (32) on `X~` and (33) on `X`; `cover_smul`: the first passes
  to the quotient in the second.
* `strip_faithful`, `cyl_faithful`, `fab_eq_iff`: the group acts faithfully on `X~`, even on its
  boundary; the quotient acts faithfully on `X`; (20).
* `finite_order_iff`: (28), and `exact31`: the exact sequence (31).
* `twist_boundary_iff`: (35). `boundary_invariant`: the invariant of p. 149, for the twists
  `g_{a,θ}` only; the page considers any automorphism that is the identity on the boundary.

## References

* A. Grothendieck, folder 144, pp. 143 to 149, transcription `transcripts/144/batch-08.fr.tex`.
  The page numbers are those of the edition; from p. 117 on,
  the pencilled number is one more. The facsimile was read for
  pp. 144 to 149.
-/

@[expose] public noncomputable section

namespace Grothendieck.Folder144

open Real

/-- The semidirect product `(μ × μ) · (A × B)`, whose elements are written `(ε, ε').f_{a,b}`. -/
@[ext] structure Twist (A B : Type*) where
  /-- The first sign; on the cylinder, the effect on the orientation. -/
  ε : ℤˣ
  /-- The second sign; on the cylinder, the effect on the generators of `π₁`. -/
  ε' : ℤˣ
  /-- The first parameter. -/
  a : A
  /-- The second parameter. -/
  b : B

namespace Twist

variable {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

instance : Mul (Twist A B) :=
  ⟨fun g h => ⟨g.ε * h.ε, g.ε' * h.ε', h.ε • g.a + h.a, h.ε' • g.b + h.b⟩⟩

instance : One (Twist A B) := ⟨⟨1, 1, 0, 0⟩⟩

instance : Inv (Twist A B) := ⟨fun g => ⟨g.ε⁻¹, g.ε'⁻¹, -(g.ε⁻¹ • g.a), -(g.ε'⁻¹ • g.b)⟩⟩

lemma mul_def (g h : Twist A B) :
    g * h = ⟨g.ε * h.ε, g.ε' * h.ε', h.ε • g.a + h.a, h.ε' • g.b + h.b⟩ := rfl

lemma one_def : (1 : Twist A B) = ⟨1, 1, 0, 0⟩ := rfl

/-- P. 146, (29), (30): the group law. -/
@[montpellier "144, 146"]
instance : Group (Twist A B) :=
  Group.ofLeftAxioms
    (fun g h k => by
      simp only [mul_def, mul_assoc, smul_add, smul_smul, add_assoc, mul_comm k.ε, mul_comm k.ε'])
    (fun g => by simp [mul_def, one_def])
    (fun g => by
      change (⟨g.ε⁻¹ * g.ε, g.ε'⁻¹ * g.ε', g.ε • -(g.ε⁻¹ • g.a) + g.a,
        g.ε' • -(g.ε'⁻¹ • g.b) + g.b⟩ : Twist A B) = ⟨1, 1, 0, 0⟩
      simp [smul_smul])

/-- `f_{a,b}`. -/
def f (a : A) (b : B) : Twist A B := ⟨1, 1, a, b⟩

/-- The signs act on `A × B` by symmetry on the two factors. -/
theorem signs_conj (ε ε' : ℤˣ) (a : A) (b : B) :
    (⟨ε, ε', 0, 0⟩ : Twist A B) * f a b * (⟨ε, ε', 0, 0⟩ : Twist A B)⁻¹ = f (ε • a) (ε' • b) := by
  rw [mul_inv_eq_iff_eq_mul]
  simp [mul_def, f, smul_smul]

/-- The homomorphism induced by a homomorphism `B → C`. -/
def map (φ : B →+ C) : Twist A B →* Twist A C where
  toFun g := ⟨g.ε, g.ε', g.a, φ g.b⟩
  map_one' := by simp [one_def]
  map_mul' g h := by simp [mul_def, Units.smul_def]

end Twist

open Twist

/-- The homomorphism `b ↦ exp(2iπb)` from `ℝ` to `𝕌`. -/
def e : ℝ →+ Additive Circle where
  toFun b := .ofMul (Circle.exp (2 * π * b))
  map_zero' := by simp
  map_add' b c := by
    rw [mul_add, Circle.exp_add]
    rfl

lemma exp_eq_one_iff (x : ℝ) : Circle.exp (2 * π * x) = 1 ↔ ∃ n : ℤ, x = n := by
  rw [Circle.exp_eq_one]
  refine exists_congr fun n => ⟨fun h => ?_, fun h => by rw [h]; ring⟩
  have : 2 * π ≠ 0 := by positivity
  apply mul_left_cancel₀ this
  rw [h]
  ring

/-- The square of a sign, in `ℝ`. -/
lemma sign_sq (ε : ℤˣ) : ((ε : ℤ) : ℝ) * (ε : ℤ) = 1 := by
  rcases Int.units_eq_one_or ε with h | h <;> simp [h]

/-- P. 147, (32): `((ε, ε').f_{a,b})(t, s) = (ε'(t + (as + b)), εε's)`. -/
@[montpellier "144, 147"]
def strip (g : Twist ℝ ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  ((g.ε' : ℤ) * (x.1 + (g.a * x.2 + g.b)), (g.ε : ℤ) * (g.ε' : ℤ) * x.2)

/-- P. 147: (32) is an action of the group on the covering `X~`. -/
@[montpellier "144, 147"]
instance : MulAction (Twist ℝ ℝ) (ℝ × ℝ) where
  smul := strip
  one_smul x := by
    change strip 1 x = x
    simp [strip, one_def]
  mul_smul g h x := by
    change strip (g * h) x = strip g (strip h x)
    simp only [strip, mul_def, Units.val_mul, Int.cast_mul, Units.smul_def, zsmul_eq_mul,
      Prod.mk.injEq]
    refine ⟨?_, by ring⟩
    linear_combination (((g.ε' : ℤ) : ℝ) * g.b) * sign_sq h.ε'

lemma smul_strip (g : Twist ℝ ℝ) (x : ℝ × ℝ) :
    g • x = ((g.ε' : ℤ) * (x.1 + (g.a * x.2 + g.b)), (g.ε : ℤ) * (g.ε' : ℤ) * x.2) := rfl

/-- P. 147, (33): `((ε, ε').g_{a,θ})(z, s) = ((zθ exp(2iπas))^ε', εε's)`. -/
@[montpellier "144, 147"]
def cyl (g : Twist ℝ (Additive Circle)) (x : Circle × ℝ) : Circle × ℝ :=
  ((x.1 * g.b.toMul * Circle.exp (2 * π * (g.a * x.2))) ^ (g.ε' : ℤ),
    (g.ε : ℤ) * (g.ε' : ℤ) * x.2)

/-- P. 147: (33) is an action of the group on the cylinder `X`. -/
@[montpellier "144, 147"]
instance : MulAction (Twist ℝ (Additive Circle)) (Circle × ℝ) where
  smul := cyl
  one_smul x := by
    change cyl 1 x = x
    simp [cyl, one_def]
  mul_smul g h x := by
    change cyl (g * h) x = cyl g (cyl h x)
    simp only [cyl, mul_def, Units.val_mul, Int.cast_mul, Units.smul_def, zsmul_eq_mul,
      Prod.mk.injEq]
    refine ⟨?_, by ring⟩
    rw [mul_comm (g.ε' : ℤ), zpow_mul]
    congr 1
    rw [show 2 * π * (((h.ε : ℤ) * g.a + h.a) * x.2) =
      2 * π * (g.a * ((h.ε : ℤ) * x.2)) + 2 * π * (h.a * x.2) by ring, Circle.exp_add]
    rcases Int.units_eq_one_or h.ε' with h' | h'
    · simp only [h', Units.val_one, zpow_one, Int.cast_one, mul_one, one_smul, toMul_add]
      simp only [mul_assoc, mul_comm, mul_left_comm]
    · rw [show 2 * π * (g.a * ((h.ε : ℤ) * ((h.ε' : ℤ) : ℝ) * x.2)) =
        -(2 * π * (g.a * ((h.ε : ℤ) * x.2))) by simp [h'], Circle.exp_neg]
      simp only [h', Units.val_neg, Units.val_one, zpow_neg, zpow_one, neg_smul, one_smul,
        toMul_add, toMul_neg, mul_inv, inv_inv]
      simp only [mul_assoc, mul_comm, mul_left_comm]

lemma smul_cyl (g : Twist ℝ (Additive Circle)) (x : Circle × ℝ) :
    g • x = ((x.1 * g.b.toMul * Circle.exp (2 * π * (g.a * x.2))) ^ (g.ε' : ℤ),
      (g.ε : ℤ) * (g.ε' : ℤ) * x.2) := rfl

/-- The covering `X~ → X`, `(t, s) ↦ (exp(2iπt), s)`. -/
def cover (x : ℝ × ℝ) : Circle × ℝ := (Circle.exp (2 * π * x.1), x.2)

/-- P. 147: the action (32) passes to the quotient in the action (33). -/
@[montpellier "144, 147"]
theorem cover_smul (g : Twist ℝ ℝ) (x : ℝ × ℝ) : cover (g • x) = map e g • cover x := by
  rw [smul_strip, smul_cyl]
  refine Prod.ext ?_ rfl
  change Circle.exp _ = (Circle.exp _ * Circle.exp (2 * π * g.b) * Circle.exp _) ^ (g.ε' : ℤ)
  rw [← Circle.exp_add, ← Circle.exp_add]
  rcases Int.units_eq_one_or g.ε' with h | h
  · simp only [h, Units.val_one, zpow_one, Int.cast_one]
    congr 1
    change 2 * π * (1 * (x.1 + (g.a * x.2 + g.b))) = 2 * π * x.1 + 2 * π * g.b + 2 * π * (g.a * x.2)
    ring
  · simp only [h, Units.val_neg, Units.val_one, zpow_neg, zpow_one, ← Circle.exp_neg,
      Int.cast_neg, Int.cast_one]
    congr 1
    change 2 * π * (-1 * (x.1 + (g.a * x.2 + g.b))) =
      -(2 * π * x.1 + 2 * π * g.b + 2 * π * (g.a * x.2))
    ring

lemma signs_eq {ε ε' η η' : ℤˣ} (h : ε' = η')
    (h1 : ((ε : ℤ) : ℝ) * (ε' : ℤ) * 1 = (η : ℤ) * (η' : ℤ) * 1) : ε = η := by
  subst h
  have h2 : ((ε' : ℤ) : ℝ) ≠ 0 := fun h => by simpa [h] using sign_sq ε'
  rw [mul_one, mul_one] at h1
  exact Units.ext (by exact_mod_cast mul_right_cancel₀ h2 h1)

/-- P. 144: the group acts faithfully on `X~`, and even on the boundary `s = ±1` of `X~`. -/
@[montpellier "144, 144"]
theorem strip_faithful {g h : Twist ℝ ℝ}
    (H : ∀ t s : ℝ, s = -1 ∨ s = 1 → g • (t, s) = h • (t, s)) : g = h := by
  have k : ∀ t s : ℝ, s = -1 ∨ s = 1 →
      ((g.ε' : ℤ) : ℝ) * (t + (g.a * s + g.b)) = (h.ε' : ℤ) * (t + (h.a * s + h.b)) :=
    fun t s hs => congrArg Prod.fst (H t s hs)
  have h0 := k 0 1 (.inr rfl)
  have h1 := k 1 1 (.inr rfl)
  have h2 := k 0 (-1) (.inl rfl)
  have e' : g.ε' = h.ε' := Units.ext (by exact_mod_cast (by linear_combination h1 - h0 :
    ((g.ε' : ℤ) : ℝ) = (h.ε' : ℤ)))
  have h3 : ((h.ε' : ℤ) : ℝ) ≠ 0 := fun h' => by simpa [h'] using sign_sq h.ε'
  rw [e'] at h0 h2
  have h0' := mul_left_cancel₀ h3 h0
  have h2' := mul_left_cancel₀ h3 h2
  exact Twist.ext (signs_eq e' (congrArg Prod.snd (H 0 1 (.inr rfl)))) e' (by linarith)
    (by linarith)

/-- An affine function with integral values on `[-1, 1]` is constant. -/
lemma affine_int {x y : ℝ} (h : ∀ s ∈ Set.Icc (-1 : ℝ) 1, ∃ n : ℤ, x * s + y = n) : x = 0 := by
  by_contra hx
  obtain ⟨n, hn⟩ := h 0 (by norm_num)
  have hp : 0 < |x| + 1 := by positivity
  have hs : (|x| + 1)⁻¹ ∈ Set.Icc (-1 : ℝ) 1 :=
    ⟨by linarith [inv_pos.2 hp], inv_le_one_of_one_le₀ (by linarith [abs_nonneg x])⟩
  obtain ⟨m, hm⟩ := h _ hs
  have h1 : x * (|x| + 1)⁻¹ = ((m - n : ℤ) : ℝ) := by
    push_cast
    linarith
  have h2 : |x * (|x| + 1)⁻¹| < 1 := by
    rw [abs_mul, abs_of_pos (inv_pos.2 hp), ← div_eq_mul_inv, div_lt_one hp]
    linarith
  rw [h1, ← Int.cast_abs] at h2
  have h3 : m - n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h2)
  rw [h3, Int.cast_zero, mul_eq_zero] at h1
  exact h1.elim hx (inv_pos.2 hp).ne'

lemma e_eq_zero_iff (b : ℝ) : e b = 0 ↔ ∃ n : ℤ, b = n := exp_eq_one_iff b

/-- P. 145, (21): the quotient of the group acts faithfully on `X`. -/
@[montpellier "144, 145"]
theorem cyl_faithful {g h : Twist ℝ (Additive Circle)}
    (H : ∀ z : Circle, ∀ s ∈ Set.Icc (-1 : ℝ) 1, g • (z, s) = h • (z, s)) : g = h := by
  have k : ∀ z : Circle, ∀ s ∈ Set.Icc (-1 : ℝ) 1,
      (z * g.b.toMul * Circle.exp (2 * π * (g.a * s))) ^ (g.ε' : ℤ) =
        (z * h.b.toMul * Circle.exp (2 * π * (h.a * s))) ^ (h.ε' : ℤ) :=
    fun z s hs => congrArg Prod.fst (H z s hs)
  have m0 : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by norm_num
  have k0 : ∀ z : Circle, (z * g.b.toMul) ^ (g.ε' : ℤ) = (z * h.b.toMul) ^ (h.ε' : ℤ) := by
    simpa using fun z => k z 0 m0
  have hz : ∀ z : Circle, z ^ (g.ε' : ℤ) = z ^ (h.ε' : ℤ) := by
    intro z
    have h1 := k0 z
    have h2 := k0 1
    rw [one_mul, one_mul] at h2
    rw [mul_zpow, mul_zpow, h2] at h1
    exact mul_right_cancel h1
  have hc : Circle.exp (2 * π * 4⁻¹) ^ 2 ≠ 1 := by
    rw [sq, ← Circle.exp_add, ← mul_add, Ne, exp_eq_one_iff]
    rintro ⟨n, hn⟩
    have h2 : (1 : ℝ) = ((2 * n : ℤ) : ℝ) := by
      push_cast
      linarith
    have h3 : (1 : ℤ) = 2 * n := by exact_mod_cast h2
    omega
  have e' : g.ε' = h.ε' := by
    have hz := hz (Circle.exp (2 * π * 4⁻¹))
    rcases Int.units_eq_one_or g.ε' with hg | hg <;> rcases Int.units_eq_one_or h.ε' with hh | hh
    · rw [hg, hh]
    · rw [hg, hh, Units.val_neg, Units.val_one, zpow_neg, zpow_one, ← mul_eq_one_iff_eq_inv,
        ← sq] at hz
      exact absurd hz hc
    · rw [hg, hh, Units.val_neg, Units.val_one, zpow_neg, zpow_one, eq_comm,
        ← mul_eq_one_iff_eq_inv, ← sq] at hz
      exact absurd hz hc
    · rw [hg, hh]
  have inj : ∀ x y : Circle, x ^ (h.ε' : ℤ) = y ^ (h.ε' : ℤ) → x = y := by
    intro x y hxy
    rcases Int.units_eq_one_or h.ε' with hh | hh <;> rw [hh] at hxy <;> simpa using hxy
  have hb : g.b.toMul = h.b.toMul := by
    have h2 := k0 1
    rw [one_mul, one_mul, e'] at h2
    exact inj _ _ h2
  have ha : g.a - h.a = 0 := affine_int (y := 0) fun s hs => by
    have h2 := k 1 s hs
    rw [e', hb] at h2
    have h3 := mul_left_cancel (inj _ _ h2)
    rw [← exp_eq_one_iff, add_zero, show 2 * π * ((g.a - h.a) * s) =
      2 * π * (g.a * s) - 2 * π * (h.a * s) by ring, Circle.exp_sub, h3, div_self']
  exact Twist.ext (signs_eq e' (congrArg Prod.snd (H 1 1 (by norm_num)))) e' (sub_eq_zero.1 ha) hb

/-- P. 144, (17), (20): `f_{a,b}` and `f_{a',b'}` have the same action on `X` if and only if
`a = a'` and `b ≡ b' (ℤ)`. -/
@[montpellier "144, 144"]
theorem fab_eq_iff (a b a' b' : ℝ) :
    (∀ t : ℝ, ∀ s ∈ Set.Icc (-1 : ℝ) 1, cover ((f a b : Twist ℝ ℝ) • (t, s)) =
      cover ((f a' b' : Twist ℝ ℝ) • (t, s))) ↔ a = a' ∧ ∃ n : ℤ, b - b' = n := by
  rw [← e_eq_zero_iff, map_sub, sub_eq_zero]
  constructor
  · intro H
    have h1 : map e (f a b) = map e (f a' b') := cyl_faithful fun z s hs => by
      obtain ⟨t, rfl⟩ := Circle.exp_surjective z
      have h2 := H (t / (2 * π)) s hs
      rw [cover_smul, cover_smul] at h2
      have h3 : cover (t / (2 * π), s) = (Circle.exp t, s) := by
        rw [cover, mul_div_cancel₀ t (by positivity)]
      rwa [h3] at h2
    exact ⟨congrArg Twist.a h1, congrArg Twist.b h1⟩
  · rintro ⟨rfl, h⟩ t s -
    rw [cover_smul, cover_smul]
    congr 1
    exact Twist.ext rfl rfl rfl h

lemma exp_isOfFinOrder_iff (a : ℝ) : IsOfFinOrder (Circle.exp (2 * π * a)) ↔ ∃ q : ℚ, a = q := by
  have hp : ∀ n : ℕ, Circle.exp (2 * π * a) ^ n = Circle.exp (2 * π * (n * a)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ih, ← Circle.exp_add]
      congr 1
      push_cast
      ring
  rw [isOfFinOrder_iff_pow_eq_one]
  constructor
  · rintro ⟨n, hn, h⟩
    rw [hp, exp_eq_one_iff] at h
    obtain ⟨m, hm⟩ := h
    refine ⟨m / n, ?_⟩
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    push_cast
    rw [← hm, mul_div_cancel_left₀ _ hn']
  · rintro ⟨q, rfl⟩
    refine ⟨q.den, q.den_pos, ?_⟩
    rw [hp, exp_eq_one_iff]
    refine ⟨q.num, ?_⟩
    exact_mod_cast Rat.den_mul_eq_num q

/-- P. 146, (28): the rotations `θ exp(-2iπa)` and `θ exp(2iπa)` induced by `g_{a,θ}` on the
boundary are of finite order if and only if `θ` is a root of unity and `a` is rational. -/
@[montpellier "144, 146"]
theorem finite_order_iff (θ : Circle) (a : ℝ) :
    (IsOfFinOrder (θ * Circle.exp (-(2 * π * a))) ∧ IsOfFinOrder (θ * Circle.exp (2 * π * a))) ↔
      IsOfFinOrder θ ∧ ∃ q : ℚ, a = q := by
  rw [← exp_isOfFinOrder_iff, Circle.exp_neg]
  constructor
  · rintro ⟨h1, h2⟩
    have h3 : IsOfFinOrder θ := by
      have h := h1.mul h2
      rw [mul_mul_mul_comm, inv_mul_cancel, mul_one, ← sq] at h
      exact h.of_pow two_ne_zero
    refine ⟨h3, ?_⟩
    have h := h3.inv.mul h2
    rwa [inv_mul_cancel_left] at h
  · rintro ⟨h1, h2⟩
    exact ⟨h1.mul h2.inv, h1.mul h2⟩

/-- The group `μ_∞` of the roots of unity. -/
abbrev MuInf : Type := CommGroup.torsion Circle

/-- The homomorphism `ℚ → μ_∞`, `q ↦ exp(2iπq)`. -/
def eQ : ℚ →+ Additive MuInf where
  toFun q := .ofMul ⟨Circle.exp (2 * π * q), (exp_isOfFinOrder_iff _).2 ⟨q, rfl⟩⟩
  map_zero' := by
    change Additive.ofMul _ = Additive.ofMul 1
    congr 1
    exact Subtype.ext (by simp)
  map_add' b c := by
    change Additive.ofMul _ = Additive.ofMul (_ * _)
    congr 1
    refine Subtype.ext ?_
    change _ = Circle.exp _ * Circle.exp _
    rw [← Circle.exp_add]
    push_cast
    rw [mul_add]

lemma eQ_eq_zero_iff (q : ℚ) : eQ q = 0 ↔ ∃ n : ℤ, q = n := by
  have h : eQ q = 0 ↔ Circle.exp (2 * π * q) = 1 := Subtype.ext_iff (a1 := (eQ q).toMul) (a2 := 1)
  rw [h, exp_eq_one_iff]
  exact exists_congr fun n => by exact_mod_cast Iff.rfl

/-- The homomorphism `ℤ → G~`, `n ↦ f_{0,n}`. -/
def fZ : Multiplicative ℤ →* Twist ℚ ℚ where
  toFun n := f 0 (n.toAdd : ℚ)
  map_one' := by simp [f, one_def]
  map_mul' m n := by simp [f, mul_def]

/-- P. 146, (31): the exact sequence `1 → ℤ → G~ → G → 1`, `n ↦ f_{0,n}`,
`(ε, ε').f_{a,b} ↦ (ε, ε').g_{a,exp(2iπb)}`. On the page the first index of `f_{0,n}` is badly
formed and looks like a `1`; the kernel is given by the index `0`. -/
@[montpellier "144, 146"]
theorem exact31 : Function.Injective fZ ∧ fZ.range = (map eQ : Twist ℚ ℚ →* _).ker ∧
    Function.Surjective (map eQ : Twist ℚ ℚ →* Twist ℚ (Additive MuInf)) := by
  refine ⟨fun m n h => ?_, ?_, fun g => ?_⟩
  · have h1 : ((m.toAdd : ℤ) : ℚ) = (n.toAdd : ℤ) := congrArg Twist.b h
    exact Multiplicative.toAdd.injective (by exact_mod_cast h1)
  · ext g
    rw [MonoidHom.mem_range, MonoidHom.mem_ker]
    constructor
    · rintro ⟨n, rfl⟩
      exact Twist.ext rfl rfl rfl ((eQ_eq_zero_iff _).2 ⟨_, rfl⟩)
    · intro h
      obtain ⟨n, hn⟩ := (eQ_eq_zero_iff g.b).1 (congrArg Twist.b h)
      exact ⟨.ofAdd n, Twist.ext (congrArg Twist.ε h).symm (congrArg Twist.ε' h).symm
        (congrArg Twist.a h).symm hn.symm⟩
  · obtain ⟨t, ht⟩ := Circle.exp_surjective (g.b.toMul : Circle)
    have h1 : Circle.exp (2 * π * (t / (2 * π))) = (g.b.toMul : Circle) := by
      rw [mul_div_cancel₀ t (by positivity), ht]
    obtain ⟨q, hq⟩ := (exp_isOfFinOrder_iff (t / (2 * π))).1 (h1 ▸ g.b.toMul.property)
    refine ⟨⟨g.ε, g.ε', g.a, q⟩, Twist.ext rfl rfl rfl (Subtype.ext ?_)⟩
    change Circle.exp (2 * π * q) = _
    rw [← hq, h1]
    rfl

/-- P. 148, (34), (35): `g_a(z, s) = (z exp(2iπas), s)` is the identity on the boundary of `X`
if and only if `a` is an integer. -/
@[montpellier "144, 148"]
theorem twist_boundary_iff (a : ℝ) : (∀ z : Circle, ∀ s : ℝ, s = -1 ∨ s = 1 →
    (f a 0 : Twist ℝ (Additive Circle)) • (z, s) = (z, s)) ↔ ∃ n : ℤ, a = n := by
  have h : ∀ (z : Circle) (s : ℝ), (f a 0 : Twist ℝ (Additive Circle)) • (z, s) =
      (z * Circle.exp (2 * π * (a * s)), s) := by
    intro z s
    rw [smul_cyl]
    simp [f]
  constructor
  · intro H
    have h1 := congrArg Prod.fst ((h 1 1).symm.trans (H 1 1 (.inr rfl)))
    rw [← exp_eq_one_iff]
    simpa using h1
  · rintro ⟨n, rfl⟩ z s hs
    rw [h, (exp_eq_one_iff _).2, mul_one]
    rcases hs with rfl | rfl
    · exact ⟨-n, by push_cast; ring⟩
    · exact ⟨n, by ring⟩

/-- P. 149, for the twists `g_{a,θ}` that are the identity on the boundary of `X` (the page
considers any such automorphism). There is an integer `n` such that the lift `f_{a,b}` of
`g_{a,θ}` that is the identity on the side `s = -1` of `X~` is the translation by `n` on the side
`s = 1`, while the lift that is the identity on the side `s = 1` is the translation by `-n` on the
side `s = -1`; the second lift is the first followed by the translation by `-n`. -/
@[montpellier "144, 149"]
theorem boundary_invariant (a : ℝ) (θ : Circle)
    (H : ∀ z : Circle, ∀ s : ℝ, s = -1 ∨ s = 1 →
      (f a (.ofMul θ) : Twist ℝ (Additive Circle)) • (z, s) = (z, s)) :
    ∃ (n : ℤ) (b b' : ℝ), e b = .ofMul θ ∧ e b' = .ofMul θ ∧
      (∀ t : ℝ, (f a b : Twist ℝ ℝ) • (t, (-1 : ℝ)) = (t, -1) ∧
        (f a b : Twist ℝ ℝ) • (t, (1 : ℝ)) = (t + n, 1)) ∧
      (∀ t : ℝ, (f a b' : Twist ℝ ℝ) • (t, (1 : ℝ)) = (t, 1) ∧
        (f a b' : Twist ℝ ℝ) • (t, (-1 : ℝ)) = (t - n, -1)) ∧
      (f a b' : Twist ℝ ℝ) = f 0 (-n : ℝ) * f a b := by
  have h : ∀ (z : Circle) (s : ℝ), (f a (.ofMul θ) : Twist ℝ (Additive Circle)) • (z, s) =
      (z * θ * Circle.exp (2 * π * (a * s)), s) := by
    intro z s
    rw [smul_cyl]
    simp [f]
  have hl : ∀ b t s : ℝ, (f a b : Twist ℝ ℝ) • (t, s) = (t + (a * s + b), s) := by
    intro b t s
    rw [smul_strip]
    simp [f]
  have h1 : θ * Circle.exp (2 * π * a) = 1 := by
    simpa using congrArg Prod.fst ((h 1 1).symm.trans (H 1 1 (.inr rfl)))
  have h2 : θ * (Circle.exp (2 * π * a))⁻¹ = 1 := by
    simpa [Circle.exp_neg] using congrArg Prod.fst ((h 1 (-1)).symm.trans (H 1 (-1) (.inl rfl)))
  obtain ⟨n, hn⟩ : ∃ n : ℤ, 2 * a = n := by
    rw [← exp_eq_one_iff, show 2 * π * (2 * a) = 2 * π * a + 2 * π * a by ring, Circle.exp_add]
    rw [mul_inv_eq_one] at h2
    rwa [h2] at h1
  refine ⟨n, a, -a, ?_, ?_, fun t => ?_, fun t => ?_, ?_⟩
  · exact (mul_inv_eq_one.1 h2).symm
  · change Circle.exp (2 * π * -a) = θ
    rw [mul_neg, Circle.exp_neg]
    exact inv_eq_of_mul_eq_one_left h1
  · rw [hl, hl, ← hn]
    exact ⟨Prod.ext (by ring) rfl, Prod.ext (by ring) rfl⟩
  · rw [hl, hl, ← hn]
    exact ⟨Prod.ext (by ring) rfl, Prod.ext (by ring) rfl⟩
  · refine Twist.ext rfl rfl ?_ ?_
    · simp [f, mul_def]
    · simp only [f, mul_def, one_smul, ← hn]
      ring

end Grothendieck.Folder144
