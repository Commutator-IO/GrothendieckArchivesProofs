/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.Nilpotent.Basic
public import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.Tactic
import Grothendieck.Attr

/-!
# Folder 159: projective connections and formal rigidity

A projective bundle `P` of relative dimension `r` over `X` with a section `σ` is given by an
extension `0 → Ω → E → 𝒪 → 0`; let `Ŝ` be the ring of its formal completion along `σ`.

* Pp. 3 to 6: the operation of `Ω` on `Ŝ` and on the completion `L̂` of `𝒪(1)`, when the extension
  splits: `quotient_shift`, `shift_shift`, `algebra_action`, `twisted_action`,
  `projection_equivariant`, `graded_action`.
* P. 12: `dimension_identity`.
* Pp. 27, 32: connections on `𝒪_X[[ω₀]]`: `conn`, `conn_unique`, `conn_smul`, `conn_mem`.
* Pp. 25 to 29, 33, the main statement: over a `ℚ`-algebra, a connection `C` on the algebra
  `𝒪_X[[ω₀]]` whose term `ϖ₀` is invertible comes from a connection on the bundle `P` of projective
  lines, by an automorphism which is unique once its class modulo `J⁴` is given: `rigidity`.
  The uniqueness holds as soon as `ϖ₀` is not a zero divisor: `rigidity_unique`. The automorphisms
  which preserve the connections coming from `P` are parametrised by `Γ(Ω^{⊗2})`: `rigidity`
  applied to such a `C`; an automorphism which fixes one of them is the identity:
  `stabilizer_trivial`.
* P. 31: the lemma on groups: `group_lemma`, `quotient_lemma`, `orbit_lemma`.

What is treated is the affine case with a coordinate: `X` is the spectrum of a ring `A`, `Ω¹_{X/S}`
is free with a basis `dx`, so that `d` is a derivation of `A`, and `Ω` is free with a basis `ω₀`. A
connection which comes from `P` is then a Riccati equation `C(ω₀) = a + bω₀ + eω₀²` (p. 26: it has
values in `Ω⁻¹ + 𝒪 + Ω`). The sheaves, the obstruction to a global choice and the application to the
moduli of curves are not treated.

## References

* A. Grothendieck, folder 159, transcriptions `transcripts/159/batch-01.fr.tex`, `batch-02.fr.tex`.
  The facsimile was read for pp. 1 to 7, 10, 12 and 24 to 33.
-/

@[expose] public section

namespace Grothendieck.Folder159

open PowerSeries

/-! ### Pages 3 to 6: the operation of `Ω` on the formal completion -/

section Action

variable {S Ω : Type*} [CommRing S] [AddCommGroup Ω] [Module S Ω]

/-- P. 4: the operation of `a` on the linear forms with nilpotent values, `φᵃ = φ/(1 + φ(a))`. -/
@[montpellier "159, 4"]
noncomputable def shift (φ : Ω →ₗ[S] S) (a : Ω) : Ω →ₗ[S] S := Ring.inverse (1 + φ a) • φ

/-- P. 3: `u_a(x, λ) = (x + λa, λ)` transforms the quotient `(x, λ) ↦ φ(x) + λ` of `Ω × S` into the
one defined by `φᵃ`, multiplied by `1 + φ(a)`. -/
@[montpellier "159, 3"]
theorem quotient_shift (φ : Ω →ₗ[S] S) (hφ : ∀ x, IsNilpotent (φ x)) (a x : Ω) (l : S) :
    φ (x + l • a) + l = (1 + φ a) * (shift φ a x + l) := by
  have h : (1 + φ a) * Ring.inverse (1 + φ a) = 1 := Ring.mul_inverse_cancel _ (hφ a).isUnit_one_add
  simp only [shift, map_add, map_smul, LinearMap.smul_apply, smul_eq_mul]
  linear_combination -φ x * h

/-- P. 4: this is an operation of the group `Ω`, `(φᵃ)ᵇ = φᵃ⁺ᵇ`. -/
@[montpellier "159, 4"]
theorem shift_shift (φ : Ω →ₗ[S] S) (hφ : ∀ x, IsNilpotent (φ x)) (a b : Ω) :
    shift (shift φ a) b = shift φ (a + b) := by
  have ha := Ring.mul_inverse_cancel _ (hφ a).isUnit_one_add
  have hab := Ring.mul_inverse_cancel _ (hφ (a + b)).isUnit_one_add
  have hn : IsNilpotent (shift φ a b) := by
    rw [shift, LinearMap.smul_apply, smul_eq_mul]
    exact (Commute.all _ _).isNilpotent_mul_left (hφ b)
  have hb := Ring.mul_inverse_cancel _ hn.isUnit_one_add
  ext x
  change Ring.inverse (1 + shift φ a b) * (Ring.inverse (1 + φ a) * φ x) =
    Ring.inverse (1 + φ (a + b)) * φ x
  have e : (1 + φ a) * (1 + shift φ a b) = 1 + φ (a + b) := by
    rw [shift, LinearMap.smul_apply, smul_eq_mul, map_add]
    linear_combination φ b * ha
  rw [← e] at hab ⊢
  linear_combination (Ring.inverse (1 + φ a) * Ring.inverse (1 + shift φ a b) * φ x) * (-hab) +
    Ring.inverse ((1 + φ a) * (1 + shift φ a b)) * φ x *
      ((1 + shift φ a b) * Ring.inverse (1 + shift φ a b) * ha + hb)

end Action

section Algebra

variable {R Ω : Type*} [CommRing R] [AddCommGroup Ω]

/-- P. 4: let `Ŝ` be a ring with an additive map `Ω → Ŝ`. If `u_a`, `u_b` are endomorphisms of the
ring `Ŝ` with `u_a(ω) = ω/(1 + a)` and `u_b(ω) = ω/(1 + b)`, then `u_a u_b(ω) = ω/(1 + a + b)`. -/
@[montpellier "159, 4"]
theorem algebra_action (i : Ω →+ R) {a b : Ω} {u v : R →+* R}
    (hu : ∀ w, u (i w) * (1 + i a) = i w) (hv : ∀ w, v (i w) * (1 + i b) = i w) (w : Ω) :
    u (v (i w)) * (1 + i (a + b)) = i w := by
  have h := congrArg u (hv w)
  rw [map_mul, map_add, map_one] at h
  rw [map_add]
  linear_combination (1 + i a) * h + hu w - u (v (i w)) * hu b

/-- P. 5: the operation on `L̂`, `u_aᴸ(g) = (1 + a) u_a(g)`. -/
@[montpellier "159, 5"]
def twisted (i : Ω →+ R) (a : Ω) (u : R →+* R) (g : R) : R := (1 + i a) * u g

/-- P. 5: `u_aᴸ u_bᴸ` is the operation attached to `a + b` and `u_a u_b`. -/
@[montpellier "159, 5"]
theorem twisted_action (i : Ω →+ R) {a b : Ω} {u v : R →+* R}
    (hu : ∀ w, u (i w) * (1 + i a) = i w) (g : R) :
    twisted i a u (twisted i b v g) = twisted i (a + b) (u.comp v) g := by
  simp only [twisted, map_mul, map_add, map_one, RingHom.comp_apply]
  linear_combination u (v g) * hu b

/-- P. 5: the verification that the projection `π(ω ⊗ f + e ⊗ g) = ωf + g` is compatible with
`u_aᴱ(ω ⊗ f + e ⊗ g) = ω ⊗ u_a(f) + (e + a) ⊗ u_a(g)` and with `u_aᴸ`. -/
@[montpellier "159, 5"]
theorem projection_equivariant (i : Ω →+ R) {a : Ω} {u : R →+* R}
    (hu : ∀ w, u (i w) * (1 + i a) = i w) (w : Ω) (f g : R) :
    (i w * u f + i a * u g) + u g = twisted i a u (i w * f + g) := by
  simp only [twisted, map_mul, map_add]
  linear_combination -u f * hu w

/-- P. 6: for `a` in the ideal `J`, `f ∈ Jⁿ` and `g ∈ Jⁿ⁺¹`,
`f/(1 + a)ⁿ + g/(1 + a)ⁿ⁺¹` is `f - naf + g` modulo `Jⁿ⁺²`. So `a` operates on the extension
`Jⁿ/Jⁿ⁺²` by `f ↦ -naf`. -/
@[montpellier "159, 6"]
theorem graded_action {J : Ideal R} {a v f g : R} (n : ℕ) (ha : a ∈ J) (hv : v * (1 + a) = 1)
    (hf : f ∈ J ^ n) (hg : g ∈ J ^ (n + 1)) :
    f * v ^ n + g * v ^ (n + 1) - (f - n * a * f + g) ∈ J ^ (n + 2) := by
  have ha2 : a * a ∈ J ^ 2 := by rw [pow_two]; exact Ideal.mul_mem_mul ha ha
  have key : ∀ m : ℕ, v ^ m - (1 - m * a) ∈ J ^ 2 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have e : v ^ (m + 1) - (1 - ((m + 1 : ℕ) : R) * a) =
          v * (v ^ m - (1 - m * a)) + (v + m * v) * (a * a) := by
        push_cast
        linear_combination (1 - a - m * a) * hv
      rw [e]
      exact add_mem (Ideal.mul_mem_left _ _ ih) (Ideal.mul_mem_left _ _ ha2)
  have key1 : v ^ (n + 1) - 1 ∈ J := by
    have h := Ideal.pow_le_self (I := J) two_ne_zero (key (n + 1))
    have e : v ^ (n + 1) - 1 = v ^ (n + 1) - (1 - ((n + 1 : ℕ) : R) * a) +
        -((n + 1 : ℕ) : R) * a := by ring
    rw [e]
    exact add_mem h (Ideal.mul_mem_left _ _ ha)
  have e : f * v ^ n + g * v ^ (n + 1) - (f - n * a * f + g) =
      f * (v ^ n - (1 - n * a)) + g * (v ^ (n + 1) - 1) := by ring
  rw [e]
  refine add_mem ?_ ?_
  · rw [pow_add]; exact Ideal.mul_mem_mul hf (key n)
  · rw [show n + 2 = n + 1 + 1 from rfl, pow_succ]; exact Ideal.mul_mem_mul hg key1

end Algebra

/-- P. 12: `g(g+1)/2 - (3g-3) = (g² - 5g + 6)/2 = (g-2)(g-3)/2`, the codimension of the moduli of
curves in the moduli of abelian varieties. -/
@[montpellier "159, 12"]
theorem dimension_identity (g : ℚ) :
    g * (g + 1) / 2 - (3 * g - 3) = (g ^ 2 - 5 * g + 6) / 2 ∧
      (g ^ 2 - 5 * g + 6) / 2 = (g - 2) * (g - 3) / 2 := by
  constructor <;> ring

/-- P. 10: let `ψ` be an alternating form on `DR`, `i : Ω → DR` with `ψ = 0` on `Ω`, and `q` a
splitting. For the splitting `q'(t) = q(t) + u(t)` the form `φ₀(t, t') = ψ(q(t), q(t'))` becomes
`φ₀(t, t') + ⟨t, u(t')⟩ - ⟨t', u(t)⟩`, where `⟨t, w⟩ = ψ(q(t), w)`. -/
@[montpellier "159, 10"]
theorem splitting_change {S M N T : Type*} [CommRing S] [AddCommGroup M] [Module S M]
    [AddCommGroup N] [Module S N] [AddCommGroup T] [Module S T] {ψ : M →ₗ[S] M →ₗ[S] S}
    (hψ : ∀ x, ψ x x = 0) (i : N →ₗ[S] M) (hi : ∀ x y, ψ (i x) (i y) = 0) (q : T →ₗ[S] M)
    (u : T →ₗ[S] N) (t t' : T) :
    ψ (q t + i (u t)) (q t' + i (u t')) =
      ψ (q t) (q t') + ψ (q t) (i (u t')) - ψ (q t') (i (u t)) := by
  have h := hψ (i (u t) + q t')
  simp only [map_add, LinearMap.add_apply, hψ] at h ⊢
  linear_combination h + hi (u t) (u t')

/-! ### Pages 25 to 33: connections on `𝒪_X[[ω₀]]` -/

section Connections

variable {A : Type*} [CommRing A]

/-- The derivation of the coefficients of a power series. -/
noncomputable def coeffDeriv (d : Derivation ℤ A A) (f : A⟦X⟧) : A⟦X⟧ := mk fun n => d (coeff n f)

/-- Pp. 27, 32: the connection `C` of the algebra `𝒪_X[[ω₀]]` with `C(ω₀) = c` and `C(λ) = dλ`. The
forms are written in the basis `dx` of `Ω¹_{X/S}`. -/
@[montpellier "159, 32"]
noncomputable def conn (d : Derivation ℤ A A) (c : A⟦X⟧) : Derivation ℤ A⟦X⟧ A⟦X⟧ :=
  Derivation.mk' (AddMonoidHom.toIntLinearMap
    { toFun := fun f => coeffDeriv d f + derivative f * c
      map_zero' := by ext n; simp [coeffDeriv]
      map_add' := fun f g => by
        ext n
        simp only [coeffDeriv, map_add, coeff_mk, add_mul]
        ring }) (by
    intro f g
    have h : coeffDeriv d (f * g) = f * coeffDeriv d g + g * coeffDeriv d f := by
      ext n
      rw [mul_comm g]
      simp only [coeffDeriv, coeff_mk, map_add, coeff_mul, map_sum, Derivation.leibniz, smul_eq_mul,
        Finset.sum_add_distrib]
      congr 1
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    change coeffDeriv d (f * g) + derivative (f * g) * c =
      f * (coeffDeriv d g + derivative g * c) + g * (coeffDeriv d f + derivative f * c)
    rw [h, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    ring)

theorem conn_apply (d : Derivation ℤ A A) (c f : A⟦X⟧) :
    conn d c f = coeffDeriv d f + derivative f * c := rfl

theorem conn_X (d : Derivation ℤ A A) (c : A⟦X⟧) : conn d c X = c := by
  rw [conn_apply, derivative_X, one_mul]
  convert zero_add c
  ext n
  rw [coeffDeriv, coeff_mk, coeff_X]
  split_ifs <;> simp

theorem conn_C (d : Derivation ℤ A A) (c : A⟦X⟧) (l : A) : conn d c (C l) = C (d l) := by
  rw [conn_apply, derivative_C, zero_mul, add_zero]
  ext n
  rw [coeffDeriv, coeff_mk, coeff_C, coeff_C]
  split_ifs <;> simp

/-- P. 27: `C(λω₀) = λC(ω₀) + ω₀dλ`. So the terms `ϖᵢ`, `i ≠ 1`, are linear and `ϖ₁` is a connection
of the module `Ω` (p. 32). -/
@[montpellier "159, 27"]
theorem conn_smul (d : Derivation ℤ A A) (c : A⟦X⟧) (l : A) :
    conn d c (C l * X) = C l * c + X * C (d l) := by
  rw [Derivation.leibniz, conn_X, conn_C, smul_eq_mul, smul_eq_mul]

/-- P. 32: `C(Jⁱ⁺¹) ⊂ Jⁱ`. -/
@[montpellier "159, 32"]
theorem conn_mem (d : Derivation ℤ A A) (c : A⟦X⟧) (i : ℕ) {f : A⟦X⟧} (hf : X ^ (i + 1) ∣ f) :
    X ^ i ∣ conn d c f := by
  obtain ⟨g, rfl⟩ := hf
  rw [Derivation.leibniz, Derivation.leibniz_pow, conn_X, Nat.add_sub_cancel]
  simp only [smul_eq_mul, nsmul_eq_mul]
  refine dvd_add ?_ ?_
  · rw [pow_succ, mul_assoc]; exact dvd_mul_right _ _
  · exact ⟨g * (((i + 1 : ℕ) : A⟦X⟧) * c), by ring⟩

/-- P. 32: a connection of the algebra is known when its restriction to `Ω` is. -/
@[montpellier "159, 32"]
theorem conn_unique (d : Derivation ℤ A A) {D : Derivation ℤ A⟦X⟧ A⟦X⟧}
    (hD : ∀ l, D (C l) = C (d l)) : D = conn d (D X) := by
  have hE : ∀ f, (D - conn d (D X)) f = D f - conn d (D X) f := fun _ => rfl
  set E := D - conn d (D X) with hEd
  have hX : E X = 0 := by rw [hE, conn_X, sub_self]
  have hC : ∀ l, E (C l) = 0 := fun l => by rw [hE, conn_C, hD, sub_self]
  have hp : ∀ p : Polynomial A, E (p : A⟦X⟧) = 0 := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [Polynomial.coe_add, map_add, hp, hq, add_zero]
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coe_mul, Polynomial.coe_pow,
        Polynomial.coe_C, Polynomial.coe_X, Derivation.leibniz, Derivation.leibniz_pow, hX, hC]
      simp
  have hz : ∀ f, E f = 0 := by
    intro f
    ext n
    have hd : X ^ (n + 2) ∣ f - (trunc (n + 2) f : A⟦X⟧) := by
      rw [X_pow_dvd_iff]
      intro m hm
      rw [map_sub, Polynomial.coeff_coe, coeff_trunc, ite_eq_left hm, sub_self]
    obtain ⟨g, hg⟩ := hd
    have : E f = X ^ (n + 2) * E g := by
      have h := congrArg E hg
      rw [map_sub, hp, sub_zero, Derivation.leibniz, Derivation.leibniz_pow, hX] at h
      simpa using h
    rw [this, coeff_X_pow_mul', ite_eq_right (by omega), map_zero]
  ext1 f
  exact sub_eq_zero.mp ((hE f).symm.trans (hz f))

/-- P. 26: the value `a + bω + eω²` on `ω` of a connection which comes from the bundle `P` of
projective lines. -/
@[montpellier "159, 26"]
noncomputable def riccati (t : A × A × A) (g : A⟦X⟧) : A⟦X⟧ :=
  C t.1 + C t.2.1 * g + C t.2.2 * g ^ 2

/-- If the images of `ω₀` by `C` and by `ĉ` correspond under the change of variable `ω₀ ↦ g`, then
`C` and `ĉ` correspond on all polynomials in `ω₀`. This is why the equality `u(ĉ) = C` is written
`C(g) = a + bg + eg²`. -/
theorem conn_aeval (d : Derivation ℤ A A) (c g : A⟦X⟧) (t : A × A × A)
    (h : conn d c g = riccati t g) (f : Polynomial A) :
    conn d c (Polynomial.aeval g f) = Polynomial.aeval g
      (f.sum (fun n a => Polynomial.monomial n (d a)) + Polynomial.derivative f *
        (Polynomial.C t.1 + Polynomial.C t.2.1 * Polynomial.X +
          Polynomial.C t.2.2 * Polynomial.X ^ 2)) := by
  have hr : Polynomial.aeval g (Polynomial.C t.1 + Polynomial.C t.2.1 * Polynomial.X +
      Polynomial.C t.2.2 * Polynomial.X ^ 2) = conn d c g := by
    simp [h, riccati]
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq, Polynomial.sum_add_index _ _ _ (by simp)
      (by intro n a b; simp), Polynomial.derivative_add]
    simp only [map_add, map_mul, hr]
    ring
  | monomial n a =>
    rw [Polynomial.sum_monomial_index _ _ (by simp), Polynomial.derivative_monomial, map_add,
      map_mul, hr]
    simp only [Polynomial.aeval_monomial, PowerSeries.algebraMap_apply, Algebra.algebraMap_self,
      RingHom.id_apply, Derivation.leibniz, Derivation.leibniz_pow, conn_C, smul_eq_mul,
      nsmul_eq_mul, map_mul, map_natCast]
    ring

/-- The coefficients of `C(g)` and of a polynomial of degree `2` in `g`: two series with the same
coefficients up to `n` give a difference `(n+1)(g_{n+1} - h_{n+1})ϖ₀` in degree `n`. This is the
computation of pp. 28, 30. -/
@[montpellier "159, 28"]
theorem coeff_conn_sub (d : Derivation ℤ A A) (c : A⟦X⟧) (t : A × A × A) {g h : A⟦X⟧} (n : ℕ)
    (hgh : ∀ j ≤ n, coeff j g = coeff j h) :
    coeff n (conn d c g - riccati t g) - coeff n (conn d c h - riccati t h) =
      (n + 1) * (coeff (n + 1) g - coeff (n + 1) h) * coeff 0 c := by
  have h1 : coeff n (riccati t g) = coeff n (riccati t h) := by
    have hs : coeff n (g ^ 2) = coeff n (h ^ 2) := by
      rw [pow_two, pow_two, coeff_mul, coeff_mul]
      refine Finset.sum_congr rfl fun p hp => ?_
      have := Finset.mem_antidiagonal.mp hp
      rw [hgh p.1 (by omega), hgh p.2 (by omega)]
    simp only [riccati, map_add, coeff_C_mul, hgh n le_rfl, hs]
  have h2 : coeff n (d⁄dX g * c) - coeff n (d⁄dX h * c) =
      (n + 1) * (coeff (n + 1) g - coeff (n + 1) h) * coeff 0 c := by
    rw [coeff_mul, coeff_mul, ← Finset.sum_sub_distrib,
      Finset.sum_eq_single (n, 0) _ (fun hn => absurd (by simp) hn)]
    · simp only [coeff_derivative]
      ring
    · intro p hp hne
      have hp' := Finset.mem_antidiagonal.mp hp
      have : p.1 ≠ n := fun h' => hne (Prod.ext h' (by omega))
      rw [coeff_derivative, coeff_derivative, hgh (p.1 + 1) (by omega), sub_self]
  rw [map_sub, map_sub, h1, conn_apply, conn_apply, map_add, map_add, coeffDeriv, coeffDeriv,
    coeff_mk, coeff_mk, hgh n le_rfl]
  linear_combination h2

/-- The automorphisms of `𝒪_X[[ω₀]]` which are the identity modulo `J³`, and have a given class
modulo `J⁴`: `ω₀ ↦ ω₀ + αω₀³ + ⋯`. -/
@[montpellier "159, 29"]
structure IsPseudo (α : A) (g : A⟦X⟧) : Prop where
  /-- `g` has no constant term. -/
  zero : coeff 0 g = 0
  /-- `g` has the linear term `ω₀`. -/
  one : coeff 1 g = 1
  /-- `g` has no term of degree `2`. -/
  two : coeff 2 g = 0
  /-- The term of degree `3` is `α`. -/
  three : coeff 3 g = α

/-- The connection on `P` is determined by `C` and by the class `α` modulo `J⁴`:
`a = ϖ₀`, `b = ϖ₁`, `e = ϖ₂ + 3αϖ₀`. This is the formula of p. 28. -/
@[montpellier "159, 28"]
theorem riccati_coeffs {d : Derivation ℤ A A} {c g : A⟦X⟧} {t : A × A × A} {α : A}
    (hg : IsPseudo α g) (h : conn d c g = riccati t g) :
    t = (coeff 0 c, coeff 1 c, coeff 2 c + 3 * α * coeff 0 c) := by
  have e : ∀ n, coeff n (conn d c g) = coeff n (riccati t g) := fun n => by rw [h]
  have e0 := e 0
  have e1 := e 1
  have e2 := e 2
  simp only [conn_apply, coeffDeriv, riccati, map_add, coeff_mk, coeff_mul, pow_two, coeff_C,
    Finset.Nat.antidiagonal_succ, Finset.Nat.antidiagonal_zero, Finset.sum_cons,
    Finset.map_singleton, Finset.sum_singleton, Finset.map_cons, coeff_derivative] at e0 e1 e2
  have f0 : coeff 0 c = t.1 := by simpa [hg.zero, hg.one, hg.two, hg.three] using e0
  have f1 : coeff 1 c = t.2.1 := by simpa [hg.zero, hg.one, hg.two, hg.three] using e1
  have f2 : coeff 2 c + α * (2 + 1) * coeff 0 c = t.2.2 := by
    simpa [hg.zero, hg.one, hg.two, hg.three] using e2
  refine Prod.ext f0.symm (Prod.ext f1.symm ?_)
  simp only
  linear_combination -f2

/-- P. 33, first case, and p. 29, Cor.: the uniqueness, when `ϖ₀` is not a zero divisor.
A connection `C` and a class `α` modulo `J⁴` give at most one automorphism `g` and one
connection `ĉ` coming from `P` which correspond. -/
@[montpellier "159, 33"]
theorem rigidity_unique [Algebra ℚ A] {d : Derivation ℤ A A} {c g h : A⟦X⟧} {s t : A × A × A}
    {α : A} (hc : coeff 0 c ∈ nonZeroDivisors A) (hg : IsPseudo α g) (hh : IsPseudo α h)
    (eg : conn d c g = riccati s g) (eh : conn d c h = riccati t h) : g = h ∧ s = t := by
  have hst : s = t := (riccati_coeffs hg eg).trans (riccati_coeffs hh eh).symm
  subst hst
  refine ⟨?_, rfl⟩
  have key : ∀ n, ∀ j ≤ n, coeff j g = coeff j h := by
    intro n
    induction n with
    | zero =>
      intro j hj
      rw [Nat.le_zero.mp hj, hg.zero, hh.zero]
    | succ n ih =>
      intro j hj
      rcases Nat.lt_or_eq_of_le hj with hj | rfl
      · exact ih j (Nat.lt_succ_iff.mp hj)
      · have e := coeff_conn_sub d c s n ih
        rw [eg, eh, sub_self, sub_self, map_zero, sub_zero] at e
        have e' := (mem_nonZeroDivisors_iff_right.mp hc) _ e.symm
        have hu : IsUnit ((n : A) + 1) := by
          have := (IsUnit.mk0 ((n : ℚ) + 1) (by positivity)).map (algebraMap ℚ A)
          simpa using this
        exact sub_eq_zero.mp ((hu.mul_right_eq_zero).mp e')
  ext n
  exact key n n le_rfl

/-- The successive approximations of the automorphism of `rigidity`. -/
noncomputable def approx (d : Derivation ℤ A A) (c : A⟦X⟧) (t : A × A × A) (α : A) (r : ℕ → A) :
    ℕ → A⟦X⟧
  | 0 => X + C α * X ^ 3
  | k + 1 => approx d c t α r k - C (r (k + 3) *
      coeff (k + 3) (conn d c (approx d c t α r k) - riccati t (approx d c t α r k))) * X ^ (k + 4)

/-- P. 25, theorem, p. 28 and p. 33, Propositions, p. 26 b): over a `ℚ`-algebra, let `C` be a
connection of the algebra `𝒪_X[[ω₀]]` whose term `ϖ₀` is invertible. For every class `α` modulo `J⁴`
of automorphisms which are the identity modulo `J³`, there are one automorphism `g` in this class
and one connection `ĉ` coming from the bundle of projective lines which correspond: `C(g) = ĉ(g)`.
For `α = 0` this is the bijection `Conn*(P) × G₀ ≃ Conn*(Ŝ)`. For `C` itself coming from `P`, it
is the bijection `G(c) ≃ G/G₀ = Γ(Ω^{⊗2})`. -/
@[montpellier "159, 25"]
theorem rigidity [Algebra ℚ A] (d : Derivation ℤ A A) {c : A⟦X⟧} (hc : IsUnit (coeff 0 c)) (α : A) :
    ∃! p : A⟦X⟧ × (A × A × A), IsPseudo α p.1 ∧ conn d c p.1 = riccati p.2 p.1 := by
  set t : A × A × A := (coeff 0 c, coeff 1 c, coeff 2 c + 3 * α * coeff 0 c) with ht
  have hu : ∀ n : ℕ, ∃ r : A, ((n : A) + 1) * r * coeff 0 c = 1 := by
    intro n
    have h1 : IsUnit ((n : A) + 1) := by
      have := (IsUnit.mk0 ((n : ℚ) + 1) (by positivity)).map (algebraMap ℚ A)
      simpa using this
    obtain ⟨r, hr⟩ := (h1.mul hc).exists_right_inv
    exact ⟨r, by linear_combination hr⟩
  choose r hr using hu
  set p := approx d c t α r with hp
  have hstep : ∀ k j, j ≤ k + 3 → coeff j (p (k + 1)) = coeff j (p k) := by
    intro k j hj
    rw [hp, approx, map_sub, coeff_C_mul, coeff_X_pow, ite_eq_right (by omega), mul_zero, sub_zero]
  have hstable : ∀ k m j, j ≤ k + 3 → coeff j (p (k + m)) = coeff j (p k) := by
    intro k m j hj
    induction m with
    | zero => rfl
    | succ m ih => rw [← add_assoc, hstep _ _ (by omega), ih]
  set g : A⟦X⟧ := mk fun j => coeff j (p j) with hgdef
  have hg : ∀ k j, j ≤ k + 3 → coeff j g = coeff j (p k) := by
    intro k j hj
    rw [hgdef, coeff_mk]
    rcases le_total j k with h | h
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
      exact (hstable j m j (by omega)).symm
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
      exact hstable k m _ hj
  have hps : IsPseudo α g := by
    have h0 : p 0 = X + C α * X ^ 3 := rfl
    constructor
    · rw [hg 0 0 (by omega), h0]; simp
    · rw [hg 0 1 (by omega), h0]; simp [coeff_X_pow]
    · rw [hg 0 2 (by omega), h0]; simp [coeff_X_pow, coeff_X]
    · rw [hg 0 3 (by omega), h0]; simp [coeff_X_pow, coeff_X]
  have hzero : ∀ k, coeff (k + 3) (conn d c (p (k + 1)) - riccati t (p (k + 1))) = 0 := by
    intro k
    have e := coeff_conn_sub d c t (k + 3) (hstep k)
    have e1 : coeff (k + 3 + 1) (p (k + 1)) - coeff (k + 3 + 1) (p k) =
        -(r (k + 3) * coeff (k + 3) (conn d c (p k) - riccati t (p k))) := by
      rw [hp, approx, map_sub, coeff_C_mul, coeff_X_pow, ite_eq_left rfl]
      ring
    rw [e1] at e
    linear_combination e - coeff (k + 3) (conn d c (p k) - riccati t (p k)) * hr (k + 3)
  have hgr : conn d c g = riccati t g := by
    ext n
    rcases Nat.lt_or_ge n 3 with h | h
    · have hcoef : ∀ m, m = n → coeff m (conn d c g) = coeff m (riccati t g) := by
        intro m hm
        have : m = 0 ∨ m = 1 ∨ m = 2 := by omega
        rcases this with rfl | rfl | rfl <;>
        · simp only [conn_apply, coeffDeriv, riccati, map_add, coeff_mk, coeff_mul, pow_two,
            coeff_C, Finset.Nat.antidiagonal_succ, Finset.Nat.antidiagonal_zero, Finset.sum_cons,
            Finset.map_singleton, Finset.sum_singleton, Finset.map_cons, coeff_derivative]
          simp [hps.zero, hps.one, hps.two, hps.three, ht, mul_comm α, two_add_one_eq_three]
      exact hcoef n rfl
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h
      have e := coeff_conn_sub d c t (k + 3) (g := g) (h := p (k + 1))
        fun j hj => hg (k + 1) j (by omega)
      rw [hzero, hg (k + 1) (k + 3 + 1) (by omega), sub_self, mul_zero, zero_mul, sub_zero,
        map_sub] at e
      exact sub_eq_zero.mp e
  refine ⟨(g, t), ⟨hps, hgr⟩, ?_⟩
  rintro ⟨h, s⟩ ⟨hh, eh⟩
  obtain ⟨h1, h2⟩ := rigidity_unique (hc.mem_nonZeroDivisors) hh hps eh hgr
  exact Prod.ext h1 h2

/-- P. 26: an automorphism which is the identity modulo `J³` and which fixes a connection with `ϖ₀`
not a zero divisor, coming from `P`, is the identity. -/
@[montpellier "159, 26"]
theorem stabilizer_trivial [Algebra ℚ A] {d : Derivation ℤ A A} {t : A × A × A} {g : A⟦X⟧} {α : A}
    (ht : t.1 ∈ nonZeroDivisors A) (hg : IsPseudo α g)
    (h : conn d (riccati t X) g = riccati t g) : g = X := by
  have h0 : coeff 0 (riccati t (X : A⟦X⟧)) = t.1 := by simp [riccati]
  have h2 : coeff 2 (riccati t (X : A⟦X⟧)) = t.2.2 := by
    simp [riccati, coeff_X_pow]
  have e := congrArg (fun s : A × A × A => s.2.2) (riccati_coeffs hg h)
  simp only [h0, h2] at e
  have h3 : IsUnit (3 : A) := by
    have := (IsUnit.mk0 (3 : ℚ) (by norm_num)).map (algebraMap ℚ A)
    simpa only [map_ofNat] using this
  have hα : α = 0 := by
    have : 3 * α * t.1 = 0 := by linear_combination -e
    exact h3.mul_right_eq_zero.mp ((mem_nonZeroDivisors_iff_right.mp ht) _ this)
  subst hα
  have hX : IsPseudo (0 : A) X := by constructor <;> simp [coeff_X]
  exact (rigidity_unique (by rwa [h0]) hg hX h (conn_X _ _)).1

end Connections

/-! ### Page 31: the lemma on groups -/

section Groups

variable {G Y : Type*} [Group G] [MulAction G Y]

/-- P. 31 (and p. 29): let `G₀` be a subgroup of `G`, `C₀` a part of a `G`-set `C`, such that
`G₀ × C₀ → C` is bijective. For `c ∈ C₀` let `G(c)` be the set of the `g` with `gc ∈ C₀`. Then
`G₀ × G(c) → G`, `(h, g) ↦ hg`, is bijective. -/
@[montpellier "159, 31"]
theorem group_lemma (G₀ : Subgroup G) (C₀ : Set Y)
    (hb : Function.Bijective fun p : G₀ × C₀ => (p.1 : G) • (p.2 : Y)) (c : Y) :
    Function.Bijective fun p : G₀ × {g : G | g • c ∈ C₀} => (p.1 : G) * (p.2 : G) := by
  constructor
  · rintro ⟨⟨h, hh⟩, ⟨g, hg⟩⟩ ⟨⟨h', hh'⟩, ⟨g', hg'⟩⟩ e
    change h * g = h' * g' at e
    have e2 := @hb.1 (⟨h, hh⟩, ⟨g • c, hg⟩) (⟨h', hh'⟩, ⟨g' • c, hg'⟩) (by
      change h • g • c = h' • g' • c
      rw [smul_smul, smul_smul, e])
    have e3 : h = h' := congrArg (fun p : G₀ × C₀ => (p.1 : G)) e2
    subst e3
    rw [mul_right_inj] at e
    subst e
    rfl
  · intro k
    obtain ⟨⟨⟨h, hh⟩, ⟨c', hc'⟩⟩, e⟩ := hb.2 (k • c)
    change h • c' = k • c at e
    refine ⟨(⟨h, hh⟩, ⟨h⁻¹ * k, ?_⟩), mul_inv_cancel_left h k⟩
    change (h⁻¹ * k) • c ∈ C₀
    rwa [mul_smul, ← e, inv_smul_smul]

/-- P. 31, margin, Cor.: `C₀ ≃ G₀\C`: every orbit of `G₀` has exactly one point in `C₀`. -/
@[montpellier "159, 31"]
theorem quotient_lemma (G₀ : Subgroup G) (C₀ : Set Y)
    (hb : Function.Bijective fun p : G₀ × C₀ => (p.1 : G) • (p.2 : Y)) (y : Y) :
    ∃! c, c ∈ C₀ ∧ ∃ h ∈ G₀, h • c = y := by
  obtain ⟨⟨⟨h, hh⟩, ⟨c, hc⟩⟩, e⟩ := hb.2 y
  refine ⟨c, ⟨hc, h, hh, e⟩, ?_⟩
  rintro c' ⟨hc', h', hh', e'⟩
  have := @hb.1 (⟨h', hh'⟩, ⟨c', hc'⟩) (⟨h, hh⟩, ⟨c, hc⟩) (e'.trans e.symm)
  exact congrArg (fun p : G₀ × C₀ => (p.2 : Y)) this

/-- P. 31, end: for an orbit `U` of `G` and `c ∈ U ∩ C₀`, the map `g ↦ gc` from `G(c)`, which is
`G₀\G`, to `U ∩ C₀` is surjective, and it is bijective if `gc = c` implies `g = 1`. The page asks
whether this is always so; see `p31_question`. -/
@[montpellier "159, 31"]
theorem orbit_lemma (C₀ : Set Y) (c : Y) :
    (∀ y ∈ MulAction.orbit G c ∩ C₀, ∃ g : G, g • c ∈ C₀ ∧ g • c = y) ∧
      ((∀ g : G, g • c = c → g = 1) → ∀ g g' : G, g • c = g' • c → g = g') := by
  refine ⟨?_, fun h g g' e => ?_⟩
  · rintro _ ⟨⟨g, rfl⟩, hg⟩
    exact ⟨g, hg, rfl⟩
  · exact (inv_mul_eq_one.mp (h (g'⁻¹ * g) (by rw [mul_smul, e, inv_smul_smul]))).symm

/-- P. 31: the answer to the question of the page is no for the lemma alone: with `G₀ = 1` and
`C₀ = C` the hypothesis always holds, and the group of order `2` operates trivially on a point. -/
theorem p31_question :
    ∃ (_ : MulAction (Multiplicative (ZMod 2)) Unit) (g : Multiplicative (ZMod 2)),
    Function.Bijective (fun p : (⊥ : Subgroup (Multiplicative (ZMod 2))) × (Set.univ : Set Unit) =>
      (p.1 : Multiplicative (ZMod 2)) • (p.2 : Unit)) ∧ g • () = () ∧ g ≠ 1 := by
  refine ⟨{ smul := fun _ x => x, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl },
    Multiplicative.ofAdd 1, ⟨?_, ?_⟩, rfl, by decide⟩
  · rintro ⟨⟨a, ha⟩, ⟨⟨⟩, _⟩⟩ ⟨⟨b, hb⟩, ⟨⟨⟩, _⟩⟩ _
    rw [Subgroup.mem_bot] at ha hb
    subst ha hb
    rfl
  · intro x
    exact ⟨(1, ⟨(), trivial⟩), rfl⟩

end Groups

end Grothendieck.Folder159
