/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.GroupTheory.Folder144Formulary
public import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Tactic.LinearCombination
import Grothendieck.Attr

/-!
# Folder 144, pages 172–174 and 176: the group `GL(2) · Ẑ` and the lifts `ρ̃`, `σ̃`

P. 174 puts `G = GL(2, Ẑ) · Ẑ`, semidirect product where `u` acts on `Ẑ` by `det u`. The
computations of pp. 172–174 and 176 only use that `Ẑ` is a commutative ring: we take any commutative
ring `R`, and `GExt R = GL(2, R) · R`. An element `u` of `GL(2, R)` gives `u_G = lift u`, written
`u₀` on the page, and `λ ∈ R` gives `z λ`.

* `lift_mul_z`, `commute_z`, `conj_eq_of_right_eq` (p. 174, (2), (4), (5)): `u` acts on the `z λ`
  by `det u`; the `z λ` commute with the elements over `SL(2, R)`; so an element of `GL(2, R)` acts
  on the group over `SL(2, R)` through any of its lifts.
* `lift_relations` (p. 174, (3)): the relations of `ρ̃ = ρ₀ z(-2)`, `σ̃ = σ₀ z(3)`.
* `commutator_lifts` (pp. 172 and 174, (7)): `[β̃, σ̃] = [β₀, σ₀]` over `SL(2, R)`.
* `conj_lift_sigma`, `conj_eq_beta` (p. 172): `u(σ̃) σ̃⁻¹ = u(σ₀) σ₀⁻¹ z(3(μ - 1))`, with
  `μ = det u`, and the comparison with `β = u b⁻¹`, where `b` commutes with `σ`.
* `u_eps`, `u_eps_eq_iff` (pp. 173 and 176): the value `ũ(ε̃₀) = z(ν' - ν'' - 2 ν) ε̃₀ ^ μ`, and the
  condition `ν' - ν'' = 2 ν`. Here `ν` is an integer, so that the powers are those of a discrete
  group; on the page `ν ∈ Ẑ`.

The last lines of p. 172 on `σ̃²` and `β̃`, where the letters `ν₂` and `ν'` are not defined on the
page, and the last display, which is unfinished, are not treated.

## References

* A. Grothendieck, folder 144, pp. 172–174, 176, transcription `transcripts/144/batch-09.fr.tex`
  (the facsimile was read for p. 172).
-/

@[expose] public noncomputable section

namespace Grothendieck.Folder144

open Matrix (GeneralLinearGroup)

variable (R : Type*) [CommRing R]

/-- P. 174, (2): the action of `GL(2, R)` on `R` by the determinant. -/
@[montpellier "144, 174"]
def detAct : GL (Fin 2) R →* MulAut (Multiplicative R) :=
  (MulAutMultiplicative R).symm.toMonoidHom.comp
    ((DistribMulAction.toAddAut Rˣ R).comp GeneralLinearGroup.det)

/-- P. 174, (1): the group `G = GL(2, R) · R`; on the page `R` is `Ẑ`. -/
@[montpellier "144, 174"]
abbrev GExt : Type _ := Multiplicative R ⋊[detAct R] GL (Fin 2) R

variable {R}

/-- The image in `G` of an element of `GL(2, R)`. -/
def lift (u : GL (Fin 2) R) : GExt R := SemidirectProduct.inr u

/-- The image in `G` of an element of `R`. -/
def z (c : R) : GExt R := SemidirectProduct.inl (Multiplicative.ofAdd c)

/-- The component of an element of `G` in `R`. -/
def height (x : GExt R) : R := x.left.toAdd

/-- The determinant of the component in `GL(2, R)`. -/
def dt (x : GExt R) : R := (GeneralLinearGroup.det x.right : Rˣ)

theorem gext {x y : GExt R} (h : x.right = y.right) (h' : height x = height y) : x = y :=
  SemidirectProduct.ext h' h

@[simp] theorem height_mul (x y : GExt R) : height (x * y) = height x + dt x * height y := rfl

@[simp] theorem height_lift (u : GL (Fin 2) R) : height (lift u) = 0 := rfl

@[simp] theorem height_z (c : R) : height (z c) = c := rfl

@[simp] theorem height_one : height (1 : GExt R) = 0 := rfl

@[simp] theorem right_lift (u : GL (Fin 2) R) : (lift u).right = u := rfl

@[simp] theorem right_z (c : R) : (z c).right = 1 := rfl

@[simp] theorem dt_mul (x y : GExt R) : dt (x * y) = dt x * dt y := by simp [dt]

@[simp] theorem dt_z (c : R) : dt (z c) = 1 := by simp [dt]

@[simp] theorem dt_one : dt (1 : GExt R) = 1 := by simp [dt]

theorem dt_lift (u : GL (Fin 2) R) : dt (lift u) = (GeneralLinearGroup.det u : Rˣ) := rfl

theorem dt_mul_inv (x : GExt R) : dt x * dt x⁻¹ = 1 := by rw [← dt_mul, mul_inv_cancel, dt_one]

theorem dt_mul_height_inv (x : GExt R) : dt x * height x⁻¹ = -height x := by
  have h := height_mul x x⁻¹
  rw [mul_inv_cancel, height_one] at h
  linear_combination -h

theorem height_inv (x : GExt R) : height x⁻¹ = -(dt x⁻¹ * height x) := by
  have h := height_mul x⁻¹ x
  rw [inv_mul_cancel, height_one] at h
  linear_combination -h

theorem z_add (c d : R) : z (c + d) = z c * z d := gext (by simp) (by simp)

theorem z_injective : Function.Injective (z (R := R)) := fun _ _ h => congrArg height h

theorem z_zero : z (0 : R) = 1 := gext (by simp) (by simp)

theorem z_neg (c : R) : z (-c) = (z c)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← z_add, neg_add_cancel, z_zero]

/-- P. 174, (2): `u_G z(λ) u_G⁻¹ = z(det(u) λ)`, for any lift of `u`. -/
@[montpellier "144, 174"]
theorem lift_mul_z (x : GExt R) (c : R) : x * z c * x⁻¹ = z (dt x * c) := by
  rw [mul_inv_eq_iff_eq_mul]
  exact gext (by simp) (by simp [add_comm])

/-- P. 174: the elements `z λ` commute with those over `SL(2, R)`. -/
@[montpellier "144, 174"]
theorem commute_z {x : GExt R} (h : dt x = 1) (c : R) : x * z c = z c * x := by
  have := lift_mul_z x c
  rwa [h, one_mul, mul_inv_eq_iff_eq_mul] at this

/-- Every element of `G` is `u_G z(λ)`. -/
theorem exists_eq_lift_mul_z (x : GExt R) : ∃ c, x = lift x.right * z c := by
  refine ⟨dt x⁻¹ * height x, gext (by simp) ?_⟩
  rw [height_mul, height_lift, height_z, zero_add, ← mul_assoc]
  exact (by rw [show dt (lift x.right) = dt x from rfl, dt_mul_inv, one_mul])

/-- P. 174, (5): the action of `α ∈ GL(2, R)` on the group over `SL(2, R)`, by the inner
automorphism of a lift `α̃`, does not depend on the lift. -/
@[montpellier "144, 174"]
theorem conj_eq_of_right_eq {a a' x : GExt R} (h : a.right = a'.right) (hx : dt x = 1) :
    a * x * a⁻¹ = a' * x * a'⁻¹ := by
  obtain ⟨c, hc⟩ := exists_eq_lift_mul_z a
  obtain ⟨c', hc'⟩ := exists_eq_lift_mul_z a'
  have key : ∀ (u : GL (Fin 2) R) (d : R),
      lift u * z d * x * (lift u * z d)⁻¹ = lift u * x * (lift u)⁻¹ := by
    intro u d
    rw [mul_assoc (lift u), ← commute_z hx d]
    group
  rw [hc, hc', key, key, h]

theorem dt_inv {x : GExt R} (h : dt x = 1) : dt x⁻¹ = 1 := by
  have := dt_mul_inv x
  rwa [h, one_mul] at this

theorem height_inv_of {x : GExt R} (h : dt x = 1) : height x⁻¹ = -height x := by
  rw [height_inv, dt_inv h, one_mul]

theorem zpow_of {x : GExt R} (h : dt x = 1) (n : ℤ) : dt (x ^ n) = 1 ∧
    height (x ^ n) = n * height x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [zpow_add_one, dt_mul, height_mul, ih.1, ih.2, h]
    push_cast
    exact ⟨by ring, by ring⟩
  | pred n ih =>
    rw [zpow_sub_one, dt_mul, height_mul, ih.1, ih.2, dt_inv h, height_inv_of h]
    push_cast
    exact ⟨by ring, by ring⟩

/-- Pp. 172 and 174, (7): for `β̃` and `σ̃` over `SL(2, R)`, `[β̃, σ̃] = [β₀, σ₀]`, whatever the
lifts. -/
@[montpellier "144, 172"]
theorem commutator_lifts {b s : GExt R} (hb : dt b = 1) (hs : dt s = 1) :
    b * s * b⁻¹ * s⁻¹ = lift b.right * lift s.right * (lift b.right)⁻¹ * (lift s.right)⁻¹ := by
  have h1 : dt (lift b.right) = 1 := hb
  have h2 : dt (lift s.right) = 1 := hs
  refine gext (by simp) ?_
  simp only [height_mul, dt_mul, hb, hs, h1, h2, dt_inv, height_inv_of, height_lift]
  ring

/-- P. 172: for `s` of determinant `1`, `s̃ = s₀ z(c)` and `u` of determinant `μ`,
`u(s̃) s̃⁻¹ = u(s₀) s₀⁻¹ z(c (μ - 1))`. On the page `s = σ`, `c = 3` and `μ = 1 + 2 ν`, whence the
factor `z(6 ν)`. -/
@[montpellier "144, 172"]
theorem conj_lift_sigma (u s : GL (Fin 2) R) (hs : dt (lift s) = 1) (c : R) :
    lift u * (lift s * z c) * (lift u)⁻¹ * (lift s * z c)⁻¹ =
      lift u * lift s * (lift u)⁻¹ * (lift s)⁻¹ * z (c * (dt (lift u) - 1)) := by
  have h1 : dt (lift s * z c) = 1 := by rw [dt_mul, hs, dt_z, one_mul]
  have h2 := dt_mul_inv (lift u)
  refine gext (by simp) ?_
  simp only [height_mul, dt_mul, hs, dt_inv, height_inv_of, height_lift, height_z, h1,
    height_inv (lift u)]
  linear_combination -(dt (lift u) * c) * h2

/-- P. 172, first lines: with `c = 3` and `μ = 1 + 2 ν`, the factor is `z(6 ν)`. -/
@[montpellier "144, 172"]
theorem conj_lift_sigma_six (u s : GL (Fin 2) R) (hs : dt (lift s) = 1) {ν : R}
    (hu : dt (lift u) = 1 + 2 * ν) :
    lift u * (lift s * z 3) * (lift u)⁻¹ * (lift s * z 3)⁻¹ =
      lift u * lift s * (lift u)⁻¹ * (lift s)⁻¹ * z (6 * ν) := by
  rw [conj_lift_sigma u s hs, hu]
  congr 2
  ring

/-- P. 172: `β = u b⁻¹`, with `b` commuting with `σ`, `σ` and `β` of determinant `1`. Then
`β(σ₀) = u(σ₀)`, `β(σ̃) = β(σ₀) z(c)`, and `u(σ̃) = β(σ̃) z(c (μ - 1))` where `σ̃ = σ₀ z(c)`. -/
@[montpellier "144, 172"]
theorem conj_eq_beta (u b s : GL (Fin 2) R) (hs : dt (lift s) = 1) (hb : b * s = s * b)
    (hβ : dt (lift (u * b⁻¹)) = 1) (c : R) :
    lift (u * b⁻¹) * lift s * (lift (u * b⁻¹))⁻¹ = lift u * lift s * (lift u)⁻¹ ∧
      lift (u * b⁻¹) * (lift s * z c) * (lift (u * b⁻¹))⁻¹ =
        lift (u * b⁻¹) * lift s * (lift (u * b⁻¹))⁻¹ * z c ∧
      lift u * (lift s * z c) * (lift u)⁻¹ =
        lift (u * b⁻¹) * (lift s * z c) * (lift (u * b⁻¹))⁻¹ * z (c * (dt (lift u) - 1)) := by
  have h2 := dt_mul_inv (lift u)
  have h3 : b⁻¹ * s * b = s := by rw [mul_assoc, ← hb, inv_mul_cancel_left]
  have h4 : u * b⁻¹ * s * (u * b⁻¹)⁻¹ = u * s * u⁻¹ := by
    calc u * b⁻¹ * s * (u * b⁻¹)⁻¹ = u * (b⁻¹ * s * b) * u⁻¹ := by group
      _ = u * s * u⁻¹ := by rw [h3]
  refine ⟨gext ?_ ?_, gext (by simp) ?_, gext ?_ ?_⟩
  · simpa only [SemidirectProduct.mul_right, SemidirectProduct.inv_right, right_lift] using h4
  · simp only [height_mul, dt_mul, hs, hβ, height_inv_of, height_lift, height_inv (lift u)]
    ring
  · simp only [height_mul, dt_mul, hs, hβ, dt_inv, height_inv_of, height_lift, height_z, dt_z]
    ring
  · simpa only [SemidirectProduct.mul_right, SemidirectProduct.inv_right, right_lift, right_z,
      mul_one] using h4.symm
  · simp only [height_mul, dt_mul, hs, hβ, dt_inv, height_inv_of, height_lift, height_z, dt_z,
      height_inv (lift u)]
    ring

/-- P. 174, (3): the lifts `ρ̃ = ρ₀ z(-2)` and `σ̃ = σ₀ z(3)` satisfy `ρ̃⁻³ = σ̃² = ω₀ z(6)`; the
square of this element is `z(12)`, and `r₀` transforms `ρ̃` and `σ̃` into their inverses. So the
page's formulas define a homomorphism on the group given by these relations. The integral matrices
are those of p. 29, with `σ = σ_∞` and `r₀ = τ'_∞`. -/
@[montpellier "144, 174"]
theorem lift_relations :
    let ι : GL (Fin 2) ℤ →* GL (Fin 2) R := GeneralLinearGroup.map (Int.castRingHom R)
    let ρ' : GExt R := lift (ι rho) * z (-2)
    let σ' : GExt R := lift (ι (sig 2)) * z 3
    let r' : GExt R := lift (ι (tau' 2))
    ρ'⁻¹ ^ 3 = lift (ι omega) * z 6 ∧ σ' ^ 2 = lift (ι omega) * z 6 ∧
      (lift (ι omega) * z 6) ^ 2 = z 12 ∧ r' * ρ' * r'⁻¹ = ρ'⁻¹ ∧ r' * σ' * r'⁻¹ = σ'⁻¹ ∧
      σ' * ρ' = lift (ι (sig 2 * rho)) * z 1 := by
  intro ι ρ' σ' r'
  have hd : ∀ g : GL (Fin 2) ℤ, dt (lift (ι g)) = ((GeneralLinearGroup.det g : ℤˣ) : ℤ) := by
    intro g
    change ((GeneralLinearGroup.det (ι g) : Rˣ) : R) = _
    rw [GeneralLinearGroup.map_det]
    rfl
  have d1 : dt (lift (ι rho)) = 1 := by
    rw [hd, show GeneralLinearGroup.det rho = 1 by decide +kernel]
    simp
  have d2 : dt (lift (ι (sig 2))) = 1 := by
    rw [hd, show GeneralLinearGroup.det (sig 2) = 1 by decide +kernel]
    simp
  have d3 : dt (lift (ι omega)) = 1 := by
    rw [hd, show GeneralLinearGroup.det omega = 1 by decide +kernel]
    simp
  have d4 : dt r' = -1 := by
    rw [hd, show GeneralLinearGroup.det (tau' 2) = -1 by decide +kernel]
    simp
  have e1 : dt ρ' = 1 := by rw [dt_mul, d1, dt_z, one_mul]
  have e2 : dt σ' = 1 := by rw [dt_mul, d2, dt_z, one_mul]
  have e4 : height r'⁻¹ = 0 := by rw [height_inv, height_lift, mul_zero, neg_zero]
  have f1 : height ρ' = -2 := by simp [ρ', d1]
  have f2 : height σ' = 3 := by simp [σ', d2]
  have g1 : ρ'.right = ι rho := by simp [ρ']
  have g2 : σ'.right = ι (sig 2) := by simp [σ']
  have g3 : r'.right = ι (tau' 2) := rfl
  refine ⟨gext ?_ ?_, gext ?_ ?_, gext ?_ ?_, gext ?_ ?_, gext ?_ ?_, gext ?_ ?_⟩
  · simp only [pow_succ, pow_zero, one_mul, SemidirectProduct.mul_right,
      SemidirectProduct.inv_right, g1, right_lift, right_z, mul_one, ← map_inv, ← map_mul]
    exact congrArg ι (by decide +kernel)
  · simp only [pow_succ, pow_zero, one_mul, height_mul, dt_mul, dt_inv, e1, height_inv_of, f1, d3,
      height_lift, height_z]
    ring
  · simp only [pow_succ, pow_zero, one_mul, SemidirectProduct.mul_right, g2, right_lift, right_z,
      mul_one, ← map_mul]
    exact congrArg ι (by decide +kernel)
  · simp only [pow_succ, pow_zero, one_mul, height_mul, e2, f2, d3, height_lift, height_z]
    ring
  · simp only [pow_succ, pow_zero, one_mul, SemidirectProduct.mul_right, right_lift, right_z,
      mul_one, ← map_mul]
    rw [show omega * omega = 1 by decide +kernel, map_one]
  · simp only [pow_succ, pow_zero, one_mul, height_mul, dt_mul, d3, height_lift, height_z, dt_z]
    ring
  · simp only [SemidirectProduct.mul_right, SemidirectProduct.inv_right, g1, g3, ← map_inv,
      ← map_mul]
    exact congrArg ι (by decide +kernel)
  · simp only [height_mul, dt_mul, d4, e1, f1, e4, height_inv_of]
    simp [r']
  · simp only [SemidirectProduct.mul_right, SemidirectProduct.inv_right, g2, g3, ← map_inv,
      ← map_mul]
    exact congrArg ι (by decide +kernel)
  · simp only [height_mul, dt_mul, d4, e2, f2, e4, height_inv_of]
    simp [r']
  · simp only [SemidirectProduct.mul_right, g1, g2, right_lift, right_z, mul_one, ← map_mul]
  · rw [height_mul σ', e2, f1, f2, height_mul, height_lift, height_z, map_mul]
    change _ = 0 + dt (lift (ι (sig 2)) * lift (ι rho)) * 1
    rw [dt_mul, d1, d2]
    ring

section Eps

variable {e x s r : GL (Fin 2) R}

/-- P. 173: `ũ(σ̃) = z(ν') η̃ σ̃` and `ũ(ρ̃) = z(-ν'') ξ̃ ρ̃`, with `η̃ = η₀`, `ξ̃ = ξ₀`,
`σ̃ = σ₀ z(3)`, `ρ̃ = ρ₀ z(-2)`, `ε̃₀ = σ̃ ρ̃`. If `η₀ σ(ξ₀) = ε₀ ^ (2 ν)`, then
`ũ(ε̃₀) = z(ν' - ν'' - 2 ν) ε̃₀ ^ μ` with `μ = 2 ν + 1`. Here `ν` is an integer. -/
@[montpellier "144, 173"]
theorem u_eps (he : dt (lift e) = 1) (hx : dt (lift x) = 1) (hs : dt (lift s) = 1)
    (hr : dt (lift r) = 1) {ν : ℤ} (h : e * (s * x * s⁻¹) = (s * r) ^ (2 * ν)) (a b : R) :
    z a * lift e * (lift s * z 3) * (z (-b) * lift x * (lift r * z (-2))) =
      z (a - b - 2 * ν) * (lift s * z 3 * (lift r * z (-2))) ^ (2 * ν + 1) := by
  have h1 : dt (lift s * z 3 * (lift r * z (-2))) = 1 := by simp [hs, hr]
  refine gext ?_ ?_
  · have h2 : e * s * (x * r) = (s * r) ^ (2 * ν + 1) := by
      rw [zpow_add_one, ← h]
      group
    have h3 : ((lift s * z 3 * (lift r * z (-2))) ^ (2 * ν + 1)).right = (s * r) ^ (2 * ν + 1) := by
      change SemidirectProduct.rightHom _ = _
      rw [map_zpow]
      simp [z, lift]
    rw [SemidirectProduct.mul_right, SemidirectProduct.mul_right (z (a - b - 2 * ν)), h3, ← h2]
    simp
  · rw [height_mul (z (a - b - 2 * ν)), (zpow_of h1 _).2]
    simp only [height_mul, dt_mul, he, hx, hs, hr, dt_z, height_lift, height_z]
    push_cast
    ring

/-- P. 176, boxed: under the same hypotheses, `ũ(ε̃₀) = ε̃₀ ^ μ` if and only if `ν' - ν'' = 2 ν`. -/
@[montpellier "144, 176"]
theorem u_eps_eq_iff (he : dt (lift e) = 1) (hx : dt (lift x) = 1) (hs : dt (lift s) = 1)
    (hr : dt (lift r) = 1) {ν : ℤ} (h : e * (s * x * s⁻¹) = (s * r) ^ (2 * ν)) (a b : R) :
    z a * lift e * (lift s * z 3) * (z (-b) * lift x * (lift r * z (-2))) =
      (lift s * z 3 * (lift r * z (-2))) ^ (2 * ν + 1) ↔ a - b = 2 * ν := by
  rw [u_eps he hx hs hr h, mul_eq_right, ← z_zero, z_injective.eq_iff, sub_eq_zero]

end Eps

end Grothendieck.Folder144
