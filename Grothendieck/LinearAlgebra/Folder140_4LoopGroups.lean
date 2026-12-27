/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import Grothendieck.LinearAlgebra.Folder140_4LoopModule
public import Grothendieck.NumberTheory.Folder140_4MuTwelve
import Grothendieck.Attr

/-!
# Folder 140-4, pages 50 and 58–62: the groups `𝕆₁₂^*`, `Z̃_{ρ,σ}` and `N_{ρ,σ}`

The pages have group schemes over `ℤ`; here are groups attached to a commutative ring `R`, which are
the points with values in `R` when the spectrum of `R` is connected, so that a section of
`{0, 1}_{S₀}` is a constant. The notation is that of `Folder140_4LoopModule`: `M = Rλ₀ + Rλ₁`, with
its automorphisms `ρ_M`, `σ_M`.

* `O12`: the group `𝕆₁₂^*` in the form (63) of page 50, by the quantities `ν'`, `ν''`, `ν₂`, `ν₃`
  with `2ν' − ν₂ = 3ν'' − ν₃` (`= ν`) and `μ = 1 + 2ν` invertible; `O12.existsUnique_nu0`: the
  coordinate `ν₀` of page 56;
* `Zt`: (94), the set `Z̃_{ρ,σ}` of the `(μ, α₀, β₀)` with
  `(1 − ρ_M)α₀ − (1 − σ_M)β₀ = 3ν''λ₁`, with a group law; `Zt.eq_96`: (96);
* `Zt.proj_surjective`, `Zt.kerEquiv`: (97), (98);
* `Zt.N`: (104), the subgroup `N_{ρ,σ}`, given by the same equation in `M₀`; `Zt.N_eq_top`: it is
  the whole group if 3 is not a zero divisor, `Zt.N_ne_top`: not if `3 = 0`;
* `Zt.projN_surjective`, `Zt.kerNEquiv`: page 61, `N_{ρ,σ} → 𝕆₁₂^*` is an epimorphism, of kernel
  `≃ R²` for every `R`.

## The group law

Page 58 admits that there is a natural group structure on `Z̃_{ρ,σ}` for which the projection to
`𝕆₁₂^*` is a homomorphism, and does not write it. The law used here is ours: it is obtained from the
composition of the automorphisms `u` of page 38, given by `u(ρ) = αρα⁻¹`, `u(σ) = βσβ⁻¹`, with
`α = α₀τ^ν₃`, `β = β₀τ^ν₂`, and acting on `M` by the multiplication by `μ`, (38), p. 42:
`(x, α₀, β₀)(x', α₀', β₀') = (xx', α₀ + μα₀' − 2ν₃'ν''(λ₁ − λ₀), β₀ + μβ₀')`.
`Zt.xi_mul` and `Zt.eta_mul` are the verification on `ξ = u(ρ)ρ⁻¹` and `η₀`, (28). The sign of
`ν₃λ₁` in `ξ` is that of (28) and (31), which gives (94); (33) and (35), page 41, have the other
one. With `α̃₀ = α₀ − ν''(λ₁ − λ₀)`, as in (96), the law on the second component becomes
`α̃₀ + μα̃₀'`; hence `Zt.sect`, a section of the projection which is a homomorphism, with
values in `N_{ρ,σ}` (ours). The automorphisms `u` themselves are not constructed.

The pages were located through the transcription of KokunoYumeto/grothendieck-longue-marche
(edition 18, AI-produced, checked by no person) and read on the Montpellier facsimile; page
numbers are ours (the archivists').
-/

@[expose] public section

namespace Grothendieck.Folder140_4LoopGroups

open Folder140_4LoopModule

/-- The exponent `ν` in `{0, 1}` of a sign `ε = (−1)^ν`. -/
def nuOf (e : ℤˣ) : ℕ := if e = 1 then 0 else 1

lemma nuOf_lt (e : ℤˣ) : nuOf e < 2 := by
  rw [nuOf]
  split <;> norm_num

section Cast

variable {R : Type*} [CommRing R]

lemma cast_eps (e : ℤˣ) : ((e : ℤ) : R) = 1 - 2 * nuOf e := by
  rcases Int.units_eq_one_or e with rfl | rfl
  · simp [nuOf]
  · rw [nuOf, ite_eq_right (by decide)]
    push_cast
    ring

lemma nuOf_sq (e : ℤˣ) : (nuOf e : R) * nuOf e = nuOf e := by
  rcases Int.units_eq_one_or e with rfl | rfl <;> simp [nuOf]

lemma nuOf_mul (e e' : ℤˣ) :
    (nuOf (e * e') : R) = nuOf e + nuOf e' - 2 * (nuOf e * nuOf e') := by
  rcases Int.units_eq_one_or e with rfl | rfl <;> rcases Int.units_eq_one_or e' with rfl | rfl <;>
    simp [nuOf]
  norm_num

end Cast

/-- (63): the group `𝕆₁₂^*`, by the quantities `ε₂ = (−1)^ν₂`, `ε₃ = (−1)^ν₃`, `ν'`, `ν''`. -/
@[montpellier "140-4, 50"]
structure O12 (R : Type*) [CommRing R] where
  /-- `ε₂ = (−1)^ν₂`. -/
  e₂ : ℤˣ
  /-- `ε₃ = (−1)^ν₃`. -/
  e₃ : ℤˣ
  /-- `ν'`. -/
  n' : R
  /-- `ν''`. -/
  n'' : R
  rel : 2 * n' - nuOf e₂ = 3 * n'' - nuOf e₃
  unit : IsUnit (1 + 2 * (3 * n'' - nuOf e₃))

namespace O12

variable {R : Type*} [CommRing R]

lemma ext' {x y : O12 R} (h₂ : x.e₂ = y.e₂) (h₃ : x.e₃ = y.e₃) (h' : x.n' = y.n')
    (h'' : x.n'' = y.n'') : x = y := by
  cases x
  cases y
  simp_all

/-- `μ = 1 + 2ν = 1 − 2ν₃ + 6ν''`. -/
@[montpellier "140-4, 50"]
noncomputable def mu (x : O12 R) : Rˣ := x.unit.unit

lemma mu_eq (x : O12 R) : (x.mu : R) = 1 + 2 * (3 * x.n'' - nuOf x.e₃) := rfl

/-- (63): `μ = 4ν' − 2ν₂ + 1`. -/
@[montpellier "140-4, 50"]
theorem mu_eq' (x : O12 R) : (x.mu : R) = 4 * x.n' - 2 * nuOf x.e₂ + 1 := by
  rw [mu_eq]
  linear_combination -2 * x.rel

/-- The product: `ε₂`, `ε₃` and `μ` are multiplicative. -/
noncomputable instance : Mul (O12 R) where
  mul x y :=
    { e₂ := x.e₂ * y.e₂
      e₃ := x.e₃ * y.e₃
      n' := x.n' * ((y.e₂ : ℤ) : R) + x.mu * y.n'
      n'' := x.n'' * ((y.e₃ : ℤ) : R) + x.mu * y.n''
      rel := by
        rw [nuOf_mul, nuOf_mul, cast_eps, cast_eps, mu_eq]
        linear_combination (1 - 2 * (nuOf y.e₂ : R)) * x.rel +
          (1 + 2 * (3 * x.n'' - nuOf x.e₃)) * y.rel
      unit := by
        have : 1 + 2 * (3 * (x.n'' * ((y.e₃ : ℤ) : R) + x.mu * y.n'') - nuOf (x.e₃ * y.e₃)) =
            (x.mu * y.mu : Rˣ) := by
          rw [nuOf_mul, cast_eps, Units.val_mul, mu_eq, mu_eq]
          ring
        rw [this]
        exact Units.isUnit _ }

noncomputable instance : One (O12 R) where
  one := ⟨1, 1, 0, 0, by simp [nuOf], by simp [nuOf]⟩

noncomputable instance : Inv (O12 R) where
  inv x :=
    { e₂ := x.e₂
      e₃ := x.e₃
      n' := -(↑x.mu⁻¹ * (((x.e₂ : ℤ) : R) * x.n'))
      n'' := -(↑x.mu⁻¹ * (((x.e₃ : ℤ) : R) * x.n''))
      rel := by
        have hm := x.mu.inv_mul
        rw [mu_eq] at hm
        rw [cast_eps, cast_eps]
        linear_combination (-(↑x.mu⁻¹ : R) + 2 * nuOf x.e₂ * ↑x.mu⁻¹) * x.rel +
          ((nuOf x.e₂ : R) - nuOf x.e₃) * hm + 2 * (↑x.mu⁻¹ : R) * nuOf_sq (R := R) x.e₂ -
          2 * (↑x.mu⁻¹ : R) * nuOf_sq (R := R) x.e₃
      unit := by
        have hm := x.mu.inv_mul
        rw [mu_eq] at hm
        have : 1 + 2 * (3 * -(↑x.mu⁻¹ * (((x.e₃ : ℤ) : R) * x.n'')) - nuOf x.e₃) =
            (x.mu⁻¹ : Rˣ) := by
          rw [cast_eps]
          linear_combination (-1 + 2 * (nuOf x.e₃ : R)) * hm +
            4 * (↑x.mu⁻¹ : R) * nuOf_sq (R := R) x.e₃
        rw [this]
        exact Units.isUnit _ }

lemma mul_n' (x y : O12 R) : (x * y).n' = x.n' * ((y.e₂ : ℤ) : R) + x.mu * y.n' := rfl

lemma mul_n'' (x y : O12 R) : (x * y).n'' = x.n'' * ((y.e₃ : ℤ) : R) + x.mu * y.n'' := rfl

lemma mu_mul (x y : O12 R) : (x * y).mu = x.mu * y.mu := by
  refine Units.ext ?_
  rw [mu_eq, mul_n'', show (x * y).e₃ = x.e₃ * y.e₃ from rfl, nuOf_mul, cast_eps, Units.val_mul,
    mu_eq, mu_eq]
  ring

lemma mu_one : (1 : O12 R).mu = 1 := Units.ext (by
  change 1 + 2 * (3 * (0 : R) - nuOf 1) = 1
  simp [nuOf])

/-- `𝕆₁₂^*` is a group. -/
@[montpellier "140-4, 50"]
noncomputable instance : Group (O12 R) := Group.ofLeftAxioms
  (fun x y z => by
    refine O12.ext' (mul_assoc _ _ _) (mul_assoc _ _ _) ?_ ?_
    · rw [mul_n', mul_n', mul_n', mul_n', mu_mul, show (y * z).e₂ = y.e₂ * z.e₂ from rfl]
      push_cast
      ring
    · rw [mul_n'', mul_n'', mul_n'', mul_n'', mu_mul, show (y * z).e₃ = y.e₃ * z.e₃ from rfl]
      push_cast
      ring)
  (fun x => by
    refine O12.ext' (one_mul _) (one_mul _) ?_ ?_
    · rw [mul_n', mu_one, Units.val_one, one_mul, show (1 : O12 R).n' = 0 from rfl, zero_mul,
        zero_add]
    · rw [mul_n'', mu_one, Units.val_one, one_mul, show (1 : O12 R).n'' = 0 from rfl, zero_mul,
        zero_add])
  (fun x => by
    have hs (e : ℤˣ) : ((e : ℤ) : R) * ((e : ℤ) : R) = 1 := by
      rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
    have hm : (x⁻¹ : O12 R).mu = x.mu⁻¹ := by
      have hm := x.mu.inv_mul
      rw [mu_eq] at hm
      refine Units.ext ?_
      change 1 + 2 * (3 * -(↑x.mu⁻¹ * (((x.e₃ : ℤ) : R) * x.n'')) - nuOf x.e₃) = _
      rw [cast_eps]
      linear_combination (-1 + 2 * (nuOf x.e₃ : R)) * hm +
        4 * (↑x.mu⁻¹ : R) * nuOf_sq (R := R) x.e₃
    refine O12.ext' (Int.units_mul_self _) (Int.units_mul_self _) ?_ ?_
    · rw [mul_n', hm]
      change -(↑x.mu⁻¹ * (((x.e₂ : ℤ) : R) * x.n')) * ((x.e₂ : ℤ) : R) + ↑x.mu⁻¹ * x.n' = 0
      linear_combination -(↑x.mu⁻¹ * x.n') * hs x.e₂
    · rw [mul_n'', hm]
      change -(↑x.mu⁻¹ * (((x.e₃ : ℤ) : R) * x.n'')) * ((x.e₃ : ℤ) : R) + ↑x.mu⁻¹ * x.n'' = 0
      linear_combination -(↑x.mu⁻¹ * x.n'') * hs x.e₃)

/-- The homomorphism `𝕆₁₂^* → 𝔾_m`. -/
@[montpellier "140-4, 53"]
noncomputable def muHom : O12 R →* Rˣ := MonoidHom.mk' mu mu_mul

/-- The coordinate `ν₀` of page 56: `ν'` and `ν''` are given by (86) and (87), for one and only one
`ν₀`, and `μ = (−5)^ν₂ · 5^ν₃ + 12ν₀`. The coefficients are those of `Folder140_4MuTwelve`. -/
@[montpellier "140-4, 56"]
theorem existsUnique_nu0 (x : O12 R) : ∃! n₀ : R,
    x.n' = Folder140_4MuTwelve.nu' (nuOf x.e₂) (nuOf x.e₃) n₀ ∧
    x.n'' = Folder140_4MuTwelve.nu'' (nuOf x.e₂) (nuOf x.e₃) n₀ ∧
    (x.mu : R) = Folder140_4MuTwelve.mu (nuOf x.e₂) (nuOf x.e₃) n₀ := by
  have h' : x.n'' = Folder140_4MuTwelve.nu'' (nuOf x.e₂) (nuOf x.e₃)
      (x.n' - x.n'' + 2 * (nuOf x.e₂ * nuOf x.e₃)) := by
    rw [Folder140_4MuTwelve.nu'']
    linear_combination -x.rel
  refine ⟨x.n' - x.n'' + 2 * (nuOf x.e₂ * nuOf x.e₃), ⟨?_, h', ?_⟩, ?_⟩
  · rw [Folder140_4MuTwelve.nu']
    linear_combination -x.rel
  · rw [(Folder140_4MuTwelve.eq_91 (nuOf_lt _) (nuOf_lt _) _).2.1.1, ← h', mu_eq]
    ring
  · rintro n ⟨h1, h2, -⟩
    rw [h1, h2, Folder140_4MuTwelve.nu', Folder140_4MuTwelve.nu'']
    ring

end O12

/-! ## The group `Z̃_{ρ,σ}` -/

variable {R : Type*} [CommRing R]

/-- `δ = λ₁ − λ₀`. -/
def del : R × R := (-1, 1)

/-- (95): `(1 − ρ_M)(λ₁ − λ₀) = 3λ₁`. -/
@[montpellier "140-4, 58"]
theorem eq_95 : (del : R × R) - rhoM R del = (0, 3) := by
  refine (sub_apply (-1 : R) 1 0 0).1.trans (Prod.ext ?_ ?_)
  · exact neg_add_cancel 1
  · change 2 * (1 : R) - -1 = 3
    norm_num

lemma loopMap_del (t b : R × R) (c : R) :
    loopMap R (t + c • del, b) = loopMap R (t, b) + (0, 3 * c) := by
  have h : loopMap R (del, 0) = (0, 3) := by
    change (del - rhoM R del) - ((0 : R × R) - sigmaM R 0) = _
    rw [eq_95, map_zero, sub_zero, sub_zero]
  have : ((t + c • del, b) : (R × R) × (R × R)) = (t, b) + c • ((del, 0) : (R × R) × (R × R)) :=
    Prod.ext rfl (by simp)
  rw [this, map_add, map_smul, h]
  exact congrArg _ (Prod.ext (mul_zero c) (mul_comm c 3))

variable (R) in
/-- (94): `Z̃_{ρ,σ}`, the set of the `(x, α₀, β₀)` in `𝕆₁₂^* × M × M` such that
`(1 − ρ_M)α₀ − (1 − σ_M)β₀ = 3ν''λ₁`. -/
@[montpellier "140-4, 58"]
structure Zt where
  /-- The component in `𝕆₁₂^*`. -/
  o : O12 R
  /-- `α₀`. -/
  a : R × R
  /-- `β₀`. -/
  b : R × R
  eq_94 : loopMap R (a, b) = (0, 3 * o.n'')

namespace Zt

/-- `α̃₀ = α₀ − ν''(λ₁ − λ₀)`, as in (96). -/
@[montpellier "140-4, 58"]
def at' (x : Zt R) : R × R := x.a - x.o.n'' • del

lemma a_eq (x : Zt R) : x.a = x.at' + x.o.n'' • del := (sub_add_cancel _ _).symm

/-- (96): the equation in terms of `α̃₀`. -/
@[montpellier "140-4, 58"]
theorem eq_96 (x : Zt R) : loopMap R (x.at', x.b) = 0 := by
  have h := x.eq_94
  rw [a_eq, loopMap_del] at h
  exact add_eq_right.1 h

lemma ext' {x y : Zt R} (h : x.o = y.o) (ha : x.at' = y.at') (hb : x.b = y.b) : x = y := by
  have h1 : x.a = y.a := by rw [a_eq, a_eq y, h, ha]
  cases x
  cases y
  simp_all

/-- The element with given `α̃₀`. -/
def ofTilde (o : O12 R) (t b : R × R) (h : loopMap R (t, b) = 0) : Zt R :=
  ⟨o, t + o.n'' • del, b, by rw [loopMap_del, h, zero_add]⟩

lemma ofTilde_at (o : O12 R) (t b : R × R) (h : loopMap R (t, b) = 0) :
    (ofTilde o t b h).at' = t := add_sub_cancel_right _ _

/-- The law of the header, `α₀ + μα₀' − 2ν₃'ν''(λ₁ − λ₀)`, in terms of `α̃₀`. -/
lemma law_eq (x y : Zt R) :
    x.a + (x.o.mu : R) • y.a - (2 * nuOf y.o.e₃ * x.o.n'') • (del : R × R) =
      x.at' + (x.o.mu : R) • y.at' + (x.o * y.o).n'' • del := by
  rw [a_eq x, a_eq y, O12.mul_n'', cast_eps]
  module

lemma loopMap_add (c : R) {t b t' b' : R × R} (h : loopMap R (t, b) = 0)
    (h' : loopMap R (t', b') = 0) : loopMap R (t + c • t', b + c • b') = 0 := by
  rw [show ((t + c • t', b + c • b') : (R × R) × (R × R)) = (t, b) + c • (t', b') from rfl,
    map_add, map_smul, h, h', smul_zero, add_zero]

noncomputable instance : Mul (Zt R) where
  mul x y :=
    { o := x.o * y.o
      a := x.a + (x.o.mu : R) • y.a - (2 * nuOf y.o.e₃ * x.o.n'') • del
      b := x.b + (x.o.mu : R) • y.b
      eq_94 := by rw [law_eq, loopMap_del, loopMap_add _ x.eq_96 y.eq_96, zero_add] }

noncomputable instance : One (Zt R) where
  one := ofTilde 1 0 0 (map_zero _)

noncomputable instance : Inv (Zt R) where
  inv x := ofTilde x.o⁻¹ (-((↑x.o.mu⁻¹ : R) • x.at')) (-((↑x.o.mu⁻¹ : R) • x.b)) (by
    rw [show ((-((↑x.o.mu⁻¹ : R) • x.at'), -((↑x.o.mu⁻¹ : R) • x.b)) : (R × R) × (R × R)) =
      -((↑x.o.mu⁻¹ : R) • (x.at', x.b)) from rfl, map_neg, map_smul, eq_96, smul_zero, neg_zero])

lemma mul_o (x y : Zt R) : (x * y).o = x.o * y.o := rfl

lemma mul_b (x y : Zt R) : (x * y).b = x.b + (x.o.mu : R) • y.b := rfl

/-- In terms of `α̃₀` the law is that of a semidirect product. -/
lemma mul_at (x y : Zt R) : (x * y).at' = x.at' + (x.o.mu : R) • y.at' := by
  change x.a + (x.o.mu : R) • y.a - (2 * nuOf y.o.e₃ * x.o.n'') • del - (x.o * y.o).n'' • del = _
  rw [law_eq, add_sub_cancel_right]

/-- `Z̃_{ρ,σ}` is a group, for the law of the header; the page admits that there is one. -/
@[montpellier "140-4, 58"]
noncomputable instance : Group (Zt R) := Group.ofLeftAxioms
  (fun x y z => by
    refine ext' (mul_assoc _ _ _) ?_ ?_
    · rw [mul_at, mul_at, mul_at, mul_at, mul_o, O12.mu_mul, Units.val_mul, smul_add, mul_smul,
        add_assoc]
    · rw [mul_b, mul_b, mul_b, mul_b, mul_o, O12.mu_mul, Units.val_mul, smul_add, mul_smul,
        add_assoc])
  (fun x => by
    refine ext' (one_mul _) ?_ ?_
    · rw [mul_at, show (1 : Zt R).at' = 0 from ofTilde_at _ _ _ _,
        show (1 : Zt R).o.mu = 1 from O12.mu_one, Units.val_one, one_smul, zero_add]
    · rw [mul_b, show (1 : Zt R).b = 0 from rfl,
        show (1 : Zt R).o.mu = 1 from O12.mu_one, Units.val_one, one_smul, zero_add])
  (fun x => by
    have hm : (x⁻¹ : Zt R).o.mu = x.o.mu⁻¹ := map_inv O12.muHom x.o
    refine ext' (inv_mul_cancel x.o) ?_ ?_
    · rw [mul_at, hm, show (x⁻¹ : Zt R).at' = _ from ofTilde_at _ _ _ _, neg_add_cancel]
      exact (ofTilde_at _ _ _ _).symm
    · rw [mul_b, hm]
      exact neg_add_cancel _)

/-! ## The law and the automorphisms `u` -/

/-- (28): `ξ = α₀ − ρ(α₀) − ν₃λ₁`, the element of `M` such that `u(ρ) = ξρ`. -/
@[montpellier "140-4, 38"]
def xi (x : Zt R) : R × R := x.a - rhoM R x.a - (0, (nuOf x.o.e₃ : R))

/-- (28): `η₀ = β₀ − σ(β₀)`. -/
@[montpellier "140-4, 38"]
def eta (x : Zt R) : R × R := x.b - sigmaM R x.b

/-- The equation of the loops, (26) of page 38: `ξ = η₀ + νλ₁`, with `μ = 1 + 2ν`. -/
@[montpellier "140-4, 38", montpellier "140-4, 40"]
theorem xi_eq (x : Zt R) : x.xi = x.eta + (0, 3 * x.o.n'' - nuOf x.o.e₃) := by
  have h : (x.a - rhoM R x.a) - (x.b - sigmaM R x.b) = (0, 3 * x.o.n'') := x.eq_94
  rw [xi, eta, sub_eq_iff_eq_add.1 h, add_comm, add_sub_assoc]
  exact congrArg _ (Prod.ext (sub_zero 0) rfl)

/-- Ours: `η₀(xy) = η₀(x) + μ(x)η₀(y)`. -/
theorem eta_mul (x y : Zt R) : (x * y).eta = x.eta + (x.o.mu : R) • y.eta := by
  rw [eta, mul_b, map_add, map_smul, eta, eta]
  module

/-- Ours: `ξ(xy) = ξ(x) + μ(x)ξ(y)`. This is the composition of the automorphisms: if `u(ρ) = ξρ`,
`u'(ρ) = ξ'ρ` and `u` is the multiplication by `μ` on `M`, then `u(u'(ρ)) = (μξ' + ξ)ρ`. -/
theorem xi_mul (x y : Zt R) : (x * y).xi = x.xi + (x.o.mu : R) • y.xi := by
  have h : 3 * (x * y).o.n'' - nuOf (x * y).o.e₃ =
      (3 * x.o.n'' - nuOf x.o.e₃) + (x.o.mu : R) * (3 * y.o.n'' - nuOf y.o.e₃) := by
    rw [mul_o, O12.mul_n'', show (x.o * y.o).e₃ = x.o.e₃ * y.o.e₃ from rfl, nuOf_mul, cast_eps,
      O12.mu_eq]
    ring
  rw [xi_eq, xi_eq, xi_eq, h, eta_mul]
  refine Prod.ext ?_ ?_ <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul] <;> ring

/-! ## The exact sequence (97) -/

/-- The projection `Z̃_{ρ,σ} → 𝕆₁₂^*`. -/
@[montpellier "140-4, 58"]
noncomputable def proj : Zt R →* O12 R := MonoidHom.mk' Zt.o mul_o

/-- Ours: a homomorphism `𝕆₁₂^* → Z̃_{ρ,σ}` that is a section of the projection,
`α₀ = ν''(λ₁ − λ₀)`, `β₀ = 0`. -/
noncomputable def sect : O12 R →* Zt R := MonoidHom.mk' (fun o => ofTilde o 0 0 (map_zero _))
  fun x y => ext' rfl (by rw [mul_at, ofTilde_at, ofTilde_at, ofTilde_at, smul_zero, add_zero])
    (by rw [mul_b]; exact (by rw [smul_zero, add_zero] : (0 : R × R) = 0 + (x.mu : R) • 0))

lemma proj_sect (o : O12 R) : proj (sect o) = o := rfl

/-- (97): the projection `Z̃_{ρ,σ} → 𝕆₁₂^*` is surjective. -/
@[montpellier "140-4, 58"]
theorem proj_surjective : Function.Surjective (proj : Zt R →* O12 R) := fun o => ⟨sect o, rfl⟩

lemma o_ker (x : (proj : Zt R →* O12 R).ker) : x.val.o = 1 := x.property

lemma mu_ker (x : (proj : Zt R →* O12 R).ker) : (x.val.o.mu : R) = 1 := by
  rw [o_ker, O12.mu_one, Units.val_one]

/-- (98): the kernel of `Z̃_{ρ,σ} → 𝕆₁₂^*` is the additive group of the `(α₀, β₀)` such that
`(1 − ρ_M)α₀ − (1 − σ_M)β₀ = 0`. For its rank see `Folder140_4LoopModule.kerEquiv` and
`Folder140_4LoopModule.kerEquivThree`. -/
@[montpellier "140-4, 58"]
noncomputable def kerEquiv :
    (proj : Zt R →* O12 R).ker ≃* Multiplicative (LinearMap.ker (loopMap R)) where
  toFun x := .ofAdd ⟨(x.val.at', x.val.b), x.val.eq_96⟩
  invFun y := ⟨ofTilde 1 y.toAdd.val.1 y.toAdd.val.2 y.toAdd.property, rfl⟩
  left_inv x := Subtype.ext (ext' (o_ker x).symm (ofTilde_at _ _ _ x.val.eq_96) rfl)
  right_inv y := congrArg Multiplicative.ofAdd
    (Subtype.ext (Prod.ext (ofTilde_at _ _ _ y.toAdd.property) rfl))
  map_mul' x y := by
    refine congrArg Multiplicative.ofAdd (Subtype.ext (Prod.ext ?_ ?_))
    · change (x.val * y.val).at' = x.val.at' + y.val.at'
      rw [mul_at, mu_ker, one_smul]
    · change (x.val * y.val).b = x.val.b + y.val.b
      rw [mul_b, mu_ker, one_smul]

/-- On the kernel, `α̃₀ = α₀`. -/
lemma at_ker (x : (proj : Zt R →* O12 R).ker) : x.val.at' = x.val.a := by
  rw [at', o_ker]
  exact (congrArg _ (zero_smul R _)).trans (sub_zero _)

/-! ## The subgroup `N_{ρ,σ}` -/

/-- (104): `N_{ρ,σ}`, the subgroup of the elements of `Z̃_{ρ,σ}` for which the equation (96) holds
in `M₀`. -/
@[montpellier "140-4, 61"]
def N : Subgroup (Zt R) where
  carrier := {x | loopMap₀ R (x.at', x.b) = 0}
  one_mem' := by
    change loopMap₀ R ((1 : Zt R).at', 0) = 0
    rw [show (1 : Zt R).at' = 0 from ofTilde_at _ _ _ _]
    exact map_zero _
  mul_mem' {x y} hx hy := by
    change loopMap₀ R ((x * y).at', (x * y).b) = 0
    rw [mul_at, mul_b, show ((x.at' + (x.o.mu : R) • y.at', x.b + (x.o.mu : R) • y.b) :
      (R × R) × (R × R)) = (x.at', x.b) + (x.o.mu : R) • (y.at', y.b) from rfl, map_add, map_smul,
      show loopMap₀ R (x.at', x.b) = 0 from hx, show loopMap₀ R (y.at', y.b) = 0 from hy,
      smul_zero, add_zero]
  inv_mem' {x} hx := by
    change loopMap₀ R ((x⁻¹ : Zt R).at', -((↑x.o.mu⁻¹ : R) • x.b)) = 0
    rw [show (x⁻¹ : Zt R).at' = _ from ofTilde_at _ _ _ _,
      show ((-((↑x.o.mu⁻¹ : R) • x.at'), -((↑x.o.mu⁻¹ : R) • x.b)) : (R × R) × (R × R)) =
      -((↑x.o.mu⁻¹ : R) • (x.at', x.b)) from rfl, map_neg, map_smul,
      show loopMap₀ R (x.at', x.b) = 0 from hx, smul_zero, neg_zero]

/-- Page 59: `N_{ρ,σ}` coincides with `Z̃_{ρ,σ}` when 3 is invertible. Here it is enough that 3 is
not a zero divisor in `R`. -/
@[montpellier "140-4, 59"]
theorem N_eq_top (h3 : ∀ x : R, 3 * x = 0 → x = 0) : (N : Subgroup (Zt R)) = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  have h := x.eq_96
  rw [← incl₀_loopMap₀] at h
  have h1 : (loopMap₀ R (x.at', x.b)).1 = 0 := neg_eq_zero.1 (congrArg Prod.fst h)
  have h2 : (loopMap₀ R (x.at', x.b)).1 + 3 * (loopMap₀ R (x.at', x.b)).2 = 0 :=
    congrArg Prod.snd h
  rw [h1, zero_add] at h2
  exact Prod.ext h1 (h3 _ h2)

/-- Page 59: in characteristic 3 the group `Z̃_{ρ,σ}` is bigger than `N_{ρ,σ}`. -/
@[montpellier "140-4, 59"]
theorem N_ne_top [Nontrivial R] (h3 : (3 : R) = 0) : (N : Subgroup (Zt R)) ≠ ⊤ := by
  intro h
  have h0 : loopMap R (((0, 1), (1, 0)) : (R × R) × (R × R)) = 0 := by
    rw [loopMap_apply]
    exact Prod.ext (by simp) (by simp; linear_combination h3)
  have h1 : loopMap₀ R ((ofTilde 1 (0, 1) (1, 0) h0).at', (1, 0)) = 0 :=
    (h ▸ Subgroup.mem_top (ofTilde 1 (0, 1) (1, 0) h0) : ofTilde 1 (0, 1) (1, 0) h0 ∈ N)
  rw [ofTilde_at] at h1
  exact one_ne_zero (congrArg Prod.snd h1)

lemma sect_mem (o : O12 R) : sect o ∈ (N : Subgroup (Zt R)) := by
  change loopMap₀ R ((ofTilde o 0 0 (map_zero _)).at', 0) = 0
  rw [ofTilde_at]
  exact map_zero _

/-- Page 61: `N_{ρ,σ} → 𝕆₁₂^*` is surjective. -/
@[montpellier "140-4, 61"]
theorem projN_surjective :
    Function.Surjective ((proj : Zt R →* O12 R).comp (N : Subgroup (Zt R)).subtype) :=
  fun o => ⟨⟨sect o, sect_mem o⟩, rfl⟩

lemma mem_ker_of_ker₀ {t : (R × R) × (R × R)} (h : t ∈ LinearMap.ker (loopMap₀ R)) :
    loopMap R t = 0 := by
  rw [← incl₀_loopMap₀, LinearMap.mem_ker.1 h, map_zero]

/-- The kernel of `N_{ρ,σ} → 𝕆₁₂^*` is the additive group of the solutions of (105). -/
@[montpellier "140-4, 61"]
noncomputable def kerNEquiv₀ :
    ((proj : Zt R →* O12 R).comp (N : Subgroup (Zt R)).subtype).ker ≃*
      Multiplicative (LinearMap.ker (loopMap₀ R)) :=
  have ho (x : ((proj : Zt R →* O12 R).comp (N : Subgroup (Zt R)).subtype).ker) :
      x.val.val.o = 1 := x.property
  have hm (x : ((proj : Zt R →* O12 R).comp (N : Subgroup (Zt R)).subtype).ker) :
      (x.val.val.o.mu : R) = 1 := by rw [ho, O12.mu_one, Units.val_one]
  { toFun := fun x => .ofAdd ⟨(x.val.val.at', x.val.val.b), x.val.property⟩
    invFun := fun y => ⟨⟨ofTilde 1 y.toAdd.val.1 y.toAdd.val.2 (mem_ker_of_ker₀ y.toAdd.property),
      by
        change loopMap₀ R ((ofTilde 1 y.toAdd.val.1 y.toAdd.val.2 _).at', y.toAdd.val.2) = 0
        rw [ofTilde_at]
        exact y.toAdd.property⟩, rfl⟩
    left_inv := fun x => Subtype.ext (Subtype.ext
      (ext' (ho x).symm (ofTilde_at _ _ _ (mem_ker_of_ker₀ x.val.property)) rfl))
    right_inv := fun y => congrArg Multiplicative.ofAdd
      (Subtype.ext (Prod.ext (ofTilde_at _ _ _ (mem_ker_of_ker₀ y.toAdd.property)) rfl))
    map_mul' := fun x y => by
      refine congrArg Multiplicative.ofAdd (Subtype.ext (Prod.ext ?_ ?_))
      · change (x.val.val * y.val.val).at' = x.val.val.at' + y.val.val.at'
        rw [mul_at, hm, one_smul]
      · change (x.val.val * y.val.val).b = x.val.val.b + y.val.val.b
        rw [mul_b, hm, one_smul] }

/-- Page 61: that kernel is free of rank 2 over any commutative ring, characteristic 3 included. The
page says that `N_{ρ,σ}` is smooth over `ℤ`; the smoothness itself is not formalised. -/
@[montpellier "140-4, 61"]
noncomputable def kerNEquiv :
    ((proj : Zt R →* O12 R).comp (N : Subgroup (Zt R)).subtype).ker ≃* Multiplicative (R × R) :=
  kerNEquiv₀.trans (AddEquiv.toMultiplicative (kerEquiv₀ (R := R)).toAddEquiv)

end Zt

end Grothendieck.Folder140_4LoopGroups
