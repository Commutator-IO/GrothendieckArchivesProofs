/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.AlgebraicGeometry.GroupesPart02f
import Grothendieck.Attr

/-!
# Buffalo, algebraic groups, part 02: a unit of `Dist(X)` which is not a point

Entry `_lTf_L0yvrU-27234` of `docs/buffalo-groupes/index.tex`. For a law of composition on
`X = Spec H`, a point of `X` is a unit of `X` if and only if it is a unit of `Dist(X)`
(`Buffalo.Groupes.Part02.law_unit_iff`). Here `X` is the constant scheme on the semigroup
`{a, b, 0}` with `a² = a`, `b² = b` and the other products equal to `0`. The distribution
`e_a + e_b - e_0` is a unit of `Dist(X)` with values in every algebra, and no point of `X` is a
unit of `X`.

## Main results

* `cex_27234`: the counterexample.

## References

* the Buffalo lectures on algebraic groups (1973), video `_lTf_L0yvrU` (7:33:54)
-/

@[expose] public section

namespace Buffalo.Groupes.Part02

open TensorProduct Part01

universe u

namespace UnitCex

variable (k : Type u) [CommRing k]

/-- The algebra of the constant scheme on the semigroup. -/
abbrev H : Type u := Vee.{u} → k

/-- The functions on the product of two copies of the scheme. -/
noncomputable def ψ : H k ⊗[k] H k ≃ₐ[k] (Vee.{u} → H k) :=
  Algebra.TensorProduct.piScalarRight k k (H k) Vee.{u}

theorem ψ_tmul (f g : H k) (t : Vee.{u}) : ψ k (f ⊗ₜ g) t = g t • f := by
  simp [ψ]

/-- The law of the semigroup, on functions. -/
def lawFun : H k →ₐ[k] (Vee.{u} → H k) where
  toFun f t s := f (Vee.mul s t)
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- The law of the scheme. -/
noncomputable def law : H k →ₐ[k] H k ⊗[k] H k := (ψ k).symm.toAlgHom.comp (lawFun k)

theorem ψ_law (f : H k) (s t : Vee.{u}) : ψ k (law k f) t s = f (Vee.mul s t) :=
  congrFun (congrFun ((ψ k).apply_symm_apply (lawFun k f)) t) s

/-- The distribution `e_a + e_b - e_0`. -/
def E : H k →ₗ[k] k :=
  LinearMap.proj (R := k) (φ := fun _ : Vee.{u} ↦ k) .a + LinearMap.proj .b - LinearMap.proj .zero

theorem E_apply (f : H k) : E k f = f .a + f .b - f .zero := rfl

variable {k} {R : Type u} [CommRing R] [Algebra k R]

theorem mulBox_left (u : H k →ₗ[k] R) (z : H k ⊗[k] H k) :
    mulBox (Algebra.linearMap k R ∘ₗ E k) u z = u fun t ↦ E k (ψ k z t) := by
  induction z using TensorProduct.inductionOn with
  | tmul f g =>
    have h : (fun t ↦ E k (ψ k (f ⊗ₜ g) t)) = E k f • g := by
      ext t
      rw [ψ_tmul, map_smul, smul_eq_mul, mul_comm]
      rfl
    rw [h, map_smul, mulBox_tmul, Algebra.smul_def]
    rfl
  | add z w hz hw =>
    rw [map_add, hz, hw, ← map_add]
    congr 1
    ext t
    simp

theorem mulBox_right (u : H k →ₗ[k] R) (z : H k ⊗[k] H k) :
    mulBox u (Algebra.linearMap k R ∘ₗ E k) z = u fun s ↦ E k fun t ↦ ψ k z t s := by
  induction z using TensorProduct.inductionOn with
  | tmul f g =>
    have h : (fun s ↦ E k fun t ↦ ψ k (f ⊗ₜ g) t s) = E k g • f := by
      ext s
      simp only [ψ_tmul, E_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [h, map_smul, mulBox_tmul, Algebra.smul_def, mul_comm]
    rfl
  | add z w hz hw =>
    rw [map_add, hz, hw, ← map_add]
    congr 1
    ext s
    simp only [E_apply, map_add, Pi.add_apply]
    ring

theorem unit_left (u : H k →ₗ[k] R) :
    (VBil.ofLin (law k).toLinearMap).app R (Algebra.linearMap k R ∘ₗ E k) u = u := by
  refine LinearMap.ext fun f ↦ (VBil.ofLin_app ..).trans <|
    (mulBox_left u (law k f)).trans (congrArg u ?_)
  ext t
  rw [E_apply, ψ_law, ψ_law, ψ_law]
  cases t <;> simp [Vee.mul]

theorem unit_right (u : H k →ₗ[k] R) :
    (VBil.ofLin (law k).toLinearMap).app R u (Algebra.linearMap k R ∘ₗ E k) = u := by
  refine LinearMap.ext fun f ↦ (VBil.ofLin_app ..).trans <|
    (mulBox_right u (law k f)).trans (congrArg u ?_)
  ext s
  rw [E_apply, ψ_law, ψ_law, ψ_law]
  cases s <;> simp [Vee.mul]

theorem E_ne [Nontrivial k] (e : H k →ₐ[k] k) : e.toLinearMap ≠ E k := fun h ↦ by
  classical
  have h1 : ∀ f, e f = E k f := fun f ↦ LinearMap.congr_fun h f
  have h2 := map_mul e (Pi.single .a 1) (Pi.single .b 1)
  have h3 : (Pi.single .a 1 * Pi.single .b 1 : H k) = 0 := by
    ext t
    cases t <;> simp
  rw [h3, map_zero] at h2
  simp [h1, E_apply] at h2

end UnitCex

open UnitCex in
/-- _lTf_L0yvrU-27234 (7:33:54) [cex] **A law on a finite constant scheme `X = Spec H`, for which
`Dist(X)` has a two-sided unit and `X` has no unit.** The unit of `Dist(X)` is given by a linear
form `E` on `H` which is not a point of `X`. -/
@[buffalo "_lTf_L0yvrU-27234"]
theorem cex_27234 (k : Type u) [CommRing k] [Nontrivial k] :
    ∃ (H : Type u) (_ : CommRing H) (_ : Algebra k H) (_ : Module.Finite k H)
      (π : H →ₐ[k] H ⊗[k] H) (E : H →ₗ[k] k),
      (∀ (R : Type u) [CommRing R] [Algebra k R] (u : H →ₗ[k] R),
        (VBil.ofLin π.toLinearMap).app R (Algebra.linearMap k R ∘ₗ E) u = u ∧
          (VBil.ofLin π.toLinearMap).app R u (Algebra.linearMap k R ∘ₗ E) = u) ∧
      ¬ ∃ e : H →ₐ[k] k, ∀ (R : Type u) [CommRing R] [Algebra k R] (f : H →ₐ[k] R),
        ptMul π ((Algebra.ofId k R).comp e) f = f ∧ ptMul π f ((Algebra.ofId k R).comp e) = f := by
  refine ⟨H k, inferInstance, inferInstance, Module.Finite.pi, law k, E k,
    fun R _ _ u ↦ ⟨unit_left u, unit_right u⟩, ?_⟩
  rintro ⟨e, he⟩
  have h1 := ((law_unit_iff (law k) e).1 he k (E k)).1
  have h2 := unit_right (R := k) e.toLinearMap
  have h3 : ∀ u : H k →ₗ[k] k, Algebra.linearMap k k ∘ₗ u = u := fun u ↦ LinearMap.ext fun _ ↦ rfl
  rw [h3] at h1 h2
  exact E_ne e (h2.symm.trans h1)

end Buffalo.Groupes.Part02
