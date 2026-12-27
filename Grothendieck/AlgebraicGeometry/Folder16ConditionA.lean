/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.AlgebraicGeometry.Folder16Lefschetz
import Mathlib.Tactic
import Grothendieck.Attr

/-!
# Folder 16: `C(X, ξ)` implies `A(X, ξ)`

Issue #353, A7. The consequence of the Corollaire of page 50 that the standard conjecture
`C(X, ξ)` (« `Λ` is algebraic ») gives `A(X, ξ)`: if `Λ` keeps the algebraic classes, then
`L^{n-2r} : C^r(X) → C^{n-r}(X)` is bijective, `C^r = C ∩ H^{2r}`.

The algebraic classes are a submodule `C` of `M = H*(X)` stable by `L` and `Λ`; `M` is graded by
`π` in degrees `[0, 2n]` and `L`, `Λ`, `p` form a `Systeme` (hard Lefschetz for `X`).

## Main results

* `bijOn_classes`: `L^{n-2r}` is a bijection from `C ∩ H^{2r}` onto `C ∩ H^{2n-2r}`.

## Where the Lean differs from the page

Page 50 states the Lemme and its Corollaire (`lemme_page_50`, `corollaire_page_50` in
`Folder16Graduation.lean`); the implication `C ⇒ A` is not written there, and this statement
carries no `montpellier` tag. Over any commutative ring.

## Not formalised

* Algebraic cycles, and that the algebraic classes are stable by `L` (cup product with a
  hyperplane class): `C` is an arbitrary submodule with these stabilities.

## References

* A. Grothendieck, Folder 16, p. 50 (transcription `transcripts/16/batch-03.fr.tex`)
-/

@[expose] public section

namespace Grothendieck.Folder16.Lefschetz

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {π : ℤ → Module.End R M}
  {n : ℕ} {L Λ : Module.End R M} {p : ℕ → ℕ → Module.End R M}

/-- **`C(X, ξ) ⇒ A(X, ξ)`** (issue 353, A7). If the classes `C` are stable by `L` and `Λ`, then
`L^{n-2r} : C^r → C^{n-r}` is bijective for `2r ≤ n`. -/
theorem Systeme.bijOn_classes (S : Systeme π n L Λ p) (C : Submodule R M)
    (hL : ∀ x ∈ C, L x ∈ C) (hΛ : ∀ x ∈ C, Λ x ∈ C) {r : ℕ} (hr : 2 * r ≤ n) :
    Set.BijOn (L ^ (n - 2 * r)) (C ⊓ LinearMap.range (π ((2 * r : ℕ) : ℤ)) : Submodule R M)
      (C ⊓ LinearMap.range (π (2 * (n : ℤ) - ((2 * r : ℕ) : ℤ))) : Submodule R M) := by
  have hLk : ∀ k : ℕ, ∀ x ∈ C, (L ^ k) x ∈ C := by
    intro k
    induction k with
    | zero => exact fun x hx => hx
    | succ k ih =>
      intro x hx
      rw [pow_succ', mul_apply_eq_comp]
      exact hL _ (ih x hx)
  have hΛk : ∀ k : ℕ, ∀ x ∈ C, (Λ ^ k) x ∈ C := by
    intro k
    induction k with
    | zero => exact fun x hx => hx
    | succ k ih =>
      intro x hx
      rw [pow_succ', mul_apply_eq_comp]
      exact hΛ _ (ih x hx)
  have hdeg : ∀ (k : ℕ) (a : ℤ) (x : M), (L ^ k) (π a x) = π (a + 2 * k) ((L ^ k) x) :=
    fun k a x => by
      rw [← mul_apply_eq_comp, ← mul_apply_eq_comp,
        S.grad.comm (S.grad.homogene_pow' S.degL k) (a := a) (b := a + 2 * k) (by ring)]
  have hdegΛ : ∀ (k : ℕ) (a : ℤ) (x : M), (Λ ^ k) (π (a + 2 * k) x) = π a ((Λ ^ k) x) :=
    fun k a x => by
      rw [← mul_apply_eq_comp, ← mul_apply_eq_comp,
        S.grad.comm (S.grad.homogene_pow' S.degΛ k) (a := a + 2 * k) (b := a) (by ring)]
  have hidem : ∀ (a : ℤ) (x : M), π a (π a x) = π a x := fun a x => by
    rw [← mul_apply_eq_comp, S.grad.idem]
  have hgauche := (S.powers (i := 2 * r) hr).1
  have hdroite := (S.powers (i := 2 * r) hr).2
  refine ⟨?_, ?_, ?_⟩
  · rintro x ⟨hxC, y, rfl⟩
    refine ⟨hLk _ _ hxC, (L ^ (n - 2 * r)) (π ((2 * r : ℕ) : ℤ) y), ?_⟩
    rw [hdeg, show ((2 * r : ℕ) : ℤ) + 2 * ((n - 2 * r : ℕ) : ℤ) =
      2 * (n : ℤ) - ((2 * r : ℕ) : ℤ) by omega, hidem]
  · rintro x ⟨-, y, rfl⟩ x' ⟨-, y', rfl⟩ hxx'
    have e := LinearMap.congr_fun hgauche y
    have e' := LinearMap.congr_fun hgauche y'
    simp only [mul_apply_eq_comp] at e e'
    rw [← e, ← e', hxx']
  · rintro z ⟨hzC, w, rfl⟩
    have e := LinearMap.congr_fun hdroite w
    simp only [mul_apply_eq_comp] at e
    refine ⟨(Λ ^ (n - 2 * r)) (π (2 * (n : ℤ) - ((2 * r : ℕ) : ℤ)) w), ⟨hΛk _ _ hzC, ?_⟩, e⟩
    refine ⟨(Λ ^ (n - 2 * r)) (π (2 * (n : ℤ) - ((2 * r : ℕ) : ℤ)) w), ?_⟩
    have := hdegΛ (n - 2 * r) ((2 * r : ℕ) : ℤ) (π (2 * (n : ℤ) - ((2 * r : ℕ) : ℤ)) w)
    rw [show ((2 * r : ℕ) : ℤ) + 2 * ((n - 2 * r : ℕ) : ℤ) =
      2 * (n : ℤ) - ((2 * r : ℕ) : ℤ) by omega, hidem] at this
    exact this.symm

end Grothendieck.Folder16.Lefschetz
