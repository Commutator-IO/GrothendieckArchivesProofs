/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.Algebra.Group.Even
public import Mathlib.Order.Lattice
import Grothendieck.Attr

/-!
# Folder 157-2, chapter V: the path category `Φ`

Issue #414. Pages are our numbering of folder 157-2 (Montpellier PDF page − 1), checked on
the facsimile.

* p. 2: `Φ` has objects `ℤ` and, besides identities, one arrow `u_α` for each `α ∈ ℤ`; it is an
  ordered set, a zigzag `⋯ -1 ← 0 → 1 ← 2 → ⋯`. We take the order in which the even `α` lies below
  `α - 1` and `α + 1` (`Phi`), as in the picture of `Φ₁ = {-1 ← 0 → 1}` and in the diagram `(*)`
  of p. 3, where `u_α` goes from `A_{α+1}` to `A_α` for `α` odd. On p. 2 the source/target
  formula for `α` odd reads `b(u_α) = α - 1`.
* p. 2: `Φ_n` is the full subcategory of the `α` with `-n ≤ α ≤ n` (`Phi.Sub`).
* p. 3: the retraction `ρ_{n,m}` sends `i` to `i` if `|i| ≤ n`, to `n` if `i ≥ n`, to `-n` if
  `i ≤ -n`; we define it on all of `Φ` (`Phi.clamp`). It is order preserving
  (`Phi.clamp_monotone`), a retraction onto `Φ_n` (`Phi.clamp_of_mem`), hence surjective on
  objects and on arrows.
-/

@[expose] public section

namespace Grothendieck.Folder157

open CategoryTheory

/-- The path category `Φ` of 157-2, p. 2: the objects are the integers. -/
def Phi : Type := ℤ

namespace Phi

/-- The object `{α}` of `Φ`. -/
def of (a : ℤ) : Phi := a

/-- The integer of an object of `Φ`. -/
def toInt (a : Phi) : ℤ := a

@[simp] lemma toInt_of (a : ℤ) : toInt (of a) = a := rfl

@[simp] lemma of_toInt (a : Phi) : of (toInt a) = a := rfl

/-- The order of `Φ`: `α ≤ β` iff `α = β`, or `α` is even and `β = α ± 1`. -/
@[montpellier "157-2, 2"]
instance : PartialOrder Phi where
  le a b := toInt a = toInt b ∨ (Even (toInt a) ∧ (toInt b = toInt a + 1 ∨ toInt b = toInt a - 1))
  le_refl _ := Or.inl rfl
  le_trans a b c hab hbc := by
    rcases hab with h | ⟨⟨r, hr⟩, h⟩
    · rw [h]; exact hbc
    · rcases hbc with h' | ⟨⟨s, hs⟩, _⟩
      · exact Or.inr ⟨⟨r, hr⟩, by omega⟩
      · omega
  le_antisymm a b hab hba := by
    change toInt a = toInt b
    rcases hab with h | ⟨⟨r, hr⟩, h⟩
    · exact h
    · rcases hba with h' | ⟨⟨s, hs⟩, _⟩ <;> omega

lemma le_def (a b : Phi) : a ≤ b ↔
    toInt a = toInt b ∨ (Even (toInt a) ∧ (toInt b = toInt a + 1 ∨ toInt b = toInt a - 1)) :=
  Iff.rfl

/-- `Φ₁ = {-1 ← 0 → 1}` (p. 2). -/
@[montpellier "157-2, 2"]
theorem phi1 : of 0 ≤ of 1 ∧ of 0 ≤ of (-1) ∧ ¬ of 1 ≤ of 0 ∧ ¬ of (-1) ≤ of 0 := by
  simp only [le_def, toInt_of]
  refine ⟨Or.inr ⟨⟨0, rfl⟩, by omega⟩, Or.inr ⟨⟨0, rfl⟩, by omega⟩, ?_, ?_⟩ <;>
    rintro (h | ⟨⟨r, hr⟩, _⟩) <;> omega

/-- `Φ_n` (p. 2): the full subcategory of the `α` with `-n ≤ α ≤ n`. -/
@[montpellier "157-2, 2"]
abbrev Sub (n : ℕ) : Type := {a : Phi // -(n : ℤ) ≤ toInt a ∧ toInt a ≤ n}

/-- The retraction `ρ_{n,m}` of p. 3, defined on all of `Φ`. -/
@[montpellier "157-2, 3"]
def clamp (n : ℕ) (a : Phi) : Phi := of (max (-(n : ℤ)) (min n (toInt a)))

lemma toInt_clamp (n : ℕ) (a : Phi) : toInt (clamp n a) = max (-(n : ℤ)) (min n (toInt a)) :=
  rfl

/-- `ρ_{n,m}` is a functor: it preserves the order of `Φ` (p. 3). -/
@[montpellier "157-2, 3"]
theorem clamp_monotone (n : ℕ) : Monotone (clamp n) := by
  intro a b hab
  rw [le_def, toInt_clamp, toInt_clamp]
  by_cases h : max (-(n : ℤ)) (min n (toInt a)) = max (-(n : ℤ)) (min n (toInt b))
  · exact Or.inl h
  · rcases hab with hab | ⟨⟨r, hr⟩, hab⟩
    · exact absurd (by rw [hab]) h
    · have ha : max (-(n : ℤ)) (min n (toInt a)) = toInt a := by omega
      have hb : max (-(n : ℤ)) (min n (toInt b)) = toInt b := by omega
      rw [ha, hb]
      exact Or.inr ⟨⟨r, hr⟩, hab⟩

/-- `ρ_{n,m}` lands in `Φ_n`. -/
theorem clamp_mem (n : ℕ) (a : Phi) :
    -(n : ℤ) ≤ toInt (clamp n a) ∧ toInt (clamp n a) ≤ n := by
  rw [toInt_clamp]; omega

/-- `ρ_{n,m}` is a retraction onto `Φ_n` (p. 3). -/
@[montpellier "157-2, 3"]
theorem clamp_of_mem (n : ℕ) (a : Phi) (h : -(n : ℤ) ≤ toInt a ∧ toInt a ≤ n) :
    clamp n a = a := by
  change of _ = of (toInt a)
  rw [show max (-(n : ℤ)) (min n (toInt a)) = toInt a by omega]

/-- `ρ_{n,m} ∘ ρ_{m,l} = ρ_{n,l}` for `n ≤ m`: the `Φ_n` form a projective system (p. 3). -/
@[montpellier "157-2, 3"]
theorem clamp_clamp {n m : ℕ} (h : n ≤ m) (a : Phi) : clamp n (clamp m a) = clamp n a := by
  change of _ = of _
  rw [toInt_clamp]
  congr 1
  omega

end Phi

end Grothendieck.Folder157
