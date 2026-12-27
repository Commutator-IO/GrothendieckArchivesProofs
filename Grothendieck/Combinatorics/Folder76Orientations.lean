/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.SignedGraphBalance.CycleBalance
public import Mathlib.Algebra.Group.Conj
public import Mathlib.Algebra.Ring.Int.Parity
public import Mathlib.Data.Set.Card
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Logic.Relation
import Grothendieck.Attr

/-!
# Folder 76, page 54: the combinatorial orientations of a set of flags

Page 54 of folder 76 describes the orientations of a convex polyhedron `C` through its flags
alone: an orientation is a partition `Drap(C) = D⁺ ⊔ D⁻` that every `σᵢ` (change the face of
dimension `i` of the flag) exchanges, and « il y en a exactement deux ». The modernised reading
(`transcripts/76/76.modern.tex`, « Orientations, polyèdres réguliers ») notes that this needs the
flag graph to be connected and bipartite, which holds for a convex polyhedron.

This file proves the combinatorial core for an arbitrary family of maps `σ i : X → X` on a type
of flags `X`, with lean-pool's structural balance of signed graphs (`LeanPool.SignedGraphBalance`,
lean-pool #1489): the flag graph, with every edge negative, is a signed graph whose balanced
labellings are exactly the orientations.

## Main results

* `isBalancedPartition_flagGraph_iff`: the balanced labellings of the flag graph are the
  orientations (`IsOrientation`).
* `eq_or_eq_not_of_isOrientation`: on a connected flag graph two orientations are equal or
  opposite (lean-pool's `exists_componentwise_flip`).
* `ncard_setOf_isOrientation`: on a nonempty connected flag graph that has one orientation there
  are exactly two: the count of page 54, under the reading's hypotheses.
* `exists_isOrientation_of_involutions`: for two fixed-point-free involutions `a`, `b` (the rank-one
  case: polygons) an orientation exists. No closed walk has odd length, because an odd element
  `a (ab)ᵏ` of the dihedral group they generate is conjugate to `a` or to `b` and so has no fixed
  point; Harary's theorem (lean-pool's `balancedIffPartition`) then gives the labelling.

## Not formalised

The flags of a convex polyhedron, and the two facts the count needs for them, connectedness of
the flag graph and existence of one orientation (the geometric orientation, which every `σᵢ`
reverses). `ncard_setOf_isOrientation` carries the tag of page 54 as the page's count under those
two hypotheses, which the page does not state; the other results are not attached to the page.

## References

* A. Grothendieck, folder 76, p. 54; modernised reading `transcripts/76/76.modern.tex`
* F. Harary, *On the notion of balance of a signed graph*, Michigan Math. J. 2 (1953), 143–146
-/

@[expose] public section


namespace Grothendieck.Folder76Orientations

open SignedGraphBalance

variable {X ι : Type}

/-- One step in the flag graph: `y` is `σ i x`, or `x` is `σ i y`, for some `i`. -/
def Step (σ : ι → X → X) (x y : X) : Prop :=
  ∃ i, y = σ i x ∨ x = σ i y

/-- The flag graph as a signed graph in which every edge is negative. -/
def flagGraph (σ : ι → X → X) : SignedGraph X where
  adj := Step σ
  sign _ _ := .neg
  adj_symm := by
    rintro x y ⟨i, h | h⟩
    · exact ⟨i, Or.inr h⟩
    · exact ⟨i, Or.inl h⟩
  sign_symm _ := rfl

/-- An orientation: a partition of the flags, as a labelling `X → Bool`, that every `σ i`
exchanges. -/
def IsOrientation (σ : ι → X → X) (f : X → Bool) : Prop :=
  ∀ i x, f (σ i x) ≠ f x

/-- The balanced labellings of the flag graph are the orientations. -/
theorem isBalancedPartition_flagGraph_iff {σ : ι → X → X} {f : X → Bool} :
    IsBalancedPartition (flagGraph σ) f ↔ IsOrientation σ f := by
  constructor
  · intro h i x
    rcases @h x (σ i x) (Exists.intro i (Or.inl rfl)) with ⟨h₁, -⟩ | ⟨-, h₂⟩
    · cases h₁
    · exact fun e => h₂ e.symm
  · rintro h u v ⟨i, rfl | rfl⟩
    · exact Or.inr ⟨rfl, fun e => h i u e.symm⟩
    · exact Or.inr ⟨rfl, h i v⟩

/-- A chain of steps is a walk of the flag graph. -/
theorem reach_of_reflTransGen {σ : ι → X → X} {x y : X}
    (h : Relation.ReflTransGen (Step σ) x y) : (flagGraph σ).Reach x y := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨false, .nil y⟩
  | head hxz _ ih =>
    obtain ⟨p, hp⟩ := ih
    exact ⟨_, .cons hxz hp⟩

/-- On a connected flag graph, two orientations are equal or opposite. -/
theorem eq_or_eq_not_of_isOrientation {σ : ι → X → X}
    (hconn : ∀ x y, Relation.ReflTransGen (Step σ) x y) {f g : X → Bool}
    (hf : IsOrientation σ f) (hg : IsOrientation σ g) :
    g = f ∨ g = fun x => !f x := by
  obtain ⟨ε, hε, hgε⟩ := exists_componentwise_flip (flagGraph σ)
    (isBalancedPartition_flagGraph_iff.2 hf) (isBalancedPartition_flagGraph_iff.2 hg)
  rcases isEmpty_or_nonempty X with hX | hX
  · exact Or.inl (funext fun x => isEmptyElim x)
  · obtain ⟨x₀⟩ := hX
    have hc : ∀ x, ε x = ε x₀ := fun x => hε x x₀ (reach_of_reflTransGen (hconn x x₀))
    cases h₀ : ε x₀
    · exact Or.inl (funext fun x => by rw [hgε, hc, h₀, Bool.xor_false])
    · exact Or.inr (funext fun x => by rw [hgε, hc, h₀, Bool.xor_true])

/-- The opposite of an orientation is an orientation. -/
theorem IsOrientation.not {σ : ι → X → X} {f : X → Bool} (hf : IsOrientation σ f) :
    IsOrientation σ fun x => !f x :=
  fun i x h => hf i x (Bool.not_inj h)

/-- Folder 76, page 54, under the reading's hypotheses: a nonempty connected flag graph with one
orientation has exactly two. -/
@[montpellier "76, 54"]
theorem ncard_setOf_isOrientation [Nonempty X] {σ : ι → X → X}
    (hconn : ∀ x y, Relation.ReflTransGen (Step σ) x y) {f₀ : X → Bool}
    (h₀ : IsOrientation σ f₀) : {f | IsOrientation σ f}.ncard = 2 := by
  have hset : {f | IsOrientation σ f} = {f₀, fun x => !f₀ x} := by
    ext g
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨eq_or_eq_not_of_isOrientation hconn h₀, ?_⟩
    rintro (rfl | rfl)
    · exact h₀
    · exact h₀.not
  rw [hset, Set.ncard_pair]
  intro h
  obtain ⟨x⟩ := ‹Nonempty X›
  exact Bool.eq_not_self _ |>.mp (congrFun h x)

section Dihedral

variable (a b : Equiv.Perm X)

/-- The elements `(ab)ᵏ` (for `p = false`) and `a (ab)ᵏ` (for `p = true`) of the dihedral group
generated by `a` and `b`. -/
def dih (p : Bool) (k : ℤ) : Equiv.Perm X :=
  cond p (a * (a * b) ^ k) ((a * b) ^ k)

variable {a b}

/-- `a (ab)ᵐ = (ab)⁻ᵐ a` for involutions `a`, `b`. -/
theorem mul_zpow_eq (ha : a * a = 1) (hb : b * b = 1) (m : ℤ) :
    a * (a * b) ^ m = (a * b) ^ (-m) * a := by
  have hai : a⁻¹ = a := inv_eq_of_mul_eq_one_right ha
  have hbi : b⁻¹ = b := inv_eq_of_mul_eq_one_right hb
  have h₁ : a * (a * b) * a⁻¹ = (a * b)⁻¹ := by
    rw [hai, mul_inv_rev, hbi, hai, ← mul_assoc, ha, one_mul]
  have h₂ : a * (a * b) ^ m * a⁻¹ = (a * b) ^ (-m) := by
    rw [← conj_zpow, h₁, inv_zpow']
  rw [← h₂, inv_mul_cancel_right]

/-- Multiplying an element of the dihedral group on the right by `a` or `b` changes its parity. -/
theorem exists_dih_mul (ha : a * a = 1) (hb : b * b = 1) (p : Bool) (k : ℤ) {c : Equiv.Perm X}
    (hc : c = a ∨ c = b) : ∃ k', dih a b p k * c = dih a b (!p) k' := by
  have hb' : b = a * (a * b) := by rw [← mul_assoc, ha, one_mul]
  have key := mul_zpow_eq ha hb
  rcases hc with hc | hc <;> rw [hc] <;> cases p
  · refine ⟨-k, ?_⟩
    simp only [dih, Bool.cond_false, Bool.not_false, Bool.cond_true]
    rw [key, neg_neg]
  · refine ⟨-k, ?_⟩
    simp only [dih, Bool.cond_true, Bool.not_true, Bool.cond_false]
    rw [key, mul_assoc, ha, mul_one]
  · refine ⟨-k + 1, ?_⟩
    simp only [dih, Bool.cond_false, Bool.not_false, Bool.cond_true]
    rw [zpow_add_one, ← mul_assoc, key, neg_neg, mul_assoc, ← hb']
  · refine ⟨-k + 1, ?_⟩
    simp only [dih, Bool.cond_true, Bool.not_true, Bool.cond_false]
    rw [zpow_add_one, key, mul_assoc]

/-- An odd element `a (ab)ᵏ` of the dihedral group has no fixed point when `a` and `b` have none:
it is conjugate to `a` or to `b`. -/
theorem dih_true_apply_ne (ha : a * a = 1) (hb : b * b = 1) (ha' : ∀ x, a x ≠ x)
    (hb' : ∀ x, b x ≠ x) (k : ℤ) (x : X) : dih a b true k x ≠ x := by
  have key := mul_zpow_eq ha hb
  have hb₁ : b = a * (a * b) := by rw [← mul_assoc, ha, one_mul]
  have conj : ∀ (n : ℤ) (c : Equiv.Perm X), (∀ y, c y ≠ y) →
      ((a * b) ^ (-n) * c * (a * b) ^ n) x ≠ x := by
    intro n c hc hx
    simp only [Equiv.Perm.mul_apply] at hx
    have h := congrArg ((a * b) ^ n) hx
    rw [zpow_neg, Equiv.Perm.inv_def, Equiv.apply_symm_apply] at h
    exact hc _ h
  obtain ⟨n, rfl | rfl⟩ := Int.even_or_odd' k
  · have h : a * (a * b) ^ (2 * n) = (a * b) ^ (-n) * a * (a * b) ^ n := by
      rw [two_mul, zpow_add, ← mul_assoc, key]
    simp only [dih, Bool.cond_true]
    rw [h]
    exact conj n a ha'
  · have hr : (a * b) ^ (2 * n + 1) = (a * b) ^ n * ((a * b) * (a * b) ^ n) := by
      rw [← zpow_one_add, ← zpow_add]
      congr 1
      omega
    have h : a * (a * b) ^ (2 * n + 1) = (a * b) ^ (-n) * b * (a * b) ^ n := by
      rw [hr, ← mul_assoc, key, ← mul_assoc, mul_assoc ((a * b) ^ (-n)) a (a * b), ← hb₁]
    simp only [dih, Bool.cond_true]
    rw [h]
    exact conj n b hb'

/-- The two generators as a family indexed by `Bool`: `false ↦ a`, `true ↦ b`. -/
def pair (a b : Equiv.Perm X) : Bool → X → X := fun i => cond i b a

/-- Every walk of the flag graph of `a`, `b` from `u` to `v` with sign parity `p` is
`v = dih a b p k u` for some `k`. -/
theorem exists_dih_of_walk (ha : a * a = 1) (hb : b * b = 1) {u v : X} {p : Bool}
    (h : (flagGraph (pair a b)).WalkParity u v p) : ∃ k, v = dih a b p k u := by
  induction h with
  | nil v => exact ⟨0, by simp [dih]⟩
  | @cons u v w p hadj _ ih =>
    obtain ⟨k, rfl⟩ := ih
    have hstep : ∃ c : Equiv.Perm X, (c = a ∨ c = b) ∧ v = c u := by
      obtain ⟨i, h | h⟩ := hadj
      · cases i
        · exact ⟨a, Or.inl rfl, h⟩
        · exact ⟨b, Or.inr rfl, h⟩
      · cases i
        · refine ⟨a, Or.inl rfl, ?_⟩
          rw [h]
          change v = a (a v)
          rw [← Equiv.Perm.mul_apply, ha, Equiv.Perm.one_apply]
        · refine ⟨b, Or.inr rfl, ?_⟩
          rw [h]
          change v = b (b v)
          rw [← Equiv.Perm.mul_apply, hb, Equiv.Perm.one_apply]
    obtain ⟨c, hc, rfl⟩ := hstep
    obtain ⟨k', hk'⟩ := exists_dih_mul ha hb p k hc
    refine ⟨k', ?_⟩
    change dih a b p k (c u) = dih a b (true ^^ p) k' u
    rw [Bool.true_xor, ← hk', Equiv.Perm.mul_apply]

/-- Two fixed-point-free involutions: their flag graph has an orientation. -/
theorem exists_isOrientation_of_involutions (ha : a * a = 1) (hb : b * b = 1)
    (ha' : ∀ x, a x ≠ x) (hb' : ∀ x, b x ≠ x) : ∃ f, IsOrientation (pair a b) f := by
  have hbal : (flagGraph (pair a b)).Balanced := by
    intro v p hw
    cases p
    · rfl
    · obtain ⟨k, hk⟩ := exists_dih_of_walk ha hb hw
      exact absurd hk.symm (dih_true_apply_ne ha hb ha' hb' k v)
  obtain ⟨f, hf⟩ := (balancedIffPartition _).1 hbal
  exact ⟨f, isBalancedPartition_flagGraph_iff.1 hf⟩

end Dihedral

end Grothendieck.Folder76Orientations
