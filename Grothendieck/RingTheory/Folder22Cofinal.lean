/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.RingTheory.Folder22
public import Mathlib.Order.DirectedInverseSystem
import Grothendieck.Attr

/-!
# Folder 22, Corollaire 3.5 for a strict system with a countable cofinal subsystem

Typescript page 10 of folder 22 (his page 25), as the modernised reading
`transcripts/22/22.modern.tex` gives it:

> **Corollaire 3.5.** Supposons `A` comme en 3.4, par exemple noethérien. Soit
> `P` un `A`-module isomorphe à la limite projective d'un système projectif
> *strict*, admettant un système cofinal dénombrable, de `A`-modules projectifs.
> Alors `P` est un `A`-module plat.

`Folder22.lean` proves this (`corollaire3_5`) for a system indexed by `ℕ` with
surjective transition maps, and leaves out the reading's first step: « Le système
cofinal dénombrable permet de se ramener à un système `(P_n)_{n ∈ ℕ}` ». This file
carries out that step and so proves 3.5 as the page states it.

A projective system here is indexed by a directed preorder `I`, with `A`-linear transition
maps `f h : P j → P i` for `h : i ≤ j` satisfying mathlib's `InverseSystem` axioms; *strict*
means every transition map is surjective; its limit is the submodule of `∏ P_i` of compatible
families. A countable cofinal subsystem is a countable set `S ⊆ I` such that every `i` lies
below some element of `S`.

## Main results

* `exists_monotone_cofinal_seq` — a directed preorder with a countable cofinal subset
  (and an element) has an increasing cofinal sequence `u : ℕ → I`.
* `corollaire3_5_cofinal` — Corollaire 3.5 as stated: if every finitely generated `A`-module
  is finitely presented, the limit of a strict projective system of projective `A`-modules
  over a directed index set with a countable cofinal subset is flat.
* `corollaire3_5_of_linearEquiv` — the same for a module isomorphic to that limit.

## Implementation notes

The reduction is the standard one: restricting along an increasing cofinal sequence `u` gives
a linear bijection `lim_I P ≃ lim_n P_{u n}`, whose inverse sends `(y_n)` to the family
`i ↦ f(y_n)` for any `n` with `i ≤ u n` (independent of `n`); the system `(P_{u n})` is strict
and indexed by `ℕ`, so `corollaire3_5` applies. An empty index set gives the zero module, which
is flat.

## Not formalised

Nothing of the statement of 3.5 is left out. The reading's other open points are listed in
`Folder22.lean`.

## References

* A. Grothendieck, folder 22, typescript page 10 (his page 25) (reading
  `transcripts/22/22.modern.tex`)
-/

@[expose] public section

namespace Grothendieck.Folder22

universe u

variable {A : Type u} [CommRing A]

section Cofinal

/-- A directed preorder with a countable cofinal subset and an element has an increasing
cofinal sequence. -/
theorem exists_monotone_cofinal_seq {I : Type*} [Preorder I] [IsDirected I (· ≤ ·)]
    [Nonempty I] {S : Set I} (hS : S.Countable) (hcof : ∀ i, ∃ s ∈ S, i ≤ s) :
    ∃ v : ℕ → I, Monotone v ∧ ∀ i, ∃ n, i ≤ v n := by
  obtain ⟨s, hs, -⟩ := hcof (Classical.arbitrary I)
  obtain ⟨e, rfl⟩ := hS.exists_eq_range ⟨s, hs⟩
  let v : ℕ → I := fun n => Nat.rec (motive := fun _ => I) (e 0)
    (fun n vn => Classical.choose (directed_of (· ≤ ·) vn (e (n + 1)))) n
  have hv : ∀ n, v n ≤ v (n + 1) ∧ e (n + 1) ≤ v (n + 1) := fun n =>
    Classical.choose_spec (directed_of (· ≤ ·) (v n) (e (n + 1)))
  have he : ∀ n, e n ≤ v n := fun n => by
    cases n with
    | zero => exact le_rfl
    | succ n => exact (hv n).2
  refine ⟨v, monotone_nat_of_le_succ fun n => (hv n).1, fun i => ?_⟩
  obtain ⟨_, ⟨m, rfl⟩, hm⟩ := hcof i
  exact ⟨m, hm.trans (he m)⟩

variable {I : Type*} [Preorder I] (P : I → Type*) [∀ i, AddCommGroup (P i)]
  [∀ i, Module A (P i)] (f : ∀ ⦃i j : I⦄, i ≤ j → P j →ₗ[A] P i)

/-- The projective limit of a projective system `(P_i, f)` indexed by a preorder: the
compatible families, as a submodule of the product. -/
def limiteDirigee : Submodule A (∀ i, P i) where
  carrier := {x | ∀ ⦃i j : I⦄ (h : i ≤ j), f h (x j) = x i}
  add_mem' hx hy i j h := by simp [hx h, hy h]
  zero_mem' i j h := by simp
  smul_mem' c x hx i j h := by simp [hx h]

/-- **Corollaire 3.5**, as the page states it. Suppose every finitely generated `A`-module is
finitely presented (for instance `A` Noetherian). Let `(P_i, f)` be a projective system of
projective `A`-modules over a directed preorder `I`, strict (every transition map is
surjective), and admitting a countable cofinal subsystem. Then its projective limit is a flat
`A`-module. -/
@[montpellier "22, 25"]
theorem corollaire3_5_cofinal (hA : Hypothese A) [IsDirected I (· ≤ ·)]
    (hf : InverseSystem fun _ _ h => ⇑(f h)) [∀ i, Module.Projective A (P i)]
    (hsurj : ∀ ⦃i j : I⦄ (h : i ≤ j), Function.Surjective (f h))
    {S : Set I} (hS : S.Countable) (hcof : ∀ i, ∃ s ∈ S, i ≤ s) :
    Module.Flat A (limiteDirigee P f) := by
  rcases isEmpty_or_nonempty I with hI | hI
  · have : Subsingleton (limiteDirigee P f) :=
      ⟨fun x y => Subtype.ext (funext fun i => isEmptyElim i)⟩
    infer_instance
  obtain ⟨v, hv, hvc⟩ := exists_monotone_cofinal_seq hS hcof
  let π : ∀ n, P (v (n + 1)) →ₗ[A] P (v n) := fun n => f (hv n.le_succ)
  have hflat := corollaire3_5 (fun n => P (v n)) π hA fun n => hsurj _
  -- Restriction to the sequence.
  let Ψ : limiteDirigee P f →ₗ[A] limite (fun n => P (v n)) π :=
    LinearMap.codRestrict _ ((LinearMap.pi fun n => LinearMap.proj (v n)) ∘ₗ
      (limiteDirigee P f).subtype) fun x n => x.prop _
  have hΨ : Function.Bijective Ψ := by
    constructor
    · intro x x' hxx'
      apply Subtype.ext
      funext i
      obtain ⟨n, hn⟩ := hvc i
      have h : x.val (v n) = x'.val (v n) := congrFun (congrArg Subtype.val hxx') n
      rw [← x.prop hn, ← x'.prop hn, h]
    · intro y
      -- Compatibility of `y` along `n ≤ m`.
      have hy : ∀ n m (h : n ≤ m), f (hv h) (y.val m) = y.val n := by
        intro n m h
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
        induction k with
        | zero => exact hf.map_self _
        | succ k ih =>
          have h1 : y.val (n + k) = f (hv (n + k).le_succ) (y.val (n + k + 1)) :=
            (y.prop (n + k)).symm
          rw [← ih (Nat.le_add_right n k), h1, hf.map_map]
          rfl
      choose N hN using hvc
      -- The family `i ↦ f(y_n)` does not depend on `n`.
      have hind : ∀ i n (h : i ≤ v n), f h (y.val n) = f (hN i) (y.val (N i)) := by
        intro i n h
        have h1 := hy n (max n (N i)) (le_max_left _ _)
        have h2 := hy (N i) (max n (N i)) (le_max_right _ _)
        rw [← h1, ← h2, hf.map_map, hf.map_map]
      refine ⟨⟨fun i => f (hN i) (y.val (N i)), fun i j hij => ?_⟩, ?_⟩
      · change f hij (f (hN j) (y.val (N j))) = f (hN i) (y.val (N i))
        rw [hf.map_map, hind]
      · apply Subtype.ext
        funext n
        change f (hN (v n)) (y.val (N (v n))) = y.val n
        rw [← hind (v n) n le_rfl, hf.map_self]
  exact Module.Flat.of_linearEquiv (LinearEquiv.ofBijective Ψ hΨ)

/-- **Corollaire 3.5**, for a module `M` isomorphic to the limit, as on the page. -/
@[montpellier "22, 25"]
theorem corollaire3_5_of_linearEquiv (hA : Hypothese A) [IsDirected I (· ≤ ·)]
    (hf : InverseSystem fun _ _ h => ⇑(f h)) [∀ i, Module.Projective A (P i)]
    (hsurj : ∀ ⦃i j : I⦄ (h : i ≤ j), Function.Surjective (f h))
    {S : Set I} (hS : S.Countable) (hcof : ∀ i, ∃ s ∈ S, i ≤ s)
    {M : Type*} [AddCommGroup M] [Module A M] (e : M ≃ₗ[A] limiteDirigee P f) :
    Module.Flat A M :=
  have := corollaire3_5_cofinal P f hA hf hsurj hS hcof
  Module.Flat.of_linearEquiv e

end Cofinal

end Grothendieck.Folder22
