/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import TauCeti.GroupTheory.SurfaceGroup.Basic
import Grothendieck.Attr
import Grothendieck.GroupTheory.Folder140_2Orders
import TauCeti.GroupTheory.SurfaceGroup.LowGenus

/-!
# Folder 140-2, page 214: the group `π₁(U_{g,ν})` is non-abelian iff `2g + ν ≥ 3`

Page 214 of folder 140-2 (*La Longue Marche à travers la théorie de Galois*, part I) states a
« Théorème bien connu »: for `(g, ν) ∈ ℕ × ℕ`, the conditions a) `2g + ν ≥ 3`, that is `(g, ν)` is
not one of `(1, 0)`, `(0, 0)`, `(0, 1)`, `(0, 2)`; b) `π₁(U_{g,ν})` is non-abelian; c) `A°_{g,ν}` is
simply connected; d) `A°_{g,ν}` is contractible and `(g, ν) ≠ (0, 1)`, are equivalent; it gives no
proof. Here
`U_{g,ν}` is a compact orientable surface of genus `g` with `ν` points removed. The page was read
on the Montpellier facsimile; the page number is ours (the archivists').

The equivalence a) ⇔ b) is proved for the group given by the classical presentation

`⟨a₁, b₁, …, a_g, b_g, p₁, …, p_ν ∣ [a₁, b₁] ⋯ [a_g, b_g] p₁ ⋯ p_ν = 1⟩`,

which is Tau Ceti's `SurfaceGroup.Orientable g ν`. That `π₁(U_{g,ν})` has this presentation is
**not** proved here: the theorem is about the presented group, not about the surface.

## Main results

* `nonabelian_iff`: the presented group is non-abelian iff `2g + ν ≥ 3`;
* `abelian_iff`: it is abelian iff `(g, ν)` is one of the four exceptional pairs of the page.

In the four exceptional cases the group is trivial, trivial, `ℤ` or `ℤ²` (Tau Ceti's
`SurfaceGroup.LowGenus`). In the others, a homomorphism onto the values `x`, `y` in any group is
written down: `a₁, b₁, a₂, b₂ ↦ x, y, y, x` when `g ≥ 2`; `a₁, b₁, p₁ ↦ x, y, [x, y]⁻¹` when
`g, ν ≥ 1`; `p₁, p₂, p₃ ↦ x, y, (xy)⁻¹` when `g = 0`, `ν ≥ 3`; the other generators go to 1.

## References

* A. Grothendieck, cote 140-2, p. 214; located via KokunoYumeto/grothendieck-longue-marche,
  edition 18, `140-2_scan215`; `docs/review/folder-140-inventory.md`
* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 1.2
-/

public section

namespace Grothendieck.Folder140_2

open TauCeti.SurfaceGroup

/-- If `2g + ν ≥ 3`, any two elements `x`, `y` of any group are both images, by one homomorphism,
of elements of the group `⟨aᵢ, bᵢ, pⱼ ∣ [a₁, b₁] ⋯ [a_g, b_g] p₁ ⋯ p_ν = 1⟩`. -/
theorem exists_hom_of_three_le {G : Type*} [Group G] (x y : G) {g ν : ℕ} (h : 3 ≤ 2 * g + ν) :
    ∃ (f : Orientable g ν →* G) (u v : Orientable g ν), f u = x ∧ f v = y := by
  match g, ν, h with
  | 0, 0, h | 0, 1, h | 0, 2, h | 1, 0, h => exact absurd h (by decide)
  | 0, ν + 3, _ =>
    refine ⟨Orientable.lift Fin.elim0 Fin.elim0 (Fin.cons x (Fin.cons y (Fin.cons (x * y)⁻¹ 1)))
      ?_, Orientable.peripheral 0 (ν + 3) 0, Orientable.peripheral 0 (ν + 3) 1, ?_, ?_⟩
    · simp [orientableWord_def, List.ofFn_succ, Pi.one_def, List.ofFn_const]
    · rw [Orientable.lift_peripheral]
      rfl
    · rw [Orientable.lift_peripheral]
      rfl
  | g + 1, ν + 1, _ =>
    refine ⟨Orientable.lift (Fin.cons x 1) (Fin.cons y 1) (Fin.cons (x⁻¹ * y⁻¹ * x * y)⁻¹ 1)
      ?_, Orientable.a (g + 1) (ν + 1) 0, Orientable.b (g + 1) (ν + 1) 0, ?_, ?_⟩
    · simp [orientableWord_def, List.ofFn_succ, Pi.one_def, List.ofFn_const, mul_assoc]
    · rw [Orientable.lift_a]
      rfl
    · rw [Orientable.lift_b]
      rfl
  | g + 2, 0, _ =>
    refine ⟨Orientable.lift (Fin.cons x (Fin.cons y 1)) (Fin.cons y (Fin.cons x 1)) Fin.elim0
      ?_, Orientable.a (g + 2) 0 0, Orientable.b (g + 2) 0 0, ?_, ?_⟩
    · simp [orientableWord_def, List.ofFn_succ, Pi.one_def, List.ofFn_const, mul_assoc]
    · rw [Orientable.lift_a]
      rfl
    · rw [Orientable.lift_b]
      rfl

/-- In the four exceptional cases `(1, 0)`, `(0, 0)`, `(0, 1)`, `(0, 2)` of page 214 the presented
group is abelian. -/
theorem commute_of_exceptional {g ν : ℕ} (h : 2 * g + ν < 3) (u v : Orientable g ν) :
    u * v = v * u := by
  match g, ν, h with
  | 0, ν + 3, h => omega
  | g + 1, ν + 1, h => omega
  | g + 2, 0, h => omega
  | 0, 0, _ => exact Subsingleton.elim _ _
  | 0, 1, _ => exact Subsingleton.elim _ _
  | 0, 2, _ =>
    let e : Orientable 0 2 ≃* FreeGroup (Fin 1) := (Orientable.genusZeroBasis 1).repr
    have key (w : FreeGroup (Fin 1)) : w ∈ Subgroup.zpowers (FreeGroup.of 0) := by
      have h : Subgroup.closure (Set.range (FreeGroup.of : Fin 1 → _)) = ⊤ :=
        FreeGroup.closure_range_of _
      rw [Set.range_unique, ← Subgroup.zpowers_eq_closure] at h
      exact h ▸ Subgroup.mem_top w
    obtain ⟨i, hi⟩ := key (e u)
    obtain ⟨j, hj⟩ := key (e v)
    apply e.injective
    rw [map_mul, map_mul, ← hi, ← hj]
    exact ((Commute.refl _).zpow_zpow i j).eq
  | 1, 0, _ =>
    apply Orientable.torusEquiv.injective
    rw [map_mul, map_mul, mul_comm]

/-- Page 214, a) ⇔ b), for the group `⟨aᵢ, bᵢ, pⱼ ∣ [a₁, b₁] ⋯ [a_g, b_g] p₁ ⋯ p_ν = 1⟩` of the
classical presentation of `π₁(U_{g,ν})`: it is non-abelian iff `2g + ν ≥ 3`. That this is the
fundamental group of the surface is not proved. -/
@[montpellier "140-2, 214"]
theorem nonabelian_iff (g ν : ℕ) :
    (∃ u v : Orientable g ν, u * v ≠ v * u) ↔ 3 ≤ 2 * g + ν := by
  constructor
  · rintro ⟨u, v, huv⟩
    by_contra h
    exact huv (commute_of_exceptional (not_le.1 h) u v)
  · intro h
    obtain ⟨f, u, v, hu, hv⟩ := exists_hom_of_three_le (Equiv.swap (0 : Fin 3) 1) (Equiv.swap 1 2) h
    refine ⟨u, v, fun e => ?_⟩
    have := congrArg f e
    rw [map_mul, map_mul, hu, hv] at this
    exact absurd this (by decide)

/-- Page 214, a) ⇔ b), in the other form of a): the presented group is abelian iff `(g, ν)` is one
of the four exceptional pairs. -/
@[montpellier "140-2, 214"]
theorem abelian_iff (g ν : ℕ) : (∀ u v : Orientable g ν, u * v = v * u) ↔
    (g, ν) = (1, 0) ∨ (g, ν) = (0, 0) ∨ (g, ν) = (0, 1) ∨ (g, ν) = (0, 2) := by
  have h := (nonabelian_iff g ν).trans (two_g_add_nu_iff g ν)
  rw [← not_iff_not]
  push Not
  exact h

end Grothendieck.Folder140_2
