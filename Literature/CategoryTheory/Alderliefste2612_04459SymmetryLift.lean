/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib

/-!
# Alderliefste, hexagon:2612.04459: no lift to `ℤ/4` of a representation of `(ℤ/2)³`

Alderliefste (AI-produced research programme; not checked by a human), hexagon:2612.04459,
version 2 (19 December 2026, https://hexagonmath.org/2612.04459v2), *A locally
realizable Picard symmetry on the projective line in characteristic two has a nonzero global
obstruction*, is the published form of the machine notes HUA-Q04 and HUA-Q10. Its counterexample
differs from the one formalised here: a homomorphism from a finite locally free group of rank
eight to `𝔾_a` on the big fppf site of `ℙ¹_{𝔽₂}`, realised Zariski locally as the symmetry of a
Picard stack, with nonzero transgression in global `Ext³` (Theorem `sym` characterises the
realisable symmetries over affine bases). This file follows the machine note HUA-Q10, Lemma 3.5,
and none of its statements is a statement of version 2.

The problem « Realising the symmetry invariant of a Picard stack » of the edition's list of open
problems comes from Grothendieck's letter to Deligne of 27 August 1974 (Folder 134-1, p. 5): for
abelian sheaves `M`, `N` on a topos, is every homomorphism `M → ₂N` the symmetry invariant of a
Picard stack pinned by `M` and `N`? The machine note HUA-Q10 (KokunoYumeto/
grothendieck-montpellier-archive, `research/hua_open_problems/HUA-Q10`, 18 December 2026;
AI-produced, checked by no person) answers it in the negative. Its Corollary 2.5 (p. 8): if `M`
is a sheaf of `𝔽₂`-vector spaces and `id_M` is the symmetry invariant of a Picard stack pinned
by `M` and `M`, then `M` has a flat `ℤ/4`-lift, an extension `0 → M → E → M → 0` with
`2_E = ι ∘ π`. One of its counterexamples (Theorem 3.6, p. 11) is the topos `BG` of `G`-sets for
`G = (ℤ/2)³`, with `M = 𝔽₂⁴` on which the generators act by
`g_k = [[I, A_k], [0, I]]`, the `A_k` spanning the symmetric `2 × 2` matrices over `𝔽₂`. A flat
`ℤ/4`-lift `E` is free of rank `4` over `ℤ/4`; a basis lifting the standard basis of `𝔽₂⁴`
turns the action of `G` on `E` into pairwise commuting involutions `M_k ∈ M₄(ℤ/4)` reducing to
the `g_k`. Lemma 3.5 of the note (pp. 10–11) says there are none. This file proves that lemma.
The step from a Picard stack to `E` (the note's Theorem 2.4 and Corollary 2.5) is not
formalised.

## The proof

Write `M_k = Ĝ_k + 2X_k` with `Ĝ_k` the lift of `g_k` with entries in `{0, 1}`. Modulo `4`, the
relations `M_k² = 1` and `M_i M_j = M_j M_i` become an affine linear system over `𝔽₂` in the
entries of the `X_k`. The note extracts five of its equations: the entries `(0, 2)` of `M₁²` and
`(1, 3)` of `M₃²`, the entry `(1, 3)` of `M₁M₂ = M₂M₁`, and the entries `(0, 3)` and `(1, 2)` of
`M₁M₃ = M₃M₁` (rows and columns numbered from `0`). Their sum is `0 = 1`. In `ℤ/4`: the sum of
the five equations, with `m = 1 + 2x` or `m = 2x` substituted for each of the 31 entries they
involve (by the parity of that entry of `g_k`), reads `2 = 0`. The proof checks exactly this
certificate with `linear_combination` and `reduce_mod_char`; no search over the `4⁴⁸` triples of
matrices is involved. The certificate uses only `M₁² = 1`, `M₃² = 1`, `M₁M₂ = M₂M₁`,
`M₁M₃ = M₃M₁` and the reduction of `M₂`.

## Main results

* `no_lift_of_four_relations`: no `M₁, M₂, M₃ ∈ M₄(ℤ/4)` reducing to `g₁, g₂, g₃` satisfy
  `M₁² = 1`, `M₃² = 1`, `M₁M₂ = M₂M₁` and `M₁M₃ = M₃M₁`;
* `no_commuting_involutive_lift`: the note's Lemma 3.5, no lifts of the `g_k` that are pairwise
  commuting involutions;
* `no_hom_lift`: no monoid homomorphism `(ℤ/2)³ → M₄(ℤ/4)` sends the standard generators to
  lifts of the `g_k`, that is, the representation does not lift to `GL₄(ℤ/4)`;
* `pair₁₂_lift`, `pair₁₃_lift`, `pair₂₃_lift`: any two of the `g_k` do have lifts that are
  commuting involutions (block-diagonal corrections, found by solving the system by machine).
  The obstruction needs the whole group `(ℤ/2)³`, as the note says (§ 4, checked there by a
  script).

## Not formalised

* Picard stacks, their symmetry invariant, and the passage from a Picard stack realising `id_M`
  to a flat `ℤ/4`-lift (the note's Theorem 2.4 and Corollary 2.5): neither Mathlib nor the
  repository has stacks on a topos. So Theorem 3.6 of the note itself is not stated here.
* The other counterexamples of the note (the three-object presheaf topos, `𝐆_a` over affine
  `𝔽₂`-bases, the manifold with fundamental group `(ℤ/2)³`).

## References

* A. Grothendieck, Folder 134-1, p. 5, letter to Deligne, 27 August 1974
* HUA-Q10, *Not every homomorphism to two-torsion is the symmetry invariant of a Picard stack: a
  negative answer to a question of Grothendieck*, by Gemini 4 Neon (machine note, AI-produced,
  checked by no person), Corollary 2.5, Lemma 3.5, Theorem 3.6
* Alderliefste, hexagon:2612.04459v2 (AI-produced, checked by no person), the published form of
  the note, with a different counterexample (Theorem `sym`)
-/

@[expose] public section

namespace Literature.Alderliefste2612_04459

/-- Reduction modulo `2`, `ℤ/4 → ℤ/2`. -/
def reduceMod2 : ZMod 4 →+* ZMod 2 := ZMod.castHom (by norm_num) (ZMod 2)

/-- `g₁ = [[I, A₁], [0, I]]` with `A₁ = [[1, 0], [0, 0]]`. -/
def g₁ : Matrix (Fin 4) (Fin 4) (ZMod 2) := !![1, 0, 1, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]

/-- `g₂ = [[I, A₂], [0, I]]` with `A₂ = [[0, 0], [0, 1]]`. -/
def g₂ : Matrix (Fin 4) (Fin 4) (ZMod 2) := !![1, 0, 0, 0; 0, 1, 0, 1; 0, 0, 1, 0; 0, 0, 0, 1]

/-- `g₃ = [[I, A₃], [0, I]]` with `A₃ = [[0, 1], [1, 0]]`. -/
def g₃ : Matrix (Fin 4) (Fin 4) (ZMod 2) := !![1, 0, 0, 1; 0, 1, 1, 0; 0, 0, 1, 0; 0, 0, 0, 1]

/-- The three generators `g₁, g₂, g₃` of the action of `(ℤ/2)³` on `𝔽₂⁴`. -/
def g : Fin 3 → Matrix (Fin 4) (Fin 4) (ZMod 2) := ![g₁, g₂, g₃]

/-- An element of `ℤ/4` that is even modulo `2` is `2x`. -/
lemma even_lift (a : ZMod 4) (h : reduceMod2 a = 0) : ∃ x : ZMod 4, a = 2 * x := by
  revert a h; decide

/-- An element of `ℤ/4` that is odd modulo `2` is `1 + 2x`. -/
lemma odd_lift (a : ZMod 4) (h : reduceMod2 a = 1) : ∃ x : ZMod 4, a = 1 + 2 * x := by
  revert a h; decide

/-- Four of the relations already have no solution: no lifts `M₁, M₂, M₃ ∈ M₄(ℤ/4)` of
`g₁, g₂, g₃` satisfy `M₁² = 1`, `M₃² = 1`, `M₁M₂ = M₂M₁` and `M₁M₃ = M₃M₁`. The proof sums five
entries of these relations, the certificate of HUA-Q10, Lemma 3.5. -/
theorem no_lift_of_four_relations (M₁ M₂ M₃ : Matrix (Fin 4) (Fin 4) (ZMod 4))
    (h₁ : M₁.map reduceMod2 = g₁) (h₂ : M₂.map reduceMod2 = g₂) (h₃ : M₃.map reduceMod2 = g₃)
    (hsq₁ : M₁ * M₁ = 1) (hsq₃ : M₃ * M₃ = 1)
    (hc₁₂ : M₁ * M₂ = M₂ * M₁) (hc₁₃ : M₁ * M₃ = M₃ * M₁) : False := by
  have e1 : M₁ 0 0 * M₁ 0 2 + M₁ 0 1 * M₁ 1 2 + M₁ 0 2 * M₁ 2 2 + M₁ 0 3 * M₁ 3 2 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_four] using congrFun (congrFun hsq₁ 0) 2
  have e2 : M₃ 1 0 * M₃ 0 3 + M₃ 1 1 * M₃ 1 3 + M₃ 1 2 * M₃ 2 3 + M₃ 1 3 * M₃ 3 3 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_four] using congrFun (congrFun hsq₃ 1) 3
  have e3 : M₁ 1 0 * M₂ 0 3 + M₁ 1 1 * M₂ 1 3 + M₁ 1 2 * M₂ 2 3 + M₁ 1 3 * M₂ 3 3 =
      M₂ 1 0 * M₁ 0 3 + M₂ 1 1 * M₁ 1 3 + M₂ 1 2 * M₁ 2 3 + M₂ 1 3 * M₁ 3 3 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_four] using congrFun (congrFun hc₁₂ 1) 3
  have e4 : M₁ 0 0 * M₃ 0 3 + M₁ 0 1 * M₃ 1 3 + M₁ 0 2 * M₃ 2 3 + M₁ 0 3 * M₃ 3 3 =
      M₃ 0 0 * M₁ 0 3 + M₃ 0 1 * M₁ 1 3 + M₃ 0 2 * M₁ 2 3 + M₃ 0 3 * M₁ 3 3 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_four] using congrFun (congrFun hc₁₃ 0) 3
  have e5 : M₁ 1 0 * M₃ 0 2 + M₁ 1 1 * M₃ 1 2 + M₁ 1 2 * M₃ 2 2 + M₁ 1 3 * M₃ 3 2 =
      M₃ 1 0 * M₁ 0 2 + M₃ 1 1 * M₁ 1 2 + M₃ 1 2 * M₁ 2 2 + M₃ 1 3 * M₁ 3 2 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_four] using congrFun (congrFun hc₁₃ 1) 2
  obtain ⟨x100, hx100⟩ := odd_lift _ (by simpa [g₁] using congrFun (congrFun h₁ 0) 0)
  obtain ⟨x101, hx101⟩ := even_lift _ (by simpa [g₁] using congrFun (congrFun h₁ 0) 1)
  obtain ⟨x102, hx102⟩ := odd_lift _ (by simpa [g₁] using congrFun (congrFun h₁ 0) 2)
  obtain ⟨x103, hx103⟩ := even_lift _ (by simpa [g₁] using congrFun (congrFun h₁ 0) 3)
  obtain ⟨x110, hx110⟩ := even_lift _ (by simpa [g₁] using congrFun (congrFun h₁ 1) 0)
  obtain ⟨x111, hx111⟩ := odd_lift _ (by simpa [g₁] using congrFun (congrFun h₁ 1) 1)
  obtain ⟨x112, hx112⟩ := even_lift _ (by simpa [g₁] using congrFun (congrFun h₁ 1) 2)
  obtain ⟨x113, hx113⟩ := even_lift _ (by simpa [g₁] using congrFun (congrFun h₁ 1) 3)
  obtain ⟨x122, hx122⟩ := odd_lift _ (by simpa [g₁] using congrFun (congrFun h₁ 2) 2)
  obtain ⟨x123, hx123⟩ := even_lift _ (by simpa [g₁] using congrFun (congrFun h₁ 2) 3)
  obtain ⟨x132, hx132⟩ := even_lift _ (by simpa [g₁] using congrFun (congrFun h₁ 3) 2)
  obtain ⟨x133, hx133⟩ := odd_lift _ (by simpa [g₁] using congrFun (congrFun h₁ 3) 3)
  obtain ⟨x203, hx203⟩ := even_lift _ (by simpa [g₂] using congrFun (congrFun h₂ 0) 3)
  obtain ⟨x210, hx210⟩ := even_lift _ (by simpa [g₂] using congrFun (congrFun h₂ 1) 0)
  obtain ⟨x211, hx211⟩ := odd_lift _ (by simpa [g₂] using congrFun (congrFun h₂ 1) 1)
  obtain ⟨x212, hx212⟩ := even_lift _ (by simpa [g₂] using congrFun (congrFun h₂ 1) 2)
  obtain ⟨x213, hx213⟩ := odd_lift _ (by simpa [g₂] using congrFun (congrFun h₂ 1) 3)
  obtain ⟨x223, hx223⟩ := even_lift _ (by simpa [g₂] using congrFun (congrFun h₂ 2) 3)
  obtain ⟨x233, hx233⟩ := odd_lift _ (by simpa [g₂] using congrFun (congrFun h₂ 3) 3)
  obtain ⟨x300, hx300⟩ := odd_lift _ (by simpa [g₃] using congrFun (congrFun h₃ 0) 0)
  obtain ⟨x301, hx301⟩ := even_lift _ (by simpa [g₃] using congrFun (congrFun h₃ 0) 1)
  obtain ⟨x302, hx302⟩ := even_lift _ (by simpa [g₃] using congrFun (congrFun h₃ 0) 2)
  obtain ⟨x303, hx303⟩ := odd_lift _ (by simpa [g₃] using congrFun (congrFun h₃ 0) 3)
  obtain ⟨x310, hx310⟩ := even_lift _ (by simpa [g₃] using congrFun (congrFun h₃ 1) 0)
  obtain ⟨x311, hx311⟩ := odd_lift _ (by simpa [g₃] using congrFun (congrFun h₃ 1) 1)
  obtain ⟨x312, hx312⟩ := odd_lift _ (by simpa [g₃] using congrFun (congrFun h₃ 1) 2)
  obtain ⟨x313, hx313⟩ := even_lift _ (by simpa [g₃] using congrFun (congrFun h₃ 1) 3)
  obtain ⟨x322, hx322⟩ := odd_lift _ (by simpa [g₃] using congrFun (congrFun h₃ 2) 2)
  obtain ⟨x323, hx323⟩ := even_lift _ (by simpa [g₃] using congrFun (congrFun h₃ 2) 3)
  obtain ⟨x332, hx332⟩ := even_lift _ (by simpa [g₃] using congrFun (congrFun h₃ 3) 2)
  obtain ⟨x333, hx333⟩ := odd_lift _ (by simpa [g₃] using congrFun (congrFun h₃ 3) 3)
  simp only [hx100, hx101, hx102, hx103, hx110, hx111, hx112, hx113, hx122, hx123, hx132, hx133,
    hx203, hx210, hx211, hx212, hx213, hx223, hx233, hx300, hx301, hx302, hx303, hx310, hx311,
    hx312, hx313, hx322, hx323, hx332, hx333] at e1 e2 e3 e4 e5
  have h2 : (2 : ZMod 4) = 0 := by
    linear_combination (norm := ring_nf) e1 + e2 + e3 + e4 + e5
    reduce_mod_char
  exact absurd h2 (by decide)

/-- HUA-Q10, Lemma 3.5 (AI-produced, checked by no person): the matrices `g₁, g₂, g₃` have no
lifts to `M₄(ℤ/4)` that are pairwise commuting involutions. -/
theorem no_commuting_involutive_lift (M : Fin 3 → Matrix (Fin 4) (Fin 4) (ZMod 4))
    (hred : ∀ k, (M k).map reduceMod2 = g k) (hsq : ∀ k, M k * M k = 1)
    (hcomm : ∀ i j, M i * M j = M j * M i) : False :=
  no_lift_of_four_relations (M 0) (M 1) (M 2) (hred 0) (hred 1) (hred 2) (hsq 0) (hsq 2)
    (hcomm 0 1) (hcomm 0 2)

/-- The representation of `(ℤ/2)³` on `𝔽₂⁴` given by the `g_k` does not lift to `ℤ/4`: no monoid
homomorphism `(ℤ/2)³ → M₄(ℤ/4)` sends the `k`-th standard generator to a lift of `g_k`. Its image
would lie in `GL₄(ℤ/4)`, so this is the form of Lemma 3.5 that Theorem 3.6 of HUA-Q10 uses. -/
theorem no_hom_lift
    (ρ : Multiplicative (Fin 3 → ZMod 2) →* Matrix (Fin 4) (Fin 4) (ZMod 4))
    (hρ : ∀ k, (ρ (Multiplicative.ofAdd (Pi.single k 1))).map reduceMod2 = g k) : False := by
  refine no_commuting_involutive_lift (fun k ↦ ρ (Multiplicative.ofAdd (Pi.single k 1))) hρ
    (fun k ↦ ?_) (fun i j ↦ ?_)
  · rw [← map_mul, ← ofAdd_add, ← Pi.single_add, show (1 : ZMod 2) + 1 = 0 by decide,
      Pi.single_zero, ofAdd_zero, map_one]
  · rw [← map_mul, mul_comm, map_mul]

/-- `g₁` and `g₂` have lifts to `M₄(ℤ/4)` that are commuting involutions. -/
theorem pair₁₂_lift : ∃ M₁ M₂ : Matrix (Fin 4) (Fin 4) (ZMod 4),
    M₁.map reduceMod2 = g₁ ∧ M₂.map reduceMod2 = g₂ ∧ M₁ * M₁ = 1 ∧ M₂ * M₂ = 1 ∧
      M₁ * M₂ = M₂ * M₁ :=
  ⟨!![1, 0, 1, 0; 0, 1, 0, 0; 0, 0, 3, 0; 0, 0, 0, 1],
    !![1, 0, 0, 0; 0, 1, 0, 1; 0, 0, 1, 0; 0, 0, 0, 3], by decide⟩

/-- `g₁` and `g₃` have lifts to `M₄(ℤ/4)` that are commuting involutions. -/
theorem pair₁₃_lift : ∃ M₁ M₃ : Matrix (Fin 4) (Fin 4) (ZMod 4),
    M₁.map reduceMod2 = g₁ ∧ M₃.map reduceMod2 = g₃ ∧ M₁ * M₁ = 1 ∧ M₃ * M₃ = 1 ∧
      M₁ * M₃ = M₃ * M₁ :=
  ⟨!![1, 0, 1, 0; 0, 3, 0, 0; 0, 0, 3, 0; 0, 0, 0, 1],
    !![1, 0, 0, 1; 0, 3, 1, 0; 0, 0, 1, 0; 0, 0, 0, 3], by decide⟩

/-- `g₂` and `g₃` have lifts to `M₄(ℤ/4)` that are commuting involutions. -/
theorem pair₂₃_lift : ∃ M₂ M₃ : Matrix (Fin 4) (Fin 4) (ZMod 4),
    M₂.map reduceMod2 = g₂ ∧ M₃.map reduceMod2 = g₃ ∧ M₂ * M₂ = 1 ∧ M₃ * M₃ = 1 ∧
      M₂ * M₃ = M₃ * M₂ :=
  ⟨!![1, 0, 0, 0; 0, 3, 0, 1; 0, 0, 3, 0; 0, 0, 0, 1],
    !![1, 0, 0, 1; 0, 3, 1, 0; 0, 0, 1, 0; 0, 0, 0, 3], by decide⟩

end Literature.Alderliefste2612_04459
