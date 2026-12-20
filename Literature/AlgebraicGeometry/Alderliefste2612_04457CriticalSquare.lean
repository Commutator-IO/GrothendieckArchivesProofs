/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Module

/-!
# Alderliefste, hexagon:2612.04457: the critical Lefschetz condition on `X × X`

Alderliefste (AI-produced research programme; not checked by a human), hexagon:2612.04457,
version 2 (19 December 2026, https://hexagonmath.org/2612.04457v2), *The Lefschetz
standard conjecture is equivalent to critical surjectivity on algebraic classes of the Segre
square*: Theorem 1 (`main`) and Corollary 3 (`sections`), the chain of Corollary 3.

The edition's complement to the splitting of `Folder16.lean` (`split_even`, `split_odd`,
`split_odd_circular`), not on the pages: no statement below is Grothendieck's, and none carries a
page attribution. The question is Problem 5 of the edition's problems paper
(`docs/problems/article.tex`, `p:lef`, « Splitting the critical Lefschetz condition »), which comes
from Grothendieck's letter of January 1967 (folder 16, p. 49): whether
`C(X) ⇔ C(Y) + A′⁰(X × X) + A″⁰(X × X)`, that is whether the condition `A⁰(Y_T)` on a smooth
hyperplane section `Y_T` of `T = X × X` can be dropped from
`C(Y) + A′⁰(T) + A″⁰(T) + A⁰(Y_T) ⇒ C(X)`.

hexagon:2612.04457v2 (Gemini 4 Neon and GPT-6.3 Astra, coordinated by F. Alderliefste;
AI-produced, checked by no person) answers the other half of the question: `A″⁰` can be dropped.
With `H = a h₁ + b h₂` (`a, b > 0`) on `T`, `j : W ↪ T` a smooth member of `|H|` and `M = j^* H`,
its Corollary 3 reads the critical map `H² : H^{2n-2}(T) → H^{2n+2}(T)` as the composite of three
isomorphisms
`H^{2n-2}(T) –j^*→ H^{2n-2}(W) –M→ H^{2n}(W) –j_*→ H^{2n+2}(T)`,
each preserving algebraic classes; pulling the four spaces of algebraic classes back to the first
group gives a nested chain `S₀ ≤ S₁ ≤ S₂ ≤ S₃`, whose three successive equalities are
`A′⁰(T, W)`, `A⁰(W)`, `A″⁰(T, W)`, and whose end equality `S₃ = S₀` (surjectivity of `H²` on
algebraic classes) is `B(X)` by its Theorem 1. So `B(X) ⇔ A′⁰ ∧ A⁰(W) ∧ A″⁰`, and the last can be
dropped: for `a ≠ b` because `H[Δ_X] = j_* j^* [Δ_X]` already lies in the image of the algebraic
classes of `H^{2n}(W)`; for `a = b` under `B(Y)`, by Kleiman's identity
`H[Λ] = [id + f_* Λ_Y f^*] − [p_X^n]` with `j_* j^* [p_X^n] = 0`. The same argument is the
one-step Kleiman identity of a machine note (KokunoYumeto/grothendieck-montpellier-archive,
`research/hua_open_problems/HUA-Q05`, Theorem 3.1; AI-produced, checked by no person).
`A⁰(W) = A⁰(Y_T)` itself is not dropped, and the paper shows on subspaces of Hodge classes that
formal arguments cannot drop it.

## The abstract setting

As in `Folder16.lean`, cohomology groups are vector spaces and algebraic classes subspaces:
`V₀ = H^{2n-2}(T)`, `V₁ = H^{2n-2}(W)`, `V₂ = H^{2n}(W)`, `V₃ = H^{2n+2}(T)` with subspaces
`a₀, a₁, a₂, a₃` (`Alg^{n-1}(T)`, `Alg^{n-1}(W)`, `Alg^n(W)`, `Alg^{n+1}(T)`), and `res = j^*`,
`M = M ∪ -`, `gys = j_*`. The hypotheses stand for:

* `res`, `M`, `gys` bijective — weak Lefschetz for `j` and Poincaré duality, hard Lefschetz on
  `W`, and their composite `gys ∘ M ∘ res = H²` (the composite is never used, only the three maps);
* `a₀ ≤ a₁.comap res`, `a₁ ≤ a₂.comap M`, `a₂ ≤ a₃.comap gys` — pull-back, cup product with a
  divisor and push-forward carry algebraic classes to algebraic classes;
* `B ↔ Critical …` — Theorem 1 of the paper (`1 ⇔ 2`), a hypothesis;
* for `a ≠ b`: an element `R ∈ V₀` (`R = (H²)⁻¹(H[Δ_X])`) with `gys (M (res R)) = gys e`, `e ∈ a₂`
  (`e = j^*[Δ_X]`), and `R ∈ a₀ → B` (Theorem 1, `3 ⇒ 1`);
* for `a = b`: a fifth space `Vₘ = H^{2n}(T)` with `Hₘ = H : V₀ → Vₘ`, `rₘ = j^* : Vₘ → V₂`,
  `Hₘ' = H : Vₘ → V₃`, the relations `M ∘ j^* = j^* ∘ H` and `j_* ∘ j^* = H`, the class
  `λ = [Λ] ∈ V₀` with `B ↔ λ ∈ a₀` (the definition of `B(X)`), and Kleiman's identity
  `Hₘ λ = u − p` with `u = [id + f_* Λ_Y f^*]` algebraic (this is where `B(Y)` enters) and
  `Hₘ' p = 0` (`H [p_X^n] = 0`, both compositions of `p_X^n` with `L` vanishing).

## Main results

The chain (Corollary 3):

* `chain_mono`: `S₀ ≤ S₁ ≤ S₂ ≤ S₃`;
* `aPrime_iff`, `aW_iff`, `aDoublePrime_iff`, `critical_iff`: the successive equalities are the
  conditions `APrime` (`A′⁰(T, W)`), `AW` (`A⁰(W)`), `ADoublePrime` (`A″⁰(T, W)`), and the end
  equality is `Critical` (`H² Alg^{n-1}(T) = Alg^{n+1}(T)`);
* `critical_iff_three`, `lefschetz_iff_three`: `Critical ⇔ A′⁰ ∧ A⁰(W) ∧ A″⁰`, hence
  `B(X) ⇔ A′⁰ ∧ A⁰(W) ∧ A″⁰` given Theorem 1;
* `mem_of_gysin_mem`, `lefschetz_iff_of_unequal` (`a ≠ b`): `B(X) ⇔ A′⁰ ∧ A⁰(W)`;
* `mem_of_kleiman`, `lefschetz_iff_of_equal` (`a = b`, under `B(Y)` through `u`):
  `B(X) ⇔ A′⁰ ∧ A⁰(W)`.

The arithmetic of Theorem 1, over `ℚ`, on a Lefschetz string `v₀, …, v_{N-1}` (`vᵢ = Lⁱ v`):

* `coeff a b N i = ((N − i)(1 − tⁱ) + i(1 − t^{i−N})) / (N(a + b))`, `t = −b/a` (formula (2));
  `coeff_zero`, `coeff_self`, `coeff_rec`: `c₀ = c_N = 0` and
  `a² c_{i+1} + 2ab cᵢ + b² c_{i−1} = a + b` (formula (1));
* `rec_unique`, `coeff_unique`: (1) with `c₀ = c_N = 0` has no other solution (the paper's
  « uniqueness on full cohomology », on one string);
* `string_identity`: on a string, an operator `R vᵢ = cᵢ vᵢ₋₁` with (1) satisfies
  `a² R L² + 2ab L R L + b² L² R = (a + b) L`, the operator form of `H² [R] = H [Δ_X]`;
* `coeff_swap`: exchanging `a` and `b` sends `cᵢ` to `c_{N−i}` (the transposed kernel);
* `coeff_ne_zero_or` (`a ≠ b`, `a, b > 0`): `cᵢ` and `c_{N−i}` never vanish together for
  `0 < i < N`; with `sub_one_mul_lt`, the weighted mean inequality used for `N`, `i` even;
* `coeff_one_one_even`, `coeff_one_one_pos` (`a = b = 1`): `cᵢ = 1` at odd and `0` at even
  positions for `N` even, `cᵢ > 0` inside for `N` odd;
* `scoeff N i = (−1)ⁱ (i(N − i)/4 + ((−1)ⁱ − 1)/8)`: `scoeff_zero`, `scoeff_self`, `scoeff_rec`
  (formula (3), `d_{i−1} + 2dᵢ + d_{i+1} = c_{i+1}`), `scoeff_pos` (`dᵢ > 0` at even interior
  positions);
* `exists_combination_ne_zero`, `exists_eval_eq_inv`, `aeval_mul_eq_lowering`, `lowering_mem`:
  the end of the proof of Theorem 1 — a rational combination `U` of the two kernels with all
  interior coefficients nonzero, a polynomial `P` with `P(u) = 1/u` at them, and `P(UL) U = Λ` on
  every string, so `Λ` lies in any subalgebra containing `U` and `L`.

## Not formalised

All the geometry: Weil cohomology, the cycle map, hyperplane sections, weak and hard Lefschetz,
the projection formula. Theorem 1 itself (`B(X) ⇔` critical surjectivity) is a hypothesis in the
chain; its arithmetic and its last step are proved, but not the passage between them: Künneth and
Poincaré duality identifying classes on `T` with operators, the action `H [U] = [a U L + b L U]`,
the primitive decomposition into strings, the identification of the transpose (swap of the
factors) with the kernel for `(b, a)`, the existence of `S` and its uniqueness on full cohomology
(the determinant `N` of the tridiagonal matrix is replaced by `rec_unique`), and the rescaling to
`a = b = 1`. Product stability of `B`, independence of the polarisation and `B ⇒ A` (Kleiman's
theorems, used for `1 ⇒ 2`). Kleiman's identity `H[Λ] = [id + f_* Λ_Y f^*] − [p_X^n]` and the
algebraicity of `[id + f_* Λ_Y f^*]` under `B(Y)` are hypotheses. The Hodge-class model of the
paper's Theorem 5 (that `A⁰(W)` cannot be dropped by formal arguments) and Corollary 4 (very
general and geometric generic `W`) are not touched. Whether `A⁰(Y_T)` can be dropped for
algebraic cycles stays open.

## References

* hexagon:2612.04457v2, *The Lefschetz standard conjecture is equivalent to critical
  surjectivity on algebraic classes of the Segre square*, Gemini 4 Neon and GPT-6.3 Astra,
  coordinated by F. Alderliefste (AI-produced, checked by no person), Theorem 1 and Corollary 3
* KokunoYumeto/grothendieck-montpellier-archive, `research/hua_open_problems/HUA-Q05`,
  Theorem 3.1 (AI-produced, checked by no person)
* S. Kleiman, *Algebraic cycles and the Weil conjectures*, 1968, Theorem 2.13 and its proof
* A. Grothendieck, Folder 16, p. 49 (the splitting; see `Folder16.lean`)
-/

@[expose] public section

namespace Literature.Alderliefste2612_04457

/-! ## The chain of Corollary 3 -/

section Chain

variable {k V₀ V₁ V₂ V₃ : Type*} [Field k]
  [AddCommGroup V₀] [Module k V₀] [AddCommGroup V₁] [Module k V₁]
  [AddCommGroup V₂] [Module k V₂] [AddCommGroup V₃] [Module k V₃]
  (res : V₀ →ₗ[k] V₁) (M : V₁ →ₗ[k] V₂) (gys : V₂ →ₗ[k] V₃)
  (a₀ : Submodule k V₀) (a₁ : Submodule k V₁) (a₂ : Submodule k V₂) (a₃ : Submodule k V₃)

/-- `A′⁰(T, W)`: `(j^*)⁻¹ Alg^{n-1}(W) = Alg^{n-1}(T)`. -/
def APrime : Prop := a₁.comap res = a₀

/-- `A⁰(W)`: `M Alg^{n-1}(W) = Alg^n(W)`. -/
def AW : Prop := a₁.map M = a₂

/-- `A″⁰(T, W)`: `j_* Alg^n(W) = Alg^{n+1}(T)`. -/
def ADoublePrime : Prop := a₂.map gys = a₃

/-- Critical surjectivity: `H² Alg^{n-1}(T) = Alg^{n+1}(T)`, with `H² = j_* ∘ M ∘ j^*`. -/
def Critical : Prop := a₀.map (gys ∘ₗ M ∘ₗ res) = a₃

variable {res M gys a₀ a₁ a₂ a₃}

/-- The pull-backs of the four spaces of algebraic classes to `H^{2n-2}(T)` are nested. -/
theorem chain_mono (hres : a₀ ≤ a₁.comap res) (hM : a₁ ≤ a₂.comap M)
    (hgys : a₂ ≤ a₃.comap gys) :
    a₀ ≤ a₁.comap res ∧ a₁.comap res ≤ a₂.comap (M ∘ₗ res) ∧
      a₂.comap (M ∘ₗ res) ≤ a₃.comap (gys ∘ₗ M ∘ₗ res) :=
  ⟨hres, fun _ hx => hM hx, fun _ hx => hgys hx⟩

/-- The first step of the chain is `A′⁰(T, W)`. -/
theorem aPrime_iff : APrime res a₀ a₁ ↔ a₁.comap res = a₀ := Iff.rfl

/-- The second step of the chain is `A⁰(W)`. -/
theorem aW_iff (hres : Function.Surjective res) (hM : Function.Bijective M) :
    AW M a₁ a₂ ↔ a₂.comap (M ∘ₗ res) = a₁.comap res := by
  rw [Submodule.comap_comp]
  constructor
  · intro h
    rw [← h, Submodule.comap_map_eq_of_injective hM.injective]
  · intro h
    have h' : a₂.comap M = a₁ := Submodule.comap_injective_of_surjective hres h
    rw [AW, ← h', Submodule.map_comap_eq_of_surjective hM.surjective]

/-- The third step of the chain is `A″⁰(T, W)`. -/
theorem aDoublePrime_iff (hres : Function.Surjective res) (hM : Function.Surjective M)
    (hgys : Function.Bijective gys) :
    ADoublePrime gys a₂ a₃ ↔ a₃.comap (gys ∘ₗ M ∘ₗ res) = a₂.comap (M ∘ₗ res) := by
  have hMr : Function.Surjective (M ∘ₗ res) := by
    rw [LinearMap.coe_comp]
    exact hM.comp hres
  rw [Submodule.comap_comp]
  constructor
  · intro h
    rw [← h, Submodule.comap_map_eq_of_injective hgys.injective]
  · intro h
    have h' : a₃.comap gys = a₂ := Submodule.comap_injective_of_surjective hMr h
    rw [ADoublePrime, ← h', Submodule.map_comap_eq_of_surjective hgys.surjective]

/-- The ends of the chain agree iff `H²` is onto on algebraic classes. -/
theorem critical_iff (hres : Function.Bijective res) (hM : Function.Bijective M)
    (hgys : Function.Bijective gys) :
    Critical res M gys a₀ a₃ ↔ a₃.comap (gys ∘ₗ M ∘ₗ res) = a₀ := by
  have hb : Function.Bijective (gys ∘ₗ M ∘ₗ res) := by
    rw [LinearMap.coe_comp, LinearMap.coe_comp]
    exact hgys.comp (hM.comp hres)
  constructor
  · intro h
    rw [← h, Submodule.comap_map_eq_of_injective hb.injective]
  · intro h
    rw [Critical, ← h, Submodule.map_comap_eq_of_surjective hb.surjective]

/-- Corollary 3, first sentence: critical surjectivity is `A′⁰(T, W) ∧ A⁰(W) ∧ A″⁰(T, W)`. -/
theorem critical_iff_three (hres : Function.Bijective res) (hM : Function.Bijective M)
    (hgys : Function.Bijective gys) (hres' : a₀ ≤ a₁.comap res) (hM' : a₁ ≤ a₂.comap M)
    (hgys' : a₂ ≤ a₃.comap gys) :
    Critical res M gys a₀ a₃ ↔
      APrime res a₀ a₁ ∧ AW M a₁ a₂ ∧ ADoublePrime gys a₂ a₃ := by
  obtain ⟨h₁, h₂, h₃⟩ := chain_mono hres' hM' hgys'
  rw [critical_iff hres hM hgys, aPrime_iff, aW_iff hres.surjective hM,
    aDoublePrime_iff hres.surjective hM.surjective hgys]
  constructor
  · intro h
    refine ⟨le_antisymm ?_ h₁, le_antisymm ?_ h₂, le_antisymm ?_ h₃⟩
    · exact h₂.trans (h₃.trans h.le)
    · exact h₃.trans (h.le.trans h₁)
    · exact h.le.trans (h₁.trans h₂)
  · rintro ⟨e₁, e₂, e₃⟩
    rw [e₃, e₂, e₁]

/-- Corollary 3, first sentence, with Theorem 1 (`B(X) ⇔` critical surjectivity) as the
hypothesis `hB`: `B(X) ⇔ A′⁰(T, W) ∧ A⁰(W) ∧ A″⁰(T, W)`. -/
theorem lefschetz_iff_three {B : Prop} (hB : B ↔ Critical res M gys a₀ a₃)
    (hres : Function.Bijective res) (hM : Function.Bijective M)
    (hgys : Function.Bijective gys) (hres' : a₀ ≤ a₁.comap res) (hM' : a₁ ≤ a₂.comap M)
    (hgys' : a₂ ≤ a₃.comap gys) :
    B ↔ APrime res a₀ a₁ ∧ AW M a₁ a₂ ∧ ADoublePrime gys a₂ a₃ :=
  hB.trans (critical_iff_three hres hM hgys hres' hM' hgys')

/-- `A′⁰(T, W)` and `A⁰(W)` lift to `Alg^{n-1}(T)` any class whose image in `H^{2n}(W)` is
algebraic. -/
theorem mem_of_image_mem (hM : Function.Injective M) (hA' : APrime res a₀ a₁)
    (hW : AW M a₁ a₂) {x : V₀} (hx : M (res x) ∈ a₂) : x ∈ a₀ := by
  rw [← hW] at hx
  obtain ⟨w, hw, hwx⟩ := hx
  rw [← hA']
  change res x ∈ a₁
  rwa [← hM hwx]

/-- Unequal weights: if `H² R = j_* e` with `e` algebraic on `W` (`R = (H²)⁻¹ H[Δ_X]`,
`e = j^*[Δ_X]`), then `A′⁰(T, W)` and `A⁰(W)` make `R` algebraic; `A″⁰` is not used. -/
theorem mem_of_gysin_mem (hM : Function.Injective M) (hgys : Function.Injective gys)
    (hA' : APrime res a₀ a₁) (hW : AW M a₁ a₂) {R : V₀} {e : V₂} (he : e ∈ a₂)
    (hR : gys (M (res R)) = gys e) : R ∈ a₀ :=
  mem_of_image_mem hM hA' hW (hgys hR ▸ he)

/-- Corollary 3 for `a ≠ b`: with Theorem 1 as the hypotheses `hB` (`1 ⇔ 2`) and `hRB` (`3 ⇒ 1`),
`B(X) ⇔ A′⁰(T, W) ∧ A⁰(W)`: the condition `A″⁰(T, W)` can be omitted. -/
theorem lefschetz_iff_of_unequal {B : Prop} (hB : B ↔ Critical res M gys a₀ a₃)
    (hres : Function.Bijective res) (hM : Function.Bijective M)
    (hgys : Function.Bijective gys) (hres' : a₀ ≤ a₁.comap res) (hM' : a₁ ≤ a₂.comap M)
    (hgys' : a₂ ≤ a₃.comap gys) {R : V₀} {e : V₂} (he : e ∈ a₂)
    (hR : gys (M (res R)) = gys e) (hRB : R ∈ a₀ → B) :
    B ↔ APrime res a₀ a₁ ∧ AW M a₁ a₂ := by
  refine ⟨fun h => ?_, fun ⟨hA', hW⟩ => hRB (mem_of_gysin_mem hM.injective hgys.injective
    hA' hW he hR)⟩
  obtain ⟨h₁, h₂, -⟩ := (lefschetz_iff_three hB hres hM hgys hres' hM' hgys').1 h
  exact ⟨h₁, h₂⟩

variable {Vₘ : Type*} [AddCommGroup Vₘ] [Module k Vₘ] {aₘ : Submodule k Vₘ}
  {Hₘ : V₀ →ₗ[k] Vₘ} {rₘ : Vₘ →ₗ[k] V₂} {Hₘ' : Vₘ →ₗ[k] V₃}

/-- Equal weights, through Kleiman's identity `H[Λ] = u − p` in `H^{2n}(T)`: if `u` is algebraic
(`u = [id + f_* Λ_Y f^*]`, under `B(Y)`) and `H p = 0` (`p = [p_X^n]`), then `j^* p = 0`, the class
`M j^* [Λ] = j^* u` is algebraic, and `A′⁰(T, W)`, `A⁰(W)` make `[Λ]` algebraic. -/
theorem mem_of_kleiman (hM : Function.Injective M) (hgys : Function.Injective gys)
    (hA' : APrime res a₀ a₁) (hW : AW M a₁ a₂) (hcomm : ∀ x, M (res x) = rₘ (Hₘ x))
    (hproj : ∀ y, gys (rₘ y) = Hₘ' y) (hrₘ : aₘ ≤ a₂.comap rₘ) {Λ u p : _}
    (hu : u ∈ aₘ) (hK : Hₘ Λ = u - p) (hp : Hₘ' p = 0) : Λ ∈ a₀ := by
  have hp' : rₘ p = 0 := hgys (by rw [hproj, hp, map_zero])
  refine mem_of_image_mem hM hA' hW ?_
  rw [hcomm, hK, map_sub, hp', sub_zero]
  exact hrₘ hu

/-- Corollary 3 for `a = b`: with Theorem 1 as `hB`, the definition of `B(X)` as `hBΛ`, and
Kleiman's identity with `u` algebraic (from `B(Y)`), `B(X) ⇔ A′⁰(T, W) ∧ A⁰(W)`. -/
theorem lefschetz_iff_of_equal {B : Prop} (hB : B ↔ Critical res M gys a₀ a₃)
    (hres : Function.Bijective res) (hM : Function.Bijective M)
    (hgys : Function.Bijective gys) (hres' : a₀ ≤ a₁.comap res) (hM' : a₁ ≤ a₂.comap M)
    (hgys' : a₂ ≤ a₃.comap gys) (hcomm : ∀ x, M (res x) = rₘ (Hₘ x))
    (hproj : ∀ y, gys (rₘ y) = Hₘ' y) (hrₘ : aₘ ≤ a₂.comap rₘ) {Λ : V₀} {u p : Vₘ}
    (hBΛ : B ↔ Λ ∈ a₀) (hu : u ∈ aₘ) (hK : Hₘ Λ = u - p) (hp : Hₘ' p = 0) :
    B ↔ APrime res a₀ a₁ ∧ AW M a₁ a₂ := by
  refine ⟨fun h => ?_, fun ⟨hA', hW⟩ => hBΛ.2 (mem_of_kleiman hM.injective hgys.injective
    hA' hW hcomm hproj hrₘ hu hK hp)⟩
  obtain ⟨h₁, h₂, -⟩ := (lefschetz_iff_three hB hres hM hgys hres' hM' hgys').1 h
  exact ⟨h₁, h₂⟩

end Chain

/-! ## The arithmetic of Theorem 1, over `ℚ` -/

section Coefficients

/-- The coefficient `cᵢ` of `R vᵢ = cᵢ vᵢ₋₁` on a string of length `N`, formula (2), with
`t = −b/a` and `t^{i−N} = tⁱ / t^N`. -/
def coeff (a b : ℚ) (N i : ℕ) : ℚ :=
  (((N : ℚ) - i) * (1 - (-b / a) ^ i) + i * (1 - (-b / a) ^ i / (-b / a) ^ N)) /
    (N * (a + b))

theorem coeff_zero (a b : ℚ) (N : ℕ) : coeff a b N 0 = 0 := by
  simp [coeff]

theorem coeff_self {a b : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) (N : ℕ) : coeff a b N N = 0 := by
  have ht : (-b / a) ^ N ≠ 0 := pow_ne_zero _ (div_ne_zero (neg_ne_zero.2 hb) ha)
  simp [coeff, div_self ht]

/-- Formula (1): `a² c_{i+2} + 2ab c_{i+1} + b² cᵢ = a + b`, for every `i`. -/
theorem coeff_rec {a b : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a + b ≠ 0) {N : ℕ} (hN : N ≠ 0)
    (i : ℕ) :
    a ^ 2 * coeff a b N (i + 2) + 2 * a * b * coeff a b N (i + 1) + b ^ 2 * coeff a b N i =
      a + b := by
  obtain ⟨t, rfl⟩ : ∃ t, b = -(a * t) := ⟨-b / a, by field_simp⟩
  have ht : t ≠ 0 := by rintro rfl; simp at hb
  have e : -(-(a * t)) / a = t := by field_simp
  have hN' : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hN
  have htN : t ^ N ≠ 0 := pow_ne_zero _ ht
  have hD : (N : ℚ) * (a + -(a * t)) ≠ 0 := mul_ne_zero hN' hab
  simp only [coeff, e]
  rw [← mul_div_assoc, ← mul_div_assoc, ← mul_div_assoc, ← add_div, ← add_div, div_eq_iff hD]
  push_cast
  simp only [div_eq_mul_inv]
  ring

/-- The homogeneous form of (1) with `y₀ = y_N = 0` has only the zero solution. -/
theorem rec_unique {a b : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) {N : ℕ} (hN : N ≠ 0) (y : ℕ → ℚ)
    (h0 : y 0 = 0) (hyN : y N = 0)
    (hrec : ∀ i, i + 2 ≤ N → a ^ 2 * y (i + 2) + 2 * a * b * y (i + 1) + b ^ 2 * y i = 0) :
    ∀ i ≤ N, y i = 0 := by
  obtain ⟨t, rfl⟩ : ∃ t, b = -(a * t) := ⟨-b / a, by field_simp⟩
  have ht : t ≠ 0 := by rintro rfl; simp at hb
  set c := y 1 / t with hc
  have key : ∀ i, i + 1 ≤ N → y i = i * t ^ i * c ∧ y (i + 1) = (i + 1) * t ^ (i + 1) * c := by
    intro i
    induction i with
    | zero =>
      intro _
      refine ⟨by simp [h0], ?_⟩
      simp only [hc, zero_add, pow_one, Nat.cast_zero]
      field_simp
    | succ m ih =>
      intro hm
      obtain ⟨h₀, h₁⟩ := ih (by omega)
      refine ⟨by rw [h₁]; push_cast; ring, ?_⟩
      have e := hrec m (by omega)
      have e' : y (m + 2) - 2 * t * y (m + 1) + t ^ 2 * y m = 0 := by
        have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha
        apply mul_left_cancel₀ ha2
        linear_combination e
      rw [(by ring : m + 1 + 1 = m + 2)]
      push_cast
      linear_combination e' + 2 * t * h₁ - t ^ 2 * h₀
  have hc0 : c = 0 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN
    have := (key m le_rfl).2
    rw [hyN] at this
    have hm : ((m : ℚ) + 1) * t ^ (m + 1) ≠ 0 :=
      mul_ne_zero (by positivity) (pow_ne_zero _ ht)
    exact (mul_eq_zero.1 this.symm).resolve_left hm
  intro i hi
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · exact h0
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi0.ne'
    rw [(key m hi).2, hc0, mul_zero]

/-- The coefficients of formula (2) are the only solution of (1) with `c₀ = c_N = 0`. -/
theorem coeff_unique {a b : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a + b ≠ 0) {N : ℕ}
    (hN : N ≠ 0) (x : ℕ → ℚ) (h0 : x 0 = 0) (hxN : x N = 0)
    (hrec : ∀ i, i + 2 ≤ N → a ^ 2 * x (i + 2) + 2 * a * b * x (i + 1) + b ^ 2 * x i = a + b) :
    ∀ i ≤ N, x i = coeff a b N i := by
  intro i hi
  have := rec_unique ha hb hN (fun j => x j - coeff a b N j)
    (by simp [h0, coeff_zero]) (by simp [hxN, coeff_self ha hb])
    (fun j hj => by linear_combination hrec j hj - coeff_rec ha hb hab hN j) i hi
  linear_combination this

/-- On a string `vⱼ` (`L vⱼ = vⱼ₊₁`), an operator `R` lowering by `cⱼ` with (1) satisfies
`a² R L² + 2ab L R L + b² L² R = (a + b) L`: the operator form of `H² [R] = H [Δ_X]`, given the
action `H [U] = [a U L + b L U]`. -/
theorem string_identity {V : Type*} [AddCommGroup V] [Module ℚ V] (a b : ℚ)
    (R L : Module.End ℚ V) (v : ℕ → V) (c : ℕ → ℚ) (hL : ∀ j, L (v j) = v (j + 1))
    (hR0 : R (v 0) = 0) (hR : ∀ j, R (v (j + 1)) = c (j + 1) • v j) (hc0 : c 0 = 0)
    (hc : ∀ j, a ^ 2 * c (j + 2) + 2 * a * b * c (j + 1) + b ^ 2 * c j = a + b) (j : ℕ) :
    (a ^ 2 • (R * L * L) + (2 * a * b) • (L * R * L) + b ^ 2 • (L * L * R)) (v j) =
      (a + b) • L (v j) := by
  rcases j with _ | m
  · have h0 := hc 0
    rw [hc0, mul_zero, add_zero] at h0
    simp only [LinearMap.add_apply, LinearMap.smul_apply, mul_apply_eq_comp, hL, hR, hR0,
      map_zero, map_smul, smul_zero, add_zero]
    linear_combination (norm := module) h0 • v (0 + 1)
  · simp only [LinearMap.add_apply, LinearMap.smul_apply, mul_apply_eq_comp, hL, hR, map_smul]
    linear_combination (norm := module) hc (m + 1) • v (m + 1 + 1)

/-- Exchanging the weights (the transposed kernel) sends `cᵢ` to `c_{N−i}`. -/
theorem coeff_swap {a b : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a + b ≠ 0) {N i : ℕ}
    (hN : N ≠ 0) (hi : i ≤ N) : coeff b a N i = coeff a b N (N - i) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hi
  obtain ⟨t, rfl⟩ : ∃ t, b = -(a * t) := ⟨-b / a, by field_simp⟩
  have ht : t ≠ 0 := by rintro rfl; simp at hb
  have e : -(-(a * t)) / a = t := by field_simp
  have e' : -a / -(a * t) = t⁻¹ := by field_simp
  have hN' : ((i + m : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hN
  have hab' : -(a * t) + a ≠ 0 := by rwa [add_comm]
  simp only [coeff, e, e', Nat.add_sub_cancel_left, inv_pow, pow_add]
  have hti : t ^ i ≠ 0 := pow_ne_zero _ ht
  have htm : t ^ m ≠ 0 := pow_ne_zero _ ht
  push_cast at hN' ⊢
  field_simp
  ring

/-- The numerator of formula (2). -/
private def num (t : ℚ) (N i : ℕ) : ℚ :=
  ((N : ℚ) - i) * (1 - t ^ i) + i * (1 - t ^ i / t ^ N)

private theorem coeff_ne_zero_iff {a b : ℚ} (ha : 0 < a) (hb : 0 < b) {N i : ℕ} (hN : N ≠ 0) :
    coeff a b N i ≠ 0 ↔ num (-b / a) N i ≠ 0 := by
  have : (N : ℚ) * (a + b) ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.2 hN) (by positivity)
  simp only [coeff, num, ne_eq, div_eq_zero_iff, this, or_false]

/-- `P_k = k u^{k+1} − (k+1) u^k + 1 > 0` for `u > 0`, `u ≠ 1`, `k ≥ 1`, through
`P_{k+1} = u P_k + (u − 1)(u^{k+1} − 1)`. -/
private theorem step_pos {u : ℚ} (hu : 0 < u) (hu1 : u ≠ 1) (k : ℕ) :
    0 < ((k : ℚ) + 1) * (u ^ (k + 1 + 1) - 1) - ((k : ℚ) + 1 + 1) * (u ^ (k + 1) - 1) := by
  have hsign : ∀ j : ℕ, 0 < (u - 1) * (u ^ (j + 1) - 1) := by
    intro j
    rcases lt_or_gt_of_ne hu1 with h | h
    · exact mul_pos_of_neg_of_neg (by linarith)
        (by linarith [pow_lt_one₀ hu.le h (by omega : j + 1 ≠ 0)])
    · exact mul_pos (by linarith) (by linarith [one_lt_pow₀ h (by omega : j + 1 ≠ 0)])
  induction k with
  | zero =>
    have := hsign 0
    have e : ((0 : ℕ) + 1 : ℚ) * (u ^ (0 + 1 + 1) - 1) - ((0 : ℕ) + 1 + 1) * (u ^ (0 + 1) - 1) =
        (u - 1) * (u ^ (0 + 1) - 1) := by push_cast; ring
    rw [e]
    exact this
  | succ m ih =>
    have e : ((m + 1 : ℕ) + 1 : ℚ) * (u ^ (m + 1 + 1 + 1) - 1) - ((m + 1 : ℕ) + 1 + 1) *
        (u ^ (m + 1 + 1) - 1) =
        u * (((m : ℚ) + 1) * (u ^ (m + 1 + 1) - 1) - ((m : ℚ) + 1 + 1) * (u ^ (m + 1) - 1)) +
          (u - 1) * (u ^ (m + 1 + 1) - 1) := by
      push_cast; ring
    rw [e]
    have := hsign (m + 1)
    positivity

private theorem step_lt {u : ℚ} (hu : 0 < u) (hu1 : u ≠ 1) {k : ℕ} (hk : 1 ≤ k) :
    ((k : ℚ) + 1) * (u ^ k - 1) < k * (u ^ (k + 1) - 1) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have := step_pos hu hu1 j
  push_cast
  linarith

/-- The weighted mean inequality in the form used for `N`, `i` even: for `u > 0`, `u ≠ 1` and
`1 ≤ k < m`, `m (u^k − 1) < k (u^m − 1)`. -/
theorem sub_one_mul_lt {u : ℚ} (hu : 0 < u) (hu1 : u ≠ 1) {k m : ℕ} (hk : 1 ≤ k) (hkm : k < m) :
    (m : ℚ) * (u ^ k - 1) < k * (u ^ m - 1) := by
  induction m, hkm using Nat.le_induction with
  | base =>
    push_cast
    exact step_lt hu hu1 hk
  | succ m hm ih =>
    have hstep := step_lt hu hu1 (k := m) (by omega)
    have hk' : (0 : ℚ) < k := by exact_mod_cast hk
    have hm' : (0 : ℚ) < m := by exact_mod_cast (by omega : 0 < m)
    push_cast
    nlinarith [mul_lt_mul_of_pos_left ih (by positivity : (0 : ℚ) < m + 1),
      mul_lt_mul_of_pos_left hstep hk']

/-- `N` odd, `t ∈ (−1, 0)`: the numerator is positive at an even interior index. -/
private theorem num_pos_of_even {t : ℚ} (ht : -1 < t) (ht0 : t < 0) {N j : ℕ} (hN : Odd N)
    (hj : Even j) (hj0 : 0 < j) (hjN : j < N) : 0 < num t N j := by
  have h1 : t ^ j < 1 := by
    rw [← hj.pow_abs]
    exact pow_lt_one₀ (abs_nonneg t) (by rw [abs_lt]; constructor <;> linarith) hj0.ne'
  have h2 : t ^ j / t ^ N < 0 :=
    div_neg_of_pos_of_neg (hj.pow_pos ht0.ne) ((hN.pow_neg_iff).2 ht0)
  have hNj : (0 : ℚ) < (N : ℚ) - j := sub_pos.2 (by exact_mod_cast hjN)
  have hj' : (0 : ℚ) < j := by exact_mod_cast hj0
  unfold num
  have := mul_pos hNj (sub_pos.2 h1)
  have := mul_pos hj' (sub_pos.2 (h2.trans one_pos))
  linarith

private theorem coeff_ne_zero_or_of_lt {a b : ℚ} (ha : 0 < a) (hb : 0 < b)
    {N i : ℕ} (hi : 0 < i) (hiN : i < N) (hlt : b < a) :
    coeff a b N i ≠ 0 ∨ coeff a b N (N - i) ≠ 0 := by
  have hN : N ≠ 0 := by omega
  rw [coeff_ne_zero_iff ha hb hN, coeff_ne_zero_iff ha hb hN]
  set t := -b / a with htdef
  have ht0 : t < 0 := div_neg_of_neg_of_pos (by linarith) ha
  have htm1 : -1 < t := by
    rw [htdef, neg_div, neg_lt_neg_iff]
    exact (div_lt_one ha).2 hlt
  have hi' : (0 : ℚ) < i := by exact_mod_cast hi
  have hNi : (0 : ℚ) < (N : ℚ) - i := sub_pos.2 (by exact_mod_cast hiN)
  rcases Nat.even_or_odd N with hNe | hNo
  · rcases Nat.even_or_odd i with hie | hio
    · -- `N`, `i` even: the numerator is negative
      left
      apply ne_of_lt
      obtain ⟨p, rfl⟩ := hie
      obtain ⟨q, rfl⟩ := hNe
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt (by omega : p < q)
      set s := t ^ 2 with hs
      have hs0 : 0 < s := even_two.pow_pos ht0.ne
      have hs1 : s ≠ 1 := by
        intro h
        have : (t + 1) * (t - 1) = 0 := by rw [hs] at h; linear_combination h
        rcases mul_eq_zero.1 this with h' | h' <;> linarith
      have key := sub_one_mul_lt hs0 hs1 (k := k + 1) (m := p + k + 1) (by omega) (by omega)
      have tp : t ^ (p + p) = s ^ p := by rw [hs, ← pow_mul]; ring_nf
      have tq : t ^ (p + k + 1 + (p + k + 1)) = s ^ p * s ^ (k + 1) := by
        rw [hs, ← pow_mul, ← pow_mul, ← pow_add]; ring_nf
      have hX : 0 < s ^ p := pow_pos hs0 _
      have hY : 0 < s ^ (k + 1) := pow_pos hs0 _
      have e : num t (p + k + 1 + (p + k + 1)) (p + p) * s ^ (k + 1) =
          2 * ((p + k + 1 : ℕ) * (s ^ (k + 1) - 1) -
            (k + 1 : ℕ) * (s ^ (p + k + 1) - 1)) := by
        unfold num
        rw [tp, tq, (by ring : p + k + 1 = p + (k + 1)), pow_add]
        push_cast
        field_simp
        ring
      have : num t (p + k + 1 + (p + k + 1)) (p + p) * s ^ (k + 1) < 0 := by
        rw [e]; linarith
      nlinarith
    · -- `N` even, `i` odd: the numerator is positive
      left
      apply ne_of_gt
      have h1 : t ^ i < 0 := hio.pow_neg_iff.2 ht0
      have h2 : t ^ i / t ^ N < 0 := div_neg_of_neg_of_pos h1 (hNe.pow_pos ht0.ne)
      unfold num
      have := mul_pos hNi (by linarith : 0 < 1 - t ^ i)
      have := mul_pos hi' (by linarith : 0 < 1 - t ^ i / t ^ N)
      linarith
  · rcases Nat.even_or_odd i with hie | hio
    · exact Or.inl (num_pos_of_even htm1 ht0 hNo hie hi hiN).ne'
    · exact Or.inr (num_pos_of_even htm1 ht0 hNo (Nat.Odd.sub_odd hNo hio) (by omega)
        (by omega)).ne'

/-- Unequal weights: `cᵢ` and `c_{N−i}` never vanish together inside a string, so a rational
combination of `R` and its transpose has every interior coefficient nonzero. -/
theorem coeff_ne_zero_or {a b : ℚ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) {N i : ℕ}
    (hi : 0 < i) (hiN : i < N) : coeff a b N i ≠ 0 ∨ coeff a b N (N - i) ≠ 0 := by
  rcases lt_or_gt_of_ne hab with h | h
  · have hN : N ≠ 0 := by omega
    have hs := coeff_ne_zero_or_of_lt hb ha (N := N) (i := N - i) (by omega) (by omega) h
    rw [Nat.sub_sub_self hiN.le] at hs
    have e₁ : coeff b a N (N - i) = coeff a b N i := by
      rw [coeff_swap ha.ne' hb.ne' (by positivity) hN (by omega), Nat.sub_sub_self hiN.le]
    have e₂ : coeff b a N i = coeff a b N (N - i) :=
      coeff_swap ha.ne' hb.ne' (by positivity) hN hiN.le
    rwa [e₁, e₂] at hs
  · exact coeff_ne_zero_or_of_lt ha hb hi hiN h

/-- Equal weights, `N` even: `cᵢ` is `1` at odd and `0` at even positions. -/
theorem coeff_one_one_even {N : ℕ} (hN : Even N) (hN0 : N ≠ 0) (i : ℕ) :
    coeff 1 1 N i = if Even i then 0 else 1 := by
  have hN' : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hN0
  have e : -(1 : ℚ) / 1 = -1 := by norm_num
  simp only [coeff, e, hN.neg_one_pow, div_one]
  rcases Nat.even_or_odd i with hi | hi
  · simp [hi.neg_one_pow, hi]
  · have hne : ¬ Even i := Nat.not_even_iff_odd.2 hi
    simp only [hi.neg_one_pow, hne, ↓reduceIte]
    field_simp
    ring

/-- Equal weights, `N` odd: every interior coefficient is positive. -/
theorem coeff_one_one_pos {N i : ℕ} (hN : Odd N) (hi : 0 < i) (hiN : i < N) :
    0 < coeff 1 1 N i := by
  have hN0 : (0 : ℚ) < N := by exact_mod_cast (by omega : 0 < N)
  have hi' : (0 : ℚ) < i := by exact_mod_cast hi
  have hNi : (0 : ℚ) < (N : ℚ) - i := sub_pos.2 (by exact_mod_cast hiN)
  have e : -(1 : ℚ) / 1 = -1 := by norm_num
  simp only [coeff, e, hN.neg_one_pow]
  apply div_pos _ (by positivity)
  rcases Nat.even_or_odd i with h | h
  · rw [h.neg_one_pow]; norm_num; omega
  · rw [h.neg_one_pow]; norm_num; omega

/-- The coefficient `dᵢ` of `S vᵢ = dᵢ vᵢ₋₁`, `S = (H²)⁻¹(h₁² R)`, for `a = b = 1` and `N` even. -/
def scoeff (N i : ℕ) : ℚ := (-1) ^ i * (i * ((N : ℚ) - i) / 4 + ((-1) ^ i - 1) / 8)

theorem scoeff_zero (N : ℕ) : scoeff N 0 = 0 := by simp [scoeff]

theorem scoeff_self {N : ℕ} (hN : Even N) : scoeff N N = 0 := by
  simp [scoeff, hN.neg_one_pow]

/-- Formula (3): `dᵢ + 2dᵢ₊₁ + dᵢ₊₂ = cᵢ₊₂`, for `N` even and every `i`. -/
theorem scoeff_rec {N : ℕ} (hN : Even N) (hN0 : N ≠ 0) (i : ℕ) :
    scoeff N i + 2 * scoeff N (i + 1) + scoeff N (i + 2) = coeff 1 1 N (i + 2) := by
  rw [coeff_one_one_even hN hN0]
  simp only [scoeff]
  rcases Nat.even_or_odd i with h | h
  · have h2 : Even (i + 2) := h.add even_two
    have h1 : Odd (i + 1) := h.add_one
    simp only [h2, ↓reduceIte]
    rw [h.neg_one_pow, h1.neg_one_pow, h2.neg_one_pow]
    push_cast
    ring
  · have h2 : Odd (i + 2) := h.add_even even_two
    have h1 : Even (i + 1) := h.add_one
    simp only [Nat.not_even_iff_odd.2 h2, ↓reduceIte]
    rw [h.neg_one_pow, h1.neg_one_pow, h2.neg_one_pow]
    push_cast
    ring

/-- `dᵢ > 0` at the even interior positions, where `cᵢ = 0`. -/
theorem scoeff_pos {N i : ℕ} (hi : Even i) (hi0 : 0 < i) (hiN : i < N) : 0 < scoeff N i := by
  have hi' : (0 : ℚ) < i := by exact_mod_cast hi0
  have hNi : (0 : ℚ) < (N : ℚ) - i := sub_pos.2 (by exact_mod_cast hiN)
  simp only [scoeff, hi.neg_one_pow, sub_self, zero_div, add_zero, one_mul]
  positivity

end Coefficients

/-! ## The last step of Theorem 1 -/

section LastStep

/-- Finitely many pairs, none zero, each exclude at most one rational `μ` for `c + μ c' ≠ 0`. -/
theorem exists_combination_ne_zero (s : Finset (ℚ × ℚ))
    (hs : ∀ p ∈ s, p.fst ≠ 0 ∨ p.snd ≠ 0) : ∃ μ : ℚ, ∀ p ∈ s, p.fst + μ * p.snd ≠ 0 := by
  obtain ⟨μ, hμ⟩ := Infinite.exists_notMem_finset (s.image fun p => -p.fst / p.snd)
  refine ⟨μ, fun p hp h => ?_⟩
  rcases hs p hp with h1 | h2
  · by_cases h2 : p.snd = 0
    · exact h1 (by simpa [h2] using h)
    · exact hμ (Finset.mem_image.2 ⟨p, hp, by field_simp; linarith⟩)
  · exact hμ (Finset.mem_image.2 ⟨p, hp, by field_simp; linarith⟩)

/-- A polynomial taking the values `1/u` at finitely many given rationals (Lagrange). -/
theorem exists_eval_eq_inv (S : Finset ℚ) : ∃ P : Polynomial ℚ, ∀ u ∈ S, P.eval u = u⁻¹ :=
  ⟨Lagrange.interpolate S id (fun u => u⁻¹), fun _ hu =>
    Lagrange.eval_interpolate_at_node _ (Set.injOn_id _) hu⟩

private theorem aeval_apply_of_eq_smul {V : Type*} [AddCommGroup V] [Module ℚ V]
    {f : Module.End ℚ V} {x : V} {μ : ℚ} (h : f x = μ • x) (P : Polynomial ℚ) :
    Polynomial.aeval f P x = P.eval μ • x := by
  by_cases hx : x = 0
  · simp [hx]
  · exact Module.End.aeval_apply_of_hasEigenvector
      (Module.End.hasEigenvector_iff.2 ⟨Module.End.mem_eigenspace_iff.2 h, hx⟩)

/-- The last step of Theorem 1: if the cohomology is spanned by string vectors `w` on which
either `U w = Λ w = 0` (bottom vectors) or `U w = u • Λ w` with `L (Λ w) = w` and `u` in a finite
set `S` on which `P(u) u = 1`, then `P(UL) U = Λ`. -/
theorem aeval_mul_eq_lowering {V : Type*} [AddCommGroup V] [Module ℚ V]
    (U L Λ : Module.End ℚ V) (G : Set V) (hG : Submodule.span ℚ G = ⊤) (S : Finset ℚ)
    (P : Polynomial ℚ) (hP : ∀ u ∈ S, P.eval u * u = 1)
    (hstr : ∀ w ∈ G, (U w = 0 ∧ Λ w = 0) ∨ ∃ u ∈ S, U w = u • Λ w ∧ L (Λ w) = w) :
    Polynomial.aeval (U * L) P * U = Λ := by
  refine LinearMap.ext_on hG fun w hw => ?_
  rcases hstr w hw with ⟨h1, h2⟩ | ⟨u, hu, h1, h2⟩
  · rw [mul_apply_eq_comp, h1, map_zero, h2]
  · have he : (U * L) (Λ w) = u • Λ w := by rw [mul_apply_eq_comp, h2, h1]
    rw [mul_apply_eq_comp, h1, map_smul, aeval_apply_of_eq_smul he, smul_smul, mul_comm,
      hP u hu, one_smul]

/-- Composition and rational combination preserve algebraic correspondences: under the
hypotheses of `aeval_mul_eq_lowering`, `Λ` lies in any subalgebra containing `U` and `L`. -/
theorem lowering_mem {V : Type*} [AddCommGroup V] [Module ℚ V]
    (𝒜 : Subalgebra ℚ (Module.End ℚ V)) {U L Λ : Module.End ℚ V} (hU : U ∈ 𝒜) (hL : L ∈ 𝒜)
    (G : Set V) (hG : Submodule.span ℚ G = ⊤) (S : Finset ℚ) (P : Polynomial ℚ)
    (hP : ∀ u ∈ S, P.eval u * u = 1)
    (hstr : ∀ w ∈ G, (U w = 0 ∧ Λ w = 0) ∨ ∃ u ∈ S, U w = u • Λ w ∧ L (Λ w) = w) :
    Λ ∈ 𝒜 := by
  rw [← aeval_mul_eq_lowering U L Λ G hG S P hP hstr]
  refine 𝒜.mul_mem ?_ hU
  have h := (Polynomial.aeval (⟨U * L, 𝒜.mul_mem hU hL⟩ : 𝒜) P).prop
  rwa [Polynomial.coe_aeval_mk_apply] at h

end LastStep

end Literature.Alderliefste2612_04457
