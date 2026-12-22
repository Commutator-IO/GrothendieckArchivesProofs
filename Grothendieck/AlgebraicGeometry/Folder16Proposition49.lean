/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Prod
import Grothendieck.Attr

/-!
# Folder 16, page 49: the Proposition on `X × X` in a linear-algebra model

The Proposition of p. 49 (register 16.49, letter of January 1967) reads, in Kleiman's notation
(`B` for the page's `C`): `B(X) ⇔ B(Y) + A′⁰(X × X) + A″⁰(X × X)`, `Y` a smooth hyperplane section
of `X`. The conditions are applied to `T = X × X`, of even dimension `N = 2n`, with a smooth
hyperplane section `φ : Y_T → T` of dimension `2n − 1`:

* `A′⁰(T)`: a class of `H^{2n−2}(T)` whose restriction to `Y_T` is algebraic is algebraic;
* `A″⁰(T)`: every algebraic class of `H^{2n+2}(T)` is `φ_*` of an algebraic class of
  `H^{2n}(Y_T)` (the edition's correction `2i = N`); the page types one critical index for both
  conditions, `2i = N − 2`, which makes `A″⁰(T)` ask that every algebraic class of `H^{2n}(T)` be
  `φ_*` of one of `H^{2n−2}(Y_T)` (`ADoublePrimeZeroTyped`);
* `A⁰(T)`: `L_T² : H^{2n−2}(T) → H^{2n+2}(T)` is onto on algebraic classes, and `A⁰(Y_T)`:
  `L_Y : H^{2n−2}(Y_T) → H^{2n}(Y_T)` is onto on algebraic classes.

## The model

`Model` holds the six groups of the critical square of `T` (`V = H^{2n−2}(T)`,
`W = H^{2n−2}(Y_T)`, `W₁ = H^{2n}(Y_T)`, `U₁ = H^{2n}(T)`, `U₂ = H^{2n+2}(T)`), the maps `φ^*`
(`pull`, `pull₁`), `φ_*` (`push₀`, `push₁`), `L_T` (`L₁`, `L₂`), `L_Y` (`LY`), the inverses of `L_T`
given by `Λ_T` (`Λ₁`, `Λ₂`), the algebraic classes (subspaces `ZV, …, ZU₂`), and, as fields
(hypotheses, not theorems):
* `L_T = φ_*φ^*` in both degrees, the projection formula `L_T φ_* = φ_* L_Y`, `φ^*L_T = L_Yφ^*`;
* weak Lefschetz (`φ^*` bijective in degree `2n − 2 < dim Y_T`, `φ_*` bijective from degree
  `2n > dim Y_T`), hard Lefschetz on `Y_T` (`L_Y` bijective) and on `T` (`L_T²` bijective), and
  `Λ_T` inverting `L_T` on the classes involved (Kleiman's normalisation);
* `φ^*`, `φ_*`, `L_T`, `L_Y` carry algebraic classes to algebraic classes;
* `B(X)` and `B(Y)` are propositions with: `B(X) ⇔ [Λ_X] ∈ Z^{n−1}(T)` (`[Λ_X] = lam`, the class of
  the correspondence, Kleiman 1968, 2.3 (v)); `B(Y) ⇒ L_T²[Λ_X]` algebraic (the identity
  `μ = L²_{X×X}Λ_X`, `μ = L_X T_X + T_X L_X`, `T_X = f_*Λ_Y f^* + 1_X`, of the proof of Kleiman
  1968, 2.13); `B(X) ⇒ B(Y)` (16.38, Kleiman 2.12); `B(X) ⇒ Λ_T` keeps algebraic classes
  (`B(X) ⇒ B(X × X)`, Kleiman 2.5).

## Main results

* `bX_iff_aZero`: Kleiman 1968, 2.13 (i) ⇔ (ii′), `B(X) ⇔ B(Y) + A⁰(X × X)`, in the model.
* `aPrimeZero_of_bX`, `aDoublePrimeZero_of_bX`, `corrected_mp`: the direction `⇒` of the corrected
  Proposition. At the critical even indices `φ^*` and `φ_*` are bijective, so `Λ_T` gives the
  algebraic inverses directly (`x = Λ_T φ_* φ^* x`, `y = φ^* Λ_T z`); the index condition of
  Kleiman 3.14, needed for an injective or surjective correspondence in general, is not needed.
* `aZeroSection_of_aZero`, `aZero_of_aZeroSection`, `aZero_iff_aZeroSection`: given `A′⁰(T)` and
  `A″⁰(T)` (corrected), `A⁰(T) ⇔ A⁰(Y_T)`. So `A⁰(Y_T)` is not only sufficient (the page's
  factorisation `L_T² = φ_* L_Y φ^*`, `split_even` in `Folder16.lean`) but necessary.
* `bX_iff_with_section`: `B(X) ⇔ B(Y) + A′⁰(T) + A″⁰(T) + A⁰(Y_T)`, the corrected Proposition
  with the term the problems article adds.
* `correctedProposition_iff`: the corrected Proposition holds in a model iff `B(Y)`, `A′⁰(T)`,
  `A″⁰(T)` force `A⁰(Y_T)` there.
* **Question of Problem 5.** `corrected_not_formal`: a model over `ℚ` satisfying every axiom, with
  `B(Y)`, `A′⁰(T)`, `A″⁰(T)` and not `B(X)` (nor `A⁰(T)`, `A⁰(Y_T)`). So `A⁰(Y_T)` cannot be
  dropped by an argument that uses only the axioms of the model. It is a model of linear algebra,
  not a variety: it refutes no geometric statement.
* What would close the gap: `aZero_iff_finrank_le` (finite dimension): `A⁰(T)` holds iff
  `dim Z^{n+1}(T) ≤ dim Z^{n−1}(T)`, the reverse inequality being automatic (hard Lefschetz);
  `aZero_of_numerical`: it holds when a nonzero algebraic class of `H^{2n+2}(T)` pairs nontrivially
  with some algebraic class of `H^{2n−2}(T)` (numerical and homological equivalence agree there,
  a case of `D(X × X)`; André 2004, 5.4.2.1, `D(X²) ⇒ B(X)`). Every model refuting the corrected
  Proposition therefore has more algebraic classes in `H^{2n+2}(T)` than in `H^{2n−2}(T)`.
* **The typed index.** `p1p1`: the model of `T = ℙ¹ × ℙ¹` (`n = 1`, `Y_T` a curve of class
  `h₁ + h₂`, every class algebraic); `p1p1_not_aDoublePrimeZeroTyped`: `h₁` is not `φ_*` of a class
  of `H⁰(Y_T)`; `p1p1_typedProposition_false`: the Proposition with the typed index fails there,
  `B(ℙ¹)` holding; `p1p1_correctedProposition`: the corrected one holds.
* Odd dimension (16.48, `X × Y`, …): `aZero_odd_iff_split`: given `A′⁰` and `A″⁰`, `A⁰` is
  equivalent to the splitting of the middle algebraic classes of the section along
  `Im φ^* ⊕ Ker φ_*`, so the splitting hypothesis of `aZero_odd_iff` (`Folder16Problem5.lean`) is
  the conclusion restated, not a consequence of the setting
  (`odd_step_fails_without_splitting` there); `surj_of_numerical` gives `A⁰` in either parity
  under the numerical condition.

## Not formalised

All the geometry: Weil cohomology, products, Künneth, hyperplane sections, weak and hard
Lefschetz, Kleiman's identity and `B(X) ⇒ B(X × X)` are fields of `Model`. Nothing proves `B(X)`:
it is a field. Whether `A⁰(Y_T)` can be dropped for algebraic cycles (Problem 5 of the problems
article) stays open: `corrected_not_formal` only says that the axioms of the model do not suffice.
A manuscript produced by AI (hexagon:2612.04457, checked by no person) claims the same on
subspaces of Hodge classes; it is not used here. The general claim of the register (no `X × X` of
positive dimension satisfies `A″⁰` at the typed index) is by hand; only `ℙ¹ × ℙ¹` is in Lean.

## References

* A. Grothendieck, Folder 16, p. 49 (register 16.47–16.49)
* S. Kleiman, *Algebraic cycles and the Weil conjectures*, 1968, 2.2, 2.3, 2.5, 2.12, 2.13, 3.14
* Y. André, *Une introduction aux motifs*, 2004, 5.2.5.1, 5.4.2.1
-/

@[expose] public section

namespace Grothendieck.Folder16Proposition49

/-! ## Two lemmas of linear algebra -/

section Lemmas

variable {K V U : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup U] [Module K U]

/-- An injective map carrying the algebraic classes `ZV` into `ZU` is onto them iff
`dim ZU ≤ dim ZV`. -/
theorem map_eq_iff_finrank_le [FiniteDimensional K U] {f : V →ₗ[K] U}
    (hf : Function.Injective f) {ZV : Submodule K V} {ZU : Submodule K U} (hle : ZV.map f ≤ ZU) :
    ZV.map f = ZU ↔ Module.finrank K ZU ≤ Module.finrank K ZV := by
  have he : Module.finrank K (ZV.map f) = Module.finrank K ZV :=
    (Submodule.equivMapOfInjective f hf ZV).finrank_eq.symm
  constructor
  · intro h
    have h' := he
    rw [h] at h'
    exact h'.le
  · intro h
    exact Submodule.eq_of_le_of_finrank_le hle (h.trans he.ge)

/-- The numerical condition suffices: if every nonzero class of `ZU` pairs nontrivially with some
class of `ZV` under `B`, an injective `f` carrying `ZV` into `ZU` is onto `ZU`. -/
theorem surj_of_numerical [FiniteDimensional K V] [FiniteDimensional K U] {f : V →ₗ[K] U}
    (hf : Function.Injective f) {ZV : Submodule K V} {ZU : Submodule K U} (hle : ZV.map f ≤ ZU)
    (B : V →ₗ[K] U →ₗ[K] K) (hD : ∀ z ∈ ZU, (∀ x ∈ ZV, B x z = 0) → z = 0) :
    ∀ z ∈ ZU, ∃ x ∈ ZV, f x = z := by
  have hinj : Function.Injective
      ((B.compl₁₂ ZV.subtype ZU.subtype).flip : ZU →ₗ[K] Module.Dual K ZV) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro z hz
    have h0 := hD z.val z.property fun x hx => by
      simpa using LinearMap.congr_fun hz ⟨x, hx⟩
    exact Subtype.ext h0
  have hd : Module.finrank K ZU ≤ Module.finrank K ZV := by
    have := LinearMap.finrank_le_finrank_of_injective hinj
    rwa [Subspace.dual_finrank_eq] at this
  intro z hz
  rw [← (map_eq_iff_finrank_le hf hle).2 hd] at hz
  obtain ⟨x, hx, rfl⟩ := hz
  exact ⟨x, hx, rfl⟩

end Lemmas

/-! ## The model of the critical square of `T = X × X` -/

/-- The critical square of `T = X × X` (dimension `2n`) and a smooth hyperplane section `Y_T`,
with the algebraic classes and the conditions `B(X)`, `B(Y)`, as linear algebra. The fields after
the data are the hypotheses of the setting (see the module docstring). -/
structure Model (K V W W₁ U₁ U₂ : Type*) [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [AddCommGroup W₁] [Module K W₁] [AddCommGroup U₁] [Module K U₁]
    [AddCommGroup U₂] [Module K U₂] where
  /-- `φ^* : H^{2n−2}(T) → H^{2n−2}(Y_T)`. -/
  pull : V →ₗ[K] W
  /-- `φ^* : H^{2n}(T) → H^{2n}(Y_T)`. -/
  pull₁ : U₁ →ₗ[K] W₁
  /-- `φ_* : H^{2n−2}(Y_T) → H^{2n}(T)`. -/
  push₀ : W →ₗ[K] U₁
  /-- `φ_* : H^{2n}(Y_T) → H^{2n+2}(T)`. -/
  push₁ : W₁ →ₗ[K] U₂
  /-- `L_T : H^{2n−2}(T) → H^{2n}(T)`. -/
  L₁ : V →ₗ[K] U₁
  /-- `L_T : H^{2n}(T) → H^{2n+2}(T)`. -/
  L₂ : U₁ →ₗ[K] U₂
  /-- `L_Y : H^{2n−2}(Y_T) → H^{2n}(Y_T)`. -/
  LY : W →ₗ[K] W₁
  /-- `Λ_T : H^{2n}(T) → H^{2n−2}(T)`. -/
  Λ₁ : U₁ →ₗ[K] V
  /-- `Λ_T : H^{2n+2}(T) → H^{2n}(T)`. -/
  Λ₂ : U₂ →ₗ[K] U₁
  /-- The algebraic classes of `H^{2n−2}(T)`. -/
  ZV : Submodule K V
  /-- The algebraic classes of `H^{2n−2}(Y_T)`. -/
  ZW : Submodule K W
  /-- The algebraic classes of `H^{2n}(Y_T)`. -/
  ZW₁ : Submodule K W₁
  /-- The algebraic classes of `H^{2n}(T)`. -/
  ZU₁ : Submodule K U₁
  /-- The algebraic classes of `H^{2n+2}(T)`. -/
  ZU₂ : Submodule K U₂
  /-- The standard conjecture of Lefschetz type `B(X)` (the page's `C(X)`). -/
  BX : Prop
  /-- `B(Y)`, `Y` a smooth hyperplane section of `X`. -/
  BY : Prop
  /-- The class `[Λ_X] ∈ H^{2n−2}(X × X)` of the correspondence `Λ_X`. -/
  lam : V
  /-- `L_T = φ_*φ^*` on `H^{2n−2}(T)`. -/
  fac₀ : ∀ x, L₁ x = push₀ (pull x)
  /-- `L_T = φ_*φ^*` on `H^{2n}(T)`. -/
  fac₁ : ∀ u, L₂ u = push₁ (pull₁ u)
  /-- The projection formula `L_T φ_* = φ_* L_Y`. -/
  proj : ∀ w, L₂ (push₀ w) = push₁ (LY w)
  /-- `φ^* L_T = L_Y φ^*`. -/
  restr : ∀ x, LY (pull x) = pull₁ (L₁ x)
  /-- Weak Lefschetz: `φ^*` is bijective in degree `2n − 2 < dim Y_T`. -/
  weak_pull : Function.Bijective pull
  /-- Weak Lefschetz: `φ_*` is bijective from degree `2n > dim Y_T`. -/
  weak_push : Function.Bijective push₁
  /-- Hard Lefschetz on `Y_T`: `L_Y : H^{2n−2}(Y_T) → H^{2n}(Y_T)`. -/
  hard_Y : Function.Bijective LY
  /-- Hard Lefschetz on `T`: `L_T² : H^{2n−2}(T) → H^{2n+2}(T)`. -/
  hard_T : Function.Bijective (L₂ ∘ₗ L₁)
  /-- `Λ_T L_T = 1` on `H^{2n−2}(T)`. -/
  Λ₁_L₁ : ∀ x, Λ₁ (L₁ x) = x
  /-- `Λ_T L_T = 1` on `L_T H^{2n−2}(T)`. -/
  Λ₂_L₂ : ∀ x, Λ₂ (L₂ (L₁ x)) = L₁ x
  /-- `φ^*` keeps algebraic classes. -/
  pull_mem : ∀ x ∈ ZV, pull x ∈ ZW
  /-- `φ^*` keeps algebraic classes. -/
  pull₁_mem : ∀ u ∈ ZU₁, pull₁ u ∈ ZW₁
  /-- `φ_*` keeps algebraic classes. -/
  push₀_mem : ∀ w ∈ ZW, push₀ w ∈ ZU₁
  /-- `φ_*` keeps algebraic classes. -/
  push₁_mem : ∀ y ∈ ZW₁, push₁ y ∈ ZU₂
  /-- `L_T` keeps algebraic classes. -/
  L₁_mem : ∀ x ∈ ZV, L₁ x ∈ ZU₁
  /-- `L_T` keeps algebraic classes. -/
  L₂_mem : ∀ u ∈ ZU₁, L₂ u ∈ ZU₂
  /-- `L_Y` keeps algebraic classes. -/
  LY_mem : ∀ w ∈ ZW, LY w ∈ ZW₁
  /-- `B(X)` is the algebraicity of the class of `Λ_X`. -/
  bX_iff : BX ↔ lam ∈ ZV
  /-- Kleiman's identity `μ = L_T²[Λ_X]`, with `μ` algebraic under `B(Y)`. -/
  kleiman : BY → L₂ (L₁ lam) ∈ ZU₂
  /-- `B(X) ⇒ B(Y)` (16.38; Kleiman 2.12). -/
  bY_of_bX : BX → BY
  /-- `B(X) ⇒ B(X × X)` (Kleiman 2.5), so `Λ_T` keeps algebraic classes. -/
  product : BX → (∀ u ∈ ZU₁, Λ₁ u ∈ ZV) ∧ ∀ z ∈ ZU₂, Λ₂ z ∈ ZU₁

namespace Model

variable {K V W W₁ U₁ U₂ : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] [AddCommGroup W₁] [Module K W₁] [AddCommGroup U₁] [Module K U₁]
  [AddCommGroup U₂] [Module K U₂] (M : Model K V W W₁ U₁ U₂)

/-- `A′⁰(T)`, index `2i = 2n − 2`: a class whose restriction to `Y_T` is algebraic is algebraic. -/
def APrimeZero : Prop := ∀ x, M.pull x ∈ M.ZW → x ∈ M.ZV

/-- `A″⁰(T)` at the corrected index `2i = 2n`: every algebraic class of `H^{2n+2}(T)` is `φ_*` of
an algebraic class of `H^{2n}(Y_T)`. -/
def ADoublePrimeZero : Prop := ∀ z ∈ M.ZU₂, ∃ y ∈ M.ZW₁, M.push₁ y = z

/-- `A″⁰(T)` at the index typed on p. 49, `2i = 2n − 2`: every algebraic class of `H^{2n}(T)` is
`φ_*` of an algebraic class of `H^{2n−2}(Y_T)`. -/
def ADoublePrimeZeroTyped : Prop := ∀ u ∈ M.ZU₁, ∃ w ∈ M.ZW, M.push₀ w = u

/-- `A⁰(T)`: `L_T²` is onto from the algebraic classes of `H^{2n−2}(T)` to those of
`H^{2n+2}(T)`. -/
def AZero : Prop := ∀ z ∈ M.ZU₂, ∃ x ∈ M.ZV, M.L₂ (M.L₁ x) = z

/-- `A⁰(Y_T)`: `L_Y` is onto from the algebraic classes of `H^{2n−2}(Y_T)` to those of
`H^{2n}(Y_T)`. -/
def AZeroSection : Prop := ∀ y ∈ M.ZW₁, ∃ w ∈ M.ZW, M.LY w = y

/-- The Proposition of p. 49 with the typed index. -/
def TypedProposition : Prop := M.BX ↔ M.BY ∧ M.APrimeZero ∧ M.ADoublePrimeZeroTyped

/-- The Proposition of p. 49 with the corrected index `2i = 2n` for `A″⁰`. -/
def CorrectedProposition : Prop := M.BX ↔ M.BY ∧ M.APrimeZero ∧ M.ADoublePrimeZero

theorem L₂_L₁_injective {x x' : V} (h : M.L₂ (M.L₁ x) = M.L₂ (M.L₁ x')) : x = x' :=
  M.hard_T.1 h

theorem exists_L₂_L₁ (z : U₂) : ∃ x, M.L₂ (M.L₁ x) = z := M.hard_T.2 z

/-- `B(X) ⇒ A⁰(X × X)` (Kleiman 2.2 on `X × X`, after 2.5). -/
theorem aZero_of_bX (hB : M.BX) : M.AZero := by
  intro z hz
  obtain ⟨x, rfl⟩ := M.exists_L₂_L₁ z
  refine ⟨x, ?_, rfl⟩
  have h := (M.product hB).1 _ ((M.product hB).2 _ hz)
  rwa [M.Λ₂_L₂, M.Λ₁_L₁] at h

/-- `B(Y) + A⁰(X × X) ⇒ B(X)`: the margin of p. 32 (16.32) and Kleiman 2.13 (ii′) ⇒ (i). -/
theorem bX_of_aZero (hY : M.BY) (hA : M.AZero) : M.BX := by
  obtain ⟨x, hx, he⟩ := hA _ (M.kleiman hY)
  exact M.bX_iff.2 (M.L₂_L₁_injective he ▸ hx)

/-- Kleiman 1968, 2.13 (i) ⇔ (ii′): `B(X) ⇔ B(Y) + A⁰(X × X)`, in the model. -/
theorem bX_iff_aZero : M.BX ↔ M.BY ∧ M.AZero :=
  ⟨fun h => ⟨M.bY_of_bX h, M.aZero_of_bX h⟩, fun h => M.bX_of_aZero h.1 h.2⟩

/-- `B(X) ⇒ A′⁰(X × X)`: `x = Λ_T φ_* φ^* x`. -/
theorem aPrimeZero_of_bX (hB : M.BX) : M.APrimeZero := by
  intro x hx
  have h := (M.product hB).1 _ (M.push₀_mem _ hx)
  rwa [← M.fac₀, M.Λ₁_L₁] at h

/-- `B(X) ⇒ A″⁰(X × X)` at the corrected index: `z = φ_* φ^* Λ_T z`. -/
theorem aDoublePrimeZero_of_bX (hB : M.BX) : M.ADoublePrimeZero := by
  intro z hz
  obtain ⟨x, rfl⟩ := M.exists_L₂_L₁ z
  refine ⟨M.pull₁ (M.Λ₂ (M.L₂ (M.L₁ x))), M.pull₁_mem _ ((M.product hB).2 _ hz), ?_⟩
  rw [← M.fac₁, M.Λ₂_L₂]

/-- The direction `⇒` of the corrected Proposition of p. 49. -/
theorem corrected_mp (hB : M.BX) : M.BY ∧ M.APrimeZero ∧ M.ADoublePrimeZero :=
  ⟨M.bY_of_bX hB, M.aPrimeZero_of_bX hB, M.aDoublePrimeZero_of_bX hB⟩

/-- `A⁰(T) ⇒ A⁰(Y_T)`, through `L_T² = φ_* L_Y φ^*` and the injectivity of `φ_*`. -/
theorem aZeroSection_of_aZero (hA : M.AZero) : M.AZeroSection := by
  intro y hy
  obtain ⟨x, hx, he⟩ := hA _ (M.push₁_mem _ hy)
  refine ⟨M.pull x, M.pull_mem _ hx, M.weak_push.1 ?_⟩
  rw [← he, ← M.proj, ← M.fac₀]

/-- The page's factorisation, even case at the corrected index:
`A′⁰(T) + A″⁰(T) + A⁰(Y_T) ⇒ A⁰(T)`. -/
theorem aZero_of_aZeroSection (hA' : M.APrimeZero) (hA'' : M.ADoublePrimeZero)
    (hAY : M.AZeroSection) : M.AZero := by
  intro z hz
  obtain ⟨y, hy, rfl⟩ := hA'' z hz
  obtain ⟨w, hw, rfl⟩ := hAY y hy
  obtain ⟨x, rfl⟩ := M.weak_pull.2 w
  exact ⟨x, hA' x hw, by rw [M.fac₀, M.proj]⟩

/-- Given `A′⁰(T)` and `A″⁰(T)` (corrected), `A⁰(T) ⇔ A⁰(Y_T)`: the term `A⁰(Y_T)` is exactly
what the factorisation needs. -/
theorem aZero_iff_aZeroSection (hA' : M.APrimeZero) (hA'' : M.ADoublePrimeZero) :
    M.AZero ↔ M.AZeroSection :=
  ⟨M.aZeroSection_of_aZero, M.aZero_of_aZeroSection hA' hA''⟩

/-- The corrected Proposition with the term `A⁰(Y_T)`:
`B(X) ⇔ B(Y) + A′⁰(T) + A″⁰(T) + A⁰(Y_T)`. -/
theorem bX_iff_with_section :
    M.BX ↔ M.BY ∧ M.APrimeZero ∧ M.ADoublePrimeZero ∧ M.AZeroSection :=
  ⟨fun h => ⟨M.bY_of_bX h, M.aPrimeZero_of_bX h, M.aDoublePrimeZero_of_bX h,
      M.aZeroSection_of_aZero (M.aZero_of_bX h)⟩,
    fun h => M.bX_of_aZero h.1 (M.aZero_of_aZeroSection h.2.1 h.2.2.1 h.2.2.2)⟩

/-- In a model, the corrected Proposition holds iff `B(Y)`, `A′⁰(T)` and `A″⁰(T)` force
`A⁰(Y_T)`. -/
theorem correctedProposition_iff :
    M.CorrectedProposition ↔
      (M.BY → M.APrimeZero → M.ADoublePrimeZero → M.AZeroSection) := by
  constructor
  · intro h hY hA' hA''
    exact M.aZeroSection_of_aZero (M.aZero_of_bX (h.2 ⟨hY, hA', hA''⟩))
  · intro h
    exact ⟨M.corrected_mp, fun hc =>
      M.bX_of_aZero hc.1 (M.aZero_of_aZeroSection hc.2.1 hc.2.2 (h hc.1 hc.2.1 hc.2.2))⟩

/-- In finite dimension, `A⁰(T)` holds iff `dim Z^{n+1}(T) ≤ dim Z^{n−1}(T)`. -/
theorem aZero_iff_finrank_le [FiniteDimensional K U₂] :
    M.AZero ↔ Module.finrank K M.ZU₂ ≤ Module.finrank K M.ZV := by
  have hle : M.ZV.map (M.L₂ ∘ₗ M.L₁) ≤ M.ZU₂ := by
    rintro _ ⟨x, hx, rfl⟩
    exact M.L₂_mem _ (M.L₁_mem _ hx)
  rw [← map_eq_iff_finrank_le M.hard_T.1 hle]
  constructor
  · intro hA
    refine le_antisymm hle fun z hz => ?_
    obtain ⟨x, hx, rfl⟩ := hA z hz
    exact ⟨x, hx, rfl⟩
  · intro h z hz
    rw [← h] at hz
    obtain ⟨x, hx, rfl⟩ := hz
    exact ⟨x, hx, rfl⟩

/-- The numerical condition on `T` in the critical degree (a case of `D(X × X)`) gives `A⁰(T)`,
hence, with `B(Y)`, `B(X)`. -/
theorem aZero_of_numerical [FiniteDimensional K V] [FiniteDimensional K U₂]
    (P : V →ₗ[K] U₂ →ₗ[K] K) (hD : ∀ z ∈ M.ZU₂, (∀ x ∈ M.ZV, P x z = 0) → z = 0) :
    M.AZero := by
  have hle : M.ZV.map (M.L₂ ∘ₗ M.L₁) ≤ M.ZU₂ := by
    rintro _ ⟨x, hx, rfl⟩
    exact M.L₂_mem _ (M.L₁_mem _ hx)
  exact surj_of_numerical M.hard_T.1 hle P hD

end Model

/-! ## The question of Problem 5: a model where `A⁰(Y_T)` cannot be dropped -/

/-- The line of `(1, 0)` in `ℚ²`: the classes of the polarisation in the model. -/
def lineQ : Submodule ℚ (ℚ × ℚ) := LinearMap.range (LinearMap.inl ℚ ℚ ℚ)

theorem mem_lineQ {v : ℚ × ℚ} : v ∈ lineQ ↔ v.2 = 0 := by
  constructor
  · rintro ⟨a, rfl⟩
    rfl
  · intro h
    exact ⟨v.1, Prod.ext rfl h.symm⟩

/-- A model of the axioms over `ℚ`: every group is `ℚ²`, every map the identity, the algebraic
classes of `H^{2n−2}(T)`, `H^{2n−2}(Y_T)`, `H^{2n}(T)` are the line `ℚ (1, 0)` and those of
`H^{2n}(Y_T)`, `H^{2n+2}(T)` everything; `[Λ_X] = (0, 1)`, `B(Y)` true. -/
noncomputable def gapModel : Model ℚ (ℚ × ℚ) (ℚ × ℚ) (ℚ × ℚ) (ℚ × ℚ) (ℚ × ℚ) where
  pull := LinearMap.id
  pull₁ := LinearMap.id
  push₀ := LinearMap.id
  push₁ := LinearMap.id
  L₁ := LinearMap.id
  L₂ := LinearMap.id
  LY := LinearMap.id
  Λ₁ := LinearMap.id
  Λ₂ := LinearMap.id
  ZV := lineQ
  ZW := lineQ
  ZW₁ := ⊤
  ZU₁ := lineQ
  ZU₂ := ⊤
  BX := ((0 : ℚ), (1 : ℚ)) ∈ lineQ
  BY := True
  lam := (0, 1)
  fac₀ _ := rfl
  fac₁ _ := rfl
  proj _ := rfl
  restr _ := rfl
  weak_pull := ⟨fun _ _ h => h, fun y => ⟨y, rfl⟩⟩
  weak_push := ⟨fun _ _ h => h, fun y => ⟨y, rfl⟩⟩
  hard_Y := ⟨fun _ _ h => h, fun y => ⟨y, rfl⟩⟩
  hard_T := ⟨fun _ _ h => h, fun y => ⟨y, rfl⟩⟩
  Λ₁_L₁ _ := rfl
  Λ₂_L₂ _ := rfl
  pull_mem _ h := h
  pull₁_mem _ _ := Submodule.mem_top
  push₀_mem _ h := h
  push₁_mem _ _ := Submodule.mem_top
  L₁_mem _ h := h
  L₂_mem _ _ := Submodule.mem_top
  LY_mem _ _ := Submodule.mem_top
  bX_iff := Iff.rfl
  kleiman _ := Submodule.mem_top
  bY_of_bX _ := trivial
  product h := absurd (mem_lineQ.1 h) one_ne_zero

/-- **Problem 5, in the model.** All the axioms hold, with `B(Y)`, `A′⁰(T)` and `A″⁰(T)` at the
corrected index, and `B(X)`, `A⁰(T)` and `A⁰(Y_T)` fail: the corrected Proposition does not follow
from the axioms, and `A⁰(Y_T)` cannot be dropped by an argument using only them. -/
theorem corrected_not_formal :
    gapModel.BY ∧ gapModel.APrimeZero ∧ gapModel.ADoublePrimeZero ∧ ¬ gapModel.BX ∧
      ¬ gapModel.AZero ∧ ¬ gapModel.AZeroSection ∧ ¬ gapModel.CorrectedProposition := by
  have hBX : ¬ gapModel.BX := fun h => one_ne_zero (mem_lineQ.1 h)
  have hA' : gapModel.APrimeZero := fun _ h => h
  have hA'' : gapModel.ADoublePrimeZero := fun z _ => ⟨z, Submodule.mem_top, rfl⟩
  refine ⟨trivial, hA', hA'', hBX, fun h => hBX (gapModel.bX_of_aZero trivial h),
    fun h => hBX (gapModel.bX_of_aZero trivial (gapModel.aZero_of_aZeroSection hA' hA'' h)),
    fun h => hBX (h.2 ⟨trivial, hA', hA''⟩)⟩

/-! ## The typed index: `ℙ¹ × ℙ¹` -/

/-- The model of `T = ℙ¹ × ℙ¹` (`n = 1`), `Y_T` a smooth curve of class `h₁ + h₂`, all classes
algebraic: `H⁰(T) = H⁰(Y_T) = H²(Y_T) = H⁴(T) = ℚ`, `H²(T) = ℚ h₁ ⊕ ℚ h₂`,
`φ_*1 = h₁ + h₂`, `φ^*(u h₁ + v h₂) = u + v`, `L_T = (h₁ + h₂) ∪ −`, `L_Y = 2` (`ξ² = 2`),
`[Λ_{ℙ¹}] = 1 = [T]`. -/
noncomputable def p1p1 : Model ℚ ℚ ℚ ℚ (ℚ × ℚ) ℚ where
  pull := LinearMap.id
  pull₁ := LinearMap.fst ℚ ℚ ℚ + LinearMap.snd ℚ ℚ ℚ
  push₀ := LinearMap.id.prod LinearMap.id
  push₁ := LinearMap.id
  L₁ := LinearMap.id.prod LinearMap.id
  L₂ := LinearMap.fst ℚ ℚ ℚ + LinearMap.snd ℚ ℚ ℚ
  LY := (2 : ℚ) • LinearMap.id
  Λ₁ := LinearMap.fst ℚ ℚ ℚ
  Λ₂ := (1 / 2 : ℚ) • LinearMap.id.prod LinearMap.id
  ZV := ⊤
  ZW := ⊤
  ZW₁ := ⊤
  ZU₁ := ⊤
  ZU₂ := ⊤
  BX := True
  BY := True
  lam := 1
  fac₀ _ := rfl
  fac₁ _ := rfl
  proj w := by
    change w + w = (2 : ℚ) • w
    rw [two_smul]
  restr x := by
    change (2 : ℚ) • x = x + x
    rw [two_smul]
  weak_pull := ⟨fun _ _ h => h, fun y => ⟨y, rfl⟩⟩
  weak_push := ⟨fun _ _ h => h, fun y => ⟨y, rfl⟩⟩
  hard_Y := by
    refine ⟨fun a b h => ?_, fun y => ⟨y / 2, ?_⟩⟩
    · have h' : (2 : ℚ) * a = 2 * b := h
      linarith
    · change (2 : ℚ) * (y / 2) = y
      ring
  hard_T := by
    refine ⟨fun a b h => ?_, fun y => ⟨y / 2, ?_⟩⟩
    · have h' : a + a = b + b := h
      linarith
    · change y / 2 + y / 2 = y
      ring
  Λ₁_L₁ _ := rfl
  Λ₂_L₂ x := by
    change ((1 / 2 : ℚ) • (x + x), (1 / 2 : ℚ) • (x + x)) = (x, x)
    congr 1 <;> rw [smul_eq_mul] <;> ring
  pull_mem _ _ := Submodule.mem_top
  pull₁_mem _ _ := Submodule.mem_top
  push₀_mem _ _ := Submodule.mem_top
  push₁_mem _ _ := Submodule.mem_top
  L₁_mem _ _ := Submodule.mem_top
  L₂_mem _ _ := Submodule.mem_top
  LY_mem _ _ := Submodule.mem_top
  bX_iff := iff_of_true trivial Submodule.mem_top
  kleiman _ := Submodule.mem_top
  bY_of_bX _ := trivial
  product _ := ⟨fun _ _ => Submodule.mem_top, fun _ _ => Submodule.mem_top⟩

/-- On `ℙ¹ × ℙ¹`, `A″⁰` at the typed index fails: `h₁` is not `φ_*` of a class of `H⁰(Y_T)`, whose
image is the line of `h₁ + h₂`. -/
theorem p1p1_not_aDoublePrimeZeroTyped : ¬ p1p1.ADoublePrimeZeroTyped := by
  intro h
  obtain ⟨w, -, hw⟩ := h (1, 0) Submodule.mem_top
  have h1 : w = 1 := congrArg Prod.fst hw
  have h0 : w = 0 := congrArg Prod.snd hw
  exact one_ne_zero (h1.symm.trans h0)

/-- **The Proposition of p. 49 with the typed index is false**: on `ℙ¹ × ℙ¹`, `B(ℙ¹)` holds and
`A″⁰(ℙ¹ × ℙ¹)` at the typed index `2i = 2n − 2` fails. -/
@[montpellier "16, 49"]
theorem p1p1_typedProposition_false : ¬ p1p1.TypedProposition :=
  fun h => p1p1_not_aDoublePrimeZeroTyped (h.1 trivial).2.2

/-- On `ℙ¹ × ℙ¹` the corrected Proposition holds. -/
theorem p1p1_correctedProposition : p1p1.CorrectedProposition :=
  ⟨p1p1.corrected_mp, fun _ => trivial⟩

/-! ## Odd dimension: the splitting is the conclusion -/

section Odd

variable {K V W U : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [AddCommGroup U] [Module K U]

/-- `n = 2r + 1` (16.48, the products `X × Y`, `Y × Z`, …), `L = φ_*φ^*`: given `A′⁰` and `A″⁰`,
`A⁰` holds iff the algebraic classes of the middle degree of the section split along
`Im φ^* ⊕ Ker φ_*` (hard Lefschetz is not used). -/
theorem aZero_odd_iff_split {p : V →ₗ[K] W} {q : W →ₗ[K] U}
    {ZV : Submodule K V} {ZW : Submodule K W} {ZU : Submodule K U}
    (hp : ∀ x ∈ ZV, p x ∈ ZW) (hq : ∀ y ∈ ZW, q y ∈ ZU)
    (hA' : ∀ x, p x ∈ ZW → x ∈ ZV) (hA'' : ∀ z ∈ ZU, ∃ y ∈ ZW, q y = z) :
    (∀ z ∈ ZU, ∃ x ∈ ZV, q (p x) = z) ↔
      ZW ≤ (ZW ⊓ LinearMap.range p) ⊔ (ZW ⊓ LinearMap.ker q) := by
  constructor
  · intro hA y hy
    obtain ⟨x, hx, he⟩ := hA _ (hq y hy)
    have hk : y - p x ∈ ZW ⊓ LinearMap.ker q :=
      Submodule.mem_inf.2 ⟨ZW.sub_mem hy (hp x hx), by simp [LinearMap.mem_ker, he]⟩
    have hr : p x ∈ ZW ⊓ LinearMap.range p := Submodule.mem_inf.2 ⟨hp x hx, x, rfl⟩
    have := Submodule.add_mem_sup hr hk
    rwa [add_sub_cancel] at this
  · intro hsplit z hz
    obtain ⟨y, hy, rfl⟩ := hA'' z hz
    obtain ⟨a, ha, e, he, rfl⟩ := Submodule.mem_sup.1 (hsplit hy)
    obtain ⟨x, rfl⟩ := (Submodule.mem_inf.1 ha).2
    refine ⟨x, hA' x (Submodule.mem_inf.1 ha).1, ?_⟩
    rw [map_add, LinearMap.mem_ker.1 (Submodule.mem_inf.1 he).2, add_zero]

end Odd

end Grothendieck.Folder16Proposition49
