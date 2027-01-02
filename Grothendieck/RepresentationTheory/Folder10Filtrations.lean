/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
import Grothendieck.Attr

/-!
# Folder 10, pages 61–97: numerical characters, and the Lie algebra of a ⊗-grading

Pages 61–65 (« Étude numérique des catégories tannakiennes ») attach to a tannakian category its
numerical characters; pages 88–98 study ⊗-filtrations of a fibre functor through a grading
`i : 𝔾_m → G`, its Lie algebra `𝔤 = ∑ 𝔤^α`, the parabolic `𝔭 = ∑_{α ≥ 0} 𝔤^α` and its unipotent
radical `𝔲 = ∑_{α > 0} 𝔤^α`.

## Main results

* `minimal_iff_single` (p. 63, b)): in `K^eff = ℕ^(Σ)`, the minimal non-zero elements are the
  basis elements, so `Σ` is recovered from the ordered group `K`.
* `dihedral_not_iso_quaternion` (p. 64): the groups `D₄` and `Q₈` are not isomorphic (they have
  6 and 2 elements of square 1). Together with the classical fact that they have the same
  character table — not formalised — this is the page's claim that the numerical characters do
  not determine the category, « même pour des groupes finis ».
* `bracket_mem_weight`, `mapsTo_eigenspace` (p. 96): for the grading operator `ξ` (the image of
  the generator of `Lie 𝔾_m`) acting on `V` and on `𝔤 ⊂ End V` by commutator,
  `[𝔤^α, 𝔤^β] ⊂ 𝔤^{α+β}` and `𝔤^α V^β ⊂ V^{α+β}`.
* `fil_stable`, `fil_shift` (p. 97): an `x ∈ 𝔤^α` with `α ≥ 0` preserves the filtration
  `Fil^p V = ∑_{β ≥ p} V^β`, and with `α > 0` it maps `Fil^p` into `Fil^{p+1}` (it induces `0` on
  `Gr`): the « il suffit » of `𝔭 = ∑_{α ≥ 0} 𝔤^α` and `𝔲 = ∑_{α > 0} 𝔤^α`.

## Not formalised

The necessity of these conditions for a faithful `V` (the step whose inequality is written the
wrong way on p. 97, errata), the passage to `P`, `U` as group schemes, nilpotency of `𝔥'`
(p. 90), the character tables of `D₄` and `Q₈`, and everything on gerbes.

## References

* A. Grothendieck, cote 10, pp. 63–64, 96–97; modernised reading `transcripts/10/10.modern.tex`
* N. Saavedra Rivano, *Catégories tannakiennes*, LNM 265, 1972, IV.
-/

@[expose] public section

namespace Grothendieck.Folder10.Filtrations

section Numerical

/-- Page 63, b): in `ℕ^(Σ)` the minimal non-zero elements are the `δ_σ`. -/
@[montpellier "10, 63"]
theorem minimal_iff_single {S : Type*} (x : S →₀ ℕ) :
    (x ≠ 0 ∧ ∀ y, y ≤ x → y ≠ 0 → y = x) ↔ ∃ σ, x = Finsupp.single σ 1 := by
  classical
  have hs : ∀ σ τ, (Finsupp.single σ 1 : S →₀ ℕ) τ = if σ = τ then 1 else 0 :=
    fun σ τ => Finsupp.single_apply.trans (if_congr eq_comm rfl rfl)
  constructor
  · rintro ⟨hx, hmin⟩
    obtain ⟨σ, hσ⟩ := Finsupp.ne_iff.mp hx
    rw [FunLike.coe_zero, Pi.zero_apply] at hσ
    refine ⟨σ, (hmin _ (fun τ => ?_) ?_).symm⟩
    · rw [hs]
      split_ifs with h
      · subst h; omega
      · exact Nat.zero_le _
    · intro h0
      have := congrArg (fun f : S →₀ ℕ => f σ) h0
      simp only [hs, ↓reduceIte, FunLike.coe_zero, Pi.zero_apply] at this
      exact one_ne_zero this
  · rintro ⟨σ, rfl⟩
    refine ⟨fun h0 => ?_, fun y hy hy0 => ?_⟩
    · have := congrArg (fun f : S →₀ ℕ => f σ) h0
      simp only [hs, ↓reduceIte, FunLike.coe_zero, Pi.zero_apply] at this
      exact one_ne_zero this
    obtain ⟨τ, hτ⟩ := Finsupp.ne_iff.mp hy0
    rw [FunLike.coe_zero, Pi.zero_apply] at hτ
    have hτσ : σ = τ := by
      by_contra h
      have := hy τ
      simp only [hs, h, ↓reduceIte] at this
      omega
    subst hτσ
    ext ρ
    have := hy ρ
    rw [hs] at this ⊢
    split_ifs at this ⊢ with h
    · subst h; omega
    · omega

/-- Page 64: `D₄` and `Q₈` are not isomorphic: `D₄` has six elements of square `1`, `Q₈` two. -/
@[montpellier "10, 64"]
theorem dihedral_not_iso_quaternion :
    IsEmpty (DihedralGroup 4 ≃* QuaternionGroup 2) := by
  constructor
  intro e
  have hD : (Finset.univ.filter fun g : DihedralGroup 4 => g ^ 2 = 1).card = 6 := by decide
  have hQ : (Finset.univ.filter fun g : QuaternionGroup 2 => g ^ 2 = 1).card = 2 := by decide
  have : (Finset.univ.filter fun g : DihedralGroup 4 => g ^ 2 = 1).card =
      (Finset.univ.filter fun g : QuaternionGroup 2 => g ^ 2 = 1).card := by
    apply Finset.card_bij (fun g _ => e g)
    · intro g hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
      rw [← map_pow, hg, map_one]
    · intro a _ b _ h; exact e.injective h
    · intro b hb
      refine ⟨e.symm b, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      rw [← map_pow, hb, map_one]
  omega

end Numerical

section Grading

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The weight space `𝔤^α = {x | [ξ, x] = α x}` of `End V` for the grading operator `ξ`. -/
def weight (ξ : Module.End K V) (α : K) : Submodule K (Module.End K V) where
  carrier := {x | ξ * x - x * ξ = α • x}
  add_mem' {x y} hx hy := by
    change ξ * x - x * ξ = α • x at hx
    change ξ * y - y * ξ = α • y at hy
    change ξ * (x + y) - (x + y) * ξ = α • (x + y)
    rw [mul_add, add_mul, smul_add, ← hx, ← hy]; abel
  zero_mem' := by
    change ξ * 0 - 0 * ξ = α • (0 : Module.End K V)
    simp
  smul_mem' c x hx := by
    change ξ * x - x * ξ = α • x at hx
    change ξ * (c • x) - (c • x) * ξ = α • (c • x)
    rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, hx, smul_comm]

/-- Page 96: `[𝔤^α, 𝔤^β] ⊂ 𝔤^{α+β}`. -/
@[montpellier "10, 96"]
theorem bracket_mem_weight {ξ x y : Module.End K V} {a b : K} (hx : x ∈ weight ξ a)
    (hy : y ∈ weight ξ b) : x * y - y * x ∈ weight ξ (a + b) := by
  change ξ * x - x * ξ = a • x at hx
  change ξ * y - y * ξ = b • y at hy
  change ξ * (x * y - y * x) - (x * y - y * x) * ξ = (a + b) • (x * y - y * x)
  have leib : ξ * (x * y - y * x) - (x * y - y * x) * ξ =
      (ξ * x - x * ξ) * y + x * (ξ * y - y * ξ) - ((ξ * y - y * ξ) * x + y * (ξ * x - x * ξ)) := by
    noncomm_ring
  rw [leib, hx, hy]
  simp only [smul_mul_assoc, mul_smul_comm, add_smul, smul_sub]
  abel

/-- Page 96: `𝔤^α V^β ⊂ V^{α+β}`. -/
@[montpellier "10, 96"]
theorem mapsTo_eigenspace {ξ x : Module.End K V} {a b : K} (hx : x ∈ weight ξ a) {v : V}
    (hv : v ∈ Module.End.eigenspace ξ b) : x v ∈ Module.End.eigenspace ξ (b + a) := by
  rw [Module.End.mem_eigenspace_iff] at hv ⊢
  have hx' : ξ * x - x * ξ = a • x := hx
  have := congrArg (fun f : Module.End K V => f v) hx'
  simp only [LinearMap.sub_apply, Module.End.mul_eq_comp, LinearMap.comp_apply,
    LinearMap.smul_apply, hv, map_smul] at this
  rw [add_smul, ← this]
  abel

/-- The filtration `Fil^p V = ∑_{β ≥ p} V^β` (integral weights). -/
def fil (ξ : Module.End K V) (p : ℤ) : Submodule K V :=
  ⨆ (β : ℤ) (_ : p ≤ β), Module.End.eigenspace ξ (β : K)

lemma map_fil_le {ξ x : Module.End K V} {a : ℤ} (hx : x ∈ weight ξ (a : K)) (p q : ℤ)
    (hpq : q ≤ p + a) : (fil ξ p).map x ≤ fil ξ q := by
  rw [fil, Submodule.map_iSup]
  refine iSup_le fun β => ?_
  rw [Submodule.map_iSup]
  refine iSup_le fun hβ => ?_
  rw [Submodule.map_le_iff_le_comap]
  intro v hv
  have := mapsTo_eigenspace hx hv
  rw [Submodule.mem_comap]
  have hcast : ((β : K) + (a : K)) = ((β + a : ℤ) : K) := by push_cast; ring
  rw [hcast] at this
  exact (le_iSup₂ (f := fun (β : ℤ) (_ : q ≤ β) => Module.End.eigenspace ξ (β : K)) (β + a)
    (by omega)) this

/-- Page 97: an `x ∈ 𝔤^α` with `α ≥ 0` preserves `Fil^p` (« il suffit que `x ∈ ∑_{α ≥ 0} 𝔤^α` »). -/
@[montpellier "10, 97"]
theorem fil_stable {ξ x : Module.End K V} {a : ℤ} (ha : 0 ≤ a) (hx : x ∈ weight ξ (a : K))
    (p : ℤ) : (fil ξ p).map x ≤ fil ξ p :=
  map_fil_le hx p p (by omega)

/-- Page 97: an `x ∈ 𝔤^α` with `α > 0` maps `Fil^p` into `Fil^{p+1}`, so it induces `0` on
`Gr^p`: the « il suffit » of `𝔲 = ∑_{α > 0} 𝔤^α`. -/
@[montpellier "10, 97"]
theorem fil_shift {ξ x : Module.End K V} {a : ℤ} (ha : 0 < a) (hx : x ∈ weight ξ (a : K))
    (p : ℤ) : (fil ξ p).map x ≤ fil ξ (p + 1) :=
  map_fil_le hx p (p + 1) (by omega)

end Grading

end Grothendieck.Folder10.Filtrations
