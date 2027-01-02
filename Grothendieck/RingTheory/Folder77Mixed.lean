/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.RingTheory.Folder77Extensions
public import Grothendieck.RingTheory.Folder84QuadCovers
import Grothendieck.Attr

/-!
# Folder 77, pp. 48, 56–62: the classification through the Lean of folder 84

The Theorem of p. 56 (`2` regular: quadratic covers `≃` triples `(L, 𝔇, b₀)`), its second
draft pp. 58–60 and the Corollaries of pp. 61–62 are, over an affine base, the Theorem of
folder 84, p. 48, whose Lean (`Folder84.lean`, `Folder84QuadCovers.lean`) has `L` invertible
rather than trivial. `Folder77Extensions.lean` states the case `L` trivial in coordinates
(`iso_unique`, `exists_c_iff`). This file states the pages of folder 77 through folder 84's
results, without changing either; the gluing over a non-affine `S` stays unformalised.

## Main results

* `page56_theorem`: the Theorem of p. 56 over an affine base, `L` invertible (folder 84's
  `theorem48`): every quadratic algebra comes from a triple, every triple occurs, and
  isomorphisms of triples lift to unique isomorphisms of algebras.
* `page58_full_faithful`: Theorem a) of p. 58, `L` invertible: an isomorphism `φ` of triples
  lifts to exactly one morphism of covers.
* `page61_cor1`: Corollary 1 of p. 61 (and Theorem b) of p. 58), affine: `(L, 𝔇, b₀)` is in the
  image iff some lift `b` of `b₀` has `b² ≡ 𝔇 (mod 4)`.
* `page61_cor2`: Corollary 2 of p. 61, affine and `L` trivial: if `2` is regular and `A/2A`
  reduced, `R[U]/(U² + bU + c) ≃ R[U]/(U² + b'U + c')` iff `𝔇' = ε²𝔇` for a unit `ε`: `b₀` is
  determined by `𝔇`.
* `page61_cor2_invertible`: Corollary 2 of p. 61, affine, `L` invertible: with `2` regular and
  `A/2A` reduced, `φ(𝔇) = 𝔇'` alone lifts to exactly one morphism of covers.
* `page48_theorem`: the Theorem of p. 48, affine, `L` invertible, `2` invertible: quadratic
  algebras are equivalent to pairs `(L, 𝔇)`, the canonical cover being `b = 0`, `c = -𝔇/4`.
* `iso_unique_iff_translates`: the change of splitting of `iso_unique` is folder 84's
  translation `Translates` with `t = -τ`.

## References

* A. Grothendieck, folders 77 and 84 of the Montpellier archive; register `docs/registers/
  quadriques-affines/` of the edition.
-/

@[expose] public section

open TensorProduct

namespace Grothendieck.Folder77Mixed

open Grothendieck.Folder84 Grothendieck.Folder84QuadCovers

universe u

variable {R : Type u} [CommRing R]

/-- The change of splitting of `Folder77Extensions.iso_unique` (`b' = b + 2τ`,
`c' = c + τb + τ²`) is folder 84's translation `V = U + t` with `t = -τ`. -/
theorem iso_unique_iff_translates (b c b' c' τ : R) :
    (b' = b + 2 * τ ∧ c' = c + τ * b + τ ^ 2) ↔ Translates b c b' c' (-τ) := by
  unfold Translates
  constructor
  · rintro ⟨hb, hc⟩
    exact ⟨by rw [hb]; ring, by rw [hc]; ring⟩
  · rintro ⟨hb, hc⟩
    exact ⟨by rw [hb]; ring, by rw [hc]; ring⟩

/-- **Corollary 2 of p. 61, affine, `L` trivial.** Let `2` be regular in `R` and `R/2R`
reduced (« `S₀` réduit »). Then `R[U]/(U² + bU + c)` and `R[U]/(U² + b'U + c')` are isomorphic
iff `𝔇' = ε²𝔇` for a unit `ε`: the condition `b' ≡ εb (mod 2)` of folder 84's
`qalg_iso_iff_disc` follows, `(b' - εb)²` lying in `2R`. -/
@[montpellier "77, 61"]
theorem page61_cor2 (h2 : ∀ x : R, 2 * x = 0 → x = 0)
    [IsReduced (R ⧸ Ideal.span {(2 : R)})] (b c b' c' : R) :
    Nonempty (QAlg b c ≃ₐ[R] QAlg b' c') ↔
      ∃ ε : Rˣ, disc b' c' = (ε : R) ^ 2 * disc b c := by
  rw [qalg_iso_iff_disc h2]
  refine ⟨fun ⟨ε, hε, _⟩ => ⟨ε, hε⟩, fun ⟨ε, hε⟩ => ⟨ε, hε, ?_⟩⟩
  unfold disc at hε
  have hsq : (b' - (ε : R) * b) ^ 2 =
      2 * ((ε : R) ^ 2 * b ^ 2 - (ε : R) * b * b' + 2 * c' - 2 * (ε : R) ^ 2 * c) := by
    linear_combination hε
  have hmk : Ideal.Quotient.mk (Ideal.span {(2 : R)}) (b' - (ε : R) * b) = 0 := by
    apply IsReduced.eq_zero
    refine ⟨2, ?_⟩
    rw [← map_pow, hsq, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton'.2 ⟨_, mul_comm _ _⟩
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton'] at hmk
  obtain ⟨s, hs⟩ := hmk
  exact ⟨s, by linear_combination -hs⟩

section Triplets

variable {L L' : Type u} [AddCommGroup L] [Module R L] [AddCommGroup L'] [Module R L']

/-- **Theorem a) of p. 58, `S` affine, `L` invertible** (folder 84's `triplet_full_faithful`).
Let `2` be regular. An isomorphism `φ : L ≅ L'` with `φ(𝔇) = 𝔇'` and `φ₀(b₀) = b'₀` lifts to
exactly one morphism `(φ, t)` of quadratic covers. -/
@[montpellier "77, 58"]
theorem page58_full_faithful (h2 : ∀ x : R, 2 * x = 0 → x = 0) [Module.Invertible R L']
    (b : L) (c : L ⊗[R] L) (b' : L') (c' : L' ⊗[R] L') (φ : L ≃ₗ[R] L')
    (hδ : TensorProduct.map (φ : L →ₗ[R] L') (φ : L →ₗ[R] L') (discL b c) = discL b' c')
    (hT : mod2 (φ : L →ₗ[R] L') (Submodule.Quotient.mk b) = Submodule.Quotient.mk b') :
    ∃! t : L', IsCoverHom b c b' c' φ t :=
  triplet_full_faithful h2 b c b' c' φ hδ hT

/-- **Corollary 1 of p. 61 and Theorem b) of p. 58, `S` affine.** A triple `(L, 𝔇, b₀)` comes
from a quadratic cover on `L` iff some lift `b` of `b₀` has `b² ≡ 𝔇 (mod 4)` (the `b₁` of
Corollary 1, `H¹(S₀, L₀) = 0` on an affine base). -/
@[montpellier "77, 61"]
theorem page61_cor1 (δ : L ⊗[R] L) (T₀ : L ⧸ twoL R L) :
    (∃ (b : L) (c : L ⊗[R] L), discL b c = δ ∧ Submodule.Quotient.mk b = T₀) ↔
      TripletCond δ T₀ := by
  refine ⟨?_, triplet_ess_surj δ T₀⟩
  rintro ⟨b, c, rfl, rfl⟩
  exact tripletCond_discL b c

/-- An element of a projective module all of whose coordinates lie in `2R` lies in `2L`. -/
theorem mem_twoL_of_dual [Module.Projective R L] {x : L}
    (h : ∀ f : Module.Dual R L, f x ∈ Ideal.span {(2 : R)}) : x ∈ twoL R L := by
  obtain ⟨s, hs⟩ := Module.projective_def'.1 (inferInstance : Module.Projective R L)
  have hx : x = Finsupp.linearCombination R id (s x) := by
    rw [← LinearMap.comp_apply, hs, LinearMap.id_apply]
  have hc : ∀ p, ∃ r : R, s x p = 2 * r := fun p => by
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.1 (h ((FunLike.evalLinearMap R (L →₀ R) p).comp s))
    exact ⟨r, ((mul_comm 2 r).trans hr).symm⟩
  choose r hr using hc
  refine mem_twoL.2 ⟨(s x).sum fun p _ => r p • p, ?_⟩
  conv_rhs => rw [hx, Finsupp.linearCombination_apply]
  rw [Finsupp.smul_sum]
  exact Finsupp.sum_congr fun p _ => by simp only [id, hr p, smul_smul]

/-- **Corollary 2 of p. 61, `S` affine, `L` invertible.** Let `2` be regular in `R` and `R/2R`
reduced (« `S₀` réduit »). An isomorphism `φ : L ≅ L'` with `φ(𝔇) = 𝔇'` lifts to exactly one
morphism of quadratic covers: `b₀` is determined by `𝔇`, the functor `Ω ↦ (L, 𝔇)` is fully
faithful. -/
@[montpellier "77, 61"]
theorem page61_cor2_invertible (h2 : ∀ x : R, 2 * x = 0 → x = 0)
    [IsReduced (R ⧸ Ideal.span {(2 : R)})] [Module.Invertible R L']
    (b : L) (c : L ⊗[R] L) (b' : L') (c' : L' ⊗[R] L') (φ : L ≃ₗ[R] L')
    (hδ : TensorProduct.map (φ : L →ₗ[R] L') (φ : L →ₗ[R] L') (discL b c) = discL b' c') :
    ∃! t : L', IsCoverHom b c b' c' φ t := by
  refine triplet_full_faithful h2 b c b' c' φ hδ ?_
  rw [mod2_mk, LinearEquiv.coe_toLinearMap, Submodule.Quotient.eq]
  apply mem_twoL_of_dual
  intro f
  set g : L' ⊗[R] L' →ₗ[R] R := TensorProduct.lift ((LinearMap.mul R R).compl₁₂ f f)
  have hg : ∀ x y : L', g (x ⊗ₜ y) = f x * f y := fun x y => rfl
  have e := congrArg g hδ
  simp only [discL, map_sub, map_smul, TensorProduct.map_tmul, LinearEquiv.coe_toLinearMap, hg,
    smul_eq_mul] at e
  have hsq : (f (φ b - b')) ^ 2 =
      2 * (2 * g (TensorProduct.map (φ : L →ₗ[R] L') (φ : L →ₗ[R] L') c) - 2 * g c'
        - f b' * f (φ b - b')) := by
    rw [map_sub]; linear_combination e
  have hmk : Ideal.Quotient.mk (Ideal.span {(2 : R)}) (f (φ b - b')) = 0 := by
    apply IsReduced.eq_zero
    refine ⟨2, ?_⟩
    rw [← map_pow, hsq, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton'.2 ⟨_, mul_comm _ _⟩
  exact Ideal.Quotient.eq_zero_iff_mem.1 hmk

end Triplets

/-- **Theorem of p. 56, `S` affine, `L` invertible** (folder 84's `theorem48`). Let `2` be
regular. (1) Every quadratic algebra is that of a cover `(L, b, c)` whose triple
`(L, 𝔇, b₀) = (L, b² - 4c, b mod 2)` has `b₀² ≡ 𝔇 (mod 4)`; (2) every such triple occurs;
(3) each isomorphism of triples comes from exactly one isomorphism of algebras, and (4) every
isomorphism of algebras gives one of triples. -/
@[montpellier "77, 56"]
theorem page56_theorem {L L' : Type u} [AddCommGroup L] [Module R L] [Module.Invertible R L]
    [AddCommGroup L'] [Module R L'] [Module.Invertible R L']
    (h2 : ∀ x : R, 2 * x = 0 → x = 0) :
    (∀ (A : Type u) [CommRing A] [Algebra R A] [Module.Finite R A] [Module.Projective R A],
      Module.rankAtStalk (R := R) A = 2 →
        ∃ (L : Type u) (_ : AddCommGroup L) (_ : Module R L) (_ : Module.Invertible R L)
          (b : L) (c : L ⊗[R] L), Nonempty (QuadAlg b c ≃ₐ[R] A) ∧
            TripletCond (discL b c) (Submodule.Quotient.mk b)) ∧
    (∀ (δ : L ⊗[R] L) (T₀ : L ⧸ twoL R L), TripletCond δ T₀ →
      ∃ (b : L) (c : L ⊗[R] L), discL b c = δ ∧ Submodule.Quotient.mk b = T₀) ∧
    ∀ (b : L) (c : L ⊗[R] L) (b' : L') (c' : L' ⊗[R] L'),
      (∀ φ : L ≃ₗ[R] L', map (φ : L →ₗ[R] L') (φ : L →ₗ[R] L') (discL b c) = discL b' c' →
        mod2 (φ : L →ₗ[R] L') (Submodule.Quotient.mk b) = Submodule.Quotient.mk b' →
        ∃! e : QuadAlg b' c' ≃ₐ[R] QuadAlg b c, ∃ t, e.toLinearEquiv = pull b c b' c' φ t) ∧
      ∀ e : QuadAlg b' c' ≃ₐ[R] QuadAlg b c, ∃ (φ : L ≃ₗ[R] L') (t : L'),
        e.toLinearEquiv = pull b c b' c' φ t ∧
        map (φ : L →ₗ[R] L') (φ : L →ₗ[R] L') (discL b c) = discL b' c' ∧
        mod2 (φ : L →ₗ[R] L') (Submodule.Quotient.mk b) = Submodule.Quotient.mk b' :=
  theorem48 h2

/-! ## Page 48: `2` invertible -/

section TwoInvertible

variable {L L' : Type u} [AddCommGroup L] [Module R L] [AddCommGroup L'] [Module R L']

/-- With `2` invertible, `2L = L`: `L₀ = 0`. -/
theorem twoL_eq_top [Invertible (2 : R)] : twoL R L = ⊤ :=
  eq_top_iff.2 fun x _ =>
    mem_twoL.2 ⟨(⅟(2 : R)) • x, by rw [smul_smul, mul_invOf_self, one_smul]⟩

/-- With `2` invertible, the condition on `b₀` is empty. -/
theorem mod2_eq_of_two_inv [Invertible (2 : R)] (φ : L →ₗ[R] L') (x : L) (y : L') :
    mod2 φ (Submodule.Quotient.mk x) = Submodule.Quotient.mk y := by
  rw [mod2_mk, Submodule.Quotient.eq, twoL_eq_top]
  trivial

/-- **Theorem of p. 48, `S` affine, `L` invertible.** Let `2` be invertible. (1) Every quadratic
algebra is that of a cover `(L, b, c)`; (2) (92) every `𝔇` is the discriminant of the canonical
cover `b = 0`, `c = -𝔇/4`; (3) an isomorphism `φ : L ≅ L'` with `φ(𝔇) = 𝔇'` comes from exactly
one isomorphism of algebras, and (4) every isomorphism of algebras gives one: quadratic algebras
are equivalent to pairs `(L, 𝔇)`. Folder 84's Theorem with `L/2L = 0`. -/
@[montpellier "77, 48"]
theorem page48_theorem [Invertible (2 : R)] [Module.Invertible R L] [Module.Invertible R L'] :
    (∀ (A : Type u) [CommRing A] [Algebra R A] [Module.Finite R A] [Module.Projective R A],
      Module.rankAtStalk (R := R) A = 2 →
        ∃ (L : Type u) (_ : AddCommGroup L) (_ : Module R L) (_ : Module.Invertible R L)
          (b : L) (c : L ⊗[R] L), Nonempty (QuadAlg b c ≃ₐ[R] A)) ∧
    (∀ δ : L ⊗[R] L, discL (0 : L) ((-(⅟2 * ⅟2) : R) • δ) = δ) ∧
    ∀ (b : L) (c : L ⊗[R] L) (b' : L') (c' : L' ⊗[R] L'),
      (∀ φ : L ≃ₗ[R] L', map (φ : L →ₗ[R] L') (φ : L →ₗ[R] L') (discL b c) = discL b' c' →
        ∃! e : QuadAlg b' c' ≃ₐ[R] QuadAlg b c, ∃ t, e.toLinearEquiv = pull b c b' c' φ t) ∧
      ∀ e : QuadAlg b' c' ≃ₐ[R] QuadAlg b c, ∃ (φ : L ≃ₗ[R] L') (t : L'),
        e.toLinearEquiv = pull b c b' c' φ t ∧
        map (φ : L →ₗ[R] L') (φ : L →ₗ[R] L') (discL b c) = discL b' c' := by
  have h2 : ∀ x : R, 2 * x = 0 → x = 0 := fun x hx => by
    rw [← one_mul x, ← invOf_mul_self (2 : R), mul_assoc, hx, mul_zero]
  obtain ⟨h1, -, h3⟩ := page56_theorem (L := L) (L' := L') h2
  refine ⟨fun A _ _ _ _ hA => ?_, fun δ => ?_, fun b c b' c' => ?_⟩
  · obtain ⟨L, i1, i2, i3, b, c, he, -⟩ := h1 A hA
    exact ⟨L, i1, i2, i3, b, c, he⟩
  · rw [discL, TensorProduct.tmul_zero, smul_smul, zero_sub, ← neg_smul]
    convert one_smul R δ
    linear_combination (2 * ⅟(2 : R) + 1) * mul_invOf_self (2 : R)
  · obtain ⟨h3a, h3b⟩ := h3 b c b' c'
    refine ⟨fun φ hφ => h3a φ hφ (mod2_eq_of_two_inv _ _ _), fun e => ?_⟩
    obtain ⟨φ, t, he, hφ, -⟩ := h3b e
    exact ⟨φ, t, he, hφ⟩

end TwoInvertible

end Grothendieck.Folder77Mixed
