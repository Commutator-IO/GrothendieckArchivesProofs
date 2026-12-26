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
# Folder 77, pp. 56–62: the mixed case through the Lean of folder 84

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

end Grothendieck.Folder77Mixed
