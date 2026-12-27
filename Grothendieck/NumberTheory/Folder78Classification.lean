/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import Grothendieck.NumberTheory.Folder78Normal
public import Grothendieck.NumberTheory.Folder78Realisations
import Grothendieck.Attr

/-!
# Folder 78, pages 64–65: every regular `n`-gon is some `Π_ζ`

Pages 64–65 of folder 78 (transcription `transcripts/78/batch-04.fr.tex`, reading
`transcripts/78/78.modern.tex`), Proposition a): over an algebraically closed field `k` of
characteristic `p ∤ n`, every pinned regular `n`-gon is some `Π_ζ`, i.e. in suitable affine
coordinates its vertices are `s_i = (ζ^i, ζ^{−i})` for a primitive `n`-th root of unity `ζ`.
Page numbers are those of the archive (our transcription).

The proof composes three results: the polygon is unimodular, since the improper polygon has
`2p` vertices (`Folder78Realisations.IsRegular.card_of_not_unimodular`); it is the polygon of
`u_α` in the universal coordinates (`IsRegular.unimodular_vertex`); `α ≠ ±2`, since `u_2` and
`u_{−2}` give `n = 0` in `k` (`Folder78Polygons.parabola_vertex`, `Folder78.strip_vertex`); and
then `u_α` has the normal form `diag(ζ, ζ⁻¹)` (`Folder78Normal.page62_alpha`, `page62`).

## Main results

* `page64`: for a finite regular polygon `(S, φ, u)` over an algebraically closed field with
  `n = |S|` invertible in `k`, and a vertex `s₀`, there are affine coordinates `E` and a
  primitive `n`-th root of unity `ζ` with `E(φ(uⁱ s₀)) = (ζ^i, ζ^{−i})`.

## References

* A. Grothendieck, folder 78 (Montpellier), pp. 62–65.
-/

@[expose] public section

namespace Grothendieck.Folder78Classification

open Equiv Folder78Flags Folder78Realisations Folder78Polygons Folder78Normal

variable {k : Type*} {V P : Type*} [Field k] [AddCommGroup V] [Module k V] [AddTorsor V P]
  {S : Type*} {φ : S → P} {u : Perm S}

/-- **Pages 64–65, Proposition a).** Over an algebraically closed field `k`, a finite regular
`n`-gon with `n` invertible in `k` (`p ∤ n`) is some `Π_ζ`: for each vertex `s₀` there are affine
coordinates `E` and a primitive `n`-th root of unity `ζ` with `E(φ(uⁱ s₀)) = (ζ^i, ζ^{−i})`. -/
@[montpellier "78, 64–65"]
theorem page64 [IsAlgClosed k] [Finite S] (hP : IsRegular k φ u) (hN : (Nat.card S : k) ≠ 0)
    (s₀ : S) : ∃ (E : P ≃ᵃ[k] k × k) (ζ : k), IsPrimitiveRoot ζ (Nat.card S) ∧
      ∀ i : ℤ, E (φ ((u ^ i) s₀)) = (ζ ^ i, ζ⁻¹ ^ i) := by
  have hU : IsUnimodular k φ u := by
    by_contra hU
    obtain ⟨-, -, hc⟩ := IsRegular.card_of_not_unimodular hP hU
    apply hN
    rw [hc, Nat.cast_mul, ringChar.Nat.cast_ringChar, mul_zero]
  obtain ⟨e, α, hv, -, -⟩ := IsRegular.unimodular_vertex hP hU s₀
  have hs0 : e (φ s₀) = (0, 0) := by
    have := hv 0
    rwa [zpow_zero, Perm.one_apply, Folder78.s_zero] at this
  have hper : ∀ m : ℤ, (Nat.card S : ℤ) ∣ m → Folder78.s α m = (0, 0) := fun m hm => by
    rw [← hv m, (IsCircular.zpow_apply_eq_self_iff hP.circular s₀ m).2 hm, hs0]
  have h2 : α ≠ 2 := by
    rintro rfl
    have := (parabola_vertex (k := k) (Nat.card S)).1
    rw [hper _ dvd_rfl, sub_self, Int.cast_natCast] at this
    exact hN this.symm
  have hm2 : α ≠ -2 := by
    rintro rfl
    have := (Folder78.strip_vertex (k := k) (Nat.card S)).1
    rw [hper _ (dvd_mul_left _ _), Int.cast_natCast] at this
    exact hN (congrArg Prod.snd this).symm
  obtain ⟨ζ, hζ0, hζ2, rfl⟩ := page62_alpha h2 hm2
  obtain ⟨e', -, -, he's, -⟩ := page62 hζ0 hζ2
  have hw : ∀ i : ℤ, (e.trans e') (φ ((u ^ i) s₀)) = (ζ ^ i, ζ⁻¹ ^ i) := fun i => by
    rw [AffineEquiv.trans_apply, hv, he's]
  have hw0 : (e.trans e') (φ s₀) = (1, 1) := by
    have := hw 0
    rwa [zpow_zero, Perm.one_apply, zpow_zero, zpow_zero] at this
  refine ⟨e.trans e', ζ, ⟨?_, fun l hl => ?_⟩, hw⟩
  · have := hw (Nat.card S)
    rw [(IsCircular.zpow_apply_eq_self_iff hP.circular s₀ _).2 dvd_rfl, hw0, zpow_natCast] at this
    exact (congrArg Prod.fst this).symm
  · have := hw l
    rw [zpow_natCast ζ, zpow_natCast ζ⁻¹, inv_pow, hl, inv_one, ← hw0] at this
    have h := hP.injective ((e.trans e').injective this)
    rw [IsCircular.zpow_apply_eq_self_iff hP.circular s₀] at h
    exact Int.natCast_dvd_natCast.1 h

end Grothendieck.Folder78Classification
