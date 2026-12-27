/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.GroupTheory.Folder144Formulary
import Grothendieck.Attr

/-!
# Folder 144, page 30: `SL(2, ℤ) = ℤ/6 *_{ℤ/2} ℤ/4`

`amalgSL` is the isomorphism of the amalgamated sum with `SL(2, ℤ)`; the generators of `ℤ/6` and
`ℤ/4` go to `ρ` and to `σ = σ_∞`, of orders `6` and `4`, and the one of `ℤ/2` to `ω = ρ³ = σ²`. The
cyclic groups are written multiplicatively. It is deduced from the presentation of `SL(2, ℤ)`
(`presSL`, `Folder140_1Modular`), and it restricts `amalgGL`, `GL(2, ℤ) = 𝔻₆ *_{𝔻₂} 𝔻₄`, which
stands on the next lines of the page and is in `Folder144Formulary`.

## References

* A. Grothendieck, folder 144, p. 30, transcription `transcripts/144/batch-02.fr.tex` (the page was
  read on the facsimile).
-/

@[expose] public noncomputable section

namespace Grothendieck.Folder144

open Folder140_1Modular Folder140_1Extensions
open scoped MatrixGroups

/-- The cyclic group of order `n`, written multiplicatively. -/
abbrev Cyc (n : ℕ) : Type := Multiplicative (ZMod n)

/-- The generator of `Cyc n`. -/
abbrev cgen (n : ℕ) : Cyc n := Multiplicative.ofAdd 1

/-- The homomorphism from the cyclic group of order `n` which sends the generator to `x`, where
`x ^ n = 1`. -/
def cycHom {G : Type*} [Group G] (n : ℕ) (x : G) (h : x ^ n = 1) : Cyc n →* G :=
  AddMonoidHom.toMultiplicativeLeft (ZMod.lift n ⟨zmultiplesHom (Additive G) (Additive.ofMul x), by
    rw [zmultiplesHom_apply, natCast_zsmul, ← ofMul_pow, h, ofMul_one]⟩)

theorem cycHom_cgen {G : Type*} [Group G] (n : ℕ) (x : G) (h : x ^ n = 1) :
    cycHom n x h (cgen n) = x := by
  have h1 := ZMod.lift_coe n ⟨zmultiplesHom (Additive G) (Additive.ofMul x), by
    rw [zmultiplesHom_apply, natCast_zsmul, ← ofMul_pow, h, ofMul_one]⟩ 1
  rw [Int.cast_one] at h1
  exact h1.trans (one_zsmul _)

theorem cyc_hom_ext {n : ℕ} {G : Type*} [Group G] {f g : Cyc n →* G}
    (h : f (cgen n) = g (cgen n)) : f = g := by
  refine MonoidHom.ext fun x => ?_
  obtain ⟨m, hm⟩ := ZMod.intCast_surjective x.toAdd
  have : x = cgen n ^ m := by
    rw [← ofAdd_zsmul, zsmul_one, hm, ofAdd_toAdd]
  rw [this, map_zpow, map_zpow, h]

/-- The inclusions `ℤ/2 → ℤ/6` and `ℤ/2 → ℤ/4`. -/
def inclC (i : Bool) : Cyc 2 →* Cyc (cond i 4 6) :=
  match i with
  | false => cycHom 2 (cgen 6 ^ 3) (by decide)
  | true => cycHom 2 (cgen 4 ^ 2) (by decide)

theorem inclC_cgen : inclC false (cgen 2) = cgen 6 ^ 3 ∧ inclC true (cgen 2) = cgen 4 ^ 2 :=
  ⟨cycHom_cgen 2 (cgen 6 ^ 3) (by decide), cycHom_cgen 2 (cgen 4 ^ 2) (by decide)⟩

theorem inclC_injective (i : Bool) : Function.Injective (inclC i) := by
  have h : ∀ x : Cyc 2, x = 1 ∨ x = cgen 2 := by decide
  rw [injective_iff_map_eq_one]
  intro x hx
  rcases h x with rfl | rfl
  · rfl
  · cases i
    · rw [inclC_cgen.1] at hx
      exact absurd hx (by decide)
    · rw [inclC_cgen.2] at hx
      exact absurd hx (by decide)

/-- The amalgamated sum `ℤ/6 *_{ℤ/2} ℤ/4`. -/
abbrev AmalgSL : Type := Monoid.PushoutI (G := fun i : Bool => Cyc (cond i 4 6)) inclC

/-- The class of an element of `ℤ/6` (`false`) or `ℤ/4` (`true`) in the sum. -/
def inC (i : Bool) : Cyc (cond i 4 6) →* AmalgSL := Monoid.PushoutI.of (φ := inclC) i

lemma inC_incl (x : Cyc 2) : inC false (inclC false x) = inC true (inclC true x) :=
  (Monoid.PushoutI.of_apply_eq_base (G := fun i : Bool => Cyc (cond i 4 6)) inclC false x).trans
    (Monoid.PushoutI.of_apply_eq_base (G := fun i : Bool => Cyc (cond i 4 6)) inclC true x).symm

/-- The homomorphisms from `ℤ/6` and `ℤ/4` to `SL(2, ℤ)`, given by `ρ` and `σ`; the `ρ` of p. 29 is
the inverse of the `rhoZ` of `Folder140_1Modular`. -/
def cToSL (i : Bool) : Cyc (cond i 4 6) →* SL(2, ℤ) :=
  match i with
  | false => cycHom 6 rhoZ⁻¹ (by decide +kernel)
  | true => cycHom 4 sigmaZ (by decide +kernel)

lemma cToSL_cgen : cToSL false (cgen 6) = rhoZ⁻¹ ∧ cToSL true (cgen 4) = sigmaZ :=
  ⟨cycHom_cgen 6 rhoZ⁻¹ (by decide +kernel), cycHom_cgen 4 sigmaZ (by decide +kernel)⟩

/-- The homomorphism from the amalgamated sum to `SL(2, ℤ)`. -/
def amalgToSL : AmalgSL →* SL(2, ℤ) :=
  Monoid.PushoutI.lift (φ := inclC) cToSL ((cToSL true).comp (inclC true)) (by
    rintro (_ | _)
    · refine cyc_hom_ext ?_
      rw [MonoidHom.comp_apply, MonoidHom.comp_apply, inclC_cgen.1, inclC_cgen.2, map_pow, map_pow]
      refine (congrArg (· ^ 3) cToSL_cgen.1).trans (Eq.trans ?_
        (congrArg (· ^ 2) cToSL_cgen.2).symm)
      decide +kernel
    · rfl)

lemma amalgToSL_inC (i : Bool) (x : Cyc (cond i 4 6)) : amalgToSL (inC i x) = cToSL i x :=
  Monoid.PushoutI.lift_of ..

lemma inC_relations : (inC false (cgen 6))⁻¹ ^ 3 = inC true (cgen 4) ^ 2 ∧
    (inC false (cgen 6))⁻¹ ^ 6 = 1 := by
  have h1 : inC false (cgen 6) ^ 3 = inC true (cgen 4) ^ 2 := by
    have h := inC_incl (cgen 2)
    rw [inclC_cgen.1, inclC_cgen.2, map_pow, map_pow] at h
    exact h
  have h2 : inC false (cgen 6) ^ 6 = 1 := by
    rw [← map_pow, show cgen 6 ^ 6 = 1 by decide]
    exact map_one _
  constructor
  · rw [← h1, inv_pow, inv_eq_iff_mul_eq_one, ← pow_add]
    exact h2
  · rw [inv_pow, h2, inv_one]

/-- P. 30: `SL(2, ℤ) = ℤ/6 *_{ℤ/2} ℤ/4`. -/
@[montpellier "144, 30"]
def amalgSL : AmalgSL ≃* SL(2, ℤ) :=
  MonoidHom.toMulEquiv amalgToSL
    (slLift (inC false (cgen 6))⁻¹ (inC true (cgen 4)) inC_relations.1 inC_relations.2)
    (by
      refine Monoid.PushoutI.hom_ext_nonempty fun i => ?_
      cases i
      · refine cyc_hom_ext ?_
        change slLift _ _ inC_relations.1 inC_relations.2
          (amalgToSL (inC false (cgen 6))) = inC false (cgen 6)
        rw [amalgToSL_inC, cToSL_cgen.1, map_inv, (slLift_rhoZ ..).1, inv_inv]
      · refine cyc_hom_ext ?_
        change slLift _ _ inC_relations.1 inC_relations.2
          (amalgToSL (inC true (cgen 4))) = inC true (cgen 4)
        rw [amalgToSL_inC, cToSL_cgen.2, (slLift_rhoZ ..).2])
    (by
      refine hom_ext_of_closure closure_rhoZ_sigmaZ ?_ ?_
      · rw [MonoidHom.comp_apply, (slLift_rhoZ ..).1, map_inv, amalgToSL_inC, cToSL_cgen.1, inv_inv]
        rfl
      · rw [MonoidHom.comp_apply, (slLift_rhoZ ..).2, amalgToSL_inC, cToSL_cgen.2]
        rfl)

/-- The generators of `ℤ/6`, `ℤ/4` and `ℤ/2` go to the matrices `ρ`, `σ_∞` and `ω` of p. 29. -/
@[montpellier "144, 30"]
theorem amalgSL_apply : (amalgSL (inC false (cgen 6)) : GL (Fin 2) ℤ) = rho ∧
    (amalgSL (inC true (cgen 4)) : GL (Fin 2) ℤ) = sig 2 ∧
    (amalgSL (inC false (inclC false (cgen 2))) : GL (Fin 2) ℤ) = omega := by
  have h1 : amalgSL (inC false (cgen 6)) = rhoZ⁻¹ := (amalgToSL_inC ..).trans cToSL_cgen.1
  have h2 : amalgSL (inC true (cgen 4)) = sigmaZ := (amalgToSL_inC ..).trans cToSL_cgen.2
  have h3 : amalgSL (inC false (inclC false (cgen 2))) = rhoZ⁻¹ ^ 3 := by
    rw [inclC_cgen.1, map_pow, map_pow]
    exact congrArg (· ^ 3) h1
  rw [h1, h2, h3]
  decide +kernel

end Grothendieck.Folder144
