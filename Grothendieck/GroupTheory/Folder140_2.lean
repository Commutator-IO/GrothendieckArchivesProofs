/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
import Grothendieck.Attr

/-!
# Folder 140-2, page 567: `Ker(SL(2, ℤ/4) → SL(2, ℤ/2)) ≃ 𝔰𝔩(2, 𝔽₂)`

Folder 140-2 is the first part of *La Longue Marche à travers la théorie de Galois* (his pages
1–292). Its last pages (§ 37, « Modules des courbes elliptiques via Legendre ») compare the
level-4 and level-2 structures on elliptic curves, and page 567 (his page 291) states, as a
Proposition, that the kernel `SΓ_{4,2}` of the reduction `SL(2, ℤ/4) → SL(2, ℤ/2)` is the group
`𝔰𝔩(2, 𝔽₂)` of trace-zero matrices over `𝔽₂`, with the evident action of `SL(2, 𝔽₂)`; that the
subgroup `±1` corresponds to the scalar matrices; and that the quotient `SΓ′_{4,2}`, of order 4,
is `𝔽₂²` (« de façon idiote et pas canonique du tout »).

The page was located through the transcription of KokunoYumeto/grothendieck-longue-marche
(edition 18, `140-2_scan568`, AI-produced, checked by no person) and read on the Montpellier
facsimile; page numbers are ours (the archivists').

## Main results

* `liftM`: `A ↦ 1 + 2Ã`, from `2 × 2` matrices over `𝔽₂` to matrices over `ℤ/4`;
* `sGammaEquiv`: `Multiplicative 𝔰𝔩(2, 𝔽₂) ≃* SΓ_{4,2}`, by `A ↦ 1 + 2Ã`; `card_sGamma42`: it has
  order 8;
* `liftM_conj`: the isomorphism carries the conjugation by `g ∈ SL(2, ℤ/4)` on `SΓ_{4,2}` to the
  conjugation by its reduction `ḡ ∈ SL(2, 𝔽₂)` on `𝔰𝔩(2, 𝔽₂)` (« l'opération évidente »);
* `liftM_eq_pm_one_iff`: `±1` correspond to the scalars `0` and `1` of `𝔰𝔩(2, 𝔽₂)`;
* `quotEquiv`, `card_quot`: `𝔰𝔩(2, 𝔽₂)` modulo the scalars is `𝔽₂²`, by the off-diagonal entries,
  so `SΓ′_{4,2} = SΓ_{4,2}/±1` has order 4.

All the finite verifications are done by `decide`.

## Not formalised

The interpretation of `SΓ_{4,2}` as the Galois group of `M_{1,1}[4] → M_{1,1}[2]′` and the
marginal note on the four complements of the scalars and the lifts of `π_{0,3} → SL(2, ℤ)`.

## References

* A. Grothendieck, cote 140-2, p. 567 (his p. 291), formula (68); located via
  KokunoYumeto/grothendieck-longue-marche, edition 18, `140-2_scan568`;
  `docs/review/folder-140-inventory.md`
-/

@[expose] public section

namespace Grothendieck.Folder140_2

open Matrix

/-- The reduction `SL(2, ℤ/4) → SL(2, ℤ/2)`. -/
def red : SpecialLinearGroup (Fin 2) (ZMod 4) →* SpecialLinearGroup (Fin 2) (ZMod 2) :=
  SpecialLinearGroup.map (ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2))

/-- `SΓ_{4,2}`, the kernel of the reduction `SL(2, ℤ/4) → SL(2, ℤ/2)`. -/
@[montpellier "140-2, 567"]
abbrev SGamma42 : Subgroup (SpecialLinearGroup (Fin 2) (ZMod 4)) := red.ker

/-- `𝔰𝔩(2, 𝔽₂)`, the trace-zero `2 × 2` matrices over `𝔽₂`, as an additive group. -/
@[montpellier "140-2, 567"]
def sl2F2 : AddSubgroup (Matrix (Fin 2) (Fin 2) (ZMod 2)) where
  carrier := {A | A.trace = 0}
  add_mem' {A B} hA hB := by simp_all [trace_add]
  zero_mem' := by simp
  neg_mem' {A} hA := by simp_all [trace_neg]

instance : DecidablePred (· ∈ sl2F2) := fun A => inferInstanceAs (Decidable (A.trace = 0))

/-- `a ↦ 2ã`, the additive map `𝔽₂ → ℤ/4`. -/
def two : ZMod 2 →+ ZMod 4 where
  toFun a := 2 * (a.val : ZMod 4)
  map_zero' := rfl
  map_add' := by decide

/-- `A ↦ 1 + 2Ã`. -/
def liftM (A : Matrix (Fin 2) (Fin 2) (ZMod 2)) : Matrix (Fin 2) (Fin 2) (ZMod 4) :=
  1 + A.map two

lemma det_liftM : ∀ A : Matrix (Fin 2) (Fin 2) (ZMod 2), A.trace = 0 → (liftM A).det = 1 := by
  decide

lemma liftM_add : ∀ A B : Matrix (Fin 2) (Fin 2) (ZMod 2), liftM (A + B) = liftM A * liftM B := by
  decide

lemma liftM_injective : Function.Injective liftM := by
  intro A B h
  revert A B
  decide

/-- `A ↦ 1 + 2Ã` as a homomorphism `𝔰𝔩(2, 𝔽₂) → SL(2, ℤ/4)`. -/
def psi : Multiplicative sl2F2 →* SpecialLinearGroup (Fin 2) (ZMod 4) where
  toFun x := ⟨liftM (x.toAdd : Matrix (Fin 2) (Fin 2) (ZMod 2)), det_liftM _ x.toAdd.prop⟩
  map_one' := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  map_mul' x y := Subtype.ext (liftM_add _ _)

lemma psi_injective : Function.Injective psi := by
  intro x y h
  have h' : liftM (x.toAdd : Matrix (Fin 2) (Fin 2) (ZMod 2)) = liftM y.toAdd :=
    congrArg Subtype.val h
  exact Multiplicative.toAdd.injective (Subtype.ext (liftM_injective h'))

lemma red_liftM : ∀ A : Matrix (Fin 2) (Fin 2) (ZMod 2),
    (liftM A).map (ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2)) = 1 := by
  decide

set_option maxRecDepth 100000 in
lemma exists_liftM : ∀ M : Matrix (Fin 2) (Fin 2) (ZMod 4), M.det = 1 →
    M.map (ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2)) = 1 →
      ∃ A : Matrix (Fin 2) (Fin 2) (ZMod 2), A.trace = 0 ∧ liftM A = M := by
  decide

lemma range_psi : psi.range = SGamma42 := by
  ext g
  constructor
  · rintro ⟨x, rfl⟩
    rw [MonoidHom.mem_ker]
    exact Subtype.ext (red_liftM _)
  · intro hg
    rw [MonoidHom.mem_ker] at hg
    obtain ⟨A, hA, hAg⟩ := exists_liftM g g.prop (congrArg Subtype.val hg)
    exact ⟨Multiplicative.ofAdd ⟨A, hA⟩, Subtype.ext hAg⟩

/-- Proposition of page 567, (68): `SΓ_{4,2} = Ker(SL(2, ℤ/4) → SL(2, ℤ/2))` is isomorphic to
`𝔰𝔩(2, 𝔽₂)`, by `A ↦ 1 + 2Ã`. -/
@[montpellier "140-2, 567"]
noncomputable def sGammaEquiv : Multiplicative sl2F2 ≃* SGamma42 :=
  (MonoidHom.ofInjective psi_injective).trans (MulEquiv.subgroupCongr range_psi)

@[montpellier "140-2, 567"]
theorem sGammaEquiv_apply (x : Multiplicative sl2F2) :
    ((sGammaEquiv x : SpecialLinearGroup (Fin 2) (ZMod 4)) : Matrix (Fin 2) (Fin 2) (ZMod 4)) =
      liftM (x.toAdd : Matrix (Fin 2) (Fin 2) (ZMod 2)) :=
  rfl

lemma card_sl2F2 : Nat.card sl2F2 = 8 := by
  rw [Nat.card_eq_fintype_card]
  decide

/-- `SΓ_{4,2}` has order 8. -/
@[montpellier "140-2, 567"]
theorem card_sGamma42 : Nat.card SGamma42 = 8 := by
  rw [← Nat.card_congr sGammaEquiv.toEquiv, Nat.card_congr Multiplicative.toAdd, card_sl2F2]

/-- The « opération évidente » of `SL(2, 𝔽₂)` on `𝔰𝔩(2, 𝔽₂)`: conjugating `1 + 2Ã` by
`g ∈ SL(2, ℤ/4)` is `1 + 2B̃` for `B = ḡ A ḡ⁻¹`, `ḡ` the reduction of `g`. -/
@[montpellier "140-2, 567"]
theorem liftM_conj : ∀ (g : Matrix.SpecialLinearGroup (Fin 2) (ZMod 4))
    (A : Matrix (Fin 2) (Fin 2) (ZMod 2)),
    (g : Matrix (Fin 2) (Fin 2) (ZMod 4)) * liftM A *
        ((g⁻¹ : Matrix.SpecialLinearGroup (Fin 2) (ZMod 4)) : Matrix (Fin 2) (Fin 2) (ZMod 4)) =
      liftM ((red g : Matrix (Fin 2) (Fin 2) (ZMod 2)) * A *
          ((red g)⁻¹ : Matrix.SpecialLinearGroup (Fin 2) (ZMod 2))) := by
  decide

/-- The subgroup `±1` of `SΓ_{4,2}` corresponds to the scalar matrices `0` and `1` of
`𝔰𝔩(2, 𝔽₂)`. -/
@[montpellier "140-2, 567"]
theorem liftM_eq_pm_one_iff : ∀ A : Matrix (Fin 2) (Fin 2) (ZMod 2),
    (liftM A = 1 ∨ liftM A = -1) ↔ (A = 0 ∨ A = 1) := by
  decide

/-- The off-diagonal entries, `𝔰𝔩(2, 𝔽₂) → 𝔽₂²`; its kernel is the scalars. -/
def offDiag : sl2F2 →+ ZMod 2 × ZMod 2 where
  toFun A := ((A : Matrix (Fin 2) (Fin 2) (ZMod 2)) 0 1, (A : Matrix (Fin 2) (Fin 2) (ZMod 2)) 1 0)
  map_zero' := rfl
  map_add' _ _ := rfl

lemma offDiag_surjective : Function.Surjective offDiag := by
  rintro ⟨b, c⟩
  refine ⟨⟨!![0, b; c, 0], ?_⟩, rfl⟩
  change (!![0, b; c, 0] : Matrix (Fin 2) (Fin 2) (ZMod 2)).trace = 0
  simp [trace_fin_two]

/-- The kernel of `offDiag` is the scalars `0`, `1`, the image of `±1`. -/
@[montpellier "140-2, 567"]
theorem mem_ker_offDiag (A : sl2F2) :
    A ∈ offDiag.ker ↔ ((A : Matrix (Fin 2) (Fin 2) (ZMod 2)) = 0 ∨
      (A : Matrix (Fin 2) (Fin 2) (ZMod 2)) = 1) := by
  rw [AddMonoidHom.mem_ker]
  obtain ⟨A, hA⟩ := A
  change A.trace = 0 at hA
  revert A
  decide

/-- The quotient of `𝔰𝔩(2, 𝔽₂)` by the scalars, that is `SΓ′_{4,2} = SΓ_{4,2}/±1`, is `𝔽₂²`. -/
@[montpellier "140-2, 567"]
noncomputable def quotEquiv : sl2F2 ⧸ offDiag.ker ≃+ ZMod 2 × ZMod 2 :=
  QuotientAddGroup.quotientKerEquivOfSurjective offDiag offDiag_surjective

/-- `SΓ′_{4,2}` has order 4. -/
@[montpellier "140-2, 567"]
theorem card_quot : Nat.card (sl2F2 ⧸ offDiag.ker) = 4 := by
  rw [Nat.card_congr quotEquiv.toEquiv, Nat.card_eq_fintype_card]
  rfl

end Grothendieck.Folder140_2
