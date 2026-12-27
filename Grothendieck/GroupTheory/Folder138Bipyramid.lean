/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.GroupTheory.GroupAction.SubMulAction.OfStabilizer
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Data.ZMod.Basic
import Grothendieck.Attr

/-!
# Folder 138, pages 43 and 63

* P. 63: from six bijections `p_i^± : E^± → D_i`, where the indices `0, 1, 2` stand for the pairs
  `20, 01, 12`, the page forms the permutations `ρ_i^±` of `E^±` and the sets `S_i`.
  `rho_prod`: `ρ₂⁺ρ₁⁺ρ₀⁺ = id`; `quotEquiv`, `quotSymm`: `S_i ≃ E⁺/ρ_i⁺ ≃ E⁻/ρ_i⁻`. The page defines
  `S_i` only by a drawing; it is taken here as the amalgamated sum of `D_i` and `D_{i+1}`
  under `E⁺ ⊔ E⁻`, which is what the arrows of the drawing give when they commute.
* P. 43: `perm4_semidirect`: `𝔖₄` is the semidirect product of `𝔖₃` by `(ℤ/2)²`. The statement on
  the automorphisms of the octahedron is not treated.

## References

* A. Grothendieck, folder 138, pp. 43, 63, transcriptions `transcripts/138/batch-03.fr.tex` and
  `batch-04.fr.tex`. The facsimile was read.
-/

@[expose] public noncomputable section

namespace Grothendieck.Folder138

/-! ### Page 63 -/

section Bipyramid

variable {E E' : Type*} {D : Fin 3 → Type*}

/-- P. 63: `ρ_i⁺ = (p_{i+1}⁺)⁻¹ p_{i+1}⁻ (p_i⁻)⁻¹ p_i⁺`; the pairs `20, 01, 12` are numbered
`0, 1, 2`. With `p⁺` and `p⁻` exchanged, this is `ρ_i⁻`. -/
@[montpellier "138, 63"]
def rho (p : ∀ i, E ≃ D i) (q : ∀ i, E' ≃ D i) (i : Fin 3) : Equiv.Perm E :=
  (p i).trans ((q i).symm.trans ((q (i + 1)).trans (p (i + 1)).symm))

variable (p : ∀ i, E ≃ D i) (q : ∀ i, E' ≃ D i)

/-- P. 63: `ρ₂⁺ρ₁⁺ρ₀⁺ = id`. -/
@[montpellier "138, 63"]
theorem rho_prod : rho p q 2 * rho p q 1 * rho p q 0 = 1 := by
  ext x
  change (p 0).symm (q 0 ((q 2).symm (p 2 ((p 2).symm (q 2 ((q 1).symm (p 1 ((p 1).symm
    (q 1 ((q 0).symm (p 0 x))))))))))) = x
  simp

/-- The set `S_i`, the amalgamated sum of `D_i` and `D_{i+1}` under `E⁺ ⊔ E⁻`. -/
def S (i : Fin 3) : Type _ :=
  Quot fun x y : D i ⊕ D (i + 1) =>
    (∃ e, x = .inl (p i e) ∧ y = .inr (p (i + 1) e)) ∨
      ∃ e, x = .inl (q i e) ∧ y = .inr (q (i + 1) e)

variable {p q}

lemma S_plus (i : Fin 3) (e : E) :
    (Quot.mk _ (.inl (p i e)) : S p q i) = Quot.mk _ (.inr (p (i + 1) e)) :=
  Quot.sound (.inl ⟨e, rfl, rfl⟩)

lemma S_minus (i : Fin 3) (e : E') :
    (Quot.mk _ (.inl (q i e)) : S p q i) = Quot.mk _ (.inr (q (i + 1) e)) :=
  Quot.sound (.inr ⟨e, rfl, rfl⟩)

lemma rho_apply (i : Fin 3) (x : E) : p (i + 1) (rho p q i x) = q (i + 1) ((q i).symm (p i x)) :=
  (p (i + 1)).apply_symm_apply _

variable (p q)

/-- P. 63: `S_i ≃ E⁺/ρ_i⁺`, the class of `e` corresponding to that of `p_i⁺(e)`. -/
@[montpellier "138, 63"]
def quotEquiv (i : Fin 3) : (Quot fun x y : E => rho p q i x = y) ≃ S p q i where
  toFun := Quot.lift (fun e => Quot.mk _ (.inl (p i e))) (by
    rintro x _ rfl
    rw [S_plus i (rho p q i x), rho_apply, ← S_minus, Equiv.apply_symm_apply])
  invFun := Quot.lift
    (Sum.elim (fun d => Quot.mk _ ((p i).symm d)) fun d => Quot.mk _ ((p (i + 1)).symm d)) (by
      rintro _ _ (⟨e, rfl, rfl⟩ | ⟨e, rfl, rfl⟩)
      · simp
      · refine Quot.sound ?_
        rw [Equiv.eq_symm_apply, rho_apply, Equiv.apply_symm_apply, Equiv.symm_apply_apply])
  left_inv := by
    rintro ⟨x⟩
    exact congrArg (Quot.mk _) ((p i).symm_apply_apply x)
  right_inv := by
    rintro ⟨d | d⟩
    · change (Quot.mk _ (.inl (p i ((p i).symm d))) : S p q i) = _
      rw [Equiv.apply_symm_apply]
    · refine (S_plus i _).trans ?_
      rw [Equiv.apply_symm_apply]

/-- P. 63: `S_i ≃ E⁻/ρ_i⁻`, the class of `e` corresponding to that of `p_i⁻(e)`. -/
@[montpellier "138, 63"]
def quotSymm (i : Fin 3) : (Quot fun x y : E' => rho q p i x = y) ≃ S p q i :=
  (quotEquiv q p i).trans (Quot.congrRight fun _ _ => or_comm)

end Bipyramid

/-! ### Page 43 -/

/-- The four-group in `𝔖₄`. -/
def fourGroup : Subgroup (Equiv.Perm (Fin 4)) where
  carrier := {σ | σ ^ 2 = 1 ∧ (σ = 1 ∨ ∀ i, σ i ≠ i)}
  mul_mem' := by
    have h : ∀ σ τ : Equiv.Perm (Fin 4), (σ ^ 2 = 1 ∧ (σ = 1 ∨ ∀ i, σ i ≠ i)) →
      (τ ^ 2 = 1 ∧ (τ = 1 ∨ ∀ i, τ i ≠ i)) →
        ((σ * τ) ^ 2 = 1 ∧ (σ * τ = 1 ∨ ∀ i, (σ * τ) i ≠ i)) := by
      decide +kernel
    exact fun {_ _} h1 h2 => h _ _ h1 h2
  one_mem' := ⟨one_pow 2, .inl rfl⟩
  inv_mem' := by
    rintro σ ⟨h1, h2⟩
    have h3 : σ⁻¹ = σ := inv_eq_of_mul_eq_one_left ((sq σ).symm.trans h1)
    change σ⁻¹ ^ 2 = 1 ∧ (σ⁻¹ = 1 ∨ ∀ i, σ⁻¹ i ≠ i)
    rw [h3]
    exact ⟨h1, h2⟩

instance : DecidablePred (· ∈ fourGroup) := fun σ =>
  inferInstanceAs (Decidable (σ ^ 2 = 1 ∧ (σ = 1 ∨ ∀ i, σ i ≠ i)))

instance : fourGroup.Normal where
  conj_mem := by
    have h : ∀ σ : Equiv.Perm (Fin 4), σ ∈ fourGroup → ∀ g, g * σ * g⁻¹ ∈ fourGroup := by
      decide +kernel
    exact h

/-- The homomorphism from `(ℤ/2)²` to `𝔖₄` with image the four-group. -/
def fourHom : Multiplicative (ZMod 2 × ZMod 2) →* Equiv.Perm (Fin 4) where
  toFun x := (Equiv.swap 0 1 * Equiv.swap 2 3) ^ x.toAdd.1.val *
    (Equiv.swap 0 2 * Equiv.swap 1 3) ^ x.toAdd.2.val
  map_one' := by decide
  map_mul' := by decide +kernel

/-- The four-group is isomorphic to `(ℤ/2)²`. -/
def fourGroupEquiv : Multiplicative (ZMod 2 × ZMod 2) ≃* fourGroup :=
  have h : ∀ x, fourHom x ∈ fourGroup := by decide +kernel
  MulEquiv.ofBijective (fourHom.codRestrict fourGroup h) (by
    have h1 : ∀ x y, fourHom x = fourHom y → x = y := by decide +kernel
    have h2 : ∀ σ, σ ∈ fourGroup → ∃ x, fourHom x = σ := by decide +kernel
    refine ⟨fun x y hxy => h1 x y (congrArg Subtype.val hxy), fun σ => ?_⟩
    obtain ⟨x, hx⟩ := h2 σ σ.property
    exact ⟨x, Subtype.ext hx⟩)

/-- The embedding of `𝔖₃` in `𝔖₄` as the stabiliser of the last point. -/
def permThree : Equiv.Perm (Fin 3) →* Equiv.Perm (Fin 4) :=
  Equiv.Perm.extendDomainHom (Fin.castLEquiv (by decide : 3 ≤ 4))

/-- P. 43: `𝔖₄` is the semidirect product of `𝔖₃` by `(ℤ/2)²`; the second factor is the four-group
(`fourGroupEquiv`), on which `𝔖₃` acts by conjugation. -/
@[montpellier "138, 43"]
def perm4_semidirect :
    fourGroup ⋊[(MulAut.conjNormal (H := fourGroup)).comp permThree] Equiv.Perm (Fin 3) ≃*
      Equiv.Perm (Fin 4) :=
  MulEquiv.ofBijective (SemidirectProduct.lift
    (φ := (MulAut.conjNormal (H := fourGroup)).comp permThree) fourGroup.subtype permThree fun σ =>
    MonoidHom.ext fun v => MulAut.conjNormal_apply (permThree σ) v) (by
      refine (Nat.bijective_iff_injective_and_card _).2 ⟨fun x y hxy => ?_, ?_⟩
      · have hxy : (x.left : Equiv.Perm (Fin 4)) * permThree x.right =
          y.left * permThree y.right := hxy
        have h3 : ∀ σ, permThree σ 3 = 3 := fun σ =>
          Equiv.Perm.extendDomain_apply_not_subtype _ _ (by decide)
        have h4 : ∀ v ∈ fourGroup, ∀ w ∈ fourGroup, v 3 = w 3 → v = w := by decide +kernel
        have h5 := DFunLike.congr_fun hxy 3
        rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, h3, h3] at h5
        have h6 := h4 _ x.left.property _ y.left.property h5
        rw [h6] at hxy
        exact SemidirectProduct.ext (Subtype.ext h6)
          (Equiv.Perm.extendDomainHom_injective _ (mul_left_cancel hxy))
      · rw [Nat.card_congr SemidirectProduct.equivProd, Nat.card_prod,
          ← Nat.card_congr fourGroupEquiv.toEquiv]
        simp only [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_multiplicative,
          Fintype.card_prod, ZMod.card, Fintype.card_fin]
        decide)

end Grothendieck.Folder138
