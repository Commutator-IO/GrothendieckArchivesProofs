/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.RingTheory.Folder84Conjugation
import Grothendieck.Attr

/-!
# Folder 84: the product of three quadratic algebras (pages 115, 116)

For three quadratic algebras `Aᵢ` over `R` page 116 considers the algebra `B = A₁ ∧ A₂ ∧ A₃` of the
contracted product of the three double covers, the map `B → A₁ ⊗ A₂ ⊗ A₃`, and the group `Γ` of
order 4 formed of the automorphisms `σᵢ ⊗ σⱼ` of `A₁ ⊗ A₂ ⊗ A₃` (p. 115). It says that `B` is sent
into the invariants of `Γ`, and that `B → (A₁ ⊗ A₂ ⊗ A₃)^Γ` is an isomorphism if one excludes the
points of characteristic 2 where two at least of the `Aᵢ` are not étale.

Here `Aᵢ = R[Uᵢ]/(Uᵢ² + bᵢUᵢ + cᵢ)` is free on `(1, Uᵢ)`. At a point of characteristic 2 such an
algebra is étale if and only if `bᵢ ≠ 0`; so there is no excluded point if and only if
`(2, b₁b₂, b₁b₃, b₂b₃) = R`.

## Main results

* `tripleMap`: the map `B → A₁ ⊗ A₂ ⊗ A₃`, `B = (A₁ ∧ A₂) ∧ A₃`; `tripleMap_coords`: it sends `𝒰` to
  `4U₁U₂U₃ + 2(b₁U₂U₃ + b₂U₁U₃ + b₃U₁U₂) + b₂b₃U₁ + b₁b₃U₂ + b₁b₂U₃`.
* `tripleMap_mem_inv`: its image is invariant under `Γ` (always).
* `page116_iso`: if `(2, b₁b₂, b₁b₃, b₂b₃) = R`, it is an isomorphism onto the invariants of `Γ`.
* `tripleMap_injective_iff`: over any ring it is injective if and only if no `m ≠ 0` is killed by
  `4`, the `2bᵢ` and the `bᵢbⱼ`.
* `page116_exception`: the exclusion is necessary: `B ⊗ R/𝔪 → (A₁ ⊗ A₂ ⊗ A₃) ⊗ R/𝔪` is injective
  for every maximal ideal `𝔪` if and only if `(2, b₁b₂, b₁b₃, b₂b₃) = R`.

## Sources

The formula for the image of `𝒰` and the criterion are also in Book IV, Proposition 5.30, of the
text aiXiv 261217.000002, produced by an AI and checked by no person. The proof here is ours: the
coordinate on `𝒰` of an invariant element is written explicitly as a combination of its eight
coordinates.

## References

* A. Grothendieck, folder 84, pp. 115, 116
-/

@[expose] public section

namespace Grothendieck.Folder84Triple

open Folder84Conjugation TensorProduct

variable {R : Type*} [CommRing R]

/-- `A₁ ⊗ A₂ ⊗ A₃`. -/
abbrev T3 (b₁ c₁ b₂ c₂ b₃ c₃ : R) := QTens b₁ c₁ b₂ c₂ ⊗[R] QAlg b₃ c₃

/-- `B = (A₁ ∧ A₂) ∧ A₃`. -/
abbrev B3 (b₁ c₁ b₂ c₂ b₃ c₃ : R) :=
  QProd (b₁ * b₂) (c₁ * b₂ ^ 2 + c₂ * b₁ ^ 2 - 4 * c₁ * c₂) b₃ c₃

section Defs

variable (b₁ c₁ b₂ c₂ b₃ c₃ : R)

/-- The algebra map `B → A₁ ⊗ A₂ ⊗ A₃` of page 116. -/
noncomputable def tripleMap : B3 b₁ c₁ b₂ c₂ b₃ c₃ →ₐ[R] T3 b₁ c₁ b₂ c₂ b₃ c₃ :=
  (Algebra.TensorProduct.map (prodMap b₁ c₁ b₂ c₂) (AlgHom.id R (QAlg b₃ c₃))).comp
    (prodMap (b₁ * b₂) (c₁ * b₂ ^ 2 + c₂ * b₁ ^ 2 - 4 * c₁ * c₂) b₃ c₃)

/-- `τ₁ = id ⊗ σ₂ ⊗ σ₃` (page 115). -/
noncomputable def tau1 : T3 b₁ c₁ b₂ c₂ b₃ c₃ →ₐ[R] T3 b₁ c₁ b₂ c₂ b₃ c₃ :=
  Algebra.TensorProduct.map (sig2 b₁ c₁ b₂ c₂) (conj b₃ c₃)

/-- `τ₂ = σ₁ ⊗ id ⊗ σ₃` (page 115). -/
noncomputable def tau2 : T3 b₁ c₁ b₂ c₂ b₃ c₃ →ₐ[R] T3 b₁ c₁ b₂ c₂ b₃ c₃ :=
  Algebra.TensorProduct.map (sig1 b₁ c₁ b₂ c₂) (conj b₃ c₃)

/-- `τ₃ = σ₁ ⊗ σ₂ ⊗ id` (page 115). -/
noncomputable def tau3 : T3 b₁ c₁ b₂ c₂ b₃ c₃ →ₐ[R] T3 b₁ c₁ b₂ c₂ b₃ c₃ :=
  Algebra.TensorProduct.map (barT b₁ c₁ b₂ c₂) (AlgHom.id R _)

/-- The invariants `(A₁ ⊗ A₂ ⊗ A₃)^Γ`, `Γ = {1, τ₁, τ₂, τ₃}`. -/
noncomputable def inv : Subalgebra R (T3 b₁ c₁ b₂ c₂ b₃ c₃) :=
  AlgHom.equalizer (tau1 b₁ c₁ b₂ c₂ b₃ c₃) (AlgHom.id R _) ⊓
    (AlgHom.equalizer (tau2 b₁ c₁ b₂ c₂ b₃ c₃) (AlgHom.id R _) ⊓
      AlgHom.equalizer (tau3 b₁ c₁ b₂ c₂ b₃ c₃) (AlgHom.id R _))

/-- The element with coordinates `p, a₁, a₂, a₁₂` on `1, U₁, U₂, U₁U₂` and `a₃, a₁₃, a₂₃, w` on
`U₃, U₁U₃, U₂U₃, U₁U₂U₃`. -/
noncomputable def mk8 (p a₁ a₂ a₁₂ a₃ a₁₃ a₂₃ w : R) : T3 b₁ c₁ b₂ c₂ b₃ c₃ :=
  mk4 b₁ c₁ b₂ c₂ p a₁ a₂ a₁₂ ⊗ₜ[R] 1 + mk4 b₁ c₁ b₂ c₂ a₃ a₁₃ a₂₃ w ⊗ₜ[R] U b₃ c₃

end Defs

variable {b₁ c₁ b₂ c₂ b₃ c₃ : R}

theorem mem_inv {x : T3 b₁ c₁ b₂ c₂ b₃ c₃} : x ∈ inv b₁ c₁ b₂ c₂ b₃ c₃ ↔
    tau1 b₁ c₁ b₂ c₂ b₃ c₃ x = x ∧ tau2 b₁ c₁ b₂ c₂ b₃ c₃ x = x ∧
      tau3 b₁ c₁ b₂ c₂ b₃ c₃ x = x := Iff.rfl

theorem conj_U' : conj b₃ c₃ (U b₃ c₃) = (-b₃) • 1 - U b₃ c₃ := by
  rw [conj_U, zero_sub, Algebra.algebraMap_eq_smul_one]

theorem smul_mk4 (t p q r s : R) :
    t • mk4 b₁ c₁ b₂ c₂ p q r s = mk4 b₁ c₁ b₂ c₂ (t * p) (t * q) (t * r) (t * s) := by
  simp only [mk4]
  module

theorem mk4_sub (p q r s p' q' r' s' : R) :
    mk4 b₁ c₁ b₂ c₂ p q r s - mk4 b₁ c₁ b₂ c₂ p' q' r' s'
      = mk4 b₁ c₁ b₂ c₂ (p - p') (q - q') (r - r') (s - s') := by
  simp only [mk4]
  module

theorem conj_part (X Y : QTens b₁ c₁ b₂ c₂) :
    X ⊗ₜ[R] conj b₃ c₃ 1 + Y ⊗ₜ[R] conj b₃ c₃ (U b₃ c₃) =
      (X - b₃ • Y) ⊗ₜ[R] 1 + ((-1 : R) • Y) ⊗ₜ[R] U b₃ c₃ := by
  rw [map_one, conj_U', tmul_sub, tmul_smul, sub_tmul, smul_tmul', neg_smul, neg_smul, one_smul,
    neg_tmul, neg_tmul]
  abel

theorem tau1_mk8 (p a₁ a₂ a₁₂ a₃ a₁₃ a₂₃ w : R) :
    tau1 b₁ c₁ b₂ c₂ b₃ c₃ (mk8 b₁ c₁ b₂ c₂ b₃ c₃ p a₁ a₂ a₁₂ a₃ a₁₃ a₂₃ w) =
      mk8 b₁ c₁ b₂ c₂ b₃ c₃ (p - b₂ * a₂ - b₃ * (a₃ - b₂ * a₂₃))
        (a₁ - b₂ * a₁₂ - b₃ * (a₁₃ - b₂ * w)) (-a₂ - b₃ * -a₂₃) (-a₁₂ - b₃ * -w)
        (-1 * (a₃ - b₂ * a₂₃)) (-1 * (a₁₃ - b₂ * w)) (-1 * -a₂₃) (-1 * -w) := by
  rw [mk8, map_add, tau1, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul,
    sig2_mk4, sig2_mk4, conj_part, smul_mk4, smul_mk4, mk4_sub, mk8]

theorem tau2_mk8 (p a₁ a₂ a₁₂ a₃ a₁₃ a₂₃ w : R) :
    tau2 b₁ c₁ b₂ c₂ b₃ c₃ (mk8 b₁ c₁ b₂ c₂ b₃ c₃ p a₁ a₂ a₁₂ a₃ a₁₃ a₂₃ w) =
      mk8 b₁ c₁ b₂ c₂ b₃ c₃ (p - b₁ * a₁ - b₃ * (a₃ - b₁ * a₁₃)) (-a₁ - b₃ * -a₁₃)
        (a₂ - b₁ * a₁₂ - b₃ * (a₂₃ - b₁ * w)) (-a₁₂ - b₃ * -w)
        (-1 * (a₃ - b₁ * a₁₃)) (-1 * -a₁₃) (-1 * (a₂₃ - b₁ * w)) (-1 * -w) := by
  rw [mk8, map_add, tau2, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul,
    sig1_mk4, sig1_mk4, conj_part, smul_mk4, smul_mk4, mk4_sub, mk8]

theorem tau3_mk8 (p a₁ a₂ a₁₂ a₃ a₁₃ a₂₃ w : R) :
    tau3 b₁ c₁ b₂ c₂ b₃ c₃ (mk8 b₁ c₁ b₂ c₂ b₃ c₃ p a₁ a₂ a₁₂ a₃ a₁₃ a₂₃ w) =
      mk8 b₁ c₁ b₂ c₂ b₃ c₃ (p - b₁ * a₁ - b₂ * a₂ + b₁ * b₂ * a₁₂) (b₂ * a₁₂ - a₁)
        (b₁ * a₁₂ - a₂) a₁₂ (a₃ - b₁ * a₁₃ - b₂ * a₂₃ + b₁ * b₂ * w) (b₂ * w - a₁₃)
        (b₁ * w - a₂₃) w := by
  rw [mk8, map_add, tau3, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul,
    barT_mk4, barT_mk4, AlgHom.id_apply, AlgHom.id_apply, mk8]

/-- **Page 116.** The map `B → A₁ ⊗ A₂ ⊗ A₃` in coordinates. -/
theorem tripleMap_coords (l m : R) : tripleMap b₁ c₁ b₂ c₂ b₃ c₃
    (algebraMap R _ l + algebraMap R _ m * U _ _) = mk8 b₁ c₁ b₂ c₂ b₃ c₃ l (m * (b₂ * b₃))
      (m * (b₁ * b₃)) (m * (2 * b₃)) (m * (b₁ * b₂)) (m * (2 * b₂)) (m * (2 * b₁)) (m * 4) := by
  have hU : prodMap b₁ c₁ b₂ c₂ (U _ _) = mk4 b₁ c₁ b₂ c₂ 0 b₂ b₁ 2 := by
    have h := prodMap_mk4 b₁ c₁ b₂ c₂ 0 1
    rw [map_zero, map_one, zero_add, one_mul, one_mul, one_mul, mul_one] at h
    exact h
  have h1 : (1 : QTens b₁ c₁ b₂ c₂) = mk4 b₁ c₁ b₂ c₂ 1 0 0 0 := by
    rw [mk4, one_smul, zero_smul, zero_smul, zero_smul, add_zero, add_zero, add_zero]
    rfl
  rw [tripleMap, AlgHom.comp_apply, prodMap_coords]
  simp only [map_add, map_smul, Algebra.TensorProduct.map_tmul, map_one, hU, AlgHom.id_apply]
  rw [h1, smul_tmul', smul_tmul', smul_tmul', smul_tmul', smul_mk4, smul_mk4, smul_mk4, smul_mk4,
    ← add_tmul, add_assoc, ← add_tmul, mk4_add, mk4_add, mk8]
  congr 2 <;> refine mk4_ext ?_ ?_ ?_ ?_ <;> ring

/-- The exchange of `(x₁, …, x₈)` and of the element with these coordinates. -/
theorem mk8_inj [Nontrivial R] {p a₁ a₂ a₁₂ a₃ a₁₃ a₂₃ w p' a₁' a₂' a₁₂' a₃' a₁₃' a₂₃' w' : R}
    (h : mk8 b₁ c₁ b₂ c₂ b₃ c₃ p a₁ a₂ a₁₂ a₃ a₁₃ a₂₃ w =
      mk8 b₁ c₁ b₂ c₂ b₃ c₃ p' a₁' a₂' a₁₂' a₃' a₁₃' a₂₃' w') :
    (p = p' ∧ a₁ = a₁' ∧ a₂ = a₂' ∧ a₁₂ = a₁₂') ∧
      (a₃ = a₃' ∧ a₁₃ = a₁₃' ∧ a₂₃ = a₂₃' ∧ w = w') := by
  have key (X Y : QTens b₁ c₁ b₂ c₂) (k : Fin 2 × Fin 2) :
      ((tBasis b₁ c₁ b₂ c₂).tensorProduct (qBasis b₃ c₃)).repr (X ⊗ₜ[R] 1 + Y ⊗ₜ[R] U b₃ c₃)
        (k, 0) = (tBasis b₁ c₁ b₂ c₂).repr X k ∧
      ((tBasis b₁ c₁ b₂ c₂).tensorProduct (qBasis b₃ c₃)).repr (X ⊗ₜ[R] 1 + Y ⊗ₜ[R] U b₃ c₃)
        (k, 1) = (tBasis b₁ c₁ b₂ c₂).repr Y k := by
    rw [map_add, Finsupp.add_apply, Finsupp.add_apply]
    simp only [Module.Basis.tensorProduct_repr_tmul_apply, qBasis_repr_one, qBasis_repr_U]
    constructor <;> simp
  have e0 (k : Fin 2 × Fin 2) := (key _ _ k).1.symm.trans
    ((congrArg (fun x => ((tBasis b₁ c₁ b₂ c₂).tensorProduct (qBasis b₃ c₃)).repr x (k, 0))
      h).trans (key _ _ k).1)
  have e1 (k : Fin 2 × Fin 2) := (key _ _ k).2.symm.trans
    ((congrArg (fun x => ((tBasis b₁ c₁ b₂ c₂).tensorProduct (qBasis b₃ c₃)).repr x (k, 1))
      h).trans (key _ _ k).2)
  simp only [repr_mk4] at e0 e1
  exact ⟨⟨e0 (0, 0), e0 (1, 0), e0 (0, 1), e0 (1, 1)⟩,
    ⟨e1 (0, 0), e1 (1, 0), e1 (0, 1), e1 (1, 1)⟩⟩

theorem exists_mk8 [Nontrivial R] (x : T3 b₁ c₁ b₂ c₂ b₃ c₃) :
    ∃ p a₁ a₂ a₁₂ a₃ a₁₃ a₂₃ w, x = mk8 b₁ c₁ b₂ c₂ b₃ c₃ p a₁ a₂ a₁₂ a₃ a₁₃ a₂₃ w := by
  have h : ∃ X Y : QTens b₁ c₁ b₂ c₂, x = X ⊗ₜ[R] 1 + Y ⊗ₜ[R] U b₃ c₃ := by
    induction x using TensorProduct.inductionOn with
    | tmul X y =>
      obtain ⟨l, m, rfl⟩ := exists_coords b₃ c₃ y
      refine ⟨l • X, m • X, ?_⟩
      rw [tmul_add, ← Algebra.smul_def, Algebra.algebraMap_eq_smul_one, tmul_smul, tmul_smul,
        smul_tmul', smul_tmul']
    | add x y hx hy =>
      obtain ⟨X, Y, rfl⟩ := hx
      obtain ⟨X', Y', rfl⟩ := hy
      exact ⟨X + X', Y + Y', by rw [add_tmul, add_tmul]; abel⟩
  obtain ⟨X, Y, rfl⟩ := h
  obtain ⟨p, a₁, a₂, a₁₂, rfl⟩ := exists_mk4 b₁ c₁ b₂ c₂ X
  obtain ⟨a₃, a₁₃, a₂₃, w, rfl⟩ := exists_mk4 b₁ c₁ b₂ c₂ Y
  exact ⟨p, a₁, a₂, a₁₂, a₃, a₁₃, a₂₃, w, rfl⟩

/-- **Page 116.** The image of `B` is invariant under `Γ`. -/
@[montpellier "84, 116"]
theorem tripleMap_mem_inv (x : B3 b₁ c₁ b₂ c₂ b₃ c₃) :
    tripleMap b₁ c₁ b₂ c₂ b₃ c₃ x ∈ inv b₁ c₁ b₂ c₂ b₃ c₃ := by
  obtain ⟨l, m, rfl⟩ := exists_coords _ _ x
  rw [tripleMap_coords, mem_inv, tau1_mk8, tau2_mk8, tau3_mk8]
  refine ⟨?_, ?_, ?_⟩ <;> congr 1 <;> ring

/-- `B → A₁ ⊗ A₂ ⊗ A₃` is injective if and only if no `m ≠ 0` is killed by `4`, the `2bᵢ` and the
`bᵢbⱼ`. -/
theorem tripleMap_injective_iff [Nontrivial R] :
    Function.Injective (tripleMap b₁ c₁ b₂ c₂ b₃ c₃) ↔ ∀ m : R, m * 4 = 0 → m * (2 * b₁) = 0 →
      m * (2 * b₂) = 0 → m * (2 * b₃) = 0 → m * (b₁ * b₂) = 0 → m * (b₁ * b₃) = 0 →
        m * (b₂ * b₃) = 0 → m = 0 := by
  constructor
  · intro h m h4 h1 h2 h3 h12 h13 h23
    have e : tripleMap b₁ c₁ b₂ c₂ b₃ c₃ (algebraMap R _ 0 + algebraMap R _ m * U _ _) =
        tripleMap b₁ c₁ b₂ c₂ b₃ c₃ (algebraMap R _ 0 + algebraMap R _ 0 * U _ _) := by
      rw [tripleMap_coords, tripleMap_coords, h4, h1, h2, h3, h12, h13, h23]
      simp only [zero_mul]
    have e' := h e
    refine (coords_zero (e'.trans ?_)).2
    rw [map_zero, zero_mul, add_zero]
  · intro h
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨l, m, rfl⟩ := exists_coords _ _ x
    have h0 : tripleMap b₁ c₁ b₂ c₂ b₃ c₃ (algebraMap R _ 0 + algebraMap R _ 0 * U _ _) = 0 := by
      rw [map_zero, zero_mul, add_zero, map_zero]
    rw [← h0, tripleMap_coords, tripleMap_coords] at hx
    simp only [zero_mul] at hx
    obtain ⟨⟨hl, h23, h13, h3⟩, h12, h2, h1, h4⟩ := mk8_inj hx
    rw [hl, h m h4 h1 h2 h3 h12 h13 h23, map_zero, zero_mul, add_zero]

/-- The computation of `page116_iso`: the relations between the coordinates of an element invariant
under `Γ` give the coordinate `s` on `𝒰`. -/
theorem exists_coord {a₁ a₂ a₁₂ a₃ a₁₃ a₂₃ w α β₁₂ β₁₃ β₂₃ : R}
    (hJ : 2 * α + b₁ * b₂ * β₁₂ + b₁ * b₃ * β₁₃ + b₂ * b₃ * β₂₃ = 1)
    (h1 : 2 * a₁ = b₂ * a₁₂) (h1' : 2 * a₁ = b₃ * a₁₃) (h2 : 2 * a₂ = b₁ * a₁₂)
    (h2' : 2 * a₂ = b₃ * a₂₃) (h3 : 2 * a₃ = b₁ * a₁₃) (h3' : 2 * a₃ = b₂ * a₂₃)
    (h12 : 2 * a₁₂ = b₃ * w) (h13 : 2 * a₁₃ = b₂ * w) (h23 : 2 * a₂₃ = b₁ * w)
    (e12 : b₁ * a₁ = b₂ * a₂) (e13 : b₁ * a₁ = b₃ * a₃) :
    ∃ s, a₁ = s * (b₂ * b₃) ∧ a₂ = s * (b₁ * b₃) ∧ a₁₂ = s * (2 * b₃) ∧ a₃ = s * (b₁ * b₂) ∧
      a₁₃ = s * (2 * b₂) ∧ a₂₃ = s * (2 * b₁) ∧ w = s * 4 := by
  refine ⟨β₂₃ * a₁ + β₁₃ * a₂ + β₁₂ * a₃ +
    α * (α * w + β₁₂ * b₁ * a₁₃ + β₁₃ * b₁ * a₁₂ + β₂₃ * b₂ * a₁₂), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  grind

/-- **Page 116.** If there is no point of characteristic 2 where two at least of the `Aᵢ` are not
étale, that is if `(2, b₁b₂, b₁b₃, b₂b₃) = R`, then `B → (A₁ ⊗ A₂ ⊗ A₃)^Γ` is an isomorphism (for
`Aᵢ` free over `R` with basis `(1, Uᵢ)`). -/
@[montpellier "84, 116"]
theorem page116_iso (hJ : Ideal.span {2, b₁ * b₂, b₁ * b₃, b₂ * b₃} = (⊤ : Ideal R)) :
    Function.Injective (tripleMap b₁ c₁ b₂ c₂ b₃ c₃) ∧
      (tripleMap b₁ c₁ b₂ c₂ b₃ c₃).range = inv b₁ c₁ b₂ c₂ b₃ c₃ := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · have h1 := Module.subsingleton R (B3 b₁ c₁ b₂ c₂ b₃ c₃)
    have h2 := Module.subsingleton R (T3 b₁ c₁ b₂ c₂ b₃ c₃)
    exact ⟨Function.injective_of_subsingleton _, Subalgebra.ext fun x => by
      rw [Subsingleton.elim x 0]
      exact iff_of_true (zero_mem _) (zero_mem _)⟩
  have h1 : (1 : R) ∈ Ideal.span {2, b₁ * b₂, b₁ * b₃, b₂ * b₃} := hJ ▸ Submodule.mem_top
  simp only [Ideal.mem_span_insert, Ideal.mem_span_singleton'] at h1
  obtain ⟨α, _, ⟨β₁₂, _, ⟨β₁₃, _, ⟨β₂₃, rfl⟩, rfl⟩, rfl⟩, hJ'⟩ := h1
  refine ⟨tripleMap_injective_iff.2 fun m h4 h1 h2 h3 h12 h13 h23 => ?_, ?_⟩
  · have e2 : 2 * m = 0 := by
      linear_combination 2 * m * hJ' + α * h4 + 2 * β₁₂ * h12 + 2 * β₁₃ * h13 + 2 * β₂₃ * h23
    linear_combination m * hJ' + α * e2 + β₁₂ * h12 + β₁₃ * h13 + β₂₃ * h23
  · refine le_antisymm ?_ fun x hx => ?_
    · rintro _ ⟨x, rfl⟩
      exact tripleMap_mem_inv x
    · obtain ⟨p, a₁, a₂, a₁₂, a₃, a₁₃, a₂₃, w, rfl⟩ := exists_mk8 x
      rw [mem_inv, tau1_mk8, tau2_mk8, tau3_mk8] at hx
      obtain ⟨⟨-, -, f2, f12⟩, f3, f13, -, -⟩ := mk8_inj hx.1
      obtain ⟨⟨g0, g1, -, -⟩, g3, -, g23, -⟩ := mk8_inj hx.2.1
      obtain ⟨⟨k0, k1, k2, -⟩, -, -, -, -⟩ := mk8_inj hx.2.2
      obtain ⟨s, s1, s2, s12, s3, s13, s23, sw⟩ := exists_coord (b₁ := b₁) (b₂ := b₂) (b₃ := b₃)
        (a₁ := a₁) (a₂ := a₂) (a₁₂ := a₁₂) (a₃ := a₃) (a₁₃ := a₁₃) (a₂₃ := a₂₃) (w := w)
        (α := α) (β₁₂ := β₁₂) (β₁₃ := β₁₃) (β₂₃ := β₂₃)
        (by linear_combination -hJ') (by linear_combination -k1) (by linear_combination -g1)
        (by linear_combination -k2) (by linear_combination -f2) (by linear_combination -g3)
        (by linear_combination -f3) (by linear_combination -f12) (by linear_combination -f13)
        (by linear_combination -g23) (by linear_combination k0 - b₁ * k1)
        (by linear_combination g0 - b₁ * g1)
      refine ⟨algebraMap R _ p + algebraMap R _ s * U _ _, ?_⟩
      change tripleMap b₁ c₁ b₂ c₂ b₃ c₃ _ = _
      rw [tripleMap_coords, ← s1, ← s2, ← s12, ← s3, ← s13, ← s23, ← sw]

/-- The exclusion of page 116 is necessary: the map `B → A₁ ⊗ A₂ ⊗ A₃` is injective at every closed
point if and only if there is no point of characteristic 2 where two of the `bᵢ` vanish. -/
@[montpellier "84, 116"]
theorem page116_exception : (∀ m : Ideal R, m.IsMaximal →
    Function.Injective (tripleMap (Ideal.Quotient.mk m b₁) (Ideal.Quotient.mk m c₁)
      (Ideal.Quotient.mk m b₂) (Ideal.Quotient.mk m c₂) (Ideal.Quotient.mk m b₃)
      (Ideal.Quotient.mk m c₃))) ↔
    Ideal.span {2, b₁ * b₂, b₁ * b₃, b₂ * b₃} = (⊤ : Ideal R) := by
  constructor
  · intro H
    by_contra hne
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
    have : Nontrivial (R ⧸ m) := Ideal.Quotient.nontrivial_iff.2 hm.ne_top
    have mem (x : R) (hx : x ∈ ({2, b₁ * b₂, b₁ * b₃, b₂ * b₃} : Set R)) :
        Ideal.Quotient.mk m x = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (hle (Ideal.subset_span hx))
    have h2 : (2 : R ⧸ m) = 0 := by
      have := mem 2 (by simp)
      rwa [map_ofNat] at this
    have h12 := mem (b₁ * b₂) (by simp)
    have h13 := mem (b₁ * b₃) (by simp)
    have h23 := mem (b₂ * b₃) (by simp)
    rw [map_mul] at h12 h13 h23
    refine one_ne_zero (α := R ⧸ m) (tripleMap_injective_iff.1 (H m hm) 1 ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    · rw [one_mul]
      linear_combination 2 * h2
    · rw [h2, zero_mul, mul_zero]
    · rw [h2, zero_mul, mul_zero]
    · rw [h2, zero_mul, mul_zero]
    · rw [h12, mul_zero]
    · rw [h13, mul_zero]
    · rw [h23, mul_zero]
  · intro hJ m _
    refine (page116_iso ?_).1
    have h := congrArg (Ideal.map (Ideal.Quotient.mk m)) hJ
    rw [Ideal.map_span, Ideal.map_top] at h
    rw [← h]
    congr 1
    simp only [Set.image_insert_eq, Set.image_singleton, map_mul, map_ofNat]

end Grothendieck.Folder84Triple
