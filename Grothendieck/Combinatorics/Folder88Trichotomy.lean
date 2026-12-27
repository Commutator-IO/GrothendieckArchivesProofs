/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.Combinatorics.Folder88
public import Grothendieck.Combinatorics.Folder88MapOrders
public import Grothendieck.Combinatorics.Folder88PingPong
public import TauCeti.GroupTheory.TriangleGroup.Dihedral
public import TauCeti.GroupTheory.TriangleGroup.Polyhedral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.GroupTheory.Perm.Closure
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.SetTheory.Cardinal.Free
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.LinearCombination
import Grothendieck.Attr

/-!
# Folder 88, page 14: the trichotomy for the groups `Γ_{p,q}`

On page 14 the standard maps `C_{p,q}` are sorted into spherical, Euclidean and hyperbolic, by
three lists of types, and the page adds a description of the three cases by the group `Γ_{p,q}`
alone: finite; infinite and solvable; containing a free subgroup on two generators, hence on `n`
generators for all `n`. `Folder88` checks the arithmetic of the lists. This file proves the
descriptions by the group, for the lists of the page, infinite orders included (written `0`).

## Main results

For an attained type `(p, q)` (`TypeAttained`):

* `finite_gammaPQ_iff`: `Γ_{p,q}` is finite if and only if `(p, q)` is in the first list.
* `infinite_and_isSolvable_iff`: `Γ_{p,q}` is infinite and solvable if and only if `(p, q)` is one
  of `(2, ∞)`, `(∞, 2)`, `(4, 4)`, `(3, 6)`, `(6, 3)`.
* `exists_freeGroup_two_iff`, `exists_freeGroup`: `Γ_{p,q}` contains a free group on two generators
  if and only if `(p, q)` is in none of these lists, and it then contains free groups on `n`
  generators for all `n`.

These are ours, or of the modern reading:

* `orientedEquiv`: the automorphisms of `C_{p,q}` which preserve the orientation (the kernel of the
  sign) form the triangle group `Δ(2, p, q)`, so that `Γ_{p,q}` has twice its order.
* `natCard_mul_eq`: in the spherical case `|Γ_{p,q}| (2p + 2q - pq) = 8pq`; so `4q` for `(2, q)`,
  `24` for `(3, 3)`, `48` for `(3, 4)` and `120` for `(3, 5)`.
* `not_isSolvable_three_five`: `Γ_{3,5}`, finite, is not solvable. So « non résoluble » alone would
  not describe the hyperbolic case; the page has, at `(c₂)`, « infini et non résoluble », which is
  `infinite_and_not_isSolvable_iff`. (The transcription has only « non », with doubt, for the
  overwritten words; « infini et non » was read on the facsimile.)

## Implementation notes

The infinite cases use the geometric representation of `Γ_{p,q}` (`Folder88MapOrders`) and
`Folder88PingPong`; no hyperbolic geometry is used. The finite ones use the coset enumerations of
Tau Ceti for `Δ(2, 3, n)`, `n = 3, 4, 5`.

## Not formalised

That `C_{p,q}` lies on the sphere, the plane or the hyperbolic plane in the three cases: see
`Folder88Geodesic`.

## References

* A. Grothendieck, Folder 88, page 14 (reading `transcripts/88/88.modern.tex`)
* H. S. M. Coxeter, W. O. J. Moser, *Generators and relations for discrete groups*, chapter 8
-/

@[expose] public section

namespace Grothendieck.Folder88.Maps

open TauCeti

variable {p q : ℕ}

/-! ### The three lists of page 14 -/

/-- For finite orders, `TypeAttained` is the condition `TypeAtteint` of `Folder88`. -/
theorem typeAttained_iff_typeAtteint (hp : p ≠ 0) (hq : q ≠ 0) :
    TypeAttained p q ↔ TypeAtteint p q := by
  simp only [TypeAttained, TypeAtteint, Nat.one_le_iff_ne_zero, ne_eq, hp, hq, not_false_eq_true,
    true_and]

/-- The spherical list of (6): `p = 2`, `q` finite; `q = 2`, `p` finite; and the five types of the
regular polyhedra. -/
def IsSpherical (p q : ℕ) : Prop :=
  (p = 2 ∧ q ≠ 0) ∨ (q = 2 ∧ p ≠ 0) ∨ (p = 3 ∧ q = 3) ∨ (p = 3 ∧ q = 4) ∨ (p = 4 ∧ q = 3) ∨
    (p = 3 ∧ q = 5) ∨ (p = 5 ∧ q = 3)

/-- The Euclidean list of (6): `(2, ∞)`, `(∞, 2)`, `(4, 4)`, `(3, 6)`, `(6, 3)`. -/
def IsEuclidean (p q : ℕ) : Prop :=
  (p = 2 ∧ q = 0) ∨ (p = 0 ∧ q = 2) ∨ (p = 4 ∧ q = 4) ∨ (p = 3 ∧ q = 6) ∨ (p = 6 ∧ q = 3)

/-- The hyperbolic types of (6): « les autres cas », among the attained types. -/
def IsHyperbolic (p q : ℕ) : Prop := TypeAttained p q ∧ ¬ IsSpherical p q ∧ ¬ IsEuclidean p q

/-- The hyperbolic types: both orders are at least `3` or infinite, and one of them is infinite or
`2(p + q) < pq` (`Folder88.hyperbolique_iff`). -/
theorem isHyperbolic_iff : IsHyperbolic p q ↔ (p = 0 ∨ 3 ≤ p) ∧ (q = 0 ∨ 3 ≤ q) ∧
    (p = 0 ∨ q = 0 ∨ 2 * (p + q) < p * q) := by
  constructor
  · rintro ⟨⟨h1, h2⟩, hs, he⟩
    have hp : p = 0 ∨ 3 ≤ p := by
      by_contra! hp
      obtain rfl | rfl : p = 1 ∨ p = 2 := by omega
      · exact hs (Or.inr (Or.inl ⟨h1 rfl, one_ne_zero⟩))
      · by_cases hq : q = 0
        · exact he (Or.inl ⟨rfl, hq⟩)
        · exact hs (Or.inl ⟨rfl, hq⟩)
    have hq : q = 0 ∨ 3 ≤ q := by
      by_contra! hq
      obtain rfl | rfl : q = 1 ∨ q = 2 := by omega
      · exact hs (Or.inl ⟨h2 rfl, one_ne_zero⟩)
      · by_cases hp : p = 0
        · exact he (Or.inr (Or.inl ⟨hp, rfl⟩))
        · exact hs (Or.inr (Or.inl ⟨rfl, hp⟩))
    refine ⟨hp, hq, ?_⟩
    by_contra! h
    obtain ⟨hp0, hq0, h⟩ := h
    have hp3 := hp.resolve_left hp0
    have hq3 := hq.resolve_left hq0
    have hp6 : p ≤ 6 := by nlinarith
    have hq6 : q ≤ 6 := by nlinarith
    interval_cases p <;> interval_cases q <;> simp_all [IsSpherical, IsEuclidean]
  · rintro ⟨hp, hq, h⟩
    refine ⟨⟨by omega, by omega⟩, ?_, ?_⟩
    · rintro (h' | h' | h' | h' | h' | h' | h')
      · omega
      · omega
      all_goals
        obtain ⟨rfl, rfl⟩ := h'
        omega
    · rintro (h' | h' | h' | h' | h')
      · omega
      · omega
      all_goals
        obtain ⟨rfl, rfl⟩ := h'
        omega

/-! ### The orientation-preserving subgroup is the triangle group `Δ(2, p, q)` -/

section Oriented

/-- The homomorphism `Δ(2, p, q) → Γ_{p,q}`, `x ↦ s₂s₀`, `y ↦ s₁s₂ = ρ_s`, `z ↦ s₀s₁ = ρ_f`. -/
def orientedHom (p q : ℕ) : TriangleGroup 2 p q →* GammaPQ p q :=
  TriangleGroup.lift (s p q 2 * s p q 0) (s p q 1 * s p q 2) (s p q 0 * s p q 1)
    (by
      have h := congrArg (·⁻¹) (s_zero_mul_two_sq p q)
      simpa only [← inv_pow, mul_inv_rev, s_inv, inv_one] using h)
    (s_one_mul_two_pow p q) (s_zero_mul_one_pow p q) (by simp [mul_assoc, s_mul_self])

/-- The action of `Γ_{p,q}` on the set `Δ(2, p, q)`: `s₁` acts by the mirror automorphism, `s₀` by
the mirror followed by the translation by `z`, `s₂` by the translation by `y` followed by the
mirror. -/
def permHom (p q : ℕ) : GammaPQ p q →* Equiv.Perm (TriangleGroup 2 p q) :=
  let m : Equiv.Perm (TriangleGroup 2 p q) := TriangleGroup.mirror.toEquiv
  let L : TriangleGroup 2 p q →* Equiv.Perm (TriangleGroup 2 p q) := MulAction.toPermHom _ _
  let f : Fin 3 → Equiv.Perm (TriangleGroup 2 p q) :=
    ![L (TriangleGroup.z 2 p q) * m, m, m * L (TriangleGroup.y 2 p q)]
  have hm : ∀ w, m w = TriangleGroup.mirror w := fun _ => rfl
  have hL : ∀ g w, L g w = g * w := fun _ _ => rfl
  have h12 : f 1 * f 2 = L (TriangleGroup.y 2 p q) := by ext w; simp [f, hm]
  have h01 : f 0 * f 1 = L (TriangleGroup.z 2 p q) := by ext w; simp [f, hm]
  have h02 : f 0 * f 2 = (L (TriangleGroup.x 2 p q))⁻¹ := by
    rw [← map_inv, ← eq_inv_of_mul_eq_one_left (TriangleGroup.z_mul_y_mul_x 2 p q)]
    ext w
    simp [f, hm, hL, mul_assoc]
  lift f
    (by
      intro i
      fin_cases i <;> ext w <;> simp [f, hm, hL])
    (by rw [h02, inv_pow, ← map_pow, TriangleGroup.x_pow, map_one, inv_one])
    (by rw [h12, ← map_pow, TriangleGroup.y_pow, map_one])
    (by rw [h01, ← map_pow, TriangleGroup.z_pow, map_one])

theorem permHom_s_one (w : TriangleGroup 2 p q) :
    permHom p q (s p q 1) w = TriangleGroup.mirror w := by
  unfold permHom
  exact congrArg (fun k : Equiv.Perm _ => k w) (lift_s _ _ _ _ _ 1)

theorem permHom_s_zero (w : TriangleGroup 2 p q) :
    permHom p q (s p q 0) w = TriangleGroup.z 2 p q * TriangleGroup.mirror w := by
  unfold permHom
  exact congrArg (fun k : Equiv.Perm _ => k w) (lift_s _ _ _ _ _ 0)

theorem permHom_s_two (w : TriangleGroup 2 p q) :
    permHom p q (s p q 2) w = TriangleGroup.mirror (TriangleGroup.y 2 p q * w) := by
  unfold permHom
  exact congrArg (fun k : Equiv.Perm _ => k w) (lift_s _ _ _ _ _ 2)

/-- `Δ(2, p, q)` acts on itself, through `Γ_{p,q}`, by left translations. -/
theorem permHom_orientedHom (g w : TriangleGroup 2 p q) :
    permHom p q (orientedHom p q g) w = g * w := by
  have h : (permHom p q).comp (orientedHom p q) = MulAction.toPermHom _ _ := by
    apply TriangleGroup.hom_ext
    · ext w
      rw [MonoidHom.comp_apply, orientedHom, TriangleGroup.lift_x, map_mul, Equiv.Perm.mul_apply,
        permHom_s_zero, permHom_s_two, map_mul, map_mul, TriangleGroup.mirror_mirror,
        TriangleGroup.mirror_y, TriangleGroup.mirror_z, ← mul_assoc, ← mul_inv_rev,
        inv_eq_of_mul_eq_one_right (TriangleGroup.z_mul_y_mul_x 2 p q)]
      rfl
    · ext w
      rw [MonoidHom.comp_apply, orientedHom, TriangleGroup.lift_y, map_mul, Equiv.Perm.mul_apply,
        permHom_s_two, permHom_s_one, TriangleGroup.mirror_mirror]
      rfl
  exact congrArg (fun k : _ →* Equiv.Perm _ => k g w) h

theorem orientedHom_injective (p q : ℕ) : Function.Injective (orientedHom p q) := by
  intro g g' h
  have h1 := permHom_orientedHom g 1
  rwa [h, permHom_orientedHom, mul_one, mul_one, eq_comm] at h1

theorem range_orientedHom (p q : ℕ) : (orientedHom p q).range = (sign p q).ker := by
  apply le_antisymm
  · rw [TriangleGroup.range_eq_closure, Subgroup.closure_le]
    rintro _ (rfl | rfl)
    · exact MonoidHom.mem_ker.2 (by simp [orientedHom])
    · exact MonoidHom.mem_ker.2 (by simp [orientedHom])
  · refine (PingPong.IsReflectionRep.ker_sign_le (closure_range_s p q) (s_mul_self p q)
      (sign p q) sign_s).trans ?_
    rw [Subgroup.closure_le]
    rintro _ (rfl | rfl)
    · exact ⟨TriangleGroup.z 2 p q, by simp [orientedHom]⟩
    · exact ⟨TriangleGroup.y 2 p q, by simp [orientedHom]⟩

/-- The group of the automorphisms of `C_{p,q}` which preserve the orientation, the kernel of the
sign `sᵢ ↦ -1`, is the triangle group `Δ(2, p, q) = ⟨x, y, z | x², y^p, z^q, zyx⟩`, for all orders
`p, q`, finite or infinite. Not on the leaf. -/
noncomputable def orientedEquiv (p q : ℕ) : TriangleGroup 2 p q ≃* (sign p q).ker :=
  (MonoidHom.ofInjective (orientedHom_injective p q)).trans
    (MulEquiv.subgroupCongr (range_orientedHom p q))

/-- The subgroup preserving the orientation has index `2`. -/
theorem index_ker_sign (p q : ℕ) : (sign p q).ker.index = 2 := by
  have h : Function.Surjective (sign p q) := by
    intro u
    rcases Int.units_eq_one_or u with rfl | rfl
    exacts [⟨1, map_one _⟩, ⟨s p q 0, sign_s 0⟩]
  rw [Subgroup.index_ker, MonoidHom.range_eq_top.2 h, Subgroup.card_top, Nat.card_eq_fintype_card]
  rfl

theorem natCard_gammaPQ (p q : ℕ) :
    Nat.card (GammaPQ p q) = 2 * Nat.card (TriangleGroup 2 p q) := by
  rw [← (sign p q).ker.card_mul_index, index_ker_sign, Nat.card_congr (orientedEquiv p q).toEquiv,
    mul_comm]

end Oriented

/-! ### Duality -/

/-- Duality of maps: `Γ_{p,q} ≃ Γ_{q,p}`, `sᵢ ↦ s_{2-i}`, exchanging vertices and faces. -/
def dualHom (p q : ℕ) : GammaPQ p q →* GammaPQ q p :=
  have hinv : ∀ (i j : Fin 3) (n : ℕ), (s q p i * s q p j) ^ n = 1 →
      (s q p j * s q p i) ^ n = 1 := fun i j n h => by
    rw [← inv_inj, ← inv_pow, mul_inv_rev, s_inv, s_inv, h, inv_one]
  lift (fun i => s q p i.rev) (fun i => s_mul_self q p i.rev)
    (hinv 0 2 2 (s_zero_mul_two_sq q p)) (hinv 0 1 p (s_zero_mul_one_pow q p))
    (hinv 1 2 q (s_one_mul_two_pow q p))

theorem dualHom_s (i : Fin 3) : dualHom p q (s p q i) = s q p i.rev := by
  unfold dualHom
  apply lift_s

theorem dualHom_dualHom (g : GammaPQ p q) : dualHom q p (dualHom p q g) = g := by
  have h : (dualHom q p).comp (dualHom p q) = MonoidHom.id _ := by
    refine hom_ext fun i => ?_
    rw [MonoidHom.comp_apply, dualHom_s, dualHom_s, Fin.rev_rev, MonoidHom.id_apply]
  exact congrArg (fun k : GammaPQ p q →* GammaPQ p q => k g) h

/-- Duality of maps: `Γ_{p,q} ≃ Γ_{q,p}`. Not on the leaf. -/
def dualEquiv (p q : ℕ) : GammaPQ p q ≃* GammaPQ q p where
  toFun := dualHom p q
  invFun := dualHom q p
  left_inv := dualHom_dualHom
  right_inv := dualHom_dualHom
  map_mul' := map_mul _

/-! ### The spherical types -/

/-- **The orders of the finite groups.** For a spherical type, `|Γ_{p,q}| (2(p + q) - pq) = 8pq`:
the order is `4q` for `(2, q)`, `24` for `(3, 3)`, `48` for `(3, 4)`, `120` for `(3, 5)`. The page
does not give the orders. -/
theorem natCard_mul_eq (h : IsSpherical p q) :
    (Nat.card (GammaPQ p q) : ℤ) * (2 * (p + q) - p * q) = 8 * p * q := by
  have h2 : ∀ q : ℕ, Nat.card (GammaPQ 2 q) = 4 * q := fun q => by
    rw [natCard_gammaPQ, TriangleGroup.natCard_two_two]; ring
  have h33 : Nat.card (GammaPQ 3 3) = 24 := by
    rw [natCard_gammaPQ, TriangleGroup.natCard_two_three_three]
  have h34 : Nat.card (GammaPQ 3 4) = 48 := by
    rw [natCard_gammaPQ, TriangleGroup.natCard_two_three_four]
  have h35 : Nat.card (GammaPQ 3 5) = 120 := by
    rw [natCard_gammaPQ, TriangleGroup.natCard_two_three_five]
  have hd : ∀ p q, Nat.card (GammaPQ p q) = Nat.card (GammaPQ q p) := fun p q =>
    Nat.card_congr (dualEquiv p q).toEquiv
  rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩
  · rw [h2]; push_cast; ring
  · rw [hd, h2]; push_cast; ring
  · rw [h33]; norm_num
  · rw [h34]; norm_num
  · rw [hd, h34]; norm_num
  · rw [h35]; norm_num
  · rw [hd, h35]; norm_num

theorem finite_of_isSpherical (h : IsSpherical p q) : Finite (GammaPQ p q) := by
  refine Nat.finite_of_card_ne_zero fun h0 => ?_
  have h1 := natCard_mul_eq h
  rw [h0, Nat.cast_zero, zero_mul, eq_comm, mul_eq_zero, mul_eq_zero] at h1
  rcases h with h | h | h | h | h | h | h <;> omega

/-! ### The infinite types: the numbers `2 cos(π/m)` -/

section Cos

open Real

/-- The coefficient `2 cos(π/m)` of the geometric representation (`2` for `m = 0`, that is `∞`). -/
noncomputable def coeff (m : ℕ) : ℝ := 2 * cos (π / m)

theorem coeff_zero : coeff 0 = 2 := by simp [coeff]

theorem coeff_two : coeff 2 = 0 := by simp [coeff]

theorem coeff_three : coeff 3 = 1 := by simp [coeff]

theorem coeff_four_sq : coeff 4 ^ 2 = 2 := by
  have h : √(2 : ℝ) ^ 2 = 2 := sq_sqrt (by norm_num)
  simp only [coeff, Nat.cast_ofNat, cos_pi_div_four]
  linear_combination h

theorem coeff_six_sq : coeff 6 ^ 2 = 3 := by
  have h : √(3 : ℝ) ^ 2 = 3 := sq_sqrt (by norm_num)
  simp only [coeff, Nat.cast_ofNat, cos_pi_div_six]
  linear_combination h

theorem coeff_mono {m n : ℕ} (hm : 3 ≤ m) (hmn : m ≤ n) : coeff m ≤ coeff n := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  unfold coeff
  gcongr
  refine cos_le_cos_of_nonneg_of_le_pi (by positivity) ?_ ?_
  · exact div_le_self pi_pos.le (by exact_mod_cast (by omega : 1 ≤ m))
  · gcongr

theorem one_le_coeff {m : ℕ} (hm : m = 0 ∨ 3 ≤ m) : 1 ≤ coeff m := by
  rcases hm with rfl | hm
  · rw [coeff_zero]; norm_num
  · exact coeff_three ▸ coeff_mono le_rfl hm

theorem two_le_coeff_sq {m : ℕ} (hm : m = 0 ∨ 4 ≤ m) : 2 ≤ coeff m ^ 2 := by
  rcases hm with rfl | hm
  · rw [coeff_zero]; norm_num
  · rw [← coeff_four_sq]
    have := one_le_coeff (m := 4) (by omega)
    exact pow_le_pow_left₀ (by linarith) (coeff_mono (by omega) hm) 2

theorem coeff_sq (m : ℕ) : coeff m ^ 2 = 2 + 2 * cos (2 * (π / m)) := by
  rw [coeff, cos_two_mul]; ring

/-- For the hyperbolic types `4cos²(π/p) + 4cos²(π/q) > 4`. -/
theorem four_lt_coeff (h : IsHyperbolic p q) : 4 < coeff q ^ 2 + coeff p ^ 2 := by
  obtain ⟨hp, hq, h⟩ := isHyperbolic_iff.1 h
  have h1 := one_le_coeff hp
  have h2 := one_le_coeff hq
  by_cases hp0 : p = 0
  · subst hp0; rw [coeff_zero]; nlinarith
  by_cases hq0 : q = 0
  · subst hq0; rw [coeff_zero]; nlinarith
  have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast hp.resolve_left hp0
  have hq3 : (3 : ℝ) ≤ q := by exact_mod_cast hq.resolve_left hq0
  have hpq : 2 * ((p : ℝ) + q) < p * q := by
    exact_mod_cast (h.resolve_left hp0).resolve_left hq0
  have key : 2 * (π / p) + 2 * (π / q) < π := by
    have : 2 * (π / p) + 2 * (π / q) = π * (2 * (p + q) / (p * q)) := by field_simp; ring
    rw [this]
    refine mul_lt_of_lt_one_right pi_pos ?_
    rwa [div_lt_one (by positivity)]
  have hq1 : 0 ≤ 2 * (π / q) := by positivity
  have hp1 : 0 ≤ 2 * (π / p) := by positivity
  have h3 := cos_lt_cos_of_nonneg_of_le_pi hp1 (by linarith) (by linarith :
    2 * (π / p) < π - 2 * (π / q))
  rw [cos_pi_sub] at h3
  rw [coeff_sq, coeff_sq]
  linarith

theorem coeff_mul_ne (h : IsHyperbolic p q) :
    coeff q ^ 2 * coeff p ^ 2 ≠ coeff q ^ 2 + coeff p ^ 2 := by
  have h4 := four_lt_coeff h
  obtain ⟨hp, hq, -⟩ := isHyperbolic_iff.1 h
  by_cases hp3 : p = 3
  · subst hp3; rw [coeff_three]; intro h5; linarith
  by_cases hq3 : q = 3
  · subst hq3; rw [coeff_three]; intro h5; linarith
  have h1 := two_le_coeff_sq (m := p) (by omega)
  have h2 := two_le_coeff_sq (m := q) (by omega)
  intro h5
  nlinarith

theorem four_eq_coeff (h : IsEuclidean p q) : coeff q ^ 2 + coeff p ^ 2 = 4 := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    norm_num [coeff_zero, coeff_two, coeff_three, coeff_four_sq, coeff_six_sq]

end Cos

/-- The geometric representation of `Γ_{p,q}`, in coordinates. -/
theorem exists_isReflectionRep (hp : p ≠ 1) (hq : q ≠ 1) :
    ∃ R : GammaPQ p q →* Module.End ℝ (Fin 3 → ℝ), Function.Injective R ∧
      PingPong.IsReflectionRep (coeff q) (coeff p) (s p q) R := by
  obtain ⟨R, hR, h⟩ := exists_faithful_reflections hp hq
  have e : ∀ i j, coxMatrix hp hq i j = (!![1, q, 2; q, 1, p; 2, p, 1] : Matrix _ _ ℕ) i j :=
    fun _ _ => rfl
  refine ⟨R, hR, ⟨fun v => ?_, fun v => ?_, fun v => ?_, closure_range_s p q, s_mul_self p q⟩⟩
  all_goals
    rw [h]
    ext j
    simp only [Fin.sum_univ_three, e]
    fin_cases j <;> simp [coeff]
    ring

/-! ### The trichotomy -/

theorem infinite_of_four_le (hp : p ≠ 1) (hq : q ≠ 1) (h : 4 ≤ coeff q ^ 2 + coeff p ^ 2) :
    Infinite (GammaPQ p q) := by
  obtain ⟨R, -, hR⟩ := exists_isReflectionRep hp hq
  rw [← not_finite_iff_infinite]
  intro hf
  exact hR.coxeter_pow_ne_one h _ (orderOf_pos (s p q 0 * s p q 1 * s p q 2)).ne'
    (pow_orderOf_eq_one _)

theorem isEuclidean_ne_one (h : IsEuclidean p q) : p ≠ 1 ∧ q ≠ 1 := by
  rcases h with h | h | h | h | h <;> omega

theorem isHyperbolic_ne_one (h : IsHyperbolic p q) : p ≠ 1 ∧ q ≠ 1 := by
  obtain ⟨hp, hq, -⟩ := isHyperbolic_iff.1 h
  omega

theorem infinite_of_isEuclidean (h : IsEuclidean p q) : Infinite (GammaPQ p q) :=
  infinite_of_four_le (isEuclidean_ne_one h).1 (isEuclidean_ne_one h).2 (four_eq_coeff h).ge

theorem infinite_of_isHyperbolic (h : IsHyperbolic p q) : Infinite (GammaPQ p q) :=
  infinite_of_four_le (isHyperbolic_ne_one h).1 (isHyperbolic_ne_one h).2 (four_lt_coeff h).le

/-- **(6), the spherical types.** For an attained type, `Γ_{p,q}` is finite if and only if `(p, q)`
is in the spherical list: `p = 2`, `q < ∞`; `q = 2`, `p < ∞`; `(3, 3)`, `(3, 4)`, `(4, 3)`,
`(3, 5)`, `(5, 3)`. As `Γ_{p,q}` is the set of bi-flags of `C_{p,q}`, this is also « `C_{p,q}`
finie ». -/
@[montpellier "88, 14"]
theorem finite_gammaPQ_iff (h : TypeAttained p q) : Finite (GammaPQ p q) ↔ IsSpherical p q := by
  refine ⟨fun hf => ?_, finite_of_isSpherical⟩
  by_contra hs
  by_cases he : IsEuclidean p q
  · exact (infinite_of_isEuclidean he).not_finite hf
  · exact (infinite_of_isHyperbolic ⟨h, hs, he⟩).not_finite hf

theorem isSolvable_of_isEuclidean (h : IsEuclidean p q) : Group.IsSolvable (GammaPQ p q) := by
  obtain ⟨R, hR, hR'⟩ := exists_isReflectionRep (isEuclidean_ne_one h).1 (isEuclidean_ne_one h).2
  exact hR'.isSolvable_of_radical (four_eq_coeff h) hR (sign p q) sign_s

/-- In a hyperbolic type `Γ_{p,q}` contains a free group on countably many generators. -/
theorem exists_freeGroup_nat (h : IsHyperbolic p q) :
    ∃ f : FreeGroup ℕ →* GammaPQ p q, Function.Injective f := by
  obtain ⟨R, -, hR⟩ := exists_isReflectionRep (isHyperbolic_ne_one h).1 (isHyperbolic_ne_one h).2
  obtain ⟨hp, hq, -⟩ := isHyperbolic_iff.1 h
  have h1 := one_le_coeff hp
  have h2 := one_le_coeff hq
  exact hR.exists_injective_freeGroup (by linarith) (by linarith) (four_lt_coeff h) (coeff_mul_ne h)

/-- **(6), `(c'₂)`.** In a hyperbolic type `Γ_{p,q}` contains a free group on `n` generators, for
all `n`. -/
@[montpellier "88, 14"]
theorem exists_freeGroup (h : IsHyperbolic p q) (n : ℕ) :
    ∃ f : FreeGroup (Fin n) →* GammaPQ p q, Function.Injective f := by
  obtain ⟨f, hf⟩ := exists_freeGroup_nat h
  exact ⟨f.comp (FreeGroup.map Fin.val), hf.comp (FreeGroup.map_injective Fin.val_injective)⟩

/-- The free group on two generators is not solvable: it maps onto the symmetric group `𝔖₅`. -/
theorem not_isSolvable_freeGroup_two : ¬ Group.IsSolvable (FreeGroup (Fin 2)) := by
  intro h
  let σ : Equiv.Perm (Fin 5) := finRotate 5
  let f : FreeGroup (Fin 2) →* Equiv.Perm (Fin 5) := FreeGroup.lift ![σ, Equiv.swap 0 (σ 0)]
  have hf : Function.Surjective f := by
    rw [← MonoidHom.range_eq_top, eq_top_iff, ← Equiv.Perm.closure_cycle_adjacent_swap
      (isCycle_finRotate (n := 3)) (support_finRotate (n := 3)) 0, Subgroup.closure_le]
    rintro _ (rfl | rfl)
    · exact ⟨FreeGroup.of 0, by simp [f, σ]⟩
    · exact ⟨FreeGroup.of 1, by simp [f, σ]⟩
  exact Equiv.Perm.not_isSolvable_fin_5 (Group.isSolvable_of_surjective hf)

theorem not_isSolvable_of_isHyperbolic (h : IsHyperbolic p q) :
    ¬ Group.IsSolvable (GammaPQ p q) := by
  intro hs
  obtain ⟨f, hf⟩ := exists_freeGroup h 2
  exact not_isSolvable_freeGroup_two (Group.isSolvable_of_isSolvable_injective hf)

/-- **(6), (b), the Euclidean types.** For an attained type, `Γ_{p,q}` is infinite and solvable if
and only if `(p, q)` is `(2, ∞)`, `(∞, 2)`, `(4, 4)`, `(3, 6)` or `(6, 3)`. -/
@[montpellier "88, 14"]
theorem infinite_and_isSolvable_iff (h : TypeAttained p q) :
    Infinite (GammaPQ p q) ∧ Group.IsSolvable (GammaPQ p q) ↔ IsEuclidean p q := by
  refine ⟨fun ⟨hi, hs⟩ => ?_, fun he => ⟨infinite_of_isEuclidean he, isSolvable_of_isEuclidean he⟩⟩
  by_contra he
  refine not_isSolvable_of_isHyperbolic ⟨h, fun hsph => ?_, he⟩ hs
  exact hi.not_finite (finite_of_isSpherical hsph)

/-- **(6), (c), the hyperbolic types.** For an attained type, `(p, q)` is in neither of the two
other lists if and only if `Γ_{p,q}` contains a free subgroup on two generators. -/
@[montpellier "88, 14"]
theorem exists_freeGroup_two_iff (h : TypeAttained p q) :
    (∃ f : FreeGroup (Fin 2) →* GammaPQ p q, Function.Injective f) ↔ IsHyperbolic p q := by
  refine ⟨fun ⟨f, hf⟩ => ⟨h, fun hs => ?_, fun he => ?_⟩, fun hh => exists_freeGroup hh 2⟩
  · have := finite_of_isSpherical hs
    exact (Finite.of_injective f hf).false
  · have := isSolvable_of_isEuclidean he
    exact not_isSolvable_freeGroup_two (Group.isSolvable_of_isSolvable_injective hf)

/-- For an attained type, `(p, q)` is hyperbolic if and only if `Γ_{p,q}` is infinite and not
solvable: `(c₂)` of the page, « `Γ_{p,q}` infini et non résoluble » (read on the facsimile). « Non
résoluble » alone would not be enough (`not_isSolvable_three_five`). -/
@[montpellier "88, 14"]
theorem infinite_and_not_isSolvable_iff (h : TypeAttained p q) :
    Infinite (GammaPQ p q) ∧ ¬ Group.IsSolvable (GammaPQ p q) ↔ IsHyperbolic p q := by
  refine ⟨fun ⟨hi, hs⟩ => ⟨h, fun hsph => hi.not_finite (finite_of_isSpherical hsph),
    fun he => hs (isSolvable_of_isEuclidean he)⟩,
    fun hh => ⟨infinite_of_isHyperbolic hh, not_isSolvable_of_isHyperbolic hh⟩⟩

/-- `Γ_{3,5}`, the group of the dodecahedron and the icosahedron, is finite but not solvable: it
contains the alternating group `𝔄₅`. Not on the leaf. -/
theorem not_isSolvable_three_five :
    Finite (GammaPQ 3 5) ∧ ¬ Group.IsSolvable (GammaPQ 3 5) := by
  refine ⟨finite_of_isSpherical (by simp [IsSpherical]), fun h => ?_⟩
  have h1 : Group.IsSolvable (TriangleGroup 2 3 5) :=
    Group.isSolvable_of_isSolvable_injective (orientedHom_injective 3 5)
  have h2 : Group.IsSolvable (alternatingGroup (Fin 5)) :=
    Group.isSolvable_of_surjective (f := TriangleGroup.equivIcosahedral.toMonoidHom)
      TriangleGroup.equivIcosahedral.surjective
  refine Equiv.Perm.not_isSolvable_fin_5 (Group.isSolvable_of_ker_le_range
    (alternatingGroup (Fin 5)).subtype Equiv.Perm.sign ?_)
  rw [Subgroup.range_subtype]
  exact le_rfl

end Grothendieck.Folder88.Maps
