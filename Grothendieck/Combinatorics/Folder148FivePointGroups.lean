/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.Combinatorics.Folder147AutomorphismGroups
public import Grothendieck.Combinatorics.Folder148FivePoints
public import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.LinearCombination
import Grothendieck.Attr

/-!
# Folder 148, page 33: the groups of the special systems of five points

`k` is an algebraically closed field of characteristic `0` and `V` a vector space of dimension `2`.
For a set `K` of points of the projective line `ℙ k V`, `automorphisms K` is the group of the
automorphisms of `(ℙ k V, K)`: the permutations of the projective line which come from `GL(V)` and
which leave `K` stable.

* `coordinates`: an element of `GL(V)` acts by `t ↦ (A t + B) / (C t + D)`.
* `automorphisms_five`, `automorphisms_four`, `automorphisms_three` (p. 33, (1), (2), (3)): the
  groups of `μ₅`, of `μ₄` and a pole, of `μ₃` and the two poles are `𝔻₅`, `ℤ/4` and `𝔻₃`.
* `five_points_groups`: if a set `K` of five points has an automorphism of order `ν ≥ 3`, then `ν`
  is `5`, `4` or `3` and the group of `K` is `𝔻₅`, `ℤ/4` or `𝔻₃` accordingly. Here `ν` need not be
  the greatest order, as on the page.

The page states the three groups without proof. The proof given here is ours: it writes that the
form of degree `5` which vanishes on `K` is preserved up to a factor.

## References

* A. Grothendieck, folder 148, p. 33, transcription `transcripts/148/batch-02.fr.tex` (the
  facsimile was read).
-/

@[expose] public section

open Module Projectivization
open scoped LinearAlgebra.Projectivization Pointwise

namespace Grothendieck.Folder148

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- The group of the automorphisms of the projective line which leave `K` stable. -/
def automorphisms (K : Set (ℙ k V)) : Subgroup (Equiv.Perm (ℙ k V)) :=
  (MulAction.stabilizer (LinearMap.GeneralLinearGroup k V) K).map (MulAction.toPermHom _ _)

theorem mem_automorphisms {K : Set (ℙ k V)} {p : Equiv.Perm (ℙ k V)} : p ∈ automorphisms K ↔
    ∃ g : LinearMap.GeneralLinearGroup k V, (∀ x, g • x ∈ K ↔ x ∈ K) ∧ ∀ x, p x = g • x := by
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact ⟨g, MulAction.mem_stabilizer_set.1 hg, fun _ => rfl⟩
  · rintro ⟨g, hg, h⟩
    exact ⟨g, MulAction.mem_stabilizer_set.2 hg, Equiv.ext fun x => (h x).symm⟩

/-- In the coordinate given by a basis, an element of `GL(V)` is `t ↦ (A t + B) / (C t + D)`, with
`A D - B C ≠ 0`. -/
theorem coordinates (b : Basis (Fin 2) k V) (g : LinearMap.GeneralLinearGroup k V) :
    ∃ A B C D : k, A * D - B * C ≠ 0 ∧
      (∀ t, C * t + D ≠ 0 → g • pt b t = pt b ((A * t + B) / (C * t + D))) ∧
      (∀ t, C * t + D = 0 → g • pt b t = far b) ∧ (C ≠ 0 → g • far b = pt b (A / C)) ∧
      (C = 0 → g • far b = far b) := by
  have e0 := b.sum_repr (g.val (b 0))
  have e1 := b.sum_repr (g.val (b 1))
  rw [Fin.sum_univ_two] at e0 e1
  have key : ∀ x y : k, g.val (x • b 0 + y • b 1) =
      (b.repr (g.val (b 1)) 0 * y + b.repr (g.val (b 0)) 0 * x) • b 0 +
        (b.repr (g.val (b 1)) 1 * y + b.repr (g.val (b 0)) 1 * x) • b 1 := by
    intro x y
    rw [map_add, map_smul, map_smul]
    nth_rw 1 [← e0, ← e1]
    module
  have hinj : Function.Injective g.val := (LinearMap.GeneralLinearGroup.toLinearEquiv g).injective
  generalize b.repr (g.val (b 1)) 1 = A at *
  generalize b.repr (g.val (b 0)) 1 = B at *
  generalize b.repr (g.val (b 1)) 0 = C at *
  generalize b.repr (g.val (b 0)) 0 = D at *
  have hker : ∀ x y : k, C * y + D * x = 0 → A * y + B * x = 0 → x = 0 ∧ y = 0 := by
    intro x y h1 h2
    have h3 := key x y
    rw [h1, h2, zero_smul, zero_smul, add_zero, ← map_zero g.val] at h3
    have h4 := hinj h3
    have h5 := congrArg (fun v => b.repr v 0) h4
    have h6 := congrArg (fun v => b.repr v 1) h4
    simp only [map_add, map_smul, Basis.repr_self, Finsupp.add_apply, Finsupp.smul_apply,
      map_zero, Finsupp.zero_apply] at h5 h6
    simpa using And.intro h5 h6
  refine ⟨A, B, C, D, fun h => ?_, fun t ht => ?_, fun t ht => ?_, fun hC => ?_, fun hC => ?_⟩
  · obtain ⟨hC, hD⟩ := hker C (-D) (by ring) (by linear_combination -h)
    obtain ⟨hA, -⟩ := hker A (-B) (by rw [hC, neg_eq_zero.1 hD]; ring) (by ring)
    have := hker 0 1 (by rw [hC]; ring) (by rw [hA]; ring)
    exact one_ne_zero this.2
  · refine (mk_eq_mk_iff' k _ _ _ _).2 ⟨C * t + D, ?_⟩
    change _ = g.val (b 0 + t • b 1)
    have h := key 1 t
    rw [one_smul] at h
    rw [h, smul_add, smul_smul, mul_div_cancel₀ _ ht, mul_one, mul_one]
  · refine (mk_eq_mk_iff' k _ _ _ _).2 ⟨A * t + B, ?_⟩
    change _ = g.val (b 0 + t • b 1)
    have h := key 1 t
    rw [one_smul] at h
    rw [h, mul_one, mul_one, ht, zero_smul, zero_add]
  · refine (mk_eq_mk_iff' k _ _ _ _).2 ⟨C, ?_⟩
    change _ = g.val _
    have h := key 0 1
    rw [zero_smul, zero_add, one_smul] at h
    rw [h, smul_add, smul_smul, mul_div_cancel₀ _ hC]
    simp
  · refine (mk_eq_mk_iff' k _ _ _ _).2 ⟨A, ?_⟩
    change _ = g.val _
    have h := key 0 1
    rw [zero_smul, zero_add, one_smul] at h
    rw [h, hC]
    simp

/-- The exchange of `t` and `t⁻¹`. -/
theorem exists_inversion (b : Basis (Fin 2) k V) : ∃ s : LinearMap.GeneralLinearGroup k V,
    (∀ t, t ≠ 0 → s • pt b t = pt b t⁻¹) ∧ s • pt b 0 = far b ∧ s • far b = pt b 0 := by
  refine ⟨.ofLinearEquiv (b.equiv b (Equiv.swap 0 1)), fun t ht => ?_, ?_, ?_⟩
  · refine (mk_eq_mk_iff' k _ _ _ _).2 ⟨t, ?_⟩
    change _ = b.equiv b (Equiv.swap 0 1) _
    simp [smul_smul, ht, add_comm]
  · refine (mk_eq_mk_iff' k _ _ _ _).2 ⟨1, ?_⟩
    change _ = b.equiv b (Equiv.swap 0 1) _
    simp
  · refine (mk_eq_mk_iff' k _ _ _ _).2 ⟨1, ?_⟩
    change _ = b.equiv b (Equiv.swap 0 1) _
    simp

section Roots

variable {ζ : k} {n : ℕ}

/-- A polynomial of degree `< n` which vanishes at the `n`-th roots of unity is zero. -/
theorem coeff_eq_zero (hζ : IsPrimitiveRoot ζ n) (c : Fin n → k)
    (h : ∀ t : k, t ^ n = 1 → ∑ i : Fin n, t ^ (i : ℕ) * c i = 0) (i : Fin n) : c i = 0 := by
  refine congrFun (Matrix.eq_zero_of_forall_index_sum_pow_mul_eq_zero
    (f := fun j : Fin n => ζ ^ (j : ℕ)) (fun i j e => Fin.ext (hζ.pow_inj i.isLt j.isLt e))
    fun j => h _ ?_) i
  rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]

variable [CharZero k] {A B C D : k}

theorem shape_five (hζ : IsPrimitiveRoot ζ 5) (hd : A * D - B * C ≠ 0)
    (h : ∀ t : k, t ^ 5 = 1 → (A * t + B) ^ 5 = (C * t + D) ^ 5) :
    (B = 0 ∧ C = 0) ∨ (A = 0 ∧ D = 0) := by
  have key := coeff_eq_zero hζ ![A ^ 5 + B ^ 5 - C ^ 5 - D ^ 5, 5 * (A * B ^ 4 - C * D ^ 4),
    10 * (A ^ 2 * B ^ 3 - C ^ 2 * D ^ 3), 10 * (A ^ 3 * B ^ 2 - C ^ 3 * D ^ 2),
    5 * (A ^ 4 * B - C ^ 4 * D)] fun t ht => by
      simp only [Fin.sum_univ_five, Matrix.cons_val]
      change t ^ 0 * _ + t ^ 1 * _ + t ^ 2 * _ + t ^ 3 * _ + t ^ 4 * _ = 0
      linear_combination h t ht - (A ^ 5 - C ^ 5) * ht
  have h3 : A ^ 3 * B ^ 2 = C ^ 3 * D ^ 2 := by
    have : 10 * (A ^ 3 * B ^ 2 - C ^ 3 * D ^ 2) = 0 := key 3
    linear_combination this / 10
  have h4 : A ^ 4 * B = C ^ 4 * D := by
    have : 5 * (A ^ 4 * B - C ^ 4 * D) = 0 := key 4
    linear_combination this / 5
  rcases eq_or_ne A 0 with rfl | hA
  · have hC : C ≠ 0 := by
      rintro rfl
      exact hd (by ring)
    refine .inr ⟨rfl, ?_⟩
    simpa [hC] using h4.symm
  rcases eq_or_ne B 0 with rfl | hB
  · have hD : D ≠ 0 := by
      rintro rfl
      exact hd (by ring)
    refine .inl ⟨rfl, ?_⟩
    simpa [hD] using h4.symm
  refine absurd ?_ hd
  have hCD : C ^ 4 * D ≠ 0 := h4 ▸ mul_ne_zero (pow_ne_zero 4 hA) hB
  have h5 : A ^ 3 * B * (C ^ 3 * D) * (A * D - B * C) = 0 := by
    linear_combination C ^ 3 * D ^ 2 * h4 - C ^ 4 * D * h3
  have h6 : C ^ 3 * D ≠ 0 := by
    intro h
    exact hCD (by linear_combination C * h)
  simpa only [mul_eq_zero, pow_eq_zero_iff, hA, hB, h6, false_or, or_false, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true] using h5

theorem shape_four (hζ : IsPrimitiveRoot ζ 4) (hd : A * D - B * C ≠ 0)
    (h0 : B * (B ^ 4 - D ^ 4) = 0)
    (h : ∀ t : k, t ^ 4 = 1 → (A * t + B) * ((A * t + B) ^ 4 - (C * t + D) ^ 4) = 0) :
    B = 0 ∧ C = 0 := by
  have key := coeff_eq_zero hζ ![5 * A ^ 4 * B - 4 * A * C ^ 3 * D - B * C ^ 4,
    A * (A ^ 4 - C ^ 4) + 5 * A * B ^ 4 - A * D ^ 4 - 4 * B * C * D ^ 3,
    10 * A ^ 2 * B ^ 3 - 4 * A * C * D ^ 3 - 6 * B * C ^ 2 * D ^ 2,
    10 * A ^ 3 * B ^ 2 - 6 * A * C ^ 2 * D ^ 2 - 4 * B * C ^ 3 * D] fun t ht => by
      simp only [Fin.sum_univ_four, Matrix.cons_val]
      change t ^ 0 * _ + t ^ 1 * _ + t ^ 2 * _ + t ^ 3 * _ = 0
      linear_combination h t ht - h0 - (A * (A ^ 4 - C ^ 4) * t +
        (5 * A ^ 4 * B - 4 * A * C ^ 3 * D - B * C ^ 4)) * ht
  have k0 : 5 * A ^ 4 * B - 4 * A * C ^ 3 * D - B * C ^ 4 = 0 := key 0
  have k2 : 10 * A ^ 2 * B ^ 3 - 4 * A * C * D ^ 3 - 6 * B * C ^ 2 * D ^ 2 = 0 := key 2
  have k3 : 10 * A ^ 3 * B ^ 2 - 6 * A * C ^ 2 * D ^ 2 - 4 * B * C ^ 3 * D = 0 := key 3
  rcases mul_eq_zero.1 h0 with rfl | h1
  · have hA : A ≠ 0 := by
      rintro rfl
      exact hd (by ring)
    have hD : D ≠ 0 := by
      rintro rfl
      exact hd (by ring)
    refine ⟨rfl, ?_⟩
    simpa [hA, hD] using k0
  · by_cases hD : D = 0
    · rw [hD] at h1
      have hB : B = 0 := by simpa using h1
      exact absurd (by rw [hD, hB]; ring) hd
    have h2 : 2 * D ^ 2 * (A * D - B * C) * (5 * (A * D) + 3 * (B * C)) = 0 := by
      linear_combination B * k2 - 10 * A ^ 2 * h1
    have h3 : 2 * D * (A * D - B * C) *
        (5 * (A * D) ^ 2 + 5 * (A * D) * (B * C) + 2 * (B * C) ^ 2) = 0 := by
      linear_combination B ^ 2 * k3 - 10 * A ^ 3 * h1
    have h4 : 5 * (A * D) + 3 * (B * C) = 0 := by simpa [hD, hd] using h2
    have h5 : 5 * (A * D) ^ 2 + 5 * (A * D) * (B * C) + 2 * (B * C) ^ 2 = 0 := by
      simpa [hD, hd] using h3
    have h6 : (B * C) ^ 2 = 0 := by
      linear_combination 5 / 4 * h5 - 5 / 4 * (A * D + 2 / 5 * (B * C)) * h4
    have h7 : B * C = 0 := by simpa using h6
    refine absurd ?_ hd
    linear_combination h4 / 5 - 8 / 5 * h7

theorem shape_three (hζ : IsPrimitiveRoot ζ 3) (hd : A * D - B * C ≠ 0)
    (h0 : B * D * (B ^ 3 - D ^ 3) = 0) (h1 : A * C * (A ^ 3 - C ^ 3) = 0)
    (h : ∀ t : k, t ^ 3 = 1 →
      (A * t + B) * (C * t + D) * ((A * t + B) ^ 3 - (C * t + D) ^ 3) = 0) :
    (B = 0 ∧ C = 0) ∨ (A = 0 ∧ D = 0) := by
  have key := coeff_eq_zero hζ
    ![4 * A ^ 3 * B * D + 6 * A ^ 2 * B ^ 2 * C - 4 * B * C ^ 3 * D - 6 * A * C ^ 2 * D ^ 2,
      A ^ 4 * D + 4 * A ^ 3 * B * C - B * C ^ 4 - 4 * A * C ^ 3 * D + B ^ 4 * C +
        4 * A * B ^ 3 * D - A * D ^ 4 - 4 * B * C * D ^ 3,
      6 * A ^ 2 * B ^ 2 * D + 4 * A * B ^ 3 * C - 6 * B * C ^ 2 * D ^ 2 - 4 * A * C * D ^ 3]
    fun t ht => by
      simp only [Fin.sum_univ_three, Matrix.cons_val]
      change t ^ 0 * _ + t ^ 1 * _ + t ^ 2 * _ = 0
      linear_combination h t ht - h0 - t ^ 5 * h1 - (4 * A ^ 3 * B * D + 6 * A ^ 2 * B ^ 2 * C -
        4 * B * C ^ 3 * D - 6 * A * C ^ 2 * D ^ 2 + t * (A ^ 4 * D + 4 * A ^ 3 * B * C -
          B * C ^ 4 - 4 * A * C ^ 3 * D)) * ht
  have k0 : 4 * A ^ 3 * B * D + 6 * A ^ 2 * B ^ 2 * C - 4 * B * C ^ 3 * D -
      6 * A * C ^ 2 * D ^ 2 = 0 := key 0
  have k2 : 6 * A ^ 2 * B ^ 2 * D + 4 * A * B ^ 3 * C - 6 * B * C ^ 2 * D ^ 2 -
      4 * A * C * D ^ 3 = 0 := key 2
  rcases eq_or_ne A 0 with rfl | hA
  · have hB : B ≠ 0 := by
      rintro rfl
      exact hd (by ring)
    have hC : C ≠ 0 := by
      rintro rfl
      exact hd (by ring)
    exact .inr ⟨rfl, by simpa [hB, hC] using k0⟩
  rcases eq_or_ne D 0 with rfl | hD
  · have hB : B ≠ 0 := by
      rintro rfl
      exact hd (by ring)
    have hC : C ≠ 0 := by
      rintro rfl
      exact hd (by ring)
    exact absurd (by simpa [hB, hC] using k0) hA
  rcases eq_or_ne B 0 with rfl | hB
  · exact .inl ⟨rfl, by simpa [hA, hD] using k0⟩
  rcases eq_or_ne C 0 with rfl | hC
  · exact .inl ⟨by simpa [hA, hD] using k0, rfl⟩
  have e0 : B ^ 3 - D ^ 3 = 0 := by simpa [hB, hD] using h0
  have e1 : A ^ 3 - C ^ 3 = 0 := by simpa [hA, hC] using h1
  have e2 : 6 * A * C * (A * B ^ 2 - C * D ^ 2) = 0 := by
    linear_combination k0 - 4 * B * D * e1
  have e3 : 6 * B * D * (A ^ 2 * B - C ^ 2 * D) = 0 := by
    linear_combination k2 - 4 * A * C * e0
  have e4 : A * B ^ 2 - C * D ^ 2 = 0 := by simpa [hA, hC] using e2
  have e5 : A ^ 2 * B - C ^ 2 * D = 0 := by simpa [hB, hD] using e3
  have e6 : A * B * C * D * (A * D - B * C) = 0 := by
    linear_combination C * D ^ 2 * e5 - C ^ 2 * D * e4
  exact absurd (by simpa [hA, hB, hC, hD] using e6) hd

end Roots

/-! ### The shape of the elements -/

/-- `p` is `t ↦ c t` in the coordinate given by `b`. -/
def IsScaling (b : Basis (Fin 2) k V) (p : Equiv.Perm (ℙ k V)) (c : k) : Prop :=
  (∀ t, p (pt b t) = pt b (c * t)) ∧ p (far b) = far b

/-- `p` is `t ↦ c / t` in the coordinate given by `b`. -/
def IsInversion (b : Basis (Fin 2) k V) (p : Equiv.Perm (ℙ k V)) (c : k) : Prop :=
  (∀ t, t ≠ 0 → p (pt b t) = pt b (c / t)) ∧ p (pt b 0) = far b ∧ p (far b) = pt b 0

variable {b : Basis (Fin 2) k V}

theorem perm_ext {p q : Equiv.Perm (ℙ k V)} (h : ∀ t, p (pt b t) = q (pt b t))
    (h' : p (far b) = q (far b)) : p = q := Equiv.ext fun x => by
  obtain rfl | ⟨t, rfl⟩ := eq_far_or_exists_pt b x
  exacts [h', h t]

theorem IsScaling.pow {p : Equiv.Perm (ℙ k V)} {c : k} (h : IsScaling b p c) (n : ℕ) :
    IsScaling b (p ^ n) (c ^ n) := by
  induction n with
  | zero => exact ⟨fun t => by simp, by simp⟩
  | succ n ih =>
    refine ⟨fun t => ?_, ?_⟩
    · rw [pow_succ', Equiv.Perm.mul_apply, ih.1, h.1, pow_succ', mul_assoc]
    · rw [pow_succ', Equiv.Perm.mul_apply, ih.2, h.2]

/-- The subgroups made of the maps `t ↦ c t` and `t ↦ c / t`, with `c ^ n = 1`, are dihedral. -/
theorem nonempty_dihedral {n : ℕ} [NeZero n] {ζ : k} (hζ : IsPrimitiveRoot ζ n)
    {M : Subgroup (Equiv.Perm (ℙ k V))} {r s : Equiv.Perm (ℙ k V)} (hr : IsScaling b r ζ)
    (hs : IsInversion b s 1) (hrM : r ∈ M) (hsM : s ∈ M)
    (hM : ∀ p ∈ M, ∃ c, c ^ n = 1 ∧ (IsScaling b p c ∨ IsInversion b p c)) :
    Nonempty (M ≃* DihedralGroup n) := by
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (NeZero.ne n)
  have h1 : r ^ n = 1 := by
    refine perm_ext (b := b) (fun t => ?_) (hr.pow n).2
    rw [(hr.pow n).1, hζ.pow_eq_one, one_mul, Equiv.Perm.one_apply]
  have h2 : s * s = 1 := by
    refine perm_ext (b := b) (fun t => ?_) (by rw [Equiv.Perm.mul_apply, hs.2.2, hs.2.1]; rfl)
    rcases eq_or_ne t 0 with rfl | ht
    · rw [Equiv.Perm.mul_apply, hs.2.1, hs.2.2]
      rfl
    · rw [Equiv.Perm.mul_apply, hs.1 t ht, hs.1 _ (by simpa using ht)]
      simp
  have h3 : r * s = s * r⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq]
    refine perm_ext (b := b) (fun t => ?_) ?_
    · rcases eq_or_ne t 0 with rfl | ht
      · simp only [Equiv.Perm.mul_apply, hr.1, mul_zero, hs.2.1, hr.2]
      · simp only [Equiv.Perm.mul_apply]
        rw [hr.1, hs.1 _ (mul_ne_zero hζ0 ht), hr.1, hs.1 t ht]
        congr 1
        field_simp
    · simp only [Equiv.Perm.mul_apply, hr.1, mul_zero, hs.2.2, hr.2]
  let φ := Folder147.dihedralHom (n := n) r s h1 h2 h3
  have hφ : Function.Injective φ := by
    rw [injective_iff_map_eq_one]
    rintro (i | i) hi
    · have h4 : pt b (ζ ^ i.val * 1) = pt b 1 := by
        rw [← (hr.pow _).1]
        exact Equiv.congr_fun hi (pt b 1)
      have h5 := pt_injective b h4
      rw [mul_one, hζ.pow_eq_one_iff_dvd] at h5
      have h6 := Nat.eq_zero_of_dvd_of_lt h5 i.val_lt
      rw [(ZMod.val_eq_zero i).1 h6]
      rfl
    · have h4 : (s * r ^ i.val) (pt b 0) = pt b 0 := Equiv.congr_fun hi (pt b 0)
      rw [Equiv.Perm.mul_apply, (hr.pow _).1, mul_zero, hs.2.1] at h4
      exact absurd h4.symm (pt_ne_far b 0)
  have hrange : φ.range = M := by
    apply le_antisymm
    · rintro _ ⟨γ, rfl⟩
      exact Folder147.dihedralHom_mem h1 h2 h3 hrM hsM γ
    · intro p hp
      obtain ⟨c, hc, h4 | h4⟩ := hM p hp
      · obtain ⟨i, hi, rfl⟩ := hζ.eq_pow_of_pow_eq_one hc
        refine ⟨.r (i : ZMod n), ?_⟩
        change r ^ (i : ZMod n).val = p
        rw [ZMod.val_cast_of_lt hi]
        exact perm_ext (b := b) (fun t => by rw [(hr.pow i).1, h4.1]) (by rw [(hr.pow i).2, h4.2])
      · have hc0 : c ≠ 0 := by
          rintro rfl
          rw [zero_pow (NeZero.ne n)] at hc
          exact zero_ne_one hc
        obtain ⟨i, hi, hic⟩ := hζ.eq_pow_of_pow_eq_one (ξ := c⁻¹) (by rw [inv_pow, hc, inv_one])
        refine ⟨.sr (i : ZMod n), ?_⟩
        change s * r ^ (i : ZMod n).val = p
        rw [ZMod.val_cast_of_lt hi]
        refine perm_ext (b := b) (fun t => ?_) ?_
        · rcases eq_or_ne t 0 with rfl | ht
          · rw [Equiv.Perm.mul_apply, (hr.pow i).1, mul_zero, hs.2.1, h4.2.1]
          · rw [Equiv.Perm.mul_apply, (hr.pow i).1, hic, hs.1 _ (mul_ne_zero (inv_ne_zero hc0) ht),
              h4.1 t ht]
            congr 1
            field_simp
        · rw [Equiv.Perm.mul_apply, (hr.pow i).2, hs.2.2, h4.2.2]
  exact ⟨((MonoidHom.ofInjective hφ).trans (MulEquiv.subgroupCongr hrange)).symm⟩

/-- An element of the group of `K` is given by coefficients `A, B, C, D`, and if `B = C = 0` or
`A = D = 0` it is `t ↦ c t` or `t ↦ c / t`. -/
theorem exists_coefficients (b : Basis (Fin 2) k V) {K : Set (ℙ k V)} {p : Equiv.Perm (ℙ k V)}
    (hp : p ∈ automorphisms K) : ∃ A B C D : k, A * D - B * C ≠ 0 ∧ (∀ x, p x ∈ K ↔ x ∈ K) ∧
      (∀ t, C * t + D ≠ 0 → p (pt b t) = pt b ((A * t + B) / (C * t + D))) ∧
      (∀ t, C * t + D = 0 → p (pt b t) = far b) ∧ (C ≠ 0 → p (far b) = pt b (A / C)) ∧
      (C = 0 → p (far b) = far b) ∧ (B = 0 ∧ C = 0 → IsScaling b p (A / D)) ∧
      (A = 0 ∧ D = 0 → IsInversion b p (B / C)) := by
  obtain ⟨g, hg, hgp⟩ := mem_automorphisms.1 hp
  obtain ⟨A, B, C, D, hd, h1, h2, h3, h4⟩ := coordinates b g
  simp only [← hgp] at hg h1 h2 h3 h4
  refine ⟨A, B, C, D, hd, hg, h1, h2, h3, h4, ?_, ?_⟩
  · rintro ⟨rfl, rfl⟩
    have hD : D ≠ 0 := by
      rintro rfl
      exact hd (by ring)
    refine ⟨fun t => ?_, h4 rfl⟩
    rw [h1 t (by simpa using hD)]
    congr 1
    simp only [zero_mul, zero_add, add_zero]
    ring
  · rintro ⟨rfl, rfl⟩
    have hC : C ≠ 0 := by
      rintro rfl
      exact hd (by ring)
    refine ⟨fun t ht => ?_, h2 0 (by ring), by rw [h3 hC, zero_div]⟩
    rw [h1 t (by simpa using And.intro hC ht)]
    congr 1
    field_simp
    ring

/-- The rotation and the inversion as permutations. -/
theorem exists_rotation_inversion {g : LinearMap.GeneralLinearGroup k V} {ζ : k}
    (hg : IsRotation g b ζ) {K : Set (ℙ k V)} (hK : ∀ x, g • x ∈ K ↔ x ∈ K) :
    (∃ r ∈ automorphisms K, IsScaling b r ζ) ∧ ∃ s, IsInversion b s 1 ∧
      ((∀ x, s x ∈ K ↔ x ∈ K) → s ∈ automorphisms K) := by
  obtain ⟨s, h1, h2, h3⟩ := exists_inversion b
  exact ⟨⟨MulAction.toPerm g, mem_automorphisms.2 ⟨g, hK, fun _ => rfl⟩, hg.smul_pt, hg.smul_far⟩,
    MulAction.toPerm s, ⟨fun t ht => by rw [one_div]; exact h1 t ht, h2, h3⟩, fun h =>
      mem_automorphisms.2 ⟨s, h, fun _ => rfl⟩⟩

section Groups

variable [CharZero k] {g : LinearMap.GeneralLinearGroup k V} {ζ : k}

/-- P. 33, (1): the group of the automorphisms of `(ℙ¹, μ₅)` is `𝔻₅`. -/
@[montpellier "148, 33"]
theorem automorphisms_five (hζ : IsPrimitiveRoot ζ 5) (hg : IsRotation g b ζ) {K : Set (ℙ k V)}
    (hK : ∀ x, x ∈ K ↔ ∃ t, t ^ 5 = 1 ∧ x = pt b t) :
    Nonempty (automorphisms K ≃* DihedralGroup 5) := by
  have h0 := hζ.ne_zero (by norm_num)
  have hpt : ∀ t, pt b t ∈ K ↔ t ^ 5 = 1 := fun t => by
    rw [hK]
    exact ⟨fun ⟨u, hu, e⟩ => by rwa [pt_injective b e], fun h => ⟨t, h, rfl⟩⟩
  have hfar : far b ∉ K := fun h => by
    obtain ⟨t, -, e⟩ := (hK _).1 h
    exact pt_ne_far b t e.symm
  obtain ⟨⟨r, hrM, hr⟩, s, hs, hsM⟩ := exists_rotation_inversion (K := K) hg fun x => by
    obtain rfl | ⟨t, rfl⟩ := eq_far_or_exists_pt b x
    · rw [hg.smul_far]
    · rw [hg.smul_pt, hpt, hpt, mul_pow, hζ.pow_eq_one, one_mul]
  refine nonempty_dihedral hζ hr hs hrM (hsM fun x => ?_) fun p hp => ?_
  · obtain rfl | ⟨t, rfl⟩ := eq_far_or_exists_pt b x
    · rw [hs.2.2, hpt]
      simp [hfar]
    · rcases eq_or_ne t 0 with rfl | ht
      · rw [hs.2.1, hpt]
        simp [hfar]
      · rw [hs.1 t ht, hpt, hpt, div_pow, one_pow, div_eq_one_iff_eq (pow_ne_zero 5 ht), eq_comm]
  · obtain ⟨A, B, C, D, hd, h1, h2, h3, -, -, h4, h5⟩ := exists_coefficients b hp
    have h6 : p (pt b 1) ∈ K := (h1 _).2 ((hpt 1).2 (one_pow 5))
    rcases shape_five hζ hd fun t ht => by
      have h7 : p (pt b t) ∈ K := (h1 _).2 ((hpt t).2 ht)
      by_cases h8 : C * t + D = 0
      · rw [h3 t h8] at h7
        exact absurd h7 hfar
      · rwa [h2 t h8, hpt, div_pow, div_eq_one_iff_eq (pow_ne_zero 5 h8)] at h7 with h | h
    · refine ⟨A / D, ?_, .inl (h4 h)⟩
      rwa [(h4 h).1, hpt, mul_one] at h6
    · refine ⟨B / C, ?_, .inr (h5 h)⟩
      rwa [(h5 h).1 1 one_ne_zero, hpt, div_one] at h6

/-- P. 33, (3): the group of the automorphisms of `ℙ¹` with the points `0`, `∞` and `μ₃` is `𝔻₃`. -/
@[montpellier "148, 33"]
theorem automorphisms_three (hζ : IsPrimitiveRoot ζ 3) (hg : IsRotation g b ζ) {K : Set (ℙ k V)}
    (hK : ∀ x, x ∈ K ↔ x = far b ∨ x = pt b 0 ∨ ∃ t, t ^ 3 = 1 ∧ x = pt b t) :
    Nonempty (automorphisms K ≃* DihedralGroup 3) := by
  have h0 := hζ.ne_zero (by norm_num)
  have hpt : ∀ t, pt b t ∈ K ↔ t = 0 ∨ t ^ 3 = 1 := fun t => by
    rw [hK]
    constructor
    · rintro (h | h | ⟨u, hu, e⟩)
      · exact absurd h (pt_ne_far b t)
      · exact .inl (pt_injective b h)
      · exact .inr (by rwa [pt_injective b e])
    · rintro (rfl | h)
      exacts [.inr (.inl rfl), .inr (.inr ⟨t, h, rfl⟩)]
  have hfar : far b ∈ K := (hK _).2 (.inl rfl)
  obtain ⟨⟨r, hrM, hr⟩, s, hs, hsM⟩ := exists_rotation_inversion (K := K) hg fun x => by
    obtain rfl | ⟨t, rfl⟩ := eq_far_or_exists_pt b x
    · rw [hg.smul_far]
    · rw [hg.smul_pt, hpt, hpt, mul_pow, hζ.pow_eq_one, one_mul]
      simp [h0]
  refine nonempty_dihedral hζ hr hs hrM (hsM fun x => ?_) fun p hp => ?_
  · obtain rfl | ⟨t, rfl⟩ := eq_far_or_exists_pt b x
    · rw [hs.2.2, hpt]
      simp [hfar]
    · rcases eq_or_ne t 0 with rfl | ht
      · rw [hs.2.1, hpt]
        simp [hfar]
      · rw [hs.1 t ht, hpt, hpt, div_pow, one_pow, div_eq_one_iff_eq (pow_ne_zero 3 ht)]
        simp [ht, eq_comm]
  · obtain ⟨A, B, C, D, hd, h1, h2, h3, h3', -, h4, h5⟩ := exists_coefficients b hp
    have h6 : p (pt b 1) ∈ K := (h1 _).2 ((hpt 1).2 (.inr (one_pow 3)))
    have h9 : ∀ t, pt b t ∈ K →
        (A * t + B) * (C * t + D) * ((A * t + B) ^ 3 - (C * t + D) ^ 3) = 0 := by
      intro t ht
      by_cases h8 : C * t + D = 0
      · rw [h8]
        ring
      · have h7 : p (pt b t) ∈ K := (h1 _).2 ht
        rw [h2 t h8, hpt, div_pow, div_eq_one_iff_eq (pow_ne_zero 3 h8), div_eq_zero_iff,
          or_iff_left h8] at h7
        rcases h7 with h7 | h7 <;> rw [h7] <;> ring
    have h10 : A * C * (A ^ 3 - C ^ 3) = 0 := by
      by_cases h8 : C = 0
      · rw [h8]
        ring
      · have h7 : p (far b) ∈ K := (h1 _).2 hfar
        rw [h3' h8, hpt, div_pow, div_eq_one_iff_eq (pow_ne_zero 3 h8), div_eq_zero_iff,
          or_iff_left h8] at h7
        rcases h7 with h7 | h7 <;> rw [h7] <;> ring
    have hne : A * D ≠ 0 ∨ B * C ≠ 0 := by
      by_contra! h
      exact hd (by rw [h.1, h.2, sub_zero])
    rcases shape_three hζ hd (by simpa using h9 0 ((hpt 0).2 (.inl rfl))) h10 fun t ht =>
      h9 t ((hpt t).2 (.inr ht)) with h | h
    · refine ⟨A / D, ?_, .inl (h4 h)⟩
      rw [(h4 h).1, hpt, mul_one] at h6
      refine h6.resolve_left ?_
      simpa [h.1, not_or] using hne
    · refine ⟨B / C, ?_, .inr (h5 h)⟩
      rw [(h5 h).1 1 one_ne_zero, hpt, div_one] at h6
      refine h6.resolve_left ?_
      simpa [h.1, not_or] using hne

/-- P. 33, (2): the group of the automorphisms of `ℙ¹` with the points `μ₄` and the pole `0` is
cyclic of order `4`; it is made of the maps `t ↦ c t` with `c ∈ μ₄`. -/
@[montpellier "148, 33"]
theorem automorphisms_four (hζ : IsPrimitiveRoot ζ 4) (hg : IsRotation g b ζ) {K : Set (ℙ k V)}
    (hK : ∀ x, x ∈ K ↔ x = pt b 0 ∨ ∃ t, t ^ 4 = 1 ∧ x = pt b t) :
    Nonempty (automorphisms K ≃* Multiplicative (ZMod 4)) ∧
      ∀ p, p ∈ automorphisms K ↔ ∃ c, c ^ 4 = 1 ∧ IsScaling b p c := by
  have h0 := hζ.ne_zero (by norm_num)
  have hpt : ∀ t, pt b t ∈ K ↔ t = 0 ∨ t ^ 4 = 1 := fun t => by
    rw [hK]
    constructor
    · rintro (h | ⟨u, hu, e⟩)
      · exact .inl (pt_injective b h)
      · exact .inr (by rwa [pt_injective b e])
    · rintro (rfl | h)
      exacts [.inl rfl, .inr ⟨t, h, rfl⟩]
  have hfar : far b ∉ K := fun h => by
    rcases (hK _).1 h with h | ⟨t, -, e⟩
    exacts [pt_ne_far b 0 h.symm, pt_ne_far b t e.symm]
  obtain ⟨⟨r, hrM, hr⟩, -⟩ := exists_rotation_inversion (K := K) hg fun x => by
    obtain rfl | ⟨t, rfl⟩ := eq_far_or_exists_pt b x
    · rw [hg.smul_far]
    · rw [hg.smul_pt, hpt, hpt, mul_pow, hζ.pow_eq_one, one_mul]
      simp [h0]
  have key : ∀ p ∈ automorphisms K, ∃ i < 4, p = r ^ i ∧ IsScaling b p (ζ ^ i) := by
    intro p hp
    obtain ⟨A, B, C, D, hd, h1, h2, h3, -, -, h4, -⟩ := exists_coefficients b hp
    have h6 : p (pt b 1) ∈ K := (h1 _).2 ((hpt 1).2 (.inr (one_pow 4)))
    have h9 : ∀ t, pt b t ∈ K → (A * t + B) * ((A * t + B) ^ 4 - (C * t + D) ^ 4) = 0 := by
      intro t ht
      have h7 : p (pt b t) ∈ K := (h1 _).2 ht
      by_cases h8 : C * t + D = 0
      · rw [h3 t h8] at h7
        exact absurd h7 hfar
      · rw [h2 t h8, hpt, div_pow, div_eq_one_iff_eq (pow_ne_zero 4 h8), div_eq_zero_iff,
          or_iff_left h8] at h7
        rcases h7 with h7 | h7 <;> rw [h7] <;> ring
    have h := shape_four hζ hd (by simpa using h9 0 ((hpt 0).2 (.inl rfl))) fun t ht =>
      h9 t ((hpt t).2 (.inr ht))
    rw [(h4 h).1, hpt, mul_one] at h6
    have h7 : A / D ≠ 0 := by
      intro h8
      rcases div_eq_zero_iff.1 h8 with h8 | h8 <;> exact hd (by rw [h8, h.1]; ring)
    obtain ⟨i, hi, hic⟩ := hζ.eq_pow_of_pow_eq_one (h6.resolve_left h7)
    have h8 := h4 h
    rw [← hic] at h8
    exact ⟨i, hi, perm_ext (b := b) (fun t => by rw [(hr.pow i).1, h8.1])
      (by rw [(hr.pow i).2, h8.2]), h8⟩
  have hpow : ∀ i : ℕ, r ^ i = 1 ↔ 4 ∣ i := by
    intro i
    rw [← hζ.pow_eq_one_iff_dvd]
    constructor
    · intro h
      have h1 := (hr.pow i).1 1
      rw [h, mul_one] at h1
      exact (pt_injective b h1).symm
    · intro h
      exact perm_ext (b := b) (fun t => by rw [(hr.pow i).1, h, one_mul]; rfl) (hr.pow i).2
  refine ⟨?_, fun p => ⟨fun hp => ?_, ?_⟩⟩
  · have hzp : automorphisms K = Subgroup.zpowers r := by
      apply le_antisymm
      · intro p hp
        obtain ⟨i, -, rfl, -⟩ := key p hp
        exact Subgroup.npow_mem_zpowers r i
      · rwa [Subgroup.zpowers_le]
    have hord : orderOf r = 4 := Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one ((hpow 4).2 dvd_rfl))
      ((hpow _).1 (pow_orderOf_eq_one r))
    rw [hzp]
    exact ⟨mulEquivOfCyclicCardEq (by rw [Nat.card_zpowers, hord]; simp)⟩
  · obtain ⟨i, -, -, h⟩ := key p hp
    exact ⟨_, by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow], h⟩
  · rintro ⟨c, hc, h⟩
    obtain ⟨i, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hc
    have : p = r ^ i := perm_ext (b := b) (fun t => by rw [(hr.pow i).1, h.1])
      (by rw [(hr.pow i).2, h.2])
    rw [this]
    exact pow_mem hrM i

/-- P. 33: a set `K` of five points of the projective line with an automorphism `g ≠ 1`. In a
suitable coordinate `g` is `t ↦ ζ t`, with `ζ` of order `ν`; if `ν ≠ 2`, then `ν` is `5`, `4` or `3`
and the group of the automorphisms of `(ℙ¹, K)` is `𝔻₅`, `ℤ/4` or `𝔻₃` accordingly. -/
@[montpellier "148, 33"]
theorem five_points_groups [IsAlgClosed k] (hV : finrank k V = 2)
    (g : LinearMap.GeneralLinearGroup k V) (hg : ∃ x : ℙ k V, g • x ≠ x) (K : Finset (ℙ k V))
    (hK : K.card = 5) (hgK : ∀ x ∈ K, g • x ∈ K) :
    ∃ (b : Basis (Fin 2) k V) (ζ : k) (ν : ℕ), IsRotation g b ζ ∧ IsPrimitiveRoot ζ ν ∧
      ((ν = 5 ∧ Nonempty (automorphisms (K : Set (ℙ k V)) ≃* DihedralGroup 5)) ∨
        (ν = 4 ∧ Nonempty (automorphisms (K : Set (ℙ k V)) ≃* Multiplicative (ZMod 4))) ∨
        (ν = 3 ∧ Nonempty (automorphisms (K : Set (ℙ k V)) ≃* DihedralGroup 3)) ∨ ν = 2) := by
  obtain ⟨b, ζ, ν, h1, h2, h⟩ := five_points_classification hV g hg K hK hgK
  refine ⟨b, ζ, ν, h1, h2, ?_⟩
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, -⟩
  · exact .inl ⟨rfl, automorphisms_five h2 h1 h⟩
  · exact .inr (.inl ⟨rfl, (automorphisms_four h2 h1 h).1⟩)
  · exact .inr (.inr (.inl ⟨rfl, automorphisms_three h2 h1 h⟩))
  · exact .inr (.inr (.inr rfl))

end Groups

end Grothendieck.Folder148
