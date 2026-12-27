/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import Grothendieck.LinearAlgebra.Folder146Plane
import Grothendieck.Attr

/-!
# Folder 146, pages 42 to 45 and 52: the regular polygon and its group

The pages 42 to 45 consider a regular polygon with `m = 2n` sides in a real plane `V`, `J̃` the set
of its vertices, and the group `D = Aut(V, J̃)`. We work with the standard polygon (2) of page 42,
`V₀ = ℂ` and `J̃₀ = μ_m`, whose vertices are the `m`-th roots of unity `vertex j`, `j ∈ ℤ/m`. The
pages are read on the facsimile.

## Main results

* `dihedralHom`, `dihedralHom_injective`, `range_dihedralHom`: (1), (2) and (3), `D` is the dihedral
  group `D_m`, of order `2m` (here `m ≥ 3`, as on the page);
* `det_dihedralHom`: (5), the kernel `D⁺` of the operation on the orientations is the group of the
  rotations;
* `orderOf_eq_two_iff`: (7), the symmetry `a₀ : x ↦ -x` is the only element of order 2 of `D⁺`;
* `existsUnique_reflection`, `reflection_eq_iff`, `card_reflections`: (8) and (9), the reflections
  `r_j` attached to the vertices, `r_j = r_{a₀(j)}`, and there are `n` of them;
  `sr_eq_reflection_or`: the other reflections are attached to the sides;
* `quadraticForm_unique`: page 44, the unique quadratic form invariant by `D⁺` and equal to 1 at the
  vertices;
* `toQuotient`, `ker_toQuotient`: (11), `D/{1, a₀}` is the dihedral group `D_n`;
* `vertex_eq_smul_iff`: (12) and (13), two vertices are on the same line if and only if they are
  equal or exchanged by `a₀`;
* `bigAct_eq_iff`, `card_range_bigAct`: page 52, the operation of `D × μ_m × {1, τ}` on `V_ℂ`: the
  group has order `16n²`, and `8n²` transformations.
-/

@[expose] public section

namespace Grothendieck.Folder146.Polygon

open scoped ComplexConjugate TensorProduct

variable (m : ℕ) [NeZero m]

/-- The vertices of the standard polygon, the `m`-th roots of unity `exp(2πij/m)`. -/
@[montpellier "146, 42"]
noncomputable def vertex (j : ZMod m) : ℂ := (ZMod.toCircle j : ℂ)

variable {m}

theorem vertex_add (i j : ZMod m) : vertex m (i + j) = vertex m i * vertex m j := by
  rw [vertex, AddChar.map_add_eq_mul, Circle.coe_mul]
  rfl

theorem vertex_zero : vertex m 0 = 1 := by
  rw [vertex, AddChar.map_zero_eq_one, Circle.coe_one]

theorem vertex_neg (j : ZMod m) : vertex m (-j) = conj (vertex m j) := by
  rw [vertex, AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]
  rfl

theorem vertex_injective : Function.Injective (vertex m) :=
  Subtype.val_injective.comp ZMod.injective_toCircle

theorem vertex_ne_zero (j : ZMod m) : vertex m j ≠ 0 := Circle.coe_ne_zero _

theorem normSq_vertex (j : ZMod m) : Complex.normSq (vertex m j) = 1 := by
  rw [Complex.normSq_eq_norm_sq, vertex, Circle.norm_coe, one_pow]

theorem vertex_one : vertex m 1 = Complex.exp (2 * Real.pi * Complex.I / m) := by
  have h := ZMod.toCircle_intCast (N := m) 1
  rw [Int.cast_one] at h
  rw [vertex, h]
  simp

theorem vertex_pow (j : ZMod m) (k : ℕ) : vertex m j ^ k = vertex m (k * j) := by
  induction k with
  | zero => rw [pow_zero, Nat.cast_zero, zero_mul, vertex_zero]
  | succ k ih => rw [pow_succ, ih, ← vertex_add, Nat.cast_succ, add_mul, one_mul]

/-- P. 42, (2): the vertices are the `m`-th roots of unity. -/
@[montpellier "146, 42"]
theorem mem_range_vertex {z : ℂ} : z ∈ Set.range (vertex m) ↔ z ^ m = 1 := by
  constructor
  · rintro ⟨j, rfl⟩
    rw [vertex_pow, CharP.cast_eq_zero, zero_mul, vertex_zero]
  · intro hz
    have hp : IsPrimitiveRoot (vertex m 1) m := by
      rw [vertex_one]
      exact Complex.isPrimitiveRoot_exp m (NeZero.ne m)
    obtain ⟨k, -, hk⟩ := hp.eq_pow_of_pow_eq_one hz
    exact ⟨k, by rw [← hk, vertex_pow, mul_one]⟩

/-- The multiplication by `a` as a real linear automorphism of `ℂ`. -/
noncomputable def mulEquiv (a : ℂ) (ha : a ≠ 0) : ℂ ≃ₗ[ℝ] ℂ :=
  (LinearEquiv.smulOfNeZero ℂ ℂ a ha).restrictScalars ℝ

@[simp]
theorem mulEquiv_apply (a : ℂ) (ha : a ≠ 0) (z : ℂ) : mulEquiv a ha z = a * z := rfl

variable (m) in
/-- P. 42, (1) and (2): the operation of the dihedral group `D_m = μ_m · ℤ/2` on `V₀ = ℂ`: the
rotation `r j` is the multiplication by the root of unity `vertex j`, and the reflection `sr j` is
its composite with the complex conjugation. -/
@[montpellier "146, 42"]
noncomputable def dihedralHom : DihedralGroup m →* (ℂ ≃ₗ[ℝ] ℂ) :=
  MonoidHom.mk' (fun g => match g with
    | .r j => mulEquiv (vertex m j) (vertex_ne_zero j)
    | .sr j => (mulEquiv (vertex m j) (vertex_ne_zero j)).trans Complex.conjAe.toLinearEquiv) <| by
  rintro (i | i) (j | j) <;> refine LinearEquiv.ext fun z => ?_
  · change vertex m (i + j) * z = vertex m i * (vertex m j * z)
    rw [vertex_add, mul_assoc]
  · change conj (vertex m (j - i) * z) = vertex m i * conj (vertex m j * z)
    rw [sub_eq_add_neg, vertex_add, vertex_neg, map_mul, map_mul, map_mul, Complex.conj_conj]
    ring
  · change conj (vertex m (i + j) * z) = conj (vertex m i * (vertex m j * z))
    rw [vertex_add, mul_assoc]
  · change vertex m (j - i) * z = conj (vertex m i * conj (vertex m j * z))
    rw [sub_eq_add_neg, vertex_add, vertex_neg, map_mul, Complex.conj_conj]
    ring

theorem dihedralHom_r (j : ZMod m) (z : ℂ) : dihedralHom m (.r j) z = vertex m j * z := rfl

theorem dihedralHom_sr (j : ZMod m) (z : ℂ) :
    dihedralHom m (.sr j) z = conj (vertex m j * z) := rfl

/-- The operation on the vertices. -/
theorem dihedralHom_vertex (j k : ZMod m) :
    dihedralHom m (.r j) (vertex m k) = vertex m (j + k) ∧
      dihedralHom m (.sr j) (vertex m k) = vertex m (-(j + k)) := by
  rw [dihedralHom_r, dihedralHom_sr, vertex_neg, vertex_add]
  exact ⟨rfl, rfl⟩

variable (m) in
/-- P. 43, (3): the group `D = Aut(V, J̃)` of the linear automorphisms of the plane that respect the
set of the vertices. -/
@[montpellier "146, 43"]
def autGroup : Subgroup (ℂ ≃ₗ[ℝ] ℂ) where
  carrier := {g | ∀ z, g z ∈ Set.range (vertex m) ↔ z ∈ Set.range (vertex m)}
  one_mem' _ := Iff.rfl
  mul_mem' ha hb z := (ha _).trans (hb z)
  inv_mem' {a} ha z := by
    have h := ha (a⁻¹ z)
    rw [show a (a⁻¹ z) = z from a.apply_symm_apply z] at h
    exact h.symm

theorem dihedralHom_mem (g : DihedralGroup m) : dihedralHom m g ∈ autGroup m := by
  have h1 (g : DihedralGroup m) (z : ℂ) (hz : z ∈ Set.range (vertex m)) :
      dihedralHom m g z ∈ Set.range (vertex m) := by
    obtain ⟨k, rfl⟩ := hz
    obtain j | j := g
    · exact ⟨_, (dihedralHom_vertex j k).1.symm⟩
    · exact ⟨_, (dihedralHom_vertex j k).2.symm⟩
  refine fun z => ⟨fun h => ?_, h1 g z⟩
  have h2 := h1 g⁻¹ _ h
  rwa [map_inv, show (dihedralHom m g)⁻¹ (dihedralHom m g z) = z from
    (dihedralHom m g).symm_apply_apply z] at h2

section Three

variable (hm : 3 ≤ m)
include hm

omit [NeZero m] in
theorem two_ne : (2 : ZMod m) ≠ 0 := by
  have h : ((2 : ℕ) : ZMod m) ≠ 0 := fun h => by
    have := Nat.le_of_dvd two_pos ((ZMod.natCast_eq_zero_iff 2 m).1 h)
    omega
  exact_mod_cast h

theorem im_vertex_one : (vertex m 1).im ≠ 0 := by
  intro h
  have h1 : vertex m (-1) = vertex m 1 := by
    rw [vertex_neg]
    exact Complex.conj_eq_iff_im.2 h
  refine two_ne hm ?_
  have h2 := vertex_injective h1
  linear_combination -h2

/-- P. 42: the operation of `D_m` is faithful. -/
@[montpellier "146, 42"]
theorem dihedralHom_injective : Function.Injective (dihedralHom m) := by
  rw [injective_iff_map_eq_one]
  rintro (j | j) h
  · have h1 := (dihedralHom_vertex j 0).1.symm.trans (LinearEquiv.congr_fun h _)
    have h2 := vertex_injective (h1.trans rfl)
    rw [add_zero] at h2
    rw [h2]
    rfl
  · have h1 := vertex_injective
      ((dihedralHom_vertex j 0).2.symm.trans (LinearEquiv.congr_fun h _))
    have h2 := vertex_injective
      ((dihedralHom_vertex j 1).2.symm.trans (LinearEquiv.congr_fun h _))
    exact absurd (by linear_combination -h1 - h2 + 2 * h1) (two_ne hm)

/-- Two linear automorphisms with the same values at the vertices `0` and `1` are equal. -/
theorem ext_vertex {g h : ℂ ≃ₗ[ℝ] ℂ} (h0 : g 1 = h 1) (h1 : g (vertex m 1) = h (vertex m 1)) :
    g = h := by
  have hi := im_vertex_one hm
  refine LinearEquiv.ext fun z => ?_
  have hz : z = (z.re - z.im / (vertex m 1).im * (vertex m 1).re) • (1 : ℂ) +
      (z.im / (vertex m 1).im) • vertex m 1 := by
    apply Complex.ext
    · simp
    · simp [hi]
  rw [hz, map_add, map_add, map_smul, map_smul, map_smul, map_smul, h0, h1]

/-- P. 42: the group `D` of (3) is the dihedral group `D_m`. -/
@[montpellier "146, 42-43"]
theorem range_dihedralHom : (dihedralHom m).range = autGroup m := by
  refine le_antisymm ?_ fun g hg => ?_
  · rintro _ ⟨g, rfl⟩
    exact dihedralHom_mem g
  -- we reduce to an automorphism that fixes the vertex `0`
  obtain ⟨a, ha⟩ := (hg 1).2 ⟨0, vertex_zero⟩
  set h := (dihedralHom m (.r (-a))) * g with hh
  have hh0 : h ∈ autGroup m := mul_mem (dihedralHom_mem _) hg
  have h0 : h 1 = 1 := by
    change dihedralHom m (.r (-a)) (g 1) = 1
    rw [← ha, (dihedralHom_vertex _ _).1, neg_add_cancel, vertex_zero]
  obtain ⟨b, hb⟩ := (hh0 (vertex m 1)).2 ⟨1, rfl⟩
  obtain ⟨b', hb'⟩ := (hh0 (vertex m (-1))).2 ⟨-1, rfl⟩
  have hc : vertex m b' = (2 * (vertex m 1).re : ℝ) • (1 : ℂ) - vertex m b := by
    rw [hb, hb']
    conv_rhs => rw [← h0]
    rw [← map_smul, ← map_sub]
    congr 1
    rw [vertex_neg]
    apply Complex.ext
    · simp
      ring
    · simp
  -- the image of the vertex `1` is this vertex or its conjugate
  have key : b = 1 ∨ b = -1 := by
    by_cases h4 : (vertex m 1).re = 0
    · -- the case of the square
      have h5 : vertex m 1 ^ 2 = -1 := by
        have n3 := normSq_vertex (1 : ZMod m)
        rw [Complex.normSq_apply, h4, zero_mul, zero_add] at n3
        apply Complex.ext
        · simp [sq, h4, n3]
        · simp [sq, h4]
      have h6 : ((4 : ℕ) : ZMod m) = 0 := by
        apply vertex_injective
        rw [vertex_zero, ← mul_one ((4 : ℕ) : ZMod m), ← vertex_pow, pow_mul _ 2 2, h5]
        norm_num
      have h7 : m = 4 := by
        have h8 := (ZMod.natCast_eq_zero_iff 4 m).1 h6
        have h9 := Nat.le_of_dvd (by norm_num) h8
        refine (Nat.lt_or_ge m 4).elim (fun h => absurd h8 ?_) (le_antisymm h9)
        rw [show m = 3 by omega]
        norm_num
      subst h7
      obtain rfl | rfl | h8 :=
        (by decide : ∀ b : ZMod 4, b = 0 ∨ b = (2 : ℕ) * 1 ∨ b = 1 ∨ b = -1) b
      · rw [vertex_zero, ← h0] at hb
        rw [← h.injective hb, Complex.one_re] at h4
        exact absurd h4 one_ne_zero
      · rw [← vertex_pow, h5, ← h0, ← map_neg] at hb
        rw [← h.injective hb, Complex.neg_re, Complex.one_re] at h4
        norm_num at h4
      · exact h8
    have n1 := normSq_vertex b
    have n2 := normSq_vertex b'
    have n3 := normSq_vertex (1 : ZMod m)
    rw [hc] at n2
    rw [Complex.normSq_apply] at n1 n2 n3
    simp only [Complex.sub_re, Complex.sub_im, Complex.real_smul, mul_one, Complex.ofReal_re,
      Complex.ofReal_im, zero_sub] at n2
    have h3 : (vertex m 1).re * ((vertex m b).re - (vertex m 1).re) = 0 := by linarith
    have hre : (vertex m b).re = (vertex m 1).re := by
      linarith [(mul_eq_zero.1 h3).resolve_left h4]
    have him : (vertex m b).im = (vertex m 1).im ∨ (vertex m b).im = -(vertex m 1).im := by
      apply sq_eq_sq_iff_eq_or_eq_neg.1
      rw [hre] at n1
      linarith
    obtain h5 | h5 := him
    · exact .inl (vertex_injective (Complex.ext hre h5))
    · exact .inr (vertex_injective (by
        rw [vertex_neg]
        exact Complex.ext hre h5))
  have key2 : h ∈ (dihedralHom m).range := by
    obtain rfl | rfl := key
    · refine ⟨1, ext_vertex hm ?_ ?_⟩
      · rw [map_one (dihedralHom m), h0]
        rfl
      · rw [map_one (dihedralHom m), ← hb]
        rfl
    · refine ⟨.sr 0, ext_vertex hm ?_ ?_⟩
      · rw [h0, dihedralHom_sr, vertex_zero, one_mul, map_one]
      · rw [(dihedralHom_vertex 0 1).2, ← hb, zero_add]
  have h6 : g = dihedralHom m (.r a) * h := by
    rw [hh, ← mul_assoc, ← map_mul, DihedralGroup.r_mul_r, add_neg_cancel]
    change g = dihedralHom m 1 * g
    rw [map_one, one_mul]
  rw [h6]
  exact mul_mem ⟨_, rfl⟩ key2

/-- P. 42: the order of `D` is `2m`. -/
@[montpellier "146, 42"]
theorem card_autGroup : Nat.card (autGroup m) = 2 * m := by
  rw [← range_dihedralHom hm, ← DihedralGroup.nat_card (n := m)]
  exact Nat.card_congr (MonoidHom.ofInjective (dihedralHom_injective hm)).toEquiv.symm

/-- P. 44: there is only one quadratic form on `V` invariant by `D⁺`, that is by the rotation of
angle `2π/m`, and equal to `1` at a vertex: `z ↦ |z|²`, which is invariant by `D`. -/
@[montpellier "146, 44"]
theorem quadraticForm_unique (Q : QuadraticForm ℝ ℂ) (hQ : ∀ z, Q (vertex m 1 * z) = Q z)
    (h1 : Q 1 = 1) (z : ℂ) : Q z = Complex.normSq z := by
  set b := Q Complex.I with hb
  set p := QuadraticMap.polar Q 1 Complex.I with hp
  have F (x y : ℝ) (w : ℂ) (hw : w = x • (1 : ℂ) + y • Complex.I) :
      Q w = x ^ 2 + y ^ 2 * b + x * y * p := by
    rw [hw, QuadraticMap.map_add Q, QuadraticMap.map_smul, QuadraticMap.map_smul,
      QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right, h1, ← hb, ← hp]
    simp only [smul_eq_mul]
    ring
  have hs := im_vertex_one hm
  have hn := normSq_vertex (1 : ZMod m)
  rw [Complex.normSq_apply] at hn
  set c := (vertex m 1).re
  set s := (vertex m 1).im
  have e1 := hQ 1
  rw [h1, F c s _ (by apply Complex.ext <;> simp [c, s])] at e1
  have e2 := hQ (1 + Complex.I)
  rw [F 1 1 (1 + Complex.I) (by simp),
    F (c - s) (c + s) _ (by apply Complex.ext <;> simp [c, s, add_comm])] at e2
  have e3 : s * (b - 1) + c * p = 0 := by
    refine (mul_eq_zero.1 (?_ : s * (s * (b - 1) + c * p) = 0)).resolve_left hs
    linear_combination e1 - hn
  have e4 : c * (b - 1) - s * p = 0 := by
    refine (mul_eq_zero.1 (?_ : (2 * s) * (c * (b - 1) - s * p) = 0)).resolve_left
      (mul_ne_zero two_ne_zero hs)
    linear_combination e2 - (1 + b + p) * hn
  have e5 : b = 1 := by linear_combination s * e3 + c * e4 - (b - 1) * hn
  have e6 : p = 0 := by linear_combination c * e3 - s * e4 - p * hn
  rw [F z.re z.im z (by apply Complex.ext <;> simp), e5, e6, Complex.normSq_apply]
  ring

end Three

/-- `|z|²` is invariant by `D` and equal to `1` at the vertices. -/
theorem normSq_dihedralHom (g : DihedralGroup m) (z : ℂ) :
    Complex.normSq (dihedralHom m g z) = Complex.normSq z := by
  obtain j | j := g
  · rw [dihedralHom_r, map_mul, normSq_vertex, one_mul]
  · rw [dihedralHom_sr, Complex.normSq_conj, map_mul, normSq_vertex, one_mul]

/-- P. 43, (5): the operation of `D` on the two orientations of the plane is by the sign of the
determinant, and its kernel `D⁺` is the group of the rotations `r j`. -/
@[montpellier "146, 43"]
theorem det_dihedralHom (j : ZMod m) :
    LinearMap.det (dihedralHom m (.r j) : ℂ →ₗ[ℝ] ℂ) = 1 ∧
      LinearMap.det (dihedralHom m (.sr j) : ℂ →ₗ[ℝ] ℂ) = -1 := by
  have h1 : LinearMap.det (dihedralHom m (.r j) : ℂ →ₗ[ℝ] ℂ) = 1 := by
    rw [← normSq_vertex j, ← Algebra.norm_complex_apply]
    rfl
  refine ⟨h1, ?_⟩
  have h2 : (dihedralHom m (.sr j) : ℂ →ₗ[ℝ] ℂ) =
      Complex.conjAe.toLinearMap ∘ₗ (dihedralHom m (.r j) : ℂ →ₗ[ℝ] ℂ) := rfl
  rw [h2, LinearMap.det_comp, h1, mul_one]
  exact Complex.det_conjAe

omit [NeZero m] in
/-- P. 43, (5): a reflection operates on `D⁺` by `ζ ↦ ζ⁻¹`. -/
@[montpellier "146, 43"]
theorem conj_r (i j : ZMod m) :
    DihedralGroup.sr i * DihedralGroup.r j * (DihedralGroup.sr i)⁻¹ = (DihedralGroup.r j)⁻¹ := by
  rw [DihedralGroup.inv_sr, DihedralGroup.inv_r, DihedralGroup.sr_mul_r, DihedralGroup.sr_mul_sr]
  congr 1
  ring

/-! ### The even polygon -/

section Even

variable (n : ℕ) [NeZero n]

/-- `a₀` is the element of `ℤ/2n` of the symmetry `x ↦ -x`. -/
def half : ZMod (2 * n) := n

omit [NeZero n] in
theorem half_add_half : half n + half n = 0 := by
  rw [half, ← two_mul]
  exact_mod_cast ZMod.natCast_self (2 * n)

theorem half_ne_zero : half n ≠ 0 := by
  rw [half, Ne, ZMod.natCast_eq_zero_iff]
  intro h
  have := Nat.le_of_dvd (NeZero.pos n) h
  have := NeZero.pos n
  omega

theorem two_mul_eq_zero_iff (j : ZMod (2 * n)) : 2 * j = 0 ↔ j = 0 ∨ j = half n := by
  constructor
  · intro h
    obtain ⟨k, hk, rfl⟩ : ∃ k : ℕ, k < 2 * n ∧ (k : ZMod (2 * n)) = j :=
      ⟨j.val, j.val_lt, ZMod.natCast_zmod_val j⟩
    have h1 : 2 * n ∣ 2 * k := (ZMod.natCast_eq_zero_iff _ _).1 (by exact_mod_cast h)
    obtain ⟨c, rfl⟩ := Nat.dvd_of_mul_dvd_mul_left two_pos h1
    have hc : c < 2 := by
      by_contra h
      have : n * 2 ≤ n * c := Nat.mul_le_mul_left n (not_lt.1 h)
      omega
    interval_cases c
    · left
      simp
    · right
      rw [mul_one, half]
  · rintro (h | h) <;> rw [h]
    · rw [mul_zero]
    · exact (two_mul _).trans (half_add_half n)

/-- P. 44, (7): the element `a₀` of `D⁺` is the symmetry `x ↦ -x`. -/
@[montpellier "146, 44"]
theorem vertex_half : vertex (2 * n) (half n) = -1 := by
  have h : vertex (2 * n) (half n) ^ 2 = 1 := by
    rw [sq, ← vertex_add, half_add_half, vertex_zero]
  refine (sq_eq_one_iff.1 h).resolve_left fun h1 => half_ne_zero n (vertex_injective ?_)
  rw [h1, vertex_zero]

theorem vertex_add_half (j : ZMod (2 * n)) : vertex (2 * n) (j + half n) = -vertex (2 * n) j := by
  rw [vertex_add, vertex_half, mul_neg_one]

/-- P. 44, (7): `a₀` is the only element of order 2 of `D⁺`. -/
@[montpellier "146, 44"]
theorem orderOf_eq_two_iff (j : ZMod (2 * n)) :
    orderOf (DihedralGroup.r j) = 2 ↔ j = half n := by
  rw [orderOf_eq_prime_iff, sq, DihedralGroup.r_mul_r, DihedralGroup.one_def, Ne,
    DihedralGroup.r.injEq, DihedralGroup.r.injEq, ← two_mul, two_mul_eq_zero_iff]
  constructor
  · rintro ⟨h | h, h'⟩
    · exact absurd h h'
    · exact h
  · rintro rfl
    exact ⟨.inr rfl, half_ne_zero n⟩

/-- P. 44: the reflection `r_j` attached to the vertex `j`. -/
@[montpellier "146, 44"]
def reflection (j : ZMod (2 * n)) : DihedralGroup (2 * n) := .sr (-(2 * j))

/-- P. 44, (8): `r_j` is the only element `≠ 1` of `D` that fixes the vertex `j`. -/
@[montpellier "146, 44"]
theorem fix_vertex_iff (j : ZMod (2 * n)) (g : DihedralGroup (2 * n)) :
    dihedralHom _ g (vertex _ j) = vertex _ j ↔ g = 1 ∨ g = reflection n j := by
  obtain i | i := g
  · rw [(dihedralHom_vertex i j).1, vertex_injective.eq_iff, add_eq_right, reflection,
      DihedralGroup.one_def, DihedralGroup.r.injEq]
    simp
  · rw [(dihedralHom_vertex i j).2, vertex_injective.eq_iff, reflection, DihedralGroup.one_def,
      DihedralGroup.sr.injEq]
    simp only [reduceCtorEq, false_or]
    constructor <;> intro h <;> linear_combination -h

/-- P. 44, (8): for `n ≥ 2` and a vertex `j` there is exactly one element of `D = Aut(V, J̃)`, not
`1`, that fixes this vertex. -/
@[montpellier "146, 44"]
theorem existsUnique_reflection (hn : 2 ≤ n) (j : ZMod (2 * n)) :
    ∃! g, g ∈ autGroup (2 * n) ∧ g ≠ 1 ∧ g (vertex _ j) = vertex _ j := by
  have hm : 3 ≤ 2 * n := by omega
  refine ⟨dihedralHom _ (reflection n j), ⟨dihedralHom_mem _, fun h => ?_,
    (fix_vertex_iff n j _).2 (.inr rfl)⟩, ?_⟩
  · have := dihedralHom_injective hm (h.trans (map_one _).symm)
    rw [reflection, DihedralGroup.one_def] at this
    cases this
  · rintro g ⟨h1, h2, h3⟩
    rw [← range_dihedralHom hm] at h1
    obtain ⟨g, rfl⟩ := h1
    obtain rfl | rfl := (fix_vertex_iff n j g).1 h3
    · exact absurd (map_one _) h2
    · rfl

/-- P. 44, (9): `r_j = r_{a₀(j)}`, and two vertices with the same reflection are equal or opposite.
-/
@[montpellier "146, 44"]
theorem reflection_eq_iff (i j : ZMod (2 * n)) :
    reflection n i = reflection n j ↔ i = j ∨ i = j + half n := by
  rw [reflection, reflection, DihedralGroup.sr.injEq, neg_inj, ← sub_eq_zero, ← mul_sub,
    two_mul_eq_zero_iff, sub_eq_zero, sub_eq_iff_eq_add']

/-- P. 44: a reflection of `D` is one of the `r_j`, or the reflection attached to a side: it
exchanges the vertices `j` and `j + 1`. -/
@[montpellier "146, 44"]
theorem sr_eq_reflection_or (i : ZMod (2 * n)) : (∃ j, DihedralGroup.sr i = reflection n j) ∨
    ∃ j : ZMod (2 * n), dihedralHom (2 * n) (.sr i) (vertex _ j) = vertex _ (j + 1) ∧
      dihedralHom (2 * n) (.sr i) (vertex _ (j + 1)) = vertex _ j := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, -(k : ZMod (2 * n)) = i :=
    ⟨(-i).val, by rw [ZMod.natCast_zmod_val, neg_neg]⟩
  obtain ⟨c, rfl | rfl⟩ := k.even_or_odd'
  · left
    exact ⟨c, by rw [reflection]; push_cast; rfl⟩
  · right
    refine ⟨c, ?_, ?_⟩ <;> rw [(dihedralHom_vertex _ _).2] <;> congr 1 <;> push_cast <;> ring

omit [NeZero n] in
/-- P. 44: a reflection attached to a side is not one of the `r_j`: it fixes no vertex. -/
@[montpellier "146, 44"]
theorem side_ne_reflection (j k : ZMod (2 * n)) :
    DihedralGroup.sr (-(2 * j + 1)) ≠ reflection n k := by
  rw [reflection, Ne, DihedralGroup.sr.injEq, neg_inj]
  intro h
  have h1 := congrArg (ZMod.castHom (Dvd.intro n rfl : 2 ∣ 2 * n) (ZMod 2)) h
  rw [map_add, map_mul, map_mul, map_one, map_ofNat] at h1
  have h2 : (OfNat.ofNat 2 : ZMod 2) = 0 := by decide
  rw [h2, zero_mul, zero_mul, zero_add] at h1
  exact one_ne_zero h1

/-- P. 44: there are `n = m/2` reflections `r_j`. -/
@[montpellier "146, 44"]
theorem card_reflections : Nat.card (Set.range (reflection n)) = n := by
  classical
  have h1 : Nat.card (Set.range (reflection n)) = (Finset.univ.image (reflection n)).card := by
    rw [Nat.card_coe_set_eq, ← Set.ncard_coe_finset, Finset.coe_image, Finset.coe_univ,
      Set.image_univ]
  have h2 := Finset.card_eq_sum_card_image (reflection n) Finset.univ
  rw [Finset.sum_const_nat (m := 2) fun b hb => ?_, Finset.card_univ, ZMod.card] at h2
  · omega
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hb
    have : Finset.univ.filter (fun i => reflection n i = reflection n j) = {j, j + half n} := by
      ext i
      simp [reflection_eq_iff]
    rw [this, Finset.card_pair]
    intro h
    exact half_ne_zero n (by linear_combination -h)

/-- P. 45, (11): the homomorphism from `D = D_{2n}` to `D_n`. -/
@[montpellier "146, 45"]
def toQuotient : DihedralGroup (2 * n) →* DihedralGroup n :=
  MonoidHom.mk' (fun g => match g with
    | .r j => .r (ZMod.castHom (Dvd.intro_left 2 rfl) (ZMod n) j)
    | .sr j => .sr (ZMod.castHom (Dvd.intro_left 2 rfl) (ZMod n) j)) <| by
  rintro (i | i) (j | j)
  · simp only [DihedralGroup.r_mul_r, map_add]
  · simp only [DihedralGroup.r_mul_sr, map_sub]
  · simp only [DihedralGroup.sr_mul_r, map_add]
  · simp only [DihedralGroup.sr_mul_sr, map_sub]

omit [NeZero n] in
theorem toQuotient_surjective : Function.Surjective (toQuotient n) := by
  rintro (j | j) <;>
    obtain ⟨i, rfl⟩ := ZMod.castHom_surjective (Dvd.intro_left 2 rfl : n ∣ 2 * n) j
  · exact ⟨.r i, rfl⟩
  · exact ⟨.sr i, rfl⟩

theorem castHom_eq_zero_iff (j : ZMod (2 * n)) :
    ZMod.castHom (Dvd.intro_left 2 rfl : n ∣ 2 * n) (ZMod n) j = 0 ↔ j = 0 ∨ j = half n := by
  rw [← two_mul_eq_zero_iff]
  obtain ⟨k, rfl⟩ := ZMod.natCast_zmod_surjective j
  rw [map_natCast, ZMod.natCast_eq_zero_iff, ← Nat.mul_dvd_mul_iff_left two_pos,
    ← ZMod.natCast_eq_zero_iff]
  push_cast
  rfl

/-- P. 45, (11): the kernel of `D → D_n` is `{1, a₀}`, so `D/{1, a₀}` is the dihedral group `D_n`.
-/
@[montpellier "146, 45"]
theorem ker_toQuotient (g : DihedralGroup (2 * n)) :
    g ∈ (toQuotient n).ker ↔ g = 1 ∨ g = .r (half n) := by
  rw [MonoidHom.mem_ker]
  obtain j | j := g
  · change DihedralGroup.r _ = _ ↔ _
    rw [DihedralGroup.one_def, DihedralGroup.one_def, DihedralGroup.r.injEq,
      DihedralGroup.r.injEq, DihedralGroup.r.injEq, castHom_eq_zero_iff]
  · change DihedralGroup.sr _ = _ ↔ _
    rw [DihedralGroup.one_def, DihedralGroup.one_def]
    simp only [reduceCtorEq, or_self]

/-- P. 45, (12) and (13): two vertices are on the same line through the origin if and only if they
are equal or exchanged by `a₀`. So the points `R_i` of the projective line are indexed by
`J = J̃/{1, a₀}`. -/
@[montpellier "146, 45"]
theorem vertex_eq_smul_iff (i j : ZMod (2 * n)) :
    (∃ t : ℝ, vertex _ j = t • vertex _ i) ↔ j = i ∨ j = i + half n := by
  constructor
  · rintro ⟨t, ht⟩
    have h1 : t ^ 2 = 1 := by
      have := congrArg Complex.normSq ht
      rw [Complex.real_smul, map_mul, normSq_vertex, normSq_vertex, Complex.normSq_ofReal] at this
      linarith
    obtain rfl | rfl := sq_eq_one_iff.1 h1
    · left
      exact vertex_injective (by rw [ht, one_smul])
    · right
      exact vertex_injective (by rw [ht, vertex_add_half, neg_one_smul])
  · rintro (rfl | rfl)
    · exact ⟨1, (one_smul _ _).symm⟩
    · exact ⟨-1, by rw [vertex_add_half, neg_one_smul]⟩

/-! ### Page 52: the operation on the complexification -/

open Plane

/-- The conjugation `τ` of `V_ℂ`. -/
@[montpellier "146, 51"]
noncomputable def tau : Cplx ℂ →ₗ[ℝ] Cplx ℂ :=
  TensorProduct.map Complex.conjAe.toLinearMap LinearMap.id

/-- P. 52, (30): the transformation of `V_ℂ` defined by `g ∈ D`, `λ ∈ μ_m` and a power of `τ`. -/
@[montpellier "146, 52"]
noncomputable def bigAct (a : DihedralGroup (2 * n) × ZMod (2 * n) × Bool) : Cplx ℂ →ₗ[ℝ] Cplx ℂ :=
  TensorProduct.map (LinearMap.mulLeft ℝ (vertex _ a.2.1)) (dihedralHom _ a.1).toLinearMap ∘ₗ
    if a.2.2 then tau else LinearMap.id

theorem bigAct_tmul (a : DihedralGroup (2 * n) × ZMod (2 * n) × Bool) (z x : ℂ) :
    bigAct n a (z ⊗ₜ x) =
      (vertex _ a.2.1 * if a.2.2 then conj z else z) ⊗ₜ dihedralHom _ a.1 x := by
  obtain ⟨g, j, b⟩ := a
  cases b <;> rfl

/-- P. 52: the element `(a₀, -1)` operates trivially, and it is the only one: two elements of
`D × μ_m × {1, τ}` define the same transformation if and only if they are equal, or differ by
`(a₀, -1)`. We state it for the transformations, without a group law on the triples: since
`τ λ = λ̄ τ`, the group on the page is a semidirect product. -/
@[montpellier "146, 52"]
theorem bigAct_eq_iff (hn : 2 ≤ n) (a b : DihedralGroup (2 * n) × ZMod (2 * n) × Bool) :
    bigAct n a = bigAct n b ↔ a = b ∨ a = (.r (half n) * b.1, b.2.1 + half n, b.2.2) := by
  have hm : 3 ≤ 2 * n := by omega
  constructor
  · obtain ⟨g, j, u⟩ := a
    obtain ⟨g', j', u'⟩ := b
    intro h
    let σ (u : Bool) (z : ℂ) : ℂ := if u then conj z else z
    -- we multiply by the inverse of the second root of unity
    have h1 (z x : ℂ) : (vertex _ (j - j') * σ u z) ⊗ₜ[ℝ] dihedralHom _ g x =
        σ u' z ⊗ₜ[ℝ] dihedralHom _ g' x := by
      have h2 := congrArg (TensorProduct.map (LinearMap.mulLeft ℝ (vertex _ (-j')))
        (LinearMap.id : ℂ →ₗ[ℝ] ℂ)) (LinearMap.congr_fun h (z ⊗ₜ x))
      rw [bigAct_tmul, bigAct_tmul] at h2
      have h3 : vertex (2 * n) (-j') * (vertex _ j * σ u z) = vertex _ (j - j') * σ u z := by
        rw [← mul_assoc, ← vertex_add, neg_add_eq_sub]
      have h4 : vertex (2 * n) (-j') * (vertex _ j' * σ u' z) = σ u' z := by
        rw [← mul_assoc, ← vertex_add, neg_add_cancel, vertex_zero, one_mul]
      rw [← h3, ← h4]
      exact h2
    have σ1 (u : Bool) : σ u 1 = 1 := by cases u <;> simp [σ]
    have hg0 : dihedralHom _ g 1 ≠ 0 := by simp
    have hmu : (vertex (2 * n) (j - j')).im = 0 := by
      have h2 := congrArg (im ℂ) (h1 1 1)
      rw [σ1, σ1, mul_one, (re_tmul _ _).2, (re_tmul _ _).2, Complex.one_im, zero_smul] at h2
      exact (smul_eq_zero.1 h2).resolve_right hg0
    have hre (x : ℂ) : (vertex (2 * n) (j - j')).re • dihedralHom _ g x = dihedralHom _ g' x := by
      have h2 := congrArg (re ℂ) (h1 1 x)
      rwa [σ1, σ1, mul_one, (re_tmul _ _).1, (re_tmul _ _).1, Complex.one_re, one_smul] at h2
    have hu : u = u' := by
      have h2 := congrArg (im ℂ) (h1 Complex.I 1)
      rw [(re_tmul _ _).2, (re_tmul _ _).2, ← hre 1, Complex.mul_im, hmu, zero_mul, add_zero,
        smul_smul] at h2
      have h3 := smul_left_injective ℝ hg0 h2
      have h4 : (vertex (2 * n) (j - j')).re ≠ 0 := fun h4 =>
        vertex_ne_zero (j - j') (Complex.ext h4 hmu)
      have h5 : (σ u Complex.I).im = (σ u' Complex.I).im := by
        refine mul_left_cancel₀ h4 (h3.trans (mul_comm _ _))
      cases u <;> cases u' <;> simp [σ] at h5 ⊢ <;> norm_num at h5
    subst hu
    have hsq := normSq_vertex (j - j')
    rw [Complex.normSq_apply, hmu, mul_zero, add_zero] at hsq
    obtain h2 | h2 := mul_self_eq_one_iff.1 hsq
    · left
      have h3 : j = j' := sub_eq_zero.1 (vertex_injective (by
        rw [vertex_zero]
        exact Complex.ext h2 hmu))
      have h4 : g = g' := dihedralHom_injective hm (LinearEquiv.ext fun x => by
        rw [← hre x, h2, one_smul])
      rw [h3, h4]
    · right
      have h3 : j - j' = half n := vertex_injective (by
        rw [vertex_half]
        exact Complex.ext h2 (by rw [hmu, Complex.neg_im, Complex.one_im, neg_zero]))
      have h4 : g = .r (half n) * g' := dihedralHom_injective hm (LinearEquiv.ext fun x => by
        rw [map_mul]
        change _ = dihedralHom _ (.r (half n)) (dihedralHom _ g' x)
        rw [dihedralHom_r, vertex_half, ← hre x, h2, neg_one_smul, neg_mul_neg, one_mul])
      rw [h4, ← h3, add_sub_cancel]
  · rintro (rfl | rfl)
    · rfl
    · refine TensorProduct.ext' fun z x => ?_
      rw [bigAct_tmul, bigAct_tmul, vertex_add_half, map_mul]
      change _ ⊗ₜ dihedralHom _ (.r (half n)) (dihedralHom _ b.1 x) = _
      rw [dihedralHom_r, vertex_half, neg_one_mul, neg_mul, TensorProduct.tmul_neg,
        TensorProduct.neg_tmul, neg_neg]

omit [NeZero n] in
/-- P. 52: the number of the elements of `D × μ_m × {1, τ}` is `4m² = 16n²`. -/
@[montpellier "146, 52"]
theorem card_big : Nat.card (DihedralGroup (2 * n) × ZMod (2 * n) × Bool) = 16 * n ^ 2 := by
  rw [Nat.card_prod, Nat.card_prod, DihedralGroup.nat_card, Nat.card_zmod, Nat.card_eq_fintype_card,
    Fintype.card_bool]
  ring

/-- P. 52: the quotient that operates faithfully has order `8n²` (`72` for `n = 3`). -/
@[montpellier "146, 52"]
theorem card_range_bigAct (hn : 2 ≤ n) : Nat.card (Set.range (bigAct n)) = 8 * n ^ 2 := by
  classical
  have h0 := card_big n
  have h1 : Nat.card (Set.range (bigAct n)) = (Finset.univ.image (bigAct n)).card := by
    rw [Nat.card_coe_set_eq, ← Set.ncard_coe_finset, Finset.coe_image, Finset.coe_univ,
      Set.image_univ]
  have h2 := Finset.card_eq_sum_card_image (bigAct n) Finset.univ
  rw [Finset.sum_const_nat (m := 2) fun b hb => ?_, Finset.card_univ,
    ← Nat.card_eq_fintype_card] at h2
  · omega
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hb
    have : Finset.univ.filter (fun i => bigAct n i = bigAct n j) =
        {j, (.r (half n) * j.1, j.2.1 + half n, j.2.2)} := by
      ext i
      simp [bigAct_eq_iff n hn]
    rw [this, Finset.card_pair]
    intro h
    exact half_ne_zero n (by linear_combination -(congrArg (fun a => a.2.1) h))

end Even

end Grothendieck.Folder146.Polygon
