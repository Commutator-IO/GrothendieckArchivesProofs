/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
import Grothendieck.Attr

/-!
# Folder 148, pages 4–14, 36–38 and 66: isolated elementary statements

**Pages 4–14, the two exceptional elliptic curves.** The torus `X = ℂ/ℤ[i]` or `ℂ/ℤ[ζ]` is written
`(ℝ/ℤ)²` in the basis `1, i` or `1, ω`, with `ω` a primitive sixth root of unity; the complex
structure is not used, only the automorphism `i` or `ω`.

* `square_fixed`, `hexagon_fixed`, `hexagon_fixed_sq`: the fixed points of `i` (p. 6), of `ω` and of
  `ω²` (pp. 10, 12); `square_torsion_fixed`, `hexagon_torsor`: the points of order `2`, which are
  the middles of the segments `[0, s]` (`middle_bijective`).
* `Dart`, `nextVertex`, `nextEdge`, `nextFace`: the subdivisions of `X` in squares or triangles, as
  permutations of the oriented edges; the cells are the orbits. `square_cells`, `hexagon_cells`,
  `square_quotient_cells`, `hexagon_quotient_cells` are the numbers of cells of pp. 6, 12 and 14.
* `tetrahedron_adjacent`, `tetrahedronStabilizer`: the quotient by `±1` in the hexagonal case is the
  tetrahedron, and its orientation-preserving automorphisms which fix a vertex are `ℤ/3` (p. 14).

That these permutations describe the cellular decompositions of the topological torus is a
definition here, not a theorem.

**Pages 36–38, five points with an involution.** `lambda_eq_iff`: the parameter
`λ = (ξ + η)² / ξη` determines the pair `{ξ, η}` up to isomorphism; `lambda_ne_four_iff`;
`mu_roots`, `marked_points`, `mu_change` for the parameter `μ`. The formula with square roots for
the set `I` (p. 36) is in `Folder148FivePoints`. Not treated: the moduli statement of p. 38, on `P¹`
without the points `0, ± 2, ∞`; the conditions of p. 36 exclude only `± 2` and `∞`, and at `μ = 0`,
that is `η₀ = -ξ₀`, the two points are distinct.

**Page 66, weighted trousers.** `exists_int_iff`, `existsUnique_nat_iff`, `faces_count`. On the
facsimile the remark reads « α', β', γ' OK » if and only if the sum of the three is even; the
triangle inequalities, needed for solutions in `ℕ`, are added here. `bigons_count_fails`: one of the
two numbers of faces written on the page is not the sum it stands for.

## References

* A. Grothendieck, folder 148, pp. 4–14, 36–38, 66, transcriptions
  `transcripts/148/batch-01.fr.tex`, `batch-02.fr.tex`, `batch-04.fr.tex`. The facsimile was read
  for pp. 6, 10, 14, 36–38 and 66.
-/

@[expose] public section

open Finset

namespace Grothendieck.Folder148

/-! ### Fixed points on the two tori -/

section Fixed

/-- Multiplication by `i` in the basis `1, i`. -/
def rotFour {A : Type*} [AddCommGroup A] (p : A × A) : A × A := (-p.2, p.1)

/-- Multiplication by the primitive sixth root of unity `ω` in the basis `1, ω`, as `ω² = ω - 1`. -/
def rotSix {A : Type*} [AddCommGroup A] (p : A × A) : A × A := (-p.2, p.1 + p.2)

variable {A : Type*} [AddCommGroup A]

theorem rotFour_sq (p : A × A) : rotFour (rotFour p) = -p := rfl

theorem rotSix_cube (p : A × A) : rotSix (rotSix (rotSix p)) = -p := by
  ext <;> simp [rotSix]

local notation "𝕋" => AddCircle (1 : ℝ)

/-- The points of `ℝ/ℤ` killed by `n`. -/
theorem nsmul_eq_zero_iff_aux {n : ℕ} (hn : 0 < n) (x : 𝕋) :
    n • x = 0 ↔ ∃ m < n, ((m / n : ℝ) : 𝕋) = x := by
  constructor
  · intro h
    obtain ⟨m, hm, h1⟩ := (AddCircle.nsmul_eq_zero_iff (p := (1 : ℝ)) hn).1 h
    exact ⟨m, hm, by rw [← h1, mul_one]⟩
  · rintro ⟨m, hm, rfl⟩
    exact (AddCircle.nsmul_eq_zero_iff hn).2 ⟨m, hm, by rw [mul_one]⟩

/-- P. 6: the fixed points of `i` on `X_S` are the origin `e` and one point `η_S`. -/
@[montpellier "148, 6"]
theorem square_fixed :
    {p : 𝕋 × 𝕋 | rotFour p = p} = {0, (((1 / 2 : ℝ) : 𝕋), ((1 / 2 : ℝ) : 𝕋))} := by
  ext ⟨x, y⟩
  have h2 := nsmul_eq_zero_iff_aux (n := 2) two_pos x
  simp only [rotFour, Set.mem_ofPred_eq, Prod.mk.injEq, Set.mem_insert_iff, Prod.mk_eq_zero,
    Set.mem_singleton_iff]
  have h3 : (∃ m : ℕ, m < 2 ∧ ((m / (2 : ℕ) : ℝ) : 𝕋) = x) ↔ x = 0 ∨ x = ((1 / 2 : ℝ) : 𝕋) := by
    constructor
    · rintro ⟨m, hm, rfl⟩
      interval_cases m
      · exact .inl (by simp)
      · exact .inr (by norm_num)
    · rintro (rfl | rfl)
      · exact ⟨0, two_pos, by simp⟩
      · exact ⟨1, one_lt_two, by norm_num⟩
  constructor
  · rintro ⟨h, rfl⟩
    rcases h3.1 (h2.1 (by rw [two_nsmul]; nth_rw 1 [← h]; exact neg_add_cancel x)) with h | h
    · exact .inl ⟨h, h⟩
    · exact .inr ⟨h, h⟩
  · rintro (⟨rfl, rfl⟩ | ⟨h, rfl⟩)
    · simp
    · have h4 := h2.2 (h3.2 (.inr h))
      rw [two_nsmul] at h4
      rw [← h]
      exact ⟨(eq_neg_of_add_eq_zero_left h4).symm, rfl⟩

/-- P. 12: the only fixed point of `ω` on `X_S` is `e`. -/
@[montpellier "148, 12"]
theorem hexagon_fixed : {p : A × A | rotSix p = p} = {0} := by
  ext ⟨x, y⟩
  simp only [rotSix, Set.mem_ofPred_eq, Prod.mk.injEq, Set.mem_singleton_iff, Prod.mk_eq_zero]
  constructor
  · rintro ⟨h1, h2⟩
    have h3 : x = 0 := by simpa using h2
    subst h3
    exact ⟨rfl, by simpa using h1⟩
  · rintro ⟨rfl, rfl⟩
    simp

/-- Pp. 10, 12: the group `ℤ/3` generated by `ω²` has three fixed points on `X_S`, the origin and
two points of order `3`. -/
@[montpellier "148, 10–12"]
theorem hexagon_fixed_sq :
    {p : 𝕋 × 𝕋 | rotSix (rotSix p) = p} = {0, (((1 / 3 : ℝ) : 𝕋), ((1 / 3 : ℝ) : 𝕋)),
      (((2 / 3 : ℝ) : 𝕋), ((2 / 3 : ℝ) : 𝕋))} := by
  ext ⟨x, y⟩
  have h2 := nsmul_eq_zero_iff_aux (n := 3) three_pos x
  have h3 : (∃ m : ℕ, m < 3 ∧ ((m / (3 : ℕ) : ℝ) : 𝕋) = x) ↔
      x = 0 ∨ x = ((1 / 3 : ℝ) : 𝕋) ∨ x = ((2 / 3 : ℝ) : 𝕋) := by
    constructor
    · rintro ⟨m, hm, rfl⟩
      interval_cases m
      · exact .inl (by simp)
      · exact .inr (.inl (by norm_num))
      · exact .inr (.inr (by norm_num))
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, three_pos, by simp⟩
      · exact ⟨1, by norm_num, by norm_num⟩
      · exact ⟨2, by norm_num, by norm_num⟩
  have h4 : rotSix (rotSix (x, y)) = (x, y) ↔ 3 • x = 0 ∧ x = y := by
    simp only [rotSix, Prod.mk.injEq, neg_add_rev]
    have h5 : -y + (x + y) = x := by abel
    rw [h5]
    refine and_congr_left ?_
    rintro rfl
    rw [← sub_eq_zero, ← neg_eq_zero]
    exact Eq.congr_left (by abel)
  rw [Set.mem_ofPred_eq, h4, h2, h3]
  simp only [Set.mem_insert_iff, Prod.mk_eq_zero, Prod.mk.injEq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨h | h | h, rfl⟩
    · exact .inl ⟨h, h⟩
    · exact .inr (.inl ⟨h, h⟩)
    · exact .inr (.inr ⟨h, h⟩)
  · rintro (⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩)
    · exact ⟨.inl h, h⟩
    · exact ⟨.inr (.inl h), h⟩
    · exact ⟨.inr (.inr h), h⟩

/-- Pp. 4, 6: on the points of order `2`, the square of `ℤ/2`, one non-zero point is fixed by `i`
and the two others are exchanged. -/
@[montpellier "148, 4–6"]
theorem square_torsion_fixed : ∃ η : ZMod 2 × ZMod 2, η ≠ 0 ∧ rotFour η = η ∧
    ∀ p, p ≠ 0 → p ≠ η → rotFour p ≠ p ∧ rotFour p ≠ 0 ∧ rotFour p ≠ η := by
  unfold rotFour
  exact ⟨(1, 1), by decide⟩

/-- P. 10: on the points of order `2`, `-1` acts trivially and `(ℤ/6)/± 1 ≃ ℤ/3` acts simply
transitively on the non-zero ones. -/
@[montpellier "148, 10"]
theorem hexagon_torsor : (∀ p : ZMod 2 × ZMod 2, rotSix (rotSix (rotSix p)) = p) ∧
    ∀ p q : ZMod 2 × ZMod 2, p ≠ 0 → q ≠ 0 → ∃! k : Fin 3, rotSix^[k] p = q := by
  unfold rotSix ExistsUnique
  decide

/-- P. 10: the image in the torus `X_S` of the middle of the segment `[0, s]`, for a point `s` of
the lattice. -/
noncomputable def middle (s : ℤ × ℤ) : 𝕋 × 𝕋 := (((s.1 / 2 : ℝ) : 𝕋), ((s.2 / 2 : ℝ) : 𝕋))

/-- The set `S` of the vertices of the hexagon, `μ₆` in the basis `1, ω`. -/
def hexagonVertices : Finset (ℤ × ℤ) := {(1, 0), (-1, 0), (0, 1), (0, -1), (-1, 1), (1, -1)}

/-- `S` is the orbit of `1` under `ω`. -/
theorem mem_hexagonVertices (s : ℤ × ℤ) :
    s ∈ hexagonVertices ↔ ∃ k : Fin 6, rotSix^[k] (1, 0) = s := by
  have h : hexagonVertices = univ.image fun k : Fin 6 => rotSix^[k] ((1, 0) : ℤ × ℤ) := by
    unfold rotSix
    decide
  rw [h, mem_image]
  simp

/-- P. 10: the middle of `[0, s]` gives a bijection of `S / ± 1` with the points of order `2` of
`X_S`: two vertices have the same image only when they are equal or opposite, and the images are the
points `p ≠ 0` with `2 p = 0`. It commutes with the action of `ω`. -/
@[montpellier "148, 10"]
theorem middle_bijective :
    (∀ s ∈ hexagonVertices, ∀ t ∈ hexagonVertices, middle s = middle t ↔ s = t ∨ s = -t) ∧
      (∀ p : 𝕋 × 𝕋, (p ≠ 0 ∧ 2 • p = 0) ↔ ∃ s ∈ hexagonVertices, middle s = p) ∧
        ∀ s : ℤ × ℤ, middle (rotSix s) = rotSix (middle s) := by
  have h2 := nsmul_eq_zero_iff_aux (n := 2) two_pos
  set u : 𝕋 := ((1 / 2 : ℝ) : 𝕋) with hu
  have hun : (((-1 : ℝ) / 2 : ℝ) : 𝕋) = u := by
    rw [hu, ← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
    exact ⟨-1, by norm_num⟩
  have h3 : ∀ x : 𝕋, 2 • x = 0 ↔ x = 0 ∨ x = u := by
    intro x
    rw [h2]
    constructor
    · rintro ⟨m, hm, rfl⟩
      interval_cases m
      · exact .inl (by simp)
      · exact .inr (by norm_num [hu])
    · rintro (rfl | rfl)
      · exact ⟨0, two_pos, by simp⟩
      · exact ⟨1, one_lt_two, by norm_num [hu]⟩
  have hu0 : u ≠ 0 := by
    intro h
    obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 h
    rw [zsmul_eq_mul, mul_one] at hm
    have h4 : (2 * m : ℤ) = 1 := by
      have : (2 * m : ℝ) = 1 := by rw [hm]; norm_num
      exact_mod_cast this
    lia
  have hm : middle (1, 0) = (u, 0) ∧ middle (-1, 0) = (u, 0) ∧ middle (0, 1) = (0, u) ∧
      middle (0, -1) = (0, u) ∧ middle (-1, 1) = (u, u) ∧ middle (1, -1) = (u, u) := by
    have h5 : ∀ a b : ℤ, middle (a, b) = (((a / 2 : ℝ) : 𝕋), ((b / 2 : ℝ) : 𝕋)) := fun _ _ => rfl
    simp only [h5, Int.cast_one, Int.cast_neg, Int.cast_zero, zero_div, hun, ← hu,
      AddCircle.coe_zero, and_self]
  obtain ⟨m1, m2, m3, m4, m5, m6⟩ := hm
  refine ⟨?_, ?_, ?_⟩
  · intro s hs t ht
    simp only [hexagonVertices, mem_insert, mem_singleton] at hs ht
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [m1, m2, m3, m4, m5, m6, hu0, hu0.symm]
  · rintro ⟨x, y⟩
    simp only [hexagonVertices, mem_insert, mem_singleton, exists_eq_or_imp, exists_eq_left,
      m1, m2, m3, m4, m5, m6]
    have h4 : 2 • ((x, y) : 𝕋 × 𝕋) = 0 ↔ 2 • x = 0 ∧ 2 • y = 0 := by
      rw [Prod.ext_iff]
      rfl
    rw [h4, h3, h3]
    constructor
    · rintro ⟨h, rfl | rfl, rfl | rfl⟩
      · exact absurd rfl h
      · simp
      · simp
      · simp
    · intro h
      simp only [Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp [hu0]
  · rintro ⟨a, b⟩
    simp only [middle, rotSix, Prod.mk.injEq, ← AddCircle.coe_neg, ← AddCircle.coe_add]
    constructor <;> congr 1 <;> push_cast <;> ring

end Fixed

/-! ### Cells -/

section Cells

/-- The oriented edges of a subdivision whose vertices are `(ℤ/n)²`, with `m` directions at each
vertex. -/
abbrev Dart (n m : ℕ) : Type := (ZMod n × ZMod n) × ZMod m

/-- The number of orbits of a permutation. -/
noncomputable def orbits {D : Type*} (φ : Equiv.Perm D) : ℕ :=
  Nat.card (Quotient (Equiv.Perm.SameCycle.setoid φ))

/-- The orbits are the fibres of an invariant map, when two elements of a fibre are related by a
power of the permutation. -/
theorem orbits_eq {D F : Type*} [Fintype F] (φ : Equiv.Perm D) (f : D → F)
    (hf : Function.Surjective f) (h1 : ∀ x, f (φ x) = f x) (m : ℕ)
    (h2 : ∀ x y, f x = f y → ∃ k < m, (φ ^ k) x = y) : orbits φ = Fintype.card F := by
  have h3 : ∀ (k : ℕ) x, f ((φ ^ k) x) = f x := fun k => by
    induction k with
    | zero => exact fun _ => rfl
    | succ k ih => exact fun x => by rw [pow_succ', Equiv.Perm.mul_apply, h1, ih]
  have h4 : ∀ x y, φ.SameCycle x y → f x = f y := by
    rintro x _ ⟨k, rfl⟩
    obtain ⟨k, rfl | rfl⟩ := k.eq_nat_or_neg
    · rw [zpow_natCast, h3]
    · have := h3 k ((φ ^ (-(k : ℤ))) x)
      rw [← this, ← Equiv.Perm.mul_apply, ← zpow_natCast, ← zpow_add, add_neg_cancel, zpow_zero]
      rfl
  rw [orbits, ← Nat.card_eq_fintype_card]
  refine Nat.card_congr (Equiv.ofBijective (Quotient.lift f h4) ⟨?_, fun y => ?_⟩)
  · rintro ⟨x⟩ ⟨y⟩ h
    obtain ⟨k, -, hk⟩ := h2 x y h
    exact Quotient.sound ⟨k, by rw [zpow_natCast, hk]⟩
  · obtain ⟨x, rfl⟩ := hf y
    exact ⟨Quotient.mk _ x, rfl⟩

/-- Turning around the origin of an oriented edge: the orbits are the vertices. -/
def nextVertex (n m : ℕ) : Equiv.Perm (Dart n m) :=
  Equiv.prodCongr (Equiv.refl _) (Equiv.addRight 1)

/-- The orientation reversal, for the directions `d`: the direction `k` is changed into `k + s`. The
orbits are the edges. -/
def nextEdge (n : ℕ) {m : ℕ} (d : ZMod m → ZMod n × ZMod n) (s : ZMod m) (hs : s + s = 0)
    (hd : ∀ k, d (k + s) = -d k) : Equiv.Perm (Dart n m) where
  toFun x := (x.1 + d x.2, x.2 + s)
  invFun x := (x.1 + d x.2, x.2 + s)
  left_inv x := Prod.ext (by simp [hd]) (by simp [add_assoc, hs])
  right_inv x := Prod.ext (by simp [hd]) (by simp [add_assoc, hs])

/-- Walking along the face on the left: the oriented edge is followed to its end and one takes there
the oriented edge which precedes the reversed one. The orbits are the faces. -/
def nextFace (n : ℕ) {m : ℕ} (d : ZMod m → ZMod n × ZMod n) (s : ZMod m) (hs : s + s = 0)
    (hd : ∀ k, d (k + s) = -d k) : Equiv.Perm (Dart n m) :=
  (nextVertex n m)⁻¹ * nextEdge n d s hs hd

/-- The four directions `1, i, -1, -i`. -/
def dirFour (n : ℕ) : ZMod 4 → ZMod n × ZMod n := ![(1, 0), (0, 1), (-1, 0), (0, -1)]

/-- The six directions `1, ω, ω², -1, -ω, -ω²`. -/
def dirSix (n : ℕ) : ZMod 6 → ZMod n × ZMod n :=
  ![(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)]

theorem dirFour_neg (n : ℕ) (k : ZMod 4) : dirFour n (k + 2) = -dirFour n k := by
  obtain rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by
    revert k
    decide
  · exact Prod.ext rfl neg_zero.symm
  · exact Prod.ext neg_zero.symm rfl
  · exact Prod.ext (neg_neg _).symm neg_zero.symm
  · exact Prod.ext neg_zero.symm (neg_neg _).symm

theorem dirSix_neg (n : ℕ) (k : ZMod 6) : dirSix n (k + 3) = -dirSix n k := by
  obtain rfl | rfl | rfl | rfl | rfl | rfl :
      k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by
    revert k
    decide
  · exact Prod.ext rfl neg_zero.symm
  · exact Prod.ext neg_zero.symm rfl
  · exact Prod.ext (neg_neg _).symm rfl
  · exact Prod.ext (neg_neg _).symm neg_zero.symm
  · exact Prod.ext neg_zero.symm (neg_neg _).symm
  · exact Prod.ext rfl (neg_neg _).symm

/-- The square subdivision of the torus with vertices `(ℤ/n)²`: for `n = 1` it is the
decomposition of `X_S` of p. 6, for `n = 2` its inverse image by the multiplication by `2`. -/
def squareEdge (n : ℕ) : Equiv.Perm (Dart n 4) := nextEdge n (dirFour n) 2 (by decide) (dirFour_neg
n)

/-- The faces of the square subdivision. -/
def squareFace (n : ℕ) : Equiv.Perm (Dart n 4) := nextFace n (dirFour n) 2 (by decide) (dirFour_neg
n)

/-- The triangular subdivision of the torus with vertices `(ℤ/n)²`: for `n = 1` it is the
decomposition of `X_S` of p. 12, for `n = 2` the one of p. 14. -/
def hexagonEdge (n : ℕ) : Equiv.Perm (Dart n 6) := nextEdge n (dirSix n) 3 (by decide) (dirSix_neg
n)

/-- The faces of the triangular subdivision. -/
def hexagonFace (n : ℕ) : Equiv.Perm (Dart n 6) := nextFace n (dirSix n) 3 (by decide) (dirSix_neg
n)

/-- P. 6: the decomposition of the square torus has one vertex, two edges and one face; its inverse
image by the multiplication by `2` has four vertices, eight edges and four faces. -/
@[montpellier "148, 6"]
theorem square_cells :
    (orbits (nextVertex 1 4) = 1 ∧ orbits (squareEdge 1) = 2 ∧ orbits (squareFace 1) = 1) ∧
    orbits (nextVertex 2 4) = 4 ∧ orbits (squareEdge 2) = 8 ∧ orbits (squareFace 2) = 4 := by
  let e : ∀ n, Dart n 4 → Dart n 2 := fun n x =>
    if x.2 = 0 then (x.1, 0) else if x.2 = 1 then (x.1, 1) else
      if x.2 = 2 then (x.1 + dirFour n 2, 0) else (x.1 + dirFour n 3, 1)
  let c : ∀ n, Dart n 4 → ZMod n × ZMod n := fun n x =>
    x.1 + (![(0, 0), (-1, 0), (-1, -1), (0, -1)] : Fin 4 → ZMod n × ZMod n) x.2
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · exact orbits_eq _ Prod.fst (by decide) (by decide) 4 (by decide)
  · exact orbits_eq _ (e 1) (by decide) (by decide) 2 (by decide)
  · exact orbits_eq _ (c 1) (by decide) (by decide) 4 (by decide)
  · exact orbits_eq _ Prod.fst (by decide) (by decide) 4 (by decide +kernel)
  · exact orbits_eq _ (e 2) (by decide) (by decide) 2 (by decide +kernel)
  · exact orbits_eq _ (c 2) (by decide) (by decide) 4 (by decide +kernel)

/-- Pp. 12, 14: the decomposition of the hexagonal torus in triangles has one vertex, three edges
and two faces; the doubled one has four vertices, twelve edges and eight faces. -/
@[montpellier "148, 12–14"]
theorem hexagon_cells :
    (orbits (nextVertex 1 6) = 1 ∧ orbits (hexagonEdge 1) = 3 ∧ orbits (hexagonFace 1) = 2) ∧
    orbits (nextVertex 2 6) = 4 ∧ orbits (hexagonEdge 2) = 12 ∧ orbits (hexagonFace 2) = 8 := by
  let e : ∀ n, Dart n 6 → Dart n 3 := fun n x =>
    if x.2 = 0 then (x.1, 0) else if x.2 = 1 then (x.1, 1) else if x.2 = 2 then (x.1, 2) else
      if x.2 = 3 then (x.1 + dirSix n 3, 0) else if x.2 = 4 then (x.1 + dirSix n 4, 1) else
        (x.1 + dirSix n 5, 2)
  let c : ∀ n, Dart n 6 → Dart n 2 := fun n x =>
    if x.2 = 0 then (x.1, 0) else if x.2 = 1 then (x.1, 1) else
      if x.2 = 2 then (x.1 + dirSix n 3, 0) else if x.2 = 3 then (x.1 + dirSix n 4, 1) else
        if x.2 = 4 then (x.1 + dirSix n 4, 0) else (x.1 + dirSix n 5, 1)
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · exact orbits_eq _ Prod.fst (by decide) (by decide) 6 (by decide +kernel)
  · exact orbits_eq _ (e 1) (by decide) (by decide) 2 (by decide +kernel)
  · exact orbits_eq _ (c 1) (by decide) (by decide) 3 (by decide +kernel)
  · exact orbits_eq _ Prod.fst (by decide) (by decide) 6 (by decide +kernel)
  · exact orbits_eq _ (e 2) (by decide) (by decide) 2 (by decide +kernel)
  · exact orbits_eq _ (c 2) (by decide) (by decide) 3 (by decide +kernel)

/-! ### The quotients by `±1` -/

/-- The directions of the square case up to sign, modulo `2`. -/
def dirTwo : ZMod 2 → ZMod 2 × ZMod 2 := ![(1, 0), (0, 1)]

/-- The directions of the hexagonal case up to sign, modulo `2`. -/
def dirThree : ZMod 3 → ZMod 2 × ZMod 2 := ![(1, 0), (0, 1), (1, 1)]

/-- The edges of the quotient of the square subdivision by `±1`. -/
def squareQuotientEdge : Equiv.Perm (Dart 2 2) := nextEdge 2 dirTwo 0 (by decide) (by decide)

/-- The faces of the quotient of the square subdivision by `±1`. -/
def squareQuotientFace : Equiv.Perm (Dart 2 2) := nextFace 2 dirTwo 0 (by decide) (by decide)

/-- The edges of the quotient of the triangular subdivision by `±1`. -/
def hexagonQuotientEdge : Equiv.Perm (Dart 2 3) := nextEdge 2 dirThree 0 (by decide) (by decide)

/-- The faces of the quotient of the triangular subdivision by `±1`. -/
def hexagonQuotientFace : Equiv.Perm (Dart 2 3) := nextFace 2 dirThree 0 (by decide) (by decide)

/-- The map of `Dart 2 2` is the quotient by `-1` of the square subdivision with four vertices. -/
theorem square_quotient : ∃ q : Dart 2 4 → Dart 2 2, Function.Surjective q ∧
    (∀ x y, q x = q y ↔ y = x ∨ y = (-x.1, x.2 + 2)) ∧
    (∀ x, q (nextVertex 2 4 x) = nextVertex 2 2 (q x)) ∧
    (∀ x, q (squareEdge 2 x) = squareQuotientEdge (q x)) ∧
    ∀ x, q (squareFace 2 x) = squareQuotientFace (q x) :=
  ⟨fun x => (x.1, ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) x.2), by decide, by decide +kernel,
    by decide, by decide, by decide⟩

/-- The map of `Dart 2 3` is the quotient by `-1` of the triangular subdivision with four
vertices. -/
theorem hexagon_quotient : ∃ q : Dart 2 6 → Dart 2 3, Function.Surjective q ∧
    (∀ x y, q x = q y ↔ y = x ∨ y = (-x.1, x.2 + 3)) ∧
    (∀ x, q (nextVertex 2 6 x) = nextVertex 2 3 (q x)) ∧
    (∀ x, q (hexagonEdge 2 x) = hexagonQuotientEdge (q x)) ∧
    ∀ x, q (hexagonFace 2 x) = hexagonQuotientFace (q x) :=
  ⟨fun x => (x.1, ZMod.castHom (by decide : 3 ∣ 6) (ZMod 3) x.2), by decide, by decide +kernel,
    by decide, by decide, by decide⟩

/-- P. 6: the quotient of the square torus by `±1` has four vertices, four edges and two faces. The
page describes it as a sphere divided in two square faces which meet along an equator with four
edges; only the numbers of cells are stated here. -/
@[montpellier "148, 6"]
theorem square_quotient_cells : orbits (nextVertex 2 2) = 4 ∧ orbits squareQuotientEdge = 4 ∧
    orbits squareQuotientFace = 2 := by
  refine ⟨?_, ?_, ?_⟩
  · exact orbits_eq _ Prod.fst (by decide) (by decide) 2 (by decide)
  · exact orbits_eq (F := ZMod 2 × ZMod 2) _ (fun x => (x.2, if x.2 = 0 then x.1.2 else x.1.1))
      (by decide) (by decide) 2 (by decide)
  · exact orbits_eq (F := ZMod 2) _ (fun x => x.1.1 + x.1.2 + x.2) (by decide) (by decide) 4
      (by decide)

/-- P. 14: the quotient of the hexagonal torus by `±1` has four vertices and six edges, as on the
page, and four faces. -/
@[montpellier "148, 14"]
theorem hexagon_quotient_cells : orbits (nextVertex 2 3) = 4 ∧ orbits hexagonQuotientEdge = 6 ∧
    orbits hexagonQuotientFace = 4 := by
  refine ⟨?_, ?_, ?_⟩
  · exact orbits_eq _ Prod.fst (by decide) (by decide) 3 (by decide)
  · exact orbits_eq (F := ZMod 3 × ZMod 2) _
      (fun x => (x.2, if x.2 = 0 then x.1.2 else if x.2 = 1 then x.1.1 else x.1.1 + x.1.2))
      (by decide) (by decide) 2 (by decide)
  · exact orbits_eq (F := ZMod 2 × ZMod 2) _
      (fun x => x.1 + if x.2 = 0 then (0, 0) else if x.2 = 1 then (0, 1) else (1, 0))
      (by decide) (by decide) 3 (by decide +kernel)

/-- P. 14: this quotient is the tetrahedron: the edges join the vertices two by two, that is, two
distinct vertices are joined by exactly one edge, each vertex being of order `3` and each face a
triangle. -/
@[montpellier "148, 14"]
theorem tetrahedron_adjacent :
    (∀ v w : ZMod 2 × ZMod 2, v ≠ w → ∃ x : Dart 2 3, x.1 = v ∧ (hexagonQuotientEdge x).1 = w ∧
      ∀ y : Dart 2 3, y.1 = v → (hexagonQuotientEdge y).1 = w → y = x) ∧
    (∀ x, (hexagonQuotientEdge x).1 ≠ x.1) ∧
    (∀ x, (nextVertex 2 3 ^ 3) x = x ∧ nextVertex 2 3 x ≠ x) ∧
    ∀ x, (hexagonQuotientFace ^ 3) x = x ∧ hexagonQuotientFace x ≠ x := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- The orientation-preserving automorphisms of the tetrahedron which fix the vertex `e`, image of
the origin. -/
def tetrahedronStabilizer : Subgroup (Equiv.Perm (Dart 2 3)) where
  carrier := {f | (∀ x, f (nextVertex 2 3 x) = nextVertex 2 3 (f x)) ∧
    (∀ x, f (hexagonQuotientEdge x) = hexagonQuotientEdge (f x)) ∧ ∀ x, (f x).1 = 0 ↔ x.1 = 0}
  mul_mem' {f g} hf hg := ⟨fun x => by simp [hf.1, hg.1], fun x => by simp [hf.2.1, hg.2.1],
    fun x => (hf.2.2 _).trans (hg.2.2 x)⟩
  one_mem' := ⟨fun _ => rfl, fun _ => rfl, fun _ => .rfl⟩
  inv_mem' {f} hf := by
    have h1 : ∀ x, f (f⁻¹ x) = x := f.apply_symm_apply
    refine ⟨fun x => ?_, fun x => ?_, fun x => ?_⟩
    · rw [Equiv.Perm.inv_eq_iff_eq, hf.1, h1]
    · rw [Equiv.Perm.inv_eq_iff_eq, hf.2.1, h1]
    · rw [← hf.2.2, h1]

/-- The rotation of the tetrahedron induced by `ω`. -/
def tetrahedronRotation : Equiv.Perm (Dart 2 3) where
  toFun x := ((x.1.2, x.1.1 + x.1.2), x.2 + 1)
  invFun x := ((x.1.1 + x.1.2, x.1.1), x.2 + 2)
  left_inv := by unfold Function.LeftInverse; decide
  right_inv := by unfold Function.RightInverse Function.LeftInverse; decide

/-- The rotation of order `3` acts on the points of order `2` as `ω`. -/
theorem tetrahedronRotation_fst (x : Dart 2 3) : (tetrahedronRotation x).1 = rotSix x.1 := by
  revert x
  unfold rotSix
  decide

theorem tetrahedronRotation_mem : tetrahedronRotation ∈ tetrahedronStabilizer :=
  ⟨by decide, by decide, by decide⟩

/-- P. 14: the group of the automorphisms of the (oriented) tetrahedron which fix a vertex is
`ℤ/3`. -/
@[montpellier "148, 14"]
theorem tetrahedronStabilizer_equiv :
    Nonempty (tetrahedronStabilizer ≃* Multiplicative (ZMod 3)) := by
  let o : Dart 2 3 := (0, 0)
  have hreach : ∀ x : Dart 2 3, (∃ a < 3, x = (nextVertex 2 3 ^ a) o) ∨
      ∃ a < 3, ∃ b < 3, x = (nextVertex 2 3 ^ a) (hexagonQuotientEdge ((nextVertex 2 3 ^ b) o)) :=
  by decide +kernel
  have hpow : ∀ f ∈ tetrahedronStabilizer, ∀ (a : ℕ) x,
      f ((nextVertex 2 3 ^ a) x) = (nextVertex 2 3 ^ a) (f x) := by
    intro f hf a
    induction a with
    | zero => exact fun _ => rfl
    | succ a ih => exact fun x => by rw [pow_succ', Equiv.Perm.mul_apply, hf.1, ih]; rfl
  have hinj : Function.Injective fun f : tetrahedronStabilizer => (f.val o).2 := by
    intro f g hfg
    have h0 : f.val o = g.val o := Prod.ext
      (((f.property.2.2 o).2 rfl).trans ((g.property.2.2 o).2 rfl).symm) hfg
    refine Subtype.ext (Equiv.ext fun x => ?_)
    rcases hreach x with ⟨a, -, rfl⟩ | ⟨a, -, b, -, rfl⟩
    · rw [hpow _ f.property, hpow _ g.property, h0]
    · rw [hpow _ f.property, hpow _ g.property, f.property.2.1, g.property.2.1,
        hpow _ f.property, hpow _ g.property, h0]
  have hsurj : Function.Surjective fun f : tetrahedronStabilizer => (f.val o).2 := by
    intro k
    obtain ⟨j, hj⟩ : ∃ j < 3, ((tetrahedronRotation ^ j) o).2 = k := by
      revert k
      decide +kernel
    exact ⟨⟨_, tetrahedronStabilizer.pow_mem tetrahedronRotation_mem j⟩, hj.2⟩
  have hc : Nat.card tetrahedronStabilizer = 3 :=
    (Nat.card_congr (Equiv.ofBijective _ ⟨hinj, hsurj⟩)).trans (Nat.card_zmod 3)
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact ⟨mulEquivOfPrimeCardEq (p := 3) hc (by simp)⟩

end Cells

/-! ### Pages 36–38 -/

section Lambda

variable {K : Type*} [Field K]

/-- P. 36: the two forms of `λ`. -/
@[montpellier "148, 36"]
theorem lambda_eq {ξ η : K} (hξ : ξ ≠ 0) (hη : η ≠ 0) :
    (ξ + η) ^ 2 / (ξ * η) = ξ / η + η / ξ + 2 := by
  field_simp
  ring

/-- P. 36: `λ ≠ 4` means that the two points are distinct. -/
@[montpellier "148, 36"]
theorem lambda_ne_four_iff {ξ η : K} (hξ : ξ ≠ 0) (hη : η ≠ 0) :
    (ξ + η) ^ 2 / (ξ * η) ≠ 4 ↔ ξ ≠ η := by
  rw [not_iff_not, div_eq_iff (mul_ne_zero hξ hη), ← sub_eq_zero, ← sub_eq_zero (a := ξ)]
  have h : (ξ + η) ^ 2 - 4 * (ξ * η) = (ξ - η) ^ 2 := by ring
  rw [h, sq_eq_zero_iff]

/-- P. 36: over an algebraically closed field, `λ` determines the pair `{ξ, η}` of points of `L₂`
up to an automorphism `c` of the line `L₁`, which acts by `c²` on `L₂ = L₁ ⊗ L₁`. The page adds that
the isomorphism is not unique: `c` and `-c` have the same effect. -/
@[montpellier "148, 36"]
theorem lambda_eq_iff [IsAlgClosed K] {ξ η ξ' η' : K} (hξ : ξ ≠ 0) (hη : η ≠ 0) (hξ' : ξ' ≠ 0)
    (hη' : η' ≠ 0) : (ξ + η) ^ 2 / (ξ * η) = (ξ' + η') ^ 2 / (ξ' * η') ↔
      ∃ c : K, c ≠ 0 ∧ ((ξ' = c ^ 2 * ξ ∧ η' = c ^ 2 * η) ∨ (ξ' = c ^ 2 * η ∧ η' = c ^ 2 * ξ)) := by
  constructor
  · intro h
    rw [div_eq_div_iff (mul_ne_zero hξ hη) (mul_ne_zero hξ' hη')] at h
    have h1 : (ξ * η' - η * ξ') * (ξ * ξ' - η * η') = 0 := by linear_combination h
    rcases mul_eq_zero.1 h1 with h2 | h2
    · obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (ξ' / ξ) two_pos
      refine ⟨c, ?_, .inl ⟨?_, ?_⟩⟩
      · rintro rfl
        exact div_ne_zero hξ' hξ (by rw [← hc]; ring)
      · rw [hc, div_mul_cancel₀ _ hξ]
      · rw [hc, div_mul_eq_mul_div, eq_div_iff hξ]
        linear_combination h2
    · obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (ξ' / η) two_pos
      refine ⟨c, ?_, .inr ⟨?_, ?_⟩⟩
      · rintro rfl
        exact div_ne_zero hξ' hη (by rw [← hc]; ring)
      · rw [hc, div_mul_cancel₀ _ hη]
      · rw [hc, div_mul_eq_mul_div, eq_div_iff hη]
        linear_combination -h2
  · rintro ⟨c, hc, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · field_simp
    · field_simp
      ring

/-- P. 36: when `ξ₀ η₀ = 1` and `μ = ξ₀ + η₀`, the elements `ξ₀, η₀` are the solutions of
`z² - μ z + 1 = 0`, and they are distinct when `μ² - 4 ≠ 0`. -/
@[montpellier "148, 36"]
theorem mu_roots {ξ η : K} (h : ξ * η = 1) : (∀ z, z ^ 2 - (ξ + η) * z + 1 = 0 ↔ z = ξ ∨ z = η) ∧
    ((ξ + η) ^ 2 - 4 ≠ 0 ↔ ξ ≠ η) := by
  constructor
  · intro z
    rw [← sub_eq_zero (a := z) (b := ξ), ← sub_eq_zero (a := z) (b := η), ← mul_eq_zero]
    exact Eq.congr_left (by linear_combination -h)
  · have h1 : (ξ + η) ^ 2 - 4 = (ξ - η) ^ 2 := by linear_combination 4 * h
    rw [h1, not_iff_not, sq_eq_zero_iff, sub_eq_zero]

/-- P. 36: the set `I` of the marked points, the square roots of `ξ₀` and `η₀`, is the set of the
solutions of `z⁴ - μ z² + 1 = 0`. -/
@[montpellier "148, 36"]
theorem marked_points {ξ η : K} (h : ξ * η = 1) (z : K) :
    z ^ 4 - (ξ + η) * z ^ 2 + 1 = 0 ↔ z ^ 2 = ξ ∨ z ^ 2 = η := by
  rw [← (mu_roots h).1]
  exact Eq.congr_left (by ring)

/-- P. 38: replacing the basis `e₁` by `ζ e₁` with `ζ⁴ = 1` keeps the condition `ξ₀ η₀ = 1` and
changes `μ` into `ζ² μ`, which is `μ` or `-μ`. -/
@[montpellier "148, 38"]
theorem mu_change {ξ η ζ : K} (h : ξ * η = 1) (hζ : ζ ^ 4 = 1) :
    (ζ ^ 2 * ξ) * (ζ ^ 2 * η) = 1 ∧ ζ ^ 2 * ξ + ζ ^ 2 * η = ζ ^ 2 * (ξ + η) ∧
      ((ζ = 1 ∨ ζ = -1) ∧ ζ ^ 2 * (ξ + η) = ξ + η ∨
        ζ ^ 2 = -1 ∧ ζ ^ 2 * (ξ + η) = -(ξ + η)) := by
  refine ⟨by linear_combination ζ ^ 4 * h + hζ, by ring, ?_⟩
  have h1 : (ζ ^ 2 - 1) * (ζ ^ 2 + 1) = 0 := by linear_combination hζ
  rcases mul_eq_zero.1 h1 with h2 | h2
  · have h3 : ζ ^ 2 = 1 := sub_eq_zero.1 h2
    exact .inl ⟨sq_eq_one_iff.1 h3, by rw [h3, one_mul]⟩
  · have h3 : ζ ^ 2 = -1 := eq_neg_of_add_eq_zero_left h2
    exact .inr ⟨h3, by rw [h3, neg_one_mul]⟩

end Lambda

/-! ### Page 66 -/

/-- P. 66: the system `β + γ = α'`, `γ + α = β'`, `α + β = γ'` has an integral solution if and only
if `α' + β' + γ'` is even. -/
@[montpellier "148, 66"]
theorem exists_int_iff (a b c : ℤ) :
    (∃ x y z : ℤ, y + z = a ∧ z + x = b ∧ x + y = c) ↔ Even (a + b + c) := by
  constructor
  · rintro ⟨x, y, z, rfl, rfl, rfl⟩
    exact ⟨x + y + z, by ring⟩
  · rintro ⟨s, hs⟩
    exact ⟨s - a, s - b, s - c, by lia, by lia, by lia⟩

/-- P. 66: the numbers of edges `α, β, γ` of the triangle are determined by the numbers of points
`α', β', γ'` on the three circles. For them to be natural numbers one needs, besides the parity
condition of the page, the three triangle inequalities, which the page does not write. -/
@[montpellier "148, 66"]
theorem existsUnique_nat_iff (a b c : ℕ) :
    (∃! t : ℕ × ℕ × ℕ, t.2.1 + t.2.2 = a ∧ t.2.2 + t.1 = b ∧ t.1 + t.2.1 = c) ↔
      Even (a + b + c) ∧ a ≤ b + c ∧ b ≤ c + a ∧ c ≤ a + b := by
  constructor
  · rintro ⟨⟨x, y, z⟩, ⟨rfl, rfl, rfl⟩, -⟩
    exact ⟨⟨x + y + z, by ring⟩, by lia, by lia, by lia⟩
  · rintro ⟨⟨s, hs⟩, h1, h2, h3⟩
    refine ⟨(s - a, s - b, s - c), ⟨by lia, by lia, by lia⟩, ?_⟩
    rintro ⟨x, y, z⟩ ⟨h4, h5, h6⟩
    ext <;> simp only at * <;> lia

/-- P. 66: the map on the sphere with three vertices and `α + β + γ` edges, where `α, β, γ ≥ 1`. The
`(α - 1) + (β - 1) + (γ - 1)` bigons and the two triangles are `α + β + γ - 1` faces, the number
given by the page, and Euler's formula holds. The number of bigons is `α + β + γ - 3`; the value
written next to it on the page is compared with it in `bigons_count_fails`. -/
@[montpellier "148, 66"]
theorem faces_count {α β γ : ℕ} (hα : 1 ≤ α) (hβ : 1 ≤ β) (hγ : 1 ≤ γ) :
    (α - 1) + (β - 1) + (γ - 1) = α + β + γ - 3 ∧
    (α - 1) + (β - 1) + (γ - 1) + 2 = α + β + γ - 1 ∧
    (3 : ℤ) - (α + β + γ) + (α + β + γ - 1 : ℕ) = 2 := by
  lia

/-- P. 66: the page also writes `= α + β + γ - 2` for the number `(α - 1) + (β - 1) + (γ - 1)` of
bigons (read on the facsimile). The sum is one less; the total number of faces of the page is
the one of `faces_count`. -/
@[montpellier "148, 66"]
theorem bigons_count_fails (α β γ : ℤ) : (α - 1) + (β - 1) + (γ - 1) ≠ α + β + γ - 2 := by
  lia

end Grothendieck.Folder148
