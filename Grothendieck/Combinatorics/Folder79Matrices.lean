/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
import Grothendieck.Attr

/-!
# Folder 79: the triangles of a free module of rank two, and the matrices of the flags

Folder 79 of the Montpellier fonds (« 2-polyèdres réguliers triangulés, et modules libres de
rang 2 sur les anneaux `Λ = ℤ/nℤ` et `Λ = ℤ` », transcription `transcripts/79/batch-*.fr.tex`,
modernised reading `transcripts/79/79.modern.tex`) draws a triangulated surface on the vectors
of a free module `M` of rank two: the vertices are the elements of a basis up to sign, the
edges the bases `(x, y)`, the faces the triples `x + y + z = 0`, the type of an edge its
determinant `x ∧ y` up to sign. This file proves, in coordinates (`M = R²`, `x ∧ y` is
`wedge x y`), statements of §§ I–VIII that the earlier file `Folder79.lean` does not cover, in
the order of the pages. Page numbers are ours (the archive's).

## Main results

* `page3_wedge` (p. 3): `x + y + z = 0` gives `x ∧ y = y ∧ z = z ∧ x`.
* `page9_faces` (Proposition, pp. 9–10): if `2 ≠ 0` and `(x, y)` is a basis, the third vertex
  of a face on the edge `{ẋ, ẏ}` is `±(x + y)` or `±(x − y)`, and these two are distinct.
* `page21_stab` (pp. 21–22): an automorphism fixing the three vertices of a face is `± id`.
* `page27_relations`, `page27_orders` (pp. 27, 36): the matrices `λ₀, λ₁, λ_∞`, `r₀, r₁, r_∞` of
  the « formulaire » satisfy the relations of the cartographic groups, `λ_∞λ₁λ₀ = 1` in
  `SL(2, ℤ)` itself, and `λ_∞³ = λ₁² = −1`; `page33_flags`: the flag automorphisms of
  pp. 32–34 are `r₀, −r₁, −r_∞`, of determinant `−1`, with products `λ₀, −λ₁, −λ_∞`, and
  `(−λ_∞)³ = 1` (the choice (88)).
* `page46_fails` (p. 46): « l'unique orbite de cardinal `φ(n)/2` » is not unique for `n = 10`.
* `page66_int`, `page66_zmod5` (pp. 66–67): three vectors pairwise in basis satisfy
  `z = ±x ± y` over `ℤ` (the page says the relation fails « même sur `ℤ` »), not over `ℤ/5`.
* `page74_char_two` (p. 74, (15)): when `2 = 0` the triangles of the graph of a type are faces.
* `page83_additive_fails`, `page83_semilinear` (pp. 82–83): an additive automorphism of `M`
  need not respect the bases (over `𝔽₂ × 𝔽₂`); a semi-linear one does.
* `page93_conj`, `page93_normaliser` (p. 93): `int(g)` of a unipotent matrix, and its
  normaliser in `SL(2, R)` is the triangular group, over any commutative ring.
* `page109_square` (p. 109): `diag(λ, λ⁻¹)` acts on the unipotent group by `λ²`.
* `page113_torus` (pp. 113–114): the triangulated torus `{3,6}_(3,0)` on `(ℤ/3)²`, every edge
  in two faces, has a triangle in its graph that is no face; it answers « J'ignore s'il
  existe … » for orientable surfaces.
* `page142_fails`, `page142_right` (p. 142): the orders `φ(n)/2` of `Z'_n`.
* `page195_commutant` (Proposition, p. 195): a permutation of `ℤ/n` commuting with the
  translations is a translation.
* `page272_counts` (pp. 272–273, and the count of pp. 24–26): the numbers of elements of
  `M*`, `SL(2, ℤ/n)` and `GL(2, ℤ/n)`.

## References

* A. Grothendieck, folder 79 (Montpellier), pp. 3–273; modernised reading
  `transcripts/79/79.modern.tex` of the edition.
-/

@[expose] public section

namespace Grothendieck.Folder79Matrices

open Matrix

section Ring

variable {R : Type*} [CommRing R]

/-- `x ∧ y` for `x, y ∈ R²`, in coordinates. -/
def wedge (x y : Fin 2 → R) : R := x 0 * y 1 - x 1 * y 0

theorem wedge_swap (x y : Fin 2 → R) : wedge y x = -wedge x y := by unfold wedge; ring

/-- Cramer's rule: `(x ∧ y) z = (z ∧ y) x + (x ∧ z) y`. -/
theorem cramer (x y z : Fin 2 → R) : wedge x y • z = wedge z y • x + wedge x z • y := by
  funext i
  fin_cases i <;>
    simp only [wedge, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one,
      Fin.isValue] <;> ring

omit [CommRing R] in
theorem mat_eq {a b c d a' b' c' d' : R} :
    !![a, b; c, d] = !![a', b'; c', d'] ↔ a = a' ∧ b = b' ∧ c = c' ∧ d = d' := by
  constructor
  · intro h
    exact ⟨by simpa using congrFun (congrFun h 0) 0, by simpa using congrFun (congrFun h 0) 1,
      by simpa using congrFun (congrFun h 1) 0, by simpa using congrFun (congrFun h 1) 1⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩; rfl

/-- If `x ∧ y` is a unit, `a x + b y = 0` forces `a = b = 0`. -/
theorem coeff_zero {x y : Fin 2 → R} (hu : IsUnit (wedge x y)) {a b : R}
    (h : a • x + b • y = 0) : a = 0 ∧ b = 0 := by
  have e0 := congrFun h 0
  have e1 := congrFun h 1
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at e0 e1
  have ha : a * wedge x y = 0 := by unfold wedge; linear_combination y 1 * e0 - y 0 * e1
  have hb : b * wedge x y = 0 := by unfold wedge; linear_combination x 0 * e1 - x 1 * e0
  exact ⟨hu.mul_left_eq_zero.1 ha, hu.mul_left_eq_zero.1 hb⟩

/-- **Page 3.** For `x + y + z = 0`, `x ∧ y = y ∧ z = z ∧ x`: so `(x, y)` is a basis iff
`(y, z)` is, iff `(z, x)` is, and the common value is the type of the triangle. -/
@[montpellier "79, 3–4"]
theorem page3_wedge {x y z : Fin 2 → R} (h : x + y + z = 0) :
    wedge x y = wedge y z ∧ wedge y z = wedge z x := by
  obtain rfl := eq_neg_of_add_eq_zero_right h
  constructor <;> simp only [wedge, Pi.neg_apply, Pi.add_apply] <;> ring

/-- **Proposition, pages 9 and 10.** If `2 ≠ 0` in `R` and `(x, y)` is a basis, a face
`{εx, ε'y, z}` (`ε, ε' = ±1`, sum zero) on the edge `{ẋ, ẏ}` has `z = ±(x + y)` or
`z = ±(x − y)`, and `x + y ≠ ±(x − y)`: the edge lies in exactly two faces. -/
@[montpellier "79, 9–10"]
theorem page9_faces (h2 : (2 : R) ≠ 0) {x y : Fin 2 → R} (hu : IsUnit (wedge x y)) :
    (∀ a b : R, (a = 1 ∨ a = -1) → (b = 1 ∨ b = -1) → ∀ z, a • x + b • y + z = 0 →
      z = x + y ∨ z = -(x + y) ∨ z = x - y ∨ z = -(x - y)) ∧
    x + y ≠ x - y ∧ x + y ≠ -(x - y) := by
  refine ⟨?_, fun h => h2 ?_, fun h => h2 ?_⟩
  · rintro a b (rfl | rfl) (rfl | rfl) z hz <;> obtain rfl := eq_neg_of_add_eq_zero_right hz
    · exact Or.inr (Or.inl (by module))
    · exact Or.inr (Or.inr (Or.inr (by module)))
    · exact Or.inr (Or.inr (Or.inl (by module)))
    · exact Or.inl (by module)
  · have e : (0 : R) • x + (2 : R) • y = (x + y) - (x - y) := by module
    rw [h, sub_self] at e
    exact (coeff_zero hu e).2
  · have e : (2 : R) • x + (0 : R) • y = (x + y) + (x - y) := by module
    rw [h, neg_add_cancel] at e
    exact (coeff_zero hu e).1

/-- **Pages 21 and 22.** A linear map that fixes the three vertices `ẋ, ẏ, (x + y)˙` of a face,
`A x = a x`, `A y = b y`, `A (x + y) = c (x + y)`, is the homothety `c`; for `a, b, c = ±1`
it is `± id`. -/
@[montpellier "79, 21–22"]
theorem page21_stab (A : Matrix (Fin 2) (Fin 2) R) {x y : Fin 2 → R} (hu : IsUnit (wedge x y))
    {a b c : R} (hx : A *ᵥ x = a • x) (hy : A *ᵥ y = b • y) (hz : A *ᵥ (x + y) = c • (x + y)) :
    a = c ∧ b = c ∧ ∀ v, A *ᵥ v = c • v := by
  have e : (a - c) • x + (b - c) • y = A *ᵥ (x + y) - c • (x + y) := by
    rw [mulVec_add, hx, hy]; module
  rw [hz, sub_self] at e
  obtain ⟨ha, hb⟩ := coeff_zero hu e
  have ha' : a = c := sub_eq_zero.1 ha
  have hb' : b = c := sub_eq_zero.1 hb
  refine ⟨ha', hb', fun v => ?_⟩
  have hv : wedge x y • (A *ᵥ v) = c • (wedge x y • v) := by
    rw [← mulVec_smul, cramer x y v, mulVec_add, mulVec_smul, mulVec_smul, hx, hy, ha', hb']
    module
  rw [smul_comm] at hv
  exact (hu.smul_left_cancel).1 hv

/-- **Page 74, (15).** When `2 = 0`, three vertices pairwise joined by edges of type `±e` form
a face: `z = x + y`. (Pages 68–69 had expected the typed faces to be « nettement plus fines »
than the typed edges in this case.) -/
@[montpellier "79, 74"]
theorem page74_char_two (h2 : (2 : R) = 0) (e : Rˣ) {x y z : Fin 2 → R} (hy : wedge x y = e)
    (hxz : wedge x z = e ∨ wedge x z = -e) (hzy : wedge z y = e ∨ wedge z y = -e) :
    z = x + y := by
  have hneg : -(e : R) = e := by linear_combination (-(e : R)) * h2
  rw [hneg, or_self] at hxz hzy
  have hc := cramer x y z
  rw [hy, hxz, hzy, ← smul_add] at hc
  exact e.isUnit.smul_left_cancel.1 hc

/-- **Pages 82 and 83, corrected.** A semi-linear automorphism `v ↦ A (φ ∘ v)` (`φ` a ring
automorphism) multiplies `x ∧ y` by `det A`, up to `φ`: if `det A` is a unit, it sends bases to
bases, hence triangles to triangles. -/
theorem page83_semilinear (φ : R ≃+* R) (A : Matrix (Fin 2) (Fin 2) R) (x y : Fin 2 → R) :
    wedge (A *ᵥ (φ ∘ x)) (A *ᵥ (φ ∘ y)) = A.det * φ (wedge x y) := by
  simp only [wedge, mulVec, dotProduct, Fin.sum_univ_two, det_fin_two, Function.comp_apply,
    map_sub, map_mul]
  ring

/-- **Page 93, (*).** For `g` of determinant `1`,
`g (1 t; 0 1) g⁻¹ = (1 − act, a²t; −c²t, 1 + act)`. -/
@[montpellier "79, 93"]
theorem page93_conj {a b c d : R} (h : a * d - b * c = 1) (t : R) :
    !![a, b; c, d] * !![1, t; 0, 1] * !![d, -b; -c, a] =
      !![1 - a * c * t, a ^ 2 * t; -(c ^ 2 * t), 1 + a * c * t] := by
  simp only [mul_fin_two, mat_eq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination h
  · ring
  · ring
  · linear_combination h

/-- **Page 93.** In `SL(2, R)`, `g` normalises the unipotent group `H = {(1 t; 0 1)}` (it is
enough to test `t = 1`) iff `c = 0`: `N_G(H)` is the group of upper triangular matrices. -/
@[montpellier "79, 93"]
theorem page93_normaliser {a b c d : R} (h : a * d - b * c = 1) :
    (∃ t', !![a, b; c, d] * !![1, 1; 0, 1] * !![d, -b; -c, a] = !![1, t'; 0, 1]) ↔ c = 0 := by
  constructor
  · rintro ⟨t', ht⟩
    rw [page93_conj h, mat_eq] at ht
    obtain ⟨h00, -, h10, -⟩ := ht
    have hac : a * c = 0 := by linear_combination -h00
    have hc2 : c ^ 2 = 0 := by linear_combination -h10
    linear_combination (-c) * h + d * hac - b * hc2
  · rintro rfl
    exact ⟨a ^ 2, by rw [page93_conj h, mat_eq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> ring⟩

/-- **Page 109** (and the boxed `λ²` of p. 292). The diagonal matrix `diag(λ, λ⁻¹)` normalises
the unipotent group and acts on it by `λ²`: the character `χ_s` of the stabiliser of a vertex
is `λ ↦ λ²`, not injective on `Z'_Λ`. -/
@[montpellier "79, 109"]
theorem page109_square (l : Rˣ) (t : R) :
    !![(l : R), 0; 0, ↑l⁻¹] * !![1, t; 0, 1] * !![↑l⁻¹, 0; 0, (l : R)] =
      !![1, (l : R) ^ 2 * t; 0, 1] := by
  have h := l.mul_inv
  simp only [mul_fin_two, mat_eq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    first | ring1 | linear_combination h

end Ring

/-! ### The matrices of the cartographic group (pages 27 to 36) -/

/-- `λ₀ = (1 −1; 0 1)`, image of `ρ₀` (page 27, (69)). -/
@[montpellier "79, 27"]
def lam0 : Matrix (Fin 2) (Fin 2) ℤ := !![1, -1; 0, 1]

/-- `λ₁ = (0 1; −1 0)`, image of `ρ₁` (page 27, (69)). -/
@[montpellier "79, 27"]
def lam1 : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; -1, 0]

/-- `λ_∞ = (1 −1; 1 0)`, image of `ρ_∞` (page 27, (69)). -/
@[montpellier "79, 27"]
def lamInf : Matrix (Fin 2) (Fin 2) ℤ := !![1, -1; 1, 0]

/-- `r₀ = (0 1; 1 0)`, image of `τ₀` (page 27, (72)). -/
@[montpellier "79, 27"]
def r0 : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; 1, 0]

/-- `r₁ = (−1 1; 0 1)`, image of `τ₁` (page 27, (72)). -/
@[montpellier "79, 27"]
def r1 : Matrix (Fin 2) (Fin 2) ℤ := !![-1, 1; 0, 1]

/-- `r_∞ = (−1 0; 0 1)`, image of `τ_∞` (page 27, (72)). -/
@[montpellier "79, 27"]
def rInf : Matrix (Fin 2) (Fin 2) ℤ := !![-1, 0; 0, 1]

/-- **Page 27, (69)–(72).** The images satisfy the relations (70) `ρ_∞ = τ₁τ₀`,
`ρ₀ = τ_∞τ₁`, `ρ₁ = τ₀τ_∞`, the `rᵢ` are involutions, and `λ_∞λ₁λ₀ = 1` holds in `SL(2, ℤ)`
itself, not only modulo `± 1`. -/
@[montpellier "79, 27"]
theorem page27_relations :
    lamInf * lam1 * lam0 = 1 ∧ lam0 = rInf * r1 ∧ lam1 = r0 * rInf ∧ lamInf = r1 * r0 ∧
      r0 * r0 = 1 ∧ r1 * r1 = 1 ∧ rInf * rInf = 1 := by
  simp only [lam0, lam1, lamInf, r0, r1, rInf, mul_fin_two, one_fin_two, mat_eq]
  norm_num

/-- **Pages 27 and 36.** `λ₁² = λ_∞³ = −1`, `(r₀r_∞)² = −1`, `(r₁r₀)³ = −1`: the relations
`ρ₁² = ρ_∞³ = 1` of the cartographic group, and those of `𝔊_{3,∞}`, hold modulo `± 1`; `λ_∞` has
order `6` in `SL(2, ℤ)`. -/
@[montpellier "79, 27, 36"]
theorem page27_orders :
    lam1 * lam1 = -1 ∧ lamInf ^ 3 = -1 ∧ (r0 * rInf) ^ 2 = -1 ∧ (r1 * r0) ^ 3 = -1 ∧
      lamInf ^ 6 = 1 := by
  simp only [pow_succ, pow_zero, lam1, lamInf, r0, r1, rInf, mul_fin_two, one_fin_two,
    mat_eq, neg_of]
  norm_num

/-- `τ₁ʳ = (1 −1; 0 −1)` (page 33): fixes `x`, exchanges `y` and `z = −x − y`. -/
@[montpellier "79, 33"]
def tau1 : Matrix (Fin 2) (Fin 2) ℤ := !![1, -1; 0, -1]

/-- `τ_∞ʳ = (1 0; 0 −1)` (page 33): fixes `x`, sends `y` to `−y`. -/
@[montpellier "79, 33"]
def tauInf : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; 0, -1]

/-- **Pages 32 to 34.** The automorphisms of the flag `r = (ẋ, {ẋ, ẏ}, {ẋ, ẏ, (x + y)˙})`:
`τ₀ʳ = r₀`, `τ₁ʳ = −r₁`, `τ_∞ʳ = −r_∞` act on the basis as stated (columns are images:
`τ₁ʳ y = −x − y`), are antisymplectic (determinant `−1`), and give
`ρ₀ʳ = τ_∞ʳτ₁ʳ = λ₀`, `ρ₁ʳ = τ₀ʳτ_∞ʳ = −λ₁`, `ρ_∞ʳ = τ₁ʳτ₀ʳ = −λ_∞`, with `(−λ_∞)³ = 1`
(the choice (88), where `−λ_∞` has order `3`). -/
@[montpellier "79, 32–34"]
theorem page33_flags :
    tau1 = -r1 ∧ tauInf = -rInf ∧ tau1 *ᵥ ![1, 0] = ![1, 0] ∧ tau1 *ᵥ ![0, 1] = ![-1, -1] ∧
      tauInf *ᵥ ![0, 1] = ![0, -1] ∧ r0.det = -1 ∧ tau1.det = -1 ∧ tauInf.det = -1 ∧
      tauInf * tau1 = lam0 ∧ r0 * tauInf = -lam1 ∧ tau1 * r0 = -lamInf ∧ (-lamInf) ^ 3 = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | (simp only [tau1, tauInf, r0, r1, rInf, lam0, lam1, lamInf, pow_succ, pow_zero,
        mul_fin_two, one_fin_two, mat_eq, neg_of, det_fin_two_of]; norm_num; done)
    | (funext i; fin_cases i <;> simp [tau1, tauInf, mulVec, dotProduct, Fin.sum_univ_two])

/-! ### Counterexamples and corrections -/

/-- The orbit `{u a ∣ u ∈ (ℤ/n)*}` of `a ∈ ℤ/n`. -/
def unitOrbit (n : ℕ) (a : ZMod n) [NeZero n] : Finset (ZMod n) :=
  Finset.univ.filter fun b => ∃ u : (ZMod n)ˣ, b = u * a

/-- **Page 46, (116).** The page identifies `π` with « l'unique orbite de cardinal
`φ(n)/2` » of `Z'_n` on `L' = (ℤ/n)/±1`. Not unique for `n = 10`: the orbits of `1` and `2`
under `(ℤ/10)*` are distinct, of `4` elements each, none fixed by `−1`, so both have
`2 = φ(10)/2` elements in `L'`. What holds is that `π` is the orbit of the generators. -/
@[montpellier "79, 46"]
theorem page46_fails :
    (unitOrbit 10 1).card = 4 ∧ (unitOrbit 10 2).card = 4 ∧ (2 : ZMod 10) ∉ unitOrbit 10 1 ∧
      (∀ b ∈ unitOrbit 10 1, -b ≠ b) ∧ (∀ b ∈ unitOrbit 10 2, -b ≠ b) ∧ Nat.totient 10 = 4 := by
  decide

/-- **Pages 66 and 67.** Over `ℤ`, three vectors pairwise in basis satisfy `z = ±x ± y`. The
page says the relation is « ultra faux, même sur `ℤ/nℤ` ou `ℤ` »: true over `ℤ` (here), false
over `ℤ/5` (`page66_zmod5`). -/
@[montpellier "79, 66–67"]
theorem page66_int {x y z : Fin 2 → ℤ} (hxy : IsUnit (wedge x y)) (hyz : IsUnit (wedge y z))
    (hzx : IsUnit (wedge z x)) :
    ∃ a b : ℤ, (a = 1 ∨ a = -1) ∧ (b = 1 ∨ b = -1) ∧ z = a • x + b • y := by
  have hc := cramer x y z
  have ha : wedge z y = 1 ∨ wedge z y = -1 := by
    rw [wedge_swap]; rcases Int.isUnit_iff.1 hyz with h | h <;> rw [h] <;> norm_num
  have hb : wedge x z = 1 ∨ wedge x z = -1 := by
    rw [wedge_swap]; rcases Int.isUnit_iff.1 hzx with h | h <;> rw [h] <;> norm_num
  rcases Int.isUnit_iff.1 hxy with h | h <;> rw [h] at hc
  · exact ⟨_, _, ha, hb, by rwa [one_smul] at hc⟩
  · refine ⟨-wedge z y, -wedge x z, ?_, ?_, ?_⟩
    · rcases ha with h' | h' <;> rw [h'] <;> norm_num
    · rcases hb with h' | h' <;> rw [h'] <;> norm_num
    · rw [neg_smul, neg_smul, ← neg_add, ← hc, neg_smul, one_smul, neg_neg]

/-- **Pages 66 and 67.** Over `ℤ/5`, `x = (1, 0)`, `y = (0, 1)`, `z = (1, 2)` are pairwise in
basis and `z ≠ ±x ± y`: a triangle of the graph of all edges that is no face. -/
@[montpellier "79, 66–67"]
theorem page66_zmod5 :
    IsUnit (wedge (![1, 0] : Fin 2 → ZMod 5) ![0, 1]) ∧
      IsUnit (wedge (![0, 1] : Fin 2 → ZMod 5) ![1, 2]) ∧
      IsUnit (wedge (![1, 2] : Fin 2 → ZMod 5) ![1, 0]) ∧
      ¬ ∃ a b : ZMod 5, (a = 1 ∨ a = -1) ∧ (b = 1 ∨ b = -1) ∧
        (![1, 2] : Fin 2 → ZMod 5) = a • ![1, 0] + b • ![0, 1] := by
  refine ⟨IsUnit.of_mul_eq_one 1 (by decide), IsUnit.of_mul_eq_one 4 (by decide),
    IsUnit.of_mul_eq_one 2 (by decide), by decide⟩

/-- The additive automorphism of `(𝔽₂ × 𝔽₂)²` of `page83_additive_fails`: it fixes the first
coordinate and sends the second `(c, d)` to `(d, c + d)`. -/
def addAut : (Fin 2 → ZMod 2 × ZMod 2) ≃+ (Fin 2 → ZMod 2 × ZMod 2) where
  toFun v := ![v 0, ((v 1).2, (v 1).1 + (v 1).2)]
  invFun v := ![v 0, ((v 1).1 + (v 1).2, (v 1).1)]
  left_inv := by decide
  right_inv := by decide
  map_add' := by decide

/-- **Pages 82 and 83.** « tout automorphisme *additif* (non nécessairement `Λ`-linéaire) de
`M` induit un automorphisme de `P̃_M` ! »: not over `Λ = 𝔽₂ × 𝔽₂`. The additive automorphism
`addAut` sends the basis `((1, 0), (0, 1))` to a pair whose determinant `(1, 0)` is not a unit
(the image of `(0, 1)` is not even in `M*`). Semi-linear automorphisms do respect the structure
(`page83_semilinear`). -/
@[montpellier "79, 82–83"]
theorem page83_additive_fails :
    wedge (![1, 0] : Fin 2 → ZMod 2 × ZMod 2) ![0, 1] = 1 ∧
      wedge (addAut ![1, 0]) (addAut ![0, 1]) = (1, 0) ∧ ¬ IsUnit ((1, 0) : ZMod 2 × ZMod 2) := by
  refine ⟨by decide, by decide, fun h => ?_⟩
  rw [Prod.isUnit_iff] at h
  exact not_isUnit_zero h.2

/-! ### The torus `{3,6}_(3,0)` (pages 113 and 114) -/

/-- The six neighbours of `0` in the triangulated torus on `(ℤ/3)²`. -/
def torusNbr : Finset (ZMod 3 × ZMod 3) := {(1, 0), (2, 0), (0, 1), (0, 2), (1, 1), (2, 2)}

/-- The `18` faces `{v, v + (1, 0), v + (1, 1)}` and `{v, v + (0, 1), v + (1, 1)}`. -/
def torusFaces : Finset (Finset (ZMod 3 × ZMod 3)) :=
  Finset.univ.image (fun v => {v, v + (1, 0), v + (1, 1)}) ∪
    Finset.univ.image (fun v => {v, v + (0, 1), v + (1, 1)})

/-- **Pages 113 and 114.** « J'ignore s'il existe une structure de 2-polyèdre régulier triangulé
orientable qui ne soit [pas] décrite par sa structure de graphe »: there is one. On `(ℤ/3)²`,
with neighbours `v ± (1, 0)`, `v ± (0, 1)`, `v ± (1, 1)`, the `18` faces cover every edge exactly
twice and are triangles of the graph, but `{0, (1, 0), (2, 0)}` is a triangle of the graph and no
face. (That this torus is regular and orientable is classical and not proved here.) -/
@[montpellier "79, 113–114"]
theorem page113_torus :
    torusFaces.card = 18 ∧
      (∀ v w, w - v ∈ torusNbr → (torusFaces.filter fun f => v ∈ f ∧ w ∈ f).card = 2) ∧
      (∀ f ∈ torusFaces, ∀ v ∈ f, ∀ w ∈ f, v ≠ w → w - v ∈ torusNbr) ∧
      ((1, 0) - 0 ∈ torusNbr ∧ (2, 0) - 0 ∈ torusNbr ∧ (2, 0) - (1, 0) ∈ torusNbr) ∧
      ({0, (1, 0), (2, 0)} : Finset (ZMod 3 × ZMod 3)) ∉ torusFaces := by
  refine ⟨by decide, by decide, by decide, by decide, by decide⟩

/-! ### The orders of `Z'_n` (page 142) and counts (pages 24 to 26, 272 and 273) -/

/-- **Page 142.** The page gives `Z'_9 ≃ ℤ/4`, « ordre 4 pour `n = 9` et 18 », and (doubtful
reading) « ordre 12 pour `n = 15` ou 30 »: `Z'_n = (ℤ/n)*/±1` has `φ(n)/2` elements, `3` for
`n = 9, 18` and `4` for `n = 15, 30`. -/
@[montpellier "79, 142"]
theorem page142_fails :
    Nat.totient 9 / 2 = 3 ∧ Nat.totient 18 / 2 = 3 ∧ Nat.totient 15 / 2 = 4 ∧
      Nat.totient 30 / 2 = 4 := by
  decide

/-- **Page 142.** The other orders of the page are right: `Z'_5 ≃ ℤ/2` (37); `3` for
`n = 7, 14`, `4` for `16, 20`, `5` for `11, 22`, `6` for `13, 26`, `8` for `17, 34`, `9` for
`19, 38`; `Z'_n` is trivial for `n ∈ {2, 3, 4, 6}`, of order `2` for `n ∈ {5, 8, 10, 12}`, of order
`≥ 3` for the other `n` up to `40`. -/
@[montpellier "79, 141–142"]
theorem page142_right :
    [5, 7, 14, 16, 20, 11, 22, 13, 26, 17, 34, 19, 38].map (fun n => Nat.totient n / 2) =
      [2, 3, 3, 4, 4, 5, 5, 6, 6, 8, 8, 9, 9] ∧
    ∀ n ∈ Finset.Icc 3 40, (Nat.totient n / 2 = 1 ↔ n ∈ ({3, 4, 6} : Finset ℕ)) ∧
      (Nat.totient n / 2 = 2 ↔ n ∈ ({5, 8, 10, 12} : Finset ℕ)) := by
  decide

/-- **Proposition, page 195.** A permutation of a torsor `ℤ/n` commuting with the translations
is a translation: the oriented contour structures invariant under `Λ_E` are the elements of
`Λ_E`. -/
@[montpellier "79, 195"]
theorem page195_commutant {n : ℕ} (f : ZMod n → ZMod n) (hf : ∀ x k, f (x + k) = f x + k)
    (x : ZMod n) : f x = x + f 0 := by
  rw [← zero_add x, hf, zero_add, add_comm]

/-- The number of elements of `M* ⊂ (ℤ/n)²` (vectors that belong to a basis). -/
def mStarCount (n : ℕ) [NeZero n] : ℕ :=
  (Finset.univ.filter fun x : Fin 2 → ZMod n => ∃ y : Fin 2 → ZMod n, wedge x y = 1).card

/-- The number of `2 × 2` matrices over `ℤ/n` of determinant `1`. -/
def slCount (n : ℕ) [NeZero n] : ℕ :=
  (Finset.univ.filter fun m : (ZMod n × ZMod n) × (ZMod n × ZMod n) =>
    m.1.1 * m.2.2 - m.1.2 * m.2.1 = 1).card

/-- The number of `2 × 2` matrices over `ℤ/n` of invertible determinant. -/
def glCount (n : ℕ) [NeZero n] : ℕ :=
  (Finset.univ.filter fun m : (ZMod n × ZMod n) × (ZMod n × ZMod n) =>
    ∃ u : ZMod n, (m.1.1 * m.2.2 - m.1.2 * m.2.1) * u = 1).card

/-- **Pages 272 and 273** (the table): `[SL(2, ℤ/n)] = 6, 24, 48, 120`,
`[GL(2, ℤ/n)] = 6, 48, 96, 480`, `[M*] = 3, 8, 12, 24` for `n = 2, 3, 4, 5`, so `[S_M] = 3, 4,
6, 12` for `n ≥ 3` (and `3` for `n = 2`, where `−1 = 1`). With `n = 6, 7`, `[M*] = 24, 48`: the
`12` and `24` vertices of the table of pages 24 to 26 (`N'/n`). -/
@[montpellier "79, 24–26, 272–273"]
theorem page272_counts :
    slCount 2 = 6 ∧ slCount 3 = 24 ∧ slCount 4 = 48 ∧ slCount 5 = 120 ∧
      glCount 2 = 6 ∧ glCount 3 = 48 ∧ glCount 4 = 96 ∧ glCount 5 = 480 ∧
      mStarCount 2 = 3 ∧ mStarCount 3 = 8 ∧ mStarCount 4 = 12 ∧ mStarCount 5 = 24 ∧
      mStarCount 6 = 24 ∧ mStarCount 7 = 48 := by
  decide +kernel

end Grothendieck.Folder79Matrices
