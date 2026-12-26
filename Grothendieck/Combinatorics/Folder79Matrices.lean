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
* `page24_card_SL_prime_pow`, `page24_card_SL_mul`, `page24_card_SL` (pp. 24–25, (54)–(55)):
  `card SL(2, ℤ/p^ν) = p(p − 1)(p + 1)p^{3(ν−1)}`, multiplicative in `n` (Chinese remainders), so
  `card SL(2, ℤ/n) = ∏ p(p − 1)(p + 1)p^{3(ν_p−1)}`; `page24_card_SL_primeFactors`: the same
  as `n³∏(1 − 1/p²)`; `page24_card_SL_six_seven`: `N = 144, 336` for `n = 6, 7`.
* `page27_relations`, `page27_orders` (pp. 27, 36): the matrices `λ₀, λ₁, λ_∞`, `r₀, r₁, r_∞` of
  the « formulaire » satisfy the relations of the cartographic groups, `λ_∞λ₁λ₀ = 1` in
  `SL(2, ℤ)` itself, and `λ_∞³ = λ₁² = −1`; `page33_flags`: the flag automorphisms of
  pp. 32–34 are `r₀, −r₁, −r_∞`, of determinant `−1`, with products `λ₀, −λ₁, −λ_∞`, and
  `(−λ_∞)³ = 1` (the choice (88)).
* `page36_presentation`, `pslEquiv` (pp. 27, 36): `SL(2, ℤ)' ≃ {λ̇₁, λ̇_∞ ∣ λ̇₁² = λ̇_∞³ = 1}`,
  i.e. `PSL(2, ℤ) ≃ ℤ/2 * ℤ/3`, by ping-pong on the upper half-plane.
* `page36_presentation_GL`, `pglEquiv` (pp. 27, 36): `GL(2, ℤ)' ≃ 𝔊_{3,∞} =
  {ṙ₀, ṙ₁, ṙ_∞ ∣ ṙᵢ² = (ṙ₀ṙ_∞)² = (ṙ₁ṙ₀)³ = 1}`, deduced from the oriented case.
* `page24_card_SL'`, `page24_card_mStar`, `page24_card_mStar_div` (p. 24, (55 b), (57)), for
  every `n`: `N' = N/2` (`n ≥ 3`) and `card M* = N/n`.
* `page39_center_four` (p. 39): over `ℤ/4`, `(1 2; 2 −1)` is central in `GL(2, ℤ/4)` modulo `±1`.
* `page46_fails` (p. 46): « l'unique orbite de cardinal `φ(n)/2` » is not unique for `n = 10`.
* `page66_int`, `page66_zmod5` (pp. 66–67): three vectors pairwise in basis satisfy
  `z = ±x ± y` over `ℤ` (the page says the relation fails « même sur `ℤ` »), not over `ℤ/5`.
* `page74_char_two` (p. 74, (15)): when `2 = 0` the triangles of the graph of a type are faces.
* `page80_semilocal_fails` (pp. 80–81): « p. ex. `Λ` ½ local » fails for `𝔽₂ × 𝔽₂`.
* `page83_additive_fails`, `page83_semilinear` (pp. 82–83): an additive automorphism of `M`
  need not respect the bases (over `𝔽₂ × 𝔽₂`); a semi-linear one does.
* `commutantEquiv`, `page92_relation`, `page92_commutant_iso` (p. 92, (48)): for a homogeneous
  space `X = G/H`, the commutant of `G` in `𝔖_X` is `≃ N_G(H)/H`, by `u(x) = g · x`.
* `page93_conj`, `page93_normaliser` (p. 93): `int(g)` of a unipotent matrix, and its
  normaliser in `SL(2, R)` is the triangular group, over any commutative ring.
* `page109_square` (p. 109): `diag(λ, λ⁻¹)` acts on the unipotent group by `λ²`.
* `page113_torus` (pp. 113–114): the triangulated torus `{3,6}_(3,0)` on `(ℤ/3)²`, every edge
  in two faces, has a triangle in its graph that is no face; it answers « J'ignore s'il
  existe … » for orientable surfaces.
* `page142_fails`, `page142_right` (p. 142): the orders `φ(n)/2` of `Z'_n`; for every `n`,
  `totient_le_two_iff`, `page141_nontrivial` (p. 141: `Z'_n ≠ 1` iff `n ∉ {1, 2, 3, 4, 6}`) and
  `totient_eq_two_iff` (pp. 16–17, 38: one type iff `n ∈ {3, 4, 6}`).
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
@[montpellier "79, 83"]
theorem page83_semilinear (φ : R ≃+* R) (A : Matrix (Fin 2) (Fin 2) R) (x y : Fin 2 → R) :
    wedge (A *ᵥ (φ ∘ x)) (A *ᵥ (φ ∘ y)) = A.det * φ (wedge x y) := by
  simp only [wedge, mulVec, dotProduct, Fin.sum_univ_two, det_fin_two, Function.comp_apply,
    map_sub, map_mul]
  ring

/-! ### The commutant of a homogeneous space (page 92, (48)) -/

section Homogeneous

open MulAction

variable (G X : Type*) [Group G] [MulAction G X]

/-- The commutant `Z` of `G` in the group `𝔖_X` of permutations of `X`. -/
abbrev commutantPerm : Subgroup (Equiv.Perm X) :=
  Subgroup.centralizer (Set.range (MulAction.toPermHom G X))

variable {G X}

variable (G) in
/-- The normaliser `N_G(H)` of the stabiliser `H` of a point `x`. -/
abbrev normStab (x : X) : Subgroup G := Subgroup.normalizer (stabilizer G x : Set G)

theorem mem_commutantPerm {u : Equiv.Perm X} :
    u ∈ commutantPerm G X ↔ ∀ (k : G) y, u (k • y) = k • u y := by
  rw [Subgroup.mem_centralizer_iff]
  constructor
  · intro h k y
    exact (congrArg (· y) (h _ ⟨k, rfl⟩)).symm
  · rintro h _ ⟨k, rfl⟩
    ext y
    exact (h k y).symm

variable [IsPretransitive G X] (x : X)

variable (G) in
/-- A chosen `h ∈ G` with `h • x = y`. -/
noncomputable def homPick (y : X) : G := Classical.choose (exists_smul_eq G x y)

theorem homPick_smul (y : X) : homPick G x y • x = y :=
  Classical.choose_spec (exists_smul_eq G x y)

/-- For `g ∈ N_G(H)`, `h • g • x` depends only on `h • x`. -/
theorem homPick_conj {g : G} (hg : g ∈ normStab G x) {h : G} {y : X} (hh : h • x = y) :
    homPick G x y • g • x = h • g • x := by
  have h1 : (homPick G x y)⁻¹ * h ∈ stabilizer G x := by
    rw [mem_stabilizer_iff, mul_smul, hh, inv_smul_eq_iff, homPick_smul]
  have h2 := (Subgroup.mem_normalizer_iff''.1 hg _).1 h1
  rw [mem_stabilizer_iff, mul_smul, mul_smul, mul_smul, inv_smul_eq_iff, inv_smul_eq_iff] at h2
  exact h2.symm

/-- The permutation `u_g : h • x ↦ h • g • x` of `X`, for `g ∈ N_G(H)`. -/
noncomputable def normPerm (g : normStab G x) : Equiv.Perm X where
  toFun y := homPick G x y • (g : G) • x
  invFun y := homPick G x y • ((g⁻¹ : normStab G x) : G) • x
  left_inv y := by
    simp only
    rw [homPick_conj x g⁻¹.property (h := homPick G x y * g) (mul_smul _ _ _), mul_smul,
      Subgroup.coe_inv, smul_inv_smul, homPick_smul]
  right_inv y := by
    simp only
    rw [homPick_conj x g.property (h := homPick G x y * (g⁻¹ : normStab G x)) (mul_smul _ _ _),
      mul_smul, Subgroup.coe_inv, inv_smul_smul, homPick_smul]

theorem normPerm_apply (g : normStab G x) {h : G} {y : X} (hh : h • x = y) :
    normPerm x g y = h • (g : G) • x :=
  homPick_conj x g.property hh

theorem normPerm_mem (g : normStab G x) : normPerm x g ∈ commutantPerm G X :=
  mem_commutantPerm.2 fun k y => by
    rw [normPerm_apply x g (h := k * homPick G x y) (by rw [mul_smul, homPick_smul]),
      mul_smul, ← normPerm_apply x g (homPick_smul x y)]

variable (G) in
/-- `g ↦ u_g`, a homomorphism from `N_G(H)` to the opposite of the commutant. -/
noncomputable def normHom : normStab G x →* (commutantPerm G X)ᵐᵒᵖ :=
  MonoidHom.mk' (fun g => MulOpposite.op ⟨normPerm x g, normPerm_mem x g⟩) fun g g' => by
    rw [← MulOpposite.op_mul, MulOpposite.op_inj]
    ext y
    change normPerm x (g * g') y = normPerm x g' (normPerm x g y)
    have h' : (homPick G x y * g) • x = normPerm x g y := by
      rw [normPerm_apply x g (homPick_smul x y), mul_smul]
    rw [normPerm_apply x g' h', normPerm_apply x (g * g') (homPick_smul x y),
      Subgroup.coe_mul, mul_smul, mul_smul]

theorem normHom_surjective : Function.Surjective (normHom G x) := by
  intro u
  obtain ⟨g, hg⟩ := exists_smul_eq G x (u.unop.val x)
  have hu := mem_commutantPerm.1 u.unop.property
  have hN : g ∈ normStab G x := by
    rw [Subgroup.mem_normalizer_iff'']
    intro h
    rw [mem_stabilizer_iff, mem_stabilizer_iff, mul_smul, mul_smul, inv_smul_eq_iff, hg, ← hu,
      (u.unop.val.injective).eq_iff]
  refine ⟨⟨g, hN⟩, MulOpposite.unop_injective (Subtype.ext (Equiv.ext fun y => ?_))⟩
  change normPerm x ⟨g, hN⟩ y = u.unop.val y
  rw [normPerm_apply x _ (homPick_smul x y), hg, ← hu, homPick_smul]

theorem normHom_ker : (normHom G x).ker = (stabilizer G x).subgroupOf (normStab G x) := by
  ext g
  rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, mem_stabilizer_iff]
  constructor
  · intro h
    have := congrArg (fun v : (commutantPerm G X)ᵐᵒᵖ => v.unop.val x) h
    change normPerm x g x = x at this
    rwa [normPerm_apply x g (one_smul G x), one_smul] at this
  · intro h
    refine MulOpposite.unop_injective (Subtype.ext (Equiv.ext fun y => ?_))
    change normPerm x g y = y
    rw [normPerm_apply x g (homPick_smul x y), h, homPick_smul]

variable (G) in
/-- **Page 92, (48).** For `X` homogeneous under `G` and `H` the stabiliser of `x`, the relation
`u(x) = g · x` identifies `N_G(H)/H` with the commutant `Z` of `G` in `𝔖_X`. It reverses
products (`u u'` corresponds to `g' g`), so it is an isomorphism onto the opposite group. -/
@[montpellier "79, 92"]
noncomputable def commutantEquiv :
    normStab G x ⧸ (stabilizer G x).subgroupOf (normStab G x) ≃* (commutantPerm G X)ᵐᵒᵖ :=
  (QuotientGroup.quotientMulEquivOfEq (normHom_ker (G := G) x)).symm.trans
    (QuotientGroup.quotientKerEquivOfSurjective _ (normHom_surjective (G := G) x))

/-- **Page 92, (48).** The class of `g ∈ N_G(H)` goes to the `u ∈ Z` with `u(x) = g · x`. -/
@[montpellier "79, 92"]
theorem page92_relation (g : normStab G x) :
    ((commutantEquiv G x (QuotientGroup.mk g)).unop : Equiv.Perm X) x = (g : G) • x := by
  change normPerm x g x = _
  rw [normPerm_apply x g (one_smul G x), one_smul]

variable (G) in
/-- **Page 92.** « le commutant dans `𝔖_S` de `G` est isomorphe à `N_G(H)/H` ». -/
@[montpellier "79, 92"]
theorem page92_commutant_iso : Nonempty (commutantPerm G X ≃*
    normStab G x ⧸ (stabilizer G x).subgroupOf (normStab G x)) :=
  ⟨((commutantEquiv G x).trans (MulEquiv.inv' _).symm).symm⟩

end Homogeneous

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

/-! ### The order of `SL(2, ℤ/n)` (pages 24 and 25) -/

section Count

open Finset

/-- Fibres of a surjective additive map: `#{g | P (f g)} · |H| = #{h | P h} · |G|`. -/
theorem card_filter_comp_surj {G H : Type*} [AddGroup G] [AddGroup H] [Fintype G] [Fintype H]
    (f : G →+ H) (hf : Function.Surjective f) (P : H → Prop)
    [DecidablePred P] : #{g | P (f g)} * Fintype.card H = #{h | P h} * Fintype.card G := by
  classical
  have hfib (h : H) : #{g | f g = h} = #{g | f g = 0} :=
    AddMonoidHom.card_fiber_eq_of_mem_range f (hf h) (hf 0)
  have h1 : #{g | P (f g)} = #{h | P h} * #{g | f g = 0} := by
    rw [card_eq_sum_card_fiberwise (f := f) (t := ({h | P h} : Finset H))
      (fun g hg => by simpa using hg), ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun h hh => ?_
    rw [← hfib h, filter_filter]
    congr 1
    ext g
    simp only [mem_filter, mem_univ, true_and] at hh ⊢
    exact ⟨fun h' => h'.2, fun h' => ⟨h' ▸ hh, h'⟩⟩
  have h2 : Fintype.card G = Fintype.card H * #{g | f g = 0} := by
    rw [← card_univ, card_eq_sum_card_fiberwise (f := f) (t := univ) (fun _ _ => mem_univ _),
      ← card_univ (α := H), ← smul_eq_mul, ← sum_const]
    exact sum_congr rfl fun h _ => hfib h
  rw [h1, h2]
  ring

/-- The units of a finite monoid, counted as the elements that are units. -/
theorem natCard_units_eq_card_isUnit {M : Type*} [Monoid M] [Fintype M]
    [DecidablePred (IsUnit : M → Prop)] : Nat.card Mˣ = #{x : M | IsUnit x} := by
  rw [Nat.card_congr (Submonoid.unitsTypeEquivIsUnitSubmonoid.toEquiv.trans
    (Equiv.subtypeEquivRight fun x => IsUnit.mem_submonoid_iff x)), Nat.card_eq_fintype_card,
    Fintype.card_subtype]

/-- `|GL(2, ℤ/p^{m+1})| = p^{4m} (p² − 1)(p² − p)`: a matrix is invertible iff its reduction
modulo `p` is, and the reduction is onto with kernel of order `p^{4m}`. -/
theorem card_GL_zmod_prime_pow (p m : ℕ) [hp : Fact p.Prime] :
    Nat.card (GL (Fin 2) (ZMod (p ^ (m + 1)))) = p ^ (4 * m) * ((p ^ 2 - 1) * (p ^ 2 - p)) := by
  set red : ZMod (p ^ (m + 1)) →+* ZMod p := ZMod.castHom (dvd_pow_self p m.succ_ne_zero) _
  have : IsLocalHom red := ZMod.isLocalHom_castHom_pow m.succ_ne_zero
  have hunit (A : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (m + 1)))) :
      IsUnit A ↔ IsUnit (red.mapMatrix A) := by
    rw [isUnit_iff_isUnit_det, isUnit_iff_isUnit_det, ← RingHom.map_det, isUnit_map_iff]
  have hsurj : Function.Surjective (red.mapMatrix : Matrix (Fin 2) (Fin 2) _ →+* _) := by
    intro B
    have hr := ZMod.castHom_surjective (dvd_pow_self p m.succ_ne_zero)
    exact ⟨Matrix.of fun i j => Function.surjInv hr (B i j), by
      ext i j; exact Function.surjInv_eq hr (B i j)⟩
  have key := card_filter_comp_surj
    (red.mapMatrix : Matrix (Fin 2) (Fin 2) _ →+* _).toAddMonoidHom hsurj IsUnit
  have hGLp := Matrix.card_GL_field (𝔽 := ZMod p) 2
  rw [natCard_units_eq_card_isUnit] at hGLp
  rw [natCard_units_eq_card_isUnit]
  have hc (q : ℕ) [NeZero q] : Fintype.card (Matrix (Fin 2) (Fin 2) (ZMod q)) = q ^ 4 := by
    rw [← Nat.card_eq_fintype_card, card_matrix]
    simp
  simp only [RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass, ← hunit, hc] at key
  rw [hGLp, Fin.prod_univ_two] at key
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, ZMod.card] at key
  have hp0 : 0 < p ^ 4 := by have := hp.out.pos; positivity
  apply Nat.eq_of_mul_eq_mul_right hp0
  rw [key]
  ring

/-- **Page 24, (54).** The order of `SL(2, ℤ/p^ν)`, `ν ≥ 1`, is `p(p − 1)(p + 1) p^{3(ν−1)}`
(« d'ordre »; for `ν = 1` this is `Matrix.card_SL_field`). -/
@[montpellier "79, 24"]
theorem page24_card_SL_prime_pow (p : ℕ) [hp : Fact p.Prime] {ν : ℕ} (hν : ν ≠ 0) :
    Nat.card (SpecialLinearGroup (Fin 2) (ZMod (p ^ ν))) =
      p * (p - 1) * (p + 1) * p ^ (3 * (ν - 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hν
  have h := card_SL_mul_card_units (n := Fin 2) (R := ZMod (p ^ (m + 1)))
  rw [card_GL_zmod_prime_pow, Nat.card_eq_fintype_card (α := (ZMod _)ˣ),
    ZMod.card_units_eq_totient, Nat.totient_prime_pow_succ hp.out] at h
  have hp1 : 1 ≤ p := hp.out.one_lt.le
  have hpos : 0 < p ^ m * (p - 1) := by
    have := Nat.sub_pos_of_lt hp.out.one_lt
    have := hp.out.pos
    positivity
  apply Nat.eq_of_mul_eq_mul_right hpos
  rw [Nat.succ_eq_add_one, h, Nat.add_sub_cancel]
  zify [hp1, Nat.one_le_pow 2 p hp.out.pos, Nat.pow_le_pow_left hp1 2,
    show p ≤ p ^ 2 from Nat.le_self_pow two_ne_zero p]
  ring

/-- `M₂(R × S) ≃ M₂(R) × M₂(S)`. -/
noncomputable def matrixProdEquiv (R S : Type*) [CommRing R] [CommRing S] :
    Matrix (Fin 2) (Fin 2) (R × S) ≃+* Matrix (Fin 2) (Fin 2) R × Matrix (Fin 2) (Fin 2) S :=
  RingEquiv.ofBijective ((RingHom.fst R S).mapMatrix.prod (RingHom.snd R S).mapMatrix)
    ⟨fun A B h => by
      ext i j
      · exact congrFun (congrFun (congrArg Prod.fst h) i) j
      · exact congrFun (congrFun (congrArg Prod.snd h) i) j,
     fun AB => ⟨Matrix.of fun i j => (AB.1 i j, AB.2 i j), rfl⟩⟩

/-- **Page 24, (54), Chinese remainders.** For `m, n` coprime,
`|SL(2, ℤ/mn)| = |SL(2, ℤ/m)| · |SL(2, ℤ/n)|`. -/
@[montpellier "79, 24"]
theorem page24_card_SL_mul {m n : ℕ} [NeZero m] [NeZero n] (h : m.Coprime n) :
    Nat.card (SpecialLinearGroup (Fin 2) (ZMod (m * n))) =
      Nat.card (SpecialLinearGroup (Fin 2) (ZMod m)) *
        Nat.card (SpecialLinearGroup (Fin 2) (ZMod n)) := by
  have e : GL (Fin 2) (ZMod (m * n)) ≃ GL (Fin 2) (ZMod m) × GL (Fin 2) (ZMod n) :=
    ((Units.mapEquiv ((ZMod.chineseRemainder h).mapMatrix.trans
      (matrixProdEquiv _ _)).toMulEquiv).trans MulEquiv.prodUnits).toEquiv
  have hGL := Nat.card_congr e
  rw [Nat.card_prod, ← card_SL_mul_card_units, ← card_SL_mul_card_units,
    ← card_SL_mul_card_units] at hGL
  simp only [Nat.card_eq_fintype_card (α := (ZMod _)ˣ), ZMod.card_units_eq_totient,
    Nat.totient_mul h] at hGL
  have hpos : 0 < m.totient * n.totient := by
    have := NeZero.pos m
    have := NeZero.pos n
    positivity
  apply Nat.eq_of_mul_eq_mul_right hpos
  rw [hGL]
  ring

/-- **Page 24, (55 a).** For `n = ∏ p^{ν_p} ≠ 0`,
`card SL(2, ℤ/n) = ∏ p(p − 1)(p + 1) p^{3(ν_p − 1)} = N`. -/
@[montpellier "79, 24"]
theorem page24_card_SL {n : ℕ} (hn : n ≠ 0) :
    Nat.card (SpecialLinearGroup (Fin 2) (ZMod n)) =
      n.factorization.prod fun p ν => p * (p - 1) * (p + 1) * p ^ (3 * (ν - 1)) := by
  have h1 : Nat.card (SpecialLinearGroup (Fin 2) (ZMod 1)) = 1 :=
    Nat.card_eq_one_iff_unique.2 ⟨⟨fun a b => by ext i j; exact Subsingleton.elim _ _⟩, ⟨1⟩⟩
  rw [Nat.multiplicative_factorization (fun k => Nat.card (SpecialLinearGroup (Fin 2) (ZMod k)))
    ?_ h1 hn]
  · refine Finsupp.prod_congr fun p hp => ?_
    have : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors (Nat.support_factorization n ▸ hp)⟩
    exact page24_card_SL_prime_pow p (Finsupp.mem_support_iff.1 hp)
  · intro x y hxy
    rcases Nat.eq_zero_or_pos x with rfl | hx
    · obtain rfl := (Nat.coprime_zero_left _).1 hxy
      simp only [mul_one, h1]
    rcases Nat.eq_zero_or_pos y with rfl | hy
    · obtain rfl := (Nat.coprime_zero_right _).1 hxy
      simp only [h1, one_mul]
    have : NeZero x := ⟨hx.ne'⟩
    have : NeZero y := ⟨hy.ne'⟩
    exact page24_card_SL_mul hxy

/-- **Page 24, (55 a), as `N = n³ ∏ (1 − 1/p²)`**, cleared of denominators. -/
@[montpellier "79, 24"]
theorem page24_card_SL_primeFactors {n : ℕ} (hn : n ≠ 0) :
    Nat.card (SpecialLinearGroup (Fin 2) (ZMod n)) * ∏ p ∈ n.primeFactors, p ^ 2 =
      n ^ 3 * ∏ p ∈ n.primeFactors, (p ^ 2 - 1) := by
  conv_rhs => enter [1, 1]; rw [← Nat.prod_factorization_pow_eq_self hn]
  rw [page24_card_SL hn, Finsupp.prod, Finsupp.prod, Nat.support_factorization,
    ← Finset.prod_pow, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  have h1 : 1 ≤ n.factorization p :=
    Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 (Nat.support_factorization n ▸ hp))
  have hp1 : 1 ≤ p := (Nat.prime_of_mem_primeFactors hp).one_lt.le
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h1
  rw [hk, Nat.add_sub_cancel_left]
  zify [hp1, Nat.one_le_pow 2 p (by omega)]
  ring

/-- **Pages 24 to 26.** `N = card SL(2, ℤ/6) = 144` and `card SL(2, ℤ/7) = 336`: the table
of pages 24 to 26 (`N'/n = 12, 24` vertices, `page272_counts`). -/
@[montpellier "79, 24–26"]
theorem page24_card_SL_six_seven :
    Nat.card (SpecialLinearGroup (Fin 2) (ZMod 6)) = 144 ∧
      Nat.card (SpecialLinearGroup (Fin 2) (ZMod 7)) = 336 := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have h2 : Nat.card (SpecialLinearGroup (Fin 2) (ZMod 2)) = 6 :=
    page24_card_SL_prime_pow (ν := 1) 2 one_ne_zero
  have h3 : Nat.card (SpecialLinearGroup (Fin 2) (ZMod 3)) = 24 :=
    page24_card_SL_prime_pow (ν := 1) 3 one_ne_zero
  refine ⟨?_, page24_card_SL_prime_pow (ν := 1) 7 one_ne_zero⟩
  rw [show 6 = 2 * 3 from rfl, page24_card_SL_mul (by norm_num), h2, h3]

end Count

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

/-! ### The presentation of `SL(2, ℤ)' = PSL(2, ℤ)` (page 36) -/

section Presentation

open UpperHalfPlane
open scoped MatrixGroups

/-- `λ₁` as an element of `SL(2, ℤ)`. -/
def lam1SL : SL(2, ℤ) := ⟨!![0, 1; -1, 0], by decide⟩

/-- `λ_∞` as an element of `SL(2, ℤ)`. -/
def lamInfSL : SL(2, ℤ) := ⟨!![1, -1; 1, 0], by decide⟩

/-- `λ_∞² = (0 −1; 1 −1)` in `SL(2, ℤ)`. -/
def lamInf2SL : SL(2, ℤ) := ⟨!![0, -1; 1, -1], by decide⟩

theorem coe_lam1SL : (lam1SL : Matrix (Fin 2) (Fin 2) ℤ) = lam1 := rfl

theorem coe_lamInfSL : (lamInfSL : Matrix (Fin 2) (Fin 2) ℤ) = lamInf := rfl

theorem lam1SL_sq : lam1SL ^ 2 = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem lamInfSL_cube : lamInfSL ^ 3 = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem lamInfSL_sq : lamInfSL ^ 2 = lamInf2SL := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- The class of `g` in `SL(2, ℤ)' = SL(2, ℤ)/±1`. -/
abbrev pslClass (g : SL(2, ℤ)) : PSL(2, ℤ) := QuotientGroup.mk g

theorem pslClass_neg_one : pslClass (-1) = 1 :=
  (QuotientGroup.eq_one_iff _).2 <| Subgroup.mem_center_iff.2 fun g => by
    rw [mul_neg_one, neg_one_mul]

theorem pslClass_lam1_sq : pslClass lam1SL ^ 2 = 1 := by
  rw [← QuotientGroup.mk_pow, lam1SL_sq]
  exact pslClass_neg_one

theorem pslClass_lamInf_cube : pslClass lamInfSL ^ 3 = 1 := by
  rw [← QuotientGroup.mk_pow, lamInfSL_cube]
  exact pslClass_neg_one

/-- The centre `±1` of `SL(2, ℤ)` acts trivially on the upper half-plane. -/
theorem center_smul_upper {A : SL(2, ℤ)} (hA : A ∈ Subgroup.center SL(2, ℤ)) (z : ℍ) :
    A • z = z := by
  obtain ⟨r, hr, hA'⟩ := Matrix.SpecialLinearGroup.mem_center_iff.1 hA
  rw [Fintype.card_fin, sq] at hr
  rcases mul_self_eq_one_iff.1 hr with rfl | rfl
  · have : A = 1 := Subtype.ext (hA'.symm.trans (map_one _))
    rw [this, one_smul]
  · have : A = -1 := Subtype.ext (hA'.symm.trans (by rw [map_neg, map_one]; rfl))
    rw [this, ModularGroup.SL_neg_smul, one_smul]

/-- The action of `PSL(2, ℤ)` on `ℍ`, as permutations. -/
noncomputable def pslPerm : PSL(2, ℤ) →* Equiv.Perm ℍ :=
  QuotientGroup.lift _ (MulAction.toPermHom SL(2, ℤ) ℍ) fun _ hA =>
    Equiv.ext fun z => center_smul_upper hA z

/-- `PSL(2, ℤ)` acting on the upper half-plane `ℍ` by Möbius transformations. -/
noncomputable abbrev pslAction : MulAction PSL(2, ℤ) ℍ := MulAction.compHom ℍ pslPerm

/-- `k ↦ g ^ k`, an additive map `ℤ → G` killing `n` when `g ^ n = 1`. -/
def zmodAux {G : Type*} [Group G] (n : ℕ) (g : G) (h : g ^ n = 1) :
    {f : ℤ →+ Additive G // f n = 0} :=
  ⟨zmultiplesHom (Additive G) (Additive.ofMul g), by
    rw [zmultiplesHom_apply, natCast_zsmul, ← ofMul_pow, h, ofMul_one]⟩

/-- The homomorphism `ℤ/n → G` sending `1` to `g`, when `g ^ n = 1`. -/
def zmodHom {G : Type*} [Group G] (n : ℕ) (g : G) (h : g ^ n = 1) :
    Multiplicative (ZMod n) →* G :=
  AddMonoidHom.toMultiplicativeLeft (ZMod.lift n (zmodAux n g h))

theorem zmodHom_ofAdd {G : Type*} [Group G] (n : ℕ) [NeZero n] (g : G) (h : g ^ n = 1)
    (a : ZMod n) : zmodHom n g h (Multiplicative.ofAdd a) = g ^ a.val := by
  have := ZMod.lift_coe n (zmodAux n g h) (a.val : ℤ)
  rw [Int.cast_natCast, ZMod.natCast_zmod_val] at this
  change Additive.toMul (ZMod.lift n (zmodAux n g h) a) = g ^ a.val
  rw [this]
  change Additive.toMul ((a.val : ℤ) • Additive.ofMul g) = g ^ a.val
  rw [natCast_zsmul, ← ofMul_pow]
  rfl

theorem lam1_smul (z : ℍ) : ((lam1SL • z : ℍ) : ℂ) = (-(z : ℂ))⁻¹ := by
  rw [coe_specialLinearGroup_apply]
  simp only [algebraMap_int_eq, lam1SL, Int.reduceNeg, Fin.isValue, of_apply, cons_val',
    cons_val_zero, cons_val_fin_one, eq_intCast, Int.cast_zero, Complex.ofReal_zero, zero_mul,
    cons_val_one, Int.cast_one, Complex.ofReal_one, zero_add, Int.cast_neg, Complex.ofReal_neg,
    neg_mul, one_mul, add_zero, one_div, inv_neg]

theorem lamInf_smul (z : ℍ) : ((lamInfSL • z : ℍ) : ℂ) = 1 - (z : ℂ)⁻¹ := by
  rw [coe_specialLinearGroup_apply]
  have hz : (z : ℂ) ≠ 0 := z.ne_zero
  simp only [algebraMap_int_eq, lamInfSL, Int.reduceNeg, Fin.isValue, of_apply, cons_val',
    cons_val_zero, cons_val_fin_one, eq_intCast, Int.cast_one, Complex.ofReal_one, one_mul,
    cons_val_one, Int.cast_neg, Complex.ofReal_neg, Int.cast_zero, Complex.ofReal_zero, add_zero]
  field_simp
  ring

theorem lamInf_sq_smul (z : ℍ) : ((lamInfSL ^ 2 • z : ℍ) : ℂ) = (1 - (z : ℂ))⁻¹ := by
  rw [lamInfSL_sq, coe_specialLinearGroup_apply]
  simp only [algebraMap_int_eq, lamInf2SL, Int.reduceNeg, Fin.isValue, of_apply, cons_val',
    cons_val_zero, cons_val_fin_one, eq_intCast, Int.cast_zero, Complex.ofReal_zero, zero_mul,
    cons_val_one, Int.cast_neg, Int.cast_one, Complex.ofReal_neg, Complex.ofReal_one, zero_add,
    one_mul]
  rw [show (1 - (z : ℂ)) = -((z : ℂ) + -1) by ring, inv_neg, div_eq_mul_inv, neg_one_mul]

theorem re_inv_neg {w : ℂ} (h : w.re < 0) : (w⁻¹).re < 0 := by
  rw [Complex.inv_re]
  exact div_neg_of_neg_of_pos h (Complex.normSq_pos.2 fun h0 => by simp [h0] at h)

theorem re_inv_pos {w : ℂ} (h : 0 < w.re) : 0 < (w⁻¹).re := by
  rw [Complex.inv_re]
  exact div_pos h (Complex.normSq_pos.2 fun h0 => by simp [h0] at h)

/-- `λ₁ : z ↦ −1/z` sends `Re z > 0` to `Re z < 0`. -/
theorem lam1_re {z : ℍ} (h : 0 < z.re) : (lam1SL • z).re < 0 := by
  change ((lam1SL • z : ℍ) : ℂ).re < 0
  rw [lam1_smul]
  exact re_inv_neg (by rw [Complex.neg_re]; exact neg_neg_of_pos h)

/-- `λ_∞ : z ↦ 1 − 1/z` sends `Re z < 0` to `Re z > 0`. -/
theorem lamInf_re {z : ℍ} (h : z.re < 0) : 0 < (lamInfSL • z).re := by
  change 0 < ((lamInfSL • z : ℍ) : ℂ).re
  rw [lamInf_smul, Complex.sub_re, Complex.one_re]
  have := re_inv_neg (w := (z : ℂ)) h
  linarith

/-- `λ_∞² : z ↦ 1/(1 − z)` sends `Re z < 0` to `Re z > 0`. -/
theorem lamInf_sq_re {z : ℍ} (h : z.re < 0) : 0 < (lamInfSL ^ 2 • z).re := by
  change 0 < ((lamInfSL ^ 2 • z : ℍ) : ℂ).re
  rw [lamInf_sq_smul]
  refine re_inv_pos ?_
  rw [Complex.sub_re, Complex.one_re]
  change 0 < 1 - z.re
  linarith

/-- The free factors: `ℤ/2` (`i = 0`, generated by `λ̇₁`) and `ℤ/3` (`i = 1`, by `λ̇_∞`). -/
abbrev CartFactor (i : Fin 2) : Type := Multiplicative (ZMod (i.val + 2))

/-- `λ̇₁` and `λ̇_∞`, images of the generators of `ℤ/2` and `ℤ/3` in `SL(2, ℤ)'`. -/
def cartGen : (i : Fin 2) → CartFactor i →* PSL(2, ℤ)
  | ⟨0, _⟩ => zmodHom 2 (pslClass lam1SL) pslClass_lam1_sq
  | ⟨1, _⟩ => zmodHom 3 (pslClass lamInfSL) pslClass_lamInf_cube

theorem cartGen_zero (a : ZMod 2) :
    cartGen 0 (Multiplicative.ofAdd a) = pslClass lam1SL ^ a.val :=
  zmodHom_ofAdd 2 _ _ a

theorem cartGen_one (a : ZMod 3) :
    cartGen 1 (Multiplicative.ofAdd a) = pslClass lamInfSL ^ a.val :=
  zmodHom_ofAdd 3 _ _ a

/-- The ping-pong sets: `Re z < 0` for `ℤ/2`, `Re z > 0` for `ℤ/3`. -/
def pingPongSets : Fin 2 → Set ℍ := ![{z | z.re < 0}, {z | 0 < z.re}]

/-- No relation beyond `λ̇₁² = λ̇_∞³ = 1`: ping-pong on the upper half-plane. -/
theorem cartGen_injective : Function.Injective (Monoid.CoprodI.lift cartGen) := by
  let := pslAction
  refine Monoid.CoprodI.lift_injective_of_ping_pong cartGen (Or.inr ⟨1, ?_⟩) pingPongSets ?_ ?_ ?_
  · rw [Cardinal.mk_fintype]
    exact le_of_eq (by norm_num)
  · intro i
    fin_cases i
    · exact ⟨⟨-1 + Complex.I, by simp⟩, show (-1 + Complex.I).re < 0 by simp⟩
    · exact ⟨⟨1 + Complex.I, by simp⟩, show 0 < (1 + Complex.I).re by simp⟩
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact Set.disjoint_left.2 fun z (h0 : z.re < 0) (h1 : 0 < z.re) => lt_asymm h0 h1
    · exact Set.disjoint_left.2 fun z (h1 : 0 < z.re) (h0 : z.re < 0) => lt_asymm h0 h1
    · exact absurd rfl hij
  · intro i j hij h hh
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · obtain ⟨a, rfl⟩ : ∃ a, Multiplicative.ofAdd a = h := ⟨h.toAdd, rfl⟩
      have ha : a = 1 := by
        revert hh
        revert a
        decide
      subst ha
      rw [Set.smul_set_subset_iff]
      intro z (hz : 0 < z.re)
      change (cartGen 0 (Multiplicative.ofAdd 1) • z).re < 0
      rw [cartGen_zero, ZMod.val_one, pow_one]
      exact lam1_re hz
    · obtain ⟨a, rfl⟩ : ∃ a, Multiplicative.ofAdd a = h := ⟨h.toAdd, rfl⟩
      have ha : a = 1 ∨ a = 2 := by
        revert hh
        revert a
        decide
      rw [Set.smul_set_subset_iff]
      intro z (hz : z.re < 0)
      change 0 < (cartGen 1 (Multiplicative.ofAdd a) • z).re
      rcases ha with rfl | rfl
      · rw [cartGen_one, ZMod.val_one, pow_one]
        exact lamInf_re hz
      · rw [cartGen_one, show (2 : ZMod 3).val = 2 from rfl, ← QuotientGroup.mk_pow]
        exact lamInf_sq_re hz
    · exact absurd rfl hij

theorem S_eq_neg_lam1 : ModularGroup.S = -1 * lam1SL := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem T_eq_lamInf_lam1 : ModularGroup.T = lamInfSL * lam1SL := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- `λ̇₁` and `λ̇_∞` generate `SL(2, ℤ)'`, since `S = −λ₁` and `T = λ_∞λ₁` generate
`SL(2, ℤ)` (`SpecialLinearGroup.SL2Z_generators`). -/
theorem cartGen_surjective : Function.Surjective (Monoid.CoprodI.lift cartGen) := by
  have h0 : pslClass lam1SL ∈ (Monoid.CoprodI.lift cartGen).range :=
    ⟨Monoid.CoprodI.of (i := 0) (Multiplicative.ofAdd 1), by
      rw [Monoid.CoprodI.lift_of, cartGen_zero, ZMod.val_one, pow_one]⟩
  have h1 : pslClass lamInfSL ∈ (Monoid.CoprodI.lift cartGen).range :=
    ⟨Monoid.CoprodI.of (i := 1) (Multiplicative.ofAdd 1), by
      rw [Monoid.CoprodI.lift_of, cartGen_one, ZMod.val_one, pow_one]⟩
  intro y
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
  have hg : g ∈ Subgroup.closure {ModularGroup.S, ModularGroup.T} :=
    SpecialLinearGroup.SL2Z_generators ▸ Subgroup.mem_top g
  suffices pslClass g ∈ (Monoid.CoprodI.lift cartGen).range from this
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl | rfl
    · rw [S_eq_neg_lam1, pslClass, QuotientGroup.mk_mul, ← pslClass, pslClass_neg_one, one_mul]
      exact h0
    · rw [T_eq_lamInf_lam1, pslClass, QuotientGroup.mk_mul]
      exact mul_mem h1 h0
  | one => exact one_mem _
  | mul x y _ _ hx hy =>
    rw [pslClass, QuotientGroup.mk_mul]
    exact mul_mem hx hy
  | inv x _ hx =>
    rw [pslClass, QuotientGroup.mk_inv]
    exact inv_mem hx

/-- **Pages 27 and 36, (67)–(69).** `φ : 𝔊°_{3,∞} → SL(2, ℤ)'`, `ρ₁ ↦ λ̇₁`, `ρ_∞ ↦ λ̇_∞`,
is an isomorphism: `SL(2, ℤ)' ≃ {λ̇₁, λ̇_∞ ∣ λ̇₁² = λ̇_∞³ = 1}`, the free product `ℤ/2 * ℤ/3`
(`ρ₀ = (ρ_∞ρ₁)⁻¹` is eliminated by `ρ_∞ρ₁ρ₀ = 1`). The page knows no « démonstration par voie
purement algébrique »; this one is the classical ping-pong on `ℍ`. -/
@[montpellier "79, 27, 36"]
theorem page36_presentation : Function.Bijective (Monoid.CoprodI.lift cartGen) :=
  ⟨cartGen_injective, cartGen_surjective⟩

/-- **Page 36.** The isomorphism `ℤ/2 * ℤ/3 ≃ SL(2, ℤ)'` of `page36_presentation`. -/
@[montpellier "79, 36"]
noncomputable def pslEquiv : Monoid.CoprodI CartFactor ≃* PSL(2, ℤ) :=
  MulEquiv.ofBijective (Monoid.CoprodI.lift cartGen) page36_presentation

end Presentation

/-! ### The presentation of `GL(2, ℤ)' = PGL(2, ℤ)` (pages 27 and 36) -/

section Extended

open UpperHalfPlane
open scoped MatrixGroups
open Matrix.ProjGenLinGroup

/-- An integral involution `A`, `A² = 1`, as an element of `GL(2, ℤ)`. -/
def involGL (A : Matrix (Fin 2) (Fin 2) ℤ) (h : A * A = 1) : GL (Fin 2) ℤ := ⟨A, A, h, h⟩

/-- `r₀` in `GL(2, ℤ)`. -/
def r0GL : GL (Fin 2) ℤ := involGL r0 page27_relations.2.2.2.2.1

/-- `r₁` in `GL(2, ℤ)`. -/
def r1GL : GL (Fin 2) ℤ := involGL r1 page27_relations.2.2.2.2.2.1

/-- `r_∞` in `GL(2, ℤ)`. -/
def rInfGL : GL (Fin 2) ℤ := involGL rInf page27_relations.2.2.2.2.2.2

/-- The generators `ṙ₀, ṙ₁, ṙ_∞` of `𝔊_{3,∞}` (indices `0, 1, 2`). -/
def flagGen : Fin 3 → GL (Fin 2) ℤ := ![r0GL, r1GL, rInfGL]

/-- The relations of `𝔊_{3,∞}` (page 27): `τ₀² = τ₁² = τ_∞² = (τ₀τ_∞)² = (τ₁τ₀)³ = 1`. -/
def cartRels : Set (FreeGroup (Fin 3)) :=
  {FreeGroup.of 0 ^ 2, FreeGroup.of 1 ^ 2, FreeGroup.of 2 ^ 2,
    (FreeGroup.of 0 * FreeGroup.of 2) ^ 2, (FreeGroup.of 1 * FreeGroup.of 0) ^ 3}

/-- The triangulated cartographic group `𝔊_{3,∞}`. -/
abbrev CartGroup : Type := PresentedGroup cartRels

/-- The centre of `GL(2, ℤ)` is `{±1}`: Mathlib's `PGL(2, ℤ)` is the page's
`GL(2, ℤ)' = GL(2, ℤ)/{±1}`. -/
theorem mem_center_GL_int {g : GL (Fin 2) ℤ} :
    g ∈ Subgroup.center (GL (Fin 2) ℤ) ↔ g = 1 ∨ g = -1 := by
  rw [GeneralLinearGroup.center_eq_range_scalar]
  constructor
  · rintro ⟨u, rfl⟩
    rcases Int.units_eq_one_or u with rfl | rfl
    · exact Or.inl (Units.ext (by ext i j; fin_cases i <;> fin_cases j <;> rfl))
    · exact Or.inr (Units.ext (by ext i j; fin_cases i <;> fin_cases j <;> rfl))
  · rintro (rfl | rfl)
    · exact ⟨1, Units.ext (by ext i j; fin_cases i <;> fin_cases j <;> rfl)⟩
    · exact ⟨-1, Units.ext (by ext i j; fin_cases i <;> fin_cases j <;> rfl)⟩

theorem pgl_neg_one : mk (-1 : GL (Fin 2) ℤ) = 1 := by
  rw [mk_eq_one, GeneralLinearGroup.center_eq_range_scalar]
  exact ⟨-1, Units.ext (by ext i j; fin_cases i <;> fin_cases j <;> rfl)⟩

theorem mk_eq_one_of_pm {g : GL (Fin 2) ℤ} (h : g = 1 ∨ g = -1) : mk g = 1 := by
  rcases h with rfl | rfl
  · exact mk_one
  · exact pgl_neg_one

theorem flagRels : ∀ r ∈ cartRels, FreeGroup.lift (fun i => mk (flagGen i)) r = 1 := by
  intro r hr
  simp only [cartRels, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl <;>
    simp only [map_pow, map_mul, FreeGroup.lift_apply_of] <;>
    simp only [← map_mul, ← map_pow] <;>
    refine mk_eq_one_of_pm ?_
  · exact Or.inl (Units.ext (by ext i j; fin_cases i <;> fin_cases j <;> rfl))
  · exact Or.inl (Units.ext (by ext i j; fin_cases i <;> fin_cases j <;> rfl))
  · exact Or.inl (Units.ext (by ext i j; fin_cases i <;> fin_cases j <;> rfl))
  · exact Or.inr (Units.ext (by ext i j; fin_cases i <;> fin_cases j <;> rfl))
  · exact Or.inr (Units.ext (by ext i j; fin_cases i <;> fin_cases j <;> rfl))

/-- `φ : 𝔊_{3,∞} → GL(2, ℤ)'`, `τᵢ ↦ ṙᵢ` (page 27, (71)–(72)). -/
def flagHom : CartGroup →* PGL(2, ℤ) := PresentedGroup.toGroup flagRels

theorem flagHom_of (i : Fin 3) : flagHom (PresentedGroup.of i) = mk (flagGen i) :=
  PresentedGroup.toGroup.of flagRels

/-- The determinant on `GL(2, ℤ)' = GL(2, ℤ)/±1`. -/
def detPGL : PGL(2, ℤ) →* ℤˣ :=
  QuotientGroup.lift _ GeneralLinearGroup.det fun g hg => by
    rw [GeneralLinearGroup.center_eq_range_scalar] at hg
    obtain ⟨u, rfl⟩ := hg
    rw [MonoidHom.mem_ker]
    rcases Int.units_eq_one_or u with rfl | rfl <;>
      exact Units.ext (by rw [GeneralLinearGroup.val_det_apply]; rfl)

theorem detPGL_mk (g : GL (Fin 2) ℤ) : detPGL (mk g) = GeneralLinearGroup.det g := rfl

theorem of_mul_self (i : Fin 3) :
    (PresentedGroup.of i : CartGroup) * PresentedGroup.of i = 1 := by
  rw [← pow_two]
  refine PresentedGroup.one_of_mem (x := FreeGroup.of i ^ 2) ?_
  fin_cases i <;> simp [cartRels]

theorem of_inv (i : Fin 3) : (PresentedGroup.of i : CartGroup)⁻¹ = PresentedGroup.of i :=
  inv_eq_of_mul_eq_one_right (of_mul_self i)

/-- `ρ₁ = τ₀τ_∞` (page 27, (70)). -/
def rho1 : CartGroup := PresentedGroup.of 0 * PresentedGroup.of 2

/-- `ρ_∞ = τ₁τ₀` (page 27, (70)). -/
def rhoInf : CartGroup := PresentedGroup.of 1 * PresentedGroup.of 0

theorem rho1_sq : rho1 ^ 2 = 1 :=
  PresentedGroup.one_of_mem (x := (FreeGroup.of 0 * FreeGroup.of 2) ^ 2) (by simp [cartRels])

theorem rhoInf_cube : rhoInf ^ 3 = 1 :=
  PresentedGroup.one_of_mem (x := (FreeGroup.of 1 * FreeGroup.of 0) ^ 3) (by simp [cartRels])

/-- `𝔊°_{3,∞} → 𝔊_{3,∞}`, `ρ₁ ↦ τ₀τ_∞`, `ρ_∞ ↦ τ₁τ₀`. -/
def rhoGen : (i : Fin 2) → CartFactor i →* CartGroup
  | ⟨0, _⟩ => zmodHom 2 rho1 rho1_sq
  | ⟨1, _⟩ => zmodHom 3 rhoInf rhoInf_cube

/-- The orientation-preserving part, the image of `𝔊°_{3,∞}`. -/
abbrev rhoHom : Monoid.CoprodI CartFactor →* CartGroup := Monoid.CoprodI.lift rhoGen

theorem flagHom_rho1 : flagHom rho1 = SpecialLinearGroup.toPGL lam1SL := by
  rw [rho1, map_mul, flagHom_of, flagHom_of, ← map_mul]
  exact congrArg mk (Units.ext (by ext i j; fin_cases i <;> fin_cases j <;> rfl))

theorem flagHom_rhoInf : flagHom rhoInf = SpecialLinearGroup.toPGL lamInfSL := by
  rw [rhoInf, map_mul, flagHom_of, flagHom_of, ← map_mul]
  exact congrArg mk (Units.ext (by ext i j; fin_cases i <;> fin_cases j <;> rfl))

/-- `φ` on `𝔊°_{3,∞}` is `page36_presentation` followed by `SL(2, ℤ)' ⊂ GL(2, ℤ)'`. -/
theorem flagHom_rhoHom (q : Monoid.CoprodI CartFactor) :
    flagHom (rhoHom q) =
      ProjectiveSpecialLinearGroup.toPGL (Monoid.CoprodI.lift cartGen q) := by
  induction q using Monoid.CoprodI.induction_on with
  | one => simp only [map_one]
  | mul x y hx hy => rw [map_mul, map_mul, hx, hy, map_mul, map_mul]
  | of i m =>
    obtain ⟨a, rfl⟩ : ∃ a, Multiplicative.ofAdd a = m := ⟨m.toAdd, rfl⟩
    rw [Monoid.CoprodI.lift_of, Monoid.CoprodI.lift_of]
    fin_cases i
    · change flagHom (zmodHom 2 rho1 rho1_sq (Multiplicative.ofAdd a)) =
        ProjectiveSpecialLinearGroup.toPGL (cartGen 0 (Multiplicative.ofAdd a))
      rw [zmodHom_ofAdd, cartGen_zero, map_pow, map_pow, flagHom_rho1]
      rfl
    · change flagHom (zmodHom 3 rhoInf rhoInf_cube (Multiplicative.ofAdd a)) =
        ProjectiveSpecialLinearGroup.toPGL (cartGen 1 (Multiplicative.ofAdd a))
      rw [zmodHom_ofAdd, cartGen_one, map_pow, map_pow, flagHom_rhoInf]
      rfl

theorem detPGL_toPGL (g : SL(2, ℤ)) : detPGL (SpecialLinearGroup.toPGL g) = 1 :=
  SpecialLinearGroup.coeToGL_det g

theorem detPGL_flagHom_rhoHom (q : Monoid.CoprodI CartFactor) :
    detPGL (flagHom (rhoHom q)) = 1 := by
  rw [flagHom_rhoHom]
  obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (Monoid.CoprodI.lift cartGen q)
  rw [← hg]
  exact detPGL_toPGL g

theorem of_mul_of_two_mem (i : Fin 3) :
    PresentedGroup.of i * PresentedGroup.of 2 ∈ rhoHom.range := by
  fin_cases i
  · exact ⟨Monoid.CoprodI.of (i := 0) (Multiplicative.ofAdd 1), by
      rw [Monoid.CoprodI.lift_of]
      exact (zmodHom_ofAdd 2 rho1 rho1_sq 1).trans (pow_one _)⟩
  · have h1 : rhoInf * rho1 ∈ rhoHom.range := mul_mem
      ⟨Monoid.CoprodI.of (i := 1) (Multiplicative.ofAdd 1), by
        rw [Monoid.CoprodI.lift_of]
        exact (zmodHom_ofAdd 3 rhoInf rhoInf_cube 1).trans (pow_one _)⟩
      ⟨Monoid.CoprodI.of (i := 0) (Multiplicative.ofAdd 1), by
        rw [Monoid.CoprodI.lift_of]
        exact (zmodHom_ofAdd 2 rho1 rho1_sq 1).trans (pow_one _)⟩
    rwa [rhoInf, rho1, mul_assoc, ← mul_assoc (PresentedGroup.of 0), of_mul_self, one_mul] at h1
  · exact (of_mul_self 2).symm ▸ one_mem _

/-- Every element of `𝔊_{3,∞}` is `ρ` or `ρτ_∞` with `ρ` in the image of `𝔊°_{3,∞}`. -/
theorem mem_or_mul_mem (p : CartGroup) :
    p ∈ rhoHom.range ∨ p * PresentedGroup.of 2 ∈ rhoHom.range := by
  have hp : p ∈ Subgroup.closure (Set.range PresentedGroup.of) := by
    rw [PresentedGroup.closure_range_of]
    exact Subgroup.mem_top p
  have step (x : CartGroup) (i : Fin 3)
      (hx : x ∈ rhoHom.range ∨ x * PresentedGroup.of 2 ∈ rhoHom.range) :
      x * PresentedGroup.of i ∈ rhoHom.range ∨
        x * PresentedGroup.of i * PresentedGroup.of 2 ∈ rhoHom.range := by
    rcases hx with hx | hx
    · exact Or.inr (by rw [mul_assoc]; exact mul_mem hx (of_mul_of_two_mem i))
    · refine Or.inl ?_
      have h := mul_mem hx (inv_mem (of_mul_of_two_mem i))
      rwa [_root_.mul_inv_rev, of_inv, of_inv, mul_assoc, ← mul_assoc (PresentedGroup.of 2),
        of_mul_self, one_mul] at h
  induction hp using Subgroup.closure_induction_right with
  | one => exact Or.inl (one_mem _)
  | mul_right x _ y hy ih =>
    obtain ⟨i, rfl⟩ := hy
    exact step x i ih
  | mul_inv_cancel x _ y hy ih =>
    obtain ⟨i, rfl⟩ := hy
    rw [of_inv]
    exact step x i ih

theorem flagHom_injective : Function.Injective flagHom := by
  rw [injective_iff_map_eq_one]
  intro p hp
  rcases mem_or_mul_mem p with ⟨q, rfl⟩ | ⟨q, hq⟩
  · rw [flagHom_rhoHom, ← map_one ProjectiveSpecialLinearGroup.toPGL] at hp
    have := cartGen_injective ((ProjectiveSpecialLinearGroup.toPGL_injective hp).trans
      (map_one _).symm)
    rw [this, map_one]
  · have h := detPGL_flagHom_rhoHom q
    rw [hq, map_mul, map_mul, hp, map_one, one_mul, flagHom_of] at h
    exact absurd h (by decide)

theorem flagHom_surjective : Function.Surjective flagHom := by
  have hSL (A : SL(2, ℤ)) : SpecialLinearGroup.toPGL A ∈ flagHom.range := by
    obtain ⟨q, hq⟩ := cartGen_surjective (QuotientGroup.mk A)
    exact ⟨rhoHom q, by rw [flagHom_rhoHom, hq]; rfl⟩
  have hdet (G : GL (Fin 2) ℤ) (h : GeneralLinearGroup.det G = 1) : mk G ∈ flagHom.range := by
    have h' : (G : Matrix (Fin 2) (Fin 2) ℤ).det = 1 := by
      rw [← GeneralLinearGroup.val_det_apply, h, Units.val_one]
    exact (congrArg mk (Units.ext rfl : SpecialLinearGroup.toGL ⟨G, h'⟩ = G)) ▸ hSL ⟨G, h'⟩
  intro g
  induction g using Matrix.ProjGenLinGroup.induction_on with | mk G =>
  rcases Int.units_eq_one_or (GeneralLinearGroup.det G) with h | h
  · exact hdet G h
  · obtain ⟨p, hp⟩ := hdet (G * rInfGL) (by rw [map_mul, h]; decide)
    refine ⟨p * PresentedGroup.of 2, ?_⟩
    rw [map_mul, hp, flagHom_of, ← map_mul, mul_assoc,
      show rInfGL * flagGen 2 = 1 from Units.ext (by ext i j; fin_cases i <;> fin_cases j <;> rfl),
      mul_one]

/-- **Pages 27 and 36, (71)–(72).** `𝔊_{3,∞} → GL(2, ℤ)'`, `τ₀ ↦ ṙ₀`, `τ₁ ↦ ṙ₁`, `τ_∞ ↦ ṙ_∞`, is an
isomorphism: `GL(2, ℤ)' ≃ {ṙ₀, ṙ₁, ṙ_∞ ∣ ṙ₀² = ṙ₁² = ṙ_∞² = (ṙ₀ṙ_∞)² = (ṙ₁ṙ₀)³ = 1}` (page 36;
page 27 writes `(τ₀τ₁)³`, the inverse of `(τ₁τ₀)³`). The proof reduces to `page36_presentation`:
the words of even length are generated by `ρ₁ = τ₀τ_∞` and `ρ_∞ = τ₁τ₀` and go to
`SL(2, ℤ)' ⊂ GL(2, ℤ)'`, the others have determinant `−1`. -/
@[montpellier "79, 27, 36"]
theorem page36_presentation_GL : Function.Bijective flagHom :=
  ⟨flagHom_injective, flagHom_surjective⟩

/-- **Page 36.** The isomorphism `𝔊_{3,∞} ≃ GL(2, ℤ)'` of `page36_presentation_GL`. -/
@[montpellier "79, 36"]
noncomputable def pglEquiv : CartGroup ≃* PGL(2, ℤ) :=
  MulEquiv.ofBijective flagHom page36_presentation_GL

end Extended

/-! ### Counterexamples and corrections -/

/-- **Page 39, (95), for `n = 4`.** « égal au centre sauf erreur »: over `ℤ/4` the matrix
`A = (1 2; 2 −1)`, which induces `σ` on `S_M` (`Folder79.matA_mulVec`), is central in `GL(2, ℤ/4)`
modulo `±1`: every `g = (a b; c d)` of determinant `±1` (the units of `ℤ/4`) has `gA = Ag` or
`gA = −Ag`. As `Z'_4 = 1`, the centre of `GL(M)'` is larger than `Z'_4`; the page hedges
(« sauf erreur »), and this is not counted false. Entrywise, checked on the `256` matrices. -/
@[montpellier "79, 39"]
theorem page39_center_four :
    ∀ a b c d : ZMod 4, (a * d - b * c = 1 ∨ a * d - b * c = -1) →
      ((a + 2 * b = a + 2 * c ∧ 2 * a - b = b + 2 * d ∧ c + 2 * d = 2 * a - c ∧
          2 * c - d = 2 * b - d) ∨
        (a + 2 * b = -(a + 2 * c) ∧ 2 * a - b = -(b + 2 * d) ∧ c + 2 * d = -(2 * a - c) ∧
          2 * c - d = -(2 * b - d))) := by
  decide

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

/-- **Pages 80 and 81, the example « p. ex. `Λ` ½ local ».** The page gives semi-local rings
as an example of rings additively generated by their units, and concludes that every
automorphism of `(S̃_M, F̃_M, T̃)` comes from a unique automorphism of `M`. Not for the
semi-local ring `Λ = 𝔽₂ × 𝔽₂`: its only unit is `1` (so the `T̃_λ` are trivial, and the units
generate `{0, 1}` only); the factor swap `φ`, applied to the coordinates, multiplies `x ∧ y`
by nothing but `φ`, so it sends bases to bases and triangles to triangles (`page83_semilinear`);
it fixes the basis `((1, 1), (0, 0))`, `((0, 0), (1, 1))`, yet no `Λ`-linear map fixing that basis
induces it: it moves the element `((1, 0), (0, 1))` of `M*`. -/
@[montpellier "79, 80–81"]
theorem page80_semilocal_fails :
    (∀ u v : ZMod 2 × ZMod 2, u * v = 1 → u = 1) ∧
    (∀ x y : Fin 2 → ZMod 2 × ZMod 2, wedge (Prod.swap ∘ x) (Prod.swap ∘ y) =
      (wedge x y).swap) ∧
    wedge (![(1, 0), (0, 1)] : Fin 2 → ZMod 2 × ZMod 2) ![(0, 1), (1, 0)] = 1 ∧
    ∀ A : Matrix (Fin 2) (Fin 2) (ZMod 2 × ZMod 2), A *ᵥ ![1, 0] = ![1, 0] →
      A *ᵥ ![0, 1] = ![0, 1] →
      A *ᵥ ![(1, 0), (0, 1)] ≠ Prod.swap ∘ ![(1, 0), (0, 1)] := by
  refine ⟨by decide, fun x y => ?_, by decide, fun A h0 h1 => ?_⟩
  · simpa using page83_semilinear (RingEquiv.prodComm (R := ZMod 2) (S := ZMod 2)) 1 x y
  · have e : ∀ v : Fin 2 → ZMod 2 × ZMod 2,
        A *ᵥ v = v 0 • (A *ᵥ ![1, 0]) + v 1 • (A *ᵥ ![0, 1]) := by
      intro v; ext i : 1
      simp only [mulVec, dotProduct, Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring
    rw [e, h0, h1]
    decide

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

/-- `φ(n) ≤ 2` exactly for `n ∈ {1, 2, 3, 4, 6}`: a prime `p ∣ n` has `p − 1 = φ(p) ∣ φ(n)`, so
`p ≤ 3`, and `8, 9 ∤ n` (`φ = 4, 6`), so `n ∣ 12`. -/
theorem totient_le_two_iff {n : ℕ} (hn : 0 < n) :
    Nat.totient n ≤ 2 ↔ n ∈ ({1, 2, 3, 4, 6} : Finset ℕ) := by
  constructor
  · intro h
    have hpos : 0 < Nat.totient n := Nat.totient_pos.2 hn
    have hdiv : ∀ d, d ∣ n → Nat.totient d ≤ 2 := fun d hd =>
      (Nat.le_of_dvd hpos (Nat.totient_dvd_of_dvd hd)).trans h
    have hg12 : Nat.gcd n 12 ∣ 12 := Nat.gcd_dvd_right n 12
    have hg0 : 0 < Nat.gcd n 12 := Nat.gcd_pos_of_pos_left 12 hn
    obtain ⟨k, hk⟩ : Nat.gcd n 12 ∣ n := Nat.gcd_dvd_left n 12
    have hk1 : k = 1 := by
      by_contra hk1
      obtain ⟨p, hp, hpk⟩ := Nat.exists_prime_and_dvd hk1
      have hpn : p * Nat.gcd n 12 ∣ n := by
        conv_rhs => rw [hk]
        rw [mul_comm p]; exact Nat.mul_dvd_mul_left _ hpk
      have hp3 : p ≤ 3 := by
        have := hdiv p (dvd_trans (dvd_mul_right p _) hpn)
        rw [Nat.totient_prime hp] at this; omega
      have key : ∀ g ∈ Nat.divisors 12, ∀ q ∈ ({2, 3} : Finset ℕ),
          q * g ∣ 12 ∨ 8 ∣ q * g ∨ 9 ∣ q * g := by decide
      have hp23 : p ∈ ({2, 3} : Finset ℕ) := by
        have := hp.two_le; interval_cases p <;> simp
      rcases key _ (Nat.mem_divisors.2 ⟨hg12, by norm_num⟩) p hp23 with h12 | h8 | h9
      · have := Nat.le_of_dvd hg0 (Nat.dvd_gcd hpn h12)
        nlinarith [hp.two_le]
      · exact absurd (hdiv 8 (dvd_trans h8 hpn)) (by decide)
      · exact absurd (hdiv 9 (dvd_trans h9 hpn)) (by decide)
    have hn12 : n ∈ Nat.divisors 12 := by
      refine Nat.mem_divisors.2 ⟨?_, by norm_num⟩
      rw [hk, hk1, mul_one]; exact hg12
    have hall : ∀ m ∈ Nat.divisors 12, Nat.totient m ≤ 2 →
        m ∈ ({1, 2, 3, 4, 6} : Finset ℕ) := by decide
    exact hall n hn12 h
  · intro h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> decide

/-- **Page 141, (37), for every `n`.** « la question ne se pose que si `Z'_n ≠ 1`, i.e. si
`n ∉ {2, 3, 4, 6}` »: `Z'_n = (ℤ/n)*/±1` is not trivial iff `φ(n) > 2`, iff
`n ∉ {1, 2, 3, 4, 6}` (`n = 1` is the zero ring). `page142_right` checks the values up to `40`. -/
@[montpellier "79, 141"]
theorem page141_nontrivial {n : ℕ} (hn : 0 < n) :
    2 < Nat.totient n ↔ n ∉ ({1, 2, 3, 4, 6} : Finset ℕ) := by
  rw [← totient_le_two_iff hn, not_le]

/-- **Pages 16–17, 38, 87–88.** One type, `Λ* = {±1}`, for `Λ = ℤ/n` (`n ≥ 3`): `φ(n) = 2` iff
`n ∈ {3, 4, 6}`, for every `n`. -/
@[montpellier "79, 16–17, 38, 87–88"]
theorem totient_eq_two_iff {n : ℕ} : Nat.totient n = 2 ↔ n ∈ ({3, 4, 6} : Finset ℕ) := by
  constructor
  · intro h
    have hn : 0 < n := Nat.totient_pos.1 (by omega)
    have := (totient_le_two_iff hn).1 h.le
    simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
    rcases this with rfl | rfl | rfl | rfl | rfl <;> simp_all
  · intro h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl <;> decide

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

/-! ### `N' = N/2` and `card M* = N/n` for every `n` (page 24) -/

section CountMStar

open scoped MatrixGroups

variable {R : Type*} [CommRing R]

/-- The matrix of columns `x, y`. -/
def colMat (x y : Fin 2 → R) : Matrix (Fin 2) (Fin 2) R := !![x 0, y 0; x 1, y 1]

theorem det_colMat (x y : Fin 2 → R) : (colMat x y).det = wedge x y := by
  rw [colMat, det_fin_two_of, wedge]
  ring

/-- `M*`: the vectors that belong to a basis, `x ∧ y = 1` for some `y`. -/
abbrev MStar (R : Type*) [CommRing R] : Type _ := {x : Fin 2 → R // ∃ y, wedge x y = 1}

/-- A chosen partner `y₀` of `x ∈ M*`, with `x ∧ y₀ = 1`. -/
noncomputable def partner (x : MStar R) : Fin 2 → R := Classical.choose x.property

theorem wedge_partner (x : MStar R) : wedge x.val (partner x) = 1 :=
  Classical.choose_spec x.property

theorem wedge_self (x : Fin 2 → R) : wedge x x = 0 := by
  rw [wedge]
  ring

theorem wedge_add_smul (x y : Fin 2 → R) (t : R) : wedge x (y + t • x) = wedge x y := by
  simp only [wedge, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem wedge_add_smul_left (x y z : Fin 2 → R) (t : R) :
    wedge (y + t • x) z = wedge y z + t * wedge x z := by
  simp only [wedge, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem wedge_cols (A : SpecialLinearGroup (Fin 2) R) :
    wedge (fun i => (A : Matrix (Fin 2) (Fin 2) R) i 0)
      (fun i => (A : Matrix (Fin 2) (Fin 2) R) i 1) = 1 := by
  have h := A.det_coe
  rw [det_fin_two] at h
  rw [wedge]
  linear_combination h

/-- The first column of a matrix of determinant one, an element of `M*`. -/
def col0 (A : SpecialLinearGroup (Fin 2) R) : MStar R :=
  ⟨fun i => (A : Matrix (Fin 2) (Fin 2) R) i 0, _, wedge_cols A⟩

/-- `SL(2, R) ≃ M* × R`: `A ↦ (x, y ∧ y₀)` for the columns `x, y` of `A`; back,
`(x, t) ↦ (x, y₀ + t x)`. -/
noncomputable def slEquivMStar : SpecialLinearGroup (Fin 2) R ≃ MStar R × R where
  toFun A := (col0 A, wedge (fun i => (A : Matrix (Fin 2) (Fin 2) R) i 1) (partner (col0 A)))
  invFun p := ⟨colMat p.1.val (partner p.1 + p.2 • p.1.val), by
    rw [det_colMat, wedge_add_smul, wedge_partner]⟩
  left_inv A := by
    have hc := cramer (col0 A).val (partner (col0 A)) (fun i => (A : Matrix (Fin 2) (Fin 2) R) i 1)
    rw [wedge_partner, one_smul, show wedge (col0 A).val _ = 1 from wedge_cols A, one_smul] at hc
    apply Subtype.ext
    change colMat (col0 A).val (partner (col0 A) + _ • (col0 A).val) = _
    rw [add_comm, ← hc]
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  right_inv p := by
    obtain ⟨x, t⟩ := p
    have hx : col0 ⟨colMat x.val (partner x + t • x.val), by
        rw [det_colMat, wedge_add_smul, wedge_partner]⟩ = x := by
      apply Subtype.ext
      funext i
      fin_cases i <;> rfl
    refine Prod.ext hx ?_
    change wedge (partner x + t • x.val) (partner (col0 _)) = t
    rw [hx, wedge_add_smul_left, wedge_self, wedge_partner, mul_one, zero_add]

/-- `card M* · card R = card SL(2, R)` for a finite commutative ring `R`. -/
theorem card_mStar_mul [Finite R] :
    Nat.card (MStar R) * Nat.card R = Nat.card (SpecialLinearGroup (Fin 2) R) := by
  rw [← Nat.card_prod, Nat.card_congr slEquivMStar]

theorem mStarCount_eq (n : ℕ) [NeZero n] : mStarCount n = Nat.card (MStar (ZMod n)) := by
  rw [mStarCount, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- **Pages 24 and 25, (56)–(57).** `card M* = N/n` for every `n ≥ 1`: `SL(2, ℤ/n) ≃ M* × ℤ/n`
by the first column `x` and the position `t` of the second column on the line
`{y ∣ x ∧ y = 1} = y₀ + Λx`. This is `card S̃_M = ∏ (p − 1)(p + 1)p^{2(ν−1)}` of (56), the number
of vectors that belong to a basis, `N/n` as in (57) before the quotient by `± 1`. -/
@[montpellier "79, 24"]
theorem page24_card_mStar (n : ℕ) [NeZero n] :
    mStarCount n * n = Nat.card (SpecialLinearGroup (Fin 2) (ZMod n)) := by
  rw [mStarCount_eq, ← card_mStar_mul, Nat.card_zmod]

/-- **Page 24, (57)**, as a quotient: `card M* = N/n`. -/
@[montpellier "79, 24"]
theorem page24_card_mStar_div (n : ℕ) [NeZero n] :
    mStarCount n = Nat.card (SpecialLinearGroup (Fin 2) (ZMod n)) / n := by
  rw [← page24_card_mStar, Nat.mul_div_cancel _ (NeZero.pos n)]

/-- `{±1}` in `SL(2, R)`. -/
abbrev pmOne (R : Type*) [CommRing R] : Subgroup (SpecialLinearGroup (Fin 2) R) :=
  Subgroup.zpowers (-1)

/-- **Page 24, (55 b).** `N' = card SL(2, ℤ/n)' = N/2`, where `SL(2, ℤ/n)' = SL(2, ℤ/n)/{±1}`, for
`n ≥ 3` (where `−1 ≠ 1`; the quotient is by `{±1}`, not by the centre, which is larger for
`n = 8`). -/
@[montpellier "79, 24"]
theorem page24_card_SL' {n : ℕ} (hn : 3 ≤ n) :
    Nat.card (SpecialLinearGroup (Fin 2) (ZMod n) ⧸ pmOne (ZMod n)) * 2 =
      Nat.card (SpecialLinearGroup (Fin 2) (ZMod n)) := by
  have : Fact (2 < n) := ⟨hn⟩
  have hne : (-1 : SpecialLinearGroup (Fin 2) (ZMod n)) ≠ 1 := fun h =>
    ZMod.neg_one_ne_one (congrFun (congrFun (congrArg Subtype.val h) 0) 0)
  have h2 : orderOf (-1 : SpecialLinearGroup (Fin 2) (ZMod n)) = 2 :=
    orderOf_eq_prime (by rw [neg_one_sq]) hne
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup (pmOne (ZMod n)), Nat.card_zpowers, h2]

end CountMStar

end Grothendieck.Folder79Matrices
