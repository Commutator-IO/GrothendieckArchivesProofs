/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.Topology.Instances.AddCircle.Real
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic
import Grothendieck.Attr

/-!
# Folder 67, pages 92 to 100: real elliptic curves

A real elliptic curve is a lattice `Π` of rank `2` with an involution `σ` which reverses the
orientation, and a conformal structure on `Π ⊗ ℝ` invariant under `σ`. We treat the lattice, not
the curve.

* Pp. 92, 99: up to conjugation, the involutions other than `±1` are `diag(1, -1)` and
  `(1 1; 0 -1)`, over a principal ring `k` in which every element is divisible by `2`
  or congruent to a unit modulo `2`: `involution_classification`, `involution_distinct`,
  `involution_int`.
* P. 92: the only orientation preserving automorphisms are `±1`: `automorphism_eq`.
* Pp. 94, 96: the reflections of a dihedral group of order `2n`, `n = 2, 4, 6`:
  `reflection_conj_iff`, `two_orbits`, `neg_conj_iff`.
* Pp. 96, 97: the invariant `a`: `invariant_neg`, `square_case`. In the hexagonal case it is `3`,
  not `√3` as the page writes: `hexagon_case`, `p97_fails`.
* P. 98: `τ = √a i` and `τ = (1 + √a i)/2`: `lattice_E`, `lattice_E'`.
* Pp. 98, 100: the real points have two components for `E_a` and one for `E'_a`:
  `real_points_E`, `real_points_E'`.
* P. 100: the groups `Π₊/(1+σ)Π`: `cohomology_E`, `cohomology_E'`.

The equivalence of categories of p. 92, the group of the automorphisms of a complex elliptic curve
and the isomorphism of `H¹(ℝ, E)` with `Π₊/(1+σ)Π` are not treated.

## References

* A. Grothendieck, folder 67, transcription `transcripts/67/batch-05.fr.tex`. The facsimile was read
  for pp. 92 to 100.
-/

@[expose] public section

namespace Grothendieck.Folder67.Real

open Matrix

/-! ### Pages 92 and 99: the involutions of a lattice of rank 2 -/

section Involutions

variable {k : Type*} [CommRing k] [IsDomain k]

/-- Two elements of a principal ring which are not both `0` have coprime quotients by a common
factor. -/
theorem exists_coprime [IsPrincipalIdealRing k] {x y : k} (h : x ≠ 0 ∨ y ≠ 0) :
    ∃ g x' y' s t : k, g ≠ 0 ∧ x = g * x' ∧ y = g * y' ∧ x' * s + y' * t = 1 := by
  obtain ⟨g, hg⟩ := IsPrincipalIdealRing.principal (Ideal.span ({x, y} : Set k))
  change _ = Ideal.span {g} at hg
  have hx : x ∈ Ideal.span {g} := hg ▸ Ideal.subset_span (by simp)
  have hy : y ∈ Ideal.span {g} := hg ▸ Ideal.subset_span (by simp)
  have hgm : g ∈ Ideal.span ({x, y} : Set k) := hg ▸ Ideal.mem_span_singleton_self g
  obtain ⟨x', rfl⟩ := Ideal.mem_span_singleton'.mp hx
  obtain ⟨y', rfl⟩ := Ideal.mem_span_singleton'.mp hy
  obtain ⟨s, t, hst⟩ := Ideal.mem_span_pair.mp hgm
  have hg0 : g ≠ 0 := by
    rintro rfl
    simp at h
  refine ⟨g, x', y', s, t, hg0, mul_comm _ _, mul_comm _ _, mul_left_cancel₀ hg0 ?_⟩
  linear_combination hst

/-- Pp. 92, 99, first part: an involution of `k²` other than `±1` is conjugate to `diag(1, -1)` or
to `(1 1; 0 -1)`. Here `k` is principal, and an element not divisible by `2` is congruent
to a unit modulo `2`: this says that `k₀ = k/2k` is a field and that `k* → k₀*` is surjective, the
hypotheses of the page (which supposes also `2 ≠ 0` in `k`; this is not used here). -/
@[montpellier "67, 99"]
theorem involution_classification [IsPrincipalIdealRing k]
    (hu : ∀ x : k, 2 ∣ x ∨ ∃ u : kˣ, 2 ∣ x - u) {M : Matrix (Fin 2) (Fin 2) k} (hM : M * M = 1)
    (h1 : M ≠ 1) (h1' : M ≠ -1) :
    ∃ P : Matrix (Fin 2) (Fin 2) k, IsUnit P.det ∧
      (M * P = P * !![1, 0; 0, -1] ∨ M * P = P * !![1, 1; 0, -1]) := by
  obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d, M = !![a, b; c, d] := ⟨_, _, _, _, eta_fin_two M⟩
  rw [mul_fin_two, one_fin_two] at hM
  have e0 : a * a + b * c = 1 := by simpa using congrFun₂ hM 0 0
  have e1 : a * b + b * d = 0 := by simpa using congrFun₂ hM 0 1
  have e2 : c * a + d * c = 0 := by simpa using congrFun₂ hM 1 0
  have e3 : c * b + d * d = 1 := by simpa using congrFun₂ hM 1 1
  have ht : d = -a := by
    by_contra hne
    have hne' : a + d ≠ 0 := fun h => hne (by linear_combination h)
    have hb : b = 0 :=
      (mul_eq_zero.mp (by linear_combination e1 : (a + d) * b = 0)).resolve_left hne'
    have hc : c = 0 :=
      (mul_eq_zero.mp (by linear_combination e2 : (a + d) * c = 0)).resolve_left hne'
    have hd : a = d := by
      refine sub_eq_zero.mp ((mul_eq_zero.mp (?_ : (a + d) * (a - d) = 0)).resolve_left hne')
      linear_combination e0 - e3
    subst hb hc hd
    have : (a - 1) * (a + 1) = 0 := by linear_combination e0
    rcases mul_eq_zero.mp this with h | h
    · exact h1 (by rw [sub_eq_zero.mp h, one_fin_two])
    · refine h1' ?_
      rw [eq_neg_of_add_eq_zero_left h, one_fin_two]
      ext i j; fin_cases i <;> fin_cases j <;> simp
  subst ht
  -- a fixed vector
  obtain ⟨x, y, hxy, f1, f2⟩ : ∃ x y : k, (x ≠ 0 ∨ y ≠ 0) ∧ a * x + b * y = x ∧
      c * x + -a * y = y := by
    by_cases hb : b = 0
    · by_cases ha : a + 1 = 0
      · refine ⟨0, 1, Or.inr one_ne_zero, by rw [hb]; ring, by linear_combination -ha⟩
      · refine ⟨a + 1, c, Or.inl ha, ?_, by ring⟩
        rw [hb] at e0 ⊢
        linear_combination e0
    · refine ⟨b, 1 - a, Or.inl hb, by ring, by linear_combination e0⟩
  obtain ⟨g, p, q, s, t, hg, rfl, rfl, hst⟩ := exists_coprime hxy
  have g1 : a * p + b * q = p := mul_left_cancel₀ hg (by linear_combination f1)
  have g2 : c * p + -a * q = q := mul_left_cancel₀ hg (by linear_combination f2)
  -- in the basis `(p, q)`, `(-t, s)` the matrix is `(1 β; 0 -1)`
  set β := s * (-a * t + b * s) + t * (-c * t - a * s) with hβ
  have h3 : a * -t + b * s = β * p + t := by
    rw [hβ]
    linear_combination (-(-a * t + b * s) + t) * hst + t * s * g1 + t * t * g2
  have h4 : c * -t + -a * s = β * q - s := by
    rw [hβ]
    linear_combination (-(-c * t - a * s) - s) * hst - s * s * g1 - s * t * g2
  -- we change the second vector by a multiple of the first and by a unit
  rcases hu β with ⟨m, hm⟩ | ⟨u, m, hm⟩
  · refine ⟨!![p, -t - m * p; q, s - m * q], ?_, Or.inl ?_⟩
    · rw [det_fin_two_of, show p * (s - m * q) - (-t - m * p) * q = 1 by linear_combination hst]
      exact isUnit_one
    · rw [mul_fin_two, mul_fin_two]
      ext i j
      fin_cases i <;> fin_cases j <;> simp
      · linear_combination g1
      · linear_combination h3 - m * g1 + p * hm
      · linear_combination g2
      · linear_combination h4 - m * g2 + q * hm
  · refine ⟨!![u * p, -t - m * p; u * q, s - m * q], ?_, Or.inr ?_⟩
    · rw [det_fin_two_of, show u * p * (s - m * q) - (-t - m * p) * (u * q) = u by
        linear_combination (u : k) * hst]
      exact u.isUnit
    · rw [mul_fin_two, mul_fin_two]
      ext i j
      fin_cases i <;> fin_cases j <;> simp
      · linear_combination u * g1
      · linear_combination h3 - m * g1 + p * hm
      · linear_combination u * g2
      · linear_combination h4 - m * g2 + q * hm

omit [IsDomain k] in
/-- Pp. 92, 99, second part: the two involutions are not conjugate if `2` is not invertible. -/
@[montpellier "67, 99"]
theorem involution_distinct (h2 : ¬ IsUnit (2 : k)) :
    ¬ ∃ P : Matrix (Fin 2) (Fin 2) k, IsUnit P.det ∧
      !![1, 0; 0, -1] * P = P * !![1, 1; 0, -1] := by
  rintro ⟨P, hP, h⟩
  obtain ⟨p, q, r, s, rfl⟩ : ∃ a b c d, P = !![a, b; c, d] := ⟨_, _, _, _, eta_fin_two P⟩
  rw [mul_fin_two, mul_fin_two] at h
  have h01 : q = p - q := by simpa [sub_eq_add_neg] using congrFun₂ h 0 1
  have h11 : -s = r - s := by simpa [sub_eq_add_neg] using congrFun₂ h 1 1
  rw [det_fin_two_of, show p * s - q * r = 2 * (q * s) by
    linear_combination -s * h01 + q * h11] at hP
  exact h2 (isUnit_of_mul_isUnit_left hP)

/-- P. 92: over `ℤ` there are two possibilities for `(Π, σ)`. -/
@[montpellier "67, 92"]
theorem involution_int {M : Matrix (Fin 2) (Fin 2) ℤ} (hM : M * M = 1) (h1 : M ≠ 1)
    (h1' : M ≠ -1) : ∃ P : Matrix (Fin 2) (Fin 2) ℤ, IsUnit P.det ∧
      (M * P = P * !![1, 0; 0, -1] ∨ M * P = P * !![1, 1; 0, -1]) := by
  refine involution_classification (fun x => ?_) hM h1 h1'
  rcases Int.even_or_odd x with h | ⟨m, h⟩
  · exact Or.inl h.two_dvd
  · exact Or.inr ⟨1, m, by rw [h, Units.val_one]; ring⟩

/-- P. 92: in the basis `(e₊, e₋)`, a matrix of determinant `1` which commutes with `σ` and
preserves the form `x² + ay²` up to a factor is `±1`. -/
@[montpellier "67, 92"]
theorem automorphism_eq {a l : ℝ} (ha : 0 < a) {A : Matrix (Fin 2) (Fin 2) ℝ} (hd : A.det = 1)
    (hc : A * !![1, 0; 0, -1] = !![1, 0; 0, -1] * A)
    (hQ : Aᵀ * !![1, 0; 0, a] * A = l • !![1, 0; 0, a]) : A = 1 ∨ A = -1 := by
  obtain ⟨p, q, r, s, rfl⟩ : ∃ a b c d, A = !![a, b; c, d] := ⟨_, _, _, _, eta_fin_two A⟩
  rw [mul_fin_two, mul_fin_two] at hc
  have h01 : -q = q := by simpa using congrFun₂ hc 0 1
  have h10 : r = -r := by simpa using congrFun₂ hc 1 0
  have q00 : p * p + r * a * r = l := by
    refine Eq.trans ?_ ((congrFun₂ hQ 0 0).trans ?_)
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
    · simp
  have q11 : q * q + s * a * s = l * a := by
    refine Eq.trans ?_ ((congrFun₂ hQ 1 1).trans ?_)
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
    · simp
  have hq : q = 0 := by linarith
  have hr : r = 0 := by linarith
  subst hq hr
  rw [det_fin_two_of] at hd
  have hs : a * (s * s - p * p) = 0 := by linear_combination q11 - a * q00
  have hs' : s * s = p * p := sub_eq_zero.mp ((mul_eq_zero.mp hs).resolve_left ha.ne')
  have hsp : s = p := by
    rcases mul_self_eq_mul_self_iff.mp hs' with h | h
    · exact h
    · nlinarith [mul_self_nonneg p]
  subst hsp
  have : (s - 1) * (s + 1) = 0 := by linear_combination hd
  rcases mul_eq_zero.mp this with h | h
  · left; rw [sub_eq_zero.mp h, one_fin_two]
  · right
    rw [eq_neg_of_add_eq_zero_left h, one_fin_two]
    ext i j; fin_cases i <;> fin_cases j <;> simp

end Involutions

/-! ### Pages 94 to 96: the reflections of the dihedral group -/

section Dihedral

open DihedralGroup

/-- P. 94: the rotations act on the reflections by conjugation, `rʲ(srⁱ)r⁻ʲ = sr^(i-2j)`. -/
@[montpellier "67, 94"]
theorem reflection_conj_iff {n : ℕ} (i i' : ZMod n) :
    (∃ j : ZMod n, r j * sr i * (r j)⁻¹ = sr i') ↔ ∃ j : ZMod n, i' = i - 2 * j := by
  refine exists_congr fun j => ?_
  rw [inv_r, r_mul_sr, sr_mul_r, sr.injEq, eq_comm]
  constructor <;> intro h <;> linear_combination h

/-- P. 94, Proposition: for `n = 2, 4, 6` the `n` reflections form two orbits under the group `G⁺`
of the rotations, that of `sr⁰` and that of `sr¹`. -/
@[montpellier "67, 94"]
theorem two_orbits {n : ℕ} (hn : n = 2 ∨ n = 4 ∨ n = 6) :
    (∀ i : ZMod n, (∃ j : ZMod n, r j * sr 0 * (r j)⁻¹ = sr i) ∨
      ∃ j : ZMod n, r j * sr 1 * (r j)⁻¹ = sr i) ∧
      ¬ ∃ j : ZMod n, r j * sr 0 * (r j)⁻¹ = sr (1 : ZMod n) := by
  simp only [reflection_conj_iff]
  rcases hn with rfl | rfl | rfl <;> decide

/-- P. 96: `-σ` is conjugate to `σ` in the square case only: here `-1` is the rotation `r^(n/2)`. -/
@[montpellier "67, 96"]
theorem neg_conj_iff {n : ℕ} (hn : n = 2 ∨ n = 4 ∨ n = 6) (i : ZMod n) :
    (∃ j : ZMod n, r j * sr i * (r j)⁻¹ = r ((n / 2 : ℕ) : ZMod n) * sr i) ↔ n = 4 := by
  rw [r_mul_sr, reflection_conj_iff]
  rcases hn with rfl | rfl | rfl <;> revert i <;> decide

end Dihedral

/-! ### Pages 96 to 98: the invariant `a` -/

section Invariant

/-- P. 96: `a(σ) = Q(e₋)/Q(e₊)`, so `a(-σ) = 1/a(σ)`, and the two are equal if and only if
`a(σ) = 1`. -/
@[montpellier "67, 96"]
theorem invariant_neg {p m : ℝ} (hp : 0 < p) (hm : 0 < m) :
    p / m = 1 / (m / p) ∧ (p / m = m / p ↔ m / p = 1) := by
  refine ⟨(one_div_div m p).symm, ?_⟩
  rw [div_eq_div_iff hm.ne' hp.ne', div_eq_one_iff_eq hp.ne']
  constructor
  · intro h
    nlinarith
  · rintro rfl
    rfl

/-- P. 97, square case: for `Q(xe₀ + ye₁) = x² + y²` and the reflection which exchanges `e₀` and
`e₁`, the invariants and the anti-invariants are generated by `e₀ + e₁`, `e₀ - e₁`, and `a = 1`. -/
@[montpellier "67, 97"]
theorem square_case :
    (∀ x y : ℤ, (y, x) = (x, y) ↔ ∃ n : ℤ, (x, y) = (n, n)) ∧
      (∀ x y : ℤ, (y, x) = (-x, -y) ↔ ∃ n : ℤ, (x, y) = (n, -n)) ∧
      Complex.normSq (1 - Complex.I) / Complex.normSq (1 + Complex.I) = 1 := by
  refine ⟨fun x y => ?_, fun x y => ?_, ?_⟩
  · simp only [Prod.mk.injEq]
    constructor
    · rintro ⟨h, -⟩; exact ⟨x, rfl, h⟩
    · rintro ⟨n, rfl, rfl⟩; exact ⟨rfl, rfl⟩
  · simp only [Prod.mk.injEq]
    constructor
    · rintro ⟨h, -⟩; exact ⟨x, rfl, h⟩
    · rintro ⟨n, rfl, rfl⟩; exact ⟨rfl, (neg_neg _).symm⟩
  · norm_num [Complex.normSq_apply]

/-- P. 97, hexagonal case: let `u = 1` and `v = 1/2 + (√3/2)i` be two consecutive vertices of the
regular hexagon. The complex conjugation fixes `u` and sends `v` to `u - v`, and
`Q(2v - u)/Q(u) = 3`. -/
@[montpellier "67, 97"]
theorem hexagon_case :
    let v : ℂ := ⟨1 / 2, Real.sqrt 3 / 2⟩
    Complex.normSq v = 1 ∧ (starRingEnd ℂ) v = 1 - v ∧
      Complex.normSq (2 * v - 1) / Complex.normSq 1 = 3 := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · rw [Complex.normSq_mk]
    linear_combination h3 / 4
  · apply Complex.ext <;> simp
    norm_num
  · rw [map_one, div_one, Complex.normSq_apply]
    simp
    linear_combination h3

/-- P. 97: the page writes `a = Q(2v - u)/Q(u) = √3` in the hexagonal case. With the form `Q` of
pp. 92 and 98, for which `Q(xe₊ + ye₋) = x² + ay²` and `τ = (1 + √a i)/2`, the value is `3`. -/
@[montpellier "67, 97"]
theorem p97_fails :
    Complex.normSq (2 * (⟨1 / 2, Real.sqrt 3 / 2⟩ : ℂ) - 1) / Complex.normSq 1 ≠ Real.sqrt 3 := by
  rw [hexagon_case.2.2]
  intro h
  have := Real.mul_self_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  rw [← h] at this
  norm_num at this

/-- P. 98: for `E_a`, the basis `1`, `√a i` of the lattice gives the form `x² + ay²`. -/
@[montpellier "67, 98"]
theorem lattice_E {a : ℝ} (ha : 0 < a) (x y : ℝ) :
    Complex.normSq (x + y * (Real.sqrt a * Complex.I)) = x ^ 2 + a * y ^ 2 := by
  have h := Real.mul_self_sqrt ha.le
  rw [show (x + y * (Real.sqrt a * Complex.I) : ℂ) = ⟨x, y * Real.sqrt a⟩ by
    apply Complex.ext <;> simp, Complex.normSq_mk]
  linear_combination y ^ 2 * h

/-- P. 98: for `E'_a`, the lattice has the basis `u = 1`, `v = (1 + √a i)/2`, for which `2v - u` is
`√a i` and `σv = u - v`. -/
@[montpellier "67, 98"]
theorem lattice_E' {a : ℝ} :
    let v : ℂ := 1 / 2 * (1 + Real.sqrt a * Complex.I)
    2 * v - 1 = Real.sqrt a * Complex.I ∧ (starRingEnd ℂ) v = 1 - v := by
  refine ⟨by ring, ?_⟩
  simp only [map_mul, map_add, map_one, Complex.conj_ofReal, Complex.conj_I, map_div₀, map_ofNat]
  ring

end Invariant

/-! ### Pages 98 and 100: the real points -/

section RealPoints

/-- P. 98: for `E_a`, `σ(x, y) = (x, -y)`, the points of the torus fixed by `σ` form two connected
components, the circles `y = 0` and `y = 1/2`. -/
@[montpellier "67, 98"]
theorem real_points_E :
    {p : UnitAddCircle × UnitAddCircle | (p.1, -p.2) = p} =
      Set.univ ×ˢ {0} ∪ Set.univ ×ˢ {((1 / 2 : ℝ) : UnitAddCircle)} ∧
    IsConnected ((Set.univ : Set UnitAddCircle) ×ˢ {(0 : UnitAddCircle)}) ∧
    IsConnected ((Set.univ : Set UnitAddCircle) ×ˢ {((1 / 2 : ℝ) : UnitAddCircle)}) ∧
    ((1 / 2 : ℝ) : UnitAddCircle) ≠ 0 := by
  have hne : ((1 / 2 : ℝ) : UnitAddCircle) ≠ 0 := by
    rw [Ne, AddCircle.coe_eq_zero_iff]
    rintro ⟨n, hn⟩
    have h : (2 * n : ℝ) = 1 := by
      rw [zsmul_eq_mul, mul_one] at hn
      linarith
    have h' : 2 * n = 1 := by exact_mod_cast h
    omega
  refine ⟨?_, isConnected_univ.prod isConnected_singleton,
    isConnected_univ.prod isConnected_singleton, hne⟩
  ext ⟨x, y⟩
  simp only [Set.mem_ofPred_eq, Prod.mk.injEq, true_and, Set.mem_union, Set.mem_prod, Set.mem_univ,
    Set.mem_singleton_iff]
  constructor
  · intro h
    induction y using QuotientAddGroup.induction_on with
    | H y =>
      have h2 : ((2 * y : ℝ) : UnitAddCircle) = 0 := by
        rw [two_mul, AddCircle.coe_add]
        nth_rewrite 1 [show ((y : ℝ) : UnitAddCircle) = -(y : UnitAddCircle) from h.symm]
        exact neg_add_cancel _
      obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp h2
      rw [zsmul_eq_mul, mul_one] at hn
      rcases Int.even_or_odd' n with ⟨m, rfl | rfl⟩
      · left
        refine (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨m, ?_⟩
        rw [zsmul_eq_mul, mul_one]
        push_cast at hn
        linarith
      · right
        have e : y = 1 / 2 + (m : ℤ) • (1 : ℝ) := by
          rw [zsmul_eq_mul, mul_one]
          push_cast at hn
          linarith
        change ((y : ℝ) : UnitAddCircle) = _
        rw [e, AddCircle.coe_add, (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨m, rfl⟩, add_zero]
  · rintro (rfl | rfl)
    · exact neg_zero
    · rw [neg_eq_iff_add_eq_zero, ← AddCircle.coe_add, add_halves]
      exact AddCircle.coe_period 1

/-- P. 100: for `E'_a`, `σ(x, y) = (x + y, -y)`, the points fixed by `σ` form the circle `y = 0`,
which is connected. -/
@[montpellier "67, 100"]
theorem real_points_E' :
    {p : UnitAddCircle × UnitAddCircle | (p.1 + p.2, -p.2) = p} = Set.univ ×ˢ {0} ∧
    IsConnected ((Set.univ : Set UnitAddCircle) ×ˢ {(0 : UnitAddCircle)}) := by
  refine ⟨?_, isConnected_univ.prod isConnected_singleton⟩
  ext ⟨x, y⟩
  simp only [Set.mem_ofPred_eq, Prod.mk.injEq, Set.mem_prod, Set.mem_univ, true_and,
    Set.mem_singleton_iff, add_eq_left]
  constructor
  · exact fun h => h.1
  · rintro rfl
    exact ⟨rfl, neg_zero⟩

/-- P. 100, 1): for `E_a` the group `Π₊/(1 + σ)Π` has order `2`: the elements fixed by `σ` are the
`(x, 0)`, and those of the form `(1 + σ)z` are the `(2x, 0)`. -/
@[montpellier "67, 100"]
theorem cohomology_E (p : ℤ × ℤ) :
    ((p.1, -p.2) = p ↔ p.2 = 0) ∧
      ((∃ z : ℤ × ℤ, z + (z.1, -z.2) = p) ↔ p.2 = 0 ∧ Even p.1) := by
  obtain ⟨x, y⟩ := p
  refine ⟨?_, ?_⟩
  · simp only [Prod.mk.injEq, true_and]
    omega
  · simp only [Prod.exists, Prod.mk_add_mk, Prod.mk.injEq, add_neg_cancel]
    constructor
    · rintro ⟨a, b, h, h'⟩
      exact ⟨h'.symm, a, h.symm⟩
    · rintro ⟨h, a, h'⟩
      exact ⟨a, 0, h'.symm, h.symm⟩

/-- P. 100, 2): for `E'_a` the group `Π₊/(1 + σ)Π` is `0`: every element fixed by `σ` is of the form
`(1 + σ)z`. -/
@[montpellier "67, 100"]
theorem cohomology_E' (p : ℤ × ℤ) :
    (p.1 + p.2, -p.2) = p ↔ ∃ z : ℤ × ℤ, z + (z.1 + z.2, -z.2) = p := by
  obtain ⟨x, y⟩ := p
  simp only [Prod.exists, Prod.mk_add_mk, Prod.mk.injEq, add_neg_cancel]
  constructor
  · rintro ⟨h, -⟩
    exact ⟨0, x, by omega, by omega⟩
  · rintro ⟨a, b, -, h⟩
    omega

end RealPoints

end Grothendieck.Folder67.Real
