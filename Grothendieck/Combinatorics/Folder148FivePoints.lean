/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.LinearAlgebra.Projectivization.Action
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Projectivization.Independence
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases
import Grothendieck.Attr

/-!
# Folder 148, pages 33–34, 36 and 38: five points on a projective line

`k` is an algebraically closed field of characteristic `0`, and `V` a vector space of dimension `2`;
the projective line is `ℙ k V`, and its automorphisms are given by the elements of `GL(V)`. A basis
`b` of `V` gives a coordinate: `pt b t` is the point of coordinate `t`, and `far b` the point at
infinity.

* `exists_coordinate`: if `g` acts non-trivially and has a power with two fixed points, then in some
  coordinate it is `t ↦ ζ t`, with `ζ ≠ 1`.
* `exists_two_fixed_points` (p. 33): an automorphism of finite order has exactly two fixed points,
  and its powers `≠ 1` have no others, so that `ℤ/ν` acts freely on the rest.
* `five_points_classification` (pp. 33–34): a set `K` of five points with a non-trivial automorphism
  `g`, of order `ν`. In a suitable coordinate `K` is `μ₅` (`ν = 5`), `μ₄` and a pole (`ν = 4`), `μ₃`
  and the two poles (`ν = 3`), or `{0, ± 1, ± √λ}` (`ν = 2`). Here `g` need not have maximal order,
  as on the page; the finiteness of the order is proved, not assumed.
* `marked_points_sqrt` (p. 36): the formula with square roots for the set `I`.

Two remarks are ours. `antiautomorphism_fixed_point_fails` (p. 34): an antiautomorphism which
preserves five points and has none of them fixed. `mu_zero_five_points` (p. 38): at `μ = 0` the five
points are distinct.

## Not formalised

The equivalences of categories with the oriented squares and the sets of three elements, the remarks
of p. 34 on squares and tetrahedra, and the real structures. The groups of automorphisms of the
systems (`𝔻₅`, `ℤ/4`, `𝔻₃`) are in `Folder148FivePointGroups`.

## References

* A. Grothendieck, folder 148, pp. 33–34, 36, 38, transcription `transcripts/148/batch-02.fr.tex`.
  The facsimile was read.
-/

@[expose] public section

open Module Projectivization
open scoped LinearAlgebra.Projectivization

namespace Grothendieck.Folder148

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-! ### Coordinates -/

section Coordinate

theorem pt_ne_zero (b : Basis (Fin 2) k V) (t : k) : b 0 + t • b 1 ≠ 0 := by
  intro h
  have h1 := congrArg (fun v => b.repr v 0) h
  simp at h1

/-- The point of coordinate `t` in the basis `b`. -/
noncomputable def pt (b : Basis (Fin 2) k V) (t : k) : ℙ k V :=
  mk k (b 0 + t • b 1) (pt_ne_zero b t)

/-- The point at infinity in the basis `b`. -/
noncomputable def far (b : Basis (Fin 2) k V) : ℙ k V := mk k (b 1) (b.ne_zero 1)

theorem pt_injective (b : Basis (Fin 2) k V) : Function.Injective (pt b) := by
  intro s t h
  obtain ⟨a, ha⟩ := (mk_eq_mk_iff' k _ _ _ _).1 h
  have h0 := congrArg (fun v => b.repr v 0) ha
  have h1 := congrArg (fun v => b.repr v 1) ha
  have h2 : a = 1 := by simpa using h0
  have h3 : a * t = s := by simpa using h1
  rw [← h3, h2, one_mul]

theorem pt_ne_far (b : Basis (Fin 2) k V) (t : k) : pt b t ≠ far b := by
  intro h
  obtain ⟨a, ha⟩ := (mk_eq_mk_iff' k _ _ _ _).1 h
  have h0 := congrArg (fun v => b.repr v 0) ha
  simp at h0

/-- Every point is at infinity or has a coordinate. -/
theorem eq_far_or_exists_pt (b : Basis (Fin 2) k V) (x : ℙ k V) : x = far b ∨ ∃ t, x = pt b t := by
  induction x using Projectivization.ind with
  | h v hv =>
    have h := b.sum_repr v
    rw [Fin.sum_univ_two] at h
    by_cases h0 : b.repr v 0 = 0
    · refine .inl ((mk_eq_mk_iff' k _ _ _ _).2 ⟨b.repr v 1, ?_⟩)
      rw [h0, zero_smul, zero_add] at h
      exact h
    · refine .inr ⟨(b.repr v 0)⁻¹ * b.repr v 1, (mk_eq_mk_iff' k _ _ _ _).2 ⟨b.repr v 0, ?_⟩⟩
      rw [smul_add, smul_smul, mul_inv_cancel_left₀ h0]
      exact h

/-- The basis with its two vectors exchanged: the coordinate `t⁻¹`. -/
noncomputable def flip (b : Basis (Fin 2) k V) : Basis (Fin 2) k V := b.reindex (Equiv.swap 0 1)

theorem flip_zero (b : Basis (Fin 2) k V) : flip b 0 = b 1 := by simp [flip]

theorem flip_one (b : Basis (Fin 2) k V) : flip b 1 = b 0 := by simp [flip]

theorem far_flip (b : Basis (Fin 2) k V) : far (flip b) = pt b 0 := by
  simp [far, pt, flip_one]

theorem pt_flip_zero (b : Basis (Fin 2) k V) : pt (flip b) 0 = far b := by
  simp [far, pt, flip_zero]

theorem pt_flip (b : Basis (Fin 2) k V) {t : k} (ht : t ≠ 0) : pt (flip b) t = pt b t⁻¹ := by
  refine (mk_eq_mk_iff' k _ _ _ _).2 ⟨t, ?_⟩
  rw [flip_zero, flip_one, smul_add, smul_smul, mul_inv_cancel₀ ht, one_smul, add_comm]

/-- The basis with its second vector multiplied by `c`. -/
noncomputable def rescale (b : Basis (Fin 2) k V) {c : k} (hc : c ≠ 0) : Basis (Fin 2) k V :=
  b.unitsSMul ![1, Units.mk0 c hc]

theorem pt_rescale (b : Basis (Fin 2) k V) {c : k} (hc : c ≠ 0) (t : k) :
    pt (rescale b hc) t = pt b (t * c) := by
  simp [pt, rescale, Basis.unitsSMul_apply, Units.smul_def, smul_smul]

theorem far_rescale (b : Basis (Fin 2) k V) {c : k} (hc : c ≠ 0) :
    far (rescale b hc) = far b := by
  refine (mk_eq_mk_iff' k _ _ _ _).2 ⟨c, ?_⟩
  simp [rescale, Basis.unitsSMul_apply, Units.smul_def]

/-- In the coordinate given by `b`, the map `g` is `t ↦ ζ t`. -/
structure IsRotation (g : LinearMap.GeneralLinearGroup k V) (b : Basis (Fin 2) k V) (ζ : k) :
    Prop where
  ne_zero : ζ ≠ 0
  smul_pt : ∀ t, g • pt b t = pt b (ζ * t)
  smul_far : g • far b = far b

variable {g : LinearMap.GeneralLinearGroup k V} {b : Basis (Fin 2) k V} {ζ : k}

theorem IsRotation.pow_smul_pt (h : IsRotation g b ζ) (n : ℕ) (t : k) :
    g ^ n • pt b t = pt b (ζ ^ n * t) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', mul_smul, ih, h.smul_pt, pow_succ', mul_assoc]

theorem IsRotation.pow_smul_far (h : IsRotation g b ζ) (n : ℕ) : g ^ n • far b = far b := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', mul_smul, ih, h.smul_far]

theorem IsRotation.pow_eq_one_iff (h : IsRotation g b ζ) (n : ℕ) :
    ζ ^ n = 1 ↔ ∀ x : ℙ k V, g ^ n • x = x := by
  constructor
  · intro h1 x
    obtain rfl | ⟨t, rfl⟩ := eq_far_or_exists_pt b x
    · exact h.pow_smul_far n
    · rw [h.pow_smul_pt, h1, one_mul]
  · intro h1
    have h2 := h1 (pt b 1)
    rw [h.pow_smul_pt, mul_one] at h2
    exact pt_injective b h2

theorem IsRotation.flip (h : IsRotation g b ζ) : IsRotation g (flip b) ζ⁻¹ where
  ne_zero := inv_ne_zero h.ne_zero
  smul_pt t := by
    rcases eq_or_ne t 0 with rfl | ht
    · rw [mul_zero, pt_flip_zero, h.smul_far]
    · rw [pt_flip b ht, h.smul_pt, pt_flip b (mul_ne_zero (inv_ne_zero h.ne_zero) ht), mul_inv,
        inv_inv]
  smul_far := by rw [far_flip, h.smul_pt, mul_zero]

theorem IsRotation.rescale (h : IsRotation g b ζ) {c : k} (hc : c ≠ 0) :
    IsRotation g (rescale b hc) ζ where
  ne_zero := h.ne_zero
  smul_pt t := by rw [pt_rescale, pt_rescale, h.smul_pt, mul_assoc]
  smul_far := by rw [far_rescale, h.smul_far]

end Coordinate

/-! ### Automorphisms of finite order -/

section FiniteOrder

variable [IsAlgClosed k] [CharZero k]

/-- If `g` acts non-trivially on the projective line and a power `g ^ n`, `n > 0`, has two fixed
points, then `g` is `t ↦ ζ t` in some coordinate, with `ζ ≠ 1`. -/
theorem exists_coordinate (hV : finrank k V = 2) (g : LinearMap.GeneralLinearGroup k V)
    (hg : ∃ x : ℙ k V, g • x ≠ x) {n : ℕ} (hn : n ≠ 0) {x y : ℙ k V} (hxy : x ≠ y)
    (hx : g ^ n • x = x) (hy : g ^ n • y = y) : ∃ b ζ, ζ ≠ 1 ∧ IsRotation g b ζ := by
  have : FiniteDimensional k V := FiniteDimensional.of_finrank_pos (by lia)
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := k) (by lia)
  obtain ⟨l, hl⟩ := Module.End.exists_eigenvalue (g : V →ₗ[k] V)
  obtain ⟨v, hv⟩ := hl.exists_hasEigenvector
  have hv0 : v ≠ 0 := hv.2
  have hgv : g • v = l • v := hv.apply_eq_smul
  have hl0 : l ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hgv
    exact hv0 ((smul_eq_zero_iff_eq g).1 hgv)
  obtain ⟨z, hz, hzv⟩ : ∃ z : ℙ k V, g ^ n • z = z ∧ mk k v hv0 ≠ z := by
    by_cases h : mk k v hv0 = x
    · exact ⟨y, hy, h ▸ hxy⟩
    · exact ⟨x, hx, h⟩
  induction z using Projectivization.ind with
  | h u hu =>
  have hi : LinearIndependent k ![v, u] := by
    exact (independent_mk_iff_LinearIndependent hv0 hu).1 ((independent_pair_iff_ne _ _).2 hzv)
  let b := basisOfLinearIndependentOfCardEqFinrank hi (by rw [hV, Fintype.card_fin])
  have hb0 : b 0 = v := by simp [b]
  have hb1 : b 1 = u := by simp [b]
  have h1 := b.sum_repr (g • u)
  rw [Fin.sum_univ_two, hb0, hb1] at h1
  set a := b.repr (g • u) 0
  set m := b.repr (g • u) 1
  have hm0 : m ≠ 0 := by
    intro h
    rw [h, zero_smul, add_zero] at h1
    have h2 : g • (u - (a * l⁻¹) • v) = 0 := by
      rw [smul_sub, smul_comm, hgv, smul_smul, inv_mul_cancel_right₀ hl0, h1, sub_self]
    have h3 := congrArg (fun w => b.repr w 1) ((smul_eq_zero_iff_eq g).1 h2)
    rw [← hb0, ← hb1] at h3
    simp at h3
  have hlm : l ≠ m := by
    intro hlm
    rw [← hlm] at h1
    have h2 : ∀ j : ℕ, g ^ j • u = (j * l ^ (j - 1) * a) • v + l ^ j • u := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        rw [pow_succ', mul_smul, ih, smul_add, smul_comm, hgv, smul_comm g, ← h1, smul_add,
          smul_smul, smul_smul, smul_smul, ← add_assoc, ← add_smul]
        congr 2
        · rcases j with _ | j
          · simp
          · simp only [Nat.add_sub_cancel]
            push_cast
            ring
        · ring
    rw [smul_mk, mk_eq_mk_iff'] at hz
    obtain ⟨c, hc⟩ := hz
    rw [h2] at hc
    have h3 := congrArg (fun w => b.repr w 0) hc
    rw [← hb0, ← hb1] at h3
    have h4 : a = 0 := by simpa [hn, hl0] using h3
    rw [h4, zero_smul, zero_add] at h1
    obtain ⟨x, hx⟩ := hg
    refine hx ?_
    induction x using Projectivization.ind with
    | h w hw =>
      rw [smul_mk, mk_eq_mk_iff']
      refine ⟨l, ?_⟩
      have h5 := b.sum_repr w
      rw [Fin.sum_univ_two, hb0, hb1] at h5
      rw [← h5, smul_add, smul_add, smul_comm g, smul_comm g, hgv, ← h1, smul_comm l, smul_comm l]
  have hml : m - l ≠ 0 := sub_ne_zero.2 hlm.symm
  obtain ⟨w, hwu⟩ : ∃ w, w = u + (a / (m - l)) • v := ⟨_, rfl⟩
  have hw : g • w = m • w := by
    rw [hwu, smul_add, smul_comm g, hgv, ← h1, smul_add, smul_smul, smul_smul, add_right_comm,
      ← add_smul, add_comm]
    congr 2
    field_simp
    ring
  have hi' : LinearIndependent k ![v, w] := by
    rw [LinearIndependent.pair_iff] at hi ⊢
    intro s t hst
    obtain ⟨h2, h3⟩ := hi (s + t * (a / (m - l))) t (by
      rw [← hst, hwu, add_smul, smul_add, smul_smul]
      abel)
    subst h3
    exact ⟨by simpa using h2, rfl⟩
  let c := basisOfLinearIndependentOfCardEqFinrank hi' (by rw [hV, Fintype.card_fin])
  have hc0 : c 0 = v := by simp [c]
  have hc1 : c 1 = w := by simp [c]
  refine ⟨c, m / l, fun h => hlm ((div_eq_one_iff_eq hl0).1 h).symm, div_ne_zero hm0 hl0,
    fun t => ?_, ?_⟩
  · rw [pt, smul_mk, pt, mk_eq_mk_iff']
    refine ⟨l, ?_⟩
    rw [hc0, hc1, smul_add, smul_add, smul_comm g t w, hgv, hw, smul_smul, smul_smul]
    congr 2
    field_simp
  · rw [far, smul_mk, mk_eq_mk_iff']
    exact ⟨m, by rw [hc1, hw]⟩

/-- P. 33: an automorphism `g ≠ 1` of finite order of the projective line has exactly two fixed
points, and the cyclic group that it generates acts freely on the others: a power of `g` which
fixes another point is the identity. -/
@[montpellier "148, 33"]
theorem exists_two_fixed_points (hV : finrank k V = 2) (g : LinearMap.GeneralLinearGroup k V)
    (hg : ∃ x : ℙ k V, g • x ≠ x) {n : ℕ} (hn : n ≠ 0) (h : ∀ x : ℙ k V, g ^ n • x = x) :
    ∃ P Q : ℙ k V, P ≠ Q ∧ (∀ x, g • x = x ↔ x = P ∨ x = Q) ∧
      ∀ (m : ℕ) (x : ℙ k V), x ≠ P → x ≠ Q → g ^ m • x = x → ∀ y : ℙ k V, g ^ m • y = y := by
  obtain ⟨b₀⟩ : Nonempty (Basis (Fin 2) k V) :=
    by
    have : FiniteDimensional k V := FiniteDimensional.of_finrank_pos (by lia)
    exact ⟨finBasisOfFinrankEq k V hV⟩
  obtain ⟨b, ζ, hζ, hb⟩ := exists_coordinate hV g hg hn (pt_ne_far b₀ 0) (h _) (h _)
  refine ⟨pt b 0, far b, pt_ne_far b 0, fun x => ?_, fun m x hP hQ hx => ?_⟩
  · obtain rfl | ⟨t, rfl⟩ := eq_far_or_exists_pt b x
    · simp [hb.smul_far]
    · rw [hb.smul_pt, (pt_injective b).eq_iff, (pt_injective b).eq_iff,
        or_iff_left (pt_ne_far b t)]
      refine ⟨fun h1 => by_contra fun ht => hζ (mul_right_cancel₀ ht (by rw [h1, one_mul])), ?_⟩
      rintro rfl
      exact mul_zero ζ
  · obtain rfl | ⟨t, rfl⟩ := eq_far_or_exists_pt b x
    · exact absurd rfl hQ
    · have ht : t ≠ 0 := fun h0 => hP (h0 ▸ rfl)
      rw [hb.pow_smul_pt, (pt_injective b).eq_iff] at hx
      exact (hb.pow_eq_one_iff m).1 (mul_right_cancel₀ ht (by rw [hx, one_mul]))

end FiniteOrder

/-! ### Five points -/

section FivePoints

/-- The orbits of the multiplication by a primitive `n`-th root of unity in a finite set of non-zero
elements which is stable: the orbit of `t` is `μ_n t`. -/
theorem image_mul_subset {T : Finset k} [DecidableEq k] {ζ : k} (hT : ∀ t ∈ T, ζ * t ∈ T) {n : ℕ}
    (hn : 0 < n) (hζ : IsPrimitiveRoot ζ n) {t : k} (ht : t ∈ T) :
    (Polynomial.nthRootsFinset n (1 : k)).image (· * t) ⊆ T := by
  have h : ∀ i : ℕ, ζ ^ i * t ∈ T := by
    intro i
    induction i with
    | zero => simpa using ht
    | succ i ih => rw [pow_succ', mul_assoc]; exact hT _ ih
  intro s hs
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hs
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨i, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one ((Polynomial.mem_nthRootsFinset hn _).1 hu)
  exact h i

/-- A stable set of `3`, `4` or `5` non-zero elements which contains `1` is `μ_n`, with `n` its
number of elements, or `n = 2` and it has `4` elements. -/
theorem stable_cases {T : Finset k} {ζ : k} (hT : ∀ t ∈ T, ζ * t ∈ T) (h0 : 0 ∉ T) (h1 : 1 ∈ T)
    {n : ℕ} (hn : 2 ≤ n) (hζ : IsPrimitiveRoot ζ n) (h5 : T.card ≤ 5) :
    (n = T.card ∧ ∀ t, t ∈ T ↔ t ^ n = 1) ∨
      (n = 2 ∧ T.card = 4 ∧ ∃ l, l ≠ 0 ∧ l ≠ 1 ∧ ∀ t, t ∈ T ↔ t ^ 2 = 1 ∨ t ^ 2 = l) := by
  classical
  have hn0 : 0 < n := by lia
  set R := Polynomial.nthRootsFinset n (1 : k) with hR
  have hRc : R.card = n := hζ.card_nthRootsFinset
  have hmem : ∀ t, t ∈ R ↔ t ^ n = 1 := fun t => Polynomial.mem_nthRootsFinset hn0 _
  have hc : ∀ t ≠ 0, (R.image (· * t)).card = n := fun t ht => by
    rw [Finset.card_image_of_injective _ (mul_left_injective₀ ht), hRc]
  have hd : ∀ s t, s ≠ 0 → t ∉ R.image (· * s) → Disjoint (R.image (· * s)) (R.image (· * t)) := by
    intro s t hs ht
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨w, hw, h⟩ := Finset.mem_image.1 hx'
    rw [hmem] at hu hw
    have hw0 : w ≠ 0 := by
      rintro rfl
      rw [zero_pow hn0.ne'] at hw
      exact zero_ne_one hw
    refine ht (Finset.mem_image.2 ⟨u / w, (hmem _).2 (by rw [div_pow, hu, hw, div_one]), ?_⟩)
    change w * t = u * s at h
    rw [div_mul_eq_mul_div, ← h, mul_div_cancel_left₀ _ hw0]
  have hR1 : R.image (· * 1) = R := by simp
  have hRT : R ⊆ T := hR1 ▸ image_mul_subset hT hn0 hζ h1
  have hle := Finset.card_le_card hRT
  rw [hRc] at hle
  by_cases h : n = T.card
  · refine .inl ⟨h, fun t => ?_⟩
    rw [← Finset.eq_of_subset_of_card_le hRT (by lia), hmem]
  · obtain ⟨t, ht, htR⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := R) (t := T) (by lia)
    have ht0 : t ≠ 0 := fun h => h0 (h ▸ ht)
    have hd1 : Disjoint R (R.image (· * t)) := by
      have := hd 1 t one_ne_zero (by rwa [hR1])
      rwa [hR1] at this
    have hU : R ∪ R.image (· * t) ⊆ T :=
      Finset.union_subset hRT (image_mul_subset hT hn0 hζ ht)
    have hUc : (R ∪ R.image (· * t)).card = n + n := by
      rw [Finset.card_union_of_disjoint hd1, hRc, hc t ht0]
    have h2 := Finset.card_le_card hU
    obtain rfl : n = 2 := by lia
    have hT4 : T.card = 4 := by
      by_contra h4
      obtain ⟨s, hs, hsU⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (s := R ∪ R.image (· * t)) (t := T) (by lia)
      rw [Finset.mem_union, not_or] at hsU
      have hs0 : s ≠ 0 := fun h => h0 (h ▸ hs)
      have hd2 : Disjoint R (R.image (· * s)) := by
        have := hd 1 s one_ne_zero (by rw [hR1]; exact hsU.1)
        rwa [hR1] at this
      have h6 := Finset.card_le_card (Finset.union_subset hU (image_mul_subset hT hn0 hζ hs))
      rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.2 ⟨hd2, hd t s ht0 hsU.2⟩),
        hUc, hc s hs0] at h6
      lia
    refine .inr ⟨rfl, hT4, t ^ 2, pow_ne_zero 2 ht0, fun h7 => htR ((hmem t).2 h7), fun s => ?_⟩
    rw [← Finset.eq_of_subset_of_card_le hU (by lia), Finset.mem_union, hmem, Finset.mem_image]
    refine or_congr_right ⟨?_, fun h7 => ⟨s / t, (hmem _).2 ?_, div_mul_cancel₀ _ ht0⟩⟩
    · rintro ⟨u, hu, rfl⟩
      rw [hmem] at hu
      rw [mul_pow, hu, one_mul]
    · rw [div_pow, h7, div_self (pow_ne_zero 2 ht0)]

variable [IsAlgClosed k] [CharZero k]

/-- Pp. 33–34: a set `K` of five points of the projective line which is stable under an automorphism
`g ≠ 1`. In a suitable coordinate `g` is `t ↦ ζ t`, where `ζ` is a primitive `ν`-th root of unity;
`ν` is the order of `g`, and there are four cases:

* `ν = 5` and `K` is `μ₅`;
* `ν = 4` and `K` is `μ₄` with one pole;
* `ν = 3` and `K` is `μ₃` with the two poles;
* `ν = 2` and `K` is `{0, ± 1, ± √λ}`, with `λ ≠ 0, 1`.

The pole of the second case is `0`; on p. 33 the sign for it is written over
another and cannot be read for certain, `∞` or `0`; p. 34 has `0` for the case `ν = 2`. The page
takes `g` of maximal order, which is not needed. The first three cases give one system up to
isomorphism. The groups of automorphisms, `𝔻₅`, `ℤ/4` and `𝔻₃`, are not computed. -/
@[montpellier "148, 33–34"]
theorem five_points_classification (hV : finrank k V = 2) (g : LinearMap.GeneralLinearGroup k V)
    (hg : ∃ x : ℙ k V, g • x ≠ x) (K : Finset (ℙ k V)) (hK : K.card = 5)
    (hgK : ∀ x ∈ K, g • x ∈ K) :
    ∃ (b : Basis (Fin 2) k V) (ζ : k) (ν : ℕ), IsRotation g b ζ ∧ IsPrimitiveRoot ζ ν ∧
      ((ν = 5 ∧ ∀ x, x ∈ K ↔ ∃ t, t ^ 5 = 1 ∧ x = pt b t) ∨
        (ν = 4 ∧ ∀ x, x ∈ K ↔ x = pt b 0 ∨ ∃ t, t ^ 4 = 1 ∧ x = pt b t) ∨
        (ν = 3 ∧ ∀ x, x ∈ K ↔ x = far b ∨ x = pt b 0 ∨ ∃ t, t ^ 3 = 1 ∧ x = pt b t) ∨
        (ν = 2 ∧ ∃ l, l ≠ 0 ∧ l ≠ 1 ∧
          ∀ x, x ∈ K ↔ x = pt b 0 ∨ ∃ t, (t ^ 2 = 1 ∨ t ^ 2 = l) ∧ x = pt b t)) := by
  classical
  -- a power of `g` fixes the points of `K`
  let f : K → K := fun x => ⟨g • x.val, hgK _ x.property⟩
  have hf : Function.Injective f := fun x y h =>
    Subtype.ext (MulAction.injective g (congrArg Subtype.val h))
  let τ : Equiv.Perm K := Equiv.ofBijective f (Finite.injective_iff_bijective.1 hf)
  have hτ : ∀ (n : ℕ) (x : K), ((τ ^ n) x).val = g ^ n • x.val := by
    intro n x
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, pow_succ', mul_smul, ← ih]
      rfl
  have hfix : ∀ x ∈ K, g ^ orderOf τ • x = x := fun x hx => by
    rw [← hτ _ ⟨x, hx⟩, pow_orderOf_eq_one]
    rfl
  have hn := (orderOf_pos τ).ne'
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.1 (show 1 < K.card by lia)
  obtain ⟨b, ζ, hζ, hb, hflip⟩ : ∃ b ζ, ζ ≠ 1 ∧ IsRotation g b ζ ∧ (far b ∈ K → pt b 0 ∈ K) := by
    obtain ⟨b, ζ, hζ, hb⟩ := exists_coordinate hV g hg hn hxy (hfix x hx) (hfix y hy)
    by_cases h : far b ∈ K → pt b 0 ∈ K
    · exact ⟨b, ζ, hζ, hb, h⟩
    · exact ⟨flip b, ζ⁻¹, fun h1 => hζ (inv_eq_one.1 h1), hb.flip, fun h1 =>
        absurd (fun _ => far_flip b ▸ h1) h⟩
  -- the points outside the poles
  have hcard : ∀ c : Basis (Fin 2) k V, K.card =
      ((K.preimage (pt c) (pt_injective c).injOn).erase 0).card +
        ((if pt c 0 ∈ K then 1 else 0) + if far c ∈ K then 1 else 0) := by
    intro c
    have h1 : K = ((K.preimage (pt c) (pt_injective c).injOn).erase 0).image (pt c) ∪
        ((if pt c 0 ∈ K then {pt c 0} else ∅) ∪ if far c ∈ K then {far c} else ∅) := by
      ext x
      obtain rfl | ⟨t, rfl⟩ := eq_far_or_exists_pt c x
      · by_cases h2 : far c ∈ K <;> by_cases h3 : pt c 0 ∈ K <;>
          simp [h2, h3, pt_ne_far, (pt_ne_far c 0).symm]
      · rcases eq_or_ne t 0 with rfl | ht
        · by_cases h2 : far c ∈ K <;> by_cases h3 : pt c 0 ∈ K <;>
            simp [h2, h3, pt_ne_far, (pt_injective c).eq_iff]
        · by_cases h2 : far c ∈ K <;> by_cases h3 : pt c 0 ∈ K <;>
            simp [h2, h3, pt_ne_far, (pt_injective c).eq_iff, ht]
    conv_lhs => rw [h1]
    rw [Finset.card_union_of_disjoint, Finset.card_image_of_injective _ (pt_injective c),
      Finset.card_union_of_disjoint]
    · split_ifs <;> simp
    · split_ifs <;> simp [pt_ne_far]
    · rw [Finset.disjoint_left]
      intro x hx
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hx
      have ht0 := (Finset.mem_erase.1 ht).1
      split_ifs <;> simp [pt_ne_far, (pt_injective c).eq_iff, ht0]
  obtain ⟨t₀, ht₀⟩ : ((K.preimage (pt b) (pt_injective b).injOn).erase 0).Nonempty := by
    rw [← Finset.card_pos]
    have := hcard b
    split_ifs at this <;> lia
  obtain ⟨h0, h1⟩ := Finset.mem_erase.1 ht₀
  rw [Finset.mem_preimage] at h1
  -- the coordinate in which this point is `1`
  set c := rescale b h0
  have hc : IsRotation g c ζ := hb.rescale h0
  have hflip' : far c ∈ K → pt c 0 ∈ K := by
    rw [far_rescale, pt_rescale, zero_mul]
    exact hflip
  have hcK := hcard c
  set T := (K.preimage (pt c) (pt_injective c).injOn).erase 0 with hTdef
  have hT : ∀ t, t ∈ T ↔ t ≠ 0 ∧ pt c t ∈ K := fun t => by
    rw [hTdef, Finset.mem_erase, Finset.mem_preimage]
  have hTs : ∀ t ∈ T, ζ * t ∈ T := fun t ht => by
    rw [hT] at ht ⊢
    exact ⟨mul_ne_zero hc.ne_zero ht.1, hc.smul_pt t ▸ hgK _ ht.2⟩
  have hT1 : (1 : k) ∈ T := (hT 1).2 ⟨one_ne_zero, by rwa [pt_rescale, one_mul]⟩
  have hT0 : (0 : k) ∉ T := fun h => ((hT 0).1 h).1 rfl
  have hord : ζ ^ orderOf τ = 1 := by
    have := hfix _ h1
    rw [hb.pow_smul_pt, (pt_injective b).eq_iff] at this
    exact mul_right_cancel₀ h0 (by rw [this, one_mul])
  have hν := IsPrimitiveRoot.orderOf ζ
  have hν0 : 0 < orderOf ζ := orderOf_pos_iff.2 (isOfFinOrder_iff_pow_eq_one.2
    ⟨_, orderOf_pos τ, hord⟩)
  have hν1 : orderOf ζ ≠ 1 := fun h => hζ (orderOf_eq_one_iff.1 h)
  refine ⟨c, ζ, orderOf ζ, hc, hν, ?_⟩
  have hmem : ∀ x, x ∈ K ↔ (x = far c ∧ far c ∈ K) ∨ (x = pt c 0 ∧ pt c 0 ∈ K) ∨
      ∃ t, t ∈ T ∧ x = pt c t := by
    intro x
    constructor
    · intro hx
      obtain rfl | ⟨t, rfl⟩ := eq_far_or_exists_pt c x
      · exact .inl ⟨rfl, hx⟩
      · rcases eq_or_ne t 0 with rfl | ht
        · exact .inr (.inl ⟨rfl, hx⟩)
        · exact .inr (.inr ⟨t, (hT t).2 ⟨ht, hx⟩, rfl⟩)
    · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨t, ht, rfl⟩)
      · exact h
      · exact h
      · exact ((hT t).1 ht).2
  have hcases := stable_cases hTs hT0 hT1 (n := orderOf ζ) (by lia) hν
    (by lia)
  by_cases hf : far c ∈ K
  · have hz := hflip' hf
    rw [ite_eq_left hz, ite_eq_left hf, hK] at hcK
    rcases hcases with ⟨h2, h3⟩ | ⟨-, h2, -⟩
    · have h4 : orderOf ζ = 3 := by lia
      rw [h4] at h3
      refine .inr (.inr (.inl ⟨h4, fun x => ?_⟩))
      rw [hmem]
      simp only [hf, hz, and_true, h3]
    · lia
  · rw [ite_eq_right hf, hK] at hcK
    by_cases hz : pt c 0 ∈ K
    · rw [ite_eq_left hz] at hcK
      rcases hcases with ⟨h2, h3⟩ | ⟨h2, -, l, hl0, hl1, h3⟩
      · have h4 : orderOf ζ = 4 := by lia
        rw [h4] at h3
        refine .inr (.inl ⟨h4, fun x => ?_⟩)
        rw [hmem]
        simp only [hf, hz, and_true, and_false, false_or, h3]
      · refine .inr (.inr (.inr ⟨h2, l, hl0, hl1, fun x => ?_⟩))
        rw [hmem]
        simp only [hf, hz, and_true, and_false, false_or, h3]
    · rw [ite_eq_right hz] at hcK
      rcases hcases with ⟨h2, h3⟩ | ⟨-, h2, -⟩
      · have h4 : orderOf ζ = 5 := by lia
        rw [h4] at h3
        refine .inl ⟨h4, fun x => ?_⟩
        rw [hmem]
        simp only [hf, hz, and_false, false_or, h3]
      · lia

end FivePoints

/-! ### Two remarks on the complex sphere -/

section Complex

open Complex ComplexConjugate

/-- P. 34, on the sentence by which an antiautomorphism `σ` of the sphere which preserves the five
points, being of even order, has a fixed point among them and is therefore of order `2`: this fails
for `σ(z) = ζ / z̄`, which exchanges `0` and `∞`, with `ζ` a primitive fifth root of unity. It
preserves `μ₅`, no point of `μ₅` is fixed, nor any other `z ≠ 0`, and `σ²` is `z ↦ ζ² z`, which is
not the identity. An odd power of `σ` is a real structure, which is what the sequel uses. The
example is ours; the sentence was read on the facsimile. -/
theorem antiautomorphism_fixed_point_fails {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 5) :
    (∀ z : ℂ, z ^ 5 = 1 → (ζ / conj z) ^ 5 = 1) ∧ (∀ z : ℂ, z ≠ 0 → ζ / conj z ≠ z) ∧
      (∀ z : ℂ, z ≠ 0 → ζ / conj (ζ / conj z) = ζ ^ 2 * z) ∧ ζ ^ 2 ≠ 1 := by
  have hn : ‖ζ‖ = 1 := norm_eq_one_of_pow_eq_one hζ.pow_eq_one (by norm_num)
  have h1 : ζ * conj ζ = 1 := by rw [mul_conj, normSq_eq_norm_sq, hn]; norm_num
  have h0 : conj ζ ≠ 0 := right_ne_zero_of_mul_eq_one h1
  refine ⟨fun z hz => ?_, fun z hz h => ?_, fun z hz => ?_, fun h => ?_⟩
  · rw [div_pow, ← map_pow, hz, hζ.pow_eq_one, map_one, div_one]
  · rw [div_eq_iff ((map_ne_zero _).2 hz), mul_conj] at h
    have h2 : normSq z = 1 := by
      have h3 := congrArg norm h
      rwa [hn, norm_real, Real.norm_of_nonneg (normSq_nonneg z), eq_comm] at h3
    rw [h2, ofReal_one] at h
    exact hζ.ne_one (by norm_num) h
  · rw [map_div₀, conj_conj, div_div_eq_mul_div, div_eq_iff h0]
    linear_combination -(ζ * z) * h1
  · exact absurd (hζ.dvd_of_pow_eq_one 2 h) (by norm_num)

end Complex

/-! ### Pages 36 and 38 -/

section Mu

variable {K : Type*} [Field K]

/-- P. 36: the set `I` of the solutions of `z⁴ - μ z² + 1 = 0` is
`{± √(½ (μ ± √(μ² - 4)))} = {± √(μ' ± √(μ'² - 1))}`, with `μ' = μ / 2`. Here `s` is a square root of
`μ² - 4`, and `r`, `r'` are square roots of `½ (μ + s)` and `½ (μ - s)`; the last clause says that
`s / 2` is a square root of `μ'² - 1`, with `½ (μ ± s) = μ' ± s / 2`. -/
@[montpellier "148, 36"]
theorem marked_points_sqrt (h2 : (2 : K) ≠ 0) {μ s r r' : K} (hs : s ^ 2 = μ ^ 2 - 4)
    (hr : r ^ 2 = 1 / 2 * (μ + s)) (hr' : r' ^ 2 = 1 / 2 * (μ - s)) :
    (∀ z, z ^ 4 - μ * z ^ 2 + 1 = 0 ↔ (z = r ∨ z = -r) ∨ (z = r' ∨ z = -r')) ∧
      (s / 2) ^ 2 = (μ / 2) ^ 2 - 1 ∧ 1 / 2 * (μ + s) = μ / 2 + s / 2 ∧
        1 / 2 * (μ - s) = μ / 2 - s / 2 := by
  refine ⟨fun z => ?_, ?_, by ring, by ring⟩
  · rw [← sq_eq_sq_iff_eq_or_eq_neg, ← sq_eq_sq_iff_eq_or_eq_neg, hr, hr',
      ← sub_eq_zero (a := z ^ 2), ← sub_eq_zero (a := z ^ 2) (b := 1 / 2 * (μ - s)), ← mul_eq_zero]
    refine Eq.congr_left ?_
    field_simp
    linear_combination hs
  · field_simp
    linear_combination hs

/-- P. 38, on the multiplicity `ℙ¹` without `0, ± 2, ∞`: at `μ = 0`, that is `η₀ = -ξ₀` with
`ξ₀ η₀ = 1`, the conditions of p. 36 hold, and `0` and the four solutions of `z⁴ - μ z² + 1 = 0` are
five distinct points. The page gives no reason for leaving out `0`; at this value the four points
are the vertices of a square. The remark is ours; the page was read on the facsimile. -/
theorem mu_zero_five_points [IsAlgClosed K] [CharZero K] : ((0 : K) ^ 2 - 4 ≠ 0) ∧
    {z : K | z = 0 ∨ z ^ 4 - 0 * z ^ 2 + 1 = 0}.ncard = 5 := by
  classical
  refine ⟨by norm_num, ?_⟩
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : K) (n := 4) (by norm_num)
  have hw0 : w ≠ 0 := by
    rintro rfl
    norm_num at hw
  have h2 : (w ^ 2) ^ 2 = -1 := by rw [← hw]; ring
  have hi : IsPrimitiveRoot (w ^ 2) 4 := by
    refine .mk_of_lt _ (by norm_num) (by linear_combination ((w ^ 2) ^ 2 - 1) * h2)
      fun l h0 h4 h => ?_
    interval_cases l
    · rw [pow_one] at h
      rw [h] at h2
      norm_num at h2
    · rw [h] at h2
      norm_num at h2
    · have h3 : w ^ 2 = -1 := by linear_combination (w ^ 2) * h2 - h
      rw [h3] at h2
      norm_num at h2
  have h1 : {z : K | z = 0 ∨ z ^ 4 - 0 * z ^ 2 + 1 = 0} =
      ↑(insert 0 ((Polynomial.nthRootsFinset 4 (1 : K)).image (· * w))) := by
    ext z
    rw [Finset.coe_insert, Finset.coe_image, Set.mem_insert_iff]
    refine or_congr_right ⟨fun h => ⟨z / w, ?_, div_mul_cancel₀ _ hw0⟩, ?_⟩
    · rw [Finset.mem_coe, Polynomial.mem_nthRootsFinset (by norm_num), div_pow, hw,
        div_eq_one_iff_eq (by norm_num)]
      linear_combination h
    · rintro ⟨u, hu, rfl⟩
      rw [Finset.mem_coe, Polynomial.mem_nthRootsFinset (by norm_num)] at hu
      change (u * w) ^ 4 - 0 * (u * w) ^ 2 + 1 = 0
      rw [mul_pow, hu, hw]
      ring
  rw [h1, Set.ncard_coe_finset, Finset.card_insert_of_notMem,
    Finset.card_image_of_injective _ (mul_left_injective₀ hw0), hi.card_nthRootsFinset]
  intro h
  obtain ⟨u, hu, h5⟩ := Finset.mem_image.1 h
  rw [Polynomial.mem_nthRootsFinset (by norm_num)] at hu
  rcases mul_eq_zero.1 h5 with rfl | h3
  · norm_num at hu
  · exact hw0 h3

end Mu

end Grothendieck.Folder148
