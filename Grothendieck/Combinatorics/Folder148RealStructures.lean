/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.Combinatorics.Folder148FivePoints
import Mathlib.Analysis.Complex.Polynomial.Basic
import Grothendieck.Attr

/-!
# Folder 148, pages 34 and 35: the real structures of five points on a complex sphere

The page considers the antiautomorphisms `σ` of a complex projective line which leave stable a set
`K` of five points, and distinguishes them by the number of points of `K` fixed by `σ`. Here `σ` is
the map of `ℙ ℂ V` given by a semilinear map `f` for the complex conjugation.

* `antiaut_involutive`: if `σ` fixes a point of `K`, then `σ² = 1`. The page says that `σ` always
  has a fixed point in `K`, which is not so: see `antiautomorphism_fixed_point_fails` and
  `antiautomorphism_order_six`. The existence of the fixed point is a hypothesis here.
* `exists_real_coordinate`: an antiautomorphism with a fixed point and of square `1` is
  `t ↦ t̄` in a coordinate where the fixed point is at infinity.
* `card_fixed`: `K^σ` has `1`, `3` or `5` elements.
* `real_structures` (p. 35): the normal forms, `K` real, `K = {0, 1, ∞, λ, λ̄}`, and
  `K = {∞, i, -i, t, t̄}`, with `λ`, `t` in the Poincaré half plane. The third one is ours: the page
  only says that the real dimension is `2`.
* `contains_five`, `contains_four`, `contains_three` (p. 35): the systems of p. 33 with `𝔻₅`, `ℤ/4`,
  `𝔻₃` have a real structure of the first, third and second kind.

The moduli spaces, and so the dimensions, are not formalised.

## References

* A. Grothendieck, folder 148, pp. 34-35, transcription `transcripts/148/batch-02.fr.tex`. The
  facsimile was read.
-/

@[expose] public section

open Module Projectivization Complex ComplexConjugate
open scoped LinearAlgebra.Projectivization

namespace Grothendieck.Folder148

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-! ### Coordinates -/

/-- A coordinate `s` with `t = u s + v`. -/
theorem exists_affine_basis {k W : Type*} [Field k] [AddCommGroup W] [Module k W]
    (b : Basis (Fin 2) k W) {u : k} (hu : u ≠ 0) (v : k) :
    ∃ b' : Basis (Fin 2) k W, far b' = far b ∧ ∀ s, pt b' s = pt b (u * s + v) := by
  have hli : LinearIndependent k ![b 0 + v • b 1, u • b 1] := by
    rw [LinearIndependent.pair_iff]
    intro x y h
    have h0 := congrArg (fun w => b.repr w 0) h
    have h1 := congrArg (fun w => b.repr w 1) h
    have h0 : x = 0 := by simpa using h0
    have h1 : x * v + y * u = 0 := by simpa using h1
    subst h0
    simp only [zero_mul, zero_add, mul_eq_zero, hu, or_false] at h1
    exact ⟨rfl, h1⟩
  have hc : Fintype.card (Fin 2) = finrank k W := (finrank_eq_card_basis b).symm
  refine ⟨basisOfLinearIndependentOfCardEqFinrank hli hc, ?_, fun s => ?_⟩
  · refine (mk_eq_mk_iff' k _ _ _ _).2 ⟨u, ?_⟩
    simp
  · refine (mk_eq_mk_iff' k _ _ _ _).2 ⟨1, ?_⟩
    simp [add_smul, mul_smul, add_assoc, add_comm, smul_comm s u]

/-- A coordinate with three given values `∞`, `0`, `1`. -/
theorem exists_basis_three {k W : Type*} [Field k] [AddCommGroup W] [Module k W]
    (hW : finrank k W = 2) {x y z : ℙ k W} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ∃ b : Basis (Fin 2) k W, far b = x ∧ pt b 0 = y ∧ pt b 1 = z := by
  have hli : LinearIndependent k ![y.rep, x.rep] := by
    rw [LinearIndependent.pair_iff' y.rep_ne_zero]
    intro a h
    refine hxy ?_
    rw [← x.mk_rep, ← y.mk_rep]
    exact (mk_eq_mk_iff' k _ _ _ _).2 ⟨a, h⟩
  let b := basisOfLinearIndependentOfCardEqFinrank hli (by simp [hW])
  have h1 : far b = x := by
    conv_rhs => rw [← x.mk_rep]
    exact (mk_eq_mk_iff' k _ _ _ _).2 ⟨1, by simp [b]⟩
  have h0 : pt b 0 = y := by
    conv_rhs => rw [← y.mk_rep]
    exact (mk_eq_mk_iff' k _ _ _ _).2 ⟨1, by simp [b]⟩
  obtain h | ⟨t, rfl⟩ := eq_far_or_exists_pt b z
  · exact absurd (h1.symm.trans h.symm) hxz
  have ht : t ≠ 0 := by rintro rfl; exact hyz h0.symm
  obtain ⟨b', h2, h3⟩ := exists_affine_basis b ht 0
  exact ⟨b', h2.trans h1, by rw [h3, mul_zero, add_zero, h0], by rw [h3, mul_one, add_zero]⟩

/-! ### Antiautomorphisms with a fixed point -/

variable (f : V →ₛₗ[starRingEnd ℂ] V) (hf : Function.Injective f)

/-- An antiautomorphism which fixes `∞` is `t ↦ α t̄ + β`. -/
theorem affine_form (b : Basis (Fin 2) ℂ V) (hP : map f hf (far b) = far b) :
    ∃ α β : ℂ, α ≠ 0 ∧ ∀ t, map f hf (pt b t) = pt b (α * conj t + β) := by
  obtain ⟨a, ha⟩ := (mk_eq_mk_iff' ℂ _ _ _ _).1 hP
  have h := b.sum_repr (f (b 0))
  rw [Fin.sum_univ_two] at h
  set p := b.repr (f (b 0)) 0
  set q := b.repr (f (b 0)) 1
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [zero_smul] at ha
    exact b.ne_zero 1 (hf (by rw [← ha, map_zero]))
  have hp : p ≠ 0 := by
    intro hp
    rw [hp, zero_smul, zero_add] at h
    have h1 : f (b 0 + (-conj (q / a)) • b 1) = 0 := by
      rw [map_add, f.map_smulₛₗ, ← ha, ← h, map_neg, conj_conj, smul_smul, ← add_smul]
      rw [neg_mul, div_mul_cancel₀ _ ha0, add_neg_cancel, zero_smul]
    exact pt_ne_zero b _ (hf (by rw [h1, map_zero]))
  refine ⟨a / p, q / p, div_ne_zero ha0 hp, fun t => ?_⟩
  refine (mk_eq_mk_iff' ℂ _ _ _ _).2 ⟨p, ?_⟩
  rw [map_add, f.map_smulₛₗ, ← ha, ← h, smul_add, smul_smul, smul_smul, add_assoc, ← add_smul]
  congr 2
  field_simp
  ring

/-- P. 34: an antiautomorphism with a fixed point and which leaves stable a finite set with at least
three points, one of them fixed, has square `1`. -/
@[montpellier "148, 34"]
theorem antiaut_involutive (hV : finrank ℂ V = 2) {K : Finset (ℙ ℂ V)} (hK : 3 ≤ K.card)
    (hs : ∀ x ∈ K, map f hf x ∈ K) {P : ℙ ℂ V} (hPK : P ∈ K) (hP : map f hf P = P) (x : ℙ ℂ V) :
    map f hf (map f hf x) = x := by
  classical
  obtain ⟨y, hy, hyP⟩ := K.exists_mem_ne (by lia) P
  obtain ⟨z, hz, hzP⟩ := (K.erase y).exists_mem_ne (by rw [Finset.card_erase_of_mem hy]; lia) P
  rw [Finset.mem_erase] at hz
  obtain ⟨b, rfl, rfl, rfl⟩ := exists_basis_three hV hyP.symm hzP.symm hz.1.symm
  obtain ⟨α, β, hα, h⟩ := affine_form f hf b hP
  let S : Finset ℂ := K.preimage (pt b) (pt_injective b).injOn
  have hS : ∀ t, t ∈ S ↔ pt b t ∈ K := fun t => Finset.mem_preimage
  let τ : ℂ → ℂ := fun t => α * conj t + β
  have hτi : Function.Injective τ := fun s t e =>
    (starRingEnd ℂ).injective (mul_left_cancel₀ hα (add_right_cancel e))
  have hτ : S.image τ = S := by
    refine Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 fun t ht => ?_)
      (Finset.card_image_of_injective _ hτi).ge
    rw [hS] at ht ⊢
    exact h t ▸ hs _ ht
  have hsum : ∀ g : ℂ → ℂ, ∑ t ∈ S, g (τ t) = ∑ t ∈ S, g t := fun g => by
    conv_rhs => rw [← hτ, Finset.sum_image hτi.injOn]
  have h0 : (0 : ℂ) ∈ S := (hS 0).2 hy
  have h1 : (1 : ℂ) ∈ S := (hS 1).2 hz.2
  have hα1 : ‖α‖ = 1 := by
    let N : ℝ := ∑ s ∈ S, ∑ t ∈ S, ‖s - t‖
    have hN : 0 < N := by
      have e0 : ∀ s ∈ S, 0 ≤ ∑ t ∈ S, ‖s - t‖ := fun s _ =>
        Finset.sum_nonneg fun t _ => norm_nonneg _
      refine lt_of_lt_of_le ?_ (Finset.single_le_sum e0 h0)
      refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun t _ => norm_nonneg (0 - t)) h1)
      simp
    have e : N = ‖α‖ * N := by
      have e1 : N = ∑ s ∈ S, ∑ t ∈ S, ‖τ s - τ t‖ := by
        conv_lhs => simp only [N]; rw [← hτ]
        rw [Finset.sum_image hτi.injOn]
        exact Finset.sum_congr rfl fun s _ => Finset.sum_image hτi.injOn
      refine e1.trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [show τ s - τ t = α * conj (s - t) by simp only [τ, map_sub]; ring, norm_mul,
        norm_conj]
    exact mul_right_cancel₀ hN.ne' (e.symm.trans (one_mul N).symm)
  have hα2 : α * conj α = 1 := by rw [mul_conj, normSq_eq_norm_sq, hα1]; norm_num
  have e : ∀ t, τ (τ t) = t + (α * conj β + β) := fun t => by
    simp only [τ, map_add, map_mul, conj_conj]
    linear_combination t * hα2
  have hc : α * conj β + β = 0 := by
    have e1 := (hsum fun t => τ t).trans (hsum fun t => t)
    simp only [e, Finset.sum_add_distrib] at e1
    rw [← Finset.sum_add_distrib, Finset.sum_const, add_eq_left, nsmul_eq_mul, mul_eq_zero,
      Nat.cast_eq_zero, Finset.card_eq_zero] at e1
    exact e1.resolve_left (Finset.ne_empty_of_mem h0)
  obtain rfl | ⟨t, rfl⟩ := eq_far_or_exists_pt b x
  · rw [hP, hP]
  · rw [h, h]
    exact congrArg (pt b) ((e t).trans (by rw [hc, add_zero]))

/-- An antiautomorphism `σ` with `σ² = 1` and a fixed point is `t ↦ t̄` in a coordinate where the
fixed point is at infinity: `σ` is « a real structure » (p. 34). -/
@[montpellier "148, 34"]
theorem exists_real_coordinate (hV : finrank ℂ V = 2) (h2 : ∀ x, map f hf (map f hf x) = x)
    {P : ℙ ℂ V} (hP : map f hf P = P) :
    ∃ b : Basis (Fin 2) ℂ V, far b = P ∧ ∀ t, map f hf (pt b t) = pt b (conj t) := by
  obtain ⟨b, rfl⟩ : ∃ b : Basis (Fin 2) ℂ V, far b = P := by
    have : FiniteDimensional ℂ V := FiniteDimensional.of_finrank_pos (by lia)
    let c := finBasisOfFinrankEq ℂ V hV
    by_cases h : far c = P
    · exact ⟨c, h⟩
    by_cases h' : pt c 0 = P
    · exact ⟨flip c, (far_flip c).trans h'⟩
    obtain ⟨b, h1, -, -⟩ := exists_basis_three hV (Ne.symm h) (Ne.symm h') (pt_ne_far c 0).symm
    exact ⟨b, h1⟩
  obtain ⟨α, β, hα, h⟩ := affine_form f hf b hP
  have e : ∀ t, α * conj (α * conj t + β) + β = t := fun t => pt_injective b (by rw [← h, ← h, h2])
  have e0 : α * conj β + β = 0 := by simpa using e 0
  have e1 : α * conj α = 1 := by
    have := e 1
    simp only [map_one, mul_one, map_add] at this
    linear_combination this - e0
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq α (n := 2) (by norm_num)
  have hu0 : u ≠ 0 := by rintro rfl; exact hα (by rw [← hu]; norm_num)
  have hu1 : α * conj u = u := by
    have e2 : (u * conj u) ^ 2 = 1 := by
      rw [mul_pow, ← map_pow, hu, e1]
    have e3 : u * conj u = 1 := by
      rw [mul_conj] at e2 ⊢
      have e4 : normSq u ^ 2 = 1 := by exact_mod_cast e2
      have e5 := (pow_eq_one_iff_of_nonneg (normSq_nonneg u) two_ne_zero).1 e4
      rw [e5, ofReal_one]
    rw [← hu]
    linear_combination u * e3
  obtain ⟨b', h3, h4⟩ := exists_affine_basis b hu0 (β / 2)
  refine ⟨b', h3, fun t => ?_⟩
  rw [h4, h4, h]
  congr 1
  simp only [map_add, map_mul, map_div₀, map_ofNat]
  linear_combination conj t * hu1 + e0 / 2

/-- P. 34: an involution of a set of five points fixes `1`, `3` or `5` of them. -/
@[montpellier "148, 34"]
theorem card_fixed {X : Type*} [DecidableEq X] {K : Finset X} (hK : K.card = 5) {s : X → X}
    (hs : ∀ x ∈ K, s x ∈ K) (h2 : ∀ x ∈ K, s (s x) = x) :
    (K.filter fun x => s x = x).card = 1 ∨ (K.filter fun x => s x = x).card = 3 ∨
      (K.filter fun x => s x = x).card = 5 := by
  have h : ((K.filter fun x => ¬s x = x).card : ZMod 2) = 0 := by
    have : ∑ _x ∈ K.filter fun x => ¬s x = x, (1 : ZMod 2) = 0 :=
      Finset.sum_involution (fun x _ => s x) (fun _ _ => by decide)
        (fun x hx _ => (Finset.mem_filter.1 hx).2)
        (fun x hx => by
          rw [Finset.mem_filter] at hx ⊢
          exact ⟨hs x hx.1, fun e => hx.2 ((h2 x hx.1 ▸ e).symm)⟩)
        (fun x hx => h2 x (Finset.mem_filter.1 hx).1)
    simpa using this
  rw [ZMod.natCast_eq_zero_iff] at h
  have := K.card_filter_add_card_filter_not (fun x => s x = x)
  lia

/-! ### The three kinds of real structures (p. 35) -/

/-- Two numbers which are not real and are exchanged or fixed by the conjugation are conjugate. -/
theorem conj_pair {S : Finset ℂ} (hS : S.card = 2) (h : ∀ t ∈ S, conj t ∈ S)
    (h' : ∀ t ∈ S, conj t ≠ t) : ∃ t : ℂ, 0 < t.im ∧ S = {t, conj t} := by
  classical
  have key : ∀ t ∈ S, S = {t, conj t} := fun t ht => by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]
      exact ⟨ht, h t ht⟩
    · rw [hS, Finset.card_pair (h' t ht).symm]
  obtain ⟨t, ht⟩ : S.Nonempty := Finset.card_pos.1 (by lia)
  have h0 : t.im ≠ 0 := fun e => h' t ht (conj_eq_iff_im.2 e)
  rcases h0.lt_or_gt with h1 | h1
  · refine ⟨conj t, by rw [conj_im]; linarith, ?_⟩
    rw [conj_conj, Finset.pair_comm]
    exact key t ht
  · exact ⟨t, h1, key t ht⟩

/-- P. 35: let `K` be a set of five points of a complex projective line, stable by an
antiautomorphism `σ` which fixes a point of `K`. Then, in a suitable coordinate, `σ` is the complex
conjugation and one of the following holds:
(a) all the points of `K` are fixed, and `K = {∞, 0, 1, x, y}` with `x`, `y` real;
(b) three of them are fixed, and `K = {∞, 0, 1, λ, λ̄}` with `λ` in the Poincaré half plane;
(c) one of them is fixed, and `K = {∞, i, -i, t, t̄}` with `t` in the Poincaré half plane.
The page takes the existence of the fixed point for granted (p. 34). The form given in (c) is
ours. -/
@[montpellier "148, 35"]
theorem real_structures (hV : finrank ℂ V = 2) {K : Finset (ℙ ℂ V)} (hK : K.card = 5)
    (hs : ∀ x ∈ K, map f hf x ∈ K) {P : ℙ ℂ V} (hPK : P ∈ K) (hP : map f hf P = P) :
    ∃ b : Basis (Fin 2) ℂ V, map f hf (far b) = far b ∧
      (∀ t, map f hf (pt b t) = pt b (conj t)) ∧
      ((∃ x y : ℝ, x ≠ y ∧ x ≠ 0 ∧ x ≠ 1 ∧ y ≠ 0 ∧ y ≠ 1 ∧
          (K : Set (ℙ ℂ V)) = {far b, pt b 0, pt b 1, pt b x, pt b y}) ∨
        (∃ l : ℂ, 0 < l.im ∧
          (K : Set (ℙ ℂ V)) = {far b, pt b 0, pt b 1, pt b l, pt b (conj l)}) ∨
        ∃ t : ℂ, 0 < t.im ∧ t ≠ I ∧
          (K : Set (ℙ ℂ V)) = {far b, pt b I, pt b (-I), pt b t, pt b (conj t)}) := by
  classical
  have h2 := antiaut_involutive f hf hV (by lia) hs hPK hP
  -- the finite part of `K` in a coordinate
  have hfin : ∀ b : Basis (Fin 2) ℂ V, far b ∈ K → ∃ S : Finset ℂ, S.card = 4 ∧
      (∀ t, t ∈ S ↔ pt b t ∈ K) ∧ (K : Set (ℙ ℂ V)) = insert (far b) (pt b '' S) := by
    intro b hb
    refine ⟨K.preimage (pt b) (pt_injective b).injOn, ?_, fun t => Finset.mem_preimage, ?_⟩
    · have h1 : (K.preimage (pt b) (pt_injective b).injOn).image (pt b) = K.erase (far b) := by
        ext x
        rw [Finset.mem_image, Finset.mem_erase]
        constructor
        · rintro ⟨t, ht, rfl⟩
          exact ⟨pt_ne_far b t, Finset.mem_preimage.1 ht⟩
        · rintro ⟨h1, h3⟩
          obtain ⟨t, rfl⟩ := (eq_far_or_exists_pt b x).resolve_left h1
          exact ⟨t, Finset.mem_preimage.2 h3, rfl⟩
      rw [← Finset.card_image_of_injective _ (pt_injective b), h1, Finset.card_erase_of_mem hb, hK]
    · ext x
      rw [Set.mem_insert_iff, Finset.coe_preimage, Set.image_preimage_eq_inter_range]
      constructor
      · intro hx
        rcases eq_far_or_exists_pt b x with h | ⟨t, rfl⟩
        exacts [.inl h, .inr ⟨hx, t, rfl⟩]
      · rintro (rfl | h)
        exacts [hb, h.1]
  -- the coordinate when three points are fixed
  have h3 : ∀ y ∈ K, ∀ z ∈ K, P ≠ y → P ≠ z → y ≠ z → map f hf y = y → map f hf z = z →
      ∃ b : Basis (Fin 2) ℂ V, far b = P ∧ (∀ t, map f hf (pt b t) = pt b (conj t)) ∧
        pt b 0 = y ∧ pt b 1 = z := by
    intro y hy z hz e1 e2 e3 e4 e5
    obtain ⟨b, rfl, rfl, rfl⟩ := exists_basis_three hV e1 e2 e3
    obtain ⟨α, β, -, h⟩ := affine_form f hf b hP
    have h0 : β = 0 := by simpa using pt_injective b ((h 0).symm.trans e4)
    have h1 : α = 1 := by simpa [h0] using pt_injective b ((h 1).symm.trans e5)
    exact ⟨b, rfl, fun t => by rw [h, h0, h1, one_mul, add_zero], rfl, rfl⟩
  have hPf : P ∈ K.filter fun x => map f hf x = x := Finset.mem_filter.2 ⟨hPK, hP⟩
  by_cases hc : (K.filter fun x => map f hf x = x).card = 1
  · -- one fixed point
    obtain ⟨b, rfl, h⟩ := exists_real_coordinate f hf hV h2 hP
    obtain ⟨S, hS4, hS, -⟩ := hfin b hPK
    have hr : ∀ t ∈ S, conj t ∈ S ∧ conj t ≠ t := fun t ht => by
      refine ⟨(hS _).2 (h t ▸ hs _ ((hS t).1 ht)), fun e => pt_ne_far b t ?_⟩
      exact Finset.card_le_one.1 hc.le _
        (Finset.mem_filter.2 ⟨(hS t).1 ht, by rw [h, e]⟩) _ hPf
    obtain ⟨s, hsS, hs0⟩ : ∃ s ∈ S, 0 < s.im := by
      obtain ⟨s, h0⟩ : S.Nonempty := Finset.card_pos.1 (by lia)
      have h1 : s.im ≠ 0 := fun e => (hr s h0).2 (conj_eq_iff_im.2 e)
      rcases h1.lt_or_gt with h1 | h1
      exacts [⟨_, (hr s h0).1, by rw [conj_im]; linarith⟩, ⟨s, h0, h1⟩]
    obtain ⟨b', hb1, hb2⟩ := exists_affine_basis b (ofReal_ne_zero.2 hs0.ne') (s.re : ℂ)
    have h' : ∀ t, map f hf (pt b' t) = pt b' (conj t) := fun t => by
      rw [hb2, hb2, h]
      simp
    have hI : pt b' I = pt b s := by
      rw [hb2]
      congr 1
      rw [add_comm]
      exact re_add_im s
    obtain ⟨T, hT4, hT, hTK⟩ := hfin b' (hb1 ▸ hPK)
    have hTr : ∀ t ∈ T, conj t ∈ T ∧ conj t ≠ t := fun t ht => by
      refine ⟨(hT _).2 (h' t ▸ hs _ ((hT t).1 ht)), fun e => pt_ne_far b' t ?_⟩
      exact Finset.card_le_one.1 hc.le _
        (Finset.mem_filter.2 ⟨(hT t).1 ht, by rw [h', e]⟩) _ (hb1 ▸ hPf)
    have hIT : I ∈ T := (hT I).2 (hI ▸ (hS s).1 hsS)
    have hIT' : -I ∈ T := conj_I ▸ (hTr I hIT).1
    have hne : I ≠ -I := by rw [← conj_I]; exact (hTr I hIT).2.symm
    have hsub : {I, -I} ⊆ T :=
      Finset.insert_subset_iff.2 ⟨hIT, Finset.singleton_subset_iff.2 hIT'⟩
    obtain ⟨t, ht, e⟩ := conj_pair (S := T \ {I, -I})
      (by rw [Finset.card_sdiff_of_subset hsub, Finset.card_pair hne, hT4])
      (fun t ht => by
        rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at ht ⊢
        refine ⟨(hTr t ht.1).1, ?_⟩
        rintro (e | e)
        · exact ht.2 (.inr (by rw [← conj_conj t, e, conj_I]))
        · exact ht.2 (.inl (by rw [← conj_conj t, e, map_neg, conj_I, neg_neg])))
      fun t ht => (hTr t (Finset.mem_sdiff.1 ht).1).2
    refine ⟨b', by rw [hb1, hP], h', .inr (.inr ⟨t, ht, ?_, ?_⟩)⟩
    · rintro rfl
      have : I ∈ T \ {I, -I} := e ▸ Finset.mem_insert_self _ _
      exact (Finset.mem_sdiff.1 this).2 (Finset.mem_insert_self _ _)
    · have : T = {I, -I, t, conj t} := by
        rw [← Finset.union_sdiff_of_subset hsub, e, Finset.insert_union, ← Finset.insert_eq]
      rw [hTK, this]
      simp [Set.image_insert_eq]
  · -- at least three fixed points
    have hc3 := card_fixed hK hs fun x _ => h2 x
    obtain ⟨y, hy, hyP⟩ := Finset.exists_mem_ne (s := K.filter fun x => map f hf x = x)
      (by lia) P
    obtain ⟨z, hz, hzP⟩ := Finset.exists_mem_ne (s := (K.filter fun x => map f hf x = x).erase y)
      (by rw [Finset.card_erase_of_mem hy]; lia) P
    rw [Finset.mem_erase] at hz
    have hy' := Finset.mem_filter.1 hy
    have hz' := Finset.mem_filter.1 hz.2
    obtain ⟨b, rfl, h, rfl, rfl⟩ := h3 y hy'.1 z hz'.1 hyP.symm hzP.symm hz.1.symm hy'.2 hz'.2
    obtain ⟨S, hS4, hS, hSK⟩ := hfin b hPK
    have h0S : (0 : ℂ) ∈ S := (hS 0).2 hy'.1
    have h1S : (1 : ℂ) ∈ S := (hS 1).2 hz'.1
    have hsub : {(0 : ℂ), 1} ⊆ S :=
      Finset.insert_subset_iff.2 ⟨h0S, Finset.singleton_subset_iff.2 h1S⟩
    have hR : (S \ {(0 : ℂ), 1}).card = 2 := by
      rw [Finset.card_sdiff_of_subset hsub, Finset.card_pair zero_ne_one, hS4]
    have hSR : ∀ s t : ℂ, S \ {(0 : ℂ), 1} = {s, t} →
        (K : Set (ℙ ℂ V)) = {far b, pt b 0, pt b 1, pt b s, pt b t} := by
      intro s t e
      have : S = {0, 1, s, t} := by
        rw [← Finset.union_sdiff_of_subset hsub, e, Finset.insert_union, ← Finset.insert_eq]
      rw [hSK, this]
      simp [Set.image_insert_eq]
    have hSc : ∀ t ∈ S \ {(0 : ℂ), 1}, conj t ∈ S \ {(0 : ℂ), 1} := fun t ht => by
      rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at ht ⊢
      refine ⟨(hS _).2 (h t ▸ hs _ ((hS t).1 ht.1)), ?_⟩
      rintro (e | e)
      · exact ht.2 (.inl (by rw [← conj_conj t, e, map_zero]))
      · exact ht.2 (.inr (by rw [← conj_conj t, e, map_one]))
    refine ⟨b, hP, h, ?_⟩
    by_cases hreal : ∀ t ∈ S \ {(0 : ℂ), 1}, conj t ≠ t
    · obtain ⟨l, hl, e⟩ := conj_pair hR hSc hreal
      exact .inr (.inl ⟨l, hl, hSR _ _ e⟩)
    · push Not at hreal
      obtain ⟨s, hs1, hs2⟩ := hreal
      obtain ⟨t, ht1, hts⟩ := Finset.exists_mem_ne (s := S \ {(0 : ℂ), 1}) (by lia) s
      have e : S \ {(0 : ℂ), 1} = {s, t} := by
        refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
        · rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]
          exact ⟨hs1, ht1⟩
        · rw [hR, Finset.card_pair hts.symm]
      have ht2 : conj t = t := by
        have h5 := hSc t ht1
        rw [e, Finset.mem_insert, Finset.mem_singleton] at h5
        refine h5.resolve_left fun h6 => hts ?_
        rw [← conj_conj t, h6, hs2]
      obtain ⟨x, rfl⟩ := conj_eq_iff_real.1 hs2
      obtain ⟨y, rfl⟩ := conj_eq_iff_real.1 ht2
      rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hs1 ht1
      exact .inl ⟨x, y, fun h => hts (by rw [h]), fun h => hs1.2.1 (by rw [h, ofReal_zero]),
        fun h => hs1.2.2 (by rw [h, ofReal_one]), fun h => ht1.2.1 (by rw [h, ofReal_zero]),
        fun h => ht1.2.2 (by rw [h, ofReal_one]), hSR _ _ e⟩

/-! ### The special systems (p. 35) -/

/-- P. 35, a): the pentagonal system `μ₅` has the real structure `z ↦ 1 / z̄`, which fixes all its
points. -/
@[montpellier "148, 35"]
theorem contains_five {z : ℂ} (hz : z ^ 5 = 1) : 1 / conj z = z := by
  have hn : ‖z‖ = 1 := norm_eq_one_of_pow_eq_one hz (by norm_num)
  have h1 : z * conj z = 1 := by rw [mul_conj, normSq_eq_norm_sq, hn]; norm_num
  exact (eq_div_of_mul_eq (right_ne_zero_of_mul_eq_one h1) h1).symm

/-- P. 35, b): for the bitetrahedral system `μ₃ ∪ {0, ∞}`, the conjugation fixes `0`, `∞` and `1`,
and exchanges the two other cubic roots of unity. -/
@[montpellier "148, 35"]
theorem contains_three {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3) :
    conj (0 : ℂ) = 0 ∧ conj (1 : ℂ) = 1 ∧ conj ζ = ζ ^ 2 ∧ conj (ζ ^ 2) = ζ ∧ conj ζ ≠ ζ := by
  have hn : ‖ζ‖ = 1 := norm_eq_one_of_pow_eq_one hζ.pow_eq_one (by norm_num)
  have h1 : ζ * conj ζ = 1 := by rw [mul_conj, normSq_eq_norm_sq, hn]; norm_num
  have h2 : conj ζ = ζ ^ 2 := mul_left_cancel₀ (hζ.ne_zero (by norm_num))
    (h1.trans (by rw [← pow_succ', hζ.pow_eq_one]))
  refine ⟨map_zero _, map_one _, h2, by rw [← h2, conj_conj], fun h => ?_⟩
  refine hζ.ne_one (by norm_num) (mul_left_cancel₀ (hζ.ne_zero (by norm_num)) ?_)
  rw [mul_one, ← sq, ← h2, h]

/-- P. 35, c): the pyramidal system `μ₄ ∪ {0}` has the real structure `z ↦ i z̄`, for which `0` is
the only fixed point. -/
@[montpellier "148, 35"]
theorem contains_four : (∀ z : ℂ, I * conj (I * conj z) = z) ∧
    (∀ z : ℂ, z ^ 4 = 1 → (I * conj z) ^ 4 = 1 ∧ I * conj z ≠ z) := by
  refine ⟨fun z => ?_, fun z hz => ⟨?_, fun h => ?_⟩⟩
  · rw [map_mul, conj_conj, conj_I]
    linear_combination -z * I_mul_I
  · rw [mul_pow, ← map_pow, hz, I_pow_four, map_one, one_mul]
  · have hn : ‖z‖ = 1 := norm_eq_one_of_pow_eq_one hz (by norm_num)
    have h1 : z * conj z = 1 := by rw [mul_conj, normSq_eq_norm_sq, hn]; norm_num
    have h2 : z ^ 2 = I := by linear_combination -z * h + I * h1
    have h3 : z ^ 4 = -1 := by
      rw [show z ^ 4 = (z ^ 2) ^ 2 by ring, h2, I_sq]
    rw [hz] at h3
    norm_num at h3

/-- On the sentence of p. 34 by which `σ` has a fixed point in `K` because its order is even: the
two other possible permutations are a `5`-cycle, for which see `antiautomorphism_fixed_point_fails`,
and the product of a transposition and a `3`-cycle, given by `σ(z) = j / z̄` on `μ₃ ∪ {0, ∞}`. No
point of the sphere is fixed, and `σ²` is `z ↦ j² z`. The example is ours. -/
theorem antiautomorphism_order_six {j : ℂ} (hj : IsPrimitiveRoot j 3) :
    (∀ z : ℂ, z ^ 3 = 1 → (j / conj z) ^ 3 = 1) ∧ (∀ z : ℂ, z ≠ 0 → j / conj z ≠ z) ∧
      (∀ z : ℂ, z ≠ 0 → j / conj (j / conj z) = j ^ 2 * z) ∧ j ^ 2 ≠ 1 := by
  have hn : ‖j‖ = 1 := norm_eq_one_of_pow_eq_one hj.pow_eq_one (by norm_num)
  have h1 : j * conj j = 1 := by rw [mul_conj, normSq_eq_norm_sq, hn]; norm_num
  have h0 : conj j ≠ 0 := right_ne_zero_of_mul_eq_one h1
  refine ⟨fun z hz => ?_, fun z hz h => ?_, fun z hz => ?_, fun h => ?_⟩
  · rw [div_pow, ← map_pow, hz, hj.pow_eq_one, map_one, div_one]
  · rw [div_eq_iff ((map_ne_zero _).2 hz), mul_conj] at h
    have h2 : normSq z = 1 := by
      have h3 := congrArg norm h
      rwa [hn, norm_real, Real.norm_of_nonneg (normSq_nonneg z), eq_comm] at h3
    rw [h2, ofReal_one] at h
    exact hj.ne_one (by norm_num) h
  · rw [map_div₀, conj_conj, div_div_eq_mul_div, div_eq_iff h0]
    linear_combination -(j * z) * h1
  · exact absurd (hj.dvd_of_pow_eq_one 2 h) (by norm_num)

end Grothendieck.Folder148
