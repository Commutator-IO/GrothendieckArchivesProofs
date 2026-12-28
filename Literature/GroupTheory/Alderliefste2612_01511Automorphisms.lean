/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Literature.GroupTheory.Alderliefste2612_01511Theorem2

/-!
# Alderliefste, hexagon:2612.01511, Theorem 2: the group of the strict automorphisms

The source, the notations and what is not checked are in `Alderliefste2612_01511Main`.
This file constructs the automorphisms.

## Main results

* `exists_displacement`: for a unit `μ` of `A` there is `t` with `24 t = 1 - μ²`.
* `exists_hom_isStrict`: for all `r`, `k` and `24 t = 1 - (1 + 2 k)²` the endomorphism
  `Int(e₀^r) ∘ s` exists.
* `isStrict_comp`: the law `(r, μ)(s, ν) = (r + μ s, μ ν)`.
* `IsStrict.isSigned`: these endomorphisms satisfy the conditions of § 1 of the paper.
-/

@[expose] public section

namespace Literature.Alderliefste2612_01511

/-! ### Units of the ring of exponents -/

section Units

variable {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [CompactSpace A]
  [T2Space A]

/-- Every element of `A` is an integer modulo `m`. -/
lemma exists_intCast_add (hA : DenseRange (Int.cast : ℤ → A)) (m : ℕ) (hm : m ≠ 0) (a : A) :
    ∃ r < m, ∃ b : A, a = r + m * b := by
  have h1 : IsClosed (⋃ r ∈ Finset.range m, Set.range fun b : A => (r : A) + m * b) :=
    isClosed_biUnion_finset fun r _ => (isCompact_range (by fun_prop)).isClosed
  have h2 : a ∈ ⋃ r ∈ Finset.range m, Set.range fun b : A => (r : A) + m * b := by
    refine (closure_minimal ?_ h1) (hA a)
    rintro _ ⟨n, rfl⟩
    have h3 : (0 : ℤ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
    refine Set.mem_biUnion (x := (n % m).toNat) ?_ ⟨((n / m : ℤ) : A), ?_⟩
    · have := Int.emod_lt_of_pos n h3
      have := Int.emod_nonneg n h3.ne'
      simp only [Finset.coe_range, Set.mem_Iio]
      omega
    · have h4 : (((n % m).toNat : ℤ) : A) = ((n % m : ℤ) : A) := by
        rw [Int.toNat_of_nonneg (Int.emod_nonneg n h3.ne')]
      rw [Int.cast_natCast] at h4
      simp only [h4]
      exact_mod_cast congr_arg (Int.cast : ℤ → A) (Int.emod_add_mul_ediv n m)
  simp only [Set.mem_iUnion, Finset.mem_range] at h2
  obtain ⟨r, hr, b, hb⟩ := h2
  exact ⟨r, hr, b, hb.symm⟩

/-- A unit is odd: `μ = 1 + 2 k`. -/
lemma exists_odd (hA : DenseRange (Int.cast : ℤ → A)) (μ : Aˣ) : ∃ k : A, (μ : A) = 1 + 2 * k := by
  obtain ⟨r, hr, b, hb⟩ := exists_intCast_add hA 2 two_ne_zero (μ : A)
  interval_cases r
  · refine ⟨b - b * (μ⁻¹ : Aˣ), ?_⟩
    have h1 : (μ : A) * (μ⁻¹ : Aˣ) = 1 := μ.mul_inv
    push_cast at hb
    linear_combination (1 - (μ⁻¹ : Aˣ) : A) * hb + h1
  · exact ⟨b, by rw [hb]; push_cast; ring⟩

/-- For a unit `μ`, `1 - μ²` is divisible by `24`. -/
lemma exists_displacement (hA : DenseRange (Int.cast : ℤ → A)) (μ : Aˣ) :
    ∃ t : A, 24 * t = 1 - (μ : A) ^ 2 := by
  have h1 : (μ : A) * (μ⁻¹ : Aˣ) = 1 := μ.mul_inv
  obtain ⟨a, ha⟩ : ∃ a : A, 1 - (μ : A) ^ 2 = 3 * a := by
    obtain ⟨r, hr, b, hb⟩ := exists_intCast_add hA 3 three_ne_zero (μ : A)
    interval_cases r <;> push_cast at hb
    · exact ⟨b * (μ⁻¹ : Aˣ) * (1 - (μ : A) ^ 2), by
        linear_combination (μ⁻¹ : Aˣ) * (1 - (μ : A) ^ 2) * hb - (1 - (μ : A) ^ 2) * h1⟩
    · exact ⟨-2 * b - 3 * b ^ 2, by rw [hb]; ring⟩
    · exact ⟨-1 - 4 * b - 3 * b ^ 2, by rw [hb]; ring⟩
  obtain ⟨b, hb⟩ : ∃ b : A, 1 - (μ : A) ^ 2 = 8 * b := by
    obtain ⟨k, hk⟩ := exists_odd hA μ
    obtain ⟨r, hr, b, hb⟩ := exists_intCast_add hA 2 two_ne_zero k
    interval_cases r <;> push_cast at hb
    · exact ⟨-b * (2 * b + 1), by rw [hk, hb]; ring⟩
    · exact ⟨-(1 + 2 * b) * (b + 1), by rw [hk, hb]; ring⟩
  exact ⟨3 * b - a, by linear_combination 8 * ha - 9 * hb⟩

/-- If `1 + 2 k` is a unit, `k` is `0` or `-1` modulo `3`. -/
lemma exists_three_mul (hA : DenseRange (Int.cast : ℤ → A)) (μ : Aˣ) {k : A}
    (hk : (μ : A) = 1 + 2 * k) : ∃ m, k = 3 * m ∨ k = 3 * m - 1 := by
  have h1 : (μ : A) * (μ⁻¹ : Aˣ) = 1 := μ.mul_inv
  obtain ⟨r, hr, b, hb⟩ := exists_intCast_add hA 3 three_ne_zero k
  interval_cases r <;> push_cast at hb
  · exact ⟨b, Or.inl (by rw [hb]; ring)⟩
  · refine ⟨(1 + 2 * b) * (μ⁻¹ : Aˣ) * k, Or.inl ?_⟩
    linear_combination (-k) * h1 + (μ⁻¹ : Aˣ) * k * hk + 2 * (μ⁻¹ : Aˣ) * k * hb
  · exact ⟨b + 1, Or.inr (by rw [hb]; ring)⟩

end Units

section Naturality

variable {G H : Type*} [Group G] [Group H] (f : G →* H) (ρ σ g : G)

lemma map_cuspX : f (cuspX ρ σ) = cuspX (f ρ) (f σ) := by simp only [cuspX, map_mul, map_pow]

lemma map_cuspY : f (cuspY ρ σ) = cuspY (f ρ) (f σ) := by simp only [cuspY, map_mul, map_pow]

lemma map_cuspC : f (cuspC ρ σ) = cuspC (f ρ) (f σ) := by
  simp only [cuspC, map_mul, map_inv, map_cuspX, map_cuspY]

lemma conj_cuspY : g * cuspY ρ σ * g⁻¹ = cuspY (g * ρ * g⁻¹) (g * σ * g⁻¹) :=
  map_cuspY (MulAut.conj g).toMonoidHom ρ σ

lemma conj_cuspC : g * cuspC ρ σ * g⁻¹ = cuspC (g * ρ * g⁻¹) (g * σ * g⁻¹) :=
  map_cuspC (MulAut.conj g).toMonoidHom ρ σ

end Naturality

variable {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [CompactSpace A]
  [T2Space A] [IsAddTorsionFree A]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  {P : Powers A G} {ρ σ : G}

local infixr:80 " ^ᴬ " => P.pow

namespace IsClassTwo

omit [IsTopologicalRing A] [CompactSpace A] [T2Space A] [IsAddTorsionFree A]
  [IsTopologicalGroup G] in
variable (P) in
/-- A continuous endomorphism respects the powers. -/
lemma hom_pow (u : G →ₜ* G) (g : G) (a : A) : u (g ^ᴬ a) = (u g) ^ᴬ a :=
  P.map_pow P u.toMonoidHom (map_continuous u) g a

omit [CompactSpace A] [T2Space A] [IsAddTorsionFree A] in
/-- A strict endomorphism raises `e₀` to the power `1 + 2 k`. -/
lemma apply_e0 (h : IsClassTwo P ρ σ) {r k t : A} {u : G →* G} (hu : IsStrict P ρ σ r k t u) :
    u (σ * ρ) = (σ * ρ) ^ᴬ (1 + 2 * k) := by
  have h1 := P.commute_pow_pow (σ * ρ) r (1 + 2 * k)
  have h2 := h.liftSigma_mul_liftRho P k t
  rw [map_mul, hu.1, hu.2]
  calc _ = (σ * ρ) ^ᴬ r * (liftSigma P ρ σ k t * liftRho P ρ σ k t) * ((σ * ρ) ^ᴬ r)⁻¹ := by
        group
    _ = _ := by rw [h2, h1.eq, mul_inv_cancel_right]

/-- The value of a strict endomorphism at `y`. -/
lemma apply_y (h : IsClassTwo P ρ σ) {r k t : A} (ht : 24 * t = 1 - (1 + 2 * k) ^ 2)
    {u : G →* G} (hu : IsStrict P ρ σ r k t u) :
    u (cuspY ρ σ) = (σ * ρ) ^ᴬ r * cuspY ρ σ ^ᴬ (1 + 2 * k) * ((σ * ρ) ^ᴬ r)⁻¹ := by
  rw [map_cuspY, hu.1, hu.2, ← conj_cuspY, h.cuspY_lift P ht]

/-- The value of a strict endomorphism at `c`. -/
lemma apply_c (h : IsClassTwo P ρ σ) {r k t : A} (ht : 24 * t = 1 - (1 + 2 * k) ^ 2)
    {u : G →* G} (hu : IsStrict P ρ σ r k t u) :
    u (cuspC ρ σ) = (σ * ρ) ^ᴬ r * cuspC ρ σ ^ᴬ ((1 + 2 * k) ^ 2) * ((σ * ρ) ^ᴬ r)⁻¹ := by
  rw [map_cuspC, hu.1, hu.2, ← conj_cuspC, h.cuspC_lift P ht]

/-- **Theorem 2, existence.** For `24 t = 1 - (1 + 2 k)²` there is an endomorphism
`Int(e₀^r) ∘ s`, with `s(ρ) = c^t y^k ρ` and `s(σ) = c^t ω^k σ`. -/
theorem exists_hom_isStrict (h : IsClassTwo P ρ σ) (r : A) {k t : A}
    (ht : 24 * t = 1 - (1 + 2 * k) ^ 2) : ∃ u : G →ₜ* G, IsStrict P ρ σ r k t u := by
  obtain ⟨u, h1, h2⟩ := h.exists_hom _ _ (h.lift P ht)
  let c : G →ₜ* G := ⟨(MulAut.conj ((σ * ρ) ^ᴬ r)).toMonoidHom,
    (continuous_const.mul continuous_id).mul continuous_const⟩
  refine ⟨c.comp u, ?_, ?_⟩
  · change (σ * ρ) ^ᴬ r * u ρ * ((σ * ρ) ^ᴬ r)⁻¹ = _
    rw [h1]
  · change (σ * ρ) ^ᴬ r * u σ * ((σ * ρ) ^ᴬ r)⁻¹ = _
    rw [h2]

/-- **Theorem 2, the group law**: `(r, μ)(s, ν) = (r + μ s, μ ν)`. -/
theorem isStrict_comp (h : IsClassTwo P ρ σ) {r k t s l t' : A}
    (ht : 24 * t = 1 - (1 + 2 * k) ^ 2) {u v : G →ₜ* G} (hu : IsStrict P ρ σ r k t u)
    (hv : IsStrict P ρ σ s l t' v) :
    IsStrict P ρ σ (r + (1 + 2 * k) * s) (k + (1 + 2 * k) * l) (t + (1 + 2 * k) ^ 2 * t')
      (u.comp v) := by
  have he : u ((σ * ρ) ^ᴬ s) = (σ * ρ) ^ᴬ ((1 + 2 * k) * s) := by
    rw [hom_pow P, P.pow_mul]
    exact congr_arg (P.pow · s) (h.apply_e0 (u := u.toMonoidHom) hu)
  have hc : u (cuspC ρ σ ^ᴬ t') =
      (σ * ρ) ^ᴬ r * cuspC ρ σ ^ᴬ ((1 + 2 * k) ^ 2 * t') * ((σ * ρ) ^ᴬ r)⁻¹ := by
    rw [P.pow_mul, P.conj_pow, ← h.apply_c ht (u := u.toMonoidHom) hu]
    exact hom_pow P u _ _
  have hy : u (cuspY ρ σ ^ᴬ l) =
      (σ * ρ) ^ᴬ r * cuspY ρ σ ^ᴬ ((1 + 2 * k) * l) * ((σ * ρ) ^ᴬ r)⁻¹ := by
    rw [P.pow_mul, P.conj_pow, ← h.apply_y ht (u := u.toMonoidHom) hu]
    exact hom_pow P u _ _
  have h0 := (P.pow_add (σ * ρ) ((1 + 2 * k) * s) r).symm
  have hρ : (u.comp v) ρ = (σ * ρ) ^ᴬ (r + (1 + 2 * k) * s) * liftRho P ρ σ
      (k + (1 + 2 * k) * l) (t + (1 + 2 * k) ^ 2 * t') *
        ((σ * ρ) ^ᴬ (r + (1 + 2 * k) * s))⁻¹ := by
    change u (v ρ) = _
    rw [hv.1, map_mul, map_mul, map_inv, he, liftRho, map_mul, map_mul, hc, hy, hu.1,
      add_comm r, ← h0, liftRho, liftRho, add_comm t, add_comm k, P.pow_add _ _ t,
      P.pow_add _ _ k]
    have h1 := (P.commute_pow h.c_y t ((1 + 2 * k) * l)).eq
    calc _ = (σ * ρ) ^ᴬ ((1 + 2 * k) * s) * (σ * ρ) ^ᴬ r *
          (cuspC ρ σ ^ᴬ ((1 + 2 * k) ^ 2 * t') * (cuspY ρ σ ^ᴬ ((1 + 2 * k) * l) *
            cuspC ρ σ ^ᴬ t) * cuspY ρ σ ^ᴬ k * ρ) *
          ((σ * ρ) ^ᴬ ((1 + 2 * k) * s) * (σ * ρ) ^ᴬ r)⁻¹ := by group
      _ = _ := by rw [← h1]; group
  refine ⟨hρ, ?_⟩
  have h2 : (u.comp v) σ = (u.comp v) (σ * ρ) * ((u.comp v) ρ)⁻¹ := by
    rw [map_mul, mul_inv_cancel_right]
  have h3 : (u.comp v) (σ * ρ) =
      (σ * ρ) ^ᴬ (1 + 2 * (k + (1 + 2 * k) * l)) := by
    change u (v (σ * ρ)) = _
    have h5 : v (σ * ρ) = _ := h.apply_e0 (u := v.toMonoidHom) hv
    have h6 : u (σ * ρ) = _ := h.apply_e0 (u := u.toMonoidHom) hu
    rw [h5, hom_pow P, h6, ← P.pow_mul]
    congr 1
    ring
  have h4 := P.commute_pow_pow (σ * ρ) (r + (1 + 2 * k) * s) (1 + 2 * (k + (1 + 2 * k) * l))
  rw [h2, hρ, h3, eq_mul_inv_iff_mul_eq.2 (h.liftSigma_mul_liftRho P _ _),
    show ∀ a b l : G, a * (b * l⁻¹) * a⁻¹ = (a * b) * l⁻¹ * a⁻¹ by intros; group, h4.eq]
  group

omit [IsAddTorsionFree A] in
/-- The conjugates of `y^e ρ` by an element of `F/γ₃`. -/
lemma conj_y_rho (h : IsClassTwo P ρ σ) (m e : A) : ∃ w s : _, w ∈ h.fibre P ∧
    w * (cuspY ρ σ ^ᴬ e * ρ) * w⁻¹ = liftRho P ρ σ (3 * m + e) s := by
  obtain ⟨z, hz⟩ := h.rho_el P m (-m) (-0 - -m * m)
  have h1 : (el P ρ σ (-m) m 0)⁻¹ = el P ρ σ m (-m) (-0 - -m * m) := by
    rw [h.el_inv, neg_neg]
  have h2 : cuspY ρ σ ^ᴬ e = el P ρ σ 0 e 0 := by simp only [el, P.pow_zero, mul_one, one_mul]
  have h3 (s : A) : el P ρ σ 0 (3 * m + e) s * ρ = liftRho P ρ σ (3 * m + e) s := by
    rw [liftRho, el, P.pow_zero, one_mul, (P.commute_pow h.c_y s (3 * m + e)).eq]
  have h4 : el P ρ σ (-m) m 0 * (cuspY ρ σ ^ᴬ e * ρ) * (el P ρ σ (-m) m 0)⁻¹ =
      el P ρ σ 0 (3 * m + e) (0 + 0 - 0 * m + z - - -m * (m + e)) * ρ := by
    rw [show ∀ w y : G, w * (y * ρ) * w⁻¹ = w * y * (ρ * w⁻¹ * ρ⁻¹) * ρ by intros; group, h1, hz,
      h2, h.el_mul, h.el_mul]
    congr 2 <;> ring
  exact ⟨_, _, (h.mem_fibre P).2 ⟨_, _, _, rfl⟩, h4.trans (h3 _)⟩

/-- A strict automorphism, with a unit as multiplier, satisfies the conditions of § 1 of the paper:
`c^t y^k ρ` is a conjugate of `ρ^±1` and `c^t ω^k σ` one of `σ^±1`. -/
theorem IsStrict.isSigned (h : IsClassTwo P ρ σ) (μ : Aˣ) {r k t : A}
    (hk : (μ : A) = 1 + 2 * k) (ht : 24 * t = 1 - (1 + 2 * k) ^ 2) {u : G →* G}
    (hu : IsStrict P ρ σ r k t u) : IsSigned P ρ σ (μ : A) u where
  cusp := by rw [hk]; exact h.apply_e0 hu
  rho := by
    have hω (g : G) : g * ρ ^ 3 * g⁻¹ = ρ ^ 3 := by
      rw [← (h.omega_central h.dense g).eq, mul_inv_cancel_right]
    -- the displacement of a conjugate of `ρ^±1` is determined by the cube relation
    have key (m e : A) (g : G) (hg : g ^ 3 = ρ ^ 3) (hgy : IsConj g (cuspY ρ σ ^ᴬ e * ρ))
        (hke : k = 3 * m + e) : IsConj g (u ρ) := by
      obtain ⟨w, s, -, hw⟩ := h.conj_y_rho m e
      obtain ⟨g', hg'⟩ := isConj_iff.1 hgy
      have h1 : liftRho P ρ σ k s ^ 3 = ρ ^ 3 := by
        rw [hke, ← hw, conj_pow, ← hg', conj_pow, hg, hω, hω]
      have h2 := h.displacement P (fun a ha => (h.el_eq_one 0 0 a (by
        simpa only [el, P.pow_zero, one_mul] using ha)).2.2) h1
      have h3 : s = t := by
        refine sub_eq_zero.1 (eq_zero_of_natCast_mul (n := 24) (by norm_num) ?_)
        push_cast
        linear_combination h2 - ht
      refine hgy.trans ((isConj_iff.2 ⟨w, hw⟩).trans (isConj_iff.2 ⟨(σ * ρ) ^ᴬ r, ?_⟩))
      rw [← hke, h3, hu.1]
    obtain ⟨m, hm | hm⟩ := exists_three_mul P.dense μ hk
    · exact Or.inl (key m 0 ρ rfl (by rw [P.pow_zero, one_mul]) (by rw [hm, add_zero]))
    · refine Or.inr (key m (-1) ρ⁻¹ ?_ (isConj_iff.2 ⟨σ, ?_⟩) (by rw [hm, sub_eq_add_neg]))
      · rw [inv_pow]; exact inv_eq_of_mul_eq_one_left h.omega_sq
      · have h1 := congr_arg (·⁻¹) h.sigma_rho
        have h2 := mul_inv_eq_iff_eq_mul.2 h.rho_x
        rw [P.pow_neg, P.pow_one, ← h2]
        simp only [mul_inv_rev, inv_inv] at h1 ⊢
        rw [mul_assoc, h1]
        group
  sigma := by
    obtain ⟨n, hn, z, hz⟩ := exists_intCast_add P.dense 2 two_ne_zero t
    have h1 : liftSigma P ρ σ k t = el P ρ σ n n z * ((ρ ^ 3) ^ᴬ k * σ) * (el P ρ σ n n z)⁻¹ := by
      have h2 (g : G) := (P.commute_pow_right (h.omega_central h.dense g).symm k).eq
      have h3 : (n : A) * n = n := by interval_cases n <;> simp
      rw [h.el_inv, mul_assoc, mul_assoc _ σ, h.sigma_el, ← mul_assoc ((ρ ^ 3) ^ᴬ k), ← h2,
        ← mul_assoc, ← mul_assoc, h.el_mul, liftSigma, el, P.pow_add, P.pow_add, P.pow_neg,
        P.pow_neg, mul_inv_cancel, mul_inv_cancel, one_mul, one_mul]
      congr 3
      push_cast at hz
      linear_combination hz - h3
    have h2 : IsConj ((ρ ^ 3) ^ᴬ k * σ) (u σ) :=
      (isConj_iff.2 ⟨_, h1.symm⟩).trans (isConj_iff.2 ⟨_, hu.2.symm⟩)
    obtain ⟨m, hm, b, hb⟩ := exists_intCast_add P.dense 2 two_ne_zero k
    rw [hb, P.pow_add, Nat.cast_ofNat, P.pow_two_mul h.omega_sq, mul_one] at h2
    interval_cases m
    · rw [Nat.cast_zero, P.pow_zero, one_mul] at h2
      exact Or.inl h2
    · rw [Nat.cast_one, P.pow_one, show ρ ^ 3 * σ = σ⁻¹ from eq_inv_of_mul_eq_one_left (by
        rw [mul_assoc, ← sq, h.sq_eq, h.omega_sq])] at h2
      exact Or.inr h2

end IsClassTwo

end Literature.Alderliefste2612_01511
