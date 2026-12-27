/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Literature.GroupTheory.Alderliefste2612_01511Strict

/-!
# Alderliefste, hexagon:2612.01511, Theorem 2

The source, the notations and what is not checked are in `Alderliefste2612_01511Main`.
This file shows that the automorphisms have the stated form.

## Main results

* `IsClassTwo`: the hypotheses on `C/γ₃` that the proof uses: the relations, topological generation
  by `ρ` and `σ`, the universal property for maps to itself, and the uniqueness of `i`, `j`, `z` in
  `x^i y^j c^z`. The quotient `C/γ₃` satisfies them (`Alderliefste2612_01511Profinite`).
* `IsSigned`: the conditions of § 1 of the paper on `u` with multiplier `μ`. The paper prescribes
  the signs by the residues of `μ` modulo 3 and 4; here any signs are allowed, so the condition is
  weaker.
* `IsStrict`: `u = Int(e₀^r) ∘ s` with `s(ρ) = c^t y^k ρ`, `s(σ) = c^t ω^k σ`.
* `exists_isStrict`: a continuous endomorphism that satisfies `IsSigned` with `μ = 1 + 2 k`
  satisfies `IsStrict` for some `r` and `t`, and `24 t = 1 - μ²`.
-/

@[expose] public section

namespace Literature.Alderliefste2612_01511

variable {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [CompactSpace A]
  [T2Space A]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  (P : Powers A G) {ρ σ : G}

local infixr:80 " ^ᴬ " => P.pow

/-- `G`, with `ρ` and `σ`, is the quotient of class two: the relations hold, `ρ` and `σ` generate
`G` topologically, two elements of `G` that satisfy the relations are the images of `ρ` and `σ`
under a continuous endomorphism, and the exponents in `x^i y^j c^z` are unique. -/
structure IsClassTwo (ρ σ : G) : Prop extends IsMarked ρ σ where
  /-- `ρ` and `σ` generate `G` topologically -/
  dense : (Subgroup.closure {ρ, σ}).topologicalClosure = ⊤
  /-- the relations of `IsMarked` are the only ones -/
  exists_hom : ∀ ρ' σ' : G, IsMarked ρ' σ' → ∃ u : G →ₜ* G, u ρ = ρ' ∧ u σ = σ'
  /-- `F/γ₃` is the free object of class two on `x` and `y` -/
  el_eq_one : ∀ i j z : A, el P ρ σ i j z = 1 → i = 0 ∧ j = 0 ∧ z = 0

/-- The conditions of § 1 of the paper on an endomorphism `u`, with multiplier `μ`: the cusp `e₀` is
raised to the power `μ`, and `ρ`, `σ` are sent to conjugates of `ρ^±1`, `σ^±1`. The paper requires
moreover the signs to be the residues of `μ` modulo `3` and `4`. -/
structure IsSigned (ρ σ : G) (μ : A) (u : G → G) : Prop where
  /-- `u(e₀) = e₀^μ` -/
  cusp : u (σ * ρ) = (σ * ρ) ^ᴬ μ
  /-- `u(ρ)` is a conjugate of `ρ^±1` -/
  rho : IsConj ρ (u ρ) ∨ IsConj ρ⁻¹ (u ρ)
  /-- `u(σ)` is a conjugate of `σ^±1` -/
  sigma : IsConj σ (u σ) ∨ IsConj σ⁻¹ (u σ)

/-- `u` is `Int(e₀^r) ∘ s`, where `s(ρ) = c^t y^k ρ` and `s(σ) = c^t ω^k σ`. -/
def IsStrict (ρ σ : G) (r k t : A) (u : G → G) : Prop :=
  u ρ = (σ * ρ) ^ᴬ r * liftRho P ρ σ k t * ((σ * ρ) ^ᴬ r)⁻¹ ∧
    u σ = (σ * ρ) ^ᴬ r * liftSigma P ρ σ k t * ((σ * ρ) ^ᴬ r)⁻¹

namespace IsClassTwo

variable {P}

omit [IsTopologicalRing A] [CompactSpace A] [T2Space A] in
/-- Two continuous endomorphisms with the same values at `ρ` and `σ` are equal. -/
lemma hom_ext (h : IsClassTwo P ρ σ) {u v : G →ₜ* G} (h1 : u ρ = v ρ) (h2 : u σ = v σ) :
    u = v :=
  ContinuousMonoidHom.ext fun g => h.mem_of_isClosed h.dense
    (MonoidHom.eqLocusM u.toMonoidHom v.toMonoidHom)
    (isClosed_eq (map_continuous u) (map_continuous v)) h1 h2 g

omit [CompactSpace A] [T2Space A] in
/-- `e₀^(2i) = ω^i x^i`, so that the conjugations by `e₀^(2i)` and `x^i` are the same. -/
lemma conj_e0 (h : IsClassTwo P ρ σ) (i : A) (g : G) :
    (σ * ρ) ^ᴬ (2 * i) * g * ((σ * ρ) ^ᴬ (2 * i))⁻¹ =
      cuspX ρ σ ^ᴬ i * g * (cuspX ρ σ ^ᴬ i)⁻¹ := by
  have h1 (g : G) := P.commute_pow_right (h.omega_central h.dense g).symm i
  rw [h.x_pow]
  generalize (ρ ^ 3) ^ᴬ i = W at *
  generalize (σ * ρ) ^ᴬ (2 * i) = E at *
  rw [show W * E * g * (W * E)⁻¹ = W * (E * g * E⁻¹) * W⁻¹ by group,
    ← (h1 _).eq, mul_inv_cancel_right]

omit [CompactSpace A] [T2Space A] in
/-- `(c^t y^k ρ)` after conjugation by `x^i`. -/
lemma conj_liftRho (h : IsClassTwo P ρ σ) (i k t : A) :
    (σ * ρ) ^ᴬ (2 * i) * liftRho P ρ σ k t * ((σ * ρ) ^ᴬ (2 * i))⁻¹ =
      el P ρ σ i (k - i) t * ρ := by
  have h1 := P.mul_pow_eq h.rho_x (-i)
  have h2 := (h.commute_c_el P t i (k - i) 0).eq
  simp only [el, P.pow_zero, mul_one] at h2
  rw [h.conj_e0, ← P.pow_neg, liftRho, el]
  calc _ = cuspX ρ σ ^ᴬ i * cuspC ρ σ ^ᴬ t * cuspY ρ σ ^ᴬ k * (ρ * cuspX ρ σ ^ᴬ (-i)) := by group
    _ = (cuspX ρ σ ^ᴬ i * cuspC ρ σ ^ᴬ t) * (cuspY ρ σ ^ᴬ k * cuspY ρ σ ^ᴬ (-i)) * ρ := by
      rw [h1]; group
    _ = cuspC ρ σ ^ᴬ t * (cuspX ρ σ ^ᴬ i * cuspY ρ σ ^ᴬ (k - i)) * ρ := by
      rw [← (P.commute_pow h.c_x t i).eq, ← P.pow_add, ← sub_eq_add_neg]; group
    _ = _ := by rw [h2]

/-- An endomorphism that raises `e₀` to a power and sends `ρ` into `(F/γ₃) ρ`. -/
lemma exists_isStrict_of_mem (h : IsClassTwo P ρ σ) {k : A} (u : G →* G)
    (hu : u (σ * ρ) = (σ * ρ) ^ᴬ (1 + 2 * k)) (h3 : u ρ ^ 3 = ρ ^ 3)
    (hf : u ρ * ρ⁻¹ ∈ h.fibre P) :
    ∃ i t : A, 24 * t = 1 - (1 + 2 * k) ^ 2 ∧ IsStrict P ρ σ (2 * i) k t u := by
  obtain ⟨i, j, z, hf⟩ := (h.mem_fibre P).1 hf
  rw [mul_inv_eq_iff_eq_mul] at hf
  have h4 := P.pow_two_mul h.omega_sq k
  rw [two_mul, P.pow_add] at h4
  have h5 (g : G) := P.commute_pow_right (h.omega_central h.dense g).symm k
  have h6 : u σ = u (σ * ρ) * (u ρ)⁻¹ := by rw [map_mul, mul_inv_cancel_right]
  -- the image of `σ` in normal form
  obtain ⟨s, hs⟩ : ∃ s, u σ = (ρ ^ 3) ^ᴬ k * el P ρ σ (k - j) (-i) s * σ := by
    have h7 : (σ * ρ) ^ᴬ (2 * k) = (ρ ^ 3) ^ᴬ k * cuspX ρ σ ^ᴬ k := by
      rw [h.x_pow, ← mul_assoc, h4, one_mul]
    have h8 : cuspX ρ σ ^ᴬ k = el P ρ σ k 0 0 := by simp only [el, P.pow_zero, mul_one]
    have h9 := h.sigma_el P (-i) (-j) (-z - i * j)
    refine ⟨0 + (-(-z - i * j) - -i * -j) - -j * 0, ?_⟩
    rw [h6, hu, hf, add_comm, P.pow_add, P.pow_one, h7, mul_inv_rev, h.el_inv,
      show (ρ ^ 3) ^ᴬ k * cuspX ρ σ ^ᴬ k * (σ * ρ) * (ρ⁻¹ * el P ρ σ (-i) (-j) (-z - i * j)) =
        (ρ ^ 3) ^ᴬ k * cuspX ρ σ ^ᴬ k * (σ * el P ρ σ (-i) (-j) (-z - i * j)) by group, h9, h8,
      mul_assoc, ← mul_assoc (el P ρ σ k 0 0), h.el_mul, zero_add (-i), ← mul_assoc,
      ← sub_eq_add_neg]
  -- the square relation
  have h7 : i = k - j := by
    have h8 : u σ ^ 2 = ρ ^ 3 := by rw [← map_pow, h.sq_eq, map_pow, h3]
    obtain ⟨s', hs'⟩ : ∃ s', u σ ^ 2 = el P ρ σ (k - j - i) (-i + (k - j)) s' * ρ ^ 3 := by
      refine ⟨s + (-s - (k - j) * -i) - -i * -i, ?_⟩
      · rw [hs, sq, (h5 _).symm.eq]
        calc el P ρ σ (k - j) (-i) s * (ρ ^ 3) ^ᴬ k * σ *
              (el P ρ σ (k - j) (-i) s * (ρ ^ 3) ^ᴬ k * σ) =
            el P ρ σ (k - j) (-i) s * (ρ ^ 3) ^ᴬ k * (σ * el P ρ σ (k - j) (-i) s) *
              (ρ ^ 3) ^ᴬ k * σ := by group
          _ = el P ρ σ (k - j) (-i) s * ((ρ ^ 3) ^ᴬ k * (el P ρ σ (-i) (k - j)
              (-s - (k - j) * -i) * σ * (ρ ^ 3) ^ᴬ k)) * σ := by rw [h.sigma_el]; group
          _ = el P ρ σ (k - j) (-i) s * el P ρ σ (-i) (k - j) (-s - (k - j) * -i) * σ ^ 2 := by
            have h10 (g : G) : (ρ ^ 3) ^ᴬ k * (g * (ρ ^ 3) ^ᴬ k) = g := by
              rw [(h5 g).eq, ← mul_assoc, h4, one_mul]
            rw [h10, sq]; group
          _ = _ := by rw [h.el_mul, h.sq_eq, ← sub_eq_add_neg (k - j)]
    have h9 := (h.el_eq_one _ _ _ (mul_eq_right.1 (hs'.symm.trans h8))).1
    linear_combination -h9
  have h8 : u ρ = (σ * ρ) ^ᴬ (2 * i) * liftRho P ρ σ k z * ((σ * ρ) ^ᴬ (2 * i))⁻¹ := by
    rw [h.conj_liftRho, hf, h7]; congr 2; ring
  refine ⟨i, z, h.displacement P (fun a ha => (h.el_eq_one 0 0 a ?_).2.2) ?_, h8, ?_⟩
  · simpa only [el, P.pow_zero, one_mul] using ha
  · rw [h8, conj_pow, mul_inv_eq_iff_eq_mul, (h.omega_central h.dense _).eq] at h3
    exact mul_left_cancel h3
  · have h9 := (eq_mul_inv_iff_mul_eq.2 (h.liftSigma_mul_liftRho P k z))
    have h10 := P.commute_pow_pow (σ * ρ) (2 * i) (1 + 2 * k)
    rw [h6, hu, h8, h9]
    rw [show ∀ a b l : G, a * (b * l⁻¹) * a⁻¹ = (a * b) * l⁻¹ * a⁻¹ by intros; group, h10.eq]
    group

/-- **Theorem 2.** An endomorphism of the class-two quotient that satisfies the conditions of § 1 of
the paper, with an odd multiplier `μ = 1 + 2 k`, is `ρ ↦ c^t y^k ρ`, `σ ↦ c^t ω^k σ` followed by the
conjugation by a power of `e₀`, and `24 t = 1 - μ²`. -/
theorem exists_isStrict (h : IsClassTwo P ρ σ) {k : A} (u : G →ₜ* G)
    (hu : IsSigned P ρ σ (1 + 2 * k) u) :
    ∃ r t : A, 24 * t = 1 - (1 + 2 * k) ^ 2 ∧ IsStrict P ρ σ r k t u := by
  have hω (g : G) : g * ρ ^ 3 * g⁻¹ = ρ ^ 3 := by
    rw [← (h.omega_central h.dense g).eq, mul_inv_cancel_right]
  have hω' : (ρ⁻¹) ^ 3 = ρ ^ 3 := by rw [inv_pow]; exact inv_eq_of_mul_eq_one_left h.omega_sq
  have h3 : u ρ ^ 3 = ρ ^ 3 := by
    obtain h1 | h1 := hu.rho <;> obtain ⟨g, hg⟩ := isConj_iff.1 h1
    · rw [← hg, conj_pow, hω]
    · rw [← hg, conj_pow, hω', hω]
  have h4 : u ρ * ρ⁻¹ ∈ h.fibre P ∨ u ρ * ρ ∈ h.fibre P := by
    obtain h1 | h1 := hu.rho <;> obtain ⟨g, hg⟩ := isConj_iff.1 h1
    · rw [← hg]; exact h.conj_rho P h.dense g
    · rw [← hg]
      have h5 (f : G) (hf : f ∈ h.fibre P) (a b : G) (hb : b * f⁻¹ * b⁻¹ = a) :
          a ∈ h.fibre P := hb ▸ h.conj_mem P h.dense b (inv_mem hf)
      obtain h2 | h2 := h.conj_rho P h.dense g
      · exact Or.inr (h5 _ h2 _ ρ⁻¹ (by group))
      · exact Or.inl (h5 _ h2 _ ρ (by group))
  obtain h4 | h4 := h4
  · obtain ⟨i, t, ht, h5⟩ := h.exists_isStrict_of_mem u.toMonoidHom hu.cusp h3 h4
    exact ⟨2 * i, t, ht, h5⟩
  · -- conjugate by `e₀⁻¹`
    let v : G →* G := (MulAut.conj (σ * ρ)⁻¹).toMonoidHom.comp u.toMonoidHom
    have hv (g : G) : v g = (σ * ρ)⁻¹ * u g * (σ * ρ) := by
      change (σ * ρ)⁻¹ * u g * (σ * ρ)⁻¹⁻¹ = _
      rw [inv_inv]
    obtain ⟨i, t, ht, h5, h6⟩ := h.exists_isStrict_of_mem v
      (by rw [hv, hu.cusp, mul_assoc, ← (P.commute_pow_right (Commute.refl _) _).eq,
        inv_mul_cancel_left])
      (by
        have h5 := conj_pow (i := 3) (a := (σ * ρ)⁻¹) (b := u ρ)
        rw [inv_inv] at h5
        rw [hv, h5, h3]
        simpa using hω (σ * ρ)⁻¹)
      (by
        have h5 := h.conj_rho_inv
        have h6 := h.conj_mem P h.dense (σ * ρ)⁻¹ h4
        rw [hv, show (σ * ρ)⁻¹ * u ρ * (σ * ρ) * ρ⁻¹ = (σ * ρ)⁻¹ * (u ρ * ρ) * (σ * ρ)⁻¹⁻¹ *
          ((σ * ρ)⁻¹ * ρ⁻¹ * (σ * ρ)) * ρ⁻¹ by group, h5]
        rw [mul_assoc, mul_inv_cancel_right]
        exact mul_mem h6 (inv_mem (by simpa only [P.pow_one] using h.x_pow_mem P 1)))
    refine ⟨1 + 2 * i, t, ht, ?_, ?_⟩
    · rw [hv] at h5
      rw [P.pow_add, P.pow_one, mul_inv_rev, ← mul_assoc, mul_assoc (σ * ρ), mul_assoc (σ * ρ),
        ← h5]
      group
    · rw [hv] at h6
      rw [P.pow_add, P.pow_one, mul_inv_rev, ← mul_assoc, mul_assoc (σ * ρ), mul_assoc (σ * ρ),
        ← h6]
      group

end IsClassTwo

end Literature.Alderliefste2612_01511
