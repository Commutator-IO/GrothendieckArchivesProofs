/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Literature.GroupTheory.Alderliefste2612_01511Automorphisms

/-!
# Alderliefste, hexagon:2612.01511, Theorem 2: the strict image is `A ⋊ Aˣ`

The source, the notations and what is not checked are in `Alderliefste2612_01511Main`.

## Main results

* `params_eq`: `r` and `μ` are determined by the action modulo the powers of `c`, that is on `C/γ₂`:
  the projection of the strict image from class two to class one is injective.
* `eq_id_of_class_one`: an automorphism of the strict group that is trivial at class one is trivial
  at class two. This gives `M₂ = 0` in Theorem 1 of the paper.
* `pure_powering_iff`: the lift that sends `e₀`, `e₁` to `e₀^μ`, `e₁^μ` exactly exists only for
  `μ² = 1`.
* `exists_strictGroup`: the automorphisms form a group isomorphic to `A ⋊ Aˣ`.
-/

@[expose] public section

namespace Literature.Alderliefste2612_01511

variable {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [CompactSpace A]
  [T2Space A] [IsAddTorsionFree A]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  {P : Powers A G} {ρ σ : G}

local infixr:80 " ^ᴬ " => P.pow

namespace IsClassTwo

omit [CompactSpace A] [T2Space A] [IsAddTorsionFree A] in
/-- The exponents in `x^i y^j c^z` are unique. -/
lemma el_injective (h : IsClassTwo P ρ σ) {i j z i' j' z' : A}
    (he : el P ρ σ i j z = el P ρ σ i' j' z') : i = i' ∧ j = j' ∧ z = z' := by
  have h1 := mul_inv_eq_one.2 he
  rw [h.el_inv, h.el_mul] at h1
  obtain ⟨h2, h3, h4⟩ := h.el_eq_one _ _ _ h1
  have h5 : i = i' := by linear_combination h2
  have h6 : j = j' := by linear_combination h3
  subst h5 h6
  exact ⟨rfl, rfl, by linear_combination h4⟩

omit [IsTopologicalRing A] [T2Space G] [CompactSpace A] [T2Space A] [IsAddTorsionFree A] in
lemma eq_zero_of_pow_c (h : IsClassTwo P ρ σ) {a : A} (ha : cuspC ρ σ ^ᴬ a = 1) : a = 0 :=
  (h.el_eq_one 0 0 a (by simpa only [el, P.pow_zero, one_mul] using ha)).2.2

omit [T2Space A] in
/-- **Theorem 2: the projection to the class-one quotient is injective.** Two strict endomorphisms
that agree modulo the powers of `c`, the kernel of `C/γ₃ → C/γ₂`, have the same parameters. -/
theorem params_eq (h : IsClassTwo P ρ σ) {r k t s l t' : A}
    (ht : 24 * t = 1 - (1 + 2 * k) ^ 2) (ht' : 24 * t' = 1 - (1 + 2 * l) ^ 2) {u v : G →* G}
    (hu : IsStrict P ρ σ r k t u) (hv : IsStrict P ρ σ s l t' v)
    (huv : ∀ g, ∃ a : A, u g = v g * cuspC ρ σ ^ᴬ a) : r = s ∧ k = l ∧ t = t' := by
  -- the multiplier
  have h1 : k = l := by
    obtain ⟨a, ha⟩ := huv (σ * ρ)
    rw [h.apply_e0 hu, h.apply_e0 hv, ← inv_mul_eq_iff_eq_mul, ← P.pow_neg, ← P.pow_add,
      show -(1 + 2 * l) + (1 + 2 * k) = 2 * (k - l) by ring] at ha
    have h2 := h.x_pow P (k - l)
    have h3 := (P.commute_pow_right (h.omega_central h.dense (cuspC ρ σ ^ᴬ a)).symm (k - l)).eq
    have h4 : (ρ ^ 3) ^ᴬ (k - l) * (ρ ^ 3) ^ᴬ (k - l) = 1 := by
      rw [← P.pow_add, ← two_mul, P.pow_two_mul h.omega_sq]
    have h5 : cuspX ρ σ ^ᴬ (k - l) * cuspX ρ σ ^ᴬ (k - l) =
        cuspC ρ σ ^ᴬ a * cuspC ρ σ ^ᴬ a := by
      rw [h2, ha, (show Commute _ _ from h3).mul_mul_mul_comm, h4, one_mul]
    have h6 : el P ρ σ (k - l + (k - l)) 0 0 = el P ρ σ 0 0 (a + a) := by
      simp only [el, P.pow_zero, mul_one, one_mul, P.pow_add, h5]
    have h7 := (h.el_injective h6).1
    refine sub_eq_zero.1 (eq_zero_of_natCast_mul (n := 2) two_ne_zero ?_)
    push_cast
    linear_combination h7
  subst h1
  have h2 : t = t' := sub_eq_zero.1 (eq_zero_of_natCast_mul (n := 24) (by norm_num) (by
    push_cast; linear_combination ht - ht'))
  subst h2
  refine ⟨?_, rfl, rfl⟩
  -- the conjugation by a power of `e₀`
  obtain ⟨a, ha⟩ := huv ρ
  rw [hu.1, hv.1] at ha
  obtain ⟨b, hb⟩ := h.conj_pow_c P h.dense ((σ * ρ) ^ᴬ s)⁻¹ a
  obtain ⟨b', hb'⟩ := h.conj_pow_c P h.dense ((σ * ρ) ^ᴬ (r - s)) b
  have h3 := h.conj_liftRho (P := P) (r - s) k t
  have h4 : (σ * ρ) ^ᴬ (r - s) * liftRho P ρ σ k t * ((σ * ρ) ^ᴬ (r - s))⁻¹ =
      liftRho P ρ σ k t * cuspC ρ σ ^ᴬ b := by
    have h5 : (σ * ρ) ^ᴬ (r - s) = ((σ * ρ) ^ᴬ s)⁻¹ * (σ * ρ) ^ᴬ r := by
      rw [← P.pow_neg, ← P.pow_add]; congr 1; ring
    rw [h5, ← hb]
    calc _ = ((σ * ρ) ^ᴬ s)⁻¹ * ((σ * ρ) ^ᴬ r * liftRho P ρ σ k t * ((σ * ρ) ^ᴬ r)⁻¹) *
          (σ * ρ) ^ᴬ s := by group
      _ = _ := by rw [ha]; group
  have h6 : el P ρ σ (r - s) (k - (r - s)) t * ρ =
      liftRho P ρ σ k t * (cuspC ρ σ ^ᴬ b * cuspC ρ σ ^ᴬ b') := by
    rw [← h3, two_mul, P.pow_add]
    calc _ = (σ * ρ) ^ᴬ (r - s) * ((σ * ρ) ^ᴬ (r - s) * liftRho P ρ σ k t *
          ((σ * ρ) ^ᴬ (r - s))⁻¹) * ((σ * ρ) ^ᴬ (r - s))⁻¹ := by group
      _ = (σ * ρ) ^ᴬ (r - s) * (liftRho P ρ σ k t * cuspC ρ σ ^ᴬ b) *
          ((σ * ρ) ^ᴬ (r - s))⁻¹ := by rw [h4]
      _ = ((σ * ρ) ^ᴬ (r - s) * liftRho P ρ σ k t * ((σ * ρ) ^ᴬ (r - s))⁻¹) *
          ((σ * ρ) ^ᴬ (r - s) * cuspC ρ σ ^ᴬ b * ((σ * ρ) ^ᴬ (r - s))⁻¹) := by group
      _ = _ := by rw [h4, hb', mul_assoc]
  have h7 : el P ρ σ (r - s) (k - (r - s)) t = el P ρ σ 0 k (b + b' + t) := by
    refine mul_right_cancel (b := ρ) (h6.trans ?_)
    have h8 := (P.commute_pow_right h.rho_c (b + b')).eq
    have h9 := (P.commute_pow h.c_y (b + b' + t) k).eq
    rw [← P.pow_add, liftRho, mul_assoc, h8, el, P.pow_zero, one_mul, ← h9, P.pow_add _ (b + b')]
    have h10 := (h.commute_c_el P (b + b') 0 k 0).eq
    have h11 := (P.commute_pow_pow (cuspC ρ σ) (b + b') t).eq
    simp only [el, P.pow_zero, one_mul, mul_one] at h10
    calc _ = cuspC ρ σ ^ᴬ t * (cuspY ρ σ ^ᴬ k * cuspC ρ σ ^ᴬ (b + b')) * ρ := by group
      _ = _ := by rw [← h10, h11]; group
  linear_combination (h.el_injective h7).1

omit [IsTopologicalRing A] [T2Space G] [CompactSpace A] [T2Space A] [IsAddTorsionFree A] in
lemma isStrict_id (_ : IsClassTwo P ρ σ) : IsStrict P ρ σ (0 : A) 0 0 (id : G → G) := by
  constructor <;> simp only [liftRho, liftSigma, P.pow_zero, one_mul, inv_one, mul_one, id]

/-- **The kernels `J₂` and `J₃` are equal**, for the class-two quotient: an endomorphism that
satisfies the conditions of § 1 of the paper and is the identity modulo the powers of `c` is the
identity. -/
theorem eq_id_of_class_one (h : IsClassTwo P ρ σ) (μ : Aˣ) (u : G →ₜ* G)
    (hu : IsSigned P ρ σ (μ : A) u) (hc : ∀ g, ∃ a : A, u g = g * cuspC ρ σ ^ᴬ a) (g : G) :
    u g = g := by
  obtain ⟨k, hk⟩ := exists_odd P.dense μ
  obtain ⟨r, t, ht, h1⟩ := h.exists_isStrict u (hk ▸ hu)
  have h2 : 24 * (0 : A) = 1 - (1 + 2 * 0) ^ 2 := by ring
  obtain ⟨rfl, rfl, rfl⟩ := h.params_eq ht h2 (u := u.toMonoidHom) (v := MonoidHom.id G) h1
    h.isStrict_id hc
  have h3 := h.hom_ext (u := u) (v := ContinuousMonoidHom.id G) (h1.1.trans h.isStrict_id.1.symm)
    (h1.2.trans h.isStrict_id.2.symm)
  rw [h3]; rfl

omit [CompactSpace A] [T2Space A] [IsAddTorsionFree A] in
/-- The value of a strict endomorphism at `e₁`. -/
lemma apply_e1 (h : IsClassTwo P ρ σ) {r k t : A} {u : G →* G} (hu : IsStrict P ρ σ r k t u) :
    u (ρ * σ) = (σ * ρ) ^ᴬ r * (cuspC ρ σ ^ᴬ (2 * t) * (ρ * σ) ^ᴬ (1 + 2 * k)) *
      ((σ * ρ) ^ᴬ r)⁻¹ := by
  rw [map_mul, hu.1, hu.2, ← h.liftRho_mul_liftSigma]
  group

/-- **Theorem 2, pure powering.** For a unit `μ`, some endomorphism that satisfies the conditions
of § 1 of the paper raises both `e₀` and `e₁` to the power `μ` if and only if `μ² = 1`. -/
theorem pure_powering_iff (h : IsClassTwo P ρ σ) (μ : Aˣ) :
    (∃ u : G →ₜ* G, IsSigned P ρ σ (μ : A) u ∧ u (ρ * σ) = (ρ * σ) ^ᴬ (μ : A)) ↔ μ ^ 2 = 1 := by
  obtain ⟨k, hk⟩ := exists_odd P.dense μ
  rw [Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_one, hk]
  constructor
  · rintro ⟨u, hu, h1⟩
    obtain ⟨r, t, ht, h2⟩ := h.exists_isStrict u hu
    have h3 := h.apply_e1 (u := u.toMonoidHom) h2
    have h4 := h.apply_y ht (u := u.toMonoidHom) h2
    have h5 : u.toMonoidHom (cuspY ρ σ) = cuspY ρ σ ^ᴬ (1 + 2 * k) := by
      have h6 : u ρ ^ 3 = ρ ^ 3 := by
        rw [h2.1, conj_pow, h.liftRho_cube_eq P ht, ← (h.omega_central h.dense _).eq,
          mul_inv_cancel_right]
      change u (ρ ^ 3 * (ρ * σ) ^ 2) = _
      rw [map_mul, map_pow, map_pow, h6, h1, h.y_pow, P.pow_add (ρ ^ 3), P.pow_one,
        P.pow_two_mul h.omega_sq, mul_one, mul_comm 2 (1 + 2 * k), P.pow_mul, P.pow_two, sq]
    -- `r = 0`
    have h7 : r = 0 := by
      have h8 := h.conj_e0 r (cuspY ρ σ ^ᴬ (1 + 2 * k))
      have h9 := h4.symm.trans h5
      rw [two_mul, P.pow_add, show ∀ a g : G, a * a * g * (a * a)⁻¹ = a * (a * g * a⁻¹) * a⁻¹ by
        intros; group, h9, h9, eq_mul_inv_iff_mul_eq, h.x_pow_mul_y_pow, eq_comm,
        mul_eq_right] at h8
      have h10 := h.eq_zero_of_pow_c h8
      rw [← hk] at h10
      simpa using h10
    have h8 : cuspC ρ σ ^ᴬ (2 * t) = 1 := by
      have h9 := h3.symm.trans h1
      rwa [h7, P.pow_zero, one_mul, inv_one, mul_one, mul_eq_right] at h9
    linear_combination ht - 12 * h.eq_zero_of_pow_c h8
  · intro h1
    have ht : 24 * (0 : A) = 1 - (1 + 2 * k) ^ 2 := by rw [h1]; ring
    obtain ⟨u, hu⟩ := h.exists_hom_isStrict 0 ht
    refine ⟨u, hk ▸ IsStrict.isSigned h μ hk ht (u := u.toMonoidHom) hu, ?_⟩
    have h2 := h.apply_e1 (u := u.toMonoidHom) hu
    simp only [mul_zero, P.pow_zero, one_mul, inv_one, mul_one] at h2
    exact h2

end IsClassTwo

/-! ### The group of the strict automorphisms -/

/-- The action of `Aˣ` on the additive group of `A` by multiplication. -/
def mulAct (A : Type*) [CommRing A] : Aˣ →* MulAut (Multiplicative A) where
  toFun μ :=
    { toFun := fun a => .ofAdd (μ * a.toAdd)
      invFun := fun a => .ofAdd ((μ⁻¹ : Aˣ) * a.toAdd)
      left_inv := fun a => by simp
      right_inv := fun a => by simp
      map_mul' := fun a b => by simp [mul_add] }
  map_one' := by ext a; simp
  map_mul' μ ν := by ext a; simp [mul_assoc]

namespace IsClassTwo

/-- **Theorem 2, the strict group.** The continuous automorphisms of the class-two quotient that
satisfy the conditions of § 1 of the paper, with a unit as multiplier, form a group isomorphic to
`A ⋊ Aˣ`, with the law `(r, μ)(s, ν) = (r + μ s, μ ν)`. The automorphism of the pair `(r, μ)` is
`Int(e₀^r) ∘ s_μ` with `s_μ(ρ) = c^t y^k ρ`, `s_μ(σ) = c^t ω^k σ`, `μ = 1 + 2 k` and
`24 t = 1 - μ²`. -/
theorem exists_strictGroup (h : IsClassTwo P ρ σ) :
    ∃ Φ : Multiplicative A ⋊[mulAct A] Aˣ →* MulAut G, Function.Injective Φ ∧
      (∀ p, ∃ k t : A, (p.right : A) = 1 + 2 * k ∧ 24 * t = 1 - (p.right : A) ^ 2 ∧
        IsStrict P ρ σ p.left.toAdd k t (Φ p)) ∧
      ∀ u : MulAut G, u ∈ Φ.range ↔ Continuous u ∧ ∃ μ : Aˣ, IsSigned P ρ σ (μ : A) u := by
  have ex (p : Multiplicative A ⋊[mulAct A] Aˣ) : ∃ u : G →ₜ* G, ∃ k t : A,
      (p.right : A) = 1 + 2 * k ∧ 24 * t = 1 - (1 + 2 * k) ^ 2 ∧
        IsStrict P ρ σ p.left.toAdd k t u := by
    obtain ⟨k, hk⟩ := exists_odd P.dense p.right
    obtain ⟨t, ht⟩ := exists_displacement P.dense p.right
    rw [hk] at ht
    obtain ⟨u, hu⟩ := h.exists_hom_isStrict p.left.toAdd ht
    exact ⟨u, k, t, hk, ht, hu⟩
  choose F k t hk ht hF using ex
  -- uniqueness
  have uniq (p) (u : G →ₜ* G) (k' t' : A) (hk' : (p.right : A) = 1 + 2 * k')
      (ht' : 24 * t' = 1 - (1 + 2 * k') ^ 2) (hu : IsStrict P ρ σ p.left.toAdd k' t' u) :
      F p = u := by
    have h1 : k p = k' := sub_eq_zero.1 (eq_zero_of_natCast_mul (n := 2) two_ne_zero (by
      push_cast; linear_combination hk' - hk p))
    have h2 : t p = t' := sub_eq_zero.1 (eq_zero_of_natCast_mul (n := 24) (by norm_num) (by
      push_cast
      have := ht p
      rw [h1] at this
      linear_combination this - ht'))
    have h3 := hF p
    rw [h1, h2] at h3
    exact h.hom_ext (h3.1.trans hu.1.symm) (h3.2.trans hu.2.symm)
  have hone : F 1 = ContinuousMonoidHom.id G :=
    uniq 1 _ 0 0 (by simp) (by ring) h.isStrict_id
  have hmul (p q) : F (p * q) = (F p).comp (F q) := by
    refine uniq (p * q) _ (k p + (1 + 2 * k p) * k q) (t p + (1 + 2 * k p) ^ 2 * t q) ?_ ?_ ?_
    · rw [SemidirectProduct.mul_right, Units.val_mul, hk p, hk q]; ring
    · linear_combination ht p + (1 + 2 * k p) ^ 2 * ht q
    · have h1 := h.isStrict_comp (ht p) (hF p) (hF q)
      rw [← hk p] at h1 ⊢
      exact h1
  have hinv (p) (g : G) : F p⁻¹ (F p g) = g := by
    have h1 := congr_arg (· g) (hmul p⁻¹ p)
    rw [inv_mul_cancel, hone] at h1
    exact h1.symm
  let Φ : Multiplicative A ⋊[mulAct A] Aˣ →* MulAut G := MonoidHom.mk' (fun p =>
    { toFun := F p
      invFun := F p⁻¹
      left_inv := hinv p
      right_inv := fun g => by simpa using hinv p⁻¹ g
      map_mul' := map_mul (F p) }) (fun p q => by
        ext g; exact congr_arg (· g) (hmul p q))
  have hΦ (p) (g : G) : Φ p g = F p g := rfl
  refine ⟨Φ, fun p q hpq => ?_, fun p => ⟨k p, t p, hk p, by rw [hk p]; exact ht p, hF p⟩,
    fun u => ⟨?_, ?_⟩⟩
  · have h1 (g : G) : ∃ a : A, F p g = F q g * cuspC ρ σ ^ᴬ a :=
      ⟨0, by rw [P.pow_zero, mul_one, ← hΦ, ← hΦ, hpq]⟩
    obtain ⟨h2, h3, -⟩ := h.params_eq (ht p) (ht q) (u := (F p).toMonoidHom)
      (v := (F q).toMonoidHom) (hF p) (hF q) h1
    refine SemidirectProduct.ext (Multiplicative.toAdd.injective h2) (Units.ext ?_)
    rw [hk p, hk q, h3]
  · rintro ⟨p, rfl⟩
    exact ⟨map_continuous (F p), p.right,
      IsStrict.isSigned h p.right (hk p) (ht p) (u := (F p).toMonoidHom) (hF p)⟩
  · rintro ⟨hc, μ, hu⟩
    obtain ⟨k', hk'⟩ := exists_odd P.dense μ
    let v : G →ₜ* G := ⟨u.toMonoidHom, hc⟩
    obtain ⟨r, t', ht', h1⟩ := h.exists_isStrict v (hk' ▸ hu)
    refine ⟨⟨.ofAdd r, μ⟩, MulEquiv.ext fun g => ?_⟩
    rw [hΦ, uniq ⟨.ofAdd r, μ⟩ v k' t' hk' ht' h1]
    rfl

end IsClassTwo

end Literature.Alderliefste2612_01511
