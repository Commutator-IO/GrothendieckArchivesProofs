/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.AlgebraicGeometry.Folder11
import Grothendieck.Attr

/-!
# Folder 11 (pages 26–52): bivariant algebras, Poincaré algebras, the tensor product

The algebraic side of folder 11, in the commutative case unless said otherwise (the pages work with
graded anticommutative algebras; the commutative ones are those concentrated in even degrees).
`Folder11.Simplicial.GHom` is the morphism `(f_*, f^*)` of the category of page 33, `adj` the
push-forward adjoint to a pull-back into a Poincaré algebra (`Folder11.lean`).

## Main results

* `adj_id`, `adj_comp` (p. 26): `f^* ↦ f_*` is a contravariant functor on Poincaré algebras.
* `exchange_pull_pr`, `exchange_push_pr`, `adj_tensor_comm`, `graph_exchange` (p. 30): for maps
  of even degree, the exchange formulas for the projections `X × S → X`, the compatibility of the
  symmetry, and the exchange formula for the square of graphs (page 30's check; page 10 needs it
  only at `1`, where base change along a projection gives it, see `Folder11Correspondences`).
* `GHom.id`, `GHom.comp`, `GHom.IsIso`, `GHom.isIso_iff`, `GHom.good_iff` (p. 33): `(f_*, f^*)` is
  an isomorphism if and only if `f^*` is bijective and `f_*(1)` invertible; the good ones are those
  with `f_*(1) = 1`.
* `exists_push_iff`, `push_unique_of_inj` (p. 33): with `φ_B` only injective, `f^*` underlies a
  morphism exactly when `ᵗf^*(Im φ_A) ⊂ Im φ_B`, and then `f_*` is unique (any commutative ring,
  any dimension).
* `two_projection_formulas` (p. 33): for graded anticommutative algebras (`ℤ`-graded, Koszul sign
  `(-1)^{ij}`), `f^*` graded and `f_*` homogeneous of even degree, the two projection formulas are
  equivalent.
* `exists_push_iff_ring`, `push_unique_of_inj_ring`, `graded_push_formulas` (p. 33): the same for
  rings that need not be commutative, hence for graded anticommutative algebras; with `f_*`
  homogeneous of even degree both projection formulas follow, with no diagonal class assumed.
* `push_mem_degree` (p. 35): `f_*` raises degrees by `d(B) - d(A)`.
* `GHom.tensor_isProduct` (p. 37): for Poincaré algebras `A ⊗ B` is the product of `A` and `B` in
  the bivariant category; `tensor_not_isProduct`: for `A = k` with the zero form, `k ⊗ k` with its
  canonical projections is not (no diagonal).
* `GHom.scale`, `GHom.scale_isIso` (p. 41, (*)): an isomorphism with `f_*(1) = σ ≠ 1`.
* `Folder11.adjoin_small_diagonals` (p. 52): the generators listed for `T(X^k)` generate the
  algebra of the `yᵢ` and the `δ_{ij}`, redundantly.

## References

* A. Grothendieck, cote 11, pp. 26–52; issue #235, step 3.
-/

@[expose] public section

universe u

namespace Folder11.Bivariant

open TensorProduct Folder11.Simplicial


variable {k : Type u} [Field k]

/-! ### Page 26: `f^* ↦ f_*` is a functor -/

section Functor

variable {D E F : Type*} [CommRing D] [Algebra k D] [CommRing E] [Algebra k E] [CommRing F]
  [Algebra k F] {κD : D →ₗ[k] k} {κE : E →ₗ[k] k} {κF : F →ₗ[k] k}

/-- `φ(id) = id` (page 26). -/
@[montpellier "11, 26"]
theorem adj_id (hD : IsPoincare D κD) : adj hD κD (AlgHom.id k D) = LinearMap.id :=
  (adj_unique hD κD _ _ fun _ _ => rfl).symm

/-- `φ(g^* f^*) = φ(f^*) φ(g^*)` (page 26): the push-forward of a composite is the composite of
the push-forwards, between Poincaré algebras. -/
@[montpellier "11, 26"]
theorem adj_comp (hD : IsPoincare D κD) (hE : IsPoincare E κE) (h₁ : D →ₐ[k] E)
    (h₂ : E →ₐ[k] F) : adj hD κF (h₂.comp h₁) = adj hD κE h₁ ∘ₗ adj hE κF h₂ :=
  (adj_unique hD κF _ _ fun x y => by simp [adj_spec]).symm

end Functor

/-! ### Page 30: even degree, the exchange formulas -/

section Exchange

variable {D E R : Type*} [CommRing D] [Algebra k D] [CommRing E] [Algebra k E] [CommRing R]
  [Algebra k R] {κD : D →ₗ[k] k} {κE : E →ₗ[k] k} {κR : R →ₗ[k] k}

/-- The direct image along a projection `Y × S → Y`, `id ⊗ κ_R : A ⊗ R → A`. -/
noncomputable def pushPr (κR : R →ₗ[k] k) : D ⊗[k] R →ₗ[k] D :=
  (TensorProduct.rid k D).toLinearMap ∘ₗ TensorProduct.map LinearMap.id κR

theorem pushPr_tmul (d : D) (r : R) : pushPr κR (d ⊗ₜ r) = κR r • d := by
  simp [pushPr]

/-- The direct image along the projection is the adjoint of `a ↦ a ⊗ 1`. -/
theorem adj_includeLeft (hD : IsPoincare D κD) :
    adj hD (tgauge κD κR) Algebra.TensorProduct.includeLeft = pushPr κR := by
  refine (adj_unique _ _ _ _ fun x y => ?_).symm
  induction x with
  | add x x' hx hx' => simp [mul_add, hx, hx']
  | tmul d r => simp [pushPr_tmul, tgauge_tmul, mul_comm]

/-- **The first exchange formula of page 30**, `p^* f_* = f'_* q^*` for the square of `f` and a
projection `X × S → X`: `f_*(x) ⊗ 1 = (f × id)_*(x ⊗ 1)`. -/
@[montpellier "11, 30"]
theorem exchange_pull_pr (hD : IsPoincare D κD) (hR : IsPoincare R κR) (h : D →ₐ[k] E)
    (x : E) :
    adj hD κE h x ⊗ₜ[k] (1 : R) =
      adj (poincare_tensor hD hR) (tgauge κE κR) (Algebra.TensorProduct.map h (AlgHom.id k R))
        (x ⊗ₜ 1) := by
  rw [adj_tensor hD hR, adj_id hR]
  simp

/-- **The second exchange formula of page 30**, `f^* p_* = q_* f'^*`. -/
@[montpellier "11, 30"]
theorem exchange_push_pr (h : D →ₐ[k] E) (m : D ⊗[k] R) :
    h (pushPr κR m) = pushPr κR (Algebra.TensorProduct.map h (AlgHom.id k R) m) := by
  induction m with
  | add m m' hm hm' => simp only [map_add, hm, hm']
  | tmul d r => simp [pushPr_tmul]

/-- **The symmetry is compatible with direct images (page 30)**:
`(g × f)_* ∘ s = s ∘ (f × g)_*`, in the commutative case where no sign occurs. -/
@[montpellier "11, 30"]
theorem adj_tensor_comm {D' E' : Type*} [CommRing D'] [Algebra k D'] [CommRing E']
    [Algebra k E'] {κD' : D' →ₗ[k] k} {κE' : E' →ₗ[k] k} (hD : IsPoincare D κD)
    (hD' : IsPoincare D' κD') (h : D →ₐ[k] E) (h' : D' →ₐ[k] E') (z : E ⊗[k] E') :
    adj (poincare_tensor hD' hD) (tgauge κE' κE) (Algebra.TensorProduct.map h' h)
        (TensorProduct.comm k E E' z) =
      TensorProduct.comm k D D'
        (adj (poincare_tensor hD hD') (tgauge κE κE') (Algebra.TensorProduct.map h h') z) := by
  rw [adj_tensor hD' hD, adj_tensor hD hD']
  induction z with
  | add z z' hz hz' => simp only [map_add, hz, hz']
  | tmul e e' => simp

variable {A B C : Type*} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B] [CommRing C]
  [Algebra k C] {κA : A →ₗ[k] k} {κB : B →ₗ[k] k} {κC : C →ₗ[k] k}

/-- **The exchange formula for the square of graphs (page 30)**, `λ'^* λ_* = Γ_{f*} Γ_{gf}^*`,
for `A ← B ← C` (`f^* : B → A`, `g^* : C → B`) between Poincaré algebras: here
`λ^* : A ⊗ B ⊗ C → A ⊗ C`, `a ⊗ b ⊗ c ↦ a f^*(b) ⊗ c`, and `λ'^* : a ⊗ b ⊗ c ↦ a ⊗ b g^*(c)`.
This is page 30's check of the square of graphs drawn on page 10; page 10 itself needs it only
at `1`, where it follows from base change along a projection
(`Folder11.Correspondences.Bivariant.graphExch_one`). -/
@[montpellier "11, 30"]
theorem graph_exchange (hA : IsPoincare A κA) (hB : IsPoincare B κB) (hC : IsPoincare C κC)
    (f : B →ₐ[k] A) (g : C →ₐ[k] B) (w : A ⊗[k] C) :
    Algebra.TensorProduct.productMap (AlgHom.id k (A ⊗[k] B))
        (Algebra.TensorProduct.includeRight.comp g)
        (adj (poincare_tensor (poincare_tensor hA hB) hC) (tgauge κA κC)
          (Algebra.TensorProduct.map (Algebra.TensorProduct.productMap (AlgHom.id k A) f)
            (AlgHom.id k C)) w) =
      adj (poincare_tensor hA hB) κA (Algebra.TensorProduct.productMap (AlgHom.id k A) f)
        (Algebra.TensorProduct.productMap (AlgHom.id k A) (f.comp g) w) := by
  rw [adj_tensor (poincare_tensor hA hB) hC, adj_id hC]
  induction w with
  | add w w' hw hw' => simp only [map_add, hw, hw']
  | tmul a c =>
    have h1 : Algebra.TensorProduct.productMap (AlgHom.id k A) (f.comp g) (a ⊗ₜ c) =
        Algebra.TensorProduct.productMap (AlgHom.id k A) f (1 ⊗ₜ g c) * a := by
      simp [mul_comm]
    rw [h1, adj_proj]
    simp [mul_comm]

end Exchange

/-! ### Page 33: `f_*` is determined by `f^*`, without finite dimension -/

section Determined

variable {R A B : Type*} [CommRing R] [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]
  {κA : A →ₗ[R] R} {κB : B →ₗ[R] R}

omit [Algebra R A] in
theorem eq_of_pairing_inj (hB : ∀ z, (∀ y, κB (y * z) = 0) → z = 0) {z z' : B}
    (h : ∀ y, κB (y * z) = κB (y * z')) : z = z' :=
  sub_eq_zero.1 (hB _ fun y => by rw [mul_sub, map_sub, h, sub_self])

/-- **Page 33, `(***)`.** Let `φ_B : B → B̌`, `y ↦ κ_B(· y)`, be injective. An algebra map
`f^* : B → A` is the pull-back of a morphism `(f_*, f^*)` (projection formula and `κ_B f_* = κ_A`)
if and only if `ᵗf^*` maps `Im φ_A` into `Im φ_B`; the commutative case of the page, over any
commutative ring and in any dimension. -/
@[montpellier "11, 33"]
theorem exists_push_iff (hB : ∀ z, (∀ y, κB (y * z) = 0) → z = 0) (f : B →ₐ[R] A) :
    (∃ push : A →ₗ[R] B, (∀ y x, push (f y * x) = y * push x) ∧ ∀ x, κB (push x) = κA x) ↔
      ∀ x, ∃ z, ∀ y, κB (y * z) = κA (f y * x) := by
  constructor
  · rintro ⟨p, hp, hg⟩ x
    exact ⟨p x, fun y => by rw [← hp, hg]⟩
  · intro h
    choose p hp using h
    let P : A →ₗ[R] B :=
      { toFun := p
        map_add' := fun x x' => eq_of_pairing_inj hB fun y => by
          rw [hp, mul_add, mul_add, map_add, map_add, hp, hp]
        map_smul' := fun c x => eq_of_pairing_inj hB fun y => by
          rw [hp, RingHom.id_apply, mul_smul_comm, map_smul, mul_smul_comm, map_smul, hp] }
    refine ⟨P, fun y x => eq_of_pairing_inj hB fun w => ?_, fun x => ?_⟩
    · change κB (w * p (f y * x)) = κB (w * (y * p x))
      rw [hp, ← mul_assoc, ← mul_assoc, hp, map_mul f]
    · change κB (p x) = κA x
      simpa using hp x 1

/-- **Page 33: « complètement déterminé par `f^*` ».** Two morphisms with the same pull-back have
the same push-forward, as soon as `φ_B` is injective. -/
@[montpellier "11, 33"]
theorem push_unique_of_inj (hB : ∀ z, (∀ y, κB (y * z) = 0) → z = 0) (f : B →ₐ[R] A)
    {p q : A →ₗ[R] B} (hp : ∀ y x, p (f y * x) = y * p x) (hpg : ∀ x, κB (p x) = κA x)
    (hq : ∀ y x, q (f y * x) = y * q x) (hqg : ∀ x, κB (q x) = κA x) : p = q :=
  LinearMap.ext fun x => eq_of_pairing_inj hB fun y => by rw [← hp, ← hq, hpg, hqg]

end Determined

/-! ### Pages 33–35: graded bivariant algebras -/

section Graded

variable {A B : Type*} [Ring A] [Ring B] (𝒜 : ℤ → AddSubgroup A) (ℬ : ℤ → AddSubgroup B)
  [GradedRing 𝒜] [GradedRing ℬ]

/-- Graded anticommutativity: `b a = (-1)^{ij} a b` for `a` of degree `i` and `b` of degree `j`. -/
def AntiComm {R : Type*} [Ring R] (ℛ : ℤ → AddSubgroup R) : Prop :=
  ∀ ⦃i j : ℤ⦄ ⦃a b : R⦄, a ∈ ℛ i → b ∈ ℛ j → b * a = (i * j).negOnePow • (a * b)

variable {𝒜 ℬ}

omit [GradedRing 𝒜] [GradedRing ℬ] in
theorem two_projection_homog (hA : AntiComm 𝒜) (hB : AntiComm ℬ) (pull : B →+* A)
    (push : A →+ B) (hpull : ∀ j b, b ∈ ℬ j → pull b ∈ 𝒜 j) {δ : ℤ} (hδ : Even δ)
    (hpush : ∀ i a, a ∈ 𝒜 i → push a ∈ ℬ (i + δ)) {i j : ℤ} {x : A} {y : B} (hx : x ∈ 𝒜 i)
    (hy : y ∈ ℬ j) :
    push (pull y * x) = y * push x ↔ push (x * pull y) = push x * y := by
  have e1 : push (pull y * x) = (i * j).negOnePow • push (x * pull y) := by
    rw [hA hx (hpull j y hy), Units.smul_def, map_zsmul, ← Units.smul_def]
  have e2 : y * push x = (i * j).negOnePow • (push x * y) := by
    rw [hB (hpush i x hx) hy, add_mul, Int.negOnePow_add,
      Int.negOnePow_even _ (hδ.mul_right j), mul_one]
  rw [e1, e2]
  exact ⟨fun h => by simpa using congrArg (fun z => (i * j).negOnePow⁻¹ • z) h,
    fun h => by rw [h]⟩

/-- **Page 33: the two projection formulas are equivalent** for graded anticommutative algebras,
`f^*` graded and `f_*` homogeneous of even degree: `f_*(x f^*(y)) = f_*(x) y` for all `x`, `y` if
and only if `f_*(f^*(y) x) = y f_*(x)` for all `x`, `y`. -/
@[montpellier "11, 33"]
theorem two_projection_formulas (hA : AntiComm 𝒜) (hB : AntiComm ℬ) (pull : B →+* A)
    (push : A →+ B) (hpull : ∀ j b, b ∈ ℬ j → pull b ∈ 𝒜 j) {δ : ℤ} (hδ : Even δ)
    (hpush : ∀ i a, a ∈ 𝒜 i → push a ∈ ℬ (i + δ)) :
    (∀ x y, push (x * pull y) = push x * y) ↔ ∀ x y, push (pull y * x) = y * push x := by
  constructor
  · intro h x y
    induction x using DirectSum.Decomposition.inductionOn 𝒜 with
    | zero => simp
    | homogeneous m =>
      induction y using DirectSum.Decomposition.inductionOn ℬ with
      | zero => simp
      | homogeneous n =>
        exact (two_projection_homog hA hB pull push hpull hδ hpush m.property n.property).2
          (h _ _)
      | add y y' hy hy' => simp only [map_add, add_mul, hy, hy']
    | add x x' hx hx' => simp only [map_add, mul_add, hx, hx']
  · intro h x y
    induction x using DirectSum.Decomposition.inductionOn 𝒜 with
    | zero => simp
    | homogeneous m =>
      induction y using DirectSum.Decomposition.inductionOn ℬ with
      | zero => simp
      | homogeneous n =>
        exact (two_projection_homog hA hB pull push hpull hδ hpush m.property n.property).1
          (h _ _)
      | add y y' hy hy' => simp only [map_add, mul_add, hy, hy']
    | add x x' hx hx' => simp only [map_add, add_mul, hx, hx']

open DirectSum in
/-- **Page 35: `f_*` raises degrees by `d(B) - d(A)`.** If `κ_A`, `κ_B` vanish outside the degrees
`d = d(A)`, `d' = d(B)`, `φ_B` is injective, `f^*` is graded and `κ_B(y f_*(x)) = κ_A(f^*(y) x)`
(page 33, `(***)`), then `f_*` maps `A^i` into `B^{i + d' - d}`. His argument: the form
`φ_B(f_*(x))` sees only one degree. Anticommutativity is not needed. -/
@[montpellier "11, 35"]
theorem push_mem_degree {K : Type*} [AddCommGroup K] (κA : A →+ K) (κB : B →+ K) {d d' : ℤ}
    (hκA : ∀ i, i ≠ d → ∀ a ∈ 𝒜 i, κA a = 0) (hκB : ∀ i, i ≠ d' → ∀ b ∈ ℬ i, κB b = 0)
    (hB : ∀ z, (∀ y, κB (y * z) = 0) → z = 0) (pull : B →+* A)
    (hpull : ∀ j b, b ∈ ℬ j → pull b ∈ 𝒜 j) (push : A →+ B)
    (hspec : ∀ x y, κB (y * push x) = κA (pull y * x)) {i : ℤ} {x : A} (hx : x ∈ 𝒜 i) :
    push x ∈ ℬ (i + (d' - d)) := by
  classical
  set z := push x with hz
  have pick : ∀ {j : ℤ} {y : B}, y ∈ ℬ j →
      κB (y * z) = κB (y * (decompose ℬ z (d' - j) : B)) := by
    intro j y hy
    conv_lhs => rw [← sum_support_decompose ℬ z]
    rw [Finset.mul_sum, map_sum]
    refine Finset.sum_eq_single (d' - j) (fun m _ hm => hκB _ (by omega) _
      (SetLike.GradedMul.mul_mem hy (SetLike.coe_mem _))) (fun hm => ?_)
    rw [DFinsupp.notMem_support_iff.1 hm]
    simp
  have comp0 : ∀ m, m ≠ i + (d' - d) → (decompose ℬ z m : B) = 0 := by
    intro m hm
    refine hB _ fun y => ?_
    conv_lhs => rw [← sum_support_decompose ℬ y]
    rw [Finset.sum_mul, map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : j + m = d'
    · obtain rfl : m = d' - j := by omega
      rw [← pick (SetLike.coe_mem _), hz, hspec]
      exact hκA _ (by omega) _ (SetLike.GradedMul.mul_mem (hpull _ _ (SetLike.coe_mem _)) hx)
    · exact hκB _ hj _ (SetLike.GradedMul.mul_mem (SetLike.coe_mem _) (SetLike.coe_mem _))
  have : z = (decompose ℬ z (i + (d' - d)) : B) := by
    conv_lhs => rw [← sum_support_decompose ℬ z]
    refine Finset.sum_eq_single _ (fun m _ hm => comp0 m hm) (fun hm => ?_)
    rw [DFinsupp.notMem_support_iff.1 hm]
    simp
  rw [this]
  exact SetLike.coe_mem _

end Graded

/-! ### Page 33 without commutativity: the graded case

The proofs of `exists_push_iff` and `push_unique_of_inj` never use commutativity. Restated for
rings, they cover the graded anticommutative algebras of the page, with no further axiom; the
second projection formula then follows from page 33's equivalence (`two_projection_formulas`). -/

section DeterminedRing

variable {R A B : Type*} [CommRing R] [Ring A] [Ring B] [Algebra R A] [Algebra R B]
  {κA : A →ₗ[R] R} {κB : B →ₗ[R] R}

omit [Algebra R A] in
theorem eq_of_pairing_inj_ring (hB : ∀ z, (∀ y, κB (y * z) = 0) → z = 0) {z z' : B}
    (h : ∀ y, κB (y * z) = κB (y * z')) : z = z' :=
  sub_eq_zero.1 (hB _ fun y => by rw [mul_sub, map_sub, h, sub_self])

/-- **Page 33, `(***)`, for rings that need not be commutative.** Let `y ↦ κ_B(· y)` be
injective. An algebra map `f^* : B → A` is the pull-back of a morphism `(f_*, f^*)` (projection
formula `f_*(f^*(y) x) = y f_*(x)` and `κ_B f_* = κ_A`) if and only if `ᵗf^*` maps `Im φ_A` into
`Im φ_B`. Graded anticommutative algebras are rings, so the graded case of the page is covered. -/
@[montpellier "11, 33"]
theorem exists_push_iff_ring (hB : ∀ z, (∀ y, κB (y * z) = 0) → z = 0) (f : B →ₐ[R] A) :
    (∃ push : A →ₗ[R] B, (∀ y x, push (f y * x) = y * push x) ∧ ∀ x, κB (push x) = κA x) ↔
      ∀ x, ∃ z, ∀ y, κB (y * z) = κA (f y * x) := by
  constructor
  · rintro ⟨p, hp, hg⟩ x
    exact ⟨p x, fun y => by rw [← hp, hg]⟩
  · intro h
    choose p hp using h
    let P : A →ₗ[R] B :=
      { toFun := p
        map_add' := fun x x' => eq_of_pairing_inj_ring hB fun y => by
          rw [hp, mul_add, mul_add, map_add, map_add, hp, hp]
        map_smul' := fun c x => eq_of_pairing_inj_ring hB fun y => by
          rw [hp, RingHom.id_apply, mul_smul_comm, map_smul, mul_smul_comm, map_smul, hp] }
    refine ⟨P, fun y x => eq_of_pairing_inj_ring hB fun w => ?_, fun x => ?_⟩
    · change κB (w * p (f y * x)) = κB (w * (y * p x))
      rw [hp, ← mul_assoc, ← mul_assoc, hp, map_mul f]
    · change κB (p x) = κA x
      simpa using hp x 1

/-- **Page 33: « complètement déterminé par `f^*` »**, for rings that need not be commutative. -/
@[montpellier "11, 33"]
theorem push_unique_of_inj_ring (hB : ∀ z, (∀ y, κB (y * z) = 0) → z = 0) (f : B →ₐ[R] A)
    {p q : A →ₗ[R] B} (hp : ∀ y x, p (f y * x) = y * p x) (hpg : ∀ x, κB (p x) = κA x)
    (hq : ∀ y x, q (f y * x) = y * q x) (hqg : ∀ x, κB (q x) = κA x) : p = q :=
  LinearMap.ext fun x => eq_of_pairing_inj_ring hB fun y => by rw [← hp, ← hq, hpg, hqg]

/-- **Page 33, the graded case.** For `ℤ`-graded anticommutative algebras, `f^*` graded, and a map
`f_*` homogeneous of even degree with `κ_B(y f_*(x)) = κ_A(f^*(y) x)`, `y ↦ κ_B(· y)` injective:
`f_*` satisfies both projection formulas and `κ_B f_* = κ_A`. No diagonal class is assumed. -/
@[montpellier "11, 33"]
theorem graded_push_formulas {𝒜 : ℤ → AddSubgroup A} {ℬ : ℤ → AddSubgroup B} [GradedRing 𝒜]
    [GradedRing ℬ] (hA : AntiComm 𝒜) (hBc : AntiComm ℬ)
    (hB : ∀ z, (∀ y, κB (y * z) = 0) → z = 0) (f : B →ₐ[R] A)
    (hf : ∀ j b, b ∈ ℬ j → f b ∈ 𝒜 j) (push : A →ₗ[R] B)
    (hp : ∀ x y, κB (y * push x) = κA (f y * x)) {δ : ℤ} (hδ : Even δ)
    (hpush : ∀ i a, a ∈ 𝒜 i → push a ∈ ℬ (i + δ)) :
    (∀ y x, push (f y * x) = y * push x) ∧ (∀ x y, push (x * f y) = push x * y) ∧
      ∀ x, κB (push x) = κA x := by
  have left : ∀ y x, push (f y * x) = y * push x := fun y x =>
    eq_of_pairing_inj_ring hB fun w => by rw [hp, ← mul_assoc, ← mul_assoc, hp, map_mul f]
  refine ⟨left, fun x y => ?_, fun x => by simpa using hp x 1⟩
  exact (two_projection_formulas hA hBc (f : B →+* A) push.toAddMonoidHom hf hδ hpush).2
    (fun x y => left y x) x y

end DeterminedRing

end Folder11.Bivariant

/-! ### Page 33: the category of bivariant algebras, its isomorphisms -/

namespace Folder11.Simplicial.GHom

open TensorProduct

variable {k : Type u} [Field k]

variable {A B C T : Type*} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B] [CommRing C]
  [Algebra k C] [CommRing T] [Algebra k T] {κA : A →ₗ[k] k} {κB : B →ₗ[k] k} {κC : C →ₗ[k] k}
  {κT : T →ₗ[k] k}

theorem ext' {f g : GHom A B κA κB} (h₁ : f.push = g.push) (h₂ : f.pull = g.pull) : f = g := by
  cases f; cases g; cases h₁; cases h₂; rfl

variable (κA) in
/-- The identity morphism of `(A, κ_A)`. -/
def id : GHom A A κA κA where
  push := LinearMap.id
  pull := AlgHom.id k A
  proj _ _ := rfl
  gauge _ := rfl

/-- The composite `g ∘ f`: `(gf)_* = g_* f_*`, `(gf)^* = f^* g^*`. -/
def comp (f : GHom A B κA κB) (g : GHom B C κB κC) : GHom A C κA κC where
  push := g.push ∘ₗ f.push
  pull := f.pull.comp g.pull
  proj y x := by simp [f.proj, g.proj]
  gauge x := by simp [g.gauge, f.gauge]

/-- `(f_*, f^*)` is an isomorphism of the category of page 33. -/
def IsIso (f : GHom A B κA κB) : Prop :=
  ∃ g : GHom B A κB κA, (∀ x, g.push (f.push x) = x) ∧ (∀ y, f.push (g.push y) = y) ∧
    (∀ x, f.pull (g.pull x) = x) ∧ ∀ y, g.pull (f.pull y) = y

theorem push_pull (f : GHom A B κA κB) (y : B) : f.push (f.pull y) = y * f.push 1 := by
  simpa using f.proj y 1

/-- **Remarque of page 33.** `(f_*, f^*)` is an isomorphism if and only if `f^*` is bijective and
`f_*(1)` is invertible. -/
@[montpellier "11, 33"]
theorem isIso_iff (f : GHom A B κA κB) :
    f.IsIso ↔ Function.Bijective f.pull ∧ IsUnit (f.push 1) := by
  constructor
  · rintro ⟨g, h₁, h₂, h₃, h₄⟩
    refine ⟨Function.bijective_iff_has_inverse.2 ⟨g.pull, h₄, h₃⟩, ?_⟩
    have : g.pull (g.push 1) * f.push 1 = 1 := by
      rw [← push_pull, h₃, h₂]
    exact IsUnit.of_mul_eq_one_right _ this
  · rintro ⟨hb, ⟨u, hu⟩⟩
    let e := AlgEquiv.ofBijective f.pull hb
    have he : ∀ x, f.pull (e.symm x) = x := fun x => e.apply_symm_apply x
    let g : GHom B A κB κA :=
      { push := f.pull.toLinearMap ∘ₗ LinearMap.mulRight k (↑u⁻¹ : B)
        pull := e.symm.toAlgHom
        proj := fun y x => by simp [mul_assoc, he]
        gauge := fun x => by
          change κA (f.pull (x * ↑u⁻¹)) = κB x
          rw [← f.gauge, push_pull, ← hu, mul_assoc, Units.inv_mul, mul_one] }
    refine ⟨g, fun x => ?_, fun y => ?_, fun x => he x, fun y => e.symm_apply_apply y⟩
    · obtain ⟨y, rfl⟩ := hb.2 x
      change f.pull (f.push (f.pull y) * ↑u⁻¹) = f.pull y
      rw [push_pull, ← hu, mul_assoc, Units.mul_inv, mul_one]
    · change f.push (f.pull (y * ↑u⁻¹)) = y
      rw [push_pull, ← hu, mul_assoc, Units.inv_mul, mul_one]

/-- **The « bons » isomorphisms (page 33).** For `f^*` bijective, `f_*(1) = 1` if and only if
`f_*` and `f^*` are inverse to each other; then `κ_A f^* = κ_B` (page 41). -/
@[montpellier "11, 33"]
theorem good_iff (f : GHom A B κA κB) (hb : Function.Bijective f.pull) :
    f.push 1 = 1 ↔ (∀ x, f.pull (f.push x) = x) ∧ ∀ y, f.push (f.pull y) = y := by
  constructor
  · intro h
    refine ⟨fun x => ?_, fun y => by rw [push_pull, h, mul_one]⟩
    obtain ⟨y, rfl⟩ := hb.2 x
    rw [push_pull, h, mul_one]
  · rintro ⟨-, h⟩
    simpa using h 1

theorem gauge_pull_of_good (f : GHom A B κA κB) (h : f.push 1 = 1) (y : B) :
    κA (f.pull y) = κB y := by
  rw [← f.gauge, push_pull, h, mul_one]

variable (κA) in
/-- **The example of page 41 (*)**: `f^* = id`, `f_*(y) = yσ`, `κ_B(y) = κ_A(yσ^{-1})`. -/
def scale (σ : Aˣ) : GHom A A κA (κA ∘ₗ LinearMap.mulRight k (↑σ⁻¹ : A)) where
  push := LinearMap.mulRight k (σ : A)
  pull := AlgHom.id k A
  proj _ _ := by simp [mul_assoc]
  gauge _ := by simp [mul_assoc]

/-- **Page 41 (*): isomorphisms need not be good.** The example is an isomorphism, with
`f_*(1) = σ`. -/
@[montpellier "11, 41"]
theorem scale_isIso (σ : Aˣ) : (scale κA σ).IsIso ∧ (scale κA σ).push 1 = σ := by
  refine ⟨(isIso_iff _).2 ⟨⟨fun _ _ h => h, fun x => ⟨x, rfl⟩⟩, ?_⟩, by simp [scale]⟩
  simp [scale]

/-! ### Page 37: the tensor product as a product -/

variable (κA κB) in
/-- The first projection `A ⊗ B → A` of the bivariant category: `p^*(a) = a ⊗ 1`,
`p_* = id ⊗ κ_B`. -/
noncomputable def proj₁ : GHom (A ⊗[k] B) A (tgauge κA κB) κA where
  push := (TensorProduct.rid k A).toLinearMap ∘ₗ TensorProduct.map LinearMap.id κB
  pull := Algebra.TensorProduct.includeLeft
  proj y x := by
    induction x with
    | add x x' hx hx' => simp only [mul_add, map_add, hx, hx']
    | tmul a b => simp
  gauge x := by
    induction x with
    | add x x' hx hx' => simp only [map_add, hx, hx']
    | tmul a b => simp [tgauge_tmul, mul_comm]

variable (κA κB) in
/-- The second projection `A ⊗ B → B`: `p^*(b) = 1 ⊗ b`, `p_* = κ_A ⊗ id`. -/
noncomputable def proj₂ : GHom (A ⊗[k] B) B (tgauge κA κB) κB where
  push := (TensorProduct.lid k B).toLinearMap ∘ₗ TensorProduct.map κA LinearMap.id
  pull := Algebra.TensorProduct.includeRight
  proj y x := by
    induction x with
    | add x x' hx hx' => simp only [mul_add, map_add, hx, hx']
    | tmul a b => simp
  gauge x := by
    induction x with
    | add x x' hx hx' => simp only [map_add, hx, hx']
    | tmul a b => simp [tgauge_tmul]

/-- The morphism `T → A` with pull-back `h`, into a Poincaré algebra. -/
noncomputable def ofPull (hA : IsPoincare A κA) (κT : T →ₗ[k] k) (h : A →ₐ[k] T) :
    GHom T A κT κA where
  push := adj hA κT h
  pull := h
  proj := adj_proj hA κT h
  gauge := adj_gauge hA κT h

/-- Into a Poincaré algebra, a morphism is determined by its pull-back (page 33). -/
theorem eq_of_pull (hA : IsPoincare A κA) {f g : GHom T A κT κA} (h : f.pull = g.pull) :
    f = g := by
  refine ext' ?_ h
  rw [adj_unique hA κT f.pull f.push (pair_spec f.proj f.gauge),
    adj_unique hA κT g.pull g.push (pair_spec g.proj g.gauge), h]

/-- **Page 37: when `A` and `B` are Poincaré algebras, `A ⊗ B` is their product** in the
bivariant category: morphisms `T → A ⊗ B` are pairs of morphisms `T → A`, `T → B`, through the
two projections (commutative case). -/
@[montpellier "11, 37"]
theorem tensor_isProduct (hA : IsPoincare A κA) (hB : IsPoincare B κB) :
    Function.Bijective fun f : GHom T (A ⊗[k] B) κT (tgauge κA κB) =>
      (f.comp (proj₁ κA κB), f.comp (proj₂ κA κB)) := by
  constructor
  · intro f g h
    have h₁ := congrArg (fun p => p.1.pull) h
    have h₂ := congrArg (fun p => p.2.pull) h
    exact eq_of_pull (poincare_tensor hA hB) (Algebra.TensorProduct.ext h₁ h₂)
  · rintro ⟨g₁, g₂⟩
    refine ⟨ofPull (poincare_tensor hA hB) κT
      (Algebra.TensorProduct.productMap g₁.pull g₂.pull), ?_⟩
    refine Prod.ext (eq_of_pull hA ?_) (eq_of_pull hB ?_)
    · exact Algebra.TensorProduct.productMap_left _ _
    · exact Algebra.TensorProduct.productMap_right _ _

end Folder11.Simplicial.GHom

namespace Folder11.Bivariant

open TensorProduct Folder11.Simplicial

variable {k : Type u} [Field k]

/-- **Page 37: the tensor product is not a product in general** (« on n'a pas d'hom. … qui jouerait
le rôle d'une application diagonale »). For `A = k` with the form `κ = 0` (not a Poincaré
algebra), no morphism `k → k ⊗ k` has both projections equal to the identity. -/
@[montpellier "11, 37"]
theorem tensor_not_isProduct :
    ¬ Function.Surjective fun f : GHom k (k ⊗[k] k) (0 : k →ₗ[k] k) (tgauge 0 0) =>
      (f.comp (GHom.proj₁ 0 0), f.comp (GHom.proj₂ 0 0)) := by
  intro h
  obtain ⟨f, hf⟩ := h (GHom.id 0, GHom.id 0)
  have h1 := congrArg (fun p => p.1.push 1) hf
  have h0 : ∀ z : k ⊗[k] k,
      TensorProduct.rid k k (TensorProduct.map LinearMap.id (0 : k →ₗ[k] k) z) = 0 := fun z => by
    induction z with
    | add x x' hx hx' => simp only [map_add, hx, hx', add_zero]
    | tmul a b => simp
  simp only [GHom.comp, GHom.proj₁, GHom.id, LinearMap.coe_comp, Function.comp_apply,
    LinearMap.id_coe, id_eq] at h1
  exact zero_ne_one ((h0 (f.push 1)).symm.trans h1)

end Folder11.Bivariant

/-! ### Page 52: generators of the tautological subalgebra of `H*(X^k)` -/

namespace Folder11

variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A] (D : DiagData k A)
  {B : Type*} [CommRing B] [Algebra k B] {I : Type*} [DecidableEq I] (ι : I → A →ₐ[k] B)

/-- **Page 52: the generators of `T(X^k)`.** The `yᵢ` and the small diagonals `δ_V` of the subsets
`V` with at least two elements (the transforms of `δ_r ⊗ 1 ⊗ ⋯ ⊗ 1`, `|V| = r + 1`) generate the
same subalgebra as the `yᵢ` and the partial diagonals `δ_{ij}`: the list of the page generates,
and is redundant, `δ_V` being a product of the `δ_{rv}`. In the commutative model `DiagData`. -/
@[montpellier "11, 52"]
theorem adjoin_small_diagonals :
    Algebra.adjoin k (Set.range (yy D ι) ∪
        {x | ∃ (V : Finset I) (r : I), r ∈ V ∧ 2 ≤ V.card ∧ x = δ D ι V r}) =
      Algebra.adjoin k (Set.range (yy D ι) ∪ Set.range fun p : I × I => d D ι p.1 p.2) := by
  apply le_antisymm
  · refine Algebra.adjoin_le fun x hx => ?_
    rcases hx with hx | ⟨V, r, -, -, rfl⟩
    · exact Algebra.subset_adjoin (Or.inl hx)
    · exact Subalgebra.prod_mem _ fun v _ =>
        Algebra.subset_adjoin (Or.inr ⟨(r, v), rfl⟩)
  · refine Algebra.adjoin_le fun x hx => ?_
    rcases hx with hx | ⟨⟨i, j⟩, rfl⟩
    · exact Algebra.subset_adjoin (Or.inl hx)
    · by_cases hij : i = j
      · subst hij
        change d D ι i i ∈ _
        rw [d_self]
        exact Subalgebra.smul_mem _ (Algebra.subset_adjoin (Or.inl ⟨i, rfl⟩)) _
      · refine Algebra.subset_adjoin (Or.inr ⟨{i, j}, i, by simp, by simp [hij], ?_⟩)
        simp [δ, Finset.erase_insert_eq_erase, hij,
          Finset.erase_eq_of_notMem]

end Folder11

