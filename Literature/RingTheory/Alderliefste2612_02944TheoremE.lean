/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Literature.RingTheory.Alderliefste2612_02944NilpotentExponent

/-!
# Alderliefste, hexagon:2612.02944, Theorem E for affine group schemes

*Grothendieck's positive-power question for quasi-unipotent sections of group schemes*, Alderliefste
(AI-produced research programme; not checked by a human), hexagon:2612.02944, version 1
(https://hexagonmath.org/2612.02944v1). It bears on folder 140-4, § 50.2 of *La Longue Marche à
travers la théorie de Galois*, on homomorphisms from the additive group to a group scheme.

Theorem E is proved here for affine group schemes: `G = Spec R` for a commutative Hopf algebra `R`
over a ring `A` (a bialgebra is enough for the existence). A point `h ∈ G(A)` is an algebra
homomorphism `R → A`, the product of two points is their convolution product (Mathlib's `WithConv`),
and a homomorphism `𝔾ₐ → G` is an algebra homomorphism `R → A[X]` that is additive (`IsAdditive`).

## Main results

* `IsAdditive.add`: an additive `u` satisfies `u(s + t) = u(s) u(t)` for all points of `𝔾ₐ`.
* `pow_apply`: `h^n = ∑ C(n, k) (h - 1)^k`, `k < r`, if `h = 1` modulo `J` and `J^r = 0`.
* `exists_isAdditive`: **existence**. If moreover `r ≥ 1` and every `k` with `1 ≤ k < r` divides
  `m`, there is `u : 𝔾ₐ → G` with `u(1) = h^m`.
* `exists_isAdditive_rat`: if `A` is a `ℚ`-algebra, there is `u` with `u(1) = h`.
* `dvd_of_isAdditive`: **necessity**. For `𝔾ₘ` over `ℤ[ε]/(ε^r)` and `h = 1 + ε`, if `h^m = u(1)`
  every `k` with `1 ≤ k < r` divides `m`.
* `forall_exists_isAdditive_iff`: `m` works for all `(A, G, J, h)` if and only if
  `lcm(1, …, r - 1)` divides `m`. The rings are in `Type`.

## What is not checked

* Theorem E for a separated group scheme that is not affine: the paper glues the maps built on
  affine charts.
* Theorems A, B, C, D, F, G and Corollary 1.2 of the paper. Lemma 3.1 is in
  `Alderliefste2612_02944IntegerZeros`.
-/

@[expose] public section

namespace Literature.Alderliefste2612_02944

open Polynomial Finset WithConv TensorProduct Coalgebra
open scoped Nat

section Additive

variable {A R : Type*} [CommRing A] [CommRing R] [Bialgebra A R]

/-- For the affine group scheme `G = Spec R` over `A`, the morphism `u : 𝔾ₐ → G` given by an algebra
homomorphism `R → A[X]` is a homomorphism: `u(s + t) = u(s) u(t)` for the universal pair of points
`s = C X`, `t = X` with values in `A[X][X]`. The product of two points of `G` is the convolution
product of algebra homomorphisms. -/
def IsAdditive (u : R →ₐ[A] A[X]) : Prop :=
  toConv ((aeval (C X + X : A[X][X])).comp u) =
    toConv ((aeval (C X : A[X][X])).comp u) * toConv ((aeval (X : A[X][X])).comp u)

/-- A homomorphism `𝔾ₐ → G` satisfies `u(s + t) = u(s) u(t)` for all points `s`, `t` of `𝔾ₐ` with
values in a commutative `A`-algebra. -/
theorem IsAdditive.add {u : R →ₐ[A] A[X]} (hu : IsAdditive u) {S : Type*} [CommRing S]
    [Algebra A S] (s t : S) : toConv ((aeval (s + t)).comp u) =
      toConv ((aeval s).comp u) * toConv ((aeval t).comp u) := by
  let e : A[X][X] →ₐ[A] S :=
    { eval₂RingHom (aeval s : A[X] →ₐ[A] S).toRingHom t with
      commutes' := fun a => by
        change eval₂ (aeval s : A[X] →ₐ[A] S).toRingHom t (C (C a)) = _
        rw [eval₂_C]
        exact aeval_C s a }
  have h1 : e (C X) = s := (eval₂_C _ _).trans (aeval_X s)
  have h2 : e X = t := eval₂_X _ _
  have key (x : A[X][X]) : e.comp ((aeval x).comp u) = (aeval (e x)).comp u := by
    rw [← AlgHom.comp_assoc]
    congr 1
    ext
    simp
  have h3 := congr_arg (fun v : WithConv (R →ₐ[A] A[X][X]) => toConv (e.comp v.ofConv)) hu
  simp only [AlgHom.comp_convMul_distrib, toConv_ofConv, key, map_add, h1, h2] at h3
  exact h3

/-- The value of a homomorphism `𝔾ₐ → G` at `0` and at the positive integers. -/
theorem IsAdditive.natCast {u : R →ₐ[A] A[X]} (hu : IsAdditive u) (n : ℕ) :
    toConv ((aeval ((n + 1 : ℕ) : A)).comp u) = toConv ((aeval (1 : A)).comp u) ^ (n + 1) := by
  induction n with
  | zero => rw [zero_add, Nat.cast_one, pow_one]
  | succ n ih => rw [Nat.cast_succ, hu.add, ih, pow_succ _ (n + 1)]

end Additive

/-! ### The filtration by the powers of `J` -/

section Filtration

variable {A R : Type*} [CommRing A] [CommRing R] [Bialgebra A R] (h : R →ₐ[A] A)

/-- The `k`-th power of `h - 1` in the convolution algebra of the linear maps `R → A`. -/
noncomputable def dil (k : ℕ) : R →ₗ[A] A := ((toConv h.toLinearMap - 1) ^ k).ofConv

lemma dil_zero (f : R) : dil h 0 f = counit f := by
  rw [dil, pow_zero]
  exact LinearMap.convOne_apply f

lemma dil_one (f : R) : dil h 1 f = h f - counit f := by
  rw [dil, pow_one, ofConv_sub]
  exact congr_arg (h f - ·) (LinearMap.convOne_apply f)

/-- `(h - 1)^(i + j)` is the convolution product of `(h - 1)^i` and `(h - 1)^j`. -/
lemma dil_add (i j : ℕ) (f : R) : dil h (i + j) f =
    ∑ l ∈ (ℛ A f).index, dil h i ((ℛ A f).left l) * dil h j ((ℛ A f).right l) := by
  rw [dil, pow_add]
  exact (ℛ A f).convMul_apply _ _

lemma dil_mem {J : Ideal A} (hJ : ∀ f, h f - counit f ∈ J) (k : ℕ) (f : R) :
    dil h k f ∈ J ^ k := by
  induction k generalizing f with
  | zero => rw [pow_zero, Ideal.one_eq_top]; trivial
  | succ k ih =>
    rw [dil_add, pow_succ]
    exact Ideal.sum_mem _ fun l _ => Ideal.mul_mem_mul (ih _) (by rw [dil_one]; exact hJ _)

variable {h} {J : Ideal A} {r : ℕ} (hJ : ∀ f, h f - counit f ∈ J) (hr : J ^ r = ⊥)

include hJ hr

lemma dil_eq_zero {k : ℕ} (hk : r ≤ k) (f : R) : dil h k f = 0 := by
  have h1 := Ideal.pow_le_pow_right hk (dil_mem h hJ k f)
  rwa [hr] at h1

lemma dil_mul_eq_zero {i j : ℕ} (hk : r ≤ i + j) (f g : R) : dil h i f * dil h j g = 0 := by
  have h1 := Ideal.pow_le_pow_right hk ((pow_add J i j).symm ▸
    Ideal.mul_mem_mul (dil_mem h hJ i f) (dil_mem h hJ j g))
  rwa [hr] at h1

/-- The binomial formula `h^n = ∑ C(n, k) (h - 1)^k`, `k < r`. -/
lemma pow_apply (n : ℕ) (f : R) : (toConv h ^ n) f =
    ∑ k ∈ range r, dil h k f * (n.choose k : A) := by
  have h1 : toConv (toConv h ^ n).ofConv.toLinearMap =
      ∑ k ∈ range (n + 1), (toConv h.toLinearMap - 1) ^ k * (n.choose k : ℕ) := by
    rw [AlgHom.toLinearMap_convPow, ofConv_toConv]
    conv_lhs => rw [← sub_add_cancel (toConv h.toLinearMap) 1, (Commute.one_right _).add_pow]
    simp only [one_pow, mul_one]
  have h2 : (toConv h ^ n) f = ∑ k ∈ range (n + 1), dil h k f * (n.choose k : A) := by
    have h3 := congr_arg (fun v : WithConv (R →ₗ[A] A) => v.ofConv f) h1
    refine h3.trans ?_
    simp only [ofConv_sum, LinearMap.sum_apply]
    refine sum_congr rfl fun k _ => ?_
    rw [← nsmul_eq_mul', ← nsmul_eq_mul', ofConv_smul]
    rfl
  rw [h2]
  have h3 : ∀ M, n + 1 ≤ M → ∑ k ∈ range (n + 1), dil h k f * (n.choose k : A) =
      ∑ k ∈ range M, dil h k f * (n.choose k : A) := fun M hM =>
    sum_subset (range_mono hM) fun k _ hk => by
      rw [Nat.choose_eq_zero_of_lt (by simpa using hk), Nat.cast_zero, mul_zero]
  have h4 : ∀ M, r ≤ M → ∑ k ∈ range r, dil h k f * (n.choose k : A) =
      ∑ k ∈ range M, dil h k f * (n.choose k : A) := fun M hM =>
    sum_subset (range_mono hM) fun k _ hk => by
      rw [dil_eq_zero hJ hr (by simpa using hk), zero_mul]
  rw [h3 _ (le_max_left _ r), h4 _ (le_max_right (n + 1) _)]

/-- The coefficients `dil h k (f g)` are combinations of the products `dil h i f * dil h j g`. -/
lemma dil_mul {N : ℕ → ℕ → ℕ → ℤ} (hN : ∀ i j n M : ℕ, i + j < M →
    (n.choose i * n.choose j : ℤ) = ∑ k ∈ range M, N i j k * (n.choose k : ℤ)) (f g : R) {k : ℕ}
    (hk : k < r) : dil h k (f * g) =
      ∑ i ∈ range r, ∑ j ∈ range r, dil h i f * dil h j g * (N i j k : A) := by
  refine eq_of_sum_choose (a := fun k => dil h k (f * g)) (b := fun k =>
    ∑ i ∈ range r, ∑ j ∈ range r, dil h i f * dil h j g * (N i j k : A)) (fun n _ => ?_) k hk
  rw [← pow_apply hJ hr, map_mul, pow_apply hJ hr, pow_apply hJ hr, sum_mul_sum]
  simp only [sum_mul]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  obtain h1 | h1 := le_or_gt r (i + j)
  · rw [mul_mul_mul_comm, dil_mul_eq_zero hJ hr h1, zero_mul]
    exact (sum_eq_zero fun k _ => by rw [zero_mul, zero_mul]).symm
  · have h2 := congr_arg (Int.cast : ℤ → A) (hN i j n r h1)
    push_cast at h2
    rw [mul_mul_mul_comm, h2, mul_sum]
    exact sum_congr rfl fun k _ => by simp only [mul_assoc]

lemma dil_map_one {k : ℕ} (hk : k < r) : dil h k 1 = if k = 0 then 1 else 0 := by
  refine eq_of_sum_choose (a := fun k => dil h k 1) (b := fun k => if k = 0 then 1 else 0)
    (fun n hn => ?_) k hk
  rw [← pow_apply hJ hr, map_one]
  simp only [ite_mul, one_mul, zero_mul]
  rw [sum_ite_eq' (range r) 0 fun k => (n.choose k : A), ite_eq_left (mem_range.2 (by omega))]
  simp

variable {K : Type*} [CommRing K] [IsDomain K] [CharZero K] [Algebra K A]

omit [IsDomain K] [CharZero K] in
/-- **Existence.** If the polynomials `C(m t, k)`, `k < r`, have coefficients in `K` and `A` is a
`K`-algebra, `h^m` is the value at `1` of a homomorphism `𝔾ₐ → G`. -/
theorem exists_isAdditive_of_isBinom [IsDomain K] [CharZero K] (h0 : 0 < r) {m : ℕ} {p : ℕ → K[X]}
    (hp : IsBinom m r p) :
    ∃ u : R →ₐ[A] A[X], IsAdditive u ∧ (aeval (1 : A)).comp u = (toConv h ^ m).ofConv := by
  let q (k : ℕ) : A[X] := (p k).map (algebraMap K A)
  have hq {S : Type _} [CommRing S] [Algebra A S] [Algebra K S] [IsScalarTower K A S] (s : S)
      (k : ℕ) : aeval s (q k) = aeval s (p k) := aeval_map_algebraMap A s (p k)
  choose N hN0 hN using exists_choose_mul_choose
  let L : R →ₗ[A] A[X] := ∑ k ∈ range r, (dil h k).smulRight (q k)
  have hL (f : R) : L f = ∑ k ∈ range r, dil h k f • q k := by
    simp only [L, LinearMap.sum_apply, LinearMap.smulRight_apply]
  let u : R →ₐ[A] A[X] := AlgHom.ofLinearMap L
    (by
      rw [hL, sum_eq_single_of_mem 0 (mem_range.2 h0) fun k hk hk' => by
        rw [dil_map_one hJ hr (mem_range.1 hk), ite_eq_right hk', zero_smul]]
      rw [dil_map_one hJ hr h0, ite_eq_left rfl, one_smul]
      simp only [q, hp.zero h0, Polynomial.map_one])
    (fun f g => by
      rw [hL, hL, hL, sum_mul_sum]
      trans ∑ k ∈ range r, ∑ i ∈ range r, ∑ j ∈ range r,
        (dil h i f * dil h j g * (N i j k : A)) • q k
      · exact sum_congr rfl fun k hk => by
          rw [dil_mul hJ hr hN f g (mem_range.1 hk), sum_smul]
          exact sum_congr rfl fun i _ => by rw [sum_smul]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      rw [smul_mul_smul_comm]
      obtain h1 | h1 := le_or_gt r (i + j)
      · rw [dil_mul_eq_zero hJ hr h1, zero_smul]
        exact sum_eq_zero fun k _ => by rw [zero_mul, zero_smul]
      · have h2 : q i * q j = ∑ k ∈ range r, C (N i j k : A) * q k := by
          have h3 := congr_arg (Polynomial.map (algebraMap K A)) (hp.mul h1 (hN i j))
          simpa only [Polynomial.map_mul, Polynomial.map_sum, map_C, map_intCast,
            Polynomial.map_intCast] using h3
        rw [h2, smul_sum]
        exact sum_congr rfl fun k _ => by rw [← smul_eq_C_mul, smul_smul])
  have hu (f : R) : u f = ∑ k ∈ range r, dil h k f • q k := hL f
  refine ⟨u, ?_, AlgHom.ext fun f => ?_⟩
  · let _ : Algebra K A[X][X] := ((algebraMap A A[X][X]).comp (algebraMap K A)).toAlgebra
    have : IsScalarTower K A A[X][X] := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have hu' (s : A[X][X]) (f : R) : aeval s (u f) =
        ∑ k ∈ range r, dil h k f • aeval s (p k) := by
      rw [hu, map_sum]
      exact sum_congr rfl fun k _ => by rw [map_smul, hq]
    refine WithConv.ext (AlgHom.ext fun f => ?_)
    change aeval (C X + X) (u f) = _
    have h1 : (toConv ((aeval (C X : A[X][X])).comp u) * toConv ((aeval (X : A[X][X])).comp u)) f =
        ∑ l ∈ (ℛ A f).index, aeval (C X : A[X][X]) (u ((ℛ A f).left l)) *
          aeval (X : A[X][X]) (u ((ℛ A f).right l)) :=
      (ℛ A f).convMul_apply (toConv ((aeval (C X : A[X][X])).comp u).toLinearMap)
        (toConv ((aeval (X : A[X][X])).comp u).toLinearMap)
    refine Eq.trans ?_ h1.symm
    simp only [hu', sum_mul_sum]
    rw [sum_comm]
    trans ∑ i ∈ range r, ∑ j ∈ range r,
      dil h (i + j) f • (aeval (C X : A[X][X]) (p i) * aeval (X : A[X][X]) (p j))
    · rw [sum_range_eq_antidiagonal _ fun i j hij => by rw [dil_eq_zero hJ hr hij, zero_smul]]
      refine sum_congr rfl fun k hk => ?_
      rw [hp.aeval_add (mem_range.1 hk), smul_sum]
      exact sum_congr rfl fun x hx => by rw [HasAntidiagonal.mem_antidiagonal.1 hx]
    · refine sum_congr rfl fun i _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      rw [dil_add, sum_smul]
      exact sum_congr rfl fun l _ => by rw [smul_mul_smul_comm]
  · change aeval (1 : A) (u f) = (toConv h ^ m) f
    rw [pow_apply hJ hr, hu, map_sum]
    refine sum_congr rfl fun k hk => ?_
    rw [map_smul, hq, smul_eq_mul]
    congr 1
    have h1 := hp k (mem_range.1 hk) 1
    rw [mul_one, Nat.cast_one] at h1
    have h2 := aeval_algebraMap_apply A (1 : K) (p k)
    rw [map_one] at h2
    rw [h2, coe_aeval_eq_eval, h1, map_natCast]

/-- **Theorem E, existence**, for an affine group scheme `G = Spec R` over a ring `A`. If `h ∈ G(A)`
is the identity modulo an ideal `J` with `J^r = 0`, `r ≥ 1`, and every `k` with `1 ≤ k < r` divides
`m`, there is a homomorphism `u : 𝔾ₐ → G` with `u(1) = h^m`. -/
theorem exists_isAdditive (h0 : 0 < r) {m : ℕ} (hm : ∀ k, 1 ≤ k → k < r → k ∣ m) :
    ∃ u : R →ₐ[A] A[X], IsAdditive u ∧ (aeval (1 : A)).comp u = (toConv h ^ m).ofConv := by
  obtain ⟨p, hp⟩ := exists_isBinom_int hm
  exact exists_isAdditive_of_isBinom hJ hr h0 hp

/-- **Theorem E over `ℚ`.** If `A` is a `ℚ`-algebra, `h` itself is the value at `1` of a
homomorphism `𝔾ₐ → G`. -/
theorem exists_isAdditive_rat [Algebra ℚ A] (h0 : 0 < r) :
    ∃ u : R →ₐ[A] A[X], IsAdditive u ∧ (aeval (1 : A)).comp u = h := by
  obtain ⟨p, hp⟩ := exists_isBinom_rat r
  obtain ⟨u, h1, h2⟩ := exists_isAdditive_of_isBinom hJ hr h0 hp
  exact ⟨u, h1, by rw [h2, pow_one]⟩

end Filtration

/-! ### The exponent is the best one -/

/-- A polynomial with integral coefficients that takes the values `C(m n, k)` for `n ≥ 1` exists,
for `k ≥ 1`, only if `k` divides `m`. -/
lemma dvd_of_eval_eq_choose {m k : ℕ} (hk : 1 ≤ k) {Q : ℤ[X]}
    (hQ : ∀ n : ℕ, Q.eval ((n + 1 : ℕ) : ℤ) = ((m * (n + 1)).choose k : ℤ)) : k ∣ m := by
  obtain ⟨k, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
  have h1 : C ((k + 1)! : ℤ) * Q = ∏ j ∈ range (k + 1), (C (m : ℤ) * X - C (j : ℤ)) := by
    refine eq_of_infinite_eval_eq _ _ ((Set.infinite_range_of_injective (f := fun n : ℕ =>
      ((n + 1 : ℕ) : ℤ)) fun a b hab => by simpa using hab).mono ?_)
    rintro _ ⟨n, rfl⟩
    change eval ((n + 1 : ℕ) : ℤ) _ = eval ((n + 1 : ℕ) : ℤ) _
    rw [eval_mul, eval_C, hQ, eval_prod]
    simp only [eval_sub, eval_mul, eval_C, eval_X]
    rw [← Nat.cast_mul, ← Nat.descFactorial_eq_factorial_mul_choose,
      ← descPochhammer_eval_eq_descFactorial, descPochhammer_eval_eq_prod_range, Nat.cast_mul]
  have h2 := congr_arg (fun f : ℤ[X] => f.coeff 1) h1
  simp only [coeff_C_mul] at h2
  rw [prod_range_succ', Nat.cast_zero, C_0, sub_zero, ← mul_assoc, coeff_mul_X, coeff_mul_C,
    coeff_zero_eq_eval_zero, eval_prod] at h2
  have h3 : ∏ j ∈ range k, eval 0 (C (m : ℤ) * X - C ((j + 1 : ℕ) : ℤ) : ℤ[X]) =
      (-1 : ℤ) ^ k * k ! := by
    have h4 (j : ℕ) : eval 0 (C (m : ℤ) * X - C ((j + 1 : ℕ) : ℤ) : ℤ[X]) =
        -1 * ((j + 1 : ℕ) : ℤ) := by
      simp
    simp only [h4, prod_mul_distrib, prod_const, card_range]
    rw [← Nat.cast_prod, prod_range_add_one_eq_factorial]
  rw [h3, Nat.factorial_succ] at h2
  have h5 : (((k + 1 : ℕ) : ℤ) * Q.coeff 1) = (-1) ^ k * m := by
    refine mul_left_cancel₀ (a := (k ! : ℤ)) (by exact_mod_cast k.factorial_ne_zero) ?_
    push_cast at h2 ⊢
    linear_combination h2
  have h6 : ((k + 1 : ℕ) : ℤ) ∣ (-1) ^ k * m := ⟨_, h5.symm⟩
  rw [(isUnit_neg_one.pow k).dvd_mul_left] at h6
  exact_mod_cast h6

section Gm

variable {B : Type*} [CommRing B]

/-- The point `g ∈ Bˣ` of `𝔾ₘ`, the affine group scheme of the ring `B[T, T⁻¹]`. -/
noncomputable def gmPoint (g : Bˣ) : LaurentPolynomial B →ₐ[B] B :=
  AddMonoidAlgebra.lift _ _ _ ((Units.coeHom _).comp (zpowersHom _ g))

lemma gmPoint_single (g : Bˣ) (n : ℤ) (a : B) :
    gmPoint g (AddMonoidAlgebra.single n a) = a * ((g ^ n : Bˣ) : B) := by
  rw [gmPoint, AddMonoidAlgebra.lift_single]
  rfl

/-- If `g` is `1` modulo `J`, the point `g` of `𝔾ₘ` is the identity modulo `J`. -/
lemma gmPoint_sub_mem {g : Bˣ} {J : Ideal B} (hg : (g : B) - 1 ∈ J) (f : LaurentPolynomial B) :
    gmPoint g f - counit f ∈ J := by
  have h1 : Units.map (Ideal.Quotient.mk J).toMonoidHom g = 1 :=
    Units.ext ((Ideal.Quotient.eq.2 hg).trans (map_one _))
  rw [← Ideal.Quotient.eq]
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => rw [map_zero, map_zero (counit (R := B))]
  | add f g hf hg => rw [map_add, map_add, map_add, map_add, hf, hg]
  | single n a =>
    have h2 := congr_arg Units.val (congr_arg (· ^ n) h1)
    rw [← map_zpow, one_zpow] at h2
    have h3 : Ideal.Quotient.mk J ((g ^ n : Bˣ) : B) = 1 := h2
    rw [gmPoint_single, map_mul, h3, mul_one]
    congr 1
    simp

lemma pow_gm (g : LaurentPolynomial B →ₐ[B] B) (n : ℕ) :
    (toConv g ^ n) (AddMonoidAlgebra.single 1 1) = g (AddMonoidAlgebra.single 1 1) ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, AlgHom.convOne_apply]
    simp
  | succ n ih =>
    rw [pow_succ, pow_succ, ← ih, AlgHom.convMul_apply]
    simp

/-- **Theorem E, necessity**, for `𝔾ₘ` over a ring `B = ℤ[ε]/(ε^r)` and `h = 1 + ε`. If `h^m` is the
value at `1` of a homomorphism `𝔾ₐ → 𝔾ₘ`, every `k` with `1 ≤ k < r` divides `m`. -/
theorem dvd_of_isAdditive {r m : ℕ} (π : ℤ[X] →+* B) (hs : Function.Surjective π)
    (hπ : ∀ f, π f = 0 → X ^ r ∣ f) {g : Bˣ} (hg : (g : B) = 1 + π X)
    {u : LaurentPolynomial B →ₐ[B] B[X]} (hu : IsAdditive u)
    (h1 : (aeval (1 : B)).comp u = (toConv (gmPoint g) ^ m).ofConv) :
    ∀ k, 1 ≤ k → k < r → k ∣ m := by
  intro k hk hkr
  let P : B[X] := u (AddMonoidAlgebra.single 1 1)
  have hP (n : ℕ) : P.eval ((n + 1 : ℕ) : B) = (1 + π X) ^ (m * (n + 1)) := by
    have h2 := hu.natCast n
    rw [h1, toConv_ofConv, ← pow_mul] at h2
    have h3 := congr_arg (fun v : WithConv (LaurentPolynomial B →ₐ[B] B) =>
      v (AddMonoidAlgebra.single 1 1)) h2
    simp only [pow_gm, gmPoint_single, one_mul, zpow_one, hg] at h3
    rw [← h3, ← coe_aeval_eq_eval]
    rfl
  obtain ⟨P', hP'⟩ := Polynomial.map_surjective π hs P
  let Q : ℤ[X] := ∑ i ∈ range (P'.natDegree + 1), C ((P'.coeff i).coeff k) * X ^ i
  refine dvd_of_eval_eq_choose hk (Q := Q) fun n => ?_
  have h2 : π (P'.eval ((n + 1 : ℕ) : ℤ[X]) - (1 + X) ^ (m * (n + 1))) = 0 := by
    rw [map_sub, sub_eq_zero, map_pow, map_add, map_one, ← hP n, ← hP', eval_natCast_map]
  obtain ⟨w, hw⟩ := hπ _ h2
  have h3 : (P'.eval ((n + 1 : ℕ) : ℤ[X])).coeff k = ((1 + X : ℤ[X]) ^ (m * (n + 1))).coeff k := by
    rw [← sub_eq_zero, ← coeff_sub, hw, coeff_X_pow_mul', ite_eq_right (by omega)]
  rw [coeff_one_add_X_pow] at h3
  rw [← h3, eval_eq_sum_range (p := P'), finsetSum_coeff, eval_finsetSum]
  refine sum_congr rfl fun i _ => ?_
  rw [eval_mul, eval_C, eval_pow, eval_X, ← Nat.cast_pow, ← Nat.cast_pow, ← C_eq_natCast,
    coeff_mul_C]

end Gm

/-- **Theorem E.** For `r ≥ 1`, the integer `m` has the property that `h^m` is the value at `1` of a
homomorphism `𝔾ₐ → G`, for all rings `A`, all affine group schemes `G` over `A`, all ideals `J` with
`J^r = 0` and all `h ∈ G(A)` that are the identity modulo `J`, if and only if
`lcm(1, …, r - 1)` divides `m`. -/
theorem forall_exists_isAdditive_iff {r : ℕ} (h0 : 0 < r) (m : ℕ) :
    (∀ (A R : Type) [CommRing A] [CommRing R] [HopfAlgebra A R] (J : Ideal A) (h : R →ₐ[A] A),
      J ^ r = ⊥ → (∀ f, h f - counit (R := A) f ∈ J) →
        ∃ u : R →ₐ[A] A[X], IsAdditive u ∧ (aeval (1 : A)).comp u = (toConv h ^ m).ofConv) ↔
      (Finset.Icc 1 (r - 1)).lcm id ∣ m := by
  rw [Finset.lcm_dvd_iff]
  constructor
  · intro H k hk
    let π : ℤ[X] →+* ℤ[X] ⧸ Ideal.span {(X : ℤ[X]) ^ r} := Ideal.Quotient.mk _
    have hπ (f : ℤ[X]) : π f = 0 ↔ X ^ r ∣ f :=
      Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
    have h1 : π X ^ r = 0 := by rw [← map_pow]; exact (hπ _).2 dvd_rfl
    let g := (IsNilpotent.isUnit_one_add ⟨r, h1⟩).unit
    have hg : (g : ℤ[X] ⧸ Ideal.span {(X : ℤ[X]) ^ r}) = 1 + π X := IsUnit.unit_spec _
    obtain ⟨u, h2, h3⟩ := H _ (LaurentPolynomial (ℤ[X] ⧸ Ideal.span {(X : ℤ[X]) ^ r}))
      (Ideal.span {π X}) (gmPoint g)
      (by rw [Ideal.span_singleton_pow, h1, Ideal.span_singleton_eq_bot])
      (gmPoint_sub_mem (by rw [hg, add_sub_cancel_left]; exact Ideal.mem_span_singleton_self _))
    rw [Finset.mem_Icc] at hk
    exact dvd_of_isAdditive π Ideal.Quotient.mk_surjective (fun f => (hπ f).1) hg h2 h3 k hk.1
      (by omega)
  · intro H A R _ _ _ J h hr hJ
    exact exists_isAdditive hJ hr h0 fun k hk hkr => H k (Finset.mem_Icc.2 ⟨hk, by omega⟩)

end Literature.Alderliefste2612_02944
